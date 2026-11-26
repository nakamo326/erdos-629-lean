import java.io.*;
import java.nio.file.*;
import java.util.*;
import java.util.concurrent.*;
import java.util.concurrent.atomic.*;

public class OrbitFDLS629 {

    static List<int[]> genCyclicBlocks(int c, int blockLen, int numBlocks) {
        List<int[]> group = new ArrayList<>();
        for (int s = 0; s < blockLen; s++) {
            int[] p = new int[c];
            for (int i = 0; i < c; i++) p[i] = i;
            for (int b = 0; b < numBlocks; b++) {
                int base = b * blockLen;
                for (int i = 0; i < blockLen; i++) {
                    p[base + i] = base + ((i + s) % blockLen);
                }
            }
            group.add(p);
        }
        return group;
    }

    static List<int[]> genZ2xZ2Blocks(int c, int numBlocks) {
        List<int[]> group = new ArrayList<>();
        int[][] perms4 = {{0,1,2,3}, {1,0,3,2}, {2,3,0,1}, {3,2,1,0}};
        for (int g = 0; g < 4; g++) {
            int[] p = new int[c];
            for (int i = 0; i < c; i++) p[i] = i;
            for (int b = 0; b < numBlocks; b++) {
                int base = b * 4;
                for (int i = 0; i < 4; i++) p[base + i] = base + perms4[g][i];
            }
            group.add(p);
        }
        return group;
    }

    static List<int[]> genS3Blocks(int c, int numBlocks) {
        List<int[]> group = new ArrayList<>();
        int[][] perms3 = {{0,1,2}, {1,2,0}, {2,0,1}, {1,0,2}, {0,2,1}, {2,1,0}};
        for (int g = 0; g < 6; g++) {
            int[] p = new int[c];
            for (int i = 0; i < c; i++) p[i] = i;
            for (int b = 0; b < numBlocks; b++) {
                int base = b * 3;
                for (int i = 0; i < 3; i++) p[base + i] = base + perms3[g][i];
            }
            group.add(p);
        }
        return group;
    }

    static List<int[]> genD4Blocks(int c, int numBlocks) {
        List<int[]> group = new ArrayList<>();
        int[][] p4 = {
            {0,1,2,3}, {1,2,3,0}, {2,3,0,1}, {3,0,1,2},
            {3,2,1,0}, {0,3,2,1}, {1,0,3,2}, {2,1,0,3}
        };
        for (int g = 0; g < 8; g++) {
            int[] p = new int[c];
            for (int i = 0; i < c; i++) p[i] = i;
            for (int b = 0; b < numBlocks; b++) {
                int base = b * 4;
                for (int i = 0; i < 4; i++) p[base + i] = base + p4[g][i];
            }
            group.add(p);
        }
        return group;
    }

    static class OrbitItem {
        final int id;
        final int side; // 0 = A, 1 = B
        final int[] masks;
        final int cost;
        final int[] coveredColOrbs; // exact indices of coloring orbits covered!
        OrbitItem(int id, int side, int[] masks, int[] coveredColOrbs) {
            this.id = id; this.side = side; this.masks = masks;
            this.cost = masks.length; this.coveredColOrbs = coveredColOrbs;
        }
    }

    // Run Orbit-Space FDLS with total edge budget <= maxN!
    static Solver629.Witness searchOrbitFDLS(String label, int c, List<int[]> group, int maxN,
                                             int threads, int stepsPerThread, String outPath) throws Exception {
        long t0 = System.currentTimeMillis();
        List<OrbitSearch629.Orbit> kOrbits = OrbitSearch629.computeKSetOrbits(c, 4, group);
        int full = (1 << c) - 1;
        int numCol = 1 << c;

        // Coloring orbits
        int[] colOrbId = new int[numCol];
        Arrays.fill(colOrbId, -1);
        List<Integer> repList = new ArrayList<>();
        for (int r = 0; r < numCol; r++) {
            if (colOrbId[r] != -1) continue;
            int id = repList.size();
            repList.add(r);
            for (int[] p : group) colOrbId[OrbitSearch629.applyPerm(r, p)] = id;
        }
        int numColOrbs = repList.size();
        int[] reps = new int[numColOrbs];
        for (int i = 0; i < numColOrbs; i++) reps[i] = repList.get(i);

        // Build OrbitItems (each kOrbit on side 0 and side 1) AND inverted index: colOrb -> list of item IDs covering it!
        int numK = kOrbits.size();
        OrbitItem[] items = new OrbitItem[numK * 2];
        int[] coverCounts = new int[numColOrbs];
        int[][] tmpCov = new int[numK * 2][];
        int[] buf = new int[numColOrbs];
        for (int o = 0; o < numK; o++) {
            int[] ms = kOrbits.get(o).masks;
            int cA = 0, cB = 0;
            for (int id = 0; id < numColOrbs; id++) {
                int r = reps[id];
                for (int m : ms) if ((r & m) == m) { buf[cA++] = id; coverCounts[id]++; break; }
            }
            items[2 * o] = new OrbitItem(2 * o, 0, ms, Arrays.copyOf(buf, cA));
            for (int id = 0; id < numColOrbs; id++) {
                int br = full ^ reps[id];
                for (int m : ms) if ((br & m) == m) { buf[cB++] = id; coverCounts[id]++; break; }
            }
            items[2 * o + 1] = new OrbitItem(2 * o + 1, 1, ms, Arrays.copyOf(buf, cB));
        }

        // Build inverted index: colOrb -> items covering it
        int[][] colToItems = new int[numColOrbs][];
        for (int id = 0; id < numColOrbs; id++) colToItems[id] = new int[coverCounts[id]];
        int[] fill = new int[numColOrbs];
        for (OrbitItem it : items) {
            for (int cid : it.coveredColOrbs) {
                colToItems[cid][fill[cid]++] = it.id;
            }
        }

        int numItems = items.length;
        ExecutorService pool = Executors.newFixedThreadPool(threads);
        AtomicBoolean stop = new AtomicBoolean(false);
        AtomicReference<Solver629.Witness> found = new AtomicReference<>(null);
        AtomicInteger minUncov = new AtomicInteger(Integer.MAX_VALUE);

        List<Future<?>> futs = new ArrayList<>();
        for (int t = 0; t < threads; t++) {
            final long seed = label.hashCode() * 1000003L + c * 97L + maxN * 13L + t * 0x9E3779B97F4A7C15L;
            futs.add(pool.submit(() -> {
                SplittableRandom rng = new SplittableRandom(seed);
                boolean[] selected = new boolean[numItems];
                int[] selList = new int[maxN + 16];
                int selCount = 0;
                int curCost = 0;

                short[] cov = new short[numColOrbs];
                int[] ownerXor = new int[numColOrbs];
                long[] breakW = new long[numItems];
                int[] weight = new int[numColOrbs];
                Arrays.fill(weight, 1);
                int[] uncovList = new int[numColOrbs];
                int[] uncovPos = new int[numColOrbs];
                int uncovSize = numColOrbs;
                for (int i = 0; i < numColOrbs; i++) { uncovList[i] = i; uncovPos[i] = i; }

                // Random initial selection up to maxN
                for (int tries = 0; tries < 500 && curCost < maxN; tries++) {
                    int id = rng.nextInt(numItems);
                    if (selected[id]) continue;
                    if (curCost + items[id].cost <= maxN) {
                        selected[id] = true;
                        selList[selCount++] = id;
                        curCost += items[id].cost;
                        for (int cid : items[id].coveredColOrbs) {
                            int cv = cov[cid];
                            if (cv == 0) {
                                int pos = uncovPos[cid];
                                int last = uncovList[--uncovSize];
                                uncovList[pos] = last; uncovPos[last] = pos;
                                breakW[id] += weight[cid];
                            } else if (cv == 1) {
                                breakW[ownerXor[cid]] -= weight[cid];
                            }
                            cov[cid] = (short) (cv + 1);
                            ownerXor[cid] ^= id;
                        }
                    }
                }

                int bestU = uncovSize;
                int[] tabu = new int[numItems];
                int maxW = 1;
                int noImp = 0;

                for (int step = 1; step <= stepsPerThread; step++) {
                    if (uncovSize == 0) {
                        bestU = 0;
                        // Extract witness!
                        List<Integer> A = new ArrayList<>(), B = new ArrayList<>();
                        for (int i = 0; i < selCount; i++) {
                            OrbitItem it = items[selList[i]];
                            if (it.side == 0) for (int m : it.masks) A.add(m);
                            else for (int m : it.masks) B.add(m);
                        }
                        int[] arrA = A.stream().mapToInt(Integer::intValue).toArray();
                        int[] arrB = B.stream().mapToInt(Integer::intValue).toArray();
                        Solver629.Witness w = new Solver629.Witness(c, 4, arrA, arrB);
                        if (Solver629.verify(w) && found.compareAndSet(null, w)) stop.set(true);
                        break;
                    }
                    if (uncovSize < bestU) { bestU = uncovSize; noImp = 0; }
                    else noImp++;
                    if ((step & 1023) == 0 && stop.get()) break;

                    // Pick an uncovered coloring orbit
                    int targetCid = uncovList[rng.nextInt(uncovSize)];
                    int[] cands = colToItems[targetCid];

                    // Pick best candidate item to ADD (gain / cost) that is not selected
                    int addId = -1;
                    if (rng.nextInt(100) < 6) {
                        for (int tries = 0; tries < 10; tries++) {
                            int cand = cands[rng.nextInt(cands.length)];
                            if (!selected[cand] && items[cand].cost <= maxN) { addId = cand; break; }
                        }
                    } else {
                        double bestScore = -1.0;
                        int ties = 0;
                        for (int cand : cands) {
                            if (selected[cand] || tabu[cand] > step || items[cand].cost > maxN) continue;
                            long gain = 0;
                            for (int cid : items[cand].coveredColOrbs) {
                                if (cov[cid] == 0) gain += weight[cid];
                            }
                            double sc = (double) gain / items[cand].cost;
                            if (sc > bestScore) { bestScore = sc; addId = cand; ties = 1; }
                            else if (sc == bestScore && rng.nextInt(++ties) == 0) addId = cand;
                        }
                    }
                    if (addId == -1) {
                        // fallback: any non-selected candidate
                        for (int cand : cands) if (!selected[cand] && items[cand].cost <= maxN) { addId = cand; break; }
                    }
                    if (addId == -1) continue;

                    // Add addId
                    selected[addId] = true;
                    selList[selCount++] = addId;
                    curCost += items[addId].cost;
                    for (int cid : items[addId].coveredColOrbs) {
                        int cv = cov[cid];
                        if (cv == 0) {
                            int pos = uncovPos[cid];
                            int last = uncovList[--uncovSize];
                            uncovList[pos] = last; uncovPos[last] = pos;
                            breakW[addId] += weight[cid];
                        } else if (cv == 1) {
                            breakW[ownerXor[cid]] -= weight[cid];
                        }
                        cov[cid] = (short) (cv + 1);
                        ownerXor[cid] ^= addId;
                    }
                    tabu[addId] = step + 2 + rng.nextInt(4);

                    // Remove items with smallest (breakW / cost) until curCost <= maxN!
                    while (curCost > maxN) {
                        int remPos = -1;
                        double bestRatio = Double.MAX_VALUE;
                        int ties = 0;
                        for (int i = 0; i < selCount; i++) {
                            int id = selList[i];
                            if (id == addId) continue;
                            double ratio = (double) breakW[id] / items[id].cost;
                            if (ratio < bestRatio) { bestRatio = ratio; remPos = i; ties = 1; }
                            else if (ratio == bestRatio && rng.nextInt(++ties) == 0) remPos = i;
                        }
                        if (remPos == -1) remPos = 0;
                        int remId = selList[remPos];
                        selList[remPos] = selList[--selCount];
                        selected[remId] = false;
                        curCost -= items[remId].cost;
                        for (int cid : items[remId].coveredColOrbs) {
                            int cv = cov[cid] - 1;
                            cov[cid] = (short) cv;
                            ownerXor[cid] ^= remId;
                            if (cv == 0) {
                                uncovPos[cid] = uncovSize;
                                uncovList[uncovSize++] = cid;
                                breakW[remId] -= weight[cid];
                            } else if (cv == 1) {
                                breakW[ownerXor[cid]] += weight[cid];
                            }
                        }
                        tabu[remId] = step + 2 + rng.nextInt(5);
                    }

                    // PAWS clause weighting
                    if (uncovSize > 0 && uncovSize <= 64 && noImp > 25 && (step & 15) == 0) {
                        for (int j = 0; j < uncovSize; j++) {
                            int nw = ++weight[uncovList[j]];
                            if (nw > maxW) maxW = nw;
                        }
                        if (maxW > 256) {
                            Arrays.fill(breakW, 0L);
                            for (int cid = 0; cid < numColOrbs; cid++) {
                                if (weight[cid] > 1) weight[cid] = (weight[cid] + 1) >> 1;
                                if (cov[cid] == 1) breakW[ownerXor[cid]] += weight[cid];
                            }
                            maxW = 128;
                        }
                    }
                }
                minUncov.accumulateAndGet(bestU, Math::min);
            }));
        }
        for (Future<?> f : futs) f.get();
        pool.shutdown();
        Solver629.Witness w = found.get();
        System.out.printf("[%s] c=%d |G|=%d maxN=%d colOrbs=%d -> %s (minUncovOrbs=%d, %dms)%n",
                label, c, group.size(), maxN, numColOrbs,
                w != null ? ("FOUND TOTAL=" + w.total() + " (a=" + w.A.length + ",b=" + w.B.length + ") VERIFIED!") : "none",
                minUncov.get(), System.currentTimeMillis() - t0);
        if (w != null) {
            Files.writeString(Path.of(outPath), Solver629.toJson(w));
            System.out.println("*** BREAKTHROUGH SAVED TO " + outPath + " ***");
        }
        return w;
    }

    public static void main(String[] args) throws Exception {
        int threads = Math.min(16, Runtime.getRuntime().availableProcessors());
        String outPath = "c:\\Users\\nakam\\math\\scripts\\erdos629\\best_witness.json";

        // Sanity check: Z4 on c=11 (2x4+3) at maxN=40 should find HMT40 instantly!
        searchOrbitFDLS("sanity_Z4_c11", 11, genCyclicBlocks(11, 4, 2), 40, threads, 50000, outPath);

        // Now attack maxN=39 across diverse small groups and c=11..16!
        Object[][] configs = {
            // c=11
            {"Z3_3x3+2", 11, genCyclicBlocks(11, 3, 3)},
            {"Z4_2x4+3", 11, genCyclicBlocks(11, 4, 2)},
            {"Z5_2x5+1", 11, genCyclicBlocks(11, 5, 2)},
            {"Z2x2_2x4+3", 11, genZ2xZ2Blocks(11, 2)},
            {"S3_3x3+2", 11, genS3Blocks(11, 3)},
            {"D4_2x4+3", 11, genD4Blocks(11, 2)},
            // c=12
            {"Z3_4x3", 12, genCyclicBlocks(12, 3, 4)},
            {"Z4_3x4", 12, genCyclicBlocks(12, 4, 3)},
            {"Z2x2_3x4", 12, genZ2xZ2Blocks(12, 3)},
            {"Z5_2x5+2", 12, genCyclicBlocks(12, 5, 2)},
            {"Z6_2x6", 12, genCyclicBlocks(12, 6, 2)},
            {"S3_4x3", 12, genS3Blocks(12, 4)},
            {"D4_3x4", 12, genD4Blocks(12, 3)},
            // c=13
            {"Z3_4x3+1", 13, genCyclicBlocks(13, 3, 4)},
            {"Z4_3x4+1", 13, genCyclicBlocks(13, 4, 3)},
            {"Z6_2x6+1", 13, genCyclicBlocks(13, 6, 2)},
            // c=14
            {"Z7_2x7", 14, genCyclicBlocks(14, 7, 2)},
            {"Z6_2x6+2", 14, genCyclicBlocks(14, 6, 2)},
            {"Z4_3x4+2", 14, genCyclicBlocks(14, 4, 3)},
            // c=15
            {"Z5_3x5", 15, genCyclicBlocks(15, 5, 3)},
            {"Z7_2x7+1", 15, genCyclicBlocks(15, 7, 2)},
            {"Z3_5x3", 15, genCyclicBlocks(15, 3, 5)},
            // c=16
            {"Z8_2x8", 16, genCyclicBlocks(16, 8, 2)},
            {"Z5_3x5+1", 16, genCyclicBlocks(16, 5, 3)},
            {"Z4_4x4", 16, genCyclicBlocks(16, 4, 4)},
            {"D4_4x4", 16, genD4Blocks(16, 4)}
        };

        for (Object[] cfg : configs) {
            String name = (String) cfg[0];
            int c = (Integer) cfg[1];
            @SuppressWarnings("unchecked")
            List<int[]> grp = (List<int[]>) cfg[2];
            int steps = (c <= 13) ? 150000 : (c <= 14 ? 100000 : 60000);
            Solver629.Witness w = searchOrbitFDLS(name, c, grp, 39, threads, steps, outPath);
            if (w != null) return;
        }
    }
}
