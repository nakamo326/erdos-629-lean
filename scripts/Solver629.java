import java.io.*;
import java.nio.file.*;
import java.util.*;
import java.util.concurrent.*;
import java.util.concurrent.atomic.*;

public class Solver629 {

    static class Witness {
        final int c, k;
        final int[] A, B;
        Witness(int c, int k, int[] A, int[] B) {
            this.c = c; this.k = k;
            this.A = A.clone(); this.B = B.clone();
            Arrays.sort(this.A);
            Arrays.sort(this.B);
        }
        int total() { return A.length + B.length; }
    }

    // 100% exhaustive verification over ALL 2^c colorings
    static boolean verify(Witness w) {
        int c = w.c, k = w.k;
        int full = (1 << c) - 1;
        for (int a : w.A) {
            if (Integer.bitCount(a) != k || (a & ~full) != 0) return false;
        }
        for (int b : w.B) {
            if (Integer.bitCount(b) != k || (b & ~full) != 0) return false;
        }
        int totalColorings = 1 << c;
        for (int R = 0; R < totalColorings; R++) {
            boolean ok = false;
            for (int a : w.A) {
                if ((R & a) == a) { ok = true; break; }
            }
            if (!ok) {
                int Bmask = full ^ R;
                for (int b : w.B) {
                    if ((Bmask & b) == b) { ok = true; break; }
                }
            }
            if (!ok) return false;
        }
        return true;
    }

    static String maskToList(int mask, int c) {
        StringBuilder sb = new StringBuilder("[");
        boolean first = true;
        for (int i = 0; i < c; i++) {
            if (((mask >> i) & 1) != 0) {
                if (!first) sb.append(", ");
                sb.append(i);
                first = false;
            }
        }
        sb.append("]");
        return sb.toString();
    }

    static String toJson(Witness w) {
        StringBuilder sb = new StringBuilder();
        sb.append("{\n");
        sb.append("  \"problem\": \"Erdos 629\",\n");
        sb.append("  \"k\": ").append(w.k).append(",\n");
        sb.append("  \"c\": ").append(w.c).append(",\n");
        sb.append("  \"a\": ").append(w.A.length).append(",\n");
        sb.append("  \"b\": ").append(w.B.length).append(",\n");
        sb.append("  \"total\": ").append(w.total()).append(",\n");
        sb.append("  \"verified_all_2_to_c\": true,\n");
        sb.append("  \"A\": [\n");
        for (int i = 0; i < w.A.length; i++) {
            sb.append("    ").append(maskToList(w.A[i], w.c));
            if (i + 1 < w.A.length) sb.append(",");
            sb.append("\n");
        }
        sb.append("  ],\n");
        sb.append("  \"B\": [\n");
        for (int i = 0; i < w.B.length; i++) {
            sb.append("    ").append(maskToList(w.B[i], w.c));
            if (i + 1 < w.B.length) sb.append(",");
            sb.append("\n");
        }
        sb.append("  ]\n");
        sb.append("}\n");
        return sb.toString();
    }

    static int[] generateAllKSets(int c, int k) {
        List<Integer> list = new ArrayList<>();
        genRec(0, c, k, 0, list);
        int[] arr = new int[list.size()];
        for (int i = 0; i < arr.length; i++) arr[i] = list.get(i);
        return arr;
    }

    static void genRec(int start, int c, int rem, int mask, List<Integer> out) {
        if (rem == 0) { out.add(mask); return; }
        for (int i = start; i <= c - rem; i++) {
            genRec(i + 1, c, rem - 1, mask | (1 << i), out);
        }
    }

    // Focused Dynamic Local Search (WalkSAT + Clause Weighting + XOR Unique-Owner Tracking)
    static class FDLS {
        final int c, k, N, full, numColorings;
        final int[] allKSets;
        final int[] edgeMask;
        final int[] edgeSide; // 0 = A (subset of R), 1 = B (subset of full^R)
        final short[] cov;
        final int[] ownerXor;
        final long[] breakW;
        final int[] weight;
        final int[] uncovList;
        final int[] uncovPos;
        int uncovSize;
        final SplittableRandom rng;
        final boolean fixedSplit;
        final int fixedA;
        final int[] tabuUntil;
        final int[] bitsBuf;
        final int[] candMasks;
        final int[] candSides;

        FDLS(int c, int k, int N, int fixedA, long seed, int[] allKSets) {
            this.c = c;
            this.k = k;
            this.N = N;
            this.fixedSplit = (fixedA >= 0);
            this.fixedA = fixedA;
            this.full = (1 << c) - 1;
            this.numColorings = 1 << c;
            this.allKSets = allKSets;
            this.edgeMask = new int[N];
            this.edgeSide = new int[N];
            this.cov = new short[numColorings];
            this.ownerXor = new int[numColorings];
            this.breakW = new long[N];
            this.weight = new int[numColorings];
            Arrays.fill(this.weight, 1);
            this.uncovList = new int[numColorings];
            this.uncovPos = new int[numColorings];
            this.uncovSize = numColorings;
            for (int r = 0; r < numColorings; r++) {
                uncovList[r] = r;
                uncovPos[r] = r;
            }
            this.rng = new SplittableRandom(seed);
            this.tabuUntil = new int[N];
            this.bitsBuf = new int[c];
            this.candMasks = new int[4096];
            this.candSides = new int[4096];

            // Initialize edges randomly (without exact duplicates on same side)
            for (int i = 0; i < N; i++) {
                int side = fixedSplit ? (i < fixedA ? 0 : 1) : (i < N / 2 ? 0 : 1);
                int mask = allKSets[rng.nextInt(allKSets.length)];
                edgeSide[i] = side;
                edgeMask[i] = mask;
                addEdgeCoverage(i, side, mask);
            }
        }

        void addUncov(int r) {
            uncovPos[r] = uncovSize;
            uncovList[uncovSize++] = r;
        }

        void removeUncov(int r) {
            int pos = uncovPos[r];
            int last = uncovList[--uncovSize];
            uncovList[pos] = last;
            uncovPos[last] = pos;
        }

        void addEdgeCoverage(int idx, int side, int mask) {
            int rem = full ^ mask;
            if (side == 0) {
                for (int sub = rem; ; sub = (sub - 1) & rem) {
                    int r = mask | sub;
                    int cv = cov[r];
                    if (cv == 0) {
                        removeUncov(r);
                        breakW[idx] += weight[r];
                    } else if (cv == 1) {
                        breakW[ownerXor[r]] -= weight[r];
                    }
                    cov[r] = (short) (cv + 1);
                    ownerXor[r] ^= idx;
                    if (sub == 0) break;
                }
            } else {
                for (int sub = rem; ; sub = (sub - 1) & rem) {
                    int r = sub;
                    int cv = cov[r];
                    if (cv == 0) {
                        removeUncov(r);
                        breakW[idx] += weight[r];
                    } else if (cv == 1) {
                        breakW[ownerXor[r]] -= weight[r];
                    }
                    cov[r] = (short) (cv + 1);
                    ownerXor[r] ^= idx;
                    if (sub == 0) break;
                }
            }
        }

        void removeEdgeCoverage(int idx, int side, int mask) {
            int rem = full ^ mask;
            if (side == 0) {
                for (int sub = rem; ; sub = (sub - 1) & rem) {
                    int r = mask | sub;
                    int cv = cov[r] - 1;
                    cov[r] = (short) cv;
                    ownerXor[r] ^= idx;
                    if (cv == 0) {
                        addUncov(r);
                        breakW[idx] -= weight[r];
                    } else if (cv == 1) {
                        breakW[ownerXor[r]] += weight[r];
                    }
                    if (sub == 0) break;
                }
            } else {
                for (int sub = rem; ; sub = (sub - 1) & rem) {
                    int r = sub;
                    int cv = cov[r] - 1;
                    cov[r] = (short) cv;
                    ownerXor[r] ^= idx;
                    if (cv == 0) {
                        addUncov(r);
                        breakW[idx] -= weight[r];
                    } else if (cv == 1) {
                        breakW[ownerXor[r]] += weight[r];
                    }
                    if (sub == 0) break;
                }
            }
        }

        void smoothWeights() {
            Arrays.fill(breakW, 0L);
            for (int r = 0; r < numColorings; r++) {
                int w = weight[r];
                if (w > 1) {
                    w = (w + 1) >> 1;
                    weight[r] = w;
                }
                if (cov[r] == 1) {
                    breakW[ownerXor[r]] += w;
                }
            }
        }

        int genCandidatesForColoring(int r, int allowedSide) {
            int count = 0;
            if (allowedSide == -1 || allowedSide == 0) {
                int m = extractBits(r);
                if (m >= k) {
                    count = appendKSubsets(m, 0, count);
                }
            }
            if (allowedSide == -1 || allowedSide == 1) {
                int m = extractBits(full ^ r);
                if (m >= k) {
                    count = appendKSubsets(m, 1, count);
                }
            }
            return count;
        }

        int extractBits(int mask) {
            int m = 0;
            int x = mask;
            while (x != 0) {
                int b = Integer.numberOfTrailingZeros(x);
                bitsBuf[m++] = 1 << b;
                x &= x - 1;
            }
            return m;
        }

        int appendKSubsets(int m, int side, int count) {
            if (k == 4) {
                for (int i0 = 0; i0 < m - 3; i0++) {
                    int b0 = bitsBuf[i0];
                    for (int i1 = i0 + 1; i1 < m - 2; i1++) {
                        int b1 = b0 | bitsBuf[i1];
                        for (int i2 = i1 + 1; i2 < m - 1; i2++) {
                            int b2 = b1 | bitsBuf[i2];
                            for (int i3 = i2 + 1; i3 < m; i3++) {
                                candMasks[count] = b2 | bitsBuf[i3];
                                candSides[count] = side;
                                count++;
                            }
                        }
                    }
                }
            } else if (k == 3) {
                for (int i0 = 0; i0 < m - 2; i0++) {
                    int b0 = bitsBuf[i0];
                    for (int i1 = i0 + 1; i1 < m - 1; i1++) {
                        int b1 = b0 | bitsBuf[i1];
                        for (int i2 = i1 + 1; i2 < m; i2++) {
                            candMasks[count] = b1 | bitsBuf[i2];
                            candSides[count] = side;
                            count++;
                        }
                    }
                }
            } else if (k == 2) {
                for (int i0 = 0; i0 < m - 1; i0++) {
                    int b0 = bitsBuf[i0];
                    for (int i1 = i0 + 1; i1 < m; i1++) {
                        candMasks[count] = b0 | bitsBuf[i1];
                        candSides[count] = side;
                        count++;
                    }
                }
            }
            return count;
        }

        Witness extractWitness() {
            int ca = 0, cb = 0;
            for (int i = 0; i < N; i++) {
                if (edgeSide[i] == 0) ca++; else cb++;
            }
            int[] A = new int[ca];
            int[] B = new int[cb];
            int ia = 0, ib = 0;
            for (int i = 0; i < N; i++) {
                if (edgeSide[i] == 0) A[ia++] = edgeMask[i];
                else B[ib++] = edgeMask[i];
            }
            return new Witness(c, k, A, B);
        }

        int bestUncovSeen = Integer.MAX_VALUE;

        Witness run(int maxSteps, AtomicBoolean stopFlag) {
            int noImprove = 0;
            int maxWeightSeen = 1;
            for (int step = 1; step <= maxSteps; step++) {
                if (uncovSize == 0) {
                    bestUncovSeen = 0;
                    return extractWitness();
                }
                if (uncovSize < bestUncovSeen) {
                    bestUncovSeen = uncovSize;
                    noImprove = 0;
                } else {
                    noImprove++;
                }
                if ((step & 1023) == 0 && stopFlag.get()) return null;

                // 1. Choose an edge to replace: smallest breakW among non-tabu (or slight randomization)
                int removeIdx = -1;
                if (rng.nextInt(100) < 8) {
                    removeIdx = rng.nextInt(N);
                } else {
                    long bestB = Long.MAX_VALUE;
                    int ties = 0;
                    for (int i = 0; i < N; i++) {
                        if (tabuUntil[i] > step) continue;
                        long bw = breakW[i];
                        if (bw < bestB) {
                            bestB = bw;
                            removeIdx = i;
                            ties = 1;
                        } else if (bw == bestB) {
                            ties++;
                            if (rng.nextInt(ties) == 0) removeIdx = i;
                        }
                    }
                    if (removeIdx == -1) removeIdx = rng.nextInt(N);
                }

                int oldSide = edgeSide[removeIdx];
                int oldMask = edgeMask[removeIdx];
                long oldTotalUncovW = 0;
                // Only need relative gain of candidates after removing old edge
                removeEdgeCoverage(removeIdx, oldSide, oldMask);

                // 2. Pick a target uncovered coloring R*
                int targetR;
                if (uncovSize <= 32) {
                    // Pick weighted by weight[r] (or highest weight with noise)
                    long sumW = 0;
                    for (int j = 0; j < uncovSize; j++) sumW += weight[uncovList[j]];
                    long pick = rng.nextLong(sumW);
                    targetR = uncovList[0];
                    for (int j = 0; j < uncovSize; j++) {
                        pick -= weight[uncovList[j]];
                        if (pick < 0) { targetR = uncovList[j]; break; }
                    }
                } else {
                    targetR = uncovList[rng.nextInt(uncovSize)];
                }

                // 3. Generate candidate k-sets covering targetR
                int allowedSide = fixedSplit ? oldSide : -1;
                int nCand = genCandidatesForColoring(targetR, allowedSide);

                int chosenSide = oldSide;
                int chosenMask = oldMask;
                if (nCand > 0) {
                    if (rng.nextInt(100) < 4) {
                        int pick = rng.nextInt(nCand);
                        chosenSide = candSides[pick];
                        chosenMask = candMasks[pick];
                    } else {
                        // Evaluate candidates against uncovered list (sample if very large)
                        int evalLimit = Math.min(uncovSize, 192);
                        int stride = (uncovSize <= evalLimit) ? 1 : (uncovSize / evalLimit);
                        long bestGain = -1;
                        int ties = 0;
                        int bestIdx = 0;
                        for (int ci = 0; ci < nCand; ci++) {
                            int cm = candMasks[ci];
                            int cs = candSides[ci];
                            // Small penalty for re-picking exact same edge
                            long gain = 0;
                            if (cs == 0) {
                                for (int j = 0; j < uncovSize; j += stride) {
                                    int r = uncovList[j];
                                    if ((r & cm) == cm) gain += weight[r];
                                }
                            } else {
                                for (int j = 0; j < uncovSize; j += stride) {
                                    int r = uncovList[j];
                                    if ((r & cm) == 0) gain += weight[r];
                                }
                            }
                            if (cs == oldSide && cm == oldMask) gain -= 1;
                            if (gain > bestGain) {
                                bestGain = gain;
                                bestIdx = ci;
                                ties = 1;
                            } else if (gain == bestGain) {
                                ties++;
                                if (rng.nextInt(ties) == 0) bestIdx = ci;
                            }
                        }
                        chosenSide = candSides[bestIdx];
                        chosenMask = candMasks[bestIdx];
                    }
                }

                edgeSide[removeIdx] = chosenSide;
                edgeMask[removeIdx] = chosenMask;
                addEdgeCoverage(removeIdx, chosenSide, chosenMask);
                tabuUntil[removeIdx] = step + 2 + rng.nextInt(5);

                // 4. Dynamic clause weighting (PAWS-style) when stuck
                if (uncovSize > 0 && uncovSize <= 64 && (noImprove > 40 && (step & 15) == 0)) {
                    for (int j = 0; j < uncovSize; j++) {
                        int r = uncovList[j];
                        int nw = ++weight[r];
                        if (nw > maxWeightSeen) maxWeightSeen = nw;
                    }
                    if (maxWeightSeen > 256) {
                        smoothWeights();
                        maxWeightSeen = 128;
                    }
                }
            }
            if (uncovSize == 0) return extractWitness();
            return null;
        }
    }

    static Witness searchParallel(int c, int k, int N, int fixedA, int threads, int stepsPerThread, long baseSeed) throws Exception {
        int[] allKSets = generateAllKSets(c, k);
        ExecutorService pool = Executors.newFixedThreadPool(threads);
        AtomicBoolean stop = new AtomicBoolean(false);
        AtomicReference<Witness> found = new AtomicReference<>(null);
        AtomicInteger minUncov = new AtomicInteger(Integer.MAX_VALUE);
        List<Future<?>> futures = new ArrayList<>();
        for (int t = 0; t < threads; t++) {
            final long seed = baseSeed + t * 0x9E3779B97F4A7C15L;
            futures.add(pool.submit(() -> {
                FDLS solver = new FDLS(c, k, N, fixedA, seed, allKSets);
                Witness w = solver.run(stepsPerThread, stop);
                minUncov.accumulateAndGet(solver.bestUncovSeen, Math::min);
                if (w != null && verify(w)) {
                    if (found.compareAndSet(null, w)) {
                        stop.set(true);
                    }
                }
            }));
        }
        for (Future<?> f : futures) f.get();
        pool.shutdown();
        Witness w = found.get();
        System.out.printf("k=%d c=%d N=%d (fixedA=%d): %s (minUncov=%d)%n",
                k, c, N, fixedA,
                w != null ? ("FOUND a=" + w.A.length + " b=" + w.B.length + " VERIFIED") : "none",
                minUncov.get());
        return w;
    }

    public static void main(String[] args) throws Exception {
        String mode = args.length > 0 ? args[0] : "sanity";
        int threads = Math.min(16, Runtime.getRuntime().availableProcessors());
        System.out.println("Solver629 mode=" + mode + " threads=" + threads);

        if (mode.equals("sanity")) {
            // Sanity check k=2 -> N=6, k=3 -> N=14
            Witness w2a = searchParallel(3, 2, 6, -1, 4, 20000, 101L);
            Witness w2b = searchParallel(4, 2, 6, 2, 4, 20000, 202L);
            Witness w3a = searchParallel(7, 3, 14, -1, 8, 50000, 303L);
            Witness w3b = searchParallel(8, 3, 14, -1, 8, 50000, 404L);
            Witness w3c = searchParallel(9, 3, 14, -1, 8, 50000, 505L);
            // Also check k=3 N=13 fails (since n(3)=14)
            searchParallel(7, 3, 13, -1, 4, 30000, 606L);
            searchParallel(8, 3, 13, -1, 4, 30000, 707L);
        } else if (mode.equals("sweep4")) {
            int targetN = args.length > 1 ? Integer.parseInt(args[1]) : 39;
            int steps = args.length > 2 ? Integer.parseInt(args[2]) : 400000;
            String outPath = args.length > 3 ? args[3] : "c:\\Users\\nakam\\math\\scripts\\erdos629\\best_witness.json";
            int bestTotal = Integer.MAX_VALUE;
            int[] cs = {11, 12, 13, 14, 15};
            for (int c : cs) {
                Witness w = searchParallel(c, 4, targetN, -1, threads, steps, 1000L * c + targetN * 37L);
                if (w != null && w.total() < bestTotal) {
                    bestTotal = w.total();
                    Files.writeString(Path.of(outPath), toJson(w));
                    System.out.println("SAVED VERIFIED WITNESS to " + outPath + " total=" + bestTotal);
                }
            }
        } else if (mode.equals("single")) {
            int c = Integer.parseInt(args[1]);
            int k = Integer.parseInt(args[2]);
            int N = Integer.parseInt(args[3]);
            int fixedA = Integer.parseInt(args[4]);
            int steps = Integer.parseInt(args[5]);
            long seed = args.length > 6 ? Long.parseLong(args[6]) : System.nanoTime();
            String outPath = args.length > 7 ? args[7] : "";
            Witness w = searchParallel(c, k, N, fixedA, threads, steps, seed);
            if (w != null && !outPath.isEmpty()) {
                Files.writeString(Path.of(outPath), toJson(w));
                System.out.println("SAVED VERIFIED WITNESS to " + outPath + " total=" + w.total());
            }
        }
    }
}
