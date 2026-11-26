import java.io.*;
import java.nio.file.*;
import java.util.*;
import java.util.concurrent.*;
import java.util.concurrent.atomic.*;

public class DeepAttack629 {

    // Enhanced FDLS with:
    // 1. Optional all-colors-active enforcement (prevents collapsing c=13..16 down to c=11..12 HMT!)
    // 2. Occasional 2-edge simultaneous ruin-and-recreate moves (escapes 1-opt local minima like HMT40-1!)
    // 3. Support for warm-start from any Witness (shrinking by 1 edge)
    static class DeepRunner {
        final int c, N, full, numCol, fixedA;
        final boolean enforceAllColors;
        final int[] edgeMask, edgeSide;
        final short[] cov;
        final int[] ownerXor;
        final long[] breakW;
        final int[] weight;
        final int[] uncovList, uncovPos;
        int uncovSize;
        final int[] colDeg;
        final SplittableRandom rng;
        final int[] tabu;
        final int[] bits;
        final int[] candM, candS;
        int bestUncov = Integer.MAX_VALUE;
        int[] bestM, bestS;

        DeepRunner(int c, int N, int fixedA, boolean enforceAllColors, long seed, int[] initA, int[] initB, int[] all4) {
            this.c = c; this.N = N; this.fixedA = fixedA;
            this.enforceAllColors = enforceAllColors;
            this.full = (1 << c) - 1;
            this.numCol = 1 << c;
            this.edgeMask = new int[N];
            this.edgeSide = new int[N];
            this.cov = new short[numCol];
            this.ownerXor = new int[numCol];
            this.breakW = new long[N];
            this.weight = new int[numCol];
            Arrays.fill(this.weight, 1);
            this.uncovList = new int[numCol];
            this.uncovPos = new int[numCol];
            this.uncovSize = numCol;
            for (int r = 0; r < numCol; r++) { uncovList[r] = r; uncovPos[r] = r; }
            this.colDeg = new int[c];
            this.rng = new SplittableRandom(seed);
            this.tabu = new int[N];
            this.bits = new int[c];
            this.candM = new int[4096];
            this.candS = new int[4096];
            this.bestM = new int[N];
            this.bestS = new int[N];

            if (initA != null && initB != null) {
                int idx = 0;
                for (int m : initA) if (idx < N) { edgeSide[idx] = 0; edgeMask[idx] = m; addEdge(idx, 0, m); idx++; }
                for (int m : initB) if (idx < N) { edgeSide[idx] = 1; edgeMask[idx] = m; addEdge(idx, 1, m); idx++; }
            } else {
                for (int i = 0; i < N; i++) {
                    int s = (fixedA >= 0) ? (i < fixedA ? 0 : 1) : (i < N / 2 ? 0 : 1);
                    int m = all4[rng.nextInt(all4.length)];
                    edgeSide[i] = s; edgeMask[i] = m; addEdge(i, s, m);
                }
            }
            recordBest();
        }

        void recordBest() {
            if (uncovSize < bestUncov) {
                bestUncov = uncovSize;
                System.arraycopy(edgeMask, 0, bestM, 0, N);
                System.arraycopy(edgeSide, 0, bestS, 0, N);
            }
        }

        void addEdge(int idx, int side, int mask) {
            for (int x = mask; x != 0; x &= x - 1) colDeg[Integer.numberOfTrailingZeros(x)]++;
            int rem = full ^ mask;
            if (side == 0) {
                for (int sub = rem; ; sub = (sub - 1) & rem) {
                    int r = mask | sub;
                    int cv = cov[r];
                    if (cv == 0) {
                        int pos = uncovPos[r];
                        int last = uncovList[--uncovSize];
                        uncovList[pos] = last; uncovPos[last] = pos;
                        breakW[idx] += weight[r];
                    } else if (cv == 1) breakW[ownerXor[r]] -= weight[r];
                    cov[r] = (short) (cv + 1); ownerXor[r] ^= idx;
                    if (sub == 0) break;
                }
            } else {
                for (int sub = rem; ; sub = (sub - 1) & rem) {
                    int r = sub;
                    int cv = cov[r];
                    if (cv == 0) {
                        int pos = uncovPos[r];
                        int last = uncovList[--uncovSize];
                        uncovList[pos] = last; uncovPos[last] = pos;
                        breakW[idx] += weight[r];
                    } else if (cv == 1) breakW[ownerXor[r]] -= weight[r];
                    cov[r] = (short) (cv + 1); ownerXor[r] ^= idx;
                    if (sub == 0) break;
                }
            }
        }

        void removeEdge(int idx, int side, int mask) {
            for (int x = mask; x != 0; x &= x - 1) colDeg[Integer.numberOfTrailingZeros(x)]--;
            int rem = full ^ mask;
            if (side == 0) {
                for (int sub = rem; ; sub = (sub - 1) & rem) {
                    int r = mask | sub;
                    int cv = cov[r] - 1;
                    cov[r] = (short) cv; ownerXor[r] ^= idx;
                    if (cv == 0) {
                        uncovPos[r] = uncovSize; uncovList[uncovSize++] = r;
                        breakW[idx] -= weight[r];
                    } else if (cv == 1) breakW[ownerXor[r]] += weight[r];
                    if (sub == 0) break;
                }
            } else {
                for (int sub = rem; ; sub = (sub - 1) & rem) {
                    int r = sub;
                    int cv = cov[r] - 1;
                    cov[r] = (short) cv; ownerXor[r] ^= idx;
                    if (cv == 0) {
                        uncovPos[r] = uncovSize; uncovList[uncovSize++] = r;
                        breakW[idx] -= weight[r];
                    } else if (cv == 1) breakW[ownerXor[r]] += weight[r];
                    if (sub == 0) break;
                }
            }
        }

        int genCands(int r, int allowedSide) {
            int cnt = 0;
            if (allowedSide == -1 || allowedSide == 0) {
                int nb = 0, x = r;
                while (x != 0) { bits[nb++] = x & -x; x &= x - 1; }
                for (int i0 = 0; i0 < nb - 3; i0++)
                    for (int i1 = i0 + 1; i1 < nb - 2; i1++)
                        for (int i2 = i1 + 1; i2 < nb - 1; i2++)
                            for (int i3 = i2 + 1; i3 < nb; i3++) {
                                candM[cnt] = bits[i0] | bits[i1] | bits[i2] | bits[i3];
                                candS[cnt++] = 0;
                            }
            }
            if (allowedSide == -1 || allowedSide == 1) {
                int nb = 0, x = full ^ r;
                while (x != 0) { bits[nb++] = x & -x; x &= x - 1; }
                for (int i0 = 0; i0 < nb - 3; i0++)
                    for (int i1 = i0 + 1; i1 < nb - 2; i1++)
                        for (int i2 = i1 + 1; i2 < nb - 1; i2++)
                            for (int i3 = i2 + 1; i3 < nb; i3++) {
                                candM[cnt] = bits[i0] | bits[i1] | bits[i2] | bits[i3];
                                candS[cnt++] = 1;
                            }
            }
            return cnt;
        }

        int pickBestCand(int rStar, int allowedSide, int oldSide, int oldMask, int lowDegMask) {
            int nCand = genCands(rStar, allowedSide);
            if (nCand == 0) return -1;
            if (rng.nextInt(100) < 5) return rng.nextInt(nCand);
            int stride = (uncovSize <= 192) ? 1 : (uncovSize / 192);
            long bestG = Long.MIN_VALUE;
            int bestCi = 0, ties = 0;
            for (int ci = 0; ci < nCand; ci++) {
                int cm = candM[ci], cs = candS[ci];
                long g = 0;
                if (cs == 0) {
                    for (int j = 0; j < uncovSize; j += stride) {
                        int r = uncovList[j];
                        if ((r & cm) == cm) g += weight[r];
                    }
                } else {
                    for (int j = 0; j < uncovSize; j += stride) {
                        int r = uncovList[j];
                        if ((r & cm) == 0) g += weight[r];
                    }
                }
                if (lowDegMask != 0 && (cm & lowDegMask) != 0) g += 80;
                if (cs == oldSide && cm == oldMask) g -= 2;
                if (g > bestG) { bestG = g; bestCi = ci; ties = 1; }
                else if (g == bestG && rng.nextInt(++ties) == 0) bestCi = ci;
            }
            return bestCi;
        }

        int pickRemIdx(int step, int exclude) {
            if (rng.nextInt(100) < 10) {
                int idx = rng.nextInt(N);
                return idx == exclude ? (idx + 1) % N : idx;
            }
            long bestB = Long.MAX_VALUE;
            int bestI = -1, ties = 0;
            for (int i = 0; i < N; i++) {
                if (i == exclude || tabu[i] > step) continue;
                long bw = breakW[i];
                if (bw < bestB) { bestB = bw; bestI = i; ties = 1; }
                else if (bw == bestB && rng.nextInt(++ties) == 0) bestI = i;
            }
            if (bestI == -1) {
                bestI = rng.nextInt(N);
                if (bestI == exclude) bestI = (bestI + 1) % N;
            }
            return bestI;
        }

        Solver629.Witness extractWitness() {
            int ca = 0, cb = 0;
            for (int i = 0; i < N; i++) if (edgeSide[i] == 0) ca++; else cb++;
            int[] A = new int[ca], B = new int[cb];
            int ia = 0, ib = 0;
            for (int i = 0; i < N; i++) if (edgeSide[i] == 0) A[ia++] = edgeMask[i]; else B[ib++] = edgeMask[i];
            return new Solver629.Witness(c, 4, A, B);
        }

        int activeColors() {
            int act = 0;
            for (int i = 0; i < c; i++) if (colDeg[i] > 0) act++;
            return act;
        }

        Solver629.Witness run(int maxSteps, AtomicBoolean stopFlag) {
            int noImp = 0, maxW = 1;
            for (int step = 1; step <= maxSteps; step++) {
                if (uncovSize == 0) { recordBest(); return extractWitness(); }
                if (uncovSize < bestUncov) { recordBest(); noImp = 0; }
                else noImp++;
                if ((step & 1023) == 0 && stopFlag.get()) return null;

                int lowDegMask = 0;
                if (enforceAllColors) {
                    for (int col = 0; col < c; col++) if (colDeg[col] <= 1) lowDegMask |= (1 << col);
                }

                // Every 10th step (or when stuck): do a 2-EDGE simultaneous ruin-and-recreate move!
                if ((step % 10) == 0 || (noImp > 200 && (step & 3) == 0)) {
                    int i1 = pickRemIdx(step, -1);
                    int s1 = edgeSide[i1], m1 = edgeMask[i1];
                    removeEdge(i1, s1, m1);
                    int i2 = pickRemIdx(step, i1);
                    int s2 = edgeSide[i2], m2 = edgeMask[i2];
                    removeEdge(i2, s2, m2);

                    // Re-insert i1 targeting uncovered
                    int r1 = uncovList[rng.nextInt(uncovSize)];
                    int ci1 = pickBestCand(r1, fixedA >= 0 ? s1 : -1, s1, m1, lowDegMask);
                    int ns1 = ci1 >= 0 ? candS[ci1] : s1;
                    int nm1 = ci1 >= 0 ? candM[ci1] : m1;
                    edgeSide[i1] = ns1; edgeMask[i1] = nm1;
                    addEdge(i1, ns1, nm1);

                    // Re-insert i2 targeting uncovered
                    if (uncovSize > 0) {
                        int r2 = uncovList[rng.nextInt(uncovSize)];
                        int ci2 = pickBestCand(r2, fixedA >= 0 ? s2 : -1, s2, m2, lowDegMask);
                        int ns2 = ci2 >= 0 ? candS[ci2] : s2;
                        int nm2 = ci2 >= 0 ? candM[ci2] : m2;
                        edgeSide[i2] = ns2; edgeMask[i2] = nm2;
                        addEdge(i2, ns2, nm2);
                    } else {
                        edgeSide[i2] = s2; edgeMask[i2] = m2;
                        addEdge(i2, s2, m2);
                    }
                    tabu[i1] = step + 2 + rng.nextInt(4);
                    tabu[i2] = step + 2 + rng.nextInt(4);
                } else {
                    int idx = pickRemIdx(step, -1);
                    int oldS = edgeSide[idx], oldM = edgeMask[idx];
                    removeEdge(idx, oldS, oldM);
                    int rStar = uncovList[rng.nextInt(uncovSize)];
                    int ci = pickBestCand(rStar, fixedA >= 0 ? oldS : -1, oldS, oldM, lowDegMask);
                    int ns = ci >= 0 ? candS[ci] : oldS;
                    int nm = ci >= 0 ? candM[ci] : oldM;
                    edgeSide[idx] = ns; edgeMask[idx] = nm;
                    addEdge(idx, ns, nm);
                    tabu[idx] = step + 2 + rng.nextInt(5);
                }

                // PAWS weighting
                if (uncovSize > 0 && uncovSize <= 256 && noImp > 30 && (step & 15) == 0) {
                    for (int j = 0; j < uncovSize; j++) {
                        int nw = ++weight[uncovList[j]];
                        if (nw > maxW) maxW = nw;
                    }
                    if (maxW > 256) {
                        Arrays.fill(breakW, 0L);
                        for (int r = 0; r < numCol; r++) {
                            if (weight[r] > 1) weight[r] = (weight[r] + 1) >> 1;
                            if (cov[r] == 1) breakW[ownerXor[r]] += weight[r];
                        }
                        maxW = 128;
                    }
                }
            }
            return uncovSize == 0 ? extractWitness() : null;
        }
    }

    static Solver629.Witness search(String label, int c, int N, int fixedA, boolean enforceAll,
                                    int threads, int steps, Solver629.Witness warmSeed, long baseSeed) throws Exception {
        int[] all4 = Solver629.generateAllKSets(c, 4);
        ExecutorService pool = Executors.newFixedThreadPool(threads);
        AtomicBoolean stop = new AtomicBoolean(false);
        AtomicReference<Solver629.Witness> found = new AtomicReference<>(null);
        AtomicInteger minUncov = new AtomicInteger(Integer.MAX_VALUE);
        List<Future<?>> futs = new ArrayList<>();
        for (int t = 0; t < threads; t++) {
            final long seed = baseSeed + t * 0x9E3779B97F4A7C15L;
            futs.add(pool.submit(() -> {
                int[] initA = null, initB = null;
                if (warmSeed != null) {
                    SplittableRandom r = new SplittableRandom(seed ^ 999L);
                    List<Integer> al = new ArrayList<>(), bl = new ArrayList<>();
                    for (int m : warmSeed.A) al.add(m);
                    for (int m : warmSeed.B) bl.add(m);
                    int drop = (al.size() + bl.size()) - N;
                    for (int d = 0; d < drop; d++) {
                        int p = r.nextInt(al.size() + bl.size());
                        if (p < al.size()) al.remove(p); else bl.remove(p - al.size());
                    }
                    initA = al.stream().mapToInt(Integer::intValue).toArray();
                    initB = bl.stream().mapToInt(Integer::intValue).toArray();
                }
                DeepRunner dr = new DeepRunner(c, N, fixedA, enforceAll, seed, initA, initB, all4);
                Solver629.Witness w = dr.run(steps, stop);
                minUncov.accumulateAndGet(dr.bestUncov, Math::min);
                if (w != null && Solver629.verify(w)) {
                    if (found.compareAndSet(null, w)) stop.set(true);
                }
            }));
        }
        for (Future<?> f : futs) f.get();
        pool.shutdown();
        Solver629.Witness w = found.get();
        System.out.printf("[%s] c=%d N=%d fixedA=%d enf=%b -> %s (minUncov=%d)%n",
                label, c, N, fixedA, enforceAll,
                w != null ? ("FOUND a=" + w.A.length + " b=" + w.B.length + " usedColors=" + usedColors(w) + " VERIFIED") : "none",
                minUncov.get());
        return w;
    }

    static int usedColors(Solver629.Witness w) {
        int u = 0;
        for (int m : w.A) u |= m;
        for (int m : w.B) u |= m;
        return Integer.bitCount(u);
    }

    public static void main(String[] args) throws Exception {
        int threads = Math.min(16, Runtime.getRuntime().availableProcessors());
        String outPath = "c:\\Users\\nakam\\math\\scripts\\erdos629\\best_witness.json";

        // Part 1: Map exact N=40 frontier across fixedA = 12..20 on c=12, 13!
        System.out.println("=== Part 1: Map N=40 (a,b) frontier on c=12 ===");
        for (int a = 14; a <= 20; a++) {
            Solver629.Witness w = search("front40", 12, 40, a, false, threads, 150000, null, 10000L + a);
            if (w != null && a != 16 && a != 20) {
                String p = "c:\\Users\\nakam\\math\\scripts\\erdos629\\witness_c12_a" + w.A.length + "_b" + w.B.length + ".json";
                Files.writeString(Path.of(p), Solver629.toJson(w));
                System.out.println("  NEW N=40 SPLIT SAVED: " + p);
            }
        }

        // Part 2: All-colors-active unconstrained N=39 search on c=13, 14, 15, 16!
        System.out.println("=== Part 2: All-colors-active N=39 on c=13, 14, 15 ===");
        for (int c : new int[]{13, 14, 15}) {
            int steps = (c == 13) ? 250000 : (c == 14 ? 150000 : 80000);
            Solver629.Witness w = search("allcol39_free", c, 39, -1, true, threads, steps, null, 20000L + c);
            if (w != null) { Files.writeString(Path.of(outPath), Solver629.toJson(w)); return; }
            for (int a : new int[]{13, 15, 17, 19}) {
                w = search("allcol39_split", c, 39, a, true, threads, steps / 2, null, 30000L * c + a);
                if (w != null) { Files.writeString(Path.of(outPath), Solver629.toJson(w)); return; }
            }
        }

        // Part 3: Iterative Compression (42 -> 41 -> 40 -> 39) on c=12, 13, 14 with all colors enforced!
        System.out.println("=== Part 3: Iterative Compression 42 -> 39 (all colors enforced) ===");
        for (int c : new int[]{12, 13, 14}) {
            int steps = (c == 12) ? 200000 : (c == 13 ? 150000 : 100000);
            Solver629.Witness cur = search("comp42", c, 42, -1, true, threads, steps, null, 40000L + c);
            if (cur == null) continue;
            for (int target = 41; target >= 39; target--) {
                cur = search("comp" + target, c, target, -1, true, threads, steps, cur, 50000L * c + target);
                if (cur == null) break;
                if (target <= 39) {
                    Files.writeString(Path.of(outPath), Solver629.toJson(cur));
                    System.out.println("*** BREAKTHROUGH VIA COMPRESSION! SAVED! ***");
                    return;
                }
            }
        }
    }
}
