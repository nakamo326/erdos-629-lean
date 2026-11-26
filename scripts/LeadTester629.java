import java.io.*;
import java.nio.file.*;
import java.util.*;
import java.util.concurrent.*;
import java.util.concurrent.atomic.*;

public class LeadTester629 {

    // Find a symmetric (A = B = H) 4-uniform hypergraph without Property B of size m on c colors
    static int[] findPropertyBHypergraph(int c, int m, int threads, int stepsPerThread) throws Exception {
        int[] all4 = Solver629.generateAllKSets(c, 4);
        int full = (1 << c) - 1;
        int numCol = 1 << c;
        // Under A=B, coloring R and full^R are equivalent! Only track R < (1 << (c-1))!
        int half = 1 << (c - 1);

        ExecutorService pool = Executors.newFixedThreadPool(threads);
        AtomicBoolean stop = new AtomicBoolean(false);
        AtomicReference<int[]> found = new AtomicReference<>(null);
        AtomicInteger minUncov = new AtomicInteger(Integer.MAX_VALUE);

        List<Future<?>> futs = new ArrayList<>();
        for (int t = 0; t < threads; t++) {
            final long seed = 77777L * c + 131L * m + t * 0x9E3779B97F4A7C15L;
            futs.add(pool.submit(() -> {
                SplittableRandom rng = new SplittableRandom(seed);
                int[] H = new int[m];
                short[] cov = new short[half];
                int[] ownerXor = new int[half];
                long[] breakW = new long[m];
                int[] weight = new int[half];
                Arrays.fill(weight, 1);
                int[] uncovList = new int[half];
                int[] uncovPos = new int[half];
                int uncovSize = half;
                for (int r = 0; r < half; r++) { uncovList[r] = r; uncovPos[r] = r; }

                // Helper lambdas via local methods not available; inline cleanly
                for (int i = 0; i < m; i++) {
                    H[i] = all4[rng.nextInt(all4.length)];
                    int mask = H[i];
                    int rem = full ^ mask;
                    // Cover all r < half where (r & mask) == mask OR (r & mask) == 0
                    for (int sub = rem; ; sub = (sub - 1) & rem) {
                        int r1 = mask | sub;
                        if (r1 < half) {
                            int cv = cov[r1];
                            if (cv == 0) {
                                int pos = uncovPos[r1];
                                int last = uncovList[--uncovSize];
                                uncovList[pos] = last; uncovPos[last] = pos;
                                breakW[i] += weight[r1];
                            } else if (cv == 1) breakW[ownerXor[r1]] -= weight[r1];
                            cov[r1] = (short)(cv + 1);
                            ownerXor[r1] ^= i;
                        }
                        int r2 = sub;
                        if (r2 < half) {
                            int cv = cov[r2];
                            if (cv == 0) {
                                int pos = uncovPos[r2];
                                int last = uncovList[--uncovSize];
                                uncovList[pos] = last; uncovPos[last] = pos;
                                breakW[i] += weight[r2];
                            } else if (cv == 1) breakW[ownerXor[r2]] -= weight[r2];
                            cov[r2] = (short)(cv + 1);
                            ownerXor[r2] ^= i;
                        }
                        if (sub == 0) break;
                    }
                }

                int bestU = uncovSize;
                int[] tabu = new int[m];
                int[] bits = new int[c];
                int[] cands = new int[2048];
                int maxW = 1;

                for (int step = 1; step <= stepsPerThread; step++) {
                    if (uncovSize == 0) {
                        bestU = 0;
                        if (found.compareAndSet(null, H.clone())) stop.set(true);
                        break;
                    }
                    if (uncovSize < bestU) bestU = uncovSize;
                    if ((step & 1023) == 0 && stop.get()) break;

                    // Pick edge to remove
                    int remIdx = -1;
                    if (rng.nextInt(100) < 8) remIdx = rng.nextInt(m);
                    else {
                        long bestB = Long.MAX_VALUE; int ties = 0;
                        for (int i = 0; i < m; i++) {
                            if (tabu[i] > step) continue;
                            if (breakW[i] < bestB) { bestB = breakW[i]; remIdx = i; ties = 1; }
                            else if (breakW[i] == bestB && rng.nextInt(++ties) == 0) remIdx = i;
                        }
                        if (remIdx == -1) remIdx = rng.nextInt(m);
                    }

                    int oldMask = H[remIdx];
                    int rem = full ^ oldMask;
                    for (int sub = rem; ; sub = (sub - 1) & rem) {
                        int r1 = oldMask | sub;
                        if (r1 < half) {
                            int cv = cov[r1] - 1;
                            cov[r1] = (short) cv; ownerXor[r1] ^= remIdx;
                            if (cv == 0) {
                                uncovPos[r1] = uncovSize; uncovList[uncovSize++] = r1;
                                breakW[remIdx] -= weight[r1];
                            } else if (cv == 1) breakW[ownerXor[r1]] += weight[r1];
                        }
                        int r2 = sub;
                        if (r2 < half) {
                            int cv = cov[r2] - 1;
                            cov[r2] = (short) cv; ownerXor[r2] ^= remIdx;
                            if (cv == 0) {
                                uncovPos[r2] = uncovSize; uncovList[uncovSize++] = r2;
                                breakW[remIdx] -= weight[r2];
                            } else if (cv == 1) breakW[ownerXor[r2]] += weight[r2];
                        }
                        if (sub == 0) break;
                    }

                    // Pick target uncovered coloring
                    int rStar = uncovList[rng.nextInt(uncovSize)];
                    int nCand = 0;
                    // 4-subsets of rStar AND 4-subsets of full^rStar
                    for (int side = 0; side < 2; side++) {
                        int msk = (side == 0) ? rStar : (full ^ rStar);
                        int nb = 0, x = msk;
                        while (x != 0) { bits[nb++] = x & -x; x &= x - 1; }
                        for (int i0 = 0; i0 < nb - 3; i0++)
                            for (int i1 = i0 + 1; i1 < nb - 2; i1++)
                                for (int i2 = i1 + 1; i2 < nb - 1; i2++)
                                    for (int i3 = i2 + 1; i3 < nb; i3++)
                                        cands[nCand++] = bits[i0] | bits[i1] | bits[i2] | bits[i3];
                    }

                    int newMask = oldMask;
                    if (nCand > 0) {
                        if (rng.nextInt(100) < 5) newMask = cands[rng.nextInt(nCand)];
                        else {
                            long bestG = -1; int ties = 0;
                            int stride = (uncovSize <= 128) ? 1 : (uncovSize / 128);
                            for (int ci = 0; ci < nCand; ci++) {
                                int cm = cands[ci];
                                long g = 0;
                                for (int j = 0; j < uncovSize; j += stride) {
                                    int r = uncovList[j];
                                    if ((r & cm) == cm || (r & cm) == 0) g += weight[r];
                                }
                                if (cm == oldMask) g--;
                                if (g > bestG) { bestG = g; newMask = cm; ties = 1; }
                                else if (g == bestG && rng.nextInt(++ties) == 0) newMask = cm;
                            }
                        }
                    }

                    H[remIdx] = newMask;
                    rem = full ^ newMask;
                    for (int sub = rem; ; sub = (sub - 1) & rem) {
                        int r1 = newMask | sub;
                        if (r1 < half) {
                            int cv = cov[r1];
                            if (cv == 0) {
                                int pos = uncovPos[r1];
                                int last = uncovList[--uncovSize];
                                uncovList[pos] = last; uncovPos[last] = pos;
                                breakW[remIdx] += weight[r1];
                            } else if (cv == 1) breakW[ownerXor[r1]] -= weight[r1];
                            cov[r1] = (short)(cv + 1); ownerXor[r1] ^= remIdx;
                        }
                        int r2 = sub;
                        if (r2 < half) {
                            int cv = cov[r2];
                            if (cv == 0) {
                                int pos = uncovPos[r2];
                                int last = uncovList[--uncovSize];
                                uncovList[pos] = last; uncovPos[last] = pos;
                                breakW[remIdx] += weight[r2];
                            } else if (cv == 1) breakW[ownerXor[r2]] -= weight[r2];
                            cov[r2] = (short)(cv + 1); ownerXor[r2] ^= remIdx;
                        }
                        if (sub == 0) break;
                    }
                    tabu[remIdx] = step + 2 + rng.nextInt(5);

                    if (uncovSize > 0 && uncovSize <= 64 && (step & 15) == 0) {
                        for (int j = 0; j < uncovSize; j++) {
                            int nw = ++weight[uncovList[j]];
                            if (nw > maxW) maxW = nw;
                        }
                        if (maxW > 256) {
                            Arrays.fill(breakW, 0L);
                            for (int r = 0; r < half; r++) {
                                if (weight[r] > 1) weight[r] = (weight[r] + 1) >> 1;
                                if (cov[r] == 1) breakW[ownerXor[r]] += weight[r];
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
        int[] H = found.get();
        System.out.printf("PropertyB search c=%d m=%d -> %s (minUncovHalf=%d)%n",
                c, m, H != null ? "FOUND" : "none", minUncov.get());
        return H;
    }

    public static void main(String[] args) throws Exception {
        int threads = Math.min(16, Runtime.getRuntime().availableProcessors());
        String outPath = "c:\\Users\\nakam\\math\\scripts\\erdos629\\best_witness.json";

        // 1. Find Ostergard's H_23 on c=11!
        int[] H23 = findPropertyBHypergraph(11, 23, threads, 400000);
        if (H23 != null) {
            int[] targets = BilevelSolver629.maximalAFreeComplements(11, H23);
            System.out.println("H23 maximal A-free complements count = " + (targets == null ? -1 : targets.length));
            int[] all4 = Solver629.generateAllKSets(11, 4);
            // Count sizes of targets
            int[] sz = new int[12];
            for (int t : targets) sz[Integer.bitCount(t)]++;
            System.out.println("Target complement sizes: " + Arrays.toString(sz));

            SplittableRandom rng = new SplittableRandom(42L);
            int bestB = 23;
            int[] bestBArr = H23;
            for (int trial = 0; trial < 30; trial++) {
                int[] B = BilevelSolver629.solveSetCoverB(11, targets, all4, 23, rng);
                if (B != null) {
                    B = BilevelSolver629.tightenB(11, targets, B, all4, 15000, rng);
                    if (B.length < bestB) {
                        bestB = B.length;
                        bestBArr = B;
                        System.out.println("  H23 -> tightened |B| = " + bestB + " (TOTAL = " + (23 + bestB) + ")");
                    }
                }
            }
            System.out.println("H23 best |B| = " + bestB + " -> total = " + (23 + bestB));
            if (23 + bestB < 40) {
                Solver629.Witness w = new Solver629.Witness(11, 4, H23, bestBArr);
                if (Solver629.verify(w)) {
                    Files.writeString(Path.of(outPath), Solver629.toJson(w));
                    System.out.println("*** BREAKTHROUGH FROM H23! SAVED! ***");
                }
            }

            // Also test H23 minus 1, 2, 3, 4 edges as A!
            for (int drop = 1; drop <= 5; drop++) {
                int bestDropTot = 999;
                for (int trial = 0; trial < 40; trial++) {
                    int[] perm = H23.clone();
                    for (int i = perm.length - 1; i > 0; i--) {
                        int j = rng.nextInt(i + 1);
                        int tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp;
                    }
                    int[] subA = Arrays.copyOf(perm, 23 - drop);
                    int[] t2 = BilevelSolver629.maximalAFreeComplements(11, subA);
                    if (t2 == null) continue;
                    int[] B2 = BilevelSolver629.solveSetCoverB(11, t2, all4, 25, rng);
                    if (B2 == null) continue;
                    B2 = BilevelSolver629.tightenB(11, t2, B2, all4, 5000, rng);
                    int tot = subA.length + B2.length;
                    if (tot < bestDropTot) bestDropTot = tot;
                    if (tot < 40) {
                        Solver629.Witness w = new Solver629.Witness(11, 4, subA, B2);
                        if (Solver629.verify(w)) {
                            Files.writeString(Path.of(outPath), Solver629.toJson(w));
                            System.out.println("*** BREAKTHROUGH FROM H23-" + drop + ": a=" + subA.length + " b=" + B2.length + " TOTAL=" + tot + " ***");
                        }
                    }
                }
                System.out.println("H23 minus " + drop + " (a=" + (23-drop) + "): best total = " + bestDropTot);
            }
        }

        // 2. Test fixed asymmetric splits for N=39 on c=11, 12, 13!
        System.out.println("=== Fixed asymmetric splits for N=39 ===");
        for (int c : new int[]{11, 12}) {
            int aStart = (c == 11) ? 14 : 11;
            for (int a = aStart; a <= 19; a++) {
                Solver629.Witness w = Solver629v2.runBatch("split39", c, 39, a, threads, 180000, null, true, 88000L * c + a * 31L);
                if (w != null) {
                    Files.writeString(Path.of(outPath), Solver629.toJson(w));
                    System.out.println("*** BREAKTHROUGH! SAVED! ***");
                    return;
                }
            }
        }
    }
}
