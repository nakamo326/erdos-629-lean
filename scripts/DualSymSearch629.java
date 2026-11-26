import java.io.*;
import java.nio.file.*;
import java.util.*;
import java.util.concurrent.*;
import java.util.concurrent.atomic.*;

public class DualSymSearch629 {

    static int applyPerm(int mask, int[] perm) {
        int res = 0;
        while (mask != 0) {
            int b = Integer.numberOfTrailingZeros(mask);
            res |= (1 << perm[b]);
            mask &= mask - 1;
        }
        return res;
    }

    static int[] invertPerm(int[] perm) {
        int[] inv = new int[perm.length];
        for (int i = 0; i < perm.length; i++) inv[perm[i]] = i;
        return inv;
    }

    static int[] involution(int c, int transpositions) {
        int[] p = new int[c];
        for (int i = 0; i < c; i++) p[i] = i;
        for (int t = 0; t < transpositions; t++) {
            p[2 * t] = 2 * t + 1;
            p[2 * t + 1] = 2 * t;
        }
        return p;
    }

    static int[] cyclePerm(int c, int cycleLen) {
        int[] p = new int[c];
        for (int i = 0; i < c; i++) p[i] = i;
        for (int i = 0; i < cycleLen; i++) p[i] = (i + 1) % cycleLen;
        return p;
    }

    // Search for A of size `a` such that (A, sigma(A)) blocks all 2^c colorings (total = 2a).
    static Solver629.Witness searchDualSym(String label, int c, int a, int[] sigma,
                                           int threads, int stepsPerThread, boolean enforceAllColors) throws Exception {
        int[] sigmaInv = invertPerm(sigma);
        int[] all4 = Solver629.generateAllKSets(c, 4);
        int full = (1 << c) - 1;
        int numCol = 1 << c;

        ExecutorService pool = Executors.newFixedThreadPool(threads);
        AtomicBoolean stop = new AtomicBoolean(false);
        AtomicReference<Solver629.Witness> found = new AtomicReference<>(null);
        AtomicInteger minUncov = new AtomicInteger(Integer.MAX_VALUE);

        List<Future<?>> futs = new ArrayList<>();
        for (int t = 0; t < threads; t++) {
            final long seed = label.hashCode() * 1000003L + c * 997L + a * 37L + t * 0x9E3779B97F4A7C15L;
            futs.add(pool.submit(() -> {
                SplittableRandom rng = new SplittableRandom(seed);
                int[] A = new int[a];
                int[] B = new int[a]; // B[i] = sigma(A[i])
                short[] cov = new short[numCol];
                int[] ownerXor = new int[numCol];
                long[] breakW = new long[a];
                int[] weight = new int[numCol];
                Arrays.fill(weight, 1);
                int[] uncovList = new int[numCol];
                int[] uncovPos = new int[numCol];
                int uncovSize = numCol;
                for (int r = 0; r < numCol; r++) { uncovList[r] = r; uncovPos[r] = r; }

                int[] colDeg = new int[c];

                // Add initial random edges
                for (int i = 0; i < a; i++) {
                    int mA = all4[rng.nextInt(all4.length)];
                    int mB = applyPerm(mA, sigma);
                    A[i] = mA; B[i] = mB;
                    for (int x = mA; x != 0; x &= x - 1) colDeg[Integer.numberOfTrailingZeros(x)]++;
                    for (int x = mB; x != 0; x &= x - 1) colDeg[Integer.numberOfTrailingZeros(x)]++;
                    addPair(i, mA, mB, full, cov, ownerXor, breakW, weight, uncovList, uncovPos, new int[]{uncovSize});
                    // Wait: uncovSize needs mutable reference; let's use a helper class!
                }
                // Let's write cleanly using inner runner instance below
            }));
        }
        pool.shutdown();
        return null;
    }

    static class DualRunner {
        final int c, a, full, numCol;
        final int[] sigma, sigmaInv, all4;
        final int[] A, B;
        final short[] cov;
        final int[] ownerXor;
        final long[] breakW;
        final int[] weight;
        final int[] uncovList, uncovPos;
        int uncovSize;
        final SplittableRandom rng;
        final int[] tabu;
        final int[] bits;
        final int[] cands;
        final int[] colDeg;
        final boolean enforceAllColors;
        int bestUncov = Integer.MAX_VALUE;

        DualRunner(int c, int a, int[] sigma, int[] sigmaInv, int[] all4, long seed, boolean enforceAllColors) {
            this.c = c; this.a = a;
            this.full = (1 << c) - 1;
            this.numCol = 1 << c;
            this.sigma = sigma; this.sigmaInv = sigmaInv; this.all4 = all4;
            this.A = new int[a]; this.B = new int[a];
            this.cov = new short[numCol];
            this.ownerXor = new int[numCol];
            this.breakW = new long[a];
            this.weight = new int[numCol];
            Arrays.fill(this.weight, 1);
            this.uncovList = new int[numCol];
            this.uncovPos = new int[numCol];
            this.uncovSize = numCol;
            for (int r = 0; r < numCol; r++) { uncovList[r] = r; uncovPos[r] = r; }
            this.rng = new SplittableRandom(seed);
            this.tabu = new int[a];
            this.bits = new int[c];
            this.cands = new int[4096];
            this.colDeg = new int[c];
            this.enforceAllColors = enforceAllColors;

            for (int i = 0; i < a; i++) {
                int mA = all4[rng.nextInt(all4.length)];
                int mB = applyPerm(mA, sigma);
                A[i] = mA; B[i] = mB;
                addPair(i, mA, mB);
            }
            bestUncov = uncovSize;
        }

        void addOne(int idx, int r) {
            int cv = cov[r];
            if (cv == 0) {
                int pos = uncovPos[r];
                int last = uncovList[--uncovSize];
                uncovList[pos] = last;
                uncovPos[last] = pos;
                breakW[idx] += weight[r];
            } else if (cv == 1) {
                breakW[ownerXor[r]] -= weight[r];
            }
            cov[r] = (short) (cv + 1);
            ownerXor[r] ^= idx;
        }

        void remOne(int idx, int r) {
            int cv = cov[r] - 1;
            cov[r] = (short) cv;
            ownerXor[r] ^= idx;
            if (cv == 0) {
                uncovPos[r] = uncovSize;
                uncovList[uncovSize++] = r;
                breakW[idx] -= weight[r];
            } else if (cv == 1) {
                breakW[ownerXor[r]] += weight[r];
            }
        }

        void addPair(int idx, int mA, int mB) {
            for (int x = mA; x != 0; x &= x - 1) colDeg[Integer.numberOfTrailingZeros(x)]++;
            // Side A: R superset of mA
            int remA = full ^ mA;
            for (int sub = remA; ; sub = (sub - 1) & remA) {
                addOne(idx, mA | sub);
                if (sub == 0) break;
            }
            // Side B: R disjoint from mB
            // Note: if mA and mB are disjoint, some R have BOTH (R & mA)==mA and (R & mB)==0!
            // That's totally fine: cov[R] increments twice and ownerXor[R] XORs idx twice (which cancels,
            // wait: if cov[R] == 2 from SAME idx, then removing idx would make cov[R]==0 without breakW knowing!).
            // FIX: skip R in Side B loop if (R & mA) == mA!!
            int remB = full ^ mB;
            for (int sub = remB; ; sub = (sub - 1) & remB) {
                if ((sub & mA) != mA) {
                    addOne(idx, sub);
                }
                if (sub == 0) break;
            }
        }

        void remPair(int idx, int mA, int mB) {
            for (int x = mA; x != 0; x &= x - 1) colDeg[Integer.numberOfTrailingZeros(x)]--;
            int remA = full ^ mA;
            for (int sub = remA; ; sub = (sub - 1) & remA) {
                remOne(idx, mA | sub);
                if (sub == 0) break;
            }
            int remB = full ^ mB;
            for (int sub = remB; ; sub = (sub - 1) & remB) {
                if ((sub & mA) != mA) {
                    remOne(idx, sub);
                }
                if (sub == 0) break;
            }
        }

        Solver629.Witness run(int maxSteps, AtomicBoolean stopFlag) {
            int maxW = 1;
            int noImp = 0;
            for (int step = 1; step <= maxSteps; step++) {
                if (uncovSize == 0) {
                    bestUncov = 0;
                    return new Solver629.Witness(c, 4, A, B);
                }
                if (uncovSize < bestUncov) { bestUncov = uncovSize; noImp = 0; }
                else noImp++;
                if ((step & 1023) == 0 && stopFlag.get()) return null;

                int remIdx = -1;
                if (rng.nextInt(100) < 8) remIdx = rng.nextInt(a);
                else {
                    long bestB = Long.MAX_VALUE; int ties = 0;
                    for (int i = 0; i < a; i++) {
                        if (tabu[i] > step) continue;
                        if (breakW[i] < bestB) { bestB = breakW[i]; remIdx = i; ties = 1; }
                        else if (breakW[i] == bestB && rng.nextInt(++ties) == 0) remIdx = i;
                    }
                    if (remIdx == -1) remIdx = rng.nextInt(a);
                }

                int oldA = A[remIdx], oldB = B[remIdx];
                remPair(remIdx, oldA, oldB);

                // Pick uncovered coloring R*
                int rStar = uncovList[rng.nextInt(uncovSize)];
                // Candidate mA that covers rStar via A (mA subset rStar) OR via B (sigma(mA) subset full^rStar => mA subset sigmaInv(full^rStar))
                int nCand = 0;
                nCand = append4Subsets(rStar, nCand);
                int invComp = applyPerm(full ^ rStar, sigmaInv);
                nCand = append4Subsets(invComp, nCand);

                // Check if any color has degree 0 when enforceAllColors is true
                int missingColorMask = 0;
                if (enforceAllColors) {
                    for (int col = 0; col < c; col++) if (colDeg[col] == 0) missingColorMask |= (1 << col);
                }

                int chosenA = oldA;
                if (nCand > 0) {
                    if (rng.nextInt(100) < 5) {
                        chosenA = cands[rng.nextInt(nCand)];
                    } else {
                        long bestG = Long.MIN_VALUE; int ties = 0;
                        int stride = (uncovSize <= 160) ? 1 : (uncovSize / 160);
                        for (int ci = 0; ci < nCand; ci++) {
                            int cmA = cands[ci];
                            int cmB = applyPerm(cmA, sigma);
                            long g = 0;
                            for (int j = 0; j < uncovSize; j += stride) {
                                int r = uncovList[j];
                                if ((r & cmA) == cmA || (r & cmB) == 0) g += weight[r];
                            }
                            if (missingColorMask != 0 && (cmA & missingColorMask) != 0) g += 50;
                            if (cmA == oldA) g -= 2;
                            if (g > bestG) { bestG = g; chosenA = cmA; ties = 1; }
                            else if (g == bestG && rng.nextInt(++ties) == 0) chosenA = cmA;
                        }
                    }
                }

                int chosenB = applyPerm(chosenA, sigma);
                A[remIdx] = chosenA; B[remIdx] = chosenB;
                addPair(remIdx, chosenA, chosenB);
                tabu[remIdx] = step + 2 + rng.nextInt(5);

                if (uncovSize > 0 && uncovSize <= 128 && noImp > 30 && (step & 15) == 0) {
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
            return uncovSize == 0 ? new Solver629.Witness(c, 4, A, B) : null;
        }

        int append4Subsets(int mask, int count) {
            int nb = 0, x = mask;
            while (x != 0) { bits[nb++] = x & -x; x &= x - 1; }
            for (int i0 = 0; i0 < nb - 3; i0++) {
                int b0 = bits[i0];
                for (int i1 = i0 + 1; i1 < nb - 2; i1++) {
                    int b1 = b0 | bits[i1];
                    for (int i2 = i1 + 1; i2 < nb - 1; i2++) {
                        int b2 = b1 | bits[i2];
                        for (int i3 = i2 + 1; i3 < nb; i3++) {
                            cands[count++] = b2 | bits[i3];
                        }
                    }
                }
            }
            return count;
        }
    }

    static void addPair(int i, int mA, int mB, int full, short[] cov, int[] ox, long[] bw, int[] w, int[] ul, int[] up, int[] us) {}

    static Solver629.Witness runDual(String label, int c, int a, int[] sigma,
                                     int threads, int stepsPerThread, boolean enforceAllColors) throws Exception {
        int[] sigmaInv = invertPerm(sigma);
        int[] all4 = Solver629.generateAllKSets(c, 4);
        ExecutorService pool = Executors.newFixedThreadPool(threads);
        AtomicBoolean stop = new AtomicBoolean(false);
        AtomicReference<Solver629.Witness> found = new AtomicReference<>(null);
        AtomicInteger minUncov = new AtomicInteger(Integer.MAX_VALUE);

        List<Future<?>> futs = new ArrayList<>();
        for (int t = 0; t < threads; t++) {
            final long seed = label.hashCode() * 1000003L + c * 997L + a * 37L + t * 0x9E3779B97F4A7C15L;
            futs.add(pool.submit(() -> {
                DualRunner dr = new DualRunner(c, a, sigma, sigmaInv, all4, seed, enforceAllColors);
                Solver629.Witness w = dr.run(stepsPerThread, stop);
                minUncov.accumulateAndGet(dr.bestUncov, Math::min);
                if (w != null && Solver629.verify(w)) {
                    if (found.compareAndSet(null, w)) stop.set(true);
                }
            }));
        }
        for (Future<?> f : futs) f.get();
        pool.shutdown();
        Solver629.Witness w = found.get();
        System.out.printf("[%s] c=%d a=%d (N=%d) enforce=%b -> %s (minUncov=%d)%n",
                label, c, a, 2 * a, enforceAllColors,
                w != null ? "FOUND VERIFIED!" : "none", minUncov.get());
        return w;
    }

    public static void main(String[] args) throws Exception {
        int threads = Math.min(16, Runtime.getRuntime().availableProcessors());
        String outPath = "c:\\Users\\nakam\\math\\scripts\\erdos629\\best_witness.json";

        // Sanity check: c=11, a=20 (N=40), sigma=(0 1) should find HMT40 instantly!
        runDual("sanity_t1", 11, 20, involution(11, 1), threads, 100000, false);

        // Now attack a=19 (N=38!!) across c=11..15 with ALL involution types + cycle perms!
        for (int c : new int[]{11, 12, 13, 14, 15}) {
            int steps = (c <= 12) ? 250000 : (c == 13 ? 180000 : (c == 14 ? 120000 : 80000));
            for (int tr = 1; tr <= c / 2; tr++) {
                Solver629.Witness w = runDual("inv_t" + tr, c, 19, involution(c, tr), threads, steps, c >= 13);
                if (w != null) {
                    Files.writeString(Path.of(outPath), Solver629.toJson(w));
                    System.out.println("*** BREAKTHROUGH N=38 SAVED TO " + outPath + " ***");
                    return;
                }
            }
            // Also test single c-cycle and 4-cycle
            for (int cl : new int[]{3, 4, c}) {
                Solver629.Witness w = runDual("cyc_" + cl, c, 19, cyclePerm(c, cl), threads, steps, c >= 13);
                if (w != null) {
                    Files.writeString(Path.of(outPath), Solver629.toJson(w));
                    System.out.println("*** BREAKTHROUGH N=38 SAVED TO " + outPath + " ***");
                    return;
                }
            }
        }
    }
}
