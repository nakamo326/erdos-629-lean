import java.io.*;
import java.nio.file.*;
import java.util.*;
import java.util.concurrent.*;
import java.util.concurrent.atomic.*;

public class BilevelSolver629 {

    // Given A (on universe [c]), compute all inclusion-maximal A-free subsets R of [c].
    // Returns null if any A-free set has size > c - 4 (infeasible: complement has size < 4).
    static int[] maximalAFreeComplements(int c, int[] A) {
        int numCol = 1 << c;
        int full = numCol - 1;
        boolean[] covered = new boolean[numCol];
        for (int a : A) {
            int rem = full ^ a;
            for (int sub = rem; ; sub = (sub - 1) & rem) {
                covered[a | sub] = true;
                if (sub == 0) break;
            }
        }
        // Check feasibility first: all sets of size c - 3 must be covered!
        // Equivalently, any uncovered R with popcount(R) > c - 4 makes B impossible.
        int[] maxComps = new int[numCol];
        int count = 0;
        for (int r = numCol - 1; r >= 0; r--) {
            if (covered[r]) continue;
            int pop = Integer.bitCount(r);
            if (pop > c - 4) return null; // infeasible!
            // Check if r is maximal A-free: every r | (1<<i) for i not in r must be covered
            boolean isMax = true;
            int comp = full ^ r;
            int x = comp;
            while (x != 0) {
                int bit = x & -x;
                x ^= bit;
                if (!covered[r | bit]) { isMax = false; break; }
            }
            if (isMax) {
                maxComps[count++] = comp; // B must hit comp (i.e. some b in B has b subset comp)
            }
        }
        return Arrays.copyOf(maxComps, count);
    }

    // Fast greedy + local-reduction set cover of `targets` (each a bitmask of size >= 4)
    // using 4-subsets of [c].
    static int[] solveSetCoverB(int c, int[] targets, int[] all4Sets, int maxBudget, SplittableRandom rng) {
        int m = targets.length;
        if (m == 0) return new int[0];

        // 1. Forced 4-sets (targets of size exactly 4)
        boolean[] hit = new boolean[m];
        int remCount = m;
        List<Integer> chosen = new ArrayList<>();
        Set<Integer> chosenSet = new HashSet<>();

        for (int i = 0; i < m; i++) {
            if (Integer.bitCount(targets[i]) == 4) {
                int s = targets[i];
                if (chosenSet.add(s)) {
                    chosen.add(s);
                    if (chosen.size() > maxBudget) return null;
                }
            }
        }
        for (int s : chosen) {
            for (int i = 0; i < m; i++) {
                if (!hit[i] && (targets[i] & s) == s) {
                    hit[i] = true;
                    remCount--;
                }
            }
        }
        if (remCount == 0) return toArr(chosen);

        // 2. Filter candidate 4-sets to those hitting >= 1 remaining target
        int[] cand = new int[all4Sets.length];
        int[] candGain = new int[all4Sets.length];
        int nCand = 0;
        for (int s : all4Sets) {
            if (chosenSet.contains(s)) continue;
            int g = 0;
            for (int i = 0; i < m; i++) {
                if (!hit[i] && (targets[i] & s) == s) g++;
            }
            if (g > 0) {
                cand[nCand] = s;
                candGain[nCand] = g;
                nCand++;
            }
        }

        // 3. Greedy loop (with random tie-breaking)
        while (remCount > 0) {
            if (chosen.size() >= maxBudget) return null;
            int bestG = 0, bestCi = -1, ties = 0;
            for (int ci = 0; ci < nCand; ci++) {
                int s = cand[ci];
                if (chosenSet.contains(s)) continue;
                int g = 0;
                for (int i = 0; i < m; i++) {
                    if (!hit[i] && (targets[i] & s) == s) g++;
                }
                if (g > bestG) {
                    bestG = g; bestCi = ci; ties = 1;
                } else if (g == bestG && g > 0) {
                    ties++;
                    if (rng.nextInt(ties) == 0) bestCi = ci;
                }
            }
            if (bestCi == -1) return null;
            int pick = cand[bestCi];
            chosenSet.add(pick);
            chosen.add(pick);
            for (int i = 0; i < m; i++) {
                if (!hit[i] && (targets[i] & pick) == pick) {
                    hit[i] = true;
                    remCount--;
                }
            }
        }

        // 4. Prune redundant sets in chosen
        int[] res = toArr(chosen);
        res = pruneRedundant(targets, res);

        // 5. Try 2-for-1 replacement reduction!
        res = tryTwoForOne(targets, res, cand, nCand);
        return res;
    }

    static int[] pruneRedundant(int[] targets, int[] B) {
        int m = targets.length;
        int[] covCnt = new int[m];
        for (int s : B) {
            for (int i = 0; i < m; i++) if ((targets[i] & s) == s) covCnt[i]++;
        }
        boolean[] keep = new boolean[B.length];
        Arrays.fill(keep, true);
        int kept = B.length;
        for (int bi = B.length - 1; bi >= 0; bi--) {
            int s = B[bi];
            boolean redundant = true;
            for (int i = 0; i < m; i++) {
                if ((targets[i] & s) == s && covCnt[i] <= 1) { redundant = false; break; }
            }
            if (redundant) {
                keep[bi] = false;
                kept--;
                for (int i = 0; i < m; i++) if ((targets[i] & s) == s) covCnt[i]--;
            }
        }
        if (kept == B.length) return B;
        int[] out = new int[kept];
        int p = 0;
        for (int i = 0; i < B.length; i++) if (keep[i]) out[p++] = B[i];
        return out;
    }

    static int[] tryTwoForOne(int[] targets, int[] B, int[] cand, int nCand) {
        int m = targets.length;
        boolean improved = true;
        while (improved) {
            improved = false;
            int k = B.length;
            int[] covCnt = new int[m];
            for (int s : B) {
                for (int i = 0; i < m; i++) if ((targets[i] & s) == s) covCnt[i]++;
            }
            outer:
            for (int i = 0; i < k; i++) {
                for (int j = i + 1; j < k; j++) {
                    int si = B[i], sj = B[j];
                    // Find targets that become uncovered if BOTH si and sj are removed
                    int needCount = 0;
                    int commonMask = -1;
                    for (int t = 0; t < m; t++) {
                        int drop = (((targets[t] & si) == si) ? 1 : 0) + (((targets[t] & sj) == sj) ? 1 : 0);
                        if (covCnt[t] == drop) {
                            commonMask &= targets[t];
                            needCount++;
                            if (Integer.bitCount(commonMask) < 4) break;
                        }
                    }
                    if (needCount == 0 || Integer.bitCount(commonMask) >= 4) {
                        // A single 4-subset of commonMask covers all needed targets!
                        int repl = pickAny4Subset(commonMask);
                        int[] next = new int[k - 1];
                        int p = 0;
                        for (int x = 0; x < k; x++) {
                            if (x != i && x != j) next[p++] = B[x];
                        }
                        if (needCount > 0) next[p++] = repl;
                        else next = Arrays.copyOf(next, p);
                        B = pruneRedundant(targets, next);
                        improved = true;
                        break outer;
                    }
                }
            }
        }
        return B;
    }

    static int pickAny4Subset(int mask) {
        int res = 0, cnt = 0;
        int x = mask;
        while (x != 0 && cnt < 4) {
            int b = x & -x;
            res |= b;
            x ^= b;
            cnt++;
        }
        return res;
    }

    // Also try tightening B via focused local search on the tiny target set (size ~50..300)
    static int[] tightenB(int c, int[] targets, int[] initB, int[] all4Sets, int maxSteps, SplittableRandom rng) {
        int[] bestB = initB;
        int m = targets.length;
        // Try reducing size by 1 repeatedly!
        while (bestB.length > 4) {
            int targetSize = bestB.length - 1;
            int[] cur = new int[targetSize];
            // Drop random edge from bestB
            int dropIdx = rng.nextInt(bestB.length);
            for (int i = 0, p = 0; i < bestB.length; i++) if (i != dropIdx) cur[p++] = bestB[i];

            int[] cov = new int[m];
            int uncov = m;
            for (int s : cur) {
                for (int t = 0; t < m; t++) {
                    if ((targets[t] & s) == s) {
                        if (cov[t] == 0) uncov--;
                        cov[t]++;
                    }
                }
            }
            int[] w = new int[m];
            Arrays.fill(w, 1);
            boolean solved = (uncov == 0);
            for (int step = 0; step < maxSteps && !solved; step++) {
                // Pick edge in cur with smallest weighted break
                int bestE = -1;
                long bestBr = Long.MAX_VALUE;
                int ties = 0;
                for (int e = 0; e < targetSize; e++) {
                    int s = cur[e];
                    long br = 0;
                    for (int t = 0; t < m; t++) if (cov[t] == 1 && (targets[t] & s) == s) br += w[t];
                    if (br < bestBr) { bestBr = br; bestE = e; ties = 1; }
                    else if (br == bestBr && rng.nextInt(++ties) == 0) bestE = e;
                }
                int oldS = cur[bestE];
                for (int t = 0; t < m; t++) {
                    if ((targets[t] & oldS) == oldS) {
                        cov[t]--;
                        if (cov[t] == 0) uncov++;
                    }
                }
                // Pick random uncovered target
                int pickK = rng.nextInt(uncov);
                int targetT = -1;
                for (int t = 0; t < m; t++) {
                    if (cov[t] == 0) {
                        if (pickK-- == 0) { targetT = t; break; }
                    }
                }
                int tMask = targets[targetT];
                // Enumerate 4-subsets of tMask and pick best weighted gain
                int bestS = oldS;
                long bestGain = -1;
                int gTies = 0;
                int[] bits = new int[c];
                int nb = 0, tmp = tMask;
                while (tmp != 0) { bits[nb++] = tmp & -tmp; tmp &= tmp - 1; }
                for (int i0 = 0; i0 < nb - 3; i0++) {
                    int b0 = bits[i0];
                    for (int i1 = i0 + 1; i1 < nb - 2; i1++) {
                        int b1 = b0 | bits[i1];
                        for (int i2 = i1 + 1; i2 < nb - 1; i2++) {
                            int b2 = b1 | bits[i2];
                            for (int i3 = i2 + 1; i3 < nb; i3++) {
                                int cm = b2 | bits[i3];
                                long g = 0;
                                for (int t = 0; t < m; t++) if (cov[t] == 0 && (targets[t] & cm) == cm) g += w[t];
                                if (cm == oldS) g--;
                                if (g > bestGain) { bestGain = g; bestS = cm; gTies = 1; }
                                else if (g == bestGain && rng.nextInt(++gTies) == 0) bestS = cm;
                            }
                        }
                    }
                }
                cur[bestE] = bestS;
                for (int t = 0; t < m; t++) {
                    if ((targets[t] & bestS) == bestS) {
                        if (cov[t] == 0) uncov--;
                        cov[t]++;
                    }
                }
                if (uncov == 0) { solved = true; break; }
                if ((step & 7) == 7) {
                    for (int t = 0; t < m; t++) if (cov[t] == 0) w[t]++;
                }
            }
            if (solved) {
                bestB = cur;
            } else {
                break;
            }
        }
        return bestB;
    }

    static int[] toArr(List<Integer> list) {
        int[] a = new int[list.size()];
        for (int i = 0; i < a.length; i++) a[i] = list.get(i);
        return a;
    }

    // Build a feasible Turan (c, c-3, 4) family A of size `a` using greedy + local search
    static int[] buildFeasibleA(int c, int a, int[] all4Sets, SplittableRandom rng) {
        // Must cover all (c-3)-subsets of [c]
        int[] req = Solver629.generateAllKSets(c, c - 3);
        int m = req.length;
        int[] A = new int[a];
        int[] cov = new int[m];
        int uncov = m;
        for (int i = 0; i < a; i++) {
            int s = all4Sets[rng.nextInt(all4Sets.length)];
            A[i] = s;
            for (int t = 0; t < m; t++) {
                if ((req[t] & s) == s) { if (cov[t] == 0) uncov--; cov[t]++; }
            }
        }
        for (int step = 0; step < 5000 && uncov > 0; step++) {
            // Pick random uncovered (c-3)-set
            int pk = rng.nextInt(uncov), rt = 0;
            for (int t = 0; t < m; t++) if (cov[t] == 0 && pk-- == 0) { rt = req[t]; break; }
            // Pick edge with minimum break
            int remE = 0, minBr = Integer.MAX_VALUE, ties = 0;
            for (int e = 0; e < a; e++) {
                int s = A[e], br = 0;
                for (int t = 0; t < m; t++) if (cov[t] == 1 && (req[t] & s) == s) br++;
                if (br < minBr) { minBr = br; remE = e; ties = 1; }
                else if (br == minBr && rng.nextInt(++ties) == 0) remE = e;
            }
            int oldS = A[remE];
            for (int t = 0; t < m; t++) if ((req[t] & oldS) == oldS) { cov[t]--; if (cov[t] == 0) uncov++; }
            // Pick best 4-subset of rt
            int bestS = oldS, bestG = -1, gTies = 0;
            int[] bits = new int[c]; int nb = 0, tmp = rt;
            while (tmp != 0) { bits[nb++] = tmp & -tmp; tmp &= tmp - 1; }
            for (int i0 = 0; i0 < nb - 3; i0++)
                for (int i1 = i0 + 1; i1 < nb - 2; i1++)
                    for (int i2 = i1 + 1; i2 < nb - 1; i2++)
                        for (int i3 = i2 + 1; i3 < nb; i3++) {
                            int cm = bits[i0] | bits[i1] | bits[i2] | bits[i3];
                            int g = 0;
                            for (int t = 0; t < m; t++) if (cov[t] == 0 && (req[t] & cm) == cm) g++;
                            if (g > bestG) { bestG = g; bestS = cm; gTies = 1; }
                            else if (g == bestG && rng.nextInt(++gTies) == 0) bestS = cm;
                        }
            A[remE] = bestS;
            for (int t = 0; t < m; t++) if ((req[t] & bestS) == bestS) { if (cov[t] == 0) uncov--; cov[t]++; }
        }
        return uncov == 0 ? A : null;
    }

    // Outer SA on A of size `a`, evaluating B via fast greedy + tighten
    static void searchBilevel(int c, int aMin, int aMax, int threads, int outerSteps, String outPath) throws Exception {
        int[] all4 = Solver629.generateAllKSets(c, 4);
        ExecutorService pool = Executors.newFixedThreadPool(threads);
        AtomicInteger globalBest = new AtomicInteger(41);
        AtomicReference<Solver629.Witness> bestWitness = new AtomicReference<>(null);
        List<Future<?>> futs = new ArrayList<>();

        for (int t = 0; t < threads; t++) {
            final int tid = t;
            final int a = aMin + (t % (aMax - aMin + 1));
            futs.add(pool.submit(() -> {
                SplittableRandom rng = new SplittableRandom(99991L * c + 1009L * a + tid * 0x9E3779B97F4A7C15L);
                int[] A = buildFeasibleA(c, a, all4, rng);
                if (A == null) return;
                int[] targets = maximalAFreeComplements(c, A);
                if (targets == null) return;
                int[] B = solveSetCoverB(c, targets, all4, 120, rng);
                if (B == null) return;
                B = tightenB(c, targets, B, all4, 150, rng);
                int curBSize = B.length;
                int bestLocal = a + curBSize;

                for (int step = 0; step < outerSteps; step++) {
                    if (globalBest.get() <= 35) break;
                    // Propose a 1-element swap in one random set of A (or full replacement)
                    int idx = rng.nextInt(a);
                    int oldS = A[idx];
                    int newS;
                    if (rng.nextInt(100) < 75) {
                        // 1-element color swap
                        int[] inB = new int[4]; int ni = 0, x = oldS;
                        while (x != 0) { inB[ni++] = x & -x; x &= x - 1; }
                        int outBit = inB[rng.nextInt(4)];
                        int comp = ((1 << c) - 1) ^ oldS;
                        int[] outB = new int[c - 4]; int no = 0; x = comp;
                        while (x != 0) { outB[no++] = x & -x; x &= x - 1; }
                        int inBit = outB[rng.nextInt(no)];
                        newS = (oldS ^ outBit) | inBit;
                    } else {
                        newS = all4[rng.nextInt(all4.length)];
                    }
                    A[idx] = newS;
                    int[] newTargets = maximalAFreeComplements(c, A);
                    if (newTargets == null) {
                        A[idx] = oldS;
                        continue;
                    }
                    // Fast score: greedy cover
                    int[] newB = solveSetCoverB(c, newTargets, all4, curBSize + 3, rng);
                    if (newB == null) {
                        A[idx] = oldS;
                        continue;
                    }
                    // Tighten if close to record!
                    if (a + newB.length <= Math.min(curBSize + a + 2, 43)) {
                        newB = tightenB(c, newTargets, newB, all4, 200, rng);
                    }
                    int newTot = a + newB.length;
                    double T = 0.8 * Math.pow(0.05, (double) step / outerSteps);
                    int delta = newB.length - curBSize;
                    if (delta <= 0 || rng.nextDouble() < Math.exp(-delta / T)) {
                        curBSize = newB.length;
                        if (newTot < bestLocal) {
                            bestLocal = newTot;
                            if (newTot < globalBest.get()) {
                                Solver629.Witness w = new Solver629.Witness(c, 4, A, newB);
                                if (Solver629.verify(w)) {
                                    int prev;
                                    while (newTot < (prev = globalBest.get())) {
                                        if (globalBest.compareAndSet(prev, newTot)) {
                                            bestWitness.set(w);
                                            System.out.printf("  *** BILEVEL RECORD c=%d a=%d b=%d TOTAL=%d (VERIFIED!) ***%n",
                                                    c, a, newB.length, newTot);
                                            try {
                                                Files.writeString(Path.of(outPath), Solver629.toJson(w));
                                            } catch (Exception ignored) {}
                                            break;
                                        }
                                    }
                                }
                            }
                        }
                    } else {
                        A[idx] = oldS;
                    }
                }
                if (bestLocal <= 42) {
                    System.out.printf("  [c=%d a=%d tid=%d] best total=%d (b=%d)%n", c, a, tid, bestLocal, bestLocal - a);
                }
            }));
        }
        for (Future<?> f : futs) f.get();
        pool.shutdown();
        System.out.printf("Bilevel finished c=%d a=[%d..%d]: globalBest=%d%n", c, aMin, aMax, globalBest.get());
    }

    public static void main(String[] args) throws Exception {
        int threads = Math.min(16, Runtime.getRuntime().availableProcessors());
        String outPath = "c:\\Users\\nakam\\math\\scripts\\erdos629\\best_witness.json";
        // First test c=11 (a=13..26) and c=12 (a=10..25) and c=13 (a=10..24)
        System.out.println("=== BilevelSolver629 starting (threads=" + threads + ") ===");
        searchBilevel(11, 13, 24, threads, 1200, outPath);
        searchBilevel(12, 10, 23, threads, 800, outPath);
        searchBilevel(13, 10, 22, threads, 400, outPath);
    }
}
