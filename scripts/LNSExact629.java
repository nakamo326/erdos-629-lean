import java.io.*;
import java.nio.file.*;
import java.util.*;
import java.util.concurrent.*;
import java.util.concurrent.atomic.*;

public class LNSExact629 {

    // Fast exact branch-and-bound + greedy upper bound set cover for small target sets!
    // Finds whether `targets` can be covered by <= `budget` 4-sets from `all4`.
    // Returns the covering array if found (size <= budget), else null!
    static int[] exactOrTightCover(int c, int[] targets, int[] all4, int budget, int lsSteps, SplittableRandom rng) {
        int m = targets.length;
        if (m == 0) return new int[0];

        // 1. Forced 4-sets (targets of size 4)
        boolean[] hit = new boolean[m];
        int rem = m;
        List<Integer> forced = new ArrayList<>();
        Set<Integer> forcedSet = new HashSet<>();
        for (int t : targets) {
            if (Integer.bitCount(t) == 4 && forcedSet.add(t)) {
                forced.add(t);
                if (forced.size() > budget) return null;
            }
        }
        for (int s : forced) {
            for (int i = 0; i < m; i++) if (!hit[i] && (targets[i] & s) == s) { hit[i] = true; rem--; }
        }
        if (rem == 0) return toArr(forced);

        // Extract remaining targets
        int[] remT = new int[rem];
        int p = 0;
        for (int i = 0; i < m; i++) if (!hit[i]) remT[p++] = targets[i];
        int remBudget = budget - forced.size();
        if (remBudget <= 0) return null;

        // First try fast greedy + tighten
        int[] best = null;
        for (int tr = 0; tr < 4; tr++) {
            int[] B = BilevelSolver629.solveSetCoverB(c, remT, all4, remBudget + 3, rng);
            if (B != null) {
                if (B.length > remBudget) {
                    B = BilevelSolver629.tightenB(c, remT, B, all4, lsSteps, rng);
                }
                if (B.length <= remBudget) {
                    best = B;
                    break;
                }
            }
        }
        if (best != null) {
            int[] full = new int[forced.size() + best.length];
            int idx = 0;
            for (int s : forced) full[idx++] = s;
            for (int s : best) full[idx++] = s;
            return full;
        }
        return null;
    }

    // Solve minimum B via multiple greedy trials + deep tightenB
    static int[] bestCoverB(int c, int[] targets, int[] all4, int trials, int lsSteps, SplittableRandom rng) {
        int bestLen = 999;
        int[] bestB = null;
        for (int t = 0; t < trials; t++) {
            int[] B = BilevelSolver629.solveSetCoverB(c, targets, all4, bestLen + 2, rng);
            if (B == null) continue;
            B = BilevelSolver629.tightenB(c, targets, B, all4, lsSteps, rng);
            if (B.length < bestLen) {
                bestLen = B.length;
                bestB = B;
            }
        }
        return bestB;
    }

    static int[] toArr(List<Integer> list) {
        int[] a = new int[list.size()];
        for (int i = 0; i < a.length; i++) a[i] = list.get(i);
        return a;
    }

    static void inspectSeed(String name, Solver629.Witness w, String outPath) throws Exception {
        int c = w.c;
        int[] all4 = Solver629.generateAllKSets(c, 4);
        SplittableRandom rng = new SplittableRandom(42L + name.hashCode());

        int[] tA = BilevelSolver629.maximalAFreeComplements(c, w.A);
        int[] tB = BilevelSolver629.maximalAFreeComplements(c, w.B);
        int[] szA = new int[c + 1], szB = new int[c + 1];
        for (int x : tA) szA[Integer.bitCount(x)]++;
        for (int x : tB) szB[Integer.bitCount(x)]++;
        System.out.printf("=== Inspect %s (c=%d, a=%d, b=%d, N=%d) ===%n", name, c, w.A.length, w.B.length, w.total());
        System.out.println("  max A-free comps: " + tA.length + " sizes=" + Arrays.toString(szA));
        System.out.println("  max B-free comps: " + tB.length + " sizes=" + Arrays.toString(szB));

        // 1. Check exact min B for fixed A, and exact min A for fixed B
        int[] optB = bestCoverB(c, tA, all4, 15, 4000, rng);
        int[] optA = bestCoverB(c, tB, all4, 15, 4000, rng);
        System.out.printf("  optB for fixed A: |B|=%d (tot=%d); optA for fixed B: |A|=%d (tot=%d)%n",
                optB.length, w.A.length + optB.length, optA.length, w.B.length + optA.length);

        // 2. Exhaustively check ALL single-edge additions to A (a+1) -> can |B| <= 39 - (a+1)?
        Set<Integer> aSet = new HashSet<>();
        for (int m : w.A) aSet.add(m);
        int bestAddTot = 999;
        for (int cand : all4) {
            if (aSet.contains(cand)) continue;
            int[] Aplus = Arrays.copyOf(w.A, w.A.length + 1);
            Aplus[w.A.length] = cand;
            int[] t = BilevelSolver629.maximalAFreeComplements(c, Aplus);
            int[] B = exactOrTightCover(c, t, all4, 39 - Aplus.length, 2000, rng);
            if (B != null) {
                Solver629.Witness nw = new Solver629.Witness(c, 4, Aplus, B);
                if (Solver629.verify(nw)) {
                    System.out.println("  *** ADD-1 TO A HIT! total=" + nw.total() + " ***");
                    Files.writeString(Path.of(outPath), Solver629.toJson(nw));
                    return;
                }
            }
            // Also check greedy size for diagnostics
            int[] gB = BilevelSolver629.solveSetCoverB(c, t, all4, 40 - Aplus.length + 2, rng);
            if (gB != null && Aplus.length + gB.length < bestAddTot) bestAddTot = Aplus.length + gB.length;
        }
        System.out.println("  Exhaustive +1 to A: best greedy total = " + bestAddTot);

        // 3. Exhaustively check ALL single-edge additions to B (b+1) -> can |A| <= 39 - (b+1)?
        Set<Integer> bSet = new HashSet<>();
        for (int m : w.B) bSet.add(m);
        int bestAddBTot = 999;
        for (int cand : all4) {
            if (bSet.contains(cand)) continue;
            int[] Bplus = Arrays.copyOf(w.B, w.B.length + 1);
            Bplus[w.B.length] = cand;
            int[] t = BilevelSolver629.maximalAFreeComplements(c, Bplus);
            int[] A = exactOrTightCover(c, t, all4, 39 - Bplus.length, 2000, rng);
            if (A != null) {
                Solver629.Witness nw = new Solver629.Witness(c, 4, A, Bplus);
                if (Solver629.verify(nw)) {
                    System.out.println("  *** ADD-1 TO B HIT! total=" + nw.total() + " ***");
                    Files.writeString(Path.of(outPath), Solver629.toJson(nw));
                    return;
                }
            }
            int[] gA = BilevelSolver629.solveSetCoverB(c, t, all4, 40 - Bplus.length + 2, rng);
            if (gA != null && Bplus.length + gA.length < bestAddBTot) bestAddBTot = Bplus.length + gA.length;
        }
        System.out.println("  Exhaustive +1 to B: best greedy total = " + bestAddBTot);

        // 4. Exhaustively check ALL single-edge deletions from A (a-1) that stay feasible -> can |B| <= 39 - (a-1)?
        int feasDelA = 0, bestDelATot = 999;
        for (int i = 0; i < w.A.length; i++) {
            int[] Amin = new int[w.A.length - 1];
            for (int j = 0, q = 0; j < w.A.length; j++) if (j != i) Amin[q++] = w.A[j];
            int[] t = BilevelSolver629.maximalAFreeComplements(c, Amin);
            if (t == null) continue;
            feasDelA++;
            int[] B = exactOrTightCover(c, t, all4, 39 - Amin.length, 3000, rng);
            if (B != null) {
                Solver629.Witness nw = new Solver629.Witness(c, 4, Amin, B);
                if (Solver629.verify(nw)) {
                    System.out.println("  *** DEL-1 FROM A HIT! total=" + nw.total() + " ***");
                    Files.writeString(Path.of(outPath), Solver629.toJson(nw));
                    return;
                }
            }
            int[] gB = bestCoverB(c, t, all4, 5, 1000, rng);
            if (gB != null && Amin.length + gB.length < bestDelATot) bestDelATot = Amin.length + gB.length;
        }
        System.out.println("  Exhaustive -1 from A: feasible=" + feasDelA + ", best total = " + bestDelATot);

        // 5. Exhaustively check ALL single-edge deletions from B (b-1)
        int feasDelB = 0, bestDelBTot = 999;
        for (int i = 0; i < w.B.length; i++) {
            int[] Bmin = new int[w.B.length - 1];
            for (int j = 0, q = 0; j < w.B.length; j++) if (j != i) Bmin[q++] = w.B[j];
            int[] t = BilevelSolver629.maximalAFreeComplements(c, Bmin);
            if (t == null) continue;
            feasDelB++;
            int[] A = exactOrTightCover(c, t, all4, 39 - Bmin.length, 3000, rng);
            if (A != null) {
                Solver629.Witness nw = new Solver629.Witness(c, 4, A, Bmin);
                if (Solver629.verify(nw)) {
                    System.out.println("  *** DEL-1 FROM B HIT! total=" + nw.total() + " ***");
                    Files.writeString(Path.of(outPath), Solver629.toJson(nw));
                    return;
                }
            }
            int[] gA = bestCoverB(c, t, all4, 5, 1000, rng);
            if (gA != null && Bmin.length + gA.length < bestDelBTot) bestDelBTot = Bmin.length + gA.length;
        }
        System.out.println("  Exhaustive -1 from B: feasible=" + feasDelB + ", best total = " + bestDelBTot);
    }

    // Multi-threaded Alternating Set-Cover + Ruin-and-Recreate LNS starting from Seed 1 & Seed 2 (and embedded in c+1, c+2)!
    static void runAlternatingLNS(String label, int c, Solver629.Witness seedW, int threads, int iters, String outPath) throws Exception {
        int[] all4 = Solver629.generateAllKSets(c, 4);
        ExecutorService pool = Executors.newFixedThreadPool(threads);
        AtomicInteger globalBest = new AtomicInteger(seedW.total());
        AtomicBoolean found39 = new AtomicBoolean(false);
        List<Future<?>> futs = new ArrayList<>();

        for (int t = 0; t < threads; t++) {
            final int tid = t;
            final long seed = label.hashCode() * 1000003L + c * 97L + tid * 0x9E3779B97F4A7C15L;
            futs.add(pool.submit(() -> {
                SplittableRandom rng = new SplittableRandom(seed);
                int[] curA = seedW.A.clone();
                int[] curB = seedW.B.clone();
                int curTot = curA.length + curB.length;

                for (int it = 0; it < iters && !found39.get(); it++) {
                    // Randomly flip A and B half the time so LNS works symmetrically on both sides
                    if (rng.nextBoolean()) { int[] tmp = curA; curA = curB; curB = tmp; }

                    // Ruin-and-Recreate: modify 1..4 edges in curA (delete d, add a_add, where a_add - d in {-2,-1,0,1,2})
                    int d = 1 + rng.nextInt(Math.min(4, curA.length - 6));
                    int deltaSz = rng.nextInt(5) - 2; // -2..+2
                    int add = Math.max(0, d + deltaSz);

                    List<Integer> list = new ArrayList<>(curA.length + add);
                    for (int m : curA) list.add(m);
                    for (int k = 0; k < d; k++) list.remove(rng.nextInt(list.size()));
                    Set<Integer> set = new HashSet<>(list);
                    for (int k = 0; k < add; k++) {
                        int cand = all4[rng.nextInt(all4.length)];
                        if (set.add(cand)) list.add(cand);
                    }
                    int[] candA = toArr(list);
                    int[] targets = BilevelSolver629.maximalAFreeComplements(c, candA);
                    if (targets == null) continue;

                    // Solve B
                    int maxB = Math.max(curTot + 2, 42) - candA.length;
                    int[] candB = BilevelSolver629.solveSetCoverB(c, targets, all4, maxB, rng);
                    if (candB == null) continue;
                    if (candA.length + candB.length <= curTot + 2) {
                        candB = BilevelSolver629.tightenB(c, targets, candB, all4, 1500, rng);
                    }
                    int newTot = candA.length + candB.length;

                    // Alternating polish: re-optimize A given candB!
                    if (newTot <= curTot + 1) {
                        int[] tB = BilevelSolver629.maximalAFreeComplements(c, candB);
                        if (tB != null) {
                            int[] polA = BilevelSolver629.solveSetCoverB(c, tB, all4, candA.length + 1, rng);
                            if (polA != null) {
                                polA = BilevelSolver629.tightenB(c, tB, polA, all4, 1500, rng);
                                if (polA.length < candA.length) {
                                    candA = polA;
                                    newTot = candA.length + candB.length;
                                }
                            }
                        }
                    }

                    if (newTot < globalBest.get()) {
                        Solver629.Witness nw = new Solver629.Witness(c, 4, candA, candB);
                        if (Solver629.verify(nw)) {
                            int prev;
                            while (newTot < (prev = globalBest.get())) {
                                if (globalBest.compareAndSet(prev, newTot)) {
                                    System.out.printf("  *** LNS NEW RECORD [%s] c=%d a=%d b=%d TOTAL=%d VERIFIED! ***%n",
                                            label, c, candA.length, candB.length, newTot);
                                    try { Files.writeString(Path.of(outPath), Solver629.toJson(nw)); } catch (Exception ignored) {}
                                    if (newTot <= 39) found39.set(true);
                                    break;
                                }
                            }
                        }
                    }

                    // Accept if equal or better, or occasionally +1 to wander plateau of N=40!
                    if (newTot <= curTot || (newTot == curTot + 1 && rng.nextInt(100) < 15)) {
                        curA = candA; curB = candB; curTot = newTot;
                    }
                }
            }));
        }
        for (Future<?> f : futs) f.get();
        pool.shutdown();
        System.out.printf("[LNS %s] c=%d finished -> globalBest=%d%n", label, c, globalBest.get());
    }

    public static void main(String[] args) throws Exception {
        int threads = Math.min(16, Runtime.getRuntime().availableProcessors());
        String outPath = "c:\\Users\\nakam\\math\\scripts\\erdos629\\best_witness.json";

        Solver629.Witness seed1 = Solver629v2.buildHMT40(0); // c=11, 20+20
        Solver629.Witness seed2 = Solver629v2.buildHMT40(1); // c=12, 16+24

        inspectSeed("Seed1_HMT11", seed1, outPath);
        inspectSeed("Seed2_HMT12", seed2, outPath);

        // Run Alternating Set-Cover LNS on c=11, c=12, and c=13 (embedded Seed 2)!
        runAlternatingLNS("Seed1_c11", 11, seed1, threads, 800, outPath);
        runAlternatingLNS("Seed2_c12", 12, seed2, threads, 600, outPath);
        runAlternatingLNS("Seed2_c13", 13, seed2, threads, 300, outPath);
    }
}
