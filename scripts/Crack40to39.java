import java.io.*;
import java.nio.file.*;
import java.util.*;
import java.util.concurrent.*;
import java.util.concurrent.atomic.*;

public class Crack40to39 {

    static void analyzeWitness(String label, Solver629.Witness w) {
        int c = w.c;
        int usedMask = 0;
        int[] degA = new int[c], degB = new int[c];
        for (int m : w.A) { usedMask |= m; for (int i = 0; i < c; i++) if (((m >> i) & 1) != 0) degA[i]++; }
        for (int m : w.B) { usedMask |= m; for (int i = 0; i < c; i++) if (((m >> i) & 1) != 0) degB[i]++; }
        int overlap = 0;
        Set<Integer> aSet = new HashSet<>();
        for (int m : w.A) aSet.add(m);
        for (int m : w.B) if (aSet.contains(m)) overlap++;
        int[] tA = BilevelSolver629.maximalAFreeComplements(c, w.A);
        int[] tB = BilevelSolver629.maximalAFreeComplements(c, w.B);
        int[] szA = new int[c + 1], szB = new int[c + 1];
        if (tA != null) for (int x : tA) szA[Integer.bitCount(x)]++;
        if (tB != null) for (int x : tB) szB[Integer.bitCount(x)]++;
        System.out.printf("[%s] c=%d usedColors=%d a=%d b=%d total=%d |A∩B|=%d%n",
                label, c, Integer.bitCount(usedMask), w.A.length, w.B.length, w.total(), overlap);
        System.out.println("  degA=" + Arrays.toString(degA));
        System.out.println("  degB=" + Arrays.toString(degB));
        System.out.println("  maxAFreeComps=" + (tA == null ? -1 : tA.length) + " sizes=" + Arrays.toString(szA));
        System.out.println("  maxBFreeComps=" + (tB == null ? -1 : tB.length) + " sizes=" + Arrays.toString(szB));
    }

    public static void main(String[] args) throws Exception {
        int threads = Math.min(16, Runtime.getRuntime().availableProcessors());
        String outPath = "c:\\Users\\nakam\\math\\scripts\\erdos629\\best_witness.json";

        // 1. Hammer c=12, N=40 at fixedA = 17, 18, 19 (where minUncov was 9, 4, 9!)
        System.out.println("=== 1. Hammering c=12 N=40 splits a=17, 18, 19 ===");
        for (int a : new int[]{18, 17, 19}) {
            Solver629.Witness w = DeepAttack629.search("c12_N40_a" + a, 12, 40, a, false, threads, 600000, null, 777000L + a);
            if (w != null) {
                analyzeWitness("FOUND_c12_a" + a, w);
                String p = "c:\\Users\\nakam\\math\\scripts\\erdos629\\witness_c12_N40_a" + a + ".json";
                Files.writeString(Path.of(p), Solver629.toJson(w));
                // Immediately run LNSExact629 inspect + LNS from this NEW N=40 witness!
                LNSExact629.inspectSeed("NEW_c12_a" + a, w, outPath);
                LNSExact629.runAlternatingLNS("NEW_c12_a" + a, 12, w, threads, 600, outPath);
            }
        }

        // 2. Capture genuine 12-color & 13-color N=40 witnesses and analyze them!
        System.out.println("=== 2. Capturing genuine 12-color & 13-color N=40 witnesses ===");
        Solver629.Witness w12 = DeepAttack629.search("cap12", 12, 40, 20, false, threads, 250000, null, 888001L);
        if (w12 != null) analyzeWitness("cap12_20_20", w12);

        Solver629.Witness w13_42 = DeepAttack629.search("cap13_42", 13, 42, -1, false, threads, 150000, null, 888002L);
        if (w13_42 != null) {
            analyzeWitness("cap13_42", w13_42);
            Solver629.Witness w13_40 = DeepAttack629.search("cap13_40", 13, 40, -1, false, threads, 300000, w13_42, 888003L);
            if (w13_40 != null) {
                analyzeWitness("cap13_40", w13_40);
                if (DeepAttack629.usedColors(w13_40) >= 13) {
                    LNSExact629.inspectSeed("NEW_13col_N40", w13_40, outPath);
                }
            }
        }

        // 3. Also test c=11, 12, 13, 14 at N=39 with 1,000,000 steps per thread (NO artificial +80 distortion!)
        System.out.println("=== 3. Heavy 1M-step/thread 2-edge-move search for N=39 ===");
        for (int c : new int[]{11, 12, 13}) {
            int steps = (c <= 12) ? 1000000 : 500000;
            Solver629.Witness w = DeepAttack629.search("heavy39_free", c, 39, -1, false, threads, steps, null, 999000L + c);
            if (w != null) {
                Files.writeString(Path.of(outPath), Solver629.toJson(w));
                System.out.println("*** BREAKTHROUGH N=39 SAVED! ***");
                return;
            }
        }
    }
}
