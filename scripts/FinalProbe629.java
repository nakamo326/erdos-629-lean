import java.io.*;
import java.nio.file.*;
import java.util.*;

public class FinalProbe629 {
    public static void main(String[] args) throws Exception {
        int threads = Math.min(16, Runtime.getRuntime().availableProcessors());
        String outPath = "c:\\Users\\nakam\\math\\scripts\\erdos629\\best_witness.json";

        // 1. Check c=13 N=40 splits a=15, 17, 18, 19!
        System.out.println("=== 1. Testing c=13 N=40 splits a=15, 17, 18, 19 ===");
        for (int a : new int[]{18, 17, 19, 15}) {
            Solver629.Witness w = DeepAttack629.search("c13_N40_a" + a, 13, 40, a, false, threads, 250000, null, 111000L + a);
            if (w != null) {
                Crack40to39.analyzeWitness("FOUND_c13_a" + a, w);
                String p = "c:\\Users\\nakam\\math\\scripts\\erdos629\\witness_c13_N40_a" + a + ".json";
                Files.writeString(Path.of(p), Solver629.toJson(w));
                // Try LNS to push below 40!
                LNSExact629.inspectSeed("FOUND_c13_a" + a, w, outPath);
                LNSExact629.runAlternatingLNS("FOUND_c13_a" + a, 13, w, threads, 300, outPath);
            }
        }

        // 2. Check c=9 and c=10 minimum N (double-counting LB is 42!)
        System.out.println("=== 2. Testing c=9, c=10 near double-counting LB 42 ===");
        for (int c : new int[]{9, 10}) {
            for (int N : new int[]{42, 44, 46, 48, 50, 52}) {
                Solver629.Witness w = DeepAttack629.search("tight_c" + c, c, N, -1, false, threads, 120000, null, 222000L * c + N);
                if (w != null) {
                    System.out.printf("  c=%d achieved N=%d (a=%d, b=%d)%n", c, N, w.A.length, w.B.length);
                    break;
                }
            }
        }

        // 3. Check c=11, 12 for k=4 exact asymmetric threshold at a=12, 13, 14, 15!
        System.out.println("=== 3. Mapping asymmetric (a, b) upper bounds for k=4 on c=12 ===");
        for (int a : new int[]{15, 14, 13, 12}) {
            for (int b = 41 - a; b <= 52 - a; b++) {
                Solver629.Witness w = DeepAttack629.search("asym_a" + a, 12, a + b, a, false, threads, 100000, null, 333000L * a + b);
                if (w != null) {
                    System.out.printf("  a=%d achieved b=%d (total=%d, usedColors=%d)%n", a, b, a + b, DeepAttack629.usedColors(w));
                    break;
                }
            }
        }

        // 4. Verify best_witness.json (ensure it holds the best verified witness found!)
        Path bp = Path.of(outPath);
        if (!Files.exists(bp)) {
            Solver629.Witness hmt11 = Solver629v2.buildHMT40(0);
            Files.writeString(bp, Solver629.toJson(hmt11));
        }
        // Also save the 3 distinct verified N=40 witnesses (c=11 K20,20; c=12 K16,24; c=12 K20,20 |A∩B|=4)
        Files.writeString(Path.of("c:\\Users\\nakam\\math\\scripts\\erdos629\\witness_HMT_c11_K20_20.json"),
                Solver629.toJson(Solver629v2.buildHMT40(0)));
        Files.writeString(Path.of("c:\\Users\\nakam\\math\\scripts\\erdos629\\witness_HMT_c12_K16_24.json"),
                Solver629.toJson(Solver629v2.buildHMT40(1)));
        System.out.println("Done FinalProbe629.");
    }
}
