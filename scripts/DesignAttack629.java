import java.io.*;
import java.nio.file.*;
import java.util.*;

public class DesignAttack629 {

    // PG(2, 3): cyclic difference set {0, 1, 3, 9} mod 13 (13 lines of size 4 on 13 points)
    static int[] buildPG23() {
        int[] base = {0, 1, 3, 9};
        int[] lines = new int[13];
        for (int i = 0; i < 13; i++) {
            int m = 0;
            for (int b : base) m |= (1 << ((b + i) % 13));
            lines[i] = m;
        }
        return lines;
    }

    // AG(2, 4): 16 points = F_4 x F_4, 20 lines of size 4 (5 parallel classes of 4 lines each)
    // F_4 = {0, 1, 2, 3} with + = XOR, * table:
    // 0*x = 0, 1*x = x, 2*2 = 3, 2*3 = 1, 3*3 = 2
    static int mulF4(int a, int b) {
        if (a == 0 || b == 0) return 0;
        if (a == 1) return b;
        if (b == 1) return a;
        if (a == 2 && b == 2) return 3;
        if (a == 3 && b == 3) return 2;
        return 1; // 2*3 or 3*2
    }

    static int[][] buildAG24Classes() {
        int[][] classes = new int[5][4];
        // 4 slope classes: y = m*x + c
        for (int slope = 0; slope < 4; slope++) {
            for (int intercept = 0; intercept < 4; intercept++) {
                int mask = 0;
                for (int x = 0; x < 4; x++) {
                    int y = mulF4(slope, x) ^ intercept;
                    mask |= (1 << (x * 4 + y));
                }
                classes[slope][intercept] = mask;
            }
        }
        // Vertical class: x = c
        for (int x = 0; x < 4; x++) {
            int mask = 0;
            for (int y = 0; y < 4; y++) mask |= (1 << (x * 4 + y));
            classes[4][x] = mask;
        }
        return classes;
    }

    static int[] flatten(int[][] classes, int numClasses) {
        int[] out = new int[numClasses * 4];
        int p = 0;
        for (int i = 0; i < numClasses; i++)
            for (int j = 0; j < 4; j++) out[p++] = classes[i][j];
        return out;
    }

    static void analyzeA(String name, int c, int[] A, String outPath) throws Exception {
        long t0 = System.currentTimeMillis();
        int[] targets = BilevelSolver629.maximalAFreeComplements(c, A);
        if (targets == null) {
            System.out.printf("[%s] c=%d |A|=%d -> INFEASIBLE (some A-free set has size > %d)%n", name, c, A.length, c - 4);
            return;
        }
        int[] sz = new int[c + 1];
        for (int t : targets) sz[Integer.bitCount(t)]++;
        System.out.printf("[%s] c=%d |A|=%d -> maxAFreeComps=%d sizes=%s (%dms)%n",
                name, c, A.length, targets.length, Arrays.toString(sz), System.currentTimeMillis() - t0);

        int[] all4 = Solver629.generateAllKSets(c, 4);
        SplittableRandom rng = new SplittableRandom(12345L + name.hashCode());
        int bestB = 999;
        int[] bestBArr = null;
        for (int trial = 0; trial < 20; trial++) {
            int[] B = BilevelSolver629.solveSetCoverB(c, targets, all4, 60, rng);
            if (B != null) {
                if (B.length < bestB) { bestB = B.length; bestBArr = B; }
                int[] B2 = BilevelSolver629.tightenB(c, targets, B, all4, 8000, rng);
                if (B2.length < bestB) {
                    bestB = B2.length; bestBArr = B2;
                    System.out.printf("  trial %d tightened |B|=%d -> TOTAL=%d%n", trial, bestB, A.length + bestB);
                }
            }
        }
        System.out.printf("  => [%s] BEST: a=%d, b=%d, TOTAL=%d%n", name, A.length, bestB, A.length + bestB);
        if (bestBArr != null && A.length + bestB < 40) {
            Solver629.Witness w = new Solver629.Witness(c, 4, A, bestBArr);
            boolean ok = Solver629.verify(w);
            System.out.println("  *** BREAKTHROUGH VERIFIED=" + ok + " TOTAL=" + w.total() + " ***");
            if (ok) Files.writeString(Path.of(outPath), Solver629.toJson(w));
        }
    }

    // Joint completion on top of fixed (A0, B0): find minimum extra sets (split across A and B) to cover all remaining colorings!
    static void completeJoint(String name, int c, int[] A0, int[] B0, int maxExtra, String outPath) throws Exception {
        int full = (1 << c) - 1;
        int numCol = 1 << c;
        List<Integer> uncov = new ArrayList<>();
        for (int r = 0; r < numCol; r++) {
            boolean ok = false;
            for (int a : A0) if ((r & a) == a) { ok = true; break; }
            if (!ok) {
                int br = full ^ r;
                for (int b : B0) if ((br & b) == b) { ok = true; break; }
            }
            if (!ok) uncov.add(r);
        }
        System.out.printf("[Joint %s] c=%d |A0|=%d |B0|=%d -> remaining uncovered colorings = %d%n",
                name, c, A0.length, B0.length, uncov.size());
        if (uncov.isEmpty()) {
            Solver629.Witness w = new Solver629.Witness(c, 4, A0, B0);
            System.out.println("  ALREADY COMPLETE! total=" + w.total() + " verified=" + Solver629.verify(w));
            return;
        }
        // Build candidate set: (side, mask) for all 4-sets
        int[] all4 = Solver629.generateAllKSets(c, 4);
        int uSize = uncov.size();
        int[] uArr = new int[uSize];
        for (int i = 0; i < uSize; i++) uArr[i] = uncov.get(i);

        // Greedy set cover on remaining uncovered colorings using (side 0, 4-set) or (side 1, 4-set)
        SplittableRandom rng = new SplittableRandom(777L + name.hashCode());
        int bestExtra = 999;
        List<Integer> bestExtraA = null, bestExtraB = null;
        for (int trial = 0; trial < 20; trial++) {
            boolean[] hit = new boolean[uSize];
            int rem = uSize;
            List<Integer> exA = new ArrayList<>(), exB = new ArrayList<>();
            while (rem > 0 && exA.size() + exB.size() < bestExtra) {
                int bestG = 0, bestSide = 0, bestM = 0, ties = 0;
                for (int m : all4) {
                    int gA = 0, gB = 0;
                    for (int i = 0; i < uSize; i++) {
                        if (!hit[i]) {
                            int r = uArr[i];
                            if ((r & m) == m) gA++;
                            if ((r & m) == 0) gB++;
                        }
                    }
                    if (gA > bestG) { bestG = gA; bestSide = 0; bestM = m; ties = 1; }
                    else if (gA == bestG && gA > 0 && rng.nextInt(++ties) == 0) { bestSide = 0; bestM = m; }
                    if (gB > bestG) { bestG = gB; bestSide = 1; bestM = m; ties = 1; }
                    else if (gB == bestG && gB > 0 && rng.nextInt(++ties) == 0) { bestSide = 1; bestM = m; }
                }
                if (bestG == 0) break;
                if (bestSide == 0) {
                    exA.add(bestM);
                    for (int i = 0; i < uSize; i++) if (!hit[i] && (uArr[i] & bestM) == bestM) { hit[i] = true; rem--; }
                } else {
                    exB.add(bestM);
                    for (int i = 0; i < uSize; i++) if (!hit[i] && (uArr[i] & bestM) == 0) { hit[i] = true; rem--; }
                }
            }
            if (rem == 0 && exA.size() + exB.size() < bestExtra) {
                bestExtra = exA.size() + exB.size();
                bestExtraA = exA; bestExtraB = exB;
                System.out.printf("  greedy trial %d: extra=%d (+%dA, +%dB) => TOTAL=%d%n",
                        trial, bestExtra, exA.size(), exB.size(), A0.length + B0.length + bestExtra);
            }
        }
        if (bestExtraA != null && A0.length + B0.length + bestExtra < 40) {
            int[] A = Arrays.copyOf(A0, A0.length + bestExtraA.size());
            for (int i = 0; i < bestExtraA.size(); i++) A[A0.length + i] = bestExtraA.get(i);
            int[] B = Arrays.copyOf(B0, B0.length + bestExtraB.size());
            for (int i = 0; i < bestExtraB.size(); i++) B[B0.length + i] = bestExtraB.get(i);
            Solver629.Witness w = new Solver629.Witness(c, 4, A, B);
            boolean ok = Solver629.verify(w);
            System.out.println("  *** BREAKTHROUGH VERIFIED=" + ok + " TOTAL=" + w.total() + " ***");
            if (ok) Files.writeString(Path.of(outPath), Solver629.toJson(w));
        }
    }

    public static void main(String[] args) throws Exception {
        String outPath = "c:\\Users\\nakam\\math\\scripts\\erdos629\\best_witness.json";

        // 1. PG(2, 3) on c = 13
        int[] pg23 = buildPG23();
        analyzeA("PG(2,3)", 13, pg23, outPath);
        completeJoint("PG(2,3)+PG(2,3)", 13, pg23, pg23, 25, outPath);

        // Also test PG(2,3) with B0 = sigma(PG(2,3)) for a transposition and non-automorphism!
        int[] swap01 = DualSymSearch629.involution(13, 1);
        int[] pg23s = new int[13];
        for (int i = 0; i < 13; i++) pg23s[i] = DualSymSearch629.applyPerm(pg23[i], swap01);
        completeJoint("PG(2,3)+swap01(PG)", 13, pg23, pg23s, 25, outPath);

        int[] swap2 = DualSymSearch629.involution(13, 2);
        int[] pg23s2 = new int[13];
        for (int i = 0; i < 13; i++) pg23s2[i] = DualSymSearch629.applyPerm(pg23[i], swap2);
        completeJoint("PG(2,3)+swap2(PG)", 13, pg23, pg23s2, 25, outPath);

        // 2. AG(2, 4) on c = 16!
        int[][] agClasses = buildAG24Classes();
        int[] ag20 = flatten(agClasses, 5);
        int[] ag16 = flatten(agClasses, 4);
        analyzeA("AG(2,4)_20lines", 16, ag20, outPath);
        analyzeA("AG(2,4)_16lines", 16, ag16, outPath);
        completeJoint("AG16+AG16", 16, ag16, ag16, 20, outPath);

        // Also try AG(2,4) with 2 classes in A, 3 classes in B, or swapped!
        int[] ag16s = new int[16];
        int[] p16 = DualSymSearch629.involution(16, 1);
        for (int i = 0; i < 16; i++) ag16s[i] = DualSymSearch629.applyPerm(ag16[i], p16);
        completeJoint("AG16+swap01(AG16)", 16, ag16, ag16s, 20, outPath);
        completeJoint("AG20+swap01(AG16)", 16, ag20, ag16s, 20, outPath);
    }
}
