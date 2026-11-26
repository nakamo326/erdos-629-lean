import java.io.*;
import java.nio.file.*;
import java.util.*;

public class OrbitSearch629 {

    // Compute canonical orbit representative under a permutation group given as array of permutations
    static int applyPerm(int mask, int[] perm) {
        int res = 0;
        while (mask != 0) {
            int b = Integer.numberOfTrailingZeros(mask);
            res |= (1 << perm[b]);
            mask &= mask - 1;
        }
        return res;
    }

    static List<int[]> cyclicGroup(int c, int blockLen) {
        // c must be divisible by blockLen; cycles each block of size blockLen simultaneously
        List<int[]> group = new ArrayList<>();
        int numBlocks = c / blockLen;
        for (int shift = 0; shift < blockLen; shift++) {
            int[] perm = new int[c];
            for (int blk = 0; blk < numBlocks; blk++) {
                int base = blk * blockLen;
                for (int i = 0; i < blockLen; i++) {
                    perm[base + i] = base + ((i + shift) % blockLen);
                }
            }
            group.add(perm);
        }
        return group;
    }

    static List<int[]> cyclicWithBlockSwap(int c, int blockLen) {
        // For c = 2 * blockLen: shift within both blocks + swap the two blocks
        List<int[]> group = new ArrayList<>();
        for (int swap = 0; swap < 2; swap++) {
            for (int shift = 0; shift < blockLen; shift++) {
                int[] perm = new int[c];
                for (int blk = 0; blk < 2; blk++) {
                    int srcBase = blk * blockLen;
                    int dstBase = (blk ^ swap) * blockLen;
                    for (int i = 0; i < blockLen; i++) {
                        perm[srcBase + i] = dstBase + ((i + shift) % blockLen);
                    }
                }
                group.add(perm);
            }
        }
        return group;
    }

    static List<int[]> dihedralGroup(int c) {
        List<int[]> group = new ArrayList<>();
        for (int rev = 0; rev < 2; rev++) {
            for (int shift = 0; shift < c; shift++) {
                int[] perm = new int[c];
                for (int i = 0; i < c; i++) {
                    int v = rev == 0 ? i : (c - 1 - i);
                    perm[i] = (v + shift) % c;
                }
                group.add(perm);
            }
        }
        return group;
    }

    static List<int[]> z4xZ4() {
        List<int[]> group = new ArrayList<>();
        for (int dx = 0; dx < 4; dx++) {
            for (int dy = 0; dy < 4; dy++) {
                int[] perm = new int[16];
                for (int x = 0; x < 4; x++) {
                    for (int y = 0; y < 4; y++) {
                        perm[x * 4 + y] = ((x + dx) & 3) * 4 + ((y + dy) & 3);
                    }
                }
                group.add(perm);
            }
        }
        return group;
    }

    static class Orbit {
        final int[] masks;
        final int size;
        Orbit(int[] masks) {
            this.masks = masks;
            this.size = masks.length;
        }
    }

    static List<Orbit> computeKSetOrbits(int c, int k, List<int[]> group) {
        int[] all = Solver629.generateAllKSets(c, k);
        Set<Integer> seen = new HashSet<>();
        List<Orbit> orbits = new ArrayList<>();
        for (int m : all) {
            if (seen.contains(m)) continue;
            Set<Integer> orb = new LinkedHashSet<>();
            for (int[] p : group) {
                int pm = applyPerm(m, p);
                orb.add(pm);
                seen.add(pm);
            }
            int[] arr = new int[orb.size()];
            int idx = 0;
            for (int x : orb) arr[idx++] = x;
            Arrays.sort(arr);
            orbits.add(new Orbit(arr));
        }
        return orbits;
    }

    // Check if an orbit combination (A_orbits, B_orbits) blocks ALL 2^c colorings
    // Optimized: precompute bitsets over coloring orbits!
    static void searchOrbits(String label, int c, int k, List<int[]> group, int maxTotal, int maxOrbitsEach) throws Exception {
        long t0 = System.currentTimeMillis();
        List<Orbit> orbits = computeKSetOrbits(c, k, group);
        int numOrb = orbits.size();
        int full = (1 << c) - 1;
        int numCol = 1 << c;

        // Compute coloring orbit representatives
        int[] colOrbId = new int[numCol];
        Arrays.fill(colOrbId, -1);
        List<Integer> repList = new ArrayList<>();
        for (int r = 0; r < numCol; r++) {
            if (colOrbId[r] != -1) continue;
            int id = repList.size();
            repList.add(r);
            for (int[] p : group) {
                colOrbId[applyPerm(r, p)] = id;
            }
        }
        int numColOrbs = repList.size();
        int[] reps = new int[numColOrbs];
        for (int i = 0; i < numColOrbs; i++) reps[i] = repList.get(i);

        // Precompute for each k-set orbit o:
        // bitset A_cov[o] of coloring orbits covered if o is placed in A
        // bitset B_cov[o] of coloring orbits covered if o is placed in B
        int words = (numColOrbs + 63) >>> 6;
        long[][] aCov = new long[numOrb][words];
        long[][] bCov = new long[numOrb][words];
        for (int o = 0; o < numOrb; o++) {
            int[] ms = orbits.get(o).masks;
            for (int id = 0; id < numColOrbs; id++) {
                int r = reps[id];
                int br = full ^ r;
                boolean hitA = false, hitB = false;
                for (int m : ms) {
                    if (!hitA && (r & m) == m) hitA = true;
                    if (!hitB && (br & m) == m) hitB = true;
                    if (hitA && hitB) break;
                }
                if (hitA) aCov[o][id >>> 6] |= (1L << (id & 63));
                if (hitB) bCov[o][id >>> 6] |= (1L << (id & 63));
            }
        }

        // Last word mask
        long lastMask = (numColOrbs & 63) == 0 ? -1L : ((1L << (numColOrbs & 63)) - 1L);

        // First: which single orbits or pairs of orbits are valid A-sides?
        // Remember Feasibility Lemma: A MUST cover every coloring with |R| >= c - k + 1 (i.e. |B| <= k - 1)!
        long[] mustA = new long[words];
        long[] mustB = new long[words];
        for (int id = 0; id < numColOrbs; id++) {
            int pop = Integer.bitCount(reps[id]);
            if (pop >= c - k + 1) mustA[id >>> 6] |= (1L << (id & 63));
            if (pop <= k - 1) mustB[id >>> 6] |= (1L << (id & 63));
        }

        System.out.printf("[%s] c=%d k=%d |G|=%d kOrbits=%d colOrbs=%d (prep %dms)%n",
                label, c, k, group.size(), numOrb, numColOrbs, System.currentTimeMillis() - t0);

        // Enumerate all feasible A-combinations of up to maxOrbitsEach orbits with size <= maxTotal/2 (or maxTotal - minB)
        // Store valid A sets that cover mustA, and valid B sets that cover mustB
        List<int[]> validA = new ArrayList<>();
        List<Integer> sizeA = new ArrayList<>();
        List<long[]> covA = new ArrayList<>();

        // Recursive enumeration of subsets of orbits up to maxOrbitsEach with total size <= maxTotal - 4
        int[] cur = new int[maxOrbitsEach];
        long[] curCov = new long[words];
        enumValid(0, 0, 0, maxOrbitsEach, maxTotal - 4, orbits, aCov, mustA, cur, curCov, validA, sizeA, covA);

        List<int[]> validB = new ArrayList<>();
        List<Integer> sizeB = new ArrayList<>();
        List<long[]> covB = new ArrayList<>();
        Arrays.fill(curCov, 0L);
        enumValid(0, 0, 0, maxOrbitsEach, maxTotal - 4, orbits, bCov, mustB, cur, curCov, validB, sizeB, covB);

        System.out.printf("  feasible A-combos=%d, feasible B-combos=%d%n", validA.size(), validB.size());

        int bestTotal = maxTotal + 1;
        int bestAi = -1, bestBi = -1;
        int bestUncov = Integer.MAX_VALUE;

        // Check pairs (ai, bi) with sizeA + sizeB < bestTotal
        for (int ai = 0; ai < validA.size(); ai++) {
            int sa = sizeA.get(ai);
            if (sa >= bestTotal) continue;
            long[] ca = covA.get(ai);
            for (int bi = 0; bi < validB.size(); bi++) {
                int sb = sizeB.get(bi);
                int tot = sa + sb;
                if (tot >= bestTotal) continue;
                long[] cb = covB.get(bi);
                boolean allCov = true;
                int uncov = 0;
                for (int w = 0; w < words - 1; w++) {
                    long miss = ~(ca[w] | cb[w]);
                    if (miss != 0L) {
                        allCov = false;
                        uncov += Long.bitCount(miss);
                        if (uncov >= bestUncov) break;
                    }
                }
                if (allCov) {
                    long miss = (~(ca[words - 1] | cb[words - 1])) & lastMask;
                    if (miss != 0L) {
                        allCov = false;
                        uncov += Long.bitCount(miss);
                    }
                }
                if (uncov < bestUncov) bestUncov = uncov;
                if (allCov) {
                    bestTotal = tot;
                    bestAi = ai;
                    bestBi = bi;
                    System.out.printf("  *** HIT! %s c=%d a=%d b=%d total=%d ***%n", label, c, sa, sb, tot);
                }
            }
        }

        if (bestAi != -1) {
            int[] A = expandOrbits(validA.get(bestAi), orbits);
            int[] B = expandOrbits(validB.get(bestBi), orbits);
            Solver629.Witness w = new Solver629.Witness(c, k, A, B);
            boolean ok = Solver629.verify(w);
            System.out.printf("  VERIFIED=%b total=%d (a=%d, b=%d)%n", ok, w.total(), A.length, B.length);
            if (ok) {
                String outFile = "c:\\Users\\nakam\\math\\scripts\\erdos629\\orbit_hit_" + label + "_c" + c + "_N" + w.total() + ".json";
                Files.writeString(Path.of(outFile), Solver629.toJson(w));
                System.out.println("  Saved to " + outFile);
            }
        } else {
            System.out.printf("  no hit <= %d (minUncovColOrbs=%d, elapsed=%dms)%n",
                    maxTotal, bestUncov, System.currentTimeMillis() - t0);
        }
    }

    static int[] expandOrbits(int[] orbIds, List<Orbit> orbits) {
        int total = 0;
        for (int id : orbIds) total += orbits.get(id).size;
        int[] res = new int[total];
        int p = 0;
        for (int id : orbIds) {
            for (int m : orbits.get(id).masks) res[p++] = m;
        }
        return res;
    }

    static void enumValid(int start, int depth, int curSize, int maxDepth, int maxSize,
                          List<Orbit> orbits, long[][] cov, long[] must,
                          int[] cur, long[] curCov,
                          List<int[]> outIds, List<Integer> outSizes, List<long[]> outCov) {
        // Check if curCov covers must
        if (depth > 0) {
            boolean ok = true;
            for (int w = 0; w < must.length; w++) {
                if ((curCov[w] & must[w]) != must[w]) { ok = false; break; }
            }
            if (ok) {
                outIds.add(Arrays.copyOf(cur, depth));
                outSizes.add(curSize);
                outCov.add(curCov.clone());
            }
        }
        if (depth == maxDepth) return;
        for (int i = start; i < orbits.size(); i++) {
            int ns = curSize + orbits.get(i).size;
            if (ns > maxSize) continue;
            long[] nextCov = new long[curCov.length];
            long[] ci = cov[i];
            for (int w = 0; w < curCov.length; w++) nextCov[w] = curCov[w] | ci[w];
            cur[depth] = i;
            enumValid(i + 1, depth + 1, ns, maxDepth, maxSize, orbits, cov, must, cur, nextCov, outIds, outSizes, outCov);
        }
    }

    public static void main(String[] args) throws Exception {
        // 1. Cyclic groups Z_c for c = 11..19 (maxTotal = 39)
        searchOrbits("Z11", 11, 4, cyclicGroup(11, 11), 39, 2);
        searchOrbits("Z12", 12, 4, cyclicGroup(12, 12), 39, 3);
        searchOrbits("Z13", 13, 4, cyclicGroup(13, 13), 39, 2);
        searchOrbits("Z14", 14, 4, cyclicGroup(14, 14), 39, 2);
        searchOrbits("Z15", 15, 4, cyclicGroup(15, 15), 39, 3);
        searchOrbits("Z16", 16, 4, cyclicGroup(16, 16), 39, 3);
        searchOrbits("Z17", 17, 4, cyclicGroup(17, 17), 39, 1);
        searchOrbits("Z18", 18, 4, cyclicGroup(18, 18), 39, 2);
        searchOrbits("Z19", 19, 4, cyclicGroup(19, 19), 39, 1);

        // 2. Two-block cyclic + block swap
        searchOrbits("Z6x2swap", 12, 4, cyclicWithBlockSwap(12, 6), 39, 3);
        searchOrbits("Z7x2swap", 14, 4, cyclicWithBlockSwap(14, 7), 39, 2);
        searchOrbits("Z8x2swap", 16, 4, cyclicWithBlockSwap(16, 8), 39, 2);
        searchOrbits("Z4xZ4", 16, 4, z4xZ4(), 39, 3);

        // 3. Dihedral groups D_c
        searchOrbits("D12", 12, 4, dihedralGroup(12), 39, 3);
        searchOrbits("D14", 14, 4, dihedralGroup(14), 39, 3);
        searchOrbits("D15", 15, 4, dihedralGroup(15), 39, 3);
        searchOrbits("D16", 16, 4, dihedralGroup(16), 39, 3);
    }
}
