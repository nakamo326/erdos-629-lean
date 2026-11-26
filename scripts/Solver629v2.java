import java.io.*;
import java.nio.file.*;
import java.util.*;
import java.util.concurrent.*;
import java.util.concurrent.atomic.*;

public class Solver629v2 {

    // Build exact HMT (1996) witness for k=4, N=40
    // mode=0: c=11 (using K_{3,3} on {8,9,10}), a=20, b=20
    // mode=1: c=12 (using K_{2,4} on {8,9,10,11}), a=16, b=24
    static Solver629.Witness buildHMT40(int mode) {
        List<Integer> A = new ArrayList<>();
        List<Integer> B = new ArrayList<>();
        // 4 pairs: {0,1}, {2,3}, {4,5}, {6,7}
        int[] pairs = { (1<<0)|(1<<1), (1<<2)|(1<<3), (1<<4)|(1<<5), (1<<6)|(1<<7) };
        // 16 transversals: even parity -> A, odd parity -> B
        for (int bits = 0; bits < 16; bits++) {
            int mask = 0;
            for (int i = 0; i < 4; i++) {
                int bit = (bits >> i) & 1;
                mask |= (1 << (2 * i + bit));
            }
            if ((Integer.bitCount(bits) & 1) == 0) A.add(mask);
            else B.add(mask);
        }
        if (mode == 0) {
            int[] A2 = { (1<<8)|(1<<9), (1<<8)|(1<<10), (1<<9)|(1<<10) };
            int[] B2 = { (1<<8)|(1<<9), (1<<8)|(1<<10), (1<<9)|(1<<10) };
            for (int p : pairs) {
                for (int x : A2) A.add(p | x);
                for (int y : B2) B.add(p | y);
            }
            return new Solver629.Witness(11, 4, toArr(A), toArr(B));
        } else {
            int[] A2 = { (1<<8)|(1<<9), (1<<10)|(1<<11) };
            int[] B2 = { (1<<8)|(1<<10), (1<<8)|(1<<11), (1<<9)|(1<<10), (1<<9)|(1<<11) };
            for (int p : pairs) {
                for (int x : A2) A.add(p | x);
                for (int y : B2) B.add(p | y);
            }
            return new Solver629.Witness(12, 4, toArr(A), toArr(B));
        }
    }

    static int[] toArr(List<Integer> list) {
        int[] a = new int[list.size()];
        for (int i = 0; i < a.length; i++) a[i] = list.get(i);
        return a;
    }

    // Hybrid SA + 1-element swap + Focused WalkSAT + True Local-Minimum Clause Weighting
    static class HybridSolver {
        final int c, k, N, full, numColorings;
        final int[] edgeMask;
        final int[] edgeSide;
        final short[] cov;
        final int[] ownerXor;
        final long[] breakW;
        final int[] weight;
        final int[] uncovList;
        final int[] uncovPos;
        int uncovSize;
        long totalUncovW;
        final SplittableRandom rng;
        final int fixedA;
        final int[] bitsBuf;
        final int[] candMasks;
        final int[] candSides;
        final int[] tabuUntil;
        int bestUncov = Integer.MAX_VALUE;
        int[] bestEdgeMask;
        int[] bestEdgeSide;

        HybridSolver(int c, int k, int N, int fixedA, long seed, int[] initA, int[] initB) {
            this.c = c;
            this.k = k;
            this.N = N;
            this.fixedA = fixedA;
            this.full = (1 << c) - 1;
            this.numColorings = 1 << c;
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
            this.totalUncovW = numColorings;
            for (int r = 0; r < numColorings; r++) {
                uncovList[r] = r;
                uncovPos[r] = r;
            }
            this.rng = new SplittableRandom(seed);
            this.bitsBuf = new int[c];
            this.candMasks = new int[4096];
            this.candSides = new int[4096];
            this.tabuUntil = new int[N];
            this.bestEdgeMask = new int[N];
            this.bestEdgeSide = new int[N];

            if (initA != null && initB != null) {
                int idx = 0;
                for (int m : initA) {
                    if (idx < N) { edgeSide[idx] = 0; edgeMask[idx] = m; addEdge(idx, 0, m); idx++; }
                }
                for (int m : initB) {
                    if (idx < N) { edgeSide[idx] = 1; edgeMask[idx] = m; addEdge(idx, 1, m); idx++; }
                }
            } else {
                int[] all = Solver629.generateAllKSets(c, k);
                // Smart greedy-ish random init
                for (int i = 0; i < N; i++) {
                    int side = (fixedA >= 0) ? (i < fixedA ? 0 : 1) : (i < N / 2 ? 0 : 1);
                    int mask = all[rng.nextInt(all.length)];
                    edgeSide[i] = side;
                    edgeMask[i] = mask;
                    addEdge(i, side, mask);
                }
            }
            recordBest();
        }

        void recordBest() {
            if (uncovSize < bestUncov) {
                bestUncov = uncovSize;
                System.arraycopy(edgeMask, 0, bestEdgeMask, 0, N);
                System.arraycopy(edgeSide, 0, bestEdgeSide, 0, N);
            }
        }

        void addUncov(int r) {
            uncovPos[r] = uncovSize;
            uncovList[uncovSize++] = r;
            totalUncovW += weight[r];
        }

        void removeUncov(int r) {
            int pos = uncovPos[r];
            int last = uncovList[--uncovSize];
            uncovList[pos] = last;
            uncovPos[last] = pos;
            totalUncovW -= weight[r];
        }

        void addEdge(int idx, int side, int mask) {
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

        void removeEdge(int idx, int side, int mask) {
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
            totalUncovW = 0;
            for (int r = 0; r < numColorings; r++) {
                int w = weight[r];
                if (w > 1) {
                    w = (w + 1) >> 1;
                    weight[r] = w;
                }
                if (cov[r] == 0) totalUncovW += w;
                else if (cov[r] == 1) breakW[ownerXor[r]] += w;
            }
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

        int genCandidates(int r, int allowedSide) {
            int count = 0;
            if (allowedSide == -1 || allowedSide == 0) {
                int m = extractBits(r);
                if (m >= 4) {
                    for (int i0 = 0; i0 < m - 3; i0++) {
                        int b0 = bitsBuf[i0];
                        for (int i1 = i0 + 1; i1 < m - 2; i1++) {
                            int b1 = b0 | bitsBuf[i1];
                            for (int i2 = i1 + 1; i2 < m - 1; i2++) {
                                int b2 = b1 | bitsBuf[i2];
                                for (int i3 = i2 + 1; i3 < m; i3++) {
                                    candMasks[count] = b2 | bitsBuf[i3];
                                    candSides[count] = 0;
                                    count++;
                                }
                            }
                        }
                    }
                }
            }
            if (allowedSide == -1 || allowedSide == 1) {
                int m = extractBits(full ^ r);
                if (m >= 4) {
                    for (int i0 = 0; i0 < m - 3; i0++) {
                        int b0 = bitsBuf[i0];
                        for (int i1 = i0 + 1; i1 < m - 2; i1++) {
                            int b1 = b0 | bitsBuf[i1];
                            for (int i2 = i1 + 1; i2 < m - 1; i2++) {
                                int b2 = b1 | bitsBuf[i2];
                                for (int i3 = i2 + 1; i3 < m; i3++) {
                                    candMasks[count] = b2 | bitsBuf[i3];
                                    candSides[count] = 1;
                                    count++;
                                }
                            }
                        }
                    }
                }
            }
            return count;
        }

        // Fast exact delta for swapping 1 element out of edge idx on its current side!
        // Returns delta in totalUncovW (negative = improvement)
        long evalOneElemSwap(int idx, int side, int oldMask, int bitOut, int bitIn) {
            int common = oldMask ^ bitOut; // 3-set
            int rem = full ^ (oldMask | bitIn); // c - 5 remaining bits
            long delta = 0;
            if (side == 0) {
                // Broken: R contains oldMask and NOT bitIn => (common | bitOut) | sub
                int baseOld = common | bitOut;
                int baseNew = common | bitIn;
                for (int sub = rem; ; sub = (sub - 1) & rem) {
                    int rOld = baseOld | sub;
                    if (cov[rOld] == 1) delta += weight[rOld];
                    int rNew = baseNew | sub;
                    if (cov[rNew] == 0) delta -= weight[rNew];
                    if (sub == 0) break;
                }
            } else {
                // Side B: R disjoint from oldMask (and contains bitIn) -> broken;
                // R disjoint from newMask (and contains bitOut) -> newly covered
                for (int sub = rem; ; sub = (sub - 1) & rem) {
                    int rOld = sub | bitIn;
                    if (cov[rOld] == 1) delta += weight[rOld];
                    int rNew = sub | bitOut;
                    if (cov[rNew] == 0) delta -= weight[rNew];
                    if (sub == 0) break;
                }
            }
            return delta;
        }

        Solver629.Witness extractWitness() {
            int ca = 0, cb = 0;
            for (int i = 0; i < N; i++) if (edgeSide[i] == 0) ca++; else cb++;
            int[] A = new int[ca], B = new int[cb];
            int ia = 0, ib = 0;
            for (int i = 0; i < N; i++) {
                if (edgeSide[i] == 0) A[ia++] = edgeMask[i];
                else B[ib++] = edgeMask[i];
            }
            return new Solver629.Witness(c, k, A, B);
        }

        // Run mixed 1-elem-swap SA/Tabu + Focused WalkSAT + PAWS
        Solver629.Witness run(int maxSteps, boolean useSA, AtomicBoolean stopFlag) {
            int maxW = 1;
            double T0 = 4.0, T1 = 0.15;
            for (int step = 1; step <= maxSteps; step++) {
                if (uncovSize == 0) {
                    recordBest();
                    return extractWitness();
                }
                if ((step & 1023) == 0 && stopFlag.get()) return null;

                if (useSA && rng.nextInt(100) < 65) {
                    // 1-element color swap move (fast exact delta!)
                    int idx = rng.nextInt(N);
                    int side = edgeSide[idx];
                    int oldMask = edgeMask[idx];
                    // Pick random bit in oldMask and random bit NOT in oldMask
                    int mIn = extractBits(oldMask);
                    int bitOut = bitsBuf[rng.nextInt(mIn)];
                    int mOut = extractBits(full ^ oldMask);
                    int bitIn = bitsBuf[rng.nextInt(mOut)];
                    long delta = evalOneElemSwap(idx, side, oldMask, bitOut, bitIn);
                    double progress = (double) step / maxSteps;
                    double T = T0 * Math.pow(T1 / T0, progress);
                    if (delta <= 0 || rng.nextDouble() < Math.exp(-delta / T)) {
                        int newMask = (oldMask ^ bitOut) | bitIn;
                        removeEdge(idx, side, oldMask);
                        edgeMask[idx] = newMask;
                        addEdge(idx, side, newMask);
                        if (uncovSize < bestUncov) recordBest();
                    }
                    continue;
                }

                // Focused WalkSAT / Breakout move:
                // Try best 1-elem swap OR full edge replacement targeting an uncovered coloring
                long beforeW = totalUncovW;
                int moveType = rng.nextInt(100);
                if (moveType < 45) {
                    // Pick an uncovered coloring R*, try ALL 1-elem swaps on edges that already share 3 elements with R* (or full^R*)!
                    int rStar = pickWeightedUncov();
                    long bestDelta = Long.MAX_VALUE;
                    int bestIdx = -1, bestNewMask = -1;
                    int ties = 0;
                    int rComp = full ^ rStar;
                    for (int i = 0; i < N; i++) {
                        if (tabuUntil[i] > step) continue;
                        int side = edgeSide[i];
                        int em = edgeMask[i];
                        int target = (side == 0) ? rStar : rComp;
                        int inter = em & target;
                        if (Integer.bitCount(inter) == 3) {
                            int bitOut = em ^ inter;
                            int avail = target ^ inter;
                            int x = avail;
                            while (x != 0) {
                                int bitIn = x & -x;
                                x ^= bitIn;
                                long d = evalOneElemSwap(i, side, em, bitOut, bitIn);
                                if (d < bestDelta) {
                                    bestDelta = d;
                                    bestIdx = i;
                                    bestNewMask = inter | bitIn;
                                    ties = 1;
                                } else if (d == bestDelta) {
                                    ties++;
                                    if (rng.nextInt(ties) == 0) {
                                        bestIdx = i;
                                        bestNewMask = inter | bitIn;
                                    }
                                }
                            }
                        }
                    }
                    if (bestIdx != -1 && (bestDelta <= 0 || rng.nextInt(100) < 35)) {
                        removeEdge(bestIdx, edgeSide[bestIdx], edgeMask[bestIdx]);
                        edgeMask[bestIdx] = bestNewMask;
                        addEdge(bestIdx, edgeSide[bestIdx], bestNewMask);
                        tabuUntil[bestIdx] = step + 2 + rng.nextInt(4);
                        if (uncovSize < bestUncov) recordBest();
                        if (totalUncovW >= beforeW && uncovSize > 0 && uncovSize <= 256) {
                            bumpWeights();
                            if (++maxW > 256) { smoothWeights(); maxW = 128; }
                        }
                        continue;
                    }
                }

                // Full edge replacement move: pick edge among small breakW, replace with best covering rStar
                int removeIdx = pickEdgeToRemove(step);
                int oldSide = edgeSide[removeIdx];
                int oldMask = edgeMask[removeIdx];
                removeEdge(removeIdx, oldSide, oldMask);

                int rStar = pickWeightedUncov();
                int allowedSide = (fixedA >= 0) ? oldSide : -1;
                int nCand = genCandidates(rStar, allowedSide);

                int chosenSide = oldSide, chosenMask = oldMask;
                if (nCand > 0) {
                    if (rng.nextInt(100) < 5) {
                        int pick = rng.nextInt(nCand);
                        chosenSide = candSides[pick];
                        chosenMask = candMasks[pick];
                    } else {
                        int stride = (uncovSize <= 256) ? 1 : (uncovSize / 256);
                        long bestGain = Long.MIN_VALUE;
                        int bestCi = 0, ties = 0;
                        for (int ci = 0; ci < nCand; ci++) {
                            int cm = candMasks[ci];
                            int cs = candSides[ci];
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
                            if (cs == oldSide && cm == oldMask) gain -= 2;
                            if (gain > bestGain) {
                                bestGain = gain;
                                bestCi = ci;
                                ties = 1;
                            } else if (gain == bestGain) {
                                ties++;
                                if (rng.nextInt(ties) == 0) bestCi = ci;
                            }
                        }
                        chosenSide = candSides[bestCi];
                        chosenMask = candMasks[bestCi];
                    }
                }

                edgeSide[removeIdx] = chosenSide;
                edgeMask[removeIdx] = chosenMask;
                addEdge(removeIdx, chosenSide, chosenMask);
                tabuUntil[removeIdx] = step + 2 + rng.nextInt(5);
                if (uncovSize < bestUncov) recordBest();

                // True local minimum detection -> PAWS bump!
                if (totalUncovW >= beforeW && uncovSize > 0 && uncovSize <= 256 && (step & 3) == 0) {
                    bumpWeights();
                    if (++maxW > 256) { smoothWeights(); maxW = 128; }
                }
            }
            return uncovSize == 0 ? extractWitness() : null;
        }

        int pickWeightedUncov() {
            if (uncovSize <= 64) {
                long pick = rng.nextLong(totalUncovW);
                for (int j = 0; j < uncovSize; j++) {
                    int r = uncovList[j];
                    pick -= weight[r];
                    if (pick < 0) return r;
                }
            }
            return uncovList[rng.nextInt(uncovSize)];
        }

        int pickEdgeToRemove(int step) {
            if (rng.nextInt(100) < 10) return rng.nextInt(N);
            // Tournament or minimum breakW among non-tabu
            long bestB = Long.MAX_VALUE;
            int bestI = -1, ties = 0;
            for (int i = 0; i < N; i++) {
                if (tabuUntil[i] > step) continue;
                long bw = breakW[i];
                if (bw < bestB) {
                    bestB = bw; bestI = i; ties = 1;
                } else if (bw == bestB) {
                    ties++;
                    if (rng.nextInt(ties) == 0) bestI = i;
                }
            }
            return bestI == -1 ? rng.nextInt(N) : bestI;
        }

        void bumpWeights() {
            for (int j = 0; j < uncovSize; j++) {
                int r = uncovList[j];
                weight[r]++;
                totalUncovW++;
            }
        }
    }

    static Solver629.Witness runBatch(String label, int c, int N, int fixedA, int threads, int steps,
                                      Solver629.Witness warmSeed, boolean mixSA, long baseSeed) throws Exception {
        ExecutorService pool = Executors.newFixedThreadPool(threads);
        AtomicBoolean stop = new AtomicBoolean(false);
        AtomicReference<Solver629.Witness> found = new AtomicReference<>(null);
        AtomicInteger minUncov = new AtomicInteger(Integer.MAX_VALUE);
        List<Future<?>> futs = new ArrayList<>();
        for (int t = 0; t < threads; t++) {
            final int tid = t;
            final long seed = baseSeed + t * 0x9E3779B97F4A7C15L;
            futs.add(pool.submit(() -> {
                int[] initA = null, initB = null;
                if (warmSeed != null) {
                    // Drop (warmSeed.total() - N) random edges from warmSeed
                    SplittableRandom r = new SplittableRandom(seed ^ 1234567L);
                    List<Integer> aList = new ArrayList<>();
                    List<Integer> bList = new ArrayList<>();
                    for (int m : warmSeed.A) aList.add(m);
                    for (int m : warmSeed.B) bList.add(m);
                    int drop = (aList.size() + bList.size()) - N;
                    for (int d = 0; d < drop; d++) {
                        int pick = r.nextInt(aList.size() + bList.size());
                        if (pick < aList.size()) aList.remove(pick);
                        else bList.remove(pick - aList.size());
                    }
                    initA = toArr(aList);
                    initB = toArr(bList);
                }
                boolean useSA = mixSA && ((tid & 1) == 1);
                HybridSolver s = new HybridSolver(c, 4, N, fixedA, seed, initA, initB);
                Solver629.Witness w = s.run(steps, useSA, stop);
                minUncov.accumulateAndGet(s.bestUncov, Math::min);
                if (w != null && Solver629.verify(w)) {
                    if (found.compareAndSet(null, w)) stop.set(true);
                }
            }));
        }
        for (Future<?> f : futs) f.get();
        pool.shutdown();
        Solver629.Witness w = found.get();
        System.out.printf("[%s] c=%d N=%d fixedA=%d -> %s (minUncov=%d)%n",
                label, c, N, fixedA,
                w != null ? ("FOUND a=" + w.A.length + " b=" + w.B.length + " VERIFIED") : "none",
                minUncov.get());
        return w;
    }

    public static void main(String[] args) throws Exception {
        String mode = args.length > 0 ? args[0] : "bench";
        int threads = Math.min(16, Runtime.getRuntime().availableProcessors());
        String outPath = "c:\\Users\\nakam\\math\\scripts\\erdos629\\best_witness.json";

        Solver629.Witness hmt11 = buildHMT40(0);
        Solver629.Witness hmt12 = buildHMT40(1);
        System.out.printf("HMT c=11 (a=%d,b=%d,N=%d) verified=%b%n",
                hmt11.A.length, hmt11.B.length, hmt11.total(), Solver629.verify(hmt11));
        System.out.printf("HMT c=12 (a=%d,b=%d,N=%d) verified=%b%n",
                hmt12.A.length, hmt12.B.length, hmt12.total(), Solver629.verify(hmt12));

        if (mode.equals("bench")) {
            // 1. Cold-start benchmark at N=40 on c=11, 12
            runBatch("cold40", 11, 40, -1, threads, 250000, null, true, 1001L);
            runBatch("cold40", 12, 40, -1, threads, 250000, null, true, 1002L);
            // 2. Warm-start from HMT40 targeting N=39 on c=11, 12, 13, 14
            for (int c : new int[]{11, 12, 13, 14}) {
                Solver629.Witness seed = (c == 11) ? hmt11 : hmt12;
                Solver629.Witness w = runBatch("warm39", c, 39, -1, threads, 300000, seed, true, 2000L + c);
                if (w != null) {
                    Files.writeString(Path.of(outPath), Solver629.toJson(w));
                    System.out.println("*** BREAKTHROUGH SAVED: " + outPath + " ***");
                    return;
                }
            }
            // 3. Cold-start N=39 with HybridSolver on c=11, 12, 13, 14
            for (int c : new int[]{11, 12, 13, 14}) {
                Solver629.Witness w = runBatch("cold39", c, 39, -1, threads, 300000, null, true, 3000L + c);
                if (w != null) {
                    Files.writeString(Path.of(outPath), Solver629.toJson(w));
                    System.out.println("*** BREAKTHROUGH SAVED: " + outPath + " ***");
                    return;
                }
            }
        } else if (mode.equals("splits")) {
            int c = Integer.parseInt(args[1]);
            int N = Integer.parseInt(args[2]);
            int steps = Integer.parseInt(args[3]);
            for (int a = 8; a <= N / 2; a++) {
                Solver629.Witness w = runBatch("split", c, N, a, threads, steps, null, true, 5000L * c + a * 97L);
                if (w != null) {
                    Files.writeString(Path.of(outPath), Solver629.toJson(w));
                    System.out.println("*** BREAKTHROUGH SAVED: " + outPath + " ***");
                    return;
                }
            }
        }
    }
}
