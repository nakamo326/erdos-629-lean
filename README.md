# Erdős Problem #629 in Lean 4: New Unconditional Lower Bounds on Bipartite List Choosability

[![Lean 4](https://img.shields.io/badge/Lean-v4.36.0-blue)](https://lean-lang.org/)
[![Mathlib4](https://img.shields.io/badge/Mathlib-v4.36.0-blue)](https://github.com/leanprover-community/mathlib4)
[![License](https://img.shields.io/badge/License-Apache_2.0-green.svg)](LICENSE)

A self-contained, zero-`sorry` Lean 4 + Mathlib4 formalization of **Erdős Problem #629** ([erdosproblems.com/629](https://www.erdosproblems.com/629)), introduced by Erdős, Rubin, and Taylor (1980):

> **Problem (Erdős–Rubin–Taylor 1980, Open):** Determine $`n(k)`$, the minimum number of vertices of a bipartite graph that is not $`k`$-choosable (list $`k`$-colorable).

Let $`m(k)`$ denote the **Property B number** — the minimum number of edges of a $`k`$-uniform hypergraph that is not $`2`$-colorable. Erdős, Rubin, and Taylor (1980) established $`m(k) \le n(k) \le 2m(k)`$, and Hanson, MacGillivray, and Toft (1996) proved $`n(k) \le k \cdot n(k - 2) + 2^k`$, giving $`n(2) = 6`$, $`n(3) = 14`$, and for $`k = 4`$ the long-standing open window $`23 = m(4) \le n(4) \le 40`$ (using Östergård 2014's $`m(4) = 23`$).

---

## Main Results Formalized & Machine-Verified

All **34 core theorems** in [`Erdos629/Main.lean`](Erdos629/Main.lean) compile with zero `sorry`s, zero warnings, and pass `#verify_proof`, confirming they depend **only on Lean 4's standard mathematical axioms** (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Main Unconditional Linear-Gap Lower Bound (`propertyBNumber_add_half_add_one_le_erdos629Number`)

$$
\forall k \ge 2,\qquad m(k) + \left\lfloor \frac{k}{2} \right\rfloor + 1 \le n(k).
$$

In particular, specializing to $`k = 4`$ (`propertyBNumber_four_add_three_le`):

$$
m(4) + 3 \le n(4).
$$

Combined with Östergård's (2014) theorem $`m(4) = 23`$, this immediately improves the cited lower bound $`n(4) \ge 23`$ to $`\mathbf{n(4) \ge 26}`$ — completely unconditionally and without invoking Thomassen's (1992) bounded-degree Property B theorem.

### 2. Color-Universe Double-Counting & Pruning (`double_counting_fin`, `card_add_card_ge_42_of_k4_le_ten`)

For any $`k`$-blocking pair $`(\mathcal{A}, \mathcal{B})`$ on $`c`$ colors and any $`r \ge k`$:

$$
\binom{c}{r} \le \lvert \mathcal{A} \rvert \binom{c - k}{r - k} + \lvert \mathcal{B} \rvert \binom{c - k}{r}.
$$

For $`k = 4`$, this proves no blocking pair on $`c \le 10`$ colors can have $`\lvert \mathcal{A} \rvert + \lvert \mathcal{B} \rvert < 42`$ (specifically, $`c \le 6`$ is impossible, $`c \in \{7, 8\} \implies \lvert \mathcal{A} \rvert + \lvert \mathcal{B} \rvert \ge 70`$, and $`c \in \{9, 10\} \implies \lvert \mathcal{A} \rvert + \lvert \mathcal{B} \rvert \ge 42`$), so any witness improving Hanson–MacGillivray–Toft's $`n(4) \le 40`$ strictly requires $`\mathbf{c \ge 11}`$ colors.

### 3. Additional Formalized Results

- **Exact Graph-to-Hypergraph Bridge**: Proves directly (not by fiat) that minimizing $`\lvert V(G) \rvert`$ over *all* finite bipartite simple graphs `G : SimpleGraph (Fin n)` with `¬ IsKChoosable G k` is equivalent to minimizing $`\lvert \mathcal{A} \rvert + \lvert \mathcal{B} \rvert`$ over $`k`$-blocking pairs, and is always realized by a complete bipartite graph $`K_{a,b}`$.
- **Degree-Threshold Bridge (`propertyBNumber_add_half_deg_le_erdos629Number`)**: If every $`k`$-uniform hypergraph of max degree $`\le D`$ has Property B, then $`m(k) + \lceil (D + 1) / 2 \rceil \le n(k)`$.
- **No-Pruning Lemma (`no_pruning_of_minimal_nonTwoColorable`)**: For $`k \ge 1`$, an edge-minimal non-2-colorable $`k`$-graph $`\mathcal{H}`$ admits no proper sub-blocking pair $`\mathcal{A}, \mathcal{B} \subseteq \mathcal{H}`$ (forcing $`\mathcal{A} = \mathcal{B} = \mathcal{H}`$).
- **Exact Small Values & Classical Bounds**: $`m(k) \le n(k) \le 2m(k)`$, $`n(0) = 1`$, $`n(1) = 2`$, $`n(2) = 6`$ (both $`K_{2,4}`$ upper bound and full lower bound that every bipartite graph on $`\le 5`$ vertices is $`2`$-choosable), HMT recursion $`n(k + 2) \le (k + 2) n(k) + 2^{k+2}`$ (giving $`n(3) \le 14`$ and $`n(4) \le 40`$), Step-1 recursion $`n(k + 1) \le (k + 1) n(k) + 2`$, and the pure-$`\mathbb{N}`$ biased-coin bound $`(p + q)^k < \lvert \mathcal{A} \rvert p^k + \lvert \mathcal{B} \rvert q^k`$ (yielding $`2^k + 1 \le n(k)`$ for $`k \ge 2`$).

---

## Proof Overview of m(k) + ⌊k / 2⌋ + 1 ≤ n(k)

The proof combines three completely elementary, self-contained ingredients:

1. **Star-Deletion / Intersecting-Subfamily Lemma (`not_hasPropertyB_sdiff_intersecting`, `propertyBNumber_add_deg_le`)**:
   Let $`(\mathcal{A}, \mathcal{B})`$ be a $`k`$-blocking pair and $`\mathcal{S} \subseteq \mathcal{A} \setminus \mathcal{B}`$ be any pairwise-intersecting subfamily. Then $`(\mathcal{A} \cup \mathcal{B}) \setminus \mathcal{S}`$ still fails Property B: any proper 2-coloring $`R`$ of $`(\mathcal{A} \cup \mathcal{B}) \setminus \mathcal{S}`$ avoids making any edge of $`\mathcal{B}`$ monochromatic, so blocking $`R`$ forces some $`e_1 \in \mathcal{S}`$ with $`e_1 \subseteq R`$ and blocking $`\overline{R}`$ forces some $`e_2 \in \mathcal{S}`$ disjoint from $`R`$, contradicting $`\neg\operatorname{Disjoint}(e_1, e_2)`$. Taking $`\mathcal{S}`$ to be the star of any color $`x`$ in $`\mathcal{A} \setminus \mathcal{B}`$ gives:

   $$
   m(k) + \deg_{\mathcal{A}}(x) \le \lvert \mathcal{A} \rvert + \lvert \mathcal{B} \rvert, \qquad m(k) + \deg_{\mathcal{B}}(x) \le \lvert \mathcal{A} \rvert + \lvert \mathcal{B} \rvert.
   $$

2. **Hall's Marriage Theorem 2-Matching Extraction (`exists_submatching_two`)**:
   If $`D \ge 1`$ and every edge of a family $`\mathcal{F}`$ has size $`\ge 2D`$ while every color has degree $`\le D`$ in $`\mathcal{F}`$, then double-counting incidences on $`\mathcal{F} \times \operatorname{Fin} 2`$ verifies Hall's condition directly. Applying Mathlib4's finite Hall's Marriage Theorem (`Finset.all_card_le_biUnion_card_iff_existsInjective'`) extracts a pairwise-disjoint family $`\mathcal{F}'`$ of $`2`$-element subsets with every $`e \in \mathcal{F}`$ containing some $`e' \in \mathcal{F}'`$.

3. **Property B of Two Matchings (`hasPropertyB_union_of_two_matchings`)**:
   If $`\lvert \mathcal{A} \rvert + \lvert \mathcal{B} \rvert \le m(k) + \lfloor k / 2 \rfloor`$, Step 1 forces $`\Delta(\mathcal{A}), \Delta(\mathcal{B}) \le D = \lfloor k / 2 \rfloor`$ (with $`2D \le k`$), so Step 2 extracts two 2-uniform matchings $`\mathcal{A}', \mathcal{B}'`$. Using the two matching involutions $`\sigma_{\mathcal{A}'}, \sigma_{\mathcal{B}'}`$ and the dihedral identity $`(\sigma_{\mathcal{B}'} \circ \sigma_{\mathcal{A}'})^m(\sigma_{\mathcal{A}'}((\sigma_{\mathcal{B}'} \circ \sigma_{\mathcal{A}'})^m(x))) = \sigma_{\mathcal{A}'}(x)`$, strong induction shows $`\mathcal{A}' \cup \mathcal{B}'`$ — and hence $`\mathcal{A} \cup \mathcal{B}`$ — has Property B, contradicting that $`(\mathcal{A}, \mathcal{B})`$ blocks all 2-colorings. $`\square`$

---

## Theorem Index (`Erdos629/Main.lean`)

All identifiers below live in namespace `Erdos629` and are checked by `#verify_proof`:

| Category | Lean Identifier | Statement / Role |
| :--- | :--- | :--- |
| **Bridge Theorems** | `not_isKChoosable_completeBipartite_iff` | $`\neg\operatorname{IsKChoosable}(K_{a,b}, k) \iff \exists \mathcal{A}, \mathcal{B},\ \lvert \mathcal{A} \rvert \le a \wedge \lvert \mathcal{B} \rvert \le b \wedge \operatorname{BlocksTwoColoring}(k, \mathcal{A}, \mathcal{B})`$ |
| | `existsNonChoosableBipartite_iff` | $`\operatorname{ExistsNonChoosableBipartite}(k, n) \iff \exists \mathcal{A}, \mathcal{B},\ \lvert \mathcal{A} \rvert + \lvert \mathcal{B} \rvert \le n \wedge \operatorname{BlocksTwoColoring}(k, \mathcal{A}, \mathcal{B})`$ |
| | `existsNonChoosableBipartite_iff_completeBipartite` | Reduction from arbitrary finite bipartite graphs on `Fin n` to $`K_{a,b}`$ |
| | `blocksTwoColoring_of_fin` | Lifts finite-universe `BlocksTwoColoringFin k c A B` to `BlocksTwoColoring k` |
| **Property B & ERT (1980)** | `hasPropertyB_iff_coloring` | `HasPropertyB H` $`\iff`$ existence of a Boolean 2-coloring of $`\mathbb{N}`$ |
| | `propertyBNumber_le_erdos629Number` | $`m(k) \le n(k)`$ |
| | `erdos629Number_le_two_mul_propertyBNumber` | $`n(k) \le 2m(k)`$ |
| **Exact Small Values** | `erdos629Number_zero` | $`n(0) = 1`$ |
| | `erdos629Number_one` | $`n(1) = 2`$ |
| | `not_isKChoosable_K24` | $`K_{2,4}`$ is not $`2`$-choosable |
| | `isKChoosable_two_of_card_le_five` | Every bipartite graph on $`\le 5`$ vertices is $`2`$-choosable |
| | `erdos629Number_two` | $`n(2) = 6`$ |
| **HMT (1996) Recursion** | `existsNonChoosableBipartite_hmt` | Constructive $`(k \mapsto k+2)`$ parity-transversal lift |
| | `erdos629Number_hmt` | $`n(k + 2) \le (k + 2) n(k) + 2^{k+2}`$ |
| | `erdos629Number_three_le` | $`n(3) \le 14`$ |
| | `erdos629Number_four_le` | $`n(4) \le 40`$ |
| **New Lower Bounds** | `not_hasPropertyB_sdiff_intersecting` | Deleting any intersecting $`\mathcal{S} \subseteq \mathcal{A} \setminus \mathcal{B}`$ preserves non-2-colorability |
| | `propertyBNumber_add_deg_le` | $`m(k) + \deg_{\mathcal{A}}(x) \le \lvert \mathcal{A} \rvert + \lvert \mathcal{B} \rvert`$ |
| | `propertyBNumber_add_one_le_erdos629Number` | $`\forall k \ge 1,\ m(k) + 1 \le n(k)`$ |
| | `no_pruning_of_minimal_nonTwoColorable` | For $`k \ge 1`$, edge-minimal $`\mathcal{H}`$ satisfies $`\mathcal{A} = \mathcal{B} = \mathcal{H}`$ |
| | `hasPropertyB_union_of_two_matchings` | Union of two matchings of edges of size $`\ge 2`$ has Property B |
| | `propertyBNumber_add_two_le_erdos629Number` | $`\forall k \ge 2,\ m(k) + 2 \le n(k)`$ |
| | `propertyBNumber_add_half_deg_le_erdos629Number` | Max degree $`\le D \implies`$ Property B yields $`m(k) + (D + 2)/2 \le n(k)`$ |
| | `exists_submatching_two` | Hall sub-matching extraction for edge size $`\ge 2D`$, max degree $`\le D`$ |
| | `hasPropertyB_union_of_maxDeg_le_half` | Union of two families with edge size $`\ge k`$ and max degree $`\le D`$ ($`2D \le k`$) has Property B |
| | `propertyBNumber_add_half_add_one_le_erdos629Number` | **Main theorem**: $`\forall k \ge 2,\ m(k) + k / 2 + 1 \le n(k)`$ |
| | `propertyBNumber_four_add_three_le` | **Corollary (k = 4)**: $`m(4) + 3 \le n(4)`$ |
| **Color-Universe Bounds** | `not_blocksTwoColoringFin_of_two_mul_gt` | $`c + 2 \le 2k \implies \neg\operatorname{BlocksTwoColoringFin}(k, c, \mathcal{A}, \mathcal{B})`$ |
| | `double_counting_fin` | $`\forall r \ge k,\ \binom{c}{r} \le \lvert \mathcal{A} \rvert \binom{c-k}{r-k} + \lvert \mathcal{B} \rvert \binom{c-k}{r}`$ |
| | `card_add_card_ge_42_of_k4_le_ten` | $`c \le 10 \implies \lvert \mathcal{A} \rvert + \lvert \mathcal{B} \rvert \ge 42`$ for $`k = 4`$ |
| **Biased-Coin & Step-1** | `biased_coin_bound` | $`\forall k \ge 2,\ p > 0,\ (p + q)^k < \lvert \mathcal{A} \rvert p^k + \lvert \mathcal{B} \rvert q^k`$ (pure $`\mathbb{N}`$) |
| | `two_pow_add_one_le_erdos629Number` | $`\forall k \ge 2,\ 2^k + 1 \le n(k)`$ |
| | `existsNonChoosableBipartite_step_one` | Constructive $`(k \mapsto k+1)`$ singleton lift |
| | `erdos629Number_step_one` | $`n(k + 1) \le (k + 1) n(k) + 2`$ |

---

## Novelty, Attribution & Literature Context

- **Classical results formalized for completeness**:
  - P. Erdős, A. L. Rubin, and H. Taylor (1980), *Choosability in graphs*, Proc. West Coast Conf. on Combinatorics, Graph Theory and Computing, Congr. Numer. 26, 125–157 ($`m(k) \le n(k) \le 2m(k)`$, $`n(2) = 6`$, biased-coin / first-moment bounds).
  - D. Hanson, G. MacGillivray, and B. Toft (1996), *Choosability of bipartite graphs*, Ars Combinatoria 44, 183–192 ($`n(3) = 14`$, recursion $`n(k) \le k \cdot n(k - 2) + 2^k`$, giving $`n(4) \le 40`$).
  - S. Fitzpatrick and G. MacGillivray (2003), *On the uniqueness of the smallest non-3-choosable bipartite graph*.
  - P. R. J. Östergård (2014), *On the minimum size of 4-uniform hypergraphs without property B*, Discrete Appl. Math. 163, 199–204 ($`m(4) = 23`$).
  - C. Thomassen (1992), *The even cycle problem for directed graphs*, J. Amer. Math. Soc. 5(2), 217–229 (every $`k`$-regular $`k`$-uniform hypergraph for $`k \ge 4`$ has Property B).
- **New separation bounds**: To our knowledge, neither the Star-Deletion inequality $`m(k) + \max(\Delta(\mathcal{A}), \Delta(\mathcal{B})) \le \lvert \mathcal{A} \rvert + \lvert \mathcal{B} \rvert`$, the unconditional linear separation $`m(k) + \lfloor k / 2 \rfloor + 1 \le n(k)`$, nor the resulting improvement $`n(4) \ge m(4) + 3 = 26`$ over the standard cited bound $`n(4) \ge m(4) = 23`$ appears in the published Erdős #629 literature. **If you know of an earlier reference proving any of these bounds, please open an issue or contact the author so we can credit it accurately.**

---

## Computational Exploration of the n(4) ≤ 39 Frontier (`scripts/`)

Alongside the formal proofs, `scripts/` contains 12 multi-threaded Java bitmask search programs (9 distinct search strategies) and 3 exhaustively verified $`N = 40`$ witness JSON files (`best_witness.json`, `witness_HMT_c11_K20_20.json`, `witness_HMT_c12_K16_24.json`). Every candidate witness is checked exhaustively across all $`2^c`$ subsets $`R \subseteq \{0, \dots, c-1\}`$.

Key empirical findings across $`c \in \{11, \dots, 19\}`$ (after pruning $`c \le 10`$ via `card_add_card_ge_42_of_k4_le_ten`):

- Cold-start solvers recover verified $`N = 40`$ witnesses ($`K_{20,20}`$ on $`c = 11`$, $`K_{16,24}`$ on $`c = 12`$, plus a third $`K_{20,20}`$ witness on $`c = 12`$ with $`\lvert \mathcal{A} \cap \mathcal{B} \rvert = 4`$) in under 2 seconds, as well as Östergård's $`m(4) = 23`$ hypergraph on $`c = 11`$.
- Across all 9 search families — Focused Dynamic Local Search / WalkSAT+PAWS (`Solver629.java`), hybrid SA + 1-element swaps (`Solver629v2.java`), fixed asymmetric splits (`LeadTester629.java`), 2-edge ruin-and-recreate and iterative compression (`DeepAttack629.java`, `Crack40to39.java`), exhaustive group-orbit search across 17 groups (`OrbitSearch629.java`), small-group orbit FDLS across 26 groups (`OrbitFDLS629.java`), dual-symmetry search $`\mathcal{B} = \sigma(\mathcal{A})`$ (`DualSymSearch629.java`), bilevel / exact set-cover LNS (`BilevelSolver629.java`, `LNSExact629.java`), and projective/affine/Östergård design completions (`DesignAttack629.java`, `FinalProbe629.java`) — **no witness with N ≤ 39 was found**, with local search repeatedly hitting a rigid `minUncov = 19` barrier at $`N = 39`$ (matching HMT's $`N = 40`$ minus one edge).

---

## Building & Verifying Locally

Requires [elan](https://github.com/leanprover/elan) (Lean 4 toolchain manager).

```bash
# Fetch prebuilt Mathlib4 oleans
lake exe cache get

# Build and verify all 34 theorems via #verify_proof
lake build
```

A clean build prints `[OK] 'Erdos629.<theorem>' uses only standard axioms: [propext, Classical.choice, Quot.sound]` for all 34 verified theorems and exits with zero errors and zero warnings.

---

## 日本語サマリー（Summary in Japanese）

本リポジトリは、**Erdős 問題 #629**（二部グラフが $`k`$-リスト彩色可能でないための最小頂点数 $`n(k)`$ を求める未解決問題）の Lean 4 + Mathlib4（v4.36.0）による完全形式化（`sorry` なし、標準公理のみ、`#verify_proof` 全 34 定理検証済み）および $`n(4) \le 39`$ フロンティアの計算機探索スクリプト群です。

- **主結果（無条件定理）**: すべての $`k \ge 2`$ に対して $`\mathbf{m(k) + \lfloor k / 2 \rfloor + 1 \le n(k)}`$ （`Erdos629.propertyBNumber_add_half_add_one_le_erdos629Number`）を Lean 4 で完全証明しました。特に $`k = 4`$ で $`\mathbf{m(4) + 3 \le n(4)}`$ （`Erdos629.propertyBNumber_four_add_three_le`）が得られ、Östergård (2014) の $`m(4) = 23`$ と合わせることで既知下界 $`n(4) \ge 23`$ を $`\mathbf{n(4) \ge 26}`$ へ引き上げます。
- **色数下界**: $`k = 4`$ において色数 $`c \le 10`$ では常に $`\lvert \mathcal{A} \rvert + \lvert \mathcal{B} \rvert \ge 42`$ （`Erdos629.card_add_card_ge_42_of_k4_le_ten`）を証明し、 $`n(4) \le 40`$ を更新するには $`c \ge 11`$ が必要であることを示しました。
- **再現方法**: `lake exe cache get && lake build` で全 34 定理の型チェックおよび公理検証（`#verify_proof`）を再現できます。
