module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
import Erdos629.Verify

/-!
# Erdős Problem #629 (Minimum Non-k-Choosable Bipartite Graph)

## Problem (Erdős–Rubin–Taylor 1980, Open)
Determine the minimum number of vertices `n(k)` of a bipartite graph that is not `k`-choosable
(list `k`-colorable).

## Results Formalized in This File (Zero `sorry`, Standard Axioms Only)
1. Exact graph-theoretic `k`-choosability (`IsKChoosable`) for `SimpleGraph V`,
   the existence predicate `ExistsNonChoosableBipartite k n`, and the exact minimum
   `erdos629Number k` (`n(k)`).
2. Hypergraph 2-coloring formulation `BlocksTwoColoring k A B` and its finite-universe
   variant `BlocksTwoColoringFin k c A B` with lifting lemma `blocksTwoColoring_of_fin`.
3. Exact bridge theorems:
   - `not_isKChoosable_completeBipartite_iff`: `K_{a,b}` is not `k`-choosable iff there exists
     a `k`-blocking pair `(A, B)` with `A.card ≤ a` and `B.card ≤ b`.
   - `existsNonChoosableBipartite_iff`: `ExistsNonChoosableBipartite k n` iff there exists
     a `k`-blocking pair `(A, B)` with `A.card + B.card ≤ n`.
   - `existsNonChoosableBipartite_iff_completeBipartite`: the minimum is always achieved by
     a complete bipartite graph `K_{a,b}`.
4. Property B (`HasPropertyB`, `propertyBNumber`) and the Erdős–Rubin–Taylor bounds
   `m(k) ≤ n(k) ≤ 2 * m(k)`.
5. Exact small values: `n(0) = 1`, `n(1) = 2`, and **`n(2) = 6`** (both upper bound via `K_{2,4}`
   and lower bound: every bipartite graph on `≤ 5` vertices is `2`-choosable).
6. Hanson–MacGillivray–Toft (1996) recursion:
   `n(k + 2) ≤ (k + 2) * n(k) + 2 ^ (k + 2)`, yielding `n(3) ≤ 14` and `n(4) ≤ 40`.
7. **New General Lower Bounds Beating `n(k) ≥ m(k)`**:
   - Star-Deletion / Intersecting-Subfamily Lemma (`not_hasPropertyB_sdiff_intersecting`,
     `propertyBNumber_add_deg_le`) and No-Pruning Lemma (`no_pruning_of_minimal_nonTwoColorable`).
   - Strict separation `n(k) ≥ m(k) + 1` for `k ≥ 1` (`propertyBNumber_add_one_le_erdos629Number`).
   - Two-matching Property B theorem (`hasPropertyB_union_of_two_matchings`) and
     **`n(k) ≥ m(k) + 2`** for `k ≥ 2` (`propertyBNumber_add_two_le_erdos629Number`).
   - Hall sub-matching extraction (`exists_submatching_two`), bounded-degree union Property B
     (`hasPropertyB_union_of_maxDeg_le_half`), and the **unconditional linear-gap theorem**
     **`n(k) ≥ m(k) + k / 2 + 1`** for all `k ≥ 2`
     (`propertyBNumber_add_half_add_one_le_erdos629Number`), yielding **`n(4) ≥ m(4) + 3`**
     (`propertyBNumber_four_add_three_le`, i.e., `n(4) ≥ 26` given Östergård's `m(4) = 23` alone).
   - General Degree-Threshold Bridge (`propertyBNumber_add_half_deg_le_erdos629Number`):
     if max degree `≤ D` implies Property B, then `n(k) ≥ m(k) + (D + 2) / 2`.
8. **Color-Universe Double-Counting Bounds** (`not_blocksTwoColoringFin_of_two_mul_gt`,
   `double_counting_fin`, and `card_add_card_ge_42_of_k4_le_ten`: for `k = 4`, no blocking pair
   on `c ≤ 10` colors can have `|A| + |B| < 42`).
9. **Pure-`ℕ` Biased-Coin Bound & Step-1 Recursion**:
   - `(p + q) ^ k < A.card * p ^ k + B.card * q ^ k` (`biased_coin_bound`), giving
     `2 ^ k + 1 ≤ n(k)` for `k ≥ 2` (`two_pow_add_one_le_erdos629Number`).
   - Step-1 recursion `n(k + 1) ≤ (k + 1) * n(k) + 2` (`erdos629Number_step_one`).
-/

public section

namespace Erdos629

open SimpleGraph

/-! ### 1. Graph-Theoretic k-Choosability -/

/-- A proper list coloring of a simple graph `G` with respect to list assignment `L`. -/
def IsProperListColoring {V : Type*} (G : SimpleGraph V) (L : V → Finset ℕ) (f : V → ℕ) : Prop :=
  (∀ v, f v ∈ L v) ∧ (∀ ⦃u v⦄, G.Adj u v → f u ≠ f v)

/-- A simple graph `G` is `k`-choosable (list `k`-colorable) if every assignment of lists
of size at least `k` admits a proper list coloring. -/
def IsKChoosable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v, k ≤ (L v).card) → ∃ f : V → ℕ, IsProperListColoring G L f

/-- There exists a bipartite simple graph on `n` vertices that is not `k`-choosable. -/
def ExistsNonChoosableBipartite (k n : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin n), G.IsBipartite ∧ ¬ IsKChoosable G k

/-- `k`-choosability is equivalent to requiring all lists to have exact cardinality `k`. -/
theorem isKChoosable_iff_card_eq {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    IsKChoosable G k ↔
      ∀ L : V → Finset ℕ, (∀ v, (L v).card = k) → ∃ f : V → ℕ, IsProperListColoring G L f := by
  constructor
  · intro h L hL
    exact h L (fun v => le_of_eq (hL v).symm)
  · intro h L hL
    classical
    choose L' hL'sub hL'card using fun v => Finset.exists_subset_card_eq (hL v)
    obtain ⟨f, hfmem, hfadj⟩ := h L' hL'card
    exact ⟨f, fun v => hL'sub v (hfmem v), hfadj⟩

/-- `k`-choosability is invariant under relabeling vertices along a bijection. -/
theorem isKChoosable_comap_equiv {V W : Type*} (G : SimpleGraph W) (e : V ≃ W) (k : ℕ) :
    IsKChoosable (G.comap e) k ↔ IsKChoosable G k := by
  constructor
  · intro h L hL
    obtain ⟨f, hfmem, hfadj⟩ := h (L ∘ e) (fun v => hL (e v))
    refine ⟨f ∘ e.symm, fun w => ?_, fun u v huv => ?_⟩
    · simpa using hfmem (e.symm w)
    · exact hfadj (by simpa [SimpleGraph.comap_adj] using huv)
  · intro h L hL
    obtain ⟨f, hfmem, hfadj⟩ := h (L ∘ e.symm) (fun w => hL (e.symm w))
    refine ⟨f ∘ e, fun v => ?_, fun u v huv => ?_⟩
    · simpa using hfmem (e v)
    · exact hfadj huv

/-! ### 2. Hypergraph 2-Coloring Formulation -/

/-- A pair `(A, B)` of `k`-uniform families of finite subsets of `ℕ` blocks all 2-colorings if
every finite set `R ⊆ ℕ` either contains some `a ∈ A` or is disjoint from some `b ∈ B`. -/
def BlocksTwoColoring (k : ℕ) (A B : Finset (Finset ℕ)) : Prop :=
  (∀ a ∈ A, a.card = k) ∧ (∀ b ∈ B, b.card = k) ∧
    ∀ R : Finset ℕ, (∃ a ∈ A, a ⊆ R) ∨ (∃ b ∈ B, Disjoint b R)

/-- Finite-universe version of `BlocksTwoColoring` on `Fin c` colors, convenient for verifying
explicit witnesses. -/
def BlocksTwoColoringFin (k c : ℕ) (A B : Finset (Finset (Fin c))) : Prop :=
  (∀ a ∈ A, a.card = k) ∧ (∀ b ∈ B, b.card = k) ∧
    ∀ R : Finset (Fin c), (∃ a ∈ A, a ⊆ R) ∨ (∃ b ∈ B, Disjoint b R)

/-- Symmetry of `BlocksTwoColoring` in the two families `A` and `B`. -/
theorem blocksTwoColoring_symm {k : ℕ} {A B : Finset (Finset ℕ)}
    (h : BlocksTwoColoring k A B) : BlocksTwoColoring k B A := by
  rcases h with ⟨hA, hB, hblk⟩
  refine ⟨hB, hA, fun R => ?_⟩
  let U : Finset ℕ := A.biUnion id ∪ B.biUnion id
  rcases hblk (U \ R) with ⟨a, ha, haR⟩ | ⟨b, hb, hbR⟩
  · right
    refine ⟨a, ha, Finset.disjoint_left.mpr fun x hxa hxR => ?_⟩
    have hx := haR hxa
    exact (Finset.mem_sdiff.mp hx).2 hxR
  · left
    refine ⟨b, hb, fun x hxb => ?_⟩
    by_contra hxR
    have hxU : x ∈ U := Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b, hb, hxb⟩)
    exact Finset.disjoint_left.mp hbR hxb (Finset.mem_sdiff.mpr ⟨hxU, hxR⟩)

/-- Lifting a finite-universe blocking pair on `Fin c` to `ℕ` preserves sizes and the blocking
property. -/
theorem blocksTwoColoring_of_fin {k c : ℕ} {A B : Finset (Finset (Fin c))}
    (h : BlocksTwoColoringFin k c A B) :
    BlocksTwoColoring k
      (A.image (Finset.map Fin.valEmbedding))
      (B.image (Finset.map Fin.valEmbedding)) := by
  rcases h with ⟨hA, hB, hblk⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
    simp [hA a' ha']
  · intro b hb
    rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
    simp [hB b' hb']
  · intro R
    let R' : Finset (Fin c) := Finset.univ.filter (fun x : Fin c => x.val ∈ R)
    rcases hblk R' with ⟨a', ha', ha'R⟩ | ⟨b', hb', hb'R⟩
    · left
      refine ⟨a'.map Fin.valEmbedding, Finset.mem_image_of_mem _ ha', fun x hx => ?_⟩
      rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
      exact (Finset.mem_filter.mp (ha'R hy)).2
    · right
      refine ⟨b'.map Fin.valEmbedding, Finset.mem_image_of_mem _ hb', ?_⟩
      refine Finset.disjoint_left.mpr fun x hxb hxR => ?_
      rcases Finset.mem_map.mp hxb with ⟨y, hy, rfl⟩
      exact Finset.disjoint_left.mp hb'R hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxR⟩)

/-- Lifting a finite-universe family along `Fin.valEmbedding` preserves its cardinality. -/
theorem card_image_map_valEmbedding {c : ℕ} (A : Finset (Finset (Fin c))) :
    (A.image (Finset.map Fin.valEmbedding)).card = A.card :=
  Finset.card_image_of_injective A (Finset.map_injective Fin.valEmbedding)

/-! ### 3. Exact Bridge Between Bipartite List Coloring and Hypergraph Blocking -/

private lemma exists_surj_of_card_le {α : Type*} {S : Finset α} {n : ℕ}
    (hne : S.Nonempty) (hle : S.card ≤ n) :
    ∃ g : Fin n → α, (∀ i, g i ∈ S) ∧ (∀ x ∈ S, ∃ i, g i = x) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  let e : S ≃ Fin S.card := S.equivFin
  refine ⟨fun i => if hi : i.val < S.card then (e.symm ⟨i.val, hi⟩).val else x₀, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs with hi
    · exact (e.symm ⟨i.val, hi⟩).prop
    · exact hx₀
  · intro x hx
    let j : Fin S.card := e ⟨x, hx⟩
    refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hle⟩, ?_⟩
    simp [j, e]

/-- **Bridge Theorem (Complete Bipartite Graphs)**:
`K_{a,b}` is not `k`-choosable if and only if there exists a `k`-blocking pair `(A, B)` with
`A.card ≤ a` and `B.card ≤ b`. -/
theorem not_isKChoosable_completeBipartite_iff (k a b : ℕ) :
    ¬ IsKChoosable (completeBipartiteGraph (Fin a) (Fin b)) k ↔
      ∃ A B : Finset (Finset ℕ), A.card ≤ a ∧ B.card ≤ b ∧ BlocksTwoColoring k A B := by
  classical
  rw [isKChoosable_iff_card_eq]
  constructor
  · intro hnot
    push Not at hnot
    obtain ⟨L, hLcard, hno⟩ := hnot
    let A : Finset (Finset ℕ) := Finset.univ.image (fun i : Fin a => L (Sum.inl i))
    let B : Finset (Finset ℕ) := Finset.univ.image (fun j : Fin b => L (Sum.inr j))
    refine ⟨A, B, ?_, ?_, ?_, ?_, ?_⟩
    · exact (Finset.card_image_le).trans (by simp)
    · exact (Finset.card_image_le).trans (by simp)
    · intro s hs
      rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩
      exact hLcard (Sum.inl i)
    · intro t ht
      rcases Finset.mem_image.mp ht with ⟨j, _, rfl⟩
      exact hLcard (Sum.inr j)
    · intro R
      by_contra hneither
      push Not at hneither
      rcases hneither with ⟨hA, hB⟩
      have hL_left : ∀ i : Fin a, ∃ c ∈ L (Sum.inl i), c ∉ R := by
        intro i
        have hnot_sub : ¬ L (Sum.inl i) ⊆ R :=
          hA (L (Sum.inl i)) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        exact Finset.not_subset.mp hnot_sub
      have hL_right : ∀ j : Fin b, ∃ c ∈ L (Sum.inr j), c ∈ R := by
        intro j
        have hnot_disj : ¬ Disjoint (L (Sum.inr j)) R :=
          hB (L (Sum.inr j)) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        rw [Finset.not_disjoint_iff] at hnot_disj
        exact hnot_disj
      choose fL hfL_mem hfL_nR using hL_left
      choose fR hfR_mem hfR_R using hL_right
      let f : Fin a ⊕ Fin b → ℕ := Sum.elim fL fR
      apply hno f
      refine ⟨?_, ?_⟩
      · rintro (i | j)
        · exact hfL_mem i
        · exact hfR_mem j
      · rintro (i | j) (i' | j') hadj
        · simp [completeBipartiteGraph] at hadj
        · intro heq
          dsimp [f] at heq
          exact hfL_nR i (heq ▸ hfR_R j')
        · intro heq
          dsimp [f] at heq
          exact hfL_nR i' (heq.symm ▸ hfR_R j)
        · simp [completeBipartiteGraph] at hadj
  · rintro ⟨A, B, ha, hb, hAcard, hBcard, hblk⟩ hch
    have hgA : ∃ gA : Fin a → Finset ℕ,
        (∀ i, (gA i).card = k) ∧ (∀ s ∈ A, ∃ i, gA i = s) := by
      by_cases hAne : A.Nonempty
      · obtain ⟨gA, hmem, hsurj⟩ := exists_surj_of_card_le hAne ha
        exact ⟨gA, fun i => hAcard _ (hmem i), hsurj⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hAne
        exact ⟨fun _ => Finset.range k, fun _ => Finset.card_range k, by simp [hAne]⟩
    have hgB : ∃ gB : Fin b → Finset ℕ,
        (∀ j, (gB j).card = k) ∧ (∀ t ∈ B, ∃ j, gB j = t) := by
      by_cases hBne : B.Nonempty
      · obtain ⟨gB, hmem, hsurj⟩ := exists_surj_of_card_le hBne hb
        exact ⟨gB, fun j => hBcard _ (hmem j), hsurj⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hBne
        exact ⟨fun _ => Finset.range k, fun _ => Finset.card_range k, by simp [hBne]⟩
    obtain ⟨gA, hgAcard, hgAsurj⟩ := hgA
    obtain ⟨gB, hgBcard, hgBsurj⟩ := hgB
    let L : Fin a ⊕ Fin b → Finset ℕ := Sum.elim gA gB
    have hLcard : ∀ v, (L v).card = k := by
      rintro (i | j)
      · exact hgAcard i
      · exact hgBcard j
    obtain ⟨f, hfmem, hfadj⟩ := hch L hLcard
    let R : Finset ℕ := Finset.univ.image (fun j : Fin b => f (Sum.inr j))
    rcases hblk R with ⟨s, hsA, hsR⟩ | ⟨t, htB, htR⟩
    · obtain ⟨i, hi⟩ := hgAsurj s hsA
      have hfi_s : f (Sum.inl i) ∈ s := hi ▸ hfmem (Sum.inl i)
      have hfi_R : f (Sum.inl i) ∈ R := hsR hfi_s
      rcases Finset.mem_image.mp hfi_R with ⟨j, _, hj⟩
      exact hfadj (by simp [completeBipartiteGraph]) hj.symm
    · obtain ⟨j, hj⟩ := hgBsurj t htB
      have hfj_t : f (Sum.inr j) ∈ t := hj ▸ hfmem (Sum.inr j)
      have hfj_R : f (Sum.inr j) ∈ R := Finset.mem_image_of_mem _ (Finset.mem_univ j)
      exact Finset.disjoint_left.mp htR hfj_t hfj_R

/-- **Bridge Theorem (General Bipartite Graphs)**:
There exists a non-`k`-choosable bipartite graph on `n` vertices if and only if there exists
a `k`-blocking pair `(A, B)` with `A.card + B.card ≤ n`. -/
theorem existsNonChoosableBipartite_iff (k n : ℕ) :
    ExistsNonChoosableBipartite k n ↔
      ∃ A B : Finset (Finset ℕ), A.card + B.card ≤ n ∧ BlocksTwoColoring k A B := by
  classical
  constructor
  · rintro ⟨G, ⟨c⟩, hnot⟩
    rw [isKChoosable_iff_card_eq] at hnot
    push Not at hnot
    obtain ⟨L, hLcard, hno⟩ := hnot
    let V0 : Finset (Fin n) := Finset.univ.filter (fun v => c v = 0)
    let V1 : Finset (Fin n) := Finset.univ.filter (fun v => c v = 1)
    let A : Finset (Finset ℕ) := V0.image L
    let B : Finset (Finset ℕ) := V1.image L
    have hV01_disj : Disjoint V0 V1 := by
      refine Finset.disjoint_left.mpr fun v hv0 hv1 => ?_
      have h0 := (Finset.mem_filter.mp hv0).2
      have h1 := (Finset.mem_filter.mp hv1).2
      rw [h0] at h1
      exact absurd h1 (by decide)
    have hV01_card : V0.card + V1.card ≤ n := by
      rw [← Finset.card_union_of_disjoint hV01_disj]
      exact (Finset.card_le_univ _).trans (by simp)
    refine ⟨A, B, ?_, ?_, ?_, ?_⟩
    · exact (Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans hV01_card
    · intro s hs
      rcases Finset.mem_image.mp hs with ⟨v, _, rfl⟩
      exact hLcard v
    · intro t ht
      rcases Finset.mem_image.mp ht with ⟨v, _, rfl⟩
      exact hLcard v
    · intro R
      by_contra hneither
      push Not at hneither
      rcases hneither with ⟨hA, hB⟩
      have hpick : ∀ v : Fin n,
          ∃ x ∈ L v, (c v = 0 → x ∉ R) ∧ (c v = 1 → x ∈ R) := by
        intro v
        have hcv2 : c v = 0 ∨ c v = 1 := by
          have := (c v).isLt
          omega
        rcases hcv2 with hcv | hcv
        · have hv0 : v ∈ V0 := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hcv⟩
          have hnot_sub : ¬ L v ⊆ R := hA (L v) (Finset.mem_image_of_mem L hv0)
          obtain ⟨x, hxL, hxR⟩ := Finset.not_subset.mp hnot_sub
          exact ⟨x, hxL, fun _ => hxR, fun h => absurd (hcv.symm.trans h) (by decide)⟩
        · have hv1 : v ∈ V1 := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hcv⟩
          have hnot_disj : ¬ Disjoint (L v) R := hB (L v) (Finset.mem_image_of_mem L hv1)
          obtain ⟨x, hxL, hxR⟩ := Finset.not_disjoint_iff.mp hnot_disj
          exact ⟨x, hxL, fun h => absurd (h.symm.trans hcv) (by decide), fun _ => hxR⟩
      choose f hfmem hf0 hf1 using hpick
      apply hno f
      refine ⟨hfmem, fun u v huv heq => ?_⟩
      have hcne : c u ≠ c v := c.valid huv
      have hcu2 : c u = 0 ∨ c u = 1 := by have := (c u).isLt; omega
      have hcv2 : c v = 0 ∨ c v = 1 := by have := (c v).isLt; omega
      rcases hcu2 with hcu | hcu <;> rcases hcv2 with hcv | hcv
      · exact hcne (hcu.trans hcv.symm)
      · exact (hf0 u hcu) (heq ▸ hf1 v hcv)
      · exact (hf0 v hcv) (heq.symm ▸ hf1 u hcu)
      · exact hcne (hcu.trans hcv.symm)
  · rintro ⟨A, B, hab, hblk⟩
    let a := A.card
    let b := n - A.card
    have hsum : a + b = n := Nat.add_sub_of_le (le_trans (Nat.le_add_right _ _) hab)
    have hb : B.card ≤ b := Nat.le_sub_of_add_le' hab
    have hK : ¬ IsKChoosable (completeBipartiteGraph (Fin a) (Fin b)) k :=
      (not_isKChoosable_completeBipartite_iff k a b).mpr ⟨A, B, le_rfl, hb, hblk⟩
    let e : Fin n ≃ Fin a ⊕ Fin b := (finCongr hsum.symm).trans finSumFinEquiv.symm
    let G : SimpleGraph (Fin n) := (completeBipartiteGraph (Fin a) (Fin b)).comap e
    refine ⟨G, ?_, ?_⟩
    · obtain ⟨c⟩ := IsBipartite.completeBipartiteGraph (Fin a) (Fin b)
      exact ⟨c.comp (SimpleGraph.Hom.comap e _)⟩
    · rwa [isKChoosable_comap_equiv]

/-- A non-`k`-choosable bipartite graph on `n` vertices exists if and only if some complete
bipartite graph `K_{a,b}` with `a + b = n` is not `k`-choosable. -/
theorem existsNonChoosableBipartite_iff_completeBipartite (k n : ℕ) :
    ExistsNonChoosableBipartite k n ↔
      ∃ a b : ℕ, a + b = n ∧ ¬ IsKChoosable (completeBipartiteGraph (Fin a) (Fin b)) k := by
  rw [existsNonChoosableBipartite_iff]
  constructor
  · rintro ⟨A, B, hab, hblk⟩
    refine ⟨A.card, n - A.card, Nat.add_sub_of_le (le_trans (Nat.le_add_right _ _) hab), ?_⟩
    exact (not_isKChoosable_completeBipartite_iff k _ _).mpr
      ⟨A, B, le_rfl, Nat.le_sub_of_add_le' hab, hblk⟩
  · rintro ⟨a, b, rfl, hK⟩
    obtain ⟨A, B, ha, hb, hblk⟩ := (not_isKChoosable_completeBipartite_iff k a b).mp hK
    exact ⟨A, B, Nat.add_le_add ha hb, hblk⟩

/-- Monotonicity of `ExistsNonChoosableBipartite` in the vertex count `n`. -/
theorem existsNonChoosableBipartite_mono {k m n : ℕ} (hmn : m ≤ n)
    (hm : ExistsNonChoosableBipartite k m) : ExistsNonChoosableBipartite k n := by
  rw [existsNonChoosableBipartite_iff] at hm ⊢
  obtain ⟨A, B, hab, hblk⟩ := hm
  exact ⟨A, B, hab.trans hmn, hblk⟩

/-! ### 4. Property B (`m(k)`) and the Erdős–Rubin–Taylor Bounds `m(k) ≤ n(k) ≤ 2 m(k)` -/

/-- A finite hypergraph `H` has Property B (is 2-colorable) if there exists a finite set `R ⊆ ℕ`
that neither contains nor is disjoint from any edge of `H`. -/
def HasPropertyB (H : Finset (Finset ℕ)) : Prop :=
  ∃ R : Finset ℕ, (∀ e ∈ H, ¬ e ⊆ R) ∧ (∀ e ∈ H, ¬ Disjoint e R)

/-- Property B is equivalent to the existence of a Boolean 2-coloring of `ℕ` with no monochromatic
edge in `H`. -/
theorem hasPropertyB_iff_coloring (H : Finset (Finset ℕ)) :
    HasPropertyB H ↔
      ∃ f : ℕ → Bool, ∀ e ∈ H, (∃ x ∈ e, f x = true) ∧ (∃ x ∈ e, f x = false) := by
  classical
  constructor
  · rintro ⟨R, hR1, hR2⟩
    refine ⟨fun x => decide (x ∈ R), fun e he => ⟨?_, ?_⟩⟩
    · obtain ⟨x, hxe, hxR⟩ := Finset.not_disjoint_iff.mp (hR2 e he)
      exact ⟨x, hxe, by simp [hxR]⟩
    · obtain ⟨x, hxe, hxR⟩ := Finset.not_subset.mp (hR1 e he)
      exact ⟨x, hxe, by simp [hxR]⟩
  · rintro ⟨f, hf⟩
    let U : Finset ℕ := H.biUnion id
    let R : Finset ℕ := U.filter (fun x => f x = true)
    refine ⟨R, fun e he hsub => ?_, fun e he hdisj => ?_⟩
    · obtain ⟨_, x, hxe, hxf⟩ := hf e he
      have hxR := hsub hxe
      have hxt := (Finset.mem_filter.mp hxR).2
      rw [hxf] at hxt
      exact absurd hxt (by decide)
    · obtain ⟨⟨x, hxe, hxt⟩, _⟩ := hf e he
      have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨e, he, hxe⟩
      have hxR : x ∈ R := Finset.mem_filter.mpr ⟨hxU, hxt⟩
      exact Finset.disjoint_left.mp hdisj hxe hxR

/-- There exists a `k`-uniform hypergraph of size at most `m` without Property B. -/
def ExistsNonTwoColorable (k m : ℕ) : Prop :=
  ∃ H : Finset (Finset ℕ), H.card ≤ m ∧ (∀ e ∈ H, e.card = k) ∧ ¬ HasPropertyB H

/-- Every `k` admits a `k`-uniform hypergraph without Property B (the complete `k`-graph on
`2k - 1` vertices for `k ≥ 1`, and `{∅}` for `k = 0`). -/
theorem exists_nonTwoColorable (k : ℕ) : ∃ m : ℕ, ExistsNonTwoColorable k m := by
  classical
  cases k with
  | zero =>
    refine ⟨1, {∅}, by simp, by simp, ?_⟩
    rintro ⟨R, hR, _⟩
    exact hR ∅ (by simp) (Finset.empty_subset R)
  | succ k =>
    let U : Finset ℕ := Finset.range (2 * k + 1)
    let H : Finset (Finset ℕ) := U.powersetCard (k + 1)
    refine ⟨H.card, H, le_rfl, fun e he => (Finset.mem_powersetCard.mp he).2, ?_⟩
    rintro ⟨R, hR1, hR2⟩
    have hsplit : (U ∩ R).card + (U \ R).card = 2 * k + 1 := by
      rw [Finset.card_inter_add_card_sdiff]
      exact Finset.card_range (2 * k + 1)
    by_cases h1 : k + 1 ≤ (U ∩ R).card
    · obtain ⟨e, hesub, hecard⟩ := Finset.exists_subset_card_eq h1
      have heH : e ∈ H := Finset.mem_powersetCard.mpr
        ⟨hesub.trans Finset.inter_subset_left, hecard⟩
      exact hR1 e heH (hesub.trans Finset.inter_subset_right)
    · have h2 : k + 1 ≤ (U \ R).card := by omega
      obtain ⟨e, hesub, hecard⟩ := Finset.exists_subset_card_eq h2
      have heH : e ∈ H := Finset.mem_powersetCard.mpr
        ⟨hesub.trans Finset.sdiff_subset, hecard⟩
      exact hR2 e heH (Finset.disjoint_of_subset_left hesub Finset.sdiff_disjoint)

/-- A `k`-uniform non-2-colorable hypergraph of size `m` yields a non-`k`-choosable bipartite
graph on `2m` vertices (take `A = B = H`). -/
theorem existsNonChoosableBipartite_of_nonTwoColorable {k m : ℕ}
    (h : ExistsNonTwoColorable k m) : ExistsNonChoosableBipartite k (2 * m) := by
  rw [existsNonChoosableBipartite_iff]
  obtain ⟨H, hcard, hunif, hnoB⟩ := h
  refine ⟨H, H, by omega, hunif, hunif, fun R => ?_⟩
  by_contra hneither
  push Not at hneither
  exact hnoB ⟨R, hneither.1, hneither.2⟩

/-- A non-`k`-choosable bipartite graph on `n` vertices yields a `k`-uniform non-2-colorable
hypergraph of size at most `n` (take `H = A ∪ B`). -/
theorem existsNonTwoColorable_of_nonChoosableBipartite {k n : ℕ}
    (h : ExistsNonChoosableBipartite k n) : ExistsNonTwoColorable k n := by
  classical
  rw [existsNonChoosableBipartite_iff] at h
  obtain ⟨A, B, hab, hA, hB, hblk⟩ := h
  refine ⟨A ∪ B, (Finset.card_union_le A B).trans hab, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_union.mp he with heA | heB
    · exact hA e heA
    · exact hB e heB
  · rintro ⟨R, hR1, hR2⟩
    rcases hblk R with ⟨a, ha, haR⟩ | ⟨b, hb, hbR⟩
    · exact hR1 a (Finset.mem_union_left B ha) haR
    · exact hR2 b (Finset.mem_union_right A hb) hbR

/-- Every `k` admits a non-`k`-choosable bipartite graph. -/
theorem exists_nonChoosableBipartite (k : ℕ) : ∃ n : ℕ, ExistsNonChoosableBipartite k n := by
  obtain ⟨m, hm⟩ := exists_nonTwoColorable k
  exact ⟨2 * m, existsNonChoosableBipartite_of_nonTwoColorable hm⟩

/-- The Property B number `m(k)`: minimum number of edges of a `k`-uniform hypergraph without
Property B. -/
noncomputable def propertyBNumber (k : ℕ) : ℕ :=
  open scoped Classical in
  Nat.find (exists_nonTwoColorable k)

/-- The Erdős #629 number `n(k)`: minimum number of vertices of a non-`k`-choosable bipartite
graph. -/
noncomputable def erdos629Number (k : ℕ) : ℕ :=
  open scoped Classical in
  Nat.find (exists_nonChoosableBipartite k)

/-- `erdos629Number k ≤ n` whenever a non-`k`-choosable bipartite graph on `n` vertices exists. -/
theorem erdos629Number_le {k n : ℕ} (h : ExistsNonChoosableBipartite k n) :
    erdos629Number k ≤ n := by
  classical
  exact Nat.find_min' (exists_nonChoosableBipartite k) h

/-- Every bipartite graph on strictly fewer than `erdos629Number k` vertices is `k`-choosable. -/
theorem le_erdos629Number {k n : ℕ}
    (h : ∀ m < n, ¬ ExistsNonChoosableBipartite k m) : n ≤ erdos629Number k := by
  classical
  by_contra hlt
  push Not at hlt
  exact h (erdos629Number k) hlt (Nat.find_spec (exists_nonChoosableBipartite k))

/-- **Erdős–Rubin–Taylor (1980) Lower Bound**: `m(k) ≤ n(k)`. -/
theorem propertyBNumber_le_erdos629Number (k : ℕ) :
    propertyBNumber k ≤ erdos629Number k := by
  classical
  exact Nat.find_min' (exists_nonTwoColorable k)
    (existsNonTwoColorable_of_nonChoosableBipartite
      (Nat.find_spec (exists_nonChoosableBipartite k)))

/-- **Erdős–Rubin–Taylor (1980) Upper Bound**: `n(k) ≤ 2 * m(k)`. -/
theorem erdos629Number_le_two_mul_propertyBNumber (k : ℕ) :
    erdos629Number k ≤ 2 * propertyBNumber k := by
  classical
  exact Nat.find_min' (exists_nonChoosableBipartite k)
    (existsNonChoosableBipartite_of_nonTwoColorable
      (Nat.find_spec (exists_nonTwoColorable k)))

/-! ### 5. Exact Small Values: `n(0) = 1`, `n(1) = 2`, `n(2) = 6` -/

/-- Exact value `n(0) = 1`. -/
theorem erdos629Number_zero : erdos629Number 0 = 1 := by
  apply le_antisymm
  · apply erdos629Number_le
    rw [existsNonChoosableBipartite_iff]
    refine ⟨{∅}, ∅, by simp, by simp, by simp, fun R => Or.inl ⟨∅, by simp, Finset.empty_subset R⟩⟩
  · apply le_erdos629Number
    intro m hm
    have hm0 : m = 0 := by omega
    subst hm0
    rw [existsNonChoosableBipartite_iff]
    rintro ⟨A, B, hab, _, _, hblk⟩
    have hA : A = ∅ := Finset.card_eq_zero.mp (by omega)
    have hB : B = ∅ := Finset.card_eq_zero.mp (by omega)
    rcases hblk ∅ with ⟨a, ha, _⟩ | ⟨b, hb, _⟩ <;> simp [hA, hB] at *

/-- For `k ≥ 1`, neither family in a `k`-blocking pair can be empty. -/
theorem blocksTwoColoring_nonempty_left {k : ℕ} {A B : Finset (Finset ℕ)}
    (hk : 1 ≤ k) (h : BlocksTwoColoring k A B) : A.Nonempty := by
  rcases h with ⟨_, hB, hblk⟩
  by_contra hA
  rw [Finset.not_nonempty_iff_eq_empty] at hA
  rcases hblk (B.biUnion id) with ⟨a, ha, _⟩ | ⟨b, hb, hbR⟩
  · simp [hA] at ha
  · have hsub : b ⊆ B.biUnion id := fun x hx => Finset.mem_biUnion.mpr ⟨b, hb, hx⟩
    have hb0 : b = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hbR |> fun heq => by
      rwa [Finset.inter_eq_left.mpr hsub] at heq
    have hcard := hB b hb
    simp [hb0] at hcard
    omega

/-- For `k ≥ 2`, each family in a `k`-blocking pair has cardinality at least `2`. -/
theorem two_le_card_of_blocksTwoColoring {k : ℕ} {A B : Finset (Finset ℕ)}
    (hk : 2 ≤ k) (h : BlocksTwoColoring k A B) : 2 ≤ A.card := by
  classical
  have hne := blocksTwoColoring_nonempty_left (by omega) h
  rcases h with ⟨hA, hB, hblk⟩
  by_contra hlt
  have hcard1 : A.card = 1 := by
    have := Finset.Nonempty.card_pos hne
    omega
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard1
  have ha_pos : 0 < a.card := by have := hA a (by simp); omega
  obtain ⟨x, hxa⟩ := Finset.card_pos.mp ha_pos
  let R : Finset ℕ := (B.biUnion id).erase x
  rcases hblk R with ⟨a', ha', ha'R⟩ | ⟨b, hb, hbR⟩
  · rw [Finset.mem_singleton] at ha'
    subst ha'
    exact (Finset.mem_erase.mp (ha'R hxa)).1 rfl
  · have hbcard : 2 ≤ b.card := by rw [hB b hb]; exact hk
    have hnot_sub : ¬ b ⊆ {x} := fun hsub => by
      have := (Finset.card_le_card hsub).trans (by simp : ({x} : Finset ℕ).card ≤ 1)
      omega
    obtain ⟨y, hyb, hyx⟩ := Finset.not_subset.mp hnot_sub
    rw [Finset.mem_singleton] at hyx
    have hyR : y ∈ R :=
      Finset.mem_erase.mpr ⟨hyx, Finset.mem_biUnion.mpr ⟨b, hb, hyb⟩⟩
    exact Finset.disjoint_left.mp hbR hyb hyR

/-- Exact value `n(1) = 2`. -/
theorem erdos629Number_one : erdos629Number 1 = 2 := by
  apply le_antisymm
  · apply erdos629Number_le
    rw [existsNonChoosableBipartite_iff]
    refine ⟨{{0}}, {{0}}, by decide, by decide, by decide, fun R => ?_⟩
    by_cases h0 : 0 ∈ R
    · exact Or.inl ⟨{0}, by simp, Finset.singleton_subset_iff.mpr h0⟩
    · exact Or.inr ⟨{0}, by simp, Finset.disjoint_singleton_left.mpr h0⟩
  · apply le_erdos629Number
    intro m hm
    rw [existsNonChoosableBipartite_iff]
    rintro ⟨A, B, hab, hblk⟩
    have hA : 1 ≤ A.card := (blocksTwoColoring_nonempty_left le_rfl hblk).card_pos
    have hB : 1 ≤ B.card :=
      (blocksTwoColoring_nonempty_left le_rfl (blocksTwoColoring_symm hblk)).card_pos
    omega

/-- The standard `K_{2,4}` blocking pair showing `K_{2,4}` is not `2`-choosable. -/
theorem not_isKChoosable_K24 :
    ¬ IsKChoosable (completeBipartiteGraph (Fin 2) (Fin 4)) 2 := by
  rw [not_isKChoosable_completeBipartite_iff]
  let A : Finset (Finset ℕ) := {{0, 1}, {2, 3}}
  let B : Finset (Finset ℕ) := {{0, 2}, {0, 3}, {1, 2}, {1, 3}}
  refine ⟨A, B, by decide, by decide, by decide, by decide, fun R => ?_⟩
  have hsub : ∀ {x y : ℕ}, x ∈ R → y ∈ R → ({x, y} : Finset ℕ) ⊆ R := fun hx hy =>
    Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
  have hdisj : ∀ {x y : ℕ}, x ∉ R → y ∉ R → Disjoint ({x, y} : Finset ℕ) R := fun hx hy =>
    Finset.disjoint_insert_left.mpr ⟨hx, Finset.disjoint_singleton_left.mpr hy⟩
  by_cases h0 : 0 ∈ R
  · by_cases h1 : 1 ∈ R
    · exact Or.inl ⟨{0, 1}, by decide, hsub h0 h1⟩
    · by_cases h2 : 2 ∈ R
      · by_cases h3 : 3 ∈ R
        · exact Or.inl ⟨{2, 3}, by decide, hsub h2 h3⟩
        · exact Or.inr ⟨{1, 3}, by decide, hdisj h1 h3⟩
      · exact Or.inr ⟨{1, 2}, by decide, hdisj h1 h2⟩
  · by_cases h2 : 2 ∈ R
    · by_cases h3 : 3 ∈ R
      · exact Or.inl ⟨{2, 3}, by decide, hsub h2 h3⟩
      · exact Or.inr ⟨{0, 3}, by decide, hdisj h0 h3⟩
    · exact Or.inr ⟨{0, 2}, by decide, hdisj h0 h2⟩

private lemma not_blocksTwoColoring_two_of_card_two_le_three {A B : Finset (Finset ℕ)}
    (hA2 : A.card = 2) (hB3 : B.card ≤ 3) (h : BlocksTwoColoring 2 A B) : False := by
  classical
  rcases h with ⟨hAcard, hBcard, hblk⟩
  obtain ⟨a₁, a₂, hne, rfl⟩ := Finset.card_eq_two.mp hA2
  have ha₁ : a₁.card = 2 := hAcard a₁ (by simp)
  have ha₂ : a₂.card = 2 := hAcard a₂ (by simp)
  by_cases hinter : (a₁ ∩ a₂).Nonempty
  · obtain ⟨x, hx⟩ := hinter
    obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
    let R : Finset ℕ := (B.biUnion id).erase x
    rcases hblk R with ⟨a, ha, haR⟩ | ⟨b, hb, hbR⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact (Finset.mem_erase.mp (haR hx1)).1 rfl
      · exact (Finset.mem_erase.mp (haR hx2)).1 rfl
    · have hb2 : b.card = 2 := hBcard b hb
      have hnot_sub : ¬ b ⊆ {x} := fun hsub => by
        have := (Finset.card_le_card hsub).trans (by simp : ({x} : Finset ℕ).card ≤ 1)
        omega
      obtain ⟨y, hyb, hyx⟩ := Finset.not_subset.mp hnot_sub
      rw [Finset.mem_singleton] at hyx
      have hyR : y ∈ R :=
        Finset.mem_erase.mpr ⟨hyx, Finset.mem_biUnion.mpr ⟨b, hb, hyb⟩⟩
      exact Finset.disjoint_left.mp hbR hyb hyR
  · rw [Finset.not_nonempty_iff_eq_empty] at hinter
    have hdisj : Disjoint a₁ a₂ := Finset.disjoint_iff_inter_eq_empty.mpr hinter
    obtain ⟨x₁, x₂, hxne, rfl⟩ := Finset.card_eq_two.mp ha₁
    obtain ⟨y₁, y₂, hyne, rfl⟩ := Finset.card_eq_two.mp ha₂
    have hdisj' := Finset.disjoint_left.mp hdisj
    have hxy11 : x₁ ≠ y₁ := fun heq => hdisj' (by simp : x₁ ∈ ({x₁, x₂} : Finset ℕ)) (by simp [heq])
    have hxy12 : x₁ ≠ y₂ := fun heq => hdisj' (by simp : x₁ ∈ ({x₁, x₂} : Finset ℕ)) (by simp [heq])
    have hxy21 : x₂ ≠ y₁ := fun heq => hdisj' (by simp : x₂ ∈ ({x₁, x₂} : Finset ℕ)) (by simp [heq])
    have hxy22 : x₂ ≠ y₂ := fun heq => hdisj' (by simp : x₂ ∈ ({x₁, x₂} : Finset ℕ)) (by simp [heq])
    let C : Finset (Finset ℕ) := {{x₁, y₁}, {x₁, y₂}, {x₂, y₁}, {x₂, y₂}}
    have pair_ne_left : ∀ {a b c d : ℕ}, a ≠ c → a ≠ d → ({a, b} : Finset ℕ) ≠ {c, d} :=
      fun {a b c d} hac had heq => by
        have hm : a ∈ ({c, d} : Finset ℕ) := heq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        exact hm.elim hac had
    have pair_ne_right : ∀ {a b c d : ℕ}, b ≠ c → b ≠ d → ({a, b} : Finset ℕ) ≠ {c, d} :=
      fun {a b c d} hbc hbd heq => by
        have hm : b ∈ ({c, d} : Finset ℕ) := heq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        exact hm.elim hbc hbd
    have hC4 : C.card = 4 := by
      have h1 : ({x₁, y₁} : Finset ℕ) ∉ ({{x₁, y₂}, {x₂, y₁}, {x₂, y₂}} : Finset (Finset ℕ)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨pair_ne_right hxy11.symm hyne, pair_ne_left hxne hxy11, pair_ne_left hxne hxy12⟩
      have h2 : ({x₁, y₂} : Finset ℕ) ∉ ({{x₂, y₁}, {x₂, y₂}} : Finset (Finset ℕ)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨pair_ne_left hxne hxy11, pair_ne_left hxne hxy12⟩
      have h3 : ({x₂, y₁} : Finset ℕ) ∉ ({{x₂, y₂}} : Finset (Finset ℕ)) := by
        simp only [Finset.mem_singleton]
        exact pair_ne_right hxy21.symm hyne
      simp [C, h1, h2, h3]
    have hnot_sub : ¬ C ⊆ B := fun hsub => by
      have := (Finset.card_le_card hsub).trans hB3
      omega
    obtain ⟨p, hpC, hpB⟩ := Finset.not_subset.mp hnot_sub
    have hex : ∃ u v : ℕ, u ∈ ({x₁, x₂} : Finset ℕ) ∧ v ∈ ({y₁, y₂} : Finset ℕ) ∧
        u ≠ v ∧ p = {u, v} := by
      simp only [C, Finset.mem_insert, Finset.mem_singleton] at hpC
      rcases hpC with rfl | rfl | rfl | rfl
      · exact ⟨x₁, y₁, by simp, by simp, hxy11, rfl⟩
      · exact ⟨x₁, y₂, by simp, by simp, hxy12, rfl⟩
      · exact ⟨x₂, y₁, by simp, by simp, hxy21, rfl⟩
      · exact ⟨x₂, y₂, by simp, by simp, hxy22, rfl⟩
    obtain ⟨u, v, hu, hv, huv, rfl⟩ := hex
    let R : Finset ℕ := (B.biUnion id) \ {u, v}
    rcases hblk R with ⟨a, ha, haR⟩ | ⟨b, hb, hbR⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact (Finset.mem_sdiff.mp (haR hu)).2 (by simp)
      · exact (Finset.mem_sdiff.mp (haR hv)).2 (by simp)
    · have hb2 : b.card = 2 := hBcard b hb
      have hne_uv : b ≠ {u, v} := fun heq => hpB (heq ▸ hb)
      have hnot_sub_uv : ¬ b ⊆ {u, v} := fun hsub => by
        have hcard_eq : b.card = ({u, v} : Finset ℕ).card := by
          rw [hb2, Finset.card_pair huv]
        exact hne_uv (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm))
      obtain ⟨z, hzb, hzuv⟩ := Finset.not_subset.mp hnot_sub_uv
      have hzR : z ∈ R :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨b, hb, hzb⟩, hzuv⟩
      exact Finset.disjoint_left.mp hbR hzb hzR

/-- Every bipartite graph on at most `5` vertices is `2`-choosable. -/
theorem isKChoosable_two_of_card_le_five {n : ℕ} (hn : n ≤ 5) (G : SimpleGraph (Fin n))
    (hG : G.IsBipartite) : IsKChoosable G 2 := by
  by_contra hnot
  have hex : ExistsNonChoosableBipartite 2 n := ⟨G, hG, hnot⟩
  rw [existsNonChoosableBipartite_iff] at hex
  obtain ⟨A, B, hab, hblk⟩ := hex
  have hA2 : 2 ≤ A.card := two_le_card_of_blocksTwoColoring le_rfl hblk
  have hB2 : 2 ≤ B.card := two_le_card_of_blocksTwoColoring le_rfl (blocksTwoColoring_symm hblk)
  by_cases hle : A.card ≤ B.card
  · exact not_blocksTwoColoring_two_of_card_two_le_three (by omega) (by omega) hblk
  · exact not_blocksTwoColoring_two_of_card_two_le_three (by omega) (by omega)
      (blocksTwoColoring_symm hblk)

/-- **Erdős–Rubin–Taylor (1980)**: Exact value `n(2) = 6`. -/
theorem erdos629Number_two : erdos629Number 2 = 6 := by
  apply le_antisymm
  · apply erdos629Number_le
    rw [existsNonChoosableBipartite_iff_completeBipartite]
    exact ⟨2, 4, rfl, not_isKChoosable_K24⟩
  · apply le_erdos629Number
    intro m hm ⟨G, hG, hnot⟩
    exact hnot (isKChoosable_two_of_card_le_five (by omega) G hG)

/-! ### 6. Hanson–MacGillivray–Toft (1996) Recursion -/

private def hmtPair (i : ℕ) : Finset ℕ :=
  {2 * i, 2 * i + 1}

private def hmtTransversal (m : ℕ) (f : Fin m → Bool) : Finset ℕ :=
  Finset.univ.image (fun i : Fin m => 2 * i.val + if f i then 1 else 0)

private lemma hmtTransversal_card (m : ℕ) (f : Fin m → Bool) :
    (hmtTransversal m f).card = m := by
  unfold hmtTransversal
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j hij
    ext
    dsimp at hij
    split_ifs at hij <;> omega

private def trueCount {m : ℕ} (f : Fin m → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin m => f i = true)).card

private lemma trueCount_update_not {m : ℕ} (f : Fin m → Bool) (i : Fin m) :
    (trueCount (Function.update f i (!f i))) % 2 ≠ (trueCount f) % 2 := by
  unfold trueCount
  by_cases hfi : f i = true
  · have hfilter :
        Finset.univ.filter (fun j : Fin m => Function.update f i (!f i) j = true) =
          (Finset.univ.filter (fun j : Fin m => f j = true)).erase i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hji : j = i
      · subst hji; simp [hfi]
      · simp [hji]
    rw [hfilter, Finset.card_erase_of_mem (by simp [hfi])]
    have hpos : 0 < (Finset.univ.filter (fun j : Fin m => f j = true)).card :=
      Finset.card_pos.mpr ⟨i, by simp [hfi]⟩
    omega
  · have hfif : f i = false := by cases h : f i <;> simp_all
    have hfilter :
        Finset.univ.filter (fun j : Fin m => Function.update f i (!f i) j = true) =
          insert i (Finset.univ.filter (fun j : Fin m => f j = true)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hji : j = i
      · subst hji; simp [hfif]
      · simp [hji]
    have hni : i ∉ Finset.univ.filter (fun j : Fin m => f j = true) := by simp [hfif]
    rw [hfilter, Finset.card_insert_of_notMem hni]
    omega

private lemma trueCount_not_add {m : ℕ} (f : Fin m → Bool) :
    trueCount (fun i => !f i) + trueCount f = m := by
  unfold trueCount
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin m => (!f i) = true))
      (Finset.univ.filter (fun i : Fin m => f i = true)) := by
    refine Finset.disjoint_left.mpr fun i h1 h2 => ?_
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    rw [h2'] at h1'
    exact absurd h1' (by decide)
  have hunion :
      (Finset.univ.filter (fun i : Fin m => (!f i) = true)) ∪
      (Finset.univ.filter (fun i : Fin m => f i = true)) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases f i <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

private lemma card_parity_filter_eq {m : ℕ} (hm : 0 < m) :
    (Finset.univ.filter (fun f : Fin m → Bool => trueCount f % 2 = 0)).card =
    (Finset.univ.filter (fun f : Fin m → Bool => trueCount f % 2 = 1)).card := by
  let i0 : Fin m := ⟨0, hm⟩
  refine Finset.card_bij (fun f _ => Function.update f i0 (!f i0)) ?_ ?_ ?_
  · intro f hf
    have h0 := (Finset.mem_filter.mp hf).2
    have hne := trueCount_update_not f i0
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  · intro f _ g _ hfg
    ext j
    by_cases hji : j = i0
    · subst hji
      have := congrFun hfg i0
      simp only [Function.update_self] at this
      cases hf : f i0 <;> cases hg : g i0 <;> simp_all
    · have := congrFun hfg j
      simpa [Function.update_of_ne hji] using this
  · intro g hg
    refine ⟨Function.update g i0 (!g i0), ?_, ?_⟩
    · have h1 := (Finset.mem_filter.mp hg).2
      have hne := trueCount_update_not g i0
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    · ext j
      by_cases hji : j = i0
      · subst hji; simp
      · simp [Function.update_of_ne hji]

/-- **Hanson–MacGillivray–Toft (1996) Construction**:
If there exists a non-`k`-choosable bipartite graph on `n` vertices, then there exists
a non-`(k + 2)`-choosable bipartite graph on `(k + 2) * n + 2 ^ (k + 2)` vertices. -/
theorem existsNonChoosableBipartite_hmt (k n : ℕ)
    (h : ExistsNonChoosableBipartite k n) :
    ExistsNonChoosableBipartite (k + 2) ((k + 2) * n + 2 ^ (k + 2)) := by
  classical
  rw [existsNonChoosableBipartite_iff] at h ⊢
  obtain ⟨A₀, B₀, hAB₀, hA₀card, hB₀card, hblk₀⟩ := h
  let m : ℕ := k + 2
  have hm_pos : 0 < m := by omega
  let evens : Finset (Fin m → Bool) :=
    Finset.univ.filter (fun f : Fin m → Bool => trueCount f % 2 = 0)
  let bSet : Finset (Fin m → Bool) :=
    Finset.univ.filter (fun f : Fin m → Bool => trueCount f % 2 = (m + 1) % 2)
  let A_trans : Finset (Finset ℕ) := evens.image (hmtTransversal m)
  let B_trans : Finset (Finset ℕ) := bSet.image (hmtTransversal m)
  let shift (s : Finset ℕ) : Finset ℕ := s.image (· + 2 * m)
  let A_pad : Finset (Finset ℕ) :=
    (Finset.univ : Finset (Fin m)).biUnion fun i =>
      A₀.image fun a => shift a ∪ hmtPair i.val
  let B_pad : Finset (Finset ℕ) :=
    (Finset.univ : Finset (Fin m)).biUnion fun i =>
      B₀.image fun b => shift b ∪ hmtPair i.val
  let A : Finset (Finset ℕ) := A_trans ∪ A_pad
  let B : Finset (Finset ℕ) := B_trans ∪ B_pad
  have hshift_card : ∀ s : Finset ℕ, (shift s).card = s.card := fun s =>
    Finset.card_image_of_injective s (fun x y hxy => by omega)
  have hshift_disj : ∀ (s : Finset ℕ) (i : Fin m), Disjoint (shift s) (hmtPair i.val) := by
    intro s i
    refine Finset.disjoint_left.mpr fun x hxs hxp => ?_
    rcases Finset.mem_image.mp hxs with ⟨y, _, rfl⟩
    simp only [hmtPair, Finset.mem_insert, Finset.mem_singleton] at hxp
    have hi := i.isLt
    omega
  have hpair_card : ∀ i : ℕ, (hmtPair i).card = 2 := fun i => by
    unfold hmtPair
    exact Finset.card_pair (by omega)
  have htrans_sum : A_trans.card + B_trans.card ≤ 2 ^ m := by
    have h1 : A_trans.card ≤ evens.card := Finset.card_image_le
    have h2 : B_trans.card ≤ bSet.card := Finset.card_image_le
    let odds : Finset (Fin m → Bool) :=
      Finset.univ.filter (fun f : Fin m → Bool => trueCount f % 2 = 1)
    have heq : evens.card = odds.card := card_parity_filter_eq hm_pos
    have hsum_eo : evens.card + odds.card = 2 ^ m := by
      have hdisj : Disjoint evens odds := by
        refine Finset.disjoint_left.mpr fun f hf1 hf2 => ?_
        have h0 := (Finset.mem_filter.mp hf1).2
        have h1' := (Finset.mem_filter.mp hf2).2
        omega
      have hunion : evens ∪ odds = Finset.univ := by
        ext f
        simp only [evens, odds, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        omega
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_pi]
      simp
    have hbSet_card : bSet.card = evens.card := by
      by_cases hpar : (m + 1) % 2 = 0
      · have : bSet = evens := by simp [bSet, evens, hpar]
        rw [this]
      · have hpar1 : (m + 1) % 2 = 1 := by omega
        have : bSet = odds := by simp [bSet, odds, hpar1]
        rw [this, heq]
    omega
  have hApad_card : A_pad.card ≤ m * A₀.card := by
    calc A_pad.card
        ≤ ∑ i : Fin m, (A₀.image fun a => shift a ∪ hmtPair i.val).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin m, A₀.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = m * A₀.card := by simp
  have hBpad_card : B_pad.card ≤ m * B₀.card := by
    calc B_pad.card
        ≤ ∑ i : Fin m, (B₀.image fun b => shift b ∪ hmtPair i.val).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin m, B₀.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = m * B₀.card := by simp
  refine ⟨A, B, ?_, ?_, ?_, ?_⟩
  · have hA_le : A.card ≤ A_trans.card + A_pad.card := Finset.card_union_le _ _
    have hB_le : B.card ≤ B_trans.card + B_pad.card := Finset.card_union_le _ _
    have hmul : m * A₀.card + m * B₀.card ≤ m * n := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left m hAB₀
    change A.card + B.card ≤ m * n + 2 ^ m
    omega
  · intro a ha
    rcases Finset.mem_union.mp ha with haT | haP
    · rcases Finset.mem_image.mp haT with ⟨f, _, rfl⟩
      exact hmtTransversal_card m f
    · rcases Finset.mem_biUnion.mp haP with ⟨i, _, hi⟩
      rcases Finset.mem_image.mp hi with ⟨a₀, ha₀, rfl⟩
      rw [Finset.card_union_of_disjoint (hshift_disj a₀ i), hshift_card, hA₀card a₀ ha₀,
        hpair_card]
  · intro b hb
    rcases Finset.mem_union.mp hb with hbT | hbP
    · rcases Finset.mem_image.mp hbT with ⟨f, _, rfl⟩
      exact hmtTransversal_card m f
    · rcases Finset.mem_biUnion.mp hbP with ⟨i, _, hi⟩
      rcases Finset.mem_image.mp hi with ⟨b₀, hb₀, rfl⟩
      rw [Finset.card_union_of_disjoint (hshift_disj b₀ i), hshift_card, hB₀card b₀ hb₀,
        hpair_card]
  · intro R
    -- Helper: if some pair is all red and every pair has a red element, `A_trans` fires.
    by_cases hred : ∃ i : Fin m, hmtPair i.val ⊆ R
    · by_cases hblue : ∃ j : Fin m, Disjoint (hmtPair j.val) R
      · -- Both an all-red pair `i` and an all-blue pair `j` exist; use shifted `(A₀, B₀)`.
        obtain ⟨i, hiR⟩ := hred
        obtain ⟨j, hjR⟩ := hblue
        let R₀ : Finset ℕ := (R.filter (fun x => 2 * m ≤ x)).image (· - 2 * m)
        rcases hblk₀ R₀ with ⟨a₀, ha₀, ha₀R⟩ | ⟨b₀, hb₀, hb₀R⟩
        · left
          refine ⟨shift a₀ ∪ hmtPair i.val,
            Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ ha₀⟩),
            Finset.union_subset ?_ hiR⟩
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
          have hyR₀ := ha₀R hy
          rcases Finset.mem_image.mp hyR₀ with ⟨z, hz, hzy⟩
          obtain ⟨hzR, hzm⟩ := Finset.mem_filter.mp hz
          have : z - 2 * m + 2 * m = z := Nat.sub_add_cancel hzm
          rwa [← hzy, this]
        · right
          refine ⟨shift b₀ ∪ hmtPair j.val,
            Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ hb₀⟩),
            Finset.disjoint_union_left.mpr ⟨?_, hjR⟩⟩
          refine Finset.disjoint_left.mpr fun x hxs hxR => ?_
          rcases Finset.mem_image.mp hxs with ⟨y, hy, rfl⟩
          have hyR₀ : y ∈ R₀ := Finset.mem_image.mpr
            ⟨y + 2 * m, Finset.mem_filter.mpr ⟨hxR, by omega⟩, by omega⟩
          exact Finset.disjoint_left.mp hb₀R hy hyR₀
      · -- Some pair `i` is all red, and NO pair is all blue (every pair hits `R`).
        obtain ⟨i, hiR⟩ := hred
        push Not at hblue
        have hexR : ∀ j : Fin m, ∃ b : Bool, (2 * j.val + if b then 1 else 0) ∈ R := by
          intro j
          obtain ⟨x, hxp, hxR⟩ := Finset.not_disjoint_iff.mp (hblue j)
          simp only [hmtPair, Finset.mem_insert, Finset.mem_singleton] at hxp
          rcases hxp with rfl | rfl
          · exact ⟨false, by simpa using hxR⟩
          · exact ⟨true, by simpa using hxR⟩
        choose f hfR using hexR
        let f' : Fin m → Bool :=
          if trueCount f % 2 = 0 then f else Function.update f i (!f i)
        have hf'_even : trueCount f' % 2 = 0 := by
          dsimp [f']
          split_ifs with h0
          · exact h0
          · have := trueCount_update_not f i
            omega
        have hf'_sub : hmtTransversal m f' ⊆ R := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
          by_cases h0 : trueCount f % 2 = 0
          · simp only [f', h0, ↓reduceIte]
            exact hfR j
          · simp only [f', h0, ↓reduceIte]
            by_cases hji : j = i
            · subst hji
              apply hiR
              simp only [hmtPair, Finset.mem_insert, Finset.mem_singleton]
              cases f j <;> simp
            · rw [Function.update_of_ne hji]
              exact hfR j
        exact Or.inl ⟨hmtTransversal m f',
          Finset.mem_union_left _ (Finset.mem_image_of_mem _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf'_even⟩)),
          hf'_sub⟩
    · by_cases hblue : ∃ j : Fin m, Disjoint (hmtPair j.val) R
      · -- No pair is all red (every pair has a blue element), and some pair `j` is all blue.
        obtain ⟨j, hjR⟩ := hblue
        push Not at hred
        have hexB : ∀ i : Fin m, ∃ b : Bool, (2 * i.val + if b then 1 else 0) ∉ R := by
          intro i
          obtain ⟨x, hxp, hxR⟩ := Finset.not_subset.mp (hred i)
          simp only [hmtPair, Finset.mem_insert, Finset.mem_singleton] at hxp
          rcases hxp with rfl | rfl
          · exact ⟨false, by simpa using hxR⟩
          · exact ⟨true, by simpa using hxR⟩
        choose g hgR using hexB
        let g' : Fin m → Bool :=
          if trueCount g % 2 = (m + 1) % 2 then g else Function.update g j (!g j)
        have hg'_par : trueCount g' % 2 = (m + 1) % 2 := by
          dsimp [g']
          split_ifs with h0
          · exact h0
          · have := trueCount_update_not g j
            omega
        have hg'_disj : Disjoint (hmtTransversal m g') R := by
          refine Finset.disjoint_left.mpr fun x hx hxR => ?_
          rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
          by_cases h0 : trueCount g % 2 = (m + 1) % 2
          · simp only [g', h0, ↓reduceIte] at hxR
            exact hgR i hxR
          · simp only [g', h0, ↓reduceIte] at hxR
            by_cases hij : i = j
            · subst hij
              have hmem : (2 * i.val + if Function.update g i (!g i) i then 1 else 0) ∈
                  hmtPair i.val := by
                simp only [hmtPair, Finset.mem_insert, Finset.mem_singleton]
                cases g i <;> simp
              exact Finset.disjoint_left.mp hjR hmem hxR
            · rw [Function.update_of_ne hij] at hxR
              exact hgR i hxR
        exact Or.inr ⟨hmtTransversal m g',
          Finset.mem_union_left _ (Finset.mem_image_of_mem _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg'_par⟩)),
          hg'_disj⟩
      · -- Every pair is bichromatic (exactly one red and one blue element).
        push Not at hred hblue
        let f : Fin m → Bool := fun i => decide (2 * i.val + 1 ∈ R)
        have hf_sub : hmtTransversal m f ⊆ R := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
          by_cases h1 : 2 * i.val + 1 ∈ R
          · simp [f, h1]
          · simp only [f, h1, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
            obtain ⟨y, hyp, hyR⟩ := Finset.not_disjoint_iff.mp (hblue i)
            simp only [hmtPair, Finset.mem_insert, Finset.mem_singleton] at hyp
            rcases hyp with rfl | rfl
            · exact hyR
            · exact absurd hyR h1
        have hnf_disj : Disjoint (hmtTransversal m (fun i => !f i)) R := by
          refine Finset.disjoint_left.mpr fun x hx hxR => ?_
          rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
          by_cases h1 : 2 * i.val + 1 ∈ R
          · simp only [f, h1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              add_zero] at hxR
            apply hred i
            intro y hy
            simp only [hmtPair, Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl
            · exact hxR
            · exact h1
          · simp only [f, h1, decide_false, Bool.not_false, ↓reduceIte] at hxR
        have hsum := trueCount_not_add f
        by_cases hpar : trueCount f % 2 = 0
        · exact Or.inl ⟨hmtTransversal m f,
            Finset.mem_union_left _ (Finset.mem_image_of_mem _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpar⟩)),
            hf_sub⟩
        · have hpar' : trueCount (fun i => !f i) % 2 = (m + 1) % 2 := by omega
          exact Or.inr ⟨hmtTransversal m (fun i => !f i),
            Finset.mem_union_left _ (Finset.mem_image_of_mem _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpar'⟩)),
            hnf_disj⟩

/-- **Hanson–MacGillivray–Toft (1996) Recursion**:
`n(k + 2) ≤ (k + 2) * n(k) + 2 ^ (k + 2)`. -/
theorem erdos629Number_hmt (k : ℕ) :
    erdos629Number (k + 2) ≤ (k + 2) * erdos629Number k + 2 ^ (k + 2) := by
  classical
  exact erdos629Number_le
    (existsNonChoosableBipartite_hmt k (erdos629Number k)
      (Nat.find_spec (exists_nonChoosableBipartite k)))

/-- Upper bound `n(3) ≤ 14` from `n(1) = 2` and the HMT recursion. -/
theorem erdos629Number_three_le : erdos629Number 3 ≤ 14 := by
  have h := erdos629Number_hmt 1
  rw [erdos629Number_one] at h
  exact h

/-- Hanson–MacGillivray–Toft (1996) upper bound `n(4) ≤ 40` from `n(2) = 6`. -/
theorem erdos629Number_four_le : erdos629Number 4 ≤ 40 := by
  have h := erdos629Number_hmt 2
  rw [erdos629Number_two] at h
  exact h

/-! ### 7. Star-Deletion, Strict Lower Bounds `n(k) ≥ m(k) + 2`, and Degree-Threshold Bridge -/

/-- **Intersecting-Subfamily Deletion Lemma**:
If `(A, B)` is a `k`-blocking pair and `S ⊆ A \ B` is an intersecting subfamily, then
`(A ∪ B) \ S` still has no Property B. -/
theorem not_hasPropertyB_sdiff_intersecting {k : ℕ} {A B S : Finset (Finset ℕ)}
    (hblk : BlocksTwoColoring k A B) (hSsub : S ⊆ A \ B)
    (hSinter : ∀ e ∈ S, ∀ f ∈ S, ¬ Disjoint e f) :
    ¬ HasPropertyB ((A ∪ B) \ S) := by
  classical
  rcases hblk with ⟨_, _, hblk⟩
  rintro ⟨R, hR1, hR2⟩
  have hBsub : B ⊆ (A ∪ B) \ S := fun b hb =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_union_right A hb,
      fun hbS => (Finset.mem_sdiff.mp (hSsub hbS)).2 hb⟩
  have h1 : ∃ e₁ ∈ S, e₁ ⊆ R := by
    rcases hblk R with ⟨e₁, he₁A, he₁R⟩ | ⟨b, hbB, hbR⟩
    · by_contra hnot
      push Not at hnot
      have he₁_notS : e₁ ∉ S := fun hS => hnot e₁ hS he₁R
      exact hR1 e₁ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left B he₁A, he₁_notS⟩) he₁R
    · exact absurd hbR (hR2 b (hBsub hbB))
  let U : Finset ℕ := (A ∪ B).biUnion id
  have h2 : ∃ e₂ ∈ S, Disjoint e₂ R := by
    rcases hblk (U \ R) with ⟨e₂, he₂A, he₂UR⟩ | ⟨b, hbB, hbUR⟩
    · have he₂R : Disjoint e₂ R :=
        Finset.disjoint_left.mpr fun x hxe hxR => (Finset.mem_sdiff.mp (he₂UR hxe)).2 hxR
      by_contra hnot
      push Not at hnot
      have he₂_notS : e₂ ∉ S := fun hS => hnot e₂ hS he₂R
      exact hR2 e₂ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left B he₂A, he₂_notS⟩) he₂R
    · exfalso
      apply hR1 b (hBsub hbB)
      intro x hxb
      by_contra hxR
      have hxU : x ∈ U :=
        Finset.mem_biUnion.mpr ⟨b, Finset.mem_union_right A hbB, hxb⟩
      exact Finset.disjoint_left.mp hbUR hxb (Finset.mem_sdiff.mpr ⟨hxU, hxR⟩)
  obtain ⟨e₁, he₁S, he₁R⟩ := h1
  obtain ⟨e₂, he₂S, he₂R⟩ := h2
  exact hSinter e₁ he₁S e₂ he₂S (Finset.disjoint_of_subset_left he₁R he₂R.symm)

/-- **Star-Deletion Degree Bound**:
For any `k`-blocking pair `(A, B)` and any color `x : ℕ`,
`m(k) + deg_A(x) ≤ |A| + |B|`. -/
theorem propertyBNumber_add_deg_le {k : ℕ} {A B : Finset (Finset ℕ)}
    (hblk : BlocksTwoColoring k A B) (x : ℕ) :
    propertyBNumber k + (A.filter (fun e => x ∈ e)).card ≤ A.card + B.card := by
  classical
  let S : Finset (Finset ℕ) := (A \ B).filter (fun e => x ∈ e)
  have hSsub : S ⊆ A \ B := Finset.filter_subset _ _
  have hSinter : ∀ e ∈ S, ∀ f ∈ S, ¬ Disjoint e f := by
    intro e he f hf hdisj
    exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp hf).2
  have hnoB : ¬ HasPropertyB ((A ∪ B) \ S) :=
    not_hasPropertyB_sdiff_intersecting hblk hSsub hSinter
  have hunif : ∀ e ∈ (A ∪ B) \ S, e.card = k := by
    intro e he
    have heU := (Finset.mem_sdiff.mp he).1
    rcases Finset.mem_union.mp heU with heA | heB
    · exact hblk.1 e heA
    · exact hblk.2.1 e heB
  have hm_le : propertyBNumber k ≤ ((A ∪ B) \ S).card :=
    Nat.find_min' (exists_nonTwoColorable k) ⟨(A ∪ B) \ S, le_rfl, hunif, hnoB⟩
  have hSsubU : S ⊆ A ∪ B :=
    hSsub.trans (Finset.sdiff_subset.trans Finset.subset_union_left)
  have hcard_sdiff : ((A ∪ B) \ S).card + S.card = (A ∪ B).card :=
    Finset.card_sdiff_add_card_eq_card hSsubU
  have hdeg_le : (A.filter (fun e => x ∈ e)).card ≤ S.card + (A ∩ B).card := by
    have hsub : A.filter (fun e => x ∈ e) ⊆ S ∪ (A ∩ B) := by
      intro e he
      obtain ⟨heA, hxe⟩ := Finset.mem_filter.mp he
      by_cases heB : e ∈ B
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨heA, heB⟩)
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨heA, heB⟩, hxe⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hUI : (A ∪ B).card + (A ∩ B).card = A.card + B.card :=
    Finset.card_union_add_card_inter A B
  omega

/-- **Strict Separation (`n(k) ≥ m(k) + 1`)**:
For every `k ≥ 1`, `m(k) + 1 ≤ n(k)`. -/
theorem propertyBNumber_add_one_le_erdos629Number {k : ℕ} (hk : 1 ≤ k) :
    propertyBNumber k + 1 ≤ erdos629Number k := by
  classical
  have hspec : ExistsNonChoosableBipartite k (erdos629Number k) :=
    Nat.find_spec (exists_nonChoosableBipartite k)
  rw [existsNonChoosableBipartite_iff] at hspec
  obtain ⟨A, B, hab, hblk⟩ := hspec
  obtain ⟨e, heA⟩ := blocksTwoColoring_nonempty_left hk hblk
  have hepos : 0 < e.card := by rw [hblk.1 e heA]; omega
  obtain ⟨x, hxe⟩ := Finset.card_pos.mp hepos
  have hdeg : 1 ≤ (A.filter (fun f => x ∈ f)).card :=
    Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heA, hxe⟩⟩
  have hbound := propertyBNumber_add_deg_le hblk x
  omega

/-- **No-Pruning Lemma**:
For `k ≥ 1`, if `H` is an edge-minimal `k`-uniform hypergraph without Property B, and
`A, B ⊆ H` form a `k`-blocking pair, then `A = H` and `B = H`. -/
theorem no_pruning_of_minimal_nonTwoColorable {k : ℕ} {H A B : Finset (Finset ℕ)}
    (hk : 1 ≤ k) (hmin : ∀ e ∈ H, HasPropertyB (H.erase e))
    (hAH : A ⊆ H) (hBH : B ⊆ H) (hblk : BlocksTwoColoring k A B) :
    A = H ∧ B = H := by
  classical
  have hsub_of_blk : ∀ {X Y : Finset (Finset ℕ)},
      X ⊆ H → Y ⊆ H → BlocksTwoColoring k X Y → H ⊆ X := by
    intro X Y hXH hYH hXY e heH
    by_contra heX
    have hnoB : ¬ HasPropertyB ((X ∪ Y) \ {e}) := by
      by_cases heY : e ∈ Y
      · have hSsub : ({e} : Finset (Finset ℕ)) ⊆ Y \ X :=
          Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨heY, heX⟩)
        have hSinter : ∀ f ∈ ({e} : Finset (Finset ℕ)), ∀ g ∈ ({e} : Finset (Finset ℕ)),
            ¬ Disjoint f g := by
          intro f hf g hg hdisj
          rw [Finset.mem_singleton.mp hf, Finset.mem_singleton.mp hg] at hdisj
          have he0 : e = ∅ := disjoint_self.mp hdisj
          have hcard : e.card = k := hXY.2.1 e heY
          simp [he0] at hcard
          omega
        have h1 := not_hasPropertyB_sdiff_intersecting (blocksTwoColoring_symm hXY) hSsub hSinter
        rwa [Finset.union_comm] at h1
      · rintro ⟨R, hR1, hR2⟩
        rcases hXY.2.2 R with ⟨a, haX, haR⟩ | ⟨b, hbY, hbR⟩
        · have hne : a ≠ e := fun h => heX (h ▸ haX)
          exact hR1 a (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left Y haX, by simp [hne]⟩) haR
        · have hne : b ≠ e := fun h => heY (h ▸ hbY)
          exact hR2 b (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right X hbY, by simp [hne]⟩) hbR
    obtain ⟨R, hR1, hR2⟩ := hmin e heH
    apply hnoB
    refine ⟨R, fun f hf => hR1 f ?_, fun f hf => hR2 f ?_⟩
    · obtain ⟨hfXY, hfe⟩ := Finset.mem_sdiff.mp hf
      rw [Finset.mem_singleton] at hfe
      exact Finset.mem_erase.mpr ⟨hfe, (Finset.union_subset hXH hYH) hfXY⟩
    · obtain ⟨hfXY, hfe⟩ := Finset.mem_sdiff.mp hf
      rw [Finset.mem_singleton] at hfe
      exact Finset.mem_erase.mpr ⟨hfe, (Finset.union_subset hXH hYH) hfXY⟩
  exact ⟨Finset.Subset.antisymm hAH (hsub_of_blk hAH hBH hblk),
    Finset.Subset.antisymm hBH (hsub_of_blk hBH hAH (blocksTwoColoring_symm hblk))⟩

/-! #### Two-Matching Property B Theorem and `n(k) ≥ m(k) + 2` -/

private noncomputable def matchInv (M : Finset (Finset ℕ)) (x : ℕ) : ℕ :=
  open scoped Classical in
  if h : ∃ e ∈ M, x ∈ e then
    if h2 : (h.choose.erase x).Nonempty then h2.choose else x
  else x

private lemma matchInv_eq_of_mem_pair {M : Finset (Finset ℕ)}
    (hM2 : ∀ e ∈ M, e.card = 2) (hMdeg : ∀ z : ℕ, (M.filter (fun e => z ∈ e)).card ≤ 1)
    {e : Finset ℕ} (heM : e ∈ M) {x y : ℕ} (hxe : x ∈ e) (hye : y ∈ e) (hxy : x ≠ y) :
    matchInv M x = y := by
  classical
  have hex : ∃ e' ∈ M, x ∈ e' := ⟨e, heM, hxe⟩
  unfold matchInv
  simp only [hex, ↓reduceDIte]
  have hchoose_eq : hex.choose = e := by
    have h1 : hex.choose ∈ M.filter (fun f => x ∈ f) :=
      Finset.mem_filter.mpr hex.choose_spec
    have h2 : e ∈ M.filter (fun f => x ∈ f) :=
      Finset.mem_filter.mpr ⟨heM, hxe⟩
    exact Finset.card_le_one.mp (hMdeg x) _ h1 _ h2
  have herase : e.erase x = {y} := by
    have hsub : ({y} : Finset ℕ) ⊆ e.erase x :=
      Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hxy.symm, hye⟩)
    have hcard : (e.erase x).card = 1 := by
      rw [Finset.card_erase_of_mem hxe, hM2 e heM]
    exact (Finset.eq_of_subset_of_card_le hsub (by simp [hcard])).symm
  have hne : (hex.choose.erase x).Nonempty := by
    rw [hchoose_eq, herase]
    exact Finset.singleton_nonempty y
  simp only [hne, ↓reduceDIte]
  have hmem : hne.choose ∈ e.erase x := hchoose_eq ▸ hne.choose_spec
  rw [herase, Finset.mem_singleton] at hmem
  exact hmem

private lemma matchInv_eq_self_of_notMem {M : Finset (Finset ℕ)} {x : ℕ}
    (hx : ¬ ∃ e ∈ M, x ∈ e) : matchInv M x = x := by
  classical
  unfold matchInv
  simp only [hx, ↓reduceDIte]

private lemma matchInv_involutive {M : Finset (Finset ℕ)}
    (hM2 : ∀ e ∈ M, e.card = 2) (hMdeg : ∀ z : ℕ, (M.filter (fun e => z ∈ e)).card ≤ 1)
    (x : ℕ) : matchInv M (matchInv M x) = x := by
  by_cases hex : ∃ e ∈ M, x ∈ e
  · obtain ⟨e, heM, hxe⟩ := hex
    have hcard : (e.erase x).card = 1 := by rw [Finset.card_erase_of_mem hxe, hM2 e heM]
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (e.erase x).card)
    obtain ⟨hyx, hye⟩ := Finset.mem_erase.mp hy
    rw [matchInv_eq_of_mem_pair hM2 hMdeg heM hxe hye hyx.symm]
    exact matchInv_eq_of_mem_pair hM2 hMdeg heM hye hxe hyx
  · rw [matchInv_eq_self_of_notMem hex, matchInv_eq_self_of_notMem hex]

private lemma matchInv_ne_self_iff {M : Finset (Finset ℕ)}
    (hM2 : ∀ e ∈ M, e.card = 2) (hMdeg : ∀ z : ℕ, (M.filter (fun e => z ∈ e)).card ≤ 1)
    (x : ℕ) : matchInv M x ≠ x ↔ ∃ e ∈ M, x ∈ e := by
  constructor
  · intro hne
    by_contra h
    exact hne (matchInv_eq_self_of_notMem h)
  · rintro ⟨e, heM, hxe⟩
    have hcard : (e.erase x).card = 1 := by rw [Finset.card_erase_of_mem hxe, hM2 e heM]
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (e.erase x).card)
    obtain ⟨hyx, hye⟩ := Finset.mem_erase.mp hy
    rw [matchInv_eq_of_mem_pair hM2 hMdeg heM hxe hye hyx.symm]
    exact hyx

private lemma matchInv_mem_edge {M : Finset (Finset ℕ)}
    (hM2 : ∀ e ∈ M, e.card = 2) (hMdeg : ∀ z : ℕ, (M.filter (fun e => z ∈ e)).card ≤ 1)
    {e : Finset ℕ} (heM : e ∈ M) {x : ℕ} (hxe : x ∈ e) :
    matchInv M x ∈ e ∧ matchInv M x ≠ x := by
  have hcard : (e.erase x).card = 1 := by rw [Finset.card_erase_of_mem hxe, hM2 e heM]
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (e.erase x).card)
  obtain ⟨hyx, hye⟩ := Finset.mem_erase.mp hy
  rw [matchInv_eq_of_mem_pair hM2 hMdeg heM hxe hye hyx.symm]
  exact ⟨hye, hyx⟩

private lemma hasPropertyB_union_of_two_matchings_two :
    ∀ (n : ℕ) (A B : Finset (Finset ℕ)),
      A.card + B.card = n →
      (∀ e ∈ A, e.card = 2) → (∀ e ∈ B, e.card = 2) →
      (∀ x : ℕ, (A.filter (fun e => x ∈ e)).card ≤ 1) →
      (∀ x : ℕ, (B.filter (fun e => x ∈ e)).card ≤ 1) →
      HasPropertyB (A ∪ B) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A B hcard hA2 hB2 hAdeg hBdeg
    let U : Finset ℕ := A.biUnion id ∪ B.biUnion id
    by_cases hU : U = ∅
    · refine ⟨∅, ?_, ?_⟩
      · intro e he
        exfalso
        have hepos : 0 < e.card := by
          rcases Finset.mem_union.mp he with heA | heB
          · rw [hA2 e heA]; omega
          · rw [hB2 e heB]; omega
        obtain ⟨x, hxe⟩ := Finset.card_pos.mp hepos
        have hxU : x ∈ U := by
          rcases Finset.mem_union.mp he with heA | heB
          · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e, heA, hxe⟩)
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, heB, hxe⟩)
        simp [hU] at hxU
      · intro e he
        exfalso
        have hepos : 0 < e.card := by
          rcases Finset.mem_union.mp he with heA | heB
          · rw [hA2 e heA]; omega
          · rw [hB2 e heB]; omega
        obtain ⟨x, hxe⟩ := Finset.card_pos.mp hepos
        have hxU : x ∈ U := by
          rcases Finset.mem_union.mp he with heA | heB
          · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e, heA, hxe⟩)
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, heB, hxe⟩)
        simp [hU] at hxU
    · let σA : ℕ → ℕ := matchInv A
      let σB : ℕ → ℕ := matchInv B
      have hσA_inv : ∀ x, σA (σA x) = x := matchInv_involutive hA2 hAdeg
      have hσB_inv : ∀ x, σB (σB x) = x := matchInv_involutive hB2 hBdeg
      -- Helper for Case 1 (a vertex `x ∈ U` missing from one matching).
      have hleaf : ∀ (X Y : Finset (Finset ℕ)),
          X.card + Y.card = n →
          (∀ e ∈ X, e.card = 2) → (∀ e ∈ Y, e.card = 2) →
          (∀ z : ℕ, (X.filter (fun e => z ∈ e)).card ≤ 1) →
          (∀ z : ℕ, (Y.filter (fun e => z ∈ e)).card ≤ 1) →
          (∃ x : ℕ, (∃ e ∈ X, x ∈ e) ∧ ¬ ∃ f ∈ Y, x ∈ f) →
          HasPropertyB (X ∪ Y) := by
        rintro X Y hXY hX2 hY2 hXdeg hYdeg ⟨x, ⟨e, heX, hxe⟩, hxnotY⟩
        have hlt : (X.erase e).card + Y.card < n := by
          rw [Finset.card_erase_of_mem heX]
          have hpos : 0 < X.card := Finset.card_pos.mpr ⟨e, heX⟩
          omega
        have hX'deg : ∀ z : ℕ, ((X.erase e).filter (fun f => z ∈ f)).card ≤ 1 := fun z =>
          (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset e X))).trans
            (hXdeg z)
        obtain ⟨R₀, hR₀1, hR₀2⟩ := ih ((X.erase e).card + Y.card) hlt (X.erase e) Y rfl
          (fun f hf => hX2 f (Finset.mem_of_mem_erase hf)) hY2 hX'deg hYdeg
        obtain ⟨y, hy⟩ := Finset.card_pos.mp
          (by rw [Finset.card_erase_of_mem hxe, hX2 e heX]; omega : 0 < (e.erase x).card)
        obtain ⟨hyx, hye⟩ := Finset.mem_erase.mp hy
        let R : Finset ℕ := if y ∈ R₀ then R₀.erase x else insert x R₀
        have hx_not_rem : ∀ f ∈ X.erase e ∪ Y, x ∉ f := by
          intro f hf hxf
          rcases Finset.mem_union.mp hf with hfX | hfY
          · obtain ⟨hne, hfX'⟩ := Finset.mem_erase.mp hfX
            have hf1 : f ∈ X.filter (fun g => x ∈ g) := Finset.mem_filter.mpr ⟨hfX', hxf⟩
            have he1 : e ∈ X.filter (fun g => x ∈ g) := Finset.mem_filter.mpr ⟨heX, hxe⟩
            exact hne (Finset.card_le_one.mp (hXdeg x) _ hf1 _ he1)
          · exact hxnotY ⟨f, hfY, hxf⟩
        have hR_iff : ∀ z : ℕ, z ≠ x → (z ∈ R ↔ z ∈ R₀) := by
          intro z hzx
          dsimp only [R]
          split_ifs <;> simp [hzx]
        refine ⟨R, ?_, ?_⟩
        · intro f hf hfR
          by_cases hfe : f = e
          · subst hfe
            dsimp only [R] at hfR
            split_ifs at hfR with hyR₀
            · exact (Finset.mem_erase.mp (hfR hxe)).1 rfl
            · exact hyR₀ ((Finset.mem_insert.mp (hfR hye)).resolve_left hyx)
          · have hf' : f ∈ X.erase e ∪ Y := by
              rcases Finset.mem_union.mp hf with hfX | hfY
              · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hfe, hfX⟩)
              · exact Finset.mem_union_right _ hfY
            apply hR₀1 f hf'
            intro z hzf
            have hzx : z ≠ x := fun h => hx_not_rem f hf' (h ▸ hzf)
            exact (hR_iff z hzx).mp (hfR hzf)
        · intro f hf hfR
          by_cases hfe : f = e
          · subst hfe
            dsimp only [R] at hfR
            split_ifs at hfR with hyR₀
            · exact Finset.disjoint_left.mp hfR hye (Finset.mem_erase.mpr ⟨hyx, hyR₀⟩)
            · exact Finset.disjoint_left.mp hfR hxe (Finset.mem_insert_self x R₀)
          · have hf' : f ∈ X.erase e ∪ Y := by
              rcases Finset.mem_union.mp hf with hfX | hfY
              · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hfe, hfX⟩)
              · exact Finset.mem_union_right _ hfY
            apply hR₀2 f hf'
            refine Finset.disjoint_left.mpr fun z hzf hzR₀ => ?_
            have hzx : z ≠ x := fun h => hx_not_rem f hf' (h ▸ hzf)
            exact Finset.disjoint_left.mp hfR hzf ((hR_iff z hzx).mpr hzR₀)
      by_cases hdeg1 : ∃ x ∈ U, σA x = x ∨ σB x = x
      · obtain ⟨x, hxU, hxfix⟩ := hdeg1
        rcases hxfix with hxA | hxB
        · have hxnotA : ¬ ∃ e ∈ A, x ∈ e := by
            rw [← matchInv_ne_self_iff hA2 hAdeg]; exact not_not.mpr hxA
          have hxB : ∃ e ∈ B, x ∈ e := by
            rcases Finset.mem_union.mp hxU with h1 | h2
            · rcases Finset.mem_biUnion.mp h1 with ⟨e, he, hxe⟩
              exact absurd ⟨e, he, hxe⟩ hxnotA
            · rcases Finset.mem_biUnion.mp h2 with ⟨e, he, hxe⟩
              exact ⟨e, he, hxe⟩
          rw [Finset.union_comm]
          exact hleaf B A (by omega) hB2 hA2 hBdeg hAdeg ⟨x, hxB, hxnotA⟩
        · have hxnotB : ¬ ∃ e ∈ B, x ∈ e := by
            rw [← matchInv_ne_self_iff hB2 hBdeg]; exact not_not.mpr hxB
          have hxA : ∃ e ∈ A, x ∈ e := by
            rcases Finset.mem_union.mp hxU with h1 | h2
            · rcases Finset.mem_biUnion.mp h1 with ⟨e, he, hxe⟩
              exact ⟨e, he, hxe⟩
            · rcases Finset.mem_biUnion.mp h2 with ⟨e, he, hxe⟩
              exact absurd ⟨e, he, hxe⟩ hxnotB
          exact hleaf A B hcard hA2 hB2 hAdeg hBdeg ⟨x, hxA, hxnotB⟩
      · -- Case 2: Every vertex in `U` lies in an edge of `A` and an edge of `B`.
        push Not at hdeg1
        obtain ⟨x₀, hx₀U⟩ := Finset.nonempty_iff_ne_empty.mpr hU
        let g : ℕ → ℕ := fun x => σB (σA x)
        have hg_inj : Function.Injective g := fun x y hxy => by
          have h1 : σA x = σA y := by
            have := congrArg σB hxy
            simpa [g, hσB_inv] using this
          have := congrArg σA h1
          simpa [hσA_inv] using this
        have hσA_U : ∀ x ∈ U, σA x ∈ U := by
          intro x hxU
          obtain ⟨e, heA, hxe⟩ := (matchInv_ne_self_iff hA2 hAdeg x).mp (hdeg1 x hxU).1
          exact Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨e, heA, (matchInv_mem_edge hA2 hAdeg heA hxe).1⟩)
        have hσB_U : ∀ x ∈ U, σB x ∈ U := by
          intro x hxU
          obtain ⟨e, heB, hxe⟩ := (matchInv_ne_self_iff hB2 hBdeg x).mp (hdeg1 x hxU).2
          exact Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨e, heB, (matchInv_mem_edge hB2 hBdeg heB hxe).1⟩)
        have hg_iter_U : ∀ m : ℕ, g^[m] x₀ ∈ U := by
          intro m
          induction m with
          | zero => exact hx₀U
          | succ m ihm =>
            rw [Function.iterate_succ_apply']
            exact hσB_U _ (hσA_U _ ihm)
        have hdihedral : ∀ (m : ℕ) (x : ℕ), g^[m] (σA (g^[m] x)) = σA x := by
          intro m
          induction m with
          | zero => intro x; rfl
          | succ m ihm =>
            intro x
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ihm (g x)]
            simp only [g, hσA_inv, hσB_inv]
        -- Find a positive period `d` of `x₀` under `g` by pigeonhole on `U`.
        have hperiod : ∃ d : ℕ, 0 < d ∧ g^[d] x₀ = x₀ := by
          let f : Fin (U.card + 1) → U := fun i => ⟨g^[i.val] x₀, hg_iter_U i.val⟩
          have hcard_lt : Fintype.card U < Fintype.card (Fin (U.card + 1)) := by
            simp
          obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
          have hval : g^[i.val] x₀ = g^[j.val] x₀ := congrArg Subtype.val heq
          rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
          · refine ⟨j.val - i.val, by omega, ?_⟩
            apply hg_inj.iterate i.val
            rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hlt), hval]
          · refine ⟨i.val - j.val, by omega, ?_⟩
            apply hg_inj.iterate j.val
            rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hgt), hval.symm]
        obtain ⟨d, hdpos, hgd⟩ := hperiod
        have hg_mod : ∀ m : ℕ, g^[m] x₀ = g^[m % d] x₀ := by
          intro m
          have hdiv : ∀ q : ℕ, g^[d * q] x₀ = x₀ := by
            intro q
            induction q with
            | zero => rfl
            | succ q ihq =>
              rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ihq, hgd]
          conv_lhs => rw [← Nat.div_add_mod m d, add_comm, Function.iterate_add_apply, hdiv]
        let X : Finset ℕ := (Finset.range d).image (fun i => g^[i] x₀)
        let Y : Finset ℕ := X.image σA
        have hXY_disj : Disjoint X Y := by
          refine Finset.disjoint_left.mpr fun z hzX hzY => ?_
          rcases Finset.mem_image.mp hzX with ⟨i, _, rfl⟩
          rcases Finset.mem_image.mp hzY with ⟨w, hwX, hzw⟩
          rcases Finset.mem_image.mp hwX with ⟨j, _, rfl⟩
          have hsum : g^[j + i] x₀ = σA x₀ := by
            rw [Function.iterate_add_apply, ← hzw, hdihedral j x₀]
          let m := (j + i) / 2
          by_cases hpar : (j + i) % 2 = 0
          · have h2m : j + i = m + m := by omega
            have heq : g^[m] (g^[m] x₀) = g^[m] (σA (g^[m] x₀)) := by
              rw [← Function.iterate_add_apply, ← h2m, hsum, hdihedral m x₀]
            have hfix : g^[m] x₀ = σA (g^[m] x₀) := hg_inj.iterate m heq
            exact (hdeg1 _ (hg_iter_U m)).1 hfix.symm
          · have h2m : j + i = m + (m + 1) := by omega
            have heq : g^[m] (g (g^[m] x₀)) = g^[m] (σA (g^[m] x₀)) := by
              rw [← Function.iterate_succ_apply' g m, ← Function.iterate_add_apply, ← h2m,
                hsum, hdihedral m x₀]
            have hfix : σB (σA (g^[m] x₀)) = σA (g^[m] x₀) := hg_inj.iterate m heq
            exact (hdeg1 _ (hσA_U _ (hg_iter_U m))).2 hfix
        have hσA_XY : ∀ x ∈ X, σA x ∈ Y := fun x hx => Finset.mem_image_of_mem σA hx
        have hσA_YX : ∀ y ∈ Y, σA y ∈ X := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          rwa [hσA_inv]
        have hσB_YX : ∀ y ∈ Y, σB y ∈ X := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
          change g (g^[i] x₀) ∈ X
          rw [← Function.iterate_succ_apply' g i, hg_mod (i + 1)]
          exact Finset.mem_image.mpr ⟨(i + 1) % d, Finset.mem_range.mpr (Nat.mod_lt _ hdpos), rfl⟩
        have hσB_XY : ∀ x ∈ X, σB x ∈ Y := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
          have hi_lt : i < d := Finset.mem_range.mp hi
          let j : ℕ := (i + d - 1) % d
          have hj_lt : j < d := Nat.mod_lt _ hdpos
          have hj1 : (j + 1) % d = i := by
            dsimp only [j]
            rw [Nat.mod_add_mod]
            have : i + d - 1 + 1 = i + d := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi_lt]
          have hgj : g (g^[j] x₀) = g^[i] x₀ := by
            rw [← Function.iterate_succ_apply' g j, hg_mod (j + 1), hj1]
          have hσB_eq : σB (g^[i] x₀) = σA (g^[j] x₀) := by
            rw [← hgj]
            simp only [g, hσB_inv]
          rw [hσB_eq]
          exact Finset.mem_image_of_mem σA
            (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj_lt, rfl⟩)
        let A' : Finset (Finset ℕ) := A.filter (fun e => Disjoint e (X ∪ Y))
        let B' : Finset (Finset ℕ) := B.filter (fun e => Disjoint e (X ∪ Y))
        have hx₀X : x₀ ∈ X :=
          Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hdpos, rfl⟩
        obtain ⟨e₀, he₀A, hx₀e₀⟩ := (matchInv_ne_self_iff hA2 hAdeg x₀).mp (hdeg1 x₀ hx₀U).1
        have he₀_notA' : e₀ ∉ A' := by
          intro hmem
          have hdisj := (Finset.mem_filter.mp hmem).2
          exact Finset.disjoint_left.mp hdisj hx₀e₀ (Finset.mem_union_left Y hx₀X)
        have hA'_lt : A'.card < A.card :=
          Finset.card_lt_card ⟨Finset.filter_subset _ A, fun hsub => he₀_notA' (hsub he₀A)⟩
        have hB'_le : B'.card ≤ B.card := Finset.card_filter_le _ _
        obtain ⟨R₀, hR₀1, hR₀2⟩ := ih (A'.card + B'.card) (by omega) A' B' rfl
          (fun e he => hA2 e (Finset.mem_filter.mp he).1)
          (fun e he => hB2 e (Finset.mem_filter.mp he).1)
          (fun z => (Finset.card_le_card (Finset.filter_subset_filter _
            (Finset.filter_subset _ A))).trans (hAdeg z))
          (fun z => (Finset.card_le_card (Finset.filter_subset_filter _
            (Finset.filter_subset _ B))).trans (hBdeg z))
        let R : Finset ℕ := (R₀ \ Y) ∪ X
        have hX_R : ∀ x ∈ X, x ∈ R := fun x hx => Finset.mem_union_right _ hx
        have hY_nR : ∀ y ∈ Y, y ∉ R := fun y hy hyR => by
          rcases Finset.mem_union.mp hyR with h1 | h2
          · exact (Finset.mem_sdiff.mp h1).2 hy
          · exact Finset.disjoint_left.mp hXY_disj h2 hy
        have hR_disj : ∀ z : ℕ, z ∉ X ∪ Y → (z ∈ R ↔ z ∈ R₀) := by
          intro z hz
          have hzX : z ∉ X := fun h => hz (Finset.mem_union_left Y h)
          have hzY : z ∉ Y := fun h => hz (Finset.mem_union_right X h)
          simp [R, hzX, hzY]
        refine ⟨R, ?_, ?_⟩
        · intro e he heR
          by_cases hdisj : Disjoint e (X ∪ Y)
          · have he' : e ∈ A' ∪ B' := by
              rcases Finset.mem_union.mp he with heA | heB
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heA, hdisj⟩)
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heB, hdisj⟩)
            apply hR₀1 e he'
            intro z hze
            exact (hR_disj z (Finset.disjoint_left.mp hdisj hze)).mp (heR hze)
          · obtain ⟨z, hze, hzXY⟩ := Finset.not_disjoint_iff.mp hdisj
            rcases Finset.mem_union.mp he with heA | heB
            · have hσz := (matchInv_mem_edge hA2 hAdeg heA hze).1
              rcases Finset.mem_union.mp hzXY with hzX | hzY
              · exact hY_nR (σA z) (hσA_XY z hzX) (heR hσz)
              · exact hY_nR z hzY (heR hze)
            · have hσz := (matchInv_mem_edge hB2 hBdeg heB hze).1
              rcases Finset.mem_union.mp hzXY with hzX | hzY
              · exact hY_nR (σB z) (hσB_XY z hzX) (heR hσz)
              · exact hY_nR z hzY (heR hze)
        · intro e he heR
          by_cases hdisj : Disjoint e (X ∪ Y)
          · have he' : e ∈ A' ∪ B' := by
              rcases Finset.mem_union.mp he with heA | heB
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heA, hdisj⟩)
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heB, hdisj⟩)
            apply hR₀2 e he'
            refine Finset.disjoint_left.mpr fun z hze hzR₀ => ?_
            exact Finset.disjoint_left.mp heR hze
              ((hR_disj z (Finset.disjoint_left.mp hdisj hze)).mpr hzR₀)
          · obtain ⟨z, hze, hzXY⟩ := Finset.not_disjoint_iff.mp hdisj
            rcases Finset.mem_union.mp he with heA | heB
            · have hσz := (matchInv_mem_edge hA2 hAdeg heA hze).1
              rcases Finset.mem_union.mp hzXY with hzX | hzY
              · exact Finset.disjoint_left.mp heR hze (hX_R z hzX)
              · exact Finset.disjoint_left.mp heR hσz (hX_R (σA z) (hσA_YX z hzY))
            · have hσz := (matchInv_mem_edge hB2 hBdeg heB hze).1
              rcases Finset.mem_union.mp hzXY with hzX | hzY
              · exact Finset.disjoint_left.mp heR hze (hX_R z hzX)
              · exact Finset.disjoint_left.mp heR hσz (hX_R (σB z) (hσB_YX z hzY))

/-- **Two-Matching Property B Theorem**:
If `A` and `B` are two matchings (each color has degree at most `1` in `A` and at most `1` in `B`)
whose edges all have cardinality at least `2`, then `A ∪ B` has Property B. -/
theorem hasPropertyB_union_of_two_matchings {A B : Finset (Finset ℕ)}
    (hA2 : ∀ e ∈ A, 2 ≤ e.card) (hB2 : ∀ e ∈ B, 2 ≤ e.card)
    (hAdeg : ∀ x : ℕ, (A.filter (fun e => x ∈ e)).card ≤ 1)
    (hBdeg : ∀ x : ℕ, (B.filter (fun e => x ∈ e)).card ≤ 1) :
    HasPropertyB (A ∪ B) := by
  classical
  have hshrink : ∀ M : Finset (Finset ℕ), (∀ e ∈ M, 2 ≤ e.card) →
      (∀ x : ℕ, (M.filter (fun e => x ∈ e)).card ≤ 1) →
      ∃ M' : Finset (Finset ℕ), (∀ e' ∈ M', e'.card = 2) ∧
        (∀ x : ℕ, (M'.filter (fun e' => x ∈ e')).card ≤ 1) ∧
        (∀ e ∈ M, ∃ e' ∈ M', e' ⊆ e) := by
    intro M hM2 hMdeg
    have hsub : ∀ e : Finset ℕ, ∃ t : Finset ℕ, (e ∈ M → t ⊆ e ∧ t.card = 2) := by
      intro e
      by_cases he : e ∈ M
      · obtain ⟨t, hte, ht2⟩ := Finset.exists_subset_card_eq (hM2 e he)
        exact ⟨t, fun _ => ⟨hte, ht2⟩⟩
      · exact ⟨∅, fun h => absurd h he⟩
    choose f hf using hsub
    refine ⟨M.image f, ?_, ?_, ?_⟩
    · intro e' he'
      rcases Finset.mem_image.mp he' with ⟨e, heM, rfl⟩
      exact (hf e heM).2
    · intro x
      apply Finset.card_le_one.mpr
      intro e₁' he₁' e₂' he₂'
      obtain ⟨he₁'M, hxe₁'⟩ := Finset.mem_filter.mp he₁'
      obtain ⟨he₂'M, hxe₂'⟩ := Finset.mem_filter.mp he₂'
      rcases Finset.mem_image.mp he₁'M with ⟨e₁, he₁M, rfl⟩
      rcases Finset.mem_image.mp he₂'M with ⟨e₂, he₂M, rfl⟩
      have hxe₁ : x ∈ e₁ := (hf e₁ he₁M).1 hxe₁'
      have hxe₂ : x ∈ e₂ := (hf e₂ he₂M).1 hxe₂'
      have heq : e₁ = e₂ := Finset.card_le_one.mp (hMdeg x)
        e₁ (Finset.mem_filter.mpr ⟨he₁M, hxe₁⟩) e₂ (Finset.mem_filter.mpr ⟨he₂M, hxe₂⟩)
      rw [heq]
    · intro e heM
      exact ⟨f e, Finset.mem_image_of_mem f heM, (hf e heM).1⟩
  obtain ⟨A', hA'2, hA'deg, hA'sub⟩ := hshrink A hA2 hAdeg
  obtain ⟨B', hB'2, hB'deg, hB'sub⟩ := hshrink B hB2 hBdeg
  obtain ⟨R, hR1, hR2⟩ := hasPropertyB_union_of_two_matchings_two (A'.card + B'.card)
    A' B' rfl hA'2 hB'2 hA'deg hB'deg
  refine ⟨R, ?_, ?_⟩
  · intro e he heR
    rcases Finset.mem_union.mp he with heA | heB
    · obtain ⟨e', he'A', hsub⟩ := hA'sub e heA
      exact hR1 e' (Finset.mem_union_left B' he'A') (hsub.trans heR)
    · obtain ⟨e', he'B', hsub⟩ := hB'sub e heB
      exact hR1 e' (Finset.mem_union_right A' he'B') (hsub.trans heR)
  · intro e he heR
    rcases Finset.mem_union.mp he with heA | heB
    · obtain ⟨e', he'A', hsub⟩ := hA'sub e heA
      exact hR2 e' (Finset.mem_union_left B' he'A') (Finset.disjoint_of_subset_left hsub heR)
    · obtain ⟨e', he'B', hsub⟩ := hB'sub e heB
      exact hR2 e' (Finset.mem_union_right A' he'B') (Finset.disjoint_of_subset_left hsub heR)

/-- **New General Lower Bound (`n(k) ≥ m(k) + 2`)**:
For every `k ≥ 2`, `m(k) + 2 ≤ n(k)`.
In particular, combined with Östergård's `m(4) = 23`, this improves the classical ERT lower
bound `n(4) ≥ 23` to `n(4) ≥ 25`. -/
theorem propertyBNumber_add_two_le_erdos629Number {k : ℕ} (hk : 2 ≤ k) :
    propertyBNumber k + 2 ≤ erdos629Number k := by
  classical
  have hspec : ExistsNonChoosableBipartite k (erdos629Number k) :=
    Nat.find_spec (exists_nonChoosableBipartite k)
  rw [existsNonChoosableBipartite_iff] at hspec
  obtain ⟨A, B, hab, hblk⟩ := hspec
  by_contra hlt
  have hAdeg : ∀ x : ℕ, (A.filter (fun e => x ∈ e)).card ≤ 1 := fun x => by
    have := propertyBNumber_add_deg_le hblk x
    omega
  have hBdeg : ∀ x : ℕ, (B.filter (fun e => x ∈ e)).card ≤ 1 := fun x => by
    have := propertyBNumber_add_deg_le (blocksTwoColoring_symm hblk) x
    omega
  have hB : HasPropertyB (A ∪ B) :=
    hasPropertyB_union_of_two_matchings
      (fun e he => by rw [hblk.1 e he]; exact hk)
      (fun e he => by rw [hblk.2.1 e he]; exact hk)
      hAdeg hBdeg
  rcases hB with ⟨R, hR1, hR2⟩
  rcases hblk.2.2 R with ⟨a, ha, haR⟩ | ⟨b, hb, hbR⟩
  · exact hR1 a (Finset.mem_union_left B ha) haR
  · exact hR2 b (Finset.mem_union_right A hb) hbR

/-- **Degree-Threshold Bridge Theorem**:
If every `k`-uniform hypergraph with maximum vertex degree at most `D` has Property B,
then `m(k) + (D + 2) / 2 ≤ n(k)` (i.e., `n(k) ≥ m(k) + ⌈(D + 1) / 2⌉`). -/
theorem propertyBNumber_add_half_deg_le_erdos629Number {k D : ℕ}
    (hD : ∀ H : Finset (Finset ℕ), (∀ e ∈ H, e.card = k) →
      (∀ x : ℕ, (H.filter (fun e => x ∈ e)).card ≤ D) → HasPropertyB H) :
    propertyBNumber k + (D + 2) / 2 ≤ erdos629Number k := by
  classical
  have hspec : ExistsNonChoosableBipartite k (erdos629Number k) :=
    Nat.find_spec (exists_nonChoosableBipartite k)
  rw [existsNonChoosableBipartite_iff] at hspec
  obtain ⟨A, B, hab, hblk⟩ := hspec
  have hnoB : ¬ HasPropertyB (A ∪ B) := by
    rintro ⟨R, hR1, hR2⟩
    rcases hblk.2.2 R with ⟨a, ha, haR⟩ | ⟨b, hb, hbR⟩
    · exact hR1 a (Finset.mem_union_left B ha) haR
    · exact hR2 b (Finset.mem_union_right A hb) hbR
  have hunif : ∀ e ∈ A ∪ B, e.card = k := fun e he =>
    (Finset.mem_union.mp he).elim (hblk.1 e) (hblk.2.1 e)
  have hex : ∃ x : ℕ, D < ((A ∪ B).filter (fun e => x ∈ e)).card := by
    by_contra hle
    push Not at hle
    exact hnoB (hD (A ∪ B) hunif hle)
  obtain ⟨x, hx⟩ := hex
  have hsplit : ((A ∪ B).filter (fun e => x ∈ e)).card ≤
      (A.filter (fun e => x ∈ e)).card + (B.filter (fun e => x ∈ e)).card := by
    rw [Finset.filter_union]
    exact Finset.card_union_le _ _
  have hA := propertyBNumber_add_deg_le hblk x
  have hB := propertyBNumber_add_deg_le (blocksTwoColoring_symm hblk) x
  omega

/-! #### Hall Sub-Matching Extraction and Unconditional `n(k) ≥ m(k) + k / 2 + 1` -/

/-- **Hall Sub-Matching Extraction Lemma**:
If `D ≥ 1` and `F` is a finite family of finite sets where every edge has cardinality at least
`2 * D` and every color has degree at most `D` in `F`, then there exists a pairwise disjoint
family `F'` of `2`-element sets such that every edge of `F` contains an edge of `F'`. -/
theorem exists_submatching_two {D : ℕ} (hD : 1 ≤ D) (F : Finset (Finset ℕ))
    (hFcard : ∀ e ∈ F, 2 * D ≤ e.card)
    (hFdeg : ∀ x : ℕ, (F.filter (fun e => x ∈ e)).card ≤ D) :
    ∃ F' : Finset (Finset ℕ),
      (∀ e' ∈ F', e'.card = 2) ∧
      (∀ x : ℕ, (F'.filter (fun e' => x ∈ e')).card ≤ 1) ∧
      (∀ e ∈ F, ∃ e' ∈ F', e' ⊆ e) := by
  classical
  let ι := {e // e ∈ F} × Fin 2
  let t : ι → Finset ℕ := fun p => p.1.val
  have hHall : ∀ s : Finset ι, s.card ≤ (s.biUnion t).card := by
    intro s
    let s₁ : Finset {e // e ∈ F} := s.image Prod.fst
    let W : Finset ℕ := s.biUnion t
    have hs_le : s.card ≤ 2 * s₁.card := by
      have hsub : s ⊆ s₁ ×ˢ (Finset.univ : Finset (Fin 2)) := fun p hp =>
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hp, Finset.mem_univ p.2⟩
      calc s.card ≤ (s₁ ×ˢ (Finset.univ : Finset (Fin 2))).card := Finset.card_le_card hsub
        _ = s₁.card * 2 := by simp
        _ = 2 * s₁.card := Nat.mul_comm _ _
    have hs₁_sub_W : ∀ e ∈ s₁, e.val ⊆ W := by
      intro e he x hxe
      rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨p, hp, hxe⟩
    have hsum_eq : ∑ e ∈ s₁, e.val.card =
        ∑ x ∈ W, (s₁.filter (fun e => x ∈ e.val)).card := by
      calc ∑ e ∈ s₁, e.val.card
          = ∑ e ∈ s₁, (W.filter (fun x => x ∈ e.val)).card := by
            refine Finset.sum_congr rfl fun e he => ?_
            have hfilt : W.filter (fun x => x ∈ e.val) = e.val := by
              ext x
              simp only [Finset.mem_filter, and_iff_right_iff_imp]
              exact fun h => hs₁_sub_W e he h
            rw [hfilt]
        _ = ∑ e ∈ s₁, ∑ x ∈ W, if x ∈ e.val then 1 else 0 := by
            refine Finset.sum_congr rfl fun e _ => by
              rw [Finset.card_filter]
        _ = ∑ x ∈ W, ∑ e ∈ s₁, if x ∈ e.val then 1 else 0 := Finset.sum_comm
        _ = ∑ x ∈ W, (s₁.filter (fun e => x ∈ e.val)).card := by
            refine Finset.sum_congr rfl fun x _ => by
              rw [Finset.card_filter]
    have hdeg_s₁ : ∀ x ∈ W, (s₁.filter (fun e => x ∈ e.val)).card ≤ D := by
      intro x _
      have hsub : (s₁.filter (fun e => x ∈ e.val)).image Subtype.val ⊆
          F.filter (fun e => x ∈ e) := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
        exact Finset.mem_filter.mpr ⟨e'.prop, (Finset.mem_filter.mp he').2⟩
      calc (s₁.filter (fun e => x ∈ e.val)).card
          = ((s₁.filter (fun e => x ∈ e.val)).image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ (F.filter (fun e => x ∈ e)).card := Finset.card_le_card hsub
        _ ≤ D := hFdeg x
    have hmul_le : s.card * D ≤ W.card * D := by
      calc s.card * D
          ≤ (2 * s₁.card) * D := Nat.mul_le_mul_right D hs_le
        _ = s₁.card * (2 * D) := by ring
        _ = ∑ _e ∈ s₁, (2 * D) := by simp
        _ ≤ ∑ e ∈ s₁, e.val.card := Finset.sum_le_sum fun e _ => hFcard e.val e.prop
        _ = ∑ x ∈ W, (s₁.filter (fun e => x ∈ e.val)).card := hsum_eq
        _ ≤ ∑ _x ∈ W, D := Finset.sum_le_sum hdeg_s₁
        _ = W.card * D := by simp
    exact Nat.le_of_mul_le_mul_right hmul_le (by omega)
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
  let pairOf (e : {e // e ∈ F}) : Finset ℕ := {f (e, 0), f (e, 1)}
  let F' : Finset (Finset ℕ) := F.attach.image pairOf
  refine ⟨F', ?_, ?_, ?_⟩
  · intro e' he'
    rcases Finset.mem_image.mp he' with ⟨e, _, rfl⟩
    refine Finset.card_pair fun heq => ?_
    have h01 : (0 : Fin 2) = 1 := congrArg Prod.snd (hf_inj heq)
    exact absurd h01 (by decide)
  · intro x
    apply Finset.card_le_one.mpr
    intro e₁' he₁' e₂' he₂'
    obtain ⟨he₁'F', hxe₁'⟩ := Finset.mem_filter.mp he₁'
    obtain ⟨he₂'F', hxe₂'⟩ := Finset.mem_filter.mp he₂'
    rcases Finset.mem_image.mp he₁'F' with ⟨e₁, _, rfl⟩
    rcases Finset.mem_image.mp he₂'F' with ⟨e₂, _, rfl⟩
    simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hxe₁' hxe₂'
    have hfst : e₁ = e₂ := by
      rcases hxe₁' with h1 | h1 <;> rcases hxe₂' with h2 | h2 <;>
        exact congrArg Prod.fst (hf_inj (h1.symm.trans h2))
    rw [hfst]
  · intro e he
    refine ⟨pairOf ⟨e, he⟩, Finset.mem_image_of_mem pairOf (Finset.mem_attach F ⟨e, he⟩), ?_⟩
    intro x hx
    simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hf_mem (⟨e, he⟩, 0)
    · exact hf_mem (⟨e, he⟩, 1)

/-- **Bounded-Degree Union Property B Theorem**:
If `D ≥ 1`, `2 * D ≤ k`, and `A, B` are families of sets of size at least `k` such that every
color has degree at most `D` in `A` and at most `D` in `B`, then `A ∪ B` has Property B. -/
theorem hasPropertyB_union_of_maxDeg_le_half {k D : ℕ} (hD : 1 ≤ D) (hDk : 2 * D ≤ k)
    {A B : Finset (Finset ℕ)}
    (hA : ∀ e ∈ A, k ≤ e.card) (hB : ∀ e ∈ B, k ≤ e.card)
    (hAdeg : ∀ x : ℕ, (A.filter (fun e => x ∈ e)).card ≤ D)
    (hBdeg : ∀ x : ℕ, (B.filter (fun e => x ∈ e)).card ≤ D) :
    HasPropertyB (A ∪ B) := by
  classical
  obtain ⟨A', hA'2, hA'deg, hA'sub⟩ :=
    exists_submatching_two hD A (fun e he => hDk.trans (hA e he)) hAdeg
  obtain ⟨B', hB'2, hB'deg, hB'sub⟩ :=
    exists_submatching_two hD B (fun e he => hDk.trans (hB e he)) hBdeg
  obtain ⟨R, hR1, hR2⟩ := hasPropertyB_union_of_two_matchings
    (fun e he => by rw [hA'2 e he]) (fun e he => by rw [hB'2 e he]) hA'deg hB'deg
  refine ⟨R, ?_, ?_⟩
  · intro e he heR
    rcases Finset.mem_union.mp he with heA | heB
    · obtain ⟨e', he'A', hsub⟩ := hA'sub e heA
      exact hR1 e' (Finset.mem_union_left B' he'A') (hsub.trans heR)
    · obtain ⟨e', he'B', hsub⟩ := hB'sub e heB
      exact hR1 e' (Finset.mem_union_right A' he'B') (hsub.trans heR)
  · intro e he heR
    rcases Finset.mem_union.mp he with heA | heB
    · obtain ⟨e', he'A', hsub⟩ := hA'sub e heA
      exact hR2 e' (Finset.mem_union_left B' he'A') (Finset.disjoint_of_subset_left hsub heR)
    · obtain ⟨e', he'B', hsub⟩ := hB'sub e heB
      exact hR2 e' (Finset.mem_union_right A' he'B') (Finset.disjoint_of_subset_left hsub heR)

/-- **Unconditional Linear-Gap Lower Bound (`n(k) ≥ m(k) + k / 2 + 1`)**:
For every `k ≥ 2`, `m(k) + k / 2 + 1 ≤ n(k)`.
This strictly improves the classical Erdős–Rubin–Taylor lower bound `m(k) ≤ n(k)` by a
linearly growing gap `⌊k / 2⌋ + 1` with a completely self-contained proof. -/
theorem propertyBNumber_add_half_add_one_le_erdos629Number {k : ℕ} (hk : 2 ≤ k) :
    propertyBNumber k + k / 2 + 1 ≤ erdos629Number k := by
  classical
  have hspec : ExistsNonChoosableBipartite k (erdos629Number k) :=
    Nat.find_spec (exists_nonChoosableBipartite k)
  rw [existsNonChoosableBipartite_iff] at hspec
  obtain ⟨A, B, hab, hblk⟩ := hspec
  by_contra hlt
  have hAdeg : ∀ x : ℕ, (A.filter (fun e => x ∈ e)).card ≤ k / 2 := fun x => by
    have := propertyBNumber_add_deg_le hblk x
    omega
  have hBdeg : ∀ x : ℕ, (B.filter (fun e => x ∈ e)).card ≤ k / 2 := fun x => by
    have := propertyBNumber_add_deg_le (blocksTwoColoring_symm hblk) x
    omega
  have hB : HasPropertyB (A ∪ B) :=
    hasPropertyB_union_of_maxDeg_le_half (k := k) (D := k / 2) (by omega) (by omega)
      (fun e he => by rw [hblk.1 e he])
      (fun e he => by rw [hblk.2.1 e he])
      hAdeg hBdeg
  rcases hB with ⟨R, hR1, hR2⟩
  rcases hblk.2.2 R with ⟨a, ha, haR⟩ | ⟨b, hb, hbR⟩
  · exact hR1 a (Finset.mem_union_left B ha) haR
  · exact hR2 b (Finset.mem_union_right A hb) hbR

/-- Explicit `k = 4` corollary: **`m(4) + 3 ≤ n(4)`** (unconditionally in Lean 4;
combined with Östergård's 2014 theorem `m(4) = 23`, this gives `n(4) ≥ 26` without external
bounded-degree Property B theorems). -/
theorem propertyBNumber_four_add_three_le :
    propertyBNumber 4 + 3 ≤ erdos629Number 4 :=
  propertyBNumber_add_half_add_one_le_erdos629Number (k := 4) (by decide)

/-! ### 8. Color-Universe Double-Counting Bounds (`c ≤ 10` Pruned for `k = 4`) -/

/-- No `k`-blocking pair exists on `c` colors if `c ≤ 2k - 2` (equivalently `c + 2 ≤ 2 * k`). -/
theorem not_blocksTwoColoringFin_of_two_mul_gt {k c : ℕ} {A B : Finset (Finset (Fin c))}
    (hc : c + 2 ≤ 2 * k) : ¬ BlocksTwoColoringFin k c A B := by
  rintro ⟨hA, hB, hblk⟩
  have hle : c / 2 ≤ (Finset.univ : Finset (Fin c)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨R, _, hRcard⟩ := Finset.exists_subset_card_eq hle
  rcases hblk R with ⟨a, ha, haR⟩ | ⟨b, hb, hbR⟩
  · have := (Finset.card_le_card haR).trans (le_of_eq hRcard)
    rw [hA a ha] at this
    omega
  · have hsub : b ⊆ Finset.univ \ R :=
      Finset.subset_sdiff.mpr ⟨Finset.subset_univ b, hbR⟩
    have hcomp : (Finset.univ \ R).card = c - c / 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ R), Finset.card_univ,
        Fintype.card_fin, hRcard]
    have := (Finset.card_le_card hsub).trans (le_of_eq hcomp)
    rw [hB b hb] at this
    omega

/-- **Exact Color-Universe Double-Counting Inequality**:
For any `k`-blocking pair `(A, B)` on `Fin c` colors and any `r ≥ k`,
`c.choose r ≤ A.card * (c - k).choose (r - k) + B.card * (c - k).choose r`. -/
theorem double_counting_fin {k c r : ℕ} {A B : Finset (Finset (Fin c))}
    (h : BlocksTwoColoringFin k c A B) (hkr : k ≤ r) :
    c.choose r ≤ A.card * (c - k).choose (r - k) + B.card * (c - k).choose r := by
  classical
  rcases h with ⟨hA, hB, hblk⟩
  let S : Finset (Finset (Fin c)) := (Finset.univ : Finset (Fin c)).powersetCard r
  have hScard : S.card = c.choose r := by
    simp [S]
  have hcover : S ⊆
      (A.biUnion fun a => S.filter (fun R => a ⊆ R)) ∪
      (B.biUnion fun b => S.filter (fun R => Disjoint b R)) := by
    intro R hRS
    rcases hblk R with ⟨a, ha, haR⟩ | ⟨b, hb, hbR⟩
    · exact Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr ⟨hRS, haR⟩⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_filter.mpr ⟨hRS, hbR⟩⟩)
  have hAcount : ∀ a ∈ A, (S.filter (fun R => a ⊆ R)).card = (c - k).choose (r - k) := by
    intro a ha
    have hacard : a.card = k := hA a ha
    have hbij : (S.filter (fun R => a ⊆ R)).card =
        ((Finset.univ \ a).powersetCard (r - k)).card := by
      refine Finset.card_bij (fun R _ => R \ a) ?_ ?_ ?_
      · intro R hR
        obtain ⟨hRS, haR⟩ := Finset.mem_filter.mp hR
        have hRcard : R.card = r := (Finset.mem_powersetCard.mp hRS).2
        refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ R) le_rfl,
          ?_⟩
        rw [Finset.card_sdiff_of_subset haR, hRcard, hacard]
      · intro R₁ hR₁ R₂ hR₂ heq
        have ha₁ : a ⊆ R₁ := (Finset.mem_filter.mp hR₁).2
        have ha₂ : a ⊆ R₂ := (Finset.mem_filter.mp hR₂).2
        rw [← Finset.sdiff_union_of_subset ha₁, ← Finset.sdiff_union_of_subset ha₂, heq]
      · intro T hT
        obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hT
        have hdisj : Disjoint T a :=
          Finset.disjoint_of_subset_left hTsub Finset.sdiff_disjoint
        refine ⟨T ∪ a, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
            Finset.subset_union_right⟩
          rw [Finset.card_union_of_disjoint hdisj, hTcard, hacard]
          omega
        · exact Finset.union_sdiff_cancel_right hdisj
    rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ a),
      Finset.card_univ, Fintype.card_fin, hacard]
  have hBcount : ∀ b ∈ B, (S.filter (fun R => Disjoint b R)).card = (c - k).choose r := by
    intro b hb
    have hbcard : b.card = k := hB b hb
    have heq : S.filter (fun R => Disjoint b R) = (Finset.univ \ b).powersetCard r := by
      ext R
      simp only [S, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      constructor
      · rintro ⟨hRcard, hdisj⟩
        exact ⟨Finset.subset_sdiff.mpr ⟨Finset.subset_univ R, hdisj.symm⟩, hRcard⟩
      · rintro ⟨hsub, hRcard⟩
        exact ⟨hRcard, (Finset.subset_sdiff.mp hsub).2.symm⟩
    rw [heq, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ b),
      Finset.card_univ, Fintype.card_fin, hbcard]
  have h1 : (A.biUnion fun a => S.filter (fun R => a ⊆ R)).card ≤
      A.card * (c - k).choose (r - k) := by
    calc (A.biUnion fun a => S.filter (fun R => a ⊆ R)).card
        ≤ ∑ a ∈ A, (S.filter (fun R => a ⊆ R)).card := Finset.card_biUnion_le
      _ = ∑ _a ∈ A, (c - k).choose (r - k) := Finset.sum_congr rfl hAcount
      _ = A.card * (c - k).choose (r - k) := by simp
  have h2 : (B.biUnion fun b => S.filter (fun R => Disjoint b R)).card ≤
      B.card * (c - k).choose r := by
    calc (B.biUnion fun b => S.filter (fun R => Disjoint b R)).card
        ≤ ∑ b ∈ B, (S.filter (fun R => Disjoint b R)).card := Finset.card_biUnion_le
      _ = ∑ _b ∈ B, (c - k).choose r := Finset.sum_congr rfl hBcount
      _ = B.card * (c - k).choose r := by simp
  calc c.choose r = S.card := hScard.symm
    _ ≤ ((A.biUnion fun a => S.filter (fun R => a ⊆ R)) ∪
          (B.biUnion fun b => S.filter (fun R => Disjoint b R))).card :=
        Finset.card_le_card hcover
    _ ≤ (A.biUnion fun a => S.filter (fun R => a ⊆ R)).card +
          (B.biUnion fun b => S.filter (fun R => Disjoint b R)).card :=
        Finset.card_union_le _ _
    _ ≤ A.card * (c - k).choose (r - k) + B.card * (c - k).choose r := Nat.add_le_add h1 h2

/-- **Color-Universe Pruning for `k = 4`**:
Any `4`-blocking pair on `c ≤ 10` colors has `|A| + |B| ≥ 42` (so improving `n(4) ≤ 40`
strictly requires `c ≥ 11` colors). -/
theorem card_add_card_ge_42_of_k4_le_ten {c : ℕ} {A B : Finset (Finset (Fin c))}
    (hc : c ≤ 10) (h : BlocksTwoColoringFin 4 c A B) : 42 ≤ A.card + B.card := by
  by_cases h6 : c ≤ 6
  · exact absurd h (not_blocksTwoColoringFin_of_two_mul_gt (by omega))
  · have hc_cases : c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 := by omega
    rcases hc_cases with rfl | rfl | rfl | rfl
    · have h7a := double_counting_fin h (r := 4) (by decide)
      have hBsym : BlocksTwoColoringFin 4 7 B A := by
        refine ⟨h.2.1, h.1, fun R => ?_⟩
        rcases h.2.2 (Finset.univ \ R) with ⟨a, ha, haR⟩ | ⟨b, hb, hbR⟩
        · exact Or.inr ⟨a, ha, Finset.disjoint_left.mpr fun x hxa hxR =>
            (Finset.mem_sdiff.mp (haR hxa)).2 hxR⟩
        · exact Or.inl ⟨b, hb, fun x hxb => by
            by_contra hxR
            exact Finset.disjoint_left.mp hbR hxb
              (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxR⟩)⟩
      have h7b := double_counting_fin hBsym (r := 4) (by decide)
      change 35 ≤ A.card * 1 + B.card * 0 at h7a
      change 35 ≤ B.card * 1 + A.card * 0 at h7b
      omega
    · have h8 := double_counting_fin h (r := 4) (by decide)
      change 70 ≤ A.card * 1 + B.card * 1 at h8
      omega
    · have h9a := double_counting_fin h (r := 4) (by decide)
      have h9b := double_counting_fin h (r := 5) (by decide)
      change 126 ≤ A.card * 1 + B.card * 5 at h9a
      change 126 ≤ A.card * 5 + B.card * 1 at h9b
      omega
    · have h10 := double_counting_fin h (r := 5) (by decide)
      change 252 ≤ A.card * 6 + B.card * 6 at h10
      omega

/-! ### 9. Pure-`ℕ` Biased-Coin Bound and Step-1 Recursion -/

private lemma sum_powerset_pow_mul_pow {α : Type*} (U : Finset α) (p q : ℕ) :
    ∑ R ∈ U.powerset, p ^ R.card * q ^ (U.card - R.card) = (p + q) ^ U.card := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ R ∈ s.powerset, p ^ R.card * q ^ ((insert x s).card - R.card) =
          q * ∑ R ∈ s.powerset, p ^ R.card * q ^ (s.card - R.card) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun R hR => ?_
        have hRle : R.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hR)
        rw [Finset.card_insert_of_notMem hxs, Nat.succ_sub hRle, pow_succ]
        ring
      have h2 : ∑ R ∈ s.powerset.image (insert x),
            p ^ R.card * q ^ ((insert x s).card - R.card) =
          p * ∑ R ∈ s.powerset, p ^ R.card * q ^ (s.card - R.card) := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun R hR => ?_
          have hxR : x ∉ R := fun h => hxs (Finset.mem_powerset.mp hR h)
          rw [Finset.card_insert_of_notMem hxs, Finset.card_insert_of_notMem hxR,
            Nat.succ_sub_succ_eq_sub, pow_succ]
          ring
        · intro R₁ hR₁ R₂ hR₂ heq
          have hx₁ : x ∉ R₁ := fun h => hxs (Finset.mem_powerset.mp hR₁ h)
          have hx₂ : x ∉ R₂ := fun h => hxs (Finset.mem_powerset.mp hR₂ h)
          have := congrArg (fun t => t.erase x) heq
          simpa [Finset.erase_insert hx₁, Finset.erase_insert hx₂] using this
      rw [h1, h2, ih, Finset.card_insert_of_notMem hxs, pow_succ]
      ring
    · refine Finset.disjoint_left.mpr fun R hR1 hR2 => ?_
      rcases Finset.mem_image.mp hR2 with ⟨T, _, rfl⟩
      exact hxs (Finset.mem_powerset.mp hR1 (Finset.mem_insert_self x T))

/-- **Pure-`ℕ` Biased-Coin Bound**:
For any `k ≥ 2`, any `p > 0`, `q : ℕ`, and any `k`-blocking pair `(A, B)`,
`(p + q) ^ k < A.card * p ^ k + B.card * q ^ k`. -/
theorem biased_coin_bound {k p q : ℕ} {A B : Finset (Finset ℕ)}
    (hk : 2 ≤ k) (hp : 0 < p) (h : BlocksTwoColoring k A B) :
    (p + q) ^ k < A.card * p ^ k + B.card * q ^ k := by
  classical
  have hA2 : 2 ≤ A.card := two_le_card_of_blocksTwoColoring hk h
  rcases h with ⟨hA, hB, hblk⟩
  let U : Finset ℕ := A.biUnion id ∪ B.biUnion id
  have hAU : ∀ a ∈ A, a ⊆ U := fun a ha x hxa =>
    Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨a, ha, hxa⟩)
  have hBU : ∀ b ∈ B, b ⊆ U := fun b hb x hxb =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b, hb, hxb⟩)
  have hkU : k ≤ U.card := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    rw [← hA a ha]
    exact Finset.card_le_card (hAU a ha)
  let w (R : Finset ℕ) : ℕ := p ^ R.card * q ^ (U.card - R.card)
  have hsum_all : ∑ R ∈ U.powerset, w R = (p + q) ^ U.card :=
    sum_powerset_pow_mul_pow U p q
  have hsum_A : ∀ a ∈ A, ∑ R ∈ U.powerset.filter (fun R => a ⊆ R), w R =
      p ^ k * (p + q) ^ (U.card - k) := by
    intro a ha
    have haU : a ⊆ U := hAU a ha
    have hacard : a.card = k := hA a ha
    have hbij : ∑ R ∈ U.powerset.filter (fun R => a ⊆ R), w R =
        ∑ T ∈ (U \ a).powerset, p ^ k * (p ^ T.card * q ^ ((U \ a).card - T.card)) := by
      refine Finset.sum_bij (fun R _ => R \ a) ?_ ?_ ?_ ?_
      · intro R hR
        obtain ⟨hRU, _⟩ := Finset.mem_filter.mp hR
        exact Finset.mem_powerset.mpr
          (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hRU) le_rfl)
      · intro R₁ hR₁ R₂ hR₂ heq
        rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hR₁).2,
          ← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hR₂).2, heq]
      · intro T hT
        have hTsub : T ⊆ U \ a := Finset.mem_powerset.mp hT
        have hdisj : Disjoint T a := Finset.disjoint_of_subset_left hTsub Finset.sdiff_disjoint
        refine ⟨T ∪ a, Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.union_subset (hTsub.trans Finset.sdiff_subset) haU),
            Finset.subset_union_right⟩,
          Finset.union_sdiff_cancel_right hdisj⟩
      · intro R hR
        obtain ⟨hRU, haR⟩ := Finset.mem_filter.mp hR
        have hRcard : R.card = (R \ a).card + k := by
          have := Finset.card_sdiff_add_card_eq_card haR
          omega
        have hUcard : (U \ a).card - (R \ a).card = U.card - R.card := by
          rw [Finset.card_sdiff_of_subset haU, hacard, hRcard]
          omega
        simp only [w, hRcard, hUcard, pow_add]
        ring
    rw [hbij, ← Finset.mul_sum, sum_powerset_pow_mul_pow, Finset.card_sdiff_of_subset haU, hacard]
  have hsum_B : ∀ b ∈ B, ∑ R ∈ U.powerset.filter (fun R => Disjoint b R), w R =
      q ^ k * (p + q) ^ (U.card - k) := by
    intro b hb
    have hbU : b ⊆ U := hBU b hb
    have hbcard : b.card = k := hB b hb
    have hfilt : U.powerset.filter (fun R => Disjoint b R) = (U \ b).powerset := by
      ext R
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨hRU, hdisj⟩
        exact Finset.subset_sdiff.mpr ⟨hRU, hdisj.symm⟩
      · intro hsub
        exact ⟨hsub.trans Finset.sdiff_subset, (Finset.subset_sdiff.mp hsub).2.symm⟩
    rw [hfilt]
    have hcongr : ∑ R ∈ (U \ b).powerset, w R =
        ∑ R ∈ (U \ b).powerset, q ^ k * (p ^ R.card * q ^ ((U \ b).card - R.card)) := by
      refine Finset.sum_congr rfl fun R hR => ?_
      have hRle : R.card ≤ (U \ b).card := Finset.card_le_card (Finset.mem_powerset.mp hR)
      have hUsub : U.card - R.card = ((U \ b).card - R.card) + k := by
        rw [Finset.card_sdiff_of_subset hbU, hbcard] at hRle ⊢
        omega
      simp only [w, hUsub, pow_add]
      ring
    rw [hcongr, ← Finset.mul_sum, sum_powerset_pow_mul_pow, Finset.card_sdiff_of_subset hbU, hbcard]
  -- Pointwise comparison: every `R ⊆ U` is covered at least once, and `R = U` is covered ≥ 2 times.
  have hpt : ∀ R ∈ U.powerset,
      (if R = U then 2 else 1) * w R ≤
        (A.filter (fun a => a ⊆ R)).card * w R + (B.filter (fun b => Disjoint b R)).card * w R := by
    intro R hR
    by_cases hRU : R = U
    · subst hRU
      have hfiltA : A.filter (fun a => a ⊆ U) = A := Finset.filter_true_of_mem hAU
      simp only [↓reduceIte, hfiltA]
      have : 2 * w U ≤ A.card * w U := Nat.mul_le_mul_right (w U) hA2
      omega
    · simp only [hRU, ↓reduceIte, one_mul]
      rcases hblk R with ⟨a, ha, haR⟩ | ⟨b, hb, hbR⟩
      · have hpos : 1 ≤ (A.filter (fun a' => a' ⊆ R)).card :=
          Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, haR⟩⟩
        have : 1 * w R ≤ (A.filter (fun a' => a' ⊆ R)).card * w R :=
          Nat.mul_le_mul_right (w R) hpos
        omega
      · have hpos : 1 ≤ (B.filter (fun b' => Disjoint b' R)).card :=
          Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hbR⟩⟩
        have : 1 * w R ≤ (B.filter (fun b' => Disjoint b' R)).card * w R :=
          Nat.mul_le_mul_right (w R) hpos
        omega
  have hstrict : (p + q) ^ U.card <
      ∑ R ∈ U.powerset, (if R = U then 2 else 1) * w R := by
    have hsplit : ∑ R ∈ U.powerset, (if R = U then 2 else 1) * w R =
        (∑ R ∈ U.powerset, w R) + w U := by
      have hrewrite : ∀ R ∈ U.powerset,
          (if R = U then 2 else 1) * w R = w R + (if R = U then w U else 0) := by
        intro R _
        split_ifs with hRU
        · subst hRU; ring
        · ring
      rw [Finset.sum_congr rfl hrewrite, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    rw [hsplit, hsum_all]
    have hwU : 0 < w U := by
      simp only [w, Nat.sub_self, pow_zero, mul_one]
      exact pow_pos hp U.card
    omega
  have hswapA : ∑ R ∈ U.powerset, (A.filter (fun a => a ⊆ R)).card * w R =
      A.card * (p ^ k * (p + q) ^ (U.card - k)) := by
    calc ∑ R ∈ U.powerset, (A.filter (fun a => a ⊆ R)).card * w R
        = ∑ R ∈ U.powerset, ∑ a ∈ A, if a ⊆ R then w R else 0 := by
          refine Finset.sum_congr rfl fun R _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      _ = ∑ a ∈ A, ∑ R ∈ U.powerset, if a ⊆ R then w R else 0 := Finset.sum_comm
      _ = ∑ a ∈ A, ∑ R ∈ U.powerset.filter (fun R => a ⊆ R), w R := by
          refine Finset.sum_congr rfl fun a _ => by rw [Finset.sum_filter]
      _ = ∑ _a ∈ A, p ^ k * (p + q) ^ (U.card - k) := Finset.sum_congr rfl hsum_A
      _ = A.card * (p ^ k * (p + q) ^ (U.card - k)) := by simp
  have hswapB : ∑ R ∈ U.powerset, (B.filter (fun b => Disjoint b R)).card * w R =
      B.card * (q ^ k * (p + q) ^ (U.card - k)) := by
    calc ∑ R ∈ U.powerset, (B.filter (fun b => Disjoint b R)).card * w R
        = ∑ R ∈ U.powerset, ∑ b ∈ B, if Disjoint b R then w R else 0 := by
          refine Finset.sum_congr rfl fun R _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      _ = ∑ b ∈ B, ∑ R ∈ U.powerset, if Disjoint b R then w R else 0 := Finset.sum_comm
      _ = ∑ b ∈ B, ∑ R ∈ U.powerset.filter (fun R => Disjoint b R), w R := by
          refine Finset.sum_congr rfl fun b _ => by rw [Finset.sum_filter]
      _ = ∑ _b ∈ B, q ^ k * (p + q) ^ (U.card - k) := Finset.sum_congr rfl hsum_B
      _ = B.card * (q ^ k * (p + q) ^ (U.card - k)) := by simp
  have htotal : (p + q) ^ U.card <
      (A.card * p ^ k + B.card * q ^ k) * (p + q) ^ (U.card - k) := by
    calc (p + q) ^ U.card
        < ∑ R ∈ U.powerset, (if R = U then 2 else 1) * w R := hstrict
      _ ≤ ∑ R ∈ U.powerset,
            ((A.filter (fun a => a ⊆ R)).card * w R +
              (B.filter (fun b => Disjoint b R)).card * w R) := Finset.sum_le_sum hpt
      _ = (∑ R ∈ U.powerset, (A.filter (fun a => a ⊆ R)).card * w R) +
            (∑ R ∈ U.powerset, (B.filter (fun b => Disjoint b R)).card * w R) :=
          Finset.sum_add_distrib
      _ = A.card * (p ^ k * (p + q) ^ (U.card - k)) +
            B.card * (q ^ k * (p + q) ^ (U.card - k)) := by rw [hswapA, hswapB]
      _ = (A.card * p ^ k + B.card * q ^ k) * (p + q) ^ (U.card - k) := by ring
  have hpow : (p + q) ^ U.card = (p + q) ^ k * (p + q) ^ (U.card - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkU]
  rw [hpow] at htotal
  exact Nat.lt_of_mul_lt_mul_right htotal

/-- Elementary exponential lower bound: `2 ^ k + 1 ≤ n(k)` for every `k ≥ 2`. -/
theorem two_pow_add_one_le_erdos629Number {k : ℕ} (hk : 2 ≤ k) :
    2 ^ k + 1 ≤ erdos629Number k := by
  classical
  have hspec : ExistsNonChoosableBipartite k (erdos629Number k) :=
    Nat.find_spec (exists_nonChoosableBipartite k)
  rw [existsNonChoosableBipartite_iff] at hspec
  obtain ⟨A, B, hab, hblk⟩ := hspec
  have h := biased_coin_bound hk (p := 1) (q := 1) (by omega) hblk
  simp only [one_pow, mul_one] at h
  change 2 ^ k < A.card + B.card at h
  omega

/-- **Step-1 Construction**:
If a non-`k`-choosable bipartite graph on `n` vertices exists, then a non-`(k + 1)`-choosable
bipartite graph on `(k + 1) * n + 2` vertices exists. -/
theorem existsNonChoosableBipartite_step_one (k n : ℕ)
    (h : ExistsNonChoosableBipartite k n) :
    ExistsNonChoosableBipartite (k + 1) ((k + 1) * n + 2) := by
  classical
  rw [existsNonChoosableBipartite_iff] at h ⊢
  obtain ⟨A₀, B₀, hAB₀, hA₀card, hB₀card, hblk₀⟩ := h
  let m : ℕ := k + 1
  let V : Finset ℕ := Finset.range m
  let shift (s : Finset ℕ) : Finset ℕ := s.image (· + m)
  let A_pad : Finset (Finset ℕ) :=
    V.biUnion fun v => A₀.image fun a => insert v (shift a)
  let B_pad : Finset (Finset ℕ) :=
    V.biUnion fun v => B₀.image fun b => insert v (shift b)
  let A : Finset (Finset ℕ) := insert V A_pad
  let B : Finset (Finset ℕ) := insert V B_pad
  have hshift_card : ∀ s : Finset ℕ, (shift s).card = s.card := fun s =>
    Finset.card_image_of_injective s (fun x y hxy => by omega)
  have hv_notMem_shift : ∀ (v : ℕ), v ∈ V → ∀ s : Finset ℕ, v ∉ shift s := by
    intro v hv s hvs
    have hvlt : v < m := Finset.mem_range.mp hv
    rcases Finset.mem_image.mp hvs with ⟨y, _, hy⟩
    omega
  have hApad_card : A_pad.card ≤ m * A₀.card := by
    calc A_pad.card
        ≤ ∑ v ∈ V, (A₀.image fun a => insert v (shift a)).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ V, A₀.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = m * A₀.card := by simp [V]
  have hBpad_card : B_pad.card ≤ m * B₀.card := by
    calc B_pad.card
        ≤ ∑ v ∈ V, (B₀.image fun b => insert v (shift b)).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ V, B₀.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = m * B₀.card := by simp [V]
  refine ⟨A, B, ?_, ?_, ?_, ?_⟩
  · have hA_le : A.card ≤ A_pad.card + 1 := Finset.card_insert_le V A_pad
    have hB_le : B.card ≤ B_pad.card + 1 := Finset.card_insert_le V B_pad
    have hmul : m * A₀.card + m * B₀.card ≤ m * n := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left m hAB₀
    change A.card + B.card ≤ m * n + 2
    omega
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | haP
    · exact Finset.card_range m
    · rcases Finset.mem_biUnion.mp haP with ⟨v, hv, hav⟩
      rcases Finset.mem_image.mp hav with ⟨a₀, ha₀, rfl⟩
      rw [Finset.card_insert_of_notMem (hv_notMem_shift v hv a₀), hshift_card, hA₀card a₀ ha₀]
  · intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hbP
    · exact Finset.card_range m
    · rcases Finset.mem_biUnion.mp hbP with ⟨v, hv, hbv⟩
      rcases Finset.mem_image.mp hbv with ⟨b₀, hb₀, rfl⟩
      rw [Finset.card_insert_of_notMem (hv_notMem_shift v hv b₀), hshift_card, hB₀card b₀ hb₀]
  · intro R
    by_cases hVR : V ⊆ R
    · exact Or.inl ⟨V, Finset.mem_insert_self V A_pad, hVR⟩
    · by_cases hVdisj : Disjoint V R
      · exact Or.inr ⟨V, Finset.mem_insert_self V B_pad, hVdisj⟩
      · obtain ⟨v₁, hv₁V, hv₁R⟩ := Finset.not_disjoint_iff.mp hVdisj
        obtain ⟨v₂, hv₂V, hv₂nR⟩ := Finset.not_subset.mp hVR
        let R₀ : Finset ℕ := (R.filter (fun x => m ≤ x)).image (· - m)
        rcases hblk₀ R₀ with ⟨a₀, ha₀, ha₀R⟩ | ⟨b₀, hb₀, hb₀R⟩
        · left
          refine ⟨insert v₁ (shift a₀),
            Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
              ⟨v₁, hv₁V, Finset.mem_image_of_mem _ ha₀⟩),
            Finset.insert_subset hv₁R ?_⟩
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
          rcases Finset.mem_image.mp (ha₀R hy) with ⟨z, hz, hzy⟩
          obtain ⟨hzR, hzm⟩ := Finset.mem_filter.mp hz
          have : z - m + m = z := Nat.sub_add_cancel hzm
          rwa [← hzy, this]
        · right
          refine ⟨insert v₂ (shift b₀),
            Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
              ⟨v₂, hv₂V, Finset.mem_image_of_mem _ hb₀⟩),
            Finset.disjoint_insert_left.mpr ⟨hv₂nR, ?_⟩⟩
          refine Finset.disjoint_left.mpr fun x hxs hxR => ?_
          rcases Finset.mem_image.mp hxs with ⟨y, hy, rfl⟩
          have hyR₀ : y ∈ R₀ := Finset.mem_image.mpr
            ⟨y + m, Finset.mem_filter.mpr ⟨hxR, by omega⟩, by omega⟩
          exact Finset.disjoint_left.mp hb₀R hy hyR₀

/-- **Step-1 Recursion**: `n(k + 1) ≤ (k + 1) * n(k) + 2` for all `k`. -/
theorem erdos629Number_step_one (k : ℕ) :
    erdos629Number (k + 1) ≤ (k + 1) * erdos629Number k + 2 := by
  classical
  exact erdos629Number_le
    (existsNonChoosableBipartite_step_one k (erdos629Number k)
      (Nat.find_spec (exists_nonChoosableBipartite k)))

/-! ### Axiom Verification -/

#verify_proof not_isKChoosable_completeBipartite_iff
#verify_proof existsNonChoosableBipartite_iff
#verify_proof existsNonChoosableBipartite_iff_completeBipartite
#verify_proof blocksTwoColoring_of_fin
#verify_proof hasPropertyB_iff_coloring
#verify_proof propertyBNumber_le_erdos629Number
#verify_proof erdos629Number_le_two_mul_propertyBNumber
#verify_proof erdos629Number_zero
#verify_proof erdos629Number_one
#verify_proof not_isKChoosable_K24
#verify_proof isKChoosable_two_of_card_le_five
#verify_proof erdos629Number_two
#verify_proof existsNonChoosableBipartite_hmt
#verify_proof erdos629Number_hmt
#verify_proof erdos629Number_three_le
#verify_proof erdos629Number_four_le
#verify_proof not_hasPropertyB_sdiff_intersecting
#verify_proof propertyBNumber_add_deg_le
#verify_proof propertyBNumber_add_one_le_erdos629Number
#verify_proof no_pruning_of_minimal_nonTwoColorable
#verify_proof hasPropertyB_union_of_two_matchings
#verify_proof propertyBNumber_add_two_le_erdos629Number
#verify_proof propertyBNumber_add_half_deg_le_erdos629Number
#verify_proof exists_submatching_two
#verify_proof hasPropertyB_union_of_maxDeg_le_half
#verify_proof propertyBNumber_add_half_add_one_le_erdos629Number
#verify_proof propertyBNumber_four_add_three_le
#verify_proof not_blocksTwoColoringFin_of_two_mul_gt
#verify_proof double_counting_fin
#verify_proof card_add_card_ge_42_of_k4_le_ten
#verify_proof biased_coin_bound
#verify_proof two_pow_add_one_le_erdos629Number
#verify_proof existsNonChoosableBipartite_step_one
#verify_proof erdos629Number_step_one

end Erdos629
