module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Alrabiah, Venkatesan Guruswami,
   "Near-Tight Bounds for 3-Query Locally Correctable Binary Linear Codes via Rainbow Cycles",
   arXiv:2404.05864, https://arxiv.org/abs/2404.05864. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.RainbowCyclePillar
public import Papers.arxiv_2404_05864.Defs

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Near-Tight Dimension and Dual Covering-Radius Bounds for Binary Linear `3`-LCCs

Complete formalization of the shift-representation lemma, iterative row-sum compression, dual
covering-radius bound, and near-tight $O(\delta^{-2} \log^2 n \log \log n)$ dimension bound for
binary linear $3$-query locally correctable codes from *Near-Tight Bounds for 3-Query Locally
Correctable Binary Linear Codes via Rainbow Cycles* (`3-lcc.tex`,
Section 1 lines 108–126 and Section 3 lines 342–409):

1. **Multiset shift coverage via rainbow even covers (`Matrix.shiftSet`,
   `Matrix.exists_shift_representation_three_lcc`)**: for any `(3, δ)`-locally correctable binary
   matrix `M : Matrix ι ρ (ZMod 2)` on `n = Fintype.card ι` coordinates and any row index subset
   `T : Finset ι` of size at least `2 c₀ δ⁻¹ log n log log n` (where `c₀ ≥ 1` is the universal
   Alon–Bucić–Sauermann–Zakharov–Zamir rainbow-cycle constant from
   `SimpleGraph.exists_abszz_rainbow_even_cover`), the set `M.shiftSet T` of coordinates covered by
   equal-or-shorter multiset representations of `∑ t ∈ T, M t` has cardinality at least `(δ / 2) n`.
2. **Row-sum compression and dual covering radius (`Matrix.exists_three_lcc_sum_compression`,
   `TauCeti.LinearCode.exists_three_lcc_row_sum_bound`,
   `TauCeti.LinearCode.exists_three_lcc_coveringRadius_dual_le`)**: partitioning any minimal row-sum
   representation into `⌈4 δ⁻¹⌉₊` disjoint blocks and canceling a colliding shift index across two
   blocks compresses every message vector `x : ρ → ZMod 2` of a column generator matrix `M` of a
   binary linear `(3, δ)`-LCC `C` into a sum of at most `C₀ δ⁻¹ ^ 2 log n log log n` rows of `M`,
   bounding `coveringRadius (C.euclideanDual : Set (ι → ZMod 2))` by the same quantity.
3. **Main dimension bound (`TauCeti.LinearCode.exists_three_lcc_finrank_le`)**: injective indicator
   encoding of message vectors into the closed Hamming ball of radius
   `⌊C₁ δ⁻¹ ^ 2 log n log log n⌋₊` yields `2 ^ k ≤ V₂(n, B) ≤ n ^ (B + 1)` and hence
   `Module.finrank (ZMod 2) C ≤ C₀ δ⁻¹ ^ 2 (log n) ^ 2 log log n`.
4. **Domain-authentic `[Nontrivial]` witnesses**: positive and negative membership witnesses for
   `Matrix.shiftSet` on `affineRM3Matrix`, together with joint-hypothesis non-vacuity instantiations
   of the dual covering-radius and dimension bounds on the `[8, 4]` binary first-order Reed–Muller
   code `affineRM3Code`.

## Main declarations

* `Matrix.shiftSet`, `Matrix.shiftSet_def`, `Matrix.mem_shiftSet`, `Matrix.subset_shiftSet`,
  `Matrix.shiftSet_empty`, `Matrix.zero_mem_shiftSet_affineRM3Matrix_singleton`,
  `Matrix.notMem_shiftSet_affineRM3Matrix_singleton`.
* `Matrix.exists_shift_representation_three_lcc`, `Matrix.exists_three_lcc_sum_compression`.
* `TauCeti.LinearCode.exists_three_lcc_row_sum_bound`,
  `TauCeti.LinearCode.exists_three_lcc_coveringRadius_dual_le`,
  `TauCeti.LinearCode.exists_three_lcc_finrank_le`.
* `TauCeti.LinearCode.exists_affineRM3Code_coveringRadius_dual_le`,
  `TauCeti.LinearCode.exists_affineRM3Code_finrank_le`.

## Source correspondence

Anchored to `3-lcc.tex`:
* `\label{lem:shift-representation}` (lines 362–370, 395–408): `Matrix.shiftSet`,
  `Matrix.exists_shift_representation_three_lcc`.
* `\label{thm:compression}` and `\label{thm:intro-cov-rad}` (lines 120–125, 347–350, 374–393):
  `Matrix.exists_three_lcc_sum_compression`, `TauCeti.LinearCode.exists_three_lcc_row_sum_bound`,
  `TauCeti.LinearCode.exists_three_lcc_coveringRadius_dual_le`.
* `\label{thm:main}` (lines 108–111, 125, 355–357):
  `TauCeti.LinearCode.exists_three_lcc_finrank_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function Matrix
open scoped BigOperators symmDiff

/-! ### 1. Boundary, Density, and Iterated-Logarithm Positivity Helpers -/

private lemma three_le_card_of_isLocallyCorrectableMatrix
    {ι ρ : Type*} [Fintype ι] [Nonempty ι]
    {M : Matrix ι ρ (ZMod 2)} {δ : ℝ}
    (hδ : 0 < δ) (hM : M.IsLocallyCorrectableMatrix 3 δ) :
    3 ≤ Fintype.card ι := by
  obtain ⟨H, -, hcard, -⟩ := Matrix.isLocallyCorrectableMatrix_iff.mp hM
  let i₀ : ι := Classical.arbitrary ι
  have hpos : (0 : ℝ) < ((H i₀).edges.card : ℝ) :=
    lt_of_lt_of_le (mul_pos hδ (Nat.cast_pos.mpr Fintype.card_pos)) (hcard i₀)
  obtain ⟨E, hE⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hpos)
  exact ((H i₀).edge_card E hE).symm.trans_le (Finset.card_le_univ E)

private lemma three_mul_le_one_of_isLocallyCorrectableMatrix
    {ι ρ : Type*} [Fintype ι] [Nonempty ι]
    {M : Matrix ι ρ (ZMod 2)} {δ : ℝ}
    (hM : M.IsLocallyCorrectableMatrix 3 δ) :
    3 * δ ≤ 1 := by
  classical
  obtain ⟨H, hmatch, hcard, -⟩ := Matrix.isLocallyCorrectableMatrix_iff.mp hM
  let i₀ : ι := Classical.arbitrary ι
  have hbi : 3 * (H i₀).edges.card ≤ Fintype.card ι := by
    calc 3 * (H i₀).edges.card
        = (H i₀).edges.card * 3 := Nat.mul_comm _ _
      _ = ∑ E ∈ (H i₀).edges, E.card := by
          rw [Finset.sum_congr rfl fun E hE ↦ (H i₀).edge_card E hE,
            Finset.sum_const, smul_eq_mul]
      _ = ((H i₀).edges.biUnion id).card :=
          (Finset.card_biUnion (TauCeti.UniformHypergraph.isEdgeMatching_iff.mp (hmatch i₀))).symm
      _ ≤ Fintype.card ι := Finset.card_le_univ _
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hbi_real : (3 : ℝ) * ((H i₀).edges.card : ℝ) ≤ (Fintype.card ι : ℝ) := by
    exact_mod_cast hbi
  have hmul : (3 * δ) * (Fintype.card ι : ℝ) ≤ 1 * (Fintype.card ι : ℝ) := by
    calc (3 * δ) * (Fintype.card ι : ℝ)
        = 3 * (δ * (Fintype.card ι : ℝ)) := by ring
      _ ≤ 3 * ((H i₀).edges.card : ℝ) := by gcongr; exact hcard i₀
      _ ≤ (Fintype.card ι : ℝ) := hbi_real
      _ = 1 * (Fintype.card ι : ℝ) := (one_mul _).symm
  exact le_of_mul_le_mul_right hmul hn_pos

private lemma three_le_inv_of_isLocallyCorrectableMatrix
    {ι ρ : Type*} [Fintype ι] [Nonempty ι]
    {M : Matrix ι ρ (ZMod 2)} {δ : ℝ}
    (hδ : 0 < δ) (hM : M.IsLocallyCorrectableMatrix 3 δ) :
    3 ≤ δ⁻¹ := by
  have h3δ := three_mul_le_one_of_isLocallyCorrectableMatrix hM
  have hmul : (3 * δ) * δ⁻¹ ≤ 1 * δ⁻¹ :=
    mul_le_mul_of_nonneg_right h3δ (inv_pos.mpr hδ).le
  rwa [mul_assoc, mul_inv_cancel₀ hδ.ne', mul_one, one_mul] at hmul

private lemma one_lt_log_three : (1 : ℝ) < Real.log (3 : ℝ) := by
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])

private lemma log_log_three_pos : (0 : ℝ) < Real.log (Real.log (3 : ℝ)) := by
  simpa [Real.log_one] using Real.log_lt_log zero_lt_one one_lt_log_three

private lemma log_three_le_log_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    Real.log (3 : ℝ) ≤ Real.log (n : ℝ) :=
  Real.log_le_log (by norm_num) (by exact_mod_cast hn)

private lemma log_log_three_le_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    Real.log (Real.log (3 : ℝ)) ≤ Real.log (Real.log (n : ℝ)) :=
  Real.log_le_log (zero_lt_one.trans one_lt_log_three) (log_three_le_log_of_three_le hn)

private lemma sum_pow_le_pow_succ {n : ℕ} (hn : 2 ≤ n) (B : ℕ) :
    ∑ j ∈ Finset.range (B + 1), n ^ j ≤ n ^ (B + 1) := by
  induction B with
  | zero => simp; omega
  | succ B ih =>
    rw [Finset.sum_range_succ]
    calc (∑ j ∈ Finset.range (B + 1), n ^ j) + n ^ (B + 1)
        ≤ n ^ (B + 1) + n ^ (B + 1) := Nat.add_le_add_right ih _
      _ = 2 * n ^ (B + 1) := (Nat.two_mul _).symm
      _ ≤ n * n ^ (B + 1) := Nat.mul_le_mul_right _ hn
      _ = n ^ (B + 2) := by ring

/-! ### 2. Multiset Shift Set and Shift-Representation Lemma via Rainbow Even Covers -/

namespace Matrix

/-- The shift coverage set of a row-index subset `T : Finset ι` with respect to a binary matrix
`M : Matrix ι ρ (ZMod 2)`: the set of all coordinates `j : ι` belonging to some multiset `T'` of
size at most `T.card` whose rows in `M` sum to `∑ t ∈ T, M t`. -/
noncomputable def shiftSet {ι ρ : Type*} [Fintype ι]
    (M : Matrix ι ρ (ZMod 2)) (T : Finset ι) : Finset ι :=
  @Finset.filter ι
    (fun j ↦ ∃ T' : Multiset ι, j ∈ T' ∧ T'.card ≤ T.card ∧
      (T'.map fun a ↦ M a).sum = ∑ t ∈ T, M t)
    (Classical.decPred _) Finset.univ

/-- Definitional expansion of `Matrix.shiftSet` as a filtered universe finset. -/
theorem shiftSet_def {ι ρ : Type*} [Fintype ι]
    (M : Matrix ι ρ (ZMod 2)) (T : Finset ι) :
    M.shiftSet T = @Finset.filter ι
      (fun j ↦ ∃ T' : Multiset ι, j ∈ T' ∧ T'.card ≤ T.card ∧
        (T'.map fun a ↦ M a).sum = ∑ t ∈ T, M t)
      (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
theorem mem_shiftSet {ι ρ : Type*} [Fintype ι]
    {M : Matrix ι ρ (ZMod 2)} {T : Finset ι} {j : ι} :
    j ∈ M.shiftSet T ↔
      ∃ T' : Multiset ι, j ∈ T' ∧ T'.card ≤ T.card ∧
        (T'.map fun a ↦ M a).sum = ∑ t ∈ T, M t := by
  rw [shiftSet_def, @Finset.mem_filter]
  simp

/-- Every coordinate in `T` belongs to `M.shiftSet T`, witnessed by `T' = T.val`. -/
theorem subset_shiftSet {ι ρ : Type*} [Fintype ι]
    (M : Matrix ι ρ (ZMod 2)) (T : Finset ι) :
    T ⊆ M.shiftSet T :=
  Finset.subset_iff.mpr fun j hj ↦ mem_shiftSet.mpr ⟨T.val, (hj : j ∈ T), le_rfl, rfl⟩

@[simp, grind =]
theorem shiftSet_empty {ι ρ : Type*} [Fintype ι]
    (M : Matrix ι ρ (ZMod 2)) :
    M.shiftSet ∅ = ∅ := by
  ext j; simp

/-- **Positive `[Nontrivial]` witness for `Matrix.shiftSet`**: on the `8 × 4` first-order
Reed–Muller generator matrix `affineRM3Matrix`, coordinate `0` lies in the shift set of `{0}`. -/
theorem zero_mem_shiftSet_affineRM3Matrix_singleton :
    (0 : Fin 3 → ZMod 2) ∈ TauCeti.LinearCode.affineRM3Matrix.shiftSet {0} :=
  subset_shiftSet _ _ (Finset.mem_singleton_self 0)

/-- **Negative `[Nontrivial]` witness for `Matrix.shiftSet`**: on `affineRM3Matrix`, coordinate
`![1, 0, 0]` does not belong to the shift set of `{0}` because rows `![1, 0, 0]` and `0` differ at
column `1`. -/
theorem notMem_shiftSet_affineRM3Matrix_singleton :
    (![1, 0, 0] : Fin 3 → ZMod 2) ∉ TauCeti.LinearCode.affineRM3Matrix.shiftSet {0} := by
  rw [mem_shiftSet]
  rintro ⟨T', hj, hcard, hsum⟩
  have hpos : 0 < T'.card := Multiset.card_pos_iff_exists_mem.mpr ⟨_, hj⟩
  have hone : T'.card = 1 := by simp only [Finset.card_singleton] at hcard; omega
  obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp hone
  rw [Multiset.mem_singleton] at hj; subst hj
  rw [Multiset.map_singleton, Multiset.sum_singleton] at hsum
  have hrow : TauCeti.LinearCode.affineRM3Matrix ![1, 0, 0] =
      TauCeti.LinearCode.affineRM3Matrix 0 :=
    hsum.trans (Finset.sum_singleton (fun t ↦ TauCeti.LinearCode.affineRM3Matrix t) 0)
  have hcol1 := congrFun hrow 1
  simp only [TauCeti.LinearCode.affineRM3Matrix_apply_one, Matrix.cons_val_zero,
    Pi.zero_apply] at hcol1
  exact one_ne_zero hcol1

/-- **Shift-representation coverage for `(3, δ)`-locally correctable binary matrices**: there exists
an absolute constant `c₀ ≥ 1` such that for every `(3, δ)`-locally correctable matrix
`M : Matrix ι ρ (ZMod 2)` on a nonempty finite coordinate type `ι` with `0 < δ`, every subset
`T : Finset ι` of cardinality at least `2 c₀ δ⁻¹ log |ι| log log |ι|` has shift set `M.shiftSet T`
of cardinality at least `(δ / 2) |ι|`. -/
theorem exists_shift_representation_three_lcc :
    ∃ c₀ : ℝ, 1 ≤ c₀ ∧
      ∀ {ι ρ : Type*} [Fintype ι] [Nonempty ι]
        {M : Matrix ι ρ (ZMod 2)} {δ : ℝ},
        0 < δ → M.IsLocallyCorrectableMatrix 3 δ →
        ∀ T : Finset ι,
          2 * c₀ * δ⁻¹ * Real.log (Fintype.card ι : ℝ) *
            Real.log (Real.log (Fintype.card ι : ℝ)) ≤ (T.card : ℝ) →
          (δ / 2) * (Fintype.card ι : ℝ) ≤ ((M.shiftSet T).card : ℝ) := by
  obtain ⟨c₀, hc₀, habszz⟩ := SimpleGraph.exists_abszz_rainbow_even_cover
  refine ⟨c₀, hc₀, fun {ι ρ} _ _ {M} {δ} hδ hM T hT ↦ ?_⟩
  classical
  have hn3 : 3 ≤ Fintype.card ι := three_le_card_of_isLocallyCorrectableMatrix hδ hM
  obtain ⟨H, hmatch, hcard, hsum_row⟩ := Matrix.isLocallyCorrectableMatrix_iff.mp hM
  let W : Finset ι := M.shiftSet T
  change (δ / 2) * (Fintype.card ι : ℝ) ≤ (W.card : ℝ)
  by_contra hlt
  push Not at hlt
  let headOf : Finset ι → ι := fun E ↦
    if h : E.Nonempty then h.choose else Classical.arbitrary ι
  let pairOf : Finset ι → Finset ι := fun E ↦ E.erase (headOf E)
  have hhead_mem : ∀ {E : Finset ι}, E.card = 3 → headOf E ∈ E := fun {E} hE3 ↦ by
    have hne : E.Nonempty := Finset.card_pos.mp (by omega)
    simp only [headOf, hne, ↓reduceDIte]
    exact hne.choose_spec
  have hpair_card : ∀ {E : Finset ι}, E.card = 3 → (pairOf E).card = 2 := fun {E} hE3 ↦ by
    have hm := hhead_mem hE3
    dsimp only [pairOf]
    rw [Finset.card_erase_of_mem hm, hE3]
  let Good : ↥T → Finset (Finset ι) := fun t ↦ (H t.1).edges.filter fun E ↦ headOf E ∉ W
  let Bad : ↥T → Finset (Finset ι) := fun t ↦ (H t.1).edges.filter fun E ↦ headOf E ∈ W
  let M_match : ↥T → Finset (Finset ι) := fun t ↦ (Good t).image pairOf
  have hBad_le : ∀ t : ↥T, (Bad t).card ≤ W.card := fun t ↦ by
    have hinj : Set.InjOn headOf (Bad t : Set (Finset ι)) := fun E₁ hE₁ E₂ hE₂ heq ↦ by
      have hE₁_edge : E₁ ∈ (H t.1).edges := (Finset.mem_filter.mp hE₁).1
      have hE₂_edge : E₂ ∈ (H t.1).edges := (Finset.mem_filter.mp hE₂).1
      by_contra hne
      have hdisj := TauCeti.UniformHypergraph.isEdgeMatching_iff.mp (hmatch t.1)
        hE₁_edge hE₂_edge hne
      exact Finset.disjoint_left.mp hdisj (hhead_mem ((H t.1).edge_card E₁ hE₁_edge))
        (heq ▸ hhead_mem ((H t.1).edge_card E₂ hE₂_edge))
    have hsub : (Bad t).image headOf ⊆ W := by
      intro x hx
      obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hE).2
    exact (Finset.card_image_of_injOn hinj).symm.trans_le (Finset.card_le_card hsub)
  have hM_card_eq : ∀ t : ↥T, (M_match t).card = (Good t).card := fun t ↦ by
    refine Finset.card_image_of_injOn fun E₁ hE₁ E₂ hE₂ heq ↦ ?_
    have hE₁_edge : E₁ ∈ (H t.1).edges := (Finset.mem_filter.mp hE₁).1
    have hE₂_edge : E₂ ∈ (H t.1).edges := (Finset.mem_filter.mp hE₂).1
    have hp2 : (pairOf E₁).card = 2 := hpair_card ((H t.1).edge_card E₁ hE₁_edge)
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (pairOf E₁).card)
    by_contra hne
    have hdisj := TauCeti.UniformHypergraph.isEdgeMatching_iff.mp (hmatch t.1)
      hE₁_edge hE₂_edge hne
    exact Finset.disjoint_left.mp hdisj (Finset.erase_subset _ _ hb)
      (Finset.erase_subset _ _ (heq ▸ hb))
  have hM_card_ge : ∀ t : ↥T, (δ / 2) * (Fintype.card ι : ℝ) ≤ ((M_match t).card : ℝ) := fun t ↦ by
    have hpart : (Bad t).card + (Good t).card = (H t.1).edges.card :=
      Finset.card_filter_add_card_filter_not fun E ↦ headOf E ∈ W
    have hpart_real : ((Bad t).card : ℝ) + ((Good t).card : ℝ) = ((H t.1).edges.card : ℝ) := by
      exact_mod_cast hpart
    have hBad_real : ((Bad t).card : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hBad_le t
    rw [hM_card_eq t]
    linarith [hcard t.1, hlt.le]
  have hcard2 : ∀ (t : ↥T), ∀ e ∈ M_match t, e.card = 2 := fun t e he ↦ by
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp he
    exact hpair_card ((H t.1).edge_card E (Finset.mem_filter.mp hE).1)
  have hdisj : ∀ t : ↥T, (M_match t : Set (Finset ι)).PairwiseDisjoint id := by
    intro t e₁ he₁ e₂ he₂ hne
    obtain ⟨E₁, hE₁, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨E₂, hE₂, rfl⟩ := Finset.mem_image.mp he₂
    have hE_ne : E₁ ≠ E₂ := fun hEq ↦ hne (congrArg pairOf hEq)
    exact Disjoint.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
      (TauCeti.UniformHypergraph.isEdgeMatching_iff.mp (hmatch t.1)
        (Finset.mem_filter.mp hE₁).1 (Finset.mem_filter.mp hE₂).1 hE_ne)
  have hsum_edges :
      c₀ * (Fintype.card ι : ℝ) * Real.log (Fintype.card ι : ℝ) *
        Real.log (Real.log (Fintype.card ι : ℝ)) ≤
      ∑ t : ↥T, ((M_match t).card : ℝ) := by
    have hδ0 : δ ≠ 0 := hδ.ne'
    calc c₀ * (Fintype.card ι : ℝ) * Real.log (Fintype.card ι : ℝ) *
            Real.log (Real.log (Fintype.card ι : ℝ))
        = (2 * c₀ * δ⁻¹ * Real.log (Fintype.card ι : ℝ) *
            Real.log (Real.log (Fintype.card ι : ℝ))) *
          ((δ / 2) * (Fintype.card ι : ℝ)) := by field_simp
      _ ≤ (T.card : ℝ) * ((δ / 2) * (Fintype.card ι : ℝ)) :=
          mul_le_mul_of_nonneg_right hT (by positivity)
      _ = ∑ _t : ↥T, (δ / 2) * (Fintype.card ι : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ ≤ ∑ t : ↥T, ((M_match t).card : ℝ) :=
          Finset.sum_le_sum fun t _ ↦ hM_card_ge t
  obtain ⟨S, e, hS2, he_mem, hfold⟩ := habszz hn3 M_match hcard2 hdisj hsum_edges
  let chosenEdge : ↥T → Finset ι := fun t ↦
    if ht : t ∈ S then (Finset.mem_image.mp (he_mem t ht)).choose else ∅
  have hchosen_good : ∀ t ∈ S, chosenEdge t ∈ Good t := fun t ht ↦ by
    simp only [chosenEdge, ht, ↓reduceDIte]
    exact (Finset.mem_image.mp (he_mem t ht)).choose_spec.1
  have hchosen_pair : ∀ t ∈ S, pairOf (chosenEdge t) = e t := fun t ht ↦ by
    simp only [chosenEdge, ht, ↓reduceDIte]
    exact (Finset.mem_image.mp (he_mem t ht)).choose_spec.2
  let a : ↥T → ι := fun t ↦ headOf (chosenEdge t)
  have ha_notMem : ∀ t ∈ S, a t ∉ W := fun t ht ↦
    (Finset.mem_filter.mp (hchosen_good t ht)).2
  have hrow_eq : ∀ t ∈ S, M t.1 = M (a t) + ∑ v ∈ e t, M v := fun t ht ↦ by
    have hE_edge : chosenEdge t ∈ (H t.1).edges :=
      (Finset.mem_filter.mp (hchosen_good t ht)).1
    have hm : a t ∈ chosenEdge t := hhead_mem ((H t.1).edge_card _ hE_edge)
    rw [hsum_row t.1 (chosenEdge t) hE_edge, ← hchosen_pair t ht]
    exact (Finset.add_sum_erase (chosenEdge t) (fun v ↦ M v) hm).symm
  have hsum_e_zero : ∑ t ∈ S, ∑ v ∈ e t, M v = 0 := by
    have hfold_sum := Finset.sum_fold_symmDiff_zmod2 S e (fun v ↦ M v)
    rw [hfold] at hfold_sum
    exact hfold_sum.symm.trans Finset.sum_empty
  have hsum_S : ∑ t ∈ S, M t.1 = ∑ t ∈ S, M (a t) := by
    calc ∑ t ∈ S, M t.1
        = ∑ t ∈ S, (M (a t) + ∑ v ∈ e t, M v) := Finset.sum_congr rfl hrow_eq
      _ = (∑ t ∈ S, M (a t)) + ∑ t ∈ S, ∑ v ∈ e t, M v := Finset.sum_add_distrib
      _ = ∑ t ∈ S, M (a t) := by rw [hsum_e_zero, add_zero]
  let S' : Finset ι := S.map ⟨Subtype.val, Subtype.val_injective⟩
  have hS'_sub : S' ⊆ T := by
    intro x hx
    obtain ⟨t, -, rfl⟩ := Finset.mem_map.mp hx
    exact t.2
  have hS'_sum : ∑ x ∈ S', M x = ∑ t ∈ S, M t.1 :=
    Finset.sum_map S ⟨Subtype.val, Subtype.val_injective⟩ (fun x ↦ M x)
  let T₀ : Finset ι := T \ S'
  let T' : Multiset ι := T₀.val + S.val.map a
  have hT'_card : T'.card = T.card := by
    calc T'.card
        = T₀.card + (S.val.map a).card := Multiset.card_add _ _
      _ = T₀.card + S.card := by rw [Multiset.card_map]; rfl
      _ = T₀.card + S'.card := by rw [Finset.card_map]
      _ = (T₀ ∪ S').card := (Finset.card_union_of_disjoint sdiff_disjoint).symm
      _ = T.card := by rw [sdiff_union_of_subset hS'_sub]
  have hT'_sum : (T'.map fun v ↦ M v).sum = ∑ x ∈ T, M x := by
    calc (T'.map fun v ↦ M v).sum
        = (T₀.val.map fun v ↦ M v).sum + ((S.val.map a).map fun v ↦ M v).sum := by
            rw [Multiset.map_add, Multiset.sum_add]
      _ = (∑ x ∈ T₀, M x) + ∑ t ∈ S, M (a t) := by rw [Multiset.map_map]; rfl
      _ = (∑ x ∈ T₀, M x) + ∑ x ∈ S', M x := by rw [← hsum_S, hS'_sum]
      _ = ∑ x ∈ T₀ ∪ S', M x := (Finset.sum_union sdiff_disjoint).symm
      _ = ∑ x ∈ T, M x := by rw [sdiff_union_of_subset hS'_sub]
  obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have ha_mem_T' : a t₀ ∈ T' :=
    Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem a ht₀))
  have ha_mem_W : a t₀ ∈ W :=
    mem_shiftSet.mpr ⟨T', ha_mem_T', hT'_card.le, hT'_sum⟩
  exact ha_notMem t₀ ht₀ ha_mem_W

/-! ### 3. Row-Sum Compression, Dual Covering Radius, and Main `3`-LCC Dimension Bound -/

private lemma exists_disjoint_blocks_of_mul_le
    {ι : Type*} [DecidableEq ι] {p K : ℕ} {J : Finset ι} (hpK : p * K ≤ J.card) :
    ∃ T : Fin p → Finset ι,
      (∀ ℓ, (T ℓ).card = K) ∧
      ((Finset.univ : Finset (Fin p)) : Set (Fin p)).PairwiseDisjoint T ∧
      Finset.univ.biUnion T ⊆ J := by
  let eqv : Fin J.card ≃ ↥J := (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm
  have hlt_idx : ∀ (ℓ : Fin p) (r : Fin K), ℓ.val * K + r.val < J.card := fun ℓ r ↦
    calc ℓ.val * K + r.val
        < ℓ.val * K + K := Nat.add_lt_add_left r.isLt _
      _ = (ℓ.val + 1) * K := (Nat.succ_mul ℓ.val K).symm
      _ ≤ p * K := Nat.mul_le_mul_right K ℓ.isLt
      _ ≤ J.card := hpK
  let f : Fin p → Fin K → ι := fun ℓ r ↦ (eqv ⟨ℓ.val * K + r.val, hlt_idx ℓ r⟩).1
  have hf_mem : ∀ (ℓ : Fin p) (r : Fin K), f ℓ r ∈ J := fun ℓ r ↦
    (eqv ⟨ℓ.val * K + r.val, hlt_idx ℓ r⟩).2
  have hf_inj : ∀ {ℓ₁ ℓ₂ : Fin p} {r₁ r₂ : Fin K},
      f ℓ₁ r₁ = f ℓ₂ r₂ → ℓ₁ = ℓ₂ ∧ r₁ = r₂ := by
    intro ℓ₁ ℓ₂ r₁ r₂ hfeq
    have hnat : ℓ₁.val * K + r₁.val = ℓ₂.val * K + r₂.val :=
      Fin.mk.inj (eqv.injective (Subtype.ext hfeq))
    have hℓ_eq : ℓ₁.val = ℓ₂.val := by
      rcases lt_trichotomy ℓ₁.val ℓ₂.val with h12 | h12 | h12
      · exfalso
        have hstep : (ℓ₁.val + 1) * K ≤ ℓ₂.val * K := Nat.mul_le_mul_right K h12
        have h1 : ℓ₁.val * K + r₁.val < (ℓ₁.val + 1) * K := by
          rw [Nat.succ_mul]; exact Nat.add_lt_add_left r₁.isLt _
        omega
      · exact h12
      · exfalso
        have hstep : (ℓ₂.val + 1) * K ≤ ℓ₁.val * K := Nat.mul_le_mul_right K h12
        have h2 : ℓ₂.val * K + r₂.val < (ℓ₂.val + 1) * K := by
          rw [Nat.succ_mul]; exact Nat.add_lt_add_left r₂.isLt _
        omega
    rw [hℓ_eq] at hnat
    exact ⟨Fin.ext hℓ_eq, Fin.ext (Nat.add_left_cancel hnat)⟩
  refine ⟨fun ℓ ↦ Finset.univ.image (f ℓ), fun ℓ ↦ ?_, fun ℓ₁ _ ℓ₂ _ hne ↦ ?_, fun x hx ↦ ?_⟩
  · rw [Finset.card_image_of_injective _ fun r₁ r₂ h ↦ (hf_inj h).2,
      Finset.card_univ, Fintype.card_fin]
  · refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    obtain ⟨r₁, -, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨r₂, -, heq⟩ := Finset.mem_image.mp hx₂
    exact hne (hf_inj heq.symm).1
  · obtain ⟨ℓ, -, hxT⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hxT
    exact hf_mem ℓ r

private lemma exists_smaller_row_sum_of_shiftSet
    {ι ρ : Type*} [Fintype ι] [Nonempty ι]
    (M : Matrix ι ρ (ZMod 2)) {δ : ℝ} (hδ : 0 < δ)
    {p K : ℕ} (hp_ge : 4 * δ⁻¹ ≤ (p : ℝ))
    (hshift : ∀ T : Finset ι, T.card = K →
      (δ / 2) * (Fintype.card ι : ℝ) ≤ ((M.shiftSet T).card : ℝ))
    {J : Finset ι} (hpK : p * K ≤ J.card) :
    ∃ I₁ : Finset ι, I₁.card < J.card ∧ ∑ i ∈ I₁, M i = ∑ i ∈ J, M i := by
  classical
  let n : ℕ := Fintype.card ι
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨T, hT_card, hT_disj, hU_sub⟩ := exists_disjoint_blocks_of_mul_le hpK
  let U : Finset ι := Finset.univ.biUnion T
  let R : Finset ι := J \ U
  have hU_R_disj : Disjoint U R := disjoint_sdiff_self_right
  have hU_union_R : U ∪ R = J := union_sdiff_of_subset hU_sub
  let W : Fin p → Finset ι := fun ℓ ↦ M.shiftSet (T ℓ)
  have hW_ge : ∀ ℓ : Fin p, (δ / 2) * (n : ℝ) ≤ ((W ℓ).card : ℝ) := fun ℓ ↦
    hshift (T ℓ) (hT_card ℓ)
  have hsum_W_gt : n < ∑ ℓ : Fin p, (W ℓ).card := by
    have hreal : (n : ℝ) < ∑ ℓ : Fin p, ((W ℓ).card : ℝ) := by
      have hδ0 : δ ≠ 0 := hδ.ne'
      calc (n : ℝ)
          < 2 * (n : ℝ) := by linarith
        _ = (4 * δ⁻¹) * ((δ / 2) * (n : ℝ)) := by field_simp; ring
        _ ≤ (p : ℝ) * ((δ / 2) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hp_ge (by positivity)
        _ = ∑ _ℓ : Fin p, (δ / 2) * (n : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ ℓ : Fin p, ((W ℓ).card : ℝ) := Finset.sum_le_sum fun ℓ _ ↦ hW_ge ℓ
    exact_mod_cast hreal
  have hnot_disj : ¬ ((Finset.univ : Finset (Fin p)) : Set (Fin p)).PairwiseDisjoint W :=
    fun hdisjW ↦ by
      have hle : ∑ ℓ : Fin p, (W ℓ).card ≤ n :=
        (Finset.card_biUnion hdisjW).symm.trans_le (Finset.card_le_univ _)
      omega
  obtain ⟨ℓ₁, -, ℓ₂, -, hℓ_ne, hnd⟩ :
      ∃ ℓ₁ ∈ ((Finset.univ : Finset (Fin p)) : Set (Fin p)),
        ∃ ℓ₂ ∈ ((Finset.univ : Finset (Fin p)) : Set (Fin p)),
          ℓ₁ ≠ ℓ₂ ∧ ¬ Disjoint (W ℓ₁) (W ℓ₂) := by
    by_contra hall
    push Not at hall
    exact hnot_disj hall
  obtain ⟨j, hj₁, hj₂⟩ := Finset.not_disjoint_iff.mp hnd
  obtain ⟨T₁', hjT₁, hT₁_card, hT₁_sum⟩ := mem_shiftSet.mp hj₁
  obtain ⟨T₂', hjT₂, hT₂_card, hT₂_sum⟩ := mem_shiftSet.mp hj₂
  let RestIdx : Finset (Fin p) := (Finset.univ.erase ℓ₁).erase ℓ₂
  have hℓ₁_mem_erase : ℓ₁ ∈ Finset.univ.erase ℓ₂ :=
    Finset.mem_erase.mpr ⟨hℓ_ne, Finset.mem_univ ℓ₁⟩
  have huniv_decomp : (Finset.univ : Finset (Fin p)) = insert ℓ₂ (insert ℓ₁ RestIdx) := by
    have h1 : insert ℓ₁ RestIdx = Finset.univ.erase ℓ₂ := by
      dsimp only [RestIdx]
      rw [Finset.erase_right_comm, Finset.insert_erase hℓ₁_mem_erase]
    rw [h1, Finset.insert_erase (Finset.mem_univ ℓ₂)]
  have hℓ₁_notMem_rest : ℓ₁ ∉ RestIdx := by
    dsimp only [RestIdx]
    rw [Finset.erase_right_comm]
    exact Finset.notMem_erase ℓ₁ _
  have hℓ₂_notMem_ins : ℓ₂ ∉ insert ℓ₁ RestIdx := by
    rw [Finset.mem_insert, not_or]
    exact ⟨hℓ_ne.symm, Finset.notMem_erase ℓ₂ _⟩
  let S_mult : Multiset ι :=
    T₁'.erase j + T₂'.erase j + RestIdx.val.bind (fun ℓ ↦ (T ℓ).val) + R.val
  have hcard_T₁_erase : (T₁'.erase j).card + 1 = T₁'.card := Multiset.card_erase_add_one hjT₁
  have hcard_T₂_erase : (T₂'.erase j).card + 1 = T₂'.card := Multiset.card_erase_add_one hjT₂
  have hU_card_decomp :
      U.card = (T ℓ₁).card + (T ℓ₂).card + ∑ ℓ ∈ RestIdx, (T ℓ).card := by
    calc U.card
        = ∑ ℓ : Fin p, (T ℓ).card := Finset.card_biUnion hT_disj
      _ = (T ℓ₂).card + ((T ℓ₁).card + ∑ ℓ ∈ RestIdx, (T ℓ).card) := by
          rw [huniv_decomp, Finset.sum_insert hℓ₂_notMem_ins, Finset.sum_insert hℓ₁_notMem_rest]
      _ = (T ℓ₁).card + (T ℓ₂).card + ∑ ℓ ∈ RestIdx, (T ℓ).card := by omega
  have hJ_card_decomp : J.card = U.card + R.card := by
    rw [← hU_union_R, Finset.card_union_of_disjoint hU_R_disj]
  have hrest_mult_card :
      (RestIdx.val.bind (fun ℓ ↦ (T ℓ).val)).card = ∑ ℓ ∈ RestIdx, (T ℓ).card := by
    rw [Multiset.card_bind]; rfl
  have hS_mult_lt : S_mult.card < J.card := by
    have hScard : S_mult.card = (T₁'.erase j).card + (T₂'.erase j).card +
        (∑ ℓ ∈ RestIdx, (T ℓ).card) + R.card := by
      dsimp only [S_mult]
      rw [Multiset.card_add, Multiset.card_add, Multiset.card_add, hrest_mult_card]
      rfl
    omega
  have hsum_erase_pair :
      ((T₁'.erase j).map fun i ↦ M i).sum + ((T₂'.erase j).map fun i ↦ M i).sum =
        (∑ i ∈ T ℓ₁, M i) + ∑ i ∈ T ℓ₂, M i := by
    have h1 : (T₁'.map fun i ↦ M i).sum = M j + ((T₁'.erase j).map fun i ↦ M i).sum := by
      conv_lhs => rw [← Multiset.cons_erase hjT₁, Multiset.map_cons, Multiset.sum_cons]
    have h2 : (T₂'.map fun i ↦ M i).sum = M j + ((T₂'.erase j).map fun i ↦ M i).sum := by
      conv_lhs => rw [← Multiset.cons_erase hjT₂, Multiset.map_cons, Multiset.sum_cons]
    have hjj : M j + M j = 0 := by
      simpa [show (1 : ZMod 2) + 1 = 0 from rfl] using (add_smul (1 : ZMod 2) 1 (M j)).symm
    rw [← hT₁_sum, ← hT₂_sum, h1, h2]
    calc ((T₁'.erase j).map fun i ↦ M i).sum + ((T₂'.erase j).map fun i ↦ M i).sum
        = (M j + M j) + (((T₁'.erase j).map fun i ↦ M i).sum +
            ((T₂'.erase j).map fun i ↦ M i).sum) := by rw [hjj, zero_add]
      _ = (M j + ((T₁'.erase j).map fun i ↦ M i).sum) +
            (M j + ((T₂'.erase j).map fun i ↦ M i).sum) := by abel
  have hrest_mult_sum :
      ((RestIdx.val.bind (fun ℓ ↦ (T ℓ).val)).map fun i ↦ M i).sum =
        ∑ ℓ ∈ RestIdx, ∑ i ∈ T ℓ, M i := by
    rw [Multiset.map_bind, Multiset.sum_bind]; rfl
  have hS_mult_sum : (S_mult.map fun i ↦ M i).sum = ∑ i ∈ J, M i := by
    have hU_sum : ∑ i ∈ U, M i =
        (∑ i ∈ T ℓ₁, M i) + (∑ i ∈ T ℓ₂, M i) + ∑ ℓ ∈ RestIdx, ∑ i ∈ T ℓ, M i := by
      calc ∑ i ∈ U, M i
          = ∑ ℓ : Fin p, ∑ i ∈ T ℓ, M i := Finset.sum_biUnion hT_disj
        _ = (∑ i ∈ T ℓ₂, M i) + ((∑ i ∈ T ℓ₁, M i) + ∑ ℓ ∈ RestIdx, ∑ i ∈ T ℓ, M i) := by
            rw [huniv_decomp, Finset.sum_insert hℓ₂_notMem_ins, Finset.sum_insert hℓ₁_notMem_rest]
        _ = (∑ i ∈ T ℓ₁, M i) + (∑ i ∈ T ℓ₂, M i) + ∑ ℓ ∈ RestIdx, ∑ i ∈ T ℓ, M i := by abel
    calc (S_mult.map fun i ↦ M i).sum
        = (((T₁'.erase j).map fun i ↦ M i).sum + ((T₂'.erase j).map fun i ↦ M i).sum) +
            ((RestIdx.val.bind (fun ℓ ↦ (T ℓ).val)).map fun i ↦ M i).sum +
            (R.val.map fun i ↦ M i).sum := by
            dsimp only [S_mult]
            simp only [Multiset.map_add, Multiset.sum_add, add_assoc]
      _ = ((∑ i ∈ T ℓ₁, M i) + (∑ i ∈ T ℓ₂, M i) + ∑ ℓ ∈ RestIdx, ∑ i ∈ T ℓ, M i) +
            ∑ i ∈ R, M i := by rw [hsum_erase_pair, hrest_mult_sum]; rfl
      _ = (∑ i ∈ U, M i) + ∑ i ∈ R, M i := by rw [hU_sum]
      _ = ∑ i ∈ U ∪ R, M i := (Finset.sum_union hU_R_disj).symm
      _ = ∑ i ∈ J, M i := by rw [hU_union_R]
  exact ⟨S_mult.oddSupport,
    (Multiset.card_oddSupport_le_card S_mult).trans_lt hS_mult_lt,
    (Multiset.sum_oddSupport_eq_sum_map S_mult (fun i ↦ M i)).trans hS_mult_sum⟩

/-- **Row-sum compression for `(3, δ)`-locally correctable binary matrices**: there exists an
absolute constant `C₀ > 0` such that for every `(3, δ)`-locally correctable matrix
`M : Matrix ι ρ (ZMod 2)` on a nonempty finite coordinate type `ι` with `0 < δ` and every subset
`I₀ : Finset ι`, the sum `∑ i ∈ I₀, M i` equals `∑ i ∈ I, M i` for some subset `I : Finset ι` of
cardinality at most `C₀ δ⁻¹ ^ 2 log |ι| log log |ι|`. -/
theorem exists_three_lcc_sum_compression :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ {ι ρ : Type*} [Fintype ι] [Nonempty ι]
        {M : Matrix ι ρ (ZMod 2)} {δ : ℝ},
        0 < δ → M.IsLocallyCorrectableMatrix 3 δ →
        ∀ I₀ : Finset ι,
          ∃ I : Finset ι,
            (I.card : ℝ) ≤ C₀ * δ⁻¹ ^ 2 * Real.log (Fintype.card ι : ℝ) *
              Real.log (Real.log (Fintype.card ι : ℝ)) ∧
            ∑ i ∈ I, M i = ∑ i ∈ I₀, M i := by
  obtain ⟨c₀, hc₀, hshift⟩ := exists_shift_representation_three_lcc
  let L₃ : ℝ := Real.log (3 : ℝ) * Real.log (Real.log (3 : ℝ))
  have hL₃_pos : 0 < L₃ := mul_pos (zero_lt_one.trans one_lt_log_three) log_log_three_pos
  let C₀ : ℝ := 5 * (2 * c₀ + L₃⁻¹)
  have hC₀_pos : 0 < C₀ := by positivity
  refine ⟨C₀, hC₀_pos, fun {ι ρ} _ _ {M} {δ} hδ hM I₀ ↦ ?_⟩
  classical
  let n : ℕ := Fintype.card ι
  have hn3 : 3 ≤ n := three_le_card_of_isLocallyCorrectableMatrix hδ hM
  have hinv3 : 3 ≤ δ⁻¹ := three_le_inv_of_isLocallyCorrectableMatrix hδ hM
  have hinv1 : 1 ≤ δ⁻¹ := by linarith
  let L : ℝ := Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))
  have hL₃_le_L : L₃ ≤ L :=
    mul_le_mul (log_three_le_log_of_three_le hn3) (log_log_three_le_of_three_le hn3)
      log_log_three_pos.le (zero_lt_one.trans (one_lt_log_three.trans_le
        (log_three_le_log_of_three_le hn3))).le
  have hL_pos : 0 < L := hL₃_pos.trans_le hL₃_le_L
  let K : ℕ := ⌈2 * c₀ * δ⁻¹ * L⌉₊
  let p : ℕ := ⌈4 * δ⁻¹⌉₊
  have hK_ge : 2 * c₀ * δ⁻¹ * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤ (K : ℝ) := by
    simpa [K, L, mul_assoc] using Nat.le_ceil (2 * c₀ * δ⁻¹ * L)
  have hp_ge_real : 4 * δ⁻¹ ≤ (p : ℝ) := Nat.le_ceil (4 * δ⁻¹)
  have hpK_bound : (p * K : ℝ) ≤ C₀ * δ⁻¹ ^ 2 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
    have hp_le : (p : ℝ) ≤ 5 * δ⁻¹ := by
      have hceil : (p : ℝ) < 4 * δ⁻¹ + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith
    have h1_le_L : 1 ≤ L₃⁻¹ * L := by
      calc (1 : ℝ) = L₃⁻¹ * L₃ := (inv_mul_cancel₀ hL₃_pos.ne').symm
        _ ≤ L₃⁻¹ * L := mul_le_mul_of_nonneg_left hL₃_le_L (inv_pos.mpr hL₃_pos).le
    have h1_le_δL : 1 ≤ L₃⁻¹ * δ⁻¹ * L := by
      calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
        _ ≤ δ⁻¹ * (L₃⁻¹ * L) := mul_le_mul hinv1 h1_le_L zero_le_one (by positivity)
        _ = L₃⁻¹ * δ⁻¹ * L := by ring
    have hK_le : (K : ℝ) ≤ (2 * c₀ + L₃⁻¹) * δ⁻¹ * L := by
      have hceil : (K : ℝ) < 2 * c₀ * δ⁻¹ * L + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith
    calc (p * K : ℝ)
        ≤ (5 * δ⁻¹) * ((2 * c₀ + L₃⁻¹) * δ⁻¹ * L) :=
          mul_le_mul hp_le hK_le (Nat.cast_nonneg K) (by positivity)
      _ = C₀ * δ⁻¹ ^ 2 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
          dsimp only [C₀, L]; ring
  suffices hcomp : ∀ m : ℕ, ∀ J : Finset ι, J.card = m →
      ∃ I : Finset ι, I.card < p * K ∧ ∑ i ∈ I, M i = ∑ i ∈ J, M i by
    obtain ⟨I, hI_lt, hI_sum⟩ := hcomp I₀.card I₀ rfl
    have hI_le_real : (I.card : ℝ) ≤ (p * K : ℝ) := by exact_mod_cast hI_lt.le
    exact ⟨I, hI_le_real.trans hpK_bound, hI_sum⟩
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro J hJ_card
    by_cases hlt : J.card < p * K
    · exact ⟨J, hlt, rfl⟩
    obtain ⟨I₁, hI₁_lt, hI₁_sum⟩ :=
      exists_smaller_row_sum_of_shiftSet M hδ hp_ge_real
        (fun T hT ↦ hshift hδ hM T (hT ▸ hK_ge)) (Nat.not_lt.mp hlt)
    obtain ⟨I, hI_lt, hI_eq⟩ := ih I₁.card (hJ_card ▸ hI₁_lt) I₁ rfl
    exact ⟨I, hI_lt, hI_eq.trans hI₁_sum⟩

end Matrix

namespace TauCeti
namespace LinearCode

/-- **Row-sum representation bound for column generator matrices of binary linear `3`-LCCs**: there
exists an absolute constant `C₀ > 0` such that for every binary linear `(3, δ)`-locally correctable
code `C` on a nonempty finite coordinate type `ι` with `0 < δ`, every column generator matrix
`M : Matrix ι ρ (ZMod 2)` of `C`, and every vector `x : ρ → ZMod 2`, there exists a subset
`I : Finset ι` of cardinality at most `C₀ δ⁻¹ ^ 2 log |ι| log log |ι|` satisfying
`∑ i ∈ I, M i = x`. -/
theorem exists_three_lcc_row_sum_bound :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ {ι ρ : Type*} [Fintype ι] [Nonempty ι] [Fintype ρ]
        {C : LinearCode (ZMod 2) ι} {M : Matrix ι ρ (ZMod 2)} {δ : ℝ},
        0 < δ → C.IsLocallyCorrectable 3 δ → C.IsColumnGeneratorMatrix M →
        ∀ x : ρ → ZMod 2,
          ∃ I : Finset ι,
            (I.card : ℝ) ≤ C₀ * δ⁻¹ ^ 2 * Real.log (Fintype.card ι : ℝ) *
              Real.log (Real.log (Fintype.card ι : ℝ)) ∧
            ∑ i ∈ I, M i = x := by
  obtain ⟨C₀, hC₀, hcomp⟩ := Matrix.exists_three_lcc_sum_compression
  refine ⟨C₀, hC₀, fun {ι ρ} _ _ _ {C} {M} {δ} hδ hC hM x ↦ ?_⟩
  have hLCC : M.IsLocallyCorrectableMatrix 3 δ :=
    isLocallyCorrectable_iff_forall_isColumnGeneratorMatrix.mp hC M hM
  obtain ⟨I₀, hI₀⟩ := hM.exists_finset_sum_eq x
  obtain ⟨I, hI_card, hI_sum⟩ := hcomp hδ hLCC I₀
  exact ⟨I, hI_card, hI_sum.trans hI₀⟩

/-- **Dual covering-radius upper bound for binary linear `3`-LCCs**: there exists an absolute
constant `C₀ > 0` such that for every binary linear `(3, δ)`-locally correctable code `C` on a
nonempty finite coordinate type `ι` with `0 < δ`, the Euclidean dual code `C.euclideanDual` has
covering radius at most `C₀ δ⁻¹ ^ 2 log |ι| log log |ι|`. -/
theorem exists_three_lcc_coveringRadius_dual_le :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ {ι : Type*} [Fintype ι] [Nonempty ι]
        {C : LinearCode (ZMod 2) ι} {δ : ℝ},
        0 < δ → C.IsLocallyCorrectable 3 δ →
        (coveringRadius (C.euclideanDual : Set (ι → ZMod 2)) : ℝ) ≤
          C₀ * δ⁻¹ ^ 2 * Real.log (Fintype.card ι : ℝ) *
            Real.log (Real.log (Fintype.card ι : ℝ)) := by
  obtain ⟨C₀, hC₀, hrow⟩ := exists_three_lcc_row_sum_bound
  refine ⟨C₀, hC₀, fun {ι} _ _ {C} {δ} hδ hC ↦ ?_⟩
  obtain ⟨M, hM⟩ := exists_isColumnGeneratorMatrix C
  have hn3 : 3 ≤ Fintype.card ι := hC.le_card hδ
  have hlog_pos : 0 < Real.log (Fintype.card ι : ℝ) :=
    (zero_lt_one.trans one_lt_log_three).trans_le (log_three_le_log_of_three_le hn3)
  have hllog_pos : 0 < Real.log (Real.log (Fintype.card ι : ℝ)) :=
    log_log_three_pos.trans_le (log_log_three_le_of_three_le hn3)
  let R : ℝ := C₀ * δ⁻¹ ^ 2 * Real.log (Fintype.card ι : ℝ) *
    Real.log (Real.log (Fintype.card ι : ℝ))
  have hR_nonneg : 0 ≤ R := by positivity
  let B : ℕ := ⌊R⌋₊
  have hcov : coveringRadius (C.euclideanDual : Set (ι → ZMod 2)) ≤ B :=
    hM.coveringRadius_euclideanDual_le_of_forall_sum_rows fun x ↦ by
      obtain ⟨I, hI_card, hI_sum⟩ := hrow hδ hC hM x
      exact ⟨I, Nat.le_floor hI_card, hI_sum⟩
  exact (Nat.cast_le.mpr hcov).trans (Nat.floor_le hR_nonneg)

/-- **Near-tight dimension upper bound for binary linear `3`-LCCs**: there exists an absolute
constant `C₀ > 0` such that every binary linear `(3, δ)`-locally correctable code `C` on a nonempty
finite coordinate type `ι` with `0 < δ` satisfies
`Module.finrank (ZMod 2) C ≤ C₀ δ⁻¹ ^ 2 (log |ι|) ^ 2 log log |ι|`. -/
theorem exists_three_lcc_finrank_le :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ {ι : Type*} [Fintype ι] [Nonempty ι]
        {C : LinearCode (ZMod 2) ι} {δ : ℝ},
        0 < δ → C.IsLocallyCorrectable 3 δ →
        (Module.finrank (ZMod 2) C : ℝ) ≤
          C₀ * δ⁻¹ ^ 2 * (Real.log (Fintype.card ι : ℝ)) ^ 2 *
            Real.log (Real.log (Fintype.card ι : ℝ)) := by
  obtain ⟨C₁, hC₁, hrow⟩ := exists_three_lcc_row_sum_bound
  let L₃ : ℝ := Real.log (3 : ℝ) * Real.log (Real.log (3 : ℝ))
  have hL₃_pos : 0 < L₃ := mul_pos (zero_lt_one.trans one_lt_log_three) log_log_three_pos
  have hlog2_pos : 0 < Real.log (2 : ℝ) := by
    simpa [Real.log_one] using Real.log_lt_log zero_lt_one (by norm_num : (1 : ℝ) < 2)
  let C₀ : ℝ := (C₁ + L₃⁻¹) / Real.log (2 : ℝ)
  have hC₀_pos : 0 < C₀ := by positivity
  refine ⟨C₀, hC₀_pos, fun {ι} _ _ {C} {δ} hδ hC ↦ ?_⟩
  classical
  let n : ℕ := Fintype.card ι
  let k : ℕ := Module.finrank (ZMod 2) C
  obtain ⟨M, hM⟩ := exists_isColumnGeneratorMatrix C
  have hLCC : M.IsLocallyCorrectableMatrix 3 δ :=
    isLocallyCorrectable_iff_forall_isColumnGeneratorMatrix.mp hC M hM
  have hn3 : 3 ≤ n := three_le_card_of_isLocallyCorrectableMatrix hδ hLCC
  have hinv3 : 3 ≤ δ⁻¹ := three_le_inv_of_isLocallyCorrectableMatrix hδ hLCC
  have hinv_sq : 1 ≤ δ⁻¹ ^ 2 := by nlinarith
  have hlog_n_pos : 0 < Real.log (n : ℝ) :=
    (zero_lt_one.trans one_lt_log_three).trans_le (log_three_le_log_of_three_le hn3)
  let L : ℝ := Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))
  have hL₃_le_L : L₃ ≤ L :=
    mul_le_mul (log_three_le_log_of_three_le hn3) (log_log_three_le_of_three_le hn3)
      log_log_three_pos.le hlog_n_pos.le
  let R : ℝ := C₁ * δ⁻¹ ^ 2 * L
  have hR_pos : 0 < R := by
    have hL_pos : 0 < L := hL₃_pos.trans_le hL₃_le_L
    positivity
  let B : ℕ := ⌊R⌋₊
  have hexists_I : ∀ x : Fin k → ZMod 2, ∃ I : Finset ι, I.card ≤ B ∧ ∑ i ∈ I, M i = x := by
    intro x
    obtain ⟨I, hI_card, hI_sum⟩ := hrow hδ hC hM x
    exact ⟨I, Nat.le_floor (by simpa [R, L, n, mul_assoc] using hI_card), hI_sum⟩
  let chosenSet : (Fin k → ZMod 2) → Finset ι := fun x ↦ (hexists_I x).choose
  have hchosen_card : ∀ x : Fin k → ZMod 2, (chosenSet x).card ≤ B := fun x ↦
    (hexists_I x).choose_spec.1
  have hchosen_sum : ∀ x : Fin k → ZMod 2, ∑ i ∈ chosenSet x, M i = x := fun x ↦
    (hexists_I x).choose_spec.2
  let ind : (Fin k → ZMod 2) → (ι → ZMod 2) := fun x i ↦
    if i ∈ chosenSet x then 1 else 0
  have hind_filter : ∀ x : Fin k → ZMod 2,
      (Finset.univ.filter fun i : ι ↦ (0 : ZMod 2) ≠ ind x i) = chosenSet x := fun x ↦ by
    ext i
    simp [ind]
  have hind_inj : Function.Injective ind := by
    intro x y hxy
    have hset : chosenSet x = chosenSet y := by
      rw [← hind_filter x, ← hind_filter y, hxy]
    rw [← hchosen_sum x, ← hchosen_sum y, hset]
  have hind_mem : ∀ x : Fin k → ZMod 2, ind x ∈ hammingBall (0 : ι → ZMod 2) B := fun x ↦ by
    rw [mem_hammingBall]
    exact (congrArg Finset.card (hind_filter x)).trans_le (hchosen_card x)
  have himg_sub : Finset.univ.image ind ⊆ hammingBall (0 : ι → ZMod 2) B := by
    intro w hw
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hw
    exact hind_mem x
  have h2k_le_vol : 2 ^ k ≤ hammingBallVolume 2 n B := by
    calc 2 ^ k
        = Fintype.card (Fin k → ZMod 2) := by
            simp [Fintype.card_pi, ZMod.card]
      _ = (Finset.univ.image ind).card := by
            rw [Finset.card_image_of_injective _ hind_inj, Finset.card_univ]
      _ ≤ (hammingBall (0 : ι → ZMod 2) B).card := Finset.card_le_card himg_sub
      _ = hammingBallVolume 2 n B := by
            rw [card_hammingBall, ZMod.card]
  have hvol_le_pow : hammingBallVolume 2 n B ≤ n ^ (B + 1) := by
    rw [hammingBallVolume_def]
    calc ∑ j ∈ Finset.range (B + 1), n.choose j * (2 - 1) ^ j
        = ∑ j ∈ Finset.range (B + 1), n.choose j := by simp
      _ ≤ ∑ j ∈ Finset.range (B + 1), n ^ j := Finset.sum_le_sum fun j _ ↦
          Nat.choose_eq_descFactorial_div_factorial n j ▸
            (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow n j)
      _ ≤ n ^ (B + 1) := sum_pow_le_pow_succ (by omega) B
  have h2k_le_pow_real : (2 : ℝ) ^ k ≤ (n : ℝ) ^ (B + 1) := by
    exact_mod_cast h2k_le_vol.trans hvol_le_pow
  have hlog_ineq : (k : ℝ) * Real.log (2 : ℝ) ≤ ((B + 1 : ℕ) : ℝ) * Real.log (n : ℝ) := by
    simpa [Real.log_pow] using Real.log_le_log (by positivity) h2k_le_pow_real
  have hB1_le : ((B + 1 : ℕ) : ℝ) ≤ (C₁ + L₃⁻¹) * δ⁻¹ ^ 2 * L := by
    have hB_le_R : (B : ℝ) ≤ R := Nat.floor_le hR_pos.le
    have h1_le_L : 1 ≤ L₃⁻¹ * L := by
      calc (1 : ℝ) = L₃⁻¹ * L₃ := (inv_mul_cancel₀ hL₃_pos.ne').symm
        _ ≤ L₃⁻¹ * L := mul_le_mul_of_nonneg_left hL₃_le_L (inv_pos.mpr hL₃_pos).le
    have h1_le : 1 ≤ L₃⁻¹ * δ⁻¹ ^ 2 * L := by
      calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
        _ ≤ δ⁻¹ ^ 2 * (L₃⁻¹ * L) := mul_le_mul hinv_sq h1_le_L zero_le_one (by positivity)
        _ = L₃⁻¹ * δ⁻¹ ^ 2 * L := by ring
    push_cast
    dsimp only [R] at hB_le_R
    linarith
  have hk_mul_log2 :
      (k : ℝ) * Real.log (2 : ℝ) ≤
        (C₁ + L₃⁻¹) * δ⁻¹ ^ 2 * (Real.log (n : ℝ)) ^ 2 * Real.log (Real.log (n : ℝ)) := by
    calc (k : ℝ) * Real.log (2 : ℝ)
        ≤ ((B + 1 : ℕ) : ℝ) * Real.log (n : ℝ) := hlog_ineq
      _ ≤ ((C₁ + L₃⁻¹) * δ⁻¹ ^ 2 * L) * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_right hB1_le hlog_n_pos.le
      _ = (C₁ + L₃⁻¹) * δ⁻¹ ^ 2 * (Real.log (n : ℝ)) ^ 2 * Real.log (Real.log (n : ℝ)) := by
          dsimp only [L]; ring
  have hdiv : (k : ℝ) ≤
      ((C₁ + L₃⁻¹) * δ⁻¹ ^ 2 * (Real.log (n : ℝ)) ^ 2 * Real.log (Real.log (n : ℝ))) /
        Real.log (2 : ℝ) :=
    (le_div_iff₀ hlog2_pos).mpr hk_mul_log2
  refine hdiv.trans_eq ?_
  dsimp only [C₀]
  ring

/-! ### 4. Domain-Authentic Joint-Hypothesis Non-Vacuity Witnesses on `affineRM3Code` -/

/-- **Joint-hypothesis non-vacuity witness for `exists_three_lcc_coveringRadius_dual_le`**: the
nontrivial `[8, 4]` binary first-order Reed–Muller `(3, 1 / 8)`-LCC `affineRM3Code` satisfies all
hypotheses of the dual covering-radius upper bound. -/
theorem exists_affineRM3Code_coveringRadius_dual_le :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      (coveringRadius (affineRM3Code.euclideanDual : Set ((Fin 3 → ZMod 2) → ZMod 2)) : ℝ) ≤
        C₀ * (8 : ℝ) ^ 2 * Real.log (8 : ℝ) * Real.log (Real.log (8 : ℝ)) := by
  obtain ⟨C₀, hC₀, hcov⟩ := exists_three_lcc_coveringRadius_dual_le
  refine ⟨C₀, hC₀, ?_⟩
  have hinst := hcov (by norm_num : (0 : ℝ) < 1 / 8) isLocallyCorrectable_affineRM3Code
  have hcard : (Fintype.card (Fin 3 → ZMod 2) : ℝ) = 8 := by
    simp [Fintype.card_pi, ZMod.card]
  rw [hcard] at hinst
  refine hinst.trans_eq ?_
  norm_num

/-- **Joint-hypothesis non-vacuity witness for `exists_three_lcc_finrank_le`**: the nontrivial
`[8, 4]` binary first-order Reed–Muller `(3, 1 / 8)`-LCC `affineRM3Code` (of dimension `4`)
satisfies all hypotheses of the `3`-LCC dimension upper bound. -/
theorem exists_affineRM3Code_finrank_le :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      (Module.finrank (ZMod 2) affineRM3Code : ℝ) ≤
        C₀ * (8 : ℝ) ^ 2 * (Real.log (8 : ℝ)) ^ 2 * Real.log (Real.log (8 : ℝ)) := by
  obtain ⟨C₀, hC₀, hdim⟩ := exists_three_lcc_finrank_le
  refine ⟨C₀, hC₀, ?_⟩
  have hinst := hdim (by norm_num : (0 : ℝ) < 1 / 8) isLocallyCorrectable_affineRM3Code
  have hcard : (Fintype.card (Fin 3 → ZMod 2) : ℝ) = 8 := by
    simp [Fintype.card_pi, ZMod.card]
  rw [hcard] at hinst
  refine hinst.trans_eq ?_
  norm_num

end LinearCode
end TauCeti
