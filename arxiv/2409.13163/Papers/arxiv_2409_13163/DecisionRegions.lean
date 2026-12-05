module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Leblanc, Aiky Rasolomanana, Marco
   Armenta, "Hidden Activations Are Not Enough: A General Approach to Neural Network
   Predictions", arXiv:2409.13163 (v1), https://arxiv.org/abs/2409.13163v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_13163.Defs
public import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Classification Decision Regions, Measure Zero of Ties, and Convexity

This module formalizes the matrix-space classification geometry of Leblanc, Rasolomanana, and
Armenta (`arXiv:2409.13163v1`, Section 4 and Appendix B) under standard Lean axioms:

- `ℝ`-linearity of the matrix row-sum evaluation map `evalMatOnes` ($\mathrm{ev}_1(M) = M 1_d$),
  bundled as `evalMatOnesLinear`;
- pairwise disjointness of the class decision regions `decisionRegion k d j` ($\mathcal{M}_j$),
  disjointness from the undecided tie locus `undecidedRegion k d` ($\mathcal{M}_0$), and the
  matrix-space partition $\mathrm{Mat}_{\mathbb{R}}(k, d) = \mathcal{M}_0 \cup
  \bigcup_{j=1}^k \mathcal{M}_j$;
- Theorem 4.3 (`thm_M_0Measure`): for `0 < k` and `0 < d`, `undecidedRegion k d` has Lebesgue
  measure zero via the finite union of row-sum tie hyperplanes `rowSumTieSet k d i₁ i₂`,
  together with the `k = 1` empty special case `undecidedRegion_one_eq_empty` and sharpness
  counterexamples for `k = 0` and `d = 0`;
- Theorem 4.4 (`thm_convex`): convexity of each `decisionRegion k d j` in
  `Matrix (Fin k) (Fin d) ℝ`, plus the closed-interval convex-combination corollary
  `mem_decisionRegion_combo`.

## Main declarations

- `Papers.arxiv_2409_13163.evalMatOnesLinear`
- `Papers.arxiv_2409_13163.pairwiseDisjoint_decisionRegion`
- `Papers.arxiv_2409_13163.disjoint_decisionRegion_undecidedRegion`
- `Papers.arxiv_2409_13163.undecidedRegion_union_iUnion_decisionRegion`
- `Papers.arxiv_2409_13163.rowSumTieSet`
- `Papers.arxiv_2409_13163.undecidedRegion_subset_iUnion_rowSumTieSet`
- `Papers.arxiv_2409_13163.volume_rowSumTieSet_eq_zero`
- `Papers.arxiv_2409_13163.thm_M_0Measure`
- `Papers.arxiv_2409_13163.undecidedRegion_one_eq_empty`
- `Papers.arxiv_2409_13163.volume_undecidedRegion_zero_left_ne_zero`
- `Papers.arxiv_2409_13163.volume_undecidedRegion_zero_right_ne_zero`
- `Papers.arxiv_2409_13163.thm_convex`
- `Papers.arxiv_2409_13163.mem_decisionRegion_combo`

## Source correspondence

- `main.tex` (`arXiv:2409.13163v1`), Section 4 (lines 235--270)
  and Appendix B (lines 1261--1315).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_13163

open MeasureTheory
open scoped BigOperators

/-! ### Linearity of `evalMatOnes` -/

section EvalMatOnesLinear

/-- Evaluating `evalMatOnes` on the zero matrix yields `0`. -/
@[simp]
theorem evalMatOnes_zero {k d : ℕ} : evalMatOnes (0 : Matrix (Fin k) (Fin d) ℝ) = 0 := by
  ext j
  simp

/-- `evalMatOnes` is additive. -/
@[simp]
theorem evalMatOnes_add {k d : ℕ} (A B : Matrix (Fin k) (Fin d) ℝ) :
    evalMatOnes (A + B) = evalMatOnes A + evalMatOnes B := by
  ext j
  simp [Finset.sum_add_distrib]

/-- `evalMatOnes` respects negation. -/
@[simp]
theorem evalMatOnes_neg {k d : ℕ} (A : Matrix (Fin k) (Fin d) ℝ) :
    evalMatOnes (-A) = -evalMatOnes A := by
  ext j
  simp

/-- `evalMatOnes` respects subtraction. -/
@[simp]
theorem evalMatOnes_sub {k d : ℕ} (A B : Matrix (Fin k) (Fin d) ℝ) :
    evalMatOnes (A - B) = evalMatOnes A - evalMatOnes B := by
  ext j
  simp [Finset.sum_sub_distrib]

/-- `evalMatOnes` is homogeneous under real scalar multiplication. -/
@[simp]
theorem evalMatOnes_smul {k d : ℕ} (c : ℝ) (A : Matrix (Fin k) (Fin d) ℝ) :
    evalMatOnes (c • A) = c • evalMatOnes A := by
  ext j
  simp [← Finset.mul_sum]

/-- The row-sum evaluation map $\mathrm{ev}_1(M) = M 1_d$ as an `ℝ`-linear map. -/
def evalMatOnesLinear (k d : ℕ) : Matrix (Fin k) (Fin d) ℝ →ₗ[ℝ] (Fin k → ℝ) where
  toFun := evalMatOnes
  map_add' := evalMatOnes_add
  map_smul' := evalMatOnes_smul

/-- Coordinate-level application of `evalMatOnesLinear` agrees with `evalMatOnes`. -/
@[simp]
theorem evalMatOnesLinear_apply (k d : ℕ) (M : Matrix (Fin k) (Fin d) ℝ) :
    evalMatOnesLinear k d M = evalMatOnes M := by
  rfl

end EvalMatOnesLinear

/-! ### Partition of matrix space into decision regions and tie locus -/

section Partition

/-- Distinct class decision regions `decisionRegion k d j₁` and `decisionRegion k d j₂` are
pairwise disjoint. -/
theorem pairwiseDisjoint_decisionRegion (k d : ℕ) :
    Pairwise fun j₁ j₂ : Fin k ↦ Disjoint (decisionRegion k d j₁) (decisionRegion k d j₂) := by
  intro j₁ j₂ hne
  rw [Set.disjoint_left]
  intro M h₁ h₂
  rw [mem_decisionRegion_iff] at h₁ h₂
  exact lt_asymm (h₁ j₂ hne) (h₂ j₁ hne.symm)

/-- Each class decision region `decisionRegion k d j` is disjoint from `undecidedRegion k d`. -/
theorem disjoint_decisionRegion_undecidedRegion (k d : ℕ) (j : Fin k) :
    Disjoint (decisionRegion k d j) (undecidedRegion k d) := by
  rw [Set.disjoint_left]
  intro M hj h0
  rw [mem_undecidedRegion_iff] at h0
  exact h0 j hj

/-- Partition of $\mathrm{Mat}_{\mathbb{R}}(k, d)$ into the undecided tie set $\mathcal{M}_0$ and
the union of all class decision regions $\bigcup_{j} \mathcal{M}_j$. -/
theorem undecidedRegion_union_iUnion_decisionRegion (k d : ℕ) :
    undecidedRegion k d ∪ ⋃ j : Fin k, decisionRegion k d j = Set.univ := by
  ext M
  simp only [Set.mem_union, Set.mem_iUnion, mem_undecidedRegion_iff, Set.mem_univ, iff_true]
  by_cases h : ∃ j : Fin k, M ∈ decisionRegion k d j
  · exact Or.inr h
  · push Not at h
    exact Or.inl h

end Partition

/-! ### Measure zero of `undecidedRegion` (Theorem 4.3) -/

section MeasureZero

/-- The hyperplane of matrices whose `i₁`-th and `i₂`-th row sums coincide. -/
def rowSumTieSet (k d : ℕ) (i₁ i₂ : Fin k) : Set (Matrix (Fin k) (Fin d) ℝ) :=
  {M | evalMatOnes M i₁ = evalMatOnes M i₂}

/-- Membership characterization for `rowSumTieSet`. -/
@[simp]
theorem mem_rowSumTieSet_iff {k d : ℕ} {i₁ i₂ : Fin k} {M : Matrix (Fin k) (Fin d) ℝ} :
    M ∈ rowSumTieSet k d i₁ i₂ ↔ evalMatOnes M i₁ = evalMatOnes M i₂ := by
  rfl

/-- For `0 < k`, every matrix in `undecidedRegion k d` belongs to some tie hyperplane
`rowSumTieSet k d i₁ i₂` with `i₁ ≠ i₂`. -/
theorem undecidedRegion_subset_iUnion_rowSumTieSet {k d : ℕ} (hk : 0 < k) :
    undecidedRegion k d ⊆
      ⋃ p : {p : Fin k × Fin k // p.1 ≠ p.2}, rowSumTieSet k d p.1.1 p.1.2 := by
  intro M hM
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (evalMatOnes M) hne
  have hnot : M ∉ decisionRegion k d j := (mem_undecidedRegion_iff.mp hM) j
  rw [mem_decisionRegion_iff] at hnot
  push Not at hnot
  obtain ⟨i, hji, hle⟩ := hnot
  refine Set.mem_iUnion.mpr ⟨⟨(j, i), hji⟩, ?_⟩
  rw [mem_rowSumTieSet_iff]
  exact le_antisymm hle (hj i (Finset.mem_univ i))

private lemma evalMatOnes_eq_sum_vec {k d : ℕ} (M : Matrix (Fin k) (Fin d) ℝ) (i : Fin k) :
    evalMatOnes M i =
      ∑ p : Fin d, (TauCeti.matrixVecMeasurableEquiv (m := Fin k) (n := Fin d) (α := ℝ) 2 M)
        (p, i) := by
  let e := TauCeti.matrixVecMeasurableEquiv (m := Fin k) (n := Fin d) (α := ℝ) 2
  have hM : M = e.symm (e M) := (e.symm_apply_apply M).symm
  rw [evalMatOnes_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  conv_lhs => rw [hM, TauCeti.matrixVecMeasurableEquiv_symm_apply]
  rfl

/-- For `0 < d` and distinct rows `i₁ ≠ i₂`, the tie hyperplane `rowSumTieSet k d i₁ i₂` has
Lebesgue measure zero. -/
theorem volume_rowSumTieSet_eq_zero {k d : ℕ} (hd : 0 < d) {i₁ i₂ : Fin k} (hne : i₁ ≠ i₂) :
    volume (rowSumTieSet k d i₁ i₂) = 0 := by
  let E := EuclideanSpace ℝ (Fin d × Fin k)
  let e := TauCeti.matrixVecMeasurableEquiv (m := Fin k) (n := Fin d) (α := ℝ) 2
  let L : E →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ (∑ p : Fin d, v (p, i₁)) - (∑ p : Fin d, v (p, i₂))
      map_add' := fun u v ↦ by
        simp only [E, PiLp.add_apply, Finset.sum_add_distrib]
        ring
      map_smul' := fun c v ↦ by
        simp only [E, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]
        ring }
  have hpre : rowSumTieSet k d i₁ i₂ = e ⁻¹' (LinearMap.ker L : Set E) := by
    ext M
    simp only [mem_rowSumTieSet_iff, Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker,
      LinearMap.coe_mk, AddHom.coe_mk, L]
    rw [evalMatOnes_eq_sum_vec M i₁, evalMatOnes_eq_sum_vec M i₂, sub_eq_zero]
  have hker_ne_top : LinearMap.ker L ≠ ⊤ := by
    let p₀ : Fin d := ⟨0, hd⟩
    let v₀ : E := PiLp.single 2 (p₀, i₁) (1 : ℝ)
    intro htop
    have hv₀ : v₀ ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
    have hLv₀ : L v₀ = 1 := by
      have h1 : ∀ p : Fin d, v₀ (p, i₁) = if p = p₀ then (1 : ℝ) else 0 := by
        intro p
        simp only [v₀, PiLp.single_apply, Prod.mk.injEq, and_true]
      have h2 : ∀ p : Fin d, v₀ (p, i₂) = 0 := by
        intro p
        simp only [v₀, PiLp.single_apply, Prod.mk.injEq, hne.symm, and_false, ↓reduceIte]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, L, h1, h2, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, sub_zero]
    rw [LinearMap.mem_ker, hLv₀] at hv₀
    exact one_ne_zero hv₀
  have hnull : volume (LinearMap.ker L : Set E) = 0 :=
    Measure.addHaar_submodule (volume : Measure E) (LinearMap.ker L) hker_ne_top
  have hmp : MeasurePreserving e volume volume :=
    TauCeti.volume_preserving_matrixVecMeasurableEquiv (m := Fin k) (n := Fin d)
  rw [hpre, hmp.measure_preimage_equiv (LinearMap.ker L : Set E), hnull]

/-- For `0 < k` and `0 < d`, the undecided tie set `undecidedRegion k d` ($\mathcal{M}_0$)
has Lebesgue measure zero. -/
theorem thm_M_0Measure {k d : ℕ} (hk : 0 < k) (hd : 0 < d) :
    volume (undecidedRegion k d) = 0 := by
  have hnull :
      volume (⋃ p : {p : Fin k × Fin k // p.1 ≠ p.2}, rowSumTieSet k d p.1.1 p.1.2) = 0 :=
    measure_iUnion_null fun p ↦ volume_rowSumTieSet_eq_zero hd p.2
  exact measure_mono_null (undecidedRegion_subset_iUnion_rowSumTieSet hk) hnull

/-- When `k = 1`, there is only one output class and `undecidedRegion 1 d` is empty for every
`d : ℕ`. -/
theorem undecidedRegion_one_eq_empty (d : ℕ) : undecidedRegion 1 d = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro M hM
  have h0 : M ∈ decisionRegion 1 d 0 := by
    rw [mem_decisionRegion_iff]
    intro i hi
    exact False.elim (hi (Fin.eq_zero i).symm)
  exact (mem_undecidedRegion_iff.mp hM) 0 h0

private lemma volume_matrix_univ_eq_one_of_isEmpty (k d : ℕ) [IsEmpty (Fin d × Fin k)] :
    volume (Set.univ : Set (Matrix (Fin k) (Fin d) ℝ)) = 1 := by
  let e := TauCeti.matrixVecMeasurableEquiv (m := Fin k) (n := Fin d) (α := ℝ) 2
  have hmp : MeasurePreserving e volume volume :=
    TauCeti.volume_preserving_matrixVecMeasurableEquiv (m := Fin k) (n := Fin d)
  have hpre : (Set.univ : Set (Matrix (Fin k) (Fin d) ℝ)) =
      e ⁻¹' (Set.univ : Set (EuclideanSpace ℝ (Fin d × Fin k))) := by
    simp
  rw [hpre, hmp.measure_preimage_equiv, volume_euclideanSpace_eq_dirac]
  simp

/-- Sharpness of `0 < k` in `thm_M_0Measure`: for `k = 0`, `undecidedRegion 0 1` is the full
zero-dimensional matrix space and has volume `1 ≠ 0`. -/
theorem volume_undecidedRegion_zero_left_ne_zero :
    volume (undecidedRegion 0 1) ≠ 0 := by
  have huniv : undecidedRegion 0 1 = Set.univ := by
    ext M
    simp
  rw [huniv, volume_matrix_univ_eq_one_of_isEmpty 0 1]
  exact one_ne_zero

/-- Sharpness of `0 < d` in `thm_M_0Measure`: for `d = 0` and `k = 2`, both row sums vanish for
every matrix, so `undecidedRegion 2 0 = Set.univ` has volume `1 ≠ 0`. -/
theorem volume_undecidedRegion_zero_right_ne_zero :
    volume (undecidedRegion 2 0) ≠ 0 := by
  have huniv : undecidedRegion 2 0 = Set.univ := by
    ext M
    simp only [mem_undecidedRegion_iff, Set.mem_univ, iff_true, mem_decisionRegion_iff]
    intro j hj
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    fin_cases j
    · exact absurd (hj 1 h01) (by simp)
    · exact absurd (hj 0 h01.symm) (by simp)
  rw [huniv, volume_matrix_univ_eq_one_of_isEmpty 2 0]
  exact one_ne_zero

end MeasureZero

/-! ### Convexity of `decisionRegion` (Theorem 4.4) -/

section Convexity

/-- For each class `j : Fin k`, `decisionRegion k d j` ($\mathcal{M}_j$) is a convex subset of
`Matrix (Fin k) (Fin d) ℝ`. -/
theorem thm_convex (k d : ℕ) (j : Fin k) : Convex ℝ (decisionRegion k d j) := by
  rw [convex_iff_forall_pos]
  intro A hA B hB a b ha hb _
  rw [mem_decisionRegion_iff] at hA hB ⊢
  intro i hji
  simp only [evalMatOnes_add, evalMatOnes_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_lt_add (mul_lt_mul_of_pos_left (hA i hji) ha) (mul_lt_mul_of_pos_left (hB i hji) hb)

/-- Segment-combination characterization of convexity: for `A, B ∈ decisionRegion k d j` and
`t ∈ Set.Icc (0 : ℝ) 1`, `t • A + (1 - t) • B ∈ decisionRegion k d j`. -/
theorem mem_decisionRegion_combo {k d : ℕ} {j : Fin k} {A B : Matrix (Fin k) (Fin d) ℝ}
    (hA : A ∈ decisionRegion k d j) (hB : B ∈ decisionRegion k d j)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t • A + (1 - t) • B ∈ decisionRegion k d j := by
  have hmem := (thm_convex k d j).add_smul_sub_mem hB hA ht
  have heq : B + t • (A - B) = t • A + (1 - t) • B := by
    rw [smul_sub, sub_smul, one_smul]
    abel
  rwa [heq] at hmem

end Convexity

end Papers.arxiv_2409_13163
