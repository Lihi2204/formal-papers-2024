module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Langrenez, Stephan De Bièvre,
   David R. M. Arvidsson-Shukur, "Convex roofs witnessing Kirkwood-Dirac nonpositivity",
   arXiv:2407.04558 (v1), https://arxiv.org/abs/2407.04558v1, DOI:
   https://doi.org/10.1088/1751-8121/add58f. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.ConvexRoof
public import PaperLib.Analysis.InnerProductSpace.BasisCoherence
public import PaperLib.Analysis.Matrix.DensityMatrixExtreme
public import PaperLib.LinearAlgebra.QuantumInformation.Lindblad

import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Core Definitions, KD-Positivity Sets, and Convex Roof Representations

Foundational definitions and identities from `Convex_Roof_arXiv.tex` (`arXiv:2407.04558v1`):
Kirkwood–Dirac distribution, marginals, informational completeness, KD-positivity sets on
`H →ₗ[ℂ] H` and `Matrix.HermFrobenius ι`, total KD nonpositivity, support uncertainties, and
convex roofs.

## Main declarations

- `kdDist`, `sum_kdDist_right`, `sum_kdDist_left`, `sum_sum_kdDist_eq_trace`, `minOverlap`,
  `kdDist_injective_of_minOverlap_pos`, `IsKDPositive`, `kdPositiveSet`, `pureKDPositiveSet`,
  `basisProjSetA`, `basisProjSetB`, `kdPositiveHermSet`, `pureKDPositiveHermSet`,
  `basisProjHermSetA`, `basisProjHermSetB`.
- `totalKDNonpositivity`, `one_le_totalKDNonpositivity`, `totalKDNonpositivity_eq_one_iff`,
  `convexOn_totalKDNonpositivity`, `continuous_totalKDNonpositivityHerm`, `supportCardA`,
  `supportCardB`, `supportUncertaintyOp`, `supportUncertaintyVec`, `supportUncertaintyOp_rankOne`,
  `supportUncertaintyRoof`, `totalKDNonpositivityRoof`, `supportUncertaintyRoof_toLinearMap`,
  `totalKDNonpositivityRoof_toLinearMap`, `supportUncertaintyRoof_eq_sInf_pureComb`,
  `totalKDNonpositivityRoof_eq_sInf_pureComb`.

## Source correspondence

Corresponds to `Convex_Roof_arXiv.tex` (`arXiv:2407.04558v1`): `\label{eq:KDGV1}`, `\label{eq:Ncr}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_04558

open InnerProductSpace (rankOne rankOne_apply)
open Matrix (HermFrobenius)
open QuantumInformation (IsDensityOperator)
open scoped ComplexOrder InnerProductSpace Matrix

/-! ### 1. Kirkwood–Dirac Quasiprobability Distribution -/
section KDDistribution
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]

/-- The Kirkwood–Dirac quasiprobability distribution `⟪b j, a i⟫_ℂ * ⟪a i, ρ (b j)⟫_ℂ`. -/
def kdDist (a b : OrthonormalBasis ι ℂ H) (ρ : H →ₗ[ℂ] H) (i j : ι) : ℂ :=
  ⟪b j, a i⟫_ℂ * ⟪a i, ρ (b j)⟫_ℂ
lemma kdDist_def (a b : OrthonormalBasis ι ℂ H) (ρ : H →ₗ[ℂ] H) :
    kdDist a b ρ = fun i j ↦ ⟪b j, a i⟫_ℂ * ⟪a i, ρ (b j)⟫_ℂ := by rfl
@[simp] lemma kdDist_apply (a b : OrthonormalBasis ι ℂ H) (ρ : H →ₗ[ℂ] H) (i j : ι) :
    kdDist a b ρ i j = ⟪b j, a i⟫_ℂ * ⟪a i, ρ (b j)⟫_ℂ := by rfl

/-- Additivity of `kdDist` in the operator argument. -/
lemma kdDist_add (a b : OrthonormalBasis ι ℂ H) (ρ₁ ρ₂ : H →ₗ[ℂ] H) (i j : ι) :
    kdDist a b (ρ₁ + ρ₂) i j = kdDist a b ρ₁ i j + kdDist a b ρ₂ i j := by
  simp [kdDist_apply, inner_add_right, mul_add]
/-- Complex scalar homogeneity of `kdDist` in the operator argument. -/
lemma kdDist_smul (a b : OrthonormalBasis ι ℂ H) (c : ℂ) (ρ : H →ₗ[ℂ] H) (i j : ι) :
    kdDist a b (c • ρ) i j = c * kdDist a b ρ i j := by
  simp only [kdDist_apply, LinearMap.smul_apply, inner_smul_right]; ring
/-- Real scalar homogeneity of `kdDist` in the operator argument. -/
lemma kdDist_real_smul (a b : OrthonormalBasis ι ℂ H) (r : ℝ) (ρ : H →ₗ[ℂ] H) (i j : ι) :
    kdDist a b (r • ρ) i j = (r : ℂ) * kdDist a b ρ i j := by
  rw [← Complex.coe_smul]; exact kdDist_smul a b (r : ℂ) ρ i j

/-- KD distribution of a rank-one operator `|ψ⟩⟨ψ|`. -/
theorem kdDist_rankOne (a b : OrthonormalBasis ι ℂ H) (ψ : H) (i j : ι) :
    kdDist a b (rankOne ℂ ψ ψ : H →ₗ[ℂ] H) i j = ⟪b j, a i⟫_ℂ * ⟪a i, ψ⟫_ℂ * ⟪ψ, b j⟫_ℂ := by
  simp only [kdDist_apply, ContinuousLinearMap.coe_coe, rankOne_apply, inner_smul_right]; ring

private lemma inner_mul_inner_symm (u v : H) :
    ⟪v, u⟫_ℂ * ⟪u, v⟫_ℂ = ((‖⟪u, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  rw [← inner_conj_symm v u, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow]

/-- KD distribution of an `a`-basis rank-one projector `|a_k⟩⟨a_k|`. -/
theorem kdDist_basisA [DecidableEq ι] (a b : OrthonormalBasis ι ℂ H) (k i j : ι) :
    kdDist a b (rankOne ℂ (a k) (a k) : H →ₗ[ℂ] H) i j =
      if i = k then ((‖⟪a k, b j⟫_ℂ‖ ^ 2 : ℝ) : ℂ) else 0 := by
  rw [kdDist_rankOne, a.inner_eq_ite]; by_cases hik : i = k
  · subst hik; simp only [↓reduceIte, mul_one]; exact inner_mul_inner_symm (a i) (b j)
  · simp [hik]

/-- KD distribution of a `b`-basis rank-one projector `|b_k⟩⟨b_k|`. -/
theorem kdDist_basisB [DecidableEq ι] (a b : OrthonormalBasis ι ℂ H) (k i j : ι) :
    kdDist a b (rankOne ℂ (b k) (b k) : H →ₗ[ℂ] H) i j =
      if j = k then ((‖⟪a i, b k⟫_ℂ‖ ^ 2 : ℝ) : ℂ) else 0 := by
  rw [kdDist_rankOne, b.inner_eq_ite]; by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte, mul_one]; exact inner_mul_inner_symm (a i) (b j)
  · simp [hjk, Ne.symm hjk]
end KDDistribution

/-! ### 2. Born Marginals and Trace Identity -/
section Marginals
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]

/-- Right marginal: summing `kdDist a b ρ i j` over `j` yields `⟪a i, ρ (a i)⟫_ℂ`. -/
theorem sum_kdDist_right (a b : OrthonormalBasis ι ℂ H) (ρ : H →ₗ[ℂ] H) (i : ι) :
    ∑ j : ι, kdDist a b ρ i j = ⟪a i, ρ (a i)⟫_ℂ := by
  have h : ρ (a i) = ∑ j : ι, ⟪b j, a i⟫_ℂ • ρ (b j) := by
    conv_lhs => rw [← b.sum_repr' (a i), map_sum]
    simp_rw [map_smul]
  rw [h, inner_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [kdDist_apply, inner_smul_right]
/-- For positive `ρ`, the right marginal is nonnegative in `ComplexOrder`. -/
lemma sum_kdDist_right_nonneg_of_isPositive (a b : OrthonormalBasis ι ℂ H) {ρ : H →ₗ[ℂ] H}
    (hρ : ρ.IsPositive) (i : ι) : 0 ≤ ∑ j : ι, kdDist a b ρ i j := by
  rw [sum_kdDist_right]; exact hρ.inner_nonneg_right (a i)
/-- For positive `ρ`, the right marginal is real and nonnegative. -/
lemma sum_kdDist_right_real_nonneg_of_isPositive (a b : OrthonormalBasis ι ℂ H) {ρ : H →ₗ[ℂ] H}
    (hρ : ρ.IsPositive) (i : ι) :
    (∑ j : ι, kdDist a b ρ i j).im = 0 ∧ 0 ≤ (∑ j : ι, kdDist a b ρ i j).re := by
  have h := Complex.nonneg_iff.mp (sum_kdDist_right_nonneg_of_isPositive a b hρ i)
  exact ⟨h.2.symm, h.1⟩

/-- Left marginal: summing `kdDist a b ρ i j` over `i` yields `⟪b j, ρ (b j)⟫_ℂ`. -/
theorem sum_kdDist_left (a b : OrthonormalBasis ι ℂ H) (ρ : H →ₗ[ℂ] H) (j : ι) :
    ∑ i : ι, kdDist a b ρ i j = ⟪b j, ρ (b j)⟫_ℂ := by
  simp only [kdDist_apply]; exact a.sum_inner_mul_inner (b j) (ρ (b j))
/-- For positive `ρ`, the left marginal is nonnegative in `ComplexOrder`. -/
lemma sum_kdDist_left_nonneg_of_isPositive (a b : OrthonormalBasis ι ℂ H) {ρ : H →ₗ[ℂ] H}
    (hρ : ρ.IsPositive) (j : ι) : 0 ≤ ∑ i : ι, kdDist a b ρ i j := by
  rw [sum_kdDist_left]; exact hρ.inner_nonneg_right (b j)
/-- For positive `ρ`, the left marginal is real and nonnegative. -/
lemma sum_kdDist_left_real_nonneg_of_isPositive (a b : OrthonormalBasis ι ℂ H) {ρ : H →ₗ[ℂ] H}
    (hρ : ρ.IsPositive) (j : ι) :
    (∑ i : ι, kdDist a b ρ i j).im = 0 ∧ 0 ≤ (∑ i : ι, kdDist a b ρ i j).re := by
  have h := Complex.nonneg_iff.mp (sum_kdDist_left_nonneg_of_isPositive a b hρ j)
  exact ⟨h.2.symm, h.1⟩

/-- Total sum of the KD distribution of `ρ` equals `LinearMap.trace ℂ H ρ`. -/
theorem sum_sum_kdDist_eq_trace (a b : OrthonormalBasis ι ℂ H) (ρ : H →ₗ[ℂ] H) :
    ∑ i : ι, ∑ j : ι, kdDist a b ρ i j = LinearMap.trace ℂ H ρ := by
  simp_rw [sum_kdDist_right]; exact (LinearMap.trace_eq_sum_inner ρ a).symm
/-- Total sum of the KD distribution of any density operator `ρ` equals `1`. -/
theorem sum_sum_kdDist_eq_one_of_isDensityOperator (a b : OrthonormalBasis ι ℂ H)
    {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ) : ∑ i : ι, ∑ j : ι, kdDist a b ρ i j = 1 := by
  rw [sum_sum_kdDist_eq_trace, hρ.trace_eq_one]
end Marginals

/-! ### 3. Minimum Overlap and Informational Completeness -/
section MinOverlap
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι] [Nonempty ι]

/-- Minimum cross-basis overlap `m_{A,B} = min_{i, j} ‖⟪a i, b j⟫_ℂ‖`. -/
def minOverlap (a b : OrthonormalBasis ι ℂ H) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun p : ι × ι ↦ ‖⟪a p.1, b p.2⟫_ℂ‖
lemma minOverlap_def (a b : OrthonormalBasis ι ℂ H) : minOverlap a b =
    Finset.univ.inf' Finset.univ_nonempty fun p : ι × ι ↦ ‖⟪a p.1, b p.2⟫_ℂ‖ := by rfl
/-- Minimum cross-basis overlap is nonnegative. -/
lemma minOverlap_nonneg (a b : OrthonormalBasis ι ℂ H) : 0 ≤ minOverlap a b := by
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset (ι × ι)))
    Finset.univ_nonempty fun p : ι × ι ↦ ‖⟪a p.1, b p.2⟫_ℂ‖
  rw [minOverlap_def, hp]; exact norm_nonneg _
/-- Every cross-basis overlap modulus is bounded below by `minOverlap a b`. -/
lemma minOverlap_le_norm_inner (a b : OrthonormalBasis ι ℂ H) (i j : ι) :
    minOverlap a b ≤ ‖⟪a i, b j⟫_ℂ‖ := by
  rw [minOverlap_def]; exact Finset.inf'_le _ (Finset.mem_univ (i, j))
@[simp] lemma minOverlap_pos_iff (a b : OrthonormalBasis ι ℂ H) :
    0 < minOverlap a b ↔ ∀ i j, ⟪a i, b j⟫_ℂ ≠ 0 := by
  simp only [minOverlap_def, Finset.lt_inf'_iff, Finset.mem_univ, forall_true_left, Prod.forall,
    norm_pos_iff, ne_eq]

/-- Informational completeness: if `0 < minOverlap a b`, then `kdDist a b` is injective. -/
theorem kdDist_injective_of_minOverlap_pos {a b : OrthonormalBasis ι ℂ H}
    (hm : 0 < minOverlap a b) : Function.Injective (kdDist a b) := by
  intro ρ₁ ρ₂ hEq
  have hne : ∀ i j, ⟪b j, a i⟫_ℂ ≠ 0 := fun i j ↦ by
    rw [← inner_conj_symm, ← RCLike.star_def]
    exact star_ne_zero.mpr ((minOverlap_pos_iff a b).mp hm i j)
  apply b.toBasis.ext; intro j; apply a.repr.injective; ext i
  rw [a.repr_apply_apply, a.repr_apply_apply]
  have hcell := congrFun (congrFun hEq i) j; simp only [kdDist_apply] at hcell
  exact mul_left_cancel₀ (hne i j) hcell
end MinOverlap

/-! ### 4. KD-Positivity Sets, Basis Projectors, and Hermitian Frobenius Bridge -/
section KDPositiveSets
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]

/-- An operator `ρ : H →ₗ[ℂ] H` is KD-positive wrt `(a, b)` if every entry is real and `≥ 0`. -/
def IsKDPositive (a b : OrthonormalBasis ι ℂ H) (ρ : H →ₗ[ℂ] H) : Prop :=
  ∀ i j, (kdDist a b ρ i j).im = 0 ∧ 0 ≤ (kdDist a b ρ i j).re
@[simp] lemma isKDPositive_iff (a b : OrthonormalBasis ι ℂ H) (ρ : H →ₗ[ℂ] H) :
    IsKDPositive a b ρ ↔ ∀ i j, (kdDist a b ρ i j).im = 0 ∧ 0 ≤ (kdDist a b ρ i j).re := by rfl
/-- `IsKDPositive` is equivalent to entrywise nonnegativity in `ComplexOrder`. -/
lemma isKDPositive_iff_nonneg (a b : OrthonormalBasis ι ℂ H) (ρ : H →ₗ[ℂ] H) :
    IsKDPositive a b ρ ↔ ∀ i j, 0 ≤ kdDist a b ρ i j := by
  simp only [isKDPositive_iff, Complex.nonneg_iff]
  exact forall₂_congr fun _ _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1.symm⟩, fun ⟨h2, h1⟩ ↦ ⟨h1.symm, h2⟩⟩
/-- Sum of two KD-positive operators is KD-positive. -/
lemma isKDPositive_add {a b : OrthonormalBasis ι ℂ H} {ρ₁ ρ₂ : H →ₗ[ℂ] H}
    (h₁ : IsKDPositive a b ρ₁) (h₂ : IsKDPositive a b ρ₂) : IsKDPositive a b (ρ₁ + ρ₂) := by
  rw [isKDPositive_iff] at h₁ h₂ ⊢; intro i j; rw [kdDist_add, Complex.add_im, Complex.add_re]
  exact ⟨by rw [(h₁ i j).1, (h₂ i j).1, add_zero], add_nonneg (h₁ i j).2 (h₂ i j).2⟩
/-- Nonnegative real scalar multiple of a KD-positive operator is KD-positive. -/
lemma isKDPositive_smul {a b : OrthonormalBasis ι ℂ H} {r : ℝ} (hr : 0 ≤ r) {ρ : H →ₗ[ℂ] H}
    (hρ : IsKDPositive a b ρ) : IsKDPositive a b (r • ρ) := by
  rw [isKDPositive_iff] at hρ ⊢; intro i j
  rw [kdDist_real_smul, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨by simp only [(hρ i j).1, mul_zero, zero_mul, add_zero],
    by simpa using mul_nonneg hr (hρ i j).2⟩
/-- Every `a`-basis projector `|a_k⟩⟨a_k|` is KD-positive. -/
lemma isKDPositive_rankOne_self_a (a b : OrthonormalBasis ι ℂ H) (k : ι) :
    IsKDPositive a b (rankOne ℂ (a k) (a k) : H →ₗ[ℂ] H) := by
  classical rw [isKDPositive_iff]; intro i j; rw [kdDist_basisA]
  split_ifs <;> [exact ⟨Complex.ofReal_im _, Complex.ofReal_re _ ▸ sq_nonneg _⟩; simp]
/-- Every `b`-basis projector `|b_k⟩⟨b_k|` is KD-positive. -/
lemma isKDPositive_rankOne_self_b (a b : OrthonormalBasis ι ℂ H) (k : ι) :
    IsKDPositive a b (rankOne ℂ (b k) (b k) : H →ₗ[ℂ] H) := by
  classical rw [isKDPositive_iff]; intro i j; rw [kdDist_basisB]
  split_ifs <;> [exact ⟨Complex.ofReal_im _, Complex.ofReal_re _ ▸ sq_nonneg _⟩; simp]

/-- The convex set `\EcalKDC` of all KD-positive density operators on `H`. -/
def kdPositiveSet (a b : OrthonormalBasis ι ℂ H) : Set (H →ₗ[ℂ] H) :=
  {ρ | IsDensityOperator ρ ∧ IsKDPositive a b ρ}
lemma kdPositiveSet_def (a b : OrthonormalBasis ι ℂ H) :
    kdPositiveSet a b = {ρ | IsDensityOperator ρ ∧ IsKDPositive a b ρ} := by rfl
@[simp] lemma mem_kdPositiveSet_iff (a b : OrthonormalBasis ι ℂ H) (ρ : H →ₗ[ℂ] H) :
    ρ ∈ kdPositiveSet a b ↔ IsDensityOperator ρ ∧ IsKDPositive a b ρ := by rfl
/-- Every state in `kdPositiveSet a b` is a density operator. -/
lemma kdPositiveSet_subset_densityOperator (a b : OrthonormalBasis ι ℂ H) :
    kdPositiveSet a b ⊆ {ρ | IsDensityOperator ρ} := fun _ hρ ↦
  ((mem_kdPositiveSet_iff a b _).mp hρ).1
/-- `kdPositiveSet a b` is convex over `ℝ`. -/
theorem convex_kdPositiveSet (a b : OrthonormalBasis ι ℂ H) : Convex ℝ (kdPositiveSet a b) := by
  intro ρ₁ h₁ ρ₂ h₂ u v hu hv huv; rw [mem_kdPositiveSet_iff] at h₁ h₂ ⊢
  exact ⟨HermFrobenius.convex_setOf_isDensityOperator h₁.1 h₂.1 hu hv huv,
    isKDPositive_add (isKDPositive_smul hu h₁.2) (isKDPositive_smul hv h₂.2)⟩

/-- The set `\EcalKDCpu` of pure KD-positive states `|ψ⟩⟨ψ|` (`‖ψ‖ = 1`). -/
def pureKDPositiveSet (a b : OrthonormalBasis ι ℂ H) : Set (H →ₗ[ℂ] H) :=
  {ρ | ∃ ψ : H, ‖ψ‖ = 1 ∧ ρ = (rankOne ℂ ψ ψ : H →ₗ[ℂ] H) ∧ IsKDPositive a b ρ}
lemma pureKDPositiveSet_def (a b : OrthonormalBasis ι ℂ H) : pureKDPositiveSet a b =
    {ρ | ∃ ψ : H, ‖ψ‖ = 1 ∧ ρ = (rankOne ℂ ψ ψ : H →ₗ[ℂ] H) ∧ IsKDPositive a b ρ} := by rfl
@[simp] lemma mem_pureKDPositiveSet_iff (a b : OrthonormalBasis ι ℂ H) (ρ : H →ₗ[ℂ] H) :
    ρ ∈ pureKDPositiveSet a b ↔
      ∃ ψ : H, ‖ψ‖ = 1 ∧ ρ = (rankOne ℂ ψ ψ : H →ₗ[ℂ] H) ∧ IsKDPositive a b ρ := by rfl

/-- The set `\Acal` of `a`-basis rank-one projectors `{|a_i⟩⟨a_i|}`. -/
def basisProjSetA (a : OrthonormalBasis ι ℂ H) : Set (H →ₗ[ℂ] H) :=
  {ρ | ∃ i : ι, ρ = (rankOne ℂ (a i) (a i) : H →ₗ[ℂ] H)}
lemma basisProjSetA_def (a : OrthonormalBasis ι ℂ H) :
    basisProjSetA a = {ρ | ∃ i : ι, ρ = (rankOne ℂ (a i) (a i) : H →ₗ[ℂ] H)} := by rfl
@[simp] lemma mem_basisProjSetA_iff (a : OrthonormalBasis ι ℂ H) (ρ : H →ₗ[ℂ] H) :
    ρ ∈ basisProjSetA a ↔ ∃ i : ι, ρ = (rankOne ℂ (a i) (a i) : H →ₗ[ℂ] H) := by rfl
/-- The set `\Bcal` of `b`-basis rank-one projectors `{|b_j⟩⟨b_j|}`. -/
def basisProjSetB (b : OrthonormalBasis ι ℂ H) : Set (H →ₗ[ℂ] H) :=
  {ρ | ∃ j : ι, ρ = (rankOne ℂ (b j) (b j) : H →ₗ[ℂ] H)}
lemma basisProjSetB_def (b : OrthonormalBasis ι ℂ H) :
    basisProjSetB b = {ρ | ∃ j : ι, ρ = (rankOne ℂ (b j) (b j) : H →ₗ[ℂ] H)} := by rfl
@[simp] lemma mem_basisProjSetB_iff (b : OrthonormalBasis ι ℂ H) (ρ : H →ₗ[ℂ] H) :
    ρ ∈ basisProjSetB b ↔ ∃ j : ι, ρ = (rankOne ℂ (b j) (b j) : H →ₗ[ℂ] H) := by rfl

/-- Every basis projector in `basisProjSetA a ∪ basisProjSetB b` lies in `pureKDPositiveSet`. -/
theorem basisProj_union_subset_pureKDPositiveSet (a b : OrthonormalBasis ι ℂ H) :
    basisProjSetA a ∪ basisProjSetB b ⊆ pureKDPositiveSet a b := by
  rintro ρ (⟨i, rfl⟩ | ⟨j, rfl⟩)
  · exact ⟨a i, a.norm_eq_one i, rfl, isKDPositive_rankOne_self_a a b i⟩
  · exact ⟨b j, b.norm_eq_one j, rfl, isKDPositive_rankOne_self_b a b j⟩

section FiniteDimSets
variable [FiniteDimensional ℂ H]

/-- Every pure KD-positive state belongs to `kdPositiveSet a b`. -/
lemma pureKDPositiveSet_subset_kdPositiveSet (a b : OrthonormalBasis ι ℂ H) :
    pureKDPositiveSet a b ⊆ kdPositiveSet a b := by
  intro ρ hρ; obtain ⟨ψ, hψ, rfl, hkd⟩ := (mem_pureKDPositiveSet_iff a b ρ).mp hρ
  exact (mem_kdPositiveSet_iff a b _).mpr ⟨QuantumInformation.isDensityOperator_rankOne hψ, hkd⟩

/-- Every pure KD-positive state is an extreme point of `kdPositiveSet a b`. -/
theorem pureKDPositiveSet_subset_extremePoints_kdPositiveSet (a b : OrthonormalBasis ι ℂ H) :
    pureKDPositiveSet a b ⊆ (kdPositiveSet a b).extremePoints ℝ := by
  intro ρ hρ; have hmem := pureKDPositiveSet_subset_kdPositiveSet a b hρ
  obtain ⟨ψ, hψ, rfl, -⟩ := (mem_pureKDPositiveSet_iff a b ρ).mp hρ
  have hext : (rankOne ℂ ψ ψ : H →ₗ[ℂ] H) ∈
      ({σ : H →ₗ[ℂ] H | IsDensityOperator σ}).extremePoints ℝ := by
    rw [HermFrobenius.extremePoints_setOf_isDensityOperator H]
    exact ⟨ψ, by simpa [Metric.mem_sphere, dist_zero_right] using hψ, rfl⟩
  exact inter_extremePoints_subset_extremePoints_of_subset
    (kdPositiveSet_subset_densityOperator a b) ⟨hmem, hext⟩

/-- Fundamental convex inclusions `conv(A ∪ B) ⊆ conv(\EcalKDCpu) ⊆ \EcalKDC`. -/
theorem convexHull_basisProj_subset_convexHull_pureKDPositiveSet_subset_kdPositiveSet
    (a b : OrthonormalBasis ι ℂ H) :
    convexHull ℝ (basisProjSetA a ∪ basisProjSetB b) ⊆ convexHull ℝ (pureKDPositiveSet a b) ∧
      convexHull ℝ (pureKDPositiveSet a b) ⊆ kdPositiveSet a b :=
  ⟨convexHull_mono (basisProj_union_subset_pureKDPositiveSet a b),
    convexHull_min (pureKDPositiveSet_subset_kdPositiveSet a b) (convex_kdPositiveSet a b)⟩
end FiniteDimSets

section HermFrobeniusSets
open Matrix.HermFrobenius (densityStateSet outerSelf toLinearMap toLinearMap_injective
  toLinearMap_outerSelf_repr)

private def kdDistHermLinear (a b : OrthonormalBasis ι ℂ H) (i j : ι) :
    HermFrobenius ι →ₗ[ℝ] ℂ where
  toFun X := kdDist a b (toLinearMap a X) i j
  map_add' X Y := by rw [map_add, kdDist_add]
  map_smul' r X := by rw [map_smul, kdDist_real_smul, RingHom.id_apply, Complex.real_smul]

private lemma isClosed_isKDPositive_toLinearMap (a b : OrthonormalBasis ι ℂ H) :
    IsClosed {X : HermFrobenius ι | IsKDPositive a b (toLinearMap a X)} := by
  rw [show {X : HermFrobenius ι | IsKDPositive a b (toLinearMap a X)} = ⋂ i : ι, ⋂ j : ι,
      ((fun X ↦ (kdDistHermLinear a b i j X).im) ⁻¹' {0} ∩
        (fun X ↦ (kdDistHermLinear a b i j X).re) ⁻¹' Set.Ici 0) by ext X; simp [kdDistHermLinear]]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_
  have hc := (kdDistHermLinear a b i j).continuous_of_finiteDimensional
  exact (isClosed_singleton.preimage (Complex.continuous_im.comp hc)).inter
    (isClosed_Ici.preimage (Complex.continuous_re.comp hc))

private lemma image_toLinearMap_eq_of_iff (a : OrthonormalBasis ι ℂ H)
    {S : Set (HermFrobenius ι)} {T : Set (H →ₗ[ℂ] H)}
    (h1 : ∀ X, toLinearMap a X ∈ T ↔ X ∈ S) (h2 : ∀ ρ ∈ T, ∃ X, toLinearMap a X = ρ) :
    toLinearMap a '' S = T := by
  ext ρ; refine ⟨fun ⟨X, hX, hEq⟩ ↦ hEq ▸ (h1 X).mpr hX, fun hρ ↦ ?_⟩
  obtain ⟨X, hEq⟩ := h2 ρ hρ; exact ⟨X, (h1 X).mp (hEq.symm ▸ hρ), hEq⟩

private lemma toLinearMap_mem_rankOne_set_iff (a : OrthonormalBasis ι ℂ H) (f : ι → H)
    (X : HermFrobenius ι) : (∃ k, toLinearMap a X = (rankOne ℂ (f k) (f k) : H →ₗ[ℂ] H)) ↔
      ∃ k, X = outerSelf (a.repr (f k)) :=
  ⟨fun ⟨k, h⟩ ↦ ⟨k, toLinearMap_injective a (h.trans (toLinearMap_outerSelf_repr a (f k)).symm)⟩,
   fun ⟨k, h⟩ ↦ ⟨k, h ▸ toLinearMap_outerSelf_repr a (f k)⟩⟩

/-- Hermitian Frobenius counterpart of `kdPositiveSet a b` under `toLinearMap a`. -/
def kdPositiveHermSet (a b : OrthonormalBasis ι ℂ H) : Set (HermFrobenius ι) :=
  {X | X ∈ densityStateSet ι ∧ IsKDPositive a b (toLinearMap a X)}
lemma kdPositiveHermSet_def (a b : OrthonormalBasis ι ℂ H) : kdPositiveHermSet a b =
    {X | X ∈ densityStateSet ι ∧ IsKDPositive a b (toLinearMap a X)} := by rfl
@[simp] lemma mem_kdPositiveHermSet_iff (a b : OrthonormalBasis ι ℂ H) (X : HermFrobenius ι) :
    X ∈ kdPositiveHermSet a b ↔
      X ∈ densityStateSet ι ∧ IsKDPositive a b (toLinearMap a X) := by rfl
/-- `Matrix.HermFrobenius.toLinearMap a X ∈ kdPositiveSet a b` iff `X ∈ kdPositiveHermSet a b`. -/
theorem toLinearMap_mem_kdPositiveSet_iff (a b : OrthonormalBasis ι ℂ H) (X : HermFrobenius ι) :
    toLinearMap a X ∈ kdPositiveSet a b ↔ X ∈ kdPositiveHermSet a b := by
  simp only [mem_kdPositiveSet_iff, mem_kdPositiveHermSet_iff,
    HermFrobenius.isDensityOperator_toLinearMap_iff]
/-- Image of `kdPositiveHermSet a b` under `toLinearMap a` equals `kdPositiveSet a b`. -/
theorem image_toLinearMap_kdPositiveHermSet (a b : OrthonormalBasis ι ℂ H) :
    toLinearMap a '' kdPositiveHermSet a b = kdPositiveSet a b :=
  image_toLinearMap_eq_of_iff a (toLinearMap_mem_kdPositiveSet_iff a b) fun ρ hρ ↦ by
    obtain ⟨X, -, h⟩ := (HermFrobenius.isDensityOperator_iff_exists_mem_densityStateSet a ρ).mp hρ.1
    exact ⟨X, h⟩
/-- `kdPositiveHermSet a b` is convex over `ℝ`. -/
theorem convex_kdPositiveHermSet (a b : OrthonormalBasis ι ℂ H) :
    Convex ℝ (kdPositiveHermSet a b) := by
  intro X hX Y hY u v hu hv huv; rw [mem_kdPositiveHermSet_iff] at hX hY ⊢
  refine ⟨HermFrobenius.convex_densityStateSet ι hX.1 hY.1 hu hv huv, ?_⟩
  rw [map_add, map_smul, map_smul]
  exact isKDPositive_add (isKDPositive_smul hu hX.2) (isKDPositive_smul hv hY.2)
/-- `kdPositiveHermSet a b` is compact in `Matrix.HermFrobenius ι`. -/
theorem isCompact_kdPositiveHermSet (a b : OrthonormalBasis ι ℂ H) :
    IsCompact (kdPositiveHermSet a b) := by
  rw [show kdPositiveHermSet a b = densityStateSet ι ∩
      {X | IsKDPositive a b (toLinearMap a X)} by ext X; simp]
  exact (HermFrobenius.isCompact_densityStateSet ι).inter_right
    (isClosed_isKDPositive_toLinearMap a b)
/-- `kdPositiveHermSet a b` is closed in `Matrix.HermFrobenius ι`. -/
theorem isClosed_kdPositiveHermSet (a b : OrthonormalBasis ι ℂ H) :
    IsClosed (kdPositiveHermSet a b) := (isCompact_kdPositiveHermSet a b).isClosed

/-- Hermitian Frobenius counterpart of `pureKDPositiveSet a b` under `toLinearMap a`. -/
def pureKDPositiveHermSet (a b : OrthonormalBasis ι ℂ H) : Set (HermFrobenius ι) :=
  {X | ∃ ψ : H, ‖ψ‖ = 1 ∧ X = outerSelf (a.repr ψ) ∧ IsKDPositive a b (toLinearMap a X)}
lemma pureKDPositiveHermSet_def (a b : OrthonormalBasis ι ℂ H) : pureKDPositiveHermSet a b =
    {X | ∃ ψ : H, ‖ψ‖ = 1 ∧ X = outerSelf (a.repr ψ) ∧
      IsKDPositive a b (toLinearMap a X)} := by rfl
@[simp] lemma mem_pureKDPositiveHermSet_iff (a b : OrthonormalBasis ι ℂ H)
    (X : HermFrobenius ι) : X ∈ pureKDPositiveHermSet a b ↔
      ∃ ψ : H, ‖ψ‖ = 1 ∧ X = outerSelf (a.repr ψ) ∧ IsKDPositive a b (toLinearMap a X) := by rfl
/-- Transport of membership in `pureKDPositiveSet a b` along `toLinearMap a`. -/
theorem toLinearMap_mem_pureKDPositiveSet_iff (a b : OrthonormalBasis ι ℂ H)
    (X : HermFrobenius ι) :
    toLinearMap a X ∈ pureKDPositiveSet a b ↔ X ∈ pureKDPositiveHermSet a b := by
  rw [mem_pureKDPositiveSet_iff, mem_pureKDPositiveHermSet_iff]
  refine ⟨fun ⟨ψ, hψ, h, hkd⟩ ↦ ⟨ψ, hψ, toLinearMap_injective a
      (h.trans (toLinearMap_outerSelf_repr a ψ).symm), hkd⟩,
    fun ⟨ψ, hψ, h, hkd⟩ ↦ ⟨ψ, hψ, h ▸ toLinearMap_outerSelf_repr a ψ, hkd⟩⟩
/-- Image of `pureKDPositiveHermSet a b` under `toLinearMap a` equals `pureKDPositiveSet a b`. -/
theorem image_toLinearMap_pureKDPositiveHermSet (a b : OrthonormalBasis ι ℂ H) :
    toLinearMap a '' pureKDPositiveHermSet a b = pureKDPositiveSet a b :=
  image_toLinearMap_eq_of_iff a (toLinearMap_mem_pureKDPositiveSet_iff a b) fun ρ hρ ↦ by
    obtain ⟨ψ, -, rfl, -⟩ := (mem_pureKDPositiveSet_iff a b ρ).mp hρ
    exact ⟨outerSelf (a.repr ψ), toLinearMap_outerSelf_repr a ψ⟩

private lemma pureKDPositiveHermSet_eq_extremePoints_inter (a b : OrthonormalBasis ι ℂ H) :
    pureKDPositiveHermSet a b = (densityStateSet ι).extremePoints ℝ ∩
      {X | IsKDPositive a b (toLinearMap a X)} := by
  rw [HermFrobenius.extremePoints_densityStateSet]; ext X; rw [mem_pureKDPositiveHermSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨ψ, hψ, rfl, hkd⟩
    exact ⟨⟨a.repr ψ, by simpa [Metric.mem_sphere, dist_zero_right] using hψ, rfl⟩, hkd⟩
  · rintro ⟨⟨v, hv, rfl⟩, hkd⟩
    exact ⟨a.repr.symm v, by simpa [Metric.mem_sphere, dist_zero_right] using hv,
      by rw [a.repr.apply_symm_apply], hkd⟩
/-- `pureKDPositiveHermSet a b` is compact in `Matrix.HermFrobenius ι`. -/
theorem isCompact_pureKDPositiveHermSet (a b : OrthonormalBasis ι ℂ H) :
    IsCompact (pureKDPositiveHermSet a b) := by
  rw [pureKDPositiveHermSet_eq_extremePoints_inter]
  exact (HermFrobenius.isCompact_extremePoints_densityStateSet ι).inter_right
    (isClosed_isKDPositive_toLinearMap a b)
/-- `pureKDPositiveHermSet a b` is closed in `Matrix.HermFrobenius ι`. -/
theorem isClosed_pureKDPositiveHermSet (a b : OrthonormalBasis ι ℂ H) :
    IsClosed (pureKDPositiveHermSet a b) := (isCompact_pureKDPositiveHermSet a b).isClosed
/-- Every element of `pureKDPositiveHermSet a b` belongs to `kdPositiveHermSet a b`. -/
lemma pureKDPositiveHermSet_subset_kdPositiveHermSet (a b : OrthonormalBasis ι ℂ H) :
    pureKDPositiveHermSet a b ⊆ kdPositiveHermSet a b := by
  intro X hX; rw [pureKDPositiveHermSet_eq_extremePoints_inter] at hX
  exact (mem_kdPositiveHermSet_iff a b X).mpr ⟨extremePoints_subset hX.1, hX.2⟩
/-- Every element of `pureKDPositiveHermSet a b` is an extreme point of `kdPositiveHermSet a b`. -/
theorem pureKDPositiveHermSet_subset_extremePoints_kdPositiveHermSet
    (a b : OrthonormalBasis ι ℂ H) :
    pureKDPositiveHermSet a b ⊆ (kdPositiveHermSet a b).extremePoints ℝ := by
  intro X hX; have hmem := pureKDPositiveHermSet_subset_kdPositiveHermSet a b hX
  rw [pureKDPositiveHermSet_eq_extremePoints_inter] at hX
  exact inter_extremePoints_subset_extremePoints_of_subset
    (fun Y hY ↦ ((mem_kdPositiveHermSet_iff a b Y).mp hY).1) ⟨hmem, hX.1⟩

/-- Hermitian Frobenius counterpart of `basisProjSetA a` under `toLinearMap a`. -/
def basisProjHermSetA (a : OrthonormalBasis ι ℂ H) : Set (HermFrobenius ι) :=
  {X | ∃ i : ι, X = outerSelf (a.repr (a i))}
lemma basisProjHermSetA_def (a : OrthonormalBasis ι ℂ H) :
    basisProjHermSetA a = {X | ∃ i : ι, X = outerSelf (a.repr (a i))} := by rfl
@[simp] lemma mem_basisProjHermSetA_iff (a : OrthonormalBasis ι ℂ H) (X : HermFrobenius ι) :
    X ∈ basisProjHermSetA a ↔ ∃ i : ι, X = outerSelf (a.repr (a i)) := by rfl
/-- Hermitian Frobenius counterpart of `basisProjSetB b` under `toLinearMap a`. -/
def basisProjHermSetB (a b : OrthonormalBasis ι ℂ H) : Set (HermFrobenius ι) :=
  {X | ∃ j : ι, X = outerSelf (a.repr (b j))}
lemma basisProjHermSetB_def (a b : OrthonormalBasis ι ℂ H) :
    basisProjHermSetB a b = {X | ∃ j : ι, X = outerSelf (a.repr (b j))} := by rfl
@[simp] lemma mem_basisProjHermSetB_iff (a b : OrthonormalBasis ι ℂ H) (X : HermFrobenius ι) :
    X ∈ basisProjHermSetB a b ↔ ∃ j : ι, X = outerSelf (a.repr (b j)) := by rfl
/-- `Matrix.HermFrobenius.toLinearMap a X ∈ basisProjSetA a` iff `X ∈ basisProjHermSetA a`. -/
theorem toLinearMap_mem_basisProjSetA_iff (a : OrthonormalBasis ι ℂ H) (X : HermFrobenius ι) :
    toLinearMap a X ∈ basisProjSetA a ↔ X ∈ basisProjHermSetA a :=
  toLinearMap_mem_rankOne_set_iff a a X
/-- Image of `basisProjHermSetA a` under `toLinearMap a` equals `basisProjSetA a`. -/
theorem image_toLinearMap_basisProjHermSetA (a : OrthonormalBasis ι ℂ H) :
    toLinearMap a '' basisProjHermSetA a = basisProjSetA a :=
  image_toLinearMap_eq_of_iff a (toLinearMap_mem_basisProjSetA_iff a) fun ρ hρ ↦ by
    obtain ⟨i, rfl⟩ := (mem_basisProjSetA_iff a ρ).mp hρ
    exact ⟨outerSelf (a.repr (a i)), toLinearMap_outerSelf_repr a (a i)⟩
/-- `Matrix.HermFrobenius.toLinearMap a X ∈ basisProjSetB b` iff `X ∈ basisProjHermSetB a b`. -/
theorem toLinearMap_mem_basisProjSetB_iff (a b : OrthonormalBasis ι ℂ H) (X : HermFrobenius ι) :
    toLinearMap a X ∈ basisProjSetB b ↔ X ∈ basisProjHermSetB a b :=
  toLinearMap_mem_rankOne_set_iff a b X
/-- Image of `basisProjHermSetB a b` under `toLinearMap a` equals `basisProjSetB b`. -/
theorem image_toLinearMap_basisProjHermSetB (a b : OrthonormalBasis ι ℂ H) :
    toLinearMap a '' basisProjHermSetB a b = basisProjSetB b :=
  image_toLinearMap_eq_of_iff a (toLinearMap_mem_basisProjSetB_iff a b) fun ρ hρ ↦ by
    obtain ⟨j, rfl⟩ := (mem_basisProjSetB_iff b ρ).mp hρ
    exact ⟨outerSelf (a.repr (b j)), toLinearMap_outerSelf_repr a (b j)⟩

/-- `basisProjHermSetA a ∪ basisProjHermSetB a b` is contained in `pureKDPositiveHermSet a b`. -/
theorem basisProjHerm_union_subset_pureKDPositiveHermSet (a b : OrthonormalBasis ι ℂ H) :
    basisProjHermSetA a ∪ basisProjHermSetB a b ⊆ pureKDPositiveHermSet a b := by
  rintro X (⟨i, rfl⟩ | ⟨j, rfl⟩)
  · exact ⟨a i, a.norm_eq_one i, rfl, by
      rw [toLinearMap_outerSelf_repr]; exact isKDPositive_rankOne_self_a a b i⟩
  · exact ⟨b j, b.norm_eq_one j, rfl, by
      rw [toLinearMap_outerSelf_repr]; exact isKDPositive_rankOne_self_b a b j⟩

/-- Convex inclusions in `Matrix.HermFrobenius ι`. -/
theorem convexHull_basisProjHerm_subset_convexHull_pureKDPositiveHerm_subset_kdPositiveHermSet
    (a b : OrthonormalBasis ι ℂ H) :
    convexHull ℝ (basisProjHermSetA a ∪ basisProjHermSetB a b) ⊆
        convexHull ℝ (pureKDPositiveHermSet a b) ∧
      convexHull ℝ (pureKDPositiveHermSet a b) ⊆ kdPositiveHermSet a b :=
  ⟨convexHull_mono (basisProjHerm_union_subset_pureKDPositiveHermSet a b),
    convexHull_min (pureKDPositiveHermSet_subset_kdPositiveHermSet a b)
      (convex_kdPositiveHermSet a b)⟩
end HermFrobeniusSets
end KDPositiveSets

/-! ### 5. Total KD Nonpositivity -/
section TotalKDNonpositivity
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]

/-- Total KD nonpositivity `N(ρ) = ∑ i, ∑ j, ‖kdDist a b ρ i j‖`. -/
def totalKDNonpositivity (a b : OrthonormalBasis ι ℂ H) (ρ : H →ₗ[ℂ] H) : ℝ :=
  ∑ i : ι, ∑ j : ι, ‖kdDist a b ρ i j‖
lemma totalKDNonpositivity_def (a b : OrthonormalBasis ι ℂ H) (ρ : H →ₗ[ℂ] H) :
    totalKDNonpositivity a b ρ = ∑ i : ι, ∑ j : ι, ‖kdDist a b ρ i j‖ := by rfl
/-- Total KD nonpositivity is always nonnegative. -/
lemma totalKDNonpositivity_nonneg (a b : OrthonormalBasis ι ℂ H) (ρ : H →ₗ[ℂ] H) :
    0 ≤ totalKDNonpositivity a b ρ := by
  rw [totalKDNonpositivity_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- For every density operator `ρ`, `1 ≤ totalKDNonpositivity a b ρ`. -/
theorem one_le_totalKDNonpositivity (a b : OrthonormalBasis ι ℂ H) {ρ : H →ₗ[ℂ] H}
    (hρ : IsDensityOperator ρ) : 1 ≤ totalKDNonpositivity a b ρ := by
  have hsum := sum_sum_kdDist_eq_one_of_isDensityOperator a b hρ
  rw [totalKDNonpositivity_def]
  calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
    _ = ‖∑ i : ι, ∑ j : ι, kdDist a b ρ i j‖ := by rw [hsum]
    _ ≤ ∑ i : ι, ‖∑ j : ι, kdDist a b ρ i j‖ := norm_sum_le _ _
    _ ≤ ∑ i : ι, ∑ j : ι, ‖kdDist a b ρ i j‖ := Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _

/-- Faithfulness: `totalKDNonpositivity a b ρ = 1 ↔ IsKDPositive a b ρ`. -/
theorem totalKDNonpositivity_eq_one_iff (a b : OrthonormalBasis ι ℂ H) {ρ : H →ₗ[ℂ] H}
    (hρ : IsDensityOperator ρ) : totalKDNonpositivity a b ρ = 1 ↔ IsKDPositive a b ρ := by
  have hsum_re : ∑ i : ι, ∑ j : ι, (kdDist a b ρ i j).re = 1 := by
    simpa [Complex.re_sum] using
      congrArg Complex.re (sum_sum_kdDist_eq_one_of_isDensityOperator a b hρ)
  refine ⟨fun hN ↦ ?_, fun hkd ↦ ?_⟩
  · have hdiff : ∑ i : ι, ∑ j : ι, (‖kdDist a b ρ i j‖ - (kdDist a b ρ i j).re) = 0 := by
      simp_rw [Finset.sum_sub_distrib]; rw [← totalKDNonpositivity_def, hN, hsum_re, sub_self]
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      sub_nonneg.mpr (Complex.re_le_norm (kdDist a b ρ i j))).mp hdiff
    rw [isKDPositive_iff]; intro i j
    have hnorm_eq : ‖kdDist a b ρ i j‖ = (kdDist a b ρ i j).re := sub_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr
        (Complex.re_le_norm (kdDist a b ρ i j))).mp (hrow i (Finset.mem_univ i)) j
          (Finset.mem_univ j))
    have hsq := Complex.sq_norm (kdDist a b ρ i j)
    rw [hnorm_eq, Complex.normSq_apply] at hsq; exact ⟨by nlinarith, hnorm_eq ▸ norm_nonneg _⟩
  · rw [isKDPositive_iff] at hkd; rw [totalKDNonpositivity_def, ← hsum_re]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    obtain ⟨him, hre⟩ := hkd i j
    have hz : kdDist a b ρ i j = ((kdDist a b ρ i j).re : ℂ) := Complex.ext rfl him
    rw [hz, Complex.norm_real, Real.norm_of_nonneg hre, Complex.ofReal_re]

/-- For any density operator `ρ`, `totalKDNonpositivity a b ρ = 1 ↔ ρ ∈ kdPositiveSet a b`. -/
theorem totalKDNonpositivity_eq_one_iff_mem_kdPositiveSet (a b : OrthonormalBasis ι ℂ H)
    {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ) :
    totalKDNonpositivity a b ρ = 1 ↔ ρ ∈ kdPositiveSet a b := by
  rw [totalKDNonpositivity_eq_one_iff a b hρ, mem_kdPositiveSet_iff]
  exact ⟨fun h ↦ ⟨hρ, h⟩, fun h ↦ h.2⟩

/-- `totalKDNonpositivity a b` is convex on `H →ₗ[ℂ] H`. -/
theorem convexOn_totalKDNonpositivity (a b : OrthonormalBasis ι ℂ H) :
    ConvexOn ℝ Set.univ (totalKDNonpositivity a b) := by
  refine ⟨convex_univ, fun ρ₁ _ ρ₂ _ u v hu hv _ ↦ ?_⟩
  simp only [smul_eq_mul, totalKDNonpositivity_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  rw [kdDist_add, kdDist_real_smul, kdDist_real_smul]
  calc ‖(u : ℂ) * kdDist a b ρ₁ i j + (v : ℂ) * kdDist a b ρ₂ i j‖
        ≤ ‖(u : ℂ) * kdDist a b ρ₁ i j‖ + ‖(v : ℂ) * kdDist a b ρ₂ i j‖ := norm_add_le _ _
    _ = u * ‖kdDist a b ρ₁ i j‖ + v * ‖kdDist a b ρ₂ i j‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]

/-- `X ↦ totalKDNonpositivity a b (HermFrobenius.toLinearMap a X)` is continuous. -/
theorem continuous_totalKDNonpositivityHerm (a b : OrthonormalBasis ι ℂ H) :
    Continuous (fun X : HermFrobenius ι ↦
      totalKDNonpositivity a b (HermFrobenius.toLinearMap a X)) := by
  simp only [totalKDNonpositivity_def]
  exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
    ((kdDistHermLinear a b i j).continuous_of_finiteDimensional).norm
end TotalKDNonpositivity

/-! ### 6. Operator and Vector Support Uncertainties -/
section SupportUncertainty
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]

/-- Number of nonzero `a`-basis Born diagonal weights `⟪a i, ρ (a i)⟫_ℂ` of `ρ`. -/
def supportCardA (a : OrthonormalBasis ι ℂ H) (ρ : H →ₗ[ℂ] H) : ℕ := by
  classical exact (Finset.univ.filter fun i ↦ ⟪a i, ρ (a i)⟫_ℂ ≠ 0).card
lemma supportCardA_def (a : OrthonormalBasis ι ℂ H) (ρ : H →ₗ[ℂ] H) : supportCardA a ρ = by
    classical exact (Finset.univ.filter fun i ↦ ⟪a i, ρ (a i)⟫_ℂ ≠ 0).card := by rfl
/-- Number of nonzero `b`-basis Born diagonal weights `⟪b j, ρ (b j)⟫_ℂ` of `ρ`. -/
def supportCardB (b : OrthonormalBasis ι ℂ H) (ρ : H →ₗ[ℂ] H) : ℕ := by
  classical exact (Finset.univ.filter fun j ↦ ⟪b j, ρ (b j)⟫_ℂ ≠ 0).card
lemma supportCardB_def (b : OrthonormalBasis ι ℂ H) (ρ : H →ₗ[ℂ] H) : supportCardB b ρ = by
    classical exact (Finset.univ.filter fun j ↦ ⟪b j, ρ (b j)⟫_ℂ ≠ 0).card := by rfl
/-- Naive mixed-state support uncertainty `n_A(ρ) + n_B(ρ)` of `ρ : H →ₗ[ℂ] H`. -/
def supportUncertaintyOp (a b : OrthonormalBasis ι ℂ H) (ρ : H →ₗ[ℂ] H) : ℕ :=
  supportCardA a ρ + supportCardB b ρ
lemma supportUncertaintyOp_def (a b : OrthonormalBasis ι ℂ H) (ρ : H →ₗ[ℂ] H) :
    supportUncertaintyOp a b ρ = supportCardA a ρ + supportCardB b ρ := by rfl
/-- Pure-state vector support uncertainty `a.supportCard ψ + b.supportCard ψ`. -/
def supportUncertaintyVec (a b : OrthonormalBasis ι ℂ H) (ψ : H) : ℕ :=
  a.supportCard ψ + b.supportCard ψ
lemma supportUncertaintyVec_def (a b : OrthonormalBasis ι ℂ H) (ψ : H) :
    supportUncertaintyVec a b ψ = a.supportCard ψ + b.supportCard ψ := by rfl

private lemma supportCardA_rankOne (a : OrthonormalBasis ι ℂ H) (ψ : H) :
    supportCardA a (rankOne ℂ ψ ψ : H →ₗ[ℂ] H) = a.supportCard ψ := by
  classical rw [supportCardA_def, OrthonormalBasis.supportCard_def]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ContinuousLinearMap.coe_coe,
    rankOne_apply, inner_smul_right, ne_eq]
  rw [← inner_conj_symm ψ (a i), mul_comm, Complex.mul_conj', a.repr_apply_apply,
    ← Complex.ofReal_pow, Complex.ofReal_eq_zero, sq_eq_zero_iff, norm_eq_zero]

/-- On any rank-one operator `|ψ⟩⟨ψ|`, `supportUncertaintyOp` equals `supportUncertaintyVec`. -/
theorem supportUncertaintyOp_rankOne (a b : OrthonormalBasis ι ℂ H) (ψ : H) :
    supportUncertaintyOp a b (rankOne ℂ ψ ψ : H →ₗ[ℂ] H) = supportUncertaintyVec a b ψ := by
  rw [supportUncertaintyOp_def, supportUncertaintyVec_def, supportCardA_rankOne,
    show supportCardB b (rankOne ℂ ψ ψ : H →ₗ[ℂ] H) = supportCardA b (rankOne ℂ ψ ψ : H →ₗ[ℂ] H)
      by rw [supportCardB_def, supportCardA_def],
    supportCardA_rankOne]

/-- `supportCardA a ρ ≤ Fintype.card ι`. -/
lemma supportCardA_le_card (a : OrthonormalBasis ι ℂ H) (ρ : H →ₗ[ℂ] H) :
    supportCardA a ρ ≤ Fintype.card ι := by
  classical rw [supportCardA_def]; exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ
/-- `supportCardB b ρ ≤ Fintype.card ι`. -/
lemma supportCardB_le_card (b : OrthonormalBasis ι ℂ H) (ρ : H →ₗ[ℂ] H) :
    supportCardB b ρ ≤ Fintype.card ι := by
  classical rw [supportCardB_def]; exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ
/-- Universal upper bound `supportUncertaintyOp a b ρ ≤ 2 * Fintype.card ι`. -/
theorem supportUncertaintyOp_le_two_mul_card (a b : OrthonormalBasis ι ℂ H) (ρ : H →ₗ[ℂ] H) :
    supportUncertaintyOp a b ρ ≤ 2 * Fintype.card ι := by
  rw [supportUncertaintyOp_def, two_mul]
  exact Nat.add_le_add (supportCardA_le_card a ρ) (supportCardB_le_card b ρ)

/-- For any density operator `ρ`, `1 ≤ supportCardA a ρ`. -/
lemma one_le_supportCardA_of_isDensityOperator (a : OrthonormalBasis ι ℂ H) {ρ : H →ₗ[ℂ] H}
    (hρ : IsDensityOperator ρ) : 1 ≤ supportCardA a ρ := by
  classical rw [supportCardA_def, Nat.one_le_iff_ne_zero, ne_eq, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro hzero
  have htr : LinearMap.trace ℂ H ρ = 0 := by
    rw [LinearMap.trace_eq_sum_inner ρ a]; exact Finset.sum_eq_zero fun i hi ↦ not_not.mp (hzero hi)
  exact zero_ne_one (htr.symm.trans hρ.trace_eq_one)
/-- For any density operator `ρ`, `1 ≤ supportCardB b ρ`. -/
lemma one_le_supportCardB_of_isDensityOperator (b : OrthonormalBasis ι ℂ H) {ρ : H →ₗ[ℂ] H}
    (hρ : IsDensityOperator ρ) : 1 ≤ supportCardB b ρ := by
  rw [show supportCardB b ρ = supportCardA b ρ by rw [supportCardB_def, supportCardA_def]]
  exact one_le_supportCardA_of_isDensityOperator b hρ
/-- For any density operator `ρ`, `2 ≤ supportUncertaintyOp a b ρ`. -/
lemma two_le_supportUncertaintyOp_of_isDensityOperator (a b : OrthonormalBasis ι ℂ H)
    {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ) : 2 ≤ supportUncertaintyOp a b ρ := by
  rw [supportUncertaintyOp_def]
  exact Nat.add_le_add (one_le_supportCardA_of_isDensityOperator a hρ)
    (one_le_supportCardB_of_isDensityOperator b hρ)
/-- Positivity of support cardinalities on density operators. -/
theorem supportCardA_add_supportCardB_pos (a b : OrthonormalBasis ι ℂ H) {ρ : H →ₗ[ℂ] H}
    (hρ : IsDensityOperator ρ) :
    1 ≤ supportCardA a ρ ∧ 1 ≤ supportCardB b ρ ∧ 2 ≤ supportUncertaintyOp a b ρ :=
  ⟨one_le_supportCardA_of_isDensityOperator a hρ, one_le_supportCardB_of_isDensityOperator b hρ,
    two_le_supportUncertaintyOp_of_isDensityOperator a b hρ⟩
end SupportUncertainty

/-! ### 7. Convex Roof Extensions and Pure-State Infimum Representations -/
section ConvexRoofs
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]

/-- Convex roof extension `n_{A,B}^{CR}(ρ)` of the support uncertainty on density operators. -/
def supportUncertaintyRoof (a b : OrthonormalBasis ι ℂ H) (ρ : H →ₗ[ℂ] H) : ℝ :=
  Convex.convexEnvelopeOf (({σ : H →ₗ[ℂ] H | IsDensityOperator σ}).extremePoints ℝ)
    (fun σ ↦ (supportUncertaintyOp a b σ : ℝ)) ρ
lemma supportUncertaintyRoof_def (a b : OrthonormalBasis ι ℂ H) (ρ : H →ₗ[ℂ] H) :
    supportUncertaintyRoof a b ρ = Convex.convexEnvelopeOf
      (({σ : H →ₗ[ℂ] H | IsDensityOperator σ}).extremePoints ℝ)
      (fun σ ↦ (supportUncertaintyOp a b σ : ℝ)) ρ := by rfl
/-- Convex roof extension `N^{CR}(ρ)` of the total KD nonpositivity on density operators. -/
def totalKDNonpositivityRoof (a b : OrthonormalBasis ι ℂ H) (ρ : H →ₗ[ℂ] H) : ℝ :=
  Convex.convexEnvelopeOf (({σ : H →ₗ[ℂ] H | IsDensityOperator σ}).extremePoints ℝ)
    (totalKDNonpositivity a b) ρ
lemma totalKDNonpositivityRoof_def (a b : OrthonormalBasis ι ℂ H) (ρ : H →ₗ[ℂ] H) :
    totalKDNonpositivityRoof a b ρ = Convex.convexEnvelopeOf
      (({σ : H →ₗ[ℂ] H | IsDensityOperator σ}).extremePoints ℝ)
      (totalKDNonpositivity a b) ρ := by rfl

section TransportAndInfimum
open Matrix.HermFrobenius (densityStateSet outerSelf toLinearMap toLinearMap_injective
  toLinearMap_outerSelf toLinearMap_outerSelf_repr extremePoints_densityStateSet
  extremePoints_setOf_isDensityOperator convexHull_extremePoints_densityStateSet
  convexHull_extremePoints_setOf_isDensityOperator)
variable [FiniteDimensional ℂ H]

/-- `toLinearMap a` maps extreme points of `densityStateSet ι` to pure density operators. -/
theorem image_toLinearMap_extremePoints_densityStateSet (a : OrthonormalBasis ι ℂ H) :
    toLinearMap a '' (densityStateSet ι).extremePoints ℝ =
      ({σ : H →ₗ[ℂ] H | IsDensityOperator σ}).extremePoints ℝ := by
  rw [extremePoints_densityStateSet, extremePoints_setOf_isDensityOperator H]; ext ρ
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨a.repr.symm v, by simpa [Metric.mem_sphere, dist_zero_right] using hv,
      (toLinearMap_outerSelf a v).symm⟩
  · rintro ⟨ψ, hψ, rfl⟩
    exact ⟨outerSelf (a.repr ψ), ⟨a.repr ψ,
      by simpa [Metric.mem_sphere, dist_zero_right] using hψ, rfl⟩, toLinearMap_outerSelf_repr a ψ⟩

private lemma convexEnvelopeOf_comp_linearMap_eq
    {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
    (T : E₁ →ₗ[ℝ] E₂) (hT : Function.Injective T) {S₁ : Set E₁} {f : E₂ → ℝ}
    (hb : BddBelow (f '' (T '' S₁))) {x : E₁} (hx : x ∈ convexHull ℝ S₁) :
    Convex.convexEnvelopeOf (T '' S₁) f (T x) = Convex.convexEnvelopeOf S₁ (f ∘ T) x := by
  have hb₁ : BddBelow ((f ∘ T) '' S₁) := by simpa [Set.image_image] using hb
  have hTx : T x ∈ convexHull ℝ (T '' S₁) := by
    rw [← LinearMap.image_convexHull]; exact ⟨x, hx, rfl⟩
  rw [Convex.convexEnvelopeOf_eq_sInf_convexComb hb hTx,
    Convex.convexEnvelopeOf_eq_sInf_convexComb hb₁ hx]
  congr 1; ext y; refine ⟨?_, fun ⟨n, w, p, hw0, hw1, hpS, hcomb, hy⟩ ↦
    ⟨n, w, fun i ↦ T (p i), hw0, hw1, fun i ↦ ⟨p i, hpS i, rfl⟩,
      by rw [← hcomb, map_sum]; simp_rw [map_smul], hy⟩⟩
  rintro ⟨n, w, q, hw0, hw1, hqS, hcomb, hy⟩; choose p hpS hpq using hqS
  exact ⟨n, w, p, hw0, hw1, hpS, hT (by rw [map_sum]; simp_rw [map_smul, hpq]; exact hcomb),
    by simpa [Function.comp_apply, hpq] using hy⟩

private lemma roof_toLinearMap_eq (a : OrthonormalBasis ι ℂ H) {f : (H →ₗ[ℂ] H) → ℝ}
    (hf : ∀ σ, 0 ≤ f σ) {X : HermFrobenius ι} (hX : X ∈ densityStateSet ι) :
    Convex.convexEnvelopeOf (({σ : H →ₗ[ℂ] H | IsDensityOperator σ}).extremePoints ℝ) f
        (toLinearMap a X) =
      Convex.convexEnvelopeOf ((densityStateSet ι).extremePoints ℝ)
        (fun Y ↦ f (toLinearMap a Y)) X := by
  have hx : X ∈ convexHull ℝ ((densityStateSet ι).extremePoints ℝ) := by
    rw [convexHull_extremePoints_densityStateSet]; exact hX
  rw [← image_toLinearMap_extremePoints_densityStateSet a]
  exact convexEnvelopeOf_comp_linearMap_eq (toLinearMap a)
    (toLinearMap_injective a) ⟨0, by rintro _ ⟨σ, -, rfl⟩; exact hf σ⟩ hx

/-- Transport of `supportUncertaintyRoof` along `Matrix.HermFrobenius.toLinearMap a`. -/
theorem supportUncertaintyRoof_toLinearMap (a b : OrthonormalBasis ι ℂ H)
    {X : HermFrobenius ι} (hX : X ∈ densityStateSet ι) :
    supportUncertaintyRoof a b (toLinearMap a X) =
      Convex.convexEnvelopeOf ((densityStateSet ι).extremePoints ℝ)
        (fun Y ↦ (supportUncertaintyOp a b (toLinearMap a Y) : ℝ)) X :=
  roof_toLinearMap_eq a (fun _ ↦ Nat.cast_nonneg _) hX
/-- Transport of `totalKDNonpositivityRoof` along `Matrix.HermFrobenius.toLinearMap a`. -/
theorem totalKDNonpositivityRoof_toLinearMap (a b : OrthonormalBasis ι ℂ H)
    {X : HermFrobenius ι} (hX : X ∈ densityStateSet ι) :
    totalKDNonpositivityRoof a b (toLinearMap a X) =
      Convex.convexEnvelopeOf ((densityStateSet ι).extremePoints ℝ)
        (fun Y ↦ totalKDNonpositivity a b (toLinearMap a Y)) X :=
  roof_toLinearMap_eq a (totalKDNonpositivity_nonneg a b) hX

private lemma convexEnvelopeOf_extremePoints_eq_sInf_pureComb
    {f : (H →ₗ[ℂ] H) → ℝ} (hf : ∀ σ, 0 ≤ f σ) {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ) :
    Convex.convexEnvelopeOf (({σ : H →ₗ[ℂ] H | IsDensityOperator σ}).extremePoints ℝ) f ρ =
      sInf {y : ℝ | ∃ (n : ℕ) (w : Fin (n + 1) → ℝ) (φ : Fin (n + 1) → H),
        (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, ‖φ i‖ = 1) ∧
          ∑ i, w i • (rankOne ℂ (φ i) (φ i) : H →ₗ[ℂ] H) = ρ ∧
          ∑ i, w i * f (rankOne ℂ (φ i) (φ i) : H →ₗ[ℂ] H) = y} := by
  have hρ_hull : ρ ∈ convexHull ℝ (({σ : H →ₗ[ℂ] H | IsDensityOperator σ}).extremePoints ℝ) := by
    rw [convexHull_extremePoints_setOf_isDensityOperator H]; exact hρ
  rw [Convex.convexEnvelopeOf_eq_sInf_convexComb ⟨0, by rintro _ ⟨σ, -, rfl⟩; exact hf σ⟩ hρ_hull]
  congr 1; ext y; refine ⟨?_, fun ⟨n, w, φ, hw0, hw1, hφ, hcomb, hy⟩ ↦
    ⟨n, w, fun i ↦ (rankOne ℂ (φ i) (φ i) : H →ₗ[ℂ] H), hw0, hw1, fun i ↦ by
      rw [extremePoints_setOf_isDensityOperator H]
      exact ⟨φ i, by simpa [Metric.mem_sphere, dist_zero_right] using hφ i, rfl⟩, hcomb, hy⟩⟩
  rintro ⟨n, w, p, hw0, hw1, hp_ext, hcomb, hy⟩
  have hp_rank : ∀ i, ∃ φ : H, ‖φ‖ = 1 ∧ p i = (rankOne ℂ φ φ : H →ₗ[ℂ] H) := fun i ↦ by
    have hi := hp_ext i; rw [extremePoints_setOf_isDensityOperator H] at hi
    obtain ⟨φ, hφ, hpEq⟩ := hi
    exact ⟨φ, by simpa [Metric.mem_sphere, dist_zero_right] using hφ, hpEq.symm⟩
  choose φ hφ hpeq using hp_rank
  exact ⟨n, w, φ, hw0, hw1, hφ, by simpa [hpeq] using hcomb, by simpa [hpeq] using hy⟩

/-- Pure-state infimum representation of `supportUncertaintyRoof a b ρ`. -/
theorem supportUncertaintyRoof_eq_sInf_pureComb (a b : OrthonormalBasis ι ℂ H)
    {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ) :
    supportUncertaintyRoof a b ρ =
      sInf {y : ℝ | ∃ (n : ℕ) (w : Fin (n + 1) → ℝ) (φ : Fin (n + 1) → H),
        (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, ‖φ i‖ = 1) ∧
          ∑ i, w i • (rankOne ℂ (φ i) (φ i) : H →ₗ[ℂ] H) = ρ ∧
          ∑ i, w i * (supportUncertaintyVec a b (φ i) : ℝ) = y} := by
  rw [supportUncertaintyRoof_def,
    convexEnvelopeOf_extremePoints_eq_sInf_pureComb (fun _ ↦ Nat.cast_nonneg _) hρ]
  simp_rw [supportUncertaintyOp_rankOne]

/-- Pure-state infimum representation of `totalKDNonpositivityRoof a b ρ`. -/
theorem totalKDNonpositivityRoof_eq_sInf_pureComb (a b : OrthonormalBasis ι ℂ H)
    {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ) :
    totalKDNonpositivityRoof a b ρ =
      sInf {y : ℝ | ∃ (n : ℕ) (w : Fin (n + 1) → ℝ) (φ : Fin (n + 1) → H),
        (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, ‖φ i‖ = 1) ∧
          ∑ i, w i • (rankOne ℂ (φ i) (φ i) : H →ₗ[ℂ] H) = ρ ∧
          ∑ i, w i * totalKDNonpositivity a b (rankOne ℂ (φ i) (φ i) : H →ₗ[ℂ] H) = y} :=
  convexEnvelopeOf_extremePoints_eq_sInf_pureComb (totalKDNonpositivity_nonneg a b) hρ
end TransportAndInfimum
end ConvexRoofs

end Papers.arxiv_2407_04558
