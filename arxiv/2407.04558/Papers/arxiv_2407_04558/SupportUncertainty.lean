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
public import PaperLib.Analysis.Matrix.DensityMatrixExtreme
public import Papers.arxiv_2407_04558.Defs
public import Papers.arxiv_2407_04558.Geometry
public import TauCeti.Analysis.Convex.Intrinsic

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Support Uncertainty for Pure and Mixed Quantum States via Convex Roofs

Formalization of Section 2.3 and Section 3 of
`Convex_Roof_arXiv.tex` (`arXiv:2407.04558v1`):

1. **Pure-state support uncertainty**: upper bound
   `supportUncertaintyVec a b ψ ≤ Fintype.card ι + 1` for pure KD-positive states when
   `0 < minOverlap a b`, lower bound
   `Fintype.card ι + 1 ≤ supportUncertaintyVec a b ψ` for completely incompatible bases, and
   equality for pure KD-positive states under complete
   incompatibility.
2. **Mixed-state failure of naive `supportUncertaintyOp`**: maximally
   mixed state evaluation `2 * Fintype.card ι`, full characterization of `supportUncertaintyOp` on
   mixtures of basis projectors, intrinsic interior characterization of
   `convexHull ℝ (basisProjHermSetA a ∪ basisProjHermSetB a b)`, and saturation `2 * Fintype.card ι`
   throughout the intrinsic interior.
3. **Convex roof `supportUncertaintyRoof`**: lower
   semicontinuity on `HermFrobenius ι`, Carathéodory pure-state attainment, convexity on density
   operators, `supportUncertaintyRoof a b ρ ≤ Fintype.card ι + 1` on
   `convexHull ℝ (pureKDPositiveSet a b)`, equality `Fintype.card ι + 1` under complete
   incompatibility, Haar-probability-`1` generic truth of `\label{eq:question2}`, and exact
   convex-hull characterization of the minimizer set.

## Main declarations

- `supportUncertaintyVec_le_card_add_one_of_pureKDPositive`,
  `supportUncertaintyVec_le_card_add_one_of_mem_pureKDPositiveSet`,
  `card_add_one_le_supportUncertaintyVec_of_completelyIncompatible`,
  `supportUncertaintyVec_eq_card_add_one_of_completelyIncompatible_of_pureKDPositive`.
- `maximallyMixed_supportUncertaintyOp_eq_two_mul_card`,
  `supportUncertaintyOp_eq_two_mul_card_of_pos_mix`,
  `supportUncertaintyOp_eq_card_add_support_left`,
  `supportUncertaintyOp_eq_card_add_support_left_of_sum_eq_one`,
  `supportUncertaintyOp_eq_card_add_support_right`,
  `supportUncertaintyOp_eq_card_add_support_right_of_sum_eq_one`,
  `mem_intrinsicInterior_convProjHerm_iff`,
  `supportUncertaintyOp_eq_two_mul_card_of_mem_intrinsicInterior`.
- `lowerSemicontinuous_supportUncertaintyOpHerm`,
  `exists_optimal_pureComb_supportUncertaintyRoof`, `convexOn_supportUncertaintyRoof`,
  `supportUncertaintyRoof_le_card_add_one_of_mem_conv_pureKDPositiveSet`,
  `card_add_one_le_supportUncertaintyRoof_of_completelyIncompatible`,
  `supportUncertaintyRoof_eq_card_add_one_of_completelyIncompatible_of_mem_conv_pureKDPositiveSet`,
  `generic_unitary_kdPositiveSet_supportUncertaintyRoof_le`,
  `minimizers_supportUncertaintyRoof_eq_convexHull`.

## Source correspondence

Corresponds to `Convex_Roof_arXiv.tex` (`arXiv:2407.04558v1`): Section 2.3, Section 3, and
Appendix B.1 (`L774`).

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

/-! ### 1. Pure-State Support Uncertainty (`s:suppuncpure`) -/
section PureSupportUncertainty

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]

private lemma inner_rankOne_self (u v : H) :
    ⟪v, (rankOne ℂ u u : H →ₗ[ℂ] H) v⟫_ℂ = ((‖⟪u, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  simp only [ContinuousLinearMap.coe_coe, rankOne_apply, inner_smul_right]
  rw [← inner_conj_symm v u, Complex.mul_conj', ← Complex.ofReal_pow]

private lemma finrank_span_basis_image (a : OrthonormalBasis ι ℂ H) (S : Finset ι) :
    Module.finrank ℂ (Submodule.span ℂ ((fun i ↦ a i) '' (S : Set ι))) = S.card := by
  have hli : LinearIndependent ℂ (fun i : S ↦ a i.1) :=
    a.toBasis.linearIndependent.comp (Subtype.val : S → ι) Subtype.coe_injective
  rw [show (fun i ↦ a i) '' (S : Set ι) = Set.range (fun i : S ↦ a i.1) by ext x; simp]
  rw [finrank_span_eq_card hli, Fintype.card_coe]

private lemma inner_basis_eq_zero_of_mem_span_filter (a : OrthonormalBasis ι ℂ H) (S : Finset ι)
    {φ : H} (hφ : φ ∈ Submodule.span ℂ ((fun i ↦ a i) '' (S : Set ι))) {i : ι} (hi : i ∉ S) :
    ⟪a i, φ⟫_ℂ = 0 := by
  classical
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
    (fun c x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hφ
  rintro _ ⟨k, hk, rfl⟩
  rw [a.inner_eq_ite]; exact ite_eq_right_iff.mpr fun hik ↦ absurd hk (hik ▸ hi)

private lemma eq_sum_filter_smul_of_forall_not_mem (a : OrthonormalBasis ι ℂ H) (S : Finset ι)
    {φ : H} (hzero : ∀ i ∉ S, ⟪a i, φ⟫_ℂ = 0) :
    φ = ∑ i ∈ S, ⟪a i, φ⟫_ℂ • a i := by
  conv_lhs => rw [← a.sum_repr' φ]
  exact (Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by
    rw [hzero i hi, zero_smul]).symm

private lemma mem_span_singleton_of_mem_inf_pureKDPositive [Nonempty ι]
    {a b : OrthonormalBasis ι ℂ H} (hm : 0 < minOverlap a b) {ψ : H} (hψ_ne : ψ ≠ 0)
    (hkd : IsKDPositive a b (rankOne ℂ ψ ψ : H →ₗ[ℂ] H)) {φ : H}
    (hφA : φ ∈ Submodule.span ℂ ((fun i ↦ a i) ''
      ((Finset.univ.filter fun i ↦ a.repr ψ i ≠ 0 : Finset ι) : Set ι)))
    (hφB : φ ∈ Submodule.span ℂ ((fun j ↦ b j) ''
      ((Finset.univ.filter fun j ↦ b.repr ψ j ≠ 0 : Finset ι) : Set ι))) :
    φ ∈ Submodule.span ℂ {ψ} := by
  classical
  let SA : Finset ι := Finset.univ.filter fun i ↦ a.repr ψ i ≠ 0
  let SB : Finset ι := Finset.univ.filter fun j ↦ b.repr ψ j ≠ 0
  have hSA_ne : SA.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    exact hψ_ne ((a.supportCard_eq_zero_iff ψ).mp
      (by rw [OrthonormalBasis.supportCard_def]; simp [SA, hemp]))
  have hA_zero : ∀ i ∉ SA, ⟪a i, φ⟫_ℂ = 0 := fun i hi ↦
    inner_basis_eq_zero_of_mem_span_filter a SA hφA hi
  have hB_zero : ∀ j ∉ SB, ⟪b j, φ⟫_ℂ = 0 := fun j hj ↦
    inner_basis_eq_zero_of_mem_span_filter b SB hφB hj
  have hφ_A : φ = ∑ i ∈ SA, ⟪a i, φ⟫_ℂ • a i := eq_sum_filter_smul_of_forall_not_mem a SA hA_zero
  have hφ_B : φ = ∑ j ∈ SB, ⟪b j, φ⟫_ℂ • b j := eq_sum_filter_smul_of_forall_not_mem b SB hB_zero
  have ha_ne : ∀ i ∈ SA, ⟪a i, ψ⟫_ℂ ≠ 0 := fun i hi ↦ by
    simpa [SA, a.repr_apply_apply] using (Finset.mem_filter.mp hi).2
  have hb_ne : ∀ j ∈ SB, ⟪b j, ψ⟫_ℂ ≠ 0 := fun j hj ↦ by
    simpa [SB, b.repr_apply_apply] using (Finset.mem_filter.mp hj).2
  have hcross_ne : ∀ i j, ⟪a i, b j⟫_ℂ ≠ 0 := (minOverlap_pos_iff a b).mp hm
  let z : ι → ℂ := fun i ↦ ⟪a i, φ⟫_ℂ / ⟪a i, ψ⟫_ℂ
  let w : ι → ℂ := fun j ↦ ⟪b j, φ⟫_ℂ / ⟪b j, ψ⟫_ℂ
  let P : ι → ι → ℝ := fun i j ↦
    (kdDist a b (rankOne ℂ ψ ψ : H →ₗ[ℂ] H) i j).re / ‖⟪a i, ψ⟫_ℂ‖ ^ 2
  let R : ι → ι → ℝ := fun j i ↦
    (kdDist a b (rankOne ℂ ψ ψ : H →ₗ[ℂ] H) i j).re / ‖⟪b j, ψ⟫_ℂ‖ ^ 2
  have hkd_real : ∀ i j,
      ((kdDist a b (rankOne ℂ ψ ψ : H →ₗ[ℂ] H) i j).re : ℂ) =
        kdDist a b (rankOne ℂ ψ ψ : H →ₗ[ℂ] H) i j := fun i j ↦
    Complex.ext rfl ((isKDPositive_iff a b _).mp hkd i j).1.symm
  have hkd_pos : ∀ i ∈ SA, ∀ j ∈ SB,
      0 < (kdDist a b (rankOne ℂ ψ ψ : H →ₗ[ℂ] H) i j).re := fun i hi j hj ↦ by
    refine lt_of_le_of_ne ((isKDPositive_iff a b _).mp hkd i j).2 fun h0 ↦ ?_
    have hq0 : kdDist a b (rankOne ℂ ψ ψ : H →ₗ[ℂ] H) i j = 0 := by
      rw [← hkd_real i j, ← h0, Complex.ofReal_zero]
    rw [kdDist_rankOne] at hq0
    have hbai : ⟪b j, a i⟫_ℂ ≠ 0 := by
      rw [← inner_conj_symm, ← RCLike.star_def]; exact star_ne_zero.mpr (hcross_ne i j)
    have hψbj : ⟪ψ, b j⟫_ℂ ≠ 0 := by
      rw [← inner_conj_symm, ← RCLike.star_def]; exact star_ne_zero.mpr (hb_ne j hj)
    exact mul_ne_zero (mul_ne_zero hbai (ha_ne i hi)) hψbj hq0
  have hP_pos : ∀ i ∈ SA, ∀ j ∈ SB, 0 < P i j := fun i hi j hj ↦
    div_pos (hkd_pos i hi j hj) (sq_pos_of_pos (norm_pos_iff.mpr (ha_ne i hi)))
  have hR_pos : ∀ j ∈ SB, ∀ i ∈ SA, 0 < R j i := fun j hj i hi ↦
    div_pos (hkd_pos i hi j hj) (sq_pos_of_pos (norm_pos_iff.mpr (hb_ne j hj)))
  have hP_sum : ∀ i ∈ SA, ∑ j ∈ SB, P i j = 1 := fun i hi ↦ by
    apply Complex.ofReal_injective
    have hnorm_ne : ((‖⟪a i, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr (ha_ne i hi))).ne'
    have hsum_q : ∑ j ∈ SB, kdDist a b (rankOne ℂ ψ ψ : H →ₗ[ℂ] H) i j =
        ((‖⟪a i, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      have hsub : ∑ j ∈ SB, kdDist a b (rankOne ℂ ψ ψ : H →ₗ[ℂ] H) i j =
          ∑ j : ι, kdDist a b (rankOne ℂ ψ ψ : H →ₗ[ℂ] H) i j :=
        Finset.sum_subset (Finset.subset_univ SB) fun j _ hj ↦ by
          have hj0 : ⟪b j, ψ⟫_ℂ = 0 := by simpa [SB, b.repr_apply_apply] using hj
          rw [kdDist_rankOne, ← inner_conj_symm ψ (b j), hj0]; simp
      rw [hsub, sum_kdDist_right, inner_rankOne_self, norm_inner_symm]
    simp only [P, Complex.ofReal_sum, Complex.ofReal_div, hkd_real, ← Finset.sum_div, hsum_q]
    exact div_self hnorm_ne
  have hR_sum : ∀ j ∈ SB, ∑ i ∈ SA, R j i = 1 := fun j hj ↦ by
    apply Complex.ofReal_injective
    have hnorm_ne : ((‖⟪b j, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr (hb_ne j hj))).ne'
    have hsum_q : ∑ i ∈ SA, kdDist a b (rankOne ℂ ψ ψ : H →ₗ[ℂ] H) i j =
        ((‖⟪b j, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      have hsub : ∑ i ∈ SA, kdDist a b (rankOne ℂ ψ ψ : H →ₗ[ℂ] H) i j =
          ∑ i : ι, kdDist a b (rankOne ℂ ψ ψ : H →ₗ[ℂ] H) i j :=
        Finset.sum_subset (Finset.subset_univ SA) fun i _ hi ↦ by
          have hi0 : ⟪a i, ψ⟫_ℂ = 0 := by simpa [SA, a.repr_apply_apply] using hi
          rw [kdDist_rankOne, hi0]; simp
      rw [hsub, sum_kdDist_left, inner_rankOne_self, norm_inner_symm]
    simp only [R, Complex.ofReal_sum, Complex.ofReal_div, hkd_real, ← Finset.sum_div, hsum_q]
    exact div_self hnorm_ne
  have hz_eq : ∀ i ∈ SA, z i = ∑ j ∈ SB, (P i j : ℂ) * w j := fun i hi ↦ by
    have hai : ⟪a i, ψ⟫_ℂ ≠ 0 := ha_ne i hi
    have hψai : ⟪ψ, a i⟫_ℂ ≠ 0 := by
      rw [← inner_conj_symm, ← RCLike.star_def]; exact star_ne_zero.mpr hai
    have hnorm_eq : ((‖⟪a i, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) = ⟪ψ, a i⟫_ℂ * ⟪a i, ψ⟫_ℂ := by
      rw [← inner_conj_symm ψ (a i), mul_comm, Complex.mul_conj', ← Complex.ofReal_pow]
    have hterm : ∀ j ∈ SB, (P i j : ℂ) * w j = (⟪a i, b j⟫_ℂ * ⟪b j, φ⟫_ℂ) / ⟪a i, ψ⟫_ℂ :=
      fun j hj ↦ by
        have hbj : ⟪b j, ψ⟫_ℂ ≠ 0 := hb_ne j hj
        have hconj : ((kdDist a b (rankOne ℂ ψ ψ : H →ₗ[ℂ] H) i j).re : ℂ) =
            ⟪a i, b j⟫_ℂ * ⟪ψ, a i⟫_ℂ * ⟪b j, ψ⟫_ℂ := by
          have hst : star (kdDist a b (rankOne ℂ ψ ψ : H →ₗ[ℂ] H) i j) =
              kdDist a b (rankOne ℂ ψ ψ : H →ₗ[ℂ] H) i j :=
            Complex.conj_eq_iff_im.mpr ((isKDPositive_iff a b _).mp hkd i j).1
          rw [hkd_real i j, ← hst, kdDist_rankOne, star_mul, star_mul]
          simp only [RCLike.star_def, inner_conj_symm]; ring
        dsimp only [P, w]; rw [Complex.ofReal_div, hconj, hnorm_eq]; field_simp [hai, hψai, hbj]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    have hinner : ∑ j ∈ SB, ⟪a i, b j⟫_ℂ * ⟪b j, φ⟫_ℂ = ⟪a i, φ⟫_ℂ := by
      conv_rhs => rw [hφ_B, inner_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_smul_right, mul_comm]
    rw [hinner]
  have hw_eq : ∀ j ∈ SB, w j = ∑ i ∈ SA, (R j i : ℂ) * z i := fun j hj ↦ by
    have hbj : ⟪b j, ψ⟫_ℂ ≠ 0 := hb_ne j hj
    have hψbj : ⟪ψ, b j⟫_ℂ ≠ 0 := by
      rw [← inner_conj_symm, ← RCLike.star_def]; exact star_ne_zero.mpr hbj
    have hnorm_eq : ((‖⟪b j, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) = ⟪ψ, b j⟫_ℂ * ⟪b j, ψ⟫_ℂ := by
      rw [← inner_conj_symm ψ (b j), mul_comm, Complex.mul_conj', ← Complex.ofReal_pow]
    have hterm : ∀ i ∈ SA, (R j i : ℂ) * z i = (⟪b j, a i⟫_ℂ * ⟪a i, φ⟫_ℂ) / ⟪b j, ψ⟫_ℂ :=
      fun i hi ↦ by
        have hai : ⟪a i, ψ⟫_ℂ ≠ 0 := ha_ne i hi
        dsimp only [R, z]; rw [Complex.ofReal_div, hkd_real, kdDist_rankOne, hnorm_eq]
        field_simp [hai, hbj, hψbj]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    have hinner : ∑ i ∈ SA, ⟪b j, a i⟫_ℂ * ⟪a i, φ⟫_ℂ = ⟪b j, φ⟫_ℂ := by
      conv_rhs => rw [hφ_A, inner_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_right, mul_comm]
    rw [hinner]
  obtain ⟨i₀, hi₀, hi₀_max⟩ := Finset.exists_max_image SA (fun i ↦ ‖z i‖) hSA_ne
  let M : ℝ := ‖z i₀‖
  have hw_le : ∀ j ∈ SB, ‖w j‖ ≤ M := fun j hj ↦ by
    rw [hw_eq j hj]
    calc
      ‖∑ i ∈ SA, (R j i : ℂ) * z i‖
          ≤ ∑ i ∈ SA, ‖(R j i : ℂ) * z i‖ := norm_sum_le _ _
      _ = ∑ i ∈ SA, R j i * ‖z i‖ := Finset.sum_congr rfl fun i hi ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hR_pos j hj i hi).le]
      _ ≤ ∑ i ∈ SA, R j i * M := Finset.sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_left (hi₀_max i hi) (hR_pos j hj i hi).le
      _ = (∑ i ∈ SA, R j i) * M := (Finset.sum_mul _ _ _).symm
      _ = M := by rw [hR_sum j hj, one_mul]
  have hM_sq : M ^ 2 = ∑ j ∈ SB, P i₀ j * (star (z i₀) * w j).re := by
    have h1 : ((M ^ 2 : ℝ) : ℂ) = star (z i₀) * z i₀ := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow]
    have hmul : star (z i₀) * z i₀ = ∑ j ∈ SB, (P i₀ j : ℂ) * (star (z i₀) * w j) := by
      conv_lhs => rhs; rw [hz_eq i₀ hi₀]
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : (star (z i₀) * z i₀).re = ∑ j ∈ SB, P i₀ j * (star (z i₀) * w j).re := by
      rw [hmul, Complex.re_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Complex.re_ofReal_mul _ _
    rw [← h2, ← h1, Complex.ofReal_re]
  have hdiff_zero : ∑ j ∈ SB, P i₀ j * (M ^ 2 - (star (z i₀) * w j).re) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hP_sum i₀ hi₀, one_mul, hM_sq,
      sub_self]
  have hre_le : ∀ j ∈ SB, (star (z i₀) * w j).re ≤ M ^ 2 := fun j hj ↦ by
    calc
      (star (z i₀) * w j).re ≤ ‖star (z i₀) * w j‖ := Complex.re_le_norm _
      _ = M * ‖w j‖ := by rw [norm_mul, norm_star]
      _ ≤ M * M := mul_le_mul_of_nonneg_left (hw_le j hj) (norm_nonneg _)
      _ = M ^ 2 := (sq M).symm
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦
    mul_nonneg (hP_pos i₀ hi₀ j hj).le (sub_nonneg.mpr (hre_le j hj))).mp hdiff_zero
  have hw_eq_z : ∀ j ∈ SB, w j = z i₀ := fun j hj ↦ by
    have hre_eq : (star (z i₀) * w j).re = M ^ 2 :=
      (sub_eq_zero.mp ((mul_eq_zero.mp (hterm_zero j hj)).resolve_left
        (hP_pos i₀ hi₀ j hj).ne')).symm
    have hns : Complex.normSq (w j - z i₀) =
        Complex.normSq (w j) + Complex.normSq (z i₀) - 2 * (star (z i₀) * w j).re := by
      rw [Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, RCLike.star_def, Complex.mul_re,
        Complex.conj_re, Complex.conj_im]
      ring
    have hle0 : Complex.normSq (w j - z i₀) ≤ 0 := by
      rw [hns, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hre_eq]
      nlinarith [sq_le_sq' (by linarith [norm_nonneg (w j), norm_nonneg (z i₀)]) (hw_le j hj)]
    exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp
      (le_antisymm hle0 (Complex.normSq_nonneg _)))
  have hφ_eq : φ = z i₀ • ψ := by
    apply b.repr.injective; ext j
    rw [b.repr_apply_apply, map_smul, PiLp.smul_apply, smul_eq_mul, b.repr_apply_apply]
    by_cases hj : j ∈ SB
    · rw [← hw_eq_z j hj]; dsimp only [w]
      exact (div_mul_cancel₀ _ (hb_ne j hj)).symm
    · have hjψ : ⟪b j, ψ⟫_ℂ = 0 := by simpa [SB, b.repr_apply_apply] using hj
      rw [hB_zero j hj, hjψ, mul_zero]
  rw [hφ_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton ψ))

/-- **Pure-state support uncertainty upper bound**: if `0 < minOverlap a b`
and `ψ` is a unit vector whose rank-one projector `rankOne ℂ ψ ψ` is KD-positive with respect to
`(a, b)`, then `supportUncertaintyVec a b ψ ≤ Fintype.card ι + 1`. -/
theorem supportUncertaintyVec_le_card_add_one_of_pureKDPositive [Nonempty ι]
    {a b : OrthonormalBasis ι ℂ H} (hm : 0 < minOverlap a b) {ψ : H}
    (hψ : ‖ψ‖ = 1) (hkd : IsKDPositive a b (rankOne ℂ ψ ψ : H →ₗ[ℂ] H)) :
    supportUncertaintyVec a b ψ ≤ Fintype.card ι + 1 := by
  classical
  have : FiniteDimensional ℂ H := Module.Finite.of_basis a.toBasis
  have hψ_ne : ψ ≠ 0 := norm_ne_zero_iff.mp (hψ ▸ one_ne_zero)
  let SA : Finset ι := Finset.univ.filter fun i ↦ a.repr ψ i ≠ 0
  let SB : Finset ι := Finset.univ.filter fun j ↦ b.repr ψ j ≠ 0
  let WA : Submodule ℂ H := Submodule.span ℂ ((fun i ↦ a i) '' (SA : Set ι))
  let WB : Submodule ℂ H := Submodule.span ℂ ((fun j ↦ b j) '' (SB : Set ι))
  have hdimA : Module.finrank ℂ WA = a.supportCard ψ := by
    rw [OrthonormalBasis.supportCard_def]; exact finrank_span_basis_image a SA
  have hdimB : Module.finrank ℂ WB = b.supportCard ψ := by
    rw [OrthonormalBasis.supportCard_def]; exact finrank_span_basis_image b SB
  have hinf_le : WA ⊓ WB ≤ Submodule.span ℂ {ψ} := fun φ hφ ↦
    mem_span_singleton_of_mem_inf_pureKDPositive hm hψ_ne hkd hφ.1 hφ.2
  have hdim_inf : Module.finrank ℂ ↥(WA ⊓ WB) ≤ 1 :=
    (Submodule.finrank_mono hinf_le).trans (finrank_span_singleton hψ_ne).le
  have hdim_sup : Module.finrank ℂ ↥(WA ⊔ WB) ≤ Fintype.card ι :=
    (Submodule.finrank_le _).trans_eq (Module.finrank_eq_card_basis a.toBasis)
  have hdim_eq := Submodule.finrank_sup_add_finrank_inf_eq WA WB
  rw [supportUncertaintyVec_def, ← hdimA, ← hdimB, ← hdim_eq]
  exact Nat.add_le_add hdim_sup hdim_inf

/-- Set-membership formulation of `supportUncertaintyVec_le_card_add_one_of_pureKDPositive` for
`(rankOne ℂ ψ ψ : H →ₗ[ℂ] H) ∈ pureKDPositiveSet a b`. -/
theorem supportUncertaintyVec_le_card_add_one_of_mem_pureKDPositiveSet [Nonempty ι]
    {a b : OrthonormalBasis ι ℂ H} (hm : 0 < minOverlap a b) {ψ : H}
    (hψ : (rankOne ℂ ψ ψ : H →ₗ[ℂ] H) ∈ pureKDPositiveSet a b) :
    supportUncertaintyVec a b ψ ≤ Fintype.card ι + 1 := by
  have : FiniteDimensional ℂ H := Module.Finite.of_basis a.toBasis
  obtain ⟨φ, hφ, hEq, hkd⟩ := (mem_pureKDPositiveSet_iff a b _).mp hψ
  have htr : ((‖ψ‖ : ℝ) : ℂ) ^ 2 = 1 := by
    rw [← QuantumInformation.trace_rankOne_self_eq_norm_sq ψ, hEq,
      QuantumInformation.trace_rankOne_self_eq_norm_sq φ, hφ, Complex.ofReal_one, one_pow]
  have hsq : ‖ψ‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa [← Complex.ofReal_pow] using htr)
  have hnorm : ‖ψ‖ = 1 := (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg ψ])
  exact supportUncertaintyVec_le_card_add_one_of_pureKDPositive hm hnorm hkd

/-- **Pure-state support uncertainty lower bound under complete incompatibility**: if
`CompletelyIncompatible a b` and `ψ ≠ 0`, then
`Fintype.card ι + 1 ≤ supportUncertaintyVec a b ψ`. -/
theorem card_add_one_le_supportUncertaintyVec_of_completelyIncompatible [Nonempty ι]
    {a b : OrthonormalBasis ι ℂ H} (hci : CompletelyIncompatible a b) {ψ : H} (hψ : ψ ≠ 0) :
    Fintype.card ι + 1 ≤ supportUncertaintyVec a b ψ := by
  classical
  let _ := ‹Nonempty ι›
  by_contra hlt
  push Not at hlt
  let SA : Finset ι := Finset.univ.filter fun i ↦ a.repr ψ i ≠ 0
  let SB : Finset ι := Finset.univ.filter fun j ↦ b.repr ψ j ≠ 0
  have hle_compl : SA.card ≤ SBᶜ.card := by
    have hc : SB.card + SBᶜ.card = Fintype.card ι := Finset.card_add_card_compl SB
    have hsum : SA.card + SB.card ≤ Fintype.card ι := by
      simpa [supportUncertaintyVec_def, OrthonormalBasis.supportCard_def, SA, SB] using
        Nat.lt_succ_iff.mp hlt
    omega
  obtain ⟨R', hR'_sub, hR'_card⟩ := Finset.exists_subset_card_eq hle_compl
  let k : ℕ := SA.card
  let eA : Fin k ≃ SA := (Fintype.equivFinOfCardEq (Fintype.card_coe SA)).symm
  let eR : Fin k ≃ R' :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe R').trans hR'_card)).symm
  let c : Fin k ↪ ι := ⟨fun u ↦ (eA u).1, fun _ _ hEq ↦ eA.injective (Subtype.ext hEq)⟩
  let r : Fin k ↪ ι := ⟨fun u ↦ (eR u).1, fun _ _ hEq ↦ eR.injective (Subtype.ext hEq)⟩
  let x : Fin k → ℂ := fun v ↦ ⟪a (c v), ψ⟫_ℂ
  have hmulVec : (((a.transitionMatrix b).submatrix c r)ᴴ).mulVec x = 0 := by
    ext u
    have hsum : ∑ v : Fin k, ((a.transitionMatrix b).submatrix c r)ᴴ u v * x v =
        ⟪b (r u), ψ⟫_ℂ := by
      have hbij : ∑ v : Fin k, ⟪b (r u), a (c v)⟫_ℂ * ⟪a (c v), ψ⟫_ℂ =
          ∑ i ∈ SA, ⟪b (r u), a i⟫_ℂ * ⟪a i, ψ⟫_ℂ :=
        Finset.sum_bij (fun v _ ↦ c v) (fun v _ ↦ (eA v).2)
          (fun _ _ _ _ h ↦ c.injective h)
          (fun i hi ↦ ⟨eA.symm ⟨i, hi⟩, Finset.mem_univ _,
            congrArg Subtype.val (eA.apply_symm_apply ⟨i, hi⟩)⟩)
          (fun _ _ ↦ rfl)
      have hfull : ∑ i ∈ SA, ⟪b (r u), a i⟫_ℂ * ⟪a i, ψ⟫_ℂ =
          ∑ i : ι, ⟪b (r u), a i⟫_ℂ * ⟪a i, ψ⟫_ℂ :=
        Finset.sum_subset (Finset.subset_univ SA) fun i _ hi ↦ by
          have hi0 : ⟪a i, ψ⟫_ℂ = 0 := by simpa [SA, a.repr_apply_apply] using hi
          rw [hi0, mul_zero]
      calc
        ∑ v : Fin k, ((a.transitionMatrix b).submatrix c r)ᴴ u v * x v
            = ∑ v : Fin k, ⟪b (r u), a (c v)⟫_ℂ * ⟪a (c v), ψ⟫_ℂ := by
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              rw [Matrix.conjTranspose_apply, Matrix.submatrix_apply,
                OrthonormalBasis.transitionMatrix_apply, RCLike.star_def, inner_conj_symm]
        _ = ∑ i ∈ SA, ⟪b (r u), a i⟫_ℂ * ⟪a i, ψ⟫_ℂ := hbij
        _ = ∑ i : ι, ⟪b (r u), a i⟫_ℂ * ⟪a i, ψ⟫_ℂ := hfull
        _ = ⟪b (r u), ψ⟫_ℂ := a.sum_inner_mul_inner (b (r u)) ψ
    have hbj0 : ⟪b (r u), ψ⟫_ℂ = 0 := by
      have hnot : r u ∉ SB := Finset.mem_compl.mp (hR'_sub (eR u).2)
      simpa [SB, b.repr_apply_apply] using hnot
    rw [Matrix.mulVec, dotProduct, hsum, hbj0, Pi.zero_apply]
  have hdet_ne : (((a.transitionMatrix b).submatrix c r)ᴴ).det ≠ 0 := by
    rw [Matrix.det_conjTranspose, ne_eq, star_eq_zero]
    exact hci.submatrix_det_ne_zero c r
  have hx0 : x = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet_ne hmulVec
  have hSA_empty : SA = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro i hi
    have h0 := congrFun hx0 (eA.symm ⟨i, hi⟩)
    change ⟪a (eA (eA.symm ⟨i, hi⟩)).1, ψ⟫_ℂ = 0 at h0
    rw [Equiv.apply_symm_apply] at h0
    have hne : ⟪a i, ψ⟫_ℂ ≠ 0 := by simpa [SA, a.repr_apply_apply] using hi
    exact hne h0
  have hcard0 : a.supportCard ψ = 0 := by
    rw [OrthonormalBasis.supportCard_def]; simp [SA, hSA_empty]
  exact hψ ((a.supportCard_eq_zero_iff ψ).mp hcard0)

/-- **Pure-state support uncertainty equality**: for completely incompatible bases `(a, b)`, every
unit vector `ψ` whose rank-one projector is KD-positive saturates
`supportUncertaintyVec a b ψ = Fintype.card ι + 1`. -/
theorem supportUncertaintyVec_eq_card_add_one_of_completelyIncompatible_of_pureKDPositive
    [Nonempty ι] {a b : OrthonormalBasis ι ℂ H} (hci : CompletelyIncompatible a b) {ψ : H}
    (hψ : ‖ψ‖ = 1) (hkd : IsKDPositive a b (rankOne ℂ ψ ψ : H →ₗ[ℂ] H)) :
    supportUncertaintyVec a b ψ = Fintype.card ι + 1 :=
  le_antisymm
    (supportUncertaintyVec_le_card_add_one_of_pureKDPositive
      (minOverlap_pos_of_completelyIncompatible hci) hψ hkd)
    (card_add_one_le_supportUncertaintyVec_of_completelyIncompatible hci
      (norm_ne_zero_iff.mp (hψ ▸ one_ne_zero)))

end PureSupportUncertainty

/-! ### 2. Mixed-State Failure of Naive `supportUncertaintyOp` (`lem:uncsuppfail`) -/
section MixedOpFailure

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]

private lemma sum_rankOne_eq_one (b : OrthonormalBasis ι ℂ H) :
    ∑ i : ι, (rankOne ℂ (b i) (b i) : H →ₗ[ℂ] H) = 1 := by
  ext x
  simp only [LinearMap.sum_apply, ContinuousLinearMap.coe_coe, rankOne_apply, one_apply_eq_self]
  exact b.sum_repr' x

private lemma inner_sum_smul_rankOne (u : ι → H) (c : ι → ℝ) (x : H) :
    ⟪x, (∑ k : ι, c k • (rankOne ℂ (u k) (u k) : H →ₗ[ℂ] H)) x⟫_ℂ =
      ((∑ k : ι, c k * ‖⟪x, u k⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, ← Complex.coe_smul, inner_sum,
    inner_smul_right, inner_rankOne_self, norm_inner_symm, Complex.ofReal_sum, Complex.ofReal_mul]

/-- Maximally mixed state failure (`L409`): for `[Nonempty ι]`, the maximally mixed state
`((Fintype.card ι : ℂ)⁻¹ • (1 : H →ₗ[ℂ] H))` lies in `convexHull ℝ (basisProjSetA a ∪
basisProjSetB b)` and in `convexHull ℝ (pureKDPositiveSet a b)`, yet has naive support
uncertainty `2 * Fintype.card ι`. -/
theorem maximallyMixed_supportUncertaintyOp_eq_two_mul_card [Nonempty ι]
    (a b : OrthonormalBasis ι ℂ H) :
    ((Fintype.card ι : ℂ)⁻¹ • (1 : H →ₗ[ℂ] H)) ∈
        convexHull ℝ (basisProjSetA a ∪ basisProjSetB b) ∧
      ((Fintype.card ι : ℂ)⁻¹ • (1 : H →ₗ[ℂ] H)) ∈ convexHull ℝ (pureKDPositiveSet a b) ∧
      supportUncertaintyOp a b ((Fintype.card ι : ℂ)⁻¹ • (1 : H →ₗ[ℂ] H)) =
        2 * Fintype.card ι := by
  classical
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne_c : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let w : ι → ℝ := fun _ ↦ (Fintype.card ι : ℝ)⁻¹
  have hw1 : ∑ i : ι, w i = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hcard_pos.ne'
  have hcomb : ∑ i : ι, w i • (rankOne ℂ (a i) (a i) : H →ₗ[ℂ] H) =
      ((Fintype.card ι : ℂ)⁻¹ • (1 : H →ₗ[ℂ] H)) := by
    rw [← Finset.smul_sum, sum_rankOne_eq_one a, ← Complex.coe_smul]; simp
  have hmemA : ((Fintype.card ι : ℂ)⁻¹ • (1 : H →ₗ[ℂ] H)) ∈
      convexHull ℝ (basisProjSetA a ∪ basisProjSetB b) := by
    rw [← hcomb]
    exact (convex_convexHull ℝ _).sum_mem (fun _ _ ↦ by dsimp [w]; positivity) hw1
      fun i _ ↦ subset_convexHull ℝ _ (Or.inl ((mem_basisProjSetA_iff a _).mpr ⟨i, rfl⟩))
  have hmemP : ((Fintype.card ι : ℂ)⁻¹ • (1 : H →ₗ[ℂ] H)) ∈
      convexHull ℝ (pureKDPositiveSet a b) :=
    convexHull_mono (basisProj_union_subset_pureKDPositiveSet a b) hmemA
  have hsuppA : supportCardA a ((Fintype.card ι : ℂ)⁻¹ • (1 : H →ₗ[ℂ] H)) = Fintype.card ι := by
    rw [supportCardA_def]; simp [inner_smul_right, a.norm_eq_one, hcard_ne_c]
  have hsuppB : supportCardB b ((Fintype.card ι : ℂ)⁻¹ • (1 : H →ₗ[ℂ] H)) = Fintype.card ι := by
    rw [supportCardB_def]; simp [inner_smul_right, b.norm_eq_one, hcard_ne_c]
  refine ⟨hmemA, hmemP, ?_⟩
  rw [supportUncertaintyOp_def, hsuppA, hsuppB, two_mul]

/-- Mixed-basis support uncertainty saturation (`\label{lem:uncsuppfail}` (i)): if
`0 < minOverlap a b` and `ρ` is a nonnegative combination of `a`- and `b`-basis projectors with at
least one nonzero coefficient in each basis, then `supportUncertaintyOp a b ρ = 2 * Fintype.card ι`.
-/
theorem supportUncertaintyOp_eq_two_mul_card_of_pos_mix [Nonempty ι]
    {a b : OrthonormalBasis ι ℂ H} (hm : 0 < minOverlap a b)
    {lam mu : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) (hmu : ∀ j, 0 ≤ mu j)
    (hne : ∃ i₀ j₀, lam i₀ ≠ 0 ∧ mu j₀ ≠ 0) {ρ : H →ₗ[ℂ] H}
    (hρ : ρ = ∑ i : ι, lam i • (rankOne ℂ (a i) (a i) : H →ₗ[ℂ] H) +
      ∑ j : ι, mu j • (rankOne ℂ (b j) (b j) : H →ₗ[ℂ] H)) :
    supportUncertaintyOp a b ρ = 2 * Fintype.card ι := by
  classical
  obtain ⟨i₀, j₀, hi₀, hj₀⟩ := hne
  have hcross : ∀ i j, ⟪a i, b j⟫_ℂ ≠ 0 := (minOverlap_pos_iff a b).mp hm
  have ha_ne : ∀ i : ι, ⟪a i, ρ (a i)⟫_ℂ ≠ 0 := fun i ↦ by
    intro h0
    have hre : (⟪a i, ρ (a i)⟫_ℂ).re = 0 := by rw [h0, Complex.zero_re]
    rw [hρ, LinearMap.add_apply, inner_add_right, inner_sum_smul_rankOne,
      inner_sum_smul_rankOne, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re] at hre
    have h1 : 0 ≤ ∑ k : ι, lam k * ‖⟪a i, a k⟫_ℂ‖ ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (hlam k) (sq_nonneg _)
    have h2 : mu j₀ * ‖⟪a i, b j₀⟫_ℂ‖ ^ 2 ≤ ∑ k : ι, mu k * ‖⟪a i, b k⟫_ℂ‖ ^ 2 :=
      Finset.single_le_sum (f := fun k ↦ mu k * ‖⟪a i, b k⟫_ℂ‖ ^ 2)
        (fun k _ ↦ mul_nonneg (hmu k) (sq_nonneg _)) (Finset.mem_univ j₀)
    have hpos : 0 < mu j₀ * ‖⟪a i, b j₀⟫_ℂ‖ ^ 2 :=
      mul_pos (lt_of_le_of_ne (hmu j₀) (Ne.symm hj₀))
        (sq_pos_of_pos (norm_pos_iff.mpr (hcross i j₀)))
    linarith
  have hb_ne : ∀ j : ι, ⟪b j, ρ (b j)⟫_ℂ ≠ 0 := fun j ↦ by
    intro h0
    have hre : (⟪b j, ρ (b j)⟫_ℂ).re = 0 := by rw [h0, Complex.zero_re]
    rw [hρ, LinearMap.add_apply, inner_add_right, inner_sum_smul_rankOne,
      inner_sum_smul_rankOne, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re] at hre
    have h1 : lam i₀ * ‖⟪b j, a i₀⟫_ℂ‖ ^ 2 ≤ ∑ k : ι, lam k * ‖⟪b j, a k⟫_ℂ‖ ^ 2 :=
      Finset.single_le_sum (f := fun k ↦ lam k * ‖⟪b j, a k⟫_ℂ‖ ^ 2)
        (fun k _ ↦ mul_nonneg (hlam k) (sq_nonneg _)) (Finset.mem_univ i₀)
    have h2 : 0 ≤ ∑ k : ι, mu k * ‖⟪b j, b k⟫_ℂ‖ ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (hmu k) (sq_nonneg _)
    have hba : ⟪b j, a i₀⟫_ℂ ≠ 0 := by
      rw [← inner_conj_symm, ← RCLike.star_def]; exact star_ne_zero.mpr (hcross i₀ j)
    have hpos : 0 < lam i₀ * ‖⟪b j, a i₀⟫_ℂ‖ ^ 2 :=
      mul_pos (lt_of_le_of_ne (hlam i₀) (Ne.symm hi₀)) (sq_pos_of_pos (norm_pos_iff.mpr hba))
    linarith
  rw [supportUncertaintyOp_def, supportCardA_def, supportCardB_def]
  simp [ha_ne, hb_ne, two_mul]

/-- Pure-`a`-mixture support uncertainty (`\label{lem:uncsuppfail}` (ii)): if `0 < minOverlap a b`
and `ρ = ∑ i, lam i • |a_i⟩⟨a_i|` with `0 ≤ lam i` and some `lam i₀ ≠ 0`, then
`supportUncertaintyOp a b ρ = Fintype.card ι + |{i | lam i ≠ 0}|`. -/
theorem supportUncertaintyOp_eq_card_add_support_left [Nonempty ι]
    {a b : OrthonormalBasis ι ℂ H} (hm : 0 < minOverlap a b)
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) (hne : ∃ i₀, lam i₀ ≠ 0) {ρ : H →ₗ[ℂ] H}
    (hρ : ρ = ∑ i : ι, lam i • (rankOne ℂ (a i) (a i) : H →ₗ[ℂ] H)) :
    supportUncertaintyOp a b ρ =
      Fintype.card ι + (by classical exact (Finset.univ.filter fun i ↦ lam i ≠ 0).card) := by
  classical
  obtain ⟨i₀, hi₀⟩ := hne
  have hcross : ∀ i j, ⟪a i, b j⟫_ℂ ≠ 0 := (minOverlap_pos_iff a b).mp hm
  have ha_diag : ∀ i : ι, ⟪a i, ρ (a i)⟫_ℂ = (lam i : ℂ) := fun i ↦ by
    rw [hρ, inner_sum_smul_rankOne]
    have hsum : ∑ k : ι, lam k * ‖⟪a i, a k⟫_ℂ‖ ^ 2 = lam i := by
      rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [a.inner_eq_ite, hki.symm])
        (fun h ↦ absurd (Finset.mem_univ i) h)]
      simp
    rw [hsum]
  have hb_ne : ∀ j : ι, ⟪b j, ρ (b j)⟫_ℂ ≠ 0 := fun j ↦ by
    intro h0
    have hre : (⟪b j, ρ (b j)⟫_ℂ).re = 0 := by rw [h0, Complex.zero_re]
    rw [hρ, inner_sum_smul_rankOne, Complex.ofReal_re] at hre
    have hle : lam i₀ * ‖⟪b j, a i₀⟫_ℂ‖ ^ 2 ≤ ∑ k : ι, lam k * ‖⟪b j, a k⟫_ℂ‖ ^ 2 :=
      Finset.single_le_sum (f := fun k ↦ lam k * ‖⟪b j, a k⟫_ℂ‖ ^ 2)
        (fun k _ ↦ mul_nonneg (hlam k) (sq_nonneg _)) (Finset.mem_univ i₀)
    have hba : ⟪b j, a i₀⟫_ℂ ≠ 0 := by
      rw [← inner_conj_symm, ← RCLike.star_def]; exact star_ne_zero.mpr (hcross i₀ j)
    have hpos : 0 < lam i₀ * ‖⟪b j, a i₀⟫_ℂ‖ ^ 2 :=
      mul_pos (lt_of_le_of_ne (hlam i₀) (Ne.symm hi₀)) (sq_pos_of_pos (norm_pos_iff.mpr hba))
    linarith
  have hsuppA : supportCardA a ρ = (Finset.univ.filter fun i ↦ lam i ≠ 0).card := by
    rw [supportCardA_def]; congr 1; ext i; simp [ha_diag i]
  have hsuppB : supportCardB b ρ = Fintype.card ι := by
    rw [supportCardB_def]; simp [hb_ne]
  rw [supportUncertaintyOp_def, hsuppA, hsuppB, add_comm]

/-- Unit-sum corollary of `supportUncertaintyOp_eq_card_add_support_left`. -/
theorem supportUncertaintyOp_eq_card_add_support_left_of_sum_eq_one [Nonempty ι]
    {a b : OrthonormalBasis ι ℂ H} (hm : 0 < minOverlap a b)
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1) {ρ : H →ₗ[ℂ] H}
    (hρ : ρ = ∑ i : ι, lam i • (rankOne ℂ (a i) (a i) : H →ₗ[ℂ] H)) :
    supportUncertaintyOp a b ρ =
      Fintype.card ι + (by classical exact (Finset.univ.filter fun i ↦ lam i ≠ 0).card) := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsum]; exact one_ne_zero)
  exact supportUncertaintyOp_eq_card_add_support_left hm hlam ⟨i₀, hi₀⟩ hρ

/-- Pure-`b`-mixture support uncertainty (`\label{lem:uncsuppfail}` (iii)): if `0 < minOverlap a b`
and `ρ = ∑ j, mu j • |b_j⟩⟨b_j|` with `0 ≤ mu j` and some `mu j₀ ≠ 0`, then
`supportUncertaintyOp a b ρ = Fintype.card ι + |{j | mu j ≠ 0}|`. -/
theorem supportUncertaintyOp_eq_card_add_support_right [Nonempty ι]
    {a b : OrthonormalBasis ι ℂ H} (hm : 0 < minOverlap a b)
    {mu : ι → ℝ} (hmu : ∀ j, 0 ≤ mu j) (hne : ∃ j₀, mu j₀ ≠ 0) {ρ : H →ₗ[ℂ] H}
    (hρ : ρ = ∑ j : ι, mu j • (rankOne ℂ (b j) (b j) : H →ₗ[ℂ] H)) :
    supportUncertaintyOp a b ρ =
      Fintype.card ι + (by classical exact (Finset.univ.filter fun j ↦ mu j ≠ 0).card) := by
  classical
  have hm' : 0 < minOverlap b a := (minOverlap_pos_iff b a).mpr fun j i ↦ by
    rw [← inner_conj_symm, ← RCLike.star_def]
    exact star_ne_zero.mpr ((minOverlap_pos_iff a b).mp hm i j)
  have hswap : supportUncertaintyOp a b ρ = supportUncertaintyOp b a ρ := by
    rw [supportUncertaintyOp_def, supportUncertaintyOp_def, add_comm]
    congr 1 <;> [rw [supportCardB_def, supportCardA_def]; rw [supportCardA_def, supportCardB_def]]
  rw [hswap]
  exact supportUncertaintyOp_eq_card_add_support_left hm' hmu hne hρ

/-- Unit-sum corollary of `supportUncertaintyOp_eq_card_add_support_right`. -/
theorem supportUncertaintyOp_eq_card_add_support_right_of_sum_eq_one [Nonempty ι]
    {a b : OrthonormalBasis ι ℂ H} (hm : 0 < minOverlap a b)
    {mu : ι → ℝ} (hmu : ∀ j, 0 ≤ mu j) (hsum : ∑ j, mu j = 1) {ρ : H →ₗ[ℂ] H}
    (hρ : ρ = ∑ j : ι, mu j • (rankOne ℂ (b j) (b j) : H →ₗ[ℂ] H)) :
    supportUncertaintyOp a b ρ =
      Fintype.card ι + (by classical exact (Finset.univ.filter fun j ↦ mu j ≠ 0).card) := by
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsum]; exact one_ne_zero)
  exact supportUncertaintyOp_eq_card_add_support_right hm hmu ⟨j₀, hj₀⟩ hρ

private lemma exists_nonneg_weight_convexHull_range {κ E : Type*} [Fintype κ] [AddCommGroup E]
    [Module ℝ E] {v : κ → E} {y : E} (hy : y ∈ convexHull ℝ (Set.range v)) :
    ∃ c : κ → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧ ∑ i, c i • v i = y := by
  classical
  rw [convexHull_range_eq_exists_affineCombination (R := ℝ) (v := v)] at hy
  obtain ⟨s, w, hw0, hw1, rfl⟩ := hy
  refine ⟨fun i ↦ if i ∈ s then w i else 0,
    fun i ↦ by dsimp; split_ifs with hi; exacts [hw0 i hi, le_rfl], ?_, ?_⟩
  · rw [← Finset.sum_subset (Finset.subset_univ s) (fun _ _ hi ↦ by simp [hi])]
    simpa [Finset.sum_ite_of_true fun _ hi ↦ hi] using hw1
  · dsimp only
    rw [← Finset.sum_subset (Finset.subset_univ s) (fun _ _ hi ↦ by simp [hi]),
      s.affineCombination_eq_linear_combination _ _ hw1]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]

private lemma mem_intrinsicInterior_convexHull_range_iff {κ E : Type*} [Fintype κ] [Nonempty κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {v : κ → E} {x : E} :
    x ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range v)) ↔
      ∃ w : κ → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i = x := by
  classical
  set K := convexHull ℝ (Set.range v)
  refine ⟨fun hx ↦ ?_, fun ⟨w, hw_pos, hw_sum, hw_eq⟩ ↦ ?_⟩
  · have hray : ∀ j : κ, ∃ t : ℝ, 0 < t ∧ x + t • (x - v j) ∈ K := fun j ↦ by
      have hv_dir : x - v j ∈ (affineSpan ℝ K).direction := by
        rw [direction_affineSpan, ← vsub_eq_sub]
        exact vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hx)
          (subset_convexHull ℝ (Set.range v) ⟨j, rfl⟩)
      obtain ⟨t, htK, ht_pos⟩ :=
        (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hx hv_dir).filter_mono
          nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
      exact ⟨t, Set.mem_Ioi.mp ht_pos, htK⟩
    choose t ht_pos ht_mem using hray
    choose c hc_nn hc_sum hc_comb using fun j ↦ exists_nonneg_weight_convexHull_range (ht_mem j)
    let a : κ → κ → ℝ := fun j i ↦
      (1 / (1 + t j)) * c j i + if i = j then t j / (1 + t j) else 0
    have ha_nn : ∀ j i, 0 ≤ a j i := fun j i ↦ by
      have := ht_pos j; have := hc_nn j i; dsimp only [a]; split_ifs <;> positivity
    have ha_diag : ∀ j, 0 < a j j := fun j ↦ by
      have hden : 0 < 1 + t j := by linarith [ht_pos j]
      have : 0 ≤ (1 / (1 + t j)) * c j j := by have := hc_nn j j; positivity
      have : 0 < t j / (1 + t j) := div_pos (ht_pos j) hden
      simp only [a, ↓reduceIte]; linarith
    have ha_sum : ∀ j, ∑ i, a j i = 1 := fun j ↦ by
      have hden : 1 + t j ≠ 0 := by linarith [ht_pos j]
      simp only [a, Finset.sum_add_distrib, ← Finset.mul_sum, hc_sum j, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      field_simp [hden]
    have ha_comb : ∀ j, ∑ i, a j i • v i = x := fun j ↦ by
      have hden : (1 + t j : ℝ) ≠ 0 := by linarith [ht_pos j]
      calc
        ∑ i, a j i • v i = (1 / (1 + t j)) • (∑ i, c j i • v i) + (t j / (1 + t j)) • v j := by
          simp only [a, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, ite_smul,
            zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        _ = (1 / (1 + t j)) • (x + t j • (x - v j)) + (t j / (1 + t j)) • v j := by rw [hc_comb j]
        _ = (1 / (1 + t j) + (1 / (1 + t j)) * t j) • x +
              (t j / (1 + t j) - (1 / (1 + t j)) * t j) • v j := by
            simp only [smul_add, smul_sub, smul_smul, add_smul, sub_smul]; abel
        _ = x := by
            rw [show t j / (1 + t j) - 1 / (1 + t j) * t j = 0 by ring, zero_smul, add_zero,
              show 1 / (1 + t j) + 1 / (1 + t j) * t j = 1 by field_simp [hden], one_smul]
    let N : ℝ := (Fintype.card κ : ℝ)
    have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
    refine ⟨fun i ↦ N⁻¹ * ∑ j, a j i, fun i ↦ ?_, ?_, ?_⟩
    · exact mul_pos (inv_pos.mpr hN) (lt_of_lt_of_le (ha_diag i)
        (Finset.single_le_sum (fun j _ ↦ ha_nn j i) (Finset.mem_univ i)))
    · simp only [← Finset.mul_sum]; rw [Finset.sum_comm]; simp [ha_sum, N]
    · simp only [mul_smul, ← Finset.smul_sum]; simp_rw [Finset.sum_smul]; rw [Finset.sum_comm]
      simp only [ha_comb, Finset.sum_const, Finset.card_univ]
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hN.ne', one_smul]
  · obtain ⟨i₀⟩ := ‹Nonempty κ›
    have hKne : K.Nonempty := ⟨v i₀, subset_convexHull ℝ (Set.range v) ⟨i₀, rfl⟩⟩
    obtain ⟨p₀, hp₀_int⟩ := hKne.intrinsicInterior (convex_convexHull ℝ (Set.range v))
    obtain ⟨c, hc_nn, hc_sum, hc_comb⟩ :=
      exists_nonneg_weight_convexHull_range (intrinsicInterior_subset hp₀_int)
    have hc_le : ∀ i, c i ≤ 1 := fun i ↦
      hc_sum ▸ Finset.single_le_sum (fun j _ ↦ hc_nn j) (Finset.mem_univ i)
    let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty w
    have hδ : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hw_pos i
    let s : ℝ := min (1 / 2) (δ / 2)
    have hs_pos : 0 < s := lt_min (by norm_num) (half_pos hδ)
    have hs_lt_one : s < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have h1s_pos : 0 < 1 - s := sub_pos.mpr hs_lt_one
    let w' : κ → ℝ := fun i ↦ (w i - s * c i) / (1 - s)
    have hw'_nn : ∀ i, 0 ≤ w' i := fun i ↦ by
      refine div_nonneg (sub_nonneg.mpr ?_) h1s_pos.le
      calc
        s * c i ≤ s * 1 := mul_le_mul_of_nonneg_left (hc_le i) hs_pos.le
        _ = s := mul_one s
        _ ≤ δ / 2 := min_le_right _ _
        _ ≤ δ := half_le_self hδ.le
        _ ≤ w i := Finset.inf'_le w (Finset.mem_univ i)
    have hw'_sum : ∑ i, w' i = 1 := by
      simp only [w', ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hw_sum, hc_sum,
        mul_one]
      exact div_self h1s_pos.ne'
    let y : E := ∑ i, w' i • v i
    have hyK : y ∈ K := by
      dsimp only [K]; rw [convexHull_range_eq_exists_affineCombination (R := ℝ) (v := v)]
      exact ⟨Finset.univ, w', fun i _ ↦ hw'_nn i, hw'_sum,
        Finset.univ.affineCombination_eq_linear_combination _ _ hw'_sum⟩
    have hx_seg : x ∈ openSegment ℝ p₀ y := by
      refine ⟨s, 1 - s, hs_pos, h1s_pos, by ring, ?_⟩
      rw [← hc_comb, ← hw_eq]; dsimp only [y]
      simp only [Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← add_smul]; congr 1; dsimp only [w']; field_simp [h1s_pos.ne']; ring
    have hconv := convex_convexHull ℝ (Set.range v)
    exact hconv.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      hp₀_int (subset_intrinsicClosure hyK) hx_seg

/-- Intrinsic interior characterization (`L436–441`): `X` lies in the intrinsic interior of
`convexHull ℝ (basisProjHermSetA a ∪ basisProjHermSetB a b)` if and only if `X` is a convex
combination of `outerSelf (a.repr (a k))` and `outerSelf (a.repr (b k))` with either all `a`-weights
nonzero or all `b`-weights nonzero. -/
theorem mem_intrinsicInterior_convProjHerm_iff (a b : OrthonormalBasis ι ℂ H)
    (X : HermFrobenius ι) :
    X ∈ intrinsicInterior ℝ (convexHull ℝ (basisProjHermSetA a ∪ basisProjHermSetB a b)) ↔
      ∃ lam mu : ι → ℝ,
        (∀ k, 0 ≤ lam k) ∧ (∀ k, 0 ≤ mu k) ∧ ∑ k, lam k + ∑ k, mu k = 1 ∧
          X = ∑ k, lam k • HermFrobenius.outerSelf (a.repr (a k)) +
            ∑ k, mu k • HermFrobenius.outerSelf (a.repr (b k)) ∧
          ((∀ i, lam i ≠ 0) ∨ (∀ j, mu j ≠ 0)) := by
  classical
  have : FiniteDimensional ℂ H := Module.Finite.of_basis a.toBasis
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · have hset : basisProjHermSetA a ∪ basisProjHermSetB a b = ∅ := by
      ext Y; simp only [Set.mem_union, mem_basisProjHermSetA_iff, mem_basisProjHermSetB_iff,
        Set.mem_empty_iff_false, iff_false, not_or, not_exists]
      exact ⟨fun i ↦ (IsEmpty.false i).elim, fun j ↦ (IsEmpty.false j).elim⟩
    rw [hset, convexHull_empty, intrinsicInterior_empty]
    simp only [Set.mem_empty_iff_false, false_iff, not_exists, not_and]
    intro lam mu _ _ hsum; simp at hsum
  · let v : ι ⊕ ι → HermFrobenius ι :=
      Sum.elim (fun i ↦ HermFrobenius.outerSelf (a.repr (a i)))
        (fun j ↦ HermFrobenius.outerSelf (a.repr (b j)))
    have hrange : basisProjHermSetA a ∪ basisProjHermSetB a b = Set.range v := by
      ext Y
      simp only [Set.mem_union, mem_basisProjHermSetA_iff, mem_basisProjHermSetB_iff, Set.mem_range,
        Sum.exists, v, Sum.elim_inl, Sum.elim_inr, eq_comm]
    rw [hrange, mem_intrinsicInterior_convexHull_range_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨w, hw_pos, hw_sum, hw_eq⟩
      refine ⟨fun i ↦ w (Sum.inl i), fun j ↦ w (Sum.inr j), fun i ↦ (hw_pos _).le,
        fun j ↦ (hw_pos _).le, ?_, ?_, Or.inl fun i ↦ (hw_pos _).ne'⟩
      · rwa [Fintype.sum_sum_type] at hw_sum
      · rw [← hw_eq, Fintype.sum_sum_type]; rfl
    · rintro ⟨lam, mu, hlam, hmu, hsum, rfl, hpos⟩
      have hsum_id : ∑ i : ι, HermFrobenius.outerSelf (a.repr (a i)) =
          ∑ j : ι, HermFrobenius.outerSelf (a.repr (b j)) := by
        apply HermFrobenius.toLinearMap_injective a
        simp only [map_sum, HermFrobenius.toLinearMap_outerSelf_repr,
          sum_rankOne_eq_one a, sum_rankOne_eq_one b]
      rcases hpos with hlam_ne | hmu_ne
      · let δ : ℝ := (1 / 2) * Finset.univ.inf' Finset.univ_nonempty lam
        have hlam_pos : ∀ i, 0 < lam i := fun i ↦ lt_of_le_of_ne (hlam i) (Ne.symm (hlam_ne i))
        have hδ : 0 < δ := mul_pos (by norm_num)
          ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hlam_pos i)
        let w : ι ⊕ ι → ℝ := Sum.elim (fun i ↦ lam i - δ) (fun j ↦ mu j + δ)
        refine ⟨w, ?_, ?_, ?_⟩
        · rintro (i | j)
          · have hle : δ ≤ (1 / 2) * lam i :=
              mul_le_mul_of_nonneg_left (Finset.inf'_le lam (Finset.mem_univ i)) (by norm_num)
            dsimp only [w, Sum.elim_inl]; linarith [hlam_pos i]
          · dsimp only [w, Sum.elim_inr]; linarith [hmu j, hδ]
        · rw [Fintype.sum_sum_type]
          simp only [w, Sum.elim_inl, Sum.elim_inr, Finset.sum_sub_distrib, Finset.sum_add_distrib,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          linarith
        · rw [Fintype.sum_sum_type]
          simp only [w, v, Sum.elim_inl, Sum.elim_inr, sub_smul, add_smul, Finset.sum_sub_distrib,
            Finset.sum_add_distrib, ← Finset.smul_sum, hsum_id]
          abel
      · let δ : ℝ := (1 / 2) * Finset.univ.inf' Finset.univ_nonempty mu
        have hmu_pos : ∀ j, 0 < mu j := fun j ↦ lt_of_le_of_ne (hmu j) (Ne.symm (hmu_ne j))
        have hδ : 0 < δ := mul_pos (by norm_num)
          ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hmu_pos j)
        let w : ι ⊕ ι → ℝ := Sum.elim (fun i ↦ lam i + δ) (fun j ↦ mu j - δ)
        refine ⟨w, ?_, ?_, ?_⟩
        · rintro (i | j)
          · dsimp only [w, Sum.elim_inl]; linarith [hlam i, hδ]
          · have hle : δ ≤ (1 / 2) * mu j :=
              mul_le_mul_of_nonneg_left (Finset.inf'_le mu (Finset.mem_univ j)) (by norm_num)
            dsimp only [w, Sum.elim_inr]; linarith [hmu_pos j]
        · rw [Fintype.sum_sum_type]
          simp only [w, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          linarith
        · rw [Fintype.sum_sum_type]
          simp only [w, v, Sum.elim_inl, Sum.elim_inr, add_smul, sub_smul, Finset.sum_add_distrib,
            Finset.sum_sub_distrib, ← Finset.smul_sum, hsum_id]
          abel

/-- Intrinsic-interior naive support uncertainty saturation (`L440`): if `0 < minOverlap a b`
and `X` lies in the intrinsic interior of
`convexHull ℝ (basisProjHermSetA a ∪ basisProjHermSetB a b)`, then
`supportUncertaintyOp a b (HermFrobenius.toLinearMap a X) = 2 * Fintype.card ι`. -/
theorem supportUncertaintyOp_eq_two_mul_card_of_mem_intrinsicInterior [Nonempty ι]
    {a b : OrthonormalBasis ι ℂ H} (hm : 0 < minOverlap a b) {X : HermFrobenius ι}
    (hX : X ∈ intrinsicInterior ℝ (convexHull ℝ (basisProjHermSetA a ∪ basisProjHermSetB a b))) :
    supportUncertaintyOp a b (HermFrobenius.toLinearMap a X) = 2 * Fintype.card ι := by
  classical
  obtain ⟨lam, mu, hlam, hmu, -, hXeq, hpos⟩ := (mem_intrinsicInterior_convProjHerm_iff a b X).mp hX
  have hmap : HermFrobenius.toLinearMap a X =
      ∑ k : ι, lam k • (rankOne ℂ (a k) (a k) : H →ₗ[ℂ] H) +
        ∑ k : ι, mu k • (rankOne ℂ (b k) (b k) : H →ₗ[ℂ] H) := by
    rw [hXeq]; simp only [map_add, map_sum, map_smul, HermFrobenius.toLinearMap_outerSelf_repr]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rcases hpos with hlam_ne | hmu_ne
  · by_cases hmu_ex : ∃ j₀, mu j₀ ≠ 0
    · obtain ⟨j₀, hj₀⟩ := hmu_ex
      exact supportUncertaintyOp_eq_two_mul_card_of_pos_mix hm hlam hmu ⟨i₀, j₀, hlam_ne i₀, hj₀⟩
        hmap
    · push Not at hmu_ex
      have hmapA : HermFrobenius.toLinearMap a X =
          ∑ k : ι, lam k • (rankOne ℂ (a k) (a k) : H →ₗ[ℂ] H) := by
        rw [hmap]; simp [hmu_ex]
      rw [supportUncertaintyOp_eq_card_add_support_left hm hlam ⟨i₀, hlam_ne i₀⟩ hmapA,
        Finset.filter_true_of_mem (fun i _ ↦ hlam_ne i), Finset.card_univ, two_mul]
  · by_cases hlam_ex : ∃ i₁, lam i₁ ≠ 0
    · obtain ⟨i₁, hi₁⟩ := hlam_ex
      exact supportUncertaintyOp_eq_two_mul_card_of_pos_mix hm hlam hmu ⟨i₁, i₀, hi₁, hmu_ne i₀⟩
        hmap
    · push Not at hlam_ex
      have hmapB : HermFrobenius.toLinearMap a X =
          ∑ k : ι, mu k • (rankOne ℂ (b k) (b k) : H →ₗ[ℂ] H) := by
        rw [hmap]; simp [hlam_ex]
      rw [supportUncertaintyOp_eq_card_add_support_right hm hmu ⟨i₀, hmu_ne i₀⟩ hmapB,
        Finset.filter_true_of_mem (fun j _ ↦ hmu_ne j), Finset.card_univ, two_mul]

end MixedOpFailure

/-! ### 3. Support Uncertainty Convex Roof (`s:suppuncmixed`, `thm:Gen1`, `eq:question2`) -/
section SupportUncertaintyRoof

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]

private def diagExpectHerm (a : OrthonormalBasis ι ℂ H) (u : H) : HermFrobenius ι →ₗ[ℝ] ℂ where
  toFun X := ⟪u, HermFrobenius.toLinearMap a X u⟫_ℂ
  map_add' X Y := by rw [map_add, LinearMap.add_apply, inner_add_right]
  map_smul' r X := by
    rw [map_smul, LinearMap.smul_apply, ← Complex.coe_smul, inner_smul_right, RingHom.id_apply,
      Complex.real_smul]

/-- Lower semicontinuity of `X ↦ (supportUncertaintyOp a b (HermFrobenius.toLinearMap a X) : ℝ)`
on `Matrix.HermFrobenius ι`. -/
theorem lowerSemicontinuous_supportUncertaintyOpHerm (a b : OrthonormalBasis ι ℂ H) :
    LowerSemicontinuous fun X : HermFrobenius ι ↦
      (supportUncertaintyOp a b (HermFrobenius.toLinearMap a X) : ℝ) := by
  classical
  let lscVec : (ι → H) → HermFrobenius ι → ℝ := fun u X ↦
    ∑ i : ι, Set.indicator {Y : HermFrobenius ι | diagExpectHerm a (u i) Y ≠ 0} (fun _ ↦ (1 : ℝ)) X
  have hlscVec : ∀ u : ι → H, LowerSemicontinuous (lscVec u) := fun u ↦
    lowerSemicontinuous_sum fun i _ ↦ by
      have hcont := (diagExpectHerm a (u i)).continuous_of_finiteDimensional
      exact (isOpen_ne.preimage hcont).lowerSemicontinuous_indicator zero_le_one
  have hA : (fun X : HermFrobenius ι ↦ (supportCardA a (HermFrobenius.toLinearMap a X) : ℝ)) =
      lscVec a := by
    ext X; rw [supportCardA_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ((if diagExpectHerm a (a i) X ≠ 0 then (1 : ℕ) else 0 : ℕ) : ℝ) = _
    by_cases h : diagExpectHerm a (a i) X ≠ 0 <;> simp [h]
  have hB : (fun X : HermFrobenius ι ↦ (supportCardB b (HermFrobenius.toLinearMap a X) : ℝ)) =
      lscVec b := by
    ext X; rw [supportCardB_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ((if diagExpectHerm a (b j) X ≠ 0 then (1 : ℕ) else 0 : ℕ) : ℝ) = _
    by_cases h : diagExpectHerm a (b j) X ≠ 0 <;> simp [h]
  have hsum : (fun X : HermFrobenius ι ↦
      (supportUncertaintyOp a b (HermFrobenius.toLinearMap a X) : ℝ)) =
      fun X ↦ lscVec a X + lscVec b X := by
    ext X; simp only [supportUncertaintyOp_def, Nat.cast_add, ← hA, ← hB]
  rw [hsum]; exact (hlscVec a).add (hlscVec b)

/-- Carathéodory pure-state attainment (`L463`): every density operator `ρ` admits a finite
pure-state convex decomposition achieving `supportUncertaintyRoof a b ρ`. -/
theorem exists_optimal_pureComb_supportUncertaintyRoof (a b : OrthonormalBasis ι ℂ H)
    {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ) :
    ∃ (n : ℕ) (w : Fin (n + 1) → ℝ) (φ : Fin (n + 1) → H),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, ‖φ i‖ = 1) ∧
        ∑ i, w i • (rankOne ℂ (φ i) (φ i) : H →ₗ[ℂ] H) = ρ ∧
        ∑ i, w i * (supportUncertaintyVec a b (φ i) : ℝ) = supportUncertaintyRoof a b ρ := by
  have : FiniteDimensional ℂ H := Module.Finite.of_basis a.toBasis
  obtain ⟨X, hX, rfl⟩ :=
    (HermFrobenius.isDensityOperator_iff_exists_mem_densityStateSet a ρ).mp hρ
  obtain ⟨w, p, hw0, hw1, hp_ext, hcomb, hval⟩ :=
    Convex.exists_optimal_convexComb_convexEnvelopeOf
      (HermFrobenius.convexHull_extremePoints_densityStateSet ι)
      (HermFrobenius.isCompact_extremePoints_densityStateSet ι)
      ((lowerSemicontinuous_supportUncertaintyOpHerm a b).lowerSemicontinuousOn _) hX
  have hp_pure : ∀ i, ∃ v : EuclideanSpace ℂ ι, ‖v‖ = 1 ∧ p i = HermFrobenius.outerSelf v := by
    intro i
    obtain ⟨v, hv, hpEq⟩ := by
      simpa [HermFrobenius.extremePoints_densityStateSet] using hp_ext i
    exact ⟨v, by simpa [Metric.mem_sphere, dist_zero_right] using hv, hpEq.symm⟩
  choose v hv hpeq using hp_pure
  let φ : Fin (Module.finrank ℝ (HermFrobenius ι) + 1) → H := fun i ↦ a.repr.symm (v i)
  have hφ_norm : ∀ i, ‖φ i‖ = 1 := fun i ↦ by simpa [φ] using hv i
  have hmap_p : ∀ i, HermFrobenius.toLinearMap a (p i) =
      (rankOne ℂ (φ i) (φ i) : H →ₗ[ℂ] H) := fun i ↦ by
    rw [hpeq i, HermFrobenius.toLinearMap_outerSelf]
  refine ⟨Module.finrank ℝ (HermFrobenius ι), w, φ, hw0, hw1, hφ_norm, ?_, ?_⟩
  · have hcomb_map := congrArg (HermFrobenius.toLinearMap a) hcomb
    rw [map_sum] at hcomb_map; simpa only [map_smul, hmap_p] using hcomb_map
  · rw [supportUncertaintyRoof_toLinearMap a b hX, ← hval]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hmap_p i, supportUncertaintyOp_rankOne]

/-- `supportUncertaintyRoof a b` is convex on `{ρ : H →ₗ[ℂ] H | IsDensityOperator ρ}`. -/
theorem convexOn_supportUncertaintyRoof (a b : OrthonormalBasis ι ℂ H) :
    ConvexOn ℝ {ρ : H →ₗ[ℂ] H | IsDensityOperator ρ} (supportUncertaintyRoof a b) := by
  have : FiniteDimensional ℂ H := Module.Finite.of_basis a.toBasis
  have hconv := Convex.convexOn_convexEnvelopeOf
    (S := ({σ : H →ₗ[ℂ] H | IsDensityOperator σ}).extremePoints ℝ)
    (f := fun σ ↦ (supportUncertaintyOp a b σ : ℝ))
    ⟨0, by rintro _ ⟨σ, -, rfl⟩; exact Nat.cast_nonneg _⟩
  rw [HermFrobenius.convexHull_extremePoints_setOf_isDensityOperator H] at hconv
  rwa [show supportUncertaintyRoof a b =
    Convex.convexEnvelopeOf (({σ : H →ₗ[ℂ] H | IsDensityOperator σ}).extremePoints ℝ)
      (fun σ ↦ (supportUncertaintyOp a b σ : ℝ)) from funext (supportUncertaintyRoof_def a b)]

/-- **Mixed-state support uncertainty upper bound** (`\label{thm:Gen1}` Part 1): if
`0 < minOverlap a b` and `ρ ∈ convexHull ℝ (pureKDPositiveSet a b)`, then
`supportUncertaintyRoof a b ρ ≤ Fintype.card ι + 1`. -/
theorem supportUncertaintyRoof_le_card_add_one_of_mem_conv_pureKDPositiveSet [Nonempty ι]
    {a b : OrthonormalBasis ι ℂ H} (hm : 0 < minOverlap a b) {ρ : H →ₗ[ℂ] H}
    (hρ : ρ ∈ convexHull ℝ (pureKDPositiveSet a b)) :
    supportUncertaintyRoof a b ρ ≤ Fintype.card ι + 1 := by
  classical
  have : FiniteDimensional ℂ H := Module.Finite.of_basis a.toBasis
  rw [convexHull_eq_union_convexHull_finite_subsets] at hρ
  obtain ⟨t, hts, hρt⟩ := by simpa only [Set.mem_iUnion, exists_prop] using hρ
  obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.mp hρt
  have hb : BddBelow ((fun σ ↦ (supportUncertaintyOp a b σ : ℝ)) ''
      (({σ : H →ₗ[ℂ] H | IsDensityOperator σ}).extremePoints ℝ)) :=
    ⟨0, by rintro _ ⟨σ, -, rfl⟩; exact Nat.cast_nonneg _⟩
  have ht_ext : ∀ σ ∈ t, σ ∈ ({σ : H →ₗ[ℂ] H | IsDensityOperator σ}).extremePoints ℝ := by
    intro σ hσ
    obtain ⟨ψ, hψ, rfl, -⟩ := (mem_pureKDPositiveSet_iff a b σ).mp (hts (Finset.mem_coe.mpr hσ))
    rw [HermFrobenius.extremePoints_setOf_isDensityOperator H]
    exact ⟨ψ, by simpa [Metric.mem_sphere, dist_zero_right] using hψ, rfl⟩
  have hle_sum : supportUncertaintyRoof a b (∑ σ ∈ t, w σ • σ) ≤
      ∑ σ ∈ t, w σ * (supportUncertaintyOp a b σ : ℝ) := by
    rw [supportUncertaintyRoof_def]
    exact Convex.convexEnvelopeOf_le_sum_of_convexComb hb hw0 hw1 ht_ext
  refine hle_sum.trans ?_
  calc
    ∑ σ ∈ t, w σ * (supportUncertaintyOp a b σ : ℝ)
        ≤ ∑ σ ∈ t, w σ * ((Fintype.card ι : ℝ) + 1) := by
          refine Finset.sum_le_sum fun σ hσ ↦ mul_le_mul_of_nonneg_left ?_ (hw0 σ hσ)
          obtain ⟨ψ, hψ, rfl, hkd⟩ := (mem_pureKDPositiveSet_iff a b σ).mp
            (hts (Finset.mem_coe.mpr hσ))
          rw [supportUncertaintyOp_rankOne]
          exact_mod_cast supportUncertaintyVec_le_card_add_one_of_pureKDPositive hm hψ hkd
    _ = (∑ σ ∈ t, w σ) * ((Fintype.card ι : ℝ) + 1) := (Finset.sum_mul _ _ _).symm
    _ = Fintype.card ι + 1 := by rw [hw1, one_mul]

private lemma nonempty_of_isDensityOperator (a : OrthonormalBasis ι ℂ H) {ρ : H →ₗ[ℂ] H}
    (hρ : IsDensityOperator ρ) : Nonempty ι := by
  by_contra h; rw [not_nonempty_iff] at h
  have htr : LinearMap.trace ℂ H ρ = 0 := by
    rw [LinearMap.trace_eq_sum_inner ρ a, Finset.univ_eq_empty, Finset.sum_empty]
  exact zero_ne_one (htr.symm.trans hρ.trace_eq_one)

/-- **Mixed-state support uncertainty lower bound under complete incompatibility**
(`\label{thm:Gen1}` Part 2): if `CompletelyIncompatible a b` and `IsDensityOperator ρ`, then
`Fintype.card ι + 1 ≤ supportUncertaintyRoof a b ρ`. -/
theorem card_add_one_le_supportUncertaintyRoof_of_completelyIncompatible
    {a b : OrthonormalBasis ι ℂ H} (hci : CompletelyIncompatible a b)
    {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ) :
    Fintype.card ι + 1 ≤ supportUncertaintyRoof a b ρ := by
  have : FiniteDimensional ℂ H := Module.Finite.of_basis a.toBasis
  let _ : Nonempty ι := nonempty_of_isDensityOperator a hρ
  have hρ_hull : ρ ∈ convexHull ℝ (({σ : H →ₗ[ℂ] H | IsDensityOperator σ}).extremePoints ℝ) := by
    rw [HermFrobenius.convexHull_extremePoints_setOf_isDensityOperator H]; exact hρ
  have hconst : Convex.IsConvexMinorantOf
      (({σ : H →ₗ[ℂ] H | IsDensityOperator σ}).extremePoints ℝ)
      (fun σ ↦ (supportUncertaintyOp a b σ : ℝ)) (fun _ ↦ (Fintype.card ι : ℝ) + 1) := by
    refine Convex.IsConvexMinorantOf.const fun σ hσ ↦ ?_
    rw [HermFrobenius.extremePoints_setOf_isDensityOperator H] at hσ
    obtain ⟨ψ, hψ, rfl⟩ := hσ
    have hψ_ne : ψ ≠ 0 := by
      rw [Metric.mem_sphere, dist_zero_right] at hψ
      exact norm_ne_zero_iff.mp (hψ ▸ one_ne_zero)
    rw [supportUncertaintyOp_rankOne]
    exact_mod_cast card_add_one_le_supportUncertaintyVec_of_completelyIncompatible hci hψ_ne
  rw [supportUncertaintyRoof_def]
  exact Convex.le_convexEnvelopeOf_of_mem hconst hρ_hull

/-- **Exact characterization on mixtures of pure KD-positive states under complete
incompatibility** (`\label{thm:Gen1}` Part 2): if `CompletelyIncompatible a b` and
`ρ ∈ convexHull ℝ (pureKDPositiveSet a b)`, then
`supportUncertaintyRoof a b ρ = Fintype.card ι + 1`. -/
theorem
    supportUncertaintyRoof_eq_card_add_one_of_completelyIncompatible_of_mem_conv_pureKDPositiveSet
    {a b : OrthonormalBasis ι ℂ H} (hci : CompletelyIncompatible a b)
    {ρ : H →ₗ[ℂ] H} (hρ : ρ ∈ convexHull ℝ (pureKDPositiveSet a b)) :
    supportUncertaintyRoof a b ρ = Fintype.card ι + 1 := by
  have : FiniteDimensional ℂ H := Module.Finite.of_basis a.toBasis
  have hρ_dens : IsDensityOperator ρ := kdPositiveSet_subset_densityOperator a b
    ((convexHull_basisProj_subset_convexHull_pureKDPositiveSet_subset_kdPositiveSet a b).2 hρ)
  let _ : Nonempty ι := nonempty_of_isDensityOperator a hρ_dens
  exact le_antisymm
    (supportUncertaintyRoof_le_card_add_one_of_mem_conv_pureKDPositiveSet
      (minOverlap_pos_of_completelyIncompatible hci) hρ)
    (card_add_one_le_supportUncertaintyRoof_of_completelyIncompatible hci hρ_dens)

/-- **Generic truth of `\label{eq:question2}`** (`L503`): for every dimension `2 ≤ d`, there exists
an open, dense, `TauCeti.haarProb`-`1` set `S ⊆ Matrix.unitaryGroup (Fin d) ℂ` such that for every
`U ∈ S` and every KD-positive state `ρ ∈ kdPositiveSet (EuclideanSpace.basisFun (Fin d) ℂ)
(unitaryBasis U)`, `supportUncertaintyRoof (EuclideanSpace.basisFun (Fin d) ℂ) (unitaryBasis U) ρ ≤
d + 1`. -/
theorem generic_unitary_kdPositiveSet_supportUncertaintyRoof_le (d : ℕ) (hd : 2 ≤ d) :
    ∃ S : Set (Matrix.unitaryGroup (Fin d) ℂ),
      IsOpen S ∧ Dense S ∧ TauCeti.haarProb (Matrix.unitaryGroup (Fin d) ℂ) S = 1 ∧
      ∀ U ∈ S, ∀ ρ ∈ kdPositiveSet (EuclideanSpace.basisFun (Fin d) ℂ) (unitaryBasis U),
        supportUncertaintyRoof (EuclideanSpace.basisFun (Fin d) ℂ) (unitaryBasis U) ρ ≤ d + 1 := by
  let _ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨S, hopen, hdense, hprob, hS⟩ := simpleGeom_generic_unitary d hd
  refine ⟨S, hopen, hdense, hprob, fun U hU ρ hρ ↦ ?_⟩
  obtain ⟨hm, hAUB, -, hkd⟩ := hS U hU
  have hmem : ρ ∈ convexHull ℝ (pureKDPositiveSet (EuclideanSpace.basisFun (Fin d) ℂ)
      (unitaryBasis U)) := by rwa [← hAUB, ← hkd]
  simpa using supportUncertaintyRoof_le_card_add_one_of_mem_conv_pureKDPositiveSet hm hmem

/-- **Minimizer set characterization** (`L774`): when `[Nonempty ι]` and
`CompletelyIncompatible a b`, the set of density operators minimizing `supportUncertaintyRoof a b`
at `Fintype.card ι + 1` equals the convex hull of the minimal-uncertainty pure states
`rankOne ℂ ψ ψ` with `‖ψ‖ = 1` and `supportUncertaintyVec a b ψ = Fintype.card ι + 1`. -/
theorem minimizers_supportUncertaintyRoof_eq_convexHull [Nonempty ι]
    {a b : OrthonormalBasis ι ℂ H} (hci : CompletelyIncompatible a b) :
    {ρ : H →ₗ[ℂ] H | IsDensityOperator ρ ∧ supportUncertaintyRoof a b ρ = Fintype.card ι + 1} =
      convexHull ℝ {ρ : H →ₗ[ℂ] H | ∃ ψ : H, ‖ψ‖ = 1 ∧
        ρ = (rankOne ℂ ψ ψ : H →ₗ[ℂ] H) ∧ supportUncertaintyVec a b ψ = Fintype.card ι + 1} := by
  have : FiniteDimensional ℂ H := Module.Finite.of_basis a.toBasis
  let s : HermFrobenius ι → ℝ := fun Y ↦
    (supportUncertaintyOp a b (HermFrobenius.toLinearMap a Y) : ℝ)
  have hm : ∀ Y ∈ (HermFrobenius.densityStateSet ι).extremePoints ℝ,
      (Fintype.card ι : ℝ) + 1 ≤ s Y := fun Y hY ↦ by
    rw [HermFrobenius.extremePoints_densityStateSet] at hY
    obtain ⟨v, hv, rfl⟩ := hY; rw [Metric.mem_sphere, dist_zero_right] at hv
    let ψ : H := a.repr.symm v
    have hψ_ne : ψ ≠ 0 := norm_ne_zero_iff.mp (by simp [ψ, hv])
    dsimp only [s]; rw [HermFrobenius.toLinearMap_outerSelf, supportUncertaintyOp_rankOne]
    exact_mod_cast card_add_one_le_supportUncertaintyVec_of_completelyIncompatible hci hψ_ne
  have hmin := Convex.minimizers_convexEnvelopeOf_eq_convexHull
    (HermFrobenius.convexHull_extremePoints_densityStateSet ι)
    (HermFrobenius.isCompact_extremePoints_densityStateSet ι)
    ((lowerSemicontinuous_supportUncertaintyOpHerm a b).lowerSemicontinuousOn _) hm
  have himg := congrArg (fun S : Set (HermFrobenius ι) ↦ HermFrobenius.toLinearMap a '' S) hmin
  have hlhs : HermFrobenius.toLinearMap a ''
      {X ∈ HermFrobenius.densityStateSet ι |
        Convex.convexEnvelopeOf ((HermFrobenius.densityStateSet ι).extremePoints ℝ) s X =
          (Fintype.card ι : ℝ) + 1} =
      {ρ : H →ₗ[ℂ] H |
        IsDensityOperator ρ ∧ supportUncertaintyRoof a b ρ = Fintype.card ι + 1} := by
    ext ρ; refine ⟨?_, ?_⟩
    · rintro ⟨X, ⟨hX, hval⟩, rfl⟩
      exact ⟨(HermFrobenius.isDensityOperator_toLinearMap_iff a X).mpr hX, by
        rwa [supportUncertaintyRoof_toLinearMap a b hX]⟩
    · rintro ⟨hρ, hval⟩
      obtain ⟨X, hX, rfl⟩ :=
        (HermFrobenius.isDensityOperator_iff_exists_mem_densityStateSet a ρ).mp hρ
      exact ⟨X, ⟨hX, by rwa [← supportUncertaintyRoof_toLinearMap a b hX]⟩, rfl⟩
  have hrhs_set : HermFrobenius.toLinearMap a ''
      {Y ∈ (HermFrobenius.densityStateSet ι).extremePoints ℝ | s Y = (Fintype.card ι : ℝ) + 1} =
      {ρ : H →ₗ[ℂ] H | ∃ ψ : H, ‖ψ‖ = 1 ∧ ρ = (rankOne ℂ ψ ψ : H →ₗ[ℂ] H) ∧
        supportUncertaintyVec a b ψ = Fintype.card ι + 1} := by
    ext ρ; refine ⟨?_, ?_⟩
    · rintro ⟨Y, ⟨hY_ext, hY_val⟩, rfl⟩
      rw [HermFrobenius.extremePoints_densityStateSet] at hY_ext
      obtain ⟨v, hv, rfl⟩ := hY_ext; rw [Metric.mem_sphere, dist_zero_right] at hv
      let ψ : H := a.repr.symm v
      refine ⟨ψ, by simpa [ψ] using hv, HermFrobenius.toLinearMap_outerSelf a v, ?_⟩
      dsimp only [s] at hY_val
      rw [HermFrobenius.toLinearMap_outerSelf, supportUncertaintyOp_rankOne] at hY_val
      exact_mod_cast hY_val
    · rintro ⟨ψ, hψ, rfl, hsupp⟩
      refine ⟨HermFrobenius.outerSelf (a.repr ψ), ⟨?_, ?_⟩,
        HermFrobenius.toLinearMap_outerSelf_repr a ψ⟩
      · rw [HermFrobenius.extremePoints_densityStateSet]
        exact ⟨a.repr ψ, by simpa [Metric.mem_sphere, dist_zero_right] using hψ, rfl⟩
      · dsimp only [s]; rw [HermFrobenius.toLinearMap_outerSelf_repr, supportUncertaintyOp_rankOne]
        exact_mod_cast hsupp
  rw [hlhs, LinearMap.image_convexHull, hrhs_set] at himg; exact himg

end SupportUncertaintyRoof

end Papers.arxiv_2407_04558
