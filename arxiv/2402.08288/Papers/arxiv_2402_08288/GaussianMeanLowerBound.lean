module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Abdalla, Shahar Mendelson,
   "Covariance estimation with direction dependence accuracy", arXiv:2402.08288,
   https://arxiv.org/abs/2402.08288, DOI: https://doi.org/10.1007/s00440-025-01376-7. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.08288/README.md.
-/

public import Papers.arxiv_2402_08288.Defs
public import Papers.arxiv_2402_08288.DirectionLowerBound
public import Papers.arxiv_2402_08288.GaussianMeanAux
public import Papers.arxiv_2402_08288.LowerBoundMinimax

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Papers.arxiv_2402_08288.Spectral
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Gaussian Mean, Mixed-Term, and Direction-Dependent Main Lower Bounds

Formalizes Theorem `thm:second_main_result` (`main.tex:235-253`) of Abdalla & Mendelson
(`arXiv:2402.08288`), and re-exports the Gaussian mean and mixed-term lower bounds from
`GaussianMeanGeneral` (`main.tex:450-484`, `1482-1512`) and `DirectionLowerBound`
(`main.tex:493-589`):

* `lower_bound_gaussian_mean_general_norm`, `lower_bound_gaussian_mean_ball`: Theorem
  `lemma:lower_bound_gaussianwidth_general_norm` and Corollary
  `cor:lower_bound_gaussianwidth_general_norm` (via `GaussianMeanGeneral`).
* `lower_bound_mixed_term`: Theorem `prop_lowerbound_mixedterm` (via `DirectionLowerBound`).
* `tailEigenSum_succ_le_trace_proj_cov`: Ky Fan / variational trace domination
  `∑_{i > dim E} λ_i(S) ≤ Tr(P_{E^⊥} S P_{E^⊥}ᵀ)`.
* `lower_bound_direction_dependent`, `lower_bound_direction_dependent_tailEigenSum`: repaired
  direction-dependent lower bounds in both the projected-trace and tail-eigenvalue-sum forms.
* `lower_bound_strong_term_nonvacuous`, `lower_bound_direction_dependent_nonvacuous`:
  standing-hypothesis non-vacuity witnesses on concrete `2 × 2` diagonal covariance matrices.
-/

@[expose] public section

namespace Papers.arxiv_2402_08288

open MeasureTheory ProbabilityTheory Matrix Set
open scoped RealInnerProductSpace BigOperators

private lemma quadForm_diagonal_single {d : ℕ} (f : Fin d → ℝ) (i : Fin d) :
    quadForm (Matrix.diagonal f) (EuclideanSpace.single i 1) = f i := by
  rw [quadForm_def, EuclideanSpace.inner_single_left]
  simp only [conj_trivial, one_mul]
  change ∑ j : Fin d, Matrix.diagonal f i j *
    (PiLp.single 2 i (1 : ℝ) : EuclideanSpace ℝ (Fin d)).ofLp j = f i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma orthProjMatrix_add_orthogonal {d : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    orthProjMatrix E + orthProjMatrix Eᗮ = 1 := by
  apply (Matrix.toEuclideanCLM (𝕜 := ℝ)).injective
  change Matrix.toEuclideanCLM (𝕜 := ℝ) (orthProjMatrix E + orthProjMatrix Eᗮ) =
    Matrix.toEuclideanCLM (𝕜 := ℝ) 1
  rw [map_add, map_one, toEuclideanCLM_orthProjMatrix, toEuclideanCLM_orthProjMatrix]
  apply ContinuousLinearMap.ext
  intro x
  exact E.starProjection_add_starProjection_orthogonal x

private lemma orthProjMatrix_mul_orthogonal {d : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    orthProjMatrix E * orthProjMatrix Eᗮ = 0 := by
  apply (Matrix.toEuclideanCLM (𝕜 := ℝ)).injective
  change Matrix.toEuclideanCLM (𝕜 := ℝ) (orthProjMatrix E * orthProjMatrix Eᗮ) =
    Matrix.toEuclideanCLM (𝕜 := ℝ) 0
  rw [map_mul, map_zero, toEuclideanCLM_orthProjMatrix, toEuclideanCLM_orthProjMatrix]
  apply ContinuousLinearMap.ext
  intro x
  change E.starProjection (Eᗮ.starProjection x) = 0
  exact (Submodule.starProjection_apply_eq_zero_iff E).mpr (Eᗮ.starProjection_apply_mem x)

private lemma orthogonal_mul_orthProjMatrix {d : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    orthProjMatrix Eᗮ * orthProjMatrix E = 0 := by
  apply (Matrix.toEuclideanCLM (𝕜 := ℝ)).injective
  change Matrix.toEuclideanCLM (𝕜 := ℝ) (orthProjMatrix Eᗮ * orthProjMatrix E) =
    Matrix.toEuclideanCLM (𝕜 := ℝ) 0
  rw [map_mul, map_zero, toEuclideanCLM_orthProjMatrix, toEuclideanCLM_orthProjMatrix]
  apply ContinuousLinearMap.ext
  intro x
  change Eᗮ.starProjection (E.starProjection x) = 0
  exact (Submodule.starProjection_apply_eq_zero_iff Eᗮ).mpr
    ((Submodule.orthogonal_orthogonal E).ge (E.starProjection_apply_mem x))

private lemma trace_eq_sum_inner_basis {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) :
    M.trace = ∑ i : Fin d, ⟪b i, M.toEuclideanLin (b i)⟫ := by
  have htr : M.trace = LinearMap.trace ℝ _ M.toEuclideanLin := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
  rw [htr, LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    b.repr_apply_apply, OrthonormalBasis.coe_toBasis]

/-- Ky Fan / variational tail-eigenvalue domination by projected covariance trace: for any
positive semi-definite matrix `S` and subspace `E ⊆ ℝ^d` of dimension `r = finrank ℝ E`,
`∑_{i > r} λ_i(S) ≤ Tr(P_{E^⊥} S P_{E^⊥}ᵀ)`. -/
theorem tailEigenSum_succ_le_trace_proj_cov {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    tailEigenSum S (Module.finrank ℝ E + 1) ≤
      (orthProjMatrix Eᗮ * S * (orthProjMatrix Eᗮ)ᵀ).trace := by
  set P_E : Matrix (Fin d) (Fin d) ℝ := orthProjMatrix E
  set P_Ep : Matrix (Fin d) (Fin d) ℝ := orthProjMatrix Eᗮ
  have hPE_t : P_Eᵀ = P_E := orthProjMatrix_isHermitian E
  have hPEp_t : P_Epᵀ = P_Ep := orthProjMatrix_isHermitian Eᗮ
  have htr_split : S.trace = (P_E * S * P_Eᵀ).trace + (P_Ep * S * P_Epᵀ).trace := by
    have hS_eq : S = (P_E + P_Ep) * S * (P_E + P_Ep) := by
      rw [orthProjMatrix_add_orthogonal E, Matrix.one_mul, Matrix.mul_one]
    have hexp : (P_E + P_Ep) * S * (P_E + P_Ep) =
        P_E * S * P_E + P_E * S * P_Ep + P_Ep * S * P_E + P_Ep * S * P_Ep := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
      abel
    have hcross1 : (P_E * S * P_Ep).trace = 0 := by
      calc (P_E * S * P_Ep).trace = (P_Ep * (P_E * S)).trace := Matrix.trace_mul_comm _ _
        _ = ((P_Ep * P_E) * S).trace := by rw [← Matrix.mul_assoc]
        _ = 0 := by rw [orthogonal_mul_orthProjMatrix E, Matrix.zero_mul, Matrix.trace_zero]
    have hcross2 : (P_Ep * S * P_E).trace = 0 := by
      calc (P_Ep * S * P_E).trace = (P_E * (P_Ep * S)).trace := Matrix.trace_mul_comm _ _
        _ = ((P_E * P_Ep) * S).trace := by rw [← Matrix.mul_assoc]
        _ = 0 := by rw [orthProjMatrix_mul_orthogonal E, Matrix.zero_mul, Matrix.trace_zero]
    calc S.trace = ((P_E + P_Ep) * S * (P_E + P_Ep)).trace := by rw [← hS_eq]
      _ = (P_E * S * P_E + P_E * S * P_Ep + P_Ep * S * P_E + P_Ep * S * P_Ep).trace := by
          rw [hexp]
      _ = (P_E * S * P_E).trace + (P_E * S * P_Ep).trace + (P_Ep * S * P_E).trace +
            (P_Ep * S * P_Ep).trace := by simp only [Matrix.trace_add]
      _ = (P_E * S * P_Eᵀ).trace + (P_Ep * S * P_Epᵀ).trace := by
          rw [hcross1, hcross2, hPE_t, hPEp_t]; ring
  set r : ℕ := Module.finrank ℝ E
  by_cases hr0 : r = 0
  · rw [hr0, zero_add, tailEigenSum_one hS.isHermitian]
    have hE_bot : E = ⊥ := Submodule.finrank_eq_zero.mp hr0
    have hPE_zero : P_E = 0 := by
      apply (Matrix.toEuclideanCLM (𝕜 := ℝ)).injective
      change Matrix.toEuclideanCLM (𝕜 := ℝ) (orthProjMatrix E) = Matrix.toEuclideanCLM (𝕜 := ℝ) 0
      rw [toEuclideanCLM_orthProjMatrix, map_zero]
      apply ContinuousLinearMap.ext
      intro x
      simp [hE_bot]
    rw [hPE_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero, zero_add] at htr_split
    exact htr_split.le
  · have hr_pos : 1 ≤ r := by omega
    have hr_le_d : r ≤ d := by
      calc r = Module.finrank ℝ E := rfl
        _ ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.finrank_le E
        _ = d := finrank_euclideanSpace_fin
    let b := eigenBasisSorted hS
    let bE : OrthonormalBasis (Fin r) ℝ E :=
      (stdOrthonormalBasis ℝ E).reindex (Fintype.equivOfCardEq (by simp [Fintype.card_fin, r]))
    let f : Fin r → EuclideanSpace ℝ (Fin d) := fun j ↦ (bE j : EuclideanSpace ℝ (Fin d))
    have hf_orth : Orthonormal ℝ f := by
      rw [orthonormal_iff_ite]
      intro j₁ j₂
      change ⟪bE j₁, bE j₂⟫ = if j₁ = j₂ then 1 else 0
      by_cases h12 : j₁ = j₂
      · subst h12; simp [bE.orthonormal.1 j₁]
      · simp [h12, bE.orthonormal.2 h12]
    have hf_mem : ∀ j : Fin r, f j ∈ E := fun j ↦ (bE j).2
    have hproj_exp : ∀ x : EuclideanSpace ℝ (Fin d),
        E.starProjection x = ∑ j : Fin r, ⟪f j, x⟫ • f j := by
      intro x
      let y : E := ⟨E.starProjection x, E.starProjection_apply_mem x⟩
      have hy_repr : y = ∑ j : Fin r, ⟪bE j, y⟫ • bE j := by
        have h := (bE.sum_repr y).symm
        simpa only [OrthonormalBasis.repr_apply_apply] using h
      have hcoe : (y : EuclideanSpace ℝ (Fin d)) =
          ∑ j : Fin r, ⟪bE j, y⟫ • (bE j : EuclideanSpace ℝ (Fin d)) := by
        conv_lhs => rw [hy_repr]
        simp only [Submodule.coe_sum, SetLike.val_smul]
      change (y : EuclideanSpace ℝ (Fin d)) = _
      rw [hcoe]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hin : ⟪bE j, y⟫ = ⟪f j, x⟫ := by
        change ⟪f j, E.starProjection x⟫ = ⟪f j, x⟫
        calc ⟪f j, E.starProjection x⟫
            = ⟪E.starProjection (f j), x⟫ := (E.starProjection_isSymmetric (f j) x).symm
          _ = ⟪f j, x⟫ := by rw [Submodule.starProjection_eq_self_iff.mpr (hf_mem j)]
      rw [hin]
    have htr_PE_sum_f : (P_E * S * P_Eᵀ).trace = ∑ j : Fin r, quadForm S (f j) := by
      rw [trace_eq_sum_inner_basis (P_E * S * P_Eᵀ) b]
      have hterm : ∀ i : Fin d,
          ⟪b i, (P_E * S * P_Eᵀ).toEuclideanLin (b i)⟫ =
            quadForm S (E.starProjection (b i)) := by
        intro i
        have h := Matrix.inner_toEuclideanLin_toEuclideanLin P_E S (b i)
        rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
        rw [hPE_t, orthProjMatrix_toEuclideanLin] at h
        rw [hPE_t, quadForm_def, ← h]
      simp_rw [hterm, hproj_exp]
      have hexp_i : ∀ i : Fin d,
          quadForm S (∑ j : Fin r, ⟪f j, b i⟫ • f j) =
            ∑ j₁ : Fin r, ∑ j₂ : Fin r,
              ⟪f j₁, b i⟫ * ⟪f j₂, b i⟫ * ⟪f j₁, S.toEuclideanLin (f j₂)⟫ := by
        intro i
        rw [quadForm_def, map_sum, sum_inner]
        refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
        rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial]
        ring
      simp_rw [hexp_i]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [Finset.sum_comm]
      have hinner_j : ∀ j₂ : Fin r,
          (∑ i : Fin d, ⟪f j₁, b i⟫ * ⟪f j₂, b i⟫ * ⟪f j₁, S.toEuclideanLin (f j₂)⟫) =
            if j₁ = j₂ then quadForm S (f j₁) else 0 := by
        intro j₂
        rw [← Finset.sum_mul]
        have hp : ∑ i : Fin d, ⟪f j₁, b i⟫ * ⟪f j₂, b i⟫ = ⟪f j₁, f j₂⟫ := by
          have := b.sum_inner_mul_inner (f j₁) (f j₂)
          simpa only [real_inner_comm (b _) (f j₂)] using this
        rw [hp, (orthonormal_iff_ite.mp hf_orth) j₁ j₂]
        split_ifs with h12
        · subst h12; simp [quadForm_def]
        · simp
      simp [hinner_j]
    let c : Fin d → ℝ := fun i ↦ ∑ j : Fin r, ⟪b i, f j⟫ ^ 2
    have hquad_fj : ∀ j : Fin r,
        quadForm S (f j) = ∑ i : Fin d, orderedEigenvalue S (i.1 + 1) * ⟪b i, f j⟫ ^ 2 := by
      intro j
      have hrepr : f j = ∑ i : Fin d, ⟪b i, f j⟫ • b i := by
        have h := (b.sum_repr (f j)).symm
        simpa only [OrthonormalBasis.repr_apply_apply] using h
      conv_lhs => rw [quadForm_def, hrepr]
      rw [map_sum, sum_inner]
      refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      rw [inner_sum]
      have hdiag : (∑ i₂ : Fin d, ⟪⟪b i₁, f j⟫ • b i₁, S.toEuclideanLin (⟪b i₂, f j⟫ • b i₂)⟫) =
          orderedEigenvalue S (i₁.1 + 1) * ⟪b i₁, f j⟫ ^ 2 := by
        rw [Finset.sum_eq_single i₁]
        · rw [map_smul, eigenBasisSorted_apply hS i₁, smul_smul, inner_smul_left,
            inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq, b.orthonormal.1 i₁,
            one_pow, mul_one]
          ring
        · intro i₂ _ hne
          rw [map_smul, eigenBasisSorted_apply hS i₂, smul_smul, inner_smul_left,
            inner_smul_right, conj_trivial, b.orthonormal.2 hne.symm, mul_zero, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      exact hdiag
    have htr_PE_eq : (P_E * S * P_Eᵀ).trace =
        ∑ i : Fin d, orderedEigenvalue S (i.1 + 1) * c i := by
      rw [htr_PE_sum_f]
      simp_rw [hquad_fj, c, Finset.mul_sum]
      rw [Finset.sum_comm]
    have hc_nonneg : ∀ i : Fin d, 0 ≤ c i := fun i ↦
      Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have hc_le1 : ∀ i : Fin d, c i ≤ 1 := by
      intro i
      have horth_vec : ⟪∑ j : Fin r, ⟪b i, f j⟫ • f j, ∑ j : Fin r, ⟪b i, f j⟫ • f j⟫ = c i := by
        rw [sum_inner]
        refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
        rw [inner_sum, Finset.sum_eq_single j₁]
        · rw [inner_smul_left, inner_smul_right, conj_trivial,
            real_inner_self_eq_norm_sq, hf_orth.1 j₁, one_pow, mul_one]
          ring
        · intro j₂ _ hne
          rw [inner_smul_left, inner_smul_right, conj_trivial, hf_orth.2 hne.symm,
            mul_zero, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hproj_bi : ∑ j : Fin r, ⟪b i, f j⟫ • f j = E.starProjection (b i) := by
        rw [hproj_exp]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [real_inner_comm]
      rw [← horth_vec, hproj_bi, real_inner_self_eq_norm_sq]
      calc ‖E.starProjection (b i)‖ ^ 2 ≤ ‖b i‖ ^ 2 := by
            gcongr
            exact E.norm_starProjection_apply_le (b i)
        _ = 1 := by rw [b.orthonormal.1 i, one_pow]
    have hsum_c : ∑ i : Fin d, c i = (r : ℝ) := by
      simp_rw [c]
      rw [Finset.sum_comm]
      have hj_sum : ∀ j : Fin r, ∑ i : Fin d, ⟪b i, f j⟫ ^ 2 = 1 := by
        intro j
        have hp := b.sum_inner_mul_inner (f j) (f j)
        rw [real_inner_self_eq_norm_sq, hf_orth.1 j, one_pow] at hp
        have heq : (∑ i : Fin d, ⟪b i, f j⟫ ^ 2) = ∑ i : Fin d, ⟪f j, b i⟫ * ⟪b i, f j⟫ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [real_inner_comm (b i) (f j), sq]
        rw [heq, hp]
      simp_rw [hj_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hhead_card : (∑ i : Fin d, if i.1 + 1 ≤ r then (1 : ℝ) else 0) = (r : ℝ) := by
      rw [Finset.sum_boole]
      congr 1
      have hbij : (Finset.univ.filter (fun i : Fin d ↦ i.1 + 1 ≤ r)).card =
          (Finset.range r).card := by
        refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp only [Finset.mem_range]; omega
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro m hm
          simp only [Finset.mem_range] at hm
          refine ⟨⟨m, by omega⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hbij, Finset.card_range]
    have hmaj : ∑ i : Fin d, orderedEigenvalue S (i.1 + 1) * c i ≤
        ∑ i : Fin d, if i.1 + 1 ≤ r then orderedEigenvalue S (i.1 + 1) else 0 := by
      have hdiff : (∑ i : Fin d, if i.1 + 1 ≤ r then orderedEigenvalue S (i.1 + 1) else 0) -
          (∑ i : Fin d, orderedEigenvalue S (i.1 + 1) * c i) =
          ∑ i : Fin d, if i.1 + 1 ≤ r then
            (orderedEigenvalue S (i.1 + 1) - orderedEigenvalue S r) * (1 - c i)
          else (orderedEigenvalue S r - orderedEigenvalue S (i.1 + 1)) * c i := by
        have hzero : orderedEigenvalue S r *
            ((∑ i : Fin d, if i.1 + 1 ≤ r then (1 : ℝ) else 0) - ∑ i : Fin d, c i) = 0 := by
          rw [hhead_card, hsum_c, sub_self, mul_zero]
        have hmul_sub : orderedEigenvalue S r *
            ((∑ i : Fin d, if i.1 + 1 ≤ r then (1 : ℝ) else 0) - ∑ i : Fin d, c i) =
            ∑ i : Fin d, (orderedEigenvalue S r * (if i.1 + 1 ≤ r then (1 : ℝ) else 0) -
              orderedEigenvalue S r * c i) := by
          rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        have hcomb : (∑ i : Fin d, if i.1 + 1 ≤ r then orderedEigenvalue S (i.1 + 1) else 0) -
            (∑ i : Fin d, orderedEigenvalue S (i.1 + 1) * c i) -
            orderedEigenvalue S r *
              ((∑ i : Fin d, if i.1 + 1 ≤ r then (1 : ℝ) else 0) - ∑ i : Fin d, c i) =
            ∑ i : Fin d, if i.1 + 1 ≤ r then
              (orderedEigenvalue S (i.1 + 1) - orderedEigenvalue S r) * (1 - c i)
            else (orderedEigenvalue S r - orderedEigenvalue S (i.1 + 1)) * c i := by
          rw [hmul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> ring
        linarith
      have hnonneg : 0 ≤ ∑ i : Fin d, if i.1 + 1 ≤ r then
          (orderedEigenvalue S (i.1 + 1) - orderedEigenvalue S r) * (1 - c i)
        else (orderedEigenvalue S r - orderedEigenvalue S (i.1 + 1)) * c i := by
        refine Finset.sum_nonneg fun i _ ↦ ?_
        split_ifs with hle
        · exact mul_nonneg (sub_nonneg.mpr (orderedEigenvalue_antitone hS (by omega) hle))
            (sub_nonneg.mpr (hc_le1 i))
        · exact mul_nonneg (sub_nonneg.mpr (orderedEigenvalue_antitone hS hr_pos (by omega)))
            (hc_nonneg i)
      linarith
    have htrace_decomp : S.trace =
        (∑ i : Fin d, if i.1 + 1 ≤ r then orderedEigenvalue S (i.1 + 1) else 0) +
          tailEigenSum S (r + 1) := by
      rw [← sum_orderedEigenvalue_eq_trace hS.isHermitian, tailEigenSum_def,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with h1 h2
      · omega
      · ring
      · ring
      · omega
    linarith

/-- Tail-eigenvalue-sum form of the direction-dependent mixed-term lower bound (`main.tex:250,515`):
whenever `dim E + 1 ≤ k₀` and `tailEigenSum S k₀ > 0`, combining `tailEigenSum_antitone` and
`tailEigenSum_succ_le_trace_proj_cov` gives `tailEigenSum S k₀ ≤ Tr(P_{E^⊥} S P_{E^⊥}ᵀ)`,
upgrading `lower_bound_mixed_term` to the rate `γ' σ(u) √(tailEigenSum S k₀ / N)`. -/
theorem lower_bound_direction_dependent_tailEigenSum {d N : ℕ} (hN : 18 ≤ N)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (φ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hφ_est : IsCovEstimator φ)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d))
    (hu_sphere : u ∈ unitSphere d) (hu_mem : u ∈ E) (hu_var : 0 < quadForm S u)
    {k₀ : ℕ} (hk₀ : Module.finrank ℝ E + 1 ≤ k₀) (htail_pos : 0 < tailEigenSum S k₀)
    {γ' : ℝ} (hγ'_lt : γ' < gaussianMeanBallConst / 3)
    (hφ' : ∀ δ', 0 < δ' → δ' < 1 / 8 → Measurable fun x ↦ φ x δ')
    (h_perp : ∀ μ ∈ covClassMixed S E u, ∀ δ', 0 < δ' → δ' < 1 / 8 →
      (Measure.pi fun _ : Fin N ↦ μ).real
        {x | ∃ v ∈ subspaceUnitSphere Eᗮ,
          γ' * Real.sqrt (quadForm S u) * Real.sqrt (tailEigenSum S k₀ / (N : ℝ)) ≤
          |quadForm (φ x δ' - TauCeti.covMatrix μ) v|} ≤ δ') :
    ∃ μ ∈ covClassMixed S E u, ∃ δ' : ℝ, 0 < δ' ∧ δ' < 1 / 8 ∧
      δ' < (Measure.pi fun _ : Fin N ↦ μ).real
        {x | ∃ v ∈ subspaceUnitSphere Eᗮ ∪ {0},
          γ' * Real.sqrt (quadForm S u) * Real.sqrt (tailEigenSum S k₀ / (N : ℝ)) ≤
          |quadForm (φ x δ' - TauCeti.covMatrix μ) (u + v)|} := by
  set T_tr : ℝ := (orthProjMatrix Eᗮ * S * (orthProjMatrix Eᗮ)ᵀ).trace
  have htail_le_tr : tailEigenSum S k₀ ≤ T_tr :=
    (tailEigenSum_antitone hS hk₀).trans (tailEigenSum_succ_le_trace_proj_cov hS E)
  have htr_pos : 0 < T_tr := lt_of_lt_of_le htail_pos htail_le_tr
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsqrt_le : Real.sqrt (tailEigenSum S k₀ / (N : ℝ)) ≤ Real.sqrt (T_tr / (N : ℝ)) := by
    gcongr
  by_cases hγ'_nn : 0 ≤ γ'
  · have hrate_le :
        γ' * Real.sqrt (quadForm S u) * Real.sqrt (tailEigenSum S k₀ / (N : ℝ)) ≤
          γ' * Real.sqrt (quadForm S u) * Real.sqrt (T_tr / (N : ℝ)) := by
      gcongr
    have h_perp_tr : ∀ μ ∈ covClassMixed S E u, ∀ δ', 0 < δ' → δ' < 1 / 8 →
        (Measure.pi fun _ : Fin N ↦ μ).real
          {x | ∃ v ∈ subspaceUnitSphere Eᗮ,
            γ' * Real.sqrt (quadForm S u) * Real.sqrt (T_tr / (N : ℝ)) ≤
            |quadForm (φ x δ' - TauCeti.covMatrix μ) v|} ≤ δ' := by
      intro μ hμ δ' hδ'0 hδ'8
      have : IsProbabilityMeasure μ := hμ.1
      refine (measureReal_mono fun x hx ↦ ?_).trans (h_perp μ hμ δ' hδ'0 hδ'8)
      rcases hx with ⟨v, hv, hle⟩
      exact ⟨v, hv, hrate_le.trans hle⟩
    obtain ⟨μ, hμ, δ', hδ'0, hδ'8, hlt⟩ :=
      lower_bound_mixed_term hN hS E hu_sphere hu_mem hu_var htr_pos hγ'_lt φ hφ_est hφ' h_perp_tr
    have : IsProbabilityMeasure μ := hμ.1
    refine ⟨μ, hμ, δ', hδ'0, hδ'8, hlt.trans_le (measureReal_mono fun x hx ↦ ?_)⟩
    rcases hx with ⟨v, hv, hle⟩
    exact ⟨v, hv, hrate_le.trans hle⟩
  · push Not at hγ'_nn
    exfalso
    have hE_perp_ne : Eᗮ ≠ ⊥ := by
      intro hbot
      have hPEp_zero : orthProjMatrix Eᗮ = 0 := by
        apply (Matrix.toEuclideanCLM (𝕜 := ℝ)).injective
        change Matrix.toEuclideanCLM (𝕜 := ℝ) (orthProjMatrix Eᗮ) = Matrix.toEuclideanCLM (𝕜 := ℝ) 0
        rw [toEuclideanCLM_orthProjMatrix, map_zero]
        apply ContinuousLinearMap.ext
        intro x
        simp [hbot]
      have : T_tr = 0 := by simp [T_tr, hPEp_zero]
      linarith
    obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hE_perp_ne
    set v₁ : EuclideanSpace ℝ (Fin d) := ‖v₀‖⁻¹ • v₀
    have hv₁_mem : v₁ ∈ subspaceUnitSphere Eᗮ := by
      rw [mem_subspaceUnitSphere_iff]
      refine ⟨?_, Eᗮ.smul_mem _ hv₀_mem⟩
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀_ne)]
    set μ₀ : Measure (EuclideanSpace ℝ (Fin d)) := multivariateGaussian 0 S
    have hcov_μ₀ : TauCeti.covMatrix μ₀ = S :=
      TauCeti.Probability.covMatrix_multivariateGaussian 0 hS
    have hμ₀_mem : μ₀ ∈ covClassMixed S E u :=
      ⟨inferInstance, IsGaussian.memLp_two_id, integral_id_multivariateGaussian,
        by rw [hcov_μ₀], by rw [hcov_μ₀]⟩
    have hthresh_nonpos :
        γ' * Real.sqrt (quadForm S u) * Real.sqrt (tailEigenSum S k₀ / (N : ℝ)) ≤ 0 := by
      have h1 : 0 ≤ Real.sqrt (quadForm S u) * Real.sqrt (tailEigenSum S k₀ / (N : ℝ)) := by
        positivity
      nlinarith
    have huniv : {x : Fin N → EuclideanSpace ℝ (Fin d) | ∃ v ∈ subspaceUnitSphere Eᗮ,
        γ' * Real.sqrt (quadForm S u) * Real.sqrt (tailEigenSum S k₀ / (N : ℝ)) ≤
          |quadForm (φ x (1 / 16) - TauCeti.covMatrix μ₀) v|} = Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ⟨v₁, hv₁_mem, hthresh_nonpos.trans (abs_nonneg _)⟩
    have hcontra := h_perp μ₀ hμ₀_mem (1 / 16) (by norm_num) (by norm_num)
    rw [huniv, probReal_univ] at hcontra
    linarith

/-- Repaired Theorem `thm:second_main_result` (`main.tex:235-253`): unites the strong-term
minimax lower bound (`lower_bound_strong_term`) and the direction-dependent mixed-term lower bound
(`lower_bound_mixed_term`). Specifically, for a covariance estimator `φ` with
`0 < δ < min β (exp (-1))` and additive excess error `S_err : S^{d-1} → ℝ`:
1. If `φ` achieves uniform error `γ σ_X²(u) √(log(1/δ)/N) + S_err u` with probability `≥ 1 - δ`
   over `covClassSpec S`, `S_err u ≤ s` on `S^{d-1}`, `⌊κ₀(γ) log(1/δ)⌋ ≤ N`, and `r(S) ≤ N`,
   then `s` satisfies the strong-term lower bound
   `max{c₁(γ) λ₁ √(log(1/δ)/N), (κ₁/2) √(λ_{k₀}) √(tail_{k₀}/N)}`.
2. For any direction `u ∈ S^{d-1}` with `σ²(u) > 0` and any subspace `E ∋ u` with
   `Tr(Σ_{E^⊥}) > 0`, `φ` cannot achieve uniform error bounded strictly below
   `(κ₂' / 3) σ(u) √(Tr(Σ_{E^⊥})/N)` on `(E^⊥ ∩ S^{d-1}) ∪ {u + v : v ∈ (E^⊥ ∩ S^{d-1}) ∪ {0}}`
   across `covClassMixed S E u`. -/
theorem lower_bound_direction_dependent {d N : ℕ} (hN : 18 ≤ N)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (φ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hφ_est : IsCovEstimator φ)
    {γ δ : ℝ} (hδ0 : 0 < δ) (hδ_beta : δ < louniciBeta) (hδ_exp : δ ≤ Real.exp (-1))
    (hφ_meas : Measurable fun x ↦ φ x δ)
    (S_err : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∀ {s : ℝ}, 0 < s →
      (∀ u ∈ unitSphere d, S_err u ≤ s) →
      Nat.floor (strongTermIdxConst γ * Real.log (1 / δ)) ≤ N →
      effectiveRank S ≤ (N : ℝ) →
      (∀ μ ∈ covClassSpec S,
        (Measure.pi fun _ : Fin N ↦ μ).real
          {x | ∃ u ∈ unitSphere d,
            γ * marginalVar μ u *
              Real.sqrt (Real.log (1 / δ) / (N : ℝ)) + S_err u ≤
            |quadForm (φ x δ - TauCeti.covMatrix μ) u|} ≤ δ) →
      strongTermConst γ * orderedEigenvalue S 1 *
          Real.sqrt (Real.log (1 / δ) / (N : ℝ)) ≤ s ∨
        (louniciKappa / 2) *
          Real.sqrt (orderedEigenvalue S
            (Nat.floor (strongTermIdxConst γ * Real.log (1 / δ)))) *
          Real.sqrt (tailEigenSum S
            (Nat.floor (strongTermIdxConst γ * Real.log (1 / δ))) / (N : ℝ)) ≤ s) ∧
    (∀ (E : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
      (u : EuclideanSpace ℝ (Fin d)),
      u ∈ unitSphere d → u ∈ E → 0 < quadForm S u →
      0 < (orthProjMatrix Eᗮ * S * (orthProjMatrix Eᗮ)ᵀ).trace →
      ∀ {γ' : ℝ}, γ' < gaussianMeanBallConst / 3 →
      (∀ δ', 0 < δ' → δ' < 1 / 8 → Measurable fun x ↦ φ x δ') →
      (∀ μ ∈ covClassMixed S E u, ∀ δ', 0 < δ' → δ' < 1 / 8 →
        (Measure.pi fun _ : Fin N ↦ μ).real
          {x | ∃ v ∈ subspaceUnitSphere Eᗮ,
            γ' * Real.sqrt (quadForm S u) *
              Real.sqrt ((orthProjMatrix Eᗮ * S * (orthProjMatrix Eᗮ)ᵀ).trace / (N : ℝ)) ≤
            |quadForm (φ x δ' - TauCeti.covMatrix μ) v|} ≤ δ') →
      ∃ μ ∈ covClassMixed S E u, ∃ δ' : ℝ, 0 < δ' ∧ δ' < 1 / 8 ∧
        δ' < (Measure.pi fun _ : Fin N ↦ μ).real
          {x | ∃ v ∈ subspaceUnitSphere Eᗮ ∪ {0},
            γ' * Real.sqrt (quadForm S u) *
              Real.sqrt ((orthProjMatrix Eᗮ * S * (orthProjMatrix Eᗮ)ᵀ).trace / (N : ℝ)) ≤
            |quadForm (φ x δ' - TauCeti.covMatrix μ) (u + v)|}) := by
  refine ⟨?_, ?_⟩
  · intro s hs hs_le hrank_idx hr_eff h_est
    have hN1 : 1 ≤ N := by omega
    refine lower_bound_strong_term hN1 hS φ hφ_est hδ0 hδ_beta hδ_exp hφ_meas hs
      hrank_idx hr_eff fun μ hμ ↦ ?_
    have : IsProbabilityMeasure μ := hμ.1
    refine (measureReal_mono fun x hx ↦ ?_).trans (h_est μ hμ)
    rcases hx with ⟨u, hu, hle⟩
    refine ⟨u, hu, ?_⟩
    linarith [hs_le u hu]
  · intro E u hu_sphere hu_mem hu_var htr_pos γ' hγ'_lt hφ' h_perp
    exact lower_bound_mixed_term hN hS E hu_sphere hu_mem hu_var htr_pos
      hγ'_lt φ hφ_est hφ' h_perp

private lemma delta_1_16_rank_idx :
    (0 : ℝ) < 1 / 16 ∧ (1 / 16 : ℝ) < louniciBeta ∧ (1 / 16 : ℝ) ≤ Real.exp (-1) ∧
      Nat.floor (strongTermIdxConst 0 * Real.log (1 / (1 / 16))) ≤ 200000 := by
  have hδ0 : (0 : ℝ) < 1 / 16 := by norm_num
  have hδ_beta : (1 / 16 : ℝ) < louniciBeta := by
    rw [louniciBeta_def]
    norm_num
  have hδ_exp : (1 / 16 : ℝ) ≤ Real.exp (-1) := by
    have hexp_le : Real.exp 1 ≤ 16 := by linarith [Real.exp_one_lt_d9]
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ hexp_pos hexp_le
  have hrank_idx : Nat.floor (strongTermIdxConst 0 * Real.log (1 / (1 / 16))) ≤ 200000 := by
    have hidx : strongTermIdxConst 0 = 16385 := by
      rw [strongTermIdxConst_def, strongTermConst_def, louniciKappa_def]
      norm_num
    have hlog_le4 : Real.log (1 / (1 / 16 : ℝ)) ≤ 4 := by
      have h16 : (1 / (1 / 16 : ℝ)) = 16 := by norm_num
      rw [h16]
      have h2exp : (2 : ℝ) ≤ Real.exp 1 := by
        linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
      have h16exp : (16 : ℝ) ≤ Real.exp 4 := by
        calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
          _ ≤ (Real.exp 1) ^ 4 := by gcongr
          _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr h16exp
    have hprod_le : strongTermIdxConst 0 * Real.log (1 / (1 / 16 : ℝ)) ≤ 200000 := by
      rw [hidx]
      nlinarith
    exact Nat.floor_le_of_le hprod_le
  exact ⟨hδ0, hδ_beta, hδ_exp, hrank_idx⟩

private lemma diag21_spectral_props :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    S.PosSemidef ∧ opNorm S = 2 ∧ orderedEigenvalue S 1 = 2 ∧ orderedEigenvalue S 2 = 1 ∧
      tailEigenSum S 1 = 3 ∧ tailEigenSum S 2 = 1 := by
  intro S
  have hS_psd : S.PosSemidef := by
    refine Matrix.PosSemidef.diagonal fun i ↦ ?_
    fin_cases i <;> norm_num
  have hop_S : opNorm S = 2 := by
    refine le_antisymm ?_ ?_
    · refine opNorm_le_of_forall_quadForm hS_psd.isHermitian (by norm_num) fun u hu ↦ ?_
      rw [abs_of_nonneg (quadForm_nonneg_of_posSemidef hS_psd u), quadForm_eq_dotProduct]
      have hu_sq : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = 1 := by
        have hn : ‖u‖ ^ 2 = 1 := by rw [mem_unitSphere_iff.mp hu, one_pow]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hn
        simpa [Real.norm_eq_abs, sq_abs] using hn
      have hdot : u.ofLp ⬝ᵥ S *ᵥ u.ofLp = 2 * u.ofLp 0 ^ 2 + 1 * u.ofLp 1 ^ 2 := by
        simp [S, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
        ring
      rw [hdot]
      nlinarith [sq_nonneg (u.ofLp 1)]
    · set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
      have he₀ : ‖e₀‖ = 1 := by simp [e₀]
      have hq0 : quadForm S e₀ = 2 := by
        simpa [S, e₀] using quadForm_diagonal_single ![2, 1] 0
      have hle := abs_inner_toEuclideanLin_le_opNorm S e₀ e₀
      rw [← quadForm_def, hq0, he₀, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_one, mul_one] at hle
      exact hle
  have heig1 : orderedEigenvalue S 1 = 2 := by
    rw [orderedEigenvalue_one_eq_opNorm (by norm_num) hS_psd, hop_S]
  have htr : S.trace = 3 := by
    simp [S, Matrix.trace_diagonal, Fin.sum_univ_two]
    norm_num
  have heig2 : orderedEigenvalue S 2 = 1 := by
    have hsum := sum_orderedEigenvalue_eq_trace hS_psd.isHermitian
    rw [Fin.sum_univ_two, htr] at hsum
    change orderedEigenvalue S 1 + orderedEigenvalue S 2 = 3 at hsum
    linarith
  have htail1 : tailEigenSum S 1 = 3 := by
    rw [tailEigenSum_one hS_psd.isHermitian, htr]
  have htail2 : tailEigenSum S 2 = 1 := by
    rw [tailEigenSum_def, Fin.sum_univ_two]
    simp [heig2]
  exact ⟨hS_psd, hop_S, heig1, heig2, htail1, htail2⟩

private lemma diag21_witness_core :
    18 ≤ (200000 : ℕ) ∧ (Matrix.diagonal ![2, 1] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ∧
      IsCovEstimator (fun (_ : Fin 200000 → EuclideanSpace ℝ (Fin 2)) (_ : ℝ) ↦
        (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      (0 : ℝ) < 1 / 16 ∧ (1 / 16 : ℝ) < louniciBeta ∧ (1 / 16 : ℝ) ≤ Real.exp (-1) ∧
      Measurable (fun (_ : Fin 200000 → EuclideanSpace ℝ (Fin 2)) ↦
        (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      (0 : ℝ) < 10 ∧
      Nat.floor (strongTermIdxConst 0 * Real.log (1 / (1 / 16))) ≤ 200000 ∧
      effectiveRank (Matrix.diagonal ![2, 1] : Matrix (Fin 2) (Fin 2) ℝ) ≤ (200000 : ℝ) ∧
      (∀ μ ∈ covClassSpec (Matrix.diagonal ![2, 1] : Matrix (Fin 2) (Fin 2) ℝ),
        (Measure.pi fun _ : Fin 200000 ↦ μ).real
          {_x | ∃ u ∈ unitSphere 2,
            0 * marginalVar μ u *
              Real.sqrt (Real.log (1 / (1 / 16)) / (200000 : ℝ)) + 10 ≤
            |quadForm ((0 : Matrix (Fin 2) (Fin 2) ℝ) - TauCeti.covMatrix μ) u|} ≤ 1 / 16) := by
  obtain ⟨hS_psd, hop_S, heig1, _, htail1, _⟩ := diag21_spectral_props
  obtain ⟨hδ0, hδ_beta, hδ_exp, hrank_idx⟩ := delta_1_16_rank_idx
  have hN18 : 18 ≤ (200000 : ℕ) := by norm_num
  have hφ_est : IsCovEstimator (fun (_ : Fin 200000 → EuclideanSpace ℝ (Fin 2)) (_ : ℝ) ↦
      (0 : Matrix (Fin 2) (Fin 2) ℝ)) := fun _ _ _ _ ↦ Matrix.PosSemidef.zero
  have hφ_meas : Measurable (fun (_ : Fin 200000 → EuclideanSpace ℝ (Fin 2)) ↦
      (0 : Matrix (Fin 2) (Fin 2) ℝ)) := measurable_const
  have hs0 : (0 : ℝ) < 10 := by norm_num
  have hr_eff : effectiveRank (Matrix.diagonal ![2, 1] : Matrix (Fin 2) (Fin 2) ℝ) ≤
      (200000 : ℝ) := by
    have htr : (Matrix.diagonal ![2, 1] : Matrix (Fin 2) (Fin 2) ℝ).trace = 3 := by
      rw [← tailEigenSum_one hS_psd.isHermitian, htail1]
    rw [effectiveRank_def, htr, heig1]
    norm_num
  have h_est : ∀ μ ∈ covClassSpec (Matrix.diagonal ![2, 1] : Matrix (Fin 2) (Fin 2) ℝ),
      (Measure.pi fun _ : Fin 200000 ↦ μ).real
        {x | ∃ u ∈ unitSphere 2,
          0 * marginalVar μ u *
            Real.sqrt (Real.log (1 / (1 / 16)) / (200000 : ℝ)) + 10 ≤
          |quadForm ((0 : Matrix (Fin 2) (Fin 2) ℝ) - TauCeti.covMatrix μ) u|} ≤ 1 / 16 := by
    intro μ hμ
    have hemp : {x : Fin 200000 → EuclideanSpace ℝ (Fin 2) | ∃ u ∈ unitSphere 2,
        0 * marginalVar μ u * Real.sqrt (Real.log (1 / (1 / 16)) / (200000 : ℝ)) + 10 ≤
          |quadForm ((0 : Matrix (Fin 2) (Fin 2) ℝ) - TauCeti.covMatrix μ) u|} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and,
        not_le, zero_sub, zero_mul, zero_add]
      intro u hu
      have hq_neg : quadForm (-TauCeti.covMatrix μ) u = -quadForm (TauCeti.covMatrix μ) u := by
        rw [quadForm_def, quadForm_def, map_neg, LinearMap.neg_apply, inner_neg_right]
      rw [hq_neg, abs_neg]
      have hle := abs_inner_toEuclideanLin_le_opNorm (TauCeti.covMatrix μ) u u
      rw [← quadForm_def, mem_unitSphere_iff.mp hu, mul_one, mul_one] at hle
      have hcov_le : opNorm (TauCeti.covMatrix μ) ≤ 2 := hop_S ▸ hμ.2.2.2.1
      linarith
    rw [hemp, measureReal_empty]
    exact hδ0.le
  exact ⟨hN18, hS_psd, hφ_est, hδ0, hδ_beta, hδ_exp, hφ_meas, hs0, hrank_idx, hr_eff, h_est⟩

/-- Standing-hypothesis non-vacuity witness for `lower_bound_strong_term` on `d = 2`,
`N = 200000`, `S = diag(2, 1)`, `φ _ _ := 0`, `γ = 0`, `s = 10`, and `δ = 1 / 16`. -/
theorem lower_bound_strong_term_nonvacuous :
    let d : ℕ := 2
    let N : ℕ := 200000
    let S : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal ![2, 1]
    let φ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Matrix (Fin d) (Fin d) ℝ := fun _ _ ↦ 0
    let γ : ℝ := 0
    let s : ℝ := 10
    let δ : ℝ := 1 / 16
    1 ≤ N ∧ S.PosSemidef ∧ IsCovEstimator φ ∧
      0 < δ ∧ δ < louniciBeta ∧ δ ≤ Real.exp (-1) ∧
      (Measurable fun x ↦ φ x δ) ∧ 0 < s ∧
      Nat.floor (strongTermIdxConst γ * Real.log (1 / δ)) ≤ N ∧
      effectiveRank S ≤ (N : ℝ) ∧
      (∀ μ ∈ covClassSpec S,
        (Measure.pi fun _ : Fin N ↦ μ).real
          {x | ∃ u ∈ unitSphere d,
            γ * marginalVar μ u *
              Real.sqrt (Real.log (1 / δ) / (N : ℝ)) + s ≤
            |quadForm (φ x δ - TauCeti.covMatrix μ) u|} ≤ δ) ∧
      (strongTermConst γ * orderedEigenvalue S 1 *
          Real.sqrt (Real.log (1 / δ) / (N : ℝ)) ≤ s ∨
        (louniciKappa / 2) *
          Real.sqrt (orderedEigenvalue S
            (Nat.floor (strongTermIdxConst γ * Real.log (1 / δ)))) *
          Real.sqrt (tailEigenSum S
            (Nat.floor (strongTermIdxConst γ * Real.log (1 / δ))) / (N : ℝ)) ≤ s) := by
  intro d N S φ γ s δ
  obtain ⟨hN18, hS_psd, hφ_est, hδ0, hδ_beta, hδ_exp, hφ_meas, hs0, hrank_idx, hr_eff, h_est⟩ :=
    diag21_witness_core
  have hN1 : 1 ≤ N := by omega
  exact ⟨hN1, hS_psd, hφ_est, hδ0, hδ_beta, hδ_exp, hφ_meas, hs0, hrank_idx, hr_eff, h_est,
    lower_bound_strong_term hN1 hS_psd φ hφ_est hδ0 hδ_beta hδ_exp hφ_meas hs0
      hrank_idx hr_eff h_est⟩

private lemma quadForm_le_trace_proj_of_mem_orth {d : ℕ} (hd : 0 < d)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d))) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ subspaceUnitSphere Eᗮ) :
    quadForm A v ≤ (orthProjMatrix Eᗮ * A * (orthProjMatrix Eᗮ)ᵀ).trace := by
  obtain ⟨hv_norm, hv_orth⟩ := mem_subspaceUnitSphere_iff.mp hv
  set P_Ep : Matrix (Fin d) (Fin d) ℝ := orthProjMatrix Eᗮ
  set C : Matrix (Fin d) (Fin d) ℝ := P_Ep * A * P_Epᵀ
  have hP_v : P_Ep.toEuclideanLin v = v := by
    rw [orthProjMatrix_toEuclideanLin]
    exact Eᗮ.starProjection_eq_self_iff.mpr hv_orth
  have hPEp_t : P_Epᵀ = P_Ep := orthProjMatrix_isHermitian Eᗮ
  have hC_psd : C.PosSemidef := by
    have : C = P_Ep * A * P_Epᴴ := by
      simp [C, Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [this]
    exact hA.mul_mul_conjTranspose_same P_Ep
  have hq_eq_C : quadForm A v = quadForm C v := by
    dsimp only [C]
    rw [quadForm_def, quadForm_def]
    have h := Matrix.inner_toEuclideanLin_toEuclideanLin P_Ep A v
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hPEp_t, hP_v] at h
    rw [hPEp_t]
    exact h
  have hqC_le_op : quadForm C v ≤ opNorm C := by
    have h := abs_inner_toEuclideanLin_le_opNorm C v v
    rw [← quadForm_def, hv_norm, mul_one, mul_one] at h
    exact (le_abs_self _).trans h
  have hop_le_tr : opNorm C ≤ C.trace := by
    rw [← orderedEigenvalue_one_eq_opNorm hd hC_psd,
      ← sum_orderedEigenvalue_eq_trace hC_psd.isHermitian]
    exact Finset.single_le_sum (fun (i : Fin d) _ ↦ orderedEigenvalue_nonneg hC_psd (i.1 + 1))
      (Finset.mem_univ (⟨0, hd⟩ : Fin d))
  exact hq_eq_C.le.trans (hqC_le_op.trans hop_le_tr)

private lemma trace_proj_diag2_span0 (a b : ℝ) :
    let E : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
      Submodule.span ℝ {EuclideanSpace.single 0 (1 : ℝ)}
    (orthProjMatrix Eᗮ * Matrix.diagonal ![a, b] * (orthProjMatrix Eᗮ)ᵀ).trace = b := by
  intro E
  set u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  set S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a, b]
  set P_Ep : Matrix (Fin 2) (Fin 2) ℝ := orthProjMatrix Eᗮ
  have hPEp_t : P_Epᵀ = P_Ep := orthProjMatrix_isHermitian Eᗮ
  let e : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    EuclideanSpace.basisFun (Fin 2) ℝ
  rw [trace_eq_sum_inner_basis (P_Ep * S * P_Epᵀ) e, Fin.sum_univ_two]
  have hterm : ∀ i : Fin 2,
      ⟪e i, (P_Ep * S * P_Epᵀ).toEuclideanLin (e i)⟫ =
        quadForm S (P_Ep.toEuclideanLin (e i)) := by
    intro i
    rw [quadForm_def]
    have h := Matrix.inner_toEuclideanLin_toEuclideanLin P_Ep S (e i)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hPEp_t] at h
    rw [hPEp_t, ← h]
  have he0_eq : e 0 = u := by simp [e, EuclideanSpace.basisFun_apply, u]
  have he1_eq : e 1 = EuclideanSpace.single 1 (1 : ℝ) := by
    simp [e, EuclideanSpace.basisFun_apply]
  have hu_mem : u ∈ E := Submodule.subset_span (Set.mem_singleton u)
  have hP_e0 : P_Ep.toEuclideanLin (e 0) = 0 := by
    rw [he0_eq, orthProjMatrix_toEuclideanLin]
    exact (Submodule.starProjection_apply_eq_zero_iff Eᗮ).mpr
      ((Submodule.orthogonal_orthogonal E).ge hu_mem)
  have he1_orth : e 1 ∈ Eᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have h01 : ⟪u, e 1⟫ = 0 := by
      rw [← he0_eq]
      exact e.orthonormal.2 (by decide)
    rw [inner_smul_left, conj_trivial, h01, mul_zero]
  have hP_e1 : P_Ep.toEuclideanLin (e 1) = e 1 := by
    rw [orthProjMatrix_toEuclideanLin]
    exact Eᗮ.starProjection_eq_self_iff.mpr he1_orth
  have hq0 : quadForm S (P_Ep.toEuclideanLin (e 0)) = 0 := by
    rw [hP_e0, quadForm_def, map_zero, inner_zero_right]
  have hq1 : quadForm S (P_Ep.toEuclideanLin (e 1)) = b := by
    rw [hP_e1, he1_eq]
    simpa [S] using quadForm_diagonal_single ![a, b] 1
  rw [hterm 0, hterm 1, hq0, hq1, zero_add]

private lemma diagM2_1_spectral {M : ℝ} (hM : 1 ≤ M) :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![M ^ 2, 1]
    S.PosSemidef ∧ opNorm S = M ^ 2 ∧ orderedEigenvalue S 1 = M ^ 2 ∧ S.trace = M ^ 2 + 1 := by
  intro S
  have hS_psd : S.PosSemidef := by
    refine Matrix.PosSemidef.diagonal fun i ↦ ?_
    fin_cases i
    · simp [sq_nonneg]
    · simp
  have hM1 : 1 ≤ M ^ 2 := by nlinarith
  have hop_S : opNorm S = M ^ 2 := by
    refine le_antisymm ?_ ?_
    · refine opNorm_le_of_forall_quadForm hS_psd.isHermitian (by positivity) fun w hw ↦ ?_
      rw [abs_of_nonneg (quadForm_nonneg_of_posSemidef hS_psd w), quadForm_eq_dotProduct]
      have hw_sq : w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2 = 1 := by
        have hn : ‖w‖ ^ 2 = 1 := by rw [mem_unitSphere_iff.mp hw, one_pow]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hn
        simpa [Real.norm_eq_abs, sq_abs] using hn
      have hdot : w.ofLp ⬝ᵥ S *ᵥ w.ofLp = M ^ 2 * w.ofLp 0 ^ 2 + 1 * w.ofLp 1 ^ 2 := by
        rw [dotProduct, Fin.sum_univ_two]
        simp [S, Matrix.mulVec_diagonal]
        ring
      rw [hdot]
      nlinarith [sq_nonneg (w.ofLp 1)]
    · set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
      have he₀ : ‖e₀‖ = 1 := by simp [e₀]
      have hq0 : quadForm S e₀ = M ^ 2 := by
        simpa [S, e₀] using quadForm_diagonal_single ![M ^ 2, 1] 0
      have hle := abs_inner_toEuclideanLin_le_opNorm S e₀ e₀
      rw [← quadForm_def, hq0, he₀, abs_of_pos (by positivity), mul_one, mul_one] at hle
      exact hle
  have heig1 : orderedEigenvalue S 1 = M ^ 2 := by
    rw [orderedEigenvalue_one_eq_opNorm (by norm_num) hS_psd, hop_S]
  have htr : S.trace = M ^ 2 + 1 := by
    rw [Matrix.trace_diagonal, Fin.sum_univ_two]
    simp
  exact ⟨hS_psd, hop_S, heig1, htr⟩

private lemma gamma_prime_thresh_gt_one :
    let d : ℕ := 2
    let N : ℕ := 200000
    let M : ℝ := 10000000
    let S : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal ![M ^ 2, 1]
    let E : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      Submodule.span ℝ {EuclideanSpace.single 0 (1 : ℝ)}
    let u : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 (1 : ℝ)
    let γ' : ℝ := gaussianMeanBallConst / 4
    1 < γ' * Real.sqrt (quadForm S u) *
      Real.sqrt ((orthProjMatrix Eᗮ * S * (orthProjMatrix Eᗮ)ᵀ).trace / (N : ℝ)) := by
  intro d N M S E u γ'
  have hqu : quadForm S u = M ^ 2 := by
    simpa [S, u] using quadForm_diagonal_single ![M ^ 2, 1] 0
  have htr : (orthProjMatrix Eᗮ * S * (orthProjMatrix Eᗮ)ᵀ).trace = 1 :=
    trace_proj_diag2_span0 (M ^ 2) 1
  rw [hqu, htr]
  have hsqrt_M : Real.sqrt (M ^ 2) = M := Real.sqrt_sq (by dsimp [M]; norm_num)
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hγ'_gt : (1 / 3840 : ℝ) < γ' := by
    dsimp only [γ']
    rw [gaussianMeanBallConst_def]
    have hpos : 0 < 480 * Real.sqrt 2 := by positivity
    have hlt : 480 * Real.sqrt 2 < 480 * 2 := by linarith
    have hinv : (1 : ℝ) / (480 * 2) < 1 / (480 * Real.sqrt 2) :=
      one_div_lt_one_div_of_lt hpos hlt
    linarith
  have hsqrtN_gt : (1 / 500 : ℝ) < Real.sqrt (1 / (N : ℝ)) := by
    have h1 : (1 / 500 : ℝ) ^ 2 < 1 / (N : ℝ) := by dsimp [N]; norm_num
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 500)]
    exact Real.sqrt_lt_sqrt (by norm_num) h1
  rw [hsqrt_M]
  have hM_pos : (0 : ℝ) < M := by dsimp [M]; norm_num
  have hmul1 : (1 / 3840 : ℝ) * M < γ' * M := mul_lt_mul_of_pos_right hγ'_gt hM_pos
  have h1 : (1 / 3840 : ℝ) * M * (1 / 500) < γ' * M * Real.sqrt (1 / (N : ℝ)) :=
    mul_lt_mul hmul1 hsqrtN_gt.le (by norm_num) (by positivity)
  have h2 : (1 : ℝ) < (1 / 3840 : ℝ) * M * (1 / 500) := by dsimp [M]; norm_num
  exact h2.trans h1

/-- Standing-hypothesis non-vacuity witness for both parts of `lower_bound_direction_dependent`
on `d = 2`, `N = 200000`, `S = diag((10^7)^2, 1)`, `φ _ _ := 0`, `γ = 0`, `δ = 1 / 16`,
`S_err _ := (10^7)^2 + 1`, `E = span{e_0}`, `u = e_0`, and `γ' = κ₂' / 4`. -/
theorem lower_bound_direction_dependent_nonvacuous :
    let d : ℕ := 2
    let N : ℕ := 200000
    let M : ℝ := 10000000
    let S : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal ![M ^ 2, 1]
    let φ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Matrix (Fin d) (Fin d) ℝ := fun _ _ ↦ 0
    let γ : ℝ := 0
    let δ : ℝ := 1 / 16
    let S_err : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ M ^ 2 + 1
    let E : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      Submodule.span ℝ {EuclideanSpace.single 0 (1 : ℝ)}
    let u : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 (1 : ℝ)
    let γ' : ℝ := gaussianMeanBallConst / 4
    18 ≤ N ∧ S.PosSemidef ∧ IsCovEstimator φ ∧
      0 < δ ∧ δ < louniciBeta ∧ δ ≤ Real.exp (-1) ∧
      (Measurable fun x ↦ φ x δ) ∧
      0 < M ^ 2 + 1 ∧ (∀ w ∈ unitSphere d, S_err w ≤ M ^ 2 + 1) ∧
      Nat.floor (strongTermIdxConst γ * Real.log (1 / δ)) ≤ N ∧
      effectiveRank S ≤ (N : ℝ) ∧
      (∀ μ ∈ covClassSpec S,
        (Measure.pi fun _ : Fin N ↦ μ).real
          {x | ∃ w ∈ unitSphere d,
            γ * marginalVar μ w *
              Real.sqrt (Real.log (1 / δ) / (N : ℝ)) + S_err w ≤
            |quadForm (φ x δ - TauCeti.covMatrix μ) w|} ≤ δ) ∧
      (strongTermConst γ * orderedEigenvalue S 1 *
          Real.sqrt (Real.log (1 / δ) / (N : ℝ)) ≤ M ^ 2 + 1 ∨
        (louniciKappa / 2) *
          Real.sqrt (orderedEigenvalue S
            (Nat.floor (strongTermIdxConst γ * Real.log (1 / δ)))) *
          Real.sqrt (tailEigenSum S
            (Nat.floor (strongTermIdxConst γ * Real.log (1 / δ))) / (N : ℝ)) ≤ M ^ 2 + 1) ∧
      u ∈ unitSphere d ∧ u ∈ E ∧ 0 < quadForm S u ∧
      0 < (orthProjMatrix Eᗮ * S * (orthProjMatrix Eᗮ)ᵀ).trace ∧
      γ' < gaussianMeanBallConst / 3 ∧
      (∀ δ', 0 < δ' → δ' < 1 / 8 → Measurable fun x ↦ φ x δ') ∧
      (∀ μ ∈ covClassMixed S E u, ∀ δ', 0 < δ' → δ' < 1 / 8 →
        (Measure.pi fun _ : Fin N ↦ μ).real
          {x | ∃ v ∈ subspaceUnitSphere Eᗮ,
            γ' * Real.sqrt (quadForm S u) *
              Real.sqrt ((orthProjMatrix Eᗮ * S * (orthProjMatrix Eᗮ)ᵀ).trace / (N : ℝ)) ≤
            |quadForm (φ x δ' - TauCeti.covMatrix μ) v|} ≤ δ') ∧
      (∃ μ ∈ covClassMixed S E u, ∃ δ' : ℝ, 0 < δ' ∧ δ' < 1 / 8 ∧
        δ' < (Measure.pi fun _ : Fin N ↦ μ).real
          {x | ∃ v ∈ subspaceUnitSphere Eᗮ ∪ {0},
            γ' * Real.sqrt (quadForm S u) *
              Real.sqrt ((orthProjMatrix Eᗮ * S * (orthProjMatrix Eᗮ)ᵀ).trace / (N : ℝ)) ≤
            |quadForm (φ x δ' - TauCeti.covMatrix μ) (u + v)|}) := by
  intro d N M S φ γ δ S_err E u γ'
  have hN18 : 18 ≤ N := by norm_num
  obtain ⟨hS_psd, hop_S, heig1, htr_S⟩ := diagM2_1_spectral (M := M) (by dsimp [M]; norm_num)
  have hφ_est : IsCovEstimator φ := fun _ _ _ _ ↦ Matrix.PosSemidef.zero
  obtain ⟨hδ0, hδ_beta, hδ_exp, hrank_idx⟩ := delta_1_16_rank_idx
  have hφ_meas : Measurable fun x ↦ φ x δ := measurable_const
  have hs0 : 0 < M ^ 2 + 1 := by dsimp [M]; norm_num
  have hSerr_le : ∀ w ∈ unitSphere d, S_err w ≤ M ^ 2 + 1 := fun _ _ ↦ le_rfl
  have hr_eff : effectiveRank S ≤ (N : ℝ) := by
    rw [effectiveRank_def, htr_S, heig1]
    dsimp [M, N]
    norm_num
  have h_est : ∀ μ ∈ covClassSpec S,
      (Measure.pi fun _ : Fin N ↦ μ).real
        {x | ∃ w ∈ unitSphere d,
          γ * marginalVar μ w *
            Real.sqrt (Real.log (1 / δ) / (N : ℝ)) + S_err w ≤
          |quadForm (φ x δ - TauCeti.covMatrix μ) w|} ≤ δ := by
    intro μ hμ
    have hemp : {x : Fin N → EuclideanSpace ℝ (Fin d) | ∃ w ∈ unitSphere d,
        γ * marginalVar μ w * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) + S_err w ≤
          |quadForm (φ x δ - TauCeti.covMatrix μ) w|} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and,
        not_le, φ, γ, S_err, zero_sub, zero_mul, zero_add]
      intro w hw
      have hq_neg : quadForm (-TauCeti.covMatrix μ) w = -quadForm (TauCeti.covMatrix μ) w := by
        rw [quadForm_def, quadForm_def, map_neg, LinearMap.neg_apply, inner_neg_right]
      rw [hq_neg, abs_neg]
      have hle := abs_inner_toEuclideanLin_le_opNorm (TauCeti.covMatrix μ) w w
      rw [← quadForm_def, mem_unitSphere_iff.mp hw, mul_one, mul_one] at hle
      have hcov_le : opNorm (TauCeti.covMatrix μ) ≤ M ^ 2 := hop_S ▸ hμ.2.2.2.1
      exact (hle.trans hcov_le).trans_lt (lt_add_one (M ^ 2))
    rw [hemp, measureReal_empty]
    exact hδ0.le
  have hmain := lower_bound_direction_dependent (γ := γ) hN18 hS_psd φ hφ_est hδ0 hδ_beta hδ_exp
    hφ_meas S_err
  have hu_sphere : u ∈ unitSphere d := by simp [mem_unitSphere_iff, u]
  have hu_mem : u ∈ E := Submodule.subset_span (Set.mem_singleton u)
  have hu_var : 0 < quadForm S u := by
    have hq : quadForm S u = M ^ 2 := by
      simpa [S, u] using quadForm_diagonal_single ![M ^ 2, 1] 0
    rw [hq]
    dsimp [M]
    norm_num
  have hT_tr_eq : (orthProjMatrix Eᗮ * S * (orthProjMatrix Eᗮ)ᵀ).trace = 1 :=
    trace_proj_diag2_span0 (M ^ 2) 1
  have htr_pos : 0 < (orthProjMatrix Eᗮ * S * (orthProjMatrix Eᗮ)ᵀ).trace := by
    rw [hT_tr_eq]
    norm_num
  have hγ'_lt : γ' < gaussianMeanBallConst / 3 := by
    dsimp [γ']
    linarith only [gaussianMeanBallConst_pos]
  have hφ' : ∀ δ', 0 < δ' → δ' < 1 / 8 → Measurable fun x ↦ φ x δ' :=
    fun _ _ _ ↦ measurable_const
  have hthresh_gt1 := gamma_prime_thresh_gt_one
  have h_perp : ∀ μ ∈ covClassMixed S E u, ∀ δ', 0 < δ' → δ' < 1 / 8 →
      (Measure.pi fun _ : Fin N ↦ μ).real
        {x | ∃ v ∈ subspaceUnitSphere Eᗮ,
          γ' * Real.sqrt (quadForm S u) *
            Real.sqrt ((orthProjMatrix Eᗮ * S * (orthProjMatrix Eᗮ)ᵀ).trace / (N : ℝ)) ≤
          |quadForm (φ x δ' - TauCeti.covMatrix μ) v|} ≤ δ' := by
    intro μ hμ δ' hδ'0 _hδ'8
    have : IsProbabilityMeasure μ := hμ.1
    have hemp : {x : Fin N → EuclideanSpace ℝ (Fin d) | ∃ v ∈ subspaceUnitSphere Eᗮ,
        γ' * Real.sqrt (quadForm S u) *
          Real.sqrt ((orthProjMatrix Eᗮ * S * (orthProjMatrix Eᗮ)ᵀ).trace / (N : ℝ)) ≤
          |quadForm (φ x δ' - TauCeti.covMatrix μ) v|} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and,
        not_le, φ, zero_sub]
      intro v hv
      have hq_neg : quadForm (-TauCeti.covMatrix μ) v = -quadForm (TauCeti.covMatrix μ) v := by
        rw [quadForm_def, quadForm_def, map_neg, LinearMap.neg_apply, inner_neg_right]
      have hcov_psd := TauCeti.posSemidef_covMatrix μ hμ.2.1
      have hcov_nn : 0 ≤ quadForm (TauCeti.covMatrix μ) v :=
        quadForm_nonneg_of_posSemidef hcov_psd v
      have hle_tr : quadForm (TauCeti.covMatrix μ) v ≤ 1 :=
        (quadForm_le_trace_proj_of_mem_orth (by norm_num : 0 < d) E hcov_psd hv).trans
          (hμ.2.2.2.2.trans_eq hT_tr_eq)
      rw [hq_neg, abs_neg, abs_of_nonneg hcov_nn]
      exact hle_tr.trans_lt hthresh_gt1
    rw [hemp, measureReal_empty]
    exact hδ'0.le
  exact ⟨hN18, hS_psd, hφ_est, hδ0, hδ_beta, hδ_exp, hφ_meas, hs0, hSerr_le, hrank_idx, hr_eff,
    h_est, hmain.1 hs0 hSerr_le hrank_idx hr_eff h_est,
    hu_sphere, hu_mem, hu_var, htr_pos, hγ'_lt, hφ', h_perp,
    hmain.2 E u hu_sphere hu_mem hu_var htr_pos hγ'_lt hφ' h_perp⟩

end Papers.arxiv_2402_08288
