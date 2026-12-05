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
public import PaperLib.Probability.GenericChaining.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Papers.arxiv_2402_08288.Spectral
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Section 5 Chaining Counterexamples (`arXiv:2402.08288`)

Formalizes the two counterexamples for Section 5 (`main.tex`,
L1077–1090 and L1138–1144), documented in `Papers/arxiv-2402.08288/README.md`:

* `diagCov2`: the `2 × 2` anisotropic diagonal covariance matrix `diag(M^2, 1)`.
* `counterexample_literal_talagrand_mm_appendix`: refutation of the literal truncated majorizing
  measure statement `thm_TalagrandMM_Appendix` (`main.tex:1077-1090`) on `stdGaussian` in `ℝ²`,
  verifying both literal hypotheses (`main.tex:1080` and `main.tex:1084`) with `(δ_k, s_k)`
  fixed before quantifying over admissible partition sequences `A`.
* `counterexample_literal_application_talagrand_mm`: refutation of the literal Euclidean-ball
  chaining bound `lem:application_talagrand_MM` (`main.tex:1138-1144`) on `N(0, diag(M^2, 1))`.
-/

@[expose] public section

namespace Papers.arxiv_2402_08288

open MeasureTheory ProbabilityTheory Matrix Real Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

/-! ### Counterexamples for `main.tex:1077-1090` and `main.tex:1138-1144` -/

section Counterexamples

/-- Diagonal 2×2 matrix `diag(M^2, 1)` used to witness the `λ_1 / λ_2 → ∞` obstruction. -/
noncomputable def diagCov2 (M : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![M ^ 2, 1]

lemma diagCov2_def (M : ℝ) : diagCov2 M = Matrix.diagonal ![M ^ 2, 1] := rfl

private lemma diagCov2_posDef {M : ℝ} (hM : 0 < M) : (diagCov2 M).PosDef :=
  Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> simp [sq_pos_of_pos hM]

private lemma satisfiesBasicAssumption_diagGaussian {M : ℝ} (hM : 0 < M) :
    let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (diagCov2 M)
    SatisfiesBasicAssumption μ ((3 : ℝ) ^ (1 / 4 : ℝ)) ∧
      (∀ u : EuclideanSpace ℝ (Fin 2), marginalVar μ u = M ^ 2 * (u 0) ^ 2 + (u 1) ^ 2) := by
  intro μ; have hS_pd : (diagCov2 M).PosDef := diagCov2_posDef hM
  set L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![M, 1]
  have hLL : L * Lᵀ = diagCov2 M := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [L, diagCov2, Matrix.mul_apply, Fin.sum_univ_two, sq]
  have hmap_std : (stdGaussian (EuclideanSpace ℝ (Fin 2))).map L.toEuclideanLin = μ := by
    have h := TauCeti.Probability.map_affine_multivariateGaussian
      (m := (0 : EuclideanSpace ℝ (Fin 2))) Matrix.PosSemidef.one L 0
    simp only [multivariateGaussian_zero_one, add_zero, Matrix.mul_one, hLL] at h
    simpa [L, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] using h
  have hcov : TauCeti.covMatrix μ = diagCov2 M :=
    TauCeti.Probability.covMatrix_multivariateGaussian 0 hS_pd.posSemidef
  have hmean : ∫ x, x ∂μ = 0 := integral_id_multivariateGaussian
  have hL_cont : Continuous (L.toEuclideanLin : EuclideanSpace ℝ (Fin 2) → _) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) L).continuous
  have hμ_mem4 : MemLp id 4 μ := by
    rw [← hmap_std]
    have h1 := (Matrix.toEuclideanCLM (𝕜 := ℝ) L).comp_memLp'
      (satisfiesBasicAssumption_stdGaussian 2).1.2.1
    exact (memLp_map_measure_iff (μ := stdGaussian (EuclideanSpace ℝ (Fin 2)))
      aestronglyMeasurable_id hL_cont.measurable.aemeasurable).mpr
      (by rwa [show (id ∘ (L.toEuclideanLin : EuclideanSpace ℝ (Fin 2) → _)) =
        (Matrix.toEuclideanCLM (𝕜 := ℝ) L ∘ id) by ext x; simp])
  have hvar : ∀ u : EuclideanSpace ℝ (Fin 2), marginalVar μ u = M ^ 2 * (u 0) ^ 2 + (u 1) ^ 2 :=
    fun u ↦ by
      rw [marginalVar_eq_quadForm_covMatrix (hμ_mem4.mono_exponent (by norm_num)) hmean u,
        hcov, quadForm_eq_dotProduct]
      simp [diagCov2, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]; ring
  have hL4L2 : SatisfiesL4L2Equiv μ ((3 : ℝ) ^ (1 / 4 : ℝ)) := by
    refine ⟨inferInstance, hμ_mem4, hmean, by positivity, fun u _ ↦ ?_⟩
    have hLt : Lᵀ = L := by ext i j; fin_cases i <;> fin_cases j <;> simp [L]
    have hinner_L : ∀ x : EuclideanSpace ℝ (Fin 2), ⟪L.toEuclideanLin x, u⟫ =
        ⟪x, L.toEuclideanLin u⟫ := fun x ↦ by
      have h := LinearMap.adjoint_inner_left L.toEuclideanLin u x
      rwa [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial, hLt] at h
    have h4 : ∫ x, ⟪x, u⟫ ^ 4 ∂μ =
        ∫ x, ⟪x, L.toEuclideanLin u⟫ ^ 4 ∂(stdGaussian (EuclideanSpace ℝ (Fin 2))) := by
      rw [← hmap_std, integral_map hL_cont.measurable.aemeasurable (by fun_prop)]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [hinner_L x])
    have h2 : marginalVar (stdGaussian (EuclideanSpace ℝ (Fin 2))) (L.toEuclideanLin u) =
        marginalVar μ u := by
      rw [marginalVar_def, marginalVar_def, ← hmap_std,
        integral_map hL_cont.measurable.aemeasurable (by fun_prop)]
      exact (integral_congr_ae (ae_of_all _ fun x ↦ by simp only [hinner_L x])).symm
    have h4_le : ∫ x, ⟪x, u⟫ ^ 4 ∂μ ≤ 3 * (marginalVar μ u) ^ 2 := by
      have hstd := (satisfiesBasicAssumption_stdGaussian 2).1.fourth_moment_le (L.toEuclideanLin u)
      rwa [show ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 3 by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num, h2, ← h4] at hstd
    refine (Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity)
      h4_le (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (by norm_num) (sq_nonneg _), marginalStd_def, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast (marginalVar μ u) 2, ← Real.rpow_mul (marginalVar_nonneg μ u)]; norm_num
  have hsym : μ.map Neg.neg = μ := by
    rw [← hmap_std, Measure.map_map continuous_neg.measurable hL_cont.measurable,
      show Neg.neg ∘ (L.toEuclideanLin : EuclideanSpace ℝ (Fin 2) → _) =
        L.toEuclideanLin ∘ Neg.neg by ext x i; simp [map_neg],
      ← Measure.map_map hL_cont.measurable continuous_neg.measurable,
      (satisfiesBasicAssumption_stdGaussian 2).2.1]
  have hac : μ ≪ volume := by
    dsimp only [μ]; rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS_pd 0]
    exact withDensity_absolutelyContinuous _ _
  exact ⟨⟨hL4L2, hsym, hac, hcov ▸ hS_pd⟩, hvar⟩

/-- **Case-1 Counterexample 1** (`main.tex:1077-1090`, Theorem `thm_TalagrandMM_Appendix`):
for every `L : ℝ` and every `L₁ > 0`, on `T = unitBall 2` under `μ = stdGaussian` on `ℝ²`
(satisfying `SatisfiesBasicAssumption`), let `S = ∫ g, sup_{t ∈ T} ⟪g, t⟫ ∂μ > 0`. Fixing
`δ k = 2 ^ (-k)` and the constant index `s k = s₀` (chosen before any partition sequence `A`),
both literal hypotheses of `main.tex:1080` and `main.tex:1084` hold for all `k ≥ 1`, yet *every*
admissible partition sequence `A` of `T` violates `main.tex:1088` for some `k ≥ 1` and `t ∈ T`. -/
theorem counterexample_literal_talagrand_mm_appendix (L L₁ : ℝ) (hL₁ : 0 < L₁) :
    let μ := stdGaussian (EuclideanSpace ℝ (Fin 2))
    let T := unitBall 2
    let S : ℝ := ∫ g, sSup ((fun t ↦ ⟪g, t⟫) '' T) ∂μ
    SatisfiesBasicAssumption μ ((3 : ℝ) ^ (1 / 4 : ℝ)) ∧ 0 < S ∧
    ∃ (δ : ℕ → ℝ) (s : ℕ → ℕ),
      (∀ k : ℕ, 1 ≤ k → 0 < δ k) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ t ∈ T,
        ∫ g, sSup ((fun u ↦ |⟪g, t⟫ - ⟪g, u⟫|) ''
          {u ∈ T | marginalStd μ (t - u) ≤ δ k}) ∂μ ≤ (2 : ℝ) ^ (-(k : ℝ)) * S) ∧
      (∀ k : ℕ, 1 ≤ k → L * S * (2 : ℝ) ^ (-((s k : ℝ) / 2) - (k : ℝ)) ≤ δ k) ∧
      ∀ (A : ℕ → Finset (Set (EuclideanSpace ℝ (Fin 2)))),
        IsAdmissiblePartitionSeq T A →
        ∃ k : ℕ, 1 ≤ k ∧ ∃ t ∈ T,
          ENNReal.ofReal (L₁ * S * (2 : ℝ) ^ (-(k : ℝ))) <
            ∑' j, ENNReal.ofReal ((2 : ℝ) ^ (((s k + j : ℕ) : ℝ) / 2)) *
              quasiEDiam (fun u v ↦ marginalStd μ (u - v)) (cellOf A (s k + j) t) := by
  intro μ T S
  have hbasic : SatisfiesBasicAssumption μ ((3 : ℝ) ^ (1 / 4 : ℝ)) :=
    satisfiesBasicAssumption_stdGaussian 2
  have hcov : TauCeti.covMatrix μ = 1 := by
    dsimp only [μ]; rw [← multivariateGaussian_zero_one]
    exact TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosSemidef.one
  have hstd_eq : ∀ u : EuclideanSpace ℝ (Fin 2), marginalStd μ u = ‖u‖ := fun u ↦ by
    rw [marginalStd_def,
      marginalVar_eq_quadForm_covMatrix hbasic.1.memLp_two integral_id_stdGaussian u,
      hcov, quadForm_def,
      show (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin u = u by simp,
      real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg u)]
  have hsup_eq : ∀ g : EuclideanSpace ℝ (Fin 2),
      sSup ((fun t ↦ ⟪g, t⟫) '' T) = ‖g‖ := fun g ↦ by
    have h0T : (0 : EuclideanSpace ℝ (Fin 2)) ∈ T := by rw [mem_unitBall_iff]; simp
    have hbdd : BddAbove ((fun t ↦ ⟪g, t⟫) '' T) := ⟨‖g‖, by
      rintro _ ⟨t, ht, rfl⟩
      calc ⟪g, t⟫ ≤ ‖g‖ * ‖t‖ := real_inner_le_norm g t
        _ ≤ ‖g‖ * 1 := mul_le_mul_of_nonneg_left (mem_unitBall_iff.mp ht) (norm_nonneg g)
        _ = ‖g‖ := mul_one _⟩
    refine le_antisymm (csSup_le ⟨0, 0, h0T, by simp⟩ fun y hy ↦ by
      rcases hy with ⟨t, ht, rfl⟩
      calc ⟪g, t⟫ ≤ ‖g‖ * ‖t‖ := real_inner_le_norm g t
        _ ≤ ‖g‖ * 1 := mul_le_mul_of_nonneg_left (mem_unitBall_iff.mp ht) (norm_nonneg g)
        _ = ‖g‖ := mul_one _) ?_
    by_cases hg : g = 0
    · subst hg
      have hmem : (0 : ℝ) ∈ (fun t ↦ ⟪(0 : EuclideanSpace ℝ (Fin 2)), t⟫) '' T :=
        ⟨0, h0T, by simp⟩
      simpa using le_csSup hbdd hmem
    · have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
      let t₀ : EuclideanSpace ℝ (Fin 2) := ‖g‖⁻¹ • g
      have ht₀ : t₀ ∈ T := by
        rw [mem_unitBall_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg_pos.le),
          inv_mul_cancel₀ hg_pos.ne']
      have hval : ⟪g, t₀⟫ = ‖g‖ := by
        rw [inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hg_pos.ne']
      exact hval ▸ le_csSup hbdd ⟨t₀, ht₀, rfl⟩
  have hS_eq : S = ∫ g, ‖g‖ ∂μ := by
    dsimp only [S]; simp_rw [hsup_eq]
  have hnorm_int : Integrable (fun g : EuclideanSpace ℝ (Fin 2) ↦ ‖g‖) μ :=
    (hbasic.1.memLp_two.integrable one_le_two).norm
  have hS_pos : 0 < S := by
    rw [hS_eq, integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun g ↦ norm_nonneg g) hnorm_int]
    have hsupp : Function.support (fun g : EuclideanSpace ℝ (Fin 2) ↦ ‖g‖) = ({0} : Set _)ᶜ := by
      ext g; simp [Function.mem_support]
    rw [hsupp]
    have hμ0 : μ ({0} : Set (EuclideanSpace ℝ (Fin 2))) = 0 :=
      hbasic.2.2.1 (measure_singleton (0 : EuclideanSpace ℝ (Fin 2)))
    have hcompl : μ ({0} : Set (EuclideanSpace ℝ (Fin 2)))ᶜ = 1 := by
      rw [measure_compl (measurableSet_singleton 0) (measure_ne_top μ _), measure_univ, hμ0,
        tsub_zero]
    rw [hcompl]; exact zero_lt_one
  let s₀ : ℕ := ⌈2 * Real.logb 2 (max 1 (L * S))⌉₊
  let δ : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (-(k : ℝ))
  let s : ℕ → ℕ := fun _ ↦ s₀
  refine ⟨hbasic, hS_pos, δ, s, fun k _ ↦ Real.rpow_pos_of_pos two_pos _, ?_, ?_, ?_⟩
  · intro k _ t ht
    let B : Set (EuclideanSpace ℝ (Fin 2)) := {u ∈ T | marginalStd μ (t - u) ≤ δ k}
    have htB : t ∈ B :=
      ⟨ht, by rw [sub_self, hstd_eq, norm_zero]; exact (Real.rpow_pos_of_pos two_pos _).le⟩
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun g ↦ sSup ((fun u ↦ |⟪g, t⟫ - ⟪g, u⟫|) '' B)
    have hpt_le : ∀ g, ∀ u ∈ B, |⟪g, t⟫ - ⟪g, u⟫| ≤ δ k * ‖g‖ := fun g u hu ↦ by
      rw [← inner_sub_right]
      calc |⟪g, t - u⟫| ≤ ‖g‖ * ‖t - u‖ := abs_real_inner_le_norm g (t - u)
        _ = ‖g‖ * marginalStd μ (t - u) := by rw [hstd_eq]
        _ ≤ ‖g‖ * δ k := mul_le_mul_of_nonneg_left hu.2 (norm_nonneg g)
        _ = δ k * ‖g‖ := mul_comm _ _
    have hf_bdd : ∀ g, BddAbove ((fun u ↦ |⟪g, t⟫ - ⟪g, u⟫|) '' B) := fun g ↦
      ⟨δ k * ‖g‖, by rintro _ ⟨u, hu, rfl⟩; exact hpt_le g u hu⟩
    have hf_le : ∀ g, f g ≤ δ k * ‖g‖ := fun g ↦
      csSup_le ⟨0, t, htB, by simp⟩ fun _ ⟨u, hu, hEq⟩ ↦ hEq ▸ hpt_le g u hu
    have hf_nn : ∀ g, 0 ≤ f g := fun g ↦ by
      have hmem : (0 : ℝ) ∈ (fun u ↦ |⟪g, t⟫ - ⟪g, u⟫|) '' B := ⟨t, htB, by simp⟩
      exact le_csSup (hf_bdd g) hmem
    have hf_lip : ∀ g₁ g₂, |f g₁ - f g₂| ≤ δ k * ‖g₁ - g₂‖ := by
      have hone : ∀ g₁ g₂, f g₁ - f g₂ ≤ δ k * ‖g₁ - g₂‖ := fun g₁ g₂ ↦ by
        rw [sub_le_iff_le_add']
        refine csSup_le ⟨0, t, htB, by simp⟩ ?_
        rintro _ ⟨u, hu, rfl⟩
        have htri : |⟪g₁, t - u⟫| ≤ |⟪g₂, t - u⟫| + |⟪g₁ - g₂, t - u⟫| := by
          have heq : ⟪g₁, t - u⟫ = ⟪g₂, t - u⟫ + ⟪g₁ - g₂, t - u⟫ := by
            rw [← inner_add_left, add_sub_cancel]
          rw [heq]; exact abs_add_le _ _
        have h1 : |⟪g₂, t - u⟫| ≤ f g₂ :=
          le_csSup (hf_bdd g₂) ⟨u, hu, by rw [inner_sub_right]⟩
        have h2 : |⟪g₁ - g₂, t - u⟫| ≤ δ k * ‖g₁ - g₂‖ := by
          calc |⟪g₁ - g₂, t - u⟫| ≤ ‖g₁ - g₂‖ * ‖t - u‖ := abs_real_inner_le_norm _ _
            _ = ‖g₁ - g₂‖ * marginalStd μ (t - u) := by rw [hstd_eq]
            _ ≤ ‖g₁ - g₂‖ * δ k := mul_le_mul_of_nonneg_left hu.2 (norm_nonneg _)
            _ = δ k * ‖g₁ - g₂‖ := mul_comm _ _
        change |⟪g₁, t⟫ - ⟪g₁, u⟫| ≤ f g₂ + δ k * ‖g₁ - g₂‖
        rw [← inner_sub_right]
        linarith
      intro g₁ g₂
      have hrev : f g₂ - f g₁ ≤ δ k * ‖g₁ - g₂‖ := by
        simpa [norm_sub_rev] using hone g₂ g₁
      exact abs_le.mpr ⟨by linarith, hone g₁ g₂⟩
    have hf_cont : Continuous f := by
      let K_lip : ℝ≥0 := ⟨δ k, (Real.rpow_pos_of_pos two_pos _).le⟩
      have hlip : LipschitzWith K_lip f :=
        LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ by
          rw [Real.dist_eq, dist_eq_norm]
          exact hf_lip g₁ g₂
      exact hlip.continuous
    have hf_int : Integrable f μ :=
      (hnorm_int.const_mul (δ k)).mono' hf_cont.aestronglyMeasurable
        (ae_of_all _ fun g ↦ by rw [Real.norm_of_nonneg (hf_nn g)]; exact hf_le g)
    calc ∫ g, f g ∂μ ≤ ∫ g, δ k * ‖g‖ ∂μ := integral_mono hf_int (hnorm_int.const_mul (δ k)) hf_le
      _ = δ k * ∫ g, ‖g‖ ∂μ := integral_const_mul (δ k) _
      _ = (2 : ℝ) ^ (-(k : ℝ)) * S := by rw [← hS_eq]
  · intro k _
    have hmax_pos : 0 < max (1 : ℝ) (L * S) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hlog_le : Real.logb 2 (max 1 (L * S)) ≤ (s₀ : ℝ) / 2 := by
      have hceil : 2 * Real.logb 2 (max 1 (L * S)) ≤ (s₀ : ℝ) := Nat.le_ceil _
      linarith
    have hLS_le : L * S ≤ (2 : ℝ) ^ ((s₀ : ℝ) / 2) := by
      calc L * S ≤ max 1 (L * S) := le_max_right 1 (L * S)
        _ = (2 : ℝ) ^ Real.logb 2 (max 1 (L * S)) :=
            (Real.rpow_logb two_pos one_lt_two.ne' hmax_pos).symm
        _ ≤ (2 : ℝ) ^ ((s₀ : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two hlog_le
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((s₀ : ℝ) / 2) := Real.rpow_pos_of_pos two_pos _
    have hmul_le : L * S * (2 : ℝ) ^ (-((s₀ : ℝ) / 2)) ≤ 1 := by
      rw [Real.rpow_neg zero_le_two, ← div_eq_mul_inv, div_le_one hpow_pos]
      exact hLS_le
    dsimp only [s, δ]
    rw [sub_eq_add_neg, Real.rpow_add two_pos, ← mul_assoc]
    calc L * S * (2 : ℝ) ^ (-((s₀ : ℝ) / 2)) * (2 : ℝ) ^ (-(k : ℝ))
        ≤ 1 * (2 : ℝ) ^ (-(k : ℝ)) :=
          mul_le_mul_of_nonneg_right hmul_le (Real.rpow_pos_of_pos two_pos _).le
      _ = (2 : ℝ) ^ (-(k : ℝ)) := one_mul _
  · intro A hA
    let K : ℕ := admissibleCard s₀
    have hK_rpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (admissibleCard_pos s₀)
    let pts : Fin (K + 1) → EuclideanSpace ℝ (Fin 2) := fun i ↦
      ((-1 : ℝ) + 2 * ((i.1 : ℝ) / (K : ℝ))) • EuclideanSpace.single 0 1
    have hpts_mem : ∀ i : Fin (K + 1), pts i ∈ T := fun i ↦ by
      rw [mem_unitBall_iff]; dsimp only [pts]
      rw [norm_smul, show ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 by simp, mul_one,
        Real.norm_eq_abs, abs_le]
      have hdiv_le : (i.1 : ℝ) / (K : ℝ) ≤ 1 :=
        (div_le_one hK_rpos).mpr (by exact_mod_cast Nat.lt_succ_iff.mp i.2)
      exact ⟨by linarith [show (0 : ℝ) ≤ (i.1 : ℝ) / (K : ℝ) by positivity], by linarith⟩
    obtain ⟨i, j, hij, hcell_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (K + 1) ↦ (⟨cellOf A s₀ (pts i), hA.cellOf_mem s₀ (hpts_mem i)⟩ : A s₀))
      (by rw [Fintype.card_coe, Fintype.card_fin]; exact Nat.lt_succ_of_le (hA.card_le s₀))
    have hcell : cellOf A s₀ (pts i) = cellOf A s₀ (pts j) := congrArg Subtype.val hcell_eq
    have hi_in := hA.mem_cellOf_self s₀ (hpts_mem i)
    have hj_in : pts j ∈ cellOf A s₀ (pts i) := hcell ▸ hA.mem_cellOf_self s₀ (hpts_mem j)
    have hdist : 2 / (K : ℝ) ≤ marginalStd μ (pts i - pts j) := by
      have hsub : pts i - pts j =
          (2 * ((i.1 : ℝ) - (j.1 : ℝ)) / (K : ℝ)) • EuclideanSpace.single 0 1 := by
        dsimp only [pts]; rw [← sub_smul]; congr 1; ring
      rw [hstd_eq, hsub, norm_smul,
        show ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 by simp, mul_one,
        Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos hK_rpos]
      have hge1 : (1 : ℝ) ≤ |(i.1 : ℝ) - (j.1 : ℝ)| := by
        rcases lt_or_gt_of_ne (fun h ↦ hij (Fin.ext h)) with hlt | hgt
        · have : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]; linarith
      calc 2 / (K : ℝ) = 2 * 1 / (K : ℝ) := by ring
        _ ≤ 2 * |(i.1 : ℝ) - (j.1 : ℝ)| / (K : ℝ) := by gcongr
    let k : ℕ := ⌈Real.logb 2 (max 2 (L₁ * S * (K : ℝ)))⌉₊ + 1
    refine ⟨k, Nat.succ_pos _, pts i, hpts_mem i, ?_⟩
    have hmax2_pos : 0 < max (2 : ℝ) (L₁ * S * (K : ℝ)) :=
      lt_of_lt_of_le two_pos (le_max_left _ _)
    have h2k_ge : 2 * (L₁ * S * (K : ℝ)) ≤ (2 : ℝ) ^ (k : ℝ) := by
      have hceil : Real.logb 2 (max 2 (L₁ * S * (K : ℝ))) + 1 ≤ (k : ℝ) := by
        dsimp only [k]; push_cast; linarith [Nat.le_ceil (Real.logb 2 (max 2 (L₁ * S * (K : ℝ))))]
      calc 2 * (L₁ * S * (K : ℝ))
          ≤ 2 * max 2 (L₁ * S * (K : ℝ)) := by gcongr; exact le_max_right _ _
        _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ Real.logb 2 (max 2 (L₁ * S * (K : ℝ))) := by
            rw [Real.rpow_one, Real.rpow_logb two_pos one_lt_two.ne' hmax2_pos]
        _ = (2 : ℝ) ^ (Real.logb 2 (max 2 (L₁ * S * (K : ℝ))) + 1) := by
            rw [← Real.rpow_add two_pos, add_comm]
        _ ≤ (2 : ℝ) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hceil
    have hlt_real : L₁ * S * (2 : ℝ) ^ (-(k : ℝ)) < 2 / (K : ℝ) := by
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ (k : ℝ) := Real.rpow_pos_of_pos two_pos _
      rw [Real.rpow_neg zero_le_two, ← div_eq_mul_inv, div_lt_div_iff₀ h2k_pos hK_rpos]
      have hpos_prod : 0 < L₁ * S * (K : ℝ) := by positivity
      linarith
    have h2s0_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((s₀ : ℝ) / 2) :=
      Real.one_le_rpow one_le_two (by positivity)
    have hterm0 : ENNReal.ofReal (2 / (K : ℝ)) ≤
        ∑' j', ENNReal.ofReal ((2 : ℝ) ^ (((s k + j' : ℕ) : ℝ) / 2)) *
          quasiEDiam (fun u v ↦ marginalStd μ (u - v)) (cellOf A (s k + j') (pts i)) := by
      have hle0 := le_tsum (f := fun j' : ℕ ↦
        ENNReal.ofReal ((2 : ℝ) ^ (((s k + j' : ℕ) : ℝ) / 2)) *
          quasiEDiam (fun u v ↦ marginalStd μ (u - v)) (cellOf A (s k + j') (pts i))) 0
      refine le_trans ?_ hle0
      dsimp only [s]
      rw [Nat.add_zero]
      calc ENNReal.ofReal (2 / (K : ℝ))
          = 1 * ENNReal.ofReal (2 / (K : ℝ)) := (one_mul _).symm
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((s₀ : ℝ) / 2)) *
              quasiEDiam (fun u v ↦ marginalStd μ (u - v)) (cellOf A s₀ (pts i)) :=
            mul_le_mul' (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal h2s0_ge1)
              ((ENNReal.ofReal_le_ofReal hdist).trans
                (ofReal_le_quasiEDiam (d := fun u v ↦ marginalStd μ (u - v)) hi_in hj_in))
    exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hlt_real).trans_le hterm0

/-- **Case-1 Counterexample 2** (`main.tex:1138-1144`, literal `B_2^d` chaining application):
for any `C > 0` and `s₀ : ℕ`, taking `μ = N(0, diag(M^2, 1))` on `ℝ^2` with `M = C * 2^(2^s₀) + 1`
satisfies `SatisfiesBasicAssumption μ (3^(1/4))`, has smallest eigenvalue `λ_2 = 1`, yet *every*
admissible partition sequence `A` of `unitBall 2` contains `t ∈ unitBall 2` with
`C < Δ_{L₂(μ)}(A_{s₀}(t))`. -/
theorem counterexample_literal_application_talagrand_mm (C : ℝ) (hC : 0 < C) (s₀ : ℕ) :
    ∃ (M : ℝ), 0 < M ∧
      let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (diagCov2 M)
      SatisfiesBasicAssumption μ ((3 : ℝ) ^ (1 / 4 : ℝ)) ∧
      orderedEigenvalue (TauCeti.covMatrix μ) 2 = 1 ∧
      ∀ (A : ℕ → Finset (Set (EuclideanSpace ℝ (Fin 2)))),
        IsAdmissiblePartitionSeq (unitBall 2) A →
        ∃ t ∈ unitBall 2,
          ENNReal.ofReal C <
            quasiEDiam (fun u v ↦ marginalStd μ (u - v)) (cellOf A s₀ t) := by
  let K : ℕ := admissibleCard s₀
  have hK_rpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (admissibleCard_pos s₀)
  refine ⟨C * (K : ℝ) + 1, by positivity, ?_⟩
  set M : ℝ := C * (K : ℝ) + 1; have hM_pos : 0 < M := by positivity
  have hM_ge1 : 1 ≤ M := by linarith [mul_nonneg hC.le hK_rpos.le]
  set μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (diagCov2 M)
  obtain ⟨hbasic, hvar⟩ := satisfiesBasicAssumption_diagGaussian hM_pos
  refine ⟨hbasic, ?_, fun A hA ↦ ?_⟩
  · have hcov : TauCeti.covMatrix μ = diagCov2 M :=
      TauCeti.Probability.covMatrix_multivariateGaussian 0 (diagCov2_posDef hM_pos).posSemidef
    have hpsd : (TauCeti.covMatrix μ).PosSemidef := hcov ▸ (diagCov2_posDef hM_pos).posSemidef
    have hsum := sum_orderedEigenvalue_eq_trace hpsd.isHermitian
    rw [Fin.sum_univ_two, show (TauCeti.covMatrix μ).trace = M ^ 2 + 1 by
      rw [hcov]; simp [diagCov2, Matrix.trace, Fin.sum_univ_two]] at hsum
    simp only [Fin.val_zero, Fin.val_one, zero_add] at hsum
    have hl1 : orderedEigenvalue (TauCeti.covMatrix μ) 1 = M ^ 2 := by
      rw [orderedEigenvalue_one_eq_opNorm (by norm_num) hpsd]
      refine le_antisymm (opNorm_le_of_forall_quadForm hpsd.isHermitian (sq_nonneg M) fun u hu ↦ ?_)
        ?_
      · rw [mem_unitSphere_iff] at hu
        rw [abs_of_nonneg (quadForm_nonneg_of_posSemidef hpsd u),
          ← marginalVar_eq_quadForm_covMatrix hbasic.1.memLp_two hbasic.1.2.2.1 u, hvar u]
        have hnorm : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by
          have := EuclideanSpace.norm_sq_eq u; rw [hu, one_pow, Fin.sum_univ_two] at this
          simpa [Real.norm_eq_abs, sq_abs] using this.symm
        nlinarith [sq_nonneg (u 1), show (1 : ℝ) ≤ M ^ 2 by nlinarith]
      · let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
        have hle := abs_inner_toEuclideanLin_le_opNorm (TauCeti.covMatrix μ) e₀ e₀
        have hq : quadForm (TauCeti.covMatrix μ) e₀ = M ^ 2 := by
          rw [← marginalVar_eq_quadForm_covMatrix hbasic.1.memLp_two hbasic.1.2.2.1 e₀, hvar e₀]
          simp [e₀]
        rw [show ‖e₀‖ = 1 by simp [e₀], mul_one, mul_one, ← quadForm_def, hq,
          abs_of_nonneg (sq_nonneg M)] at hle; exact hle
    have h2eq : (1 + 1 : ℕ) = 2 := rfl; rw [h2eq] at hsum; linarith
  · let pts : Fin (K + 1) → EuclideanSpace ℝ (Fin 2) := fun i ↦
      ((-1 : ℝ) + 2 * ((i.1 : ℝ) / (K : ℝ))) • EuclideanSpace.single 0 1
    have hpts_mem : ∀ i : Fin (K + 1), pts i ∈ unitBall 2 := fun i ↦ by
      rw [mem_unitBall_iff]; dsimp only [pts]
      rw [norm_smul, show ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 by simp, mul_one,
        Real.norm_eq_abs, abs_le]
      have hdiv_le : (i.1 : ℝ) / (K : ℝ) ≤ 1 :=
        (div_le_one hK_rpos).mpr (by exact_mod_cast Nat.lt_succ_iff.mp i.2)
      exact ⟨by linarith [show (0 : ℝ) ≤ (i.1 : ℝ) / (K : ℝ) by positivity], by linarith⟩
    obtain ⟨i, j, hij, hcell_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (K + 1) ↦ (⟨cellOf A s₀ (pts i), hA.cellOf_mem s₀ (hpts_mem i)⟩ : A s₀))
      (by rw [Fintype.card_coe, Fintype.card_fin]; exact Nat.lt_succ_of_le (hA.card_le s₀))
    have hcell : cellOf A s₀ (pts i) = cellOf A s₀ (pts j) := congrArg Subtype.val hcell_eq
    have hi_in := hA.mem_cellOf_self s₀ (hpts_mem i)
    have hj_in : pts j ∈ cellOf A s₀ (pts i) := hcell ▸ hA.mem_cellOf_self s₀ (hpts_mem j)
    have hdist : 2 * M / (K : ℝ) ≤ marginalStd μ (pts i - pts j) := by
      have hsub : pts i - pts j =
          (2 * ((i.1 : ℝ) - (j.1 : ℝ)) / (K : ℝ)) • EuclideanSpace.single 0 1 := by
        dsimp only [pts]; rw [← sub_smul]; congr 1; ring
      have hvar_sub : marginalVar μ (pts i - pts j) =
          (M * (2 * |(i.1 : ℝ) - (j.1 : ℝ)| / (K : ℝ))) ^ 2 := by
        rw [hvar, show (pts i - pts j) 0 = 2 * ((i.1 : ℝ) - (j.1 : ℝ)) / (K : ℝ) by rw [hsub]; simp,
          show (pts i - pts j) 1 = 0 by rw [hsub]; simp]
        ring_nf; rw [sq_abs]; ring
      rw [marginalStd_def, hvar_sub, Real.sqrt_sq (by positivity)]
      have hge1 : (1 : ℝ) ≤ |(i.1 : ℝ) - (j.1 : ℝ)| := by
        rcases lt_or_gt_of_ne (fun h ↦ hij (Fin.ext h)) with hlt | hgt
        · have : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]; linarith
      calc 2 * M / (K : ℝ) = M * (2 * 1 / (K : ℝ)) := by ring
        _ ≤ M * (2 * |(i.1 : ℝ) - (j.1 : ℝ)| / (K : ℝ)) := by gcongr
    have hC_lt : C < marginalStd μ (pts i - pts j) :=
      ((lt_div_iff₀ hK_rpos).mpr (by linarith)).trans_le hdist
    exact ⟨pts i, hpts_mem i, ((ENNReal.ofReal_lt_ofReal_iff (hC.trans hC_lt)).mpr hC_lt).trans_le
      (ofReal_le_quasiEDiam (d := fun u v ↦ marginalStd μ (u - v)) hi_in hj_in)⟩

end Counterexamples

end Papers.arxiv_2402_08288
