module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Zheng, Andrew Lamperski,
   "Non-Asymptotic Analysis of Classical Spectrum Estimators with $L$-mixing Time-series Data",
   arXiv:2410.02951, https://arxiv.org/abs/2410.02951v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_02951.Defs

import PaperLib.Statistics.TimeSeries.Mixing
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2410_02951.ErrataCounterexamples

/-!
# Estimator and Bias Counterexamples in `arXiv:2410.02951v2`

Standard-axiom disproofs of the literally false matrix-mixing and Bartlett/Welch bias inequalities
in `arXiv:2410.02951v2`:

- `Papers.arxiv_2410_02951.not_prop_mixingMatrices_literal`: disproof of literal
  `\label{prop:mixingMatrices}` for large Welch shift `K > M`.
- `Papers.arxiv_2410_02951.not_prop_bias_bartlett_q1`: disproof of literal Bartlett bias bound
  in `\label{prop:bias}` at $q = 1$.
- `Papers.arxiv_2410_02951.not_prop_bias_welch_literal`: disproof of literal Welch bias bound
  in `\label{prop:bias}` (even at $q = 2$).

## Source correspondence

Corresponds to Proposition 2 and Proposition 3 of `main.tex`
(`arXiv:2410.02951v2`).
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace Papers.arxiv_2410_02951

/-! ### Section 1: Estimator-specific norm helpers -/

section EstimatorDisproofHelpers

private noncomputable def realToMat1 : ℝ →ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 1 × Fin 1) where
  toFun x := WithLp.toLp 2 (fun _ : Fin 1 × Fin 1 ↦ (x : ℂ))
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp [Complex.real_smul]
  norm_map' _ := by simp [EuclideanSpace.norm_eq, Complex.norm_real, Real.sqrt_sq_eq_abs]

@[simp] private lemma realToMat1_apply (x : ℝ) :
    realToMat1 x = WithLp.toLp 2 (fun _ : Fin 1 × Fin 1 ↦ (x : ℂ)) := rfl

private lemma lpNorm_one_eq_integral_norm {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {f : Ω → E} (hf : Integrable f μ) :
    lpNorm μ 1 f = ∫ ω, ‖f ω‖ ∂μ := by
  rw [lpNorm_def, ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_eNorm,
    ← integral_norm_eq_lintegral_eNorm hf.aestronglyMeasurable]
  exact hf.aestronglyMeasurable

private lemma spectralNorm_fin_one {𝕜 : Type*} [RCLike 𝕜] (A : Matrix (Fin 1) (Fin 1) 𝕜) :
    spectralNorm A = ‖A 0 0‖ := by
  refine le_antisymm ?_ ?_
  · open scoped Matrix.Norms.Frobenius in
    have hle := spectralNorm_le_frobeniusNorm A
    have hfro : (‖A‖ : ℝ) = ‖A 0 0‖ := by
      rw [Matrix.frobenius_norm_def]; simp only [Fin.sum_univ_one, Fin.isValue, Real.rpow_two]
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
    exact hle.trans_eq hfro
  · let e₀ : EuclideanSpace 𝕜 (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : 𝕜))
    have he₀ : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.norm_eq]
    have hbound := (Matrix.toEuclideanLin (𝕜 := 𝕜) A).toContinuousLinearMap.le_opNorm e₀
    rw [he₀, mul_one, ← spectralNorm_def] at hbound
    have hval : ‖(Matrix.toEuclideanLin (𝕜 := 𝕜) A).toContinuousLinearMap e₀‖ = ‖A 0 0‖ := by
      rw [EuclideanSpace.norm_eq]; simp [e₀, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    exact hval ▸ hbound

private lemma mixingMatrices_rademacher_lower (M K : ℕ) (hM : 1 ≤ M) (hMK : M ≤ K) :
    let ℱplus : ℕ → MeasurableSpace (ℤ → Bool) := fun k ↦ futureSigma rademacherSeq ((k : ℤ) + 1)
    let y := causalFiniteMA rademacherSeq (fun _ ↦ 1) 1
    let w := welchFourierWeight (fun _ : Fin M ↦ (1 : ℝ)) 0
    let z := fun i ω ↦ matrixFrobeniusEquiv 1 (spectralMatrix y M K w i ω)
    ((M : ℝ) - 1) / 2 ≤ discMixingSum fairCoinProduct (fun i ↦ ℱplus (i * K + (M - 1))) z M := by
  have := isProbabilityMeasure_fairCoinProduct
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM0 : (M : ℝ) ≠ 0 := hM_pos.ne'
  have hMm1_nn : (0 : ℝ) ≤ (M : ℝ) - 1 := by linarith
  let ℱplus : ℕ → MeasurableSpace (ℤ → Bool) := fun k ↦ futureSigma rademacherSeq ((k : ℤ) + 1)
  let y := causalFiniteMA rademacherSeq (fun _ ↦ 1) 1
  let v : Fin M → ℝ := fun _ ↦ 1
  let w := welchFourierWeight v 0
  let z := fun i ω ↦ matrixFrobeniusEquiv 1 (spectralMatrix y M K w i ω)
  let 𝒢plus : ℕ → MeasurableSpace (ℤ → Bool) := fun i ↦ ℱplus (i * K + (M - 1))
  have hv_norm : ‖WithLp.toLp 2 v‖ = Real.sqrt M := by
    rw [EuclideanSpace.norm_eq]; simp [v]
  have hw_val : ∀ k : Fin M, w k = (((Real.sqrt M)⁻¹ : ℝ) : ℂ) := fun k ↦ by
    dsimp only [w]; rw [welchFourierWeight_def]; simp [v, hv_norm]
  have hz_eq : ∀ i ω, z i ω = realToMat1 ((M : ℝ)⁻¹ *
      (∑ k : Fin M, rademacherSeq ((i * K + k.1 : ℕ) : ℤ) ω) ^ 2) := fun i ω ↦ by
    ext ⟨a, b⟩; rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
    simp only [z, matrixFrobeniusEquiv_apply, spectralMatrix_def, outerProd_apply, spectralVec_def,
      WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      toComplexVec_apply, hw_val, y, causalFiniteMA_apply, Finset.sum_range_one, Nat.cast_zero,
      sub_zero, one_mul, realToMat1_apply, star_sum, star_mul', Complex.star_def,
      Complex.conj_ofReal]
    simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_sum]
    rw [← Complex.ofReal_mul]
    exact congrArg ((↑) : ℝ → ℂ) (by
      rw [← Finset.mul_sum, ← sq, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg M)])
  have hz_bdd : ∀ i ω, ‖z i ω‖ ≤ (M : ℝ) := fun i ω ↦ by
    rw [hz_eq i ω, realToMat1.norm_map, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity),
      abs_pow]
    have hsum : |∑ k : Fin M, rademacherSeq ((i * K + k.1 : ℕ) : ℤ) ω| ≤ (M : ℝ) := by
      calc |∑ k : Fin M, rademacherSeq ((i * K + k.1 : ℕ) : ℤ) ω|
          ≤ ∑ k : Fin M, |rademacherSeq ((i * K + k.1 : ℕ) : ℤ) ω| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin M, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ rademacherSeq_abs_le _ ω
        _ = (M : ℝ) := by simp
    calc (M : ℝ)⁻¹ * |∑ k : Fin M, rademacherSeq ((i * K + k.1 : ℕ) : ℤ) ω| ^ 2
        ≤ (M : ℝ)⁻¹ * (M : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hsum 2) (by positivity)
      _ = (M : ℝ) := by field_simp [hM0]
  have hz_sm : ∀ i : ℕ, StronglyMeasurable (z i) := fun i ↦ by
    rw [show z i = fun ω ↦ realToMat1 ((M : ℝ)⁻¹ *
        (∑ k : Fin M, rademacherSeq ((i * K + k.1 : ℕ) : ℤ) ω) ^ 2) from funext (hz_eq i)]
    refine realToMat1.continuous.comp_stronglyMeasurable ?_
    exact (measurable_const.mul ((Finset.measurable_sum Finset.univ fun k _ ↦
      rademacherSeq_measurable _).pow_const 2)).stronglyMeasurable
  have hz_zero_tail : ∀ ℓ : ℕ, ℓ ≠ 0 → discMixingCoeff fairCoinProduct 𝒢plus z (M : ℝ) ℓ = 0 := by
    intro ℓ hℓ
    refine discMixingCoeff_eq_zero_of_stronglyMeasurable
      (fun k ↦ futureSigma_le rademacherSeq_measurable _)
      (fun r ↦ Integrable.of_bound (hz_sm r).aestronglyMeasurable (M : ℝ)
        (Eventually.of_forall (hz_bdd r))) fun r hr ↦ ?_
    rw [show z r = fun ω ↦ realToMat1 ((M : ℝ)⁻¹ *
        (∑ k : Fin M, rademacherSeq ((r * K + k.1 : ℕ) : ℤ) ω) ^ 2) from funext (hz_eq r)]
    refine realToMat1.continuous.comp_stronglyMeasurable ?_
    refine (measurable_const.mul ((Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_futureSigma_of_le rademacherSeq ?_).pow_const 2)).stronglyMeasurable
    have hsub : (r - ℓ) * K + K ≤ r * K := by
      have h1 : (r - ℓ) + 1 ≤ r := by omega
      calc (r - ℓ) * K + K = ((r - ℓ) + 1) * K := by ring
        _ ≤ r * K := Nat.mul_le_mul_right K h1
    omega
  have hz0_ce : fairCoinProduct[z 0 | 𝒢plus 0] =ᵐ[fairCoinProduct] fun _ ↦ realToMat1 1 := by
    have hsm_past : StronglyMeasurable[pastSigma rademacherSeq ((M : ℤ) - 1)] (z 0) := by
      rw [show z 0 = fun ω ↦ realToMat1 ((M : ℝ)⁻¹ *
          (∑ k : Fin M, rademacherSeq ((0 * K + k.1 : ℕ) : ℤ) ω) ^ 2) from funext (hz_eq 0)]
      refine realToMat1.continuous.comp_stronglyMeasurable ?_
      exact (measurable_const.mul ((Finset.measurable_sum Finset.univ fun k _ ↦
        measurable_pastSigma_of_le rademacherSeq (by have := k.isLt; omega)).pow_const
        2)).stronglyMeasurable
    have h𝒢0 : 𝒢plus 0 = futureSigma rademacherSeq (((M : ℤ) - 1) + 1) := by
      dsimp only [𝒢plus, ℱplus]; congr 1; omega
    have hind : Indep (pastSigma rademacherSeq ((M : ℤ) - 1)) (𝒢plus 0) fairCoinProduct := by
      rw [h𝒢0]; exact indep_pastSigma_futureSigma rademacherSeq_measurable rademacherSeq_iIndepFun _
    have hce := condExp_eq_const_of_indep (futureSigma_le rademacherSeq_measurable _) hind hsm_past
      (Integrable.of_bound (hz_sm 0).aestronglyMeasurable (M : ℝ) (Eventually.of_forall (hz_bdd 0)))
    have hint_val : ∫ ω, z 0 ω ∂fairCoinProduct = realToMat1 1 := by
      have heq : z 0 = fun ω ↦ realToMat1.toContinuousLinearMap ((M : ℝ)⁻¹ *
          (∑ k : Fin M, rademacherSeq (k.1 : ℤ) ω) ^ 2) := by
        ext ω : 1; simp [hz_eq 0 ω]
      have hint_prod : ∀ a b : Fin M,
          Integrable (fun ω ↦ rademacherSeq (a.1 : ℤ) ω * rademacherSeq (b.1 : ℤ) ω)
            fairCoinProduct := fun a b ↦
        Integrable.of_bound
          ((rademacherSeq_measurable _).mul (rademacherSeq_measurable _)).aestronglyMeasurable 1
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact (mul_le_mul (rademacherSeq_abs_le _ ω) (rademacherSeq_abs_le _ ω)
              (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
      have hsq_exp : (fun ω ↦ (∑ k : Fin M, rademacherSeq (k.1 : ℤ) ω) ^ 2) =
          fun ω ↦ ∑ a : Fin M, ∑ b : Fin M,
            rademacherSeq (a.1 : ℤ) ω * rademacherSeq (b.1 : ℤ) ω := by
        ext ω; simp only [sq, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_comm
      have hint_sq : Integrable (fun ω ↦ (∑ k : Fin M, rademacherSeq (k.1 : ℤ) ω) ^ 2)
          fairCoinProduct := by
        rw [hsq_exp]
        exact integrable_finsetSum Finset.univ fun a _ ↦
          integrable_finsetSum Finset.univ fun b _ ↦ hint_prod a b
      have hsum_int : ∫ ω, (∑ k : Fin M, rademacherSeq (k.1 : ℤ) ω) ^ 2 ∂fairCoinProduct =
          (M : ℝ) := by
        rw [hsq_exp, integral_finsetSum Finset.univ fun a _ ↦
          integrable_finsetSum Finset.univ fun b _ ↦ hint_prod a b]
        have hrow : ∀ a : Fin M,
            (∫ ω, ∑ b : Fin M, rademacherSeq (a.1 : ℤ) ω * rademacherSeq (b.1 : ℤ) ω
              ∂fairCoinProduct) = 1 := fun a ↦ by
          rw [integral_finsetSum Finset.univ fun b _ ↦ hint_prod a b, Finset.sum_eq_single a]
          · simpa only [sq] using rademacherSeq_integral_sq (a.1 : ℤ)
          · intro b _ hba
            have hne : (a.1 : ℤ) ≠ (b.1 : ℤ) := fun heq ↦ hba (Fin.ext (by omega)).symm
            rw [(rademacherSeq_iIndepFun.indepFun hne).integral_fun_mul_eq_mul_integral
              (rademacherSeq_measurable _).aestronglyMeasurable
              (rademacherSeq_measurable _).aestronglyMeasurable,
              rademacherSeq_integral_zero, zero_mul]
          · intro habs; exact absurd (Finset.mem_univ a) habs
        simp_rw [hrow]; simp
      rw [heq, ContinuousLinearMap.integral_comp_comm _ (hint_sq.const_mul _),
        integral_const_mul, hsum_int, inv_mul_cancel₀ hM0]; rfl
    filter_upwards [hce] with ω hω; exact hω.trans hint_val
  let S : Finset ℤ := Finset.Ico (0 : ℤ) (M : ℤ)
  let E : Set (ℤ → Bool) := Set.pi (S : Set ℤ) fun _ ↦ ({true} : Set Bool)
  have hE_meas : MeasurableSet E :=
    MeasurableSet.pi S.countable_toSet fun _ _ ↦ measurableSet_singleton true
  have hE_prob : fairCoinProduct E = (2⁻¹ : ℝ≥0∞) ^ M := by
    let μb : Measure Bool :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
    have hprob_b : IsProbabilityMeasure μb := ⟨by
      simp [μb, ENNReal.inv_two_add_inv_two]⟩
    have hμb_true : μb ({true} : Set Bool) = 2⁻¹ := by
      simp [μb]
    rw [fairCoinProduct_def]
    change (Measure.infinitePi fun _ : ℤ ↦ μb) (Set.pi (S : Set ℤ) fun _ ↦ {true}) = _
    rw [Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton true)]
    simp only [hμb_true, Finset.prod_const, S, Int.card_Ico, sub_zero, Int.toNat_natCast]
  have hdiff_ae : (fun ω ↦ z 0 ω - (fairCoinProduct[z 0 | 𝒢plus (0 - 0)]) ω) =ᵐ[fairCoinProduct]
      fun ω ↦ z 0 ω - realToMat1 1 := by
    filter_upwards [hz0_ce] with ω hω; rw [Nat.sub_zero, hω]
  have hind_le : ∀ᵐ ω ∂fairCoinProduct,
      ‖E.indicator (fun _ ↦ ((M : ℝ) - 1)) ω‖ ≤
        ‖z 0 ω - (fairCoinProduct[z 0 | 𝒢plus (0 - 0)]) ω‖ := by
    filter_upwards [hdiff_ae] with ω hω
    rw [hω]
    by_cases hEω : ω ∈ E
    · have hrad : ∀ k : Fin M, rademacherSeq ((0 * K + k.1 : ℕ) : ℤ) ω = 1 := fun k ↦ by
        have hkS : ((0 * K + k.1 : ℕ) : ℤ) ∈ (S : Set ℤ) := by
          simp only [Finset.mem_coe, S, Finset.mem_Ico]; have := k.isLt; omega
        have htrue : ω ((0 * K + k.1 : ℕ) : ℤ) = true := hEω _ hkS
        rw [rademacherSeq_apply, htrue]; rfl
      have hz0E : z 0 ω = realToMat1 (M : ℝ) := by
        rw [hz_eq 0 ω]; congr 1
        simp_rw [hrad, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one]
        field_simp [hM0]
      rw [Set.indicator_of_mem hEω, hz0E, ← map_sub, realToMat1.norm_map]
    · rw [Set.indicator_of_notMem hEω, norm_zero]; exact norm_nonneg _
  have hp_ne0 : ENNReal.ofReal (M : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr hM_pos).ne'
  have hp_ne_top : ENNReal.ofReal (M : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hel_ind : eLpNorm (E.indicator fun _ ↦ ((M : ℝ) - 1)) (ENNReal.ofReal (M : ℝ))
      fairCoinProduct = ENNReal.ofReal (((M : ℝ) - 1) / 2) := by
    rw [eLpNorm_indicator_const hE_meas.nullMeasurableSet hp_ne0 hp_ne_top, hE_prob,
      ENNReal.toReal_ofReal hM_pos.le, ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul, mul_div_cancel₀ _ hM0, ENNReal.rpow_one,
      Real.eNorm_eq_ofReal_abs, abs_of_nonneg hMm1_nn,
      div_eq_mul_inv, ENNReal.ofReal_mul hMm1_nn, ENNReal.ofReal_inv_of_pos two_pos,
      ENNReal.ofReal_ofNat]
  have hel_ge : ENNReal.ofReal (((M : ℝ) - 1) / 2) ≤
      eLpNorm (fun ω ↦ z 0 ω - (fairCoinProduct[z 0 | 𝒢plus (0 - 0)]) ω)
        (ENNReal.ofReal (M : ℝ)) fairCoinProduct :=
    hel_ind ▸ eLpNorm_mono_ae (stronglyMeasurable_const.indicator hE_meas).aestronglyMeasurable
      hind_le
  have hfin : eLpNorm (fun ω ↦ z 0 ω - (fairCoinProduct[z 0 | 𝒢plus (0 - 0)]) ω)
      (ENNReal.ofReal (M : ℝ)) fairCoinProduct ≠ ⊤ := by
    have hmem0 : MemLp (z 0) (ENNReal.ofReal (M : ℝ)) fairCoinProduct :=
      MemLp.of_bound (hz_sm 0).aestronglyMeasurable (M : ℝ) (Eventually.of_forall (hz_bdd 0))
    have hmem1 : MemLp (fun _ : ℤ → Bool ↦ realToMat1 1) (ENNReal.ofReal (M : ℝ))
        fairCoinProduct := memLp_const _
    exact ((hmem0.sub hmem1).ae_eq hdiff_ae.symm).eLpNorm_ne_top
  have hlp_ge : ((M : ℝ) - 1) / 2 ≤ lpNorm fairCoinProduct (M : ℝ)
      (fun ω ↦ z 0 ω - (fairCoinProduct[z 0 | 𝒢plus (0 - 0)]) ω) := by
    rw [lpNorm_def]
    exact (ENNReal.toReal_ofReal (by positivity)).symm.trans_le
      (ENNReal.toReal_mono hfin hel_ge)
  dsimp only
  change ((M : ℝ) - 1) / 2 ≤ discMixingSum fairCoinProduct 𝒢plus z (M : ℝ)
  rw [discMixingSum_def, tsum_eq_single 0 hz_zero_tail]
  exact hlp_ge.trans (lpNorm_sub_condExp_le_discMixingCoeff_of_bound
    (fun r ↦ (hz_sm r).aestronglyMeasurable) (M : ℝ) hM_pos.le hz_bdd hM_ge1 le_rfl)

end EstimatorDisproofHelpers

/-! ### Section 2: Estimator and bias disproofs -/

/-- Disproof of the literal `discMixingSum` bound in `\label{prop:mixingMatrices}`
(`main.tex:583-586`): for large Welch shift `K > M`, the factor `M / K` shrinks the first RHS term
so the RHS grows as `O(√q)` while the `L^q` mixing coefficient of a squared Rademacher sum grows
linearly in `M = q` (`M = q = 20000, K = 10^8`: `LHS ≥ 9999.5`, `RHS < 7561`). -/
theorem not_prop_mixingMatrices_literal :
    ¬ (∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        {n M K : ℕ}, 1 ≤ n → 1 ≤ M → 1 ≤ K →
        ∀ (ℱ ℱplus : ℕ → MeasurableSpace Ω)
          (y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (R : ℤ → Matrix (Fin n) (Fin n) ℝ),
          IsDiscLMixing μ ℱ ℱplus y → IsZeroMeanDisc μ y →
          IsSecondOrderStationary μ y R →
          ∀ (s : ℝ), s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) → ∀ (w : Fin M → ℂ),
          ((K = M ∧ w = bartlettFourierWeight M s) ∨
            (∃ v : Fin M → ℝ, v ≠ 0 ∧ w = welchFourierWeight v s)) →
          ∀ (q : ℝ), 1 ≤ q →
          let z := fun i ω ↦ matrixFrobeniusEquiv n (spectralMatrix y M K w i ω)
          discMixingSum μ (fun i ↦ ℱplus (i * K + (M - 1))) z q ≤
            12 * Real.sqrt (2 * (2 * q - 1) * discMomentBound μ y (2 * q) *
                discMixingSum μ ℱplus y (2 * q)) *
              (4 * ((M : ℝ) / K) *
                Real.sqrt (2 * (2 * q - 1) * discMomentBound μ y (2 * q) *
                  discMixingSum μ ℱplus y (2 * q)) +
                contMixingSum μ (floorEmbed ℱplus) (floorEmbed y) (2 * q))) := by
  intro h
  have := isProbabilityMeasure_fairCoinProduct
  let M : ℕ := 20000
  let K : ℕ := 10 ^ 8
  let ℱ : ℕ → MeasurableSpace (ℤ → Bool) := fun k ↦ pastSigma rademacherSeq (k : ℤ)
  let ℱplus : ℕ → MeasurableSpace (ℤ → Bool) := fun k ↦ futureSigma rademacherSeq ((k : ℤ) + 1)
  let y := causalFiniteMA rademacherSeq (fun _ ↦ 1) 1
  let R := maAutocovariance (fun _ ↦ 1) 1 1
  let v : Fin M → ℝ := fun _ ↦ 1
  have hv : v ≠ 0 := fun h0 ↦ by simpa [v] using congr_fun h0 ⟨0, by norm_num [M]⟩
  let w := welchFourierWeight v 0
  obtain ⟨hy_mix, hy_zero, hy_stat⟩ := rademacherMA_facts (fun _ ↦ 1) 1
  have hbound := h fairCoinProduct (n := 1) (M := M) (K := K) le_rfl (by norm_num [M])
    (by norm_num [K]) ℱ ℱplus y R hy_mix hy_zero hy_stat 0 ⟨by norm_num, by norm_num⟩ w
    (Or.inr ⟨v, hv, rfl⟩) (M : ℝ) (by norm_num [M])
  dsimp only at hbound
  have hLHS : ((M : ℝ) - 1) / 2 ≤ discMixingSum fairCoinProduct
      (fun i ↦ ℱplus (i * K + (M - 1)))
      (fun i ω ↦ matrixFrobeniusEquiv 1 (spectralMatrix y M K w i ω)) (M : ℝ) :=
    mixingMatrices_rademacher_lower M K (by norm_num [M]) (by norm_num [M, K])
  obtain ⟨hM_y, hG_y⟩ := causalFiniteMA_one_bounds 1 zero_le_one rademacherSeq_measurable
    rademacherSeq_iIndepFun rademacherSeq_abs_le rademacherSeq_integral_zero
    (q := 2 * (M : ℝ)) (by norm_num [M])
  have hcont_y : contMixingSum fairCoinProduct (floorEmbed ℱplus) (floorEmbed y) (2 * (M : ℝ)) ≤
      2 := (contMixingSum_floorEmbed_le hy_mix (by norm_num [M])).trans (by linarith)
  have hM_nn := discMomentBound_nonneg fairCoinProduct y (2 * (M : ℝ))
  have hG_nn := discMixingSum_nonneg fairCoinProduct ℱplus y (2 * (M : ℝ))
  have hcont_nn := contMixingSum_nonneg fairCoinProduct (floorEmbed ℱplus) (floorEmbed y)
    (2 * (M : ℝ))
  have hsqrt_le : Real.sqrt (2 * (2 * (M : ℝ) - 1) *
      discMomentBound fairCoinProduct y (2 * (M : ℝ)) *
      discMixingSum fairCoinProduct ℱplus y (2 * (M : ℝ))) ≤ 283 := by
    have hprod : discMomentBound fairCoinProduct y (2 * (M : ℝ)) *
        discMixingSum fairCoinProduct ℱplus y (2 * (M : ℝ)) ≤ 1 := by nlinarith
    have hrad : 2 * (2 * (M : ℝ) - 1) * discMomentBound fairCoinProduct y (2 * (M : ℝ)) *
        discMixingSum fairCoinProduct ℱplus y (2 * (M : ℝ)) ≤ 283 ^ 2 := by
      rw [mul_assoc (2 * (2 * (M : ℝ) - 1))]
      have hcoef : 2 * (2 * (M : ℝ) - 1) = 79998 := by norm_num [M]
      rw [hcoef]; nlinarith
    calc Real.sqrt _ ≤ Real.sqrt (283 ^ 2) := Real.sqrt_le_sqrt hrad
      _ = 283 := Real.sqrt_sq (by norm_num)
  have hRHS_le : 12 * Real.sqrt (2 * (2 * (M : ℝ) - 1) *
        discMomentBound fairCoinProduct y (2 * (M : ℝ)) *
        discMixingSum fairCoinProduct ℱplus y (2 * (M : ℝ))) *
      (4 * ((M : ℝ) / K) * Real.sqrt (2 * (2 * (M : ℝ) - 1) *
          discMomentBound fairCoinProduct y (2 * (M : ℝ)) *
          discMixingSum fairCoinProduct ℱplus y (2 * (M : ℝ))) +
        contMixingSum fairCoinProduct (floorEmbed ℱplus) (floorEmbed y) (2 * (M : ℝ))) ≤
      12 * 283 * (4 * ((M : ℝ) / K) * 283 + 2) := by
    refine mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num))
      (add_le_add (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)) hcont_y)
      (by positivity) (by norm_num)
  have hlt : 12 * 283 * (4 * ((M : ℝ) / K) * 283 + 2) < ((M : ℝ) - 1) / 2 := by
    norm_num [M, K]
  exact not_le_of_gt hlt (hLHS.trans (hbound.trans hRHS_le))


/-- Disproof of the literal Bartlett bias bound in `\label{prop:bias}` (`main.tex:436-438`) at
`q = 1`: using `M_1(y)` instead of `M_2(y)` fails for a sparse-innovation MA(1) process
(`Ω = ℤ → Fin 200`, `M = k = 1, q = 1`: `LHS = 2`, `RHS ≤ 2 / 5`). -/
theorem not_prop_bias_bartlett_q1 :
    ¬ (∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        {n M k : ℕ}, 1 ≤ n → 1 ≤ M → 1 ≤ k →
        ∀ (ℱ ℱplus : ℕ → MeasurableSpace Ω)
          (y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (R : ℤ → Matrix (Fin n) (Fin n) ℝ),
          IsDiscLMixing μ ℱ ℱplus y → IsZeroMeanDisc μ y →
          IsSecondOrderStationary μ y R → Summable (fun d : ℤ ↦ spectralNorm (R d)) →
          ∀ (s : ℝ), s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) → ∀ (q : ℝ), 1 ≤ q →
          let w := bartlettFourierWeight M s
          let expEst : Matrix (Fin n) (Fin n) ℂ :=
            Matrix.of fun a b ↦ ∫ ω, spectralEstimator y M M w k ω a b ∂μ
          spectralNorm (powerSpectralDensity R s - expEst) ≤
            discMomentBound μ y q *
              (∑' d : ℤ, if M ≤ d.natAbs then discMixingCoeff μ ℱplus y 2 d.natAbs else 0) +
            (discMomentBound μ y q / M) *
              ∑' d : ℤ, if d.natAbs < M then
                (d.natAbs : ℝ) * discMixingCoeff μ ℱplus y 2 d.natAbs else 0) := by
  intro h
  let unif200 : Measure (Fin 200) := Measure.sum fun b : Fin 200 ↦ (200 : ℝ≥0∞)⁻¹ • Measure.dirac b
  have : IsProbabilityMeasure unif200 := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one, tsum_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)⟩
  have : ∀ _ : ℤ, IsProbabilityMeasure unif200 := fun _ ↦ inferInstance
  let μ200 : Measure (ℤ → Fin 200) := Measure.infinitePi fun _ : ℤ ↦ unif200
  let b0 : Fin 200 := ⟨0, by norm_num⟩
  let b1 : Fin 200 := ⟨1, by norm_num⟩
  have hb01 : b0 ≠ b1 := fun h01 ↦ by have := congrArg Fin.val h01; norm_num [b0, b1] at this
  let g : Fin 200 → ℝ := fun b ↦ if b = b0 then 10 else if b = b1 then -10 else 0
  let X : ℤ → (ℤ → Fin 200) → ℝ := fun r ω ↦ g (ω r)
  have hX_meas : ∀ n : ℤ, Measurable (X n) := fun n ↦
    (measurable_of_finite g).comp (measurable_pi_apply n)
  have hX_indep : iIndepFun X μ200 := iIndepFun_infinitePi
    (P := fun _ : ℤ ↦ unif200) (X := fun _ ↦ g) (fun _ ↦ measurable_of_finite _)
  have hX_bdd : ∀ n ω, |X n ω| ≤ 10 := fun n ω ↦ by dsimp only [X, g]; split_ifs <;> norm_num
  have hsplit_sum : ∀ (c0 c1 : ℝ),
      (∑ b : Fin 200, (if b = b0 then c0 else if b = b1 then c1 else 0)) = c0 + c1 := fun c0 c1 ↦ by
    have heq : ∀ b : Fin 200, (if b = b0 then c0 else if b = b1 then c1 else 0) =
        (if b = b0 then c0 else 0) + (if b = b1 then c1 else 0) := fun b ↦ by
      split_ifs with h0 h1 <;> [exact absurd (h0.symm.trans h1) hb01; ring; ring; ring]
    simp_rw [heq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, reduceIte]
  have hint_eval : ∀ (n : ℤ) (φ : Fin 200 → ℝ),
      ∫ ω, φ (ω n) ∂μ200 = ∑ b : Fin 200, (200 : ℝ)⁻¹ * φ b := fun n φ ↦ by
    rw [← integral_map (measurable_pi_apply n).aemeasurable
        (measurable_of_finite φ).aestronglyMeasurable, Measure.infinitePi_map_eval,
      integral_sum_measure Integrable.of_finite, tsum_fintype]
    refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [integral_smul_measure, integral_dirac]; simp
  have hX_zero : ∀ n : ℤ, ∫ ω, X n ω ∂μ200 = 0 := fun n ↦ by
    change ∫ ω, g (ω n) ∂μ200 = 0
    rw [hint_eval n g, ← Finset.mul_sum, hsplit_sum]; norm_num
  have hX_sq : ∀ n : ℤ, ∫ ω, (X n ω) ^ 2 ∂μ200 = 1 := fun n ↦ by
    change ∫ ω, (fun b ↦ g b ^ 2) (ω n) ∂μ200 = 1
    have hg2 : ∀ b : Fin 200, (g b) ^ 2 = if b = b0 then 100 else if b = b1 then 100 else 0 :=
      fun b ↦ by dsimp only [g]; split_ifs <;> norm_num
    rw [hint_eval n (fun b ↦ g b ^ 2)]; simp_rw [hg2, ← Finset.mul_sum, hsplit_sum]; norm_num
  have hX_abs : ∀ n : ℤ, ∫ ω, |X n ω| ∂μ200 = 1 / 10 := fun n ↦ by
    change ∫ ω, (fun b ↦ |g b|) (ω n) ∂μ200 = 1 / 10
    have hga : ∀ b : Fin 200, |g b| = if b = b0 then 10 else if b = b1 then 10 else 0 :=
      fun b ↦ by dsimp only [g]; split_ifs <;> norm_num
    rw [hint_eval n (fun b ↦ |g b|)]; simp_rw [hga, ← Finset.mul_sum, hsplit_sum]; norm_num
  have hX_int : ∀ n : ℤ, Integrable (X n) μ200 := fun n ↦
    Integrable.of_bound (hX_meas n).aestronglyMeasurable 10 (Eventually.of_forall (hX_bdd n))
  have hX_int2 : ∀ n : ℤ, Integrable (fun ω ↦ (X n ω) ^ 2) μ200 := fun n ↦
    Integrable.of_bound ((hX_meas n).pow_const 2).aestronglyMeasurable 100
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        exact (pow_le_pow_left₀ (abs_nonneg _) (hX_bdd n ω) 2).trans_eq (by norm_num))
  let ℱ : ℕ → MeasurableSpace (ℤ → Fin 200) := fun k ↦ pastSigma X (k : ℤ)
  let ℱplus : ℕ → MeasurableSpace (ℤ → Fin 200) := fun k ↦ futureSigma X ((k : ℤ) + 1)
  let y := causalFiniteMA X (fun _ ↦ 1) 2
  let R := maAutocovariance (fun _ ↦ 1) 2 1
  have hy_mix : IsDiscLMixing μ200 ℱ ℱplus y :=
    causalFiniteMA_isDiscLMixing (fun _ ↦ 1) 2 10 hX_meas hX_indep hX_bdd
  have hy_zero : IsZeroMeanDisc μ200 y := causalFiniteMA_isZeroMeanDisc (fun _ ↦ 1) 2 hX_int hX_zero
  have hy_stat : IsSecondOrderStationary μ200 y R :=
    causalFiniteMA_isSecondOrderStationary (fun _ ↦ 1) 2 1 hX_meas hX_indep hX_int2 hX_zero hX_sq
  have hR_zero : ∀ d : ℤ, d ∉ ({-1, 0, 1} : Finset ℤ) → R d = 0 := fun d hd ↦ by
    ext a b; rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
    simp only [R, maAutocovariance_apply, Matrix.zero_apply, one_mul, mul_one]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
    exact Finset.sum_eq_zero fun j hj ↦ by
      rw [Finset.mem_range] at hj; split_ifs with h <;> [omega; rfl]
  have hR_sum : Summable (fun d : ℤ ↦ spectralNorm (R d)) :=
    summable_of_ne_finset_zero (s := {-1, 0, 1}) fun d hd ↦ by
      rw [hR_zero d hd, spectralNorm_def]; simp
  have hbound := h μ200 (n := 1) (M := 1) (k := 1) le_rfl le_rfl le_rfl ℱ ℱplus y R
    hy_mix hy_zero hy_stat hR_sum 0 ⟨by norm_num, by norm_num⟩ 1 le_rfl
  dsimp only at hbound
  have hR_0 : R 0 0 0 = 2 := by
    simp only [R, maAutocovariance_apply, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, Nat.cast_zero, Nat.cast_one, one_mul, mul_one]; norm_num
  have hR_1 : R 1 0 0 = 1 := by
    simp only [R, maAutocovariance_apply, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, Nat.cast_zero, Nat.cast_one, one_mul, mul_one]; norm_num
  have hR_m1 : R (-1) 0 0 = 1 := by
    simp only [R, maAutocovariance_apply, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, Nat.cast_zero, Nat.cast_one, one_mul, mul_one]; norm_num
  have hΦ0 : powerSpectralDensity R 0 0 0 = 4 := by
    rw [powerSpectralDensity_def, tsum_eq_sum (s := {-1, 0, 1}) (fun d hd ↦ by
      rw [hR_zero d hd]; ext; simp)]
    simp [Finset.sum_insert, hR_m1, hR_0, hR_1]; norm_num
  have hy_int_prod : ∀ i j a b, Integrable (fun ω ↦ y i ω a * y j ω b) μ200 :=
    causalFiniteMA_integrable_mul (fun _ ↦ 1) 2 hX_meas hX_bdd
  have hexp_val : (Matrix.of fun a b ↦
      ∫ ω, spectralEstimator y 1 1 (bartlettFourierWeight 1 0) 1 ω a b ∂μ200) 0 0 = 2 := by
    have hest : ∀ ω, spectralEstimator y 1 1 (bartlettFourierWeight 1 0) 1 ω =
        spectralMatrix y 1 1 (bartlettFourierWeight 1 0) 0 ω := fun ω ↦ by
      simp [spectralEstimator_def]
    simp_rw [Matrix.of_apply, hest, hy_stat.integral_spectralMatrix_apply hy_int_prod]
    simp [bartlettFourierWeight_def, hR_0]
  have hLHS : spectralNorm (powerSpectralDensity R 0 - Matrix.of fun a b ↦
      ∫ ω, spectralEstimator y 1 1 (bartlettFourierWeight 1 0) 1 ω a b ∂μ200) = 2 := by
    rw [spectralNorm_fin_one, Matrix.sub_apply, hΦ0, hexp_val]; norm_num
  have hM1 : discMomentBound μ200 y 1 ≤ 1 / 5 := by
    have hel_r : ∀ r : ℕ, eLpNorm (y r) (ENNReal.ofReal 1) μ200 ≤ ENNReal.ofReal (1 / 5) :=
      fun r ↦ by
        have hint_r : Integrable (y r) μ200 := Integrable.of_bound
          ((hy_mix.adapted r).mono (hy_mix.pastFuture.le_past r)).aestronglyMeasurable 20
          (Eventually.of_forall fun ω ↦ (causalFiniteMA_norm_le (fun _ ↦ 1) 2 hX_bdd r ω).trans_eq
            (by simp; norm_num))
        have hlp_le : lpNorm μ200 1 (y r) ≤ 1 / 5 := by
          rw [lpNorm_one_eq_integral_norm hint_r]
          have hpt : ∀ ω, ‖y r ω‖ ≤ |X (r : ℤ) ω| + |X ((r : ℤ) - 1) ω| := fun ω ↦ by
            dsimp only [y]; rw [causalFiniteMA_def, realToEucl1.norm_map, Real.norm_eq_abs]
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
              sub_zero, Nat.cast_one, one_mul]
            exact abs_add_le _ _
          calc ∫ ω, ‖y r ω‖ ∂μ200
              ≤ ∫ ω, (|X (r : ℤ) ω| + |X ((r : ℤ) - 1) ω|) ∂μ200 :=
                integral_mono hint_r.norm ((hX_int _).abs.add (hX_int _).abs) hpt
            _ = 1 / 5 := by
                rw [integral_add (hX_int _).abs (hX_int _).abs, hX_abs, hX_abs]; norm_num
        have hne : eLpNorm (y r) (ENNReal.ofReal 1) μ200 ≠ ⊤ := by
          simpa using (memLp_one_iff_integrable.mpr hint_r).eLpNorm_ne_top
        rw [lpNorm_def] at hlp_le
        rw [← ENNReal.ofReal_toReal hne]; exact ENNReal.ofReal_le_ofReal hlp_le
    rw [discMomentBound_def, discMomentBoundENN_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (iSup_le hel_r)).trans_eq
      (ENNReal.toReal_ofReal (by norm_num))
  have hgamma : ∀ τ : ℕ, discMixingCoeff μ200 ℱplus y 2 τ =
      Real.sqrt (∑ j ∈ Finset.Ico τ 2, (1 : ℝ) ^ 2) := fun τ ↦ by
    simpa [y, one_mul] using causalFiniteMA_discMixingCoeff_two (fun _ ↦ 1) 2 1 hX_meas
      hX_indep ⟨10, hX_bdd⟩ hX_zero hX_sq τ
  have hsum_ge1 : (∑' d : ℤ, if 1 ≤ d.natAbs then discMixingCoeff μ200 ℱplus y 2 d.natAbs else 0) =
      2 := by
    have hsupp : ∀ d : ℤ, d ∉ ({-1, 1} : Finset ℤ) →
        (if 1 ≤ d.natAbs then discMixingCoeff μ200 ℱplus y 2 d.natAbs else 0) = 0 := fun d hd ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
      split_ifs with h1
      · rw [hgamma, Finset.Ico_eq_empty_of_le (by omega)]; simp
      · rfl
    rw [tsum_eq_sum (s := {-1, 1}) hsupp]
    have h1 : discMixingCoeff μ200 ℱplus y 2 1 = 1 := by
      rw [hgamma, show Finset.Ico 1 2 = {1} from by decide]; simp
    simp [Finset.sum_insert, h1]; norm_num
  have hsum_lt1 : (∑' d : ℤ, if d.natAbs < 1 then
      (d.natAbs : ℝ) * discMixingCoeff μ200 ℱplus y 2 d.natAbs else 0) = 0 := by
    rw [show (fun d : ℤ ↦ if d.natAbs < 1 then
        (d.natAbs : ℝ) * discMixingCoeff μ200 ℱplus y 2 d.natAbs else 0) = fun _ ↦ (0 : ℝ) from
      funext fun d ↦ by
        split_ifs with hd
        · simp [show d.natAbs = 0 by omega]
        · rfl]
    simp
  rw [hLHS, hsum_ge1, hsum_lt1] at hbound
  have := discMomentBound_nonneg μ200 y 1
  linarith

/-- Disproof of the literal Welch bias bound in `\label{prop:bias}` (`main.tex:441-443`), which
fails even at `q = 2` because the cross-term inner product `∑_{i=|d|}^{M-1} v_{i-|d|} v_i` can
be negative (`M = K = 4, k = 1, q = 2, v = ![1, -1, 1, -1]`: `RHS = -1 / 2 < 0 ≤ LHS`). -/
theorem not_prop_bias_welch_literal :
    ¬ (∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        {n M K k : ℕ}, 1 ≤ n → 1 ≤ M → 1 ≤ K → 1 ≤ k →
        ∀ (ℱ ℱplus : ℕ → MeasurableSpace Ω)
          (y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (R : ℤ → Matrix (Fin n) (Fin n) ℝ),
          IsDiscLMixing μ ℱ ℱplus y → IsZeroMeanDisc μ y →
          IsSecondOrderStationary μ y R → Summable (fun d : ℤ ↦ spectralNorm (R d)) →
          ∀ (s : ℝ), s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) →
          ∀ (v : Fin M → ℝ), v ≠ 0 → ∀ (q : ℝ), 1 ≤ q →
          let w := welchFourierWeight v s
          let expEst : Matrix (Fin n) (Fin n) ℂ :=
            Matrix.of fun a b ↦ ∫ ω, spectralEstimator y M K w k ω a b ∂μ
          spectralNorm (powerSpectralDensity R s - expEst) ≤
            discMomentBound μ y q *
              (∑' d : ℤ, if M ≤ d.natAbs then discMixingCoeff μ ℱplus y 2 d.natAbs else 0) +
            discMomentBound μ y q *
              ∑' d : ℤ, if d.natAbs < M then
                discMixingCoeff μ ℱplus y 2 d.natAbs *
                  ∑ i : Fin M, if h : d.natAbs ≤ i.1 then
                    v ⟨i.1 - d.natAbs, by omega⟩ * v i / ‖WithLp.toLp 2 v‖ ^ 2 else 0
              else 0) := by
  intro h
  have := isProbabilityMeasure_fairCoinProduct
  let ℱ : ℕ → MeasurableSpace (ℤ → Bool) := fun k ↦ pastSigma rademacherSeq (k : ℤ)
  let ℱplus : ℕ → MeasurableSpace (ℤ → Bool) := fun k ↦ futureSigma rademacherSeq ((k : ℤ) + 1)
  let coeff : ℕ → ℝ := fun j ↦ if j = 1 then 1 else 0
  let y := causalFiniteMA rademacherSeq coeff 2
  let R := maAutocovariance coeff 2 1
  let v : Fin 4 → ℝ := fun i ↦ if i.val % 2 = 0 then 1 else -1
  have hv : v ≠ 0 := fun h0 ↦ by have := congr_fun h0 0; norm_num [v] at this
  obtain ⟨hy_mix, hy_zero, hy_stat⟩ := rademacherMA_facts coeff 2
  have hR_sum : Summable (fun d : ℤ ↦ spectralNorm (R d)) :=
    summable_of_ne_finset_zero (s := {0}) fun d hd ↦ by
      have hd0 : d ≠ 0 := Finset.notMem_singleton.mp hd
      have h0 : R d = 0 := by
        ext a b; rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
        simp only [R, maAutocovariance_apply, Matrix.zero_apply, one_mul]
        exact Finset.sum_eq_zero fun j hj ↦ by
          rw [Finset.mem_range] at hj; split_ifs with h <;> [(simp [coeff]; omega); rfl]
      rw [h0, spectralNorm_def]; simp
  have hbound := h fairCoinProduct (n := 1) (M := 4) (K := 4) (k := 1) le_rfl (by norm_num)
    (by norm_num) le_rfl ℱ ℱplus y R hy_mix hy_zero hy_stat hR_sum 0 ⟨by norm_num, by norm_num⟩
    v hv 2 one_le_two
  dsimp only at hbound
  have hM2 : discMomentBound fairCoinProduct y 2 = 1 := by
    rw [causalFiniteMA_discMomentBound_two coeff 2 1
      rademacherSeq_measurable rademacherSeq_iIndepFun ⟨1, rademacherSeq_abs_le⟩
      rademacherSeq_integral_zero rademacherSeq_integral_sq]
    simp [coeff]
  have hgamma : ∀ τ : ℕ, discMixingCoeff fairCoinProduct ℱplus y 2 τ =
      Real.sqrt (∑ j ∈ Finset.Ico τ 2, (coeff j) ^ 2) := fun τ ↦ by
    simpa [y, one_mul] using causalFiniteMA_discMixingCoeff_two coeff 2 1
      rademacherSeq_measurable rademacherSeq_iIndepFun ⟨1, rademacherSeq_abs_le⟩
      rademacherSeq_integral_zero rademacherSeq_integral_sq τ
  have hg0 : discMixingCoeff fairCoinProduct ℱplus y 2 0 = 1 := by
    rw [hgamma]; simp [coeff]
  have hg1 : discMixingCoeff fairCoinProduct ℱplus y 2 1 = 1 := by
    rw [hgamma, show Finset.Ico 1 2 = {1} from by decide]; simp [coeff]
  have hg_ge2 : ∀ {τ : ℕ}, 2 ≤ τ → discMixingCoeff fairCoinProduct ℱplus y 2 τ = 0 :=
    fun hτ ↦ by rw [hgamma, Finset.Ico_eq_empty_of_le hτ]; simp
  have hv_norm2 : ‖WithLp.toLp 2 v‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [v]
  have hsum_ge4 : (∑' d : ℤ, if 4 ≤ d.natAbs then
      discMixingCoeff fairCoinProduct ℱplus y 2 d.natAbs else 0) = 0 := by
    rw [show (fun d : ℤ ↦ if 4 ≤ d.natAbs then
        discMixingCoeff fairCoinProduct ℱplus y 2 d.natAbs else 0) = fun _ ↦ (0 : ℝ) from
      funext fun d ↦ by
        split_ifs with h4
        · exact hg_ge2 (by omega)
        · rfl]
    simp
  have hsum_lt4 : (∑' d : ℤ, if d.natAbs < 4 then
      discMixingCoeff fairCoinProduct ℱplus y 2 d.natAbs *
        ∑ i : Fin 4, (if h : d.natAbs ≤ i.1 then
          v ⟨i.1 - d.natAbs, by omega⟩ * v i / ‖WithLp.toLp 2 v‖ ^ 2 else 0) else 0) = -1 / 2 := by
    have hsupp : ∀ d : ℤ, d ∉ ({-1, 0, 1} : Finset ℤ) →
        (if d.natAbs < 4 then discMixingCoeff fairCoinProduct ℱplus y 2 d.natAbs *
          ∑ i : Fin 4, (if h : d.natAbs ≤ i.1 then
            v ⟨i.1 - d.natAbs, by omega⟩ * v i / ‖WithLp.toLp 2 v‖ ^ 2 else 0) else 0) = 0 :=
      fun d hd ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
        split_ifs with hlt <;> [rw [hg_ge2 (by omega), zero_mul]; rfl]
    rw [tsum_eq_sum (s := {-1, 0, 1}) hsupp]
    simp only [Int.reduceNeg, hv_norm2, Fin.sum_univ_four]
    simp [hg0, hg1, v]; norm_num
  have hLHS_nn := spectralNorm_nonneg (powerSpectralDensity R 0 - Matrix.of fun a b ↦
    ∫ ω, spectralEstimator y 4 4 (welchFourierWeight v 0) 1 ω a b ∂fairCoinProduct)
  rw [hM2, hsum_ge4, hsum_lt4] at hbound
  linarith

end Papers.arxiv_2410_02951
