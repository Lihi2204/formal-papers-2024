module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Daunas, Iñaki Esnaola, Samir M.
   Perlaza, H. Vincent Poor, "Asymmetry of the Relative Entropy in the Regularization of
   Empirical Risk Minimization", arXiv:2410.02833, https://arxiv.org/abs/2410.02833. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_02833.Asymptotics

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Expected Empirical Risk of the Type-II ERM-RER Solution

This module formalizes Section VI and Appendices L–P of Daunas, Esnaola, Perlaza, and Poor (2024),
establishing the exact characterization, continuity, monotonicity, Jensen generalization-gap lower
bound, essential-infimum bounds, right-hand limit at $\lambda^\star_{Q, z}$, normalization bound,
and PAC $(\delta, \varepsilon)$-optimality of the expected empirical risk
$R_z(\bar{P}^{(Q)}_{z, \lambda})$ induced by `MeasureTheory.type2Optimal`.

## Main declarations

* `Papers.arxiv_2410_02833.integrable_type2Optimal`,
  `Papers.arxiv_2410_02833.expectedEmpiricalRisk_type2Optimal`,
  `Papers.arxiv_2410_02833.expectedEmpiricalRisk_type2Optimal_nonneg`: unconditional integrability
  of `L` against `type2Optimal Q L lam`, exact identity
  $R_z(\bar{P}^{(Q)}_{z, \lambda}) = \lambda - \bar{K}_{Q, z}(\lambda)$, and nonnegativity.
* `Papers.arxiv_2410_02833.continuousOn_expectedEmpiricalRisk_type2Optimal`,
  `Papers.arxiv_2410_02833.monotoneOn_expectedEmpiricalRisk_type2Optimal`,
  `Papers.arxiv_2410_02833.expectedEmpiricalRisk_type2Optimal_eq_iff`,
  `Papers.arxiv_2410_02833.strictMonoOn_expectedEmpiricalRisk_type2Optimal_iff`: continuity and
  monotonicity of $\lambda \mapsto R_z(\bar{P}^{(Q)}_{z, \lambda})$ on `type2LambdaSet Q L`, and
  equivalence of strict monotonicity with `IsSeparableRisk Q L`.
* `Papers.arxiv_2410_02833.mul_exp_klDiv_sub_one_le`,
  `Papers.arxiv_2410_02833.expectedEmpiricalRisk_type2Optimal_le_self`,
  `Papers.arxiv_2410_02833.expectedEmpiricalRisk_type2Optimal_eq_self_iff`: Jensen exponential
  lower bound on the risk reduction $R_z(Q) - R_z(\bar{P}^{(Q)}_{z, \lambda})$ and comparison
  $R_z(\bar{P}^{(Q)}_{z, \lambda}) \le R_z(Q)$ with equality iff `¬ IsSeparableRisk Q L`.
* `Papers.arxiv_2410_02833.deltaStar_le_expectedEmpiricalRisk_type2Optimal`,
  `Papers.arxiv_2410_02833.deltaStar_eq_expectedEmpiricalRisk_type2Optimal_iff`,
  `Papers.arxiv_2410_02833.expectedEmpiricalRisk_type2Optimal_le_add_deltaStar`,
  `Papers.arxiv_2410_02833.expectedEmpiricalRisk_type2Optimal_lt_add_deltaStar`,
  `Papers.arxiv_2410_02833.expectedEmpiricalRisk_type2Optimal_lt_add_deltaStar_iff`: two-sided
  bounds between $\delta^\star_{Q, z}$ and $\lambda + \delta^\star_{Q, z}$ with sharp equality
  and strictness characterizations.
* `Papers.arxiv_2410_02833.tendsto_expectedEmpiricalRisk_type2Optimal_nhdsWithin_lambdaStar`,
  `Papers.arxiv_2410_02833.normFun_le_self`: right-hand limit
  $\lim_{\lambda \to (\lambda^\star_{Q, z})^+} R_z(\bar{P}^{(Q)}_{z, \lambda}) =
  \lambda^\star_{Q, z} + \delta^\star_{Q, z}$ and upper bound $\bar{K}_{Q, z}(\lambda) \le \lambda$.
* `Papers.arxiv_2410_02833.exists_isDeltaEpsilonOptimal_type2Optimal`: existence of a positive
  regularization parameter $\lambda > 0$ making `type2Optimal Q L lam`
  $(\delta, \varepsilon)$-optimal whenever $\lambda^\star_{Q, z} = 0$,
  $\delta > \delta^\star_{Q, z}$, and $\varepsilon \in (0, 1)$.

## Source correspondence

* `\label{lemm_T2PropertiesEmpRiskSolution}`, `\label{EqCharExEmpRiskT2}`:
  `Papers.arxiv_2410_02833.integrable_type2Optimal`,
  `Papers.arxiv_2410_02833.expectedEmpiricalRisk_type2Optimal`,
  `Papers.arxiv_2410_02833.expectedEmpiricalRisk_type2Optimal_nonneg`.
* `\label{lemm_T2PropertiesEmpRisklambda}`:
  `Papers.arxiv_2410_02833.continuousOn_expectedEmpiricalRisk_type2Optimal`,
  `Papers.arxiv_2410_02833.monotoneOn_expectedEmpiricalRisk_type2Optimal`,
  `Papers.arxiv_2410_02833.expectedEmpiricalRisk_type2Optimal_eq_iff`,
  `Papers.arxiv_2410_02833.strictMonoOn_expectedEmpiricalRisk_type2Optimal_iff`.
* `\label{lemm_LowBoundGenGap}`, `\label{EqTheEqThatShallHaveANumber}`:
  `Papers.arxiv_2410_02833.mul_exp_klDiv_sub_one_le`.
* `\label{lemm_Type2InewRzPvsRzQ}`:
  `Papers.arxiv_2410_02833.expectedEmpiricalRisk_type2Optimal_le_self`,
  `Papers.arxiv_2410_02833.expectedEmpiricalRisk_type2Optimal_eq_self_iff`.
* `\label{lemm_Type2BoundDeltaStar}`:
  `Papers.arxiv_2410_02833.deltaStar_le_expectedEmpiricalRisk_type2Optimal`,
  `Papers.arxiv_2410_02833.deltaStar_eq_expectedEmpiricalRisk_type2Optimal_iff`,
  `Papers.arxiv_2410_02833.expectedEmpiricalRisk_type2Optimal_le_add_deltaStar`,
  `Papers.arxiv_2410_02833.expectedEmpiricalRisk_type2Optimal_lt_add_deltaStar`,
  `Papers.arxiv_2410_02833.expectedEmpiricalRisk_type2Optimal_lt_add_deltaStar_iff`.
* `\label{lemm_T2limlamzeroRz}`:
  `Papers.arxiv_2410_02833.tendsto_expectedEmpiricalRisk_type2Optimal_nhdsWithin_lambdaStar`.
* `\label{coro_T2PropertiesEmpRiskSolution}`, `\label{EqCoroExEmpRiskT2}`:
  `Papers.arxiv_2410_02833.normFun_le_self`.
* `\label{theo_DeltaEpsilonOp}`:
  `Papers.arxiv_2410_02833.exists_isDeltaEpsilonOptimal_type2Optimal`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Papers.arxiv_2410_02833

variable {M : Type*} [MeasurableSpace M]

section Characterization

/-- The empirical risk `L` is unconditionally integrable against `type2Optimal Q L lam` for every
`lam ∈ type2LambdaSet Q L`. -/
theorem integrable_type2Optimal {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    {lam : ℝ} (hlam : lam ∈ type2LambdaSet Q L) :
    Integrable L (type2Optimal Q L lam) := by
  rw [type2Optimal_def]
  exact integrable_type2Measure (isType2Param_normFun hlam)

/-- Closed-form characterization of the expected empirical risk of `type2Optimal Q L lam`:
`expectedEmpiricalRisk L (type2Optimal Q L lam) = lam - normFun Q L lam`. -/
theorem expectedEmpiricalRisk_type2Optimal {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {lam : ℝ} (hlam : lam ∈ type2LambdaSet Q L) :
    expectedEmpiricalRisk L (type2Optimal Q L lam) = lam - normFun Q L lam := by
  rw [type2Optimal_def]
  exact expectedEmpiricalRisk_type2Measure (isType2Param_normFun hlam)

/-- When `L` is `Q`-almost everywhere nonnegative, the expected empirical risk of
`type2Optimal Q L lam` is nonnegative for every `lam ∈ type2LambdaSet Q L`. -/
theorem expectedEmpiricalRisk_type2Optimal_nonneg {Q : Measure M} {L : M → ℝ}
    (hL0 : 0 ≤ᵐ[Q] L) {lam : ℝ} (hlam : lam ∈ type2LambdaSet Q L) :
    0 ≤ expectedEmpiricalRisk L (type2Optimal Q L lam) := by
  have hP_ac : type2Optimal Q L lam ≪ Q :=
    (mem_circleSet_iff.mp (type2Optimal_mem_circleSet hlam)).2.2
  rw [expectedEmpiricalRisk_def]
  exact integral_nonneg_of_ae (hP_ac.ae_le hL0)

end Characterization

section ContinuityAndMonotonicity

private lemma expectedEmpiricalRisk_type2Optimal_eq_const_of_ae {Q : Measure M} {L : M → ℝ}
    {a : ℝ} (ha : L =ᵐ[Q] fun _ ↦ a) {lam : ℝ} (hlam : lam ∈ type2LambdaSet Q L) :
    expectedEmpiricalRisk L (type2Optimal Q L lam) = a := by
  have _ : IsProbabilityMeasure (type2Optimal Q L lam) := isProbabilityMeasure_type2Optimal hlam
  have hP_ac : type2Optimal Q L lam ≪ Q :=
    (mem_circleSet_iff.mp (type2Optimal_mem_circleSet hlam)).2.2
  rw [expectedEmpiricalRisk_def, integral_congr_ae (hP_ac.ae_le ha), integral_const,
    probReal_univ, smul_eq_mul, one_mul]

private lemma expectedEmpiricalRisk_type2Optimal_le_and_eq_imp {Q : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} {lam₁ lam₂ : ℝ} (h₁ : lam₁ ∈ type2LambdaSet Q L)
    (h₂ : lam₂ ∈ type2LambdaSet Q L) (hlt : lam₁ < lam₂) :
    expectedEmpiricalRisk L (type2Optimal Q L lam₁) ≤
        expectedEmpiricalRisk L (type2Optimal Q L lam₂) ∧
      (expectedEmpiricalRisk L (type2Optimal Q L lam₁) =
          expectedEmpiricalRisk L (type2Optimal Q L lam₂) →
        ∀ᵐ p ∂(Q.prod Q), L p.1 = L p.2) := by
  let b₁ : ℝ := normFun Q L lam₁
  let b₂ : ℝ := normFun Q L lam₂
  have hb_lt : b₁ < b₂ := strictMonoOn_normFun L h₁ h₂ hlt
  have h₁' : IsType2Param Q L lam₁ b₁ := isType2Param_normFun h₁
  have h₂' : IsType2Param Q L lam₂ b₂ := isType2Param_normFun h₂
  obtain ⟨hlam₁_pos, _, hpos₁, hint₁, heq₁⟩ := isType2Param_iff.mp h₁'
  obtain ⟨hlam₂_pos, _, hpos₂, hint₂, heq₂⟩ := isType2Param_iff.mp h₂'
  let f₁ : M → ℝ := fun θ ↦ (b₁ + L θ)⁻¹
  let f₂ : M → ℝ := fun θ ↦ (b₂ + L θ)⁻¹
  have hf₁_eq_mul : f₁ = fun θ ↦ lam₁⁻¹ * (lam₁ / (b₁ + L θ)) := by
    ext θ
    dsimp only [f₁]
    rw [div_eq_mul_inv, inv_mul_cancel_left₀ hlam₁_pos.ne']
  have hf₂_eq_mul : f₂ = fun θ ↦ lam₂⁻¹ * (lam₂ / (b₂ + L θ)) := by
    ext θ
    dsimp only [f₂]
    rw [div_eq_mul_inv, inv_mul_cancel_left₀ hlam₂_pos.ne']
  have hf₁_int : Integrable f₁ Q := by
    rw [hf₁_eq_mul]
    exact hint₁.const_mul lam₁⁻¹
  have hf₂_int : Integrable f₂ Q := by
    rw [hf₂_eq_mul]
    exact hint₂.const_mul lam₂⁻¹
  have hf₁_int_eq : ∫ θ, f₁ θ ∂Q = lam₁⁻¹ := by
    rw [hf₁_eq_mul, integral_const_mul, heq₁, mul_one]
  have hf₂_int_eq : ∫ θ, f₂ θ ∂Q = lam₂⁻¹ := by
    rw [hf₂_eq_mul, integral_const_mul, heq₂, mul_one]
  have hf₁₂_ae : (fun θ ↦ f₁ θ * f₂ θ) =ᵐ[Q] fun θ ↦ (b₂ - b₁)⁻¹ * (f₁ θ - f₂ θ) := by
    filter_upwards [hpos₁, hpos₂] with θ hb₁p hb₂p
    dsimp only [f₁, f₂]
    have hdiff : b₂ - b₁ ≠ 0 := (sub_pos.mpr hb_lt).ne'
    field_simp [hb₁p.ne', hb₂p.ne', hdiff]
    ring
  have hf₁₂_int : Integrable (fun θ ↦ f₁ θ * f₂ θ) Q :=
    ((hf₁_int.sub hf₂_int).const_mul (b₂ - b₁)⁻¹).congr hf₁₂_ae.symm
  have hmul_int_eq : (b₂ - b₁) * ∫ θ, f₁ θ * f₂ θ ∂Q = lam₁⁻¹ - lam₂⁻¹ := by
    calc
      (b₂ - b₁) * ∫ θ, f₁ θ * f₂ θ ∂Q
          = ∫ θ, (b₂ - b₁) * (f₁ θ * f₂ θ) ∂Q := (integral_const_mul _ _).symm
      _ = ∫ θ, (f₁ θ - f₂ θ) ∂Q := by
            refine integral_congr_ae ?_
            filter_upwards [hf₁₂_ae] with θ hθ
            rw [hθ, mul_inv_cancel_left₀ (sub_pos.mpr hb_lt).ne']
      _ = lam₁⁻¹ - lam₂⁻¹ := by rw [integral_sub hf₁_int hf₂_int, hf₁_int_eq, hf₂_int_eq]
  let g : M × M → ℝ := fun p ↦ (f₁ p.1 - f₁ p.2) * (f₂ p.1 - f₂ p.2)
  have hg_expand : g = fun p ↦
      f₁ p.1 * f₂ p.1 - f₁ p.1 * f₂ p.2 - f₁ p.2 * f₂ p.1 + f₁ p.2 * f₂ p.2 := by
    ext p
    dsimp only [g]
    ring
  have ht₁_int : Integrable (fun p : M × M ↦ f₁ p.1 * f₂ p.1) (Q.prod Q) :=
    hf₁₂_int.comp_fst Q
  have ht₂_int : Integrable (fun p : M × M ↦ f₁ p.1 * f₂ p.2) (Q.prod Q) :=
    hf₁_int.mul_prod hf₂_int
  have ht₃_int : Integrable (fun p : M × M ↦ f₁ p.2 * f₂ p.1) (Q.prod Q) :=
    (hf₂_int.mul_prod hf₁_int).congr (Eventually.of_forall fun p ↦ mul_comm _ _)
  have ht₄_int : Integrable (fun p : M × M ↦ f₁ p.2 * f₂ p.2) (Q.prod Q) :=
    hf₁₂_int.comp_snd Q
  have ht12_int : Integrable (fun p : M × M ↦ f₁ p.1 * f₂ p.1 - f₁ p.1 * f₂ p.2) (Q.prod Q) :=
    ht₁_int.sub ht₂_int
  have ht123_int : Integrable
      (fun p : M × M ↦ f₁ p.1 * f₂ p.1 - f₁ p.1 * f₂ p.2 - f₁ p.2 * f₂ p.1) (Q.prod Q) :=
    ht12_int.sub ht₃_int
  have hg_int : Integrable g (Q.prod Q) := by
    rw [hg_expand]
    exact ht123_int.add ht₄_int
  have ht₁_eq : ∫ p : M × M, f₁ p.1 * f₂ p.1 ∂(Q.prod Q) = ∫ θ, f₁ θ * f₂ θ ∂Q := by
    rw [integral_fun_fst (fun θ ↦ f₁ θ * f₂ θ), probReal_univ, one_smul]
  have ht₄_eq : ∫ p : M × M, f₁ p.2 * f₂ p.2 ∂(Q.prod Q) = ∫ θ, f₁ θ * f₂ θ ∂Q := by
    rw [integral_fun_snd (fun θ ↦ f₁ θ * f₂ θ), probReal_univ, one_smul]
  have ht₂_eq : ∫ p : M × M, f₁ p.1 * f₂ p.2 ∂(Q.prod Q) = lam₁⁻¹ * lam₂⁻¹ := by
    rw [integral_prod_mul, hf₁_int_eq, hf₂_int_eq]
  have ht₃_eq : ∫ p : M × M, f₁ p.2 * f₂ p.1 ∂(Q.prod Q) = lam₁⁻¹ * lam₂⁻¹ := by
    calc
      ∫ p : M × M, f₁ p.2 * f₂ p.1 ∂(Q.prod Q)
          = ∫ p : M × M, f₂ p.1 * f₁ p.2 ∂(Q.prod Q) := by
            refine integral_congr_ae (Eventually.of_forall fun p ↦ mul_comm _ _)
      _ = lam₂⁻¹ * lam₁⁻¹ := by rw [integral_prod_mul, hf₂_int_eq, hf₁_int_eq]
      _ = lam₁⁻¹ * lam₂⁻¹ := mul_comm _ _
  have hg_int_eq :
      ∫ p, g p ∂(Q.prod Q) = 2 * ∫ θ, f₁ θ * f₂ θ ∂Q - 2 * (lam₁⁻¹ * lam₂⁻¹) := by
    rw [hg_expand, integral_add ht123_int ht₄_int, integral_sub ht12_int ht₃_int,
      integral_sub ht₁_int ht₂_int, ht₁_eq, ht₂_eq, ht₃_eq, ht₄_eq]
    ring
  have hg_ae_factor : ∀ᵐ p ∂(Q.prod Q),
      0 < f₁ p.1 * f₁ p.2 * f₂ p.1 * f₂ p.2 ∧
        g p = (L p.2 - L p.1) ^ 2 * (f₁ p.1 * f₁ p.2 * f₂ p.1 * f₂ p.2) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hpos₁,
      Measure.quasiMeasurePreserving_snd.ae hpos₁,
      Measure.quasiMeasurePreserving_fst.ae hpos₂,
      Measure.quasiMeasurePreserving_snd.ae hpos₂] with p hp₁1 hp₁2 hp₂1 hp₂2
    refine ⟨?_, ?_⟩
    · dsimp only [f₁, f₂]
      positivity
    · dsimp only [g, f₁, f₂]
      field_simp [hp₁1.ne', hp₁2.ne', hp₂1.ne', hp₂2.ne']
      ring
  have hg_nonneg : 0 ≤ᵐ[Q.prod Q] g := by
    filter_upwards [hg_ae_factor] with p ⟨hpos_prod, hfac⟩
    rw [hfac]
    exact mul_nonneg (sq_nonneg _) hpos_prod.le
  have hg_int_nn : 0 ≤ ∫ p, g p ∂(Q.prod Q) := integral_nonneg_of_ae hg_nonneg
  have hprod_le : lam₁⁻¹ * lam₂⁻¹ ≤ ∫ θ, f₁ θ * f₂ θ ∂Q := by linarith
  have hdiff_b_pos : 0 < b₂ - b₁ := sub_pos.mpr hb_lt
  have hprod_inv_pos : 0 < lam₁⁻¹ * lam₂⁻¹ :=
    mul_pos (inv_pos.mpr hlam₁_pos) (inv_pos.mpr hlam₂_pos)
  have hlam_inv_diff : lam₁⁻¹ - lam₂⁻¹ = (lam₂ - lam₁) * (lam₁⁻¹ * lam₂⁻¹) := by
    field_simp [hlam₁_pos.ne', hlam₂_pos.ne']
  have hle_scaled : (b₂ - b₁) * (lam₁⁻¹ * lam₂⁻¹) ≤ (lam₂ - lam₁) * (lam₁⁻¹ * lam₂⁻¹) := by
    calc
      (b₂ - b₁) * (lam₁⁻¹ * lam₂⁻¹) ≤ (b₂ - b₁) * ∫ θ, f₁ θ * f₂ θ ∂Q :=
        mul_le_mul_of_nonneg_left hprod_le hdiff_b_pos.le
      _ = lam₁⁻¹ - lam₂⁻¹ := hmul_int_eq
      _ = (lam₂ - lam₁) * (lam₁⁻¹ * lam₂⁻¹) := hlam_inv_diff
  have hb_diff_le : b₂ - b₁ ≤ lam₂ - lam₁ := le_of_mul_le_mul_right hle_scaled hprod_inv_pos
  have hrisk_le :
      expectedEmpiricalRisk L (type2Optimal Q L lam₁) ≤
        expectedEmpiricalRisk L (type2Optimal Q L lam₂) := by
    rw [expectedEmpiricalRisk_type2Optimal h₁, expectedEmpiricalRisk_type2Optimal h₂]
    linarith
  refine ⟨hrisk_le, fun hrisk_eq ↦ ?_⟩
  rw [expectedEmpiricalRisk_type2Optimal h₁, expectedEmpiricalRisk_type2Optimal h₂] at hrisk_eq
  have hmul_eq : (b₂ - b₁) * (lam₁⁻¹ * lam₂⁻¹) = (b₂ - b₁) * ∫ θ, f₁ θ * f₂ θ ∂Q := by
    calc
      (b₂ - b₁) * (lam₁⁻¹ * lam₂⁻¹) = (lam₂ - lam₁) * (lam₁⁻¹ * lam₂⁻¹) := by
        congr 1
        dsimp only [b₁, b₂]
        linarith
      _ = lam₁⁻¹ - lam₂⁻¹ := hlam_inv_diff.symm
      _ = (b₂ - b₁) * ∫ θ, f₁ θ * f₂ θ ∂Q := hmul_int_eq.symm
  have hint_eq : lam₁⁻¹ * lam₂⁻¹ = ∫ θ, f₁ θ * f₂ θ ∂Q :=
    mul_left_cancel₀ hdiff_b_pos.ne' hmul_eq
  have hg_zero : ∫ p, g p ∂(Q.prod Q) = 0 := by linarith
  have hg_ae0 : g =ᵐ[Q.prod Q] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hg_nonneg hg_int).mp hg_zero
  filter_upwards [hg_ae0, hg_ae_factor] with p hp0 ⟨hpos_prod, hfac⟩
  have hsq0 : (L p.2 - L p.1) ^ 2 = 0 := by
    have hmul0 : (L p.2 - L p.1) ^ 2 * (f₁ p.1 * f₁ p.2 * f₂ p.1 * f₂ p.2) = 0 := by
      simpa only [Pi.zero_apply, hfac] using hp0
    exact (mul_eq_zero.mp hmul0).resolve_right hpos_prod.ne'
  linarith [sq_eq_zero_iff.mp hsq0]

/-- On `type2LambdaSet Q L`, the expected empirical risk `lam ↦ expectedEmpiricalRisk L
(type2Optimal Q L lam)` is continuous. -/
theorem continuousOn_expectedEmpiricalRisk_type2Optimal {Q : Measure M} [IsProbabilityMeasure Q]
    (L : M → ℝ) :
    ContinuousOn (fun lam ↦ expectedEmpiricalRisk L (type2Optimal Q L lam))
      (type2LambdaSet Q L) :=
  (continuousOn_id.sub (continuousOn_normFun L)).congr fun _ hlam ↦
    expectedEmpiricalRisk_type2Optimal hlam

/-- On `type2LambdaSet Q L`, the expected empirical risk `lam ↦ expectedEmpiricalRisk L
(type2Optimal Q L lam)` is monotone nondecreasing. -/
theorem monotoneOn_expectedEmpiricalRisk_type2Optimal {Q : Measure M} [IsProbabilityMeasure Q]
    (L : M → ℝ) :
    MonotoneOn (fun lam ↦ expectedEmpiricalRisk L (type2Optimal Q L lam))
      (type2LambdaSet Q L) := by
  intro lam₁ h₁ lam₂ h₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact (expectedEmpiricalRisk_type2Optimal_le_and_eq_imp h₁ h₂ hlt).1

/-- For distinct feasible regularization parameters `lam₁ < lam₂` in `type2LambdaSet Q L`, the
expected empirical risk of `type2Optimal Q L` agrees at `lam₁` and `lam₂` if and only if `L` is
nonseparable with respect to `Q`. -/
theorem expectedEmpiricalRisk_type2Optimal_eq_iff {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} (hL0 : 0 ≤ᵐ[Q] L) {lam₁ lam₂ : ℝ} (h₁ : lam₁ ∈ type2LambdaSet Q L)
    (h₂ : lam₂ ∈ type2LambdaSet Q L) (hlt : lam₁ < lam₂) :
    expectedEmpiricalRisk L (type2Optimal Q L lam₁) =
        expectedEmpiricalRisk L (type2Optimal Q L lam₂) ↔
      ¬ IsSeparableRisk Q L := by
  constructor
  · intro heq
    have hae_prod := (expectedEmpiricalRisk_type2Optimal_le_and_eq_imp h₁ h₂ hlt).2 heq
    have hae_ae : ∀ᵐ x ∂Q, ∀ᵐ y ∂Q, L x = L y := Measure.ae_ae_of_ae_prod hae_prod
    obtain ⟨x₀, hx₀⟩ := hae_ae.exists
    obtain ⟨y₀, hy₀_nn, hy₀_eq⟩ := (hL0.and hx₀).exists
    have hx₀_nn : 0 ≤ L x₀ := hy₀_eq ▸ hy₀_nn
    exact (not_isSeparableRisk_iff_exists_ae_eq_const hL0).mpr
      ⟨L x₀, hx₀_nn, hx₀.mono fun _ hy ↦ hy.symm⟩
  · intro hnot
    obtain ⟨a, _, ha⟩ := (not_isSeparableRisk_iff_exists_ae_eq_const hL0).mp hnot
    rw [expectedEmpiricalRisk_type2Optimal_eq_const_of_ae ha h₁,
      expectedEmpiricalRisk_type2Optimal_eq_const_of_ae ha h₂]

/-- The expected empirical risk `lam ↦ expectedEmpiricalRisk L (type2Optimal Q L lam)` is
strictly increasing on `type2LambdaSet Q L` if and only if `L` is separable with respect to `Q`. -/
theorem strictMonoOn_expectedEmpiricalRisk_type2Optimal_iff {Q : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) :
    StrictMonoOn (fun lam ↦ expectedEmpiricalRisk L (type2Optimal Q L lam))
        (type2LambdaSet Q L) ↔
      IsSeparableRisk Q L := by
  constructor
  · intro hstrict
    obtain ⟨lam₁, h₁⟩ := nonempty_type2LambdaSet hLm hL0
    have hlt : lam₁ < lam₁ + 1 := lt_add_one lam₁
    have h₂ : lam₁ + 1 ∈ type2LambdaSet Q L := mem_type2LambdaSet_of_le hLm hL0 h₁ hlt.le
    have hne : expectedEmpiricalRisk L (type2Optimal Q L lam₁) ≠
        expectedEmpiricalRisk L (type2Optimal Q L (lam₁ + 1)) :=
      (hstrict h₁ h₂ hlt).ne
    exact not_not.mp ((expectedEmpiricalRisk_type2Optimal_eq_iff hL0 h₁ h₂ hlt).not.mp hne)
  · intro hsep lam₁ h₁ lam₂ h₂ hlt
    have hle := monotoneOn_expectedEmpiricalRisk_type2Optimal L h₁ h₂ hlt.le
    refine lt_of_le_of_ne hle fun heq ↦
      ((expectedEmpiricalRisk_type2Optimal_eq_iff hL0 h₁ h₂ hlt).mp heq) hsep

end ContinuityAndMonotonicity

section GeneralizationGapAndComparison

/-- Jensen exponential lower bound on the expected empirical risk reduction: for `Q`-integrable
`L` and `lam ∈ type2LambdaSet Q L`,
`lam * (Real.exp (InformationTheory.klDiv Q (type2Optimal Q L lam)).toReal - 1) ≤
  expectedEmpiricalRisk L Q - expectedEmpiricalRisk L (type2Optimal Q L lam)`. -/
theorem mul_exp_klDiv_sub_one_le {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hLQ : Integrable L Q) {lam : ℝ} (hlam : lam ∈ type2LambdaSet Q L) :
    lam * (Real.exp (InformationTheory.klDiv Q (type2Optimal Q L lam)).toReal - 1) ≤
      expectedEmpiricalRisk L Q - expectedEmpiricalRisk L (type2Optimal Q L lam) := by
  have hparam : IsType2Param Q L lam (normFun Q L lam) := isType2Param_normFun hlam
  have hkl : InformationTheory.klDiv Q (type2Optimal Q L lam) ≠ ⊤ := by
    rw [type2Optimal_def]
    exact klDiv_Q_type2Measure_ne_top_of_integrable hparam hLQ
  have _ : IsProbabilityMeasure (type2Optimal Q L lam) := isProbabilityMeasure_type2Optimal hlam
  have hQP_ac : Q ≪ type2Optimal Q L lam :=
    (mem_circleSet_iff.mp (type2Optimal_mem_circleSet hlam)).2.1
  have hllr_int : Integrable (llr Q (type2Optimal Q L lam)) Q :=
    (InformationTheory.klDiv_ne_top_iff.mp hkl).2
  have hkl_val :
      (InformationTheory.klDiv Q (type2Optimal Q L lam)).toReal =
        ∫ θ, llr Q (type2Optimal Q L lam) θ ∂Q := by
    rw [InformationTheory.toReal_klDiv hQP_ac hllr_int, probReal_univ, probReal_univ,
      add_sub_cancel_right]
  have hexp_ae : (fun θ ↦ Real.exp (llr Q (type2Optimal Q L lam) θ)) =ᵐ[Q]
      fun θ ↦ (normFun Q L lam + L θ) / lam := by
    have hllr_ae : llr Q (type2Optimal Q L lam) =ᵐ[Q]
        fun θ ↦ Real.log ((normFun Q L lam + L θ) / lam) := by
      rw [type2Optimal_def]
      exact llr_Q_type2Measure hparam
    filter_upwards [hllr_ae, hparam.2.2.1] with θ hllr hpos
    rw [hllr, Real.exp_log (div_pos hpos hparam.1)]
  have hexp_int : Integrable (Real.exp ∘ llr Q (type2Optimal Q L lam)) Q :=
    (((integrable_const (normFun Q L lam)).add hLQ).div_const lam).congr hexp_ae.symm
  have hjensen := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all Q fun _ ↦ Set.mem_univ _) hllr_int hexp_int
  have hrhs_eq :
      ∫ θ, Real.exp (llr Q (type2Optimal Q L lam) θ) ∂Q =
        (normFun Q L lam + expectedEmpiricalRisk L Q) / lam := by
    calc
      ∫ θ, Real.exp (llr Q (type2Optimal Q L lam) θ) ∂Q
          = ∫ θ, (normFun Q L lam + L θ) / lam ∂Q := integral_congr_ae hexp_ae
      _ = (∫ θ, (normFun Q L lam + L θ) ∂Q) / lam := integral_div lam _
      _ = (normFun Q L lam + expectedEmpiricalRisk L Q) / lam := by
            rw [integral_add (integrable_const _) hLQ, integral_const, probReal_univ,
              smul_eq_mul, one_mul, expectedEmpiricalRisk_def]
  rw [← hkl_val] at hjensen
  change Real.exp (InformationTheory.klDiv Q (type2Optimal Q L lam)).toReal ≤
      ∫ θ, Real.exp (llr Q (type2Optimal Q L lam) θ) ∂Q at hjensen
  rw [hrhs_eq] at hjensen
  have hmul := mul_le_mul_of_nonneg_left hjensen hparam.1.le
  rw [mul_div_cancel₀ _ hparam.1.ne'] at hmul
  rw [expectedEmpiricalRisk_type2Optimal hlam]
  linarith

/-- For `Q`-integrable `L` and `lam ∈ type2LambdaSet Q L`, the Type-II optimal measure has
expected empirical risk at most that of the prior `Q`. -/
theorem expectedEmpiricalRisk_type2Optimal_le_self {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} (hLQ : Integrable L Q) {lam : ℝ} (hlam : lam ∈ type2LambdaSet Q L) :
    expectedEmpiricalRisk L (type2Optimal Q L lam) ≤ expectedEmpiricalRisk L Q := by
  have hgap := mul_exp_klDiv_sub_one_le hLQ hlam
  have hlam_pos : 0 < lam := (isType2Param_normFun hlam).1
  have hexp_ge : 1 ≤ Real.exp (InformationTheory.klDiv Q (type2Optimal Q L lam)).toReal :=
    Real.one_le_exp ENNReal.toReal_nonneg
  have hnn : 0 ≤ lam * (Real.exp (InformationTheory.klDiv Q (type2Optimal Q L lam)).toReal - 1) :=
    mul_nonneg hlam_pos.le (sub_nonneg.mpr hexp_ge)
  linarith

/-- For `Q`-integrable `Q`-a.e. nonnegative `L` and `lam ∈ type2LambdaSet Q L`, equality
`expectedEmpiricalRisk L (type2Optimal Q L lam) = expectedEmpiricalRisk L Q` holds if and only
if `L` is nonseparable with respect to `Q`. -/
theorem expectedEmpiricalRisk_type2Optimal_eq_self_iff {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} (hL0 : 0 ≤ᵐ[Q] L) (hLQ : Integrable L Q) {lam : ℝ}
    (hlam : lam ∈ type2LambdaSet Q L) :
    expectedEmpiricalRisk L (type2Optimal Q L lam) = expectedEmpiricalRisk L Q ↔
      ¬ IsSeparableRisk Q L := by
  constructor
  · intro heq
    have hgap := mul_exp_klDiv_sub_one_le hLQ hlam
    have hparam : IsType2Param Q L lam (normFun Q L lam) := isType2Param_normFun hlam
    have hexp_le : Real.exp (InformationTheory.klDiv Q (type2Optimal Q L lam)).toReal ≤ 1 := by
      have hmul_le :
          lam * (Real.exp (InformationTheory.klDiv Q (type2Optimal Q L lam)).toReal - 1) ≤ 0 := by
        linarith
      have hsub_le :
          Real.exp (InformationTheory.klDiv Q (type2Optimal Q L lam)).toReal - 1 ≤ 0 :=
        nonpos_of_mul_nonpos_right hmul_le hparam.1
      linarith
    have htoReal_le : (InformationTheory.klDiv Q (type2Optimal Q L lam)).toReal ≤ 0 :=
      Real.exp_le_one_iff.mp hexp_le
    have htoReal_zero : (InformationTheory.klDiv Q (type2Optimal Q L lam)).toReal = 0 :=
      le_antisymm htoReal_le ENNReal.toReal_nonneg
    have hkl_ne : InformationTheory.klDiv Q (type2Optimal Q L lam) ≠ ⊤ := by
      rw [type2Optimal_def]
      exact klDiv_Q_type2Measure_ne_top_of_integrable hparam hLQ
    have hkl_zero : InformationTheory.klDiv Q (type2Optimal Q L lam) = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp htoReal_zero |>.resolve_right hkl_ne
    have _ : IsProbabilityMeasure (type2Optimal Q L lam) := isProbabilityMeasure_type2Optimal hlam
    have hQ_eq : Q = type2Optimal Q L lam := InformationTheory.klDiv_eq_zero_iff.mp hkl_zero
    have hrn_eq : (type2Optimal Q L lam).rnDeriv Q =ᵐ[Q] 1 := by
      rw [← hQ_eq]
      exact Measure.rnDeriv_self Q
    have hae_const : L =ᵐ[Q] fun _ ↦ lam - normFun Q L lam := by
      filter_upwards [toReal_rnDeriv_type2Optimal hlam, hrn_eq, hparam.2.2.1] with θ htoReal
        hrn hpos
      have htoReal1 : ((type2Optimal Q L lam).rnDeriv Q θ).toReal = 1 := by
        rw [hrn]
        simp
      have hdiv1 : lam / (normFun Q L lam + L θ) = 1 := htoReal.symm.trans htoReal1
      have hden : normFun Q L lam + L θ = lam := by
        rw [div_eq_one_iff_eq hpos.ne'] at hdiv1
        exact hdiv1.symm
      linarith
    have hnonneg : 0 ≤ lam - normFun Q L lam := by
      rw [← expectedEmpiricalRisk_type2Optimal hlam]
      exact expectedEmpiricalRisk_type2Optimal_nonneg hL0 hlam
    exact (not_isSeparableRisk_iff_exists_ae_eq_const hL0).mpr
      ⟨lam - normFun Q L lam, hnonneg, hae_const⟩
  · intro hnot
    obtain ⟨a, _, ha⟩ := (not_isSeparableRisk_iff_exists_ae_eq_const hL0).mp hnot
    rw [expectedEmpiricalRisk_type2Optimal_eq_const_of_ae ha hlam, expectedEmpiricalRisk_def,
      integral_congr_ae ha, integral_const, probReal_univ, smul_eq_mul, one_mul]

end GeneralizationGapAndComparison

section DeltaStarBoundsAndLimits

/-- Essential-infimum lower bound: `deltaStar Q L ≤ expectedEmpiricalRisk L (type2Optimal Q L lam)`
whenever `0 ≤ᵐ[Q] L` and `lam ∈ type2LambdaSet Q L`. -/
theorem deltaStar_le_expectedEmpiricalRisk_type2Optimal {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} (hL0 : 0 ≤ᵐ[Q] L) {lam : ℝ} (hlam : lam ∈ type2LambdaSet Q L) :
    deltaStar Q L ≤ expectedEmpiricalRisk L (type2Optimal Q L lam) := by
  have _ : IsProbabilityMeasure (type2Optimal Q L lam) := isProbabilityMeasure_type2Optimal hlam
  have hL_int : Integrable L (type2Optimal Q L lam) := integrable_type2Optimal hlam
  have hP_ac : type2Optimal Q L lam ≪ Q :=
    (mem_circleSet_iff.mp (type2Optimal_mem_circleSet hlam)).2.2
  have hae : ∀ᵐ θ ∂(type2Optimal Q L lam), deltaStar Q L ≤ L θ :=
    hP_ac.ae_le (ae_deltaStar_le hL0)
  calc
    deltaStar Q L = ∫ _, deltaStar Q L ∂(type2Optimal Q L lam) := by simp
    _ ≤ ∫ θ, L θ ∂(type2Optimal Q L lam) := integral_mono_ae (integrable_const _) hL_int hae
    _ = expectedEmpiricalRisk L (type2Optimal Q L lam) := (expectedEmpiricalRisk_def _ _).symm

/-- Equality `deltaStar Q L = expectedEmpiricalRisk L (type2Optimal Q L lam)` holds if and only
if `L` is nonseparable with respect to `Q`. -/
theorem deltaStar_eq_expectedEmpiricalRisk_type2Optimal_iff {Q : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} (hL0 : 0 ≤ᵐ[Q] L) {lam : ℝ}
    (hlam : lam ∈ type2LambdaSet Q L) :
    deltaStar Q L = expectedEmpiricalRisk L (type2Optimal Q L lam) ↔ ¬ IsSeparableRisk Q L := by
  constructor
  · intro heq
    have _ : IsProbabilityMeasure (type2Optimal Q L lam) := isProbabilityMeasure_type2Optimal hlam
    have hL_int : Integrable L (type2Optimal Q L lam) := integrable_type2Optimal hlam
    have hP_ac : type2Optimal Q L lam ≪ Q :=
      (mem_circleSet_iff.mp (type2Optimal_mem_circleSet hlam)).2.2
    have hQ_ac : Q ≪ type2Optimal Q L lam :=
      (mem_circleSet_iff.mp (type2Optimal_mem_circleSet hlam)).2.1
    have hdiff_nn : 0 ≤ᵐ[type2Optimal Q L lam] fun θ ↦ L θ - deltaStar Q L :=
      Eventually.mono (hP_ac.ae_le (ae_deltaStar_le hL0)) fun _ h ↦ sub_nonneg.mpr h
    have hdiff_int : Integrable (fun θ ↦ L θ - deltaStar Q L) (type2Optimal Q L lam) :=
      hL_int.sub (integrable_const _)
    have hdiff_zero : ∫ θ, (L θ - deltaStar Q L) ∂(type2Optimal Q L lam) = 0 := by
      rw [integral_sub hL_int (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
        one_mul, ← expectedEmpiricalRisk_def, ← heq, sub_self]
    have hae_P : (fun θ ↦ L θ - deltaStar Q L) =ᵐ[type2Optimal Q L lam] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hdiff_nn hdiff_int).mp hdiff_zero
    have hae_Q : L =ᵐ[Q] fun _ ↦ deltaStar Q L := by
      filter_upwards [hQ_ac.ae_le hae_P] with θ hθ
      change L θ - deltaStar Q L = 0 at hθ
      linarith
    exact (not_isSeparableRisk_iff_exists_ae_eq_const hL0).mpr
      ⟨deltaStar Q L, deltaStar_nonneg Q L, hae_Q⟩
  · intro hnot
    obtain ⟨a, ha0, ha⟩ := (not_isSeparableRisk_iff_exists_ae_eq_const hL0).mp hnot
    have hdelta : deltaStar Q L = a := by
      refine (deltaStar_eq_iff hL0).mpr ⟨ha0, ha.mono fun _ h ↦ h.ge, fun ε hε hnull ↦ ?_⟩
      have hcompl : Q (sublevelRiskSet L (a + ε))ᶜ = 0 := by
        refine ae_iff.mp ?_
        filter_upwards [ha] with θ hθ
        rw [mem_sublevelRiskSet_iff, hθ]
        linarith
      have huniv : Q Set.univ = 0 := by
        refine le_antisymm ?_ bot_le
        calc
          Q Set.univ ≤ Q (sublevelRiskSet L (a + ε)) + Q (sublevelRiskSet L (a + ε))ᶜ := by
            rw [← Set.union_compl_self (sublevelRiskSet L (a + ε))]
            exact measure_union_le _ _
          _ = 0 := by rw [hnull, hcompl, add_zero]
      rw [measure_univ] at huniv
      exact one_ne_zero huniv
    rw [hdelta, expectedEmpiricalRisk_type2Optimal_eq_const_of_ae ha hlam]

/-- Boundary-inclusive upper bound: `expectedEmpiricalRisk L (type2Optimal Q L lam) ≤
lam + deltaStar Q L` for every `lam ∈ type2LambdaSet Q L`. -/
theorem expectedEmpiricalRisk_type2Optimal_le_add_deltaStar {Q : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} {lam : ℝ} (hlam : lam ∈ type2LambdaSet Q L) :
    expectedEmpiricalRisk L (type2Optimal Q L lam) ≤ lam + deltaStar Q L := by
  rw [expectedEmpiricalRisk_type2Optimal hlam]
  linarith [deltaStar_add_normFun_nonneg (Q := Q) L lam]

/-- Strict interior upper bound: `expectedEmpiricalRisk L (type2Optimal Q L lam) <
lam + deltaStar Q L` whenever `lambdaStar Q L < lam`. -/
theorem expectedEmpiricalRisk_type2Optimal_lt_add_deltaStar {Q : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L)
    {lam : ℝ} (hlam : lambdaStar Q L < lam) :
    expectedEmpiricalRisk L (type2Optimal Q L lam) < lam + deltaStar Q L := by
  have hmem : lam ∈ type2LambdaSet Q L := Ioi_lambdaStar_subset_type2LambdaSet hLm hL0 hlam
  rw [expectedEmpiricalRisk_type2Optimal hmem]
  linarith [deltaStar_add_normFun_pos_of_lambdaStar_lt hLm hL0 hlam]

/-- Sharp strictness characterization: for `lam ∈ type2LambdaSet Q L`,
`expectedEmpiricalRisk L (type2Optimal Q L lam) < lam + deltaStar Q L` holds if and only if
`lambdaStar Q L < lam`. -/
theorem expectedEmpiricalRisk_type2Optimal_lt_add_deltaStar_iff {Q : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L)
    {lam : ℝ} (hlam : lam ∈ type2LambdaSet Q L) :
    expectedEmpiricalRisk L (type2Optimal Q L lam) < lam + deltaStar Q L ↔
      lambdaStar Q L < lam := by
  refine ⟨fun hlt ↦ ?_, expectedEmpiricalRisk_type2Optimal_lt_add_deltaStar hLm hL0⟩
  have hle : lambdaStar Q L ≤ lam :=
    Set.mem_Ici.mp (type2LambdaSet_subset_Ici_lambdaStar Q L hlam)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hfin : invBoundaryLIntegral Q L < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have hlam_pos : 0 < lam := Set.mem_Ioi.mp (type2LambdaSet_subset_Ioi_zero Q L hlam)
    have hzero : lambdaStar Q L = 0 := lambdaStar_eq_zero_of_eq_top hLm hL0 htop
    linarith
  have hnorm : normFun Q L lam = -deltaStar Q L := by
    rw [← heq]
    exact normFun_lambdaStar_of_lt_top hLm hL0 hfin
  rw [expectedEmpiricalRisk_type2Optimal hlam, hnorm, sub_neg_eq_add] at hlt
  exact lt_irrefl _ hlt

/-- Right-hand limit of the expected empirical risk at `lambdaStar Q L`:
`Tendsto (fun lam ↦ expectedEmpiricalRisk L (type2Optimal Q L lam)) (𝓝[>] (lambdaStar Q L))
  (𝓝 (lambdaStar Q L + deltaStar Q L))`. -/
theorem tendsto_expectedEmpiricalRisk_type2Optimal_nhdsWithin_lambdaStar {Q : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) :
    Tendsto (fun lam ↦ expectedEmpiricalRisk L (type2Optimal Q L lam))
      (𝓝[>] (lambdaStar Q L)) (𝓝 (lambdaStar Q L + deltaStar Q L)) := by
  have hev : (fun lam ↦ expectedEmpiricalRisk L (type2Optimal Q L lam)) =ᶠ[𝓝[>] (lambdaStar Q L)]
      fun lam ↦ lam - normFun Q L lam := by
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    exact expectedEmpiricalRisk_type2Optimal (Ioi_lambdaStar_subset_type2LambdaSet hLm hL0 hlam)
  have hlam : Tendsto (fun lam : ℝ ↦ lam) (𝓝[>] (lambdaStar Q L)) (𝓝 (lambdaStar Q L)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hsub := hlam.sub (tendsto_normFun_nhdsWithin_lambdaStar hLm hL0)
  rw [sub_neg_eq_add] at hsub
  exact hsub.congr' hev.symm

/-- For `Q`-a.e. nonnegative `L` and `lam ∈ type2LambdaSet Q L`, `normFun Q L lam ≤ lam`. -/
theorem normFun_le_self {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hL0 : 0 ≤ᵐ[Q] L) {lam : ℝ} (hlam : lam ∈ type2LambdaSet Q L) :
    normFun Q L lam ≤ lam := by
  have hnn := expectedEmpiricalRisk_type2Optimal_nonneg hL0 hlam
  rw [expectedEmpiricalRisk_type2Optimal hlam] at hnn
  linarith

end DeltaStarBoundsAndLimits

section PacOptimality

/-- PAC $(\delta, \varepsilon)$-optimality of the Type-II solution: when `lambdaStar Q L = 0`,
for every `delta > deltaStar Q L` and `eps ∈ (0, 1)`, there exists `lam > 0` such that
`type2Optimal Q L lam` is `(delta, eps)`-optimal for `L`. -/
theorem exists_isDeltaEpsilonOptimal_type2Optimal {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) (hl : lambdaStar Q L = 0)
    {delta eps : ℝ} (hdelta : deltaStar Q L < delta) (hε0 : 0 < eps) (hε1 : eps < 1) :
    ∃ lam : ℝ, 0 < lam ∧ IsDeltaEpsilonOptimal L delta eps (type2Optimal Q L lam) := by
  have hdelta_pos : 0 < delta := (deltaStar_nonneg Q L).trans_lt hdelta
  have hlt1 : ENNReal.ofReal (1 - eps) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (sub_lt_self 1 hε0)
  have htend := tendsto_type2Optimal_sublevelRiskSet_nhdsWithin_zero hLm hL0 hl hdelta
  have hev : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (1 - eps) < type2Optimal Q L lam (sublevelRiskSet L delta) :=
    htend (Ioi_mem_nhds hlt1)
  have hpos_ev : ∀ᶠ lam in 𝓝[>] (0 : ℝ), (0 : ℝ) < lam :=
    eventually_nhdsWithin_of_forall fun _ h ↦ h
  obtain ⟨lam, hlam_pos, hmeas_gt⟩ := (hpos_ev.and hev).exists
  have hlam_mem : lam ∈ type2LambdaSet Q L :=
    Ioi_lambdaStar_subset_type2LambdaSet hLm hL0 (hl.symm ▸ hlam_pos)
  exact ⟨lam, hlam_pos, isDeltaEpsilonOptimal_iff.mpr
    ⟨hdelta_pos, hε0, hε1, isProbabilityMeasure_type2Optimal hlam_mem, hmeas_gt⟩⟩

end PacOptimality

end Papers.arxiv_2410_02833
