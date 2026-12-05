module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudia Kirch, Alexander Meier, Renate
   Meyer, Yifu Tang, "Asymptotic considerations in a Bayesian linear model with
   nonparametrically modelled time series innovations", arXiv:2409.16207 (v1),
   https://arxiv.org/abs/2409.16207. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16207.SpectralSpace

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2409_16207.DesignSpectral

/-!
# Degree Prior Tails, Bernstein–Gamma Measurability, and Kantorovich `C^{1, a - 1}` Approximation

This module establishes the degree-prior tail bounds, continuity and measurability of Bernstein
spectral curves, `C^1` derivative regularity, and the Bernstein–Kantorovich `C^{1, a - 1}`
Lipschitz-norm approximation rate (`O(k^{-(a-1)/2})`) for Claudia Kirch, Alexander Meier, Renate
Meyer, and Yifu Tang, *"Asymptotic considerations in a Bayesian linear model with
nonparametrically modelled time series innovations"* (`arXiv:2409.16207v1`), proved under standard
Lean axioms.

## Main declarations

- **Degree prior and Bernstein–Gamma measurability**:
  `IsDegreePriorAssump.isProbabilityMeasure`, `degreePriorMeasure_real_singleton`,
  `degreePriorMeasure_real_gt_le`, `continuous_bernsteinSpecCurve`,
  `measurable_bernsteinGammaFunc_left`, `measurable_bernsteinGammaFunc_uncurry`,
  `continuous_bernsteinSpecCurveDeriv`, `hasDerivWithinAt_bernsteinSpecCurve`,
  `isSpecC1_bernsteinSpecCurve`.
- **Bernstein–Kantorovich `C^{1, a - 1}` Lipschitz-norm approximation**:
  `norm_bernsteinSpecCurve_sub_le_max`, `specLipNorm_bernsteinSpecCurve_sub_le`,
  `kantorovichWeights`, `kantorovichSpecCurve`, `kantorovichWeights_eq_intervalIntegral_unit`,
  `kantorovichWeights_bounds`, `integral_zero_pi_bernsteinSpecCurve`,
  `IsSpectralModelAssump.exists_specLipNorm_kantorovichSpecCurve_sub_le`.

## Source correspondence

- `BvM.tex` (`arXiv:2409.16207v1`):
  - `\label{ass:kPrior}` & `\label{section_prior}` (L270–318): degree prior probability and
    exponential tail bounds, Bernstein curve regularity and measurability.
  - `\label{lemma:prior:neighb}` (L840–855): Kantorovich `O(k^{-(a-1)/2})` Lipschitz
    approximation and Bernstein weight-perturbation estimates.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_16207

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal unitInterval

/-! ### 1. Degree Prior Probability, Tail Bounds, and Bernstein Curve Regularity -/

section DegreeAndBernsteinRegularity

/-- Under `IsDegreePriorAssump p`, `degreePriorMeasure p` is a probability measure on `ℕ`. -/
theorem IsDegreePriorAssump.isProbabilityMeasure {p : ℕ → ℝ} (hp : IsDegreePriorAssump p) :
    IsProbabilityMeasure (degreePriorMeasure p) := by
  obtain ⟨_, hp_nn, hp_sum, hp_one, _⟩ := isDegreePriorAssump_def p ▸ hp
  refine ⟨?_⟩
  rw [degreePriorMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_count, ← ENNReal.ofReal_tsum_of_nonneg hp_nn hp_sum, hp_one, ENNReal.ofReal_one]

/-- Point mass formula `(degreePriorMeasure p).real {k} = p k` for nonnegative `p`. -/
theorem degreePriorMeasure_real_singleton {p : ℕ → ℝ} (hp : ∀ j : ℕ, 0 ≤ p j) (k : ℕ) :
    (degreePriorMeasure p).real {k} = p k := by
  rw [measureReal_def, degreePriorMeasure_def, withDensity_apply _ .of_discrete,
    ← lintegral_indicator .of_discrete, lintegral_count,
    tsum_eq_single k (fun j hj ↦ by simp [hj]), Set.indicator_of_mem (Set.mem_singleton k),
    ENNReal.toReal_ofReal (hp k)]

/-- Exact tail-sum formula and exponential upper bound for `(degreePriorMeasure p).real {k | K < k}`
under `IsDegreePriorAssump p`. -/
theorem degreePriorMeasure_real_gt_le {p : ℕ → ℝ} (hp : IsDegreePriorAssump p) :
    ∃ C_tail c_tail : ℝ, 0 < C_tail ∧ 0 < c_tail ∧
      ∀ K : ℕ, (degreePriorMeasure p).real {k : ℕ | K < k} =
          (∑' k : ℕ, if K < k then p k else 0) ∧
        (degreePriorMeasure p).real {k : ℕ | K < k} ≤
          C_tail * Real.exp (-c_tail * (K : ℝ)) := by
  obtain ⟨_, hp_nn, hp_sum, _, _, A₂, _, κ₂, _, hA₂, _, hκ₂, hbd⟩ :=
    isDegreePriorAssump_def p ▸ hp
  have hr_lt : Real.exp (-κ₂) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  set C_tail : ℝ := A₂ * Real.exp (-κ₂) / (1 - Real.exp (-κ₂))
  refine ⟨C_tail, κ₂, div_pos (mul_pos hA₂ (Real.exp_pos _)) (sub_pos.mpr hr_lt), hκ₂, fun K ↦ ?_⟩
  have hite_nn : ∀ k : ℕ, 0 ≤ (if K < k then p k else 0) :=
    fun k ↦ by split_ifs; exacts [hp_nn k, le_rfl]
  have hite_sum : Summable (fun k : ℕ ↦ if K < k then p k else 0) :=
    hp_sum.of_nonneg_of_le hite_nn fun k ↦ by split_ifs; exacts [le_rfl, hp_nn k]
  have heq : (degreePriorMeasure p).real {k : ℕ | K < k} =
      ∑' k : ℕ, if K < k then p k else 0 := by
    rw [measureReal_def, degreePriorMeasure_def, withDensity_apply _ .of_discrete,
      ← lintegral_indicator .of_discrete, lintegral_count,
      show (fun k : ℕ ↦ {k : ℕ | K < k}.indicator (fun j ↦ ENNReal.ofReal (p j)) k) =
        fun k ↦ ENNReal.ofReal (if K < k then p k else 0) from
          funext fun k ↦ by by_cases hk : K < k <;> simp [hk],
      ← ENNReal.ofReal_tsum_of_nonneg hite_nn hite_sum, ENNReal.toReal_ofReal (tsum_nonneg hite_nn)]
  refine ⟨heq, heq.trans_le ?_⟩
  have hpref : ∑ i ∈ Finset.range (K + 1), (if K < i then p i else 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hi)
      (by omega)
  have hsum_shift : (∑' k : ℕ, if K < k then p k else 0) = ∑' m : ℕ, p (K + 1 + m) := by
    rw [← hite_sum.sum_add_tsum_nat_add (K + 1), hpref, zero_add]
    exact tsum_congr fun m ↦ by
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : K < m + (K + 1)) h]; congr 1; omega
  have hshifted_sum : Summable (fun m : ℕ ↦ p (K + 1 + m)) :=
    ((summable_nat_add_iff (K + 1)).mpr hp_sum).congr fun m ↦ by congr 1; omega
  rw [hsum_shift]
  refine (hshifted_sum.tsum_le_tsum (fun m ↦ (hbd (K + 1 + m) (by omega)).2.trans_eq <| by
      rw [← Real.exp_nat_mul, mul_assoc A₂, ← Real.exp_add]; congr 2; push_cast; ring)
    ((summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt).mul_left
      (A₂ * Real.exp (-κ₂ * ((K + 1 : ℕ) : ℝ))))).trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hr_lt]
  dsimp only [C_tail]
  rw [show -κ₂ * ((K + 1 : ℕ) : ℝ) = -κ₂ * (K : ℝ) + (-κ₂) by push_cast; ring, Real.exp_add]
  ring

/-- Continuity of `w ↦ bernsteinSpecCurve k w` from `Fin k → ℝ` to `SpecFun`. -/
theorem continuous_bernsteinSpecCurve (k : ℕ) :
    Continuous (bernsteinSpecCurve k : (Fin k → ℝ) → SpecFun) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have h (j : Fin k) : Continuous (fun q : (Fin k → ℝ) × SpecDom ↦
      q.1 j * bernsteinBetaPDFReal (k - 1) j.1 ((q.2 : ℝ) / Real.pi)) :=
    ((continuous_apply j).comp continuous_fst).mul ((contDiff_bernsteinBetaPDFReal (k - 1) j.1 ⊤
      ).continuous.comp ((continuous_subtype_val.comp continuous_snd).div_const Real.pi))
  exact (by fun_prop : Continuous fun q : (Fin k → ℝ) × SpecDom ↦
    ∑ j : Fin k, q.1 j * bernsteinBetaPDFReal (k - 1) j.1 ((q.2 : ℝ) / Real.pi)).congr
      fun q ↦ (bernsteinSpecCurve_apply k q.1 q.2).symm

/-- Measurability of `Φ ↦ bernsteinGammaFunc Φ k` for fixed degree `k : ℕ`. -/
theorem measurable_bernsteinGammaFunc_left (k : ℕ) :
    Measurable (fun Φ : Measure ℝ ↦ bernsteinGammaFunc Φ k) := by
  rw [show (fun Φ : Measure ℝ ↦ bernsteinGammaFunc Φ k) =
      (bernsteinSpecCurve k) ∘ (fun Φ : Measure ℝ ↦ fun j : Fin k ↦
        (Φ (bernsteinGridPart k j)).toReal) from funext fun Φ ↦ bernsteinGammaFunc_def Φ k]
  refine (continuous_bernsteinSpecCurve k).measurable.comp (Measurable.of_eval fun j ↦ ?_)
  rw [bernsteinGridPart_def]; exact (Measure.measurable_coe measurableSet_Ioc).ennreal_toReal

/-- Joint measurability of `(Φ, k) ↦ bernsteinGammaFunc Φ k` on `Measure ℝ × ℕ`. -/
theorem measurable_bernsteinGammaFunc_uncurry :
    Measurable (fun q : Measure ℝ × ℕ ↦ bernsteinGammaFunc q.1 q.2) := by
  intro s hs
  rw [show (fun q : Measure ℝ × ℕ ↦ bernsteinGammaFunc q.1 q.2) ⁻¹' s =
      ⋃ k : ℕ, ((fun Φ : Measure ℝ ↦ bernsteinGammaFunc Φ k) ⁻¹' s) ×ˢ ({k} : Set ℕ) by
    ext ⟨Φ, k⟩; simp]
  exact MeasurableSet.iUnion fun k ↦
    (measurable_bernsteinGammaFunc_left k hs).prod (measurableSet_singleton k)

/-- Continuity of the frequency derivative of `bernsteinSpecCurve k w` on `[0, π]`. -/
theorem continuous_bernsteinSpecCurveDeriv (k : ℕ) (w : Fin k → ℝ) :
    Continuous (fun ω : SpecDom ↦ (Real.pi)⁻¹ *
      ∑ j : Fin k, w j * deriv (bernsteinBetaPDFReal (k - 1) j.1) ((ω : ℝ) / Real.pi)) := by
  have h (j : Fin k) : Continuous (fun ω : SpecDom ↦
      w j * deriv (bernsteinBetaPDFReal (k - 1) j.1) ((ω : ℝ) / Real.pi)) :=
    continuous_const.mul (((contDiff_bernsteinBetaPDFReal (k - 1) j.1 ⊤).continuous_deriv
      le_top).comp (continuous_subtype_val.div_const Real.pi))
  fun_prop

/-- Every Bernstein spectral curve `bernsteinSpecCurve k w` belongs to `C^1([0, π])` (`IsSpecC1`),
with derivative `(1 / π) ∑ j, w j * deriv (bernsteinBetaPDFReal (k - 1) j) (ω / π)`. -/
theorem hasDerivWithinAt_bernsteinSpecCurve (k : ℕ) (w : Fin k → ℝ) :
    let dCurve : SpecFun :=
      ⟨fun ω : SpecDom ↦ (Real.pi)⁻¹ * ∑ j : Fin k,
          w j * deriv (bernsteinBetaPDFReal (k - 1) j.1) ((ω : ℝ) / Real.pi),
        continuous_bernsteinSpecCurveDeriv k w⟩
    ∀ ω : SpecDom, HasDerivWithinAt (Set.IccExtend Real.pi_pos.le (bernsteinSpecCurve k w))
      (dCurve ω) (Set.Icc (0 : ℝ) Real.pi) (ω : ℝ) := by
  intro dCurve ω
  have hsum : HasDerivAt (fun x : ℝ ↦ ∑ j : Fin k,
      w j * bernsteinBetaPDFReal (k - 1) j.1 (x / Real.pi))
      (∑ j : Fin k, w j * (deriv (bernsteinBetaPDFReal (k - 1) j.1) ((ω : ℝ) / Real.pi) *
        (1 / Real.pi))) (ω : ℝ) :=
    HasDerivAt.fun_sum fun j _ ↦ by
      have hd := (hasDerivAt_bernsteinBetaPDFReal (k - 1) j.1 ((ω : ℝ) / Real.pi)).congr_deriv
        (hasDerivAt_bernsteinBetaPDFReal (k - 1) j.1 ((ω : ℝ) / Real.pi)).deriv.symm
      exact (hd.comp (ω : ℝ) ((hasDerivAt_id' (ω : ℝ)).div_const Real.pi)).const_mul (w j)
  refine (hsum.congr_deriv ?_).hasDerivWithinAt.congr
    (fun x hx ↦ by rw [Set.IccExtend_of_mem _ _ hx, bernsteinSpecCurve_apply])
    (by rw [Set.IccExtend_val, bernsteinSpecCurve_apply])
  dsimp only [dCurve, ContinuousMap.coe_mk]
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Every `bernsteinSpecCurve k w` satisfies `IsSpecC1`. -/
theorem isSpecC1_bernsteinSpecCurve (k : ℕ) (w : Fin k → ℝ) :
    IsSpecC1 (bernsteinSpecCurve k w) :=
  isSpecC1_iff.mpr ⟨_, hasDerivWithinAt_bernsteinSpecCurve k w⟩

end DegreeAndBernsteinRegularity

/-! ### 2. Bernstein–Kantorovich `C^{1, a - 1}` Lipschitz-Norm Approximation -/

section KantorovichApproximation

private lemma unit_mem_Icc_div_pi (ω : SpecDom) : (ω : ℝ) / Real.pi ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg ω.2.1 Real.pi_pos.le, (div_le_one Real.pi_pos).mpr ω.2.2⟩

/-- `L^∞` weight-perturbation bound for `bernsteinSpecCurve`: if `|w₁ j - w₂ j| ≤ δ` for all
`j : Fin k` (`0 ≤ δ`), then `‖bernsteinSpecCurve k w₁ - bernsteinSpecCurve k w₂‖ ≤ k * δ`. -/
theorem norm_bernsteinSpecCurve_sub_le_max (k : ℕ) (w₁ w₂ : Fin k → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hw : ∀ j : Fin k, |w₁ j - w₂ j| ≤ δ) :
    ‖bernsteinSpecCurve k w₁ - bernsteinSpecCurve k w₂‖ ≤ (k : ℝ) * δ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun ω ↦ ?_
  rw [ContinuousMap.sub_apply, bernsteinSpecCurve_apply, bernsteinSpecCurve_apply,
    ← Finset.sum_sub_distrib, Real.norm_eq_abs]
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk_pos).symm⟩
    have ht := unit_mem_Icc_div_pi ω; simp only [Nat.add_sub_cancel]
    calc |∑ j : Fin (m + 1), (w₁ j * bernsteinBetaPDFReal m j.1 ((ω : ℝ) / Real.pi) -
            w₂ j * bernsteinBetaPDFReal m j.1 ((ω : ℝ) / Real.pi))|
        ≤ ∑ j : Fin (m + 1), δ * bernsteinBetaPDFReal m j.1 ((ω : ℝ) / Real.pi) :=
          (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
            rw [← sub_mul, abs_mul, abs_of_nonneg (bernsteinBetaPDFReal_nonneg _ _ ht)]
            exact mul_le_mul_of_nonneg_right (hw j) (bernsteinBetaPDFReal_nonneg _ _ ht)
      _ = ((m + 1 : ℕ) : ℝ) * δ := by
          rw [← Finset.mul_sum _ _ _, sum_univ_bernsteinBetaPDFReal, Nat.cast_add, Nat.cast_one,
            mul_comm]

/-- Lipschitz-norm weight-perturbation bound (`BvM.tex` L849): for `k : ℕ` and `w₁ w₂ : Fin k → ℝ`,
`specLipNorm (bernsteinSpecCurve k w₁ - bernsteinSpecCurve k w₂) ≤ 3 * k^2 * ∑ j, |w₁ j - w₂ j|`. -/
theorem specLipNorm_bernsteinSpecCurve_sub_le (k : ℕ) (w₁ w₂ : Fin k → ℝ) :
    specLipNorm (bernsteinSpecCurve k w₁ - bernsteinSpecCurve k w₂) ≤
      3 * (k : ℝ) ^ 2 * ∑ j : Fin k, |w₁ j - w₂ j| := by
  rw [show bernsteinSpecCurve k w₁ - bernsteinSpecCurve k w₂ = bernsteinSpecCurve k (w₁ - w₂) by
      ext ω; simp [sub_mul, Finset.sum_sub_distrib], specLipNorm_apply]
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hz : bernsteinSpecCurve 0 (w₁ - w₂) = 0 := by ext ω; simp
    have hd0 : ∀ ω : SpecDom, HasDerivWithinAt (Set.IccExtend Real.pi_pos.le (0 : SpecFun))
        ((0 : SpecFun) ω) (Set.Icc (0 : ℝ) Real.pi) (ω : ℝ) := fun ω ↦
      (hasDerivAt_const (ω : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
        (fun x hx ↦ by rw [Set.IccExtend_of_mem _ _ hx]; rfl) (by rw [Set.IccExtend_val]; rfl)
    rw [hz, norm_zero, IsSpecC1.specLipSlope_eq_norm_deriv hd0, norm_zero]; simp
  · set S : ℝ := ∑ j : Fin k, |w₁ j - w₂ j|; have hS_nn : 0 ≤ S := by positivity
    have hk1 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk_pos
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
    have hsup : ‖bernsteinSpecCurve k (w₁ - w₂)‖ ≤ (k : ℝ) * S :=
      (ContinuousMap.norm_le _ (by positivity)).mpr fun ω ↦ by
        have ht := unit_mem_Icc_div_pi ω; rw [bernsteinSpecCurve_apply, Real.norm_eq_abs]
        refine ((Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
          (by rw [← Finset.sum_mul, mul_comm])
        rw [Pi.sub_apply, abs_mul, abs_of_nonneg (bernsteinBetaPDFReal_nonneg _ _ ht)]
        exact mul_le_mul_of_nonneg_left
          ((bernsteinBetaPDFReal_le (k - 1) j.1 ht).trans_eq hk1) (abs_nonneg _)
    rw [IsSpecC1.specLipSlope_eq_norm_deriv (hasDerivWithinAt_bernsteinSpecCurve k (w₁ - w₂))]
    have hslp : ‖(⟨fun ω : SpecDom ↦ (Real.pi)⁻¹ * ∑ j : Fin k,
        (w₁ - w₂) j * deriv (bernsteinBetaPDFReal (k - 1) j.1) ((ω : ℝ) / Real.pi),
        continuous_bernsteinSpecCurveDeriv k (w₁ - w₂)⟩ : SpecFun)‖ ≤
        (Real.pi)⁻¹ * (k : ℝ) ^ 2 * S :=
      (ContinuousMap.norm_le _ (by positivity)).mpr fun ω ↦ by
        have ht := unit_mem_Icc_div_pi ω; dsimp only [ContinuousMap.coe_mk]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos), mul_assoc]
        refine mul_le_mul_of_nonneg_left (((Finset.abs_sum_le_sum_abs _ _).trans <|
          Finset.sum_le_sum fun j _ ↦ ?_).trans_eq (by rw [← Finset.sum_mul, mul_comm]))
          (inv_nonneg.mpr Real.pi_pos.le)
        rw [Pi.sub_apply, abs_mul]
        exact mul_le_mul_of_nonneg_left
          ((abs_deriv_bernsteinBetaPDFReal_le (k - 1) j.1 ht).trans_eq (by rw [hk1]))
          (abs_nonneg _)
    have hpi_inv : (Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
    have hk_le_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have h1 := mul_le_mul_of_nonneg_right hk_le_sq hS_nn
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpi_inv (sq_nonneg (k : ℝ))) hS_nn
    nlinarith [sq_nonneg (k : ℝ)]

/-- Kantorovich cell-integral weights `F₀(I_{j+1, k}) = π⁻¹ ∫_{I_{j+1, k}} f₀(u) du`. -/
def kantorovichWeights (f₀ : SpecFun) (k : ℕ) (j : Fin k) : ℝ :=
  (1 / Real.pi) * ∫ u in bernsteinGridPart k j, evenExtendSpec f₀ u

/-- Unfolding equation for `kantorovichWeights`. -/
theorem kantorovichWeights_def (f₀ : SpecFun) (k : ℕ) :
    kantorovichWeights f₀ k = fun j : Fin k ↦
      (1 / Real.pi) * ∫ u in bernsteinGridPart k j, evenExtendSpec f₀ u := by rfl

@[simp, grind =]
theorem kantorovichWeights_apply (f₀ : SpecFun) (k : ℕ) (j : Fin k) :
    kantorovichWeights f₀ k j =
      (1 / Real.pi) * ∫ u in bernsteinGridPart k j, evenExtendSpec f₀ u := by rfl

/-- Kantorovich spectral polynomial `f_k(ω) = ∑_{j=1}^k F₀(I_{j,k}) b(ω / π | j, k - j + 1)`. -/
def kantorovichSpecCurve (f₀ : SpecFun) (k : ℕ) : SpecFun :=
  bernsteinSpecCurve k (kantorovichWeights f₀ k)

/-- Unfolding equation for `kantorovichSpecCurve`. -/
theorem kantorovichSpecCurve_def (f₀ : SpecFun) (k : ℕ) :
    kantorovichSpecCurve f₀ k = bernsteinSpecCurve k (kantorovichWeights f₀ k) := by rfl

@[simp, grind =]
theorem kantorovichSpecCurve_apply (f₀ : SpecFun) (k : ℕ) (ω : SpecDom) :
    kantorovichSpecCurve f₀ k ω =
      bernsteinSpecCurve k (kantorovichWeights f₀ k) ω := by rfl

/-- Interval-integral formula for `kantorovichWeights` on `[0, 1]`. -/
theorem kantorovichWeights_eq_intervalIntegral_unit (f₀ : SpecFun) (k : ℕ) (j : Fin k) :
    kantorovichWeights f₀ k j =
      ∫ s in ((j.1 : ℝ) / (k : ℝ))..(((j.1 : ℝ) + 1) / (k : ℝ)),
        Set.IccExtend Real.pi_pos.le f₀ (Real.pi * s) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.2)
  have ha_le : (j.1 : ℝ) / (k : ℝ) ≤ ((j.1 : ℝ) + 1) / (k : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hk_pos.le
  rw [kantorovichWeights_apply, bernsteinGridPart_def,
    ← intervalIntegral.integral_of_le (div_le_div_of_nonneg_right (by linarith [Real.pi_pos])
      hk_pos.le)]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (f := evenExtendSpec f₀) (a := (j.1 : ℝ) / (k : ℝ))
    (b := ((j.1 : ℝ) + 1) / (k : ℝ)) Real.pi_ne_zero
  rw [smul_eq_mul, show Real.pi * ((j.1 : ℝ) / (k : ℝ)) = (j.1 : ℝ) * Real.pi / (k : ℝ) by ring,
    show Real.pi * (((j.1 : ℝ) + 1) / (k : ℝ)) = ((j.1 : ℝ) + 1) * Real.pi / (k : ℝ) by ring,
    ← one_div] at hcomp
  rw [← hcomp]; refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le ha_le] at hs
  have h1 : ((j.1 : ℝ) + 1) / (k : ℝ) ≤ 1 :=
    (div_le_one hk_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt j.2)
  have hps : Real.pi * s ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨mul_nonneg Real.pi_pos.le ((div_nonneg (Nat.cast_nonneg _) hk_pos.le).trans hs.1),
      by nlinarith [Real.pi_pos, hs.2]⟩
  rw [Set.IccExtend_of_mem _ f₀ hps, evenExtendSpec_apply]; congr 1; ext
  exact coe_foldToSpecDom_of_mem hps

/-- Pointwise bounds on `kantorovichWeights`: if `m ≤ f₀(ω) ≤ M` on `[0, π]`, then
`m / k ≤ kantorovichWeights f₀ k j ≤ M / k` for every `j : Fin k`. -/
theorem kantorovichWeights_bounds {f₀ : SpecFun} {m M : ℝ}
    (hf₀ : ∀ ω : SpecDom, m ≤ f₀ ω ∧ f₀ ω ≤ M) (k : ℕ) (j : Fin k) :
    m / (k : ℝ) ≤ kantorovichWeights f₀ k j ∧ kantorovichWeights f₀ k j ≤ M / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.2)
  set a : ℝ := (j.1 : ℝ) / (k : ℝ); set b : ℝ := ((j.1 : ℝ) + 1) / (k : ℝ)
  have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) hk_pos.le
  have hb_le1 : b ≤ 1 := (div_le_one hk_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt j.2)
  have hcont : Continuous (fun s : ℝ ↦ Set.IccExtend Real.pi_pos.le f₀ (Real.pi * s)) :=
    (f₀.continuous.Icc_extend').comp (continuous_const.mul continuous_id)
  have hlen : b - a = (k : ℝ)⁻¹ := by dsimp [a, b]; field_simp; ring
  have hmem : ∀ s ∈ Set.Icc a b, Real.pi * s ∈ Set.Icc (0 : ℝ) Real.pi := fun s hs ↦
    ⟨mul_nonneg Real.pi_pos.le ((div_nonneg (Nat.cast_nonneg _) hk_pos.le).trans hs.1),
      by nlinarith [Real.pi_pos, hs.2, hb_le1]⟩
  rw [kantorovichWeights_eq_intervalIntegral_unit]
  refine ⟨?_, ?_⟩
  · have hlo := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (μ := volume))
      (hcont.intervalIntegrable a b) fun s hs ↦ by
        rw [Set.IccExtend_of_mem _ f₀ (hmem s hs)]; exact (hf₀ ⟨Real.pi * s, hmem s hs⟩).1
    rwa [intervalIntegral.integral_const, smul_eq_mul, hlen, inv_mul_eq_div] at hlo
  · have hhi := intervalIntegral.integral_mono_on hab (hcont.intervalIntegrable a b)
      (intervalIntegrable_const (μ := volume)) fun s hs ↦ by
        rw [Set.IccExtend_of_mem _ f₀ (hmem s hs)]; exact (hf₀ ⟨Real.pi * s, hmem s hs⟩).2
    rwa [intervalIntegral.integral_const, smul_eq_mul, hlen, inv_mul_eq_div] at hhi

private lemma eval_bernsteinPolynomial_nonneg {m r : ℕ} {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ (bernsteinPolynomial ℝ m r).eval t := by
  simp only [bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_natCast,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
  have h1 : 0 ≤ t := ht.1; have h2 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2; positivity

private lemma sum_bernstein_rpow_abs_sub_le {m : ℕ} (hm : m ≠ 0) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) :
    ∑ r ∈ Finset.range (m + 1),
        (bernsteinPolynomial ℝ m r).eval t * |(r : ℝ) / (m : ℝ) - t| ^ p ≤
      (4 * (m : ℝ)) ^ (-p / 2) := by
  set x : I := ⟨t, ht⟩; set w : ℕ → ℝ := fun r ↦ (bernsteinPolynomial ℝ m r).eval t
  set d : ℕ → ℝ := fun r ↦ |(r : ℝ) / (m : ℝ) - t|
  have hw_nn : ∀ r, 0 ≤ w r := fun r ↦ eval_bernsteinPolynomial_nonneg ht
  have hw_sum : ∑ r ∈ Finset.range (m + 1), w r = 1 := by
    dsimp [w]; rw [← Polynomial.eval_finsetSum, bernsteinPolynomial.sum, Polynomial.eval_one]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  set S₂ : ℝ := 1 / (4 * (m : ℝ)); have hS₂_pos : 0 < S₂ := by dsimp [S₂]; positivity
  have hvar : ∑ r ∈ Finset.range (m + 1), w r * (d r) ^ 2 ≤ S₂ := by
    have heq : ∑ r ∈ Finset.range (m + 1), w r * (d r) ^ 2 =
        ∑ k : Fin (m + 1), ((x : ℝ) - (bernstein.z k : ℝ)) ^ 2 * bernstein m k x := by
      rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [w, d, x, bernstein.z]; rw [sq_abs, bernstein_apply, bernsteinPolynomial]
      simp only [Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]; ring
    rw [heq, bernstein.variance hm x]
    have hquad : (x : ℝ) * (1 - (x : ℝ)) ≤ 1 / 4 := by nlinarith [sq_nonneg ((x : ℝ) - 1 / 2)]
    exact (div_le_div_of_nonneg_right hquad hm_pos.le).trans_eq (by dsimp [S₂]; ring)
  set θ : ℝ := p / 2; have hθ₀ : 0 ≤ θ := by dsimp [θ]; positivity
  have hS₂_pow : S₂ ^ (θ - 1) * S₂ = S₂ ^ θ := by
    simpa [sub_add_cancel] using (Real.rpow_add_one hS₂_pos.ne' (θ - 1)).symm
  have hsum_le : ∑ r ∈ Finset.range (m + 1), w r * (d r) ^ p ≤
      ∑ r ∈ Finset.range (m + 1),
        ((1 - θ) * S₂ ^ θ * w r + θ * S₂ ^ (θ - 1) * (w r * (d r) ^ 2)) :=
    Finset.sum_le_sum fun r _ ↦ by
      have hy := Real.geom_mean_le_arith_mean2_weighted (by dsimp [θ]; linarith) hθ₀ zero_le_one
        (div_nonneg (sq_nonneg (d r)) hS₂_pos.le) (sub_add_cancel 1 θ)
      rw [Real.one_rpow, one_mul, mul_one, Real.div_rpow (sq_nonneg (d r)) hS₂_pos.le θ] at hy
      nth_rw 1 [← Real.rpow_natCast (d r) 2] at hy
      rw [← Real.rpow_mul (abs_nonneg _), show ((2 : ℕ) : ℝ) * θ = p by dsimp [θ]; ring] at hy
      have hmul := mul_le_mul_of_nonneg_right hy (Real.rpow_nonneg hS₂_pos.le θ)
      rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hS₂_pos θ).ne', add_mul,
        show θ * ((d r) ^ 2 / S₂) * S₂ ^ θ = θ * S₂ ^ (θ - 1) * (d r) ^ 2 by
          rw [← hS₂_pow]; field_simp [hS₂_pos.ne']] at hmul
      linarith [mul_le_mul_of_nonneg_left hmul (hw_nn r)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw_sum, mul_one] at hsum_le
  have hrhs : (1 - θ) * S₂ ^ θ + θ * S₂ ^ (θ - 1) * ∑ r ∈ Finset.range (m + 1), w r * (d r) ^ 2 ≤
      S₂ ^ θ :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hvar
      (mul_nonneg hθ₀ (Real.rpow_nonneg hS₂_pos.le _)))).trans_eq
      (by rw [mul_assoc, hS₂_pow]; ring)
  exact (hsum_le.trans hrhs).trans_eq <| by
    dsimp [S₂, θ]; rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
      neg_div]

private lemma deriv_bernstein_weighted_sum {n : ℕ} (hn : 1 ≤ n) (a : ℕ → ℝ) (t : ℝ) :
    ∑ r ∈ Finset.range (n + 1), a r * (Polynomial.derivative (bernsteinPolynomial ℝ n r)).eval t =
      (n : ℝ) * ∑ r ∈ Finset.range n,
        (a (r + 1) - a r) * (bernsteinPolynomial ℝ (n - 1) r).eval t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 1 + m = m + 1 by omega]; simp only [Nat.add_sub_cancel]
  rw [Finset.sum_range_succ', bernsteinPolynomial.derivative_zero]
  simp only [bernsteinPolynomial.derivative_succ, Nat.add_sub_cancel,
    Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_natCast, Polynomial.eval_sub]
  have h1 : ∑ k ∈ Finset.range (m + 1), a (k + 1) * (((m + 1 : ℕ) : ℝ) *
      ((bernsteinPolynomial ℝ m k).eval t - (bernsteinPolynomial ℝ m (k + 1)).eval t)) =
      ((m + 1 : ℕ) : ℝ) * ((∑ k ∈ Finset.range (m + 1),
        a (k + 1) * (bernsteinPolynomial ℝ m k).eval t) -
        ∑ k ∈ Finset.range (m + 1), a (k + 1) * (bernsteinPolynomial ℝ m (k + 1)).eval t) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hlast : a (m + 1) * (bernsteinPolynomial ℝ m (m + 1)).eval t = 0 := by
    rw [bernsteinPolynomial.eq_zero_of_lt ℝ (Nat.lt_succ_self m), Polynomial.eval_zero, mul_zero]
  have hs := Finset.sum_range_succ' (fun k ↦ a k * (bernsteinPolynomial ℝ m k).eval t) (m + 1)
  rw [Finset.sum_range_succ, hlast, add_zero,
    add_comm _ (a 0 * (bernsteinPolynomial ℝ m 0).eval t)] at hs
  have hsub : (∑ k ∈ Finset.range (m + 1), a (k + 1) * (bernsteinPolynomial ℝ m k).eval t) -
      (a 0 * (bernsteinPolynomial ℝ m 0).eval t +
        ∑ k ∈ Finset.range (m + 1), a (k + 1) * (bernsteinPolynomial ℝ m (k + 1)).eval t) =
      ∑ k ∈ Finset.range (m + 1), (a (k + 1) - a k) * (bernsteinPolynomial ℝ m k).eval t := by
    rw [← hs, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h1, ← hsub]; ring

private lemma ftc_Icc_of_hasDerivWithinAt {G G' : ℝ → ℝ}
    (hG : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt G (G' x) (Set.Icc (0 : ℝ) 1) x)
    (hG'_cont : ContinuousOn G' (Set.Icc (0 : ℝ) 1))
    {u v : ℝ} (hu₀ : 0 ≤ u) (huv : u ≤ v) (hv₁ : v ≤ 1) :
    ∫ x in u..v, G' x = G v - G u := by
  have hsub : Set.Icc u v ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc hu₀ hv₁
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le huv
    (fun x hx ↦ (hG x (hsub hx)).continuousWithinAt.mono hsub)
    (fun x hx ↦ ((hG x ⟨(lt_of_le_of_lt hu₀ hx.1).le,
      (lt_of_lt_of_le hx.2 hv₁).le⟩).hasDerivAt
      (Icc_mem_nhds (lt_of_le_of_lt hu₀ hx.1) (lt_of_lt_of_le hx.2 hv₁))).hasDerivWithinAt)
    ((hG'_cont.mono hsub).intervalIntegrable_of_Icc huv)

/-- Exact integral of `bernsteinSpecCurve k w` over `[0, π]`: `π * ∑ j, w j`. -/
theorem integral_zero_pi_bernsteinSpecCurve (k : ℕ) (w : Fin k → ℝ) :
    ∫ u in (0 : ℝ)..Real.pi, Set.IccExtend Real.pi_pos.le (bernsteinSpecCurve k w) u =
      Real.pi * ∑ j : Fin k, w j := by
  have hcongr : ∫ u in (0 : ℝ)..Real.pi,
      Set.IccExtend Real.pi_pos.le (bernsteinSpecCurve k w) u =
      ∫ u in (0 : ℝ)..Real.pi,
        ∑ j : Fin k, w j * bernsteinBetaPDFReal (k - 1) j.1 (u / Real.pi) :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [Set.uIcc_of_le Real.pi_pos.le] at hu
      rw [Set.IccExtend_of_mem _ _ hu, bernsteinSpecCurve_apply]
  have hint_sum : ∫ u in (0 : ℝ)..Real.pi,
      (∑ j : Fin k, w j * bernsteinBetaPDFReal (k - 1) j.1 (u / Real.pi)) =
      ∑ j : Fin k, ∫ u in (0 : ℝ)..Real.pi,
        w j * bernsteinBetaPDFReal (k - 1) j.1 (u / Real.pi) := by
    simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    exact MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦
      (continuous_const.mul ((contDiff_bernsteinBetaPDFReal (k - 1) j.1 0).continuous.comp
        (continuous_id.div_const Real.pi))).integrableOn_Ioc
  rw [hcongr, hint_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_const_mul]
  have hsub_pi := intervalIntegral.integral_comp_div
    (fun s ↦ bernsteinBetaPDFReal (k - 1) j.1 s) Real.pi_ne_zero (a := (0 : ℝ)) (b := Real.pi)
  rw [zero_div, div_self Real.pi_ne_zero, smul_eq_mul,
    integral_bernsteinBetaPDFReal_eq_one (by omega : j.1 ≤ k - 1), mul_one] at hsub_pi
  rw [hsub_pi]; ring

private lemma kantorovich_cell_err {G G' : ℝ → ℝ}
    (hG_cont : Continuous G) (hG'_cont : Continuous G')
    (hG_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt G (G' s) (Set.Icc (0 : ℝ) 1) s)
    {L_H p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) (hL_nn : 0 ≤ L_H)
    (hG'_hold : ∀ s₁ ∈ Set.Icc (0 : ℝ) 1, ∀ s₂ ∈ Set.Icc (0 : ℝ) 1,
      |G' s₁ - G' s₂| ≤ (L_H * Real.pi ^ (1 + p)) * |s₁ - s₂| ^ p)
    {k m : ℕ} (hm_pos_nat : 0 < m) (hmk : m + 2 = k) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {r : ℕ} (hr : r ∈ Finset.range (m + 1)) :
    let a_wt : ℕ → ℝ := fun i ↦ ∫ s in ((i : ℝ) / (k : ℝ))..(((i : ℝ) + 1) / (k : ℝ)), G s
    |(k : ℝ) ^ 2 * (a_wt (r + 1) - a_wt r) - G' t| ≤
      (L_H * Real.pi ^ (1 + p)) * (|(r : ℝ) / (m : ℝ) - t| ^ p + (2 / (k : ℝ)) ^ p) := by
  intro a_wt; have hr_lt_m1 : r < m + 1 := Finset.mem_range.mp hr
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos_nat
  have hmkR : (m : ℝ) + 2 = (k : ℝ) := by exact_mod_cast hmk
  have hr_le_m : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hr_lt_m1
  set c₀ : ℝ := (r : ℝ) / (k : ℝ); set c₁ : ℝ := ((r : ℝ) + 1) / (k : ℝ)
  have hc₀_le_c₁ : c₀ ≤ c₁ := div_le_div_of_nonneg_right (by linarith) hk_pos.le
  have hshift : a_wt (r + 1) = ∫ s in c₀..c₁, G (s + 1 / (k : ℝ)) := by
    have hs := intervalIntegral.integral_comp_add_right G (1 / (k : ℝ)) (a := c₀) (b := c₁)
    rw [show c₀ + 1 / (k : ℝ) = (((r + 1 : ℕ) : ℝ)) / (k : ℝ) by dsimp [c₀]; push_cast; ring,
      show c₁ + 1 / (k : ℝ) = (((r + 1 : ℕ) : ℝ) + 1) / (k : ℝ) by
        dsimp [c₁]; push_cast; ring] at hs
    exact hs.symm
  have ha_diff : a_wt (r + 1) - a_wt r = ∫ s in c₀..c₁, (G (s + 1 / (k : ℝ)) - G s) := by
    rw [hshift]; exact (intervalIntegral.integral_sub
      ((hG_cont.comp (continuous_id.add continuous_const)).intervalIntegrable c₀ c₁)
      (hG_cont.intervalIntegrable c₀ c₁)).symm
  have hconst_G' : G' t = (k : ℝ) ^ 2 * ∫ _s in c₀..c₁, (1 / (k : ℝ)) * G' t := by
    simp only [intervalIntegral.integral_const, smul_eq_mul,
      show c₁ - c₀ = 1 / (k : ℝ) by dsimp [c₀, c₁]; ring]; field_simp
  set B_r : ℝ := (L_H * Real.pi ^ (1 + p)) * (|(r : ℝ) / (m : ℝ) - t| ^ p + (2 / (k : ℝ)) ^ p)
  have hinner_le : ∀ s ∈ Set.Icc c₀ c₁,
      |(G (s + 1 / (k : ℝ)) - G s) - (1 / (k : ℝ)) * G' t| ≤ (1 / (k : ℝ)) * B_r := fun s hs ↦ by
    have hs0 : 0 ≤ s := (div_nonneg (Nat.cast_nonneg r) hk_pos.le).trans hs.1
    have hc₁_v : c₁ + 1 / (k : ℝ) ≤ 1 := by dsimp [c₁]; rw [← add_div, div_le_one hk_pos]; linarith
    have hs1 : s + 1 / (k : ℝ) ≤ 1 := by linarith [hs.2]
    have hftc : G (s + 1 / (k : ℝ)) - G s = ∫ v in (0 : ℝ)..(1 / (k : ℝ)), G' (s + v) := by
      have hf := ftc_Icc_of_hasDerivWithinAt hG_deriv hG'_cont.continuousOn
        hs0 (le_add_of_nonneg_right (by positivity)) hs1
      have hc := intervalIntegral.integral_comp_add_left G' s (a := (0 : ℝ)) (b := 1 / (k : ℝ))
      rw [add_zero] at hc; exact hf.symm.trans hc.symm
    have hsub_int : (∫ v in (0 : ℝ)..(1 / (k : ℝ)), G' (s + v)) - (1 / (k : ℝ)) * G' t =
        ∫ v in (0 : ℝ)..(1 / (k : ℝ)), (G' (s + v) - G' t) := by
      have hcv : (1 / (k : ℝ)) * G' t = ∫ _v in (0 : ℝ)..(1 / (k : ℝ)), G' t := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      rw [hcv]; exact (intervalIntegral.integral_sub
        ((hG'_cont.comp (continuous_const.add continuous_id)).intervalIntegrable 0 (1 / (k : ℝ)))
        (intervalIntegrable_const (μ := volume))).symm
    rw [hftc, hsub_int]
    have hpt : ∀ v ∈ Set.Icc (0 : ℝ) (1 / (k : ℝ)), |G' (s + v) - G' t| ≤ B_r := fun v hv ↦ by
      have hrm_hi : (r : ℝ) / (m : ℝ) ≤ ((r : ℝ) + 2) / (k : ℝ) := by
        rw [div_le_div_iff₀ hm_pos hk_pos]; nlinarith
      have hrm_lo : (r : ℝ) / (k : ℝ) ≤ (r : ℝ) / (m : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg r) hm_pos (by linarith)
      have hsv_hi : s + v ≤ ((r : ℝ) + 2) / (k : ℝ) := by
        have : c₁ + 1 / (k : ℝ) = ((r : ℝ) + 2) / (k : ℝ) := by dsimp [c₁]; ring
        linarith [hs.2, hv.2]
      have hsv_lo : (r : ℝ) / (k : ℝ) ≤ s + v := by dsimp [c₀] at hs; linarith [hs.1, hv.1]
      have hk2 : ((r : ℝ) + 2) / (k : ℝ) - (r : ℝ) / (k : ℝ) = 2 / (k : ℝ) := by ring
      have hdist : |(s + v) - t| ≤ |(r : ℝ) / (m : ℝ) - t| + 2 / (k : ℝ) :=
        (abs_sub_le (s + v) ((r : ℝ) / (m : ℝ)) t).trans (by
          linarith [(abs_le.mpr ⟨by linarith, by linarith⟩ : |(s + v) - (r : ℝ) / (m : ℝ)| ≤ _)])
      have hrpow := (Real.rpow_le_rpow (abs_nonneg _) hdist hp₀.le).trans
        (Real.rpow_add_le_add_rpow (abs_nonneg _) (by positivity) hp₀.le hp₁)
      exact (hG'_hold (s + v) ⟨by linarith [hv.1], by linarith [hv.2]⟩ t ht).trans
        (mul_le_mul_of_nonneg_left hrpow (by positivity))
    have hmono := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
      (((hG'_cont.comp (continuous_const.add continuous_id)).sub continuous_const).abs
        |>.intervalIntegrable 0 (1 / (k : ℝ))) (intervalIntegrable_const (μ := volume)) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    exact (intervalIntegral.abs_integral_le_integral_abs (by positivity)).trans hmono
  have hdiff_cont : Continuous (fun s : ℝ ↦ G (s + 1 / (k : ℝ)) - G s) :=
    (hG_cont.comp (continuous_id.add continuous_const)).sub hG_cont
  rw [hconst_G', ha_diff, ← mul_sub, abs_mul, abs_of_pos (sq_pos_of_pos hk_pos),
    ← intervalIntegral.integral_sub (hdiff_cont.intervalIntegrable c₀ c₁)
      (intervalIntegrable_const (μ := volume))]
  have hout := (intervalIntegral.abs_integral_le_integral_abs hc₀_le_c₁).trans <|
    intervalIntegral.integral_mono_on hc₀_le_c₁
      (((hdiff_cont.sub continuous_const).abs).intervalIntegrable c₀ c₁)
      (intervalIntegrable_const (μ := volume)) hinner_le
  rw [intervalIntegral.integral_const, smul_eq_mul,
    show c₁ - c₀ = 1 / (k : ℝ) by dsimp [c₀, c₁]; ring] at hout
  exact (mul_le_mul_of_nonneg_left hout (by positivity)).trans_eq (by field_simp)

private lemma norm_sub_le_pi_mul_specLipSlope_of_integral_eq {f₀ g : SpecFun}
    (hg_bdd : HasBoundedSpecSlope (g - f₀))
    (hint_eq : ∫ u in (0 : ℝ)..Real.pi, Set.IccExtend Real.pi_pos.le g u =
      ∫ u in (0 : ℝ)..Real.pi, Set.IccExtend Real.pi_pos.le f₀ u) :
    ‖g - f₀‖ ≤ Real.pi * specLipSlope (g - f₀) := by
  set hDiff : SpecFun := g - f₀
  have hint_zero : ∫ u in (0 : ℝ)..Real.pi, Set.IccExtend Real.pi_pos.le hDiff u = 0 := by
    rw [show ∫ u in (0 : ℝ)..Real.pi, Set.IccExtend Real.pi_pos.le hDiff u =
        ∫ u in (0 : ℝ)..Real.pi,
          (Set.IccExtend Real.pi_pos.le g u - Set.IccExtend Real.pi_pos.le f₀ u) from
          intervalIntegral.integral_congr fun u hu ↦ by
        rw [Set.uIcc_of_le Real.pi_pos.le] at hu; simp [hDiff, Set.IccExtend_of_mem _ _ hu],
      intervalIntegral.integral_sub ((g.continuous.Icc_extend').intervalIntegrable 0 Real.pi)
        ((f₀.continuous.Icc_extend').intervalIntegrable 0 Real.pi), hint_eq, sub_self]
  refine (ContinuousMap.norm_le _ (mul_nonneg Real.pi_pos.le (specLipSlope_nonneg hDiff))).mpr
    fun ω ↦ ?_
  rw [Real.norm_eq_abs, show hDiff ω = (Real.pi)⁻¹ *
      ∫ u in (0 : ℝ)..Real.pi, (hDiff ω - Set.IccExtend Real.pi_pos.le hDiff u) by
    rw [intervalIntegral.integral_sub (intervalIntegrable_const (μ := volume))
        ((hDiff.continuous.Icc_extend').intervalIntegrable 0 Real.pi),
      hint_zero, sub_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ Real.pi_ne_zero, one_mul],
    abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
  have hint_le := (intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le).trans <|
    intervalIntegral.integral_mono_on Real.pi_pos.le
      (((continuous_const.sub (hDiff.continuous.Icc_extend')).abs).intervalIntegrable 0 Real.pi)
      (intervalIntegrable_const (μ := volume)) fun u hu ↦ by
        change |hDiff ω - Set.IccExtend Real.pi_pos.le hDiff u| ≤ Real.pi * specLipSlope hDiff
        rw [Set.IccExtend_of_mem _ _ hu]
        exact (abs_sub_le_specLipSlope_mul hg_bdd ω ⟨u, hu⟩).trans <|
          (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [ω.2.1, hu.2],
            by linarith [ω.2.2, hu.1]⟩) (specLipSlope_nonneg hDiff)).trans_eq (mul_comm _ _)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint_le
  exact (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr Real.pi_pos.le)).trans_eq <| by
    rw [← mul_assoc, inv_mul_cancel₀ Real.pi_ne_zero, one_mul]

/-- **Bernstein–Kantorovich `C^{1, a - 1}` Lipschitz-norm approximation** (`BvM.tex` L852–855,
Lorentz 2012 Theorem 1.6.1 & §1.8): under `IsSpectralModelAssump f₀ a`, there exists `C_app > 0`
such that `specLipNorm (kantorovichSpecCurve f₀ k - f₀) ≤ C_app * k^{-(a - 1) / 2}` for all
`k ≥ 2`. -/
theorem IsSpectralModelAssump.exists_specLipNorm_kantorovichSpecCurve_sub_le
    {f₀ : SpecFun} {a : ℝ} (hf₀ : IsSpectralModelAssump f₀ a) :
    ∃ C_app : ℝ, 0 < C_app ∧ ∀ k : ℕ, 2 ≤ k →
      specLipNorm (kantorovichSpecCurve f₀ k - f₀) ≤ C_app * (k : ℝ) ^ (-(a - 1) / 2) := by
  obtain ⟨_, ha1, ha2, _⟩ := isSpectralModelAssump_iff.mp hf₀
  obtain ⟨f₀', L_H, hL_nn, hf₀'_deriv, hf₀'_hold⟩ := hf₀.exists_holder_deriv
  set p : ℝ := a - 1; have hp₀ : 0 < p := by dsimp [p]; linarith
  have hp₁ : p ≤ 1 := by dsimp [p]; linarith
  set G : ℝ → ℝ := fun s ↦ Set.IccExtend Real.pi_pos.le f₀ (Real.pi * s)
  set G' : ℝ → ℝ := fun s ↦ Real.pi * Set.IccExtend Real.pi_pos.le f₀' (Real.pi * s)
  have hG_cont : Continuous G :=
    (f₀.continuous.Icc_extend').comp (continuous_const.mul continuous_id)
  have hG'_cont : Continuous G' :=
    continuous_const.mul ((f₀'.continuous.Icc_extend').comp (continuous_const.mul continuous_id))
  have hG_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt G (G' s) (Set.Icc (0 : ℝ) 1) s :=
    fun s hs ↦ by
      have hps : Real.pi * s ∈ Set.Icc (0 : ℝ) Real.pi :=
        ⟨mul_nonneg Real.pi_pos.le hs.1, by nlinarith [Real.pi_pos, hs.2]⟩
      have hd_pi : HasDerivWithinAt (fun u : ℝ ↦ Real.pi * u) Real.pi (Set.Icc (0 : ℝ) 1) s := by
        simpa only [mul_one] using ((hasDerivAt_id' s).const_mul Real.pi).hasDerivWithinAt
      exact (HasDerivWithinAt.comp s (hf₀'_deriv ⟨Real.pi * s, hps⟩) hd_pi fun u hu ↦
        ⟨mul_nonneg Real.pi_pos.le hu.1, mul_le_of_le_one_right Real.pi_pos.le hu.2⟩).congr_deriv
          (by dsimp [G']; rw [Set.IccExtend_of_mem _ f₀' hps, mul_comm])
  have hG'_hold : ∀ s₁ ∈ Set.Icc (0 : ℝ) 1, ∀ s₂ ∈ Set.Icc (0 : ℝ) 1,
      |G' s₁ - G' s₂| ≤ (L_H * Real.pi ^ (1 + p)) * |s₁ - s₂| ^ p := fun s₁ hs₁ s₂ hs₂ ↦ by
    have hp₁' : Real.pi * s₁ ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨mul_nonneg Real.pi_pos.le hs₁.1, by nlinarith [Real.pi_pos, hs₁.2]⟩
    have hp₂' : Real.pi * s₂ ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨mul_nonneg Real.pi_pos.le hs₂.1, by nlinarith [Real.pi_pos, hs₂.2]⟩
    have hh := hf₀'_hold ⟨Real.pi * s₁, hp₁'⟩ ⟨Real.pi * s₂, hp₂'⟩
    rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos, Real.mul_rpow Real.pi_pos.le (abs_nonneg _)]
      at hh
    dsimp [G']
    rw [Set.IccExtend_of_mem _ f₀' hp₁', Set.IccExtend_of_mem _ f₀' hp₂', ← mul_sub,
      abs_mul, abs_of_pos Real.pi_pos, Real.rpow_add Real.pi_pos 1 p, Real.rpow_one]
    nlinarith [Real.pi_pos]
  set M_slope : ℝ := 2 * ‖f₀'‖ + L_H * Real.pi ^ p * 4
  set C₃ : ℝ := (Real.pi + 1) * M_slope + 1
  set C₂ : ℝ := (specLipNorm (kantorovichSpecCurve f₀ 2 - f₀) + 1) * (2 : ℝ) ^ (p / 2)
  set C_app : ℝ := max C₂ C₃
  have hC_pos : 0 < C_app := lt_of_lt_of_le (by
    have : 0 ≤ M_slope := by dsimp [M_slope]; positivity
    dsimp [C₃]; nlinarith [Real.pi_pos]) (le_max_right C₂ C₃)
  refine ⟨C_app, hC_pos, fun k hk ↦ ?_⟩
  rcases eq_or_lt_of_le hk with rfl | hk_ge3
  · have hpow : (2 : ℝ) ^ (p / 2) * (2 : ℝ) ^ (-p / 2) = 1 := by
      rw [← Real.rpow_add two_pos, show p / 2 + -p / 2 = 0 by ring, Real.rpow_zero]
    exact (le_add_of_nonneg_right zero_le_one).trans <|
      (show specLipNorm (kantorovichSpecCurve f₀ 2 - f₀) + 1 = C₂ * (2 : ℝ) ^ (-p / 2) by
        dsimp [C₂]; rw [mul_assoc, hpow, mul_one]).trans_le
        (mul_le_mul_of_nonneg_right (le_max_left C₂ C₃) (by positivity))
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    set m : ℕ := k - 2; have hm_ne : m ≠ 0 := by omega
    set dK : SpecFun := ⟨fun ω : SpecDom ↦ (Real.pi)⁻¹ * ∑ j : Fin k,
        kantorovichWeights f₀ k j * deriv (bernsteinBetaPDFReal (k - 1) j.1) ((ω : ℝ) / Real.pi),
      continuous_bernsteinSpecCurveDeriv k (kantorovichWeights f₀ k)⟩
    have hd_sub : ∀ ω : SpecDom,
        HasDerivWithinAt (Set.IccExtend Real.pi_pos.le (kantorovichSpecCurve f₀ k - f₀))
          ((dK - f₀') ω) (Set.Icc (0 : ℝ) Real.pi) (ω : ℝ) := fun ω ↦
      ((hasDerivWithinAt_bernsteinSpecCurve k (kantorovichWeights f₀ k) ω).sub
        (hf₀'_deriv ω)).congr (fun x hx ↦ by simp [Set.IccExtend_of_mem _ _ hx]) (by simp)
    have hslope_le : specLipSlope (kantorovichSpecCurve f₀ k - f₀) ≤
        M_slope * (k : ℝ) ^ (-p / 2) := by
      rw [IsSpecC1.specLipSlope_eq_norm_deriv hd_sub]
      refine (ContinuousMap.norm_le _ (by dsimp [M_slope]; positivity)).mpr fun ω ↦ ?_
      rw [Real.norm_eq_abs]; set t : ℝ := (ω : ℝ) / Real.pi; have ht := unit_mem_Icc_div_pi ω
      have hG'_t : G' t = Real.pi * f₀' ω := by
        dsimp [G', t]; rw [mul_div_cancel₀ _ Real.pi_ne_zero, Set.IccExtend_val]
      set a_wt : ℕ → ℝ := fun r ↦ ∫ s in ((r : ℝ) / (k : ℝ))..(((r : ℝ) + 1) / (k : ℝ)), G s
      have hpi_dK : Real.pi * dK ω = ((k : ℝ) * ((k : ℝ) - 1)) * ∑ r ∈ Finset.range (m + 1),
          (a_wt (r + 1) - a_wt r) * (bernsteinPolynomial ℝ m r).eval t := by
        dsimp only [dK, ContinuousMap.coe_mk]
        rw [← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]
        have hfin : ∑ j : Fin k, kantorovichWeights f₀ k j *
            deriv (bernsteinBetaPDFReal (k - 1) j.1) t =
            (k : ℝ) * ∑ r ∈ Finset.range (k - 1 + 1),
              a_wt r * (Polynomial.derivative (bernsteinPolynomial ℝ (k - 1) r)).eval t := by
          have hk_eq : k - 1 + 1 = k := by omega
          have hk_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hk_eq
          rw [hk_eq, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [kantorovichWeights_eq_intervalIntegral_unit,
              (hasDerivAt_bernsteinBetaPDFReal (k - 1) j.1 t).deriv, hk_cast]
            dsimp [a_wt, G]; ring
        rw [hfin, deriv_bernstein_weighted_sum (by omega : 1 ≤ k - 1),
          show k - 1 - 1 = m by omega, show k - 1 = m + 1 by omega,
          show ((m + 1 : ℕ) : ℝ) = (k : ℝ) - 1 by
            have : (m : ℝ) + 2 = (k : ℝ) := by exact_mod_cast (by omega : m + 2 = k)
            push_cast; linarith]
        ring
      have hbern_sum : ∑ r ∈ Finset.range (m + 1), (bernsteinPolynomial ℝ m r).eval t = 1 := by
        rw [← Polynomial.eval_finsetSum, bernsteinPolynomial.sum, Polynomial.eval_one]
      set K₂ : ℝ := ∑ r ∈ Finset.range (m + 1),
        (k : ℝ) ^ 2 * (a_wt (r + 1) - a_wt r) * (bernsteinPolynomial ℝ m r).eval t
      have hpi_dK_eq : Real.pi * dK ω = (1 - 1 / (k : ℝ)) * K₂ := by
        rw [hpi_dK]; dsimp [K₂]; rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by field_simp [hk_pos.ne']
      have hK₂_err : |K₂ - G' t| ≤
          (L_H * Real.pi ^ (1 + p)) * ((4 * (m : ℝ)) ^ (-p / 2) + (2 / (k : ℝ)) ^ p) := by
        rw [show K₂ - G' t = ∑ r ∈ Finset.range (m + 1),
            ((k : ℝ) ^ 2 * (a_wt (r + 1) - a_wt r) - G' t) * (bernsteinPolynomial ℝ m r).eval t by
          dsimp [K₂]; simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
            hbern_sum, mul_one]]
        have hs_le : ∑ r ∈ Finset.range (m + 1),
            |((k : ℝ) ^ 2 * (a_wt (r + 1) - a_wt r) - G' t) *
              (bernsteinPolynomial ℝ m r).eval t| ≤
            (L_H * Real.pi ^ (1 + p)) * ((∑ r ∈ Finset.range (m + 1),
                (bernsteinPolynomial ℝ m r).eval t * |(r : ℝ) / (m : ℝ) - t| ^ p) +
              (2 / (k : ℝ)) ^ p * ∑ r ∈ Finset.range (m + 1),
                (bernsteinPolynomial ℝ m r).eval t) := by
          refine (Finset.sum_le_sum (g := fun r : ℕ ↦
              (L_H * Real.pi ^ (1 + p)) * (|(r : ℝ) / (m : ℝ) - t| ^ p + (2 / (k : ℝ)) ^ p) *
                (bernsteinPolynomial ℝ m r).eval t) fun r hr ↦ ?_).trans_eq ?_
          · have hnn := eval_bernsteinPolynomial_nonneg (m := m) (r := r) ht
            rw [abs_mul, abs_of_nonneg hnn]
            exact mul_le_mul_of_nonneg_right (kantorovich_cell_err hG_cont hG'_cont hG_deriv hp₀
              hp₁ hL_nn hG'_hold (Nat.pos_of_ne_zero hm_ne) (by omega : m + 2 = k) ht hr) hnn
          · rw [Finset.mul_sum (Finset.range (m + 1)), ← Finset.sum_add_distrib, Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ ↦ by ring
        refine ((Finset.abs_sum_le_sum_abs _ _).trans hs_le).trans ?_
        rw [hbern_sum, mul_one]
        exact mul_le_mul_of_nonneg_left
          (add_le_add (sum_bernstein_rpow_abs_sub_le hm_ne ht hp₀ hp₁) le_rfl) (by positivity)
      have hterm1 : (4 * (m : ℝ)) ^ (-p / 2) ≤ (k : ℝ) ^ (-p / 2) :=
        Real.rpow_le_rpow_of_nonpos hk_pos (by
          have : (m : ℝ) + 2 = (k : ℝ) := by exact_mod_cast (by omega : m + 2 = k)
          have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge3
          linarith) (by linarith)
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      have hterm2 : (2 / (k : ℝ)) ^ p ≤ 2 * (k : ℝ) ^ (-p / 2) := by
        rw [Real.div_rpow zero_le_two hk_pos.le p, div_eq_mul_inv, ← Real.rpow_neg hk_pos.le]
        exact mul_le_mul (by simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le one_le_two hp₁)
          (Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)) (by positivity) zero_le_two
      have hk_inv_le : 1 / (k : ℝ) ≤ (k : ℝ) ^ (-p / 2) := by
        rw [one_div, ← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
      have herr3 : |K₂ - G' t| ≤ (L_H * Real.pi ^ (1 + p)) * (3 * (k : ℝ) ^ (-p / 2)) :=
        hK₂_err.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      have hG'_abs : |G' t| ≤ Real.pi * ‖f₀'‖ := by
        rw [hG'_t, abs_mul, abs_of_pos Real.pi_pos]
        exact mul_le_mul_of_nonneg_left (Real.norm_eq_abs _ ▸ f₀'.norm_coe_le_norm ω)
          Real.pi_pos.le
      have h1k_K₂ : (1 / (k : ℝ)) * |K₂| ≤
          Real.pi * ‖f₀'‖ * (k : ℝ) ^ (-p / 2) +
            (L_H * Real.pi ^ (1 + p)) * (k : ℝ) ^ (-p / 2) := by
        have hK₂_bd : |K₂| ≤ |G' t| + (L_H * Real.pi ^ (1 + p)) * (3 * (k : ℝ) ^ (-p / 2)) :=
          (abs_add_le (G' t) (K₂ - G' t)).trans' (by rw [add_sub_cancel]) |>.trans (by linarith)
        have h1 := mul_le_mul_of_nonneg_left hK₂_bd (by positivity : 0 ≤ 1 / (k : ℝ))
        have h2 := mul_le_mul hk_inv_le hG'_abs (abs_nonneg _) (by positivity)
        have h3 := mul_le_mul_of_nonneg_right
          (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk_ge3) : 1 / (k : ℝ) ≤ 1 / 3)
          (by positivity : 0 ≤ (L_H * Real.pi ^ (1 + p)) * (3 * (k : ℝ) ^ (-p / 2)))
        linarith
      have hpi_diff : |Real.pi * (dK ω - f₀' ω)| ≤ (Real.pi * M_slope) * (k : ℝ) ^ (-p / 2) := by
        rw [show Real.pi * (dK ω - f₀' ω) = (K₂ - G' t) - (1 / (k : ℝ)) * K₂ by
            rw [mul_sub, hpi_dK_eq, ← hG'_t]; ring]
        have htri : |(K₂ - G' t) - (1 / (k : ℝ)) * K₂| ≤ |K₂ - G' t| + (1 / (k : ℝ)) * |K₂| :=
          (abs_sub _ _).trans <| by rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (k : ℝ))]
        have hpow_pi : Real.pi ^ (1 + p) = Real.pi * Real.pi ^ p := by
          rw [Real.rpow_add Real.pi_pos 1 p, Real.rpow_one]
        rw [hpow_pi] at herr3 h1k_K₂
        have h1' : Real.pi * ‖f₀'‖ * (k : ℝ) ^ (-p / 2) ≤
            Real.pi * (2 * ‖f₀'‖) * (k : ℝ) ^ (-p / 2) :=
          mul_le_mul_of_nonneg_right (by nlinarith [Real.pi_pos, norm_nonneg f₀']) (by positivity)
        have hadd_bd : |K₂ - G' t| + (1 / (k : ℝ)) * |K₂| ≤
            (Real.pi * M_slope) * (k : ℝ) ^ (-p / 2) := by
          dsimp [M_slope]
          have : Real.pi * (2 * ‖f₀'‖ + L_H * Real.pi ^ p * 4) * (k : ℝ) ^ (-p / 2) =
              Real.pi * (2 * ‖f₀'‖) * (k : ℝ) ^ (-p / 2) +
                4 * (L_H * (Real.pi * Real.pi ^ p)) * (k : ℝ) ^ (-p / 2) := by ring
          linarith
        exact htri.trans hadd_bd
      rw [abs_mul, abs_of_pos Real.pi_pos] at hpi_diff
      rw [ContinuousMap.sub_apply]; nlinarith [Real.pi_pos]
    have hint_eq : ∫ u in (0 : ℝ)..Real.pi,
        Set.IccExtend Real.pi_pos.le (kantorovichSpecCurve f₀ k) u =
        ∫ u in (0 : ℝ)..Real.pi, Set.IccExtend Real.pi_pos.le f₀ u := by
      rw [kantorovichSpecCurve_def, integral_zero_pi_bernsteinSpecCurve]
      have hsum_unit : ∑ j : Fin k, kantorovichWeights f₀ k j = ∫ s in (0 : ℝ)..1, G s := by
        rw [show ∑ j : Fin k, kantorovichWeights f₀ k j =
            ∑ r ∈ Finset.range k, ∫ s in ((r : ℝ) / (k : ℝ))..(((r : ℝ) + 1) / (k : ℝ)), G s by
          rw [← Fin.sum_univ_eq_sum_range]
          exact Finset.sum_congr rfl fun j _ ↦ kantorovichWeights_eq_intervalIntegral_unit f₀ k j]
        have hind : ∀ n : ℕ, ∑ r ∈ Finset.range n,
            (∫ s in ((r : ℝ) / (k : ℝ))..(((r : ℝ) + 1) / (k : ℝ)), G s) =
            ∫ s in (0 : ℝ)..((n : ℝ) / (k : ℝ)), G s := fun n ↦ by
          induction n with
          | zero => simp
          | succ n ih =>
            rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one,
              intervalIntegral.integral_add_adjacent_intervals
                (hG_cont.intervalIntegrable 0 _) (hG_cont.intervalIntegrable _ _)]
        rw [hind k, div_self hk_pos.ne']
      rw [hsum_unit]
      have hcomp_pi := intervalIntegral.integral_comp_mul_left
        (f := Set.IccExtend Real.pi_pos.le f₀) (a := (0 : ℝ)) (b := 1) Real.pi_ne_zero
      rw [mul_zero, mul_one, smul_eq_mul] at hcomp_pi
      dsimp [G]; rw [hcomp_pi, ← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]
    have hsup_le := norm_sub_le_pi_mul_specLipSlope_of_integral_eq
      (IsSpecC1.hasBoundedSpecSlope_and_eq_norm_deriv hd_sub).1 hint_eq
    rw [specLipNorm_apply]
    have h1 : ‖kantorovichSpecCurve f₀ k - f₀‖ + specLipSlope (kantorovichSpecCurve f₀ k - f₀) ≤
        (Real.pi + 1) * (M_slope * (k : ℝ) ^ (-p / 2)) := by
      linarith [mul_le_mul_of_nonneg_left hslope_le (by positivity : 0 ≤ Real.pi + 1)]
    have h2 : (Real.pi + 1) * (M_slope * (k : ℝ) ^ (-p / 2)) ≤ C₃ * (k : ℝ) ^ (-p / 2) := by
      dsimp [C₃]; nlinarith [Real.rpow_pos_of_pos hk_pos (-p / 2)]
    exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right (le_max_right C₂ C₃) (by positivity))

end KantorovichApproximation

end Papers.arxiv_2409_16207
