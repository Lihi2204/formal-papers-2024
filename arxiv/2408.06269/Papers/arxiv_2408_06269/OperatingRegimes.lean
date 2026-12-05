module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihad Fahs, Ibrahim Abou-Faycal, Ibrahim
   Issa, "Testing the Isotropic Cauchy Hypothesis", arXiv:2408.06269 (v1),
   https://arxiv.org/abs/2408.06269, DOI: https://doi.org/10.3390/e26121084. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_06269.Preliminaries

/-!
# Operating Regimes `(R-i)`, `(R-ii)`, and `(R-iii)`

This module develops the operating-regime analysis from Section 4.2 (`Operating Regime`) of
Fahs, Abou-Faycal, and Issa (`arXiv:2408.06269v1`), establishing:

1. **Deviation parameter `δ_n` and large-deviation rate function `rateFn`**: `\eqref{eq:deltan}`,
   nonnegativity/positivity of `x - 1 - ln x`, and the exact identity `rate_eq_of_mem_eta`
   relating both scaled intersection roots $x_i = 2(r_i^2 + 1)/(\xi^2(n+1))$ to
   $(2/(n+1)) \ln(\eta_{\max}/\eta)$.
2. **Regime `(R-i)`** (`(η / η_max)^{2 / (n + 1)} → 1`): `argW → (-e⁻¹)⁺`, `δ_n → 0⁺`,
   `δ_n ~ 2 √(ln(η_max/η) / n)`, and root asymptotics for $r_1^2$ and $r_2^2$.
3. **Regime `(R-ii)`** (`(η / η_max)^{2 / (n + 1)} → κ ∈ (0, 1)`): fixed-branch scaling limits
   `\eqref{eq:caseii0}` and `\eqref{eq:caseii-1}` for $r_1^2$ and $r_2^2$.
4. **Regime `(R-iii)`** (`(η / η_max)^{2 / (n + 1)} → 0`): logarithmic and polynomial root
   asymptotics `\eqref{tailr1R22}` and `\eqref{tailr2R22}`.

## Main declarations

* `Papers.«arxiv-2408.06269».deltaN`, `Papers.«arxiv-2408.06269».rateFn`,
  `Papers.«arxiv-2408.06269».deltaN_sq_eq`, `Papers.«arxiv-2408.06269».deltaN_eq_sqrt_argW`,
  `Papers.«arxiv-2408.06269».rate_eq_of_mem_eta`,
  `Papers.«arxiv-2408.06269».tendsto_div_etaMax_rpow_iff`.
* `Papers.«arxiv-2408.06269».tendsto_argW_regime1`,
  `Papers.«arxiv-2408.06269».tendsto_deltaN_nhdsGT_zero`,
  `Papers.«arxiv-2408.06269».tendsto_deltaN_div_sqrt_log`,
  `Papers.«arxiv-2408.06269».tendsto_deltaN_div_sqrt_log_nat`,
  `Papers.«arxiv-2408.06269».tendsto_rootR1Sq_div_rMax`,
  `Papers.«arxiv-2408.06269».tendsto_rootR2Sq_div_rMax`,
  `Papers.«arxiv-2408.06269».tendsto_one_sub_scaledRoot1_div_deltaN`,
  `Papers.«arxiv-2408.06269».tendsto_scaledRoot2_sub_one_div_deltaN`,
  `Papers.«arxiv-2408.06269».tendsto_rootR2Sq_sub_rootR1Sq_div`.
* `Papers.«arxiv-2408.06269».tendsto_argW_regime2`,
  `Papers.«arxiv-2408.06269».tendsto_rootR1Sq_scaled_regime2`,
  `Papers.«arxiv-2408.06269».tendsto_rootR2Sq_scaled_regime2`,
  `Papers.«arxiv-2408.06269».neg_lambertW_mem_Ioo`,
  `Papers.«arxiv-2408.06269».one_lt_neg_lambertWNeg`.
* `Papers.«arxiv-2408.06269».tendsto_argW_regime3`,
  `Papers.«arxiv-2408.06269».tendsto_rootR1Sq_add_one_regime3`,
  `Papers.«arxiv-2408.06269».tendsto_rootR1Sq_add_one_div_regime3`,
  `Papers.«arxiv-2408.06269».tendsto_rootR2Sq_regime3`.

## Source correspondence

* `Arxiv.tex`:
  - Section 4.2 (`\label{sec:or}`), Regimes `(R-i)`, `(R-ii)`, `(R-iii)`, Eq. `\eqref{eq:deltan}`,
    `\eqref{eq:caseii0}`, `\eqref{eq:caseii-1}`, `\eqref{tailr1R22}`, `\eqref{tailr2R22}`.

## Formalization notes

None in this module.
-/

public section

noncomputable section

open Real Set Filter Topology

namespace Papers.arxiv_2408_06269

/-! ### Deviation parameter `δ_n` and large-deviation rate identity -/

/-- Deviation parameter `δ_n = √2 √(1 - (η / η_max)^{2 / (n + 1)})` (`\eqref{eq:deltan}`). -/
def deltaN (n : ℕ) (ξ η : ℝ) : ℝ :=
  Real.sqrt 2 * Real.sqrt (1 - (η / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)))

/-- Unfolding lemma for `deltaN`. -/
theorem deltaN_def (n : ℕ) (ξ : ℝ) :
    deltaN n ξ = fun η ↦
      Real.sqrt 2 * Real.sqrt (1 - (η / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1))) := by rfl

/-- Evaluation lemma for `deltaN`. -/
@[simp]
theorem deltaN_apply (n : ℕ) (ξ η : ℝ) :
    deltaN n ξ η =
      Real.sqrt 2 * Real.sqrt (1 - (η / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1))) := by rfl

/-- Large-deviation rate function `x - 1 - ln x` on `(0, ∞)`. -/
def rateFn (x : ℝ) : ℝ :=
  x - 1 - Real.log x

/-- Unfolding lemma for `rateFn`. -/
theorem rateFn_def : rateFn = fun x ↦ x - 1 - Real.log x := by rfl

/-- Evaluation lemma for `rateFn`. -/
@[simp]
theorem rateFn_apply (x : ℝ) : rateFn x = x - 1 - Real.log x := by rfl

/-- Nonnegativity `0 ≤ rateFn x` for `x > 0`. -/
theorem rateFn_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ rateFn x := by
  rw [rateFn_apply]; linarith [Real.log_le_sub_one_of_pos hx]

/-- Strict positivity `0 < rateFn x` for `x > 0` and `x ≠ 1`. -/
theorem rateFn_pos {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) : 0 < rateFn x := by
  rw [rateFn_apply]; linarith [Real.log_lt_sub_one_of_pos hx hx1]

/-- Exact relation `2 (e · argW + 1) = δ_n²` for `0 < η ≤ η_max`. -/
theorem deltaN_sq_eq (n : ℕ) {ξ η : ℝ} (hξ : 0 < ξ) (hη₀ : 0 < η) (hη : η ≤ etaMax n ξ) :
    deltaN n ξ η ^ 2 = 2 * (Real.exp 1 * argW n ξ η + 1) := by
  have hm : 0 < etaMax n ξ := etaMax_pos n hξ
  have hr : (η / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)) ≤ 1 :=
    Real.rpow_le_one (div_nonneg hη₀.le hm.le) ((div_le_one hm).mpr hη) (by positivity)
  have he1 : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [deltaN_apply, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (sub_nonneg.mpr hr),
    argW_apply]
  linear_combination 2 * (η / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)) * he1

/-- Square-root identity `δ_n = √(2 (e · argW + 1))` for `0 < η ≤ η_max`. -/
theorem deltaN_eq_sqrt_argW (n : ℕ) {ξ η : ℝ} (hξ : 0 < ξ) (hη₀ : 0 < η) (hη : η ≤ etaMax n ξ) :
    deltaN n ξ η = Real.sqrt (2 * (Real.exp 1 * argW n ξ η + 1)) := by
  have hnn : 0 ≤ deltaN n ξ η := by rw [deltaN_apply]; positivity
  rw [← deltaN_sq_eq n hξ hη₀ hη, Real.sqrt_sq hnn]

private lemma scaledRoot_eq_neg_branch (n : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (w : ℝ) :
    2 * (-ξ ^ 2 * (((n : ℝ) + 1) / 2) * w - 1 + 1) / (ξ ^ 2 * ((n : ℝ) + 1)) = -w := by
  field_simp [hξ.ne']; ring

private lemma rateFn_neg_branch_eq (n : ℕ) {ξ η w : ℝ} (hξ : 0 < ξ) (hη₀ : 0 < η)
    (hw_neg : w < 0) (hw_eq : w * Real.exp w = argW n ξ η) :
    rateFn (-w) = (2 : ℝ) / ((n : ℝ) + 1) * Real.log (etaMax n ξ / η) := by
  have hm : 0 < etaMax n ξ := etaMax_pos n hξ
  have hmul : (-w) * Real.exp w =
      Real.exp (-1) * (η / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)) := by
    rw [neg_mul, hw_eq, argW_apply]; ring
  have hlog := congrArg Real.log hmul
  rw [Real.log_mul (neg_pos.mpr hw_neg).ne' (Real.exp_ne_zero _), Real.log_exp,
    Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos (div_pos hη₀ hm) _).ne',
    Real.log_exp, Real.log_rpow (div_pos hη₀ hm), Real.log_div hη₀.ne' hm.ne'] at hlog
  rw [rateFn_apply, Real.log_div hm.ne' hη₀.ne']
  linarith

/-- Exact rate-function identity (`\eqref{eq:changevarLap}`): for `0 < η ≤ η_max`, both scaled
roots `x₁ = 2(r₁² + 1)/(ξ²(n+1)) ∈ (0, 1]` and `x₂ = 2(r₂² + 1)/(ξ²(n+1)) ∈ [1, ∞)` satisfy
`xᵢ - 1 - ln xᵢ = (2 / (n + 1)) ln (η_max / η)`, and `2(e · argW + 1) = δ_n²`. -/
theorem rate_eq_of_mem_eta (n : ℕ) {ξ η : ℝ} (hξ : 0 < ξ) (hη₀ : 0 < η)
    (hη : η ≤ etaMax n ξ) :
    2 * (rootR1Sq n ξ η + 1) / (ξ ^ 2 * ((n : ℝ) + 1)) ∈ Ioc 0 1 ∧
      2 * (rootR2Sq n ξ η + 1) / (ξ ^ 2 * ((n : ℝ) + 1)) ∈ Ici 1 ∧
      rateFn (2 * (rootR1Sq n ξ η + 1) / (ξ ^ 2 * ((n : ℝ) + 1))) =
        (2 : ℝ) / ((n : ℝ) + 1) * Real.log (etaMax n ξ / η) ∧
      rateFn (2 * (rootR2Sq n ξ η + 1) / (ξ ^ 2 * ((n : ℝ) + 1))) =
        (2 : ℝ) / ((n : ℝ) + 1) * Real.log (etaMax n ξ / η) ∧
      2 * (Real.exp 1 * argW n ξ η + 1) = deltaN n ξ η ^ 2 := by
  have harg_ge : -Real.exp (-1) ≤ argW n ξ η := neg_exp_neg_one_le_argW n hξ hη₀ hη
  have harg_neg : argW n ξ η < 0 := argW_neg n hξ hη₀
  have hW0_neg : Real.lambertW (argW n ξ η) < 0 := by
    by_contra h; push Not at h
    exact absurd ((Real.lambertW_nonneg_iff harg_ge).mp h) (not_le_of_gt harg_neg)
  have hW0_ge : -1 ≤ Real.lambertW (argW n ξ η) := Real.lambertW_ge_neg_one harg_ge
  have hW1_le : Real.lambertWNeg (argW n ξ η) ≤ -1 := Real.lambertWNeg_le_neg_one harg_ge harg_neg
  have hW1_neg : Real.lambertWNeg (argW n ξ η) < 0 := by linarith
  have hx1 : 2 * (rootR1Sq n ξ η + 1) / (ξ ^ 2 * ((n : ℝ) + 1)) =
      -Real.lambertW (argW n ξ η) := by
    rw [rootR1Sq_apply]; exact scaledRoot_eq_neg_branch n hξ _
  have hx2 : 2 * (rootR2Sq n ξ η + 1) / (ξ ^ 2 * ((n : ℝ) + 1)) =
      -Real.lambertWNeg (argW n ξ η) := by
    rw [rootR2Sq_apply]; exact scaledRoot_eq_neg_branch n hξ _
  refine ⟨?_, ?_, ?_, ?_, (deltaN_sq_eq n hξ hη₀ hη).symm⟩
  · rw [hx1]; exact ⟨neg_pos.mpr hW0_neg, by linarith⟩
  · rw [hx2]; exact show (1 : ℝ) ≤ -Real.lambertWNeg (argW n ξ η) by linarith
  · rw [hx1]; exact rateFn_neg_branch_eq n hξ hη₀ hW0_neg (Real.lambertW_mul_exp harg_ge)
  · rw [hx2]
    exact rateFn_neg_branch_eq n hξ hη₀ hW1_neg (Real.lambertWNeg_mul_exp harg_ge harg_neg)

/-- Equivalence between `(η / η_max)^{2/(n+1)} → L` and `η^{2/(n+1)} → L`. -/
theorem tendsto_div_etaMax_rpow_iff {ξ : ℝ} (hξ : 0 < ξ) {η : ℕ → ℝ}
    (hη : ∀ᶠ n in atTop, 0 < η n) {L : ℝ} :
    Tendsto (fun n : ℕ ↦ (η n / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 L) ↔
      Tendsto (fun n : ℕ ↦ (η n) ^ ((2 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 L) := by
  have heq : ∀ᶠ n in atTop, (η n / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)) =
      (η n) ^ ((2 : ℝ) / ((n : ℝ) + 1)) / (etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)) := by
    filter_upwards [hη] with n hn; exact Real.div_rpow hn.le (etaMax_pos n hξ).le _
  have hm := tendsto_etaMax_rpow hξ
  constructor <;> intro h
  · have hmul : Tendsto (fun n : ℕ ↦
        (η n / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)) *
          (etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 L) := by
      simpa only [mul_one] using h.mul hm
    refine hmul.congr' ?_
    filter_upwards [heq] with n hn
    rw [hn, div_mul_cancel₀ _ (Real.rpow_pos_of_pos (etaMax_pos n hξ) _).ne']
  · have hdiv := h.div hm one_ne_zero
    rw [div_one] at hdiv
    exact hdiv.congr' (heq.mono fun _ hn ↦ hn.symm)

/-! ### Regime `(R-i)` -/

/-- Under Regime `(R-i)`, `argW n ξ (η n) → (-e⁻¹)⁺`. -/
theorem tendsto_argW_regime1 {ξ : ℝ} (hξ : 0 < ξ) {η : ℕ → ℝ}
    (hη : ∀ᶠ n in atTop, 0 < η n ∧ η n < etaMax n ξ)
    (hreg : Tendsto (fun n : ℕ ↦ (η n / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)))
      atTop (𝓝 1)) :
    Tendsto (fun n ↦ argW n ξ (η n)) atTop (𝓝[>] (-Real.exp (-1))) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨by simpa [argW_def] using (tendsto_const_nhds (x := -Real.exp (-1))).mul hreg, ?_⟩
  filter_upwards [hη] with n ⟨hn₀, hnm⟩
  exact neg_exp_neg_one_lt_argW n hξ hn₀ hnm

/-- Under Regime `(R-i)`, `δ_n → 0⁺`. -/
theorem tendsto_deltaN_nhdsGT_zero {ξ : ℝ} (hξ : 0 < ξ) {η : ℕ → ℝ}
    (hη : ∀ᶠ n in atTop, 0 < η n ∧ η n < etaMax n ξ)
    (hreg : Tendsto (fun n : ℕ ↦ (η n / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)))
      atTop (𝓝 1)) :
    Tendsto (fun n ↦ deltaN n ξ (η n)) atTop (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have hsub : Tendsto (fun n : ℕ ↦
        1 - (η n / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hreg
    have hsq : Tendsto (fun n : ℕ ↦
        Real.sqrt (1 - (η n / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hsub
    have hlim : Tendsto (fun n : ℕ ↦
        Real.sqrt 2 * Real.sqrt (1 - (η n / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1))))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := Real.sqrt 2)).mul hsq
    exact hlim.congr fun n ↦ (deltaN_apply n ξ (η n)).symm
  · filter_upwards [hη] with n ⟨hn₀, hnm⟩
    have hm : 0 < etaMax n ξ := etaMax_pos n hξ
    have hr : (η n / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)) < 1 :=
      Real.rpow_lt_one (div_nonneg hn₀.le hm.le) ((div_lt_one hm).mpr hnm) (by positivity)
    rw [deltaN_apply]
    exact mul_pos (Real.sqrt_pos.mpr zero_lt_two) (Real.sqrt_pos.mpr (sub_pos.mpr hr))

/-- Under Regime `(R-i)`, `δ_n / (2 √(ln(η_max / η) / (n + 1))) → 1`. -/
theorem tendsto_deltaN_div_sqrt_log {ξ : ℝ} (hξ : 0 < ξ) {η : ℕ → ℝ}
    (hη : ∀ᶠ n in atTop, 0 < η n ∧ η n < etaMax n ξ)
    (hreg : Tendsto (fun n : ℕ ↦ (η n / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)))
      atTop (𝓝 1)) :
    Tendsto (fun n : ℕ ↦
      deltaN n ξ (η n) / (2 * Real.sqrt (Real.log (etaMax n ξ / η n) / ((n : ℝ) + 1))))
      atTop (𝓝 1) := by
  let t : ℕ → ℝ := fun n ↦ (2 : ℝ) / ((n : ℝ) + 1) * Real.log (etaMax n ξ / η n)
  have ht_pos : ∀ᶠ n in atTop, 0 < t n := by
    filter_upwards [hη] with n ⟨hn₀, hnm⟩
    have : 0 < Real.log (etaMax n ξ / η n) := Real.log_pos ((one_lt_div hn₀).mpr hnm)
    dsimp [t]; positivity
  have ht_eq : ∀ᶠ n in atTop,
      (η n / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)) = Real.exp (-t n) := by
    filter_upwards [hη] with n ⟨hn₀, _⟩
    have hm : 0 < etaMax n ξ := etaMax_pos n hξ
    rw [Real.rpow_def_of_pos (div_pos hn₀ hm)]
    congr 1; dsimp [t]; rw [Real.log_div hn₀.ne' hm.ne', Real.log_div hm.ne' hn₀.ne']; ring
  have ht_lim : Tendsto t atTop (𝓝 0) := by
    have hlog_lim : Tendsto (fun n : ℕ ↦
        -Real.log ((η n / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
      simpa using ((Real.continuousAt_log one_ne_zero).tendsto.comp hreg).neg
    refine hlog_lim.congr' ?_
    filter_upwards [ht_eq] with n hn; rw [hn, Real.log_exp, neg_neg]
  have hquot : Tendsto (fun n : ℕ ↦ (1 - Real.exp (-t n)) / t n) atTop (𝓝 1) := by
    have hadd : Tendsto (fun n : ℕ ↦ 1 + t n) atTop (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add ht_lim
    have hlo : Tendsto (fun n : ℕ ↦ 1 / (1 + t n)) atTop (𝓝 1) := by
      simpa only [one_div, inv_one] using hadd.inv₀ one_ne_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [ht_pos] with n hn
      have h1t : 0 < 1 + t n := by linarith
      have hexp : Real.exp (-t n) ≤ 1 / (1 + t n) := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ h1t (by linarith [Real.add_one_le_exp (t n)])
      have hsub : t n / (1 + t n) ≤ 1 - Real.exp (-t n) := by
        have hid : 1 - 1 / (1 + t n) = t n / (1 + t n) := by field_simp [h1t.ne']; ring
        linarith
      refine (le_div_iff₀ hn).mpr ?_
      calc
        1 / (1 + t n) * t n = t n / (1 + t n) := by ring
        _ ≤ 1 - Real.exp (-t n) := hsub
    · filter_upwards [ht_pos] with n hn
      exact (div_le_one hn).mpr (by linarith [Real.add_one_le_exp (-t n)])
  have hsqrt := (Real.continuous_sqrt.tendsto 1).comp hquot
  rw [Real.sqrt_one] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [ht_pos, ht_eq] with n htn heqn
  have htn_eq : t n = 2 * (Real.log (etaMax n ξ / η n) / ((n : ℝ) + 1)) := by dsimp [t]; ring
  have hq_pos : 0 < Real.log (etaMax n ξ / η n) / ((n : ℝ) + 1) := by linarith
  have hsq1 : Real.sqrt (1 - Real.exp (-t n)) =
      Real.sqrt (1 - (η n / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1))) := by rw [heqn]
  have hsq2 : Real.sqrt (t n) =
      Real.sqrt 2 * Real.sqrt (Real.log (etaMax n ξ / η n) / ((n : ℝ) + 1)) := by
    rw [← Real.sqrt_mul zero_le_two, ← htn_eq]
  dsimp only [Function.comp_def]
  rw [Real.sqrt_div (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))),
    hsq1, hsq2, deltaN_apply]
  field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', (Real.sqrt_pos.mpr hq_pos).ne']
  rw [Real.sq_sqrt zero_le_two]; ring

/-- Under Regime `(R-i)`, `δ_n / (2 √(ln(η_max / η) / n)) → 1`. -/
theorem tendsto_deltaN_div_sqrt_log_nat {ξ : ℝ} (hξ : 0 < ξ) {η : ℕ → ℝ}
    (hη : ∀ᶠ n in atTop, 0 < η n ∧ η n < etaMax n ξ)
    (hreg : Tendsto (fun n : ℕ ↦ (η n / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)))
      atTop (𝓝 1)) :
    Tendsto (fun n : ℕ ↦
      deltaN n ξ (η n) / (2 * Real.sqrt (Real.log (etaMax n ξ / η n) / (n : ℝ))))
      atTop (𝓝 1) := by
  have hrat : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.sqrt_one] using
      (Real.continuous_sqrt.tendsto 1).comp tendsto_nat_div_add_one
  have hmul := (tendsto_deltaN_div_sqrt_log hξ hη hreg).mul hrat
  rw [one_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [hη, eventually_ge_atTop 1] with n ⟨hn₀, hnm⟩ hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog_pos : 0 < Real.log (etaMax n ξ / η n) := Real.log_pos ((one_lt_div hn₀).mpr hnm)
  have heq : Real.sqrt (Real.log (etaMax n ξ / η n) / ((n : ℝ) + 1)) /
      Real.sqrt ((n : ℝ) / ((n : ℝ) + 1)) =
      Real.sqrt (Real.log (etaMax n ξ / η n) / (n : ℝ)) := by
    rw [← Real.sqrt_div (div_nonneg hlog_pos.le (by positivity))]
    congr 1; field_simp [hn_pos.ne']
  rw [← heq]
  field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < (n : ℝ) / ((n : ℝ) + 1))).ne',
    (Real.sqrt_pos.mpr (by positivity : 0 < Real.log (etaMax n ξ / η n) / ((n : ℝ) + 1))).ne']

private lemma tendsto_neg_lambert_div_rMax_regime1 {W : ℝ → ℝ} {ξ : ℝ} (hξ : 0 < ξ)
    {η : ℕ → ℝ} (hW : Tendsto (fun n : ℕ ↦ W (argW n ξ (η n))) atTop (𝓝 (-1))) :
    Tendsto (fun n : ℕ ↦
      (-ξ ^ 2 * (((n : ℝ) + 1) / 2) * W (argW n ξ (η n)) - 1) /
        (ξ ^ 2 * (((n : ℝ) + 1) / 2)))
      atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ ↦ 1 / (ξ ^ 2 * (((n : ℝ) + 1) / 2))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const
        zero_lt_two).const_mul_atTop (sq_pos_of_pos hξ))
  have hlim : Tendsto (fun n : ℕ ↦ -W (argW n ξ (η n)) - 1 / (ξ ^ 2 * (((n : ℝ) + 1) / 2)))
      atTop (𝓝 1) := by
    simpa using hW.neg.sub h0
  refine hlim.congr fun n ↦ ?_
  have hden : ξ ^ 2 * (((n : ℝ) + 1) / 2) ≠ 0 := by positivity
  field_simp [hden]

/-- Under Regime `(R-i)`, `r₁² / (ξ² (n + 1) / 2) → 1`. -/
theorem tendsto_rootR1Sq_div_rMax {ξ : ℝ} (hξ : 0 < ξ) {η : ℕ → ℝ}
    (hη : ∀ᶠ n in atTop, 0 < η n ∧ η n < etaMax n ξ)
    (hreg : Tendsto (fun n : ℕ ↦ (η n / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)))
      atTop (𝓝 1)) :
    Tendsto (fun n : ℕ ↦ rootR1Sq n ξ (η n) / (ξ ^ 2 * (((n : ℝ) + 1) / 2))) atTop (𝓝 1) := by
  have hc := (Real.continuousOn_lambertW (-Real.exp (-1)) self_mem_Ici).mono Ioi_subset_Ici_self
  have hW : Tendsto (fun n : ℕ ↦ Real.lambertW (argW n ξ (η n))) atTop (𝓝 (-1)) := by
    simpa only [Function.comp_def, Real.lambertW_neg_exp_neg_one] using
      hc.tendsto.comp (tendsto_argW_regime1 hξ hη hreg)
  simpa only [rootR1Sq_apply] using tendsto_neg_lambert_div_rMax_regime1 hξ hW

/-- Under Regime `(R-i)`, `r₂² / (ξ² (n + 1) / 2) → 1`. -/
theorem tendsto_rootR2Sq_div_rMax {ξ : ℝ} (hξ : 0 < ξ) {η : ℕ → ℝ}
    (hη : ∀ᶠ n in atTop, 0 < η n ∧ η n < etaMax n ξ)
    (hreg : Tendsto (fun n : ℕ ↦ (η n / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)))
      atTop (𝓝 1)) :
    Tendsto (fun n : ℕ ↦ rootR2Sq n ξ (η n) / (ξ ^ 2 * (((n : ℝ) + 1) / 2))) atTop (𝓝 1) := by
  have hIoo : Ioo (-Real.exp (-1)) 0 ∈ 𝓝[>] (-Real.exp (-1)) :=
    Ioo_mem_nhdsGT (neg_lt_zero.mpr (Real.exp_pos (-1)))
  have hc := (Real.continuousOn_lambertWNeg (-Real.exp (-1))
    ⟨le_rfl, neg_lt_zero.mpr (Real.exp_pos (-1))⟩).tendsto.mono_left
    (nhdsWithin_le_iff.mpr (Filter.mem_of_superset hIoo Ioo_subset_Ico_self))
  have hW : Tendsto (fun n : ℕ ↦ Real.lambertWNeg (argW n ξ (η n))) atTop (𝓝 (-1)) := by
    simpa only [Function.comp_def, Real.lambertWNeg_neg_exp_neg_one] using
      hc.comp (tendsto_argW_regime1 hξ hη hreg)
  simpa only [rootR2Sq_apply] using tendsto_neg_lambert_div_rMax_regime1 hξ hW

/-- Under Regime `(R-i)`, `(1 - 2(r₁² + 1)/(ξ²(n+1))) / δ_n → 1`. -/
theorem tendsto_one_sub_scaledRoot1_div_deltaN {ξ : ℝ} (hξ : 0 < ξ) {η : ℕ → ℝ}
    (hη : ∀ᶠ n in atTop, 0 < η n ∧ η n < etaMax n ξ)
    (hreg : Tendsto (fun n : ℕ ↦ (η n / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)))
      atTop (𝓝 1)) :
    Tendsto (fun n : ℕ ↦
      (1 - 2 * (rootR1Sq n ξ (η n) + 1) / (ξ ^ 2 * ((n : ℝ) + 1))) / deltaN n ξ (η n))
      atTop (𝓝 1) := by
  refine (tendsto_lambertW_add_one_div_sqrt.comp (tendsto_argW_regime1 hξ hη hreg)).congr' ?_
  filter_upwards [hη] with n ⟨hn₀, hnm⟩
  rw [Function.comp_apply, deltaN_eq_sqrt_argW n hξ hn₀ hnm.le, rootR1Sq_apply,
    scaledRoot_eq_neg_branch n hξ]
  ring_nf

/-- Under Regime `(R-i)`, `(2(r₂² + 1)/(ξ²(n+1)) - 1) / δ_n → 1`. -/
theorem tendsto_scaledRoot2_sub_one_div_deltaN {ξ : ℝ} (hξ : 0 < ξ) {η : ℕ → ℝ}
    (hη : ∀ᶠ n in atTop, 0 < η n ∧ η n < etaMax n ξ)
    (hreg : Tendsto (fun n : ℕ ↦ (η n / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)))
      atTop (𝓝 1)) :
    Tendsto (fun n : ℕ ↦
      (2 * (rootR2Sq n ξ (η n) + 1) / (ξ ^ 2 * ((n : ℝ) + 1)) - 1) / deltaN n ξ (η n))
      atTop (𝓝 1) := by
  refine (tendsto_neg_one_sub_lambertWNeg_div_sqrt.comp
    (tendsto_argW_regime1 hξ hη hreg)).congr' ?_
  filter_upwards [hη] with n ⟨hn₀, hnm⟩
  rw [Function.comp_apply, deltaN_eq_sqrt_argW n hξ hn₀ hnm.le, rootR2Sq_apply,
    scaledRoot_eq_neg_branch n hξ]
  ring_nf

/-- Under Regime `(R-i)`, `(r₂² - r₁²) / (ξ² (n + 1) δ_n) → 1`. -/
theorem tendsto_rootR2Sq_sub_rootR1Sq_div {ξ : ℝ} (hξ : 0 < ξ) {η : ℕ → ℝ}
    (hη : ∀ᶠ n in atTop, 0 < η n ∧ η n < etaMax n ξ)
    (hreg : Tendsto (fun n : ℕ ↦ (η n / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)))
      atTop (𝓝 1)) :
    Tendsto (fun n : ℕ ↦
      (rootR2Sq n ξ (η n) - rootR1Sq n ξ (η n)) / (ξ ^ 2 * ((n : ℝ) + 1) * deltaN n ξ (η n)))
      atTop (𝓝 1) := by
  have hsum := ((tendsto_one_sub_scaledRoot1_div_deltaN hξ hη hreg).add
    (tendsto_scaledRoot2_sub_one_div_deltaN hξ hη hreg)).div_const 2
  rw [show (1 + 1 : ℝ) / 2 = 1 by norm_num] at hsum
  exact hsum.congr fun n ↦ by field_simp [hξ.ne']; ring

/-! ### Regime `(R-ii)` -/

/-- For `κ ∈ (0, 1)`, `-κ e⁻¹ ∈ (-e⁻¹, 0)`. -/
theorem neg_mul_exp_neg_one_mem_Ioo {κ : ℝ} (hκ : κ ∈ Ioo 0 1) :
    -κ * Real.exp (-1) ∈ Ioo (-Real.exp (-1)) 0 := by
  have he : 0 < Real.exp (-1) := Real.exp_pos (-1)
  exact ⟨by nlinarith [hκ.2], by nlinarith [hκ.1]⟩

/-- Under Regime `(R-ii)`, `argW n ξ (η n) → -κ e⁻¹`. -/
theorem tendsto_argW_regime2 {ξ κ : ℝ} {η : ℕ → ℝ}
    (hreg : Tendsto (fun n : ℕ ↦ (η n / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)))
      atTop (𝓝 κ)) :
    Tendsto (fun n ↦ argW n ξ (η n)) atTop (𝓝 (-κ * Real.exp (-1))) := by
  have hlim := (tendsto_const_nhds (x := -Real.exp (-1))).mul hreg
  rw [show -Real.exp (-1) * κ = -κ * Real.exp (-1) by ring] at hlim
  exact hlim.congr fun n ↦ (argW_apply n ξ (η n)).symm

private lemma tendsto_neg_lambert_scaled_regime2 {W : ℝ → ℝ} {L ξ : ℝ} (hξ : 0 < ξ)
    {η : ℕ → ℝ} (hW : Tendsto (fun n : ℕ ↦ W (argW n ξ (η n))) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦
      2 * (-ξ ^ 2 * (((n : ℝ) + 1) / 2) * W (argW n ξ (η n)) - 1) / (ξ ^ 2 * ((n : ℝ) - 2)))
      atTop (𝓝 (-L)) := by
  have hrat : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) - 2)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ 3 / ((n : ℝ) - 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun n : ℕ ↦ 1 + 3 / ((n : ℝ) - 2)) atTop (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add h0
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
    field_simp [hn2]; ring
  have h0 : Tendsto (fun n : ℕ ↦ 2 / (ξ ^ 2 * ((n : ℝ) - 2))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
        (sq_pos_of_pos hξ))
  have hlim : Tendsto (fun n : ℕ ↦
      -(((n : ℝ) + 1) / ((n : ℝ) - 2)) * W (argW n ξ (η n)) - 2 / (ξ ^ 2 * ((n : ℝ) - 2)))
      atTop (𝓝 (-L)) := by
    simpa using (hrat.neg.mul hW).sub h0
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  field_simp [hξ.ne', show (n : ℝ) - 2 ≠ 0 by linarith]

/-- Under Regime `(R-ii)`, `2 r₁² / (ξ² (n - 2)) → -W₀(-κ e⁻¹) < 1`. -/
theorem tendsto_rootR1Sq_scaled_regime2 {ξ κ : ℝ} (hξ : 0 < ξ) (hκ : κ ∈ Ioo 0 1) {η : ℕ → ℝ}
    (hreg : Tendsto (fun n : ℕ ↦ (η n / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)))
      atTop (𝓝 κ)) :
    Tendsto (fun n : ℕ ↦ 2 * rootR1Sq n ξ (η n) / (ξ ^ 2 * ((n : ℝ) - 2)))
      atTop (𝓝 (-Real.lambertW (-κ * Real.exp (-1)))) := by
  have hmem := neg_mul_exp_neg_one_mem_Ioo hκ
  have hW := (Real.continuousAt_lambertW hmem.1).tendsto.comp (tendsto_argW_regime2 hreg)
  simpa only [rootR1Sq_apply] using tendsto_neg_lambert_scaled_regime2 hξ hW

/-- Under Regime `(R-ii)`, `2 r₂² / (ξ² (n - 2)) → -W₋₁(-κ e⁻¹) > 1`. -/
theorem tendsto_rootR2Sq_scaled_regime2 {ξ κ : ℝ} (hξ : 0 < ξ) (hκ : κ ∈ Ioo 0 1) {η : ℕ → ℝ}
    (hreg : Tendsto (fun n : ℕ ↦ (η n / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)))
      atTop (𝓝 κ)) :
    Tendsto (fun n : ℕ ↦ 2 * rootR2Sq n ξ (η n) / (ξ ^ 2 * ((n : ℝ) - 2)))
      atTop (𝓝 (-Real.lambertWNeg (-κ * Real.exp (-1)))) := by
  have hmem := neg_mul_exp_neg_one_mem_Ioo hκ
  have hW := (Real.continuousAt_lambertWNeg hmem.1 hmem.2).tendsto.comp
    (tendsto_argW_regime2 hreg)
  simpa only [rootR2Sq_apply] using tendsto_neg_lambert_scaled_regime2 hξ hW

/-- Strict bounds `0 < -W₀(-κ e⁻¹) < 1` for `κ ∈ (0, 1)`. -/
theorem neg_lambertW_mem_Ioo {κ : ℝ} (hκ : κ ∈ Ioo 0 1) :
    -Real.lambertW (-κ * Real.exp (-1)) ∈ Ioo 0 1 := by
  have hmem := neg_mul_exp_neg_one_mem_Ioo hκ
  have hlt1 : -1 < Real.lambertW (-κ * Real.exp (-1)) := Real.lambertW_neg_one_lt hmem.1
  have hneg : Real.lambertW (-κ * Real.exp (-1)) < 0 := by
    by_contra h; push Not at h
    exact absurd ((Real.lambertW_nonneg_iff hmem.1.le).mp h) (not_le_of_gt hmem.2)
  exact ⟨by linarith, by linarith⟩

/-- Strict lower bound `1 < -W₋₁(-κ e⁻¹)` for `κ ∈ (0, 1)`. -/
theorem one_lt_neg_lambertWNeg {κ : ℝ} (hκ : κ ∈ Ioo 0 1) :
    1 < -Real.lambertWNeg (-κ * Real.exp (-1)) := by
  have hmem := neg_mul_exp_neg_one_mem_Ioo hκ
  linarith [Real.lambertWNeg_lt_neg_one hmem.1 hmem.2]

/-! ### Regime `(R-iii)` -/

/-- Under Regime `(R-iii)`, `argW n ξ (η n) → 0⁻`. -/
theorem tendsto_argW_regime3 {ξ : ℝ} (hξ : 0 < ξ) {η : ℕ → ℝ}
    (hη : ∀ᶠ n in atTop, 0 < η n)
    (hreg : Tendsto (fun n : ℕ ↦ (η n / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ argW n ξ (η n)) atTop (𝓝[<] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨by simpa [argW_def] using (tendsto_const_nhds (x := -Real.exp (-1))).mul hreg, ?_⟩
  filter_upwards [hη] with n hn; exact argW_neg n hξ hn

/-- Under Regime `(R-iii)`, `(r₁² + 1) / ((ξ² e⁻¹ / 2) (n + 1) η^{2/(n+1)}) → 1`. -/
theorem tendsto_rootR1Sq_add_one_regime3 {ξ : ℝ} (hξ : 0 < ξ) {η : ℕ → ℝ}
    (hη : ∀ᶠ n in atTop, 0 < η n)
    (hreg : Tendsto (fun n : ℕ ↦ (η n / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)))
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      (rootR1Sq n ξ (η n) + 1) /
        (ξ ^ 2 * Real.exp (-1) / 2 * ((n : ℝ) + 1) * (η n) ^ ((2 : ℝ) / ((n : ℝ) + 1))))
      atTop (𝓝 1) := by
  have harg : Tendsto (fun n ↦ argW n ξ (η n)) atTop (𝓝[≠] 0) :=
    (tendsto_argW_regime3 hξ hη hreg).mono_right (nhdsWithin_mono 0 fun _ hx ↦ hx.ne)
  have hW := tendsto_lambertW_div_id_nhds_zero.comp harg
  have hdiv := hW.div (tendsto_etaMax_rpow hξ) one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hη] with n hn
  dsimp only [Pi.div_apply, Function.comp_def]
  have hm : 0 < etaMax n ξ := etaMax_pos n hξ
  rw [rootR1Sq_apply, argW_apply, Real.div_rpow hn.le hm.le]
  field_simp [hξ.ne', (Real.rpow_pos_of_pos hn _).ne', (Real.rpow_pos_of_pos hm _).ne',
    Real.exp_ne_zero _]
  ring

/-- Under Regime `(R-iii)`, `(r₁² + 1) / (n + 1) → 0`. -/
theorem tendsto_rootR1Sq_add_one_div_regime3 {ξ : ℝ} (hξ : 0 < ξ) {η : ℕ → ℝ}
    (hη : ∀ᶠ n in atTop, 0 < η n)
    (hreg : Tendsto (fun n : ℕ ↦ (η n / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)))
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (rootR1Sq n ξ (η n) + 1) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  have hrpow : Tendsto (fun n : ℕ ↦ (η n) ^ ((2 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 0) :=
    (tendsto_div_etaMax_rpow_iff hξ hη).mp hreg
  have hmul := (tendsto_rootR1Sq_add_one_regime3 hξ hη hreg).mul
    ((tendsto_const_nhds (x := ξ ^ 2 * Real.exp (-1) / 2)).mul hrpow)
  rw [mul_zero, mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [hη] with n hn
  field_simp [hξ.ne', (Real.rpow_pos_of_pos hn _).ne', Real.exp_ne_zero _]

/-- Under Regime `(R-iii)`, `r₂² / ((ξ² / 2) (n + 1) ln (η^{-2/(n+1)})) → 1`. -/
theorem tendsto_rootR2Sq_regime3 {ξ : ℝ} (hξ : 0 < ξ) {η : ℕ → ℝ}
    (hη : ∀ᶠ n in atTop, 0 < η n)
    (hreg : Tendsto (fun n : ℕ ↦ (η n / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)))
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      rootR2Sq n ξ (η n) /
        (ξ ^ 2 / 2 * ((n : ℝ) + 1) * Real.log ((η n) ^ (-(2 : ℝ) / ((n : ℝ) + 1)))))
      atTop (𝓝 1) := by
  have hrpow0 : Tendsto (fun n : ℕ ↦ (η n) ^ ((2 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 0) :=
    (tendsto_div_etaMax_rpow_iff hξ hη).mp hreg
  have hrpow_inv : Tendsto (fun n : ℕ ↦ (η n) ^ (-(2 : ℝ) / ((n : ℝ) + 1))) atTop atTop := by
    have h0 : Tendsto (fun n : ℕ ↦ ((η n) ^ ((2 : ℝ) / ((n : ℝ) + 1)))⁻¹) atTop atTop := by
      refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hrpow0, ?_⟩)
      filter_upwards [hη] with n hn; exact Real.rpow_pos_of_pos hn _
    refine h0.congr' ?_
    filter_upwards [hη] with n hn; rw [neg_div, Real.rpow_neg hn.le]
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log ((η n) ^ (-(2 : ℝ) / ((n : ℝ) + 1))))
      atTop atTop :=
    Real.tendsto_log_atTop.comp hrpow_inv
  have hW : Tendsto (fun n : ℕ ↦
      Real.lambertWNeg (argW n ξ (η n)) / Real.log (-argW n ξ (η n))) atTop (𝓝 1) :=
    tendsto_lambertWNeg_div_log_neg_nhdsLT_zero.comp (tendsto_argW_regime3 hξ hη hreg)
  have hlog_m : Tendsto (fun n : ℕ ↦ Real.log ((etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp (tendsto_etaMax_rpow hξ)
  have hlog_rat : Tendsto (fun n : ℕ ↦
      -Real.log (-argW n ξ (η n)) / Real.log ((η n) ^ (-(2 : ℝ) / ((n : ℝ) + 1))))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦
        1 + (1 + Real.log ((etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)))) /
          Real.log ((η n) ^ (-(2 : ℝ) / ((n : ℝ) + 1)))) atTop (𝓝 1) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (1 : ℝ)).add hlog_m).div_atTop hlog_top)
    refine h1.congr' ?_
    filter_upwards [hη, hlog_top.eventually_gt_atTop 0] with n hn hln
    have hm : 0 < etaMax n ξ := etaMax_pos n hξ
    have hp1 : 0 < (η n) ^ ((2 : ℝ) / ((n : ℝ) + 1)) := Real.rpow_pos_of_pos hn _
    have hp2 : 0 < (etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)) := Real.rpow_pos_of_pos hm _
    have hneg_arg : -argW n ξ (η n) =
        Real.exp (-1) * ((η n) ^ ((2 : ℝ) / ((n : ℝ) + 1)) /
          (etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1))) := by
      rw [argW_apply, Real.div_rpow hn.le hm.le]; ring
    have hlog_neg_arg : -Real.log (-argW n ξ (η n)) =
        1 + Real.log ((etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1))) +
          Real.log ((η n) ^ (-(2 : ℝ) / ((n : ℝ) + 1))) := by
      rw [hneg_arg, Real.log_mul (Real.exp_pos _).ne' (div_pos hp1 hp2).ne', Real.log_exp,
        Real.log_div hp1.ne' hp2.ne', neg_div, Real.rpow_neg hn.le, Real.log_inv]
      ring
    rw [hlog_neg_arg, add_div, add_div, div_self hln.ne']
    ring
  have hsub0 : Tendsto (fun n : ℕ ↦
      1 / (ξ ^ 2 / 2 * ((n : ℝ) + 1) * Real.log ((η n) ^ (-(2 : ℝ) / ((n : ℝ) + 1)))))
      atTop (𝓝 0) := by
    have ha : Tendsto (fun n : ℕ ↦ 1 / (ξ ^ 2 / 2 * ((n : ℝ) + 1))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
          (by positivity : 0 < ξ ^ 2 / 2))
    have hb : Tendsto (fun n : ℕ ↦
        1 / Real.log ((η n) ^ (-(2 : ℝ) / ((n : ℝ) + 1)))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog_top
    have hab : Tendsto (fun n : ℕ ↦
        (1 / (ξ ^ 2 / 2 * ((n : ℝ) + 1))) *
          (1 / Real.log ((η n) ^ (-(2 : ℝ) / ((n : ℝ) + 1))))) atTop (𝓝 0) := by
      simpa only [mul_zero] using ha.mul hb
    refine hab.congr fun n ↦ ?_
    rw [div_mul_div_comm, one_mul, mul_assoc]
  have hlim := (hW.mul hlog_rat).sub hsub0
  rw [one_mul, sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hη, hlog_top.eventually_gt_atTop 0,
    (tendsto_argW_regime3 hξ hη hreg).eventually
      (Ioo_mem_nhdsLT (neg_lt_zero.mpr (Real.exp_pos (-1))))] with n hn hln ha
  have harg_ne : -argW n ξ (η n) ≠ 1 := by
    have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith [ha.1]
  have hlog_ne : Real.log (-argW n ξ (η n)) ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (neg_pos.mpr ha.2) harg_ne
  rw [rootR2Sq_apply]
  field_simp [hξ.ne', hln.ne', hlog_ne]

end Papers.arxiv_2408_06269
