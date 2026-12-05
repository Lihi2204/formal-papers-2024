module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaume de Haro, Llibert Aresté Saló, Supriya
   Pan, "Gravitational reheating formulas and bounds in oscillating backgrounds",
   arXiv:2411.01671 (v1), https://arxiv.org/abs/2411.01671. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01671.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Qualitative Adiabatic Bounds and Stabilization e-Folds

Formalizes the conformal-time adiabatic ratio bounds, stabilization `e`-fold estimate, and
horizon/super-horizon initial adiabaticity bounds from Section IV of `arXiv:2411.01671v1`
("Gravitational reheating formulas and bounds in oscillating backgrounds" by J. de Haro,
L. Aresté Saló, and S. Pan), under standard Lean axioms.

## Main results

* `adiabaticRatio`, `hasDerivAt_modeFreq`, `adiabaticRatio_lt_div_mass`: exact conformal-time
  adiabatic ratio `ω'_k / ω_k^2 = mχ^2 a^3 H / ω_k^3` and the universal upper bound `< H / mχ`.
* `stabilization_efolds_eq`, `stabilization_efolds_gt_one_third`, `stabilization_scaleRatio_ge`:
  post-inflationary stabilization `e`-folds bound `N > (1 / 3) * log (10 ^ 7 * H_END / mχ)`.
* `adiabaticRatio_lt_of_ge_hubble_horizon`, `adiabaticRatio_lt_of_ge_end_horizon`,
  `adiabaticRatio_lt_half_of_efolds`: adiabaticity bounds at initial horizon scales and
  super-horizon scales `k = exp (-M) * a_END * H_END`.
-/

public section

namespace Papers.arxiv_2411_01671

/-! ### Adiabatic Ratio Identity and Universal Bound -/

/-- Dimensionless adiabatic parameter `ω'_k / ω_k ^ 2 = mχ ^ 2 * a * a' / ω_k ^ 3` for a
conformally coupled scalar mode of mass `mχ` and comoving wave number `k`, where `a'` denotes
the conformal-time derivative of the scale factor `a`. -/
@[expose] noncomputable def adiabaticRatio (k mχ : ℝ) (a a' : ℝ → ℝ) (η : ℝ) : ℝ :=
  mχ ^ 2 * a η * a' η / modeFreq k mχ a η ^ 3

/-- Function-level unfolding of `adiabaticRatio`. -/
lemma adiabaticRatio_def (k mχ : ℝ) (a a' : ℝ → ℝ) :
    adiabaticRatio k mχ a a' = fun η ↦ mχ ^ 2 * a η * a' η / modeFreq k mχ a η ^ 3 := rfl

/-- Pointwise evaluation of `adiabaticRatio`. -/
@[simp, grind =]
lemma adiabaticRatio_apply (k mχ : ℝ) (a a' : ℝ → ℝ) (η : ℝ) :
    adiabaticRatio k mχ a a' η = mχ ^ 2 * a η * a' η / modeFreq k mχ a η ^ 3 := rfl

/-- Time derivative of the conformally coupled mode frequency
`ω_k = √(k ^ 2 + mχ ^ 2 * a ^ 2)` given a derivative `a'` of `a` at `t`. -/
lemma hasDerivAt_modeFreq {k mχ : ℝ} {a : ℝ → ℝ} {t a' : ℝ}
    (ha : HasDerivAt a a' t) (hω : k ≠ 0 ∨ (mχ ≠ 0 ∧ a t ≠ 0)) :
    HasDerivAt (modeFreq k mχ a) (mχ ^ 2 * a t * a' / modeFreq k mχ a t) t := by
  have hω_pos : 0 < modeFreq k mχ a t := modeFreq_pos hω
  have hpos : 0 < k ^ 2 + mχ ^ 2 * a t ^ 2 := by
    rw [← modeFreq_sq]
    exact sq_pos_of_pos hω_pos
  have hsq : HasDerivAt (fun y ↦ k ^ 2 + mχ ^ 2 * a y ^ 2)
      (mχ ^ 2 * (2 * a t * a')) t := by
    have h1 := ((ha.pow 2).const_mul (mχ ^ 2)).const_add (k ^ 2)
    simpa [mul_assoc] using h1
  have hsqrt : HasDerivAt (modeFreq k mχ a)
      (mχ ^ 2 * (2 * a t * a') / (2 * modeFreq k mχ a t)) t := by
    have h := (hsq.sqrt hpos.ne').congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ (modeFreq_apply k mχ a y).symm)
    rwa [← modeFreq_apply k mχ a t] at h
  refine hsqrt.congr_deriv ?_
  have hω_ne : modeFreq k mχ a t ≠ 0 := hω_pos.ne'
  field_simp [hω_ne]

/-- Derivative identity `deriv (modeFreq k mχ a) t = mχ ^ 2 * a t * a' / modeFreq k mχ a t`. -/
lemma deriv_modeFreq_eq {k mχ : ℝ} {a : ℝ → ℝ} {t a' : ℝ}
    (ha : HasDerivAt a a' t) (hω : k ≠ 0 ∨ (mχ ≠ 0 ∧ a t ≠ 0)) :
    deriv (modeFreq k mχ a) t = mχ ^ 2 * a t * a' / modeFreq k mχ a t :=
  (hasDerivAt_modeFreq ha hω).deriv

/-- Exact adiabatic ratio identity `ω'_k / ω_k ^ 2 = adiabaticRatio k mχ a a' η` when `a'` is
the conformal-time derivative of `a`. -/
lemma deriv_modeFreq_div_sq {k mχ : ℝ} {a a' : ℝ → ℝ} {η : ℝ}
    (ha : HasDerivAt a (a' η) η) (hω : k ≠ 0 ∨ (mχ ≠ 0 ∧ a η ≠ 0)) :
    deriv (modeFreq k mχ a) η / modeFreq k mχ a η ^ 2 = adiabaticRatio k mχ a a' η := by
  rw [deriv_modeFreq_eq ha hω, adiabaticRatio_apply, div_div, ← pow_succ']

/-- Rewriting `adiabaticRatio` in terms of the Hubble rate `H` using `a' = a ^ 2 * H`. -/
lemma adiabaticRatio_eq_of_hubble {k mχ : ℝ} {a a' : ℝ → ℝ} {η H : ℝ}
    (ha' : a' η = a η ^ 2 * H) :
    adiabaticRatio k mχ a a' η = mχ ^ 2 * a η ^ 3 * H / modeFreq k mχ a η ^ 3 := by
  rw [adiabaticRatio_apply, ha']
  ring

/-- Combined conformal-time derivative form `ω'_k / ω_k ^ 2 = mχ ^ 2 * a ^ 3 * H / ω_k ^ 3`
when `a'` satisfies `a' η = a η ^ 2 * H`. -/
lemma deriv_modeFreq_div_sq_eq_hubble {k mχ : ℝ} {a : ℝ → ℝ} {η H : ℝ}
    (ha : HasDerivAt a (a η ^ 2 * H) η) (hω : k ≠ 0 ∨ (mχ ≠ 0 ∧ a η ≠ 0)) :
    deriv (modeFreq k mχ a) η / modeFreq k mχ a η ^ 2 =
      mχ ^ 2 * a η ^ 3 * H / modeFreq k mχ a η ^ 3 := by
  rw [deriv_modeFreq_eq ha hω, div_div, ← pow_succ']
  ring

/-- Universal strict upper bound `mχ ^ 2 * a ^ 3 * H / ω_k ^ 3 < H / mχ` for nonzero comoving
momentum `k ≠ 0` and positive `mχ, a, H`. -/
lemma adiabaticRatio_lt_div_mass {k mχ : ℝ} {a : ℝ → ℝ} {η H : ℝ}
    (hk : k ≠ 0) (hm : 0 < mχ) (ha : 0 < a η) (hH : 0 < H) :
    mχ ^ 2 * a η ^ 3 * H / modeFreq k mχ a η ^ 3 < H / mχ := by
  have hma_pos : 0 < mχ * a η := mul_pos hm ha
  have hω_pos : 0 < modeFreq k mχ a η := modeFreq_pos (Or.inl hk)
  have hlt_sq : (mχ * a η) ^ 2 < modeFreq k mχ a η ^ 2 := by
    rw [modeFreq_sq]
    have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
    nlinarith
  have hlt : mχ * a η < modeFreq k mχ a η := by
    nlinarith [sq_nonneg (mχ * a η), sq_nonneg (modeFreq k mχ a η)]
  have hpow : (mχ * a η) ^ 3 < modeFreq k mχ a η ^ 3 :=
    pow_lt_pow_left₀ hlt hma_pos.le (by norm_num)
  have hdiv : mχ ^ 3 * a η ^ 3 / modeFreq k mχ a η ^ 3 < 1 := by
    rw [div_lt_one (pow_pos hω_pos 3)]
    linarith [show (mχ * a η) ^ 3 = mχ ^ 3 * a η ^ 3 by ring]
  have hmul := mul_lt_mul_of_pos_right hdiv (div_pos hH hm)
  calc
    mχ ^ 2 * a η ^ 3 * H / modeFreq k mχ a η ^ 3
        = (mχ ^ 3 * a η ^ 3 / modeFreq k mχ a η ^ 3) * (H / mχ) := by
          field_simp [hm.ne']
    _ < 1 * (H / mχ) := hmul
    _ = H / mχ := one_mul _

/-- Universal non-strict upper bound `mχ ^ 2 * a ^ 3 * H / ω_k ^ 3 ≤ H / mχ` for `0 < mχ`,
`0 ≤ a η`, and `0 ≤ H`. -/
lemma adiabaticRatio_le_div_mass {k mχ : ℝ} {a : ℝ → ℝ} {η H : ℝ}
    (hm : 0 < mχ) (ha : 0 ≤ a η) (hH : 0 ≤ H) :
    mχ ^ 2 * a η ^ 3 * H / modeFreq k mχ a η ^ 3 ≤ H / mχ := by
  rcases eq_or_lt_of_le ha with ha0 | ha_pos
  · rw [← ha0]
    simp only [zero_pow (by norm_num : 3 ≠ 0), mul_zero, zero_mul, zero_div]
    exact div_nonneg hH hm.le
  · rcases eq_or_lt_of_le hH with hH0 | hH_pos
    · rw [← hH0]
      simp only [mul_zero, zero_div, le_refl]
    · by_cases hk : k = 0
      · have hω : modeFreq k mχ a η = mχ * a η := by
          rw [modeFreq_apply, hk, zero_pow (by norm_num), zero_add,
            show mχ ^ 2 * a η ^ 2 = (mχ * a η) ^ 2 by ring,
            Real.sqrt_sq (mul_nonneg hm.le ha)]
        rw [hω]
        have hcalc : mχ ^ 2 * a η ^ 3 * H / (mχ * a η) ^ 3 = H / mχ := by
          field_simp [hm.ne', ha_pos.ne']
        exact hcalc.le
      · exact (adiabaticRatio_lt_div_mass hk hm ha_pos hH_pos).le

/-- Hubble-ratio scaling identity `H / mχ = (H_END / mχ) * (a_END / a) ^ (3 * n / (n + 1))`
when `H = H_END * (a_END / a) ^ (3 * n / (n + 1))`. -/
lemma hubble_div_mass_eq_scaling {mχ H H_END a_END a_t n : ℝ}
    (hH : H = H_END * (a_END / a_t) ^ (3 * n / (n + 1))) :
    H / mχ = (H_END / mχ) * (a_END / a_t) ^ (3 * n / (n + 1)) := by
  rw [hH]
  ring

/-- Adiabaticity bound `< 10 ^ (-7)` from the conservative scaling condition
`(H_END / mχ) * (a_END / a η) ^ (3 * n / (n + 1)) ≤ 10 ^ (-7)`. -/
lemma adiabaticRatio_lt_of_hubble_scaling {k mχ : ℝ} {a : ℝ → ℝ} {η H H_END a_END n : ℝ}
    (hk : k ≠ 0) (hm : 0 < mχ) (ha : 0 < a η) (hH : 0 < H)
    (hH_scale : H = H_END * (a_END / a η) ^ (3 * n / (n + 1)))
    (hbound : (H_END / mχ) * (a_END / a η) ^ (3 * n / (n + 1)) ≤ (10 : ℝ) ^ (-7 : ℝ)) :
    mχ ^ 2 * a η ^ 3 * H / modeFreq k mχ a η ^ 3 < (10 : ℝ) ^ (-7 : ℝ) := by
  have h1 := adiabaticRatio_lt_div_mass hk hm ha hH
  rw [hubble_div_mass_eq_scaling hH_scale] at h1
  exact h1.trans_le hbound

/-! ### Stabilization e-Folds Bound -/

/-- Exact scale-factor ratio at stabilization from
`(H_END / mχ) * (a_END / a_st) ^ (3 * n / (n + 1)) = 10 ^ (-7)`. -/
lemma stabilization_scaleRatio_eq {n a_END a_st mχ H_END : ℝ}
    (hn : 0 < n) (haE : 0 < a_END) (has : 0 < a_st) (hm : 0 < mχ)
    (heq : (H_END / mχ) * (a_END / a_st) ^ (3 * n / (n + 1)) = (10 : ℝ) ^ (-7 : ℝ)) :
    a_st / a_END = (10 ^ 7 * H_END / mχ) ^ ((n + 1) / (3 * n)) := by
  have hratio_pos : 0 < a_st / a_END := div_pos has haE
  have hpow_eq : (a_st / a_END) ^ (3 * n / (n + 1)) = 10 ^ 7 * H_END / mχ := by
    have h1 : (a_END / a_st) ^ (3 * n / (n + 1)) = ((a_st / a_END) ^ (3 * n / (n + 1)))⁻¹ := by
      rw [← Real.inv_rpow hratio_pos.le, inv_div]
    rw [h1] at heq
    have hten : (10 : ℝ) ^ (-7 : ℝ) = ((10 : ℝ) ^ (7 : ℕ))⁻¹ := by
      rw [show (-7 : ℝ) = -((7 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
    rw [hten] at heq
    have hpow_pos : 0 < (a_st / a_END) ^ (3 * n / (n + 1)) := Real.rpow_pos_of_pos hratio_pos _
    field_simp [hm.ne', hpow_pos.ne'] at heq ⊢
    linarith
  calc
    a_st / a_END = ((a_st / a_END) ^ (3 * n / (n + 1))) ^ ((n + 1) / (3 * n)) := by
      rw [← Real.rpow_mul hratio_pos.le,
        show (3 * n / (n + 1)) * ((n + 1) / (3 * n)) = 1 by field_simp [hn.ne'],
        Real.rpow_one]
    _ = (10 ^ 7 * H_END / mχ) ^ ((n + 1) / (3 * n)) := by rw [hpow_eq]

/-- Cubed scale-factor ratio identity `(a_st / a_END) ^ 3 = (10 ^ 7 * H_END / mχ) ^ ((n + 1) / n)`
at stabilization. -/
lemma stabilization_scaleRatio_cube_eq {n a_END a_st mχ H_END : ℝ}
    (hn : 0 < n) (haE : 0 < a_END) (has : 0 < a_st) (hm : 0 < mχ) (hH : 0 < H_END)
    (heq : (H_END / mχ) * (a_END / a_st) ^ (3 * n / (n + 1)) = (10 : ℝ) ^ (-7 : ℝ)) :
    (a_st / a_END) ^ 3 = (10 ^ 7 * H_END / mχ) ^ ((n + 1) / n) := by
  have hbase_pos : 0 < 10 ^ 7 * H_END / mχ := by positivity
  rw [stabilization_scaleRatio_eq hn haE has hm heq, ← Real.rpow_natCast _ 3,
    ← Real.rpow_mul hbase_pos.le]
  congr 1
  push_cast
  field_simp [hn.ne']

/-- Lower bound `a_st ≥ (10 ^ 7 * H_END / mχ) ^ ((n + 1) / (3 * n)) * a_END` when the
adiabatic ratio at `a_st` satisfies the conservative `≤ 10 ^ (-7)` bound. -/
lemma stabilization_scaleRatio_ge {n a_END a_st mχ H_END : ℝ}
    (hn : 0 < n) (haE : 0 < a_END) (has : 0 < a_st) (hm : 0 < mχ) (hH : 0 < H_END)
    (hle : (H_END / mχ) * (a_END / a_st) ^ (3 * n / (n + 1)) ≤ (10 : ℝ) ^ (-7 : ℝ)) :
    (10 ^ 7 * H_END / mχ) ^ ((n + 1) / (3 * n)) * a_END ≤ a_st := by
  have hratio_pos : 0 < a_st / a_END := div_pos has haE
  have hpow_ge : 10 ^ 7 * H_END / mχ ≤ (a_st / a_END) ^ (3 * n / (n + 1)) := by
    have h1 : (a_END / a_st) ^ (3 * n / (n + 1)) = ((a_st / a_END) ^ (3 * n / (n + 1)))⁻¹ := by
      rw [← Real.inv_rpow hratio_pos.le, inv_div]
    rw [h1] at hle
    have hten : (10 : ℝ) ^ (-7 : ℝ) = ((10 : ℝ) ^ (7 : ℕ))⁻¹ := by
      rw [show (-7 : ℝ) = -((7 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
    rw [hten] at hle
    have hpow_pos : 0 < (a_st / a_END) ^ (3 * n / (n + 1)) := Real.rpow_pos_of_pos hratio_pos _
    have hmul := mul_le_mul_of_nonneg_left hle
      (by positivity : 0 ≤ (a_st / a_END) ^ (3 * n / (n + 1)) * 10 ^ 7)
    have hsimp1 :
        (a_st / a_END) ^ (3 * n / (n + 1)) * 10 ^ 7 *
          (H_END / mχ * ((a_st / a_END) ^ (3 * n / (n + 1)))⁻¹) =
        10 ^ 7 * H_END / mχ := by
      field_simp [hm.ne', hpow_pos.ne']
    have hsimp2 :
        (a_st / a_END) ^ (3 * n / (n + 1)) * 10 ^ 7 * ((10 : ℝ) ^ (7 : ℕ))⁻¹ =
        (a_st / a_END) ^ (3 * n / (n + 1)) := by
      field_simp
    linarith
  have hbase_pos : 0 < 10 ^ 7 * H_END / mχ := by positivity
  have hexp_pos : 0 < (n + 1) / (3 * n) := by positivity
  have hrpow := Real.rpow_le_rpow hbase_pos.le hpow_ge hexp_pos.le
  rw [← Real.rpow_mul hratio_pos.le,
    show (3 * n / (n + 1)) * ((n + 1) / (3 * n)) = 1 by field_simp [hn.ne'],
    Real.rpow_one] at hrpow
  exact (le_div_iff₀ haE).mp hrpow

/-- Exact number of stabilization `e`-folds
`N = log (a_st / a_END) = (n + 1) / (3 * n) * log (10 ^ 7 * H_END / mχ)`. -/
lemma stabilization_efolds_eq {n a_END a_st mχ H_END : ℝ}
    (hn : 0 < n) (haE : 0 < a_END) (has : 0 < a_st) (hm : 0 < mχ) (hH : 0 < H_END)
    (heq : (H_END / mχ) * (a_END / a_st) ^ (3 * n / (n + 1)) = (10 : ℝ) ^ (-7 : ℝ)) :
    Real.log (a_st / a_END) = (n + 1) / (3 * n) * Real.log (10 ^ 7 * H_END / mχ) := by
  have hbase_pos : 0 < 10 ^ 7 * H_END / mχ := by positivity
  rw [stabilization_scaleRatio_eq hn haE has hm heq, Real.log_rpow hbase_pos]

/-- Strict lower bound `log (a_st / a_END) > (1 / 3) * log (10 ^ 7 * H_END / mχ)` on the
number of stabilization `e`-folds when `mχ < 10 ^ 7 * H_END`. -/
lemma stabilization_efolds_gt_one_third {n a_END a_st mχ H_END : ℝ}
    (hn : 0 < n) (haE : 0 < a_END) (has : 0 < a_st) (hm : 0 < mχ) (hH : 0 < H_END)
    (hm_lt : mχ < 10 ^ 7 * H_END)
    (heq : (H_END / mχ) * (a_END / a_st) ^ (3 * n / (n + 1)) = (10 : ℝ) ^ (-7 : ℝ)) :
    (1 / 3 : ℝ) * Real.log (10 ^ 7 * H_END / mχ) < Real.log (a_st / a_END) := by
  rw [stabilization_efolds_eq hn haE has hm hH heq]
  have hlog_pos : 0 < Real.log (10 ^ 7 * H_END / mχ) :=
    Real.log_pos ((one_lt_div hm).mpr hm_lt)
  have hcoeff : (1 / 3 : ℝ) < (n + 1) / (3 * n) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  exact mul_lt_mul_of_pos_right hcoeff hlog_pos

/-- Inequality version of the stabilization `e`-folds bound from `≤ 10 ^ (-7)`. -/
lemma stabilization_efolds_gt_one_third_of_le {n a_END a_st mχ H_END : ℝ}
    (hn : 0 < n) (haE : 0 < a_END) (has : 0 < a_st) (hm : 0 < mχ) (hH : 0 < H_END)
    (hm_lt : mχ < 10 ^ 7 * H_END)
    (hle : (H_END / mχ) * (a_END / a_st) ^ (3 * n / (n + 1)) ≤ (10 : ℝ) ^ (-7 : ℝ)) :
    (1 / 3 : ℝ) * Real.log (10 ^ 7 * H_END / mχ) < Real.log (a_st / a_END) := by
  have hge := stabilization_scaleRatio_ge hn haE has hm hH hle
  have hbase_pos : 0 < 10 ^ 7 * H_END / mχ := by positivity
  have hratio_ge : (10 ^ 7 * H_END / mχ) ^ ((n + 1) / (3 * n)) ≤ a_st / a_END :=
    (le_div_iff₀ haE).mpr hge
  have hlog_le :
      (n + 1) / (3 * n) * Real.log (10 ^ 7 * H_END / mχ) ≤ Real.log (a_st / a_END) := by
    rw [← Real.log_rpow hbase_pos]
    exact Real.log_le_log (Real.rpow_pos_of_pos hbase_pos _) hratio_ge
  have hlog_pos : 0 < Real.log (10 ^ 7 * H_END / mχ) :=
    Real.log_pos ((one_lt_div hm).mpr hm_lt)
  have hcoeff : (1 / 3 : ℝ) < (n + 1) / (3 * n) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  exact (mul_lt_mul_of_pos_right hcoeff hlog_pos).trans_le hlog_le

/-- Benchmark `e`-folds estimate: for `n = 3` and `mχ = 10 ^ (-2) * H_END`, stabilization
exceeds `9` `e`-folds (`9 < 4 * log 10`). -/
lemma stabilization_efolds_n3_gt_nine {a_END a_st mχ H_END : ℝ}
    (haE : 0 < a_END) (has : 0 < a_st) (hm : 0 < mχ) (hH : 0 < H_END)
    (hm_eq : mχ = (10 : ℝ) ^ (-2 : ℝ) * H_END)
    (heq : (H_END / mχ) * (a_END / a_st) ^ (3 * (3 : ℝ) / (3 + 1)) = (10 : ℝ) ^ (-7 : ℝ)) :
    (9 : ℝ) < Real.log (a_st / a_END) := by
  rw [stabilization_efolds_eq (by norm_num) haE has hm hH heq, hm_eq]
  have harg : (10 : ℝ) ^ 7 * H_END / ((10 : ℝ) ^ (-2 : ℝ) * H_END) = (10 : ℝ) ^ (9 : ℕ) := by
    have hten : (10 : ℝ) ^ (-2 : ℝ) = ((10 : ℝ) ^ (2 : ℕ))⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
    rw [hten]
    field_simp [hH.ne']
  rw [harg, Real.log_pow]
  have hsimp : (3 + 1 : ℝ) / (3 * 3) * (↑(9 : ℕ) * Real.log 10) = 4 * Real.log 10 := by
    norm_num
    ring
  rw [hsimp, show (9 : ℝ) = 4 * (9 / 4 : ℝ) by norm_num]
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  rw [← Real.exp_lt_exp]
  have hexp_lt : Real.exp (9 / 4 : ℝ) < 10 := by
    have h1 : Real.exp 1 < 2.7183 := by
      have h := Real.exp_one_lt_d9
      linarith
    have h9 : Real.exp (9 / 4 : ℝ) ^ 4 = Real.exp 9 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have h9' : Real.exp 9 = Real.exp 1 ^ 9 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hpow : Real.exp 1 ^ 9 < (2.7183 : ℝ) ^ 9 := by gcongr
    have hnum : (2.7183 : ℝ) ^ 9 < (10 : ℝ) ^ 4 := by norm_num
    have hfour : Real.exp (9 / 4 : ℝ) ^ 4 < (10 : ℝ) ^ 4 := by
      linarith
    exact lt_of_pow_lt_pow_left₀ 4 (by positivity) hfour
  rwa [Real.exp_log (by norm_num)]

/-! ### Horizon-Crossing and Super-Horizon Adiabatic Bounds -/

/-- Horizon-crossing adiabatic bound for modes `k ≥ a_i * H_i`:
`mχ ^ 2 * a_i ^ 3 * H_i / ω_{k,i} ^ 3 < (mχ / H_i) ^ 2 * (a_i * H_i / k) ^ 3`. -/
lemma adiabaticRatio_lt_of_ge_hubble_horizon {k mχ : ℝ} {a : ℝ → ℝ} {t_i H_i : ℝ}
    (hm : 0 < mχ) (ha : 0 < a t_i) (hH : 0 < H_i) (hk : a t_i * H_i ≤ k) :
    mχ ^ 2 * a t_i ^ 3 * H_i / modeFreq k mχ a t_i ^ 3 <
      (mχ / H_i) ^ 2 * (a t_i * H_i / k) ^ 3 := by
  have hk_pos : 0 < k := (mul_pos ha hH).trans_le hk
  have hω_pos : 0 < modeFreq k mχ a t_i := modeFreq_pos (Or.inl hk_pos.ne')
  have hlt_sq : k ^ 2 < modeFreq k mχ a t_i ^ 2 := by
    rw [modeFreq_sq]
    have hma : 0 < mχ ^ 2 * a t_i ^ 2 := mul_pos (sq_pos_of_pos hm) (sq_pos_of_pos ha)
    linarith
  have hlt : k < modeFreq k mχ a t_i := by
    nlinarith [sq_nonneg k, sq_nonneg (modeFreq k mχ a t_i)]
  have hpow : k ^ 3 < modeFreq k mχ a t_i ^ 3 :=
    pow_lt_pow_left₀ hlt hk_pos.le (by norm_num)
  have hnum : 0 < mχ ^ 2 * a t_i ^ 3 * H_i := by positivity
  have hdiv : mχ ^ 2 * a t_i ^ 3 * H_i / modeFreq k mχ a t_i ^ 3 <
      mχ ^ 2 * a t_i ^ 3 * H_i / k ^ 3 :=
    div_lt_div_of_pos_left hnum (pow_pos hk_pos 3) hpow
  have hid : mχ ^ 2 * a t_i ^ 3 * H_i / k ^ 3 = (mχ / H_i) ^ 2 * (a t_i * H_i / k) ^ 3 := by
    field_simp [hH.ne', hk_pos.ne']
  rwa [hid] at hdiv

/-- For `k ≥ a_i * H_i`, `(mχ / H_i) ^ 2 * (a_i * H_i / k) ^ 3 ≤ (mχ / H_i) ^ 2`, and the
adiabatic ratio is strictly less than `(mχ / H_i) ^ 2`. -/
lemma adiabaticRatio_lt_sq_mass_div_hubble {k mχ : ℝ} {a : ℝ → ℝ} {t_i H_i : ℝ}
    (hm : 0 < mχ) (ha : 0 < a t_i) (hH : 0 < H_i) (hk : a t_i * H_i ≤ k) :
    mχ ^ 2 * a t_i ^ 3 * H_i / modeFreq k mχ a t_i ^ 3 < (mχ / H_i) ^ 2 := by
  have hk_pos : 0 < k := (mul_pos ha hH).trans_le hk
  have hfrac : a t_i * H_i / k ≤ 1 := (div_le_one hk_pos).mpr hk
  have hpow : (a t_i * H_i / k) ^ 3 ≤ 1 :=
    pow_le_one₀ (div_nonneg (mul_pos ha hH).le hk_pos.le) hfrac
  have hmul : (mχ / H_i) ^ 2 * (a t_i * H_i / k) ^ 3 ≤ (mχ / H_i) ^ 2 := by
    calc
      (mχ / H_i) ^ 2 * (a t_i * H_i / k) ^ 3 ≤ (mχ / H_i) ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
      _ = (mχ / H_i) ^ 2 := mul_one _
  exact (adiabaticRatio_lt_of_ge_hubble_horizon hm ha hH hk).trans_le hmul

/-- When `mχ ≤ H_i` and `k ≥ a_i * H_i`, the initial adiabatic ratio satisfies `< 1`. -/
lemma adiabaticRatio_lt_one_of_ge_hubble_horizon {k mχ : ℝ} {a : ℝ → ℝ} {t_i H_i : ℝ}
    (hm : 0 < mχ) (ha : 0 < a t_i) (hH : 0 < H_i) (hk : a t_i * H_i ≤ k)
    (hm_le : mχ ≤ H_i) :
    mχ ^ 2 * a t_i ^ 3 * H_i / modeFreq k mχ a t_i ^ 3 < 1 := by
  have hsq : (mχ / H_i) ^ 2 ≤ 1 :=
    pow_le_one₀ (div_nonneg hm.le hH.le) ((div_le_one hH).mpr hm_le)
  exact (adiabaticRatio_lt_sq_mass_div_hubble hm ha hH hk).trans_le hsq

/-- Adiabatic bound for modes `k ≥ a_END * H_END` evaluated at initial time `t_i`:
`mχ ^ 2 * a_i ^ 3 * H_i / ω_{k,i} ^ 3 < mχ ^ 2 * H_i / H_END ^ 3 * (a_i / a_END) ^ 3`. -/
lemma adiabaticRatio_lt_of_ge_end_horizon {k mχ : ℝ} {a : ℝ → ℝ}
    {t_i H_i a_END H_END : ℝ}
    (hm : 0 < mχ) (ha : 0 < a t_i) (hH : 0 < H_i) (haE : 0 < a_END) (hHE : 0 < H_END)
    (hk : a_END * H_END ≤ k) :
    mχ ^ 2 * a t_i ^ 3 * H_i / modeFreq k mχ a t_i ^ 3 <
      mχ ^ 2 * H_i / H_END ^ 3 * (a t_i / a_END) ^ 3 := by
  have hEH_pos : 0 < a_END * H_END := mul_pos haE hHE
  have hk_pos : 0 < k := hEH_pos.trans_le hk
  have hlt_sq : (a_END * H_END) ^ 2 < modeFreq k mχ a t_i ^ 2 := by
    rw [modeFreq_sq]
    have h1 : (a_END * H_END) ^ 2 ≤ k ^ 2 := sq_le_sq' (by linarith) hk
    have h2 : 0 < mχ ^ 2 * a t_i ^ 2 := mul_pos (sq_pos_of_pos hm) (sq_pos_of_pos ha)
    linarith
  have hlt : a_END * H_END < modeFreq k mχ a t_i := by
    nlinarith [sq_nonneg (a_END * H_END), sq_nonneg (modeFreq k mχ a t_i),
      modeFreq_nonneg k mχ a t_i]
  have hpow : (a_END * H_END) ^ 3 < modeFreq k mχ a t_i ^ 3 :=
    pow_lt_pow_left₀ hlt hEH_pos.le (by norm_num)
  have hnum : 0 < mχ ^ 2 * a t_i ^ 3 * H_i := by positivity
  have hdiv : mχ ^ 2 * a t_i ^ 3 * H_i / modeFreq k mχ a t_i ^ 3 <
      mχ ^ 2 * a t_i ^ 3 * H_i / (a_END * H_END) ^ 3 :=
    div_lt_div_of_pos_left hnum (pow_pos hEH_pos 3) hpow
  have hid : mχ ^ 2 * a t_i ^ 3 * H_i / (a_END * H_END) ^ 3 =
      mχ ^ 2 * H_i / H_END ^ 3 * (a t_i / a_END) ^ 3 := by
    field_simp [haE.ne', hHE.ne']
  rwa [hid] at hdiv

/-- At the end of inflation (`a t_i = a_END`, `H_i = H_END`), modes `k ≥ a_END * H_END` satisfy
`mχ ^ 2 * a_END ^ 3 * H_END / ω_{k,END} ^ 3 < (mχ / H_END) ^ 2`. -/
lemma adiabaticRatio_end_lt_of_ge_end_horizon {k mχ : ℝ} {a : ℝ → ℝ}
    {t_END H_END : ℝ}
    (hm : 0 < mχ) (haE : 0 < a t_END) (hHE : 0 < H_END) (hk : a t_END * H_END ≤ k) :
    mχ ^ 2 * a t_END ^ 3 * H_END / modeFreq k mχ a t_END ^ 3 < (mχ / H_END) ^ 2 := by
  have h := adiabaticRatio_lt_of_ge_end_horizon hm haE hHE haE hHE hk
  have hid : mχ ^ 2 * H_END / H_END ^ 3 * (a t_END / a t_END) ^ 3 = (mχ / H_END) ^ 2 := by
    field_simp [haE.ne', hHE.ne']
  rwa [hid] at h

/-- Adiabatic bound for super-horizon modes parameterized as
`k = Real.exp (-M) * a_END * H_END`:
`mχ ^ 2 * a_i ^ 3 * H_i / ω_{k,i} ^ 3 < mχ ^ 2 * H_i / H_END ^ 3 * (Real.exp M * a_i / a_END) ^ 3`.
-/
lemma adiabaticRatio_lt_of_sub_horizon_exp {k mχ M : ℝ} {a : ℝ → ℝ}
    {t_i H_i a_END H_END : ℝ}
    (hm : 0 < mχ) (ha : 0 < a t_i) (hH : 0 < H_i) (haE : 0 < a_END) (hHE : 0 < H_END)
    (hk : k = Real.exp (-M) * a_END * H_END) :
    mχ ^ 2 * a t_i ^ 3 * H_i / modeFreq k mχ a t_i ^ 3 <
      mχ ^ 2 * H_i / H_END ^ 3 * (Real.exp M * a t_i / a_END) ^ 3 := by
  have hk_pos : 0 < k := by rw [hk]; positivity
  have hlt_sq : k ^ 2 < modeFreq k mχ a t_i ^ 2 := by
    rw [modeFreq_sq]
    have hma : 0 < mχ ^ 2 * a t_i ^ 2 := mul_pos (sq_pos_of_pos hm) (sq_pos_of_pos ha)
    linarith
  have hlt : k < modeFreq k mχ a t_i := by
    nlinarith [sq_nonneg k, sq_nonneg (modeFreq k mχ a t_i), modeFreq_nonneg k mχ a t_i]
  have hpow : k ^ 3 < modeFreq k mχ a t_i ^ 3 :=
    pow_lt_pow_left₀ hlt hk_pos.le (by norm_num)
  have hnum : 0 < mχ ^ 2 * a t_i ^ 3 * H_i := by positivity
  have hdiv : mχ ^ 2 * a t_i ^ 3 * H_i / modeFreq k mχ a t_i ^ 3 <
      mχ ^ 2 * a t_i ^ 3 * H_i / k ^ 3 :=
    div_lt_div_of_pos_left hnum (pow_pos hk_pos 3) hpow
  have hid : mχ ^ 2 * a t_i ^ 3 * H_i / k ^ 3 =
      mχ ^ 2 * H_i / H_END ^ 3 * (Real.exp M * a t_i / a_END) ^ 3 := by
    rw [hk, Real.exp_neg]
    field_simp [haE.ne', hHE.ne', (Real.exp_pos M).ne']
  rwa [hid] at hdiv

/-- Numerical inequality `10 * Real.exp (-3) < 1 / 2`. -/
lemma ten_mul_exp_neg_three_lt_half : (10 : ℝ) * Real.exp (-3) < (1 / 2 : ℝ) := by
  rw [Real.exp_neg]
  have hexp : (20 : ℝ) < Real.exp 3 := by
    have h1 : (2.718 : ℝ) < Real.exp 1 := by
      have h := Real.exp_one_gt_d9
      linarith
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hpow : (2.718 : ℝ) ^ 3 < Real.exp 1 ^ 3 := by gcongr
    have hnum : (20 : ℝ) < (2.718 : ℝ) ^ 3 := by norm_num
    linarith
  have hexp_pos : 0 < Real.exp 3 := Real.exp_pos 3
  rw [mul_inv_lt_iff₀ hexp_pos]
  linarith

/-- Taking initial conditions `(M + 1)` `e`-folds before the end of inflation
(`a_i / a_END = exp (-(M + 1))`) with `H_i = 10 * H_END` gives
`mχ ^ 2 * a_i ^ 3 * H_i / ω_{k,i} ^ 3 < 10 * exp (-3) * (mχ / H_END) ^ 2`
and `< (1 / 2) * (mχ / H_END) ^ 2`. -/
lemma adiabaticRatio_lt_half_of_efolds {k mχ M : ℝ} {a : ℝ → ℝ}
    {t_i H_i a_END H_END : ℝ}
    (hm : 0 < mχ) (ha : 0 < a t_i) (hH : 0 < H_i) (haE : 0 < a_END) (hHE : 0 < H_END)
    (hk : k = Real.exp (-M) * a_END * H_END)
    (ha_ratio : a t_i / a_END = Real.exp (-(M + 1))) (hHi : H_i = 10 * H_END) :
    mχ ^ 2 * a t_i ^ 3 * H_i / modeFreq k mχ a t_i ^ 3 <
        10 * Real.exp (-3) * (mχ / H_END) ^ 2 ∧
      10 * Real.exp (-3) * (mχ / H_END) ^ 2 < (1 / 2 : ℝ) * (mχ / H_END) ^ 2 := by
  have h1 := adiabaticRatio_lt_of_sub_horizon_exp hm ha hH haE hHE hk
  have hstep : Real.exp M * a t_i / a_END = Real.exp (-1) := by
    rw [mul_div_assoc, ha_ratio, ← Real.exp_add]
    ring_nf
  have hpow3 : Real.exp (-1 : ℝ) ^ 3 = Real.exp (-3) := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hsimp : mχ ^ 2 * H_i / H_END ^ 3 * (Real.exp M * a t_i / a_END) ^ 3 =
      10 * Real.exp (-3) * (mχ / H_END) ^ 2 := by
    rw [hstep, hpow3, hHi]
    field_simp [hHE.ne']
  rw [hsimp] at h1
  refine ⟨h1, ?_⟩
  exact mul_lt_mul_of_pos_right ten_mul_exp_neg_three_lt_half (sq_pos_of_pos (div_pos hm hHE))


end Papers.arxiv_2411_01671
