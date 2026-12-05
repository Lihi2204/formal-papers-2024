module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Bakhtawar, C. Carminati, S. Marmi,
   "Global and local minima of $\alpha$-Brjuno functions", arXiv:2401.17679 (v2),
   https://arxiv.org/abs/2401.17679, DOI: https://doi.org/10.1007/s00605-025-02074-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17679.CaseAlphaOne
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Scaling Properties and Cusp Minimum at $g$ for $B_1$

Formalizes Subsection 4.1 (`Proof of Theorem \ref{AIM}`, Section 4 `\label{Ca1}`) of
Bakhtawar–Carminati–Marmi (`arXiv:2401.17679v2`), proving:
1. **Scaling orbit and Lemma 4.2**: `phiStep`, `phiOrbit`, `phiOrbit_eq_fib`,
   `scalingSigma`, `toReal_brjuno_one_ge_lower_on_half`, `phiStepMinExcess`,
   `brjuno_phiOrbit_odd_ge`.
2. **Lemmas 4.3–4.4 and Theorem 1.4**:
   `brjuno_sub_goldenInv_ge_of_gt`, `brjuno_sub_goldenInv_ge_of_mem_Ioo_half_goldenInv`,
   and the Hölder-$1/2$ cusp lower bound `brjunoFun_one_cusp_min_goldenInv`.

## Source correspondence

In `BCM.tex` (`arXiv:2401.17679v2`, Sections 1.1 and 4.1):
- Theorem 1.4 (`\label{AIM}`, `BCM.tex:282-287`): `brjunoFun_one_cusp_min_goldenInv`.
- Lemma 4.2 (`\label{L1}`, `BCM.tex:788-860`): `phiStep`, `phiOrbit`, `phiOrbit_eq_fib`,
  `scalingSigma`, `brjuno_phiOrbit_odd_ge`.
- Lemma 4.3 (`\label{L2}`, `BCM.tex:869-901`): `brjuno_sub_goldenInv_ge_of_gt`.
- Lemma 4.4 (`BCM.tex:904-934`): `brjuno_sub_goldenInv_ge_of_mem_Ioo_half_goldenInv`.

## Formalization notes

Minor typos in the informal proof display of Lemma 4.2 (`BCM.tex:839, 849`: numerator $F_{2n+1}$
for $F_{2n}$ in $\lambda_n$, and `=` for `\ge` in $\mathcal{E}_{2n+1}$) do not affect the stated
result; see `Papers/arxiv_2401_17679/README.md`.
-/

public section

open Filter Finset Function MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2401_17679

/-! ### Elementary Numerical and Calculus Helpers -/

section NumericalHelpers

/-- Decimal enclosure for $\sqrt{5}$. -/
theorem sqrt_five_bounds : (2.2360679 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 2.2360680 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

/-- Decimal enclosure for $g = (\sqrt{5} - 1)/2$. -/
theorem goldenInv_bounds : (0.61803395 : ℝ) < goldenInv ∧ goldenInv < 0.61803400 := by
  rw [goldenInv_def]; constructor <;> linarith [sqrt_five_bounds.1, sqrt_five_bounds.2]

private lemma goldenVal_bounds : (1.61803395 : ℝ) < goldenVal ∧ goldenVal < 1.61803400 := by
  rw [goldenVal_def]; constructor <;> linarith [sqrt_five_bounds.1, sqrt_five_bounds.2]

private lemma goldenInv_pow_mul_goldenVal_pow (m : ℕ) : goldenInv ^ m * goldenVal ^ m = 1 := by
  rw [← mul_pow, goldenInv_mul_goldenVal, one_pow]

/-- First-order tangent/secant bounds for $\log x$ around a reference point $s > 0$. -/
theorem log_div_bounds {x s : ℝ} (hx : 0 < x) (hs : 0 < s) :
    Real.log s + (1 - s / x) ≤ Real.log x ∧ Real.log x ≤ Real.log s + (x / s - 1) := by
  have hdiv : Real.log x = Real.log s + Real.log (x / s) := by
    rw [← Real.log_mul hs.ne' (div_pos hx hs).ne', mul_div_cancel₀ _ hs.ne']
  have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hx hs); rw [inv_div] at h1
  exact ⟨by linarith, by linarith [Real.log_le_sub_one_of_pos (div_pos hx hs)]⟩

private lemma log_goldenVal_bounds :
    (0.481210 : ℝ) < Real.log goldenVal ∧ Real.log goldenVal < 0.481214 := by
  have hsq := goldenVal_sq
  have h3 : goldenVal ^ 3 = 2 * goldenVal + 1 := by linear_combination (goldenVal + 1) * hsq
  have hG6 : goldenVal ^ 6 = 8 * goldenVal + 5 := by
    rw [show goldenVal ^ 6 = (goldenVal ^ 3) ^ 2 by ring, h3]; linear_combination 4 * hsq
  have hG6_lo : (17.9442716 : ℝ) < goldenVal ^ 6 := by rw [hG6]; linarith [goldenVal_bounds.1]
  have hG6_hi : goldenVal ^ 6 < (17.944272 : ℝ) := by rw [hG6]; linarith [goldenVal_bounds.2]
  obtain ⟨hlo, hhi⟩ := log_div_bounds (pow_pos goldenVal_pos 6) (by norm_num : (0 : ℝ) < 18)
  have hlp : Real.log (goldenVal ^ 6) = 6 * Real.log goldenVal := by rw [Real.log_pow]; norm_num
  have hl18 : Real.log (18 : ℝ) = Real.log 2 + 2 * Real.log 3 := by
    rw [show (18 : ℝ) = 2 * 3 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]; norm_num
  have h18_lo : (1 - 18 / (17.9442716 : ℝ)) ≤ 1 - 18 / goldenVal ^ 6 := by gcongr
  have h18_hi : goldenVal ^ 6 / 18 - 1 ≤ (17.944272 : ℝ) / 18 - 1 := by gcongr
  rw [hlp, hl18] at hlo hhi
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9,
    Real.log_three_gt_d9, Real.log_three_lt_d9]

/-- Real value of $B_1(g) = -\log g / (1 - g)$. -/
theorem brjuno_goldenInv_toReal_eq :
    (brjunoFun 1 goldenInv).toReal = -Real.log goldenInv / (1 - goldenInv) := by
  rw [brjunoFun_one_goldenInv, ENNReal.toReal_ofReal (div_nonneg
    (neg_nonneg.mpr (Real.log_nonpos goldenInv_pos.le goldenInv_lt_one.le))
    (sub_nonneg.mpr goldenInv_lt_one.le))]

/-- Numerical enclosure for $B_1(g)$. -/
theorem brjuno_goldenInv_toReal_bounds :
    (1.25982 : ℝ) < (brjunoFun 1 goldenInv).toReal ∧
      (brjunoFun 1 goldenInv).toReal < 1.25984 := by
  have hg_inv : goldenInv = goldenVal⁻¹ := by rw [goldenVal_eq_inv_goldenInv, inv_inv]
  have hC_eq : (brjunoFun 1 goldenInv).toReal = Real.log goldenVal / goldenInv ^ 2 := by
    rw [brjuno_goldenInv_toReal_eq, hg_inv, Real.log_inv, neg_neg, ← hg_inv, one_sub_goldenInv]
  have hg2_lo : (0.61803395 : ℝ) ^ 2 < goldenInv ^ 2 := by nlinarith [goldenInv_bounds.1]
  have hg2_hi : goldenInv ^ 2 < (0.61803400 : ℝ) ^ 2 := by
    nlinarith [goldenInv_bounds.2, goldenInv_pos]
  have hg2_pos : 0 < goldenInv ^ 2 := sq_pos_of_pos goldenInv_pos
  rw [hC_eq]; exact ⟨(lt_div_iff₀ hg2_pos).mpr (by nlinarith [log_goldenVal_bounds.1]),
    (div_lt_iff₀ hg2_pos).mpr (by nlinarith [log_goldenVal_bounds.2])⟩

/-- Real value of $B_1(g^2) = -3 \log g$. -/
theorem brjuno_goldenInv_sq_toReal_eq :
    (brjunoFun 1 (goldenInv ^ 2)).toReal = -3 * Real.log goldenInv := by
  rw [brjunoFun_one_goldenInv_sq, ENNReal.toReal_ofReal]
  linarith [Real.log_neg goldenInv_pos goldenInv_lt_one]

/-- Numerical enclosure for $B_1(g^2)$. -/
theorem brjuno_goldenInv_sq_toReal_bounds :
    (1.44363 : ℝ) < (brjunoFun 1 (goldenInv ^ 2)).toReal ∧
      (brjunoFun 1 (goldenInv ^ 2)).toReal < 1.443642 := by
  have hg_inv : goldenInv = goldenVal⁻¹ := by rw [goldenVal_eq_inv_goldenInv, inv_inv]
  rw [brjuno_goldenInv_sq_toReal_eq, show -3 * Real.log goldenInv = 3 * Real.log goldenVal by
    rw [hg_inv, Real.log_inv]; ring]
  constructor <;> linarith [log_goldenVal_bounds.1, log_goldenVal_bounds.2]

private lemma log_25_64_eq : Real.log (25 / 64 : ℝ) = 2 * Real.log 5 - 6 * Real.log 2 := by
  rw [show (25 / 64 : ℝ) = 5 ^ 2 / 2 ^ 6 by norm_num, Real.log_div (by norm_num) (by norm_num),
    Real.log_pow, Real.log_pow]; norm_num

private lemma log_seven_div_eighteen_bounds :
    (-0.94448 : ℝ) < Real.log (7 / 18) ∧ Real.log (7 / 18) < -0.94444 := by
  obtain ⟨hlo, hhi⟩ :=
    log_div_bounds (by norm_num : (0 : ℝ) < 7 / 18) (by norm_num : (0 : ℝ) < 25 / 64)
  rw [log_25_64_eq] at hlo hhi; norm_num at hlo hhi
  constructor <;> linarith [Real.log_five_gt_d9, Real.log_five_lt_d9,
    Real.log_two_gt_d9, Real.log_two_lt_d9]

private lemma log_seven_div_thirtytwo_bounds :
    (-1.51985 : ℝ) < Real.log (7 / 32) ∧ Real.log (7 / 32) < -1.51980 := by
  have hm : Real.log (7 / 32 : ℝ) = 2 * Real.log 3 - 4 * Real.log 2 + Real.log (7 / 18) := by
    rw [show (7 / 32 : ℝ) = (3 ^ 2 / 2 ^ 4) * (7 / 18) by norm_num, Real.log_mul (by norm_num)
      (by norm_num), Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    norm_num
  rw [hm]; constructor <;> linarith [log_seven_div_eighteen_bounds.1,
    log_seven_div_eighteen_bounds.2, Real.log_three_gt_d9, Real.log_three_lt_d9,
    Real.log_two_gt_d9, Real.log_two_lt_d9]

private lemma log_seven_div_four_bounds :
    (0.55955 : ℝ) < Real.log (7 / 4) ∧ Real.log (7 / 4) < 0.55965 := by
  have hm : Real.log (7 / 4 : ℝ) = 2 * Real.log 3 - Real.log 2 + Real.log (7 / 18) := by
    rw [show (7 / 4 : ℝ) = (3 ^ 2 / 2) * (7 / 18) by norm_num, Real.log_mul (by norm_num)
      (by norm_num), Real.log_div (by norm_num) (by norm_num), Real.log_pow]; norm_num
  rw [hm]; constructor <;> linarith [log_seven_div_eighteen_bounds.1,
    log_seven_div_eighteen_bounds.2, Real.log_three_gt_d9, Real.log_three_lt_d9,
    Real.log_two_gt_d9, Real.log_two_lt_d9]

private lemma log_25_14_eq :
    Real.log (25 / 14 : ℝ) = 2 * Real.log 5 - 6 * Real.log 2 - Real.log (7 / 32) := by
  rw [show (25 / 14 : ℝ) = (25 / 64) / (7 / 32) by norm_num,
    Real.log_div (by norm_num) (by norm_num), log_25_64_eq]

private lemma alphaGaussMap_one_half_one {x : ℝ} (hx0 : 1 / 2 < x) (hx1 : x < 1) :
    alphaGaussMap 1 x = (1 - x) / x := by
  rw [alphaGaussMap_of_ne_zero (by linarith)]
  have h1 : 1 < x⁻¹ := (one_lt_inv₀ (by linarith)).mpr hx1
  have h2 : x⁻¹ < 2 := by rw [inv_lt_comm₀ (by linarith) (by norm_num)]; linarith
  have hfl : ⌊x⁻¹ - 1 + 1⌋ = 1 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  rw [hfl, Int.cast_one, abs_of_pos (by linarith)]; field_simp [(by linarith : x ≠ 0)]

/-- Branch formula for the Gauss map $A_1$ on $(1/3, 1/2)$. -/
theorem alphaGaussMap_one_third_half {x : ℝ} (hx0 : 1 / 3 < x) (hx1 : x < 1 / 2) :
    alphaGaussMap 1 x = (1 - 2 * x) / x := by
  rw [alphaGaussMap_of_ne_zero (by linarith)]
  have h1 : 2 < x⁻¹ := by rw [lt_inv_comm₀ (by norm_num) (by linarith)]; linarith
  have h2 : x⁻¹ < 3 := by rw [inv_lt_comm₀ (by linarith) (by norm_num)]; linarith
  have hfl : ⌊x⁻¹ - 1 + 1⌋ = 2 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  rw [hfl, Int.cast_ofNat, abs_of_pos (by linarith)]; field_simp [(by linarith : x ≠ 0)]

/-- Branch formula for $A_1(a/b) = (b - a)/a$ when $a < b < 2a$. -/
theorem alphaGaussMap_one_div_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h1 : b < 2 * a) (h2 : a < b) : alphaGaussMap 1 (a / b) = (b - a) / a := by
  rw [alphaGaussMap_one_half_one ((lt_div_iff₀ hb).mpr (by linarith)) ((div_lt_one hb).mpr h2)]
  field_simp [ha.ne', hb.ne']

/-- One-step finite-value functional equation for $B_1$ in `ℝ`. -/
theorem toReal_brjunoFun_one_step_local {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hBx : brjunoFun 1 x ≠ ⊤) :
    brjunoFun 1 (alphaGaussMap 1 x) ≠ ⊤ ∧
      (brjunoFun 1 x).toReal = -Real.log x + x * (brjunoFun 1 (alphaGaussMap 1 x)).toReal := by
  have hstep := brjunoFun_eq_add_mul (by norm_num) le_rfl hx0 hx1
  have hBA : brjunoFun 1 (alphaGaussMap 1 x) ≠ ⊤ := fun htop ↦ by
    rw [hstep, htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hx0).ne', add_top] at hBx
    exact hBx rfl
  refine ⟨hBA, ?_⟩
  rw [hstep,
    ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBA),
    ENNReal.toReal_ofReal (neg_nonneg.mpr (Real.log_nonpos hx0.le hx1.le)), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hx0.le]

/-- Real-valued Balazard–Martin lower bound $B_1(g) \le B_1(x)$ for finite $B_1(x)$. -/
theorem brjuno_ge_toReal_C {x : ℝ} (hx : brjunoFun 1 x ≠ ⊤) :
    (brjunoFun 1 goldenInv).toReal ≤ (brjunoFun 1 x).toReal :=
  ENNReal.toReal_mono hx (brjunoFun_one_ge_goldenInv x)

/-- Mean-value lower bound from a uniform derivative lower bound on $(a, b)$. -/
theorem mvt_lower_of_deriv_ge {f f' : ℝ → ℝ} {a b M : ℝ} (hab : a < b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hge : ∀ t ∈ Ioo a b, M ≤ f' t) :
    M * (b - a) ≤ f b - f a := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hab
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt) (fun t ht ↦ hd t ⟨ht.1.le, ht.2.le⟩)
  have hc0 : M ≤ f' c := hge c hc; rw [hslope, le_div_iff₀ (sub_pos.mpr hab)] at hc0; linarith

private lemma mvt_mono_of_deriv_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hnn : ∀ t ∈ Ioo a b, 0 ≤ f' t) :
    f a ≤ f b := by linarith [mvt_lower_of_deriv_ge hab hd hnn]

/-- Antitonicity on $[a, b]$ from a nonpositive derivative on $(a, b)$. -/
theorem mvt_anti_of_deriv_nonpos {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hnp : ∀ t ∈ Ioo a b, f' t ≤ 0) :
    f b ≤ f a := by
  linarith [mvt_lower_of_deriv_ge hab (f := fun t ↦ -f t) (f' := fun t ↦ -f' t) (M := 0)
    (fun t ht ↦ (hd t ht).neg) (fun t ht ↦ neg_nonneg.mpr (hnp t ht))]

/-- Lift a real inequality $B_1(a) + c \le B_1(b)$ ($c \ge 0$) to `ℝ≥0∞`. -/
theorem ofReal_add_le_of_toReal {a b c : ℝ} (ha : brjunoFun 1 a ≠ ⊤)
    (hb : brjunoFun 1 b ≠ ⊤) (hc : 0 ≤ c)
    (h : (brjunoFun 1 a).toReal + c ≤ (brjunoFun 1 b).toReal) :
    brjunoFun 1 a + ENNReal.ofReal c ≤ brjunoFun 1 b := by
  rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg hc,
    ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg]
  exact h

end NumericalHelpers

/-! ### Scaling Orbit and Lemma 4.2 -/

section ScalingOrbit

/-- The scaling step $\Phi(x) = (1 + x)^{-1}$ (one-step inverse branch with digit $1$). -/
noncomputable def phiStep (x : ℝ) : ℝ := (1 + x)⁻¹

theorem phiStep_def (x : ℝ) : phiStep x = (1 + x)⁻¹ := by rfl

@[simp] theorem phiStep_goldenInv : phiStep goldenInv = goldenInv := by
  rw [phiStep_def, ← goldenVal_eq_one_add_goldenInv, goldenVal_eq_inv_goldenInv, inv_inv]

theorem phiStep_pos {x : ℝ} (hx : 0 ≤ x) : 0 < phiStep x := by rw [phiStep_def]; positivity

theorem phiStep_lt_one {x : ℝ} (hx : 0 < x) : phiStep x < 1 := by
  rw [phiStep_def]; exact inv_lt_one_of_one_lt₀ (by linarith)

theorem two_thirds_lt_phiStep {x : ℝ} (hx0 : 0 ≤ x) (hx : x < 1 / 2) : 2 / 3 < phiStep x := by
  rw [phiStep_def, lt_inv_comm₀ (by norm_num) (by linarith)]; linarith

theorem one_half_lt_phiStep {x : ℝ} (hx0 : 0 ≤ x) (hx : x < 1) : 1 / 2 < phiStep x := by
  rw [phiStep_def, lt_inv_comm₀ (by norm_num) (by linarith)]; linarith

theorem alphaGaussMap_one_phiStep {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    alphaGaussMap 1 (phiStep x) = x := by
  rw [alphaGaussMap_of_ne_zero (phiStep_pos hx0.le).ne', phiStep_def, inv_inv]
  have hfl : ⌊1 + x - 1 + 1⌋ = 1 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  rw [hfl, Int.cast_one, add_sub_cancel_left, abs_of_pos hx0]

/-- Scaling orbit $x_n = \Phi^n(x_0)$ of $\Phi(x) = (1 + x)^{-1}$. -/
noncomputable def phiOrbit (x₀ : ℝ) : ℕ → ℝ := fun n ↦ phiStep^[n] x₀

theorem phiOrbit_def (x₀ : ℝ) : phiOrbit x₀ = fun n ↦ phiStep^[n] x₀ := by rfl

@[simp] theorem phiOrbit_zero (x₀ : ℝ) : phiOrbit x₀ 0 = x₀ := by rfl

@[simp] theorem phiOrbit_succ (x₀ : ℝ) (n : ℕ) :
    phiOrbit x₀ (n + 1) = phiStep (phiOrbit x₀ n) := by
  dsimp only [phiOrbit]; exact Function.iterate_succ_apply' _ _ _

private lemma phiStep_strictAnti {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    phiStep b < phiStep a := by
  rw [phiStep_def, phiStep_def]; exact inv_strictAnti₀ (by linarith) (by linarith)

private lemma phiOrbit_pos {x₀ : ℝ} (hx₀ : 0 < x₀) : ∀ n : ℕ, 0 < phiOrbit x₀ n
  | 0 => hx₀
  | n + 1 => by rw [phiOrbit_succ]; exact phiStep_pos (phiOrbit_pos hx₀ n).le

private lemma phiOrbit_lt_one {x₀ : ℝ} (hx₀ : 0 < x₀) (hx₁ : x₀ < 1) : ∀ n : ℕ, phiOrbit x₀ n < 1
  | 0 => hx₁
  | n + 1 => by rw [phiOrbit_succ]; exact phiStep_lt_one (phiOrbit_pos hx₀ n)

private lemma phiOrbit_mem_Ioo_even_odd {x₀ : ℝ} (hx₀ : 0 < x₀) (hx_lt : x₀ < goldenInv) :
    ∀ n : ℕ, phiOrbit x₀ (2 * n) < goldenInv ∧ goldenInv < phiOrbit x₀ (2 * n + 1)
  | 0 => ⟨hx_lt, by
      rw [mul_zero, zero_add, phiOrbit_succ, phiOrbit_zero, ← phiStep_goldenInv]
      exact phiStep_strictAnti hx₀.le hx_lt⟩
  | n + 1 => by
    have ih := phiOrbit_mem_Ioo_even_odd hx₀ hx_lt n
    have h2 : phiOrbit x₀ (2 * (n + 1)) < goldenInv := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, phiOrbit_succ, ← phiStep_goldenInv]
      exact phiStep_strictAnti goldenInv_pos.le ih.2
    refine ⟨h2, ?_⟩
    rw [phiOrbit_succ, ← phiStep_goldenInv]
    exact phiStep_strictAnti (phiOrbit_pos hx₀ (2 * (n + 1))).le h2

private lemma brjunoFun_phiOrbit_ne_top {x₀ : ℝ} (hx₀ : 0 < x₀) (hx₁ : x₀ < 1)
    (hBx : brjunoFun 1 x₀ ≠ ⊤) : ∀ n : ℕ, brjunoFun 1 (phiOrbit x₀ n) ≠ ⊤
  | 0 => by simpa using hBx
  | n + 1 => by
    have hn0 := phiOrbit_pos hx₀ n
    rw [phiOrbit_succ,
      brjunoFun_eq_add_mul (by norm_num) le_rfl (phiStep_pos hn0.le) (phiStep_lt_one hn0),
      alphaGaussMap_one_phiStep hn0 (phiOrbit_lt_one hx₀ hx₁ n)]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (brjunoFun_phiOrbit_ne_top hx₀ hx₁ hBx n)⟩

/-- Fibonacci representation of the scaling orbit (`\eqref{F}`):
$x_n = (F_n + x_0 F_{n-1}) / (F_{n+1} + x_0 F_n)$ for $n \ge 1$. -/
theorem phiOrbit_eq_fib (x₀ : ℝ) (hx₀ : 0 ≤ x₀) {n : ℕ} (hn : 1 ≤ n) :
    phiOrbit x₀ n =
      ((Nat.fib n : ℝ) + x₀ * (Nat.fib (n - 1) : ℝ)) /
        ((Nat.fib (n + 1) : ℝ) + x₀ * (Nat.fib n : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero =>
    rw [zero_add, Nat.sub_self, phiOrbit_succ, phiOrbit_zero, phiStep_def,
      Nat.fib_zero, Nat.fib_one, Nat.fib_two]; push_cast; ring
  | succ m ih =>
    have hprev := ih (by omega)
    rw [Nat.add_sub_cancel, show m + 1 + 1 = m + 2 by omega] at hprev
    rw [phiOrbit_succ, hprev, phiStep_def, Nat.add_sub_cancel,
      show m + 1 + 1 + 1 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega]
    have hden_pos : 0 < (Nat.fib (m + 2) : ℝ) + x₀ * (Nat.fib (m + 1) : ℝ) :=
      add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))) (by positivity)
    have hf1 : (Nat.fib (m + 3) : ℝ) = (Nat.fib (m + 1) : ℝ) + (Nat.fib (m + 2) : ℝ) := by
      exact_mod_cast Nat.fib_add_two (n := m + 1)
    have hf0 : (Nat.fib (m + 2) : ℝ) = (Nat.fib m : ℝ) + (Nat.fib (m + 1) : ℝ) := by
      exact_mod_cast Nat.fib_add_two (n := m)
    rw [one_add_div hden_pos.ne', inv_div, hf1, hf0]; congr 1; ring

/-- The scaling constant
$\sigma = \sqrt{5} g^2 = \exp(-\sum_{n=1}^\infty \log(g^2 F_{2n+2}/F_{2n}))$. -/
noncomputable def scalingSigma : ℝ := Real.sqrt 5 * goldenInv ^ 2

theorem scalingSigma_def : scalingSigma = Real.sqrt 5 * goldenInv ^ 2 := by rfl

theorem scalingSigma_eq_sqrt_five_mul_goldenInv_sq :
    scalingSigma = Real.sqrt 5 * goldenInv ^ 2 := by rfl

theorem scalingSigma_pos : 0 < scalingSigma :=
  mul_pos (Real.sqrt_pos.mpr (by norm_num)) (sq_pos_of_pos goldenInv_pos)

private lemma real_goldenConj_eq_neg_goldenInv : Real.goldenConj = -goldenInv := by
  linarith [Real.one_sub_goldenRatio, goldenInv_eq_goldenRatio_sub_one]

private lemma fib_two_mul_binet (m : ℕ) :
    (Nat.fib (2 * m) : ℝ) = (goldenVal ^ (2 * m) - goldenInv ^ (2 * m)) / Real.sqrt 5 := by
  rw [Real.coe_fib_eq, goldenVal_eq_goldenRatio, real_goldenConj_eq_neg_goldenInv,
    show (-goldenInv) ^ (2 * m) = goldenInv ^ (2 * m) by rw [pow_mul, neg_sq, ← pow_mul]]

private lemma one_lt_goldenInv_sq_mul_fib_ratio (k : ℕ) :
    1 < goldenInv ^ 2 * (Nat.fib (2 * (k + 1) + 2) : ℝ) / (Nat.fib (2 * (k + 1)) : ℝ) := by
  have hden_pos : (0 : ℝ) < Nat.fib (2 * (k + 1)) := Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  rw [one_lt_div hden_pos, ← sub_pos, fib_two_mul_binet (k + 1)]
  have hf2 := fib_two_mul_binet (k + 2); rw [show 2 * (k + 2) = 2 * (k + 1) + 2 by omega] at hf2
  have hpow : goldenInv ^ 2 * goldenVal ^ (2 * (k + 1) + 2) = goldenVal ^ (2 * (k + 1)) := by
    rw [show 2 * (k + 1) + 2 = 2 + 2 * (k + 1) by omega, pow_add, ← mul_assoc,
      goldenInv_pow_mul_goldenVal_pow, one_mul]
  rw [hf2, show goldenInv ^ 2 * ((goldenVal ^ (2 * (k + 1) + 2) - goldenInv ^ (2 * (k + 1) + 2)) /
      Real.sqrt 5) - (goldenVal ^ (2 * (k + 1)) - goldenInv ^ (2 * (k + 1))) / Real.sqrt 5 =
      (goldenInv ^ (2 * (k + 1)) * (1 - goldenInv ^ 4)) / Real.sqrt 5 by
    linear_combination hpow / Real.sqrt 5]
  exact div_pos (mul_pos (pow_pos goldenInv_pos _)
    (sub_pos.mpr (pow_lt_one₀ goldenInv_pos.le goldenInv_lt_one (by norm_num))))
    (Real.sqrt_pos.mpr (by norm_num))

private lemma partial_sum_log_fib_ratio :
    ∀ N : ℕ, (∑ k ∈ Finset.range N, Real.log (goldenInv ^ 2 *
        (Nat.fib (2 * (k + 1) + 2) : ℝ) / (Nat.fib (2 * (k + 1)) : ℝ))) =
      Real.log (goldenInv ^ (2 * N) * (Nat.fib (2 * N + 2) : ℝ))
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ, partial_sum_log_fib_ratio N]
    have ha : 0 < goldenInv ^ (2 * N) * (Nat.fib (2 * N + 2) : ℝ) :=
      mul_pos (pow_pos goldenInv_pos _) (Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega)))
    have hb : 0 < goldenInv ^ 2 * (Nat.fib (2 * (N + 1) + 2) : ℝ) /
        (Nat.fib (2 * (N + 1)) : ℝ) := by linarith [one_lt_goldenInv_sq_mul_fib_ratio N]
    rw [← Real.log_mul ha.ne' hb.ne']; congr 1
    have hfib_ne : (Nat.fib (2 * N + 2) : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))).ne'
    rw [show 2 * (N + 1) = 2 * N + 2 by omega]; field_simp [hfib_ne]; ring

theorem exp_neg_tsum_eq_scalingSigma :
    Real.exp (-∑' n : ℕ, Real.log (goldenInv ^ 2 * (Nat.fib (2 * (n + 1) + 2) : ℝ) /
        (Nat.fib (2 * (n + 1)) : ℝ))) = Real.sqrt 5 * goldenInv ^ 2 := by
  let f : ℕ → ℝ := fun n ↦
    Real.log (goldenInv ^ 2 * (Nat.fib (2 * (n + 1) + 2) : ℝ) / (Nat.fib (2 * (n + 1)) : ℝ))
  have hlim_arg : Tendsto (fun N : ℕ ↦ goldenInv ^ (2 * N) * (Nat.fib (2 * N + 2) : ℝ))
      atTop (nhds (goldenVal ^ 2 / Real.sqrt 5)) := by
    have heq : (fun N : ℕ ↦ goldenInv ^ (2 * N) * (Nat.fib (2 * N + 2) : ℝ)) =
        fun N : ℕ ↦ (goldenVal ^ 2 - (goldenInv ^ 4) ^ N * goldenInv ^ 2) / Real.sqrt 5 := by
      ext N; have hf := fib_two_mul_binet (N + 1)
      rw [show 2 * (N + 1) = 2 * N + 2 by omega] at hf; rw [hf]
      have hpow : goldenInv ^ (2 * N) * goldenVal ^ (2 * N + 2) = goldenVal ^ 2 := by
        rw [pow_add, ← mul_assoc, goldenInv_pow_mul_goldenVal_pow, one_mul]
      linear_combination hpow / Real.sqrt 5
    rw [heq]; have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg goldenInv_pos.le 4)
      (pow_lt_one₀ goldenInv_pos.le goldenInv_lt_one (by norm_num))
    simpa using (tendsto_const_nhds.sub (ht.mul tendsto_const_nhds)).div_const (Real.sqrt 5)
  have hpos : 0 < goldenVal ^ 2 / Real.sqrt 5 :=
    div_pos (sq_pos_of_pos goldenVal_pos) (Real.sqrt_pos.mpr (by norm_num))
  have hlim_log : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, f k)
      atTop (nhds (Real.log (goldenVal ^ 2 / Real.sqrt 5))) := by
    simpa only [Function.comp_def, ← partial_sum_log_fib_ratio] using
      (Real.continuousAt_log hpos.ne').tendsto.comp hlim_arg
  have hsum := (hasSum_iff_tendsto_nat_of_nonneg
    (fun n ↦ (Real.log_pos (one_lt_goldenInv_sq_mul_fib_ratio n)).le) _).mpr hlim_log
  have hg_inv : goldenVal⁻¹ = goldenInv := by rw [goldenVal_eq_inv_goldenInv, inv_inv]
  rw [show (-∑' n : ℕ, f n) = -Real.log (goldenVal ^ 2 / Real.sqrt 5) by rw [hsum.tsum_eq],
    Real.exp_neg, Real.exp_log hpos, inv_div, div_eq_mul_inv, ← inv_pow, hg_inv, mul_comm]

theorem scalingSigma_eq_exp_neg_tsum :
    scalingSigma =
      Real.exp (-∑' n : ℕ, Real.log (goldenInv ^ 2 * (Nat.fib (2 * (n + 1) + 2) : ℝ) /
        (Nat.fib (2 * (n + 1)) : ℝ))) :=
  exp_neg_tsum_eq_scalingSigma.symm

/-- Auxiliary two-step lower-bound comparison function $\varphi_1$ on $(0, 1/2)$. -/
noncomputable def phiOne (x : ℝ) : ℝ :=
  -Real.log x + x * Real.log (x / (1 - 2 * x)) + (1 - 2 * x) * (brjunoFun 1 goldenInv).toReal

theorem phiOne_def (x : ℝ) :
    phiOne x =
      -Real.log x + x * Real.log (x / (1 - 2 * x)) +
        (1 - 2 * x) * (brjunoFun 1 goldenInv).toReal := by rfl

/-- Derivative $\varphi_1'$ of `phiOne` on $(0, 1/2)$. -/
noncomputable def phiOneDeriv (x : ℝ) : ℝ :=
  Real.log (x / (1 - 2 * x)) - x⁻¹ + (1 - 2 * x)⁻¹ - 2 * (brjunoFun 1 goldenInv).toReal

theorem phiOneDeriv_def (x : ℝ) :
    phiOneDeriv x =
      Real.log (x / (1 - 2 * x)) - x⁻¹ + (1 - 2 * x)⁻¹ -
        2 * (brjunoFun 1 goldenInv).toReal := by rfl

/-- Derivative formula for `phiOne` on $(0, 1/2)$. -/
theorem hasDerivAt_phiOne {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    HasDerivAt phiOne (phiOneDeriv x) x := by
  have h12x : 0 < 1 - 2 * x := by linarith
  have hq := (hasDerivAt_id x).div (((hasDerivAt_id x).const_mul 2).const_sub 1) h12x.ne'
  have hd := (((Real.hasDerivAt_log hx0.ne').neg).add
    ((hasDerivAt_id x).mul (hq.log (div_pos hx0 h12x).ne'))).add
    ((((hasDerivAt_id x).const_mul 2).const_sub 1).mul_const (brjunoFun 1 goldenInv).toReal)
  refine hd.congr_deriv ?_; dsimp only [phiOneDeriv, id_eq, Pi.div_apply]
  field_simp [hx0.ne', h12x.ne', (div_pos hx0 h12x).ne']; ring

/-- Strict monotonicity of `phiOneDeriv` on $(0, 1/2)$. -/
theorem strictMonoOn_phiOneDeriv : StrictMonoOn phiOneDeriv (Ioo (0 : ℝ) (1 / 2)) := by
  intro x hx y hy hxy
  have hx1 : 0 < 1 - 2 * x := by linarith [hx.2]
  have hy1 : 0 < 1 - 2 * y := by linarith [hy.2]
  have hlog : Real.log (x / (1 - 2 * x)) < Real.log (y / (1 - 2 * y)) :=
    Real.log_lt_log (div_pos hx.1 hx1) ((div_lt_div_iff₀ hx1 hy1).mpr (by nlinarith))
  have hinv1 := neg_lt_neg (inv_strictAnti₀ hx.1 hxy)
  have hinv2 := inv_strictAnti₀ hy1 (by linarith : 1 - 2 * y < 1 - 2 * x)
  dsimp only [phiOneDeriv]; linarith

/-- Two-step expansion of $B_1(x)$ for $x \in (1/3, 1/2)$ with finite $B_1(x)$. -/
theorem brjuno_toReal_two_steps_third_half {x : ℝ} (hx0 : 1 / 3 < x) (hx1 : x < 1 / 2)
    (hBx : brjunoFun 1 x ≠ ⊤) :
    brjunoFun 1 (alphaGaussMap 1 ((1 - 2 * x) / x)) ≠ ⊤ ∧
      (brjunoFun 1 x).toReal = -Real.log x + x * Real.log (x / (1 - 2 * x)) +
        (1 - 2 * x) * (brjunoFun 1 (alphaGaussMap 1 ((1 - 2 * x) / x))).toReal := by
  obtain ⟨hy_ne, hrec1⟩ := toReal_brjunoFun_one_step_local (by linarith) (by linarith) hBx
  rw [alphaGaussMap_one_third_half hx0 hx1] at hy_ne hrec1
  obtain ⟨hz_ne, hrec2⟩ := toReal_brjunoFun_one_step_local (div_pos (by linarith) (by linarith))
    ((div_lt_one (by linarith)).mpr (by linarith)) hy_ne
  refine ⟨hz_ne, ?_⟩
  rw [hrec1, hrec2, show -Real.log ((1 - 2 * x) / x) = Real.log (x / (1 - 2 * x)) by
    rw [← Real.log_inv, inv_div]]
  field_simp [(by linarith : x ≠ 0)]; ring

/-- Lower bound $\varphi_1(x) \le B_1(x)$ on $(1/3, 1/2)$ for finite $B_1(x)$. -/
theorem brjuno_toReal_ge_phiOne {x : ℝ} (hx0 : 1 / 3 < x) (hx1 : x < 1 / 2)
    (hBx : brjunoFun 1 x ≠ ⊤) : phiOne x ≤ (brjunoFun 1 x).toReal := by
  obtain ⟨hz_ne, hcalc⟩ := brjuno_toReal_two_steps_third_half hx0 hx1 hBx
  have hzC := brjuno_ge_toReal_C hz_ne; rw [hcalc, phiOne_def]; nlinarith

/-- Numerical bounds on `phiOne` and `phiOneDeriv` at $25/64$. -/
theorem phiOne_25_64_bounds :
    (1442 / 1000 : ℝ) < phiOne (25 / 64) ∧ (69 / 1000 : ℝ) < phiOneDeriv (25 / 64) ∧
      phiOneDeriv (25 / 64) < 8 / 100 := by
  have hs : (1 - 2 * (25 / 64) : ℝ) = 7 / 32 ∧ (25 / 64 : ℝ) / (7 / 32) = 25 / 14 := by norm_num
  rw [phiOne_def, phiOneDeriv_def, hs.1, hs.2, log_25_64_eq, log_25_14_eq]
  refine ⟨?_, ?_, ?_⟩ <;> linarith [Real.log_five_gt_d9, Real.log_five_lt_d9, Real.log_two_gt_d9,
    Real.log_two_lt_d9, log_seven_div_thirtytwo_bounds.1, log_seven_div_thirtytwo_bounds.2,
    brjuno_goldenInv_toReal_bounds.1, brjuno_goldenInv_toReal_bounds.2]

private lemma phiOne_ge_on_third_half {x : ℝ} (hx0 : 1 / 3 < x) (hx1 : x < 1 / 2) :
    (144 / 100 : ℝ) ≤ phiOne x := by
  have hs718 : (1 - 2 * (7 / 18) : ℝ) = 2 / 9 ∧ (7 / 18 : ℝ) / (2 / 9) = 7 / 4 := by norm_num
  have h718_val : (1442 / 1000 : ℝ) < phiOne (7 / 18) := by
    rw [phiOne_def, hs718.1, hs718.2]; linarith [log_seven_div_eighteen_bounds.2,
      log_seven_div_four_bounds.1, brjuno_goldenInv_toReal_bounds.1]
  have hd718_lo : (-0.033 : ℝ) < phiOneDeriv (7 / 18) := by
    rw [phiOneDeriv_def, hs718.1, hs718.2]
    linarith [log_seven_div_four_bounds.1, brjuno_goldenInv_toReal_bounds.2]
  have hd718_neg : phiOneDeriv (7 / 18) < 0 := by
    rw [phiOneDeriv_def, hs718.1, hs718.2]
    linarith [log_seven_div_four_bounds.2, brjuno_goldenInv_toReal_bounds.1]
  have hd : ∀ {a b : ℝ}, 0 < a → b < 1 / 2 → ∀ t ∈ Icc a b, HasDerivAt phiOne (phiOneDeriv t) t :=
    fun ha hb t ht ↦ hasDerivAt_phiOne (by linarith [ht.1]) (by linarith [ht.2])
  rcases le_or_gt x (7 / 18) with hle1 | hgt1
  · rcases eq_or_lt_of_le hle1 with rfl | hlt1; · linarith
    linarith [mvt_anti_of_deriv_nonpos hlt1 (hd (by linarith) (by norm_num))
      (fun c hc ↦ ((strictMonoOn_phiOneDeriv ⟨by linarith [hc.1], by linarith [hc.2]⟩
        ⟨by norm_num, by norm_num⟩ hc.2).trans hd718_neg).le)]
  · rcases lt_or_ge x (25 / 64) with hlt2 | hle2
    · linarith [mvt_lower_of_deriv_ge hgt1 (M := -0.033) (hd (by norm_num) hx1)
        (fun c hc ↦ (hd718_lo.trans (strictMonoOn_phiOneDeriv ⟨by norm_num, by norm_num⟩
          ⟨by linarith [hc.1], by linarith [hc.2]⟩ hc.1)).le)]
    · obtain ⟨hphi25, hd25_lo, _⟩ := phiOne_25_64_bounds
      rcases eq_or_lt_of_le hle2 with rfl | hlt2; · linarith
      linarith [mvt_mono_of_deriv_nonneg hlt2 (hd (by norm_num) hx1)
        (fun c hc ↦ by
          have := strictMonoOn_phiOneDeriv ⟨by norm_num, by norm_num⟩
            ⟨by linarith [hc.1], by linarith [hc.2]⟩ hc.1
          linarith)]

/-- Strict antitonicity of $t \mapsto -\log t + t B_1(g)$ on $(0, g]$. -/
theorem strictAntiOn_phiZero_local :
    StrictAntiOn (fun t : ℝ ↦ -Real.log t + t * (brjunoFun 1 goldenInv).toReal)
      (Ioc 0 goldenInv) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 goldenInv)
    (((Real.continuousOn_log.mono fun t (ht : t ∈ Ioc (0 : ℝ) goldenInv) ↦ ht.1.ne').neg).add
      (continuous_id.continuousOn.mul continuousOn_const)) fun t ht ↦ ?_
  rw [interior_Ioc] at ht
  rw [(((Real.hasDerivAt_log ht.1.ne').fun_neg).fun_add ((hasDerivAt_id' t).mul_const _)).deriv]
  have hinv := inv_strictAnti₀ ht.1 ht.2
  have hinv_g : (1.6 : ℝ) < goldenInv⁻¹ := by
    rw [← goldenVal_eq_inv_goldenInv]; linarith [goldenVal_bounds.1]
  linarith [brjuno_goldenInv_toReal_bounds.2]

/-- Uniform lower bound $B_1(x_0) \ge 1.44$ for all $x_0 \in (0, 1/2)$, independent of
Corollary 4.1. -/
theorem toReal_brjuno_one_ge_lower_on_half {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) (1 / 2))
    (hBx : brjunoFun 1 x₀ ≠ ⊤) : (144 / 100 : ℝ) ≤ (brjunoFun 1 x₀).toReal := by
  rcases le_or_gt x₀ (1 / 3) with hle | hgt
  · obtain ⟨hy_ne, hrec⟩ := toReal_brjunoFun_one_step_local hx₀.1 (by linarith [hx₀.2]) hBx
    have hC := brjuno_ge_toReal_C hy_ne
    have hphi0_ge : -Real.log (1 / 3) + (1 / 3) * (brjunoFun 1 goldenInv).toReal ≤
        -Real.log x₀ + x₀ * (brjunoFun 1 goldenInv).toReal := by
      rcases eq_or_lt_of_le hle with rfl | hlt; · exact le_rfl
      exact (strictAntiOn_phiZero_local
        ⟨hx₀.1, hlt.le.trans (by linarith [one_half_lt_goldenInv])⟩
        ⟨by norm_num, by linarith [one_half_lt_goldenInv]⟩ hlt).le
    have h13 :
        (144 / 100 : ℝ) ≤ -Real.log (1 / 3) + (1 / 3) * (brjunoFun 1 goldenInv).toReal := by
      rw [one_div, Real.log_inv, neg_neg]
      linarith [Real.log_three_gt_d9, brjuno_goldenInv_toReal_bounds.1]
    nlinarith [hx₀.1]
  · exact (phiOne_ge_on_third_half hgt hx₀.2).trans (brjuno_toReal_ge_phiOne hgt hx₀.2 hBx)

theorem brjuno_one_ge_lower_on_half {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) (1 / 2)) :
    ENNReal.ofReal (144 / 100) ≤ brjunoFun 1 x₀ := by
  by_cases htop : brjunoFun 1 x₀ = ⊤
  · rw [htop]; exact le_top
  · rw [← ENNReal.ofReal_toReal htop, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg]
    exact toReal_brjuno_one_ge_lower_on_half hx₀ htop

/-- Explicit uniform excess lower bound $0.104$ on $B_1(\Phi(x_0)) - B_1(g)$ for
$x_0 \in (0, 1/2)$. -/
noncomputable def phiStepMinExcess : ℝ := 104 / 1000

theorem phiStepMinExcess_def : phiStepMinExcess = (104 : ℝ) / 1000 := by rfl

theorem phiStepMinExcess_pos : 0 < phiStepMinExcess := by rw [phiStepMinExcess_def]; norm_num

theorem phiStep_excess_ge {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) (1 / 2))
    (hBx : brjunoFun 1 x₀ ≠ ⊤) :
    phiStepMinExcess ≤ (brjunoFun 1 (phiStep x₀)).toReal - (brjunoFun 1 goldenInv).toReal := by
  have hBp_ne : brjunoFun 1 (phiStep x₀) ≠ ⊤ := by
    simpa [phiOrbit_def] using brjunoFun_phiOrbit_ne_top hx₀.1 (by linarith [hx₀.2]) hBx 1
  obtain ⟨_, hrec⟩ :=
    toReal_brjunoFun_one_step_local (phiStep_pos hx₀.1.le) (phiStep_lt_one hx₀.1) hBp_ne
  rw [alphaGaussMap_one_phiStep hx₀.1 (by linarith [hx₀.2]), phiStep_def] at hrec
  rw [phiStep_def, hrec, Real.log_inv, neg_neg]
  have hx₀_ge := toReal_brjuno_one_ge_lower_on_half hx₀ hBx
  have h1x : 0 < 1 + x₀ := by linarith [hx₀.1]
  have hstep1 : Real.log (1 + x₀) + (144 / 100) / (1 + x₀) ≤
      Real.log (1 + x₀) + (1 + x₀)⁻¹ * (brjunoFun 1 x₀).toReal := by
    rw [div_eq_inv_mul]; gcongr
  let h : ℝ → ℝ := fun t ↦ Real.log t + (144 / 100) / t
  have hderiv : ∀ t ∈ Icc (1 : ℝ) (3 / 2), HasDerivAt h ((t - 144 / 100) / t ^ 2) t := by
    intro t ht; have ht0 : t ≠ 0 := (by linarith [ht.1] : 0 < t).ne'
    refine ((Real.hasDerivAt_log ht0).add
      ((hasDerivAt_const t (144 / 100)).div (hasDerivAt_id t) ht0)).congr_deriv ?_
    dsimp only [id_eq]; field_simp [ht0]; ring
  have hh_ge : h (144 / 100) ≤ h (1 + x₀) := by
    rcases le_or_gt (1 + x₀) (144 / 100) with hle | hgt
    · rcases eq_or_lt_of_le hle with heq | hlt; · rw [heq]
      exact mvt_anti_of_deriv_nonpos hlt
        (fun t ht ↦ hderiv t ⟨by linarith [ht.1, hx₀.1], by linarith [ht.2]⟩)
        (fun c hc ↦ div_nonpos_of_nonpos_of_nonneg (by linarith [hc.2]) (sq_nonneg c))
    · exact mvt_mono_of_deriv_nonneg hgt
        (fun t ht ↦ hderiv t ⟨by linarith [ht.1], by linarith [ht.2, hx₀.2]⟩)
        (fun c hc ↦ div_nonneg (by linarith [hc.1]) (sq_nonneg c))
  have hval : phiStepMinExcess ≤ h (144 / 100) - (brjunoFun 1 goldenInv).toReal := by
    rw [phiStepMinExcess_def]; dsimp only [h]
    rw [show (144 / 100 : ℝ) = (2 * 3 / 5) ^ 2 by norm_num, Real.log_pow,
      Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    norm_num; linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_lt_d9,
      brjuno_goldenInv_toReal_bounds.2]
  dsimp only [h] at hh_ge hval; linarith

/-- One-step linearization inequality for $B_1$ at $\Phi(y) = (1 + y)^{-1}$. -/
theorem one_step_phi_ineq_local {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1)
    (hBx : brjunoFun 1 (phiStep y) ≠ ⊤) :
    let x := phiStep y; let C := (brjunoFun 1 goldenInv).toReal; let l := goldenInv⁻¹ - C
    brjunoFun 1 y ≠ ⊤ ∧
      x * ((brjunoFun 1 y).toReal - C) - l * (x - goldenInv) ≤ (brjunoFun 1 x).toReal - C := by
  intro x C l; have hx0 := phiStep_pos hy0.le
  obtain ⟨hBy_ne, hrec⟩ := toReal_brjunoFun_one_step_local hx0 (phiStep_lt_one hy0) hBx
  rw [alphaGaussMap_one_phiStep hy0 hy1] at hBy_ne hrec; refine ⟨hBy_ne, ?_⟩
  change (brjunoFun 1 x).toReal = -Real.log x + x * (brjunoFun 1 y).toReal at hrec
  have hlog_bound := Real.log_le_sub_one_of_pos (div_pos hx0 goldenInv_pos)
  rw [Real.log_div hx0.ne' goldenInv_pos.ne'] at hlog_bound
  have hC_fix : C = -Real.log goldenInv + goldenInv * C := by
    rw [show C = (brjunoFun 1 goldenInv).toReal from rfl, brjuno_goldenInv_toReal_eq]
    field_simp [(sub_pos.mpr goldenInv_lt_one).ne']; ring
  have h1 : x * ((brjunoFun 1 y).toReal - C) - l * (x - goldenInv) -
      ((brjunoFun 1 x).toReal - C) = (Real.log x - Real.log goldenInv - (x / goldenInv - 1)) +
        (C - goldenInv * C + Real.log goldenInv) := by
    rw [hrec]; dsimp [l]; field_simp [goldenInv_pos.ne']; ring
  linarith

private lemma two_step_phi_ineq_local {u : ℝ} (hu_gt : goldenInv < u) (hu_lt : u < 1)
    (hBw : brjunoFun 1 (phiStep (phiStep u)) ≠ ⊤) :
    let v := phiStep u; let w := phiStep v; let C := (brjunoFun 1 goldenInv).toReal
    w * v * ((brjunoFun 1 u).toReal - C) ≤ (brjunoFun 1 w).toReal - C := by
  intro v w C; have hu0 := goldenInv_pos.trans hu_gt; have hv0 := phiStep_pos hu0.le
  obtain ⟨hBv_ne, hstep1⟩ := one_step_phi_ineq_local hv0 (phiStep_lt_one hu0) hBw
  obtain ⟨_, hstep2⟩ := one_step_phi_ineq_local hu0 hu_lt hBv_ne
  have hcomb : w * v * ((brjunoFun 1 u).toReal - C) -
      (goldenInv⁻¹ - C) * (w * (v - goldenInv) + (w - goldenInv)) ≤
      (brjunoFun 1 w).toReal - C := by
    linarith [mul_le_mul_of_nonneg_left hstep2 (phiStep_pos hv0.le).le]
  have hid : w * (v - goldenInv) + (w - goldenInv) =
      -((2 * goldenInv - 1) * (u - goldenInv)) / (2 + u) := by
    change phiStep v * (v - goldenInv) + (phiStep v - goldenInv) = _
    rw [phiStep_def, show v = (1 + u)⁻¹ from rfl]
    field_simp [(by linarith : 1 + u ≠ 0), (by linarith : 2 + u ≠ 0),
      (by positivity : 1 + (1 + u)⁻¹ ≠ 0)]
    linear_combination -2 * (2 + u) * goldenInv_sq
  have hl_pos : 0 < goldenInv⁻¹ - C := by
    rw [← goldenVal_eq_inv_goldenInv]
    linarith [goldenVal_bounds.1, brjuno_goldenInv_toReal_bounds.2]
  have herr : 0 < (goldenInv⁻¹ - C) * ((2 * goldenInv - 1) * (u - goldenInv)) / (2 + u) :=
    div_pos (mul_pos hl_pos (mul_pos (by linarith [one_half_lt_goldenInv]) (sub_pos.mpr hu_gt)))
      (by linarith [goldenInv_pos])
  rw [hid] at hcomb; linarith [show (goldenInv⁻¹ - C) *
    (-((2 * goldenInv - 1) * (u - goldenInv)) / (2 + u)) =
    -((goldenInv⁻¹ - C) * ((2 * goldenInv - 1) * (u - goldenInv)) / (2 + u)) by ring]

private lemma fib_cassini (m : ℕ) :
    (Nat.fib m : ℝ) * (Nat.fib (m + 2) : ℝ) - (Nat.fib (m + 1) : ℝ) ^ 2 =
      (-1 : ℝ) ^ (m + 1) := by
  have hz : ∀ n : ℕ, (Nat.fib n : ℤ) * (Nat.fib (n + 2) : ℤ) - (Nat.fib (n + 1) : ℤ) ^ 2 =
      (-1 : ℤ) ^ (n + 1) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      have hf1 : (Nat.fib (n + 3) : ℤ) = (Nat.fib (n + 1) : ℤ) + (Nat.fib (n + 2) : ℤ) := by
        exact_mod_cast Nat.fib_add_two (n := n + 1)
      have hf0 : (Nat.fib (n + 2) : ℤ) = (Nat.fib n : ℤ) + (Nat.fib (n + 1) : ℤ) := by
        exact_mod_cast Nat.fib_add_two (n := n)
      rw [hf1, pow_succ]; linear_combination -ih - (Nat.fib (n + 2) : ℤ) * hf0
  exact_mod_cast hz m

private lemma fib_even_det (k : ℕ) (hk : 1 ≤ k) :
    (Nat.fib (2 * k - 1) : ℝ) * (Nat.fib (2 * k + 2) : ℝ) -
      (Nat.fib (2 * k) : ℝ) * (Nat.fib (2 * k + 1) : ℝ) = 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hc := fib_cassini (2 * j + 1)
  rw [show (-1 : ℝ) ^ (2 * j + 1 + 1) = 1 by
    rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega, pow_mul]; norm_num] at hc
  have h1 : (Nat.fib (2 * j + 4) : ℝ) = (Nat.fib (2 * j + 2) : ℝ) + (Nat.fib (2 * j + 3) : ℝ) :=
    by exact_mod_cast Nat.fib_add_two (n := 2 * j + 2)
  have h2 : (Nat.fib (2 * j + 3) : ℝ) = (Nat.fib (2 * j + 1) : ℝ) + (Nat.fib (2 * j + 2) : ℝ) :=
    by exact_mod_cast Nat.fib_add_two (n := 2 * j + 1)
  rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, show 2 * (j + 1) + 2 = 2 * j + 4 by omega,
    show 2 * (j + 1) + 1 = 2 * j + 3 by omega, show 2 * (j + 1) = 2 * j + 2 by omega, h1, h2]
  rw [show 2 * j + 1 + 2 = 2 * j + 3 by omega, show 2 * j + 1 + 1 = 2 * j + 2 by omega, h2] at hc
  linear_combination hc

private lemma inv_fib_even_ge_scalingSigma (n : ℕ) :
    scalingSigma * goldenInv ^ (2 * n) ≤ 1 / (Nat.fib (2 * n + 2) : ℝ) := by
  have hfn_pos : (0 : ℝ) < Nat.fib (2 * n + 2) := Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  rw [le_div_iff₀ hfn_pos, scalingSigma_def]
  have hf := fib_two_mul_binet (n + 1); rw [show 2 * (n + 1) = 2 * n + 2 by omega] at hf
  rw [hf, show Real.sqrt 5 * goldenInv ^ 2 * goldenInv ^ (2 * n) *
      ((goldenVal ^ (2 * n + 2) - goldenInv ^ (2 * n + 2)) / Real.sqrt 5) =
      1 - goldenInv ^ (4 * n + 4) by
    field_simp [(Real.sqrt_pos.mpr (by norm_num) : 0 < Real.sqrt 5).ne']
    linear_combination goldenInv_pow_mul_goldenVal_pow (2 * n + 2)]
  linarith [pow_nonneg goldenInv_pos.le (4 * n + 4)]

/-- **Lemma 4.2**: exponential scaling of the excess along odd iterates of
`phiOrbit`: $\mathcal{E}_{2n+1} \ge \sigma \mathcal{E}_1 g^{2n}$. -/
theorem brjuno_phiOrbit_odd_ge {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) (1 / 2))
    (hBx : brjunoFun 1 x₀ ≠ ⊤) (n : ℕ) :
    scalingSigma * ((brjunoFun 1 (phiOrbit x₀ 1)).toReal - (brjunoFun 1 goldenInv).toReal) *
        goldenInv ^ (2 * n) ≤
      (brjunoFun 1 (phiOrbit x₀ (2 * n + 1))).toReal - (brjunoFun 1 goldenInv).toReal := by
  let E : ℕ → ℝ := fun k ↦ (brjunoFun 1 (phiOrbit x₀ k)).toReal - (brjunoFun 1 goldenInv).toReal
  have hx1 : x₀ < 1 := hx₀.2.trans (by norm_num)
  have hE1_nn : 0 ≤ E 1 :=
    sub_nonneg.mpr (brjuno_ge_toReal_C (brjunoFun_phiOrbit_ne_top hx₀.1 hx1 hBx 1))
  have hrec : ∀ k : ℕ, (1 / (Nat.fib (2 * k + 2) : ℝ)) * E 1 ≤ E (2 * k + 1) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hB3 : brjunoFun 1 (phiStep (phiStep (phiOrbit x₀ (2 * k + 1)))) ≠ ⊤ := by
        rw [← phiOrbit_succ, ← phiOrbit_succ, show 2 * k + 1 + 1 + 1 = 2 * (k + 1) + 1 by omega]
        exact brjunoFun_phiOrbit_ne_top hx₀.1 hx1 hBx (2 * (k + 1) + 1)
      have h2 := two_step_phi_ineq_local
        (phiOrbit_mem_Ioo_even_odd hx₀.1 (hx₀.2.trans one_half_lt_goldenInv) k).2
        (phiOrbit_lt_one hx₀.1 hx1 (2 * k + 1)) hB3
      dsimp only at h2
      rw [← phiOrbit_succ, ← phiOrbit_succ, show 2 * k + 1 + 1 + 1 = 2 * (k + 1) + 1 by omega,
        show 2 * k + 1 + 1 = 2 * (k + 1) by omega] at h2
      have hfb : (0 : ℝ) < Nat.fib (2 * (k + 1) + 2) :=
        Nat.cast_pos.mpr (Nat.fib_pos.mpr (Nat.succ_pos _))
      have hden1 : 0 < (Nat.fib (2 * (k + 1) + 1) : ℝ) + x₀ * (Nat.fib (2 * (k + 1)) : ℝ) :=
        add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega)))
          (mul_nonneg hx₀.1.le (Nat.cast_nonneg _))
      have hden2 : 0 < (Nat.fib (2 * (k + 1) + 2) : ℝ) + x₀ * (Nat.fib (2 * (k + 1) + 1) : ℝ) :=
        add_pos_of_pos_of_nonneg hfb (mul_nonneg hx₀.1.le (Nat.cast_nonneg _))
      have hprod : phiOrbit x₀ (2 * (k + 1) + 1) * phiOrbit x₀ (2 * (k + 1)) =
          ((Nat.fib (2 * (k + 1)) : ℝ) + x₀ * (Nat.fib (2 * (k + 1) - 1) : ℝ)) /
            ((Nat.fib (2 * (k + 1) + 2) : ℝ) + x₀ * (Nat.fib (2 * (k + 1) + 1) : ℝ)) := by
        rw [phiOrbit_eq_fib x₀ hx₀.1.le (by omega), phiOrbit_eq_fib x₀ hx₀.1.le (by omega),
          show 2 * (k + 1) + 1 - 1 = 2 * (k + 1) by omega,
          show 2 * (k + 1) + 1 + 1 = 2 * (k + 1) + 2 by omega]
        field_simp [hden1.ne', hden2.ne']
      have hlam_ge : (Nat.fib (2 * (k + 1)) : ℝ) / (Nat.fib (2 * (k + 1) + 2) : ℝ) ≤
          phiOrbit x₀ (2 * (k + 1) + 1) * phiOrbit x₀ (2 * (k + 1)) := by
        rw [hprod, div_le_div_iff₀ hfb hden2]
        nlinarith [hx₀.1, fib_even_det (k + 1) (by omega)]
      have h1 := le_trans (mul_le_mul_of_nonneg_right hlam_ge
          (mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _)) hE1_nn))
        ((mul_le_mul_of_nonneg_left ih (mul_nonneg (phiOrbit_pos hx₀.1 (2 * (k + 1) + 1)).le
          (phiOrbit_pos hx₀.1 (2 * (k + 1))).le)).trans h2)
      have hf2k_ne : (Nat.fib (2 * k + 2) : ℝ) ≠ 0 :=
        (Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))).ne'
      rwa [show (Nat.fib (2 * (k + 1)) : ℝ) / (Nat.fib (2 * (k + 1) + 2) : ℝ) *
          ((1 / (Nat.fib (2 * k + 2) : ℝ)) * E 1) = (1 / (Nat.fib (2 * (k + 1) + 2) : ℝ)) * E 1 by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega]; field_simp [hf2k_ne]] at h1
  change scalingSigma * E 1 * goldenInv ^ (2 * n) ≤ E (2 * n + 1)
  calc scalingSigma * E 1 * goldenInv ^ (2 * n)
      = (scalingSigma * goldenInv ^ (2 * n)) * E 1 := by ring
    _ ≤ (1 / (Nat.fib (2 * n + 2) : ℝ)) * E 1 :=
        mul_le_mul_of_nonneg_right (inv_fib_even_ge_scalingSigma n) hE1_nn
    _ ≤ E (2 * n + 1) := hrec n

theorem brjuno_phiOrbit_odd_ge_const {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) (1 / 2))
    (hBx : brjunoFun 1 x₀ ≠ ⊤) (n : ℕ) :
    scalingSigma * phiStepMinExcess * goldenInv ^ (2 * n) ≤
      (brjunoFun 1 (phiOrbit x₀ (2 * n + 1))).toReal - (brjunoFun 1 goldenInv).toReal := by
  have hex := phiStep_excess_ge hx₀ hBx; rw [← phiOrbit_zero x₀, ← phiOrbit_succ] at hex
  exact (show scalingSigma * phiStepMinExcess * goldenInv ^ (2 * n) ≤
      scalingSigma * ((brjunoFun 1 (phiOrbit x₀ 1)).toReal - (brjunoFun 1 goldenInv).toReal) *
        goldenInv ^ (2 * n) by gcongr; exacts [pow_nonneg goldenInv_pos.le _, scalingSigma_pos.le])
    |>.trans (brjuno_phiOrbit_odd_ge hx₀ hBx n)

end ScalingOrbit

/-! ### Cusp Scaling Near $g$: Lemmas 4.3–4.4 and Theorem 1.4 -/

section CuspMinGoldenInv

private noncomputable def fibRatio (n : ℕ) : ℝ :=
  (Nat.fib (2 * n + 1) : ℝ) / (Nat.fib (2 * n + 2) : ℝ)

private lemma fibRatio_sub_goldenInv (n : ℕ) :
    fibRatio n - goldenInv = goldenInv ^ (2 * n + 2) / (Nat.fib (2 * n + 2) : ℝ) := by
  have hfn_pos : (0 : ℝ) < Nat.fib (2 * n + 2) := Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  have h := Real.fib_succ_sub_goldenRatio_mul_fib (2 * n + 1)
  rw [← goldenVal_eq_goldenRatio, real_goldenConj_eq_neg_goldenInv, neg_pow,
    Odd.neg_one_pow ⟨n, rfl⟩] at h
  rw [fibRatio, div_sub' hfn_pos.ne', show (Nat.fib (2 * n + 1) : ℝ) -
      (Nat.fib (2 * n + 2) : ℝ) * goldenInv = goldenInv ^ (2 * n + 2) by
    linear_combination -goldenInv * h - (Nat.fib (2 * n + 1) : ℝ) * goldenInv_mul_goldenVal]

private lemma fibRatio_sub_goldenInv_le (n : ℕ) :
    fibRatio n - goldenInv ≤ goldenInv ^ (4 * n + 2) := by
  rw [fibRatio_sub_goldenInv]
  have hf_ge : goldenVal ^ (2 * n) ≤ (Nat.fib (2 * n + 2) : ℝ) := by
    have hbin := fib_two_mul_binet (n + 1); rw [show 2 * (n + 1) = 2 * n + 2 by omega] at hbin
    rw [hbin, le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have h1g : goldenVal ^ 2 - goldenInv ^ 2 = Real.sqrt 5 := by
      rw [goldenVal_sq, goldenInv_sq]; linarith [goldenInv_add_goldenVal]
    have hpow_le : goldenInv ^ (4 * n + 2) ≤ goldenInv ^ 2 :=
      pow_le_pow_of_le_one goldenInv_pos.le goldenInv_lt_one.le (by omega)
    have hmul : goldenVal ^ (2 * n) * Real.sqrt 5 ≤
        goldenVal ^ (2 * n) * (goldenVal ^ 2 - goldenInv ^ (4 * n + 2)) := by
      nlinarith [pow_nonneg goldenVal_pos.le (2 * n)]
    linear_combination hmul - goldenInv ^ (2 * n + 2) * goldenInv_pow_mul_goldenVal_pow (2 * n)
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega)))]
  have hpow : goldenInv ^ (2 * n + 2) = goldenInv ^ (4 * n + 2) * goldenVal ^ (2 * n) := by
    linear_combination goldenInv ^ (2 * n + 2) * (goldenInv_pow_mul_goldenVal_pow (2 * n)).symm
  nlinarith [pow_nonneg goldenInv_pos.le (4 * n + 2)]

private lemma exists_phiOrbit_of_mem_fibRatio {m : ℕ} {x : ℝ}
    (hx_gt : fibRatio (m + 1) < x) (hx_lt : x < fibRatio m) :
    ∃ x₀ ∈ Ioo (0 : ℝ) (1 / 2), phiOrbit x₀ (2 * m + 1) = x := by
  let num : ℝ := (Nat.fib (2 * m + 1) : ℝ) - x * (Nat.fib (2 * m + 2) : ℝ)
  let den : ℝ := x * (Nat.fib (2 * m + 1) : ℝ) - (Nat.fib (2 * m) : ℝ)
  have hf2_pos : (0 : ℝ) < Nat.fib (2 * m + 2) := Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  have hf4_pos : (0 : ℝ) < Nat.fib (2 * m + 4) := Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  have hnum_pos : 0 < num := by rw [fibRatio, lt_div_iff₀ hf2_pos] at hx_lt; dsimp [num]; linarith
  have hf2 : (Nat.fib (2 * m + 2) : ℝ) = (Nat.fib (2 * m) : ℝ) + (Nat.fib (2 * m + 1) : ℝ) :=
    by exact_mod_cast Nat.fib_add_two (n := 2 * m)
  have hf3 : (Nat.fib (2 * m + 3) : ℝ) = (Nat.fib (2 * m + 1) : ℝ) + (Nat.fib (2 * m + 2) : ℝ) :=
    by exact_mod_cast Nat.fib_add_two (n := 2 * m + 1)
  have hf4 : (Nat.fib (2 * m + 4) : ℝ) = (Nat.fib (2 * m + 2) : ℝ) + (Nat.fib (2 * m + 3) : ℝ) :=
    by exact_mod_cast Nat.fib_add_two (n := 2 * m + 2)
  have h2num_lt : 2 * num < den := by
    rw [fibRatio, show 2 * (m + 1) + 1 = 2 * m + 3 by omega,
      show 2 * (m + 1) + 2 = 2 * m + 4 by omega, div_lt_iff₀ hf4_pos] at hx_gt
    have hx4 : x * (Nat.fib (2 * m + 4) : ℝ) =
        x * (2 * (Nat.fib (2 * m + 2) : ℝ) + (Nat.fib (2 * m + 1) : ℝ)) := by rw [hf4, hf3]; ring
    have h3e : (Nat.fib (2 * m + 3) : ℝ) =
        2 * (Nat.fib (2 * m + 1) : ℝ) + (Nat.fib (2 * m) : ℝ) := by rw [hf3, hf2]; ring
    dsimp [num, den]; linarith
  have hden_pos : 0 < den := by linarith
  refine ⟨num / den, ⟨div_pos hnum_pos hden_pos, (div_lt_iff₀ hden_pos).mpr (by linarith)⟩, ?_⟩
  rw [phiOrbit_eq_fib (num / den) (div_nonneg hnum_pos.le hden_pos.le) (by omega),
    Nat.add_sub_cancel]
  have hden2 : (Nat.fib (2 * m + 2) : ℝ) + num / den * (Nat.fib (2 * m + 1) : ℝ) ≠ 0 := by
    have := div_nonneg hnum_pos.le hden_pos.le; positivity
  rw [div_eq_iff hden2]; field_simp [hden_pos.ne']; dsimp [num, den]; ring

/-- **Lemma 4.3**: cusp lower bound on $(g, 1)$. -/
theorem brjuno_sub_goldenInv_ge_of_gt {x : ℝ} (hx_gt : goldenInv < x) (hx_lt : x < 1)
    (hBx : brjunoFun 1 x ≠ ⊤) :
    (scalingSigma * phiStepMinExcess / goldenVal) * Real.sqrt (x - goldenInv) ≤
      (brjunoFun 1 x).toReal - (brjunoFun 1 goldenInv).toReal := by
  have hx_irr : Irrational x := by_contra fun hni ↦ hBx (brjunoFun_of_not_irrational hni)
  have hex_N : ∃ N : ℕ, fibRatio N < x := by
    have hpow : Tendsto (fun n : ℕ ↦ goldenInv ^ (4 * n + 2)) atTop (nhds 0) := by
      have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg goldenInv_pos.le 4)
        (pow_lt_one₀ goldenInv_pos.le goldenInv_lt_one (by norm_num))
      simpa only [pow_add, pow_mul, zero_mul] using ht.mul_const (goldenInv ^ 2)
    obtain ⟨N, hN⟩ := (hpow.eventually (eventually_lt_nhds (sub_pos.mpr hx_gt))).exists
    exact ⟨N, by linarith [fibRatio_sub_goldenInv_le N]⟩
  classical
  let n : ℕ := Nat.find hex_N; have hn_lt : fibRatio n < x := Nat.find_spec hex_N
  have hn_pos : 0 < n := by
    by_contra h0; have hr0 : fibRatio 0 = 1 := by simp [fibRatio]
    rw [show n = 0 by omega, hr0] at hn_lt; linarith
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hn_pos
  have hm_ge : x ≤ fibRatio m := not_lt.mp (Nat.find_min hex_N (by omega))
  have hm_ne : x ≠ fibRatio m := fun h ↦ absurd hx_irr (by
    rw [h, fibRatio, show ((Nat.fib (2 * m + 1) : ℝ) / (Nat.fib (2 * m + 2) : ℝ)) =
      (((Nat.fib (2 * m + 1) : ℚ) / (Nat.fib (2 * m + 2) : ℚ) : ℚ) : ℝ) by push_cast; rfl]
    exact Rat.not_irrational _)
  obtain ⟨x₀, hx₀, hx_orb⟩ :=
    exists_phiOrbit_of_mem_fibRatio (by rwa [← hm]) (lt_of_le_of_ne hm_ge hm_ne)
  have hBx₀ : brjunoFun 1 x₀ ≠ ⊤ := by
    have hback : ∀ k : ℕ, brjunoFun 1 (phiOrbit x₀ k) ≠ ⊤ → brjunoFun 1 x₀ ≠ ⊤ := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        intro hk1; apply ih; rw [phiOrbit_succ] at hk1
        exact (one_step_phi_ineq_local (phiOrbit_pos hx₀.1 k)
          (phiOrbit_lt_one hx₀.1 (hx₀.2.trans (by norm_num)) k) hk1).1
    exact hback (2 * m + 1) (by rwa [hx_orb])
  have hodd := brjuno_phiOrbit_odd_ge_const hx₀ hBx₀ m; rw [hx_orb] at hodd
  have hsqrt_le : Real.sqrt (x - goldenInv) ≤ goldenVal * goldenInv ^ (2 * m) := by
    have hdiff : x - goldenInv ≤ (goldenInv ^ (2 * m + 1)) ^ 2 := by
      have := fibRatio_sub_goldenInv_le m
      rw [show (goldenInv ^ (2 * m + 1)) ^ 2 = goldenInv ^ (4 * m + 2) by ring]; linarith
    exact (Real.sqrt_le_iff.mpr ⟨pow_nonneg goldenInv_pos.le _, hdiff⟩).trans (by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right goldenInv_lt_goldenVal.le (pow_nonneg goldenInv_pos.le _))
  have hdiv : Real.sqrt (x - goldenInv) / goldenVal ≤ goldenInv ^ (2 * m) :=
    (div_le_iff₀ goldenVal_pos).mpr (by linarith [mul_comm goldenVal (goldenInv ^ (2 * m))])
  calc (scalingSigma * phiStepMinExcess / goldenVal) * Real.sqrt (x - goldenInv)
      = scalingSigma * phiStepMinExcess * (Real.sqrt (x - goldenInv) / goldenVal) := by ring
    _ ≤ scalingSigma * phiStepMinExcess * goldenInv ^ (2 * m) := by
        gcongr; exact mul_nonneg scalingSigma_pos.le phiStepMinExcess_pos.le
    _ ≤ (brjunoFun 1 x).toReal - (brjunoFun 1 goldenInv).toReal := hodd

/-- **Lemma 4.4**: cusp lower bound on $(1/2, g)$. -/
theorem brjuno_sub_goldenInv_ge_of_mem_Ioo_half_goldenInv {x : ℝ} (hx_gt : 1 / 2 < x)
    (hx_lt : x < goldenInv) (hBx : brjunoFun 1 x ≠ ⊤) :
    (scalingSigma * phiStepMinExcess / 2) * Real.sqrt (goldenInv - x) ≤
      (brjunoFun 1 x).toReal - (brjunoFun 1 goldenInv).toReal := by
  let t : ℝ := x⁻¹ - 1; have hx0 : 0 < x := by linarith
  have ht_gt : goldenInv < t := by
    have h1 : goldenVal < x⁻¹ := by
      rw [goldenVal_eq_inv_goldenInv]; exact inv_strictAnti₀ hx0 hx_lt
    dsimp [t]; linarith [goldenVal_eq_one_add_goldenInv]
  have ht_lt : t < 1 := by
    have h1 : x⁻¹ < 2 := by rw [inv_lt_comm₀ hx0 (by norm_num)]; linarith
    dsimp [t]; linarith
  have hx_eq : phiStep t = x := by rw [phiStep_def]; dsimp [t]; rw [add_sub_cancel, inv_inv]
  rw [← hx_eq] at hBx
  obtain ⟨hBt_ne, h1⟩ := one_step_phi_ineq_local (goldenInv_pos.trans ht_gt) ht_lt hBx
  rw [hx_eq] at h1
  have hl_pos : 0 < goldenInv⁻¹ - (brjunoFun 1 goldenInv).toReal := by
    rw [← goldenVal_eq_inv_goldenInv]
    linarith [goldenVal_bounds.1, brjuno_goldenInv_toReal_bounds.2]
  have h1' : x * ((brjunoFun 1 t).toReal - (brjunoFun 1 goldenInv).toReal) ≤
      (brjunoFun 1 x).toReal - (brjunoFun 1 goldenInv).toReal := by nlinarith
  have hlem8 := brjuno_sub_goldenInv_ge_of_gt ht_gt ht_lt hBt_ne
  have h1t_pos : 0 < 1 + t := by linarith [goldenInv_pos.trans ht_gt]
  have hxt : x = (1 + t)⁻¹ := by rw [← hx_eq, phiStep_def]
  let s := Real.sqrt (goldenVal * (1 + t))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos goldenVal_pos h1t_pos)
  have hs_lt : s < 2 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (mul_nonneg goldenVal_pos.le h1t_pos.le)
      (by nlinarith [goldenVal_lt_two, ht_lt])
  have hsq_s : s ^ 2 = goldenVal * (1 + t) :=
    Real.sq_sqrt (mul_nonneg goldenVal_pos.le h1t_pos.le)
  have hdiff_id : t - goldenInv = goldenVal * (1 + t) * (goldenInv - x) := by
    rw [hxt, show goldenInv = goldenVal⁻¹ by rw [goldenVal_eq_inv_goldenInv, inv_inv]]
    field_simp [goldenVal_pos.ne', h1t_pos.ne']
    rw [goldenVal_eq_one_add_goldenInv]; linear_combination goldenInv_sq
  have halg : x * ((scalingSigma * phiStepMinExcess / goldenVal) * Real.sqrt (t - goldenInv)) =
      (scalingSigma * phiStepMinExcess / s) * Real.sqrt (goldenInv - x) := by
    have hs_eq : x * (s / goldenVal) = s⁻¹ := by
      rw [hxt]
      field_simp [hs_pos.ne', h1t_pos.ne', goldenVal_pos.ne']
      linear_combination hsq_s
    calc x * ((scalingSigma * phiStepMinExcess / goldenVal) * Real.sqrt (t - goldenInv))
        = (x * (s / goldenVal)) *
            (scalingSigma * phiStepMinExcess * Real.sqrt (goldenInv - x)) := by
          rw [hdiff_id, Real.sqrt_mul (mul_nonneg goldenVal_pos.le h1t_pos.le)]
          change x * ((scalingSigma * phiStepMinExcess / goldenVal) *
            (s * Real.sqrt (goldenInv - x))) = _
          ring
      _ = (scalingSigma * phiStepMinExcess / s) * Real.sqrt (goldenInv - x) := by
          rw [hs_eq]; ring
  have hconst : scalingSigma * phiStepMinExcess / 2 ≤ scalingSigma * phiStepMinExcess / s := by
    gcongr; exact mul_nonneg scalingSigma_pos.le phiStepMinExcess_pos.le
  have hstep_t := mul_le_mul_of_nonneg_right hconst (Real.sqrt_nonneg (goldenInv - x))
  rw [← halg] at hstep_t
  exact hstep_t.trans ((mul_le_mul_of_nonneg_left hlem8 hx0.le).trans h1')

/-- **Theorem 1.4**: $B_1$ has a cusp-like global minimum at $g$:
there exists $c > 0$ such that $B_1(g) + c |x - g|^{1/2} \le B_1(x)$ for all $x \in (0, 1)$. -/
theorem brjunoFun_one_cusp_min_goldenInv :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Ioo (0 : ℝ) 1,
      brjunoFun 1 goldenInv + ENNReal.ofReal (c * Real.sqrt |x - goldenInv|) ≤ brjunoFun 1 x := by
  have hc_pos : 0 < scalingSigma * phiStepMinExcess / 2 :=
    div_pos (mul_pos scalingSigma_pos phiStepMinExcess_pos) (by norm_num)
  refine ⟨scalingSigma * phiStepMinExcess / 2, hc_pos, fun x hx ↦ ?_⟩
  by_cases htop : brjunoFun 1 x = ⊤; · rw [htop]; exact le_top
  have hreal : (scalingSigma * phiStepMinExcess / 2) * Real.sqrt |x - goldenInv| ≤
      (brjunoFun 1 x).toReal - (brjunoFun 1 goldenInv).toReal := by
    rcases lt_trichotomy x goldenInv with hlt | rfl | hgt
    · rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
      rcases lt_trichotomy x (1 / 2) with hx_half | rfl | hx_gt_half
      · have hlow := toReal_brjuno_one_ge_lower_on_half ⟨hx.1, hx_half⟩ htop
        have hsqrt_le : Real.sqrt (goldenInv - x) ≤ 1 :=
          Real.sqrt_le_one.mpr (by linarith [hx.1, goldenInv_lt_one])
        have hsig_lt : scalingSigma < 0.9 := by
          rw [scalingSigma_def]
          nlinarith [goldenInv_bounds.2, goldenInv_pos, sqrt_five_bounds.2]
        have hc_lt : scalingSigma * phiStepMinExcess / 2 < 0.05 := by
          rw [phiStepMinExcess_def]; linarith
        nlinarith [Real.sqrt_nonneg (goldenInv - x), brjuno_goldenInv_toReal_bounds.2]
      · exfalso; apply htop
        rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num, brjunoFun_rat]
      · exact brjuno_sub_goldenInv_ge_of_mem_Ioo_half_goldenInv hx_gt_half hlt htop
    · simp
    · rw [abs_of_pos (sub_pos.mpr hgt)]
      have hconst := div_le_div_of_nonneg_left
        (mul_nonneg scalingSigma_pos.le phiStepMinExcess_pos.le) goldenVal_pos goldenVal_lt_two.le
      exact (mul_le_mul_of_nonneg_right hconst (Real.sqrt_nonneg _)).trans
        (brjuno_sub_goldenInv_ge_of_gt hgt hx.2 htop)
  have hg_ne : brjunoFun 1 goldenInv ≠ ⊤ := by
    rw [brjunoFun_one_goldenInv]; exact ENNReal.ofReal_ne_top
  exact ofReal_add_le_of_toReal hg_ne htop (mul_nonneg hc_pos.le (Real.sqrt_nonneg _))
    (by linarith)

end CuspMinGoldenInv

end Papers.arxiv_2401_17679
