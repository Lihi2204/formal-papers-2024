module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. S. Dowker, "Casimir energy of hyperbolic
   elements", arXiv:2402.04107 (v1), https://arxiv.org/abs/2402.04107. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Papers.arxiv_2402_04107.AsymptoticSeries

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Divergent `m = 0` Summand: Smoothness and All-Orders Derivative Decay

This module formalizes the divergent `m = 0` asymptotic summand from Sections 5–6 of J. S. Dowker,
*"Casimir energy of hyperbolic elements"*, `arXiv:2402.04107v1`, under standard Lean axioms:

1. **Divergent `m = 0` summand (`(divsum)`)**: `divSummand σ x = L(x)^(1 - σ) *
   Li_σ((x log x)^{-1/2})`, its series expansion for `2 ≤ x` (via `polylog_ofReal_re_eq_tsum`),
   positivity, exact agreement with `asymptoticPolylogTerm` and `polylogPathTerm` at
   `s = (1 - σ) / 2`, `m = 0`, and divergence of `∑' j, divSummand σ (j + J + 1)`.
2. **Smoothness and all-orders derivative decay**: `ContDiffOn ℝ ∞ (divSummand σ)
   (Set.Ioi (Real.exp 1))`, all-orders decay bounds `|iteratedDeriv k (divSummand σ) x| ≤
   C * x ^ (-1/4 - k)` (and the sharp `C * x ^ (-1/2 - k)` bound when `1 ≤ σ`), vanishing at
   `∞`, and integrability of every positive-order derivative on `(a, ∞)` (`3 ≤ a`).
-/

public section

namespace Papers.arxiv_2402_04107

open Filter MeasureTheory Set Topology
open scoped ContDiff

/-! ### 1. Divergent `m = 0` Summand -/

/-- Divergent `m = 0` asymptotic summand `f(x) = L(x)^(1 - σ) Re(Li_σ((x log x)^(-1/2)))`
from Sections 5–6 of Dowker (`(divsum)`). -/
noncomputable def divSummand (σ x : ℝ) : ℝ :=
  asymptoticLength x ^ (1 - σ) *
    (Complex.polylog (σ : ℂ) ((1 / Real.sqrt (x * Real.log x) : ℝ) : ℂ)).re

/-- Unapplied definitional equality for `divSummand`. -/
theorem divSummand_def :
    divSummand = fun σ x : ℝ ↦
      asymptoticLength x ^ (1 - σ) *
        (Complex.polylog (σ : ℂ) ((1 / Real.sqrt (x * Real.log x) : ℝ) : ℂ)).re := by
  ext σ x
  rw [divSummand]

/-- Pointwise evaluation of `divSummand`. -/
@[simp]
theorem divSummand_apply (σ x : ℝ) :
    divSummand σ x =
      asymptoticLength x ^ (1 - σ) *
        (Complex.polylog (σ : ℂ) ((1 / Real.sqrt (x * Real.log x) : ℝ) : ℂ)).re := by
  rw [divSummand]

private lemma polylog_ofReal_eq_ofReal_tsum (σ w : ℝ) :
    Complex.polylog (σ : ℂ) (w : ℂ) =
      ((∑' n : ℕ, w ^ (n + 1) / (n + 1 : ℝ) ^ σ : ℝ) : ℂ) := by
  rw [Complex.polylog_def]
  have hterm : ∀ n : ℕ, (w : ℂ) ^ (n + 1) / ((n + 1 : ℂ) ^ (σ : ℂ)) =
      ((w ^ (n + 1) / (n + 1 : ℝ) ^ σ : ℝ) : ℂ) := by
    intro n
    have hn : (0 : ℝ) ≤ (n + 1 : ℝ) := by positivity
    rw [show ((n + 1 : ℂ)) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_pow, ← Complex.ofReal_cpow hn, Complex.ofReal_div]
  simp_rw [hterm]
  exact (Complex.ofReal_tsum _).symm

private lemma polylog_ofReal_eq_re (σ w : ℝ) :
    Complex.polylog (σ : ℂ) (w : ℂ) = ((Complex.polylog (σ : ℂ) (w : ℂ)).re : ℂ) := by
  rw [polylog_ofReal_eq_ofReal_tsum σ w, Complex.ofReal_re]

/-- Summability of the real polylogarithm Dirichlet/power series for `|w| < 1`. -/
theorem summable_real_polylog_term (σ : ℝ) {w : ℝ} (hw : |w| < 1) :
    Summable fun n : ℕ ↦ w ^ (n + 1) / (n + 1 : ℝ) ^ σ := by
  have hw_norm : ‖(w : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hw
  have hre := Complex.reCLM.summable (Complex.summable_polylog_term (σ : ℂ) hw_norm)
  refine hre.congr fun n ↦ ?_
  have hn : (0 : ℝ) ≤ (n + 1 : ℝ) := by positivity
  rw [show ((n + 1 : ℂ)) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_pow, ← Complex.ofReal_cpow hn, ← Complex.ofReal_div]
  rfl

/-- Real-part series representation of `Complex.polylog (σ : ℂ) (w : ℂ)`. -/
theorem polylog_ofReal_re_eq_tsum (σ w : ℝ) :
    (Complex.polylog (σ : ℂ) (w : ℂ)).re = ∑' n : ℕ, w ^ (n + 1) / (n + 1 : ℝ) ^ σ := by
  rw [Complex.polylog_def]
  have hterm : ∀ n : ℕ, (w : ℂ) ^ (n + 1) / ((n + 1 : ℂ) ^ (σ : ℂ)) =
      ((w ^ (n + 1) / (n + 1 : ℝ) ^ σ : ℝ) : ℂ) := by
    intro n
    have hn : (0 : ℝ) ≤ (n + 1 : ℝ) := by positivity
    rw [show ((n + 1 : ℂ)) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_pow, ← Complex.ofReal_cpow hn, Complex.ofReal_div]
  simp_rw [hterm]
  rw [← Complex.ofReal_tsum, Complex.ofReal_re]

/-- For `2 ≤ x`, `1 / √(x log x) < 1`. -/
theorem one_div_sqrt_mul_log_lt_one {x : ℝ} (hx : 2 ≤ x) :
    1 / Real.sqrt (x * Real.log x) < 1 := by
  have h1 : 1 < x * Real.log x := one_lt_mul_log hx
  have hsqrt : 1 < Real.sqrt (x * Real.log x) :=
    (Real.lt_sqrt (by norm_num)).mpr (by simpa using h1)
  exact div_lt_one (by linarith) |>.mpr hsqrt

/-- Series expansion of `divSummand σ x` for `2 ≤ x`. -/
theorem divSummand_eq_tsum (σ : ℝ) {x : ℝ} (hx : 2 ≤ x) :
    divSummand σ x =
      ∑' n : ℕ, asymptoticLength x ^ (1 - σ) *
        ((1 / Real.sqrt (x * Real.log x)) ^ (n + 1) / (n + 1 : ℝ) ^ σ) := by
  have hw0 : 0 ≤ 1 / Real.sqrt (x * Real.log x) := by positivity
  have hw1 : |1 / Real.sqrt (x * Real.log x)| < 1 := by
    rw [abs_of_nonneg hw0]
    exact one_div_sqrt_mul_log_lt_one hx
  rw [divSummand_apply, polylog_ofReal_re_eq_tsum,
    (summable_real_polylog_term σ hw1).tsum_mul_left (asymptoticLength x ^ (1 - σ))]

/-- `divSummand σ x` is strictly positive for every `σ : ℝ` and `2 ≤ x`. -/
theorem divSummand_pos (σ : ℝ) {x : ℝ} (hx : 2 ≤ x) : 0 < divSummand σ x := by
  have hL : 0 < asymptoticLength x := asymptoticLength_pos hx
  have hprod : 0 < x * Real.log x := lt_trans zero_lt_one (one_lt_mul_log hx)
  have hw0 : 0 < 1 / Real.sqrt (x * Real.log x) := div_pos one_pos (Real.sqrt_pos.mpr hprod)
  have hw1 : |1 / Real.sqrt (x * Real.log x)| < 1 := by
    rw [abs_of_pos hw0]
    exact one_div_sqrt_mul_log_lt_one hx
  have hsum := summable_real_polylog_term σ hw1
  have hli : 0 < (Complex.polylog (σ : ℂ) ((1 / Real.sqrt (x * Real.log x) : ℝ) : ℂ)).re := by
    rw [polylog_ofReal_re_eq_tsum]
    exact hsum.tsum_pos (fun _ ↦ by positivity) 0 (by positivity)
  exact mul_pos (Real.rpow_pos_of_pos hL _) hli

/-- Agreement between `divSummand σ j` and `asymptoticPolylogTerm ((1 - σ) / 2) 0 j` for
integers `2 ≤ j`. -/
theorem ofReal_divSummand_eq_asymptoticPolylogTerm (σ : ℝ) {j : ℕ} (hj : 2 ≤ j) :
    ((divSummand σ (j : ℝ) : ℝ) : ℂ) =
      asymptoticPolylogTerm (((1 - σ) / 2 : ℝ) : ℂ) 0 j := by
  have hj_real : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hL : 0 < asymptoticLength (j : ℝ) := asymptoticLength_pos hj_real
  have hpow : (2 : ℂ) * (((1 - σ) / 2 : ℝ) : ℂ) = ((1 - σ : ℝ) : ℂ) := by
    push_cast; ring
  have hord : (1 : ℂ) - 2 * (((1 - σ) / 2 : ℝ) : ℂ) = (σ : ℂ) := by
    push_cast; ring
  have hsqrt : ((j : ℝ) * Real.log (j : ℝ)) ^ (((0 : ℕ) : ℝ) + 1 / 2) =
      Real.sqrt ((j : ℝ) * Real.log (j : ℝ)) := by
    rw [Nat.cast_zero, zero_add, Real.sqrt_eq_rpow]
  rw [asymptoticPolylogTerm_apply, hord, hpow, hsqrt, ← Complex.ofReal_cpow hL.le,
    polylog_ofReal_eq_re, ← Complex.ofReal_mul, ← divSummand_apply]

/-- Agreement between `divSummand σ j` and `polylogPathTerm ((1 - σ) / 2) (L j) 0` for
integers `2 ≤ j`. -/
theorem ofReal_divSummand_eq_polylogPathTerm (σ : ℝ) {j : ℕ} (hj : 2 ≤ j) :
    ((divSummand σ (j : ℝ) : ℝ) : ℂ) =
      polylogPathTerm (((1 - σ) / 2 : ℝ) : ℂ) (asymptoticLength (j : ℝ)) 0 := by
  rw [polylogPathTerm_asymptoticLength_eq _ 0 hj, ofReal_divSummand_eq_asymptoticPolylogTerm σ hj]

/-- For every `σ : ℝ` and cutoff `J : ℕ`, the shifted tail `k ↦ divSummand σ (k + J + 1)`
diverges. -/
theorem not_summable_divSummand (σ : ℝ) (J : ℕ) :
    ¬ Summable fun k : ℕ ↦ divSummand σ ((k + J + 1 : ℕ) : ℝ) := by
  intro hsum
  have hshift : Summable fun k : ℕ ↦ divSummand σ ((k + (J + 1) + 1 : ℕ) : ℝ) := by
    have h := (summable_nat_add_iff 1).mpr hsum
    refine h.congr fun k ↦ ?_
    congr 1
    push_cast
    ring
  have hcomplex : Summable fun k : ℕ ↦
      ((divSummand σ ((k + (J + 1) + 1 : ℕ) : ℝ) : ℝ) : ℂ) :=
    Complex.ofRealCLM.summable hshift
  have hasym : Summable fun k : ℕ ↦
      asymptoticPolylogTerm (((1 - σ) / 2 : ℝ) : ℂ) 0 (k + (J + 1) + 1) := by
    refine hcomplex.congr fun k ↦ ?_
    exact ofReal_divSummand_eq_asymptoticPolylogTerm σ (by omega)
  exact not_summable_asymptoticPolylogTerm_zero ((1 - σ) / 2) (J + 1) hasym

/-! ### 2. Smoothness and All-Orders Derivative Decay of `divSummand` -/

private noncomputable def polylogRe (σ w : ℝ) : ℝ :=
  (Complex.polylog (σ : ℂ) (w : ℂ)).re

private lemma polylogRe_zero (σ : ℝ) : polylogRe σ 0 = 0 := by
  simp [polylogRe]

private lemma hasFPowerSeriesOnBall_polylogRe (σ : ℝ) :
    let c : ℕ → ℝ := fun n ↦ if n = 0 then 0 else (n : ℝ) ^ (-σ)
    HasFPowerSeriesOnBall (polylogRe σ) (FormalMultilinearSeries.ofScalars ℝ c) 0 1 := by
  intro c
  let p := FormalMultilinearSeries.ofScalars ℝ c
  have hrad : (1 : ENNReal) ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ p.le_radius_of_summable ?_
    have hr1 : (r : ℝ) < 1 := by exact_mod_cast hr
    have hsub : Summable fun n : ℕ ↦ ‖(r : ℝ) ^ (n + 1) / ((n + 1 : ℝ) ^ σ)‖ :=
      (summable_real_polylog_term σ (by simpa [abs_of_nonneg r.coe_nonneg] using hr1)).congr
        fun n ↦ (Real.norm_of_nonneg (by positivity)).symm
    refine (summable_nat_add_iff 1).mp (hsub.congr fun n ↦ ?_)
    rw [FormalMultilinearSeries.ofScalars_norm]
    simp [c, Real.rpow_neg (by positivity : (0 : ℝ) ≤ n + 1), div_eq_mul_inv, mul_comm]
  refine ⟨hrad, zero_lt_one, fun {y} hy ↦ ?_⟩
  have hy1 : |y| < 1 := by
    have hy_ball : y ∈ Metric.ball (0 : ℝ) 1 := by
      simpa only [show (1 : ENNReal) = ((1 : NNReal) : ENNReal) by rfl, Metric.eball_coe,
        NNReal.coe_one] using hy
    simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hy_ball
  have hhas : HasSum (fun n : ℕ ↦ p (n + 1) fun _ ↦ y) (polylogRe σ (0 + y)) := by
    rw [zero_add, polylogRe, polylog_ofReal_re_eq_tsum]
    refine (summable_real_polylog_term σ hy1).hasSum.congr_fun fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq]
    simp [c, Real.rpow_neg (by positivity : (0 : ℝ) ≤ n + 1), div_eq_mul_inv, mul_comm]
  have h0 : p 0 (fun _ ↦ y) = 0 := by rw [FormalMultilinearSeries.ofScalars_apply_eq]; simp [c]
  change HasSum (fun n : ℕ ↦ p n fun _ ↦ y) (polylogRe σ (0 + y))
  refine (hasSum_nat_add_iff' 1).mp ?_
  rw [Finset.sum_range_one, h0, sub_zero]
  exact hhas

private lemma contDiffOn_polylogRe (σ : ℝ) :
    ContDiffOn ℝ ∞ (polylogRe σ) (Metric.ball (0 : ℝ) 1) := by
  have hps := hasFPowerSeriesOnBall_polylogRe σ
  have han : AnalyticOnNhd ℝ (polylogRe σ) (Metric.ball (0 : ℝ) 1) := by
    simpa only [show (1 : ENNReal) = ((1 : NNReal) : ENNReal) by rfl, Metric.eball_coe,
      NNReal.coe_one] using hps.analyticOnNhd
  exact han.contDiffOn_of_completeSpace

private lemma contDiffOn_deriv_of_isOpen {f : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) : ContDiffOn ℝ ∞ (deriv f) s :=
  (hf.derivWithin hs.uniqueDiffOn (by simp)).congr fun _ hx ↦ (derivWithin_of_isOpen hs hx).symm

private lemma hasDerivAt_of_contDiffOn_isOpen {f : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) {x : ℝ} (hx : x ∈ s) : HasDerivAt f (deriv f x) x :=
  ((hf.differentiableOn (by simp) x hx).differentiableAt (hs.mem_nhds hx)).hasDerivAt

private def HasDecayOnUpTo (f : ℝ → ℝ) (α : ℝ) (n : ℕ) : Prop :=
  ContDiffOn ℝ ∞ f (Set.Ioi (Real.exp 1)) ∧
    ∀ k ≤ n, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 3 ≤ x → |iteratedDeriv k f x| ≤ C * x ^ (α - (k : ℝ))

private def HasDecayOn (f : ℝ → ℝ) (α : ℝ) : Prop :=
  ContDiffOn ℝ ∞ f (Set.Ioi (Real.exp 1)) ∧
    ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 3 ≤ x → |iteratedDeriv k f x| ≤ C * x ^ (α - (k : ℝ))

private lemma hasDecayOn_iff_forall (f : ℝ → ℝ) (α : ℝ) :
    HasDecayOn f α ↔ ∀ n : ℕ, HasDecayOnUpTo f α n :=
  ⟨fun hf _ ↦ ⟨hf.1, fun k _ ↦ hf.2 k⟩, fun h ↦ ⟨(h 0).1, fun k ↦ (h k).2 k le_rfl⟩⟩

private lemma exp_one_lt_three : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]

private lemma log_ge_one_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  have h := Real.log_lt_log (Real.exp_pos 1) (exp_one_lt_three.trans_le hx)
  rw [Real.log_exp] at h; exact h.le

private lemma asymptoticLength_ge_one_of_three_le {x : ℝ} (hx : 3 ≤ x) :
    1 ≤ asymptoticLength x := by
  have hlog2 : 0 ≤ Real.log (Real.log x) := Real.log_nonneg (log_ge_one_of_three_le hx)
  rw [asymptoticLength_apply]; linarith [log_ge_one_of_three_le hx]

private lemma asymptoticLength_pos_of_Ioi_exp {x : ℝ} (hx : x ∈ Set.Ioi (Real.exp 1)) :
    0 < asymptoticLength x :=
  asymptoticLength_pos_of_exp_one_lt hx

private lemma hasDecayOnUpTo_mono {f : ℝ → ℝ} {α β : ℝ} {n : ℕ} (hαβ : α ≤ β)
    (hf : HasDecayOnUpTo f α n) : HasDecayOnUpTo f β n := by
  refine ⟨hf.1, fun k hk ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := hf.2 k hk
  exact ⟨C, hC0, fun x hx ↦ (hC x hx).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) hC0)⟩

private lemma hasDecayOn_mono {f : ℝ → ℝ} {α β : ℝ} (hαβ : α ≤ β) (hf : HasDecayOn f α) :
    HasDecayOn f β :=
  (hasDecayOn_iff_forall f β).mpr fun n ↦
    hasDecayOnUpTo_mono hαβ ((hasDecayOn_iff_forall f α).mp hf n)

private lemma hasDecayOn_const (c : ℝ) : HasDecayOn (fun _ : ℝ ↦ c) 0 := by
  refine ⟨contDiffOn_const, fun k ↦ ⟨|c|, abs_nonneg c, fun x _ ↦ ?_⟩⟩
  cases k with
  | zero => simp
  | succ k =>
    rw [iteratedDeriv_succ', deriv_const']
    simp only [iteratedDeriv_fun_const_zero, abs_zero]
    positivity

private lemma hasDecayOn_add {f g : ℝ → ℝ} {α : ℝ}
    (hf : HasDecayOn f α) (hg : HasDecayOn g α) : HasDecayOn (f + g) α := by
  refine ⟨hf.1.add hg.1, fun k ↦ ?_⟩
  obtain ⟨C₁, hC₁0, hC₁⟩ := hf.2 k
  obtain ⟨C₂, hC₂0, hC₂⟩ := hg.2 k
  refine ⟨C₁ + C₂, add_nonneg hC₁0 hC₂0, fun x hx ↦ ?_⟩
  have hxm : x ∈ Set.Ioi (Real.exp 1) := exp_one_lt_three.trans_le hx
  rw [iteratedDeriv_add ((hf.1.of_le (by simp)).contDiffAt (isOpen_Ioi.mem_nhds hxm))
    ((hg.1.of_le (by simp)).contDiffAt (isOpen_Ioi.mem_nhds hxm))]
  exact (abs_add_le _ _).trans ((add_le_add (hC₁ x hx) (hC₂ x hx)).trans_eq (by ring))

private lemma hasDecayOnUpTo_const_mul (c : ℝ) {f : ℝ → ℝ} {α : ℝ} {n : ℕ}
    (hf : HasDecayOnUpTo f α n) : HasDecayOnUpTo (fun x ↦ c * f x) α n := by
  refine ⟨contDiffOn_const.mul hf.1, fun k hk ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := hf.2 k hk
  refine ⟨|c| * C, mul_nonneg (abs_nonneg c) hC0, fun x hx ↦ ?_⟩
  rw [iteratedDeriv_const_mul_field, abs_mul]
  exact (mul_le_mul_of_nonneg_left (hC x hx) (abs_nonneg c)).trans_eq (by ring)

private lemma hasDecayOnUpTo_mul {f g : ℝ → ℝ} {α β : ℝ} {n : ℕ}
    (hf : HasDecayOnUpTo f α n) (hg : HasDecayOnUpTo g β n) :
    HasDecayOnUpTo (fun x ↦ f x * g x) (α + β) n := by
  refine ⟨hf.1.mul hg.1, fun k hk ↦ ?_⟩
  classical
  choose C₁ hC₁0 hC₁ using fun i : {i // i ≤ k} ↦ hf.2 i.1 (i.2.trans hk)
  choose C₂ hC₂0 hC₂ using fun i : {i // i ≤ k} ↦ hg.2 i.1 (i.2.trans hk)
  let Ctot : ℝ := ∑ i ∈ Finset.range (k + 1),
    if hi : i ≤ k then (k.choose i : ℝ) * C₁ ⟨i, hi⟩ * C₂ ⟨k - i, Nat.sub_le k i⟩ else 0
  refine ⟨Ctot, Finset.sum_nonneg fun i _ ↦ ?_, fun x hx ↦ ?_⟩
  · split_ifs with hi
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC₁0 ⟨i, hi⟩))
        (hC₂0 ⟨k - i, Nat.sub_le k i⟩)
    · exact le_rfl
  · have hxm : x ∈ Set.Ioi (Real.exp 1) := exp_one_lt_three.trans_le hx
    rw [iteratedDeriv_fun_mul ((hf.1.of_le (by simp)).contDiffAt (isOpen_Ioi.mem_nhds hxm))
      ((hg.1.of_le (by simp)).contDiffAt (isOpen_Ioi.mem_nhds hxm))]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hnat : (i : ℝ) + ((k - i : ℕ) : ℝ) = (k : ℝ) := by norm_cast; omega
    have hC1_nn := hC₁0 ⟨i, hik⟩; have hC2_nn := hC₂0 ⟨k - i, Nat.sub_le k i⟩
    simp only [hik, ↓reduceDIte]
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    calc
      (k.choose i : ℝ) * |iteratedDeriv i f x| * |iteratedDeriv (k - i) g x|
          ≤ (k.choose i : ℝ) * (C₁ ⟨i, hik⟩ * x ^ (α - (i : ℝ))) *
              (C₂ ⟨k - i, Nat.sub_le k i⟩ * x ^ (β - ((k - i : ℕ) : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hC₁ ⟨i, hik⟩ x hx) (Nat.cast_nonneg _))
              (hC₂ ⟨k - i, Nat.sub_le k i⟩ x hx) (abs_nonneg _) (by positivity)
      _ = ((k.choose i : ℝ) * C₁ ⟨i, hik⟩ * C₂ ⟨k - i, Nat.sub_le k i⟩) *
            (x ^ (α - (i : ℝ)) * x ^ (β - ((k - i : ℕ) : ℝ))) := by ring
      _ = ((k.choose i : ℝ) * C₁ ⟨i, hik⟩ * C₂ ⟨k - i, Nat.sub_le k i⟩) *
            x ^ (α + β - (k : ℝ)) := by
          rw [← Real.rpow_add (by linarith)]; congr 2; linarith

private lemma hasDecayOn_mul {f g : ℝ → ℝ} {α β : ℝ}
    (hf : HasDecayOn f α) (hg : HasDecayOn g β) : HasDecayOn (fun x ↦ f x * g x) (α + β) :=
  (hasDecayOn_iff_forall _ _).mpr fun n ↦
    hasDecayOnUpTo_mul ((hasDecayOn_iff_forall f α).mp hf n)
      ((hasDecayOn_iff_forall g β).mp hg n)

private lemma hasDecayOn_deriv {f : ℝ → ℝ} {α : ℝ} (hf : HasDecayOn f α) :
    HasDecayOn (deriv f) (α - 1) := by
  refine ⟨contDiffOn_deriv_of_isOpen isOpen_Ioi hf.1, fun k ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := hf.2 (k + 1)
  refine ⟨C, hC0, fun x hx ↦ ?_⟩
  rw [← iteratedDeriv_succ', show α - 1 - (k : ℝ) = α - ((k + 1 : ℕ) : ℝ) by push_cast; ring]
  exact hC x hx

private lemma hasDecayOnUpTo_congr {f g : ℝ → ℝ} {α : ℝ} {n : ℕ}
    (h : Set.EqOn f g (Set.Ioi (Real.exp 1))) (hf : HasDecayOnUpTo f α n) :
    HasDecayOnUpTo g α n := by
  refine ⟨hf.1.congr h.symm, fun k hk ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := hf.2 k hk
  refine ⟨C, hC0, fun x hx ↦ ?_⟩
  rw [← h.iteratedDeriv_of_isOpen isOpen_Ioi k (exp_one_lt_three.trans_le hx)]
  exact hC x hx

private lemma hasDecayOn_congr {f g : ℝ → ℝ} {α : ℝ}
    (h : Set.EqOn f g (Set.Ioi (Real.exp 1))) (hf : HasDecayOn f α) : HasDecayOn g α :=
  (hasDecayOn_iff_forall g α).mpr fun n ↦
    hasDecayOnUpTo_congr h ((hasDecayOn_iff_forall f α).mp hf n)

private lemma hasDecayOn_rpow (α : ℝ) : HasDecayOn (fun x : ℝ ↦ x ^ α) α := by
  refine ⟨ContDiffOn.rpow_const_of_ne contDiffOn_id fun _ hx ↦
    (lt_trans (Real.exp_pos 1) hx).ne', fun k ↦ ?_⟩
  induction k generalizing α with
  | zero =>
    refine ⟨1, zero_le_one, fun x hx ↦ ?_⟩
    rw [iteratedDeriv_zero, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _),
      Nat.cast_zero, sub_zero, one_mul]
  | succ k ih =>
    obtain ⟨C, hC0, hC⟩ := ih (α - 1)
    refine ⟨|α| * C, mul_nonneg (abs_nonneg α) hC0, fun x hx ↦ ?_⟩
    have heq : Set.EqOn (deriv fun y : ℝ ↦ y ^ α) (fun y : ℝ ↦ α * y ^ (α - 1))
        (Set.Ioi (Real.exp 1)) := fun y hy ↦
      (Real.hasDerivAt_rpow_const (Or.inl (lt_trans (Real.exp_pos 1) hy).ne')).deriv
    rw [iteratedDeriv_succ',
      heq.iteratedDeriv_of_isOpen isOpen_Ioi k (exp_one_lt_three.trans_le hx),
      iteratedDeriv_const_mul_field, abs_mul,
      show α - ((k + 1 : ℕ) : ℝ) = (α - 1) - (k : ℝ) by push_cast; ring]
    exact (mul_le_mul_of_nonneg_left (hC x hx) (abs_nonneg _)).trans_eq (by ring)

private lemma hasDecayOnUpTo_rpow_comp {g : ℝ → ℝ}
    (hg_cd : ContDiffOn ℝ ∞ g (Set.Ioi (Real.exp 1)))
    (hg_pos : ∀ x ∈ Set.Ioi (Real.exp 1), 0 < g x) (hg' : HasDecayOn (deriv g) (-1))
    {α : ℝ} {P : ℝ → Prop} (hP_step : ∀ q, P q → P (q - 1))
    (hP_base : ∀ q, P q → HasDecayOnUpTo (fun x ↦ g x ^ q) α 0) :
    ∀ (n : ℕ) {q : ℝ}, P q → HasDecayOnUpTo (fun x ↦ g x ^ q) α n := by
  intro n
  induction n with
  | zero => exact fun {_} hq ↦ hP_base _ hq
  | succ n ih =>
    intro q hq
    refine ⟨hg_cd.rpow_const_of_ne fun x hx ↦ (hg_pos x hx).ne', fun k hk ↦ ?_⟩
    rcases hk.lt_or_eq with hk_lt | rfl
    · exact (ih hq).2 k (Nat.lt_succ_iff.mp hk_lt)
    · have hprod := hasDecayOnUpTo_const_mul q
        (hasDecayOnUpTo_mul (ih (hP_step q hq)) ((hasDecayOn_iff_forall _ _).mp hg' n))
      obtain ⟨C, hC0, hC⟩ := hprod.2 n le_rfl
      refine ⟨C, hC0, fun x hx ↦ ?_⟩
      have heq : Set.EqOn (deriv fun y : ℝ ↦ g y ^ q)
          (fun y : ℝ ↦ q * (g y ^ (q - 1) * deriv g y)) (Set.Ioi (Real.exp 1)) :=
        fun y hy ↦ by
          have hd : HasDerivAt (fun z : ℝ ↦ g z ^ q) (q * g y ^ (q - 1) * deriv g y) y :=
            (Real.hasDerivAt_rpow_const (p := q) (Or.inl (hg_pos y hy).ne')).comp y
              (hasDerivAt_of_contDiffOn_isOpen isOpen_Ioi hg_cd hy)
          rw [hd.deriv]; ring
      rw [iteratedDeriv_succ',
        heq.iteratedDeriv_of_isOpen isOpen_Ioi n (exp_one_lt_three.trans_le hx),
        show α - ((n + 1 : ℕ) : ℝ) = α + -1 - (n : ℝ) by push_cast; ring]
      exact hC x hx

private lemma hasDecayOn_log_rpow {p : ℝ} (hp : p ≤ 0) :
    HasDecayOn (fun x : ℝ ↦ (Real.log x) ^ p) 0 := by
  have hg_cd : ContDiffOn ℝ ∞ Real.log (Set.Ioi (Real.exp 1)) :=
    contDiffOn_id.log fun _ hx ↦ (lt_trans (Real.exp_pos 1) hx).ne'
  have hg_pos : ∀ x ∈ Set.Ioi (Real.exp 1), 0 < Real.log x := fun _ hx ↦
    Real.log_pos (lt_trans (by linarith [Real.exp_one_gt_d9]) hx)
  have hg' : HasDecayOn (deriv Real.log) (-1) := by
    refine hasDecayOn_congr (fun y hy ↦ ?_) (hasDecayOn_rpow (-1))
    rw [(Real.hasDerivAt_log (lt_trans (Real.exp_pos 1) hy).ne').deriv, Real.rpow_neg_one]
  refine (hasDecayOn_iff_forall _ _).mpr fun n ↦
    hasDecayOnUpTo_rpow_comp hg_cd hg_pos hg' (P := (· ≤ 0)) (fun _ hq ↦ by linarith)
      (fun q hq ↦ ⟨hg_cd.rpow_const_of_ne fun x hx ↦ (hg_pos x hx).ne', fun k hk ↦ ?_⟩) n hp
  obtain rfl : k = 0 := Nat.le_zero.mp hk
  refine ⟨1, zero_le_one, fun x hx ↦ ?_⟩
  simp only [iteratedDeriv_zero, Nat.cast_zero, sub_zero, Real.rpow_zero, one_mul]
  rw [abs_of_pos (Real.rpow_pos_of_pos (by linarith [log_ge_one_of_three_le hx]) _)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (log_ge_one_of_three_le hx) hq

/-- `asymptoticLength` is `C^∞` on `(exp 1, ∞)`. -/
theorem contDiffOn_asymptoticLength :
    ContDiffOn ℝ ∞ asymptoticLength (Set.Ioi (Real.exp 1)) := by
  have hcd : ContDiffOn ℝ ∞ (fun x : ℝ ↦ Real.log x + Real.log (Real.log x))
      (Set.Ioi (Real.exp 1)) :=
    (contDiffOn_id.log fun _ hx ↦ (lt_trans (Real.exp_pos 1) hx).ne').add
      ((contDiffOn_id.log fun _ hx ↦ (lt_trans (Real.exp_pos 1) hx).ne').log
        fun _ hx ↦ (Real.log_pos (lt_trans (by linarith [Real.exp_one_gt_d9]) hx)).ne')
  exact hcd.congr fun x _ ↦ asymptoticLength_apply x

private lemma hasDecayOn_asymptoticLength_deriv :
    HasDecayOn (deriv asymptoticLength) (-1) := by
  have heq : Set.EqOn (deriv asymptoticLength)
      (fun x : ℝ ↦ x ^ (-1 : ℝ) * (1 + (Real.log x) ^ (-1 : ℝ))) (Set.Ioi (Real.exp 1)) := by
    intro x hx
    have hx0 : x ≠ 0 := (lt_trans (Real.exp_pos 1) hx).ne'
    have hlog0 : Real.log x ≠ 0 :=
      (Real.log_pos (lt_trans (by linarith [Real.exp_one_gt_d9]) hx)).ne'
    have hdL : HasDerivAt asymptoticLength (x⁻¹ + (Real.log x)⁻¹ * x⁻¹) x := by
      simpa [asymptoticLength_def] using (Real.hasDerivAt_log hx0).fun_add
        ((Real.hasDerivAt_log hlog0).comp x (Real.hasDerivAt_log hx0))
    dsimp only; rw [hdL.deriv, ← Real.rpow_neg_one, ← Real.rpow_neg_one]; ring
  have hmul := hasDecayOn_mul (hasDecayOn_rpow (-1))
    (hasDecayOn_add (hasDecayOn_const 1) (hasDecayOn_log_rpow (p := -1) (by norm_num)))
  rw [add_zero] at hmul
  exact hasDecayOn_congr heq.symm hmul

private lemma hasDecayOn_asymptoticLength_rpow_nonpos {p : ℝ} (hp : p ≤ 0) :
    HasDecayOn (fun x : ℝ ↦ asymptoticLength x ^ p) 0 := by
  have hcd := contDiffOn_asymptoticLength
  refine (hasDecayOn_iff_forall _ _).mpr fun n ↦
    hasDecayOnUpTo_rpow_comp hcd (fun _ hx ↦ asymptoticLength_pos_of_Ioi_exp hx)
      hasDecayOn_asymptoticLength_deriv (P := (· ≤ 0)) (fun _ hq ↦ by linarith)
      (fun q hq ↦ ⟨hcd.rpow_const_of_ne fun _ hx ↦ (asymptoticLength_pos_of_Ioi_exp hx).ne',
        fun k hk ↦ ?_⟩) n hp
  obtain rfl : k = 0 := Nat.le_zero.mp hk
  refine ⟨1, zero_le_one, fun x hx ↦ ?_⟩
  simp only [iteratedDeriv_zero, Nat.cast_zero, sub_zero, Real.rpow_zero, one_mul]
  rw [abs_of_pos (Real.rpow_pos_of_pos (by linarith [asymptoticLength_ge_one_of_three_le hx]) _)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (asymptoticLength_ge_one_of_three_le hx) hq

private lemma hasDecayOn_asymptoticLength_rpow (p : ℝ) :
    HasDecayOn (fun x : ℝ ↦ asymptoticLength x ^ p) (1 / 4) := by
  have hcd := contDiffOn_asymptoticLength
  refine (hasDecayOn_iff_forall _ _).mpr fun n ↦
    hasDecayOnUpTo_rpow_comp hcd (fun _ hx ↦ asymptoticLength_pos_of_Ioi_exp hx)
      hasDecayOn_asymptoticLength_deriv (P := fun _ ↦ True) (fun _ _ ↦ trivial)
      (fun q _ ↦ ⟨hcd.rpow_const_of_ne fun _ hx ↦ (asymptoticLength_pos_of_Ioi_exp hx).ne',
        fun k hk ↦ ?_⟩) n trivial
  obtain rfl : k = 0 := Nat.le_zero.mp hk
  by_cases hq : q ≤ 0
  · exact (hasDecayOnUpTo_mono (by norm_num : (0 : ℝ) ≤ 1 / 4)
      ((hasDecayOn_iff_forall _ _).mp (hasDecayOn_asymptoticLength_rpow_nonpos hq) 0)).2 0 le_rfl
  · push Not at hq
    obtain ⟨R, hR⟩ := eventually_atTop.mp
      ((isLittleO_log_rpow_rpow_atTop q (by norm_num : (0 : ℝ) < 1 / 4)).bound zero_lt_one)
    let R' : ℝ := max R 3
    have hnum : ContinuousOn (fun x : ℝ ↦ asymptoticLength x ^ q) (Set.Icc 3 R') :=
      (hcd.rpow_const_of_ne fun _ hx ↦
          (asymptoticLength_pos_of_Ioi_exp hx).ne').continuousOn.mono
        fun _ hx ↦ exp_one_lt_three.trans_le hx.1
    have hden : ContinuousOn (fun x : ℝ ↦ x ^ (1 / 4 : ℝ)) (Set.Icc 3 R') :=
      continuousOn_id.rpow_const fun _ hx ↦ Or.inl (show _ ≠ 0 by simp; linarith [hx.1])
    have hcont : ContinuousOn (fun x : ℝ ↦ asymptoticLength x ^ q / x ^ (1 / 4 : ℝ))
        (Set.Icc 3 R') :=
      hnum.div hden fun _ hx ↦ (Real.rpow_pos_of_pos (by linarith [hx.1]) _).ne'
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hcont
    refine ⟨max (max M (2 ^ q)) 0, le_max_right _ _, fun x hx ↦ ?_⟩
    simp only [iteratedDeriv_zero, Nat.cast_zero, sub_zero]
    rw [abs_of_pos (Real.rpow_pos_of_pos (asymptoticLength_pos (by linarith)) _)]
    by_cases hxR : x ≤ R'
    · exact (div_le_iff₀ (Real.rpow_pos_of_pos (by linarith) _)).mp
        ((hM ⟨x, ⟨hx, hxR⟩, rfl⟩).trans ((le_max_left _ _).trans (le_max_left _ _)))
    · push Not at hxR
      have hlog_pos : 0 < Real.log x := by linarith [log_ge_one_of_three_le hx]
      have hL_le : asymptoticLength x ≤ 2 * Real.log x := by
        rw [asymptoticLength_apply]
        linarith [(Real.log_le_sub_one_of_pos hlog_pos).trans (by linarith)]
      have hLrpow := Real.rpow_le_rpow
        (by linarith [asymptoticLength_ge_one_of_three_le hx]) hL_le hq.le
      have hbound := hR x ((le_max_left R 3).trans hxR.le)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul] at hbound
      rw [Real.mul_rpow zero_le_two hlog_pos.le] at hLrpow
      exact hLrpow.trans ((mul_le_mul_of_nonneg_left hbound (by positivity)).trans
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (by positivity)))

private noncomputable def decayWeight (x : ℝ) : ℝ :=
  (x * Real.log x) ^ (-(1 / 2 : ℝ))

private lemma decayWeight_eq_one_div_sqrt {x : ℝ} (hx : 2 ≤ x) :
    decayWeight x = 1 / Real.sqrt (x * Real.log x) := by
  have hprod : 0 < x * Real.log x := lt_trans zero_lt_one (one_lt_mul_log hx)
  rw [decayWeight, Real.rpow_neg hprod.le, ← Real.sqrt_eq_rpow, one_div]

private lemma decayWeight_mem_Icc {x : ℝ} (hx : 3 ≤ x) :
    decayWeight x ∈ Set.Icc (0 : ℝ) (3 / 4) := by
  have hlog : 1 ≤ Real.log x := log_ge_one_of_three_le hx
  have hprod : 3 ≤ x * Real.log x := by nlinarith
  have hsqrt : (4 / 3 : ℝ) < Real.sqrt (x * Real.log x) :=
    (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  rw [decayWeight_eq_one_div_sqrt (by linarith), one_div]
  exact ⟨by positivity, (inv_anti₀ (by norm_num) hsqrt.le).trans_eq (by norm_num)⟩

private lemma decayWeight_mem_ball {x : ℝ} (hx : x ∈ Set.Ioi (Real.exp 1)) :
    decayWeight x ∈ Metric.ball (0 : ℝ) 1 := by
  have hx' : Real.exp 1 < x := hx
  have hx2 : 2 ≤ x := by linarith [Real.exp_one_gt_d9]
  have hprod : 0 < x * Real.log x := lt_trans zero_lt_one (one_lt_mul_log hx2)
  rw [decayWeight_eq_one_div_sqrt hx2, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
    abs_of_pos (div_pos one_pos (Real.sqrt_pos.mpr hprod))]
  exact one_div_sqrt_mul_log_lt_one hx2

private lemma hasDecayOn_decayWeight : HasDecayOn decayWeight (-(1 / 2 : ℝ)) := by
  have heq : Set.EqOn (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ)) * (Real.log x) ^ (-(1 / 2 : ℝ)))
      decayWeight (Set.Ioi (Real.exp 1)) := fun x hx ↦ by
    rw [decayWeight, Real.mul_rpow (lt_trans (Real.exp_pos 1) hx).le
      (Real.log_pos (lt_trans (by linarith [Real.exp_one_gt_d9]) hx)).le]
  have hmul := hasDecayOn_mul (hasDecayOn_rpow (-(1 / 2 : ℝ)))
    (hasDecayOn_log_rpow (p := -(1 / 2 : ℝ)) (by norm_num))
  rw [add_zero] at hmul
  exact hasDecayOn_congr heq hmul

private lemma hasDecayOnUpTo_comp_decayWeight :
    ∀ (n : ℕ) {G : ℝ → ℝ}, ContDiffOn ℝ ∞ G (Metric.ball (0 : ℝ) 1) →
      HasDecayOnUpTo (fun x ↦ G (decayWeight x)) 0 n := by
  have hcd : ∀ F : ℝ → ℝ, ContDiffOn ℝ ∞ F (Metric.ball (0 : ℝ) 1) →
      ContDiffOn ℝ ∞ (fun x ↦ F (decayWeight x)) (Set.Ioi (Real.exp 1)) := fun F hF ↦
    hF.comp hasDecayOn_decayWeight.1 fun _ hx ↦ decayWeight_mem_ball hx
  intro n
  induction n with
  | zero =>
    intro G hG
    refine ⟨hcd G hG, fun k hk ↦ ?_⟩
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    have hsub : Set.Icc (0 : ℝ) (3 / 4) ⊆ Metric.ball (0 : ℝ) 1 := fun w hw ↦ by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hw.1]; linarith [hw.2]
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
      (continuous_abs.comp_continuousOn (hG.continuousOn.mono hsub))
    refine ⟨max M 0, le_max_right _ _, fun x hx ↦ ?_⟩
    simp only [iteratedDeriv_zero, Nat.cast_zero, sub_zero, Real.rpow_zero, mul_one]
    exact (hM ⟨decayWeight x, decayWeight_mem_Icc hx, rfl⟩).trans (le_max_left _ _)
  | succ n ih =>
    intro G hG
    refine ⟨hcd G hG, fun k hk ↦ ?_⟩
    rcases hk.lt_or_eq with hk_lt | rfl
    · exact (ih hG).2 k (Nat.lt_succ_iff.mp hk_lt)
    · have hdec_u' : HasDecayOn (deriv decayWeight) (-1) :=
        hasDecayOn_mono (by norm_num : (-(1 / 2 : ℝ)) - 1 ≤ -1)
          (hasDecayOn_deriv hasDecayOn_decayWeight)
      have hprod := hasDecayOnUpTo_mul (ih (contDiffOn_deriv_of_isOpen Metric.isOpen_ball hG))
        ((hasDecayOn_iff_forall _ _).mp hdec_u' n)
      obtain ⟨C, hC0, hC⟩ := hprod.2 n le_rfl
      refine ⟨C, hC0, fun x hx ↦ ?_⟩
      have heq : Set.EqOn (deriv fun y : ℝ ↦ G (decayWeight y))
          (fun y : ℝ ↦ deriv G (decayWeight y) * deriv decayWeight y) (Set.Ioi (Real.exp 1)) :=
        fun y hy ↦ ((hasDerivAt_of_contDiffOn_isOpen Metric.isOpen_ball hG
          (decayWeight_mem_ball hy)).comp y
          (hasDerivAt_of_contDiffOn_isOpen isOpen_Ioi hasDecayOn_decayWeight.1 hy)).deriv
      rw [iteratedDeriv_succ',
        heq.iteratedDeriv_of_isOpen isOpen_Ioi n (exp_one_lt_three.trans_le hx),
        show (0 : ℝ) - ((n + 1 : ℕ) : ℝ) = (0 + -1) - (n : ℝ) by push_cast; ring]
      exact hC x hx

private lemma hasDecayOn_comp_decayWeight {G : ℝ → ℝ}
    (hG : ContDiffOn ℝ ∞ G (Metric.ball (0 : ℝ) 1)) :
    HasDecayOn (fun x ↦ G (decayWeight x)) 0 :=
  (hasDecayOn_iff_forall _ _).mpr fun n ↦ hasDecayOnUpTo_comp_decayWeight n hG

private lemma hasDecayOn_polylogRe_comp_decayWeight (σ : ℝ) :
    HasDecayOn (fun x ↦ polylogRe σ (decayWeight x)) (-(1 / 2 : ℝ)) := by
  have hG := contDiffOn_polylogRe σ
  refine ⟨hG.comp hasDecayOn_decayWeight.1 fun _ hx ↦ decayWeight_mem_ball hx, fun k ↦ ?_⟩
  cases k with
  | zero =>
    have hsub : Set.Icc (0 : ℝ) (3 / 4) ⊆ Metric.ball (0 : ℝ) 1 := fun w hw ↦ by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hw.1]; linarith [hw.2]
    obtain ⟨M₁, hM₁⟩ := isCompact_Icc.bddAbove_image
      (continuous_abs.comp_continuousOn
        ((contDiffOn_deriv_of_isOpen Metric.isOpen_ball hG).continuousOn.mono hsub))
    obtain ⟨C₀, hC₀0, hC₀⟩ := hasDecayOn_decayWeight.2 0
    refine ⟨max M₁ 0 * C₀, mul_nonneg (le_max_right _ _) hC₀0, fun x hx ↦ ?_⟩
    have hw := decayWeight_mem_Icc hx
    have hlip : |polylogRe σ (decayWeight x) - polylogRe σ 0| ≤
        max M₁ 0 * |decayWeight x - 0| := by
      simpa only [Real.norm_eq_abs] using
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun (w : ℝ) (hw' : w ∈ Set.Icc (0 : ℝ) (decayWeight x)) ↦
            (hasDerivAt_of_contDiffOn_isOpen Metric.isOpen_ball hG
              (hsub ⟨hw'.1, hw'.2.trans hw.2⟩)).hasDerivWithinAt)
          (fun (w : ℝ) (hw' : w ∈ Set.Icc (0 : ℝ) (decayWeight x)) ↦ by
            rw [Real.norm_eq_abs]
            exact (hM₁ ⟨w, ⟨hw'.1, hw'.2.trans hw.2⟩, rfl⟩).trans (le_max_left _ _))
          (convex_Icc 0 (decayWeight x)) ⟨le_rfl, hw.1⟩ ⟨hw.1, le_rfl⟩
    rw [polylogRe_zero, sub_zero, sub_zero] at hlip
    simp only [iteratedDeriv_zero, Nat.cast_zero, sub_zero] at hC₀ ⊢
    exact hlip.trans ((mul_le_mul_of_nonneg_left (hC₀ x hx) (le_max_right _ _)).trans_eq (by ring))
  | succ k =>
    have hprod := hasDecayOn_mul
      (hasDecayOn_comp_decayWeight (contDiffOn_deriv_of_isOpen Metric.isOpen_ball hG))
      (hasDecayOn_deriv hasDecayOn_decayWeight)
    obtain ⟨C, hC0, hC⟩ := hprod.2 k
    refine ⟨C, hC0, fun x hx ↦ ?_⟩
    have heq : Set.EqOn (deriv fun y : ℝ ↦ polylogRe σ (decayWeight y))
        (fun y : ℝ ↦ deriv (polylogRe σ) (decayWeight y) * deriv decayWeight y)
        (Set.Ioi (Real.exp 1)) := fun y hy ↦
      ((hasDerivAt_of_contDiffOn_isOpen Metric.isOpen_ball hG
        (decayWeight_mem_ball hy)).comp y
        (hasDerivAt_of_contDiffOn_isOpen isOpen_Ioi hasDecayOn_decayWeight.1 hy)).deriv
    rw [iteratedDeriv_succ',
      heq.iteratedDeriv_of_isOpen isOpen_Ioi k (exp_one_lt_three.trans_le hx),
      show -(1 / 2 : ℝ) - ((k + 1 : ℕ) : ℝ) = (0 + (-(1 / 2 : ℝ) - 1)) - (k : ℝ) by
        push_cast; ring]
    exact hC x hx

private lemma divSummand_eqOn_Ioi_exp (σ : ℝ) :
    Set.EqOn (fun x : ℝ ↦ asymptoticLength x ^ (1 - σ) * polylogRe σ (decayWeight x))
      (divSummand σ) (Set.Ioi (Real.exp 1)) := fun x hx ↦ by
  have hx' : Real.exp 1 < x := hx
  dsimp only
  rw [divSummand_apply, decayWeight_eq_one_div_sqrt (by linarith [Real.exp_one_gt_d9])]
  rfl

/-- `divSummand σ` is `C^∞` on `(exp 1, ∞)`. -/
theorem contDiffOn_divSummand (σ : ℝ) :
    ContDiffOn ℝ ∞ (divSummand σ) (Set.Ioi (Real.exp 1)) :=
  (hasDecayOn_congr (divSummand_eqOn_Ioi_exp σ)
    (hasDecayOn_mul (hasDecayOn_asymptoticLength_rpow (1 - σ))
      (hasDecayOn_polylogRe_comp_decayWeight σ))).1

/-- `divSummand σ` is `C^∞` on `[3, ∞)`. -/
theorem contDiffOn_divSummand_Ici (σ : ℝ) :
    ContDiffOn ℝ ∞ (divSummand σ) (Set.Ici (3 : ℝ)) :=
  (contDiffOn_divSummand σ).mono fun _ hx ↦ exp_one_lt_three.trans_le hx

/-- Sharp `O(x^{-1/2 - k})` derivative decay bound for `divSummand σ` on `[3, ∞)` when `1 ≤ σ`. -/
theorem abs_iteratedDeriv_divSummand_le_of_one_le {σ : ℝ} (hσ : 1 ≤ σ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 3 ≤ x →
      |iteratedDeriv k (divSummand σ) x| ≤ C * x ^ (-(1 / 2 : ℝ) - (k : ℝ)) := by
  have h := hasDecayOn_mul (hasDecayOn_asymptoticLength_rpow_nonpos (p := 1 - σ) (by linarith))
    (hasDecayOn_polylogRe_comp_decayWeight σ)
  rw [zero_add] at h
  exact (hasDecayOn_congr (divSummand_eqOn_Ioi_exp σ) h).2 k

/-- All-orders derivative decay bound `O(x^{-1/4 - k})` for `divSummand σ` on `[3, ∞)` for
every real `σ`. -/
theorem abs_iteratedDeriv_divSummand_le (σ : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 3 ≤ x →
      |iteratedDeriv k (divSummand σ) x| ≤ C * x ^ (-(1 / 4 : ℝ) - (k : ℝ)) := by
  have h := hasDecayOn_congr (divSummand_eqOn_Ioi_exp σ)
    (hasDecayOn_mul (hasDecayOn_asymptoticLength_rpow (1 - σ))
      (hasDecayOn_polylogRe_comp_decayWeight σ))
  simpa only [show (1 / 4 : ℝ) + -(1 / 2 : ℝ) = -(1 / 4 : ℝ) by norm_num] using h.2 k

/-- For every `σ : ℝ` and `k : ℕ`, `iteratedDeriv k (divSummand σ) x → 0` as `x → ∞`. -/
theorem tendsto_iteratedDeriv_divSummand_atTop (σ : ℝ) (k : ℕ) :
    Tendsto (iteratedDeriv k (divSummand σ)) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := abs_iteratedDeriv_divSummand_le σ k
  have hlim : Tendsto (fun x : ℝ ↦ C * x ^ (-((1 / 4 : ℝ) + (k : ℝ)))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by positivity : 0 < (1 / 4 : ℝ) + (k : ℝ))).const_mul C
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
  rw [Real.norm_eq_abs, show -((1 / 4 : ℝ) + (k : ℝ)) = -(1 / 4 : ℝ) - (k : ℝ) by ring]
  exact hC x hx

/-- `divSummand σ x → 0` as `x → ∞` for every `σ : ℝ`. -/
theorem tendsto_divSummand_atTop (σ : ℝ) :
    Tendsto (divSummand σ) atTop (𝓝 0) := by
  simpa only [iteratedDeriv_zero] using tendsto_iteratedDeriv_divSummand_atTop σ 0

/-- Every positive-order derivative `iteratedDeriv k (divSummand σ)` (`1 ≤ k`) is integrable on
`(a, ∞)` whenever `3 ≤ a`. -/
theorem integrableOn_iteratedDeriv_divSummand (σ : ℝ) {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha : 3 ≤ a) :
    IntegrableOn (iteratedDeriv k (divSummand σ)) (Set.Ioi a) := by
  obtain ⟨C, _, hC⟩ := abs_iteratedDeriv_divSummand_le σ k
  have hpow : IntegrableOn (fun x : ℝ ↦ C * x ^ (-(1 / 4 : ℝ) - (k : ℝ))) (Set.Ioi a) :=
    (integrableOn_Ioi_rpow_of_lt (by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith) (by linarith)).const_mul C
  have hsub : Set.Ioi a ⊆ Set.Ioi (Real.exp 1) := fun _ hx ↦
    exp_one_lt_three.trans (ha.trans_lt hx)
  have hcont : ContinuousOn (iteratedDeriv k (divSummand σ)) (Set.Ioi a) :=
    (((contDiffOn_divSummand σ).continuousOn_iteratedDerivWithin (by simp)
      isOpen_Ioi.uniqueDiffOn).mono hsub).congr fun _ hx ↦
        (iteratedDerivWithin_of_isOpen isOpen_Ioi (hsub hx)).symm
  refine hpow.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
  rw [Real.norm_eq_abs]
  exact hC x (ha.trans hx.le)

end Papers.arxiv_2402_04107
