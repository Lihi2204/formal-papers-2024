module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ya-xiang Yuan, Yi Zhang, "A Symplectic
   Discretization Based Proximal Point Algorithm for Convex Minimization", arXiv:2412.09077,
   https://arxiv.org/abs/2412.09077. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Piecewise-Ramp Damping Schedule and Polar ODE Solution for Counterexample

This module constructs the piecewise-linear damping schedule $\kappa(t)$ (`ceKappa`) and the
global polar angle solution $\theta(t)$ (`ceTheta`), radial envelope $r(t)$ (`ceR`), phase-space
trajectories $X(t), Z(t)$ (`ceX`, `ceZ`), and squared cosine amplitude $u(t) = \cos^2 \theta(t)$
(`ceU`) for the 1D counterexample to literal Theorem 2 (`\label{thm:oecontinuousrate}` in
`arXiv:2412.09077v1`, Section 2, lines 290–313) when the lower bound $c_t \ge \gamma_1 a_t$ is
omitted.

## Main declarations

* `Papers.arxiv_2412_09077.ceK0`, `Papers.arxiv_2412_09077.ceEta0`,
  `Papers.arxiv_2412_09077.ceDelta`, `Papers.arxiv_2412_09077.ceEta`,
  `Papers.arxiv_2412_09077.ceKn`: schedule parameters on $[0, 10]$ and $[n, n + 1]$.
* `Papers.arxiv_2412_09077.ceRamp`, `Papers.arxiv_2412_09077.ceKappa0`,
  `Papers.arxiv_2412_09077.ceKappaStep`, `Papers.arxiv_2412_09077.ceKappa`: continuous
  piecewise-linear damping schedule with `continuous_ceKappa` and `two_le_ceKappa`.
* `Papers.arxiv_2412_09077.ceVec`, `Papers.arxiv_2412_09077.ceTheta`,
  `Papers.arxiv_2412_09077.ceR`, `Papers.arxiv_2412_09077.ceX`,
  `Papers.arxiv_2412_09077.ceZ`, `Papers.arxiv_2412_09077.ceU`: global Picard–Lindelöf polar
  ODE trajectory and regularity/derivative identities.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace Papers.arxiv_2412_09077

/-- Large initial damping constant $K_0 = 10^8$ on $[0, 10 - \eta_0]$. -/
def ceK0 : ℝ := 10 ^ 8

theorem ceK0_def : ceK0 = 10 ^ 8 := (rfl)

/-- Initial ramp transition width $\eta_0 = e^{-30}$ at $t = 10$. -/
def ceEta0 : ℝ := Real.exp (-30)

theorem ceEta0_def : ceEta0 = Real.exp (-30) := (rfl)

/-- Phase-rotation window width $\delta_n = \pi e^{-n / 2}$ on $[n, n + 1]$. -/
def ceDelta (n : ℕ) : ℝ := Real.pi * Real.exp (-(n : ℝ) / 2)

theorem ceDelta_def : ceDelta = fun n : ℕ ↦ Real.pi * Real.exp (-(n : ℝ) / 2) := (rfl)

@[simp]
theorem ceDelta_apply (n : ℕ) : ceDelta n = Real.pi * Real.exp (-(n : ℝ) / 2) := (rfl)

/-- Damping ramp transition width $\eta_n = e^{-4 n - 20}$ on $[n, n + 1]$. -/
def ceEta (n : ℕ) : ℝ := Real.exp (-4 * (n : ℝ) - 20)

theorem ceEta_def : ceEta = fun n : ℕ ↦ Real.exp (-4 * (n : ℝ) - 20) := (rfl)

@[simp]
theorem ceEta_apply (n : ℕ) : ceEta n = Real.exp (-4 * (n : ℝ) - 20) := (rfl)

/-- Peak damping plateau $K_n = 2 + e^{3 n}$ on $[n + \delta_n + \eta_n, n + 1 - \eta_n]$. -/
def ceKn (n : ℕ) : ℝ := 2 + Real.exp (3 * (n : ℝ))

theorem ceKn_def : ceKn = fun n : ℕ ↦ 2 + Real.exp (3 * (n : ℝ)) := (rfl)

@[simp]
theorem ceKn_apply (n : ℕ) : ceKn n = 2 + Real.exp (3 * (n : ℝ)) := (rfl)

theorem exp_five_gt_143 : (143 : ℝ) < Real.exp 5 := by
  have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h5 : (2.7 : ℝ) ^ 5 < Real.exp 1 ^ 5 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h5
  linarith [show (143 : ℝ) < (2.7 : ℝ) ^ 5 by norm_num]

theorem exp_neg_five_lt : Real.exp (-5 : ℝ) < 1 / 143 := by
  rw [Real.exp_neg, one_div]
  exact inv_lt_inv₀ (by positivity) (by positivity) |>.2 exp_five_gt_143

theorem exp_neg_ten_lt : Real.exp (-10 : ℝ) < (1 / 143) ^ 2 := by
  have h10 : Real.exp 10 = Real.exp 5 ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  have hsq : (143 : ℝ) ^ 2 < Real.exp 5 ^ 2 :=
    pow_lt_pow_left₀ exp_five_gt_143 (by norm_num) (by norm_num)
  rw [show (-10 : ℝ) = -(10 : ℝ) by norm_num, Real.exp_neg, one_div, inv_pow,
    inv_lt_inv₀ (by positivity) (by positivity), h10]
  exact hsq

theorem exp_five_lt_150 : Real.exp 5 < 150 := by
  have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h5 : Real.exp 1 ^ 5 < (2.72 : ℝ) ^ 5 :=
    pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
  rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h5
  linarith [show (2.72 : ℝ) ^ 5 < 150 by norm_num]

theorem ceDelta_pos (n : ℕ) : 0 < ceDelta n := mul_pos Real.pi_pos (Real.exp_pos _)

theorem ceEta_pos (n : ℕ) : 0 < ceEta n := Real.exp_pos _

theorem ceEta0_pos : 0 < ceEta0 := Real.exp_pos _

theorem ceEta0_lt_one : ceEta0 < 1 := Real.exp_lt_one_iff.2 (by norm_num)

theorem ceDelta_lt_40th {n : ℕ} (hn : 10 ≤ n) : ceDelta n < 1 / 40 := by
  have hn5 : (5 : ℝ) ≤ (n : ℝ) / 2 := by have : (10 : ℝ) ≤ n := Nat.cast_le.2 hn; linarith
  have hexp : Real.exp (-(n : ℝ) / 2) ≤ Real.exp (-5) := Real.exp_le_exp.2 (by linarith)
  calc ceDelta n = Real.pi * Real.exp (-(n : ℝ) / 2) := rfl
    _ ≤ Real.pi * Real.exp (-5) := mul_le_mul_of_nonneg_left hexp Real.pi_pos.le
    _ < 3.15 * (1 / 143) :=
        mul_lt_mul' Real.pi_lt_d2.le exp_neg_five_lt (Real.exp_pos _).le (by norm_num)
    _ < 1 / 40 := by norm_num

theorem ceEta_lt_1000th {n : ℕ} (hn : 10 ≤ n) : ceEta n < 1 / 1000 := by
  have hn10 : (10 : ℝ) ≤ n := Nat.cast_le.2 hn
  have hexp : ceEta n ≤ Real.exp (-60) := Real.exp_le_exp.2 (by linarith)
  have h5 : Real.exp (-60 : ℝ) < Real.exp (-10 : ℝ) := Real.exp_lt_exp.2 (by norm_num)
  linarith [exp_neg_ten_lt, show (1 / 143 : ℝ) ^ 2 < 1 / 1000 by norm_num]

theorem ceDelta_add_two_eta_lt {n : ℕ} (hn : 10 ≤ n) : ceDelta n + 2 * ceEta n < 1 / 10 := by
  linarith [ceDelta_lt_40th hn, ceEta_lt_1000th hn]

/-- Linear ramp interpolating from `y₀` on `(-∞, a]` to `y₁` on `[b, ∞)`. -/
def ceRamp (a b y₀ y₁ t : ℝ) : ℝ :=
  if t ≤ a then y₀ else if t ≤ b then y₀ + (y₁ - y₀) * ((t - a) / (b - a)) else y₁

theorem ceRamp_def :
    ceRamp = fun a b y₀ y₁ t : ℝ ↦
      if t ≤ a then y₀ else if t ≤ b then y₀ + (y₁ - y₀) * ((t - a) / (b - a)) else y₁ := (rfl)

private lemma continuous_ceRamp {a b y₀ y₁ : ℝ} (hab : a < b) : Continuous (ceRamp a b y₀ y₁) := by
  unfold ceRamp
  refine Continuous.if_le continuous_const ?_ continuous_id continuous_const fun t ht ↦ ?_
  · refine Continuous.if_le ?_ continuous_const continuous_id continuous_const fun t ht ↦ ?_
    · exact continuous_const.add (continuous_const.mul
        ((continuous_id.sub continuous_const).div_const _))
    · rw [ht, div_self (sub_ne_zero.2 hab.ne'), mul_one, add_sub_cancel]
  · split_ifs with h
    · rw [ht, sub_self, zero_div, mul_zero, add_zero]
    · exact absurd (ht ▸ hab.le) h

theorem ceRamp_of_le {a b y₀ y₁ t : ℝ} (ht : t ≤ a) : ceRamp a b y₀ y₁ t = y₀ := by
  simp [ceRamp, ht]

theorem ceRamp_of_ge {a b y₀ y₁ t : ℝ} (hab : a < b) (ht : b ≤ t) :
    ceRamp a b y₀ y₁ t = y₁ := by
  rcases eq_or_lt_of_le ht with rfl | hgt
  · have hna : ¬ b ≤ a := not_le.2 hab
    simp [ceRamp, hna, div_self (sub_ne_zero.2 hab.ne')]
  · have hna : ¬ t ≤ a := not_le.2 (hab.trans hgt)
    have hnb : ¬ t ≤ b := not_le.2 hgt
    simp [ceRamp, hna, hnb]

theorem ceRamp_mem_Icc_of_le {a b y₀ y₁ t : ℝ} (hab : a < b) (hy : y₀ ≤ y₁) :
    ceRamp a b y₀ y₁ t ∈ Icc y₀ y₁ := by
  unfold ceRamp
  split_ifs with h1 h2
  · exact ⟨le_rfl, hy⟩
  · have h01 : (t - a) / (b - a) ∈ Icc 0 1 := by
      refine ⟨div_nonneg (sub_nonneg.2 (lt_of_not_ge h1).le) (sub_pos.2 hab).le,
        (div_le_one (sub_pos.2 hab)).2 (sub_le_sub_right h2 a)⟩
    exact ⟨by nlinarith [h01.1, sub_nonneg.2 hy], by nlinarith [h01.2, sub_nonneg.2 hy]⟩
  · exact ⟨hy, le_rfl⟩

theorem ceRamp_mem_Icc_of_ge {a b y₀ y₁ t : ℝ} (hab : a < b) (hy : y₁ ≤ y₀) :
    ceRamp a b y₀ y₁ t ∈ Icc y₁ y₀ := by
  unfold ceRamp
  split_ifs with h1 h2
  · exact ⟨hy, le_rfl⟩
  · have h01 : (t - a) / (b - a) ∈ Icc 0 1 := by
      refine ⟨div_nonneg (sub_nonneg.2 (lt_of_not_ge h1).le) (sub_pos.2 hab).le,
        (div_le_one (sub_pos.2 hab)).2 (sub_le_sub_right h2 a)⟩
    exact ⟨by nlinarith [h01.2, sub_nonneg.2 hy], by nlinarith [h01.1, sub_nonneg.2 hy]⟩
  · exact ⟨le_rfl, hy⟩

/-- Initial branch of $\kappa(t)$ on $(-\infty, 10]$, dropping from `ceK0` to `2` over
$[10 - \eta_0, 10]$. -/
def ceKappa0 (t : ℝ) : ℝ :=
  ceRamp (10 - ceEta0) 10 ceK0 2 t

theorem ceKappa0_def : ceKappa0 = fun t : ℝ ↦ ceRamp (10 - ceEta0) 10 ceK0 2 t := (rfl)

@[simp]
theorem ceKappa0_apply (t : ℝ) : ceKappa0 t = ceRamp (10 - ceEta0) 10 ceK0 2 t := (rfl)

/-- Unit-interval profile of $\kappa(n + s)$ for $s \in [0, 1]$, $n \ge 10$. -/
def ceKappaStep (n : ℕ) (s : ℝ) : ℝ :=
  if s ≤ ceDelta n + ceEta n then ceRamp (ceDelta n) (ceDelta n + ceEta n) 2 (ceKn n) s
  else ceRamp (1 - ceEta n) 1 (ceKn n) 2 s

theorem ceKappaStep_def :
    ceKappaStep = fun (n : ℕ) (s : ℝ) ↦
      if s ≤ ceDelta n + ceEta n then ceRamp (ceDelta n) (ceDelta n + ceEta n) 2 (ceKn n) s
      else ceRamp (1 - ceEta n) 1 (ceKn n) 2 s := (rfl)

@[simp]
theorem ceKappaStep_apply (n : ℕ) (s : ℝ) :
    ceKappaStep n s =
      if s ≤ ceDelta n + ceEta n then ceRamp (ceDelta n) (ceDelta n + ceEta n) 2 (ceKn n) s
      else ceRamp (1 - ceEta n) 1 (ceKn n) 2 s := (rfl)

/-- Piecewise-linear damping schedule $\kappa : \mathbb{R} \to \mathbb{R}$ satisfying
$\kappa(t) \ge 2$ everywhere. -/
def ceKappa (t : ℝ) : ℝ :=
  if t < 10 then ceKappa0 t else let n := Nat.floor t; ceKappaStep n (t - n)

theorem ceKappa_def :
    ceKappa = fun t : ℝ ↦
      if t < 10 then ceKappa0 t else let n := Nat.floor t; ceKappaStep n (t - n) := (rfl)

private lemma continuous_ceKappa0 : Continuous ceKappa0 :=
  continuous_ceRamp (by linarith [ceEta0_pos])

private lemma continuous_ceKappaStep {n : ℕ} (hn : 10 ≤ n) : Continuous (ceKappaStep n) := by
  unfold ceKappaStep
  have h1 : ceDelta n < ceDelta n + ceEta n := lt_add_of_pos_right _ (ceEta_pos n)
  have h2 : 1 - ceEta n < 1 := sub_lt_self _ (ceEta_pos n)
  have h12 : ceDelta n + ceEta n ≤ 1 - ceEta n := by linarith [ceDelta_add_two_eta_lt hn]
  refine Continuous.if_le (continuous_ceRamp h1) (continuous_ceRamp h2)
    continuous_id continuous_const fun s hs ↦ ?_
  rw [hs, ceRamp_of_ge h1 le_rfl, ceRamp_of_le h12]

private lemma ceKappaStep_zero {n : ℕ} : ceKappaStep n 0 = 2 := by
  have h01 : (0 : ℝ) ≤ ceDelta n + ceEta n := add_nonneg (ceDelta_pos n).le (ceEta_pos n).le
  rw [ceKappaStep_apply, ite_eq_left_iff.mpr (fun h ↦ absurd h01 h),
    ceRamp_of_le (ceDelta_pos n).le]

private lemma ceKappaStep_one {n : ℕ} (hn : 10 ≤ n) : ceKappaStep n 1 = 2 := by
  have hlt : ceDelta n + ceEta n < 1 := by linarith [ceDelta_add_two_eta_lt hn, ceEta_pos n]
  rw [ceKappaStep_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.2 hlt)),
    ceRamp_of_ge (sub_lt_self _ (ceEta_pos n)) le_rfl]

theorem ceKappa_eq_ceKappa0_of_lt {t : ℝ} (ht : t < 10) : ceKappa t = ceKappa0 t := by
  simp [ceKappa, ht]

theorem ceKappa_eq_ceKappaStep {n : ℕ} (hn : 10 ≤ n) {t : ℝ}
    (ht1 : (n : ℝ) ≤ t) (ht2 : t ≤ n + 1) :
    ceKappa t = ceKappaStep n (t - n) := by
  have ht10 : ¬ t < 10 := by
    have : (10 : ℝ) ≤ n := Nat.cast_le.2 hn
    linarith
  rcases eq_or_lt_of_le ht2 with rfl | hlt
  · have hfl : Nat.floor ((n : ℝ) + 1) = n + 1 := by
      rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
    simp only [ceKappa, ht10, ↓reduceIte, hfl]
    rw [show (n : ℝ) + 1 - ((n + 1 : ℕ) : ℝ) = 0 by push_cast; ring,
      show (n : ℝ) + 1 - n = 1 by ring, ceKappaStep_zero, ceKappaStep_one hn]
  · have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg n) ht1
    have hfl : Nat.floor t = n := (Nat.floor_eq_iff ht0).2 ⟨ht1, hlt⟩
    simp [ceKappa, ht10, hfl]

theorem continuous_ceKappa : Continuous ceKappa := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 10 with hlt | rfl | hgt
  · exact (continuous_ceKappa0.continuousAt).congr (Eventually.mono (Iio_mem_nhds hlt) fun s hs ↦
      (ceKappa_eq_ceKappa0_of_lt hs).symm)
  · have h10_eq : ceKappa 10 = ceKappa0 10 := by
      have hstep := ceKappa_eq_ceKappaStep (n := 10) le_rfl (t := 10) (by norm_num) (by norm_num)
      rw [Nat.cast_ofNat, sub_self, ceKappaStep_zero] at hstep
      rw [hstep]
      simp [ceKappa0, ceRamp_of_ge (by linarith [ceEta0_pos] : 10 - ceEta0 < 10) le_rfl]
    have hleft : ContinuousWithinAt ceKappa (Iic 10) 10 := by
      refine continuous_ceKappa0.continuousWithinAt.congr (fun s hs ↦ ?_) h10_eq
      rcases eq_or_lt_of_le hs with rfl | hs_lt
      · exact h10_eq
      · exact ceKappa_eq_ceKappa0_of_lt hs_lt
    have hright : ContinuousWithinAt ceKappa (Ici 10) 10 := by
      have hc : ContinuousWithinAt (fun s ↦ ceKappaStep 10 (s - 10)) (Ici 10) 10 :=
        ((continuous_ceKappaStep le_rfl).comp
          (continuous_id.sub continuous_const)).continuousWithinAt
      refine hc.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [Ico_mem_nhdsGE (by norm_num : (10 : ℝ) < 11)] with s hs
        exact ceKappa_eq_ceKappaStep (n := 10) le_rfl (by norm_num; exact hs.1)
          (by norm_num; linarith [hs.2])
      · exact ceKappa_eq_ceKappaStep (n := 10) le_rfl (by norm_num) (by norm_num)
    have hun := hleft.union hright
    rwa [Iic_union_Ici, continuousWithinAt_univ] at hun
  · set n : ℕ := Nat.floor t
    have hn10 : 10 ≤ n := Nat.le_floor hgt.le
    rcases eq_or_lt_of_le (Nat.floor_le (by positivity : 0 ≤ t)) with heq | hlt_floor
    · rw [← heq] at hgt ⊢
      have hn_gt10 : 10 < n := by exact_mod_cast hgt
      have hm1 : 10 ≤ n - 1 := by omega
      have hsub : ((n - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast (by omega : n - 1 + 1 = n)
      have hleft : ContinuousWithinAt ceKappa (Iic (n : ℝ)) n := by
        have hc : ContinuousWithinAt (fun s ↦ ceKappaStep (n - 1) (s - (n - 1 : ℕ)))
            (Iic (n : ℝ)) n :=
          ((continuous_ceKappaStep hm1).comp
            (continuous_id.sub continuous_const)).continuousWithinAt
        refine hc.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [Ioc_mem_nhdsLE (by exact_mod_cast (by omega : n - 1 < n) :
            ((n - 1 : ℕ) : ℝ) < n)] with s hs
          exact ceKappa_eq_ceKappaStep hm1 hs.1.le (hsub ▸ hs.2)
        · rw [ceKappa_eq_ceKappaStep hn10 le_rfl (by linarith), sub_self, ceKappaStep_zero,
            show (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 by linarith, ceKappaStep_one hm1]
      have hright : ContinuousWithinAt ceKappa (Ici (n : ℝ)) n := by
        have hc : ContinuousWithinAt (fun s ↦ ceKappaStep n (s - n)) (Ici (n : ℝ)) n :=
          ((continuous_ceKappaStep hn10).comp
            (continuous_id.sub continuous_const)).continuousWithinAt
        refine hc.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [Ico_mem_nhdsGE (by linarith : (n : ℝ) < n + 1)] with s hs
          exact ceKappa_eq_ceKappaStep hn10 hs.1 hs.2.le
        · exact ceKappa_eq_ceKappaStep hn10 le_rfl (by linarith)
      have hun := hleft.union hright
      rwa [Iic_union_Ici, continuousWithinAt_univ] at hun
    · have hnh : Ioo (n : ℝ) (n + 1) ∈ 𝓝 t := Ioo_mem_nhds hlt_floor (Nat.lt_floor_add_one t)
      have hc : ContinuousAt (fun s ↦ ceKappaStep n (s - n)) t :=
        ((continuous_ceKappaStep hn10).comp (continuous_id.sub continuous_const)).continuousAt
      exact hc.congr (Eventually.mono hnh fun s hs ↦
        (ceKappa_eq_ceKappaStep hn10 hs.1.le hs.2.le).symm)

theorem two_le_ceKappa (t : ℝ) : 2 ≤ ceKappa t := by
  by_cases h10 : t < 10
  · rw [ceKappa_eq_ceKappa0_of_lt h10]
    exact (ceRamp_mem_Icc_of_ge (by linarith [ceEta0_pos]) (by norm_num [ceK0])).1
  · push Not at h10
    set n : ℕ := Nat.floor t
    have hn10 : 10 ≤ n := Nat.le_floor h10
    rw [ceKappa_eq_ceKappaStep hn10 (Nat.floor_le (by positivity)) (Nat.lt_floor_add_one t).le]
    unfold ceKappaStep
    split_ifs
    · exact (ceRamp_mem_Icc_of_le (lt_add_of_pos_right _ (ceEta_pos n))
        (by dsimp [ceKn]; linarith [(Real.exp_pos (3 * (n : ℝ))).le])).1
    · exact (ceRamp_mem_Icc_of_ge (sub_lt_self _ (ceEta_pos n))
        (by dsimp [ceKn]; linarith [(Real.exp_pos (3 * (n : ℝ))).le])).1

private lemma ceKappa_le_ceKn {t : ℝ} {N : ℕ} (ht0 : 0 ≤ t) (htN : t ≤ N + 1) :
    ceKappa t ≤ max ceK0 (ceKn (N + 1)) := by
  by_cases h10 : t < 10
  · rw [ceKappa_eq_ceKappa0_of_lt h10]
    exact (ceRamp_mem_Icc_of_ge (by linarith [ceEta0_pos]) (by norm_num [ceK0])).2.trans
      (le_max_left _ _)
  · push Not at h10
    set n : ℕ := Nat.floor t
    have hn10 : 10 ≤ n := Nat.le_floor h10
    have hnN : n ≤ N + 1 := Nat.floor_le_of_le (by push_cast; exact htN)
    rw [ceKappa_eq_ceKappaStep hn10 (Nat.floor_le ht0) (Nat.lt_floor_add_one t).le]
    have hstep : ceKappaStep n (t - n) ≤ ceKn n := by
      unfold ceKappaStep
      split_ifs
      · exact (ceRamp_mem_Icc_of_le (lt_add_of_pos_right _ (ceEta_pos n))
          (by dsimp [ceKn]; linarith [(Real.exp_pos (3 * (n : ℝ))).le])).2
      · exact (ceRamp_mem_Icc_of_ge (sub_lt_self _ (ceEta_pos n))
          (by dsimp [ceKn]; linarith [(Real.exp_pos (3 * (n : ℝ))).le])).2
    have hKn_le : ceKn n ≤ ceKn (N + 1) := by dsimp [ceKn]; gcongr
    exact (hstep.trans hKn_le).trans (le_max_right _ _)

private lemma ceKappa_le_max_of_le {t : ℝ} {N : ℕ} (ht : t ≤ N + 1) :
    ceKappa t ≤ max ceK0 (ceKn (N + 1)) := by
  by_cases ht0 : 0 ≤ t
  · exact ceKappa_le_ceKn ht0 ht
  · rw [ceKappa_eq_ceKappa0_of_lt (by linarith)]
    exact (ceRamp_mem_Icc_of_ge (by linarith [ceEta0_pos]) (by norm_num [ceK0])).2.trans
      (le_max_left _ _)

/-- Right-hand side $-2 e^{t / 2} + \frac{\kappa(t)}{2} \sin(2 \theta)$ of the polar angle ODE. -/
def ceVec (t θ : ℝ) : ℝ :=
  -2 * Real.exp (t / 2) + (ceKappa t / 2) * Real.sin (2 * θ)

theorem ceVec_def :
    ceVec = fun t θ : ℝ ↦
      -2 * Real.exp (t / 2) + (ceKappa t / 2) * Real.sin (2 * θ) := (rfl)

@[simp]
theorem ceVec_apply (t θ : ℝ) :
    ceVec t θ = -2 * Real.exp (t / 2) + (ceKappa t / 2) * Real.sin (2 * θ) := (rfl)

private lemma ceVec_lipschitz {t Kbound : ℝ} (hK : 0 ≤ Kbound) (hκ : ceKappa t ≤ Kbound) :
    LipschitzWith ⟨Kbound, hK⟩ (ceVec t) := by
  intro θ₁ θ₂
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
  have hdiff : ceVec t θ₁ - ceVec t θ₂ =
      (ceKappa t / 2) * (Real.sin (2 * θ₁) - Real.sin (2 * θ₂)) := by
    dsimp [ceVec]; ring
  have hsin : |Real.sin (2 * θ₁) - Real.sin (2 * θ₂)| ≤ |2 * θ₁ - 2 * θ₂| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul (2 * θ₁) (2 * θ₂)
  have hκ_pos : 0 < ceKappa t := lt_of_lt_of_le two_pos (two_le_ceKappa t)
  have hle : |ceVec t θ₁ - ceVec t θ₂| ≤ Kbound * |θ₁ - θ₂| := by
    rw [hdiff, abs_mul, abs_div, abs_of_pos hκ_pos, abs_of_pos two_pos]
    calc ceKappa t / 2 * |Real.sin (2 * θ₁) - Real.sin (2 * θ₂)|
        ≤ Kbound / 2 * |2 * θ₁ - 2 * θ₂| :=
          mul_le_mul (div_le_div_of_nonneg_right hκ two_pos.le) hsin (abs_nonneg _)
            (div_nonneg hK two_pos.le)
      _ = Kbound * |θ₁ - θ₂| := by
          rw [show 2 * θ₁ - 2 * θ₂ = 2 * (θ₁ - θ₂) by ring, abs_mul, abs_of_pos two_pos]; ring
  let Knn : ℝ≥0 := ⟨Kbound, hK⟩
  calc ENNReal.ofReal |ceVec t θ₁ - ceVec t θ₂|
      ≤ ENNReal.ofReal (Kbound * |θ₁ - θ₂|) := ENNReal.ofReal_le_ofReal hle
    _ = ENNReal.ofNNReal Knn * ENNReal.ofReal |θ₁ - θ₂| := by
        rw [ENNReal.ofReal_mul hK]
        congr 1
        change ENNReal.ofReal (Knn : ℝ) = ↑Knn
        exact ENNReal.ofReal_coe_nnreal

private lemma exists_ceTheta_on (N : ℕ) :
    ∃ θ : ℝ → ℝ, θ 0 = Real.pi / 4 ∧
      ∀ t ∈ Icc (-1 : ℝ) (N + 1 : ℝ),
        HasDerivWithinAt θ (ceVec t (θ t)) (Icc (-1 : ℝ) (N + 1)) t := by
  set Kbound : ℝ := max ceK0 (ceKn (N + 1))
  have hKbound_pos : 0 ≤ Kbound := le_trans (by norm_num [ceK0]) (le_max_left _ _)
  set Lbound : ℝ := 2 * Real.exp (((N : ℝ) + 1) / 2) + Kbound / 2
  have hLbound_pos : 0 ≤ Lbound := by positivity
  set Lnn : ℝ≥0 := ⟨Lbound, hLbound_pos⟩
  set Knn : ℝ≥0 := ⟨Kbound, hKbound_pos⟩
  set ann : ℝ≥0 := Lnn * ⟨(N : ℝ) + 1, by positivity⟩
  have hPL : IsPicardLindelof ceVec (⟨0, by norm_num, by positivity⟩ : Icc (-1 : ℝ) (N + 1))
      (Real.pi / 4) ann 0 Lnn Knn := by
    refine ⟨fun t ht ↦ (ceVec_lipschitz hKbound_pos (ceKappa_le_max_of_le ht.2)).lipschitzOnWith,
      fun x _ ↦ ?_, fun t ht x _ ↦ ?_, ?_⟩
    · refine ((Continuous.const_mul (Real.continuous_exp.comp
          (continuous_id.div_const 2)) (-2)).add
        ((continuous_ceKappa.div_const 2).mul continuous_const)).continuousOn
    · rw [Real.norm_eq_abs]
      have hκ_le : |ceKappa t| ≤ Kbound := by
        rw [abs_of_nonneg (by linarith [two_le_ceKappa t])]
        exact ceKappa_le_max_of_le ht.2
      have hexp : Real.exp (t / 2) ≤ Real.exp (((N : ℝ) + 1) / 2) :=
        Real.exp_le_exp.2 (div_le_div_of_nonneg_right ht.2 two_pos.le)
      calc |ceVec t x| ≤ |-2 * Real.exp (t / 2)| + |(ceKappa t / 2) * Real.sin (2 * x)| :=
            abs_add_le _ _
        _ ≤ 2 * Real.exp (((N : ℝ) + 1) / 2) + Kbound / 2 := by
            rw [abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0),
              abs_of_pos (Real.exp_pos _), abs_mul, abs_div, show |(2 : ℝ)| = 2 by norm_num]
            have h2 : |ceKappa t| / 2 * |Real.sin (2 * x)| ≤ Kbound / 2 * 1 :=
              mul_le_mul (div_le_div_of_nonneg_right hκ_le two_pos.le) (Real.abs_sin_le_one _)
                (abs_nonneg _) (div_nonneg hKbound_pos two_pos.le)
            linarith
    · simp only [sub_zero, sub_neg_eq_add, zero_add, NNReal.coe_zero]
      rw [max_eq_left (by linarith [(Nat.cast_nonneg (α := ℝ) N)])]
      push_cast [ann]
      rfl
  exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

private def ceThetaAux (N : ℕ) : ℝ → ℝ :=
  Classical.choose (exists_ceTheta_on N)

private lemma ceThetaAux_spec (N : ℕ) :
    ceThetaAux N 0 = Real.pi / 4 ∧
      ∀ t ∈ Icc (-1 : ℝ) (N + 1 : ℝ),
        HasDerivWithinAt (ceThetaAux N) (ceVec t (ceThetaAux N t)) (Icc (-1 : ℝ) (N + 1)) t :=
  Classical.choose_spec (exists_ceTheta_on N)

private lemma ceThetaAux_eq {M N : ℕ} (hMN : M ≤ N) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (M + 1 : ℝ)) :
    ceThetaAux M t = ceThetaAux N t := by
  have hMN' : (M : ℝ) + 1 ≤ N + 1 := by exact_mod_cast Nat.add_le_add_right hMN 1
  set Kbound : ℝ := max ceK0 (ceKn (N + 1))
  have hKbound_pos : 0 ≤ Kbound := le_trans (by norm_num [ceK0]) (le_max_left _ _)
  set Knn : ℝ≥0 := ⟨Kbound, hKbound_pos⟩
  have hv : ∀ s ∈ Ico (0 : ℝ) (M + 1 : ℝ), LipschitzOnWith Knn (ceVec s) univ := fun s hs ↦
    (ceVec_lipschitz hKbound_pos (ceKappa_le_ceKn hs.1 (hs.2.le.trans hMN'))).lipschitzOnWith
  have hsubM : Icc (0 : ℝ) (M + 1) ⊆ Icc (-1 : ℝ) (M + 1) := Icc_subset_Icc (by norm_num) le_rfl
  have hsubN : Icc (0 : ℝ) (M + 1) ⊆ Icc (-1 : ℝ) (N + 1) := Icc_subset_Icc (by norm_num) hMN'
  have hMcont : ContinuousOn (ceThetaAux M) (Icc 0 (M + 1)) := fun s hs ↦
    ((ceThetaAux_spec M).2 s (hsubM hs)).continuousWithinAt.mono hsubM
  have hNcont : ContinuousOn (ceThetaAux N) (Icc 0 (M + 1)) := fun s hs ↦
    ((ceThetaAux_spec N).2 s (hsubN hs)).continuousWithinAt.mono hsubN
  have hMderiv : ∀ s ∈ Ico (0 : ℝ) (M + 1),
      HasDerivWithinAt (ceThetaAux M) (ceVec s (ceThetaAux M s)) (Ici s) s := fun s hs ↦ by
    have hs_mem : s ∈ Ioo (-1 : ℝ) (M + 1) := ⟨by linarith [hs.1], hs.2⟩
    exact (((ceThetaAux_spec M).2 s (Ioo_subset_Icc_self hs_mem)).hasDerivAt
      (Icc_mem_nhds hs_mem.1 hs_mem.2)).hasDerivWithinAt
  have hNderiv : ∀ s ∈ Ico (0 : ℝ) (M + 1),
      HasDerivWithinAt (ceThetaAux N) (ceVec s (ceThetaAux N s)) (Ici s) s := fun s hs ↦ by
    have hs_mem : s ∈ Ioo (-1 : ℝ) (N + 1) := ⟨by linarith [hs.1], lt_of_lt_of_le hs.2 hMN'⟩
    exact (((ceThetaAux_spec N).2 s (Ioo_subset_Icc_self hs_mem)).hasDerivAt
      (Icc_mem_nhds hs_mem.1 hs_mem.2)).hasDerivWithinAt
  exact ODE_solution_unique_of_mem_Icc_right hv hMcont hMderiv (fun _ _ ↦ mem_univ _)
    hNcont hNderiv (fun _ _ ↦ mem_univ _) (by rw [(ceThetaAux_spec M).1, (ceThetaAux_spec N).1]) ht

/-- Global polar angle trajectory $\theta(t)$ solving $\dot{\theta} = \mathrm{ceVec}(t, \theta)$
with $\theta(0) = \pi / 4$. -/
def ceTheta (t : ℝ) : ℝ :=
  ceThetaAux (Nat.ceil (max t 0)) t

theorem ceTheta_zero : ceTheta 0 = Real.pi / 4 := by
  simp [ceTheta, (ceThetaAux_spec 0).1]

theorem hasDerivWithinAt_ceTheta {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt ceTheta (ceVec t (ceTheta t)) (Ici 0) t := by
  set N : ℕ := Nat.ceil (max t 0) + 1
  have htN : t < N := by
    have h1 : max t 0 ≤ Nat.ceil (max t 0) := Nat.le_ceil _
    have h2 : t ≤ max t 0 := le_max_left t 0
    have hN : (N : ℝ) = Nat.ceil (max t 0) + 1 := by simp [N]
    linarith
  have hmem : t ∈ Ioo (-1 : ℝ) (N + 1 : ℝ) := ⟨by linarith, by linarith⟩
  have hderivN : HasDerivWithinAt (ceThetaAux N) (ceVec t (ceThetaAux N t)) (Ici 0) t :=
    (((ceThetaAux_spec N).2 t (Ioo_subset_Icc_self hmem)).hasDerivAt
      (Icc_mem_nhds hmem.1 hmem.2)).hasDerivWithinAt
  have hN_eq : ceTheta t = ceThetaAux N t := by
    have htM : t ∈ Icc (0 : ℝ) ((Nat.ceil (max t 0) : ℝ) + 1) := ⟨ht, by
      have := Nat.le_ceil (max t 0)
      linarith [le_max_left t 0]⟩
    exact ceThetaAux_eq (Nat.le_succ _) htM
  have hev : ceTheta =ᶠ[𝓝[≥] t] ceThetaAux N := by
    filter_upwards [Ico_mem_nhdsGE htN] with s hs
    have hs0 : 0 ≤ s := ht.trans hs.1
    set M : ℕ := Nat.ceil (max s 0)
    have hMleN : M ≤ N := Nat.ceil_le.2 (max_le hs.2.le (Nat.cast_nonneg N))
    have hsM : s ∈ Icc (0 : ℝ) (M + 1) := ⟨hs0, by
      have := Nat.le_ceil (max s 0)
      linarith [le_max_left s 0]⟩
    exact ceThetaAux_eq hMleN hsM
  have hwithin : HasDerivWithinAt ceTheta (ceVec t (ceTheta t)) (Ici t) t := by
    rw [hN_eq]
    exact (hderivN.mono (Ici_subset_Ici.2 ht)).congr_of_eventuallyEq hev hN_eq
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact hwithin
  · have hev_nh : ceTheta =ᶠ[𝓝 t] ceThetaAux N := by
      filter_upwards [Ioo_mem_nhds ht_pos htN] with s hs
      set M : ℕ := Nat.ceil (max s 0)
      have hMleN : M ≤ N := Nat.ceil_le.2 (max_le hs.2.le (Nat.cast_nonneg N))
      have hsM : s ∈ Icc (0 : ℝ) (M + 1) := ⟨hs.1.le, by
        have := Nat.le_ceil (max s 0)
        linarith [le_max_left s 0]⟩
      exact ceThetaAux_eq hMleN hsM
    have hAt : HasDerivAt (ceThetaAux N) (ceVec t (ceThetaAux N t)) t :=
      ((ceThetaAux_spec N).2 t (Ioo_subset_Icc_self hmem)).hasDerivAt
        (Icc_mem_nhds hmem.1 hmem.2)
    rw [hN_eq]
    exact (hAt.congr_of_eventuallyEq hev_nh).hasDerivWithinAt

theorem hasDerivAt_ceTheta_of_pos {t : ℝ} (ht : 0 < t) :
    HasDerivAt ceTheta (ceVec t (ceTheta t)) t :=
  (hasDerivWithinAt_ceTheta ht.le).hasDerivAt (Ici_mem_nhds ht)

theorem continuousOn_ceTheta : ContinuousOn ceTheta (Ici 0) := fun _ ht ↦
  (hasDerivWithinAt_ceTheta ht).continuousWithinAt

/-- Radial envelope $r(t) = \sqrt{2} \exp\bigl(-\int_0^t \kappa(s) \cos^2 \theta(s)\,ds\bigr)$. -/
def ceR (t : ℝ) : ℝ :=
  Real.sqrt 2 * Real.exp (-∫ s in (0 : ℝ)..t, ceKappa s * Real.cos (ceTheta s) ^ 2)

theorem ceR_def :
    ceR = fun t : ℝ ↦
      Real.sqrt 2 * Real.exp (-∫ s in (0 : ℝ)..t, ceKappa s * Real.cos (ceTheta s) ^ 2) := (rfl)

@[simp]
theorem ceR_apply (t : ℝ) :
    ceR t =
      Real.sqrt 2 * Real.exp (-∫ s in (0 : ℝ)..t, ceKappa s * Real.cos (ceTheta s) ^ 2) := (rfl)

theorem ceR_zero : ceR 0 = Real.sqrt 2 := by
  simp [ceR]

theorem continuousOn_integrand :
    ContinuousOn (fun s ↦ ceKappa s * Real.cos (ceTheta s) ^ 2) (Ici 0) :=
  continuous_ceKappa.continuousOn.mul
    ((Real.continuous_cos.comp_continuousOn continuousOn_ceTheta).pow 2)

theorem hasDerivWithinAt_ceR {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt ceR (-(ceKappa t * Real.cos (ceTheta t) ^ 2) * ceR t) (Ici 0) t := by
  have hI : HasDerivWithinAt
      (fun x ↦ ∫ s in (0 : ℝ)..x, ceKappa s * Real.cos (ceTheta s) ^ 2)
      (ceKappa t * Real.cos (ceTheta t) ^ 2) (Ici 0) t := by
    have hint : IntervalIntegrable
        (fun s ↦ ceKappa s * Real.cos (ceTheta s) ^ 2) volume 0 t := by
      have hcont : ContinuousOn
          (fun s ↦ ceKappa s * Real.cos (ceTheta s) ^ 2) (uIcc 0 t) := by
        rw [uIcc_of_le ht]
        exact continuousOn_integrand.mono Icc_subset_Ici_self
      exact hcont.intervalIntegrable
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact intervalIntegral.integral_hasDerivWithinAt_right hint
        ((continuousOn_integrand.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
          measurableSet_Ioi 0)
        ((continuousOn_integrand 0 le_rfl).mono Ioi_subset_Ici_self)
    · exact (intervalIntegral.integral_hasDerivAt_right hint
        ((continuousOn_integrand.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter
          isOpen_Ioi t ht_pos)
        (continuousOn_integrand.continuousAt (Ici_mem_nhds ht_pos))).hasDerivWithinAt
  have hexp := (hI.neg.exp).const_mul (Real.sqrt 2)
  convert hexp using 1
  · rfl
  · dsimp [ceR]; ring

/-- Primal counterexample trajectory $X(t) = e^{-t / 2} r(t) \cos \theta(t)$. -/
def ceX (t : ℝ) : ℝ :=
  Real.exp (-t / 2) * ceR t * Real.cos (ceTheta t)

theorem ceX_def : ceX = fun t : ℝ ↦ Real.exp (-t / 2) * ceR t * Real.cos (ceTheta t) := (rfl)

@[simp]
theorem ceX_apply (t : ℝ) : ceX t = Real.exp (-t / 2) * ceR t * Real.cos (ceTheta t) := (rfl)

/-- Dual counterexample trajectory $Z(t) = r(t) \sin \theta(t)$. -/
def ceZ (t : ℝ) : ℝ :=
  ceR t * Real.sin (ceTheta t)

theorem ceZ_def : ceZ = fun t : ℝ ↦ ceR t * Real.sin (ceTheta t) := (rfl)

@[simp]
theorem ceZ_apply (t : ℝ) : ceZ t = ceR t * Real.sin (ceTheta t) := (rfl)

/-- Squared cosine amplitude $u(t) = \cos^2 \theta(t)$. -/
def ceU (t : ℝ) : ℝ :=
  Real.cos (ceTheta t) ^ 2

theorem ceU_def : ceU = fun t : ℝ ↦ Real.cos (ceTheta t) ^ 2 := (rfl)

@[simp]
theorem ceU_apply (t : ℝ) : ceU t = Real.cos (ceTheta t) ^ 2 := (rfl)

theorem ceU_zero : ceU 0 = 1 / 2 := by
  rw [ceU, ceTheta_zero, Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem ceU_nonneg (t : ℝ) : 0 ≤ ceU t := sq_nonneg _

theorem ceU_le_one (t : ℝ) : ceU t ≤ 1 := Real.cos_sq_le_one _

theorem hasDerivWithinAt_ceU {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt ceU
      (2 * Real.exp (t / 2) * Real.sin (2 * ceTheta t) -
        (ceKappa t / 2) * Real.sin (2 * ceTheta t) ^ 2) (Ici 0) t := by
  have hθ := hasDerivWithinAt_ceTheta ht
  have hsq := hθ.cos.pow 2
  convert hsq using 1
  · rfl
  · have hsin2 : Real.sin (2 * ceTheta t) = 2 * Real.sin (ceTheta t) * Real.cos (ceTheta t) :=
      Real.sin_two_mul (ceTheta t)
    rw [show ceVec t (ceTheta t) =
        -2 * Real.exp (t / 2) + (ceKappa t / 2) * Real.sin (2 * ceTheta t) by rfl, hsin2]
    ring

theorem hasDerivAt_ceU_of_pos {t : ℝ} (ht : 0 < t) :
    HasDerivAt ceU
      (2 * Real.exp (t / 2) * Real.sin (2 * ceTheta t) -
        (ceKappa t / 2) * Real.sin (2 * ceTheta t) ^ 2) t :=
  (hasDerivWithinAt_ceU ht.le).hasDerivAt (Ici_mem_nhds ht)

theorem continuousOn_ceU : ContinuousOn ceU (Ici 0) :=
  (Real.continuous_cos.comp_continuousOn continuousOn_ceTheta).pow 2

end Papers.arxiv_2412_09077
