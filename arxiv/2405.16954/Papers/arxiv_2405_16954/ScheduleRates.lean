module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junwen Qiu, Bohao Ma, Andre Milzarek,
   "Convergence of SGD with momentum in the nonconvex case: A time window-based analysis",
   arXiv:2405.16954, https://arxiv.org/abs/2405.16954. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16954.TimeWindow

import PaperLib.Analysis.SpecificLimits.KummerRaabe
import PaperLib.Probability.StochasticApproximation.StepSize
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integral-Test Bounds and Polynomial/Harmonic Step-Size Asymptotics (`arXiv:2405.16954`)

This module formalizes the integral-test series tail bounds and polynomial/harmonic step-size
clock asymptotics used in the proofs of iterate convergence (`thm:finite sum`), exponential rate
bounds (`thm:convergence-rate`), and polynomial local rates (`coro:local-rate`) of
`arXiv:2405.16954`.

## Main declarations

* `Papers.arxiv_2405_16954.tsum_rpow_neg_le`: integral-test tail bound for
  `∑' k, (k + m)^(-p)` (`p > 1`, `m ≥ 1`).
* `Papers.arxiv_2405_16954.polyStepSchedule`: polynomial step-size sequence
  `k ↦ α / (k + β)^γ`.
* `Papers.arxiv_2405_16954.isBasicStepSize_polyStepSchedule`: admissibility of
  `polyStepSchedule` for `α > 0`, `β ≥ 0`, `γ ∈ (1/2, 1]`.
* `Papers.arxiv_2405_16954.timeClock_polyStepSchedule_eventually_ge`,
  `Papers.arxiv_2405_16954.timeClock_polyStepSchedule_isBigO`,
  `Papers.arxiv_2405_16954.summable_polyStepSchedule_sq_mul_rpow`: polynomial time-clock
  asymptotics and weighted square-summability for `γ ∈ (2/3, 1)`.
* `Papers.arxiv_2405_16954.timeClock_harmonic_bounds`,
  `Papers.arxiv_2405_16954.summable_harmonic_exp_sq`: harmonic time-clock logarithmic bounds
  and Bertrand-series verification for `γ = 1`.

## Source correspondence

* `\label{thm:finite sum}` (`sgdm.tex`, lines 793–798) and
  `\label{proof:thm:convergence-rate}` (`sgdm.tex`, line 1603): `tsum_rpow_neg_le`.
* `\label{coro:local-rate}` & `\label{proof:coro rate}`
  (`sgdm.tex`, lines 863–874, 1003–1028): `polyStepSchedule`,
  `isBasicStepSize_polyStepSchedule`, `timeClock_polyStepSchedule_eventually_ge`,
  `timeClock_polyStepSchedule_isBigO`, `summable_polyStepSchedule_sq_mul_rpow`,
  `timeClock_harmonic_bounds`, `summable_harmonic_exp_sq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2405_16954

/-! ### Integral-test bounds and series tail estimates -/

private lemma inv_rpow_add_le_integral {β p : ℝ} (hβ : 0 ≤ β) (hp : 0 ≤ p) {k : ℕ} (hk : 1 ≤ k) :
    (((k + 1 : ℕ) : ℝ) + β) ^ (-p) ≤
      ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (x + β) ^ (-p) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hanti : AntitoneOn (fun x : ℝ ↦ (x + β) ^ (-p)) (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) (by linarith) (by linarith)
  have hcont : ContinuousOn (fun x : ℝ ↦ (x + β) ^ (-p))
      (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
    rw [Set.uIcc_of_le hk_le]
    intro x hx
    refine ContinuousAt.continuousWithinAt ?_
    exact ContinuousAt.rpow (continuousAt_id.add continuousAt_const) continuousAt_const
      (Or.inl (by linarith [hx.1]))
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ (((k + 1 : ℕ) : ℝ) + β) ^ (-p)) volume
      (k : ℝ) ((k + 1 : ℕ) : ℝ) := intervalIntegrable_const
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ (x + β) ^ (-p)) volume
      (k : ℝ) ((k + 1 : ℕ) : ℝ) := hcont.intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on hk_le hint1 hint2 fun x hx ↦
    hanti ⟨hx.1, hx.2⟩ ⟨hk_le, le_rfl⟩ hx.2
  simpa using hmono

private lemma integral_add_rpow_neg_le_self {β p : ℝ} (hβ : 0 ≤ β) (hp : 0 ≤ p) {k : ℕ}
    (hk : 1 ≤ k) :
    ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (x + β) ^ (-p) ≤ ((k : ℝ) + β) ^ (-p) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hanti : AntitoneOn (fun x : ℝ ↦ (x + β) ^ (-p)) (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) (by linarith) (by linarith)
  have hcont : ContinuousOn (fun x : ℝ ↦ (x + β) ^ (-p))
      (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
    rw [Set.uIcc_of_le hk_le]
    intro x hx
    refine ContinuousAt.continuousWithinAt ?_
    exact ContinuousAt.rpow (continuousAt_id.add continuousAt_const) continuousAt_const
      (Or.inl (by linarith [hx.1]))
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ (x + β) ^ (-p)) volume
      (k : ℝ) ((k + 1 : ℕ) : ℝ) := hcont.intervalIntegrable
  have hint2 : IntervalIntegrable (fun _ : ℝ ↦ ((k : ℝ) + β) ^ (-p)) volume
      (k : ℝ) ((k + 1 : ℕ) : ℝ) := intervalIntegrable_const
  have hmono := intervalIntegral.integral_mono_on hk_le hint1 hint2 fun x hx ↦
    hanti ⟨le_rfl, hk_le⟩ ⟨hx.1, hx.2⟩ hx.1
  simpa using hmono

private lemma integral_add_const_rpow {β q : ℝ} (hβ : 0 ≤ β) (hq : q ≠ -1) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ x in (a : ℝ)..(b : ℝ), (x + β) ^ q =
      (((b : ℝ) + β) ^ (q + 1) - ((a : ℝ) + β) ^ (q + 1)) / (q + 1) := by
  have hcomp := intervalIntegral.integral_comp_add_right
    (fun y : ℝ ↦ y ^ q) β (a := (a : ℝ)) (b := (b : ℝ))
  have hno : (0 : ℝ) ∉ Set.uIcc ((a : ℝ) + β) ((b : ℝ) + β) := by
    rw [Set.uIcc_of_le (by gcongr)]
    rintro ⟨h0, _⟩
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
    linarith
  rw [hcomp, integral_rpow (Or.inr ⟨hq, hno⟩)]

private lemma integral_add_const_inv {β : ℝ} (hβ : 0 ≤ β) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ x in (a : ℝ)..(b : ℝ), (x + β) ^ (-1 : ℝ) =
      Real.log (((b : ℝ) + β) / ((a : ℝ) + β)) := by
  have hcomp := intervalIntegral.integral_comp_add_right
    (fun y : ℝ ↦ y ^ (-1 : ℝ)) β (a := (a : ℝ)) (b := (b : ℝ))
  have hno : (0 : ℝ) ∉ Set.uIcc ((a : ℝ) + β) ((b : ℝ) + β) := by
    rw [Set.uIcc_of_le (by gcongr)]
    rintro ⟨h0, _⟩
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
    linarith
  have heq : (fun y : ℝ ↦ y ^ (-1 : ℝ)) = fun y : ℝ ↦ y⁻¹ := by
    ext y; exact Real.rpow_neg_one y
  rw [hcomp, heq, integral_inv hno]

private lemma sum_integral_rpow_step {β q : ℝ} (hβ : 0 ≤ β) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (x + β) ^ q =
      ∫ x in (a : ℝ)..(b : ℝ), (x + β) ^ q := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m ham ih =>
    rw [Finset.sum_Ico_succ_top ham, ih]
    have hcont : ContinuousOn (fun x : ℝ ↦ (x + β) ^ q) (Set.Icc (a : ℝ) ((m + 1 : ℕ) : ℝ)) := by
      intro x hx
      refine ContinuousAt.continuousWithinAt ?_
      exact ContinuousAt.rpow (continuousAt_id.add continuousAt_const) continuousAt_const
        (Or.inl (by have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha; linarith [hx.1]))
    have ham_r : (a : ℝ) ≤ (m : ℝ) := by exact_mod_cast ham
    have hm1_r : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hint1 : IntervalIntegrable (fun x : ℝ ↦ (x + β) ^ q) volume (a : ℝ) (m : ℝ) :=
      (hcont.mono
        (Set.uIcc_subset_Icc ⟨le_rfl, ham_r.trans hm1_r⟩ ⟨ham_r, hm1_r⟩)).intervalIntegrable
    have hint2 : IntervalIntegrable (fun x : ℝ ↦ (x + β) ^ q) volume
        (m : ℝ) ((m + 1 : ℕ) : ℝ) :=
      (hcont.mono
        (Set.uIcc_subset_Icc ⟨ham_r, hm1_r⟩ ⟨ham_r.trans hm1_r, le_rfl⟩)).intervalIntegrable
    simpa only [Nat.cast_add, Nat.cast_one] using
      intervalIntegral.integral_add_adjacent_intervals hint1 hint2

/-- Integral-test tail bound for `∑' k, ((k + m : ℕ) : ℝ) ^ (-p)` when `1 < p` and `1 ≤ m`:
`∑' k, ((k + m : ℕ) : ℝ) ^ (-p) ≤ (1 + 1 / (p - 1)) * (m : ℝ) ^ (1 - p)`. -/
theorem tsum_rpow_neg_le {p : ℝ} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m) :
    ∑' k : ℕ, ((k + m : ℕ) : ℝ) ^ (-p) ≤ (1 + 1 / (p - 1)) * (m : ℝ) ^ (1 - p) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsum : Summable (fun k : ℕ ↦ ((k + m : ℕ) : ℝ) ^ (-p)) := by
    have hbase : Summable (fun k : ℕ ↦ ((k : ℝ) ^ p)⁻¹) := Real.summable_nat_rpow_inv.mpr hp
    have hshift := (summable_nat_add_iff (f := fun k : ℕ ↦ ((k : ℝ) ^ p)⁻¹) m).mpr hbase
    refine hshift.congr fun k ↦ ?_
    rw [Real.rpow_neg (by positivity)]
  have hpartial : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, ((k + m : ℕ) : ℝ) ^ (-p) ≤
        (1 + 1 / (p - 1)) * (m : ℝ) ^ (1 - p) := by
    intro N
    cases N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact mul_nonneg (by have : 0 < p - 1 := sub_pos.mpr hp; positivity)
        (Real.rpow_nonneg hm_pos.le _)
    | succ M =>
      have hreidx : ∑ k ∈ Finset.range (M + 1), ((k + m : ℕ) : ℝ) ^ (-p) =
          (m : ℝ) ^ (-p) + ∑ j ∈ Finset.Ico m (m + M), ((j + 1 : ℕ) : ℝ) ^ (-p) := by
        rw [Finset.sum_range_succ', Nat.zero_add, add_comm]
        congr 1
        have h1 : ∑ x ∈ Finset.range M, ((x + 1 + m : ℕ) : ℝ) ^ (-p) =
            ∑ x ∈ Finset.Ico 0 M, (((x + m) + 1 : ℕ) : ℝ) ^ (-p) := by
          rw [Nat.Ico_zero_eq_range]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          congr 2; omega
        rw [h1, Finset.sum_Ico_add' (f := fun j ↦ ((j + 1 : ℕ) : ℝ) ^ (-p)) 0 M m,
          Nat.zero_add, add_comm M m]
      have hsum_int : ∑ j ∈ Finset.Ico m (m + M), ((j + 1 : ℕ) : ℝ) ^ (-p) ≤
          ∫ x in (m : ℝ)..((m + M : ℕ) : ℝ), (x + 0) ^ (-p) := by
        calc ∑ j ∈ Finset.Ico m (m + M), ((j + 1 : ℕ) : ℝ) ^ (-p)
            ≤ ∑ j ∈ Finset.Ico m (m + M),
                ∫ x in (j : ℝ)..((j + 1 : ℕ) : ℝ), (x + 0) ^ (-p) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hj1 : 1 ≤ j := hm.trans (Finset.mem_Ico.mp hj).1
              simpa using inv_rpow_add_le_integral (β := 0) (p := p) le_rfl
                (zero_lt_one.trans hp).le hj1
          _ = ∫ x in (m : ℝ)..((m + M : ℕ) : ℝ), (x + 0) ^ (-p) :=
              sum_integral_rpow_step (β := 0) (q := -p) le_rfl hm (Nat.le_add_right m M)
      have hint_val : ∫ x in (m : ℝ)..((m + M : ℕ) : ℝ), (x + 0) ^ (-p) ≤
          (m : ℝ) ^ (1 - p) / (p - 1) := by
        rw [integral_add_const_rpow (β := 0) (q := -p) le_rfl (by linarith) hm
          (Nat.le_add_right m M)]
        simp only [add_zero]
        have heq : (-p + 1 : ℝ) = -(p - 1) := by ring
        rw [heq]
        have hpos1 : 0 < ((m + M : ℕ) : ℝ) ^ (-(p - 1)) :=
          Real.rpow_pos_of_pos (by positivity) _
        have halg : (((m + M : ℕ) : ℝ) ^ (-(p - 1)) - (m : ℝ) ^ (-(p - 1))) / (-(p - 1)) =
            ((m : ℝ) ^ (-(p - 1)) - ((m + M : ℕ) : ℝ) ^ (-(p - 1))) / (p - 1) := by
          field_simp; ring
        rw [halg, show 1 - p = -(p - 1) by ring]
        exact div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hp).le
      have hm_le1 : (m : ℝ) ^ (-p) ≤ (m : ℝ) ^ (1 - p) := by
        have h1m : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        exact Real.rpow_le_rpow_of_exponent_le h1m (by linarith)
      linarith [hreidx, hsum_int, hint_val, hm_le1,
        show (1 + 1 / (p - 1)) * (m : ℝ) ^ (1 - p) =
          (m : ℝ) ^ (1 - p) + (m : ℝ) ^ (1 - p) / (p - 1) by ring]
  exact le_of_tendsto (Summable.hasSum hsum).tendsto_sum_nat (Eventually.of_forall hpartial)

/-! ### Polynomial and harmonic step-size schedule verifications -/

/-- Polynomial step-size schedule `k ↦ α / (k + β)^γ` used in `coro:local-rate`. -/
def polyStepSchedule (α β γ : ℝ) (k : ℕ) : ℝ :=
  α / ((k : ℝ) + β) ^ γ

lemma polyStepSchedule_apply (α β γ : ℝ) (k : ℕ) :
    polyStepSchedule α β γ k = α / ((k : ℝ) + β) ^ γ := by
  rfl

lemma polyStepSchedule_pos {α β γ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) {k : ℕ} (hk : 1 ≤ k) :
    0 < polyStepSchedule α β γ k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [polyStepSchedule_apply]
  positivity

/-- For `α > 0`, `β ≥ 0`, and `γ ∈ (1/2, 1]`, `polyStepSchedule α β γ` is a basic step-size
sequence (`IsBasicStepSize`). -/
theorem isBasicStepSize_polyStepSchedule {α β γ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hγ1 : 1 / 2 < γ) (hγ2 : γ ≤ 1) :
    IsBasicStepSize (polyStepSchedule α β γ) := by
  refine isBasicStepSize_iff.mpr ⟨fun k hk ↦ polyStepSchedule_pos hα hβ hk, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
    have hγ0 : 0 ≤ γ := by linarith
    dsimp [polyStepSchedule]
    exact div_le_div_of_nonneg_left hα.le (Real.rpow_pos_of_pos (by positivity) γ)
      (Real.rpow_le_rpow (by positivity) (by gcongr) hγ0)
  · intro hs
    have hshift := (summable_nat_add_iff (f := polyStepSchedule α β γ) 1).mpr hs
    have hcomp : Summable (fun k : ℕ ↦ α / ((k : ℝ) + (β + 1))) := by
      refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hshift
      dsimp [polyStepSchedule]
      have hge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + β := by push_cast; linarith
      have heq : ((k : ℝ) + (β + 1)) = ((k + 1 : ℕ) : ℝ) + β := by push_cast; ring
      rw [heq]
      refine div_le_div_of_nonneg_left hα.le (by positivity) ?_
      simpa using Real.rpow_le_rpow_of_exponent_le hge1 hγ2
    have hrm := isRobbinsMonroStepSize_polyStepSize_one hα (by linarith : 0 < β + 1)
    apply hrm.not_summable
    refine hcomp.congr fun k ↦ ?_
    rw [polyStepSize_apply, Real.rpow_one]
  · have h2γ : 1 < 2 * γ := by linarith
    have hbase : Summable (fun k : ℕ ↦ α ^ 2 * ((k + 1 : ℕ) : ℝ) ^ (-(2 * γ))) := by
      have h0 : Summable (fun k : ℕ ↦ ((k : ℝ) ^ (2 * γ))⁻¹) :=
        Real.summable_nat_rpow_inv.mpr h2γ
      have h1 := ((summable_nat_add_iff (f := fun k : ℕ ↦ ((k : ℝ) ^ (2 * γ))⁻¹) 1).mpr h0).mul_left
        (α ^ 2)
      refine h1.congr fun k ↦ ?_
      rw [Real.rpow_neg (by positivity)]
    refine (summable_nat_add_iff (f := fun k ↦ polyStepSchedule α β γ k ^ 2) 1).mp ?_
    refine Summable.of_nonneg_of_le (fun k ↦ sq_nonneg _) (fun k ↦ ?_) hbase
    dsimp [polyStepSchedule]
    have hpos1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hle : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + β := by linarith
    have hrpow : (((k + 1 : ℕ) : ℝ) ^ (2 * γ)) ≤ (((k + 1 : ℕ) : ℝ) + β) ^ (2 * γ) :=
      Real.rpow_le_rpow hpos1.le hle (by positivity)
    calc (α / (((k + 1 : ℕ) : ℝ) + β) ^ γ) ^ 2
        = α ^ 2 / ((((k + 1 : ℕ) : ℝ) + β) ^ γ) ^ 2 := by ring
      _ = α ^ 2 / (((k + 1 : ℕ) : ℝ) + β) ^ (2 * γ) := by
          rw [← Real.rpow_natCast ((((k + 1 : ℕ) : ℝ) + β) ^ γ) 2,
            ← Real.rpow_mul (by positivity), Nat.cast_ofNat, mul_comm γ 2]
      _ ≤ α ^ 2 / ((k + 1 : ℕ) : ℝ) ^ (2 * γ) :=
          div_le_div_of_nonneg_left (sq_nonneg α) (Real.rpow_pos_of_pos hpos1 _) hrpow
      _ = α ^ 2 * ((k + 1 : ℕ) : ℝ) ^ (-(2 * γ)) := by
          rw [Real.rpow_neg hpos1.le, div_eq_mul_inv]

/-- Lower bound on `timeClock (polyStepSchedule α β γ) k` for `γ ∈ (0, 1)`, `α > 0`, `β ≥ 0`:
there is `c > 0` such that eventually `c * k ^ (1 - γ) ≤ timeClock (polyStepSchedule α β γ) k`. -/
theorem timeClock_polyStepSchedule_eventually_ge {α β γ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ c > 0, ∀ᶠ k : ℕ in atTop,
      c * (k : ℝ) ^ (1 - γ) ≤ timeClock (polyStepSchedule α β γ) k := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hq : -γ ≠ -1 := by linarith
  have hbound : ∀ k ≥ 1,
      (α / (1 - γ)) * ((((k + 1 : ℕ) : ℝ) + β) ^ (1 - γ) - (1 + β) ^ (1 - γ)) ≤
        timeClock (polyStepSchedule α β γ) k := by
    intro k hk
    rw [timeClock_def, timeScale_def]
    have hsum_int :
        ∑ i ∈ Finset.Ico 1 (k + 1),
            ∫ x in (i : ℝ)..((i + 1 : ℕ) : ℝ), (x + β) ^ (-γ) ≤
          ∑ i ∈ Finset.Ico 1 (k + 1), (((i : ℝ) + β) ^ γ)⁻¹ := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
      have hi_pos : (0 : ℝ) < (i : ℝ) + β := by positivity
      simpa [Real.rpow_neg hi_pos.le] using integral_add_rpow_neg_le_self hβ hγ0.le hi1
    have hint_eq :
        ∑ i ∈ Finset.Ico 1 (k + 1),
            ∫ x in (i : ℝ)..((i + 1 : ℕ) : ℝ), (x + β) ^ (-γ) =
          ((((k + 1 : ℕ) : ℝ) + β) ^ (1 - γ) - (1 + β) ^ (1 - γ)) / (1 - γ) := by
      rw [sum_integral_rpow_step hβ le_rfl (Nat.le_add_left 1 k),
        integral_add_const_rpow hβ hq le_rfl (Nat.le_add_left 1 k)]
      simp [sub_eq_add_neg, add_comm]
    have hmul := mul_le_mul_of_nonneg_left (hint_eq ▸ hsum_int) hα.le
    calc (α / (1 - γ)) * ((((k + 1 : ℕ) : ℝ) + β) ^ (1 - γ) - (1 + β) ^ (1 - γ))
        = α * (((((k + 1 : ℕ) : ℝ) + β) ^ (1 - γ) - (1 + β) ^ (1 - γ)) / (1 - γ)) := by ring
      _ ≤ α * ∑ i ∈ Finset.Ico 1 (k + 1), (((i : ℝ) + β) ^ γ)⁻¹ := hmul
      _ = ∑ i ∈ Finset.Ico 1 (k + 1), polyStepSchedule α β γ i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [polyStepSchedule, div_eq_mul_inv]
  let c : ℝ := α / (2 * (1 - γ))
  have hc : 0 < c := by positivity
  refine ⟨c, hc, ?_⟩
  have htop : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (1 - γ)) atTop atTop :=
    tendsto_rpow_atTop h1γ |>.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,
    htop.eventually (eventually_ge_atTop (2 * (1 + β) ^ (1 - γ)))] with k hk hbig
  have h1 : (1 + β) ^ (1 - γ) ≤ (1 / 2 : ℝ) * (k : ℝ) ^ (1 - γ) := by linarith
  have h2 : (k : ℝ) ^ (1 - γ) ≤ (((k + 1 : ℕ) : ℝ) + β) ^ (1 - γ) := by
    apply Real.rpow_le_rpow (Nat.cast_nonneg k) _ h1γ.le
    push_cast
    linarith
  have h3 : (1 / 2 : ℝ) * (k : ℝ) ^ (1 - γ) ≤
      (((k + 1 : ℕ) : ℝ) + β) ^ (1 - γ) - (1 + β) ^ (1 - γ) := by linarith
  have hmul : c * (k : ℝ) ^ (1 - γ) ≤
      (α / (1 - γ)) * ((((k + 1 : ℕ) : ℝ) + β) ^ (1 - γ) - (1 + β) ^ (1 - γ)) := by
    calc c * (k : ℝ) ^ (1 - γ)
        = (α / (1 - γ)) * ((1 / 2 : ℝ) * (k : ℝ) ^ (1 - γ)) := by
          dsimp [c]; field_simp
      _ ≤ (α / (1 - γ)) * ((((k + 1 : ℕ) : ℝ) + β) ^ (1 - γ) - (1 + β) ^ (1 - γ)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
  exact hmul.trans (hbound k hk)

/-- Upper bound on `timeClock (polyStepSchedule α β γ) k` for `γ ∈ (0, 1)`, `α > 0`, `β ≥ 0`:
`timeClock (polyStepSchedule α β γ) =O[atTop] fun k ↦ (k : ℝ) ^ (1 - γ)`. -/
theorem timeClock_polyStepSchedule_isBigO {α β γ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    timeClock (polyStepSchedule α β γ) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (1 - γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hq : -γ ≠ -1 := by linarith
  have hbound : ∀ k ≥ 1,
      timeClock (polyStepSchedule α β γ) k ≤
        α / (1 + β) ^ γ + (α / (1 - γ)) * ((k : ℝ) + β) ^ (1 - γ) := by
    intro k hk
    rw [timeClock_def, timeScale_def, Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k + 1),
      show (1 + 1 : ℕ) = 2 from rfl]
    have hfirst : polyStepSchedule α β γ 1 = α / (1 + β) ^ γ := by
      simp [polyStepSchedule]
    have hrest :
        ∑ i ∈ Finset.Ico 2 (k + 1), polyStepSchedule α β γ i ≤
          α * ∫ x in ((1 : ℕ) : ℝ)..(k : ℝ), (x + β) ^ (-γ) := by
      have hreidx : ∑ i ∈ Finset.Ico 2 (k + 1), polyStepSchedule α β γ i =
          ∑ j ∈ Finset.Ico 1 k, polyStepSchedule α β γ (j + 1) := by
        rw [← Finset.sum_Ico_add' (f := fun j ↦ polyStepSchedule α β γ j) 1 k 1]
      rw [hreidx]
      have hsum_int :
          ∑ j ∈ Finset.Ico 1 k, (((j + 1 : ℕ) : ℝ) + β) ^ (-γ) ≤
            ∑ j ∈ Finset.Ico 1 k, ∫ x in (j : ℝ)..((j + 1 : ℕ) : ℝ), (x + β) ^ (-γ) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        exact inv_rpow_add_le_integral hβ hγ0.le (Finset.mem_Ico.mp hj).1
      rw [sum_integral_rpow_step hβ le_rfl hk] at hsum_int
      have hmul := mul_le_mul_of_nonneg_left hsum_int hα.le
      calc ∑ j ∈ Finset.Ico 1 k, polyStepSchedule α β γ (j + 1)
          = α * ∑ j ∈ Finset.Ico 1 k, (((j + 1 : ℕ) : ℝ) + β) ^ (-γ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hj1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) + β := by positivity
            rw [polyStepSchedule_apply, Real.rpow_neg hj1.le, div_eq_mul_inv]
        _ ≤ α * ∫ x in ((1 : ℕ) : ℝ)..(k : ℝ), (x + β) ^ (-γ) := hmul
    rw [integral_add_const_rpow hβ hq le_rfl hk] at hrest
    have hint_le : α * ((((k : ℝ) + β) ^ (-γ + 1) - (((1 : ℕ) : ℝ) + β) ^ (-γ + 1)) / (-γ + 1)) ≤
        (α / (1 - γ)) * ((k : ℝ) + β) ^ (1 - γ) := by
      rw [show (-γ + 1 : ℝ) = 1 - γ by ring, Nat.cast_one]
      have hnn : 0 ≤ ((1 : ℝ) + β) ^ (1 - γ) := Real.rpow_nonneg (by positivity) _
      calc α * ((((k : ℝ) + β) ^ (1 - γ) - ((1 : ℝ) + β) ^ (1 - γ)) / (1 - γ))
          ≤ α * (((k : ℝ) + β) ^ (1 - γ) / (1 - γ)) := by gcongr; linarith
        _ = (α / (1 - γ)) * ((k : ℝ) + β) ^ (1 - γ) := by ring
    linarith [hfirst, hrest, hint_le]
  have h1_bigO : (fun _ : ℕ ↦ α / (1 + β) ^ γ) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (1 - γ) := by
    refine Asymptotics.isBigO_iff.mpr ⟨α / (1 + β) ^ γ, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hrpow_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ (1 - γ) := Real.one_le_rpow hk1 h1γ.le
    have hc_nn : 0 ≤ α / (1 + β) ^ γ := by positivity
    rw [Real.norm_of_nonneg hc_nn, Real.norm_of_nonneg (zero_le_one.trans hrpow_ge1)]
    exact le_mul_of_one_le_right hc_nn hrpow_ge1
  have h2_bigO : (fun k : ℕ ↦ ((k : ℝ) + β) ^ (1 - γ)) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (1 - γ) := by
    refine Asymptotics.isBigO_iff.mpr ⟨(2 : ℝ) ^ (1 - γ), ?_⟩
    filter_upwards [eventually_ge_atTop (Nat.ceil β + 1)] with k hk
    have hβ_le : β ≤ (k : ℝ) := by
      have : (Nat.ceil β : ℝ) ≤ k := by exact_mod_cast (le_trans (Nat.le_succ _) hk)
      linarith [Nat.le_ceil β]
    have hk_pos : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      Real.norm_of_nonneg (Real.rpow_nonneg hk_pos _)]
    calc ((k : ℝ) + β) ^ (1 - γ)
        ≤ (2 * (k : ℝ)) ^ (1 - γ) :=
          Real.rpow_le_rpow (by positivity) (by linarith) h1γ.le
      _ = (2 : ℝ) ^ (1 - γ) * (k : ℝ) ^ (1 - γ) :=
          Real.mul_rpow zero_le_two hk_pos
  have h3_bigO := h1_bigO.add (h2_bigO.const_mul_left (α / (1 - γ)))
  refine Asymptotics.IsBigO.trans ?_ h3_bigO
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hnn1 : 0 ≤ timeClock (polyStepSchedule α β γ) k :=
    timeClock_nonneg (fun i hi ↦ (polyStepSchedule_pos hα hβ hi).le) k
  have hnn2 : 0 ≤ α / (1 + β) ^ γ + α / (1 - γ) * ((k : ℝ) + β) ^ (1 - γ) := by positivity
  rw [one_mul, Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn2]
  exact hbound k hk

/-- Summability of
`k ↦ polyStepSchedule α β γ k ^ 2 * (timeClock (polyStepSchedule α β γ) k ^ r) ^ 2`
when `γ ∈ (2/3, 1)`, `α > 0`, `β ≥ 0`, `0 ≤ r`, and `r < (2 * γ - 1) / (2 * (1 - γ))`. -/
theorem summable_polyStepSchedule_sq_mul_rpow {α β γ r : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hγ0 : 2 / 3 < γ) (hγ1 : γ < 1) (hr0 : 0 ≤ r) (hr : r < (2 * γ - 1) / (2 * (1 - γ))) :
    Summable (fun k : ℕ ↦
      polyStepSchedule α β γ k ^ 2 * (timeClock (polyStepSchedule α β γ) k ^ r) ^ 2) := by
  have hγpos : 0 < γ := by linarith
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hpow_gt : 1 < 2 * γ - 2 * (1 - γ) * r := by
    have hmul := (lt_div_iff₀ (mul_pos zero_lt_two h1γ)).mp hr
    linarith
  obtain ⟨C, hC, hC_ev⟩ := Asymptotics.isBigO_iff'.mp
    (timeClock_polyStepSchedule_isBigO hα hβ hγpos hγ1)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hC_ev
  let p : ℝ := 2 * γ - 2 * (1 - γ) * r
  have hsum_tail : Summable (fun k : ℕ ↦ (α * C ^ r) ^ 2 * ((k : ℝ) ^ p)⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr hpow_gt).mul_left ((α * C ^ r) ^ 2)
  rw [← summable_nat_add_iff (max N 1)]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun k ↦ ?_) ((summable_nat_add_iff (max N 1)).mpr hsum_tail)
  let m : ℕ := k + max N 1
  have hmN : N ≤ m := (le_max_left N 1).trans (Nat.le_add_left _ k)
  have hm1 : 1 ≤ m := (le_max_right N 1).trans (Nat.le_add_left _ k)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hclk_nn : 0 ≤ timeClock (polyStepSchedule α β γ) m :=
    timeClock_nonneg (fun i hi ↦ (polyStepSchedule_pos hα hβ hi).le) m
  have hclk_le : timeClock (polyStepSchedule α β γ) m ≤ C * (m : ℝ) ^ (1 - γ) := by
    have h1 := hN m hmN
    rwa [Real.norm_of_nonneg hclk_nn,
      Real.norm_of_nonneg (Real.rpow_nonneg hm_pos.le _)] at h1
  have hα_le : polyStepSchedule α β γ m ≤ α * (m : ℝ) ^ (-γ) := by
    dsimp [polyStepSchedule]
    rw [Real.rpow_neg hm_pos.le, div_eq_mul_inv]
    gcongr
    linarith
  have hrpow_le : timeClock (polyStepSchedule α β γ) m ^ r ≤
      C ^ r * (m : ℝ) ^ ((1 - γ) * r) := by
    calc timeClock (polyStepSchedule α β γ) m ^ r
        ≤ (C * (m : ℝ) ^ (1 - γ)) ^ r := Real.rpow_le_rpow hclk_nn hclk_le hr0
      _ = C ^ r * ((m : ℝ) ^ (1 - γ)) ^ r := Real.mul_rpow hC.le (Real.rpow_nonneg hm_pos.le _)
      _ = C ^ r * (m : ℝ) ^ ((1 - γ) * r) := by rw [Real.rpow_mul hm_pos.le]
  calc polyStepSchedule α β γ m ^ 2 * (timeClock (polyStepSchedule α β γ) m ^ r) ^ 2
      ≤ (α * (m : ℝ) ^ (-γ)) ^ 2 * (C ^ r * (m : ℝ) ^ ((1 - γ) * r)) ^ 2 := by
        refine mul_le_mul (pow_le_pow_left₀ (polyStepSchedule_pos hα hβ hm1).le hα_le 2)
          (pow_le_pow_left₀ (Real.rpow_nonneg hclk_nn r) hrpow_le 2)
          (sq_nonneg _) (sq_nonneg _)
    _ = (α * C ^ r) ^ 2 * (((m : ℝ) ^ (-γ)) ^ 2 * ((m : ℝ) ^ ((1 - γ) * r)) ^ 2) := by ring
    _ = (α * C ^ r) ^ 2 * ((m : ℝ) ^ p)⁻¹ := by
        congr 1
        rw [← Real.rpow_natCast ((m : ℝ) ^ (-γ)) 2, ← Real.rpow_mul hm_pos.le,
          ← Real.rpow_natCast ((m : ℝ) ^ ((1 - γ) * r)) 2, ← Real.rpow_mul hm_pos.le,
          ← Real.rpow_add hm_pos, ← Real.rpow_neg hm_pos.le]
        congr 2
        dsimp [p]
        ring

/-- Logarithmic upper and lower bounds for the cumulative harmonic clock
`timeClock (polyStepSchedule α β 1) k` when `α > 0` and `β ≥ 0`. -/
theorem timeClock_harmonic_bounds {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) {k : ℕ} (hk : 1 ≤ k) :
    α * Real.log (((k + 1 : ℕ) : ℝ) + β) - α * Real.log (1 + β) ≤
      timeClock (polyStepSchedule α β 1) k ∧
    timeClock (polyStepSchedule α β 1) k ≤
      α / (1 + β) + α * Real.log ((k : ℝ) + β) - α * Real.log (1 + β) := by
  have h1β : 0 < 1 + β := by linarith
  have hk1β : 0 < ((k + 1 : ℕ) : ℝ) + β := by positivity
  have hkβ : 0 < (k : ℝ) + β := by positivity
  constructor
  · rw [timeClock_def, timeScale_def]
    have hsum_int :
        ∑ i ∈ Finset.Ico 1 (k + 1),
            ∫ x in (i : ℝ)..((i + 1 : ℕ) : ℝ), (x + β) ^ (-1 : ℝ) ≤
          ∑ i ∈ Finset.Ico 1 (k + 1), (((i : ℝ) + β) ^ (1 : ℝ))⁻¹ := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
      simpa [Real.rpow_neg_one, Real.rpow_one] using
        integral_add_rpow_neg_le_self hβ zero_le_one hi1
    rw [sum_integral_rpow_step hβ le_rfl (Nat.le_add_left 1 k),
      integral_add_const_inv hβ le_rfl (Nat.le_add_left 1 k), Nat.cast_one] at hsum_int
    have hlog : Real.log ((((k + 1 : ℕ) : ℝ) + β) / (1 + β)) =
        Real.log (((k + 1 : ℕ) : ℝ) + β) - Real.log (1 + β) := by
      simpa using Real.log_div hk1β.ne' h1β.ne'
    rw [hlog] at hsum_int
    have hmul := mul_le_mul_of_nonneg_left hsum_int hα.le
    calc α * Real.log (((k + 1 : ℕ) : ℝ) + β) - α * Real.log (1 + β)
        = α * (Real.log (((k + 1 : ℕ) : ℝ) + β) - Real.log (1 + β)) := by ring
      _ ≤ α * ∑ i ∈ Finset.Ico 1 (k + 1), (((i : ℝ) + β) ^ (1 : ℝ))⁻¹ := hmul
      _ = ∑ i ∈ Finset.Ico 1 (k + 1), polyStepSchedule α β 1 i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [polyStepSchedule, div_eq_mul_inv]
  · rw [timeClock_def, timeScale_def, Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k + 1),
      show (1 + 1 : ℕ) = 2 from rfl]
    have hreidx : ∑ i ∈ Finset.Ico 2 (k + 1), polyStepSchedule α β 1 i =
        ∑ j ∈ Finset.Ico 1 k, polyStepSchedule α β 1 (j + 1) := by
      rw [← Finset.sum_Ico_add' (f := fun j ↦ polyStepSchedule α β 1 j) 1 k 1]
    have hsum_int :
        ∑ j ∈ Finset.Ico 1 k, (((j + 1 : ℕ) : ℝ) + β) ^ (-1 : ℝ) ≤
          ∑ j ∈ Finset.Ico 1 k, ∫ x in (j : ℝ)..((j + 1 : ℕ) : ℝ), (x + β) ^ (-1 : ℝ) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      exact inv_rpow_add_le_integral hβ zero_le_one (Finset.mem_Ico.mp hj).1
    rw [sum_integral_rpow_step hβ le_rfl hk, integral_add_const_inv hβ le_rfl hk,
      Nat.cast_one] at hsum_int
    have hlog : Real.log (((k : ℝ) + β) / (1 + β)) =
        Real.log ((k : ℝ) + β) - Real.log (1 + β) := by
      simpa using Real.log_div hkβ.ne' h1β.ne'
    rw [hlog] at hsum_int
    have hmul := mul_le_mul_of_nonneg_left hsum_int hα.le
    have hrest : ∑ i ∈ Finset.Ico 2 (k + 1), polyStepSchedule α β 1 i ≤
        α * Real.log ((k : ℝ) + β) - α * Real.log (1 + β) := by
      calc ∑ i ∈ Finset.Ico 2 (k + 1), polyStepSchedule α β 1 i
          = α * ∑ j ∈ Finset.Ico 1 k, (((j + 1 : ℕ) : ℝ) + β) ^ (-1 : ℝ) := by
            rw [hreidx, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [polyStepSchedule, Real.rpow_neg_one, Real.rpow_one, div_eq_mul_inv]
        _ ≤ α * (Real.log ((k : ℝ) + β) - Real.log (1 + β)) := hmul
        _ = α * Real.log ((k : ℝ) + β) - α * Real.log (1 + β) := by ring
    have hfirst : polyStepSchedule α β 1 1 = α / (1 + β) := by
      simp [polyStepSchedule]
    linarith

/-- Summability of `k ↦ polyStepSchedule α β 1 k ^ 2 * g (timeClock (polyStepSchedule α β 1) k) ^ 2`
with `g(x) = x ^ (-p) * exp(x / (2 * α))` for `α > 0`, `β ≥ 0`, and `p > 1 / 2`, using the
Bertrand series test (`Real.summable_bertrand_iff`). -/
theorem summable_harmonic_exp_sq {α β p : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hp : 1 / 2 < p) :
    Summable (fun k : ℕ ↦
      polyStepSchedule α β 1 k ^ 2 *
        (timeClock (polyStepSchedule α β 1) k ^ (-p) *
          Real.exp (timeClock (polyStepSchedule α β 1) k / (2 * α))) ^ 2) := by
  have hp2 : 1 < 2 * p := by linarith
  have hbertrand : Summable (fun n : ℕ ↦ 1 / ((n + 2 : ℝ) * Real.log (n + 2) ^ (2 * p))) :=
    Real.summable_bertrand_iff.mpr hp2
  let k₀ : ℕ := max (Nat.ceil (1 + β) ^ 2 + 2) (Nat.ceil β + 2)
  let C : ℝ := α ^ 2 * (α / 2) ^ (-(2 * p)) * Real.exp (1 / (1 + β)) / (1 + β)
  have hshift_bertrand :
      Summable (fun k : ℕ ↦ C * (1 / ((k + k₀ : ℝ) * Real.log (k + k₀) ^ (2 * p)))) := by
    have hk₀_ge2 : 2 ≤ k₀ := le_trans (Nat.le_add_left 2 _) (le_max_right _ _)
    let s : ℕ := k₀ - 2
    have h0 := ((summable_nat_add_iff (f := fun n : ℕ ↦
      1 / ((n + 2 : ℝ) * Real.log (n + 2) ^ (2 * p))) s).mpr hbertrand).mul_left C
    refine h0.congr fun k ↦ ?_
    have hcast : ((k + s : ℕ) : ℝ) + 2 = (k : ℝ) + k₀ := by
      have : k + s + 2 = k + k₀ := by omega
      exact_mod_cast this
    rw [hcast]
  rw [← summable_nat_add_iff k₀]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hshift_bertrand
  let m : ℕ := k + k₀
  have hm_ge_k₀ : k₀ ≤ m := Nat.le_add_left _ k
  have hm1 : 1 ≤ m := by omega
  have hbounds := timeClock_harmonic_bounds hα hβ hm1
  have hm_ge_sq : (1 + β) ^ 2 ≤ (m : ℝ) := by
    have hceil : (Nat.ceil (1 + β) : ℝ) ^ 2 ≤ (m : ℝ) := by
      have : Nat.ceil (1 + β) ^ 2 ≤ m := by omega
      exact_mod_cast this
    exact (pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) 2).trans hceil
  have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
  have hlogm_pos : 0 < Real.log m := Real.log_pos (by linarith)
  have h1β_pos : 0 < 1 + β := by linarith
  have hsqrt_m : (1 + β) ≤ √(m : ℝ) := by
    calc 1 + β = √((1 + β) ^ 2) := (Real.sqrt_sq h1β_pos.le).symm
      _ ≤ √(m : ℝ) := Real.sqrt_le_sqrt hm_ge_sq
  have hlog_cmp : Real.log (1 + β) ≤ (1 / 2) * Real.log (m : ℝ) := by
    calc Real.log (1 + β) ≤ Real.log (√(m : ℝ)) := Real.log_le_log h1β_pos hsqrt_m
      _ = (1 / 2) * Real.log (m : ℝ) := by
          rw [Real.sqrt_eq_rpow, Real.log_rpow (by positivity)]
  have hclk_lower : (α / 2) * Real.log (m : ℝ) ≤ timeClock (polyStepSchedule α β 1) m := by
    have hlog_mono : Real.log (m : ℝ) ≤ Real.log (((m + 1 : ℕ) : ℝ) + β) := by
      apply Real.log_le_log (by positivity)
      push_cast; linarith
    have h1 := mul_le_mul_of_nonneg_left hlog_mono hα.le
    have h2 := mul_le_mul_of_nonneg_left hlog_cmp hα.le
    linarith [hbounds.1]
  have hclk_pos : 0 < timeClock (polyStepSchedule α β 1) m :=
    mul_pos (half_pos hα) hlogm_pos |>.trans_le hclk_lower
  have hexp_bound :
      Real.exp (timeClock (polyStepSchedule α β 1) m / (2 * α)) ^ 2 ≤
        Real.exp (1 / (1 + β)) * ((m : ℝ) + β) / (1 + β) := by
    rw [sq, ← Real.exp_add, show timeClock (polyStepSchedule α β 1) m / (2 * α) +
        timeClock (polyStepSchedule α β 1) m / (2 * α) =
        timeClock (polyStepSchedule α β 1) m / α by ring]
    have harg : timeClock (polyStepSchedule α β 1) m / α ≤
        1 / (1 + β) + Real.log (((m : ℝ) + β) / (1 + β)) := by
      have hdiv := div_le_div_of_nonneg_right hbounds.2 hα.le
      have halg : (α / (1 + β) + α * Real.log ((m : ℝ) + β) - α * Real.log (1 + β)) / α =
          1 / (1 + β) + (Real.log ((m : ℝ) + β) - Real.log (1 + β)) := by
        field_simp [hα.ne']
        ring
      rw [halg, ← Real.log_div (by positivity) h1β_pos.ne'] at hdiv
      exact hdiv
    calc Real.exp (timeClock (polyStepSchedule α β 1) m / α)
        ≤ Real.exp (1 / (1 + β) + Real.log (((m : ℝ) + β) / (1 + β))) := Real.exp_le_exp.mpr harg
      _ = Real.exp (1 / (1 + β)) * Real.exp (Real.log (((m : ℝ) + β) / (1 + β))) :=
          Real.exp_add _ _
      _ = Real.exp (1 / (1 + β)) * (((m : ℝ) + β) / (1 + β)) := by
          rw [Real.exp_log (div_pos (by positivity) h1β_pos)]
      _ = Real.exp (1 / (1 + β)) * ((m : ℝ) + β) / (1 + β) := by ring
  have hrpow_bound :
      (timeClock (polyStepSchedule α β 1) m ^ (-p)) ^ 2 ≤
        (α / 2) ^ (-(2 * p)) * (Real.log (m : ℝ) ^ (2 * p))⁻¹ := by
    rw [← Real.rpow_natCast (_ ^ (-p)) 2, ← Real.rpow_mul hclk_pos.le, Nat.cast_ofNat]
    have hmul_exp : -p * 2 = -(2 * p) := by ring
    rw [hmul_exp]
    have h1 : timeClock (polyStepSchedule α β 1) m ^ (-(2 * p)) ≤
        ((α / 2) * Real.log (m : ℝ)) ^ (-(2 * p)) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos (half_pos hα) hlogm_pos) hclk_lower (by linarith)
    rw [Real.mul_rpow (half_pos hα).le hlogm_pos.le, Real.rpow_neg hlogm_pos.le] at h1
    exact h1
  have hm_le_mβ : (m : ℝ) ≤ (m : ℝ) + β := by linarith
  have hstep_sq : polyStepSchedule α β 1 m ^ 2 = α ^ 2 / ((m : ℝ) + β) ^ 2 := by
    simp [polyStepSchedule, div_pow]
  have hcomb :
      polyStepSchedule α β 1 m ^ 2 *
        (timeClock (polyStepSchedule α β 1) m ^ (-p) *
          Real.exp (timeClock (polyStepSchedule α β 1) m / (2 * α))) ^ 2 ≤
      C * (1 / ((m : ℝ) * Real.log (m : ℝ) ^ (2 * p))) := by
    have heq_sq : (timeClock (polyStepSchedule α β 1) m ^ (-p) *
          Real.exp (timeClock (polyStepSchedule α β 1) m / (2 * α))) ^ 2 =
        (timeClock (polyStepSchedule α β 1) m ^ (-p)) ^ 2 *
          Real.exp (timeClock (polyStepSchedule α β 1) m / (2 * α)) ^ 2 := by ring
    rw [hstep_sq, heq_sq]
    have hmβ_pos : (0 : ℝ) < (m : ℝ) + β := by positivity
    calc (α ^ 2 / ((m : ℝ) + β) ^ 2) *
          ((timeClock (polyStepSchedule α β 1) m ^ (-p)) ^ 2 *
            Real.exp (timeClock (polyStepSchedule α β 1) m / (2 * α)) ^ 2)
        ≤ (α ^ 2 / ((m : ℝ) + β) ^ 2) *
            (((α / 2) ^ (-(2 * p)) * (Real.log (m : ℝ) ^ (2 * p))⁻¹) *
              (Real.exp (1 / (1 + β)) * ((m : ℝ) + β) / (1 + β))) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul hrpow_bound hexp_bound (by positivity) (by positivity))
            (by positivity)
      _ = C * (1 / (((m : ℝ) + β) * Real.log (m : ℝ) ^ (2 * p))) := by
          dsimp [C]
          field_simp [hmβ_pos.ne', h1β_pos.ne']
      _ ≤ C * (1 / ((m : ℝ) * Real.log (m : ℝ) ^ (2 * p))) := by
          gcongr
  simpa only [m, Nat.cast_add] using hcomb

end Papers.arxiv_2405_16954
