module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Pironneau, "Numerical Simulation of
   Polarized Light and Temperature with a Refractive Interface", arXiv:2407.02108,
   https://arxiv.org/abs/2407.02108. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_02108.KernelIntegrability

import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic.FinCases

/-!
# Fresnel Cancellation, Monotonicity, and Maximum-Principle Bounds (Section 9.2)

Formalization of the Section 9.2 cancellation, linearity, nonnegativity, monotonicity, and uniform
a priori estimates for `gensolCombined` with the exact `[I_l, I_r]^T` Fresnel interface jump
`fresnelJumpIlIr` (`NotesVRRTE3.tex:994-1035`) of Olivier Pironneau, *"Numerical Simulation of
Polarized Light and Temperature with a Refractive Interface"* (`arXiv:2407.02108`), using standard
Lean axioms:

1. Nonnegativity, subtractivity, and boundedness of `pcBranchForward` and `pcBranchBackward`.
2. Cancellation of the `(Y - 1)` transmission term in `gensolCombined` with `fresnelJumpIlIr`
   (`gensolCombined_fresnelJumpIlIr_cancelled`), yielding non-negative multipliers everywhere.
3. Exact linearity (`gensolCombined_fresnelJumpIlIr_sub`), nonnegativity, monotonicity in boundary
   and source data (`gensolCombined_fresnelJumpIlIr_mono`), and the uniform bound `CB + 2 * CS / κ₀`
   (`gensolCombined_fresnelJumpIlIr_le`) via the Fresnel energy balance `X' + Y' = I`.
-/

public section

namespace Papers.arxiv_2407_02108
noncomputable section

open Matrix MeasureTheory Filter
open scoped Topology Interval

/-! ### 1. Private Integration and Branch Helpers -/

private lemma eval_intervalIntegral_fin2 {f : ℝ → Fin 2 → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (i : Fin 2) :
    (∫ x in a..b, f x) i = ∫ x in a..b, f x i := by
  let p := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
  simpa [p] using (p.intervalIntegral_comp_comm hf).symm

private lemma intervalIntegrable_fin2_iff {f : ℝ → Fin 2 → ℝ} {a b : ℝ} :
    IntervalIntegrable f volume a b ↔
      ∀ i : Fin 2, IntervalIntegrable (fun x ↦ f x i) volume a b := by
  simp only [intervalIntegrable_iff]; exact integrable_pi_iff

private lemma mono_Icc_kappa {κ : ℝ → ℝ} {a b p q : ℝ} (hab : a ≤ b)
    (hκ : IntervalIntegrable κ volume a b) (hp : p ∈ Set.Icc a b) (hq : q ∈ Set.Icc a b) :
    IntervalIntegrable κ volume p q :=
  hκ.mono_set (Set.uIcc_subset_uIcc (by rwa [Set.uIcc_of_le hab]) (by rwa [Set.uIcc_of_le hab]))

private lemma continuousOn_kappa_seg {κ : ℝ → ℝ} {a b : ℝ} (left? : Bool) (hab : a ≤ b)
    (hκ : IntervalIntegrable κ volume a b) :
    ContinuousOn (fun z' ↦ if left? then ∫ y in a..z', κ y else ∫ y in z'..b, κ y)
      (Set.Icc a b) := by
  have hprim := intervalIntegral.continuousOn_primitive_interval' hκ
    (by rw [Set.uIcc_of_le hab]; exact Set.left_mem_Icc.mpr hab)
  rw [Set.uIcc_of_le hab] at hprim
  cases left?
  · refine ((continuousOn_const (c := ∫ y in a..b, κ y)).sub hprim).congr fun z' hz' ↦ ?_
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (mono_Icc_kappa hab hκ (Set.left_mem_Icc.mpr hab) hz')
      (mono_Icc_kappa hab hκ hz' (Set.right_mem_Icc.mpr hab))
    simp only [Bool.false_eq_true, ↓reduceIte, Pi.sub_apply]; linarith
  · exact hprim.congr fun z' _ ↦ by simp

private lemma intervalIntegrable_exp_seg_src {κ : ℝ → ℝ} {S : ℝ → ℝ → Fin 2 → ℝ} {a b ν : ℝ}
    (left? : Bool) (hab : a ≤ b) (hκ : IntervalIntegrable κ volume a b)
    (hS : 0 < ν → IntervalIntegrable (fun z' ↦ S z' ν) volume a b) :
    IntervalIntegrable (fun z' ↦ Real.exp
      (-(if left? then ∫ y in a..z', κ y / ν else ∫ y in z'..b, κ y / ν)) •
        (if 0 < ν then ν⁻¹ • S z' ν else 0)) volume a b := by
  by_cases hν : 0 < ν
  · have hK := continuousOn_kappa_seg left? hab (hκ.div_const ν)
    have hcont : ContinuousOn (fun z' ↦ Real.exp
        (-(if left? then ∫ y in a..z', κ y / ν else ∫ y in z'..b, κ y / ν))) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      exact Real.continuous_exp.comp_continuousOn hK.neg
    refine (((hS hν).smul ν⁻¹).continuousOn_smul hcont).congr_ae (ae_of_all _ fun z' ↦ ?_)
    simp only [hν, ↓reduceIte]; rfl
  · simp [hν]

private lemma integral_exp_neg_div_le_inv {κ : ℝ → ℝ} {a b η κ₀ : ℝ} (left? : Bool) (hab : a ≤ b)
    (hη : 0 < η) (hκ₀ : 0 < κ₀) (hκ_lb : ∀ y ∈ Set.Icc a b, κ₀ ≤ κ y)
    (hκ_int : IntervalIntegrable κ volume a b) :
    ∫ z' in a..b, Real.exp (-(if left? then ∫ y in a..z', κ y / η else ∫ y in z'..b, κ y / η))
      * η⁻¹ ≤ κ₀⁻¹ := by
  let Kη : ℝ → ℝ := fun z' ↦ if left? then ∫ y in a..z', κ y / η else ∫ y in z'..b, κ y / η
  let L : ℝ → ℝ := fun z' ↦ if left? then z' - a else b - z'
  have hle : ∀ z' ∈ Set.Icc a b,
      Real.exp (-Kη z') * η⁻¹ ≤ Real.exp (-(L z' * (κ₀ / η))) * η⁻¹ := fun z' hz' ↦ by
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg ?_)) (inv_nonneg.mpr hη.le)
    cases left?
    · simpa [Kη, L, intervalIntegral.integral_const, smul_eq_mul, mul_div_assoc] using
        intervalIntegral.integral_mono_on hz'.2 intervalIntegrable_const
          ((mono_Icc_kappa hab hκ_int hz' (Set.right_mem_Icc.mpr hab)).div_const η)
          fun y hy ↦ div_le_div_of_nonneg_right (hκ_lb y ⟨hz'.1.trans hy.1, hy.2⟩) hη.le
    · simpa [Kη, L, intervalIntegral.integral_const, smul_eq_mul, mul_div_assoc] using
        intervalIntegral.integral_mono_on hz'.1 intervalIntegrable_const
          ((mono_Icc_kappa hab hκ_int (Set.left_mem_Icc.mpr hab) hz').div_const η)
          fun y hy ↦ div_le_div_of_nonneg_right (hκ_lb y ⟨hy.1, hy.2.trans hz'.2⟩) hη.le
  have hc1 : ContinuousOn (fun z' ↦ Real.exp (-Kη z') * η⁻¹) (Set.Icc a b) :=
    (Real.continuous_exp.comp_continuousOn
      (continuousOn_kappa_seg left? hab (hκ_int.div_const η)).neg).mul_const _
  have hc2 : ContinuousOn (fun z' ↦ Real.exp (-(L z' * (κ₀ / η))) * η⁻¹) (Set.Icc a b) := by
    cases left? <;> dsimp [L] <;> fun_prop
  have hd : ∀ z' ∈ Set.uIcc a b, HasDerivAt
      (fun t ↦ (if left? then -κ₀⁻¹ else κ₀⁻¹) * Real.exp (-(L t * (κ₀ / η))))
      (Real.exp (-(L z' * (κ₀ / η))) * η⁻¹) z' := fun z' _ ↦ by
    cases left? <;> dsimp [L]
    · have h1 : HasDerivAt (fun t ↦ -((b - t) * (κ₀ / η))) (κ₀ / η) z' := by
        simpa [Pi.neg_def] using
          ((((hasDerivAt_id z').const_sub b).mul_const (κ₀ / η)).neg).congr_deriv (by ring)
      refine (h1.exp.const_mul κ₀⁻¹).congr_deriv ?_; field_simp [hκ₀.ne', hη.ne']
    · have h1 : HasDerivAt (fun t ↦ -((t - a) * (κ₀ / η))) (-(κ₀ / η)) z' := by
        simpa [Pi.neg_def] using (((hasDerivAt_id z').sub_const a).mul_const (κ₀ / η)).neg
      refine (h1.exp.const_mul (-κ₀⁻¹)).congr_deriv ?_; field_simp [hκ₀.ne', hη.ne']
  have hmono := intervalIntegral.integral_mono_on hab (hc1.intervalIntegrable_of_Icc
    (μ := volume) hab) (hc2.intervalIntegrable_of_Icc (μ := volume) hab) hle
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hc2.intervalIntegrable_of_Icc (μ := volume) hab)] at hmono
  refine hmono.trans ?_; cases left? <;> simp [L] <;>
    nlinarith [inv_pos.mpr hκ₀, Real.exp_pos (-((b - a) * (κ₀ / η)))]

private lemma snellCos_mem_Icc01 {r μ : ℝ} (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) :
    snellCos r μ ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨snellCos_nonneg r μ, ?_⟩; rw [snellCos_apply, Real.sqrt_le_one]
  nlinarith [sq_nonneg r, show 0 ≤ 1 - μ ^ 2 by nlinarith [hμ.1, hμ.2] ]

/-! ### 2. Branch Positivity, Linearity, and Maximum-Principle Estimates -/

/-- Nonnegativity of `pcBranchForward` on `[a, b]` when inflow and source are nonnegative. -/
theorem pcBranchForward_nonneg {κ : ℝ → ℝ} {I0 : ℝ → Fin 2 → ℝ}
    {S : ℝ → ℝ → Fin 2 → ℝ} {a b ν : ℝ} (hab : a ≤ b) (hI0 : ∀ i, 0 ≤ I0 ν i)
    (hS : 0 < ν → ∀ z' ∈ Set.Icc a b, ∀ i, 0 ≤ S z' ν i) (i : Fin 2) :
    0 ≤ pcBranchForward κ I0 S a b ν i := by
  rw [pcBranchForward_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hν : 0 < ν
  · refine add_nonneg (mul_nonneg (Real.exp_pos _).le (hI0 i)) ?_
    by_cases hi : IntervalIntegrable (fun z' ↦ Real.exp (-∫ y in z'..b, κ y / ν) •
        (if 0 < ν then ν⁻¹ • S z' ν else 0)) volume a b
    · rw [eval_intervalIntegral_fin2 hi i]
      refine intervalIntegral.integral_nonneg hab fun z' hz' ↦ ?_
      simp only [hν, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (inv_nonneg.mpr hν.le) (hS hν z' hz' i))
    · rw [intervalIntegral.integral_undef hi]; simp
  · simp only [hν, ↓reduceIte, smul_zero, intervalIntegral.integral_zero, Pi.zero_apply, add_zero]
    exact mul_nonneg (Real.exp_pos _).le (hI0 i)

/-- Nonnegativity of `pcBranchBackward` on `[a, b]` when inflow and source are nonnegative. -/
theorem pcBranchBackward_nonneg {κ : ℝ → ℝ} {IZ : ℝ → Fin 2 → ℝ}
    {S : ℝ → ℝ → Fin 2 → ℝ} {a b ν : ℝ} (hab : a ≤ b) (hIZ : ∀ i, 0 ≤ IZ (-ν) i)
    (hS : 0 < ν → ∀ z' ∈ Set.Icc a b, ∀ i, 0 ≤ S z' ν i) (i : Fin 2) :
    0 ≤ pcBranchBackward κ IZ S a b ν i := by
  rw [pcBranchBackward_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hν : 0 < ν
  · refine add_nonneg (mul_nonneg (Real.exp_pos _).le (hIZ i)) ?_
    by_cases hi : IntervalIntegrable (fun z' ↦ Real.exp (-∫ y in a..z', κ y / ν) •
        (if 0 < ν then ν⁻¹ • S z' ν else 0)) volume a b
    · rw [eval_intervalIntegral_fin2 hi i]
      refine intervalIntegral.integral_nonneg hab fun z' hz' ↦ ?_
      simp only [hν, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (inv_nonneg.mpr hν.le) (hS hν z' hz' i))
    · rw [intervalIntegral.integral_undef hi]; simp
  · simp only [hν, ↓reduceIte, smul_zero, intervalIntegral.integral_zero, Pi.zero_apply, add_zero]
    exact mul_nonneg (Real.exp_pos _).le (hIZ i)

/-- Linearity of `pcBranchForward` under differences of boundary data and sources. -/
theorem pcBranchForward_sub {κ : ℝ → ℝ} {I01 I02 : ℝ → Fin 2 → ℝ}
    {S1 S2 : ℝ → ℝ → Fin 2 → ℝ} {a b ν : ℝ} (hab : a ≤ b)
    (hκ : IntervalIntegrable κ volume a b)
    (hS1 : 0 < ν → IntervalIntegrable (fun y ↦ S1 y ν) volume a b)
    (hS2 : 0 < ν → IntervalIntegrable (fun y ↦ S2 y ν) volume a b) :
    pcBranchForward κ I01 S1 a b ν - pcBranchForward κ I02 S2 a b ν =
      pcBranchForward κ (I01 - I02) (S1 - S2) a b ν := by
  have hi1 := intervalIntegrable_exp_seg_src (S := S1) false hab hκ hS1
  have hi2 := intervalIntegrable_exp_seg_src (S := S2) false hab hκ hS2
  simp only [Bool.false_eq_true, ↓reduceIte] at hi1 hi2
  simp only [pcBranchForward_apply, Pi.sub_apply, smul_sub]
  rw [show (Real.exp (-∫ y in a..b, κ y / ν) • I01 ν +
        ∫ z' in a..b, Real.exp (-∫ y in z'..b, κ y / ν) • (if 0 < ν then ν⁻¹ • S1 z' ν else 0)) -
      (Real.exp (-∫ y in a..b, κ y / ν) • I02 ν +
        ∫ z' in a..b, Real.exp (-∫ y in z'..b, κ y / ν) • (if 0 < ν then ν⁻¹ • S2 z' ν else 0)) =
      (Real.exp (-∫ y in a..b, κ y / ν) • I01 ν - Real.exp (-∫ y in a..b, κ y / ν) • I02 ν) +
      ((∫ z' in a..b, Real.exp (-∫ y in z'..b, κ y / ν) • (if 0 < ν then ν⁻¹ • S1 z' ν else 0)) -
       (∫ z' in a..b, Real.exp (-∫ y in z'..b, κ y / ν) • (if 0 < ν then ν⁻¹ • S2 z' ν else 0)))
    by abel, ← intervalIntegral.integral_sub hi1 hi2]
  have hsrc : (fun z' ↦ Real.exp (-∫ y in z'..b, κ y / ν) • (if 0 < ν then ν⁻¹ • S1 z' ν else 0) -
      Real.exp (-∫ y in z'..b, κ y / ν) • (if 0 < ν then ν⁻¹ • S2 z' ν else 0)) =
      fun z' ↦ Real.exp (-∫ y in z'..b, κ y / ν) •
        (if 0 < ν then ν⁻¹ • S1 z' ν - ν⁻¹ • S2 z' ν else 0) := by
    ext z' i; by_cases hν : 0 < ν <;> simp [hν]; ring
  rw [hsrc]

/-- Linearity of `pcBranchBackward` under differences of boundary data and sources. -/
theorem pcBranchBackward_sub {κ : ℝ → ℝ} {IZ1 IZ2 : ℝ → Fin 2 → ℝ}
    {S1 S2 : ℝ → ℝ → Fin 2 → ℝ} {a b ν : ℝ} (hab : a ≤ b)
    (hκ : IntervalIntegrable κ volume a b)
    (hS1 : 0 < ν → IntervalIntegrable (fun y ↦ S1 y ν) volume a b)
    (hS2 : 0 < ν → IntervalIntegrable (fun y ↦ S2 y ν) volume a b) :
    pcBranchBackward κ IZ1 S1 a b ν - pcBranchBackward κ IZ2 S2 a b ν =
      pcBranchBackward κ (IZ1 - IZ2) (S1 - S2) a b ν := by
  have hi1 := intervalIntegrable_exp_seg_src (S := S1) true hab hκ hS1
  have hi2 := intervalIntegrable_exp_seg_src (S := S2) true hab hκ hS2
  simp only [↓reduceIte] at hi1 hi2
  simp only [pcBranchBackward_apply, Pi.sub_apply, smul_sub]
  rw [show (Real.exp (-∫ y in a..b, κ y / ν) • IZ1 (-ν) +
        ∫ z' in a..b, Real.exp (-∫ y in a..z', κ y / ν) • (if 0 < ν then ν⁻¹ • S1 z' ν else 0)) -
      (Real.exp (-∫ y in a..b, κ y / ν) • IZ2 (-ν) +
        ∫ z' in a..b, Real.exp (-∫ y in a..z', κ y / ν) • (if 0 < ν then ν⁻¹ • S2 z' ν else 0)) =
      (Real.exp (-∫ y in a..b, κ y / ν) • IZ1 (-ν) -
        Real.exp (-∫ y in a..b, κ y / ν) • IZ2 (-ν)) +
      ((∫ z' in a..b, Real.exp (-∫ y in a..z', κ y / ν) • (if 0 < ν then ν⁻¹ • S1 z' ν else 0)) -
       (∫ z' in a..b, Real.exp (-∫ y in a..z', κ y / ν) • (if 0 < ν then ν⁻¹ • S2 z' ν else 0)))
    by abel, ← intervalIntegral.integral_sub hi1 hi2]
  have hsrc : (fun z' ↦ Real.exp (-∫ y in a..z', κ y / ν) • (if 0 < ν then ν⁻¹ • S1 z' ν else 0) -
      Real.exp (-∫ y in a..z', κ y / ν) • (if 0 < ν then ν⁻¹ • S2 z' ν else 0)) =
      fun z' ↦ Real.exp (-∫ y in a..z', κ y / ν) •
        (if 0 < ν then ν⁻¹ • S1 z' ν - ν⁻¹ • S2 z' ν else 0) := by
    ext z' i; by_cases hν : 0 < ν <;> simp [hν]; ring
  rw [hsrc]

private lemma branch_abs_le_core {κ : ℝ → ℝ} {S : ℝ → ℝ → Fin 2 → ℝ} {a b ν κ₀ CB CS : ℝ}
    (left? : Bool) (hab : a ≤ b) (hν0 : 0 ≤ ν) (hκ₀ : 0 < κ₀)
    (hκ_lb : ∀ y ∈ Set.Icc a b, κ₀ ≤ κ y) (hκ : IntervalIntegrable κ volume a b)
    (hv : ℝ) (hv_b : |hv| ≤ CB)
    (hS_int : 0 < ν → IntervalIntegrable (fun y ↦ S y ν) volume a b)
    (hS_b : 0 < ν → ∀ z' ∈ Set.Icc a b, ∀ i, |S z' ν i| ≤ CS) (hCS : 0 ≤ CS)
    (i : Fin 2) :
    |Real.exp (-∫ y in a..b, κ y / ν) * hv + (∫ z' in a..b, Real.exp
      (-(if left? then ∫ y in a..z', κ y / ν else ∫ y in z'..b, κ y / ν)) •
        (if 0 < ν then ν⁻¹ • S z' ν else 0)) i| ≤ CB + CS / κ₀ := by
  have hκ_nn : ∀ y ∈ Set.Icc a b, 0 ≤ κ y := fun y hy ↦ hκ₀.le.trans (hκ_lb y hy)
  have hexp1 : Real.exp (-∫ y in a..b, κ y / ν) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos]
    exact intervalIntegral.integral_nonneg hab fun y hy ↦ div_nonneg (hκ_nn y hy) hν0
  have hb0 : |Real.exp (-∫ y in a..b, κ y / ν) * hv| ≤ CB := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul hexp1 hv_b (abs_nonneg _) zero_le_one).trans_eq (one_mul CB)
  by_cases hν : 0 < ν
  · have hi := intervalIntegrable_exp_seg_src left? hab hκ hS_int
    rw [eval_intervalIntegral_fin2 hi i]
    have hi_i := (intervalIntegrable_fin2_iff.mp hi) i
    have hKcont : ContinuousOn (fun z' ↦ Real.exp (-(if left? then ∫ y in a..z', κ y / ν
        else ∫ y in z'..b, κ y / ν)) * ν⁻¹) (Set.Icc a b) :=
      (Real.continuous_exp.comp_continuousOn
        (continuousOn_kappa_seg left? hab (hκ.div_const ν)).neg).mul_const _
    have hK_int : IntervalIntegrable (fun z' ↦ Real.exp (-(if left? then ∫ y in a..z', κ y / ν
        else ∫ y in z'..b, κ y / ν)) * ν⁻¹) volume a b := hKcont.intervalIntegrable_of_Icc hab
    have hbs : |∫ z' in a..b, (Real.exp (-(if left? then ∫ y in a..z', κ y / ν
        else ∫ y in z'..b, κ y / ν)) • (if 0 < ν then ν⁻¹ • S z' ν else 0)) i| ≤ CS / κ₀ := by
      have h1 : |∫ z' in a..b, (Real.exp (-(if left? then ∫ y in a..z', κ y / ν
          else ∫ y in z'..b, κ y / ν)) • (if 0 < ν then ν⁻¹ • S z' ν else 0)) i| ≤
          ∫ z' in a..b, |(Real.exp (-(if left? then ∫ y in a..z', κ y / ν
            else ∫ y in z'..b, κ y / ν)) • (if 0 < ν then ν⁻¹ • S z' ν else 0)) i| := by
        have h := intervalIntegral.norm_integral_le_integral_norm (a := a) (b := b) (μ := volume)
          (f := fun z' ↦ (Real.exp (-(if left? then ∫ y in a..z', κ y / ν
            else ∫ y in z'..b, κ y / ν)) • (if 0 < ν then ν⁻¹ • S z' ν else 0)) i) hab
        simpa only [Real.norm_eq_abs] using h
      have h2 : ∫ z' in a..b, |(Real.exp (-(if left? then ∫ y in a..z', κ y / ν
            else ∫ y in z'..b, κ y / ν)) • (if 0 < ν then ν⁻¹ • S z' ν else 0)) i| ≤
          ∫ z' in a..b, (Real.exp (-(if left? then ∫ y in a..z', κ y / ν
            else ∫ y in z'..b, κ y / ν)) * ν⁻¹) * CS := by
        refine intervalIntegral.integral_mono_on hab hi_i.norm (hK_int.mul_const CS) fun z' hz' ↦ ?_
        simp only [hν, ↓reduceIte, Pi.smul_apply, smul_eq_mul, abs_mul,
          abs_of_pos (Real.exp_pos _), abs_of_pos (inv_pos.mpr hν)]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (hS_b hν z' hz' i)
          (mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr hν.le))
      have h3 : (∫ z' in a..b, (Real.exp (-(if left? then ∫ y in a..z', κ y / ν
          else ∫ y in z'..b, κ y / ν)) * ν⁻¹) * CS) ≤ κ₀⁻¹ * CS := by
        rw [intervalIntegral.integral_mul_const]
        exact mul_le_mul_of_nonneg_right
          (integral_exp_neg_div_le_inv left? hab hν hκ₀ hκ_lb hκ) hCS
      exact (h1.trans (h2.trans h3)).trans_eq (by ring)
    exact (abs_add_le _ _).trans (add_le_add hb0 hbs)
  · simp only [hν, ↓reduceIte, smul_zero, intervalIntegral.integral_zero, Pi.zero_apply, add_zero]
    exact hb0.trans (le_add_of_nonneg_right (div_nonneg hCS hκ₀.le))

/-- Uniform a priori bound `|pcBranchForward ...| ≤ CB + CS / κ₀`. -/
theorem pcBranchForward_abs_le {κ : ℝ → ℝ} {I0 : ℝ → Fin 2 → ℝ}
    {S : ℝ → ℝ → Fin 2 → ℝ} {a b ν κ₀ CB CS : ℝ} (hab : a ≤ b) (hν0 : 0 ≤ ν) (hκ₀ : 0 < κ₀)
    (hκ_lb : ∀ y ∈ Set.Icc a b, κ₀ ≤ κ y) (hκ : IntervalIntegrable κ volume a b)
    (hCS : 0 ≤ CS) (hI0 : ∀ i, |I0 ν i| ≤ CB)
    (hS_int : 0 < ν → IntervalIntegrable (fun y ↦ S y ν) volume a b)
    (hS_b : 0 < ν → ∀ z' ∈ Set.Icc a b, ∀ i, |S z' ν i| ≤ CS) (i : Fin 2) :
    |pcBranchForward κ I0 S a b ν i| ≤ CB + CS / κ₀ := by
  simpa only [pcBranchForward_apply, Bool.false_eq_true, ↓reduceIte, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] using
    branch_abs_le_core false hab hν0 hκ₀ hκ_lb hκ (I0 ν i) (hI0 i) hS_int hS_b hCS i

/-- Uniform a priori bound `|pcBranchBackward ...| ≤ CB + CS / κ₀`. -/
theorem pcBranchBackward_abs_le {κ : ℝ → ℝ} {IZ : ℝ → Fin 2 → ℝ}
    {S : ℝ → ℝ → Fin 2 → ℝ} {a b ν κ₀ CB CS : ℝ} (hab : a ≤ b) (hν0 : 0 ≤ ν) (hκ₀ : 0 < κ₀)
    (hκ_lb : ∀ y ∈ Set.Icc a b, κ₀ ≤ κ y) (hκ : IntervalIntegrable κ volume a b)
    (hCS : 0 ≤ CS) (hIZ : ∀ i, |IZ (-ν) i| ≤ CB)
    (hS_int : 0 < ν → IntervalIntegrable (fun y ↦ S y ν) volume a b)
    (hS_b : 0 < ν → ∀ z' ∈ Set.Icc a b, ∀ i, |S z' ν i| ≤ CS) (i : Fin 2) :
    |pcBranchBackward κ IZ S a b ν i| ≤ CB + CS / κ₀ := by
  simpa only [pcBranchBackward_apply, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
    branch_abs_le_core true hab hν0 hκ₀ hκ_lb hκ (IZ (-ν) i) (hIZ i) hS_int hS_b hCS i

/-! ### 3. Section 9.2 Fresnel Jump Cancellation, Monotonicity, and Bounds -/

/-- Exact Section 9.2 Fresnel jump cancellation formula (`NotesVRRTE3.tex:994-1035`) on all four
regimes `(z < Y, Y < z) × (μ > 0, μ < 0)`: every coefficient of `I0`, `IZ`, and `S` is
nonnegative because `(Y' - 1)` cancels completely against the transmitted integral. -/
theorem gensolCombined_fresnelJumpIlIr_cancelled {nMinus nPlus Y Z : ℝ} {κ n : ℝ → ℝ}
    {I0 IZ : ℝ → Fin 2 → ℝ} {S : ℝ → ℝ → Fin 2 → ℝ} {z μ : ℝ}
    (hY : 0 < Y) (hYZ : Y < Z) (hz : z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z)
    (hnMinus : 0 < nMinus) (hnPlus : 0 < nPlus)
    (hn : (∀ y, y < Y → n y = nMinus) ∧ (∀ y, Y < y → n y = nPlus))
    (hκ : IntervalIntegrable κ volume 0 Z)
    (hS : ∀ ν, 0 < ν → IntervalIntegrable (fun y ↦ S y ν) volume 0 Z) (hμ : μ ≠ 0) :
    let I := gensolCombined κ n I0 IZ S (fresnelJumpIlIr nMinus nPlus κ I0 IZ S Y Z) Y Z
    if z < Y then
      if 0 < μ then I z μ = pcBranchForward κ I0 S 0 z μ
      else I z μ = Real.exp (-∫ y in z..Y, κ y / (-μ)) •
          (fresnelXDiag (nMinus / nPlus) (-μ) *ᵥ pcBranchForward κ I0 S 0 Y (-μ) +
            fresnelYDiag (nMinus / nPlus) (-μ) *ᵥ
              pcBranchBackward κ IZ S Y Z (snellCos (nMinus / nPlus) (-μ))) +
          ∫ z' in z..Y, Real.exp (-∫ y in z..z', κ y / (-μ)) • ((-μ)⁻¹ • S z' (-μ))
    else
      if 0 < μ then I z μ = Real.exp (-∫ y in Y..z, κ y / μ) •
          (fresnelXDiag (nPlus / nMinus) μ *ᵥ pcBranchBackward κ IZ S Y Z μ +
            fresnelYDiag (nPlus / nMinus) μ *ᵥ
              pcBranchForward κ I0 S 0 Y (snellCos (nPlus / nMinus) μ)) +
          ∫ z' in Y..z, Real.exp (-∫ y in z'..z, κ y / μ) • (μ⁻¹ • S z' μ)
      else I z μ = pcBranchBackward κ IZ S z Z (-μ) := by
  intro I
  obtain ⟨_, _, hlt, hgt⟩ := fresnelJumpIlIr_satisfies_fresnel hY hYZ hnMinus hnPlus hn hκ hS
  rcases hz with hzlt | hzgt
  · have heq := hlt z hzlt μ hμ
    rcases lt_or_gt_of_ne hμ with hneg | hpos
    · simp only [hzlt.2, not_lt.mpr hneg.le, ↓reduceIte]
      simpa only [not_lt.mpr hneg.le, hneg, ↓reduceIte, fresnelInterfaceMinus_apply] using heq
    · simp only [hzlt.2, hpos, ↓reduceIte]
      simpa only [hpos, ↓reduceIte] using heq
  · have heq := hgt z hzgt μ hμ
    rcases lt_or_gt_of_ne hμ with hneg | hpos
    · simp only [not_lt.mpr hzgt.1.le, not_lt.mpr hneg.le, ↓reduceIte]
      simpa only [not_lt.mpr hneg.le, ↓reduceIte] using heq
    · simp only [not_lt.mpr hzgt.1.le, hpos, ↓reduceIte]
      simpa only [hpos, ↓reduceIte, fresnelInterfacePlus_apply] using heq

/-- Linearity of `gensolCombined` with `fresnelJumpIlIr` under differences of `(I0, IZ, S)`. -/
theorem gensolCombined_fresnelJumpIlIr_sub {nMinus nPlus Y Z : ℝ} {κ n : ℝ → ℝ}
    {I01 I02 IZ1 IZ2 : ℝ → Fin 2 → ℝ} {S1 S2 : ℝ → ℝ → Fin 2 → ℝ} {z μ : ℝ}
    (hY : 0 < Y) (hYZ : Y < Z) (hz : z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z)
    (hnMinus : 0 < nMinus) (hnPlus : 0 < nPlus)
    (hn : (∀ y, y < Y → n y = nMinus) ∧ (∀ y, Y < y → n y = nPlus))
    (hκ : IntervalIntegrable κ volume 0 Z)
    (hS1 : ∀ ν, 0 < ν → IntervalIntegrable (fun y ↦ S1 y ν) volume 0 Z)
    (hS2 : ∀ ν, 0 < ν → IntervalIntegrable (fun y ↦ S2 y ν) volume 0 Z) :
    gensolCombined κ n I01 IZ1 S1 (fresnelJumpIlIr nMinus nPlus κ I01 IZ1 S1 Y Z) Y Z z μ -
      gensolCombined κ n I02 IZ2 S2 (fresnelJumpIlIr nMinus nPlus κ I02 IZ2 S2 Y Z) Y Z z μ =
      gensolCombined κ n (I01 - I02) (IZ1 - IZ2) (S1 - S2)
        (fresnelJumpIlIr nMinus nPlus κ (I01 - I02) (IZ1 - IZ2) (S1 - S2) Y Z) Y Z z μ := by
  by_cases hμ : μ = 0
  · subst hμ; simp [gensolCombined_apply]
  have h0Z : (0 : ℝ) ≤ Z := (hY.trans hYZ).le
  have hS12 : ∀ ν, 0 < ν → IntervalIntegrable (fun y ↦ (S1 - S2) y ν) volume 0 Z :=
    fun ν hν ↦ (hS1 ν hν).sub (hS2 ν hν)
  have hc1 := gensolCombined_fresnelJumpIlIr_cancelled (I0 := I01) (IZ := IZ1) hY hYZ hz
    hnMinus hnPlus hn hκ hS1 hμ
  have hc2 := gensolCombined_fresnelJumpIlIr_cancelled (I0 := I02) (IZ := IZ2) hY hYZ hz
    hnMinus hnPlus hn hκ hS2 hμ
  have hc12 := gensolCombined_fresnelJumpIlIr_cancelled (I0 := I01 - I02) (IZ := IZ1 - IZ2) hY
    hYZ hz hnMinus hnPlus hn hκ hS12 hμ
  have hκ0Y := mono_Icc_kappa h0Z hκ ⟨le_rfl, h0Z⟩ ⟨hY.le, hYZ.le⟩
  have hκYZ := mono_Icc_kappa h0Z hκ ⟨hY.le, hYZ.le⟩ ⟨h0Z, le_rfl⟩
  have hsub_seg {S : ℝ → ℝ → Fin 2 → ℝ} (hS : ∀ ν, 0 < ν → IntervalIntegrable (fun y ↦ S y ν)
      volume 0 Z) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Z) :
      ∀ ν, 0 < ν → IntervalIntegrable (fun y ↦ S y ν) volume a b := fun ν hν ↦
    (hS ν hν).mono_set (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le h0Z]; exact ⟨ha, hab.trans hb⟩)
      (by rw [Set.uIcc_of_le h0Z]; exact ⟨ha.trans hab, hb⟩))
  rcases hz with hzlt | hzgt
  · have h0z : (0 : ℝ) ≤ z := hzlt.1.le; have hzY : z ≤ Y := hzlt.2.le
    have hzZ : z ≤ Z := (hzlt.2.trans hYZ).le
    have hκ0z := mono_Icc_kappa h0Z hκ ⟨le_rfl, h0Z⟩ ⟨h0z, hzZ⟩
    have hκzY := mono_Icc_kappa h0Z hκ ⟨h0z, hzZ⟩ ⟨hY.le, hYZ.le⟩
    rcases lt_or_gt_of_ne hμ with hneg | hpos
    · simp only [hzlt.2, ↓reduceIte, not_lt.mpr hneg.le] at hc1 hc2 hc12
      rw [hc1, hc2, hc12]
      have hν : 0 < -μ := neg_pos.mpr hneg
      have hpf := pcBranchForward_sub (κ := κ) (I01 := I01) (I02 := I02) hY.le hκ0Y
        (hsub_seg hS1 le_rfl hY.le hYZ.le (-μ)) (hsub_seg hS2 le_rfl hY.le hYZ.le (-μ))
      have hpb := pcBranchBackward_sub (κ := κ) (IZ1 := IZ1) (IZ2 := IZ2) hYZ.le hκYZ
        (hsub_seg hS1 hY.le hYZ.le le_rfl (snellCos (nMinus / nPlus) (-μ)))
        (hsub_seg hS2 hY.le hYZ.le le_rfl (snellCos (nMinus / nPlus) (-μ)))
      have hi1 := intervalIntegrable_exp_seg_src (S := S1) true hzY hκzY
        (hsub_seg hS1 h0z hzY hYZ.le (-μ))
      have hi2 := intervalIntegrable_exp_seg_src (S := S2) true hzY hκzY
        (hsub_seg hS2 h0z hzY hYZ.le (-μ))
      simp only [↓reduceIte] at hi1 hi2
      rw [show (Real.exp (-∫ y in z..Y, κ y / (-μ)) •
            (fresnelXDiag (nMinus / nPlus) (-μ) *ᵥ pcBranchForward κ I01 S1 0 Y (-μ) +
              fresnelYDiag (nMinus / nPlus) (-μ) *ᵥ
                pcBranchBackward κ IZ1 S1 Y Z (snellCos (nMinus / nPlus) (-μ))) +
            ∫ z' in z..Y, Real.exp (-∫ y in z..z', κ y / (-μ)) • ((-μ)⁻¹ • S1 z' (-μ))) -
          (Real.exp (-∫ y in z..Y, κ y / (-μ)) •
            (fresnelXDiag (nMinus / nPlus) (-μ) *ᵥ pcBranchForward κ I02 S2 0 Y (-μ) +
              fresnelYDiag (nMinus / nPlus) (-μ) *ᵥ
                pcBranchBackward κ IZ2 S2 Y Z (snellCos (nMinus / nPlus) (-μ))) +
            ∫ z' in z..Y, Real.exp (-∫ y in z..z', κ y / (-μ)) • ((-μ)⁻¹ • S2 z' (-μ))) =
          Real.exp (-∫ y in z..Y, κ y / (-μ)) •
            (fresnelXDiag (nMinus / nPlus) (-μ) *ᵥ
                (pcBranchForward κ I01 S1 0 Y (-μ) - pcBranchForward κ I02 S2 0 Y (-μ)) +
              fresnelYDiag (nMinus / nPlus) (-μ) *ᵥ
                (pcBranchBackward κ IZ1 S1 Y Z (snellCos (nMinus / nPlus) (-μ)) -
                  pcBranchBackward κ IZ2 S2 Y Z (snellCos (nMinus / nPlus) (-μ)))) +
            ((∫ z' in z..Y, Real.exp (-∫ y in z..z', κ y / (-μ)) • ((-μ)⁻¹ • S1 z' (-μ))) -
              (∫ z' in z..Y, Real.exp (-∫ y in z..z', κ y / (-μ)) • ((-μ)⁻¹ • S2 z' (-μ)))) by
          simp only [Matrix.mulVec_sub, smul_add, smul_sub]; abel]
      rw [hpf, hpb, ← intervalIntegral.integral_sub (by simpa [hν] using hi1)
        (by simpa [hν] using hi2)]
      congr 1; refine intervalIntegral.integral_congr fun z' _ ↦ ?_
      simp [Pi.sub_apply, smul_sub]
    · simp only [hzlt.2, hpos, ↓reduceIte] at hc1 hc2 hc12
      rw [hc1, hc2, hc12]
      exact pcBranchForward_sub h0z hκ0z (hsub_seg hS1 le_rfl h0z hzZ μ)
        (hsub_seg hS2 le_rfl h0z hzZ μ)
  · have hYz : Y ≤ z := hzgt.1.le; have hzZ : z ≤ Z := hzgt.2.le
    have h0z : (0 : ℝ) ≤ z := hY.le.trans hYz
    have hκYz := mono_Icc_kappa h0Z hκ ⟨hY.le, hYZ.le⟩ ⟨h0z, hzZ⟩
    have hκzZ := mono_Icc_kappa h0Z hκ ⟨h0z, hzZ⟩ ⟨h0Z, le_rfl⟩
    rcases lt_or_gt_of_ne hμ with hneg | hpos
    · simp only [not_lt.mpr hzgt.1.le, not_lt.mpr hneg.le, ↓reduceIte] at hc1 hc2 hc12
      rw [hc1, hc2, hc12]
      exact pcBranchBackward_sub hzZ hκzZ (hsub_seg hS1 h0z hzZ le_rfl (-μ))
        (hsub_seg hS2 h0z hzZ le_rfl (-μ))
    · simp only [not_lt.mpr hzgt.1.le, hpos, ↓reduceIte] at hc1 hc2 hc12
      rw [hc1, hc2, hc12]
      have hpb := pcBranchBackward_sub (κ := κ) (IZ1 := IZ1) (IZ2 := IZ2) hYZ.le hκYZ
        (hsub_seg hS1 hY.le hYZ.le le_rfl μ) (hsub_seg hS2 hY.le hYZ.le le_rfl μ)
      have hpf := pcBranchForward_sub (κ := κ) (I01 := I01) (I02 := I02) hY.le hκ0Y
        (hsub_seg hS1 le_rfl hY.le hYZ.le (snellCos (nPlus / nMinus) μ))
        (hsub_seg hS2 le_rfl hY.le hYZ.le (snellCos (nPlus / nMinus) μ))
      have hi1 := intervalIntegrable_exp_seg_src (S := S1) false hYz hκYz
        (hsub_seg hS1 hY.le hYz hzZ μ)
      have hi2 := intervalIntegrable_exp_seg_src (S := S2) false hYz hκYz
        (hsub_seg hS2 hY.le hYz hzZ μ)
      simp only [Bool.false_eq_true, ↓reduceIte] at hi1 hi2
      rw [show (Real.exp (-∫ y in Y..z, κ y / μ) •
            (fresnelXDiag (nPlus / nMinus) μ *ᵥ pcBranchBackward κ IZ1 S1 Y Z μ +
              fresnelYDiag (nPlus / nMinus) μ *ᵥ
                pcBranchForward κ I01 S1 0 Y (snellCos (nPlus / nMinus) μ)) +
            ∫ z' in Y..z, Real.exp (-∫ y in z'..z, κ y / μ) • (μ⁻¹ • S1 z' μ)) -
          (Real.exp (-∫ y in Y..z, κ y / μ) •
            (fresnelXDiag (nPlus / nMinus) μ *ᵥ pcBranchBackward κ IZ2 S2 Y Z μ +
              fresnelYDiag (nPlus / nMinus) μ *ᵥ
                pcBranchForward κ I02 S2 0 Y (snellCos (nPlus / nMinus) μ)) +
            ∫ z' in Y..z, Real.exp (-∫ y in z'..z, κ y / μ) • (μ⁻¹ • S2 z' μ)) =
          Real.exp (-∫ y in Y..z, κ y / μ) •
            (fresnelXDiag (nPlus / nMinus) μ *ᵥ
                (pcBranchBackward κ IZ1 S1 Y Z μ - pcBranchBackward κ IZ2 S2 Y Z μ) +
              fresnelYDiag (nPlus / nMinus) μ *ᵥ
                (pcBranchForward κ I01 S1 0 Y (snellCos (nPlus / nMinus) μ) -
                  pcBranchForward κ I02 S2 0 Y (snellCos (nPlus / nMinus) μ))) +
            ((∫ z' in Y..z, Real.exp (-∫ y in z'..z, κ y / μ) • (μ⁻¹ • S1 z' μ)) -
              (∫ z' in Y..z, Real.exp (-∫ y in z'..z, κ y / μ) • (μ⁻¹ • S2 z' μ))) by
          simp only [Matrix.mulVec_sub, smul_add, smul_sub]; abel]
      rw [hpb, hpf, ← intervalIntegral.integral_sub (by simpa [hpos] using hi1)
        (by simpa [hpos] using hi2)]
      congr 1; refine intervalIntegral.integral_congr fun z' _ ↦ ?_
      simp [Pi.sub_apply, smul_sub]

/-- Componentwise nonnegativity of `gensolCombined` with `fresnelJumpIlIr` when boundary inflows
on `[0, 1]` / `[-1, 0]` and sources on `[0, Z] × (0, 1]` are nonnegative. -/
theorem gensolCombined_fresnelJumpIlIr_nonneg {nMinus nPlus Y Z : ℝ} {κ n : ℝ → ℝ}
    {I0 IZ : ℝ → Fin 2 → ℝ} {S : ℝ → ℝ → Fin 2 → ℝ} {z μ : ℝ}
    (hY : 0 < Y) (hYZ : Y < Z) (hz : z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z)
    (hnMinus : 0 < nMinus) (hnPlus : 0 < nPlus)
    (hn : (∀ y, y < Y → n y = nMinus) ∧ (∀ y, Y < y → n y = nPlus))
    (hκ : IntervalIntegrable κ volume 0 Z)
    (hS_int : ∀ ν, 0 < ν → IntervalIntegrable (fun y ↦ S y ν) volume 0 Z)
    (hI0 : ∀ ν ∈ Set.Icc (0 : ℝ) 1, ∀ i, 0 ≤ I0 ν i)
    (hIZ : ∀ ν ∈ Set.Icc (-1 : ℝ) 0, ∀ i, 0 ≤ IZ ν i)
    (hS_nn : ∀ z' ∈ Set.Icc 0 Z, ∀ ν ∈ Set.Ioc (0 : ℝ) 1, ∀ i, 0 ≤ S z' ν i)
    (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) (i : Fin 2) :
    0 ≤ gensolCombined κ n I0 IZ S (fresnelJumpIlIr nMinus nPlus κ I0 IZ S Y Z) Y Z z μ i := by
  by_cases hμ0 : μ = 0
  · subst hμ0; simp [gensolCombined_apply]
  have h0Z : (0 : ℝ) ≤ Z := (hY.trans hYZ).le
  have hsub_int {a b ν : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Z) (hν : 0 < ν) :
      IntervalIntegrable (fun y ↦ S y ν) volume a b :=
    (hS_int ν hν).mono_set (Set.uIcc_subset_uIcc
      (by rw [Set.uIcc_of_le h0Z]; exact ⟨ha, hab.trans hb⟩)
      (by rw [Set.uIcc_of_le h0Z]; exact ⟨ha.trans hab, hb⟩))
  have hc := gensolCombined_fresnelJumpIlIr_cancelled (I0 := I0) (IZ := IZ)
    hY hYZ hz hnMinus hnPlus hn hκ hS_int hμ0
  rcases hz with hzlt | hzgt
  · have h0z : (0 : ℝ) ≤ z := hzlt.1.le; have hzY : z ≤ Y := hzlt.2.le
    have hzZ : z ≤ Z := (hzlt.2.trans hYZ).le
    rcases lt_or_gt_of_ne hμ0 with hneg | hpos
    · have hν0 : 0 < -μ := neg_pos.mpr hneg
      have hν1 : -μ ≤ 1 := by linarith [hμ.1]
      have hη := snellCos_mem_Icc01 (r := nMinus / nPlus) ⟨by linarith, hν1⟩
      have hpf : ∀ j, 0 ≤ pcBranchForward κ I0 S 0 Y (-μ) j := fun j ↦
        pcBranchForward_nonneg hY.le (hI0 (-μ) ⟨hν0.le, hν1⟩)
          (fun _ z' hz' ↦ hS_nn z' ⟨hz'.1, hz'.2.trans hYZ.le⟩ (-μ) ⟨hν0, hν1⟩) j
      have hpb : ∀ j, 0 ≤ pcBranchBackward κ IZ S Y Z (snellCos (nMinus / nPlus) (-μ)) j :=
        fun j ↦ pcBranchBackward_nonneg hYZ.le
          (hIZ _ ⟨neg_le_neg hη.2, neg_nonpos.mpr hη.1⟩)
          (fun hη0 z' hz' ↦ hS_nn z' ⟨hY.le.trans hz'.1, hz'.2⟩ _ ⟨hη0, hη.2⟩) j
      have hX_nn : ∀ a b, 0 ≤ fresnelXDiag (nMinus / nPlus) (-μ) a b :=
        fresnelXDiag_entry_nonneg (div_pos hnMinus hnPlus) hν0 hν1
      have hY_nn : ∀ a b, 0 ≤ fresnelYDiag (nMinus / nPlus) (-μ) a b :=
        fresnelYDiag_entry_nonneg (div_pos hnMinus hnPlus) hν0 hν1
      have hκzY := mono_Icc_kappa h0Z hκ ⟨h0z, hzZ⟩ ⟨hY.le, hYZ.le⟩
      have hi := intervalIntegrable_exp_seg_src (S := S) (ν := -μ) true hzY hκzY
        (fun h ↦ hsub_int h0z hzY hYZ.le h)
      simp only [hν0, ↓reduceIte] at hi
      simp only [hzlt.2, not_lt.mpr hneg.le, ↓reduceIte] at hc
      rw [hc, Pi.add_apply, Pi.smul_apply, smul_eq_mul, eval_intervalIntegral_fin2 hi i]
      refine add_nonneg (mul_nonneg (Real.exp_pos _).le ?_)
        (intervalIntegral.integral_nonneg hzY fun z' hz' ↦ ?_)
      · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        exact add_nonneg (add_nonneg (mul_nonneg (hX_nn _ _) (hpf _))
          (mul_nonneg (hX_nn _ _) (hpf _))) (add_nonneg (mul_nonneg (hY_nn _ _) (hpb _))
          (mul_nonneg (hY_nn _ _) (hpb _)))
      · simp only [Pi.smul_apply, smul_eq_mul]
        exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (inv_nonneg.mpr hν0.le)
          (hS_nn z' ⟨h0z.trans hz'.1, hz'.2.trans hYZ.le⟩ (-μ) ⟨hν0, hν1⟩ i))
    · simp only [hzlt.2, hpos, ↓reduceIte] at hc
      rw [hc]
      exact pcBranchForward_nonneg h0z (hI0 μ ⟨hpos.le, hμ.2⟩)
        (fun _ z' hz' ↦ hS_nn z' ⟨hz'.1, hz'.2.trans hzZ⟩ μ ⟨hpos, hμ.2⟩) i
  · have hYz : Y ≤ z := hzgt.1.le; have hzZ : z ≤ Z := hzgt.2.le
    have h0z : (0 : ℝ) ≤ z := hY.le.trans hYz
    rcases lt_or_gt_of_ne hμ0 with hneg | hpos
    · have hν0 : 0 < -μ := neg_pos.mpr hneg
      have hν1 : -μ ≤ 1 := by linarith [hμ.1]
      simp only [not_lt.mpr hzgt.1.le, not_lt.mpr hneg.le, ↓reduceIte] at hc
      rw [hc]
      exact pcBranchBackward_nonneg hzZ (hIZ _ ⟨by linarith, by linarith⟩)
        (fun _ z' hz' ↦ hS_nn z' ⟨h0z.trans hz'.1, hz'.2⟩ (-μ) ⟨hν0, hν1⟩) i
    · have hη := snellCos_mem_Icc01 (r := nPlus / nMinus) ⟨by linarith [hpos], hμ.2⟩
      have hpb : ∀ j, 0 ≤ pcBranchBackward κ IZ S Y Z μ j := fun j ↦
        pcBranchBackward_nonneg hYZ.le (hIZ (-μ) ⟨neg_le_neg hμ.2, neg_nonpos.mpr hpos.le⟩)
          (fun _ z' hz' ↦ hS_nn z' ⟨hY.le.trans hz'.1, hz'.2⟩ μ ⟨hpos, hμ.2⟩) j
      have hpf : ∀ j, 0 ≤ pcBranchForward κ I0 S 0 Y (snellCos (nPlus / nMinus) μ) j := fun j ↦
        pcBranchForward_nonneg hY.le (hI0 _ hη)
          (fun hη0 z' hz' ↦ hS_nn z' ⟨hz'.1, hz'.2.trans hYZ.le⟩ _ ⟨hη0, hη.2⟩) j
      have hX_nn : ∀ a b, 0 ≤ fresnelXDiag (nPlus / nMinus) μ a b :=
        fresnelXDiag_entry_nonneg (div_pos hnPlus hnMinus) hpos hμ.2
      have hY_nn : ∀ a b, 0 ≤ fresnelYDiag (nPlus / nMinus) μ a b :=
        fresnelYDiag_entry_nonneg (div_pos hnPlus hnMinus) hpos hμ.2
      have hκYz := mono_Icc_kappa h0Z hκ ⟨hY.le, hYZ.le⟩ ⟨h0z, hzZ⟩
      have hi := intervalIntegrable_exp_seg_src (S := S) (ν := μ) false hYz hκYz
        (fun h ↦ hsub_int hY.le hYz hzZ h)
      simp only [Bool.false_eq_true, hpos, ↓reduceIte] at hi
      simp only [not_lt.mpr hzgt.1.le, hpos, ↓reduceIte] at hc
      rw [hc, Pi.add_apply, Pi.smul_apply, smul_eq_mul, eval_intervalIntegral_fin2 hi i]
      refine add_nonneg (mul_nonneg (Real.exp_pos _).le ?_)
        (intervalIntegral.integral_nonneg hYz fun z' hz' ↦ ?_)
      · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        exact add_nonneg (add_nonneg (mul_nonneg (hX_nn _ _) (hpb _))
          (mul_nonneg (hX_nn _ _) (hpb _))) (add_nonneg (mul_nonneg (hY_nn _ _) (hpf _))
          (mul_nonneg (hY_nn _ _) (hpf _)))
      · simp only [Pi.smul_apply, smul_eq_mul]
        exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (inv_nonneg.mpr hpos.le)
          (hS_nn z' ⟨hY.le.trans hz'.1, hz'.2.trans hzZ⟩ μ ⟨hpos, hμ.2⟩ i))

/-- Componentwise monotonicity of `gensolCombined` with `fresnelJumpIlIr` in `(I0, IZ, S)` for
`z ∈ (0, Y) ∪ (Y, Z)` and `μ ∈ [-1, 1]`. -/
theorem gensolCombined_fresnelJumpIlIr_mono {nMinus nPlus Y Z : ℝ} {κ n : ℝ → ℝ}
    {I01 I02 IZ1 IZ2 : ℝ → Fin 2 → ℝ} {S1 S2 : ℝ → ℝ → Fin 2 → ℝ} {z μ : ℝ}
    (hY : 0 < Y) (hYZ : Y < Z) (hz : z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z)
    (hnMinus : 0 < nMinus) (hnPlus : 0 < nPlus)
    (hn : (∀ y, y < Y → n y = nMinus) ∧ (∀ y, Y < y → n y = nPlus))
    (hκ : IntervalIntegrable κ volume 0 Z)
    (hS1 : ∀ ν, 0 < ν → IntervalIntegrable (fun y ↦ S1 y ν) volume 0 Z)
    (hS2 : ∀ ν, 0 < ν → IntervalIntegrable (fun y ↦ S2 y ν) volume 0 Z)
    (hI0 : ∀ ν ∈ Set.Icc (0 : ℝ) 1, ∀ i, I01 ν i ≤ I02 ν i)
    (hIZ : ∀ ν ∈ Set.Icc (-1 : ℝ) 0, ∀ i, IZ1 ν i ≤ IZ2 ν i)
    (hS : ∀ z' ∈ Set.Icc 0 Z, ∀ ν ∈ Set.Ioc (0 : ℝ) 1, ∀ i, S1 z' ν i ≤ S2 z' ν i)
    (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) (i : Fin 2) :
    gensolCombined κ n I01 IZ1 S1 (fresnelJumpIlIr nMinus nPlus κ I01 IZ1 S1 Y Z) Y Z z μ i ≤
      gensolCombined κ n I02 IZ2 S2 (fresnelJumpIlIr nMinus nPlus κ I02 IZ2 S2 Y Z) Y Z z μ i := by
  rw [← sub_nonneg]
  change 0 ≤ (gensolCombined κ n I02 IZ2 S2 (fresnelJumpIlIr nMinus nPlus κ I02 IZ2 S2 Y Z) Y Z z
    μ - gensolCombined κ n I01 IZ1 S1 (fresnelJumpIlIr nMinus nPlus κ I01 IZ1 S1 Y Z) Y Z z μ) i
  rw [gensolCombined_fresnelJumpIlIr_sub hY hYZ hz hnMinus hnPlus hn hκ hS2 hS1]
  exact gensolCombined_fresnelJumpIlIr_nonneg hY hYZ hz hnMinus hnPlus hn hκ
    (fun ν hν ↦ (hS2 ν hν).sub (hS1 ν hν))
    (fun ν hν j ↦ sub_nonneg.mpr (hI0 ν hν j)) (fun ν hν j ↦ sub_nonneg.mpr (hIZ ν hν j))
    (fun z' hz' ν hν j ↦ sub_nonneg.mpr (hS z' hz' ν hν j)) hμ i

/-- Uniform maximum-principle bound `|gensolCombined ... z μ i| ≤ CB + 2 * CS / κ₀` on
`(0, Y) ∪ (Y, Z) × [-1, 1]` using the Fresnel energy balance `X' + Y' = I`. -/
theorem gensolCombined_fresnelJumpIlIr_le {nMinus nPlus Y Z κ₀ CB CS : ℝ} {κ n : ℝ → ℝ}
    {I0 IZ : ℝ → Fin 2 → ℝ} {S : ℝ → ℝ → Fin 2 → ℝ} {z μ : ℝ}
    (hY : 0 < Y) (hYZ : Y < Z) (hz : z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z)
    (hnMinus : 0 < nMinus) (hnPlus : 0 < nPlus)
    (hn : (∀ y, y < Y → n y = nMinus) ∧ (∀ y, Y < y → n y = nPlus))
    (hκ₀ : 0 < κ₀) (hκ_lb : ∀ y ∈ Set.Icc 0 Z, κ₀ ≤ κ y) (hκ : IntervalIntegrable κ volume 0 Z)
    (hS_int : ∀ ν, 0 < ν → IntervalIntegrable (fun y ↦ S y ν) volume 0 Z)
    (hCB : 0 ≤ CB) (hCS : 0 ≤ CS)
    (hI0 : ∀ ν ∈ Set.Icc (0 : ℝ) 1, ∀ i, |I0 ν i| ≤ CB)
    (hIZ : ∀ ν ∈ Set.Icc (-1 : ℝ) 0, ∀ i, |IZ ν i| ≤ CB)
    (hS_b : ∀ z' ∈ Set.Icc 0 Z, ∀ ν ∈ Set.Ioc (0 : ℝ) 1, ∀ i, |S z' ν i| ≤ CS)
    (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) (i : Fin 2) :
    |gensolCombined κ n I0 IZ S (fresnelJumpIlIr nMinus nPlus κ I0 IZ S Y Z) Y Z z μ i| ≤
      CB + 2 * CS / κ₀ := by
  by_cases hμ0 : μ = 0
  · subst hμ0; simp only [gensolCombined_apply, lt_self_iff_false, ↓reduceIte, Pi.zero_apply,
      abs_zero]
    positivity
  have h0Z : (0 : ℝ) ≤ Z := (hY.trans hYZ).le
  have hsub_int {a b ν : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Z) (hν : 0 < ν) :
      IntervalIntegrable (fun y ↦ S y ν) volume a b :=
    (hS_int ν hν).mono_set (Set.uIcc_subset_uIcc
      (by rw [Set.uIcc_of_le h0Z]; exact ⟨ha, hab.trans hb⟩)
      (by rw [Set.uIcc_of_le h0Z]; exact ⟨ha.trans hab, hb⟩))
  have hcomb {X Ym : Matrix (Fin 2) (Fin 2) ℝ} {v w : Fin 2 → ℝ} (hXd : ∀ a b, a ≠ b → X a b = 0)
      (hYd : ∀ a b, a ≠ b → Ym a b = 0) (hXnn : 0 ≤ X i i) (hYnn : 0 ≤ Ym i i)
      (hbal : X i i + Ym i i = 1) (hv : |v i| ≤ CB + CS / κ₀) (hw : |w i| ≤ CB + CS / κ₀) :
      |(X *ᵥ v + Ym *ᵥ w) i| ≤ CB + CS / κ₀ := by
    have hi : i = 0 ∨ i = 1 := by omega
    have hmulv : (X *ᵥ v) i = X i i * v i := by
      rcases hi with rfl | rfl <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hXd 0 1, hXd 1 0]
    have hmulw : (Ym *ᵥ w) i = Ym i i * w i := by
      rcases hi with rfl | rfl <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hYd 0 1, hYd 1 0]
    rw [Pi.add_apply, hmulv, hmulw]
    calc |X i i * v i + Ym i i * w i|
        ≤ X i i * |v i| + Ym i i * |w i| := by
          refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_of_nonneg hXnn,
            abs_of_nonneg hYnn]
      _ ≤ X i i * (CB + CS / κ₀) + Ym i i * (CB + CS / κ₀) := by gcongr
      _ = CB + CS / κ₀ := by linear_combination (CB + CS / κ₀) * hbal
  have hc := gensolCombined_fresnelJumpIlIr_cancelled (I0 := I0) (IZ := IZ)
    hY hYZ hz hnMinus hnPlus hn hκ hS_int hμ0
  have hκ0Y := mono_Icc_kappa h0Z hκ ⟨le_rfl, h0Z⟩ ⟨hY.le, hYZ.le⟩
  have hκYZ := mono_Icc_kappa h0Z hκ ⟨hY.le, hYZ.le⟩ ⟨h0Z, le_rfl⟩
  have hCS0 : 0 ≤ CS / κ₀ := div_nonneg hCS hκ₀.le
  rcases hz with hzlt | hzgt
  · have h0z : (0 : ℝ) ≤ z := hzlt.1.le; have hzY : z ≤ Y := hzlt.2.le
    have hzZ : z ≤ Z := (hzlt.2.trans hYZ).le
    rcases lt_or_gt_of_ne hμ0 with hneg | hpos
    · have hν0 : 0 < -μ := neg_pos.mpr hneg
      have hν1 : -μ ≤ 1 := by linarith [hμ.1]
      have hη := snellCos_mem_Icc01 (r := nMinus / nPlus) ⟨by linarith, hν1⟩
      have hpf := pcBranchForward_abs_le (I0 := I0) (S := S) hY.le hν0.le hκ₀
        (fun y hy ↦ hκ_lb y ⟨hy.1, hy.2.trans hYZ.le⟩) hκ0Y hCS (hI0 (-μ) ⟨hν0.le, hν1⟩)
        (hsub_int le_rfl hY.le hYZ.le)
        (fun _ z' hz' ↦ hS_b z' ⟨hz'.1, hz'.2.trans hYZ.le⟩ (-μ) ⟨hν0, hν1⟩) i
      have hpb := pcBranchBackward_abs_le (IZ := IZ) (S := S) hYZ.le hη.1 hκ₀
        (fun y hy ↦ hκ_lb y ⟨hY.le.trans hy.1, hy.2⟩) hκYZ hCS
        (hIZ _ ⟨neg_le_neg hη.2, neg_nonpos.mpr hη.1⟩) (hsub_int hY.le hYZ.le le_rfl)
        (fun hη0 z' hz' ↦ hS_b z' ⟨hY.le.trans hz'.1, hz'.2⟩ _ ⟨hη0, hη.2⟩) i
      have hmp := div_pos hnMinus hnPlus
      have hmid := hcomb (fun _ _ h ↦ fresnelXDiag_off_diag h)
        (fun _ _ h ↦ fresnelYDiag_off_diag h) (fresnelXDiag_entry_nonneg hmp hν0 hν1 i i)
        (fresnelYDiag_entry_nonneg hmp hν0 hν1 i i) (fresnelDiag_energy_balance hmp hν0 i) hpf hpb
      have hκzY := mono_Icc_kappa h0Z hκ ⟨h0z, hzZ⟩ ⟨hY.le, hYZ.le⟩
      have hbd := branch_abs_le_core true hzY hν0.le hκ₀
        (fun y hy ↦ hκ_lb y ⟨h0z.trans hy.1, hy.2.trans hYZ.le⟩) hκzY
        ((fresnelXDiag (nMinus / nPlus) (-μ) *ᵥ pcBranchForward κ I0 S 0 Y (-μ) +
          fresnelYDiag (nMinus / nPlus) (-μ) *ᵥ
            pcBranchBackward κ IZ S Y Z (snellCos (nMinus / nPlus) (-μ))) i)
        hmid (hsub_int h0z hzY hYZ.le)
        (fun _ z' hz' ↦ hS_b z' ⟨h0z.trans hz'.1, hz'.2.trans hYZ.le⟩ (-μ) ⟨hν0, hν1⟩) hCS i
      simp only [hzlt.2, not_lt.mpr hneg.le, ↓reduceIte] at hc
      rw [hc, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simpa only [↓reduceIte, hν0] using hbd.trans_eq (by ring)
    · simp only [hzlt.2, hpos, ↓reduceIte] at hc
      rw [hc]
      have hκ0z := mono_Icc_kappa h0Z hκ ⟨le_rfl, h0Z⟩ ⟨h0z, hzZ⟩
      exact (pcBranchForward_abs_le h0z hpos.le hκ₀
        (fun y hy ↦ hκ_lb y ⟨hy.1, hy.2.trans hzZ⟩) hκ0z hCS (hI0 μ ⟨hpos.le, hμ.2⟩)
        (hsub_int le_rfl h0z hzZ)
        (fun _ z' hz' ↦ hS_b z' ⟨hz'.1, hz'.2.trans hzZ⟩ μ ⟨hpos, hμ.2⟩) i).trans
        (by rw [mul_div_assoc]; linarith [hCS0])
  · have hYz : Y ≤ z := hzgt.1.le; have hzZ : z ≤ Z := hzgt.2.le
    have h0z : (0 : ℝ) ≤ z := hY.le.trans hYz
    rcases lt_or_gt_of_ne hμ0 with hneg | hpos
    · have hν0 : 0 < -μ := neg_pos.mpr hneg
      have hν1 : -μ ≤ 1 := by linarith [hμ.1]
      simp only [not_lt.mpr hzgt.1.le, not_lt.mpr hneg.le, ↓reduceIte] at hc
      rw [hc]
      have hκzZ := mono_Icc_kappa h0Z hκ ⟨h0z, hzZ⟩ ⟨h0Z, le_rfl⟩
      exact (pcBranchBackward_abs_le hzZ hν0.le hκ₀
        (fun y hy ↦ hκ_lb y ⟨h0z.trans hy.1, hy.2⟩) hκzZ hCS
        (hIZ _ ⟨by linarith, by linarith⟩) (hsub_int h0z hzZ le_rfl)
        (fun _ z' hz' ↦ hS_b z' ⟨h0z.trans hz'.1, hz'.2⟩ (-μ) ⟨hν0, hν1⟩) i).trans
        (by rw [mul_div_assoc]; linarith [hCS0])
    · have hη := snellCos_mem_Icc01 (r := nPlus / nMinus) ⟨by linarith [hpos], hμ.2⟩
      have hpb := pcBranchBackward_abs_le (IZ := IZ) (S := S) hYZ.le hpos.le hκ₀
        (fun y hy ↦ hκ_lb y ⟨hY.le.trans hy.1, hy.2⟩) hκYZ hCS
        (hIZ (-μ) ⟨neg_le_neg hμ.2, neg_nonpos.mpr hpos.le⟩) (hsub_int hY.le hYZ.le le_rfl)
        (fun _ z' hz' ↦ hS_b z' ⟨hY.le.trans hz'.1, hz'.2⟩ μ ⟨hpos, hμ.2⟩) i
      have hpf := pcBranchForward_abs_le (I0 := I0) (S := S) hY.le hη.1 hκ₀
        (fun y hy ↦ hκ_lb y ⟨hy.1, hy.2.trans hYZ.le⟩) hκ0Y hCS (hI0 _ hη)
        (hsub_int le_rfl hY.le hYZ.le)
        (fun hη0 z' hz' ↦ hS_b z' ⟨hz'.1, hz'.2.trans hYZ.le⟩ _ ⟨hη0, hη.2⟩) i
      have hpm := div_pos hnPlus hnMinus
      have hmid := hcomb (fun _ _ h ↦ fresnelXDiag_off_diag h)
        (fun _ _ h ↦ fresnelYDiag_off_diag h) (fresnelXDiag_entry_nonneg hpm hpos hμ.2 i i)
        (fresnelYDiag_entry_nonneg hpm hpos hμ.2 i i)
        (fresnelDiag_energy_balance hpm hpos i) hpb hpf
      have hκYz := mono_Icc_kappa h0Z hκ ⟨hY.le, hYZ.le⟩ ⟨h0z, hzZ⟩
      have hbd := branch_abs_le_core false hYz hpos.le hκ₀
        (fun y hy ↦ hκ_lb y ⟨hY.le.trans hy.1, hy.2.trans hzZ⟩) hκYz
        ((fresnelXDiag (nPlus / nMinus) μ *ᵥ pcBranchBackward κ IZ S Y Z μ +
          fresnelYDiag (nPlus / nMinus) μ *ᵥ
            pcBranchForward κ I0 S 0 Y (snellCos (nPlus / nMinus) μ)) i)
        hmid (hsub_int hY.le hYz hzZ)
        (fun _ z' hz' ↦ hS_b z' ⟨hY.le.trans hz'.1, hz'.2.trans hzZ⟩ μ ⟨hpos, hμ.2⟩) hCS i
      simp only [not_lt.mpr hzgt.1.le, hpos, ↓reduceIte] at hc
      rw [hc, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simpa only [Bool.false_eq_true, ↓reduceIte, hpos] using hbd.trans_eq (by ring)

end
end Papers.arxiv_2407_02108
