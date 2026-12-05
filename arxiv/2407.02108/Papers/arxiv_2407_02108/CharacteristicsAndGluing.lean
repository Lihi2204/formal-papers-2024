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

public import Papers.arxiv_2407_02108.FresnelConditions
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases

/-!
# Characteristic Integration, Gluing, and Fresnel Jump (Sections 5 & 6)

Formalization of Sections 5 ("Stratified VRRTE with Graded Index and Planar Discontinuity") and 6
("Application to Fresnel's Conditions") of Olivier Pironneau, *"Numerical Simulation of Polarized
Light and Temperature with a Refractive Interface"*: characteristic angle and ODE/PDE integration,
attenuation kernel, gluing lemma, abstract/piecewise-constant Fresnel jump, and interface-limit
verification. Uses only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2407_02108

open Matrix MeasureTheory Filter
open scoped Topology Interval

/-! ### 1. Characteristic Angle, Snell Invariant, and Characteristic ODE (Section 5) -/

/-- Characteristic Snell cosine $\eta(n(z)/n(y), \mu) = \sqrt{1 - (n(z)/n(y))^2(1 - \mu^2)}$. -/
noncomputable def charSnellCos (n : ℝ → ℝ) (z μ y : ℝ) : ℝ := snellCos (n z / n y) μ
theorem charSnellCos_def : charSnellCos = fun n z μ y ↦ snellCos (n z / n y) μ := (rfl)
@[simp, grind =] theorem charSnellCos_apply (n : ℝ → ℝ) (z μ y : ℝ) :
    charSnellCos n z μ y = snellCos (n z / n y) μ := (rfl)

/-- Characteristic angle $\omega(y) = \mathrm{sign}(\mu)\eta(n(z)/n(y), \mu)$. -/
noncomputable def charAngle (n : ℝ → ℝ) (z μ y : ℝ) : ℝ :=
  (if 0 ≤ μ then (1 : ℝ) else -1) * snellCos (n z / n y) μ
theorem charAngle_def : charAngle = fun n z μ y ↦
    (if 0 ≤ μ then (1 : ℝ) else -1) * snellCos (n z / n y) μ := (rfl)
@[simp, grind =] theorem charAngle_apply (n : ℝ → ℝ) (z μ y : ℝ) :
    charAngle n z μ y = (if 0 ≤ μ then (1 : ℝ) else -1) * snellCos (n z / n y) μ := (rfl)

/-- `charSnellCos` is always nonnegative. -/
theorem charSnellCos_nonneg (n : ℝ → ℝ) (z μ y : ℝ) : 0 ≤ charSnellCos n z μ y :=
  snellCos_nonneg _ _

/-- `charSnellCos` is even in `μ`. -/
theorem charSnellCos_neg_mu (n : ℝ → ℝ) (z μ y : ℝ) :
    charSnellCos n z (-μ) y = charSnellCos n z μ y := by simp [charSnellCos_apply]

/-- Square of `charSnellCos` inside the real square-root domain. -/
theorem charSnellCos_sq {n : ℝ → ℝ} {z μ y : ℝ} (h : 0 ≤ 1 - (n z / n y) ^ 2 * (1 - μ ^ 2)) :
    charSnellCos n z μ y ^ 2 = 1 - (n z / n y) ^ 2 * (1 - μ ^ 2) := by
  rw [charSnellCos_apply, snellCos_apply, Real.sq_sqrt h]

/-- For `0 ≤ μ`, `charAngle` equals `charSnellCos`. -/
theorem charAngle_of_nonneg {n : ℝ → ℝ} {z μ y : ℝ} (hμ : 0 ≤ μ) :
    charAngle n z μ y = charSnellCos n z μ y := by simp [charAngle_apply, hμ]

/-- For `μ < 0`, `charAngle` equals `-charSnellCos`. -/
theorem charAngle_of_neg {n : ℝ → ℝ} {z μ y : ℝ} (hμ : μ < 0) :
    charAngle n z μ y = -charSnellCos n z μ y := by simp [charAngle_apply, not_le.mpr hμ]

/-- For `μ ≠ 0`, negating `μ` negates `charAngle`. -/
theorem charAngle_neg_mu {n : ℝ → ℝ} {z μ y : ℝ} (hμ : μ ≠ 0) :
    charAngle n z (-μ) y = -charAngle n z μ y := by
  rcases lt_or_gt_of_ne hμ with h | h
  · rw [charAngle_of_nonneg (neg_nonneg.mpr h.le), charAngle_of_neg h, charSnellCos_neg_mu, neg_neg]
  · rw [charAngle_of_neg (neg_lt_zero.mpr h), charAngle_of_nonneg h.le, charSnellCos_neg_mu]

/-- Square of `charAngle` inside the real square-root domain. -/
theorem charAngle_sq {n : ℝ → ℝ} {z μ y : ℝ} (h : 0 ≤ 1 - (n z / n y) ^ 2 * (1 - μ ^ 2)) :
    charAngle n z μ y ^ 2 = 1 - (n z / n y) ^ 2 * (1 - μ ^ 2) := by
  rw [charAngle_apply, mul_pow, snellCos_apply, Real.sq_sqrt h]; split_ifs <;> ring

/-- Snell's invariant along a characteristic: $n(y)^2 (1 - \omega(y)^2) = n(z)^2 (1 - \mu^2)$. -/
theorem charAngle_snell_invariant {n : ℝ → ℝ} {z μ y : ℝ} (hny : n y ≠ 0)
    (h : 0 ≤ 1 - (n z / n y) ^ 2 * (1 - μ ^ 2)) :
    n y ^ 2 * (1 - charAngle n z μ y ^ 2) = n z ^ 2 * (1 - μ ^ 2) := by
  rw [charAngle_sq h]; field_simp; ring

/-- When `n y = n z ≠ 0`, the characteristic angle at `y` equals `μ`. -/
theorem charAngle_eq_of_eq {n : ℝ → ℝ} {z μ y : ℝ} (hnyz : n y = n z) (hnz : n z ≠ 0) :
    charAngle n z μ y = μ := by
  rw [charAngle_apply, hnyz, div_self hnz, snellCos_apply,
    show 1 - (1 : ℝ) ^ 2 * (1 - μ ^ 2) = μ ^ 2 by ring, Real.sqrt_sq_eq_abs]
  split_ifs with hμ
  · rw [one_mul, abs_of_nonneg hμ]
  · rw [abs_of_neg (not_le.mp hμ)]; ring

/-- Along a constant nonzero refractive index, `charAngle` is constant and equal to `μ`. -/
theorem charAngle_const {c : ℝ} (hc : c ≠ 0) (z μ y : ℝ) :
    charAngle (fun _ ↦ c) z μ y = μ := charAngle_eq_of_eq rfl hc

/-- At the reference height `y = z` (with `n z ≠ 0`), `charAngle` recovers `μ`. -/
theorem charAngle_self {n : ℝ → ℝ} {z μ : ℝ} (hnz : n z ≠ 0) :
    charAngle n z μ z = μ := charAngle_eq_of_eq rfl hnz

/-- When `n y = n z ≠ 0`, `charSnellCos` equals `|μ|`. -/
theorem charSnellCos_eq_abs_of_eq {n : ℝ → ℝ} {z μ y : ℝ} (hnyz : n y = n z) (hnz : n z ≠ 0) :
    charSnellCos n z μ y = |μ| := by
  rw [charSnellCos_apply, hnyz, div_self hnz, snellCos_apply,
    show 1 - (1 : ℝ) ^ 2 * (1 - μ ^ 2) = μ ^ 2 by ring, Real.sqrt_sq_eq_abs]

/-- Transitivity of `charSnellCos` along characteristics. -/
theorem charSnellCos_trans {n : ℝ → ℝ} {z μ y w : ℝ} (hny : n y ≠ 0)
    (h : 0 ≤ 1 - (n z / n y) ^ 2 * (1 - μ ^ 2)) :
    charSnellCos n y (charAngle n z μ y) w = charSnellCos n z μ w := by
  rw [charSnellCos_apply, charSnellCos_apply, snellCos_apply, snellCos_apply,
    show (n y / n w) ^ 2 * (1 - charAngle n z μ y ^ 2) = (n z / n w) ^ 2 * (1 - μ ^ 2) by
      rw [div_pow, div_mul_eq_mul_div, charAngle_snell_invariant hny h]; ring]

/-- Transitivity of `charAngle` along characteristics away from turning points. -/
theorem charAngle_trans {n : ℝ → ℝ} {z μ y w : ℝ} (hny : n y ≠ 0) (hμ : μ ≠ 0)
    (h : 0 < 1 - (n z / n y) ^ 2 * (1 - μ ^ 2)) :
    charAngle n y (charAngle n z μ y) w = charAngle n z μ w := by
  have hsq : 0 < charSnellCos n z μ y := by
    rw [charSnellCos_apply, snellCos_apply]; exact Real.sqrt_pos.mpr h
  rcases lt_or_gt_of_ne hμ with hneg | hpos
  · rw [charAngle_of_neg (by rw [charAngle_of_neg hneg]; exact neg_lt_zero.mpr hsq),
      charSnellCos_trans hny h.le, charAngle_of_neg hneg]
  · rw [charAngle_of_nonneg (by rw [charAngle_of_nonneg hpos.le]; exact hsq.le),
      charSnellCos_trans hny h.le, charAngle_of_nonneg hpos.le]

/-- Characteristic ODE: $\omega'(y) = \frac{n'(y)}{n(y)} \frac{1 - \omega(y)^2}{\omega(y)}$. -/
theorem hasDerivAt_charAngle {n : ℝ → ℝ} {z μ y n' : ℝ} (hn : HasDerivAt n n' y)
    (hny : n y ≠ 0) (h : 0 < 1 - (n z / n y) ^ 2 * (1 - μ ^ 2)) :
    HasDerivAt (charAngle n z μ)
      ((n' / n y) * (1 - charAngle n z μ y ^ 2) / charAngle n z μ y) y := by
  set s : ℝ := if 0 ≤ μ then 1 else -1
  have hs2 : s ^ 2 = 1 := by simp only [s]; split_ifs <;> norm_num
  have hdiv : HasDerivAt (fun t ↦ n z / n t) (-n z * n' / n y ^ 2) y :=
    ((hasDerivAt_const y (n z)).div hn hny).congr_deriv (by ring)
  have hpow : HasDerivAt (fun t ↦ (n z / n t) ^ 2) (2 * (n z / n y) * (-n z * n' / n y ^ 2)) y :=
    (hdiv.pow 2).congr_deriv (by simp)
  have hmul := ((HasDerivAt.const_sub 1 (hpow.mul_const (1 - μ ^ 2))).sqrt h.ne').const_mul s
  rw [show (fun t ↦ s * Real.sqrt (1 - (n z / n t) ^ 2 * (1 - μ ^ 2))) = charAngle n z μ by
    ext t; simp [s, charAngle_apply, snellCos_apply] ] at hmul
  refine hmul.congr_deriv ?_
  have hrt : Real.sqrt (1 - (n z / n y) ^ 2 * (1 - μ ^ 2)) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
  have hs0 : s ≠ 0 := fun h0 ↦ by rw [h0] at hs2; norm_num at hs2
  rw [show charAngle n z μ y = s * Real.sqrt (1 - (n z / n y) ^ 2 * (1 - μ ^ 2)) by
      simp [s, charAngle_apply, snellCos_apply],
    show 1 - (s * Real.sqrt (1 - (n z / n y) ^ 2 * (1 - μ ^ 2))) ^ 2 =
      (n z / n y) ^ 2 * (1 - μ ^ 2) by rw [mul_pow, hs2, one_mul, Real.sq_sqrt h.le]; ring]
  field_simp [hny, hrt, hs0]; rw [hs2]; ring

private theorem mem_Icc_of_mem_uIcc {a b p q t : ℝ} (hab : a ≤ b)
    (hp : p ∈ Set.Icc a b) (hq : q ∈ Set.Icc a b) (ht : t ∈ Set.uIcc p q) : t ∈ Set.Icc a b := by
  rw [← Set.uIcc_of_le hab] at hp hq ⊢; exact Set.uIcc_subset_uIcc hp hq ht

private theorem mono_Icc {V : Type*} [NormedAddCommGroup V] {f : ℝ → V}
    {a b p q : ℝ} (hab : a ≤ b) (hf : IntervalIntegrable f volume a b)
    (hp : p ∈ Set.Icc a b) (hq : q ∈ Set.Icc a b) : IntervalIntegrable f volume p q :=
  hf.mono_set (Set.uIcc_subset_uIcc (by rwa [Set.uIcc_of_le hab]) (by rwa [Set.uIcc_of_le hab]))

private theorem continuousOn_prim_right {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V} {a b c : ℝ} (hab : a ≤ b) (hc : c ∈ Set.Icc a b)
    (hf : IntervalIntegrable f volume a b) :
    ContinuousOn (fun t ↦ ∫ y in c..t, f y) (Set.Icc a b) := by
  have h := intervalIntegral.continuousOn_primitive_interval' hf (by rwa [Set.uIcc_of_le hab])
  rwa [Set.uIcc_of_le hab] at h

private theorem continuousOn_prim_left {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V} {a b c : ℝ} (hab : a ≤ b) (hc : c ∈ Set.Icc a b)
    (hf : IntervalIntegrable f volume a b) :
    ContinuousOn (fun t ↦ ∫ y in t..c, f y) (Set.Icc a b) :=
  (continuousOn_prim_right hab hc hf).neg.congr fun t _ ↦ by simp [intervalIntegral.integral_symm c]

/-- Forward characteristic integration (`\eqref{gensolpm}` forward branch). -/
theorem char_ode_solve_forward {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {κ ω : ℝ → ℝ} {u s : ℝ → V} {a z : ℝ} (haz : a ≤ z)
    (hω_pos : ∀ y ∈ Set.Icc a z, 0 < ω y)
    (hκ_cont : ContinuousOn κ (Set.Icc a z)) (hω_cont : ContinuousOn ω (Set.Icc a z))
    (hs_cont : ContinuousOn s (Set.Icc a z)) (hu_cont : ContinuousOn u (Set.Icc a z))
    (hode : ∀ y ∈ Set.Ioo a z, HasDerivAt u (-(κ y / ω y) • u y + (ω y)⁻¹ • s y) y) :
    u z = Real.exp (-∫ y in a..z, κ y / ω y) • u a +
      ∫ z' in a..z, Real.exp (-∫ y in z'..z, κ y / ω y) • ((ω z')⁻¹ • s z') := by
  let f : ℝ → ℝ := fun y ↦ κ y / ω y; let Φ : ℝ → ℝ := fun y ↦ ∫ t in a..y, f t
  let F : ℝ → V := fun y ↦ Real.exp (Φ y) • u y
  let G : ℝ → V := fun y ↦ Real.exp (Φ y) • ((ω y)⁻¹ • s y)
  have hω_ne : ∀ y ∈ Set.Icc a z, ω y ≠ 0 := fun y hy ↦ (hω_pos y hy).ne'
  have hf_cont : ContinuousOn f (Set.Icc a z) := hκ_cont.div hω_cont hω_ne
  have hf_int : IntervalIntegrable f volume a z := hf_cont.intervalIntegrable_of_Icc haz
  have hΦ_cont := continuousOn_prim_right haz (Set.left_mem_Icc.mpr haz) hf_int
  have hF_deriv : ∀ y ∈ Set.Ioo a z, HasDerivAt F (G y) y := fun y hy ↦ by
    have hΦ_d := intervalIntegral.integral_hasDerivAt_right
      (mono_Icc haz hf_int (Set.left_mem_Icc.mpr haz) (Set.Ioo_subset_Icc_self hy))
      (ContinuousOn.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo
        (hf_cont.mono Set.Ioo_subset_Icc_self) y hy)
      (hf_cont.continuousAt (Icc_mem_nhds hy.1 hy.2))
    refine (hΦ_d.exp.smul (hode y hy)).congr_deriv ?_
    simp only [G, Φ, f, smul_add, neg_smul, smul_neg, mul_smul]; abel
  have hF_cont : ContinuousOn F (Set.Icc a z) :=
    (Real.continuous_exp.comp_continuousOn hΦ_cont).smul hu_cont
  have hG_int : IntervalIntegrable G volume a z :=
    ((Real.continuous_exp.comp_continuousOn hΦ_cont).smul
      ((hω_cont.inv₀ hω_ne).smul hs_cont)).intervalIntegrable_of_Icc haz
  have hFz : F z = u a + ∫ z' in a..z, G z' := by
    have hFa : F a = u a := by simp [F, Φ]
    rw [← hFa, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le haz hF_cont hF_deriv hG_int]
    abel
  have hmul := congr_arg (fun v : V ↦ Real.exp (-Φ z) • v) hFz
  rw [show Real.exp (-Φ z) • F z = u z by simp [F, smul_smul, ← Real.exp_add], smul_add,
    ← intervalIntegral.integral_smul] at hmul
  rw [hmul]; congr 1
  refine intervalIntegral.integral_congr fun z' hz' ↦ ?_
  rw [Set.uIcc_of_le haz] at hz'
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (mono_Icc haz hf_int (Set.left_mem_Icc.mpr haz) hz')
    (mono_Icc haz hf_int hz' (Set.right_mem_Icc.mpr haz))
  simp only [G]; rw [smul_smul, ← Real.exp_add]; congr 2; dsimp only [Φ, f]; linarith

/-- Backward characteristic integration (`\eqref{gensolpp}` backward branch). -/
theorem char_ode_solve_backward {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {κ ω : ℝ → ℝ} {u s : ℝ → V} {z b : ℝ} (hzb : z ≤ b)
    (hω_neg : ∀ y ∈ Set.Icc z b, ω y < 0)
    (hκ_cont : ContinuousOn κ (Set.Icc z b)) (hω_cont : ContinuousOn ω (Set.Icc z b))
    (hs_cont : ContinuousOn s (Set.Icc z b)) (hu_cont : ContinuousOn u (Set.Icc z b))
    (hode : ∀ y ∈ Set.Ioo z b, HasDerivAt u (-(κ y / ω y) • u y + (ω y)⁻¹ • s y) y) :
    u z = Real.exp (∫ y in z..b, κ y / ω y) • u b -
      ∫ z' in z..b, Real.exp (∫ y in z..z', κ y / ω y) • ((ω z')⁻¹ • s z') := by
  have hmem : ∀ {t : ℝ}, t ∈ Set.Icc (-b) (-z) → -t ∈ Set.Icc z b := fun ht ↦
    ⟨le_neg.mp ht.2, neg_le.mp ht.1⟩
  have hsol := char_ode_solve_forward (κ := fun t ↦ κ (-t)) (ω := fun t ↦ -ω (-t))
    (u := fun t ↦ u (-t)) (s := fun t ↦ s (-t)) (neg_le_neg hzb)
    (fun t ht ↦ neg_pos.mpr (hω_neg (-t) (hmem ht)))
    (hκ_cont.comp continuousOn_neg fun _ ht ↦ hmem ht)
    (hω_cont.comp continuousOn_neg fun _ ht ↦ hmem ht).neg
    (hs_cont.comp continuousOn_neg fun _ ht ↦ hmem ht)
    (hu_cont.comp continuousOn_neg fun _ ht ↦ hmem ht) fun t ht ↦ by
      refine ((hode (-t) ⟨lt_neg.mp ht.2, neg_lt.mp ht.1⟩).scomp t
        (hasDerivAt_neg t)).congr_deriv ?_
      simp only [neg_smul, one_smul, smul_add, smul_neg, div_neg, neg_neg, inv_neg]
  simp only [neg_neg] at hsol; rw [hsol, sub_eq_add_neg]; congr 1
  · congr 2; rw [intervalIntegral.integral_comp_neg (fun y ↦ κ y / (-ω y))]; simp [div_neg]
  · have hc := intervalIntegral.integral_comp_neg (a := -b) (b := -z)
      (fun z' ↦ -(Real.exp (∫ y in z..z', κ y / ω y) • ((ω z')⁻¹ • s z')))
    simp only [neg_neg] at hc; rw [← intervalIntegral.integral_neg, ← hc]
    refine intervalIntegral.integral_congr fun t' _ ↦ ?_
    rw [intervalIntegral.integral_comp_neg (a := t') (b := -z) (fun y ↦ κ y / (-ω y))]
    simp [div_neg, inv_neg]

/-- Exact forward integrating-factor solution for the literal divergence-form equation
$u'(y) - 2\frac{n'(y)}{n(y)} u(y) + \frac{\kappa(y)}{\omega(y)} u(y) = \frac{s(y)}{\omega(y)}$
obtained from `\eqref{vrte}`. -/
theorem char_ode_solve_divForm_forward {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {κ ω n n' : ℝ → ℝ} {u s : ℝ → V} {a z : ℝ} (haz : a ≤ z)
    (hω_pos : ∀ y ∈ Set.Icc a z, 0 < ω y) (hn_ne : ∀ y ∈ Set.Icc a z, n y ≠ 0)
    (hn_cont : ContinuousOn n (Set.Icc a z))
    (hn_deriv : ∀ y ∈ Set.Ioo a z, HasDerivAt n (n' y) y)
    (hκ_cont : ContinuousOn κ (Set.Icc a z)) (hω_cont : ContinuousOn ω (Set.Icc a z))
    (hs_cont : ContinuousOn s (Set.Icc a z)) (hu_cont : ContinuousOn u (Set.Icc a z))
    (hode : ∀ y ∈ Set.Ioo a z,
      HasDerivAt u ((2 * (n' y / n y) - κ y / ω y) • u y + (ω y)⁻¹ • s y) y) :
    u z = ((n z / n a) ^ 2 * Real.exp (-∫ y in a..z, κ y / ω y)) • u a +
      ∫ z' in a..z,
        ((n z / n z') ^ 2 * Real.exp (-∫ y in z'..z, κ y / ω y)) • ((ω z')⁻¹ • s z') := by
  let invn2 : ℝ → ℝ := fun y ↦ (n y ^ 2)⁻¹
  have hinv_cont : ContinuousOn invn2 (Set.Icc a z) :=
    (hn_cont.pow 2).inv₀ fun y hy ↦ pow_ne_zero 2 (hn_ne y hy)
  have hv_ode : ∀ y ∈ Set.Ioo a z, HasDerivAt (fun y ↦ invn2 y • u y)
      (-(κ y / ω y) • (invn2 y • u y) + (ω y)⁻¹ • (invn2 y • s y)) y := fun y hy ↦ by
    have hny : n y ≠ 0 := hn_ne y (Set.Ioo_subset_Icc_self hy)
    have hinv_d : HasDerivAt invn2 (-((2 * n y * n' y) / (n y ^ 2) ^ 2)) y :=
      (((hn_deriv y hy).pow 2).inv (pow_ne_zero 2 hny)).congr_deriv (by simp; ring)
    refine (hinv_d.smul (hode y hy)).congr_deriv ?_
    simp only [invn2, smul_add, smul_smul]
    have hc : -((2 * n y * n' y) / (n y ^ 2) ^ 2) +
        (n y ^ 2)⁻¹ * (2 * (n' y / n y) - κ y / ω y) = -(κ y / ω y) * (n y ^ 2)⁻¹ := by
      field_simp; ring
    rw [← hc, add_smul, mul_comm (n y ^ 2)⁻¹ (ω y)⁻¹]; abel
  have hsol := char_ode_solve_forward haz hω_pos hκ_cont hω_cont (hinv_cont.smul hs_cont)
    (hinv_cont.smul hu_cont) hv_ode
  change (n z ^ 2)⁻¹ • u z = Real.exp (-∫ y in a..z, κ y / ω y) • ((n a ^ 2)⁻¹ • u a) +
    ∫ z' in a..z, Real.exp (-∫ y in z'..z, κ y / ω y) •
      ((ω z')⁻¹ • ((n z' ^ 2)⁻¹ • s z')) at hsol
  have hmul := congr_arg (fun w : V ↦ n z ^ 2 • w) hsol
  rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 (hn_ne z (Set.right_mem_Icc.mpr haz))),
    one_smul, smul_add, ← intervalIntegral.integral_smul] at hmul
  rw [hmul]; congr 1
  · rw [smul_smul, smul_smul]; congr 1; ring
  · refine intervalIntegral.integral_congr fun z' _ ↦ ?_; simp only [smul_smul]; congr 1; ring

/-- Bridge from the 2D PDE `\eqref{vrte}` (literally written with
$\partial_\mu\{(1-\mu^2)\mathbf{I}\}$) along `charAngle n z μ` to the `(n z / n z')^2`
forward solution via `hasDerivAt_charAngle`. -/
theorem char_pde_divForm_solve_forward {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {κ n n' : ℝ → ℝ} {I S : ℝ → ℝ → V} {Iz Iμ : ℝ → V} {a z μ : ℝ}
    (haz : a ≤ z) (hμ : 0 < μ)
    (hrad : ∀ y ∈ Set.Icc a z, 0 < 1 - (n z / n y) ^ 2 * (1 - μ ^ 2))
    (hn_ne : ∀ y ∈ Set.Icc a z, n y ≠ 0) (hn_cont : ContinuousOn n (Set.Icc a z))
    (hn_deriv : ∀ y ∈ Set.Ioo a z, HasDerivAt n (n' y) y)
    (hκ_cont : ContinuousOn κ (Set.Icc a z))
    (hs_cont : ContinuousOn (fun y ↦ S y (charAngle n z μ y)) (Set.Icc a z))
    (hu_cont : ContinuousOn (fun y ↦ I y (charAngle n z μ y)) (Set.Icc a z))
    (hI_fderiv : ∀ y ∈ Set.Ioo a z, HasFDerivAt (Function.uncurry I)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Iz y) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Iμ y)) (y, charAngle n z μ y))
    (hpde : ∀ y ∈ Set.Ioo a z,
      let ωy := charAngle n z μ y
      ωy • Iz y + (n' y / n y) • ((1 - ωy ^ 2) • Iμ y - (2 * ωy) • I y ωy) +
        κ y • I y ωy = S y ωy) :
    I z μ = ((n z / n a) ^ 2 * Real.exp (-∫ y in a..z, κ y / charAngle n z μ y)) •
        I a (charAngle n z μ a) +
      ∫ z' in a..z,
        ((n z / n z') ^ 2 * Real.exp (-∫ y in z'..z, κ y / charAngle n z μ y)) •
          ((charAngle n z μ z')⁻¹ • S z' (charAngle n z μ z')) := by
  let ω : ℝ → ℝ := charAngle n z μ
  have hω_pos : ∀ y ∈ Set.Icc a z, 0 < ω y := fun y hy ↦ by
    simp only [ω, charAngle_of_nonneg hμ.le, charSnellCos_apply, snellCos_apply]
    exact Real.sqrt_pos.mpr (hrad y hy)
  have hω_cont : ContinuousOn ω (Set.Icc a z) :=
    (((continuousOn_const (c := (1 : ℝ))).sub
      ((((continuousOn_const (c := n z)).div hn_cont hn_ne).pow 2).mul_const
        (1 - μ ^ 2))).sqrt).congr fun y _ ↦ by
      simp only [ω, charAngle_of_nonneg hμ.le, charSnellCos_apply, snellCos_apply,
        Pi.sub_apply, Pi.pow_apply, Pi.div_apply]
  have hode : ∀ y ∈ Set.Ioo a z, HasDerivAt (fun t ↦ I t (ω t))
      ((2 * (n' y / n y) - κ y / ω y) • I y (ω y) + (ω y)⁻¹ • S y (ω y)) y := fun y hy ↦ by
    have hcomp := (hI_fderiv y hy).comp_hasDerivAt y (HasDerivAt.prodMk (hasDerivAt_id y)
      (hasDerivAt_charAngle (hn_deriv y hy) (hn_ne y (Set.Ioo_subset_Icc_self hy))
        (hrad y (Set.Ioo_subset_Icc_self hy))))
    have hω_ne : charAngle n z μ y ≠ 0 := (hω_pos y (Set.Ioo_subset_Icc_self hy)).ne'
    have hp := congr_arg (fun v : V ↦ (ω y)⁻¹ • v) (hpde y hy)
    simp only [ω, smul_add, smul_sub, smul_smul] at hp
    refine hcomp.congr_deriv ?_
    simp only [add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', one_smul]
    have hs1 : (charAngle n z μ y)⁻¹ * charAngle n z μ y = 1 := inv_mul_cancel₀ hω_ne
    have hs2 : (charAngle n z μ y)⁻¹ * (n' y / n y * (2 * charAngle n z μ y)) =
        2 * (n' y / n y) := by field_simp [hω_ne]
    rw [← hp, hs1, one_smul, hs2]
    simp only [ω, sub_smul]
    rw [show (charAngle n z μ y)⁻¹ * (n' y / n y * (1 - charAngle n z μ y ^ 2)) =
        n' y / n y * (1 - charAngle n z μ y ^ 2) / charAngle n z μ y by ring,
      div_eq_mul_inv (κ y), mul_comm (κ y) (charAngle n z μ y)⁻¹]; abel
  have hsol := char_ode_solve_divForm_forward haz hω_pos hn_ne hn_cont hn_deriv hκ_cont
    hω_cont hs_cont hu_cont hode
  dsimp only [ω] at hsol; rwa [charAngle_self (hn_ne z (Set.right_mem_Icc.mpr haz))] at hsol

/-! ### 2. Attenuation Kernel, Characteristic Fields, and Gluing Lemma (Section 5) -/

/-- Attenuation $\phi(z', z'') = \exp(-\int_{z'}^{z''} \frac{\kappa(y)}{\eta(n_z/n_y)}\,dy)$. -/
noncomputable def attenuation (κ n : ℝ → ℝ) (z μ z' z'' : ℝ) : ℝ :=
  Real.exp (-∫ y in z'..z'', κ y / charSnellCos n z μ y)
theorem attenuation_def : attenuation = fun κ n z μ z' z'' ↦
    Real.exp (-∫ y in z'..z'', κ y / charSnellCos n z μ y) := (rfl)
@[simp, grind =] theorem attenuation_apply (κ n : ℝ → ℝ) (z μ z' z'' : ℝ) :
    attenuation κ n z μ z' z'' = Real.exp (-∫ y in z'..z'', κ y / charSnellCos n z μ y) := (rfl)

/-- `attenuation` is strictly positive everywhere. -/
theorem attenuation_pos (κ n : ℝ → ℝ) (z μ z' z'' : ℝ) :
    0 < attenuation κ n z μ z' z'' := Real.exp_pos _

/-- `attenuation` over a zero-length interval equals `1`. -/
theorem attenuation_self (κ n : ℝ → ℝ) (z μ a : ℝ) : attenuation κ n z μ a a = 1 := by
  simp [attenuation_apply]

/-- `attenuation` is even in `μ`. -/
theorem attenuation_neg_mu (κ n : ℝ → ℝ) (z μ z' z'' : ℝ) :
    attenuation κ n z (-μ) z' z'' = attenuation κ n z μ z' z'' := by simp [attenuation_apply]

/-- For `z' ≤ z''` and nonnegative `κ` on `[z', z'']`, `attenuation ≤ 1`. -/
theorem attenuation_le_one {κ n : ℝ → ℝ} {z μ z' z'' : ℝ} (hz : z' ≤ z'')
    (hκ : ∀ y ∈ Set.Icc z' z'', 0 ≤ κ y) : attenuation κ n z μ z' z'' ≤ 1 := by
  rw [attenuation_apply, Real.exp_le_one_iff, neg_nonpos]
  exact intervalIntegral.integral_nonneg hz
    fun y hy ↦ div_nonneg (hκ y hy) (charSnellCos_nonneg n z μ y)

/-- Multiplicative cocycle property of `attenuation`. -/
theorem attenuation_mul {κ n : ℝ → ℝ} {z μ a b c : ℝ}
    (hab : IntervalIntegrable (fun y ↦ κ y / charSnellCos n z μ y) volume a b)
    (hbc : IntervalIntegrable (fun y ↦ κ y / charSnellCos n z μ y) volume b c) :
    attenuation κ n z μ a b * attenuation κ n z μ b c = attenuation κ n z μ a c := by
  rw [attenuation_apply, attenuation_apply, attenuation_apply, ← Real.exp_add, ← neg_add,
    intervalIntegral.integral_add_adjacent_intervals hab hbc]

/-- Invariance of `attenuation` under re-anchoring at `(y, charAngle n z μ y)`. -/
theorem attenuation_trans {κ n : ℝ → ℝ} {z μ y z' z'' : ℝ} (hny : n y ≠ 0)
    (h : 0 ≤ 1 - (n z / n y) ^ 2 * (1 - μ ^ 2)) :
    attenuation κ n y (charAngle n z μ y) z' z'' = attenuation κ n z μ z' z'' := by
  simp only [attenuation_apply]
  congr 2; exact intervalIntegral.integral_congr fun w _ ↦ by rw [charSnellCos_trans hny h]

/-- Characteristic intensity $\mathcal{I}(y) = \mathbf{I}(y, \omega(y))$ (without $\eta$). -/
noncomputable def charIntensity {V : Type*} (n : ℝ → ℝ) (I : ℝ → ℝ → V) (z μ y : ℝ) : V :=
  I y (charAngle n z μ y)
theorem charIntensity_def {V : Type*} : (charIntensity : (ℝ → ℝ) → (ℝ → ℝ → V) → ℝ → ℝ → ℝ → V) =
    fun n I z μ y ↦ I y (charAngle n z μ y) := (rfl)
@[simp, grind =] theorem charIntensity_apply {V : Type*} (n : ℝ → ℝ) (I : ℝ → ℝ → V)
    (z μ y : ℝ) : charIntensity n I z μ y = I y (charAngle n z μ y) := (rfl)

/-- At `y = z` (with `n z ≠ 0`), `charIntensity` equals `I z μ`. -/
theorem charIntensity_self {V : Type*} {n : ℝ → ℝ} (I : ℝ → ℝ → V) {z μ : ℝ}
    (hnz : n z ≠ 0) : charIntensity n I z μ z = I z μ := by
  rw [charIntensity_apply, charAngle_self hnz]

/-- Guarded characteristic source $\mathbf{S}(y, \eta(n_z/n_y)) / \eta(n_z/n_y)$. -/
noncomputable def charSource {V : Type*} [Zero V] [SMul ℝ V] (n : ℝ → ℝ)
    (S : ℝ → ℝ → V) (z μ y : ℝ) : V :=
  if 0 < charSnellCos n z μ y then (charSnellCos n z μ y)⁻¹ • S y (charSnellCos n z μ y) else 0
theorem charSource_def {V : Type*} [Zero V] [SMul ℝ V] :
    (charSource : (ℝ → ℝ) → (ℝ → ℝ → V) → ℝ → ℝ → ℝ → V) = fun n S z μ y ↦
      if 0 < charSnellCos n z μ y then
        (charSnellCos n z μ y)⁻¹ • S y (charSnellCos n z μ y) else 0 := (rfl)
@[simp, grind =] theorem charSource_apply {V : Type*} [Zero V] [SMul ℝ V] (n : ℝ → ℝ)
    (S : ℝ → ℝ → V) (z μ y : ℝ) : charSource n S z μ y = if 0 < charSnellCos n z μ y then
      (charSnellCos n z μ y)⁻¹ • S y (charSnellCos n z μ y) else 0 := (rfl)

/-- `charSource` is even in `μ`. -/
theorem charSource_neg_mu {V : Type*} [Zero V] [SMul ℝ V] (n : ℝ → ℝ)
    (S : ℝ → ℝ → V) (z μ y : ℝ) : charSource n S z (-μ) y = charSource n S z μ y := by
  simp [charSource_apply]

/-- Invariance of `charSource` under re-anchoring at `(y, charAngle n z μ y)`. -/
theorem charSource_trans {V : Type*} [Zero V] [SMul ℝ V] {n : ℝ → ℝ} (S : ℝ → ℝ → V)
    {z μ y w : ℝ} (hny : n y ≠ 0) (h : 0 ≤ 1 - (n z / n y) ^ 2 * (1 - μ ^ 2)) :
    charSource n S y (charAngle n z μ y) w = charSource n S z μ w := by
  simp only [charSource_apply, charSnellCos_trans hny h]

/-- Symmetry `S y (-ν) = S y ν` turns `-(ω y)⁻¹ • S y (ω y)` into `charSource` for `μ < 0`. -/
theorem charSource_eq_neg_omega {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℝ → ℝ}
    {S : ℝ → ℝ → V} {z μ y : ℝ} (hμ : μ < 0) (hpos : 0 < charSnellCos n z μ y)
    (hsym : S y (-charSnellCos n z μ y) = S y (charSnellCos n z μ y)) :
    -(charAngle n z μ y)⁻¹ • S y (charAngle n z μ y) = charSource n S z μ y := by
  rw [charAngle_of_neg hμ, hsym, inv_neg, neg_neg, charSource_apply,
    ite_eq_left_iff.mpr fun h ↦ absurd hpos h]

/-- Combined characteristic solution `\eqref{gensolppm}` across an interface at `z = Y`. -/
noncomputable def gensolCombined {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (κ n : ℝ → ℝ) (I0 IZ : ℝ → V) (S Δ : ℝ → ℝ → V) (Y Z z μ : ℝ) : V :=
  if 0 < μ then attenuation κ n z μ 0 z • I0 (charAngle n z μ 0) +
    (∫ z' in (0 : ℝ)..z, attenuation κ n z μ z' z • charSource n S z μ z') +
    (if Y < z then attenuation κ n z μ Y z • Δ z μ else 0)
  else if μ < 0 then attenuation κ n z μ z Z • IZ (charAngle n z μ Z) +
    (∫ z' in z..Z, attenuation κ n z μ z z' • charSource n S z μ z') -
    (if z < Y then attenuation κ n z μ z Y • Δ z μ else 0)
  else 0
theorem gensolCombined_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    (gensolCombined : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → V) → (ℝ → V) → (ℝ → ℝ → V) →
      (ℝ → ℝ → V) → ℝ → ℝ → ℝ → ℝ → V) = fun κ n I0 IZ S Δ Y Z z μ ↦
    if 0 < μ then attenuation κ n z μ 0 z • I0 (charAngle n z μ 0) +
      (∫ z' in (0 : ℝ)..z, attenuation κ n z μ z' z • charSource n S z μ z') +
      (if Y < z then attenuation κ n z μ Y z • Δ z μ else 0)
    else if μ < 0 then attenuation κ n z μ z Z • IZ (charAngle n z μ Z) +
      (∫ z' in z..Z, attenuation κ n z μ z z' • charSource n S z μ z') -
      (if z < Y then attenuation κ n z μ z Y • Δ z μ else 0)
    else 0 := (rfl)
@[simp, grind =] theorem gensolCombined_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (κ n : ℝ → ℝ) (I0 IZ : ℝ → V) (S Δ : ℝ → ℝ → V) (Y Z z μ : ℝ) :
    gensolCombined κ n I0 IZ S Δ Y Z z μ =
      if 0 < μ then attenuation κ n z μ 0 z • I0 (charAngle n z μ 0) +
        (∫ z' in (0 : ℝ)..z, attenuation κ n z μ z' z • charSource n S z μ z') +
        (if Y < z then attenuation κ n z μ Y z • Δ z μ else 0)
      else if μ < 0 then attenuation κ n z μ z Z • IZ (charAngle n z μ Z) +
        (∫ z' in z..Z, attenuation κ n z μ z z' • charSource n S z μ z') -
        (if z < Y then attenuation κ n z μ z Y • Δ z μ else 0)
      else 0 := (rfl)

private theorem intervalIntegrable_attenuation {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {κ n : ℝ → ℝ} {S : ℝ → ℝ → V} {z μ a b c p q : ℝ} (hab : a ≤ b)
    (left? : Bool) (hκ : IntervalIntegrable (fun y ↦ κ y / charSnellCos n z μ y) volume a b)
    (hS : IntervalIntegrable (charSource n S z μ) volume a b)
    (hc : c ∈ Set.Icc a b) (hp : p ∈ Set.Icc a b) (hq : q ∈ Set.Icc a b) :
    IntervalIntegrable (fun z' ↦ (if left? then attenuation κ n z μ z' c
      else attenuation κ n z μ c z') • charSource n S z μ z') volume p q := by
  have hΦ := continuousOn_prim_right hab (Set.left_mem_Icc.mpr hab) hκ
  let K : ℝ := ∫ y in a..c, κ y / charSnellCos n z μ y
  have hφ : ContinuousOn (fun z' ↦ if left? then attenuation κ n z μ z' c
      else attenuation κ n z μ c z') (Set.Icc a b) := by
    cases left?
    · refine (Real.continuous_exp.comp_continuousOn
        ((hΦ.sub (continuousOn_const (c := K))).neg)).congr fun z' hz' ↦ ?_
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (mono_Icc hab hκ (Set.left_mem_Icc.mpr hab) hc) (mono_Icc hab hκ hc hz')
      simp only [attenuation_apply, Bool.false_eq_true, ↓reduceIte]
      congr 1; dsimp only [Function.comp_apply, Pi.neg_apply, Pi.sub_apply, K]; linarith
    · refine (Real.continuous_exp.comp_continuousOn
        (hΦ.sub (continuousOn_const (c := K)))).congr fun z' hz' ↦ ?_
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (mono_Icc hab hκ (Set.left_mem_Icc.mpr hab) hz') (mono_Icc hab hκ hz' hc)
      simp only [attenuation_apply, ↓reduceIte]
      congr 1; dsimp only [Function.comp_apply, Pi.sub_apply, K]; linarith
  exact (mono_Icc hab hS hp hq).continuousOn_smul
    (hφ.mono fun _ ht ↦ mem_Icc_of_mem_uIcc hab hp hq ht)

/-- Gluing lemma (, TeX L473-613). -/
theorem gensol_gluing_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {κ n : ℝ → ℝ} {I0 IZ : ℝ → V} {I S IYminus IYplus Δ : ℝ → ℝ → V} {Y Z z μ : ℝ}
    (hY : 0 < Y) (hYZ : Y < Z) (hz : z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z) (hμ : μ ≠ 0)
    (hκ_int : IntervalIntegrable (fun y ↦ κ y / charSnellCos n z μ y) volume 0 Z)
    (hS_int : IntervalIntegrable (charSource n S z μ) volume 0 Z)
    (hz_lt : z ∈ Set.Ioo 0 Y → I z μ = if 0 < μ then
        attenuation κ n z μ 0 z • I0 (charAngle n z μ 0) +
          ∫ z' in (0 : ℝ)..z, attenuation κ n z μ z' z • charSource n S z μ z'
      else attenuation κ n z μ z Y • IYminus z μ +
        ∫ z' in z..Y, attenuation κ n z μ z z' • charSource n S z μ z')
    (hz_gt : z ∈ Set.Ioo Y Z → I z μ = if 0 < μ then
        attenuation κ n z μ Y z • IYplus z μ +
          ∫ z' in Y..z, attenuation κ n z μ z' z • charSource n S z μ z'
      else attenuation κ n z μ z Z • IZ (charAngle n z μ Z) +
        ∫ z' in z..Z, attenuation κ n z μ z z' • charSource n S z μ z')
    (hI_plus_lim : z ∈ Set.Ioo 0 Y → μ < 0 → IYplus z μ =
      attenuation κ n z μ Y Z • IZ (charAngle n z μ Z) +
        ∫ z' in Y..Z, attenuation κ n z μ Y z' • charSource n S z μ z')
    (hI_minus_lim : z ∈ Set.Ioo Y Z → 0 < μ → IYminus z μ =
      attenuation κ n z μ 0 Y • I0 (charAngle n z μ 0) +
        ∫ z' in (0 : ℝ)..Y, attenuation κ n z μ z' Y • charSource n S z μ z')
    (hjump : IYplus z μ = IYminus z μ + Δ z μ) :
    I z μ = gensolCombined κ n I0 IZ S Δ Y Z z μ := by
  have h0Z : (0 : ℝ) ≤ Z := (hY.trans hYZ).le; have hm0 : (0 : ℝ) ∈ Set.Icc 0 Z := ⟨le_rfl, h0Z⟩
  have hmY : Y ∈ Set.Icc 0 Z := ⟨hY.le, hYZ.le⟩; have hmZ : Z ∈ Set.Icc 0 Z := ⟨h0Z, le_rfl⟩
  rcases hz with hzlt | hzgt
  · have hmz : z ∈ Set.Icc 0 Z := ⟨hzlt.1.le, (hzlt.2.trans hYZ).le⟩
    rcases lt_or_gt_of_ne hμ with hneg | hpos
    · simp only [hz_lt hzlt, gensolCombined_apply, hneg, hzlt.2, not_lt.mpr hneg.le, ↓reduceIte]
      rw [eq_sub_of_add_eq hjump.symm, hI_plus_lim hzlt hneg, smul_sub, smul_add, smul_smul,
        attenuation_mul (mono_Icc h0Z hκ_int hmz hmY) (mono_Icc h0Z hκ_int hmY hmZ),
        ← intervalIntegral.integral_smul]
      have hcongr : ∫ z' in Y..Z, attenuation κ n z μ z Y •
          (attenuation κ n z μ Y z' • charSource n S z μ z') =
          ∫ z' in Y..Z, attenuation κ n z μ z z' • charSource n S z μ z' :=
        intervalIntegral.integral_congr fun z' hz' ↦ by
          rw [Set.uIcc_of_le hYZ.le] at hz'
          rw [smul_smul, attenuation_mul (mono_Icc h0Z hκ_int hmz hmY)
            (mono_Icc h0Z hκ_int hmY ⟨hY.le.trans hz'.1, hz'.2⟩)]
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (by simpa only [Bool.false_eq_true, ↓reduceIte] using
          intervalIntegrable_attenuation h0Z false hκ_int hS_int hmz hmz hmY)
        (by simpa only [Bool.false_eq_true, ↓reduceIte] using
          intervalIntegrable_attenuation h0Z false hκ_int hS_int hmz hmY hmZ)
      rw [hcongr, ← hadd, sub_eq_add_neg]; abel
    · simp only [hz_lt hzlt, gensolCombined_apply, hpos, not_lt.mpr hzlt.2.le, ↓reduceIte,
        add_zero]
  · have hmz : z ∈ Set.Icc 0 Z := ⟨(hY.trans hzgt.1).le, hzgt.2.le⟩
    rcases lt_or_gt_of_ne hμ with hneg | hpos
    · simp only [hz_gt hzgt, gensolCombined_apply, hneg, not_lt.mpr hneg.le,
        not_lt.mpr hzgt.1.le, ↓reduceIte, sub_zero]
    · simp only [hz_gt hzgt, gensolCombined_apply, hpos, hzgt.1, ↓reduceIte]
      rw [hjump, hI_minus_lim hzgt hpos, smul_add, smul_add, smul_smul,
        mul_comm (attenuation κ n z μ Y z),
        attenuation_mul (mono_Icc h0Z hκ_int hm0 hmY) (mono_Icc h0Z hκ_int hmY hmz),
        ← intervalIntegral.integral_smul]
      have hcongr : ∫ z' in (0 : ℝ)..Y, attenuation κ n z μ Y z •
          (attenuation κ n z μ z' Y • charSource n S z μ z') =
          ∫ z' in (0 : ℝ)..Y, attenuation κ n z μ z' z • charSource n S z μ z' :=
        intervalIntegral.integral_congr fun z' hz' ↦ by
          rw [Set.uIcc_of_le hY.le] at hz'
          rw [smul_smul, mul_comm, attenuation_mul
            (mono_Icc h0Z hκ_int ⟨hz'.1, hz'.2.trans hYZ.le⟩ hmY) (mono_Icc h0Z hκ_int hmY hmz)]
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (by simpa only [↓reduceIte] using
          intervalIntegrable_attenuation h0Z true hκ_int hS_int hmz hm0 hmY)
        (by simpa only [↓reduceIte] using
          intervalIntegrable_attenuation h0Z true hκ_int hS_int hmz hmY hmz)
      rw [hcongr, ← hadd]; abel

/-! ### 3. Fresnel Jump `Δ` and Piecewise-Constant Solution (Section 6) -/

/-- Literal Section 6 notation $\eta_\pm(n) = (1 - n_\pm^2 (1 - \eta(n)^2))^{1/2}$ from L623. -/
noncomputable def paperEtaPM (nPM n μ : ℝ) : ℝ :=
  Real.sqrt (1 - nPM ^ 2 * (1 - snellCos n μ ^ 2))
theorem paperEtaPM_def : paperEtaPM = fun nPM n μ ↦
    Real.sqrt (1 - nPM ^ 2 * (1 - snellCos n μ ^ 2)) := (rfl)
@[simp, grind =] theorem paperEtaPM_apply (nPM n μ : ℝ) :
    paperEtaPM nPM n μ = Real.sqrt (1 - nPM ^ 2 * (1 - snellCos n μ ^ 2)) := (rfl)

/-- When `n = 1` (same side of interface), `paperEtaPM nPM 1 μ = snellCos nPM μ`. -/
theorem paperEtaPM_one (nPM μ : ℝ) : paperEtaPM nPM 1 μ = snellCos nPM μ := by
  rw [paperEtaPM_apply, snellCos_apply, snellCos_apply,
    show (1 : ℝ) - 1 ^ 2 * (1 - μ ^ 2) = μ ^ 2 by ring, Real.sq_sqrt (sq_nonneg μ)]

/-- Abstract Section 6 Fresnel jump formula `\eqref{delta}` (L670-690). -/
noncomputable def fresnelJumpAbstract (Xpm Ypm Xmp Ymp : Matrix (Fin 2) (Fin 2) ℝ)
    (φ0Y φYZ φPM0Y φMPYZ : ℝ)
    (I0 IZ I0opp IZopp Ipm0 ImpZ src0Y srcYZ src0Yopp srcYZopp srcPM0Y srcMPYZ : Fin 2 → ℝ)
    (μ : ℝ) : Fin 2 → ℝ :=
  if 0 < μ then
    Xpm *ᵥ (φYZ • IZopp + srcYZopp) + Ypm *ᵥ (φPM0Y • Ipm0 + srcPM0Y) - (φ0Y • I0 + src0Y)
  else if μ < 0 then
    (φYZ • IZ + srcYZ) - Xmp *ᵥ (φ0Y • I0opp + src0Yopp) - Ymp *ᵥ (φMPYZ • ImpZ + srcMPYZ)
  else 0
theorem fresnelJumpAbstract_def : fresnelJumpAbstract = fun Xpm Ypm Xmp Ymp φ0Y φYZ φPM0Y φMPYZ
    I0 IZ I0opp IZopp Ipm0 ImpZ src0Y srcYZ src0Yopp srcYZopp srcPM0Y srcMPYZ μ ↦
  if 0 < μ then
    Xpm *ᵥ (φYZ • IZopp + srcYZopp) + Ypm *ᵥ (φPM0Y • Ipm0 + srcPM0Y) - (φ0Y • I0 + src0Y)
  else if μ < 0 then
    (φYZ • IZ + srcYZ) - Xmp *ᵥ (φ0Y • I0opp + src0Yopp) - Ymp *ᵥ (φMPYZ • ImpZ + srcMPYZ)
  else 0 := (rfl)
@[simp, grind =] theorem fresnelJumpAbstract_apply (Xpm Ypm Xmp Ymp : Matrix (Fin 2) (Fin 2) ℝ)
    (φ0Y φYZ φPM0Y φMPYZ : ℝ)
    (I0 IZ I0opp IZopp Ipm0 ImpZ src0Y srcYZ src0Yopp srcYZopp srcPM0Y srcMPYZ : Fin 2 → ℝ)
    (μ : ℝ) :
    fresnelJumpAbstract Xpm Ypm Xmp Ymp φ0Y φYZ φPM0Y φMPYZ I0 IZ I0opp IZopp Ipm0 ImpZ
      src0Y srcYZ src0Yopp srcYZopp srcPM0Y srcMPYZ μ = if 0 < μ then
      Xpm *ᵥ (φYZ • IZopp + srcYZopp) + Ypm *ᵥ (φPM0Y • Ipm0 + srcPM0Y) - (φ0Y • I0 + src0Y)
    else if μ < 0 then
      (φYZ • IZ + srcYZ) - Xmp *ᵥ (φ0Y • I0opp + src0Yopp) - Ymp *ᵥ (φMPYZ • ImpZ + srcMPYZ)
    else 0 := (rfl)

/-- Algebraic recovery of `\Delta = I(Y^+) - I(Y^-)` from Section 6 Fresnel substitution. -/
theorem fresnelJumpAbstract_eq_diff
    {Xpm Ypm Xmp Ymp : Matrix (Fin 2) (Fin 2) ℝ} {φ0Y φYZ φPM0Y φMPYZ : ℝ}
    {I0 IZ I0opp IZopp Ipm0 ImpZ src0Y srcYZ src0Yopp srcYZopp srcPM0Y srcMPYZ : Fin 2 → ℝ}
    {IYminus IYplus : Fin 2 → ℝ} {μ : ℝ} (hμ : μ ≠ 0)
    (hpos : 0 < μ → IYminus = φ0Y • I0 + src0Y ∧
      IYplus = Xpm *ᵥ (φYZ • IZopp + srcYZopp) + Ypm *ᵥ (φPM0Y • Ipm0 + srcPM0Y))
    (hneg : μ < 0 → IYplus = φYZ • IZ + srcYZ ∧
      IYminus = Xmp *ᵥ (φ0Y • I0opp + src0Yopp) + Ymp *ᵥ (φMPYZ • ImpZ + srcMPYZ)) :
    fresnelJumpAbstract Xpm Ypm Xmp Ymp φ0Y φYZ φPM0Y φMPYZ I0 IZ I0opp IZopp Ipm0 ImpZ
      src0Y srcYZ src0Yopp srcYZopp srcPM0Y srcMPYZ μ = IYplus - IYminus := by
  rcases lt_or_gt_of_ne hμ with h | h
  · obtain ⟨hp, hm⟩ := hneg h
    simp only [fresnelJumpAbstract_apply, not_lt.mpr h.le, h, ↓reduceIte, hp, hm]; abel
  · obtain ⟨hm, hp⟩ := hpos h; simp only [fresnelJumpAbstract_apply, h, ↓reduceIte, hm, hp]

/-- Difference of two `fresnelJumpAbstract` values with shared matrices and boundary data. -/
theorem fresnelJumpAbstract_sub
    (Xpm Ypm Xmp Ymp : Matrix (Fin 2) (Fin 2) ℝ) (φ0Y φYZ φPM0Y φMPYZ : ℝ)
    (I0 IZ I0opp IZopp Ipm0 ImpZ src0Y srcYZ src0Yopp srcYZopp srcPM0Y srcMPYZ
      src0Y' srcYZ' src0Yopp' srcYZopp' srcPM0Y' srcMPYZ' : Fin 2 → ℝ) (μ : ℝ) :
    fresnelJumpAbstract Xpm Ypm Xmp Ymp φ0Y φYZ φPM0Y φMPYZ I0 IZ I0opp IZopp Ipm0 ImpZ
        src0Y srcYZ src0Yopp srcYZopp srcPM0Y srcMPYZ μ -
      fresnelJumpAbstract Xpm Ypm Xmp Ymp φ0Y φYZ φPM0Y φMPYZ I0 IZ I0opp IZopp Ipm0 ImpZ
        src0Y' srcYZ' src0Yopp' srcYZopp' srcPM0Y' srcMPYZ' μ =
      fresnelJumpAbstract Xpm Ypm Xmp Ymp 0 0 0 0 0 0 0 0 0 0
        (src0Y - src0Y') (srcYZ - srcYZ') (src0Yopp - src0Yopp') (srcYZopp - srcYZopp')
        (srcPM0Y - srcPM0Y') (srcMPYZ - srcMPYZ') μ := by
  simp only [fresnelJumpAbstract_apply, zero_smul, zero_add]
  split_ifs <;> simp only [Matrix.mulVec_sub, Matrix.mulVec_add, sub_zero] <;> abel

/-- Forward characteristic propagator on a constant-index layer `[a, b]` with positive guard. -/
noncomputable def pcBranchForward {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (κ : ℝ → ℝ) (I0 : ℝ → V) (S : ℝ → ℝ → V) (a b ν : ℝ) : V :=
  Real.exp (-∫ y in a..b, κ y / ν) • I0 ν +
    ∫ z' in a..b, Real.exp (-∫ y in z'..b, κ y / ν) • (if 0 < ν then ν⁻¹ • S z' ν else 0)
theorem pcBranchForward_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    (pcBranchForward : (ℝ → ℝ) → (ℝ → V) → (ℝ → ℝ → V) → ℝ → ℝ → ℝ → V) = fun κ I0 S a b ν ↦
      Real.exp (-∫ y in a..b, κ y / ν) • I0 ν + ∫ z' in a..b,
        Real.exp (-∫ y in z'..b, κ y / ν) • (if 0 < ν then ν⁻¹ • S z' ν else 0) := (rfl)
@[simp, grind =] theorem pcBranchForward_apply {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (κ : ℝ → ℝ) (I0 : ℝ → V) (S : ℝ → ℝ → V) (a b ν : ℝ) :
    pcBranchForward κ I0 S a b ν = Real.exp (-∫ y in a..b, κ y / ν) • I0 ν + ∫ z' in a..b,
      Real.exp (-∫ y in z'..b, κ y / ν) • (if 0 < ν then ν⁻¹ • S z' ν else 0) := (rfl)

/-- Backward characteristic propagator on a constant-index layer `[a, b]` with positive guard. -/
noncomputable def pcBranchBackward {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (κ : ℝ → ℝ) (IZ : ℝ → V) (S : ℝ → ℝ → V) (a b ν : ℝ) : V :=
  Real.exp (-∫ y in a..b, κ y / ν) • IZ (-ν) +
    ∫ z' in a..b, Real.exp (-∫ y in a..z', κ y / ν) • (if 0 < ν then ν⁻¹ • S z' ν else 0)
theorem pcBranchBackward_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    (pcBranchBackward : (ℝ → ℝ) → (ℝ → V) → (ℝ → ℝ → V) → ℝ → ℝ → ℝ → V) = fun κ IZ S a b ν ↦
      Real.exp (-∫ y in a..b, κ y / ν) • IZ (-ν) + ∫ z' in a..b,
        Real.exp (-∫ y in a..z', κ y / ν) • (if 0 < ν then ν⁻¹ • S z' ν else 0) := (rfl)
@[simp, grind =] theorem pcBranchBackward_apply {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (κ : ℝ → ℝ) (IZ : ℝ → V) (S : ℝ → ℝ → V) (a b ν : ℝ) :
    pcBranchBackward κ IZ S a b ν = Real.exp (-∫ y in a..b, κ y / ν) • IZ (-ν) + ∫ z' in a..b,
      Real.exp (-∫ y in a..z', κ y / ν) • (if 0 < ν then ν⁻¹ • S z' ν else 0) := (rfl)

/-- Exact piecewise-constant Fresnel jump `Δ` in `[I_l, I_r]^T` coordinates. -/
noncomputable def fresnelJumpIlIr (nMinus nPlus : ℝ) (κ : ℝ → ℝ)
    (I0 IZ : ℝ → Fin 2 → ℝ) (S : ℝ → ℝ → Fin 2 → ℝ) (Y Z _z μ : ℝ) : Fin 2 → ℝ :=
  if 0 < μ then fresnelXDiag (nPlus / nMinus) μ *ᵥ pcBranchBackward κ IZ S Y Z μ +
    fresnelYDiag (nPlus / nMinus) μ *ᵥ pcBranchForward κ I0 S 0 Y (snellCos (nPlus / nMinus) μ) -
    pcBranchForward κ I0 S 0 Y (snellCos (nPlus / nMinus) μ)
  else if μ < 0 then pcBranchBackward κ IZ S Y Z (snellCos (nMinus / nPlus) (-μ)) -
    fresnelXDiag (nMinus / nPlus) (-μ) *ᵥ pcBranchForward κ I0 S 0 Y (-μ) -
    fresnelYDiag (nMinus / nPlus) (-μ) *ᵥ
      pcBranchBackward κ IZ S Y Z (snellCos (nMinus / nPlus) (-μ))
  else 0
theorem fresnelJumpIlIr_def : fresnelJumpIlIr = fun nMinus nPlus κ I0 IZ S Y Z _z μ ↦
    if 0 < μ then fresnelXDiag (nPlus / nMinus) μ *ᵥ pcBranchBackward κ IZ S Y Z μ +
      fresnelYDiag (nPlus / nMinus) μ *ᵥ
        pcBranchForward κ I0 S 0 Y (snellCos (nPlus / nMinus) μ) -
      pcBranchForward κ I0 S 0 Y (snellCos (nPlus / nMinus) μ)
    else if μ < 0 then pcBranchBackward κ IZ S Y Z (snellCos (nMinus / nPlus) (-μ)) -
      fresnelXDiag (nMinus / nPlus) (-μ) *ᵥ pcBranchForward κ I0 S 0 Y (-μ) -
      fresnelYDiag (nMinus / nPlus) (-μ) *ᵥ
        pcBranchBackward κ IZ S Y Z (snellCos (nMinus / nPlus) (-μ))
    else 0 := (rfl)
@[simp, grind =] theorem fresnelJumpIlIr_apply (nMinus nPlus : ℝ) (κ : ℝ → ℝ)
    (I0 IZ : ℝ → Fin 2 → ℝ) (S : ℝ → ℝ → Fin 2 → ℝ) (Y Z _z μ : ℝ) :
    fresnelJumpIlIr nMinus nPlus κ I0 IZ S Y Z _z μ =
      if 0 < μ then fresnelXDiag (nPlus / nMinus) μ *ᵥ pcBranchBackward κ IZ S Y Z μ +
        fresnelYDiag (nPlus / nMinus) μ *ᵥ
          pcBranchForward κ I0 S 0 Y (snellCos (nPlus / nMinus) μ) -
        pcBranchForward κ I0 S 0 Y (snellCos (nPlus / nMinus) μ)
      else if μ < 0 then pcBranchBackward κ IZ S Y Z (snellCos (nMinus / nPlus) (-μ)) -
        fresnelXDiag (nMinus / nPlus) (-μ) *ᵥ pcBranchForward κ I0 S 0 Y (-μ) -
        fresnelYDiag (nMinus / nPlus) (-μ) *ᵥ
          pcBranchBackward κ IZ S Y Z (snellCos (nMinus / nPlus) (-μ))
      else 0 := (rfl)

/-- Expressing `fresnelJumpIlIr` directly as a `fresnelJumpAbstract` evaluation. -/
theorem fresnelJumpIlIr_eq_fresnelJumpAbstract (nMinus nPlus : ℝ) (κ : ℝ → ℝ)
    (I0 IZ : ℝ → Fin 2 → ℝ) (S : ℝ → ℝ → Fin 2 → ℝ) (Y Z _z μ : ℝ) :
    let ηpm := snellCos (nPlus / nMinus) μ; let ηmp := snellCos (nMinus / nPlus) (-μ)
    let φ0Y := if 0 < μ then Real.exp (-∫ y in (0 : ℝ)..Y, κ y / ηpm)
      else Real.exp (-∫ y in (0 : ℝ)..Y, κ y / (-μ))
    let φYZ := if 0 < μ then Real.exp (-∫ y in Y..Z, κ y / μ)
      else Real.exp (-∫ y in Y..Z, κ y / ηmp)
    let src0Y := ∫ z' in (0 : ℝ)..Y, Real.exp (-∫ y in z'..Y, κ y / ηpm) •
      (if 0 < ηpm then ηpm⁻¹ • S z' ηpm else 0)
    let srcYZ := ∫ z' in Y..Z, Real.exp (-∫ y in Y..z', κ y / ηmp) •
      (if 0 < ηmp then ηmp⁻¹ • S z' ηmp else 0)
    let src0Yopp := ∫ z' in (0 : ℝ)..Y, Real.exp (-∫ y in z'..Y, κ y / (-μ)) •
      (if 0 < -μ then (-μ)⁻¹ • S z' (-μ) else 0)
    let srcYZopp := ∫ z' in Y..Z, Real.exp (-∫ y in Y..z', κ y / μ) •
      (if 0 < μ then μ⁻¹ • S z' μ else 0)
    fresnelJumpIlIr nMinus nPlus κ I0 IZ S Y Z _z μ = fresnelJumpAbstract
      (fresnelXDiag (nPlus / nMinus) μ) (fresnelYDiag (nPlus / nMinus) μ)
      (fresnelXDiag (nMinus / nPlus) (-μ)) (fresnelYDiag (nMinus / nPlus) (-μ)) φ0Y φYZ
      (Real.exp (-∫ y in (0 : ℝ)..Y, κ y / ηpm)) (Real.exp (-∫ y in Y..Z, κ y / ηmp))
      (I0 ηpm) (IZ (-ηmp)) (I0 (-μ)) (IZ (-μ)) (I0 ηpm) (IZ (-ηmp))
      src0Y srcYZ src0Yopp srcYZopp src0Y srcYZ μ := by
  dsimp only; rw [fresnelJumpIlIr_apply, fresnelJumpAbstract_apply]
  rcases lt_trichotomy μ 0 with hneg | rfl | hpos
  · simp only [not_lt.mpr hneg.le, hneg, ↓reduceIte, pcBranchForward_apply,
      pcBranchBackward_apply]
  · simp
  · simp only [hpos, ↓reduceIte, pcBranchForward_apply, pcBranchBackward_apply]

/-- Left-hand interface limit trace $I(Y^-, \mu)$ for the piecewise-constant medium. -/
noncomputable def fresnelInterfaceMinus (nMinus nPlus : ℝ) (κ : ℝ → ℝ)
    (I0 IZ : ℝ → Fin 2 → ℝ) (S : ℝ → ℝ → Fin 2 → ℝ) (Y Z μ : ℝ) : Fin 2 → ℝ :=
  if 0 < μ then pcBranchForward κ I0 S 0 Y μ
  else if μ < 0 then fresnelXDiag (nMinus / nPlus) (-μ) *ᵥ pcBranchForward κ I0 S 0 Y (-μ) +
    fresnelYDiag (nMinus / nPlus) (-μ) *ᵥ
      pcBranchBackward κ IZ S Y Z (snellCos (nMinus / nPlus) (-μ)) else 0
theorem fresnelInterfaceMinus_def : fresnelInterfaceMinus = fun nMinus nPlus κ I0 IZ S Y Z μ ↦
    if 0 < μ then pcBranchForward κ I0 S 0 Y μ
    else if μ < 0 then fresnelXDiag (nMinus / nPlus) (-μ) *ᵥ pcBranchForward κ I0 S 0 Y (-μ) +
      fresnelYDiag (nMinus / nPlus) (-μ) *ᵥ
        pcBranchBackward κ IZ S Y Z (snellCos (nMinus / nPlus) (-μ)) else 0 := (rfl)
@[simp, grind =] theorem fresnelInterfaceMinus_apply (nMinus nPlus : ℝ) (κ : ℝ → ℝ)
    (I0 IZ : ℝ → Fin 2 → ℝ) (S : ℝ → ℝ → Fin 2 → ℝ) (Y Z μ : ℝ) :
    fresnelInterfaceMinus nMinus nPlus κ I0 IZ S Y Z μ =
      if 0 < μ then pcBranchForward κ I0 S 0 Y μ
      else if μ < 0 then fresnelXDiag (nMinus / nPlus) (-μ) *ᵥ pcBranchForward κ I0 S 0 Y (-μ) +
        fresnelYDiag (nMinus / nPlus) (-μ) *ᵥ
          pcBranchBackward κ IZ S Y Z (snellCos (nMinus / nPlus) (-μ)) else 0 := (rfl)

/-- Right-hand interface limit trace $I(Y^+, \mu)$ for the piecewise-constant medium. -/
noncomputable def fresnelInterfacePlus (nMinus nPlus : ℝ) (κ : ℝ → ℝ)
    (I0 IZ : ℝ → Fin 2 → ℝ) (S : ℝ → ℝ → Fin 2 → ℝ) (Y Z μ : ℝ) : Fin 2 → ℝ :=
  if 0 < μ then fresnelXDiag (nPlus / nMinus) μ *ᵥ pcBranchBackward κ IZ S Y Z μ +
    fresnelYDiag (nPlus / nMinus) μ *ᵥ pcBranchForward κ I0 S 0 Y (snellCos (nPlus / nMinus) μ)
  else if μ < 0 then pcBranchBackward κ IZ S Y Z (-μ) else 0
theorem fresnelInterfacePlus_def : fresnelInterfacePlus = fun nMinus nPlus κ I0 IZ S Y Z μ ↦
    if 0 < μ then fresnelXDiag (nPlus / nMinus) μ *ᵥ pcBranchBackward κ IZ S Y Z μ +
      fresnelYDiag (nPlus / nMinus) μ *ᵥ pcBranchForward κ I0 S 0 Y (snellCos (nPlus / nMinus) μ)
    else if μ < 0 then pcBranchBackward κ IZ S Y Z (-μ) else 0 := (rfl)
@[simp, grind =] theorem fresnelInterfacePlus_apply (nMinus nPlus : ℝ) (κ : ℝ → ℝ)
    (I0 IZ : ℝ → Fin 2 → ℝ) (S : ℝ → ℝ → Fin 2 → ℝ) (Y Z μ : ℝ) :
    fresnelInterfacePlus nMinus nPlus κ I0 IZ S Y Z μ =
      if 0 < μ then fresnelXDiag (nPlus / nMinus) μ *ᵥ pcBranchBackward κ IZ S Y Z μ +
        fresnelYDiag (nPlus / nMinus) μ *ᵥ
          pcBranchForward κ I0 S 0 Y (snellCos (nPlus / nMinus) μ)
      else if μ < 0 then pcBranchBackward κ IZ S Y Z (-μ) else 0 := (rfl)

private theorem fresnelYDiag_of_snellCos_eq_zero {n μ : ℝ} (h : snellCos n μ = 0) :
    fresnelYDiag n μ = 0 := by
  by_cases htr : n ≤ 1 ∨ criticalCos n ≤ μ
  · obtain ⟨hy0, hy1⟩ := fresnelYDiag_of_transmission htr
    ext i j; fin_cases i <;> fin_cases j <;> dsimp
    · rw [hy0, fresnelTransA_apply, h]; ring
    · exact fresnelYDiag_off_diag (by decide)
    · exact fresnelYDiag_off_diag (by decide)
    · rw [hy1, fresnelTransB_apply, h]; ring
  · push Not at htr; exact (fresnelDiag_of_totalReflection htr.1 htr.2).2

/-- `fresnelInterfaceMinus` and `fresnelInterfacePlus` satisfy
`IsFresnelJumpIlIr nMinus nPlus`. -/
theorem fresnelInterface_isFresnelJumpIlIr (nMinus nPlus : ℝ) (κ : ℝ → ℝ)
    (I0 IZ : ℝ → Fin 2 → ℝ) (S : ℝ → ℝ → Fin 2 → ℝ) (Y Z : ℝ) :
    IsFresnelJumpIlIr nMinus nPlus (fresnelInterfaceMinus nMinus nPlus κ I0 IZ S Y Z)
      (fresnelInterfacePlus nMinus nPlus κ I0 IZ S Y Z) := by
  rw [isFresnelJumpIlIr_apply]; intro μ hμ
  have hμ0 : 0 < μ := hμ.1; have hnegμ : -μ < 0 := neg_lt_zero.mpr hμ0
  constructor
  · simp only [fresnelInterfaceMinus_apply, not_lt.mpr hnegμ.le, hnegμ, hμ0, ↓reduceIte, neg_neg]
    congr 1; rcases (snellCos_nonneg (nMinus / nPlus) μ).eq_or_lt with h0 | hpos
    · rw [fresnelYDiag_of_snellCos_eq_zero h0.symm, Matrix.zero_mulVec, Matrix.zero_mulVec]
    · simp only [fresnelInterfacePlus_apply, not_lt.mpr (neg_lt_zero.mpr hpos).le,
        neg_lt_zero.mpr hpos, ↓reduceIte, neg_neg]
  · simp only [fresnelInterfacePlus_apply, hμ0, not_lt.mpr hnegμ.le, hnegμ, ↓reduceIte, neg_neg]
    congr 1; rcases (snellCos_nonneg (nPlus / nMinus) μ).eq_or_lt with h0 | hpos
    · rw [fresnelYDiag_of_snellCos_eq_zero h0.symm, Matrix.zero_mulVec, Matrix.zero_mulVec]
    · simp only [fresnelInterfaceMinus_apply, hpos, ↓reduceIte]

private theorem attenuation_eq_const_Ioo {κ n : ℝ → ℝ} {z μ a b c : ℝ} (hab : a ≤ b)
    (h : ∀ y ∈ Set.Ioo a b, charSnellCos n z μ y = c) :
    attenuation κ n z μ a b = Real.exp (-∫ y in a..b, κ y / c) := by
  simp only [attenuation_apply]
  congr 2; exact intervalIntegral.integral_congr_Ioo_of_le hab fun y hy ↦ by rw [h y hy]

private theorem integrable_exp_src {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {κ : ℝ → ℝ} {S : ℝ → ℝ → V} {a b c : ℝ} (ν : ℝ) (hab : a ≤ b) (right? : Bool)
    (hν : 0 ≤ ν) (hκ : IntervalIntegrable κ volume a b)
    (hS : ∀ η, 0 < η → IntervalIntegrable (fun y ↦ S y η) volume a b) (hc : c ∈ Set.Icc a b) :
    IntervalIntegrable (fun z' ↦ (if right? then Real.exp (-∫ y in c..z', κ y / ν)
      else Real.exp (-∫ y in z'..c, κ y / ν)) • (if 0 < ν then ν⁻¹ • S z' ν else 0))
      volume a b := by
  rcases hν.eq_or_lt with h0 | hpos
  · simp only [show ¬(0 < ν) by linarith, ↓reduceIte, smul_zero]; exact IntervalIntegrable.zero
  · simp only [hpos, ↓reduceIte]
    have hΦ : ContinuousOn (fun z' ↦ if right? then -∫ y in c..z', κ y / ν
        else -∫ y in z'..c, κ y / ν) (Set.Icc a b) := by
      cases right?
      · exact (continuousOn_prim_left hab hc (hκ.div_const ν)).neg
      · exact (continuousOn_prim_right hab hc (hκ.div_const ν)).neg
    have hexp : ContinuousOn (fun z' ↦ if right? then Real.exp (-∫ y in c..z', κ y / ν)
        else Real.exp (-∫ y in z'..c, κ y / ν)) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      exact (Real.continuous_exp.comp_continuousOn hΦ).congr fun z' _ ↦ by cases right? <;> rfl
    exact ((hS ν hpos).smul ν⁻¹).continuousOn_smul hexp

private theorem pc_piecewise_κ_int {n κ : ℝ → ℝ} {Y Z z μ c1 c2 : ℝ}
    (hY : 0 < Y) (hYZ : Y < Z) (hκ : IntervalIntegrable κ volume 0 Z)
    (h1 : ∀ y, y < Y → charSnellCos n z μ y = c1)
    (h2 : ∀ y, Y < y → charSnellCos n z μ y = c2) :
    IntervalIntegrable (fun y ↦ κ y / charSnellCos n z μ y) volume 0 Z := by
  have h0Z : (0 : ℝ) ≤ Z := (hY.trans hYZ).le
  exact ((mono_Icc h0Z hκ ⟨le_rfl, h0Z⟩ ⟨hY.le, hYZ.le⟩).div_const c1 |>.congr_uIoo
      fun y hy ↦ by rw [Set.uIoo_of_le hY.le] at hy; rw [h1 y hy.2]).trans
    ((mono_Icc h0Z hκ ⟨hY.le, hYZ.le⟩ ⟨h0Z, le_rfl⟩).div_const c2 |>.congr_uIoo
      fun y hy ↦ by rw [Set.uIoo_of_le hYZ.le] at hy; rw [h2 y hy.1])

private theorem pc_local_piece {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {κ n : ℝ → ℝ} {S : ℝ → ℝ → V} {z μ Z a b c : ℝ} (h0Z : 0 ≤ Z) (hab : a ≤ b)
    (ha : a ∈ Set.Icc 0 Z) (hb : b ∈ Set.Icc 0 Z) (right? : Bool) (hc : 0 ≤ c)
    (hcs : ∀ y ∈ Set.Ioo a b, charSnellCos n z μ y = c) (hκ : IntervalIntegrable κ volume 0 Z)
    (hS : ∀ ν, 0 < ν → IntervalIntegrable (fun y ↦ S y ν) volume 0 Z) :
    IntervalIntegrable (fun z' ↦ (if right? then attenuation κ n z μ a z'
        else attenuation κ n z μ z' b) • charSource n S z μ z') volume a b ∧
      ∫ z' in a..b, (if right? then attenuation κ n z μ a z'
          else attenuation κ n z μ z' b) • charSource n S z μ z' =
        ∫ z' in a..b, (if right? then Real.exp (-∫ y in a..z', κ y / c)
            else Real.exp (-∫ y in z'..b, κ y / c)) • (if 0 < c then c⁻¹ • S z' c else 0) := by
  have heq : ∀ z' ∈ Set.Ioo a b,
      (if right? then attenuation κ n z μ a z' else attenuation κ n z μ z' b) •
        charSource n S z μ z' =
      (if right? then Real.exp (-∫ y in a..z', κ y / c)
        else Real.exp (-∫ y in z'..b, κ y / c)) • (if 0 < c then c⁻¹ • S z' c else 0) :=
    fun z' hz' ↦ by
      cases right? <;> simp only [Bool.false_eq_true, ↓reduceIte, charSource_apply, hcs z' hz']
      · rw [attenuation_eq_const_Ioo hz'.2.le fun y hy ↦ hcs y ⟨hz'.1.trans hy.1, hy.2⟩]
      · rw [attenuation_eq_const_Ioo hz'.1.le fun y hy ↦ hcs y ⟨hy.1, hy.2.trans hz'.2⟩]
  have hi : IntervalIntegrable (fun z' ↦ (if right? then Real.exp (-∫ y in a..z', κ y / c)
      else Real.exp (-∫ y in z'..b, κ y / c)) • (if 0 < c then c⁻¹ • S z' c else 0))
      volume a b := by
    cases right?
    · simpa only [Bool.false_eq_true, ↓reduceIte] using
        mono_Icc h0Z (integrable_exp_src c h0Z false hc hκ hS hb) ha hb
    · simpa only [↓reduceIte] using
        mono_Icc h0Z (integrable_exp_src c h0Z true hc hκ hS ha) ha hb
  exact ⟨hi.congr_uIoo fun z' hz' ↦ by rw [Set.uIoo_of_le hab] at hz'; exact (heq z' hz').symm,
    intervalIntegral.integral_congr_Ioo_of_le hab heq⟩

private theorem pc_remote_piece {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {κ n : ℝ → ℝ} {S : ℝ → ℝ → V} {z μ Z a b m c K : ℝ} (h0Z : 0 ≤ Z) (hab : a ≤ b)
    (ha : a ∈ Set.Icc 0 Z) (hb : b ∈ Set.Icc 0 Z) (hm : m ∈ Set.Icc 0 Z) (right? : Bool)
    (hc : 0 ≤ c) (hcs : ∀ y ∈ Set.Ioo a b, charSnellCos n z μ y = c)
    (hκ : IntervalIntegrable κ volume 0 Z)
    (hS : ∀ ν, 0 < ν → IntervalIntegrable (fun y ↦ S y ν) volume 0 Z)
    (hκ_int : IntervalIntegrable (fun y ↦ κ y / charSnellCos n z μ y) volume 0 Z)
    (hatt : (if right? then attenuation κ n z μ m a else attenuation κ n z μ b m) =
      Real.exp (-K)) :
    IntervalIntegrable (fun z' ↦ (if right? then attenuation κ n z μ m z'
        else attenuation κ n z μ z' m) • charSource n S z μ z') volume a b ∧
      ∫ z' in a..b, (if right? then attenuation κ n z μ m z'
          else attenuation κ n z μ z' m) • charSource n S z μ z' =
        Real.exp (-K) • ∫ z' in a..b, (if right? then Real.exp (-∫ y in a..z', κ y / c)
            else Real.exp (-∫ y in z'..b, κ y / c)) • (if 0 < c then c⁻¹ • S z' c else 0) := by
  obtain ⟨hi_loc, heq_loc⟩ := pc_local_piece h0Z hab ha hb right? hc hcs hκ hS
  have heq : ∀ z' ∈ Set.Ioo a b, (if right? then attenuation κ n z μ m z'
      else attenuation κ n z μ z' m) • charSource n S z μ z' = Real.exp (-K) •
        ((if right? then attenuation κ n z μ a z' else attenuation κ n z μ z' b) •
          charSource n S z μ z') := fun z' hz' ↦ by
    have hm_z' := mem_Icc_of_mem_uIcc h0Z ha hb
      (by rw [Set.uIcc_of_le hab]; exact Set.Ioo_subset_Icc_self hz')
    cases right? <;> simp only [Bool.false_eq_true, ↓reduceIte] at hatt ⊢
    · rw [smul_smul, mul_comm, ← hatt, attenuation_mul (mono_Icc h0Z hκ_int hm_z' hb)
        (mono_Icc h0Z hκ_int hb hm)]
    · rw [smul_smul, ← hatt, attenuation_mul (mono_Icc h0Z hκ_int hm ha)
        (mono_Icc h0Z hκ_int ha hm_z')]
  refine ⟨(hi_loc.smul (Real.exp (-K))).congr_uIoo fun z' hz' ↦ ?_, ?_⟩
  · rw [Set.uIoo_of_le hab] at hz'; exact (heq z' hz').symm
  · rw [intervalIntegral.integral_congr_Ioo_of_le hab heq, intervalIntegral.integral_smul, heq_loc]

private theorem continuousAt_pc_forward {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {κ : ℝ → ℝ} {S : ℝ → ℝ → V} {Y Z a ν : ℝ} (hY : 0 < Y) (hYZ : Y < Z)
    (ha : a ∈ Set.Icc (0 : ℝ) Z) (hν : 0 < ν) (hκ : IntervalIntegrable κ volume 0 Z)
    (hS : ∀ η, 0 < η → IntervalIntegrable (fun y ↦ S y η) volume 0 Z) (v : V) :
    ContinuousAt (fun z ↦ Real.exp (-∫ y in a..z, κ y / ν) • v +
      ∫ z' in a..z, Real.exp (-∫ y in z'..z, κ y / ν) • (ν⁻¹ • S z' ν)) Y := by
  have h0Z : (0 : ℝ) ≤ Z := (hY.trans hYZ).le; have hκ0Z := hκ.div_const ν
  let g : ℝ → V := fun z' ↦ Real.exp (∫ y in a..z', κ y / ν) • (ν⁻¹ • S z' ν)
  have hg : IntervalIntegrable g volume 0 Z := by
    simpa only [g, Bool.false_eq_true, ↓reduceIte, hν, intervalIntegral.integral_symm a,
      neg_neg] using integrable_exp_src ν h0Z false hν.le hκ hS ha
  refine ((Real.continuous_exp.continuousAt.comp ((continuousOn_prim_right h0Z ha hκ0Z).continuousAt
      (Icc_mem_nhds hY hYZ)).neg).smul ((continuousAt_const (y := v)).add
      ((continuousOn_prim_right h0Z ha hg).continuousAt (Icc_mem_nhds hY hYZ)))).congr ?_
  filter_upwards [Icc_mem_nhds hY hYZ] with z hz
  change Real.exp (-∫ y in a..z, κ y / ν) • (v + ∫ y in a..z, g y) = _
  rw [smul_add, ← intervalIntegral.integral_smul]; congr 1
  refine intervalIntegral.integral_congr fun z' hz' ↦ ?_
  have hz'm := mem_Icc_of_mem_uIcc h0Z ha hz hz'
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (mono_Icc h0Z hκ0Z ha hz'm) (mono_Icc h0Z hκ0Z hz'm hz)
  simp only [g]; rw [smul_smul, ← Real.exp_add]; congr 2; linarith

private theorem continuousAt_pc_backward {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {κ : ℝ → ℝ} {S : ℝ → ℝ → V} {Y Z b ν : ℝ} (hY : 0 < Y) (hYZ : Y < Z)
    (hb : b ∈ Set.Icc (0 : ℝ) Z) (hν : 0 < ν) (hκ : IntervalIntegrable κ volume 0 Z)
    (hS : ∀ η, 0 < η → IntervalIntegrable (fun y ↦ S y η) volume 0 Z) (v : V) :
    ContinuousAt (fun z ↦ Real.exp (-∫ y in z..b, κ y / ν) • v +
      ∫ z' in z..b, Real.exp (-∫ y in z..z', κ y / ν) • (ν⁻¹ • S z' ν)) Y := by
  have h0Z : (0 : ℝ) ≤ Z := (hY.trans hYZ).le; have hκ0Z := hκ.div_const ν
  let g : ℝ → V := fun z' ↦ Real.exp (∫ y in z'..b, κ y / ν) • (ν⁻¹ • S z' ν)
  have hg : IntervalIntegrable g volume 0 Z := by
    simpa only [g, ↓reduceIte, hν, intervalIntegral.integral_symm b, neg_neg] using
      integrable_exp_src ν h0Z true hν.le hκ hS hb
  refine ((Real.continuous_exp.continuousAt.comp ((continuousOn_prim_left h0Z hb hκ0Z).continuousAt
      (Icc_mem_nhds hY hYZ)).neg).smul ((continuousAt_const (y := v)).add
      ((continuousOn_prim_left h0Z hb hg).continuousAt (Icc_mem_nhds hY hYZ)))).congr ?_
  filter_upwards [Icc_mem_nhds hY hYZ] with z hz
  change Real.exp (-∫ y in z..b, κ y / ν) • (v + ∫ y in z..b, g y) = _
  rw [smul_add, ← intervalIntegral.integral_smul]; congr 1
  refine intervalIntegral.integral_congr fun z' hz' ↦ ?_
  have hz'm := mem_Icc_of_mem_uIcc h0Z hz hb hz'
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (mono_Icc h0Z hκ0Z hz hz'm) (mono_Icc h0Z hκ0Z hz'm hb)
  simp only [g]; rw [smul_smul, ← Real.exp_add]; congr 2; linarith

private theorem pc_split_neg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {nMinus nPlus Y Z z μ : ℝ} {κ n : ℝ → ℝ} (IZ : ℝ → V) (S : ℝ → ℝ → V)
    (hY : 0 < Y) (hYZ : Y < Z) (hnMinus : nMinus ≠ 0)
    (hn : (∀ y, y < Y → n y = nMinus) ∧ (∀ y, Y < y → n y = nPlus))
    (hz : z ∈ Set.Ioo 0 Y) (hneg : μ < 0) (hκ : IntervalIntegrable κ volume 0 Z)
    (hS : ∀ ν, 0 < ν → IntervalIntegrable (fun y ↦ S y ν) volume 0 Z) :
    attenuation κ n z μ z Z • IZ (charAngle n z μ Z) +
        ∫ z' in z..Z, attenuation κ n z μ z z' • charSource n S z μ z' =
      Real.exp (-∫ y in z..Y, κ y / (-μ)) •
          pcBranchBackward κ IZ S Y Z (snellCos (nMinus / nPlus) (-μ)) +
        ∫ z' in z..Y, Real.exp (-∫ y in z..z', κ y / (-μ)) • ((-μ)⁻¹ • S z' (-μ)) ∧
      attenuation κ n z μ z Y = Real.exp (-∫ y in z..Y, κ y / (-μ)) := by
  have h0Z : (0 : ℝ) ≤ Z := (hY.trans hYZ).le; have hmY : Y ∈ Set.Icc 0 Z := ⟨hY.le, hYZ.le⟩
  have hmZ : Z ∈ Set.Icc 0 Z := ⟨h0Z, le_rfl⟩
  have hmz : z ∈ Set.Icc 0 Z := ⟨hz.1.le, (hz.2.trans hYZ).le⟩
  have hν : 0 < -μ := neg_pos.mpr hneg; have hnz : n z = nMinus := hn.1 z hz.2
  let ηmp := snellCos (nMinus / nPlus) (-μ)
  have h1 : ∀ y, y < Y → charSnellCos n z μ y = -μ := fun y hy ↦ by
    rw [charSnellCos_eq_abs_of_eq ((hn.1 y hy).trans hnz.symm) (hnz ▸ hnMinus), abs_of_neg hneg]
  have h2 : ∀ y, Y < y → charSnellCos n z μ y = ηmp := fun y hy ↦ by
    simp [ηmp, charSnellCos_apply, hnz, hn.2 y hy]
  have hκ_int := pc_piecewise_κ_int hY hYZ hκ h1 h2
  have hatt := attenuation_eq_const_Ioo (κ := κ) (z := z) (μ := μ) hz.2.le fun y hy ↦ h1 y hy.2
  obtain ⟨hS1, heq1⟩ := pc_local_piece h0Z hz.2.le hmz hmY true hν.le (fun y hy ↦ h1 y hy.2) hκ hS
  obtain ⟨hS2, heq2⟩ := pc_remote_piece h0Z hYZ.le hmY hmZ hmz true (snellCos_nonneg _ _)
    (fun y hy ↦ h2 y hy.1) hκ hS hκ_int hatt
  simp only [↓reduceIte, hν] at hS1 heq1 hS2 heq2
  refine ⟨?_, hatt⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hS1 hS2, heq1, heq2,
    show attenuation κ n z μ z Z = Real.exp (-∫ y in z..Y, κ y / (-μ)) *
        Real.exp (-∫ y in Y..Z, κ y / ηmp) by
      rw [← attenuation_mul (mono_Icc h0Z hκ_int hmz hmY) (mono_Icc h0Z hκ_int hmY hmZ),
        hatt, attenuation_eq_const_Ioo hYZ.le fun y hy ↦ h2 y hy.1],
    show charAngle n z μ Z = -ηmp by
      rw [charAngle_of_neg hneg, charSnellCos_apply, hnz, hn.2 Z hYZ]; simp [ηmp],
    pcBranchBackward_apply, smul_add, smul_smul]; abel

private theorem pc_split_pos {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {nMinus nPlus Y Z z μ : ℝ} {κ n : ℝ → ℝ} (I0 : ℝ → V) (S : ℝ → ℝ → V)
    (hY : 0 < Y) (hYZ : Y < Z) (hnPlus : nPlus ≠ 0)
    (hn : (∀ y, y < Y → n y = nMinus) ∧ (∀ y, Y < y → n y = nPlus))
    (hz : z ∈ Set.Ioo Y Z) (hpos : 0 < μ) (hκ : IntervalIntegrable κ volume 0 Z)
    (hS : ∀ ν, 0 < ν → IntervalIntegrable (fun y ↦ S y ν) volume 0 Z) :
    attenuation κ n z μ 0 z • I0 (charAngle n z μ 0) +
        ∫ z' in (0 : ℝ)..z, attenuation κ n z μ z' z • charSource n S z μ z' =
      Real.exp (-∫ y in Y..z, κ y / μ) •
          pcBranchForward κ I0 S 0 Y (snellCos (nPlus / nMinus) μ) +
        ∫ z' in Y..z, Real.exp (-∫ y in z'..z, κ y / μ) • (μ⁻¹ • S z' μ) ∧
      attenuation κ n z μ Y z = Real.exp (-∫ y in Y..z, κ y / μ) := by
  have h0Z : (0 : ℝ) ≤ Z := (hY.trans hYZ).le; have hm0 : (0 : ℝ) ∈ Set.Icc 0 Z := ⟨le_rfl, h0Z⟩
  have hmY : Y ∈ Set.Icc 0 Z := ⟨hY.le, hYZ.le⟩
  have hmz : z ∈ Set.Icc 0 Z := ⟨(hY.trans hz.1).le, hz.2.le⟩
  have hnz : n z = nPlus := hn.2 z hz.1; let ηpm := snellCos (nPlus / nMinus) μ
  have h1 : ∀ y, y < Y → charSnellCos n z μ y = ηpm := fun y hy ↦ by
    rw [charSnellCos_apply, hnz, hn.1 y hy]
  have h2 : ∀ y, Y < y → charSnellCos n z μ y = μ := fun y hy ↦ by
    rw [charSnellCos_eq_abs_of_eq ((hn.2 y hy).trans hnz.symm) (hnz ▸ hnPlus), abs_of_pos hpos]
  have hκ_int := pc_piecewise_κ_int hY hYZ hκ h1 h2
  have hatt := attenuation_eq_const_Ioo (κ := κ) (z := z) (μ := μ) hz.1.le fun y hy ↦ h2 y hy.1
  obtain ⟨hS1, heq1⟩ := pc_remote_piece h0Z hY.le hm0 hmY hmz false (snellCos_nonneg _ _)
    (fun y hy ↦ h1 y hy.2) hκ hS hκ_int hatt
  obtain ⟨hS2, heq2⟩ := pc_local_piece h0Z hz.1.le hmY hmz false hpos.le
    (fun y hy ↦ h2 y hy.1) hκ hS
  simp only [Bool.false_eq_true, ↓reduceIte, hpos] at hS1 heq1 hS2 heq2
  refine ⟨?_, hatt⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hS1 hS2, heq1, heq2,
    show attenuation κ n z μ 0 z = Real.exp (-∫ y in Y..z, κ y / μ) *
        Real.exp (-∫ y in (0 : ℝ)..Y, κ y / ηpm) by
      rw [← attenuation_mul (mono_Icc h0Z hκ_int hm0 hmY) (mono_Icc h0Z hκ_int hmY hmz),
        mul_comm, hatt, attenuation_eq_const_Ioo hY.le fun y hy ↦ h1 y hy.2],
    show charAngle n z μ 0 = ηpm by rw [charAngle_of_nonneg hpos.le, charSnellCos_apply, hnz,
      hn.1 0 hY],
    pcBranchForward_apply, smul_add, smul_smul]; abel

/-- For a piecewise-constant refractive index (`nMinus` on `(-∞, Y)` and `nPlus` on `(Y, ∞)`),
the combined solution `gensolCombined` with `fresnelJumpIlIr` has left/right interface limits
satisfying `IsFresnelJumpIlIr nMinus nPlus` and matches
`\eqref{gensolpms}`-`\eqref{gensolpps}`. -/
theorem fresnelJumpIlIr_satisfies_fresnel
    {nMinus nPlus Y Z : ℝ} {κ n : ℝ → ℝ} {I0 IZ : ℝ → Fin 2 → ℝ} {S : ℝ → ℝ → Fin 2 → ℝ}
    (hY : 0 < Y) (hYZ : Y < Z) (hnMinus : 0 < nMinus) (hnPlus : 0 < nPlus)
    (hn : (∀ y, y < Y → n y = nMinus) ∧ (∀ y, Y < y → n y = nPlus))
    (hκ : IntervalIntegrable κ volume 0 Z)
    (hS : ∀ ν, 0 < ν → IntervalIntegrable (fun y ↦ S y ν) volume 0 Z) :
    let I := gensolCombined κ n I0 IZ S (fresnelJumpIlIr nMinus nPlus κ I0 IZ S Y Z) Y Z
    let Iminus := fresnelInterfaceMinus nMinus nPlus κ I0 IZ S Y Z
    let Iplus := fresnelInterfacePlus nMinus nPlus κ I0 IZ S Y Z
    IsFresnelJumpIlIr nMinus nPlus Iminus Iplus ∧
      (∀ μ, Tendsto (fun z ↦ I z μ) (𝓝[<] Y) (𝓝 (Iminus μ)) ∧
        Tendsto (fun z ↦ I z μ) (𝓝[>] Y) (𝓝 (Iplus μ))) ∧
      (∀ z ∈ Set.Ioo 0 Y, ∀ μ, μ ≠ 0 →
        I z μ = if 0 < μ then pcBranchForward κ I0 S 0 z μ
          else Real.exp (-∫ y in z..Y, κ y / (-μ)) • Iminus μ +
            ∫ z' in z..Y, Real.exp (-∫ y in z..z', κ y / (-μ)) • ((-μ)⁻¹ • S z' (-μ))) ∧
      (∀ z ∈ Set.Ioo Y Z, ∀ μ, μ ≠ 0 →
        I z μ = if 0 < μ then
          Real.exp (-∫ y in Y..z, κ y / μ) • Iplus μ +
            ∫ z' in Y..z, Real.exp (-∫ y in z'..z, κ y / μ) • (μ⁻¹ • S z' μ)
          else pcBranchBackward κ IZ S z Z (-μ)) := by
  intro I Iminus Iplus
  have h0Z : (0 : ℝ) ≤ Z := (hY.trans hYZ).le; have hm0 : (0 : ℝ) ∈ Set.Icc 0 Z := ⟨le_rfl, h0Z⟩
  have hmY : Y ∈ Set.Icc 0 Z := ⟨hY.le, hYZ.le⟩; have hmZ : Z ∈ Set.Icc 0 Z := ⟨h0Z, le_rfl⟩
  have hpc_lt : ∀ z ∈ Set.Ioo 0 Y, ∀ μ, μ ≠ 0 →
      I z μ = if 0 < μ then pcBranchForward κ I0 S 0 z μ
        else Real.exp (-∫ y in z..Y, κ y / (-μ)) • Iminus μ +
          ∫ z' in z..Y, Real.exp (-∫ y in z..z', κ y / (-μ)) • ((-μ)⁻¹ • S z' (-μ)) := by
    intro z hz μ hμ; have hnz : n z = nMinus := hn.1 z hz.2
    rcases lt_or_gt_of_ne hμ with hneg | hpos
    · obtain ⟨hs, ha⟩ := pc_split_neg IZ S hY hYZ hnMinus.ne' hn hz hneg hκ hS
      dsimp only [I, Iminus]
      simp only [not_lt.mpr hneg.le, hneg, hz.2, gensolCombined_apply, ↓reduceIte]
      rw [hs, ha, fresnelJumpIlIr_apply]
      simp only [fresnelInterfaceMinus_apply, not_lt.mpr hneg.le, hneg, ↓reduceIte,
        smul_sub, smul_add]; abel
    · have h1 : ∀ y, y < Y → charSnellCos n z μ y = μ := fun y hy ↦ by
        rw [charSnellCos_eq_abs_of_eq ((hn.1 y hy).trans hnz.symm)
          (hnz ▸ hnMinus.ne'), abs_of_pos hpos]
      have heq := (pc_local_piece (S := S) h0Z hz.1.le hm0 ⟨hz.1.le, (hz.2.trans hYZ).le⟩
        false hpos.le (fun y hy ↦ h1 y (hy.2.trans hz.2)) hκ hS).2
      dsimp only [I]
      simp only [hpos, gensolCombined_apply, not_lt.mpr hz.2.le, ↓reduceIte, add_zero,
        pcBranchForward_apply, attenuation_eq_const_Ioo hz.1.le (fun y hy ↦ h1 y (hy.2.trans hz.2)),
        charAngle_eq_of_eq ((hn.1 0 hY).trans hnz.symm) (hnz ▸ hnMinus.ne')]
      simpa only [Bool.false_eq_true, ↓reduceIte, hpos] using congr_arg _ heq
  have hpc_gt : ∀ z ∈ Set.Ioo Y Z, ∀ μ, μ ≠ 0 →
      I z μ = if 0 < μ then
        Real.exp (-∫ y in Y..z, κ y / μ) • Iplus μ +
          ∫ z' in Y..z, Real.exp (-∫ y in z'..z, κ y / μ) • (μ⁻¹ • S z' μ)
        else pcBranchBackward κ IZ S z Z (-μ) := by
    intro z hz μ hμ; have hnz : n z = nPlus := hn.2 z hz.1
    rcases lt_or_gt_of_ne hμ with hneg | hpos
    · have hν : 0 < -μ := neg_pos.mpr hneg
      have h2 : ∀ y, Y < y → charSnellCos n z μ y = -μ := fun y hy ↦ by
        rw [charSnellCos_eq_abs_of_eq ((hn.2 y hy).trans hnz.symm)
          (hnz ▸ hnPlus.ne'), abs_of_neg hneg]
      have heq := (pc_local_piece (S := S) h0Z hz.2.le ⟨(hY.trans hz.1).le, hz.2.le⟩ hmZ
        true hν.le (fun y hy ↦ h2 y (hz.1.trans hy.1)) hκ hS).2
      dsimp only [I]
      simp only [not_lt.mpr hneg.le, hneg, gensolCombined_apply, not_lt.mpr hz.1.le,
        ↓reduceIte, sub_zero, pcBranchBackward_apply,
        attenuation_eq_const_Ioo hz.2.le (fun y hy ↦ h2 y (hz.1.trans hy.1)),
        charAngle_eq_of_eq ((hn.2 Z hYZ).trans hnz.symm) (hnz ▸ hnPlus.ne'), neg_neg]
      simpa only [↓reduceIte, hν] using congr_arg _ heq
    · obtain ⟨hs, ha⟩ := pc_split_pos I0 S hY hYZ hnPlus.ne' hn hz hpos hκ hS
      dsimp only [I, Iplus]
      simp only [hpos, hz.1, gensolCombined_apply, ↓reduceIte]
      rw [hs, ha, fresnelJumpIlIr_apply]
      simp only [fresnelInterfacePlus_apply, hpos, ↓reduceIte, smul_sub, smul_add]; abel
  refine ⟨fresnelInterface_isFresnelJumpIlIr nMinus nPlus κ I0 IZ S Y Z, ?_, hpc_lt, hpc_gt⟩
  intro μ; rcases lt_trichotomy μ 0 with hneg | rfl | hpos
  · have hν : 0 < -μ := neg_pos.mpr hneg
    refine ⟨?_, ?_⟩
    · have hc := (continuousAt_pc_backward hY hYZ hmY hν hκ hS (Iminus μ)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Iio Y))
      refine Filter.Tendsto.congr' ?_ (by simpa [intervalIntegral.integral_same] using hc)
      filter_upwards [Ioo_mem_nhdsLT hY] with z hz
      simp [hpc_lt z hz μ hneg.ne, not_lt.mpr hneg.le]
    · have hc := (continuousAt_pc_backward hY hYZ hmZ hν hκ hS (IZ (-(-μ)))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi Y))
      have hc' : Tendsto (fun z ↦ Real.exp (-∫ y in z..Z, κ y / (-μ)) • IZ (-(-μ)) +
          ∫ z' in z..Z, Real.exp (-∫ y in z..z', κ y / (-μ)) • ((-μ)⁻¹ • S z' (-μ)))
          (𝓝[>] Y) (𝓝 (Iplus μ)) := by
        simpa [Iplus, fresnelInterfacePlus_apply, not_lt.mpr hneg.le, hneg,
          pcBranchBackward_apply, hν] using hc
      refine Filter.Tendsto.congr' ?_ hc'
      filter_upwards [Ioo_mem_nhdsGT hYZ] with z hz
      simp [hpc_gt z hz μ hneg.ne, not_lt.mpr hneg.le, pcBranchBackward_apply, hν]
  · refine ⟨?_, ?_⟩
    · refine (tendsto_const_nhds (x := Iminus 0)).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hY] with _ _
      simp [I, Iminus, gensolCombined_apply, fresnelInterfaceMinus_apply]
    · refine (tendsto_const_nhds (x := Iplus 0)).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hYZ] with _ _
      simp [I, Iplus, gensolCombined_apply, fresnelInterfacePlus_apply]
  · refine ⟨?_, ?_⟩
    · have hc := (continuousAt_pc_forward hY hYZ hm0 hpos hκ hS (I0 μ)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Iio Y))
      refine Filter.Tendsto.congr' ?_
        (by simpa [Iminus, fresnelInterfaceMinus_apply, hpos, pcBranchForward_apply] using hc)
      filter_upwards [Ioo_mem_nhdsLT hY] with z hz
      simp [hpc_lt z hz μ hpos.ne', hpos, pcBranchForward_apply]
    · have hc := (continuousAt_pc_forward hY hYZ hmY hpos hκ hS (Iplus μ)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi Y))
      refine Filter.Tendsto.congr' ?_ (by simpa [intervalIntegral.integral_same] using hc)
      filter_upwards [Ioo_mem_nhdsGT hYZ] with z hz
      simp [hpc_gt z hz μ hpos.ne', hpos]

end Papers.arxiv_2407_02108
