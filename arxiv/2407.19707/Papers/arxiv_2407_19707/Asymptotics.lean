module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Luthfi Shahab, Hadi Susanto,
   "Neural networks for bifurcation and linear stability analysis of steady states in partial
   differential equations", arXiv:2407.19707, https://arxiv.org/abs/2407.19707. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Linear Stability Expansions for the 1D Bratu Equation

Formalization of the perturbative linear stability analysis for the one-dimensional Bratu equation
with Dirichlet boundary conditions, plus shared second-order ODE and hyperbolic-tangent Taylor
helpers used in the asymptotic eigenvalue expansions.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Hyperbolic-tangent Taylor and second-order ODE helpers**:
  `hasDerivAt_tanh_asymp`, `inv_cosh_sq_sub_le`, `abs_tanh_sub_cubic_le`,
  `deriv_polyTrig`, `op_polyTrig`, `secondOrderOp_lagrange`, `integral_cos_half_pi_sq`.
* **Bratu 1D potential and operator**:
  `bratuAsympC`, `bratuAsympU`, `bratuAsymp_C_eq_of_cosh`, `bratuAsymp_potential_eq`,
  `bratuAsymp_potential_taylor_bound`, `bratuAsympOp`, `bratuAsympOp_symmetric`,
  `bratuAsympOp_solvability_condition`.
* **Bratu 1D expansion through fourth order**:
  `bratuAsympLam0`, `bratuAsympW0`, `bratuAsympLam1`, `bratuAsympW1`, `bratuAsympLam2`,
  `bratuAsympW2`, `bratuAsympRhs0`, `bratuAsympRhs1Param`, `bratuAsympRhs1`,
  `bratuAsympRhs2Param`, `bratuAsympRhs2`, `bratuAsympW0_op_eq`, `bratuAsympW0_bc`,
  `bratuAsymp_solvability_j1`, `bratuAsympW1_op_eq`, `bratuAsympW1_bc`,
  `bratuAsymp_solvability_j2`, `bratuAsympW2_op_eq`, `bratuAsympW2_bc`,
  `bratuAsympApproxLam`, `bratuAsympApproxW`, `bratuAsympApproxW_bc`,
  `bratuAsymp_residual_bound`.

## Source correspondence

* Appendix A:
  - Bratu potential and expansion: `bratuAsymp_potential_eq`,
    `bratuAsymp_potential_taylor_bound`, `bratuAsympApproxLam`, `bratuAsympApproxW`,
    `bratuAsymp_residual_bound`.
  - Bratu zeroth, first, and second orders:
    `bratuAsympW0_op_eq`, `bratuAsymp_solvability_j1`, `bratuAsympW1_op_eq`,
    `bratuAsymp_solvability_j2`, `bratuAsympW2_op_eq`, `bratuAsympW2_bc`.

## Formalization Notes

None (for the Bratu 1D expansion; see `Papers/arxiv_2407_19707/BurgersAsymptotics.lean` for
the Burgers 1D second-order eigenfunction erratum in `\label{l21}`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2407_19707

/-! ### Calculus, hyperbolic Taylor, and trig-polynomial helpers -/

/-- Derivative of `Real.tanh`: $\frac{d}{dx}\tanh x = \mathrm{sech}^2 x$. -/
lemma hasDerivAt_tanh_asymp (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have hfun : Real.tanh = fun y => Real.sinh y / Real.cosh y := by
    ext y
    exact Real.tanh_eq_sinh_div_cosh y
  rw [hfun]
  have hpos : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hdiv := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hpos
  convert hdiv using 1
  have hsq : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
  field_simp
  linarith

private lemma one_sub_tanh_sq (x : ℝ) : 1 - Real.tanh x ^ 2 = 1 / Real.cosh x ^ 2 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hpos : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hsq : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
  field_simp
  linarith

private lemma tanh_nonneg_of_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ Real.tanh z := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr hz) (Real.cosh_pos z).le

private lemma tanh_le_self_of_nonneg {z : ℝ} (hz : 0 ≤ z) : Real.tanh z ≤ z := by
  let g : ℝ → ℝ := fun x => x - Real.tanh x
  have hderiv : ∀ x : ℝ, HasDerivAt g (Real.tanh x ^ 2) x := by
    intro x
    have h1 := (hasDerivAt_id x).sub (hasDerivAt_tanh_asymp x)
    have h2 : 1 - 1 / Real.cosh x ^ 2 = Real.tanh x ^ 2 := by
      have hsq := one_sub_tanh_sq x
      linarith
    rw [h2] at h1
    exact h1
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ => (hderiv x).hasDerivWithinAt)
      (fun x _ => sq_nonneg (Real.tanh x))
  have hg0 : g 0 ≤ g z := hmono (by simp) hz hz
  have hzero : g 0 = 0 := by simp [g]
  have hg1 : 0 ≤ z - Real.tanh z := by simpa [g, hzero] using hg0
  linarith

private lemma abs_tanh_le_abs (z : ℝ) : |Real.tanh z| ≤ |z| := by
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg (tanh_nonneg_of_nonneg hz), abs_of_nonneg hz]
    exact tanh_le_self_of_nonneg hz
  · have hnz : 0 ≤ -z := neg_nonneg.mpr hz
    rw [← abs_neg (Real.tanh z), ← Real.tanh_neg, abs_of_nonneg (tanh_nonneg_of_nonneg hnz),
      abs_of_nonpos hz]
    exact tanh_le_self_of_nonneg hnz

private lemma sq_tanh_le_sq (z : ℝ) : Real.tanh z ^ 2 ≤ z ^ 2 :=
  sq_le_sq.mpr (abs_tanh_le_abs z)

private lemma abs_sub_tanh_le (z : ℝ) : |z - Real.tanh z| ≤ |z| ^ 3 / 3 := by
  have hpos : ∀ w : ℝ, 0 ≤ w → 0 ≤ w - Real.tanh w ∧ w - Real.tanh w ≤ w ^ 3 / 3 := by
    intro w hw
    refine ⟨sub_nonneg.mpr (tanh_le_self_of_nonneg hw), ?_⟩
    let h : ℝ → ℝ := fun x => x ^ 3 / 3 - (x - Real.tanh x)
    have hderiv : ∀ x : ℝ, HasDerivAt h (x ^ 2 - Real.tanh x ^ 2) x := by
      intro x
      have hpow : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (x ^ 2) x := by
        simpa using ((hasDerivAt_pow 3 x).div_const 3)
      have h1 := hpow.sub ((hasDerivAt_id x).sub (hasDerivAt_tanh_asymp x))
      have h2 : x ^ 2 - (1 - 1 / Real.cosh x ^ 2) = x ^ 2 - Real.tanh x ^ 2 := by
        have hsq := one_sub_tanh_sq x
        linarith
      rw [h2] at h1
      exact h1
    have hmono : MonotoneOn h (Set.Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
        (fun x _ => (hderiv x).hasDerivWithinAt)
        (fun x _ => sub_nonneg.mpr (sq_tanh_le_sq x))
    have hh0 : h 0 ≤ h w := hmono (by simp) hw hw
    have hzero : h 0 = 0 := by simp [h]
    have hh1 : 0 ≤ w ^ 3 / 3 - (w - Real.tanh w) := by simpa [h, hzero] using hh0
    linarith
  rcases le_total 0 z with hz | hz
  · obtain ⟨h1, h2⟩ := hpos z hz
    rwa [abs_of_nonneg h1, abs_of_nonneg hz]
  · have hnz : 0 ≤ -z := neg_nonneg.mpr hz
    obtain ⟨h1, h2⟩ := hpos (-z) hnz
    have heq : z - Real.tanh z = -((-z) - Real.tanh (-z)) := by
      rw [Real.tanh_neg]
      ring
    rw [heq, abs_neg, abs_of_nonneg h1, abs_of_nonpos hz]
    exact h2

/-- Fourth-order error bound for $\mathrm{sech}^2 z = 1 - z^2 + O(z^4)$. -/
lemma inv_cosh_sq_sub_le (z : ℝ) :
    |1 / Real.cosh z ^ 2 - (1 - z ^ 2)| ≤ (2 / 3) * z ^ 4 := by
  have hid : 1 / Real.cosh z ^ 2 - (1 - z ^ 2) = (z - Real.tanh z) * (z + Real.tanh z) := by
    rw [← one_sub_tanh_sq z]
    ring
  rw [hid, abs_mul]
  have h1 : |z - Real.tanh z| ≤ |z| ^ 3 / 3 := abs_sub_tanh_le z
  have h2 : |z + Real.tanh z| ≤ 2 * |z| := by
    calc
      |z + Real.tanh z| ≤ |z| + |Real.tanh z| := abs_add_le z (Real.tanh z)
      _ ≤ |z| + |z| := add_le_add (le_refl _) (abs_tanh_le_abs z)
      _ = 2 * |z| := by ring
  calc
    |z - Real.tanh z| * |z + Real.tanh z| ≤ (|z| ^ 3 / 3) * (2 * |z|) :=
      mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = (2 / 3) * |z| ^ 4 := by ring
    _ = (2 / 3) * z ^ 4 := by
      have hp : |z| ^ 4 = z ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
      rw [hp]

/-- Fifth-order error bound for $\tanh z = z - z^3 / 3 + O(z^5)$. -/
lemma abs_tanh_sub_cubic_le (z : ℝ) :
    |Real.tanh z - (z - z ^ 3 / 3)| ≤ (2 / 15) * |z| ^ 5 := by
  have hpos : ∀ w : ℝ, 0 ≤ w →
      0 ≤ Real.tanh w - (w - w ^ 3 / 3) ∧ Real.tanh w - (w - w ^ 3 / 3) ≤ (2 / 15) * w ^ 5 := by
    intro w hw
    have hderiv1 : ∀ x : ℝ,
        HasDerivAt (fun y => Real.tanh y - (y - y ^ 3 / 3))
          (1 / Real.cosh x ^ 2 - (1 - x ^ 2)) x := by
      intro x
      have hpow : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (x ^ 2) x := by
        simpa using ((hasDerivAt_pow 3 x).div_const 3)
      exact (hasDerivAt_tanh_asymp x).sub ((hasDerivAt_id x).sub hpow)
    have hdn1 : ∀ x : ℝ, 0 ≤ 1 / Real.cosh x ^ 2 - (1 - x ^ 2) := by
      intro x
      rw [← one_sub_tanh_sq x]
      have hsq : Real.tanh x ^ 2 ≤ x ^ 2 := sq_tanh_le_sq x
      linarith
    have hmono1 : MonotoneOn (fun y => Real.tanh y - (y - y ^ 3 / 3)) (Set.Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun x _ => (hderiv1 x).continuousAt.continuousWithinAt)
        (fun x _ => (hderiv1 x).hasDerivWithinAt)
        (fun x _ => hdn1 x)
    have hlo : 0 ≤ Real.tanh w - (w - w ^ 3 / 3) := by
      have hm := hmono1 (by simp) hw hw
      simpa using hm
    let g : ℝ → ℝ := fun x => (2 / 15) * x ^ 5 - (Real.tanh x - (x - x ^ 3 / 3))
    have hderiv2 : ∀ x : ℝ,
        HasDerivAt g ((2 / 3) * x ^ 4 - (1 / Real.cosh x ^ 2 - (1 - x ^ 2))) x := by
      intro x
      have hpow : HasDerivAt (fun y : ℝ => (2 / 15 : ℝ) * y ^ 5) ((2 / 3) * x ^ 4) x := by
        convert ((hasDerivAt_pow 5 x).const_mul (2 / 15 : ℝ)) using 1
        ring
      exact hpow.sub (hderiv1 x)
    have hdn2 : ∀ x : ℝ, 0 ≤ (2 / 3) * x ^ 4 - (1 / Real.cosh x ^ 2 - (1 - x ^ 2)) := by
      intro x
      have hb := (abs_le.mp (inv_cosh_sq_sub_le x)).2
      linarith
    have hmono2 : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun x _ => (hderiv2 x).continuousAt.continuousWithinAt)
        (fun x _ => (hderiv2 x).hasDerivWithinAt)
        (fun x _ => hdn2 x)
    have hg0 : g 0 ≤ g w := hmono2 (by simp) hw hw
    have hzero : g 0 = 0 := by simp [g]
    have hg1 : 0 ≤ (2 / 15) * w ^ 5 - (Real.tanh w - (w - w ^ 3 / 3)) := by
      simpa [g, hzero] using hg0
    exact ⟨hlo, by linarith⟩
  rcases le_total 0 z with hz | hz
  · obtain ⟨h1, h2⟩ := hpos z hz
    rwa [abs_of_nonneg h1, abs_of_nonneg hz]
  · have hnz : 0 ≤ -z := neg_nonneg.mpr hz
    obtain ⟨h1, h2⟩ := hpos (-z) hnz
    have heq : Real.tanh z - (z - z ^ 3 / 3) = -(Real.tanh (-z) - (-z - (-z) ^ 3 / 3)) := by
      rw [Real.tanh_neg]
      ring
    rw [heq, abs_neg, abs_of_nonneg h1, abs_of_nonpos hz]
    exact h2

private lemma hasDerivAt_polyTrig (k : ℝ) {A A' B B' : ℝ → ℝ} {x : ℝ}
    (hA : HasDerivAt A (A' x) x) (hB : HasDerivAt B (B' x) x) :
    HasDerivAt (fun y => A y * Real.sin (k * y) + B y * Real.cos (k * y))
      ((A' x - k * B x) * Real.sin (k * x) + (B' x + k * A x) * Real.cos (k * x)) x := by
  have hkx : HasDerivAt (fun y => k * y) k x := by
    simpa using (hasDerivAt_id x).const_mul k
  have hsin : HasDerivAt (fun y => Real.sin (k * y)) (Real.cos (k * x) * k) x :=
    (Real.hasDerivAt_sin (k * x)).comp x hkx
  have hcos : HasDerivAt (fun y => Real.cos (k * y)) (-Real.sin (k * x) * k) x :=
    (Real.hasDerivAt_cos (k * x)).comp x hkx
  convert (hA.mul hsin).add (hB.mul hcos) using 1
  ring

/-- Derivative of $A(x)\sin(kx) + B(x)\cos(kx)$. -/
lemma deriv_polyTrig (k : ℝ) {A A' B B' : ℝ → ℝ}
    (hA : ∀ x, HasDerivAt A (A' x) x) (hB : ∀ x, HasDerivAt B (B' x) x) (x : ℝ) :
    deriv (fun y => A y * Real.sin (k * y) + B y * Real.cos (k * y)) x =
      (A' x - k * B x) * Real.sin (k * x) + (B' x + k * A x) * Real.cos (k * x) :=
  (hasDerivAt_polyTrig k (hA x) (hB x)).deriv

/-- Action of $(-k^2 - d^2/dx^2)$ on $A(x)\sin(kx) + B(x)\cos(kx)$. -/
lemma op_polyTrig (k : ℝ) {A A' A'' B B' B'' : ℝ → ℝ}
    (hA1 : ∀ x, HasDerivAt A (A' x) x) (hA2 : ∀ x, HasDerivAt A' (A'' x) x)
    (hB1 : ∀ x, HasDerivAt B (B' x) x) (hB2 : ∀ x, HasDerivAt B' (B'' x) x) (x : ℝ) :
    -k ^ 2 * (A x * Real.sin (k * x) + B x * Real.cos (k * x)) -
        deriv (deriv (fun y => A y * Real.sin (k * y) + B y * Real.cos (k * y))) x =
      (2 * k * B' x - A'' x) * Real.sin (k * x) +
        (-2 * k * A' x - B'' x) * Real.cos (k * x) := by
  have hd1 : deriv (fun y => A y * Real.sin (k * y) + B y * Real.cos (k * y)) =
      fun y => (A' y - k * B y) * Real.sin (k * y) + (B' y + k * A y) * Real.cos (k * y) := by
    ext y
    exact deriv_polyTrig k hA1 hB1 y
  have hA1' : HasDerivAt (fun y => A' y - k * B y) (A'' x - k * B' x) x :=
    (hA2 x).sub ((hB1 x).const_mul k)
  have hB1' : HasDerivAt (fun y => B' y + k * A y) (B'' x + k * A' x) x :=
    (hB2 x).add ((hA1 x).const_mul k)
  have hd2 := hasDerivAt_polyTrig k (A := fun y => A' y - k * B y)
    (A' := fun y => A'' y - k * B' y) (B := fun y => B' y + k * A y)
    (B' := fun y => B'' y + k * A' y) hA1' hB1'
  rw [hd1, hd2.deriv]
  ring

/-- Lagrange identity for $(-c - d^2/dx^2)$ on $[0, 1]$. -/
lemma secondOrderOp_lagrange (c : ℝ) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    ∫ x in (0 : ℝ)..1, ((-c * f x - deriv (deriv f) x) * g x -
        f x * (-c * g x - deriv (deriv g) x)) =
      (f 1 * deriv g 1 - deriv f 1 * g 1) - (f 0 * deriv g 0 - deriv f 0 * g 0) := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by decide)
  have hg1 : Differentiable ℝ g := hg.differentiable (by decide)
  have hf2 : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
  have hg2 : Differentiable ℝ (deriv g) := hg.differentiable_deriv_two
  have hfc2 : Continuous (deriv (deriv f)) := (hf.deriv' (n := 1)).continuous_deriv (le_refl 1)
  have hgc2 : Continuous (deriv (deriv g)) := (hg.deriv' (n := 1)).continuous_deriv (le_refl 1)
  let F : ℝ → ℝ := fun x => f x * deriv g x - deriv f x * g x
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F
      ((-c * f x - deriv (deriv f) x) * g x - f x * (-c * g x - deriv (deriv g) x)) x := by
    intro x _
    have hd := ((hf1 x).hasDerivAt.mul (hg2 x).hasDerivAt).sub
      ((hf2 x).hasDerivAt.mul (hg1 x).hasDerivAt)
    convert hd using 1
    ring
  have hcont : Continuous (fun x => (-c * f x - deriv (deriv f) x) * g x -
      f x * (-c * g x - deriv (deriv g) x)) := by
    refine Continuous.sub ?_ ?_
    · exact ((continuous_const.mul hf.continuous).sub hfc2).mul hg.continuous
    · exact hf.continuous.mul ((continuous_const.mul hg.continuous).sub hgc2)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable 0 1)

private lemma integral_sin_pi_sq :
    ∫ x in (0 : ℝ)..1, Real.sin (Real.pi * x) ^ 2 = 1 / 2 := by
  let F : ℝ → ℝ := fun x => x / 2 - Real.sin (2 * Real.pi * x) / (4 * Real.pi)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (Real.sin (Real.pi * x) ^ 2) x := by
    intro x _
    have hkx : HasDerivAt (fun y => 2 * Real.pi * y) (2 * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
    have hsin := ((Real.hasDerivAt_sin (2 * Real.pi * x)).comp x hkx).div_const (4 * Real.pi)
    have hd := ((hasDerivAt_id x).div_const 2).sub hsin
    convert hd using 1
    · ext y; simp [F]
    · have hcos := Real.cos_two_mul' (Real.pi * x)
      rw [show 2 * (Real.pi * x) = 2 * Real.pi * x from by ring] at hcos
      have hcos_s : Real.cos (Real.pi * x) ^ 2 + Real.sin (Real.pi * x) ^ 2 = 1 :=
        Real.cos_sq_add_sin_sq _
      have htrig : Real.cos (2 * Real.pi * x) = 1 - 2 * Real.sin (Real.pi * x) ^ 2 := by
        linarith
      rw [htrig]
      field_simp
      ring
  have hcont : Continuous (fun x => Real.sin (Real.pi * x) ^ 2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable 0 1)]
  simp [F]

/-- Value of $\int_0^1 \cos^2(\pi x / 2)\,dx = 1 / 2$. -/
lemma integral_cos_half_pi_sq :
    ∫ x in (0 : ℝ)..1, Real.cos (Real.pi * x / 2) ^ 2 = 1 / 2 := by
  let F : ℝ → ℝ := fun x => x / 2 + Real.sin (Real.pi * x) / (2 * Real.pi)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (Real.cos (Real.pi * x / 2) ^ 2) x := by
    intro x _
    have hkx : HasDerivAt (fun y => Real.pi * y) Real.pi x := by
      simpa using (hasDerivAt_id x).const_mul Real.pi
    have hsin := ((Real.hasDerivAt_sin (Real.pi * x)).comp x hkx).div_const (2 * Real.pi)
    have hd := ((hasDerivAt_id x).div_const 2).add hsin
    convert hd using 1
    · ext y; simp [F]
    · have hcos := Real.cos_two_mul (Real.pi * x / 2)
      rw [show 2 * (Real.pi * x / 2) = Real.pi * x from by ring] at hcos
      rw [hcos]
      field_simp
      ring
  have hcont : Continuous (fun x => Real.cos (Real.pi * x / 2) ^ 2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable 0 1)]
  simp [F]

private lemma abs_le_of_Icc {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    |a| ≤ 1 ∧ |1 - a| ≤ 1 ∧ |1 - 2 * a| ≤ 1 := by
  rcases ha with ⟨h0, h1⟩
  refine ⟨abs_le.mpr ⟨by linarith, h1⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma hasDerivAt_one_sub_two (x : ℝ) : HasDerivAt (fun y : ℝ => 1 - 2 * y) (-2) x := by
  convert (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul 2) using 1
  · ext y; simp
  · ring

/-! ### Bratu 1D Asymptotic Eigenvalue Analysis -/

/-- The Bratu parameter $C(\omega) = 8\omega^2 / \cosh^2\omega$. -/
def bratuAsympC (ω : ℝ) : ℝ :=
  8 * ω ^ 2 / Real.cosh ω ^ 2

@[simp]
lemma bratuAsympC_def (ω : ℝ) : bratuAsympC ω = 8 * ω ^ 2 / Real.cosh ω ^ 2 := rfl

/-- The exact 1D Bratu steady-state profile parameterized by $\omega$. -/
def bratuAsympU (ω x : ℝ) : ℝ :=
  2 * Real.log (Real.cosh ω / Real.cosh (ω * (1 - 2 * x)))

@[simp]
lemma bratuAsympU_def (ω x : ℝ) :
    bratuAsympU ω x = 2 * Real.log (Real.cosh ω / Real.cosh (ω * (1 - 2 * x))) := rfl

/-- Relates the implicit Bratu equation parameter condition $\cosh\omega = 4\omega/\sqrt{2C}$
to $C = 8\omega^2 / \cosh^2\omega$. -/
theorem bratuAsymp_C_eq_of_cosh {C ω : ℝ} (hC : 0 < C)
    (hω : Real.cosh ω = 4 * ω / Real.sqrt (2 * C)) :
    C = 8 * ω ^ 2 / Real.cosh ω ^ 2 := by
  have hsq_pos : 0 < Real.sqrt (2 * C) := Real.sqrt_pos.mpr (by linarith)
  have hcosh_pos : 0 < Real.cosh ω := Real.cosh_pos ω
  have hsq : Real.cosh ω ^ 2 = (4 * ω) ^ 2 / (2 * C) := by
    rw [hω, div_pow, Real.sq_sqrt (by linarith)]
  have hsq2 : Real.cosh ω ^ 2 * (2 * C) = 16 * ω ^ 2 := by
    rw [hsq]
    field_simp [hC.ne']
    ring
  field_simp [hcosh_pos.ne']
  linarith

/-- Exact Bratu potential identity $C e^{u(x)} = 8\omega^2 / \cosh^2(\omega(1-2x))$. -/
theorem bratuAsymp_potential_eq {C ω : ℝ} {u : ℝ → ℝ}
    (hC : C = 8 * ω ^ 2 / Real.cosh ω ^ 2)
    (hu : ∀ x, u x = 2 * Real.log (Real.cosh ω / Real.cosh (ω * (1 - 2 * x)))) (x : ℝ) :
    C * Real.exp (u x) = 8 * ω ^ 2 / Real.cosh (ω * (1 - 2 * x)) ^ 2 := by
  have hc1 : 0 < Real.cosh ω := Real.cosh_pos ω
  have hc2 : 0 < Real.cosh (ω * (1 - 2 * x)) := Real.cosh_pos _
  have hr : 0 < Real.cosh ω / Real.cosh (ω * (1 - 2 * x)) := div_pos hc1 hc2
  rw [hC, hu x, show 2 * Real.log (Real.cosh ω / Real.cosh (ω * (1 - 2 * x))) =
      Real.log ((Real.cosh ω / Real.cosh (ω * (1 - 2 * x))) ^ 2) by
    rw [Real.log_pow]; ring, Real.exp_log (pow_pos hr 2), div_pow]
  field_simp [hc1.ne', hc2.ne']

/-- Uniform $O(\omega^6)$ asymptotic bound for the 1D Bratu linearized potential on $[0, 1]$. -/
theorem bratuAsymp_potential_taylor_bound {ω x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |8 * ω ^ 2 / Real.cosh (ω * (1 - 2 * x)) ^ 2 -
        (8 * ω ^ 2 - 8 * (1 - 2 * x) ^ 2 * ω ^ 4)| ≤
      (16 / 3) * |ω| ^ 6 := by
  let z := ω * (1 - 2 * x)
  have hid : 8 * ω ^ 2 / Real.cosh z ^ 2 - (8 * ω ^ 2 - 8 * (1 - 2 * x) ^ 2 * ω ^ 4) =
      8 * ω ^ 2 * (1 / Real.cosh z ^ 2 - (1 - z ^ 2)) := by
    simp only [z]
    ring
  rw [hid, abs_mul]
  have hz := inv_cosh_sq_sub_le z
  have h12 : |1 - 2 * x| ≤ 1 := (abs_le_of_Icc hx).2.2
  have hz4 : z ^ 4 ≤ |ω| ^ 4 := by
    have hpow : |1 - 2 * x| ^ 4 ≤ 1 := pow_le_one₀ (abs_nonneg _) h12
    have hzp : z ^ 4 = |ω| ^ 4 * |1 - 2 * x| ^ 4 := by
      have h4 : ∀ t : ℝ, t ^ 4 = |t| ^ 4 := fun t => by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
      rw [h4 z, abs_mul, mul_pow]
    nlinarith [pow_nonneg (abs_nonneg ω) 4]
  have habs8 : |8 * ω ^ 2| = 8 * |ω| ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by norm_num), abs_pow]
  rw [habs8]
  calc
    8 * |ω| ^ 2 * |1 / Real.cosh z ^ 2 - (1 - z ^ 2)|
      ≤ 8 * |ω| ^ 2 * ((2 / 3) * z ^ 4) := by gcongr
    _ ≤ 8 * |ω| ^ 2 * ((2 / 3) * |ω| ^ 4) := by gcongr
    _ = (16 / 3) * |ω| ^ 6 := by ring

/-- The zeroth-order Bratu linear operator $\mathcal{L} f = -\pi^2 f - f''$. -/
def bratuAsympOp (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -Real.pi ^ 2 * f x - deriv (deriv f) x

@[simp]
lemma bratuAsympOp_def (f : ℝ → ℝ) (x : ℝ) :
    bratuAsympOp f x = -Real.pi ^ 2 * f x - deriv (deriv f) x := rfl

/-- Lagrange integration-by-parts identity for the Bratu operator on $[0, 1]$. -/
theorem bratuAsympOp_symmetric {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    ∫ x in (0 : ℝ)..1, (bratuAsympOp f x * g x - f x * bratuAsympOp g x) =
      (f 1 * deriv g 1 - deriv f 1 * g 1) - (f 0 * deriv g 0 - deriv f 0 * g 0) :=
  secondOrderOp_lagrange (Real.pi ^ 2) hf hg

/-- Zeroth-order Bratu eigenvalue $\lambda_0 = -\pi^2$. -/
def bratuAsympLam0 : ℝ := -Real.pi ^ 2

/-- Zeroth-order Bratu eigenfunction $w_0(x) = \sin(\pi x)$. -/
def bratuAsympW0 (x : ℝ) : ℝ := Real.sin (Real.pi * x)

/-- First-order Bratu eigenvalue correction $\lambda_1 = 8$. -/
def bratuAsympLam1 : ℝ := 8

/-- First-order Bratu eigenfunction correction $w_1(x) = 0$. -/
def bratuAsympW1 (_ : ℝ) : ℝ := 0

/-- Second-order Bratu eigenvalue correction $\lambda_2 = 16/\pi^2 - 8/3$. -/
def bratuAsympLam2 : ℝ := 16 / Real.pi ^ 2 - 8 / 3

/-- Second-order Bratu eigenfunction correction $w_2(x)$. -/
def bratuAsympW2 (x : ℝ) : ℝ :=
  (8 / Real.pi ^ 2) * (x ^ 2 - x - 1 / Real.pi ^ 2) * Real.sin (Real.pi * x) -
    (8 * x / (3 * Real.pi)) * (2 * x ^ 2 - 3 * x + 1) * Real.cos (Real.pi * x)

/-- Zeroth-order Bratu inhomogeneous term $f_0(x) = 0$. -/
def bratuAsympRhs0 (_ : ℝ) : ℝ := 0

/-- Parametric first-order Bratu inhomogeneous term $(8 - \lambda_1) w_0(x)$. -/
def bratuAsympRhs1Param (lam1 : ℝ) (x : ℝ) : ℝ :=
  (8 - lam1) * bratuAsympW0 x

/-- First-order Bratu inhomogeneous term evaluated at $\lambda_1 = 8$. -/
def bratuAsympRhs1 (x : ℝ) : ℝ :=
  bratuAsympRhs1Param bratuAsympLam1 x

/-- Parametric second-order Bratu inhomogeneous term. -/
def bratuAsympRhs2Param (lam1 lam2 : ℝ) (w1 : ℝ → ℝ) (x : ℝ) : ℝ :=
  (8 - lam1) * w1 x - (8 * (1 - 2 * x) ^ 2 + lam2) * bratuAsympW0 x

/-- Second-order Bratu inhomogeneous term evaluated at $(\lambda_1, \lambda_2, w_1)$. -/
def bratuAsympRhs2 (x : ℝ) : ℝ :=
  bratuAsympRhs2Param bratuAsympLam1 bratuAsympLam2 bratuAsympW1 x

/-- The zeroth-order Bratu mode satisfies $\mathcal{L} w_0 = 0$ everywhere. -/
theorem bratuAsympW0_op_eq (x : ℝ) : bratuAsympOp bratuAsympW0 x = 0 := by
  have hop := op_polyTrig Real.pi (A := fun _ => (1 : ℝ)) (A' := fun _ => 0)
    (A'' := fun _ => 0) (B := fun _ => 0) (B' := fun _ => 0) (B'' := fun _ => 0)
    (fun _ => hasDerivAt_const _ 1) (fun _ => hasDerivAt_const _ 0)
    (fun _ => hasDerivAt_const _ 0) (fun _ => hasDerivAt_const _ 0) x
  have hw0 : (fun y => 1 * Real.sin (Real.pi * y) + 0 * Real.cos (Real.pi * y)) =
      bratuAsympW0 := by
    ext y
    simp [bratuAsympW0]
  rw [hw0] at hop
  rw [bratuAsympOp_def]
  have hop' : -Real.pi ^ 2 * bratuAsympW0 x - deriv (deriv bratuAsympW0) x =
      (2 * Real.pi * 0 - 0) * Real.sin (Real.pi * x) +
        (-2 * Real.pi * 0 - 0) * Real.cos (Real.pi * x) := by
    simpa [bratuAsympW0] using hop
  rw [hop']
  ring

/-- The zeroth-order Bratu mode satisfies Dirichlet boundary conditions $w_0(0)=w_0(1)=0$. -/
theorem bratuAsympW0_bc : bratuAsympW0 0 = 0 ∧ bratuAsympW0 1 = 0 := by
  simp [bratuAsympW0]

/-- Fredholm solvability condition for the Bratu operator on $[0, 1]$ with Dirichlet BCs. -/
theorem bratuAsympOp_solvability_condition {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hg0 : g 0 = 0) (hg1 : g 1 = 0) :
    ∫ x in (0 : ℝ)..1, bratuAsympOp g x * Real.sin (Real.pi * x) = 0 := by
  have hw0 : ContDiff ℝ 2 bratuAsympW0 := by
    change ContDiff ℝ 2 (fun x => Real.sin (Real.pi * x))
    fun_prop
  have hsym := bratuAsympOp_symmetric hg hw0
  have hbc : (g 1 * deriv bratuAsympW0 1 - deriv g 1 * bratuAsympW0 1) -
      (g 0 * deriv bratuAsympW0 0 - deriv g 0 * bratuAsympW0 0) = 0 := by
    rw [hg0, hg1, bratuAsympW0_bc.1, bratuAsympW0_bc.2]
    ring
  rw [hbc] at hsym
  have hcongr : (fun x => bratuAsympOp g x * bratuAsympW0 x - g x * bratuAsympOp bratuAsympW0 x) =
      fun x => bratuAsympOp g x * Real.sin (Real.pi * x) := by
    ext x
    rw [bratuAsympW0_op_eq x]
    simp [bratuAsympW0]
  rwa [hcongr] at hsym

/-- First-order Bratu Fredholm solvability characterizes $\lambda_1 = 8$. -/
theorem bratuAsymp_solvability_j1 (lam1 : ℝ) :
    (∫ x in (0 : ℝ)..1, bratuAsympRhs1Param lam1 x * bratuAsympW0 x = 0) ↔ lam1 = 8 := by
  have hint : ∫ x in (0 : ℝ)..1, bratuAsympRhs1Param lam1 x * bratuAsympW0 x =
      (8 - lam1) / 2 := by
    have hfun : (fun x => bratuAsympRhs1Param lam1 x * bratuAsympW0 x) =
        fun x => (8 - lam1) * Real.sin (Real.pi * x) ^ 2 := by
      ext x
      simp [bratuAsympRhs1Param, bratuAsympW0]
      ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_sin_pi_sq]
    ring
  rw [hint]
  constructor
  · intro h
    linarith
  · intro h
    rw [h]
    ring

/-- The first-order Bratu correction $w_1 = 0$ solves $\mathcal{L} w_1 = f_1$. -/
theorem bratuAsympW1_op_eq (x : ℝ) :
    bratuAsympOp bratuAsympW1 x = bratuAsympRhs1 x := by
  have hw1 : bratuAsympW1 = fun _ => 0 := rfl
  simp [bratuAsympOp, hw1, bratuAsympRhs1, bratuAsympRhs1Param, bratuAsympLam1]

/-- The first-order Bratu correction satisfies $w_1(0) = w_1(1) = 0$. -/
theorem bratuAsympW1_bc : bratuAsympW1 0 = 0 ∧ bratuAsympW1 1 = 0 := by
  simp [bratuAsympW1]

/-- Second-order Bratu Fredholm solvability characterizes $\lambda_2 = 16/\pi^2 - 8/3$. -/
theorem bratuAsymp_solvability_j2 (lam2 : ℝ) (w1 : ℝ → ℝ) :
    (∫ x in (0 : ℝ)..1, bratuAsympRhs2Param bratuAsympLam1 lam2 w1 x * bratuAsympW0 x = 0) ↔
      lam2 = 16 / Real.pi ^ 2 - 8 / 3 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  let F : ℝ → ℝ := fun x =>
    -(1 - 2 * x) ^ 3 / 12 - (1 / 2) * (
      (1 - 2 * x) ^ 2 * Real.sin (2 * Real.pi * x) / (2 * Real.pi) +
      (-4 * (1 - 2 * x)) * Real.cos (2 * Real.pi * x) / (2 * Real.pi) ^ 2 -
      8 * Real.sin (2 * Real.pi * x) / (2 * Real.pi) ^ 3)
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((1 - 2 * x) ^ 2 * Real.sin (Real.pi * x) ^ 2) x := by
    intro x _
    have h1 := hasDerivAt_one_sub_two x
    have hu1 : HasDerivAt (fun y : ℝ => (1 - 2 * y) ^ 2) (-4 * (1 - 2 * x)) x := by
      convert (h1.pow 2) using 1
      ring
    have hu2 : HasDerivAt (fun y : ℝ => -4 * (1 - 2 * y)) 8 x := by
      convert (h1.const_mul (-4)) using 1
      ring
    have hkx : HasDerivAt (fun y => 2 * Real.pi * y) (2 * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
    have hsin : HasDerivAt (fun y => Real.sin (2 * Real.pi * y))
        (Real.cos (2 * Real.pi * x) * (2 * Real.pi)) x :=
      (Real.hasDerivAt_sin (2 * Real.pi * x)).comp x hkx
    have hcos : HasDerivAt (fun y => Real.cos (2 * Real.pi * y))
        (-Real.sin (2 * Real.pi * x) * (2 * Real.pi)) x :=
      (Real.hasDerivAt_cos (2 * Real.pi * x)).comp x hkx
    have hcub : HasDerivAt (fun y : ℝ => -(1 - 2 * y) ^ 3 / 12) ((1 - 2 * x) ^ 2 / 2) x := by
      convert ((h1.pow 3).neg.div_const 12) using 1
      ring
    have ht1 := ((hu1.mul hsin).div_const (2 * Real.pi))
    have ht2 := ((hu2.mul hcos).div_const ((2 * Real.pi) ^ 2))
    have ht3 := ((hsin.const_mul 8).div_const ((2 * Real.pi) ^ 3))
    have htot := hcub.sub (((ht1.add ht2).sub ht3).const_mul (1 / 2))
    convert htot using 1
    · have hcos2 := Real.cos_two_mul' (Real.pi * x)
      rw [show 2 * (Real.pi * x) = 2 * Real.pi * x from by ring] at hcos2
      have hcs : Real.cos (Real.pi * x) ^ 2 + Real.sin (Real.pi * x) ^ 2 = 1 :=
        Real.cos_sq_add_sin_sq _
      have htrig : Real.cos (2 * Real.pi * x) = 1 - 2 * Real.sin (Real.pi * x) ^ 2 := by
        linarith
      rw [htrig]
      field_simp
      ring
  have hcont_w : Continuous (fun x => (1 - 2 * x) ^ 2 * Real.sin (Real.pi * x) ^ 2) := by
    fun_prop
  have hw_int : ∫ x in (0 : ℝ)..1, (1 - 2 * x) ^ 2 * Real.sin (Real.pi * x) ^ 2 =
      1 / 6 - 1 / Real.pi ^ 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont_w.intervalIntegrable 0 1)]
    have hF1 : F 1 = 1 / 12 - 1 / (2 * Real.pi ^ 2) := by
      simp only [F, mul_one, Real.sin_two_pi, Real.cos_two_pi]
      field_simp
      ring
    have hF0 : F 0 = -1 / 12 + 1 / (2 * Real.pi ^ 2) := by
      simp only [F, mul_zero, sub_zero, Real.sin_zero, Real.cos_zero]
      field_simp
      ring
    rw [hF1, hF0]
    ring
  have hsplit : (fun x => bratuAsympRhs2Param bratuAsympLam1 lam2 w1 x * bratuAsympW0 x) =
      fun x => -8 * ((1 - 2 * x) ^ 2 * Real.sin (Real.pi * x) ^ 2) +
        (-lam2) * Real.sin (Real.pi * x) ^ 2 := by
    ext x
    simp [bratuAsympRhs2Param, bratuAsympLam1, bratuAsympW0]
    ring
  have hi1 : IntervalIntegrable (fun x => -8 * ((1 - 2 * x) ^ 2 * Real.sin (Real.pi * x) ^ 2))
      MeasureTheory.volume 0 1 := (Continuous.const_mul hcont_w (-8)).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun x => (-lam2) * Real.sin (Real.pi * x) ^ 2)
      MeasureTheory.volume 0 1 := by
    have hcont : Continuous (fun x => (-lam2) * Real.sin (Real.pi * x) ^ 2) := by fun_prop
    exact hcont.intervalIntegrable 0 1
  have hint : ∫ x in (0 : ℝ)..1, bratuAsympRhs2Param bratuAsympLam1 lam2 w1 x * bratuAsympW0 x =
      -4 / 3 + 8 / Real.pi ^ 2 - lam2 / 2 := by
    rw [hsplit, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hw_int, integral_sin_pi_sq]
    ring
  rw [hint]
  have hequiv : -4 / 3 + 8 / Real.pi ^ 2 - lam2 / 2 = 0 ↔ lam2 = 16 / Real.pi ^ 2 - 8 / 3 := by
    constructor
    · intro h
      calc
        lam2 = 2 * (lam2 / 2) := by ring
        _ = 2 * (-4 / 3 + 8 / Real.pi ^ 2) := by
          rw [show lam2 / 2 = -4 / 3 + 8 / Real.pi ^ 2 from by linarith]
        _ = 16 / Real.pi ^ 2 - 8 / 3 := by ring
    · intro h
      rw [h]
      ring
  exact hequiv

private lemma hasDerivAt_bratuA :
    ∀ x, HasDerivAt (fun y => (8 / Real.pi ^ 2) * (y ^ 2 - y - 1 / Real.pi ^ 2))
      ((8 / Real.pi ^ 2) * (2 * x - 1)) x := by
  intro x
  have h1 : HasDerivAt (fun y : ℝ => y ^ 2 - y - 1 / Real.pi ^ 2) (2 * x - 1) x := by
    convert (((hasDerivAt_pow 2 x).sub (hasDerivAt_id x)).sub_const (1 / Real.pi ^ 2)) using 1
    · ext y; simp
    · ring
  exact h1.const_mul (8 / Real.pi ^ 2)

private lemma hasDerivAt_bratuA' :
    ∀ x, HasDerivAt (fun y => (8 / Real.pi ^ 2) * (2 * y - 1)) (16 / Real.pi ^ 2) x := by
  intro x
  have h1 : HasDerivAt (fun y : ℝ => 2 * y - 1) 2 x := by
    convert ((hasDerivAt_id x).const_mul 2).sub_const 1 using 1
    · ext y; simp
    · simp
  convert h1.const_mul (8 / Real.pi ^ 2) using 1
  ring

private lemma hasDerivAt_bratuB :
    ∀ x, HasDerivAt (fun y => -(8 * y / (3 * Real.pi)) * (2 * y ^ 2 - 3 * y + 1))
      (-(8 / (3 * Real.pi)) * (6 * x ^ 2 - 6 * x + 1)) x := by
  intro x
  have hfun : (fun y => -(8 * y / (3 * Real.pi)) * (2 * y ^ 2 - 3 * y + 1)) =
      fun y => -(8 / (3 * Real.pi)) * (2 * y ^ 3 - 3 * y ^ 2 + y) := by
    ext y
    ring
  rw [hfun]
  have hp : HasDerivAt (fun y : ℝ => 2 * y ^ 3 - 3 * y ^ 2 + y) (6 * x ^ 2 - 6 * x + 1) x := by
    have hp1 := ((hasDerivAt_pow 3 x).const_mul 2).sub ((hasDerivAt_pow 2 x).const_mul 3)
    convert hp1.add (hasDerivAt_id x) using 1
    · ext y; simp
    · ring
  exact hp.const_mul (-(8 / (3 * Real.pi)))

private lemma hasDerivAt_bratuB' :
    ∀ x, HasDerivAt (fun y => -(8 / (3 * Real.pi)) * (6 * y ^ 2 - 6 * y + 1))
      (-(8 / (3 * Real.pi)) * (12 * x - 6)) x := by
  intro x
  have hp : HasDerivAt (fun y : ℝ => 6 * y ^ 2 - 6 * y + 1) (12 * x - 6) x := by
    have hp1 := ((hasDerivAt_pow 2 x).const_mul 6).sub ((hasDerivAt_id x).const_mul 6)
    convert hp1.add_const 1 using 1
    · ext y; simp
    · ring
  exact hp.const_mul (-(8 / (3 * Real.pi)))

/-- The second-order Bratu correction $w_2$ satisfies $\mathcal{L} w_2 = f_2$ on $\mathbb{R}$. -/
theorem bratuAsympW2_op_eq (x : ℝ) :
    bratuAsympOp bratuAsympW2 x = bratuAsympRhs2 x := by
  have hop := op_polyTrig Real.pi hasDerivAt_bratuA hasDerivAt_bratuA'
    hasDerivAt_bratuB hasDerivAt_bratuB' x
  have hw2 : (fun y => (8 / Real.pi ^ 2) * (y ^ 2 - y - 1 / Real.pi ^ 2) * Real.sin (Real.pi * y) +
      (-(8 * y / (3 * Real.pi)) * (2 * y ^ 2 - 3 * y + 1)) * Real.cos (Real.pi * y)) =
      bratuAsympW2 := by
    ext y
    simp only [bratuAsympW2]
    ring
  rw [hw2] at hop
  rw [bratuAsympOp_def]
  have hop' : -Real.pi ^ 2 * bratuAsympW2 x - deriv (deriv bratuAsympW2) x =
      (2 * Real.pi * (-(8 / (3 * Real.pi)) * (6 * x ^ 2 - 6 * x + 1)) - 16 / Real.pi ^ 2) *
          Real.sin (Real.pi * x) +
        (-2 * Real.pi * ((8 / Real.pi ^ 2) * (2 * x - 1)) -
          (-(8 / (3 * Real.pi)) * (12 * x - 6))) * Real.cos (Real.pi * x) := by
    simpa [bratuAsympW2, sub_eq_add_neg] using hop
  rw [hop']
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [bratuAsympRhs2, bratuAsympRhs2Param, bratuAsympLam1, bratuAsympLam2, bratuAsympW1,
    bratuAsympW0]
  field_simp
  ring

/-- The second-order Bratu correction satisfies $w_2(0) = w_2(1) = 0$. -/
theorem bratuAsympW2_bc : bratuAsympW2 0 = 0 ∧ bratuAsympW2 1 = 0 := by
  constructor <;> simp [bratuAsympW2]; ring

/-- Third-order asymptotic eigenvalue approximation for 1D Bratu. -/
def bratuAsympApproxLam (ω : ℝ) : ℝ :=
  bratuAsympLam0 + bratuAsympLam1 * ω ^ 2 + bratuAsympLam2 * ω ^ 4

/-- Third-order asymptotic eigenfunction approximation for 1D Bratu. -/
def bratuAsympApproxW (ω x : ℝ) : ℝ :=
  bratuAsympW0 x + bratuAsympW1 x * ω ^ 2 + bratuAsympW2 x * ω ^ 4

/-- The Bratu asymptotic eigenfunction approximation satisfies Dirichlet boundary conditions. -/
theorem bratuAsympApproxW_bc (ω : ℝ) :
    bratuAsympApproxW ω 0 = 0 ∧ bratuAsympApproxW ω 1 = 0 := by
  simp [bratuAsympApproxW, bratuAsympW0_bc.1, bratuAsympW0_bc.2, bratuAsympW1_bc.1,
    bratuAsympW1_bc.2, bratuAsympW2_bc.1, bratuAsympW2_bc.2]

private lemma bratuAsympW0_smooth : ContDiff ℝ 2 bratuAsympW0 := by
  change ContDiff ℝ 2 (fun x => Real.sin (Real.pi * x))
  fun_prop

private lemma bratuAsympW2_smooth : ContDiff ℝ 2 bratuAsympW2 := by
  change ContDiff ℝ 2 (fun x => (8 / Real.pi ^ 2) * (x ^ 2 - x - 1 / Real.pi ^ 2) *
    Real.sin (Real.pi * x) - (8 * x / (3 * Real.pi)) * (2 * x ^ 2 - 3 * x + 1) *
    Real.cos (Real.pi * x))
  fun_prop

/-- Uniform $O(\omega^6)$ residual bound for the three-term Bratu eigenvalue expansion on
$x \in [0, 1]$ and $|\omega| \le 1$. -/
theorem bratuAsymp_residual_bound :
    ∃ C₀ ≥ 0, ∀ ω, |ω| ≤ 1 → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |deriv (deriv (bratuAsympApproxW ω)) x +
          bratuAsympC ω * Real.exp (bratuAsympU ω x) * bratuAsympApproxW ω x -
          bratuAsympApproxLam ω * bratuAsympApproxW ω x| ≤
        C₀ * |ω| ^ 6 := by
  refine ⟨48, by norm_num, fun ω hω x hx => ?_⟩
  have hpot := bratuAsymp_potential_eq (C := bratuAsympC ω) (u := bratuAsympU ω) rfl
    (fun _ => rfl) x
  have happrox : bratuAsympApproxW ω = fun y => bratuAsympW0 y + ω ^ 4 * bratuAsympW2 y := by
    ext y
    simp [bratuAsympApproxW, bratuAsympW1]
    ring
  have hd1 : deriv (bratuAsympApproxW ω) =
      fun y => deriv bratuAsympW0 y + ω ^ 4 * deriv bratuAsympW2 y := by
    ext y
    rw [happrox]
    have d0 := (bratuAsympW0_smooth.differentiable (by decide) y).hasDerivAt
    have d2 := (bratuAsympW2_smooth.differentiable (by decide) y).hasDerivAt
    exact (d0.add (d2.const_mul (ω ^ 4))).deriv
  have hd2 : deriv (deriv (bratuAsympApproxW ω)) x =
      deriv (deriv bratuAsympW0) x + ω ^ 4 * deriv (deriv bratuAsympW2) x := by
    rw [hd1]
    have d0 := (bratuAsympW0_smooth.differentiable_deriv_two x).hasDerivAt
    have d2 := (bratuAsympW2_smooth.differentiable_deriv_two x).hasDerivAt
    exact (d0.add (d2.const_mul (ω ^ 4))).deriv
  have hop0 : deriv (deriv bratuAsympW0) x = -Real.pi ^ 2 * bratuAsympW0 x := by
    have h0 := bratuAsympW0_op_eq x
    rw [bratuAsympOp_def] at h0
    linarith
  have hop2 : deriv (deriv bratuAsympW2) x = -Real.pi ^ 2 * bratuAsympW2 x - bratuAsympRhs2 x := by
    have h2 := bratuAsympW2_op_eq x
    rw [bratuAsympOp_def] at h2
    linarith
  let rem := 8 * ω ^ 2 / Real.cosh (ω * (1 - 2 * x)) ^ 2 -
    (8 * ω ^ 2 - 8 * (1 - 2 * x) ^ 2 * ω ^ 4)
  have hrem_abs : |rem| ≤ (16 / 3) * |ω| ^ 6 := bratuAsymp_potential_taylor_bound hx
  have hdecomp : deriv (deriv (bratuAsympApproxW ω)) x +
      bratuAsympC ω * Real.exp (bratuAsympU ω x) * bratuAsympApproxW ω x -
      bratuAsympApproxLam ω * bratuAsympApproxW ω x =
      rem * (bratuAsympW0 x + ω ^ 4 * bratuAsympW2 x) +
      ω ^ 6 * (-8 * (1 - 2 * x) ^ 2 * ω ^ 2 * bratuAsympW2 x -
        bratuAsympLam2 * ω ^ 2 * bratuAsympW2 x) := by
    rw [hd2, hop0, hop2, hpot]
    simp only [rem, bratuAsympApproxW, bratuAsympApproxLam, bratuAsympLam0, bratuAsympLam1,
      bratuAsympW1, bratuAsympRhs2, bratuAsympRhs2Param]
    ring
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hw0_bd : |bratuAsympW0 x| ≤ 1 := Real.abs_sin_le_one _
  have h1m : |1 - 2 * x| ≤ 1 := (abs_le_of_Icc hx).2.2
  have hx0 : 0 ≤ x := hx.1
  have hx1 : x ≤ 1 := hx.2
  have hpoly1 : |x ^ 2 - x - 1 / Real.pi ^ 2| ≤ 1 := by
    have hlo : -1 ≤ x ^ 2 - x - 1 / Real.pi ^ 2 := by
      have h1 : -(1 / 4 : ℝ) ≤ x ^ 2 - x := by nlinarith
      have h2 : 1 / Real.pi ^ 2 ≤ 1 / 9 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      linarith
    have hhi : x ^ 2 - x - 1 / Real.pi ^ 2 ≤ 1 := by
      have h1 : x ^ 2 - x ≤ 0 := by nlinarith
      have h2 : 0 ≤ 1 / Real.pi ^ 2 := by positivity
      linarith
    exact abs_le.mpr ⟨hlo, hhi⟩
  have hpoly2 : |x * (2 * x ^ 2 - 3 * x + 1)| ≤ 1 := by
    have hfac : x * (2 * x ^ 2 - 3 * x + 1) = x * (1 - x) * (1 - 2 * x) := by ring
    rw [hfac, abs_mul, abs_mul]
    have hxa : |x| ≤ 1 := (abs_le_of_Icc hx).1
    have h1x : |1 - x| ≤ 1 := (abs_le_of_Icc hx).2.1
    calc
      |x| * |1 - x| * |1 - 2 * x| ≤ 1 * 1 * 1 := by gcongr
      _ = 1 := by norm_num
  have hw2_bd : |bratuAsympW2 x| ≤ 2 := by
    have h_c1 : |8 / Real.pi ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
      linarith
    have h_c2 : |8 / (3 * Real.pi)| ≤ 1 := by
      rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
      linarith
    have hterm1 : |(8 / Real.pi ^ 2) * (x ^ 2 - x - 1 / Real.pi ^ 2) * Real.sin (Real.pi * x)| ≤
        1 := by
      rw [abs_mul, abs_mul]
      calc
        |8 / Real.pi ^ 2| * |x ^ 2 - x - 1 / Real.pi ^ 2| * |Real.sin (Real.pi * x)|
          ≤ 1 * 1 * 1 := by gcongr; exact Real.abs_sin_le_one _
        _ = 1 := by norm_num
    have hterm2 : |(8 * x / (3 * Real.pi)) * (2 * x ^ 2 - 3 * x + 1) * Real.cos (Real.pi * x)| ≤
        1 := by
      have heq : (8 * x / (3 * Real.pi)) * (2 * x ^ 2 - 3 * x + 1) * Real.cos (Real.pi * x) =
          (8 / (3 * Real.pi)) * (x * (2 * x ^ 2 - 3 * x + 1)) * Real.cos (Real.pi * x) := by ring
      rw [heq, abs_mul, abs_mul]
      calc
        |8 / (3 * Real.pi)| * |x * (2 * x ^ 2 - 3 * x + 1)| * |Real.cos (Real.pi * x)|
          ≤ 1 * 1 * 1 := by gcongr; exact Real.abs_cos_le_one _
        _ = 1 := by norm_num
    calc
      |bratuAsympW2 x| ≤
          |(8 / Real.pi ^ 2) * (x ^ 2 - x - 1 / Real.pi ^ 2) * Real.sin (Real.pi * x)| +
          |(8 * x / (3 * Real.pi)) * (2 * x ^ 2 - 3 * x + 1) * Real.cos (Real.pi * x)| :=
        abs_sub _ _
      _ ≤ 1 + 1 := add_le_add hterm1 hterm2
      _ = 2 := by norm_num
  have hlam2_bd : |bratuAsympLam2| ≤ 3 := by
    have h1 : 0 < 16 / Real.pi ^ 2 := by positivity
    have h2 : 16 / Real.pi ^ 2 < 2 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    exact abs_le.mpr ⟨by linarith [show bratuAsympLam2 = 16 / Real.pi ^ 2 - 8 / 3 from rfl],
      by linarith [show bratuAsympLam2 = 16 / Real.pi ^ 2 - 8 / 3 from rfl]⟩
  have hω4 : |ω ^ 4| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg ω) hω
  have hω6 : |ω ^ 6| = |ω| ^ 6 := abs_pow ω 6
  have htermA : |rem * (bratuAsympW0 x + ω ^ 4 * bratuAsympW2 x)| ≤ 16 * |ω| ^ 6 := by
    have hsum : |bratuAsympW0 x + ω ^ 4 * bratuAsympW2 x| ≤ 3 := by
      have ha := abs_add_le (bratuAsympW0 x) (ω ^ 4 * bratuAsympW2 x)
      rw [abs_mul] at ha
      calc
        |bratuAsympW0 x + ω ^ 4 * bratuAsympW2 x| ≤ |bratuAsympW0 x| + |ω ^ 4| * |bratuAsympW2 x| :=
          ha
        _ ≤ 1 + 1 * 2 := by gcongr
        _ = 3 := by norm_num
    rw [abs_mul]
    calc
      |rem| * |bratuAsympW0 x + ω ^ 4 * bratuAsympW2 x|
        ≤ ((16 / 3) * |ω| ^ 6) * 3 := mul_le_mul hrem_abs hsum (abs_nonneg _) (by positivity)
      _ = 16 * |ω| ^ 6 := by ring
  have htermB : |ω ^ 6 * (-8 * (1 - 2 * x) ^ 2 * ω ^ 2 * bratuAsympW2 x -
      bratuAsympLam2 * ω ^ 2 * bratuAsympW2 x)| ≤
      32 * |ω| ^ 6 := by
    have hsq1m : |(1 - 2 * x) ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) h1m
    have hω2 : |ω ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg ω) hω
    have hsum' : |-8 * (1 - 2 * x) ^ 2 * ω ^ 2 * bratuAsympW2 x -
        bratuAsympLam2 * ω ^ 2 * bratuAsympW2 x| ≤ 32 := by
      have hid2 : -8 * (1 - 2 * x) ^ 2 * ω ^ 2 * bratuAsympW2 x -
          bratuAsympLam2 * ω ^ 2 * bratuAsympW2 x =
          (-(8 * (1 - 2 * x) ^ 2 * ω ^ 2 + bratuAsympLam2 * ω ^ 2)) *
            bratuAsympW2 x := by ring
      rw [hid2, abs_mul]
      have hc : |-(8 * (1 - 2 * x) ^ 2 * ω ^ 2 + bratuAsympLam2 * ω ^ 2)| ≤ 16 := by
        rw [abs_neg]
        have ha1 : |8 * (1 - 2 * x) ^ 2 * ω ^ 2| ≤ 8 := by
          rw [abs_mul, abs_mul, show |(8 : ℝ)| = 8 from by norm_num]
          calc
            8 * |(1 - 2 * x) ^ 2| * |ω ^ 2| ≤ 8 * 1 * 1 := by gcongr
            _ = 8 := by norm_num
        have ha3 : |bratuAsympLam2 * ω ^ 2| ≤ 3 := by
          rw [abs_mul]
          calc
            |bratuAsympLam2| * |ω ^ 2| ≤ 3 * 1 := by gcongr
            _ = 3 := by norm_num
        linarith [abs_add_le (8 * (1 - 2 * x) ^ 2 * ω ^ 2) (bratuAsympLam2 * ω ^ 2)]
      calc
        |-(8 * (1 - 2 * x) ^ 2 * ω ^ 2 + bratuAsympLam2 * ω ^ 2)| * |bratuAsympW2 x|
          ≤ 16 * 2 := mul_le_mul hc hw2_bd (abs_nonneg _) (by norm_num)
        _ = 32 := by norm_num
    rw [abs_mul, hω6]
    calc
      |ω| ^ 6 * |-8 * (1 - 2 * x) ^ 2 * ω ^ 2 * bratuAsympW2 x -
          bratuAsympLam2 * ω ^ 2 * bratuAsympW2 x|
        ≤ |ω| ^ 6 * 32 := by gcongr
      _ = 32 * |ω| ^ 6 := by ring
  rw [hdecomp]
  calc
    |rem * (bratuAsympW0 x + ω ^ 4 * bratuAsympW2 x) +
        ω ^ 6 * (-8 * (1 - 2 * x) ^ 2 * ω ^ 2 * bratuAsympW2 x -
          bratuAsympLam2 * ω ^ 2 * bratuAsympW2 x)|
      ≤ |rem * (bratuAsympW0 x + ω ^ 4 * bratuAsympW2 x)| +
        |ω ^ 6 * (-8 * (1 - 2 * x) ^ 2 * ω ^ 2 * bratuAsympW2 x -
          bratuAsympLam2 * ω ^ 2 * bratuAsympW2 x)| :=
        abs_add_le _ _
    _ ≤ 16 * |ω| ^ 6 + 32 * |ω| ^ 6 := add_le_add htermA htermB
    _ = 48 * |ω| ^ 6 := by ring

end Papers.arxiv_2407_19707
