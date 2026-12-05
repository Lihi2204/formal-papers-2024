module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Yurko, "Global Solution of the
   Inverse Spectral Problem for Differential Operators on a Finite Interval with Complex
   Weights", arXiv:2402.05697 (v1), https://arxiv.org/abs/2402.05697. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05697.FundamentalSolutions

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Canonical Fundamental Solutions, Characteristic Function, Weyl Function, and Green Kernel

This module constructs the canonical entire fundamental systems of solutions $\varphi(x, \lambda)$,
$S(x, \lambda)$, and $\psi(x, \lambda)$ of the discontinuous complex-weight Sturm–Liouville
problem (1.1)–(1.3), establishes the Wronskian, characteristic-function, Weyl-solution, and
Green-kernel identities (Eqs. (2.1)–(2.3)), characterizes eigenvalues as zeros of $\Delta(\lambda)$,
and evaluates the zero-potential benchmark operator explicitly, following V. A. Yurko, *"Global
Solution of the Inverse Spectral Problem for Differential Operators on a Finite Interval with
Complex Weights"* (`arXiv:2402.05697v1`).

## Main declarations

* `JumpSturmLiouville.phiLeft`, `JumpSturmLiouville.phiRight`,
  `JumpSturmLiouville.solSLeft`, `JumpSturmLiouville.solSRight`,
  `JumpSturmLiouville.psiLeft`, `JumpSturmLiouville.psiRight`:
  canonical entire fundamental solutions $\varphi(x, \lambda)$, $S(x, \lambda)$, and
  $\psi(x, \lambda)$ satisfying Eq. (1.1) and the jump conditions (1.3).
* `JumpSturmLiouville.charDelta`, `JumpSturmLiouville.charDelta_eq_neg_boundaryV`,
  `JumpSturmLiouville.charDelta_eq_boundaryU`,
  `JumpSturmLiouville.eigenvalue_iff_charDelta_eq_zero`: characteristic function
  $\Delta(\lambda)$ (Eq. (2.1)) and equivalence between eigenvalues and zeros of $\Delta$.
* `JumpSturmLiouville.charDeltaZero`, `JumpSturmLiouville.weylM`,
  `JumpSturmLiouville.weylPhiLeft`, `JumpSturmLiouville.weylPhiRight`,
  `JumpSturmLiouville.weylPhi_eq_psi_div`,
  `JumpSturmLiouville.wronskian_phi_weylPhi_left`,
  `JumpSturmLiouville.wronskian_phi_weylPhi_right`: Weyl function
  $M(\lambda) = \Delta_0(\lambda) / \Delta(\lambda)$, Weyl solution $\Phi(x, \lambda)$, and
  Wronskian identity $\langle \varphi(x, \lambda), \Phi(x, \lambda) \rangle \equiv 1$
  (Eqs. (2.2)–(2.3)).
* `JumpSturmLiouville.greenKernelDLeft`, `JumpSturmLiouville.greenKernelDRight`,
  `JumpSturmLiouville.sub_mul_greenKernelDLeft`,
  `JumpSturmLiouville.sub_mul_greenKernelDRight`: integral and Wronskian forms of the Green
  kernel $D(x, \lambda, \mu) = (\lambda - \mu)^{-1} \langle \varphi(x, \lambda),
  \varphi(x, \mu) \rangle$.
* `charDelta_zeroPotentialJumpSL_neg_one_ne_zero`: non-vanishing benchmark verification of
  $\Delta(-1) \neq 0$ on `zeroPotentialJumpSL`.

## Source correspondence

* `main.tex` (`arXiv:2402.05697v1`), lines 107–133
  (Eqs. (2.1)–(2.3)): canonical solutions $\varphi, S, \psi, \Phi$, characteristic function
  $\Delta(\lambda)$, eigenvalue set $\Lambda = \{\lambda : \Delta(\lambda) = 0\}$, Weyl function
  $M(\lambda) = \Delta_0(\lambda)/\Delta(\lambda)$, identity $\langle \varphi, \Phi \rangle = 1$,
  and Green kernel $D(x, \lambda, \mu)$.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Interval

namespace Papers.arxiv_2402_05697

/-! ### Part 1: Linearity of Carathéodory ODE Solutions and Base Parametric Families -/

private lemma isIntervalODESol_add {q : ℝ → ℂ} {a lam : ℂ} {c d : ℝ} (hcd : c ≤ d)
    (hq : IntervalIntegrable q volume c d) {y y' z z' : ℝ → ℂ}
    (hy : IsIntervalODESol q a lam c d y y')
    (hz : IsIntervalODESol q a lam c d z z') :
    IsIntervalODESol q a lam c d (fun x ↦ y x + z x) (fun x ↦ y' x + z' x) := by
  refine ⟨hy.1.add hz.1, hy.2.1.add hz.2.1,
    fun x hx ↦ (hy.2.2.1 x hx).add (hz.2.2.1 x hx), fun x hx ↦ ?_⟩
  have hsub : Icc c x ⊆ Icc c d := Icc_subset_Icc le_rfl hx.2
  have huIcc : uIcc c x ⊆ uIcc c d := by
    rw [uIcc_of_le hx.1, uIcc_of_le hcd]; exact hsub
  have hq_cx : IntervalIntegrable q volume c x := hq.mono_set huIcc
  have hy_u : ContinuousOn y (uIcc c x) := by
    rw [uIcc_of_le hx.1]; exact hy.1.mono hsub
  have hz_u : ContinuousOn z (uIcc c x) := by
    rw [uIcc_of_le hx.1]; exact hz.1.mono hsub
  have hf_int : IntervalIntegrable (fun t ↦ (q t - lam * a ^ 2) * y t) volume c x :=
    (hq_cx.sub intervalIntegrable_const).mul_continuousOn hy_u
  have hg_int : IntervalIntegrable (fun t ↦ (q t - lam * a ^ 2) * z t) volume c x :=
    (hq_cx.sub intervalIntegrable_const).mul_continuousOn hz_u
  have heq : (fun t ↦ (q t - lam * a ^ 2) * (y t + z t)) =
      fun t ↦ (q t - lam * a ^ 2) * y t + (q t - lam * a ^ 2) * z t := by
    ext t; ring
  rw [heq, intervalIntegral.integral_add hf_int hg_int, ← hy.2.2.2 x hx, ← hz.2.2.2 x hx]
  ring

private lemma isIntervalODESol_const_mul (α : ℂ) {q : ℝ → ℂ} {a lam : ℂ} {c d : ℝ}
    {y y' : ℝ → ℂ} (hy : IsIntervalODESol q a lam c d y y') :
    IsIntervalODESol q a lam c d (fun x ↦ α * y x) (fun x ↦ α * y' x) := by
  refine ⟨continuousOn_const.mul hy.1, continuousOn_const.mul hy.2.1,
    fun x hx ↦ (hy.2.2.1 x hx).const_mul α, fun x hx ↦ ?_⟩
  have heq : (fun t ↦ (q t - lam * a ^ 2) * (α * y t)) =
      fun t ↦ α * ((q t - lam * a ^ 2) * y t) := by
    ext t; ring
  rw [heq, intervalIntegral.integral_const_mul, ← hy.2.2.2 x hx]
  ring

private noncomputable def fundFwdY (q : ℝ → ℂ) (a : ℂ) {c d : ℝ} (hcd : c ≤ d)
    (hq : IntervalIntegrable q volume c d) (y₀ y₁ : ℂ) : ℂ → ℝ → ℂ :=
  (exists_parametric_intervalODESol_forward a hcd hq y₀ y₁).choose

private noncomputable def fundFwdY' (q : ℝ → ℂ) (a : ℂ) {c d : ℝ} (hcd : c ≤ d)
    (hq : IntervalIntegrable q volume c d) (y₀ y₁ : ℂ) : ℂ → ℝ → ℂ :=
  (exists_parametric_intervalODESol_forward a hcd hq y₀ y₁).choose_spec.choose

private lemma fundFwd_spec (q : ℝ → ℂ) (a : ℂ) {c d : ℝ} (hcd : c ≤ d)
    (hq : IntervalIntegrable q volume c d) (y₀ y₁ : ℂ) :
    (∀ lam : ℂ, IsIntervalODESol q a lam c d
      (fundFwdY q a hcd hq y₀ y₁ lam) (fundFwdY' q a hcd hq y₀ y₁ lam)) ∧
    (∀ lam : ℂ, fundFwdY q a hcd hq y₀ y₁ lam c = y₀ ∧
      fundFwdY' q a hcd hq y₀ y₁ lam c = y₁) ∧
    (∀ x ∈ Icc c d, Differentiable ℂ (fun lam ↦ fundFwdY q a hcd hq y₀ y₁ lam x)) ∧
    (∀ x ∈ Icc c d, Differentiable ℂ (fun lam ↦ fundFwdY' q a hcd hq y₀ y₁ lam x)) :=
  (exists_parametric_intervalODESol_forward a hcd hq y₀ y₁).choose_spec.choose_spec

private noncomputable def fundBwdY (q : ℝ → ℂ) (a : ℂ) {c d : ℝ} (hcd : c ≤ d)
    (hq : IntervalIntegrable q volume c d) (yd y'd : ℂ) : ℂ → ℝ → ℂ :=
  (exists_parametric_intervalODESol_backward a hcd hq yd y'd).choose

private noncomputable def fundBwdY' (q : ℝ → ℂ) (a : ℂ) {c d : ℝ} (hcd : c ≤ d)
    (hq : IntervalIntegrable q volume c d) (yd y'd : ℂ) : ℂ → ℝ → ℂ :=
  (exists_parametric_intervalODESol_backward a hcd hq yd y'd).choose_spec.choose

private lemma fundBwd_spec (q : ℝ → ℂ) (a : ℂ) {c d : ℝ} (hcd : c ≤ d)
    (hq : IntervalIntegrable q volume c d) (yd y'd : ℂ) :
    (∀ lam : ℂ, IsIntervalODESol q a lam c d
      (fundBwdY q a hcd hq yd y'd lam) (fundBwdY' q a hcd hq yd y'd lam)) ∧
    (∀ lam : ℂ, fundBwdY q a hcd hq yd y'd lam d = yd ∧
      fundBwdY' q a hcd hq yd y'd lam d = y'd) ∧
    (∀ x ∈ Icc c d, Differentiable ℂ (fun lam ↦ fundBwdY q a hcd hq yd y'd lam x)) ∧
    (∀ x ∈ Icc c d, Differentiable ℂ (fun lam ↦ fundBwdY' q a hcd hq yd y'd lam x)) :=
  (exists_parametric_intervalODESol_backward a hcd hq yd y'd).choose_spec.choose_spec

/-! ### Part 2: Canonical Entire Solutions `φ`, `S`, and `ψ` -/

namespace JumpSturmLiouville

/-- Canonical solution `φ(x, λ)` on `[0, b]` satisfying `φ(0, λ) = 1` and `φ'(0, λ) = h`. -/
def phiLeft (L : JumpSturmLiouville) (lam : ℂ) (x : ℝ) : ℂ :=
  fundFwdY L.q L.a₁ L.hb_pos.le L.hq_int_left 1 0 lam x +
    L.h * fundFwdY L.q L.a₁ L.hb_pos.le L.hq_int_left 0 1 lam x

/-- Spatial derivative `φ'(x, λ)` on `[0, b]`. -/
def phiDerivLeft (L : JumpSturmLiouville) (lam : ℂ) (x : ℝ) : ℂ :=
  fundFwdY' L.q L.a₁ L.hb_pos.le L.hq_int_left 1 0 lam x +
    L.h * fundFwdY' L.q L.a₁ L.hb_pos.le L.hq_int_left 0 1 lam x

/-- Canonical solution `φ(x, λ)` on `[b, T]` glued across `b` via Eq. (1.3). -/
def phiRight (L : JumpSturmLiouville) (lam : ℂ) (x : ℝ) : ℂ :=
  (L.d₁ * L.phiLeft lam L.b) * fundFwdY L.q L.a₂ L.hb_lt.le L.hq_int_right 1 0 lam x +
    (L.phiDerivLeft lam L.b / L.d₁ + L.d₂ * L.phiLeft lam L.b) *
      fundFwdY L.q L.a₂ L.hb_lt.le L.hq_int_right 0 1 lam x

/-- Spatial derivative `φ'(x, λ)` on `[b, T]`. -/
def phiDerivRight (L : JumpSturmLiouville) (lam : ℂ) (x : ℝ) : ℂ :=
  (L.d₁ * L.phiLeft lam L.b) * fundFwdY' L.q L.a₂ L.hb_lt.le L.hq_int_right 1 0 lam x +
    (L.phiDerivLeft lam L.b / L.d₁ + L.d₂ * L.phiLeft lam L.b) *
      fundFwdY' L.q L.a₂ L.hb_lt.le L.hq_int_right 0 1 lam x

/-- Canonical sine-type solution `S(x, λ)` on `[0, b]` satisfying `S(0, λ) = 0` and
`S'(0, λ) = 1`. -/
def solSLeft (L : JumpSturmLiouville) (lam : ℂ) (x : ℝ) : ℂ :=
  fundFwdY L.q L.a₁ L.hb_pos.le L.hq_int_left 0 1 lam x

/-- Spatial derivative `S'(x, λ)` on `[0, b]`. -/
def solSDerivLeft (L : JumpSturmLiouville) (lam : ℂ) (x : ℝ) : ℂ :=
  fundFwdY' L.q L.a₁ L.hb_pos.le L.hq_int_left 0 1 lam x

/-- Canonical sine-type solution `S(x, λ)` on `[b, T]` glued across `b` via Eq. (1.3). -/
def solSRight (L : JumpSturmLiouville) (lam : ℂ) (x : ℝ) : ℂ :=
  (L.d₁ * L.solSLeft lam L.b) * fundFwdY L.q L.a₂ L.hb_lt.le L.hq_int_right 1 0 lam x +
    (L.solSDerivLeft lam L.b / L.d₁ + L.d₂ * L.solSLeft lam L.b) *
      fundFwdY L.q L.a₂ L.hb_lt.le L.hq_int_right 0 1 lam x

/-- Spatial derivative `S'(x, λ)` on `[b, T]`. -/
def solSDerivRight (L : JumpSturmLiouville) (lam : ℂ) (x : ℝ) : ℂ :=
  (L.d₁ * L.solSLeft lam L.b) * fundFwdY' L.q L.a₂ L.hb_lt.le L.hq_int_right 1 0 lam x +
    (L.solSDerivLeft lam L.b / L.d₁ + L.d₂ * L.solSLeft lam L.b) *
      fundFwdY' L.q L.a₂ L.hb_lt.le L.hq_int_right 0 1 lam x

/-- Canonical right-end solution `ψ(x, λ)` on `[b, T]` satisfying `ψ(T, λ) = 1` and
`ψ'(T, λ) = -H`. -/
def psiRight (L : JumpSturmLiouville) (lam : ℂ) (x : ℝ) : ℂ :=
  fundBwdY L.q L.a₂ L.hb_lt.le L.hq_int_right 1 0 lam x -
    L.H * fundBwdY L.q L.a₂ L.hb_lt.le L.hq_int_right 0 1 lam x

/-- Spatial derivative `ψ'(x, λ)` on `[b, T]`. -/
def psiDerivRight (L : JumpSturmLiouville) (lam : ℂ) (x : ℝ) : ℂ :=
  fundBwdY' L.q L.a₂ L.hb_lt.le L.hq_int_right 1 0 lam x -
    L.H * fundBwdY' L.q L.a₂ L.hb_lt.le L.hq_int_right 0 1 lam x

/-- Canonical right-end solution `ψ(x, λ)` on `[0, b]` propagated backward across `b` via
Eq. (1.3). -/
def psiLeft (L : JumpSturmLiouville) (lam : ℂ) (x : ℝ) : ℂ :=
  (L.psiRight lam L.b / L.d₁) * fundBwdY L.q L.a₁ L.hb_pos.le L.hq_int_left 1 0 lam x +
    (L.d₁ * L.psiDerivRight lam L.b - L.d₂ * L.psiRight lam L.b) *
      fundBwdY L.q L.a₁ L.hb_pos.le L.hq_int_left 0 1 lam x

/-- Spatial derivative `ψ'(x, λ)` on `[0, b]`. -/
def psiDerivLeft (L : JumpSturmLiouville) (lam : ℂ) (x : ℝ) : ℂ :=
  (L.psiRight lam L.b / L.d₁) * fundBwdY' L.q L.a₁ L.hb_pos.le L.hq_int_left 1 0 lam x +
    (L.d₁ * L.psiDerivRight lam L.b - L.d₂ * L.psiRight lam L.b) *
      fundBwdY' L.q L.a₁ L.hb_pos.le L.hq_int_left 0 1 lam x

@[simp]
theorem phiLeft_zero (L : JumpSturmLiouville) (lam : ℂ) : L.phiLeft lam 0 = 1 := by
  have h1 := (fundFwd_spec L.q L.a₁ L.hb_pos.le L.hq_int_left 1 0).2.1 lam
  have h2 := (fundFwd_spec L.q L.a₁ L.hb_pos.le L.hq_int_left 0 1).2.1 lam
  simp [phiLeft, h1.1, h2.1]

@[simp]
theorem phiDerivLeft_zero (L : JumpSturmLiouville) (lam : ℂ) : L.phiDerivLeft lam 0 = L.h := by
  have h1 := (fundFwd_spec L.q L.a₁ L.hb_pos.le L.hq_int_left 1 0).2.1 lam
  have h2 := (fundFwd_spec L.q L.a₁ L.hb_pos.le L.hq_int_left 0 1).2.1 lam
  simp [phiDerivLeft, h1.2, h2.2]

@[simp]
theorem phiRight_b (L : JumpSturmLiouville) (lam : ℂ) :
    L.phiRight lam L.b = L.d₁ * L.phiLeft lam L.b := by
  have h1 := (fundFwd_spec L.q L.a₂ L.hb_lt.le L.hq_int_right 1 0).2.1 lam
  have h2 := (fundFwd_spec L.q L.a₂ L.hb_lt.le L.hq_int_right 0 1).2.1 lam
  simp [phiRight, h1.1, h2.1]

@[simp]
theorem phiDerivRight_b (L : JumpSturmLiouville) (lam : ℂ) :
    L.phiDerivRight lam L.b = L.phiDerivLeft lam L.b / L.d₁ + L.d₂ * L.phiLeft lam L.b := by
  have h1 := (fundFwd_spec L.q L.a₂ L.hb_lt.le L.hq_int_right 1 0).2.1 lam
  have h2 := (fundFwd_spec L.q L.a₂ L.hb_lt.le L.hq_int_right 0 1).2.1 lam
  simp [phiDerivRight, h1.2, h2.2]

theorem phi_isJumpODESol (L : JumpSturmLiouville) (lam : ℂ) :
    IsJumpODESol L lam (L.phiLeft lam) (L.phiDerivLeft lam)
      (L.phiRight lam) (L.phiDerivRight lam) := by
  refine ⟨?_, ?_, L.phiRight_b lam, L.phiDerivRight_b lam⟩
  · exact isIntervalODESol_add L.hb_pos.le L.hq_int_left
      ((fundFwd_spec L.q L.a₁ L.hb_pos.le L.hq_int_left 1 0).1 lam)
      (isIntervalODESol_const_mul L.h
        ((fundFwd_spec L.q L.a₁ L.hb_pos.le L.hq_int_left 0 1).1 lam))
  · exact isIntervalODESol_add L.hb_lt.le L.hq_int_right
      (isIntervalODESol_const_mul _
        ((fundFwd_spec L.q L.a₂ L.hb_lt.le L.hq_int_right 1 0).1 lam))
      (isIntervalODESol_const_mul _
        ((fundFwd_spec L.q L.a₂ L.hb_lt.le L.hq_int_right 0 1).1 lam))

@[simp]
theorem solSLeft_zero (L : JumpSturmLiouville) (lam : ℂ) : L.solSLeft lam 0 = 0 :=
  ((fundFwd_spec L.q L.a₁ L.hb_pos.le L.hq_int_left 0 1).2.1 lam).1

@[simp]
theorem solSDerivLeft_zero (L : JumpSturmLiouville) (lam : ℂ) : L.solSDerivLeft lam 0 = 1 :=
  ((fundFwd_spec L.q L.a₁ L.hb_pos.le L.hq_int_left 0 1).2.1 lam).2

@[simp]
theorem solSRight_b (L : JumpSturmLiouville) (lam : ℂ) :
    L.solSRight lam L.b = L.d₁ * L.solSLeft lam L.b := by
  have h1 := (fundFwd_spec L.q L.a₂ L.hb_lt.le L.hq_int_right 1 0).2.1 lam
  have h2 := (fundFwd_spec L.q L.a₂ L.hb_lt.le L.hq_int_right 0 1).2.1 lam
  simp [solSRight, h1.1, h2.1]

@[simp]
theorem solSDerivRight_b (L : JumpSturmLiouville) (lam : ℂ) :
    L.solSDerivRight lam L.b = L.solSDerivLeft lam L.b / L.d₁ + L.d₂ * L.solSLeft lam L.b := by
  have h1 := (fundFwd_spec L.q L.a₂ L.hb_lt.le L.hq_int_right 1 0).2.1 lam
  have h2 := (fundFwd_spec L.q L.a₂ L.hb_lt.le L.hq_int_right 0 1).2.1 lam
  simp [solSDerivRight, h1.2, h2.2]

theorem solS_isJumpODESol (L : JumpSturmLiouville) (lam : ℂ) :
    IsJumpODESol L lam (L.solSLeft lam) (L.solSDerivLeft lam)
      (L.solSRight lam) (L.solSDerivRight lam) := by
  refine ⟨(fundFwd_spec L.q L.a₁ L.hb_pos.le L.hq_int_left 0 1).1 lam,
    ?_, L.solSRight_b lam, L.solSDerivRight_b lam⟩
  exact isIntervalODESol_add L.hb_lt.le L.hq_int_right
    (isIntervalODESol_const_mul _
      ((fundFwd_spec L.q L.a₂ L.hb_lt.le L.hq_int_right 1 0).1 lam))
    (isIntervalODESol_const_mul _
      ((fundFwd_spec L.q L.a₂ L.hb_lt.le L.hq_int_right 0 1).1 lam))

@[simp]
theorem psiRight_T (L : JumpSturmLiouville) (lam : ℂ) : L.psiRight lam L.T = 1 := by
  have h1 := (fundBwd_spec L.q L.a₂ L.hb_lt.le L.hq_int_right 1 0).2.1 lam
  have h2 := (fundBwd_spec L.q L.a₂ L.hb_lt.le L.hq_int_right 0 1).2.1 lam
  simp [psiRight, h1.1, h2.1]

@[simp]
theorem psiDerivRight_T (L : JumpSturmLiouville) (lam : ℂ) : L.psiDerivRight lam L.T = -L.H := by
  have h1 := (fundBwd_spec L.q L.a₂ L.hb_lt.le L.hq_int_right 1 0).2.1 lam
  have h2 := (fundBwd_spec L.q L.a₂ L.hb_lt.le L.hq_int_right 0 1).2.1 lam
  simp [psiDerivRight, h1.2, h2.2]

@[simp]
theorem psiLeft_b (L : JumpSturmLiouville) (lam : ℂ) :
    L.psiLeft lam L.b = L.psiRight lam L.b / L.d₁ := by
  have h1 := (fundBwd_spec L.q L.a₁ L.hb_pos.le L.hq_int_left 1 0).2.1 lam
  have h2 := (fundBwd_spec L.q L.a₁ L.hb_pos.le L.hq_int_left 0 1).2.1 lam
  simp [psiLeft, h1.1, h2.1]

@[simp]
theorem psiDerivLeft_b (L : JumpSturmLiouville) (lam : ℂ) :
    L.psiDerivLeft lam L.b = L.d₁ * L.psiDerivRight lam L.b - L.d₂ * L.psiRight lam L.b := by
  have h1 := (fundBwd_spec L.q L.a₁ L.hb_pos.le L.hq_int_left 1 0).2.1 lam
  have h2 := (fundBwd_spec L.q L.a₁ L.hb_pos.le L.hq_int_left 0 1).2.1 lam
  simp [psiDerivLeft, h1.2, h2.2]

theorem psi_isJumpODESol (L : JumpSturmLiouville) (lam : ℂ) :
    IsJumpODESol L lam (L.psiLeft lam) (L.psiDerivLeft lam)
      (L.psiRight lam) (L.psiDerivRight lam) := by
  have hb1 : L.psiRight lam L.b = L.d₁ * L.psiLeft lam L.b := by
    rw [psiLeft_b, mul_div_cancel₀ _ L.hd₁_ne]
  have hb2 : L.psiDerivRight lam L.b =
      L.psiDerivLeft lam L.b / L.d₁ + L.d₂ * L.psiLeft lam L.b := by
    rw [psiDerivLeft_b, psiLeft_b]
    field_simp [L.hd₁_ne]
    ring
  refine ⟨?_, ?_, hb1, hb2⟩
  · exact isIntervalODESol_add L.hb_pos.le L.hq_int_left
      (isIntervalODESol_const_mul _
        ((fundBwd_spec L.q L.a₁ L.hb_pos.le L.hq_int_left 1 0).1 lam))
      (isIntervalODESol_const_mul _
        ((fundBwd_spec L.q L.a₁ L.hb_pos.le L.hq_int_left 0 1).1 lam))
  · have hadd := isIntervalODESol_add L.hb_lt.le L.hq_int_right
      ((fundBwd_spec L.q L.a₂ L.hb_lt.le L.hq_int_right 1 0).1 lam)
      (isIntervalODESol_const_mul (-L.H)
        ((fundBwd_spec L.q L.a₂ L.hb_lt.le L.hq_int_right 0 1).1 lam))
    have heq1 : (fun x ↦ fundBwdY L.q L.a₂ L.hb_lt.le L.hq_int_right 1 0 lam x +
        (-L.H) * fundBwdY L.q L.a₂ L.hb_lt.le L.hq_int_right 0 1 lam x) = L.psiRight lam := by
      ext x; simp [psiRight, sub_eq_add_neg]
    have heq2 : (fun x ↦ fundBwdY' L.q L.a₂ L.hb_lt.le L.hq_int_right 1 0 lam x +
        (-L.H) * fundBwdY' L.q L.a₂ L.hb_lt.le L.hq_int_right 0 1 lam x) = L.psiDerivRight lam := by
      ext x; simp [psiDerivRight, sub_eq_add_neg]
    rwa [heq1, heq2] at hadd

/-- Entireness of `φ(x, λ)` in `λ ∈ ℂ` for `x ∈ [0, b]`. -/
theorem differentiable_phiLeft (L : JumpSturmLiouville) {x : ℝ} (hx : x ∈ Icc 0 L.b) :
    Differentiable ℂ (fun lam ↦ L.phiLeft lam x) :=
  ((fundFwd_spec L.q L.a₁ L.hb_pos.le L.hq_int_left 1 0).2.2.1 x hx).add
    (((fundFwd_spec L.q L.a₁ L.hb_pos.le L.hq_int_left 0 1).2.2.1 x hx).const_mul L.h)

/-- Entireness of `φ'(x, λ)` in `λ ∈ ℂ` for `x ∈ [0, b]`. -/
theorem differentiable_phiDerivLeft (L : JumpSturmLiouville) {x : ℝ} (hx : x ∈ Icc 0 L.b) :
    Differentiable ℂ (fun lam ↦ L.phiDerivLeft lam x) :=
  ((fundFwd_spec L.q L.a₁ L.hb_pos.le L.hq_int_left 1 0).2.2.2 x hx).add
    (((fundFwd_spec L.q L.a₁ L.hb_pos.le L.hq_int_left 0 1).2.2.2 x hx).const_mul L.h)

/-- Entireness of `φ(x, λ)` in `λ ∈ ℂ` for `x ∈ [b, T]`. -/
theorem differentiable_phiRight (L : JumpSturmLiouville) {x : ℝ} (hx : x ∈ Icc L.b L.T) :
    Differentiable ℂ (fun lam ↦ L.phiRight lam x) := by
  have hb : L.b ∈ Icc 0 L.b := right_mem_Icc.mpr L.hb_pos.le
  have hα : Differentiable ℂ (fun lam ↦ L.d₁ * L.phiLeft lam L.b) :=
    (L.differentiable_phiLeft hb).const_mul L.d₁
  have hβ : Differentiable ℂ (fun lam ↦
      L.phiDerivLeft lam L.b / L.d₁ + L.d₂ * L.phiLeft lam L.b) :=
    ((L.differentiable_phiDerivLeft hb).div_const L.d₁).add
      ((L.differentiable_phiLeft hb).const_mul L.d₂)
  exact (hα.mul ((fundFwd_spec L.q L.a₂ L.hb_lt.le L.hq_int_right 1 0).2.2.1 x hx)).add
    (hβ.mul ((fundFwd_spec L.q L.a₂ L.hb_lt.le L.hq_int_right 0 1).2.2.1 x hx))

/-- Entireness of `φ'(x, λ)` in `λ ∈ ℂ` for `x ∈ [b, T]`. -/
theorem differentiable_phiDerivRight (L : JumpSturmLiouville) {x : ℝ} (hx : x ∈ Icc L.b L.T) :
    Differentiable ℂ (fun lam ↦ L.phiDerivRight lam x) := by
  have hb : L.b ∈ Icc 0 L.b := right_mem_Icc.mpr L.hb_pos.le
  have hα : Differentiable ℂ (fun lam ↦ L.d₁ * L.phiLeft lam L.b) :=
    (L.differentiable_phiLeft hb).const_mul L.d₁
  have hβ : Differentiable ℂ (fun lam ↦
      L.phiDerivLeft lam L.b / L.d₁ + L.d₂ * L.phiLeft lam L.b) :=
    ((L.differentiable_phiDerivLeft hb).div_const L.d₁).add
      ((L.differentiable_phiLeft hb).const_mul L.d₂)
  exact (hα.mul ((fundFwd_spec L.q L.a₂ L.hb_lt.le L.hq_int_right 1 0).2.2.2 x hx)).add
    (hβ.mul ((fundFwd_spec L.q L.a₂ L.hb_lt.le L.hq_int_right 0 1).2.2.2 x hx))

/-- Entireness of `S(x, λ)` in `λ ∈ ℂ` for `x ∈ [0, b]`. -/
theorem differentiable_solSLeft (L : JumpSturmLiouville) {x : ℝ} (hx : x ∈ Icc 0 L.b) :
    Differentiable ℂ (fun lam ↦ L.solSLeft lam x) :=
  (fundFwd_spec L.q L.a₁ L.hb_pos.le L.hq_int_left 0 1).2.2.1 x hx

/-- Entireness of `S'(x, λ)` in `λ ∈ ℂ` for `x ∈ [0, b]`. -/
theorem differentiable_solSDerivLeft (L : JumpSturmLiouville) {x : ℝ} (hx : x ∈ Icc 0 L.b) :
    Differentiable ℂ (fun lam ↦ L.solSDerivLeft lam x) :=
  (fundFwd_spec L.q L.a₁ L.hb_pos.le L.hq_int_left 0 1).2.2.2 x hx

/-- Entireness of `S(x, λ)` in `λ ∈ ℂ` for `x ∈ [b, T]`. -/
theorem differentiable_solSRight (L : JumpSturmLiouville) {x : ℝ} (hx : x ∈ Icc L.b L.T) :
    Differentiable ℂ (fun lam ↦ L.solSRight lam x) := by
  have hb : L.b ∈ Icc 0 L.b := right_mem_Icc.mpr L.hb_pos.le
  have hα : Differentiable ℂ (fun lam ↦ L.d₁ * L.solSLeft lam L.b) :=
    (L.differentiable_solSLeft hb).const_mul L.d₁
  have hβ : Differentiable ℂ (fun lam ↦
      L.solSDerivLeft lam L.b / L.d₁ + L.d₂ * L.solSLeft lam L.b) :=
    ((L.differentiable_solSDerivLeft hb).div_const L.d₁).add
      ((L.differentiable_solSLeft hb).const_mul L.d₂)
  exact (hα.mul ((fundFwd_spec L.q L.a₂ L.hb_lt.le L.hq_int_right 1 0).2.2.1 x hx)).add
    (hβ.mul ((fundFwd_spec L.q L.a₂ L.hb_lt.le L.hq_int_right 0 1).2.2.1 x hx))

/-- Entireness of `S'(x, λ)` in `λ ∈ ℂ` for `x ∈ [b, T]`. -/
theorem differentiable_solSDerivRight (L : JumpSturmLiouville) {x : ℝ} (hx : x ∈ Icc L.b L.T) :
    Differentiable ℂ (fun lam ↦ L.solSDerivRight lam x) := by
  have hb : L.b ∈ Icc 0 L.b := right_mem_Icc.mpr L.hb_pos.le
  have hα : Differentiable ℂ (fun lam ↦ L.d₁ * L.solSLeft lam L.b) :=
    (L.differentiable_solSLeft hb).const_mul L.d₁
  have hβ : Differentiable ℂ (fun lam ↦
      L.solSDerivLeft lam L.b / L.d₁ + L.d₂ * L.solSLeft lam L.b) :=
    ((L.differentiable_solSDerivLeft hb).div_const L.d₁).add
      ((L.differentiable_solSLeft hb).const_mul L.d₂)
  exact (hα.mul ((fundFwd_spec L.q L.a₂ L.hb_lt.le L.hq_int_right 1 0).2.2.2 x hx)).add
    (hβ.mul ((fundFwd_spec L.q L.a₂ L.hb_lt.le L.hq_int_right 0 1).2.2.2 x hx))

/-- Entireness of `ψ(x, λ)` in `λ ∈ ℂ` for `x ∈ [b, T]`. -/
theorem differentiable_psiRight (L : JumpSturmLiouville) {x : ℝ} (hx : x ∈ Icc L.b L.T) :
    Differentiable ℂ (fun lam ↦ L.psiRight lam x) :=
  ((fundBwd_spec L.q L.a₂ L.hb_lt.le L.hq_int_right 1 0).2.2.1 x hx).sub
    (((fundBwd_spec L.q L.a₂ L.hb_lt.le L.hq_int_right 0 1).2.2.1 x hx).const_mul L.H)

/-- Entireness of `ψ'(x, λ)` in `λ ∈ ℂ` for `x ∈ [b, T]`. -/
theorem differentiable_psiDerivRight (L : JumpSturmLiouville) {x : ℝ} (hx : x ∈ Icc L.b L.T) :
    Differentiable ℂ (fun lam ↦ L.psiDerivRight lam x) :=
  ((fundBwd_spec L.q L.a₂ L.hb_lt.le L.hq_int_right 1 0).2.2.2 x hx).sub
    (((fundBwd_spec L.q L.a₂ L.hb_lt.le L.hq_int_right 0 1).2.2.2 x hx).const_mul L.H)

/-- Entireness of `ψ(x, λ)` in `λ ∈ ℂ` for `x ∈ [0, b]`. -/
theorem differentiable_psiLeft (L : JumpSturmLiouville) {x : ℝ} (hx : x ∈ Icc 0 L.b) :
    Differentiable ℂ (fun lam ↦ L.psiLeft lam x) := by
  have hb : L.b ∈ Icc L.b L.T := left_mem_Icc.mpr L.hb_lt.le
  have hα : Differentiable ℂ (fun lam ↦ L.psiRight lam L.b / L.d₁) :=
    (L.differentiable_psiRight hb).div_const L.d₁
  have hβ : Differentiable ℂ (fun lam ↦
      L.d₁ * L.psiDerivRight lam L.b - L.d₂ * L.psiRight lam L.b) :=
    ((L.differentiable_psiDerivRight hb).const_mul L.d₁).sub
      ((L.differentiable_psiRight hb).const_mul L.d₂)
  exact (hα.mul ((fundBwd_spec L.q L.a₁ L.hb_pos.le L.hq_int_left 1 0).2.2.1 x hx)).add
    (hβ.mul ((fundBwd_spec L.q L.a₁ L.hb_pos.le L.hq_int_left 0 1).2.2.1 x hx))

/-- Entireness of `ψ'(x, λ)` in `λ ∈ ℂ` for `x ∈ [0, b]`. -/
theorem differentiable_psiDerivLeft (L : JumpSturmLiouville) {x : ℝ} (hx : x ∈ Icc 0 L.b) :
    Differentiable ℂ (fun lam ↦ L.psiDerivLeft lam x) := by
  have hb : L.b ∈ Icc L.b L.T := left_mem_Icc.mpr L.hb_lt.le
  have hα : Differentiable ℂ (fun lam ↦ L.psiRight lam L.b / L.d₁) :=
    (L.differentiable_psiRight hb).div_const L.d₁
  have hβ : Differentiable ℂ (fun lam ↦
      L.d₁ * L.psiDerivRight lam L.b - L.d₂ * L.psiRight lam L.b) :=
    ((L.differentiable_psiDerivRight hb).const_mul L.d₁).sub
      ((L.differentiable_psiRight hb).const_mul L.d₂)
  exact (hα.mul ((fundBwd_spec L.q L.a₁ L.hb_pos.le L.hq_int_left 1 0).2.2.2 x hx)).add
    (hβ.mul ((fundBwd_spec L.q L.a₁ L.hb_pos.le L.hq_int_left 0 1).2.2.2 x hx))

/-! ### Part 3: Characteristic Function `Δ(λ)` and Eigenvalue Characterization (Eq. (2.1)) -/

/-- Wronskian invariance across `[0, b]` and `[b, T]` for any two jump solutions at the same `λ`. -/
theorem wronskian_jumpSol_eq_left_right (L : JumpSturmLiouville) {lam : ℂ}
    {y₁ y₁' y₂ y₂' z₁ z₁' z₂ z₂' : ℝ → ℂ}
    (hy : IsJumpODESol L lam y₁ y₁' y₂ y₂') (hz : IsJumpODESol L lam z₁ z₁' z₂ z₂')
    {x y : ℝ} (hx : x ∈ Icc 0 L.b) (hy_mem : y ∈ Icc L.b L.T) :
    wronskian y₁ y₁' z₁ z₁' x = wronskian y₂ y₂' z₂ z₂' y := by
  have h1 := wronskian_const_on_Icc L.hq_int_left hy.1 hz.1 hx
  have h2 := wronskian_const_on_Icc L.hq_int_left hy.1 hz.1 (right_mem_Icc.mpr L.hb_pos.le)
  have hb := wronskian_jump_eq L.hd₁_ne hy.2.2 hz.2.2
  have h3 := wronskian_const_on_Icc L.hq_int_right hy.2.1 hz.2.1 hy_mem
  rw [h1, ← h2, ← hb, h3]

/-- Wronskian identity `⟨φ(x, λ), S(x, λ)⟩ = 1` on `[0, b]`. -/
theorem wronskian_phi_solS_left (L : JumpSturmLiouville) (lam : ℂ) {x : ℝ} (hx : x ∈ Icc 0 L.b) :
    wronskian (L.phiLeft lam) (L.phiDerivLeft lam)
      (L.solSLeft lam) (L.solSDerivLeft lam) x = 1 := by
  rw [wronskian_const_on_Icc L.hq_int_left (L.phi_isJumpODESol lam).1
    (L.solS_isJumpODESol lam).1 hx]
  simp [wronskian_apply]

/-- Wronskian identity `⟨φ(x, λ), S(x, λ)⟩ = 1` on `[b, T]`. -/
theorem wronskian_phi_solS_right (L : JumpSturmLiouville) (lam : ℂ) {x : ℝ} (hx : x ∈ Icc L.b L.T) :
    wronskian (L.phiRight lam) (L.phiDerivRight lam)
      (L.solSRight lam) (L.solSDerivRight lam) x = 1 := by
  rw [← L.wronskian_jumpSol_eq_left_right (L.phi_isJumpODESol lam) (L.solS_isJumpODESol lam)
    (left_mem_Icc.mpr L.hb_pos.le) hx]
  exact L.wronskian_phi_solS_left lam (left_mem_Icc.mpr L.hb_pos.le)

/-- Characteristic function `Δ(λ) = ⟨φ(x, λ), ψ(x, λ)⟩` of `L` (Eq. (2.1)). -/
@[expose]
def charDelta (L : JumpSturmLiouville) (lam : ℂ) : ℂ :=
  wronskian (L.phiLeft lam) (L.phiDerivLeft lam) (L.psiLeft lam) (L.psiDerivLeft lam) 0

theorem charDelta_def (L : JumpSturmLiouville) (lam : ℂ) :
    L.charDelta lam =
      wronskian (L.phiLeft lam) (L.phiDerivLeft lam) (L.psiLeft lam) (L.psiDerivLeft lam) 0 :=
  rfl

/-- `Δ(λ) = ⟨φ₁(x, λ), ψ₁(x, λ)⟩` for every `x ∈ [0, b]`. -/
theorem charDelta_eq_wronskian_left (L : JumpSturmLiouville) (lam : ℂ)
    {x : ℝ} (hx : x ∈ Icc 0 L.b) :
    L.charDelta lam =
      wronskian (L.phiLeft lam) (L.phiDerivLeft lam) (L.psiLeft lam) (L.psiDerivLeft lam) x :=
  (wronskian_const_on_Icc L.hq_int_left (L.phi_isJumpODESol lam).1
    (L.psi_isJumpODESol lam).1 hx).symm

/-- `Δ(λ) = ⟨φ₂(x, λ), ψ₂(x, λ)⟩` for every `x ∈ [b, T]`. -/
theorem charDelta_eq_wronskian_right (L : JumpSturmLiouville) (lam : ℂ)
    {x : ℝ} (hx : x ∈ Icc L.b L.T) :
    L.charDelta lam =
      wronskian (L.phiRight lam) (L.phiDerivRight lam) (L.psiRight lam) (L.psiDerivRight lam) x :=
  L.wronskian_jumpSol_eq_left_right (L.phi_isJumpODESol lam) (L.psi_isJumpODESol lam)
    (left_mem_Icc.mpr L.hb_pos.le) hx

/-- Eq. (2.1): `Δ(λ) = U(ψ(·, λ))`. -/
theorem charDelta_eq_boundaryU (L : JumpSturmLiouville) (lam : ℂ) :
    L.charDelta lam = L.boundaryU (L.psiLeft lam 0) (L.psiDerivLeft lam 0) := by
  simp [charDelta_def, wronskian_apply, boundaryU_apply]

/-- Eq. (2.1): `Δ(λ) = -V(φ(·, λ))`. -/
theorem charDelta_eq_neg_boundaryV (L : JumpSturmLiouville) (lam : ℂ) :
    L.charDelta lam = -L.boundaryV (L.phiRight lam L.T) (L.phiDerivRight lam L.T) := by
  rw [L.charDelta_eq_wronskian_right lam (right_mem_Icc.mpr L.hb_lt.le)]
  simp only [wronskian_apply, psiRight_T, psiDerivRight_T, boundaryV_apply]
  ring

/-- Entireness of `Δ(λ)` in `λ ∈ ℂ`. -/
theorem differentiable_charDelta (L : JumpSturmLiouville) :
    Differentiable ℂ L.charDelta := by
  have h0 : (0 : ℝ) ∈ Icc 0 L.b := left_mem_Icc.mpr L.hb_pos.le
  have heq : L.charDelta = fun lam ↦ L.psiDerivLeft lam 0 - L.h * L.psiLeft lam 0 := by
    ext lam; rw [charDelta_eq_boundaryU, boundaryU_apply]
  rw [heq]
  exact (L.differentiable_psiDerivLeft h0).sub ((L.differentiable_psiLeft h0).const_mul L.h)

/-- Eigenvalue characterization: `λ ∈ ℂ` admits a nontrivial eigenfunction of `L` if and only
if `Δ(λ) = 0`. -/
theorem eigenvalue_iff_charDelta_eq_zero (L : JumpSturmLiouville) (lam : ℂ) :
    (∃ y₁ y₁' y₂ y₂' : ℝ → ℂ, IsEigenfunction L lam y₁ y₁' y₂ y₂') ↔
      L.charDelta lam = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨y₁, y₁', y₂, y₂', hsol, hU, hV, x₀, hx₀_mem, hy₁_x₀⟩
    have hy'₀ : y₁' 0 = L.h * y₁ 0 := sub_eq_zero.mp hU
    have h_left := intervalODESol_unique_forward L.hb_pos.le L.hq_int_left
      hsol.1 (isIntervalODESol_const_mul (y₁ 0) (L.phi_isJumpODESol lam).1)
      (by simp) (by simp [hy'₀, mul_comm])
    have hy₁_0 : y₁ 0 ≠ 0 := by
      intro h0
      have := (h_left x₀ hx₀_mem).1
      simp only [h0, zero_mul] at this
      exact hy₁_x₀ this
    have hb_eq := h_left L.b (right_mem_Icc.mpr L.hb_pos.le)
    have h_right := intervalODESol_unique_forward L.hb_lt.le L.hq_int_right
      hsol.2.1 (isIntervalODESol_const_mul (y₁ 0) (L.phi_isJumpODESol lam).2.1)
      (by simp [hsol.2.2.1, hb_eq.1]; ring)
      (by simp [hsol.2.2.2, hb_eq.1, hb_eq.2]; ring)
    have hT_eq := h_right L.T (right_mem_Icc.mpr L.hb_lt.le)
    have hV_phi : L.boundaryV (L.phiRight lam L.T) (L.phiDerivRight lam L.T) = 0 := by
      have hprod : y₁ 0 * L.boundaryV (L.phiRight lam L.T) (L.phiDerivRight lam L.T) = 0 := by
        calc
          y₁ 0 * L.boundaryV (L.phiRight lam L.T) (L.phiDerivRight lam L.T)
            = L.boundaryV (y₂ L.T) (y₂' L.T) := by
                simp only [boundaryV_apply, hT_eq.1, hT_eq.2]; ring
          _ = 0 := hV
      exact (mul_eq_zero.mp hprod).resolve_left hy₁_0
    rw [charDelta_eq_neg_boundaryV, hV_phi, neg_zero]
  · intro hΔ
    refine ⟨L.phiLeft lam, L.phiDerivLeft lam, L.phiRight lam, L.phiDerivRight lam,
      L.phi_isJumpODESol lam, ?_, ?_, 0, left_mem_Icc.mpr L.hb_pos.le, by simp⟩
    · simp [boundaryU_apply]
    · have hneg : -L.boundaryV (L.phiRight lam L.T) (L.phiDerivRight lam L.T) = 0 := by
        rwa [← charDelta_eq_neg_boundaryV]
      exact neg_eq_zero.mp hneg

/-! ### Part 4: Weyl Function `M(λ)`, Weyl Solution `Φ(x, λ)`, and Green Kernel `D(x, λ, μ)` -/

/-- Auxiliary numerator function `Δ₀(λ) = ψ(0, λ) = V(S(·, λ))` in Eq. (2.2). -/
@[expose]
def charDeltaZero (L : JumpSturmLiouville) (lam : ℂ) : ℂ :=
  L.psiLeft lam 0

theorem charDeltaZero_def (L : JumpSturmLiouville) (lam : ℂ) :
    L.charDeltaZero lam = L.psiLeft lam 0 := rfl

/-- Eq. (2.2): `Δ₀(λ) = V(S(·, λ))`. -/
theorem charDeltaZero_eq_boundaryV (L : JumpSturmLiouville) (lam : ℂ) :
    L.charDeltaZero lam = L.boundaryV (L.solSRight lam L.T) (L.solSDerivRight lam L.T) := by
  have hw := L.wronskian_jumpSol_eq_left_right (L.solS_isJumpODESol lam) (L.psi_isJumpODESol lam)
    (left_mem_Icc.mpr L.hb_pos.le) (right_mem_Icc.mpr L.hb_lt.le)
  simp only [wronskian_apply, solSLeft_zero, solSDerivLeft_zero, psiRight_T, psiDerivRight_T] at hw
  rw [charDeltaZero_def, boundaryV_apply]
  linear_combination -hw

/-- Entireness of `Δ₀(λ)` in `λ ∈ ℂ`. -/
theorem differentiable_charDeltaZero (L : JumpSturmLiouville) :
    Differentiable ℂ L.charDeltaZero :=
  L.differentiable_psiLeft (left_mem_Icc.mpr L.hb_pos.le)

/-- Weyl function `M(λ) = Δ₀(λ) / Δ(λ)` of `L` (Eq. (2.2)). -/
@[expose]
def weylM (L : JumpSturmLiouville) (lam : ℂ) : ℂ :=
  L.charDeltaZero lam / L.charDelta lam

theorem weylM_def (L : JumpSturmLiouville) (lam : ℂ) :
    L.weylM lam = L.charDeltaZero lam / L.charDelta lam := rfl

/-- Holomorphicity of `M(λ)` away from the zeros of `Δ(λ)`. -/
theorem differentiableAt_weylM (L : JumpSturmLiouville) {lam : ℂ} (hΔ : L.charDelta lam ≠ 0) :
    DifferentiableAt ℂ L.weylM lam :=
  (L.differentiable_charDeltaZero lam).div (L.differentiable_charDelta lam) hΔ

/-- Weyl solution `Φ(x, λ) = S(x, λ) + M(λ) φ(x, λ)` on `[0, b]` (Eq. (2.2)). -/
def weylPhiLeft (L : JumpSturmLiouville) (lam : ℂ) (x : ℝ) : ℂ :=
  L.solSLeft lam x + L.weylM lam * L.phiLeft lam x

/-- Spatial derivative `Φ'(x, λ)` on `[0, b]`. -/
def weylPhiDerivLeft (L : JumpSturmLiouville) (lam : ℂ) (x : ℝ) : ℂ :=
  L.solSDerivLeft lam x + L.weylM lam * L.phiDerivLeft lam x

/-- Weyl solution `Φ(x, λ) = S(x, λ) + M(λ) φ(x, λ)` on `[b, T]` (Eq. (2.2)). -/
def weylPhiRight (L : JumpSturmLiouville) (lam : ℂ) (x : ℝ) : ℂ :=
  L.solSRight lam x + L.weylM lam * L.phiRight lam x

/-- Spatial derivative `Φ'(x, λ)` on `[b, T]`. -/
def weylPhiDerivRight (L : JumpSturmLiouville) (lam : ℂ) (x : ℝ) : ℂ :=
  L.solSDerivRight lam x + L.weylM lam * L.phiDerivRight lam x

@[simp]
theorem weylPhiLeft_zero (L : JumpSturmLiouville) (lam : ℂ) :
    L.weylPhiLeft lam 0 = L.weylM lam := by
  simp [weylPhiLeft]

theorem boundaryU_weylPhi (L : JumpSturmLiouville) (lam : ℂ) :
    L.boundaryU (L.weylPhiLeft lam 0) (L.weylPhiDerivLeft lam 0) = 1 := by
  simp only [weylPhiLeft, weylPhiDerivLeft, boundaryU_apply, solSLeft_zero, solSDerivLeft_zero,
    phiLeft_zero, phiDerivLeft_zero]
  ring

theorem weylPhi_isJumpODESol (L : JumpSturmLiouville) (lam : ℂ) :
    IsJumpODESol L lam (L.weylPhiLeft lam) (L.weylPhiDerivLeft lam)
      (L.weylPhiRight lam) (L.weylPhiDerivRight lam) := by
  refine ⟨isIntervalODESol_add L.hb_pos.le L.hq_int_left (L.solS_isJumpODESol lam).1
      (isIntervalODESol_const_mul (L.weylM lam) (L.phi_isJumpODESol lam).1),
    isIntervalODESol_add L.hb_lt.le L.hq_int_right (L.solS_isJumpODESol lam).2.1
      (isIntervalODESol_const_mul (L.weylM lam) (L.phi_isJumpODESol lam).2.1),
    ?_, ?_⟩
  · simp only [weylPhiRight, weylPhiLeft, solSRight_b, phiRight_b]; ring
  · simp only [weylPhiDerivRight, weylPhiDerivLeft, weylPhiLeft,
      solSDerivRight_b, phiDerivRight_b]; ring

/-- Right-end boundary condition `V(Φ(·, λ)) = 0` when `Δ(λ) ≠ 0`. -/
theorem boundaryV_weylPhi (L : JumpSturmLiouville) {lam : ℂ} (hΔ : L.charDelta lam ≠ 0) :
    L.boundaryV (L.weylPhiRight lam L.T) (L.weylPhiDerivRight lam L.T) = 0 := by
  have h1 : L.boundaryV (L.weylPhiRight lam L.T) (L.weylPhiDerivRight lam L.T) =
      L.boundaryV (L.solSRight lam L.T) (L.solSDerivRight lam L.T) +
        L.weylM lam * L.boundaryV (L.phiRight lam L.T) (L.phiDerivRight lam L.T) := by
    simp only [weylPhiRight, weylPhiDerivRight, boundaryV_apply]; ring
  have hV := L.charDelta_eq_neg_boundaryV lam
  rw [h1, ← charDeltaZero_eq_boundaryV, weylM_def, div_eq_inv_mul]
  calc
    L.charDeltaZero lam + (L.charDelta lam)⁻¹ * L.charDeltaZero lam *
        L.boundaryV (L.phiRight lam L.T) (L.phiDerivRight lam L.T)
        = L.charDeltaZero lam + (L.charDelta lam)⁻¹ * L.charDeltaZero lam *
            (-L.charDelta lam) := by
          linear_combination (L.charDelta lam)⁻¹ * L.charDeltaZero lam * hV
    _ = L.charDeltaZero lam * (1 - (L.charDelta lam)⁻¹ * L.charDelta lam) := by ring
    _ = 0 := by rw [inv_mul_cancel₀ hΔ]; ring

/-- Eq. (2.2): `Φ(x, λ) = ψ(x, λ) / Δ(λ)` and `Φ'(x, λ) = ψ'(x, λ) / Δ(λ)` on `[0, b]` and `[b, T]`
whenever `Δ(λ) ≠ 0`. -/
theorem weylPhi_eq_psi_div (L : JumpSturmLiouville) {lam : ℂ} (hΔ : L.charDelta lam ≠ 0) :
    (∀ x ∈ Icc 0 L.b,
      L.weylPhiLeft lam x = L.psiLeft lam x / L.charDelta lam ∧
      L.weylPhiDerivLeft lam x = L.psiDerivLeft lam x / L.charDelta lam) ∧
    (∀ x ∈ Icc L.b L.T,
      L.weylPhiRight lam x = L.psiRight lam x / L.charDelta lam ∧
      L.weylPhiDerivRight lam x = L.psiDerivRight lam x / L.charDelta lam) := by
  have h_left := intervalODESol_unique_forward L.hb_pos.le L.hq_int_left
    (L.weylPhi_isJumpODESol lam).1
    (isIntervalODESol_const_mul (L.charDelta lam)⁻¹ (L.psi_isJumpODESol lam).1)
    (by simp [weylM_def, charDeltaZero_def, div_eq_inv_mul])
    (by
      have hU := L.charDelta_eq_boundaryU lam
      simp only [boundaryU_apply] at hU
      simp only [weylPhiDerivLeft, solSDerivLeft_zero, phiDerivLeft_zero, weylM_def,
        charDeltaZero_def]
      field_simp [hΔ]
      linear_combination hU)
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := h_left x hx
    exact ⟨by simpa [div_eq_inv_mul] using h1, by simpa [div_eq_inv_mul] using h2⟩
  · obtain ⟨hb1, hb2⟩ := h_left L.b (right_mem_Icc.mpr L.hb_pos.le)
    have h_right := intervalODESol_unique_forward L.hb_lt.le L.hq_int_right
      (L.weylPhi_isJumpODESol lam).2.1
      (isIntervalODESol_const_mul (L.charDelta lam)⁻¹ (L.psi_isJumpODESol lam).2.1)
      (by
        rw [(L.weylPhi_isJumpODESol lam).2.2.1, hb1, (L.psi_isJumpODESol lam).2.2.1]
        ring)
      (by
        rw [(L.weylPhi_isJumpODESol lam).2.2.2, hb1, hb2, (L.psi_isJumpODESol lam).2.2.2]
        ring)
    obtain ⟨h1, h2⟩ := h_right x hx
    exact ⟨by simpa [div_eq_inv_mul] using h1, by simpa [div_eq_inv_mul] using h2⟩

/-- Eq. (2.3): `⟨φ(x, λ), Φ(x, λ)⟩ = 1` on `[0, b]`. -/
theorem wronskian_phi_weylPhi_left (L : JumpSturmLiouville) (lam : ℂ)
    {x : ℝ} (hx : x ∈ Icc 0 L.b) :
    wronskian (L.phiLeft lam) (L.phiDerivLeft lam)
      (L.weylPhiLeft lam) (L.weylPhiDerivLeft lam) x = 1 := by
  have hid : wronskian (L.phiLeft lam) (L.phiDerivLeft lam)
      (L.weylPhiLeft lam) (L.weylPhiDerivLeft lam) x =
      wronskian (L.phiLeft lam) (L.phiDerivLeft lam)
        (L.solSLeft lam) (L.solSDerivLeft lam) x := by
    simp only [wronskian_apply, weylPhiLeft, weylPhiDerivLeft]; ring
  rw [hid, L.wronskian_phi_solS_left lam hx]

/-- Eq. (2.3): `⟨φ(x, λ), Φ(x, λ)⟩ = 1` on `[b, T]`. -/
theorem wronskian_phi_weylPhi_right (L : JumpSturmLiouville) (lam : ℂ)
    {x : ℝ} (hx : x ∈ Icc L.b L.T) :
    wronskian (L.phiRight lam) (L.phiDerivRight lam)
      (L.weylPhiRight lam) (L.weylPhiDerivRight lam) x = 1 := by
  have hid : wronskian (L.phiRight lam) (L.phiDerivRight lam)
      (L.weylPhiRight lam) (L.weylPhiDerivRight lam) x =
      wronskian (L.phiRight lam) (L.phiDerivRight lam)
        (L.solSRight lam) (L.solSDerivRight lam) x := by
    simp only [wronskian_apply, weylPhiRight, weylPhiDerivRight]; ring
  rw [hid, L.wronskian_phi_solS_right lam hx]

/-- Green kernel `D(x, λ, μ) = a₁² ∫_0^x φ(t, λ) φ(t, μ) dt` on `[0, b]`. -/
def greenKernelDLeft (L : JumpSturmLiouville) (lam mu : ℂ) (x : ℝ) : ℂ :=
  L.a₁ ^ 2 * (∫ t in 0..x, L.phiLeft lam t * L.phiLeft mu t)

/-- Green kernel `D(x, λ, μ) = a₁² ∫_0^b φ(t, λ) φ(t, μ) dt + a₂² ∫_b^x φ(t, λ) φ(t, μ) dt`
on `[b, T]`. -/
def greenKernelDRight (L : JumpSturmLiouville) (lam mu : ℂ) (x : ℝ) : ℂ :=
  L.a₁ ^ 2 * (∫ t in 0..L.b, L.phiLeft lam t * L.phiLeft mu t) +
    L.a₂ ^ 2 * (∫ t in L.b..x, L.phiRight lam t * L.phiRight mu t)

/-- Lagrange-Wronskian identity `(λ - μ) D(x, λ, μ) = ⟨φ(x, λ), φ(x, μ)⟩` on `[0, b]`. -/
theorem sub_mul_greenKernelDLeft (L : JumpSturmLiouville) (lam mu : ℂ)
    {x : ℝ} (hx : x ∈ Icc 0 L.b) :
    (lam - mu) * L.greenKernelDLeft lam mu x =
      wronskian (L.phiLeft lam) (L.phiDerivLeft lam) (L.phiLeft mu) (L.phiDerivLeft mu) x := by
  have hlag := wronskian_lagrange_on_Icc L.hq_int_left
    (L.phi_isJumpODESol lam).1 (L.phi_isJumpODESol mu).1 hx
  have h0 : wronskian (L.phiLeft lam) (L.phiDerivLeft lam)
      (L.phiLeft mu) (L.phiDerivLeft mu) 0 = 0 := by
    simp only [wronskian_apply, phiLeft_zero, phiDerivLeft_zero]; ring
  rw [h0, sub_zero] at hlag
  rw [greenKernelDLeft, ← mul_assoc, ← hlag]

/-- Lagrange-Wronskian identity `(λ - μ) D(x, λ, μ) = ⟨φ(x, λ), φ(x, μ)⟩` on `[b, T]`. -/
theorem sub_mul_greenKernelDRight (L : JumpSturmLiouville) (lam mu : ℂ)
    {x : ℝ} (hx : x ∈ Icc L.b L.T) :
    (lam - mu) * L.greenKernelDRight lam mu x =
      wronskian (L.phiRight lam) (L.phiDerivRight lam)
        (L.phiRight mu) (L.phiDerivRight mu) x := by
  have hlag_r := wronskian_lagrange_on_Icc L.hq_int_right
    (L.phi_isJumpODESol lam).2.1 (L.phi_isJumpODESol mu).2.1 hx
  have hb_eq := wronskian_jump_eq L.hd₁_ne
    (L.phi_isJumpODESol lam).2.2 (L.phi_isJumpODESol mu).2.2
  have hb_l := L.sub_mul_greenKernelDLeft lam mu (right_mem_Icc.mpr L.hb_pos.le)
  rw [greenKernelDLeft] at hb_l
  rw [greenKernelDRight, mul_add, ← mul_assoc, ← mul_assoc, ← hlag_r, hb_eq, ← hb_l]
  ring

end JumpSturmLiouville

/-! ### Part 5: Explicit Evaluation on the Zero-Potential Benchmark Operator -/

/-- Closed-form evaluation `Δ(-1) = 2 sin 2 cosh 1 - cos 2 sinh 1` on `zeroPotentialJumpSL`
(`T = 2, b = 1, q = 0, a₁ = 2i, a₂ = 1, h = 0, H = 0, d₁ = 1, d₂ = 0`). -/
theorem charDelta_zeroPotentialJumpSL_neg_one :
    zeroPotentialJumpSL.charDelta (-1) =
      Complex.ofReal (2 * Real.sin 2 * Real.cosh 1 - Real.cos 2 * Real.sinh 1) := by
  let L := zeroPotentialJumpSL
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have h12 : (1 : ℝ) ≤ 2 := one_le_two
  let y₁ : ℝ → ℂ := fun x ↦ Complex.cos (2 * (x : ℂ))
  let y₁' : ℝ → ℂ := fun x ↦ -2 * Complex.sin (2 * (x : ℂ))
  have hy₁_sol : IsIntervalODESol L.q L.a₁ (-1) 0 1 y₁ y₁' := by
    refine ⟨(Complex.continuous_cos.comp
        (continuous_const.mul Complex.continuous_ofReal)).continuousOn,
      (continuous_const.mul (Complex.continuous_sin.comp
        (continuous_const.mul Complex.continuous_ofReal))).continuousOn,
      fun x _ ↦ ?_, fun x _ ↦ ?_⟩
    · have hd : HasDerivAt y₁ (y₁' x) x := by
        have h1 : HasDerivAt (fun t : ℝ ↦ 2 * (t : ℂ)) (2 * (1 : ℂ)) x :=
          ((hasDerivAt_id x).ofReal_comp).const_mul (2 : ℂ)
        have h2 := (Complex.hasDerivAt_cos (2 * (x : ℂ))).comp x h1
        exact h2.congr_deriv (by dsimp only [y₁']; ring)
      exact hd.hasDerivWithinAt
    · have hderiv : ∀ t ∈ uIcc (0 : ℝ) x, HasDerivAt y₁' ((0 - (-1) * L.a₁ ^ 2) * y₁ t) t := by
        intro t _
        have h1 : HasDerivAt (fun s : ℝ ↦ 2 * (s : ℂ)) (2 * (1 : ℂ)) t :=
          ((hasDerivAt_id t).ofReal_comp).const_mul (2 : ℂ)
        have h2 := ((Complex.hasDerivAt_sin (2 * (t : ℂ))).comp t h1).const_mul (-2 : ℂ)
        refine h2.congr_deriv ?_
        simp only [L]
        rw [zeroPotentialJumpSL_a₁]
        have hi : Complex.I ^ 2 = -1 := Complex.I_sq
        calc
          -2 * (Complex.cos (2 * (t : ℂ)) * (2 * 1))
              = -4 * Complex.cos (2 * (t : ℂ)) := by ring
          _ = (0 - (-1 : ℂ) * (2 * Complex.I) ^ 2) * Complex.cos (2 * (t : ℂ)) := by
                  linear_combination -4 * Complex.cos (2 * (t : ℂ)) * hi
      have hint : IntervalIntegrable (fun t ↦ (0 - (-1) * L.a₁ ^ 2) * y₁ t) volume 0 x :=
        ((Complex.continuous_cos.comp
          (continuous_const.mul Complex.continuous_ofReal)).const_mul _).intervalIntegrable _ _
      simpa [y₁', L, zeroPotentialJumpSL_q, zeroPotentialJumpSL_a₁] using
        (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm
  have hphi₁ : ∀ x ∈ Icc 0 1,
      L.phiLeft (-1) x = y₁ x ∧ L.phiDerivLeft (-1) x = y₁' x :=
    intervalODESol_unique_forward h01 L.hq_int_left
      (by simpa [L] using (L.phi_isJumpODESol (-1)).1) hy₁_sol
      (by simp [y₁]) (by simp [y₁', L])
  let c₀ : ℂ := Complex.cos 2
  let s₀ : ℂ := -2 * Complex.sin 2
  let y₂ : ℝ → ℂ := fun x ↦
    c₀ * Complex.cosh ((x : ℂ) - 1) + s₀ * Complex.sinh ((x : ℂ) - 1)
  let y₂' : ℝ → ℂ := fun x ↦
    c₀ * Complex.sinh ((x : ℂ) - 1) + s₀ * Complex.cosh ((x : ℂ) - 1)
  have hy₂_sol : IsIntervalODESol L.q L.a₂ (-1) 1 2 y₂ y₂' := by
    refine ⟨((continuous_const.mul (Complex.continuous_cosh.comp
        (Complex.continuous_ofReal.sub continuous_const))).add
      (continuous_const.mul (Complex.continuous_sinh.comp
        (Complex.continuous_ofReal.sub continuous_const)))).continuousOn,
      ((continuous_const.mul (Complex.continuous_sinh.comp
        (Complex.continuous_ofReal.sub continuous_const))).add
      (continuous_const.mul (Complex.continuous_cosh.comp
        (Complex.continuous_ofReal.sub continuous_const)))).continuousOn,
      fun x _ ↦ ?_, fun x _ ↦ ?_⟩
    · have hd : HasDerivAt y₂ (y₂' x) x := by
        have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) - 1) 1 x :=
          ((hasDerivAt_id x).ofReal_comp).sub_const (1 : ℂ)
        have ha := ((Complex.hasDerivAt_cosh ((x : ℂ) - 1)).comp x h1).const_mul c₀
        have hb := ((Complex.hasDerivAt_sinh ((x : ℂ) - 1)).comp x h1).const_mul s₀
        simpa only [Function.comp_def, y₂, y₂', mul_one] using ha.fun_add hb
      exact hd.hasDerivWithinAt
    · have hderiv : ∀ t ∈ uIcc (1 : ℝ) x, HasDerivAt y₂' ((0 - (-1) * L.a₂ ^ 2) * y₂ t) t := by
        intro t _
        have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) - 1) 1 t :=
          ((hasDerivAt_id t).ofReal_comp).sub_const (1 : ℂ)
        have ha := ((Complex.hasDerivAt_sinh ((t : ℂ) - 1)).comp t h1).const_mul c₀
        have hb := ((Complex.hasDerivAt_cosh ((t : ℂ) - 1)).comp t h1).const_mul s₀
        simpa only [Function.comp_def, L, zeroPotentialJumpSL_q,
          zeroPotentialJumpSL_a₂, y₂, y₂', mul_one, zero_sub, neg_mul, one_pow,
          neg_neg, one_mul] using ha.fun_add hb
      have hint : IntervalIntegrable (fun t ↦ (0 - (-1) * L.a₂ ^ 2) * y₂ t) volume 1 x :=
        (((continuous_const.mul (Complex.continuous_cosh.comp
          (Complex.continuous_ofReal.sub continuous_const))).add
        (continuous_const.mul (Complex.continuous_sinh.comp
          (Complex.continuous_ofReal.sub continuous_const)))).const_mul _).intervalIntegrable _ _
      simpa [L, zeroPotentialJumpSL_q, zeroPotentialJumpSL_a₂] using
        (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm
  have hb_vals := hphi₁ 1 (right_mem_Icc.mpr h01)
  have hphi₂ : ∀ x ∈ Icc 1 2,
      L.phiRight (-1) x = y₂ x ∧ L.phiDerivRight (-1) x = y₂' x :=
    intervalODESol_unique_forward h12 L.hq_int_right
      (by simpa [L] using (L.phi_isJumpODESol (-1)).2.1) hy₂_sol
      (by
        have hj := (L.phi_isJumpODESol (-1)).2.2.1
        change L.phiRight (-1) 1 = 1 * L.phiLeft (-1) 1 at hj
        rw [hj, hb_vals.1]
        simp [y₁, y₂, c₀])
      (by
        have hj := (L.phi_isJumpODESol (-1)).2.2.2
        change L.phiDerivRight (-1) 1 = L.phiDerivLeft (-1) 1 / 1 + 0 * L.phiLeft (-1) 1 at hj
        rw [hj, hb_vals.1, hb_vals.2]
        simp [y₁, y₁', y₂', c₀, s₀])
  have hT_vals := hphi₂ 2 (right_mem_Icc.mpr h12)
  rw [JumpSturmLiouville.charDelta_eq_neg_boundaryV, JumpSturmLiouville.boundaryV_apply]
  have hL_H : L.H = 0 := rfl
  have hL_T : L.T = 2 := rfl
  rw [hL_H, hL_T, hT_vals.2]
  dsimp only [y₂', c₀, s₀]
  norm_num
  ring

/-- Non-vanishing of `charDelta` on `zeroPotentialJumpSL` at `λ = -1`. -/
theorem charDelta_zeroPotentialJumpSL_neg_one_ne_zero :
    zeroPotentialJumpSL.charDelta (-1) ≠ 0 := by
  rw [charDelta_zeroPotentialJumpSL_neg_one, ne_eq, Complex.ofReal_eq_zero]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hsin2 : (1 / 2 : ℝ) < Real.sin 2 := by
    have h1 : Real.sin (Real.pi / 6) < Real.sin (Real.pi - 2) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    rw [Real.sin_pi_div_six, Real.sin_pi_sub] at h1
    exact h1
  have hsinh_pos : 0 < Real.sinh 1 := by
    rw [Real.sinh_eq]
    have h1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have h2 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    linarith
  have hsinh_lt : Real.sinh 1 < Real.cosh 1 := Real.sinh_lt_cosh 1
  have hcos_ge : -1 ≤ Real.cos 2 := Real.neg_one_le_cos 2
  have hcosh_pos : 0 < Real.cosh 1 := Real.cosh_pos 1
  have h1 : -Real.cosh 1 < -Real.cos 2 * Real.sinh 1 := by
    nlinarith [Real.cos_le_one 2]
  have h2 : Real.cosh 1 < 2 * Real.sin 2 * Real.cosh 1 := by
    nlinarith
  linarith

end Papers.arxiv_2402_05697
