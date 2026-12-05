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

public import Papers.arxiv_2402_05697.SectorsAndSeries
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Sturm–Liouville Boundary Value Problem with Complex Weights and Interior Jump

This module formalizes Section 1 (Eqs. (1.1)–(1.3)) and the Wronskian and Green-kernel identities
of Section 2 (Eqs. (2.1)–(2.3)) of V. A. Yurko, *"Global Solution of the Inverse Spectral Problem
for Differential Operators on a Finite Interval with Complex Weights"* (`arXiv:2402.05697v1`).

## Main declarations

* `JumpSturmLiouville`: differential operator $L = (T, b, q, a_1, a_2, h, H, d_1, d_2)$ on $(0, T)$
  with interior jump at $b \in (0, T)$, piecewise constant complex weight $r(x) = a_k^2$,
  integrable potential $q \in L^1(0, T)$, Robin parameters $h, H$, and jump parameters $d_1, d_2$.
* `IsRegularJumpSL`: regularity condition $a_k = r_k e^{i\varphi_k}$ ($r_k > 0$,
  $0 \le \varphi_2 < \varphi_1 < \pi$) and $\omega_\pm = d_1 a_2 \pm a_1 / d_1 \neq 0$.
* `IsJumpODESol` and `IsEigenfunction`: piecewise-interval Carathéodory solution predicate for
  $-y'' + q(x) y = \lambda r(x) y$ with interior jump conditions at $b$ and Robin boundary
  conditions $U(y) = y'(0) - h y(0) = 0$ and $V(y) = y'(T) + H y(T) = 0$.
* `wronskian`, `wronskian_const_on_Icc`, `wronskian_jump_eq`, `wronskian_lagrange_on_Icc`:
  Wronskian constancy, jump invariance across $b$, and Lagrange identity
  $\langle y, z \rangle(x) - \langle y, z \rangle(c) = (\lambda - \mu) a^2 \int_c^x y(t) z(t)\,dt$.
* `counterexample_literal_jump_wronskian_zero`: counterexample demonstrating that the literal
  printed jump formula $y'(b+0) = y(b-0)/d_1 + d_2 y(b-0)$ makes the Wronskian vanish identically
  at $b+0$, contradicting Wronskian invariance across $b$.
* `zeroPotentialJumpSL` and `shiftedRobinJumpSL`: explicit non-degenerate benchmark operators with
  closed-form solutions $\varphi, S, \psi$, characteristic function $\Delta(\lambda)$, and Weyl
  function $M(\lambda)$.

## Source correspondence

* `main.tex` (`arXiv:2402.05697v1`), lines 46–62 (Eqs. (1.1)–(1.3)):
  definition of $L$, weight $r(x)$, boundary forms $U(y), V(y)$, jump conditions at $b$, and
  normalization $\arg d_1 \in [0, \pi)$ (`JumpSturmLiouville`, `JumpSturmLiouville.weightR`,
  `JumpSturmLiouville.boundaryU`, `JumpSturmLiouville.boundaryV`, `IsJumpODESol`,
  `IsEigenfunction`).
* `main.tex` (`arXiv:2402.05697v1`), lines 104–106: polar form of
  $a_1, a_2$ and regularity condition $\omega_\pm \neq 0$ (`IsRegularJumpSL`).
* `main.tex` (`arXiv:2402.05697v1`), lines 113–133
  (Eqs. (2.1)–(2.3)): Wronskian $\langle y, z \rangle$, constancy of
  $\Delta(\lambda) = \langle \varphi, \psi \rangle$, kernel $D(x, \lambda, \mu)$, and Wronskian
  identity $\langle \varphi, \Phi \rangle \equiv 1$ (`wronskian`, `wronskian_const_on_Icc`,
  `wronskian_jump_eq`, `wronskian_lagrange_on_Icc`).

## Formalization notes

* `main.tex` (`arXiv:2402.05697v1`), line 56 (Eq. (1.3), statement
  discrepancy): the second interior jump condition is printed as
  $y'(b+0) = y(b-0)/d_1 + d_2 y(b-0)$ (omitting the prime on $y(b-0)/d_1$) rather than
  $y'(b+0) = y'(b-0)/d_1 + d_2 y(b-0)$. Under the literal printed formula, the Wronskian
  $\langle y(b+0), z(b+0) \rangle$ vanishes identically for every pair of solutions
  (`counterexample_literal_jump_wronskian_zero`), breaking Wronskian invariance across $b$
  (`wronskian_jump_eq`).
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Interval

namespace Papers.arxiv_2402_05697

/-! ### Part 1: Sturm–Liouville Operator with Complex Weights and Interior Jump -/

/-- Second-order Sturm–Liouville differential operator $L = (T, b, q, a_1, a_2, h, H, d_1, d_2)$ on
$(0, T)$ with interior jump at $b \in (0, T)$, piecewise constant complex weight $r(x) = a_k^2$,
integrable potential $q \in L^1(0, T)$, Robin parameters $h, H$, and jump parameters $d_1, d_2$
with $a_1, a_2, d_1 \neq 0$ and $\arg d_1 \in [0, \pi)$. -/
@[ext]
structure JumpSturmLiouville where
  /-- Right endpoint $T > b$ of the spatial interval $(0, T)$. -/
  T : ℝ
  /-- Interior jump point $b \in (0, T)$. -/
  b : ℝ
  /-- Complex-valued integrable potential $q \in L^1(0, T)$. -/
  q : ℝ → ℂ
  /-- Complex weight parameter $a_1 \neq 0$ on $(0, b)$ with $r(x) = a_1^2$. -/
  a₁ : ℂ
  /-- Complex weight parameter $a_2 \neq 0$ on $(b, T)$ with $r(x) = a_2^2$. -/
  a₂ : ℂ
  /-- Left Robin boundary parameter $h \in \mathbb{C}$ in $U(y) = y'(0) - h y(0)$. -/
  h : ℂ
  /-- Right Robin boundary parameter $H \in \mathbb{C}$ in $V(y) = y'(T) + H y(T)$. -/
  H : ℂ
  /-- Multiplicative jump parameter $d_1 \neq 0$ with $\arg d_1 \in [0, \pi)$. -/
  d₁ : ℂ
  /-- Additive derivative jump parameter $d_2 \in \mathbb{C}$. -/
  d₂ : ℂ
  /-- Positivity of the interior jump point $0 < b$. -/
  hb_pos : 0 < b
  /-- Ordering $b < T$ of the interior jump point and right endpoint. -/
  hb_lt : b < T
  /-- Integrability $q \in L^1(0, T)$ of the complex potential. -/
  hq_int : IntervalIntegrable q volume 0 T
  /-- Non-vanishing of the first weight parameter $a_1 \neq 0$. -/
  ha₁_ne : a₁ ≠ 0
  /-- Non-vanishing of the second weight parameter $a_2 \neq 0$. -/
  ha₂_ne : a₂ ≠ 0
  /-- Non-vanishing of the jump parameter $d_1 \neq 0$. -/
  hd₁_ne : d₁ ≠ 0
  /-- Canonical argument normalization $\arg d_1 \in [0, \pi)$. -/
  hd₁_arg : HasUpperHalfArg d₁

namespace JumpSturmLiouville

/-- Right endpoint positivity $0 < T$. -/
theorem hT_pos (L : JumpSturmLiouville) : 0 < L.T := lt_trans L.hb_pos L.hb_lt

/-- Length $l_1 = b > 0$ of the first subinterval $(0, b)$. -/
@[expose]
def l₁ (L : JumpSturmLiouville) : ℝ := L.b

theorem l₁_def (L : JumpSturmLiouville) : L.l₁ = L.b := rfl

@[simp, grind =]
theorem l₁_apply (L : JumpSturmLiouville) : L.l₁ = L.b := rfl

/-- Positivity $0 < l_1$. -/
theorem hl₁_pos (L : JumpSturmLiouville) : 0 < L.l₁ := L.hb_pos

/-- Length $l_2 = T - b > 0$ of the second subinterval $(b, T)$. -/
@[expose]
def l₂ (L : JumpSturmLiouville) : ℝ := L.T - L.b

theorem l₂_def (L : JumpSturmLiouville) : L.l₂ = L.T - L.b := rfl

@[simp, grind =]
theorem l₂_apply (L : JumpSturmLiouville) : L.l₂ = L.T - L.b := rfl

/-- Positivity $0 < l_2$. -/
theorem hl₂_pos (L : JumpSturmLiouville) : 0 < L.l₂ := sub_pos.mpr L.hb_lt

/-- Piecewise constant complex weight $r(x) = a_1^2$ for $x < b$ and $r(x) = a_2^2$ for
$x \ge b$. -/
@[expose]
def weightR (L : JumpSturmLiouville) (x : ℝ) : ℂ :=
  if x < L.b then L.a₁ ^ 2 else L.a₂ ^ 2

theorem weightR_def (L : JumpSturmLiouville) (x : ℝ) :
    L.weightR x = if x < L.b then L.a₁ ^ 2 else L.a₂ ^ 2 := rfl

/-- Weight value $r(x) = a_1^2$ on $(0, b)$. -/
@[simp]
theorem weightR_of_lt (L : JumpSturmLiouville) {x : ℝ} (hx : x < L.b) :
    L.weightR x = L.a₁ ^ 2 := by simp [weightR_def, hx]

/-- Weight value $r(x) = a_2^2$ on $(b, T)$. -/
@[simp]
theorem weightR_of_gt (L : JumpSturmLiouville) {x : ℝ} (hx : L.b < x) :
    L.weightR x = L.a₂ ^ 2 := by simp [weightR_def, not_lt.mpr hx.le]

/-- Regularity coefficient $\omega_+ = d_1 a_2 + a_1 / d_1$ of `L`. -/
@[expose]
def omegaPlusL (L : JumpSturmLiouville) : ℂ := omegaPlus L.a₁ L.a₂ L.d₁

theorem omegaPlusL_def (L : JumpSturmLiouville) :
    L.omegaPlusL = omegaPlus L.a₁ L.a₂ L.d₁ := rfl

@[simp, grind =]
theorem omegaPlusL_apply (L : JumpSturmLiouville) :
    L.omegaPlusL = L.d₁ * L.a₂ + L.a₁ / L.d₁ := rfl

/-- Regularity coefficient $\omega_- = d_1 a_2 - a_1 / d_1$ of `L`. -/
@[expose]
def omegaMinusL (L : JumpSturmLiouville) : ℂ := omegaMinus L.a₁ L.a₂ L.d₁

theorem omegaMinusL_def (L : JumpSturmLiouville) :
    L.omegaMinusL = omegaMinus L.a₁ L.a₂ L.d₁ := rfl

@[simp, grind =]
theorem omegaMinusL_apply (L : JumpSturmLiouville) :
    L.omegaMinusL = L.d₁ * L.a₂ - L.a₁ / L.d₁ := rfl

/-- Left Robin boundary functional $U(y) = y'(0) - h y(0)$. -/
@[expose]
def boundaryU (L : JumpSturmLiouville) (y₀ y'₀ : ℂ) : ℂ := y'₀ - L.h * y₀

theorem boundaryU_def (L : JumpSturmLiouville) (y₀ y'₀ : ℂ) :
    L.boundaryU y₀ y'₀ = y'₀ - L.h * y₀ := rfl

@[simp, grind =]
theorem boundaryU_apply (L : JumpSturmLiouville) (y₀ y'₀ : ℂ) :
    L.boundaryU y₀ y'₀ = y'₀ - L.h * y₀ := rfl

/-- Right Robin boundary functional $V(y) = y'(T) + H y(T)$. -/
@[expose]
def boundaryV (L : JumpSturmLiouville) (yT y'T : ℂ) : ℂ := y'T + L.H * yT

theorem boundaryV_def (L : JumpSturmLiouville) (yT y'T : ℂ) :
    L.boundaryV yT y'T = y'T + L.H * yT := rfl

@[simp, grind =]
theorem boundaryV_apply (L : JumpSturmLiouville) (yT y'T : ℂ) :
    L.boundaryV yT y'T = y'T + L.H * yT := rfl

/-- Integrability of `L.q` on `[0, b]`. -/
theorem hq_int_left (L : JumpSturmLiouville) : IntervalIntegrable L.q volume 0 L.b := by
  refine L.hq_int.mono_set (uIcc_subset_uIcc_left ?_)
  rw [uIcc_of_le L.hT_pos.le]
  exact ⟨L.hb_pos.le, L.hb_lt.le⟩

/-- Integrability of `L.q` on `[b, T]`. -/
theorem hq_int_right (L : JumpSturmLiouville) : IntervalIntegrable L.q volume L.b L.T := by
  refine L.hq_int.mono_set (uIcc_subset_uIcc_right ?_)
  rw [uIcc_of_le L.hT_pos.le]
  exact ⟨L.hb_pos.le, L.hb_lt.le⟩

end JumpSturmLiouville

/-- Regularity hypothesis of Section 2: $a_k = r_k e^{i\varphi_k}$ with $r_k > 0$,
$0 \le \varphi_2 < \varphi_1 < \pi$, and $\omega_\pm = d_1 a_2 \pm a_1 / d_1 \neq 0$. -/
class IsRegularJumpSL (L : JumpSturmLiouville) : Prop where
  /-- Polar decomposition $a_k = r_k e^{i\varphi_k}$ with $r_k > 0$ and
  $0 \le \varphi_2 < \varphi_1 < \pi$. -/
  exists_polar : ∃ r₁ r₂ φ₁ φ₂ : ℝ,
    0 < r₁ ∧ 0 < r₂ ∧ 0 ≤ φ₂ ∧ φ₂ < φ₁ ∧ φ₁ < Real.pi ∧
    L.a₁ = (r₁ : ℂ) * Complex.exp (Complex.I * φ₁) ∧
    L.a₂ = (r₂ : ℂ) * Complex.exp (Complex.I * φ₂)
  /-- Non-vanishing of $\omega_+ = d_1 a_2 + a_1 / d_1$. -/
  omegaPlus_ne : L.omegaPlusL ≠ 0
  /-- Non-vanishing of $\omega_- = d_1 a_2 - a_1 / d_1$. -/
  omegaMinus_ne : L.omegaMinusL ≠ 0

/-! ### Part 2: Carathéodory ODE Solutions, Jump Conditions, and Eigenfunctions -/

/-- Carathéodory / $W^{2,1}$ solution `(y, y')` of $-y'' + q(x) y = \lambda a^2 y$ on a compact
interval $[c, d]$ in integral form. -/
@[expose]
def IsIntervalODESol (q : ℝ → ℂ) (a lam : ℂ) (c d : ℝ) (y y' : ℝ → ℂ) : Prop :=
  ContinuousOn y (Icc c d) ∧
    ContinuousOn y' (Icc c d) ∧
    (∀ x ∈ Icc c d, HasDerivWithinAt y (y' x) (Icc c d) x) ∧
    (∀ x ∈ Icc c d, y' x - y' c = ∫ t in c..x, (q t - lam * a ^ 2) * y t)

/-- Piecewise-interval solution `(y₁, y₁')` on `[0, b]` and `(y₂, y₂')` on `[b, T]` of Eq. (1.1)
satisfying the repaired interior jump conditions (1.3):
$y_2(b) = d_1 y_1(b)$ and $y_2'(b) = y_1'(b) / d_1 + d_2 y_1(b)$. -/
@[expose]
def IsJumpODESol (L : JumpSturmLiouville) (lam : ℂ) (y₁ y₁' y₂ y₂' : ℝ → ℂ) : Prop :=
  IsIntervalODESol L.q L.a₁ lam 0 L.b y₁ y₁' ∧
    IsIntervalODESol L.q L.a₂ lam L.b L.T y₂ y₂' ∧
    y₂ L.b = L.d₁ * y₁ L.b ∧
    y₂' L.b = y₁' L.b / L.d₁ + L.d₂ * y₁ L.b

/-- Eigenfunction predicate for `L` at spectral parameter `lam`: a nontrivial solution of Eq. (1.1)
and jump conditions (1.3) satisfying the Robin boundary conditions $U(y) = 0$ and $V(y) = 0$. -/
@[expose]
def IsEigenfunction (L : JumpSturmLiouville) (lam : ℂ) (y₁ y₁' y₂ y₂' : ℝ → ℂ) : Prop :=
  IsJumpODESol L lam y₁ y₁' y₂ y₂' ∧
    L.boundaryU (y₁ 0) (y₁' 0) = 0 ∧
    L.boundaryV (y₂ L.T) (y₂' L.T) = 0 ∧
    (∃ x ∈ Icc 0 L.b, y₁ x ≠ 0)

/-! ### Part 3: Wronskian Identities, Lagrange Formula, and Jump Invariance -/

/-- Wronskian $\langle y, z \rangle(x) = y(x) z'(x) - y'(x) z(x)$. -/
@[expose]
def wronskian (y y' z z' : ℝ → ℂ) (x : ℝ) : ℂ :=
  y x * z' x - y' x * z x

theorem wronskian_def (y y' z z' : ℝ → ℂ) (x : ℝ) :
    wronskian y y' z z' x = y x * z' x - y' x * z x := rfl

@[simp, grind =]
theorem wronskian_apply (y y' z z' : ℝ → ℂ) (x : ℝ) :
    wronskian y y' z z' x = y x * z' x - y' x * z x := rfl

/-- Skew-symmetry $\langle z, y \rangle(x) = -\langle y, z \rangle(x)$. -/
theorem wronskian_comm (y y' z z' : ℝ → ℂ) (x : ℝ) :
    wronskian z z' y y' x = -wronskian y y' z z' x := by
  simp only [wronskian_apply]; ring

/-- Self-Wronskian $\langle y, y \rangle(x) = 0$. -/
theorem wronskian_self (y y' : ℝ → ℂ) (x : ℝ) :
    wronskian y y' y y' x = 0 := by
  simp only [wronskian_apply]; ring

/-- Jump invariance of the Wronskian across $b$: if `(y₁, y₁', y₂, y₂')` and `(z₁, z₁', z₂, z₂')`
satisfy $y_2(b) = d_1 y_1(b)$, $y_2'(b) = y_1'(b)/d_1 + d_2 y_1(b)$, and similarly for $z$, with
$d_1 \neq 0$, then $\langle y_2, z_2 \rangle(b) = \langle y_1, z_1 \rangle(b)$. -/
theorem wronskian_jump_eq {d₁ d₂ : ℂ} (hd₁ : d₁ ≠ 0)
    {y₁ y₁' y₂ y₂' z₁ z₁' z₂ z₂' : ℝ → ℂ} {b : ℝ}
    (hy : y₂ b = d₁ * y₁ b ∧ y₂' b = y₁' b / d₁ + d₂ * y₁ b)
    (hz : z₂ b = d₁ * z₁ b ∧ z₂' b = z₁' b / d₁ + d₂ * z₁ b) :
    wronskian y₂ y₂' z₂ z₂' b = wronskian y₁ y₁' z₁ z₁' b := by
  simp only [wronskian_apply, hy.1, hy.2, hz.1, hz.2]
  field_simp [hd₁]
  ring

/-- Counterexample for Eq. (1.3): under the literal printed jump formula
$y_2'(b) = y_1(b)/d_1 + d_2 y_1(b)$ (missing prime on $y_1(b)/d_1$), the Wronskian at $b+0$
vanishes identically for every pair of functions, contradicting Wronskian invariance across $b$. -/
theorem counterexample_literal_jump_wronskian_zero {d₁ d₂ : ℂ}
    {y₁ y₂ y₂' z₁ z₂ z₂' : ℝ → ℂ} {b : ℝ}
    (hy : y₂ b = d₁ * y₁ b ∧ y₂' b = y₁ b / d₁ + d₂ * y₁ b)
    (hz : z₂ b = d₁ * z₁ b ∧ z₂' b = z₁ b / d₁ + d₂ * z₁ b) :
    wronskian y₂ y₂' z₂ z₂' b = 0 := by
  simp only [wronskian_apply, hy.1, hy.2, hz.1, hz.2]
  ring

private lemma continuousOn_uIcc_of_Icc {c x : ℝ} (hcx : c ≤ x) {g : ℝ → ℂ}
    (hg : ContinuousOn g (Icc c x)) : ContinuousOn g (uIcc c x) := by
  rwa [uIcc_of_le hcx]

private lemma intervalIntegral_prim_mul_deriv {c x : ℝ} (hcx : c ≤ x)
    {f v v' : ℝ → ℂ} (hf : IntervalIntegrable f volume c x)
    (hv_cont : ContinuousOn v (Icc c x))
    (hv_deriv : ∀ s ∈ Icc c x, HasDerivWithinAt v (v' s) (Icc c x) s)
    (hv'_cont : ContinuousOn v' (Icc c x)) :
    (∫ s in c..x, (∫ t in c..s, f t) * v' s) =
      (∫ t in c..x, f t) * v x - ∫ t in c..x, f t * v t := by
  have hv'_int : IntervalIntegrable v' volume c x :=
    (continuousOn_uIcc_of_Icc hcx hv'_cont).intervalIntegrable
  have hf_Ioc : IntegrableOn f (Ioc c x) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hcx).mp hf
  have hv'_Ioc : IntegrableOn v' (Ioc c x) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hcx).mp hv'_int
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_snd measurable_fst
  let g : ℝ → ℝ → ℂ := fun s t ↦ S.indicator (fun p : ℝ × ℝ ↦ v' p.1 * f p.2) (s, t)
  have hg_int : Integrable (Function.uncurry g)
      ((volume.restrict (Ioc c x)).prod (volume.restrict (Ioc c x))) :=
    (hv'_Ioc.mul_prod hf_Ioc).indicator hS_meas
  have h_lhs : (∫ s in c..x, (∫ t in c..s, f t) * v' s) =
      ∫ s in Ioc c x, ∫ t in Ioc c x, g s t := by
    rw [intervalIntegral.integral_of_le hcx]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [intervalIntegral.integral_of_le hs.1.le, ← integral_mul_const]
    have hind_eq : (∫ t in Ioc c s, f t * v' s) =
        ∫ t in Ioc c x, (Ioc c s).indicator (fun t ↦ f t * v' s) t := by
      rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (Ioc_subset_Ioc_right hs.2)]
    rw [hind_eq]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    by_cases hts : t ≤ s
    · have hst : (s, t) ∈ S := hts
      have htcs : t ∈ Ioc c s := ⟨ht.1, hts⟩
      simp [g, hst, htcs, mul_comm]
    · have hst : (s, t) ∉ S := hts
      have htcs : t ∉ Ioc c s := fun h ↦ hts h.2
      simp [g, hst, htcs]
  have h_rhs : (∫ t in Ioc c x, ∫ s in Ioc c x, g s t) =
      ∫ t in Ioc c x, f t * (v x - v t) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have hinner' : (∫ s in Ioc c x, g s t) =
        ∫ s in Ioc c x, (Icc t x).indicator (fun s ↦ f t * v' s) s := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      by_cases hts : t ≤ s
      · have hst : (s, t) ∈ S := hts
        have hstx : s ∈ Icc t x := ⟨hts, hs.2⟩
        simp [g, hst, hstx, mul_comm]
      · have hst : (s, t) ∉ S := hts
        have hstx : s ∉ Icc t x := fun h ↦ hts h.1
        simp [g, hst, hstx]
    rw [hinner', integral_indicator measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.mpr (show Icc t x ⊆ Ioc c x from fun _ hs ↦ ⟨ht.1.trans_le hs.1, hs.2⟩),
      integral_Icc_eq_integral_Ioc, integral_const_mul]
    congr 1
    rw [← intervalIntegral.integral_of_le ht.2]
    have hsub : Icc t x ⊆ Icc c x := Icc_subset_Icc ht.1.le le_rfl
    exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.2
      (hv_cont.mono hsub)
      (fun s hs ↦ ((hv_deriv s (hsub ⟨hs.1.le, hs.2.le⟩)).mono hsub).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Icc_mem_nhdsGT hs.2) (Icc_subset_Icc hs.1.le le_rfl)))
      (hv'_int.mono_set (uIcc_subset_uIcc_right (by
        rw [uIcc_of_le hcx]; exact ⟨ht.1.le, ht.2⟩)))
  rw [h_lhs, MeasureTheory.integral_integral_swap hg_int, h_rhs,
    ← intervalIntegral.integral_of_le hcx]
  have hfv_int : IntervalIntegrable (fun t ↦ f t * v t) volume c x :=
    hf.mul_continuousOn (continuousOn_uIcc_of_Icc hcx hv_cont)
  have hfc_int : IntervalIntegrable (fun t ↦ f t * v x) volume c x :=
    hf.mul_const (v x)
  have hsub_fn : (fun t ↦ f t * (v x - v t)) = fun t ↦ f t * v x - f t * v t := by
    ext t; ring
  rw [hsub_fn, intervalIntegral.integral_sub hfc_int hfv_int, intervalIntegral.integral_mul_const]

/-- Integration by parts for Carathéodory second-order solutions on `[c, x]`: if
$u'(s) = u'(c) + \int_c^s f(t)\,dt$ and $v'(s)$ is continuous with $v'(s) = \frac{d}{ds} v(s)$, then
$u'(x) v(x) - u'(c) v(c) = \int_c^x (u'(s) v'(s) + f(s) v(s))\,ds$. -/
theorem intervalIntegral_deriv_mul_add_rhs_mul {c x : ℝ} (hcx : c ≤ x)
    {u' f v v' : ℝ → ℂ} (hf : IntervalIntegrable f volume c x)
    (hu'_eq : ∀ s ∈ Icc c x, u' s - u' c = ∫ t in c..s, f t)
    (hv_cont : ContinuousOn v (Icc c x))
    (hv_deriv : ∀ s ∈ Icc c x, HasDerivWithinAt v (v' s) (Icc c x) s)
    (hv'_cont : ContinuousOn v' (Icc c x)) :
    u' x * v x - u' c * v c = ∫ s in c..x, (u' s * v' s + f s * v s) := by
  have hv'_int : IntervalIntegrable v' volume c x :=
    (continuousOn_uIcc_of_Icc hcx hv'_cont).intervalIntegrable
  have hprim_uIcc : ContinuousOn (fun s ↦ ∫ t in c..s, f t) (uIcc c x) :=
    intervalIntegral.continuousOn_primitive_interval' hf left_mem_uIcc
  have hprim_Icc : ContinuousOn (fun s ↦ ∫ t in c..s, f t) (Icc c x) := by
    rwa [← uIcc_of_le hcx]
  have hu'_int : IntervalIntegrable u' volume c x := by
    have hprim : ContinuousOn (fun s ↦ u' c + ∫ t in c..s, f t) (Icc c x) :=
      continuousOn_const.add hprim_Icc
    exact (continuousOn_uIcc_of_Icc hcx (hprim.congr fun s hs ↦ by
      linear_combination hu'_eq s hs)).intervalIntegrable
  have h1 : (∫ s in c..x, u' s * v' s) =
      u' c * (v x - v c) + ∫ s in c..x, (∫ t in c..s, f t) * v' s := by
    have heq : EqOn (fun s ↦ u' s * v' s)
        (fun s ↦ u' c * v' s + (∫ t in c..s, f t) * v' s) (uIcc c x) := by
      intro s hs
      rw [uIcc_of_le hcx] at hs
      have hus : u' s = u' c + ∫ t in c..s, f t := by linear_combination hu'_eq s hs
      dsimp only
      rw [hus]; ring
    rw [intervalIntegral.integral_congr heq,
      intervalIntegral.integral_add (hv'_int.const_mul _) (hv'_int.continuousOn_mul hprim_uIcc),
      intervalIntegral.integral_const_mul]
    congr 2
    exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hcx hv_cont
      (fun s hs ↦ (hv_deriv s ⟨hs.1.le, hs.2.le⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Icc_mem_nhdsGT hs.2) (Icc_subset_Icc hs.1.le le_rfl)))
      hv'_int
  have h2 := intervalIntegral_prim_mul_deriv hcx hf hv_cont hv_deriv hv'_cont
  have hfv_int : IntervalIntegrable (fun s ↦ f s * v s) volume c x :=
    hf.mul_continuousOn (continuousOn_uIcc_of_Icc hcx hv_cont)
  rw [intervalIntegral.integral_add
    (hu'_int.mul_continuousOn (continuousOn_uIcc_of_Icc hcx hv'_cont)) hfv_int, h1, h2]
  have hux : u' x = u' c + ∫ t in c..x, f t := by
    linear_combination hu'_eq x (right_mem_Icc.mpr hcx)
  rw [hux]
  ring

/-- Lagrange Wronskian identity on `[c, x]`: for solutions `(y, y')` at spectral parameter `lam`
and `(z, z')` at spectral parameter `mu` of $-w'' + q(t) w = \zeta a^2 w$,
$\langle y, z \rangle(x) - \langle y, z \rangle(c) = (\lambda - \mu) a^2 \int_c^x y(t) z(t)\,dt$. -/
theorem wronskian_lagrange_on_Icc {q : ℝ → ℂ} {a lam mu : ℂ} {c d x : ℝ}
    {y y' z z' : ℝ → ℂ} (hq : IntervalIntegrable q volume c d)
    (hy : IsIntervalODESol q a lam c d y y')
    (hz : IsIntervalODESol q a mu c d z z')
    (hx : x ∈ Icc c d) :
    wronskian y y' z z' x - wronskian y y' z z' c =
      (lam - mu) * a ^ 2 * ∫ t in c..x, y t * z t := by
  have hsub : Icc c x ⊆ Icc c d := Icc_subset_Icc le_rfl hx.2
  have huIcc : uIcc c x ⊆ uIcc c d := by
    rw [uIcc_of_le hx.1, uIcc_of_le (hx.1.trans hx.2)]
    exact hsub
  have hq_cx : IntervalIntegrable q volume c x := hq.mono_set huIcc
  have hy_cont_cx : ContinuousOn y (uIcc c x) := continuousOn_uIcc_of_Icc hx.1 (hy.1.mono hsub)
  have hz_cont_cx : ContinuousOn z (uIcc c x) := continuousOn_uIcc_of_Icc hx.1 (hz.1.mono hsub)
  have hf_int : IntervalIntegrable (fun t ↦ (q t - lam * a ^ 2) * y t) volume c x :=
    (hq_cx.sub intervalIntegrable_const).mul_continuousOn hy_cont_cx
  have hg_int : IntervalIntegrable (fun t ↦ (q t - mu * a ^ 2) * z t) volume c x :=
    (hq_cx.sub intervalIntegrable_const).mul_continuousOn hz_cont_cx
  have h1 := intervalIntegral_deriv_mul_add_rhs_mul hx.1 hg_int
    (fun s hs ↦ hz.2.2.2 s (hsub hs)) (hy.1.mono hsub)
    (fun s hs ↦ (hy.2.2.1 s (hsub hs)).mono hsub) (hy.2.1.mono hsub)
  have h2 := intervalIntegral_deriv_mul_add_rhs_mul hx.1 hf_int
    (fun s hs ↦ hy.2.2.2 s (hsub hs)) (hz.1.mono hsub)
    (fun s hs ↦ (hz.2.2.1 s (hsub hs)).mono hsub) (hz.2.1.mono hsub)
  have hy'z'_int : IntervalIntegrable (fun s ↦ y' s * z' s) volume c x :=
    (continuousOn_uIcc_of_Icc hx.1 (hy.2.1.mono hsub)).intervalIntegrable.mul_continuousOn
      (continuousOn_uIcc_of_Icc hx.1 (hz.2.1.mono hsub))
  have h3 : (∫ s in c..x, (z' s * y' s + (q s - mu * a ^ 2) * z s * y s)) -
      (∫ s in c..x, (y' s * z' s + (q s - lam * a ^ 2) * y s * z s)) =
      (lam - mu) * a ^ 2 * ∫ t in c..x, y t * z t := by
    rw [intervalIntegral.integral_add (by simpa [mul_comm] using hy'z'_int)
        (hg_int.mul_continuousOn hy_cont_cx),
      intervalIntegral.integral_add hy'z'_int (hf_int.mul_continuousOn hz_cont_cx),
      ← intervalIntegral.integral_const_mul]
    have hcomm : (∫ s in c..x, z' s * y' s) = ∫ s in c..x, y' s * z' s :=
      intervalIntegral.integral_congr fun s _ ↦ mul_comm _ _
    rw [hcomm, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (hg_int.mul_continuousOn hy_cont_cx)
        (hf_int.mul_continuousOn hz_cont_cx)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  simp only [wronskian_apply]
  linear_combination h1 - h2 + h3

/-- Wronskian constancy on `[c, d]` for two solutions `(y, y')` and `(z, z')` at the same spectral
parameter `lam`. -/
theorem wronskian_const_on_Icc {q : ℝ → ℂ} {a lam : ℂ} {c d x : ℝ}
    {y y' z z' : ℝ → ℂ} (hq : IntervalIntegrable q volume c d)
    (hy : IsIntervalODESol q a lam c d y y')
    (hz : IsIntervalODESol q a lam c d z z')
    (hx : x ∈ Icc c d) :
    wronskian y y' z z' x = wronskian y y' z z' c := by
  have h := wronskian_lagrange_on_Icc hq hy hz hx
  simp only [sub_self, zero_mul] at h
  exact sub_eq_zero.mp h

/-! ### Part 4: Zero-Potential Benchmark Operators -/

/-- Zero-potential Sturm–Liouville operator with $T = 2$, $b = 1$, $q \equiv 0$, $a_1 = 2 i$,
$a_2 = 1$, $h = 0$, $H = 0$, $d_1 = 1$, $d_2 = 0$. -/
@[expose]
def zeroPotentialJumpSL : JumpSturmLiouville where
  T := 2
  b := 1
  q := fun _ ↦ 0
  a₁ := 2 * Complex.I
  a₂ := 1
  h := 0
  H := 0
  d₁ := 1
  d₂ := 0
  hb_pos := zero_lt_one
  hb_lt := one_lt_two
  hq_int := intervalIntegrable_const
  ha₁_ne := mul_ne_zero two_ne_zero Complex.I_ne_zero
  ha₂_ne := one_ne_zero
  hd₁_ne := one_ne_zero
  hd₁_arg := hasUpperHalfArg_one

@[simp] theorem zeroPotentialJumpSL_T : zeroPotentialJumpSL.T = 2 := rfl
@[simp] theorem zeroPotentialJumpSL_b : zeroPotentialJumpSL.b = 1 := rfl
@[simp] theorem zeroPotentialJumpSL_q (x : ℝ) : zeroPotentialJumpSL.q x = 0 := rfl
@[simp] theorem zeroPotentialJumpSL_a₁ : zeroPotentialJumpSL.a₁ = 2 * Complex.I := rfl
@[simp] theorem zeroPotentialJumpSL_a₂ : zeroPotentialJumpSL.a₂ = 1 := rfl
@[simp] theorem zeroPotentialJumpSL_h : zeroPotentialJumpSL.h = 0 := rfl
@[simp] theorem zeroPotentialJumpSL_H : zeroPotentialJumpSL.H = 0 := rfl
@[simp] theorem zeroPotentialJumpSL_d₁ : zeroPotentialJumpSL.d₁ = 1 := rfl
@[simp] theorem zeroPotentialJumpSL_d₂ : zeroPotentialJumpSL.d₂ = 0 := rfl

/-- Shifted-Robin zero-potential Sturm–Liouville operator with $T = 2$, $b = 1$, $q \equiv 0$,
$a_1 = 2 i$, $a_2 = 1$, $h = 1$, $H = 1$, $d_1 = 1$, $d_2 = 0$ (same $b, a_1, a_2, d_1$ as
`zeroPotentialJumpSL`, distinct boundary conditions). -/
@[expose]
def shiftedRobinJumpSL : JumpSturmLiouville where
  T := 2
  b := 1
  q := fun _ ↦ 0
  a₁ := 2 * Complex.I
  a₂ := 1
  h := 1
  H := 1
  d₁ := 1
  d₂ := 0
  hb_pos := zero_lt_one
  hb_lt := one_lt_two
  hq_int := intervalIntegrable_const
  ha₁_ne := mul_ne_zero two_ne_zero Complex.I_ne_zero
  ha₂_ne := one_ne_zero
  hd₁_ne := one_ne_zero
  hd₁_arg := hasUpperHalfArg_one

/-- `zeroPotentialJumpSL` satisfies `IsRegularJumpSL` with $r_1 = 2, r_2 = 1, \varphi_1 = \pi/2,
\varphi_2 = 0$, $\omega_+ = 1 + 2i \neq 0$, and $\omega_- = 1 - 2i \neq 0$. -/
scoped instance instIsRegularZeroPotentialJumpSL : IsRegularJumpSL zeroPotentialJumpSL where
  exists_polar := by
    refine ⟨2, 1, Real.pi / 2, 0, two_pos, zero_lt_one, le_rfl,
      Real.pi_div_two_pos, by linarith [Real.pi_pos], ?_, ?_⟩
    · simp only [zeroPotentialJumpSL, Complex.ofReal_ofNat, Complex.ofReal_div,
        mul_comm Complex.I, Complex.exp_pi_div_two_mul_I]
    · simp [zeroPotentialJumpSL]
  omegaPlus_ne := by
    intro h
    have him := congr_arg Complex.im h
    simp [zeroPotentialJumpSL] at him
  omegaMinus_ne := by
    intro h
    have him := congr_arg Complex.im h
    simp [zeroPotentialJumpSL] at him

/-- `shiftedRobinJumpSL` also satisfies `IsRegularJumpSL`. -/
scoped instance instIsRegularShiftedRobinJumpSL : IsRegularJumpSL shiftedRobinJumpSL where
  exists_polar := instIsRegularZeroPotentialJumpSL.exists_polar
  omegaPlus_ne := instIsRegularZeroPotentialJumpSL.omegaPlus_ne
  omegaMinus_ne := instIsRegularZeroPotentialJumpSL.omegaMinus_ne

end Papers.arxiv_2402_05697
