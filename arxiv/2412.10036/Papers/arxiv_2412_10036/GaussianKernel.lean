module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Manoj Kumar Yadav, Chirala Satyanarayana, A. Sreedhar, "Comparative study on higher order compact
RBF-FD formulas with Gaussian and Multiquadric radial functions", arXiv:2412.10036 (v1),
https://arxiv.org/abs/2412.10036v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaussian Radial Basis Function Kernels, Derivatives, and Stencil Taylor Expansions

This module defines the genuine 1D and 2D Gaussian radial basis functions
$\phi(x, y) = \exp(-\varepsilon^2 \|x - y\|_2^2)$ and proves exact analytic derivative formulas
needed for Sections 2–5 RBF-HFD collocation systems:

1. **1D Gaussian RBF**: $\phi_{1\mathrm{D}}(\varepsilon, x, y) = \exp(-\varepsilon^2 (x - y)^2)$,
   with exact first, mixed, second, and fourth derivatives matching the block matrices of
   Sections 2–4.
2. **2D Gaussian RBF**:
   $\phi_{2\mathrm{D}}(\varepsilon, p, q) = \exp(-\varepsilon^2 ((p_1 - q_1)^2 + (p_2 - q_2)^2))$,
   with exact 2D Laplacian $\Delta \phi_{2\mathrm{D}}$ and biharmonic $\Delta^2 \phi_{2\mathrm{D}}$
   matching Section 5.
3. **1D smooth Taylor expansions**: exact `=O[𝓝 0]` Taylor expansions of shifted function
   values $u(x_0 + c h)$ and derivatives $u'(x_0 + c h)$, $u''(x_0 + c h)$, powering rigorous local
   truncation error theorems for all compact RBF-FD and compact FD schemes.

## Main declarations

* `Papers.arxiv_2412_10036.gaussian1D`: 1D Gaussian RBF $\exp(-\varepsilon^2 (x - y)^2)$.
* `Papers.arxiv_2412_10036.deriv_gaussian1D_fst`,
  `Papers.arxiv_2412_10036.deriv_gaussian1D_snd`,
  `Papers.arxiv_2412_10036.deriv_fst_deriv_snd_gaussian1D`,
  `Papers.arxiv_2412_10036.iteratedDeriv_two_gaussian1D`,
  `Papers.arxiv_2412_10036.iteratedDeriv_four_gaussian1D`: exact analytic derivatives of
  the 1D Gaussian RBF.
* `Papers.arxiv_2412_10036.gaussian2D`,
  `Papers.arxiv_2412_10036.partialDeriv2D`,
  `Papers.arxiv_2412_10036.laplacian2D`,
  `Papers.arxiv_2412_10036.laplacian2D_gaussian2D`,
  `Papers.arxiv_2412_10036.biharmonic2D_gaussian2D`: 2D Gaussian RBF and its exact
  Laplacian and biharmonic operator evaluations.
* `Papers.arxiv_2412_10036.taylor_shift_1D_isBigO`,
  `Papers.arxiv_2412_10036.taylor_shift_deriv_1D_isBigO`,
  `Papers.arxiv_2412_10036.taylor_shift_deriv2_1D_isBigO`: 1D smooth shift Taylor
  expansions with explicit `O(h^N)` remainder.

## Source correspondence

`main.tex` (`arXiv:2412.10036v1`):
* Section 2 (`\label{sec2_RBF_HFD_method}`, lines 71–138): Gaussian RBF kernel
  $\phi(\|\mathbf{x} - \mathbf{y}\|_2) = e^{-\varepsilon^2 \|\mathbf{x} - \mathbf{y}\|_2^2}$ and
  operator-acted collocation blocks $\mathcal{L}^1 \Phi$, $\mathcal{L}^2 \Phi$,
  $\mathcal{L}^1 \mathcal{L}^2 \Phi$.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped Asymptotics

namespace Papers.arxiv_2412_10036

/-! ### 1. 1D Gaussian Radial Basis Function and Analytic Derivatives -/

/-- The 1D Gaussian radial basis function
$\phi(\varepsilon, x, y) = \exp(-\varepsilon^2 (x - y)^2)$. -/
noncomputable def gaussian1D (ε x y : ℝ) : ℝ :=
  Real.exp (-(ε ^ 2 * (x - y) ^ 2))

theorem gaussian1D_def (ε x y : ℝ) :
    gaussian1D ε x y = Real.exp (-(ε ^ 2 * (x - y) ^ 2)) := rfl

@[simp] theorem gaussian1D_self (ε x : ℝ) : gaussian1D ε x x = 1 := by
  simp [gaussian1D]

theorem gaussian1D_symm (ε x y : ℝ) : gaussian1D ε x y = gaussian1D ε y x := by
  unfold gaussian1D
  congr 1
  ring

theorem gaussian1D_grid (ε x₀ h : ℝ) (i j : ℤ) :
    gaussian1D ε (x₀ + i * h) (x₀ + j * h) =
      Real.exp (-(((i - j : ℤ) : ℝ) ^ 2 * (ε ^ 2 * h ^ 2))) := by
  unfold gaussian1D
  congr 1
  push_cast
  ring

/-- Exact first derivative of `x ↦ gaussian1D ε x y`:
$\partial_x \phi(\varepsilon, x, y) = -2 \varepsilon^2 (x - y) \phi(\varepsilon, x, y)$. -/
theorem hasDerivAt_gaussian1D_fst (ε x y : ℝ) :
    HasDerivAt (fun x' ↦ gaussian1D ε x' y)
      (-2 * ε ^ 2 * (x - y) * gaussian1D ε x y) x := by
  have h1 : HasDerivAt (fun x' : ℝ ↦ x' - y) 1 x := (hasDerivAt_id x).sub_const y
  have h2 : HasDerivAt (fun x' : ℝ ↦ (x' - y) ^ 2) (2 * (x - y) ^ 1 * 1) x := h1.pow 2
  have h3 : HasDerivAt (fun x' : ℝ ↦ -(ε ^ 2 * (x' - y) ^ 2))
      (-(ε ^ 2 * (2 * (x - y) ^ 1 * 1))) x := (h2.const_mul (ε ^ 2)).neg
  have h4 := h3.exp
  have hval : Real.exp (-(ε ^ 2 * (x - y) ^ 2)) * -(ε ^ 2 * (2 * (x - y) ^ 1 * 1)) =
      -2 * ε ^ 2 * (x - y) * gaussian1D ε x y := by unfold gaussian1D; ring
  rw [hval] at h4
  exact h4

theorem deriv_gaussian1D_fst (ε x y : ℝ) :
    deriv (fun x' ↦ gaussian1D ε x' y) x = -2 * ε ^ 2 * (x - y) * gaussian1D ε x y :=
  (hasDerivAt_gaussian1D_fst ε x y).deriv

/-- Exact first derivative with respect to the center `y ↦ gaussian1D ε x y`:
$\partial_y \phi(\varepsilon, x, y) = 2 \varepsilon^2 (x - y) \phi(\varepsilon, x, y)$. -/
theorem hasDerivAt_gaussian1D_snd (ε x y : ℝ) :
    HasDerivAt (fun y' ↦ gaussian1D ε x y')
      (2 * ε ^ 2 * (x - y) * gaussian1D ε x y) y := by
  have h1 : HasDerivAt (fun y' : ℝ ↦ x - y') (0 - 1) y :=
    (hasDerivAt_const y x).sub (hasDerivAt_id y)
  have h2 : HasDerivAt (fun y' : ℝ ↦ (x - y') ^ 2) (2 * (x - y) ^ 1 * (0 - 1)) y := h1.pow 2
  have h3 : HasDerivAt (fun y' : ℝ ↦ -(ε ^ 2 * (x - y') ^ 2))
      (-(ε ^ 2 * (2 * (x - y) ^ 1 * (0 - 1)))) y := (h2.const_mul (ε ^ 2)).neg
  have h4 := h3.exp
  have hval : Real.exp (-(ε ^ 2 * (x - y) ^ 2)) * -(ε ^ 2 * (2 * (x - y) ^ 1 * (0 - 1))) =
      2 * ε ^ 2 * (x - y) * gaussian1D ε x y := by unfold gaussian1D; ring
  rw [hval] at h4
  exact h4

theorem deriv_gaussian1D_snd (ε x y : ℝ) :
    deriv (fun y' ↦ gaussian1D ε x y') y = 2 * ε ^ 2 * (x - y) * gaussian1D ε x y :=
  (hasDerivAt_gaussian1D_snd ε x y).deriv

/-- Exact mixed derivative $\partial_x \partial_y \phi(\varepsilon, x, y) =
(2 \varepsilon^2 - 4 \varepsilon^4 (x - y)^2) \phi(\varepsilon, x, y)$. -/
theorem hasDerivAt_deriv_snd_gaussian1D (ε x y : ℝ) :
    HasDerivAt (fun x' ↦ deriv (fun y' ↦ gaussian1D ε x' y') y)
      ((2 * ε ^ 2 - 4 * ε ^ 4 * (x - y) ^ 2) * gaussian1D ε x y) x := by
  have heq : (fun x' ↦ deriv (fun y' ↦ gaussian1D ε x' y') y) =
      fun x' ↦ 2 * ε ^ 2 * (x' - y) * gaussian1D ε x' y := by
    ext x'; exact deriv_gaussian1D_snd ε x' y
  rw [heq]
  have h1 : HasDerivAt (fun x' : ℝ ↦ 2 * ε ^ 2 * (x' - y)) (2 * ε ^ 2 * 1) x :=
    ((hasDerivAt_id x).sub_const y).const_mul (2 * ε ^ 2)
  have h2 := hasDerivAt_gaussian1D_fst ε x y
  convert h1.mul h2 using 1
  ring

theorem deriv_fst_deriv_snd_gaussian1D (ε x y : ℝ) :
    deriv (fun x' ↦ deriv (fun y' ↦ gaussian1D ε x' y') y) x =
      (2 * ε ^ 2 - 4 * ε ^ 4 * (x - y) ^ 2) * gaussian1D ε x y :=
  (hasDerivAt_deriv_snd_gaussian1D ε x y).deriv

/-- Exact second derivative $\partial_x^2 \phi(\varepsilon, x, y) =
(-2 \varepsilon^2 + 4 \varepsilon^4 (x - y)^2) \phi(\varepsilon, x, y)$. -/
theorem hasDerivAt_deriv_gaussian1D_fst (ε x y : ℝ) :
    HasDerivAt (fun x' ↦ deriv (fun z ↦ gaussian1D ε z y) x')
      ((-2 * ε ^ 2 + 4 * ε ^ 4 * (x - y) ^ 2) * gaussian1D ε x y) x := by
  have heq : (fun x' ↦ deriv (fun z ↦ gaussian1D ε z y) x') =
      fun x' ↦ (-2 * ε ^ 2) * (x' - y) * gaussian1D ε x' y := by
    ext x'; exact deriv_gaussian1D_fst ε x' y
  rw [heq]
  have h1 : HasDerivAt (fun x' : ℝ ↦ (-2 * ε ^ 2) * (x' - y)) ((-2 * ε ^ 2) * 1) x :=
    ((hasDerivAt_id x).sub_const y).const_mul (-2 * ε ^ 2)
  have h2 := hasDerivAt_gaussian1D_fst ε x y
  convert h1.mul h2 using 1
  ring

theorem iteratedDeriv_two_gaussian1D (ε x y : ℝ) :
    iteratedDeriv 2 (fun x' ↦ gaussian1D ε x' y) x =
      (-2 * ε ^ 2 + 4 * ε ^ 4 * (x - y) ^ 2) * gaussian1D ε x y := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_gaussian1D_fst ε x y).deriv

/-- Exact third derivative $\partial_x^3 \phi(\varepsilon, x, y) =
(12 \varepsilon^4 (x - y) - 8 \varepsilon^6 (x - y)^3) \phi(\varepsilon, x, y)$. -/
theorem iteratedDeriv_three_gaussian1D (ε x y : ℝ) :
    iteratedDeriv 3 (fun x' ↦ gaussian1D ε x' y) x =
      (12 * ε ^ 4 * (x - y) - 8 * ε ^ 6 * (x - y) ^ 3) * gaussian1D ε x y := by
  rw [iteratedDeriv_succ]
  have heq : iteratedDeriv 2 (fun z ↦ gaussian1D ε z y) =
      fun x' ↦ (-2 * ε ^ 2 + 4 * ε ^ 4 * (x' - y) ^ 2) * gaussian1D ε x' y := by
    ext x'; exact iteratedDeriv_two_gaussian1D ε x' y
  rw [heq]
  have h1 : HasDerivAt (fun x' : ℝ ↦ -2 * ε ^ 2 + 4 * ε ^ 4 * (x' - y) ^ 2)
      (4 * ε ^ 4 * (2 * (x - y) ^ 1 * 1)) x := by
    have hp : HasDerivAt (fun x' : ℝ ↦ (x' - y) ^ 2) (2 * (x - y) ^ 1 * 1) x :=
      ((hasDerivAt_id x).sub_const y).pow 2
    exact (hp.const_mul (4 * ε ^ 4)).const_add (-2 * ε ^ 2)
  have h2 := hasDerivAt_gaussian1D_fst ε x y
  have h3 := (h1.mul h2).deriv
  change deriv (fun x' ↦ (-2 * ε ^ 2 + 4 * ε ^ 4 * (x' - y) ^ 2) * gaussian1D ε x' y) x = _ at h3
  rw [h3]
  ring

/-- Exact fourth derivative $\partial_x^4 \phi(\varepsilon, x, y) =
(12 \varepsilon^4 - 48 \varepsilon^6 (x - y)^2 + 16 \varepsilon^8 (x - y)^4)
\phi(\varepsilon, x, y)$. -/
theorem iteratedDeriv_four_gaussian1D (ε x y : ℝ) :
    iteratedDeriv 4 (fun x' ↦ gaussian1D ε x' y) x =
      (12 * ε ^ 4 - 48 * ε ^ 6 * (x - y) ^ 2 + 16 * ε ^ 8 * (x - y) ^ 4) *
        gaussian1D ε x y := by
  rw [iteratedDeriv_succ]
  have heq : iteratedDeriv 3 (fun z ↦ gaussian1D ε z y) =
      fun x' ↦ (12 * ε ^ 4 * (x' - y) - 8 * ε ^ 6 * (x' - y) ^ 3) * gaussian1D ε x' y := by
    ext x'; exact iteratedDeriv_three_gaussian1D ε x' y
  rw [heq]
  have h1 : HasDerivAt (fun x' : ℝ ↦ 12 * ε ^ 4 * (x' - y) - 8 * ε ^ 6 * (x' - y) ^ 3)
      (12 * ε ^ 4 * 1 - 8 * ε ^ 6 * (3 * (x - y) ^ 2 * 1)) x := by
    have ha : HasDerivAt (fun x' : ℝ ↦ 12 * ε ^ 4 * (x' - y)) (12 * ε ^ 4 * 1) x :=
      ((hasDerivAt_id x).sub_const y).const_mul (12 * ε ^ 4)
    have hb : HasDerivAt (fun x' : ℝ ↦ 8 * ε ^ 6 * (x' - y) ^ 3)
        (8 * ε ^ 6 * (3 * (x - y) ^ 2 * 1)) x :=
      (((hasDerivAt_id x).sub_const y).pow 3).const_mul (8 * ε ^ 6)
    exact ha.sub hb
  have h2 := hasDerivAt_gaussian1D_fst ε x y
  have h3 := (h1.mul h2).deriv
  change deriv (fun x' ↦ (12 * ε ^ 4 * (x' - y) - 8 * ε ^ 6 * (x' - y) ^ 3) *
    gaussian1D ε x' y) x = _ at h3
  rw [h3]
  ring

/-! ### 2. 2D Gaussian Radial Basis Function, Laplacian, and Biharmonic -/

/-- The 2D Gaussian radial basis function
$\phi(\varepsilon, (x, y), (x', y')) = \exp(-\varepsilon^2 ((x - x')^2 + (y - y')^2))$. -/
noncomputable def gaussian2D (ε : ℝ) (p q : ℝ × ℝ) : ℝ :=
  Real.exp (-(ε ^ 2 * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)))

theorem gaussian2D_def (ε : ℝ) (p q : ℝ × ℝ) :
    gaussian2D ε p q = Real.exp (-(ε ^ 2 * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2))) := rfl

theorem gaussian2D_eq_mul (ε : ℝ) (p q : ℝ × ℝ) :
    gaussian2D ε p q = gaussian1D ε p.1 q.1 * gaussian1D ε p.2 q.2 := by
  unfold gaussian2D gaussian1D
  rw [← Real.exp_add]
  congr 1
  ring

/-- The 2D partial derivative operator $\partial_x^m \partial_y^n u(x, y)$ defined via iterated
coordinatewise derivatives. -/
noncomputable def partialDeriv2D (m n : ℕ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  iteratedDeriv m (fun x ↦ iteratedDeriv n (fun y ↦ u (x, y)) p.2) p.1

theorem partialDeriv2D_def (m n : ℕ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialDeriv2D m n u p =
      iteratedDeriv m (fun x ↦ iteratedDeriv n (fun y ↦ u (x, y)) p.2) p.1 := rfl

/-- The 2D Laplacian operator $\Delta u(x, y) = \partial_x^2 u(x, y) + \partial_y^2 u(x, y)$. -/
noncomputable def laplacian2D (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialDeriv2D 2 0 u p + partialDeriv2D 0 2 u p

theorem laplacian2D_def (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    laplacian2D u p = partialDeriv2D 2 0 u p + partialDeriv2D 0 2 u p := rfl

/-- Exact 2D Laplacian of `p ↦ gaussian2D ε p q`:
$\Delta_p \phi(\varepsilon, p, q) = (-4 \varepsilon^2 + 4 \varepsilon^4 \|p - q\|_2^2)
\phi(\varepsilon, p, q)$. -/
theorem laplacian2D_gaussian2D (ε : ℝ) (p q : ℝ × ℝ) :
    laplacian2D (fun p' ↦ gaussian2D ε p' q) p =
      (-4 * ε ^ 2 + 4 * ε ^ 4 * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)) * gaussian2D ε p q := by
  unfold laplacian2D partialDeriv2D
  simp only [iteratedDeriv_zero]
  have hx : iteratedDeriv 2 (fun x ↦ gaussian2D ε (x, p.2) q) p.1 =
      ((-2 * ε ^ 2 + 4 * ε ^ 4 * (p.1 - q.1) ^ 2) * gaussian1D ε p.1 q.1) *
        gaussian1D ε p.2 q.2 := by
    have heq : (fun x ↦ gaussian2D ε (x, p.2) q) =
        fun x ↦ gaussian1D ε p.2 q.2 * gaussian1D ε x q.1 := by
      ext x; rw [gaussian2D_eq_mul]; ring
    rw [heq, iteratedDeriv_const_mul_field, iteratedDeriv_two_gaussian1D]
    ring
  have hy : iteratedDeriv 2 (fun y ↦ gaussian2D ε (p.1, y) q) p.2 =
      gaussian1D ε p.1 q.1 *
        ((-2 * ε ^ 2 + 4 * ε ^ 4 * (p.2 - q.2) ^ 2) * gaussian1D ε p.2 q.2) := by
    have heq : (fun y ↦ gaussian2D ε (p.1, y) q) =
        fun y ↦ gaussian1D ε p.1 q.1 * gaussian1D ε y q.2 := by
      ext y; rw [gaussian2D_eq_mul]
    rw [heq, iteratedDeriv_const_mul_field, iteratedDeriv_two_gaussian1D]
  rw [hx, hy, gaussian2D_eq_mul]
  ring

private theorem contDiff_gaussian1D_fst (ε a : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ gaussian1D ε x a) := by
  unfold gaussian1D
  exact Real.contDiff_exp.comp
    ((contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2)).neg)

/-- Exact 2D biharmonic $\Delta_p (\Delta_p \phi(\varepsilon, p, q))$ of the 2D Gaussian RBF:
$(32 \varepsilon^4 - 64 \varepsilon^6 r^2 + 16 \varepsilon^8 r^4) \phi(\varepsilon, p, q)$,
where $r^2 = (p_1 - q_1)^2 + (p_2 - q_2)^2$. -/
theorem biharmonic2D_gaussian2D (ε : ℝ) (p q : ℝ × ℝ) :
    laplacian2D (fun p' ↦ laplacian2D (fun p'' ↦ gaussian2D ε p'' q) p') p =
      (32 * ε ^ 4 - 64 * ε ^ 6 * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) +
        16 * ε ^ 8 * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) ^ 2) * gaussian2D ε p q := by
  have heq : (fun p' ↦ laplacian2D (fun p'' ↦ gaussian2D ε p'' q) p') =
      fun p' ↦
        (iteratedDeriv 2 (fun x ↦ gaussian1D ε x q.1) p'.1) * gaussian1D ε p'.2 q.2 +
        gaussian1D ε p'.1 q.1 * (iteratedDeriv 2 (fun y ↦ gaussian1D ε y q.2) p'.2) := by
    ext p'
    rw [laplacian2D_gaussian2D, iteratedDeriv_two_gaussian1D, iteratedDeriv_two_gaussian1D,
      gaussian2D_eq_mul]
    ring
  rw [heq]
  unfold laplacian2D partialDeriv2D
  simp only [iteratedDeriv_zero]
  have hcd_iter : ∀ (a : ℝ) (r : ℕ),
      ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv r (fun x ↦ gaussian1D ε x a)) :=
    fun a r ↦ by
      rw [iteratedDeriv_eq_iterate]
      exact (contDiff_gaussian1D_fst ε a).iterate_deriv r
  have hcomp_iter : ∀ (a b : ℕ) (f : ℝ → ℝ) (x : ℝ),
      iteratedDeriv a (iteratedDeriv b f) x = iteratedDeriv (a + b) f x := fun _ _ _ _ ↦ by
    simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]
  have hx : iteratedDeriv 2
      (fun x ↦ iteratedDeriv 2 (fun z ↦ gaussian1D ε z q.1) x * gaussian1D ε p.2 q.2 +
        gaussian1D ε x q.1 * iteratedDeriv 2 (fun z ↦ gaussian1D ε z q.2) p.2) p.1 =
      iteratedDeriv 4 (fun z ↦ gaussian1D ε z q.1) p.1 * gaussian1D ε p.2 q.2 +
        iteratedDeriv 2 (fun z ↦ gaussian1D ε z q.1) p.1 *
          iteratedDeriv 2 (fun z ↦ gaussian1D ε z q.2) p.2 := by
    have h1 : ContDiffAt ℝ 2
        (fun x ↦ iteratedDeriv 2 (fun z ↦ gaussian1D ε z q.1) x * gaussian1D ε p.2 q.2) p.1 :=
      (((hcd_iter q.1 2).mul contDiff_const).of_le (by simp)).contDiffAt
    have h2 : ContDiffAt ℝ 2
        (fun x ↦ gaussian1D ε x q.1 * iteratedDeriv 2 (fun z ↦ gaussian1D ε z q.2) p.2) p.1 :=
      (((contDiff_gaussian1D_fst ε q.1).mul contDiff_const).of_le (by simp)).contDiffAt
    have hadd := iteratedDeriv_add h1 h2
    change iteratedDeriv 2
      (fun x ↦ iteratedDeriv 2 (fun z ↦ gaussian1D ε z q.1) x * gaussian1D ε p.2 q.2 +
        gaussian1D ε x q.1 * iteratedDeriv 2 (fun z ↦ gaussian1D ε z q.2) p.2) p.1 =
      iteratedDeriv 2 (fun x ↦ iteratedDeriv 2 (fun z ↦ gaussian1D ε z q.1) x *
        gaussian1D ε p.2 q.2) p.1 +
      iteratedDeriv 2 (fun x ↦ gaussian1D ε x q.1 *
        iteratedDeriv 2 (fun z ↦ gaussian1D ε z q.2) p.2) p.1 at hadd
    rw [hadd]
    have ha : (fun x ↦ iteratedDeriv 2 (fun z ↦ gaussian1D ε z q.1) x * gaussian1D ε p.2 q.2) =
        fun x ↦ gaussian1D ε p.2 q.2 * iteratedDeriv 2 (fun z ↦ gaussian1D ε z q.1) x := by
      ext x; ring
    have hb : (fun x ↦ gaussian1D ε x q.1 * iteratedDeriv 2 (fun z ↦ gaussian1D ε z q.2) p.2) =
        fun x ↦ iteratedDeriv 2 (fun z ↦ gaussian1D ε z q.2) p.2 * gaussian1D ε x q.1 := by
      ext x; ring
    rw [ha, hb, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, hcomp_iter]
    ring
  have hy : iteratedDeriv 2
      (fun y ↦ iteratedDeriv 2 (fun z ↦ gaussian1D ε z q.1) p.1 * gaussian1D ε y q.2 +
        gaussian1D ε p.1 q.1 * iteratedDeriv 2 (fun z ↦ gaussian1D ε z q.2) y) p.2 =
      iteratedDeriv 2 (fun z ↦ gaussian1D ε z q.1) p.1 *
        iteratedDeriv 2 (fun z ↦ gaussian1D ε z q.2) p.2 +
        gaussian1D ε p.1 q.1 * iteratedDeriv 4 (fun z ↦ gaussian1D ε z q.2) p.2 := by
    have h1 : ContDiffAt ℝ 2
        (fun y ↦ iteratedDeriv 2 (fun z ↦ gaussian1D ε z q.1) p.1 * gaussian1D ε y q.2) p.2 :=
      ((contDiff_const.mul (contDiff_gaussian1D_fst ε q.2)).of_le (by simp)).contDiffAt
    have h2 : ContDiffAt ℝ 2
        (fun y ↦ gaussian1D ε p.1 q.1 * iteratedDeriv 2 (fun z ↦ gaussian1D ε z q.2) y) p.2 :=
      ((contDiff_const.mul (hcd_iter q.2 2)).of_le (by simp)).contDiffAt
    have hadd := iteratedDeriv_add h1 h2
    change iteratedDeriv 2
      (fun y ↦ iteratedDeriv 2 (fun z ↦ gaussian1D ε z q.1) p.1 * gaussian1D ε y q.2 +
        gaussian1D ε p.1 q.1 * iteratedDeriv 2 (fun z ↦ gaussian1D ε z q.2) y) p.2 =
      iteratedDeriv 2 (fun y ↦ iteratedDeriv 2 (fun z ↦ gaussian1D ε z q.1) p.1 *
        gaussian1D ε y q.2) p.2 +
      iteratedDeriv 2 (fun y ↦ gaussian1D ε p.1 q.1 *
        iteratedDeriv 2 (fun z ↦ gaussian1D ε z q.2) y) p.2 at hadd
    rw [hadd, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, hcomp_iter]
  rw [hx, hy, iteratedDeriv_two_gaussian1D, iteratedDeriv_two_gaussian1D,
    iteratedDeriv_four_gaussian1D, iteratedDeriv_four_gaussian1D, gaussian2D_eq_mul]
  ring

/-! ### 3. 1D Smooth Shift Taylor Expansions for Local Truncation Errors -/

/-- For any `ContDiff ℝ N u`, the shifted value `u (x₀ + c * h)` admits the `O(h^N)` Taylor
expansion `∑ k < N, (c^k / k!) * u^{(k)}(x₀) * h^k` as `h → 0`. -/
theorem taylor_shift_1D_isBigO {u : ℝ → ℝ} {x₀ c : ℝ} {N : ℕ}
    (hu : ContDiff ℝ N u) :
    (fun h : ℝ ↦ u (x₀ + c * h) -
      ∑ k ∈ Finset.range N, (c ^ k / (Nat.factorial k : ℝ)) * iteratedDeriv k u x₀ * h ^ k)
      =O[𝓝 0] fun h : ℝ ↦ h ^ N := by
  have hlittle := taylor_isLittleO_univ (f := u) (x₀ := x₀) (n := N) hu
  have hmap : Tendsto (fun h : ℝ ↦ x₀ + c * h) (𝓝 0) (𝓝 x₀) := by
    have hc : Continuous (fun h : ℝ ↦ x₀ + c * h) :=
      continuous_const.add (continuous_const.mul continuous_id)
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
  have hcomp := hlittle.isBigO.comp_tendsto hmap
  have hrhs : (fun h : ℝ ↦ (x₀ + c * h - x₀) ^ N) =O[𝓝 0] fun h : ℝ ↦ h ^ N := by
    refine Asymptotics.IsBigO.of_bound (|c| ^ N) (Filter.Eventually.of_forall fun h ↦ ?_)
    rw [add_sub_cancel_left, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow]
  have hfull :
      (fun h : ℝ ↦ u (x₀ + c * h) -
        ∑ k ∈ Finset.range (N + 1),
          (c ^ k / (Nat.factorial k : ℝ)) * iteratedDeriv k u x₀ * h ^ k) =O[𝓝 0]
        fun h : ℝ ↦ h ^ N := by
    refine (hcomp.trans hrhs).congr' (Filter.Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
    dsimp only [Function.comp_apply]
    rw [taylor_within_apply]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [iteratedDerivWithin_univ, add_sub_cancel_left, mul_pow, smul_eq_mul]
    ring
  have hlast :
      (fun h : ℝ ↦ (c ^ N / (Nat.factorial N : ℝ)) * iteratedDeriv N u x₀ * h ^ N) =O[𝓝 0]
        fun h : ℝ ↦ h ^ N :=
    (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ N) (𝓝 0)).const_mul_left _
  refine (hfull.add hlast).congr' (Filter.Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [Finset.sum_range_succ]
  ring

/-- For `ContDiff ℝ (N + 1) u`, the shifted first derivative `deriv u (x₀ + c * h)` admits the
`O(h^N)` Taylor expansion `∑ k < N, (c^k / k!) * u^{(k+1)}(x₀) * h^k` as `h → 0`. -/
theorem taylor_shift_deriv_1D_isBigO {u : ℝ → ℝ} {x₀ c : ℝ} {N : ℕ}
    (hu : ContDiff ℝ ((N + 1 : ℕ) : ℕ∞) u) :
    (fun h : ℝ ↦ deriv u (x₀ + c * h) -
      ∑ k ∈ Finset.range N, (c ^ k / (Nat.factorial k : ℝ)) *
        iteratedDeriv (k + 1) u x₀ * h ^ k) =O[𝓝 0] fun h : ℝ ↦ h ^ N := by
  have hd : ContDiff ℝ N (deriv u) := by
    have h1 : ContDiff ℝ ((N : WithTop ℕ∞) + 1) u := by simpa [Nat.cast_add] using hu
    exact h1.deriv'
  have ht := taylor_shift_1D_isBigO (u := deriv u) (x₀ := x₀) (c := c) (N := N) hd
  refine ht.congr' (Filter.Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDeriv_succ']

/-- For `ContDiff ℝ (N + 2) u`, the shifted second derivative `iteratedDeriv 2 u (x₀ + c * h)`
admits the `O(h^N)` Taylor expansion `∑ k < N, (c^k / k!) * u^{(k+2)}(x₀) * h^k` as `h → 0`. -/
theorem taylor_shift_deriv2_1D_isBigO {u : ℝ → ℝ} {x₀ c : ℝ} {N : ℕ}
    (hu : ContDiff ℝ ((N + 2 : ℕ) : ℕ∞) u) :
    (fun h : ℝ ↦ iteratedDeriv 2 u (x₀ + c * h) -
      ∑ k ∈ Finset.range N, (c ^ k / (Nat.factorial k : ℝ)) *
        iteratedDeriv (k + 2) u x₀ * h ^ k) =O[𝓝 0] fun h : ℝ ↦ h ^ N := by
  have hd1 : ContDiff ℝ ((N + 1 : ℕ) : ℕ∞) (deriv u) := by
    have h1 : ContDiff ℝ (((N + 1 : ℕ) : WithTop ℕ∞) + 1) u := by
      have hcast : (((N + 2 : ℕ) : ℕ∞) : WithTop ℕ∞) = (((N + 1 : ℕ) : WithTop ℕ∞) + 1) := by
        norm_cast
      rwa [← hcast]
    exact h1.deriv'
  have hd2 : ContDiff ℝ N (iteratedDeriv 2 u) := by
    have h2 : ContDiff ℝ ((N : WithTop ℕ∞) + 1) (deriv u) := by simpa [Nat.cast_add] using hd1
    have h3 : ContDiff ℝ N (deriv (deriv u)) := h2.deriv'
    have heq : iteratedDeriv 2 u = deriv (deriv u) := by
      ext x; rw [iteratedDeriv_succ, iteratedDeriv_one]
    rwa [heq]
  have ht := taylor_shift_1D_isBigO (u := iteratedDeriv 2 u) (x₀ := x₀) (c := c) (N := N) hd2
  refine ht.congr' (Filter.Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
    ← Function.iterate_add_apply]

end Papers.arxiv_2412_10036
