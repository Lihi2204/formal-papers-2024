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

public import Papers.arxiv_2407_19707.Asymptotics

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Linear Stability Expansions for the 1D Viscous Burgers Equation

Formalization of the perturbative linear stability analysis for the one-dimensional viscous Burgers
equation with mixed Neumann–Dirichlet boundary conditions, including the exact scaling symmetry,
Taylor expansions of the $\tanh/\mathrm{sech}^2$ steady-state profile, Fredholm solvability
through second order, refutation of the two-mode ansatz for $w_2$, and the repaired exact
polynomial-trigonometric eigenfunction correction $w_2$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Scaling and steady-state potential**:
  `burgers_scaling_pde`, `burgers_scaling_pde_iff`, `burgers_scaling_eigenvalue`,
  `burgers_scaling_eigenvalue_iff`, `burgersAsympSteady`,
  `burgersAsymp_potential_taylor_bound`, `burgersAsymp_potential_deriv_taylor_bound`,
  `burgersAsympOp`, `burgersAsympOp_symmetric`, `burgersAsympOp_solvability_condition`.
* **Perturbative hierarchy, two-mode refutation, and repaired `w₂`**:
  `burgersAsympLam0`, `burgersAsympW0`, `burgersAsympLam1`, `burgersAsympW1`, `burgersAsympLam2`,
  `burgersAsympW2`, `burgersAsympRhs0`, `burgersAsympRhs1Param`, `burgersAsympRhs1`,
  `burgersAsympRhs2Param`, `burgersAsympRhs2`, `burgersAsympW0_op_eq`, `burgersAsympW0_bc`,
  `burgersAsymp_solvability_j1`, `burgersAsympW1_op_eq`, `burgersAsympW1_bc`,
  `burgersAsymp_solvability_j2`, `burgersTwoModeAnsatz`, `not_exists_burgersAsympW2_twoMode`,
  `not_exists_burgersAsympW2_twoMode_scalars`, `contDiff_burgersAsympW2`, `burgersAsympW2_op_eq`,
  `burgersAsympW2_bc`, `burgersAsympW2_add_hom_op_eq`, `burgersAsympW2_add_hom_bc`,
  `burgersAsympApproxLam`, `burgersAsympApproxW`, `burgersAsympApproxW_bc`,
  `burgersAsymp_residual_bound`.

## Source correspondence

* Appendix A:
  - Burgers viscosity scaling: `burgers_scaling_pde`,
    `burgers_scaling_eigenvalue`.
  - Burgers potential and expansion:
    `burgersAsymp_potential_taylor_bound`, `burgersAsymp_potential_deriv_taylor_bound`,
    `burgersAsympApproxLam`, `burgersAsympApproxW`, `burgersAsymp_residual_bound`.
  - Burgers zeroth, first, and second orders:
    `burgersAsympW0_op_eq`, `burgersAsymp_solvability_j1`, `burgersAsympW1_op_eq`,
    `burgersAsymp_solvability_j2`, `not_exists_burgersAsympW2_twoMode`, `burgersAsympW2_op_eq`,
    `burgersAsympW2_bc`.

## Formalization Notes

* In `\label{l21}`, the paper states that $w_2$ has the finite two-mode form
  $\sum_{j=1}^2 (K_j \sin((2j-1)\pi x/2) + L_j \cos((2j-1)\pi x/2))$ for some constants
  $K_j, L_j$. Because the $j=1$ terms lie in $\ker\mathcal{L}$ and the $j=2$ terms map under
  $\mathcal{L}$ to $2\pi^2(K_2\sin(3\pi x/2)+L_2\cos(3\pi x/2))$, any image function satisfies
  $g(1/3)+g(1)=0$, whereas $f_2(1)=0$ and $f_2(1/3)>0$. Theorem
  `not_exists_burgersAsympW2_twoMode` refutes the two-mode ansatz, and `burgersAsympW2` provides
  the exact polynomial-trigonometric solution satisfying both the inhomogeneous ODE and the
  mixed boundary conditions.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2407_19707

private lemma abs_le_of_Icc_b {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    |a| ≤ 1 ∧ |1 - a| ≤ 1 := by
  rcases ha with ⟨h0, h1⟩
  exact ⟨abs_le.mpr ⟨by linarith, h1⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma hasDerivAt_one_sub_b (x : ℝ) : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
  convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x) using 1
  · ext y; simp
  · ring

/-- Under the scaling $u(x, t) = \nu U(x, \nu t)$, the unit-viscosity Burgers PDE
$U_{xx} - U U_x = U_\tau$ implies $\nu u_{xx} - u u_x = u_t$. -/
theorem burgers_scaling_pde {U : ℝ → ℝ → ℝ} (ν : ℝ)
    (hUx : ∀ τ, ContDiff ℝ 2 (fun x => U x τ))
    (hUt : ∀ x, Differentiable ℝ (fun τ => U x τ))
    (hpde : ∀ x τ, deriv (fun y => deriv (fun z => U z τ) y) x -
      U x τ * deriv (fun z => U z τ) x = deriv (fun s => U x s) τ)
    (x t : ℝ) :
    let u : ℝ → ℝ → ℝ := fun y s => ν * U y (ν * s)
    ν * deriv (fun y => deriv (fun z => u z t) y) x -
        u x t * deriv (fun z => u z t) x =
      deriv (fun s => u x s) t := by
  intro u
  have hx1 : deriv (fun z => u z t) = fun y => ν * deriv (fun z => U z (ν * t)) y := by
    ext y
    exact ((hUx (ν * t)).differentiable (by decide) y).hasDerivAt.const_mul ν |>.deriv
  have hx2 : deriv (fun y => deriv (fun z => u z t) y) x =
      ν * deriv (fun y => deriv (fun z => U z (ν * t)) y) x := by
    rw [hx1]
    exact ((hUx (ν * t)).differentiable_deriv_two x).hasDerivAt.const_mul ν |>.deriv
  have ht1 : deriv (fun s => u x s) t = ν * (ν * deriv (fun s => U x s) (ν * t)) := by
    have h1 : HasDerivAt (fun s => U x (ν * s))
        (deriv (fun s => U x s) (ν * t) * ν) t :=
      ((hUt x (ν * t)).hasDerivAt).comp t (by simpa using (hasDerivAt_id t).const_mul ν)
    convert (h1.const_mul ν).deriv using 1
    ring
  rw [hx2, hx1, ht1]
  have hp := hpde x (ν * t)
  dsimp only [u]
  calc
    ν * (ν * deriv (fun y => deriv (fun z => U z (ν * t)) y) x) -
        ν * U x (ν * t) * (ν * deriv (fun z => U z (ν * t)) x)
      = ν ^ 2 * (deriv (fun y => deriv (fun z => U z (ν * t)) y) x -
          U x (ν * t) * deriv (fun z => U z (ν * t)) x) := by ring
    _ = ν ^ 2 * deriv (fun s => U x s) (ν * t) := by rw [hp]
    _ = ν * (ν * deriv (fun s => U x s) (ν * t)) := by ring

/-- Equivalence form of `burgers_scaling_pde` for $\nu \ne 0$. -/
theorem burgers_scaling_pde_iff {U : ℝ → ℝ → ℝ} {ν : ℝ} (hν : ν ≠ 0)
    (hUx : ∀ τ, ContDiff ℝ 2 (fun x => U x τ))
    (hUt : ∀ x, Differentiable ℝ (fun τ => U x τ)) (x t : ℝ) :
    let u : ℝ → ℝ → ℝ := fun y s => ν * U y (ν * s)
    (ν * deriv (fun y => deriv (fun z => u z t) y) x -
        u x t * deriv (fun z => u z t) x =
      deriv (fun s => u x s) t) ↔
      (deriv (fun y => deriv (fun z => U z (ν * t)) y) x -
          U x (ν * t) * deriv (fun z => U z (ν * t)) x =
        deriv (fun s => U x s) (ν * t)) := by
  intro u
  have hx1 : deriv (fun z => u z t) = fun y => ν * deriv (fun z => U z (ν * t)) y := by
    ext y
    exact ((hUx (ν * t)).differentiable (by decide) y).hasDerivAt.const_mul ν |>.deriv
  have hx2 : deriv (fun y => deriv (fun z => u z t) y) x =
      ν * deriv (fun y => deriv (fun z => U z (ν * t)) y) x := by
    rw [hx1]
    exact ((hUx (ν * t)).differentiable_deriv_two x).hasDerivAt.const_mul ν |>.deriv
  have ht1 : deriv (fun s => u x s) t = ν * (ν * deriv (fun s => U x s) (ν * t)) := by
    have h1 : HasDerivAt (fun s => U x (ν * s))
        (deriv (fun s => U x s) (ν * t) * ν) t :=
      ((hUt x (ν * t)).hasDerivAt).comp t (by simpa using (hasDerivAt_id t).const_mul ν)
    convert (h1.const_mul ν).deriv using 1
    ring
  rw [hx2, hx1, ht1]
  dsimp only [u]
  have hid : ν * (ν * deriv (fun y => deriv (fun z => U z (ν * t)) y) x) -
      ν * U x (ν * t) * (ν * deriv (fun z => U z (ν * t)) x) =
      ν ^ 2 * (deriv (fun y => deriv (fun z => U z (ν * t)) y) x -
        U x (ν * t) * deriv (fun z => U z (ν * t)) x) := by ring
  have hid2 : ν * (ν * deriv (fun s => U x s) (ν * t)) =
      ν ^ 2 * deriv (fun s => U x s) (ν * t) := by ring
  rw [hid, hid2]
  exact mul_right_inj' (pow_ne_zero 2 hν)

/-- If $V$ is an eigenfunction of the unit-viscosity Burgers operator around $U$ with eigenvalue
$\lambda$, then $V$ is an eigenfunction of the $\nu$-viscosity operator around $\nu U$ with
eigenvalue $\nu\lambda$, preserving the mixed boundary conditions. -/
theorem burgers_scaling_eigenvalue {U V : ℝ → ℝ} (ν lam : ℝ) (hU : Differentiable ℝ U)
    (heig : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      deriv (deriv V) x - U x * deriv V x - deriv U x * V x = lam * V x)
    (hbc : deriv V 0 = 0 ∧ V 1 = 0) :
    let u : ℝ → ℝ := fun x => ν * U x
    (∀ x ∈ Set.Icc (0 : ℝ) 1,
      ν * deriv (deriv V) x - u x * deriv V x - deriv u x * V x = (ν * lam) * V x) ∧
      deriv V 0 = 0 ∧ V 1 = 0 := by
  intro u
  refine ⟨fun x hx => ?_, hbc⟩
  have hdu : deriv u x = ν * deriv U x := ((hU x).hasDerivAt.const_mul ν).deriv
  rw [hdu]
  dsimp only [u]
  calc
    ν * deriv (deriv V) x - ν * U x * deriv V x - ν * deriv U x * V x
      = ν * (deriv (deriv V) x - U x * deriv V x - deriv U x * V x) := by ring
    _ = ν * (lam * V x) := by rw [heig x hx]
    _ = ν * lam * V x := by ring

/-- Equivalence form of `burgers_scaling_eigenvalue` for $\nu \ne 0$. -/
theorem burgers_scaling_eigenvalue_iff {U V : ℝ → ℝ} {ν : ℝ} (hν : ν ≠ 0) (lam : ℝ)
    (hU : Differentiable ℝ U) (x : ℝ) :
    let u : ℝ → ℝ := fun y => ν * U y
    (ν * deriv (deriv V) x - u x * deriv V x - deriv u x * V x = (ν * lam) * V x) ↔
      (deriv (deriv V) x - U x * deriv V x - deriv U x * V x = lam * V x) := by
  intro u
  have hdu : deriv u x = ν * deriv U x := ((hU x).hasDerivAt.const_mul ν).deriv
  rw [hdu]
  dsimp only [u]
  have hid : ν * deriv (deriv V) x - ν * U x * deriv V x - ν * deriv U x * V x =
      ν * (deriv (deriv V) x - U x * deriv V x - deriv U x * V x) := by ring
  rw [hid, mul_assoc]
  exact mul_right_inj' hν

/-- The unit-viscosity steady-state Burgers profile
$u(x) = \sqrt{2c}\,\tanh(\frac{\sqrt{2c}}{2}(1-x))$. -/
def burgersAsympSteady (c x : ℝ) : ℝ :=
  Real.sqrt (2 * c) * Real.tanh (Real.sqrt (2 * c) / 2 * (1 - x))

@[simp]
lemma burgersAsympSteady_def (c x : ℝ) :
    burgersAsympSteady c x = Real.sqrt (2 * c) * Real.tanh (Real.sqrt (2 * c) / 2 * (1 - x)) := rfl

/-- Uniform $O(c^3)$ Taylor expansion of `burgersAsympSteady` on $x \in [0, 1]$ for $c \ge 0$. -/
theorem burgersAsymp_potential_taylor_bound {c x : ℝ} (hc : 0 ≤ c) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |burgersAsympSteady c x - ((1 - x) * c - (1 / 6) * (1 - x) ^ 3 * c ^ 2)| ≤
      (1 / 30) * c ^ 3 := by
  let s := Real.sqrt (2 * c) / 2
  have hs0 : 0 ≤ s := by positivity
  have hs_sq : 2 * s ^ 2 = c := by
    simp only [s, div_pow, Real.sq_sqrt (by linarith : 0 ≤ 2 * c)]
    ring
  have h2s : Real.sqrt (2 * c) = 2 * s := by
    simp only [s]
    ring
  let z := s * (1 - x)
  have hid : burgersAsympSteady c x - ((1 - x) * c - (1 / 6) * (1 - x) ^ 3 * c ^ 2) =
      (2 * s) * (Real.tanh z - (z - z ^ 3 / 3)) := by
    simp only [burgersAsympSteady]
    rw [h2s]
    have hdiv : 2 * s / 2 = s := by ring
    rw [hdiv]
    calc
      2 * s * Real.tanh (s * (1 - x)) - ((1 - x) * c - 1 / 6 * (1 - x) ^ 3 * c ^ 2)
        = 2 * s * Real.tanh (s * (1 - x)) -
            ((1 - x) * (2 * s ^ 2) - 1 / 6 * (1 - x) ^ 3 * (2 * s ^ 2) ^ 2) := by
          rw [hs_sq]
      _ = 2 * s * (Real.tanh z - (z - z ^ 3 / 3)) := by
          simp only [z]
          ring
  rw [hid, abs_mul, abs_of_nonneg (by linarith)]
  have h1x : |1 - x| ≤ 1 := (abs_le_of_Icc_b hx).2
  have hz5 : |z| ^ 5 ≤ s ^ 5 := by
    rw [show z = s * (1 - x) from rfl, abs_mul, abs_of_nonneg hs0, mul_pow]
    have hpow : |1 - x| ^ 5 ≤ 1 := pow_le_one₀ (abs_nonneg _) h1x
    nlinarith [pow_nonneg hs0 5]
  have hs6 : s ^ 6 = c ^ 3 / 8 := by
    calc
      s ^ 6 = (s ^ 2) ^ 3 := by ring
      _ = (c / 2) ^ 3 := by rw [show s ^ 2 = c / 2 from by linarith]
      _ = c ^ 3 / 8 := by ring
  calc
    2 * s * |Real.tanh z - (z - z ^ 3 / 3)|
      ≤ 2 * s * ((2 / 15) * |z| ^ 5) := by gcongr; exact abs_tanh_sub_cubic_le z
    _ ≤ 2 * s * ((2 / 15) * s ^ 5) := by gcongr
    _ = (4 / 15) * s ^ 6 := by ring
    _ = (1 / 30) * c ^ 3 := by rw [hs6]; ring

private lemma deriv_burgersAsympSteady {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    deriv (burgersAsympSteady c) x = -c / Real.cosh (Real.sqrt (2 * c) / 2 * (1 - x)) ^ 2 := by
  let s := Real.sqrt (2 * c) / 2
  have hs_sq : 2 * s ^ 2 = c := by
    simp only [s, div_pow, Real.sq_sqrt (by linarith : 0 ≤ 2 * c)]
    ring
  have h2s : Real.sqrt (2 * c) = 2 * s := by
    simp only [s]
    ring
  have hlin : HasDerivAt (fun y => s * (1 - y)) (-s) x := by
    convert (hasDerivAt_one_sub_b x).const_mul s using 1
    ring
  have htanh : HasDerivAt (fun y => Real.tanh (s * (1 - y)))
      ((1 / Real.cosh (s * (1 - x)) ^ 2) * (-s)) x := by
    have houter : HasDerivAt Real.tanh (1 / Real.cosh (s * (1 - x)) ^ 2) (s * (1 - x)) :=
      hasDerivAt_tanh_asymp (s * (1 - x))
    exact houter.comp x hlin
  have hmul := htanh.const_mul (Real.sqrt (2 * c))
  have heq : (fun y => Real.sqrt (2 * c) * Real.tanh (s * (1 - y))) = burgersAsympSteady c := by
    ext y
    rfl
  rw [heq] at hmul
  rw [hmul.deriv, h2s]
  have hdiv : 2 * s / 2 = s := by ring
  rw [hdiv]
  have hpos : Real.cosh (s * (1 - x)) ≠ 0 := (Real.cosh_pos _).ne'
  calc
    2 * s * (1 / Real.cosh (s * (1 - x)) ^ 2 * -s)
      = -(2 * s ^ 2) / Real.cosh (s * (1 - x)) ^ 2 := by ring
    _ = -c / Real.cosh (s * (1 - x)) ^ 2 := by rw [hs_sq]

/-- Uniform $O(c^3)$ Taylor expansion of the spatial derivative `deriv (burgersAsympSteady c)` on
$x \in [0, 1]$ for $c \ge 0$. -/
theorem burgersAsymp_potential_deriv_taylor_bound {c x : ℝ} (hc : 0 ≤ c)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |deriv (burgersAsympSteady c) x - (-c + (1 / 2) * (1 - x) ^ 2 * c ^ 2)| ≤
      (1 / 6) * c ^ 3 := by
  let s := Real.sqrt (2 * c) / 2
  have hs_sq : 2 * s ^ 2 = c := by
    simp only [s, div_pow, Real.sq_sqrt (by linarith : 0 ≤ 2 * c)]
    ring
  let z := s * (1 - x)
  rw [deriv_burgersAsympSteady hc x]
  have hid : -c / Real.cosh z ^ 2 - (-c + (1 / 2) * (1 - x) ^ 2 * c ^ 2) =
      -c * (1 / Real.cosh z ^ 2 - (1 - z ^ 2)) := by
    have hcz : c * z ^ 2 = (1 / 2) * (1 - x) ^ 2 * c ^ 2 := by
      simp only [z]
      calc
        c * (s * (1 - x)) ^ 2 = c * (s ^ 2 * (1 - x) ^ 2) := by ring
        _ = c * ((c / 2) * (1 - x) ^ 2) := by rw [show s ^ 2 = c / 2 from by linarith]
        _ = (1 / 2) * (1 - x) ^ 2 * c ^ 2 := by ring
    calc
      -c / Real.cosh z ^ 2 - (-c + (1 / 2) * (1 - x) ^ 2 * c ^ 2)
        = -c * (1 / Real.cosh z ^ 2 - 1) - c * z ^ 2 := by rw [hcz]; ring
      _ = -c * (1 / Real.cosh z ^ 2 - (1 - z ^ 2)) := by ring
  rw [hid, abs_mul, abs_neg, abs_of_nonneg hc]
  have h1x : |1 - x| ≤ 1 := (abs_le_of_Icc_b hx).2
  have hz4 : z ^ 4 ≤ (c / 2) ^ 2 := by
    have h4 : ∀ t : ℝ, t ^ 4 = |t| ^ 4 := fun t => by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
    have h1x4 : |1 - x| ^ 4 ≤ 1 := pow_le_one₀ (abs_nonneg _) h1x
    calc
      z ^ 4 = s ^ 4 * |1 - x| ^ 4 := by
        rw [show z = s * (1 - x) from rfl, mul_pow, h4 (1 - x)]
      _ ≤ s ^ 4 * 1 := by gcongr
      _ = (s ^ 2) ^ 2 := by ring
      _ = (c / 2) ^ 2 := by rw [show s ^ 2 = c / 2 from by linarith]
  calc
    c * |1 / Real.cosh z ^ 2 - (1 - z ^ 2)| ≤ c * ((2 / 3) * z ^ 4) := by
      gcongr
      exact inv_cosh_sq_sub_le z
    _ ≤ c * ((2 / 3) * (c / 2) ^ 2) := by gcongr
    _ = (1 / 6) * c ^ 3 := by ring

/-- The zeroth-order Burgers linear operator $\mathcal{L} f = -\frac{\pi^2}{4} f - f''$. -/
def burgersAsympOp (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(Real.pi ^ 2 / 4) * f x - deriv (deriv f) x

@[simp]
lemma burgersAsympOp_def (f : ℝ → ℝ) (x : ℝ) :
    burgersAsympOp f x = -(Real.pi ^ 2 / 4) * f x - deriv (deriv f) x := rfl

/-- Lagrange integration-by-parts identity for the Burgers operator on $[0, 1]$. -/
theorem burgersAsympOp_symmetric {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    ∫ x in (0 : ℝ)..1, (burgersAsympOp f x * g x - f x * burgersAsympOp g x) =
      (f 1 * deriv g 1 - deriv f 1 * g 1) - (f 0 * deriv g 0 - deriv f 0 * g 0) :=
  secondOrderOp_lagrange (Real.pi ^ 2 / 4) hf hg

/-- Zeroth-order Burgers eigenvalue $\lambda_0 = -\pi^2 / 4$. -/
def burgersAsympLam0 : ℝ := -Real.pi ^ 2 / 4

/-- Zeroth-order Burgers eigenfunction $w_0(x) = \cos(\pi x / 2)$. -/
def burgersAsympW0 (x : ℝ) : ℝ := Real.cos (Real.pi * x / 2)

/-- First-order Burgers eigenvalue correction $\lambda_1 = 3 / 2$. -/
def burgersAsympLam1 : ℝ := 3 / 2

/-- First-order Burgers eigenfunction correction $w_1(x)$. -/
def burgersAsympW1 (x : ℝ) : ℝ :=
  -(1 / Real.pi) * (1 - x) * Real.sin (Real.pi * x / 2) -
    (1 / 4) * (x ^ 2 - 2 * x - 4 / Real.pi ^ 2) * Real.cos (Real.pi * x / 2)

/-- Second-order Burgers eigenvalue correction $\lambda_2 = -1 / 3$. -/
def burgersAsympLam2 : ℝ := -1 / 3

/-- Repaired exact second-order Burgers eigenfunction correction $w_2(x)$ satisfying
$\mathcal{L} w_2 = f_2$ and $w_2'(0) = w_2(1) = 0$. -/
def burgersAsympW2 (x : ℝ) : ℝ :=
  ((-Real.pi ^ (-3 : ℤ) + Real.pi⁻¹ / 6) + (Real.pi ^ (-3 : ℤ) - Real.pi⁻¹ / 3) * x +
      (Real.pi⁻¹ / 4) * x ^ 2 - (Real.pi⁻¹ / 12) * x ^ 3) * Real.sin (Real.pi * x / 2) +
    ((Real.pi ^ (-2 : ℤ) / 2 - 1 / 12) * x + (-Real.pi ^ (-2 : ℤ) / 4 + 1 / 4) * x ^ 2 -
      (5 / 24) * x ^ 3 + (5 / 96) * x ^ 4) * Real.cos (Real.pi * x / 2)

/-- Zeroth-order Burgers inhomogeneous term $f_0(x) = 0$. -/
def burgersAsympRhs0 (_ : ℝ) : ℝ := 0

/-- Parametric first-order Burgers inhomogeneous term $(1 - \lambda_1 - (1 - x) d_x) w_0(x)$. -/
def burgersAsympRhs1Param (lam1 : ℝ) (x : ℝ) : ℝ :=
  (1 - lam1) * burgersAsympW0 x - (1 - x) * deriv burgersAsympW0 x

/-- First-order Burgers inhomogeneous term evaluated at $\lambda_1 = 3 / 2$. -/
def burgersAsympRhs1 (x : ℝ) : ℝ :=
  burgersAsympRhs1Param burgersAsympLam1 x

/-- Parametric second-order Burgers inhomogeneous term. -/
def burgersAsympRhs2Param (lam1 lam2 : ℝ) (w1 : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 - lam1) * w1 x - (1 - x) * deriv w1 x -
    (((1 / 2) * (1 - x) ^ 2 + lam2) * burgersAsympW0 x -
      (1 / 6) * (1 - x) ^ 3 * deriv burgersAsympW0 x)

/-- Second-order Burgers inhomogeneous term evaluated at $(\lambda_1, \lambda_2, w_1)$. -/
def burgersAsympRhs2 (x : ℝ) : ℝ :=
  burgersAsympRhs2Param burgersAsympLam1 burgersAsympLam2 burgersAsympW1 x

private lemma deriv_burgersAsympW0 (x : ℝ) :
    deriv burgersAsympW0 x = -(Real.pi / 2) * Real.sin (Real.pi * x / 2) := by
  have h1 := deriv_polyTrig (Real.pi / 2) (A := fun _ => (0 : ℝ)) (A' := fun _ => 0)
    (B := fun _ => 1) (B' := fun _ => 0) (fun _ => hasDerivAt_const _ 0)
    (fun _ => hasDerivAt_const _ 1) x
  have hfun : (fun y => 0 * Real.sin (Real.pi / 2 * y) + 1 * Real.cos (Real.pi / 2 * y)) =
      burgersAsympW0 := by
    ext y
    simp only [burgersAsympW0, zero_mul, one_mul, zero_add]
    ring_nf
  rw [hfun] at h1
  convert h1 using 1
  ring_nf

/-- The zeroth-order Burgers mode satisfies $\mathcal{L} w_0 = 0$ everywhere. -/
theorem burgersAsympW0_op_eq (x : ℝ) : burgersAsympOp burgersAsympW0 x = 0 := by
  have hop := op_polyTrig (Real.pi / 2) (A := fun _ => (0 : ℝ)) (A' := fun _ => 0)
    (A'' := fun _ => 0) (B := fun _ => 1) (B' := fun _ => 0) (B'' := fun _ => 0)
    (fun _ => hasDerivAt_const _ 0) (fun _ => hasDerivAt_const _ 0)
    (fun _ => hasDerivAt_const _ 1) (fun _ => hasDerivAt_const _ 0) x
  have hw0 : (fun y => 0 * Real.sin (Real.pi / 2 * y) + 1 * Real.cos (Real.pi / 2 * y)) =
      burgersAsympW0 := by
    ext y
    simp only [burgersAsympW0, zero_mul, one_mul, zero_add]
    ring_nf
  rw [hw0] at hop
  rw [burgersAsympOp_def]
  have hop' : -(Real.pi ^ 2 / 4) * burgersAsympW0 x - deriv (deriv burgersAsympW0) x =
      (2 * (Real.pi / 2) * 0 - 0) * Real.sin (Real.pi / 2 * x) +
        (-2 * (Real.pi / 2) * 0 - 0) * Real.cos (Real.pi / 2 * x) := by
    rw [show -(Real.pi ^ 2 / 4) = -(Real.pi / 2) ^ 2 from by ring]
    simpa [burgersAsympW0, show Real.pi / 2 * x = Real.pi * x / 2 from by ring] using hop
  rw [hop']
  ring

/-- The zeroth-order Burgers mode satisfies the mixed boundary conditions
$w_0'(0) = w_0(1) = 0$. -/
theorem burgersAsympW0_bc : deriv burgersAsympW0 0 = 0 ∧ burgersAsympW0 1 = 0 := by
  rw [deriv_burgersAsympW0]
  simp [burgersAsympW0]

/-- Fredholm solvability condition for the Burgers operator on $[0, 1]$ with mixed BCs. -/
theorem burgersAsympOp_solvability_condition {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hg0 : deriv g 0 = 0) (hg1 : g 1 = 0) :
    ∫ x in (0 : ℝ)..1, burgersAsympOp g x * Real.cos (Real.pi * x / 2) = 0 := by
  have hw0 : ContDiff ℝ 2 burgersAsympW0 := by
    change ContDiff ℝ 2 (fun x => Real.cos (Real.pi * x / 2))
    fun_prop
  have hsym := burgersAsympOp_symmetric hg hw0
  have hbc : (g 1 * deriv burgersAsympW0 1 - deriv g 1 * burgersAsympW0 1) -
      (g 0 * deriv burgersAsympW0 0 - deriv g 0 * burgersAsympW0 0) = 0 := by
    rw [hg0, hg1, burgersAsympW0_bc.1, burgersAsympW0_bc.2]
    ring
  rw [hbc] at hsym
  have hcongr :
      (fun x => burgersAsympOp g x * burgersAsympW0 x - g x * burgersAsympOp burgersAsympW0 x) =
        fun x => burgersAsympOp g x * Real.cos (Real.pi * x / 2) := by
    ext x
    rw [burgersAsympW0_op_eq x]
    simp [burgersAsympW0]
  rwa [hcongr] at hsym

/-- First-order Burgers Fredholm solvability characterizes $\lambda_1 = 3 / 2$. -/
theorem burgersAsymp_solvability_j1 (lam1 : ℝ) :
    (∫ x in (0 : ℝ)..1, burgersAsympRhs1Param lam1 x * burgersAsympW0 x = 0) ↔
      lam1 = 3 / 2 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  let F : ℝ → ℝ := fun x => -(1 - x) * Real.cos (Real.pi * x) / 4 -
    Real.sin (Real.pi * x) / (4 * Real.pi)
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F
      ((1 - x) * (Real.pi / 2) * Real.sin (Real.pi * x / 2) * Real.cos (Real.pi * x / 2)) x := by
    intro x _
    have hkx : HasDerivAt (fun y => Real.pi * y) Real.pi x := by
      simpa using (hasDerivAt_id x).const_mul Real.pi
    have hcos : HasDerivAt (fun y => Real.cos (Real.pi * y))
        (-Real.sin (Real.pi * x) * Real.pi) x :=
      (Real.hasDerivAt_cos (Real.pi * x)).comp x hkx
    have hsin : HasDerivAt (fun y => Real.sin (Real.pi * y))
        (Real.cos (Real.pi * x) * Real.pi) x :=
      (Real.hasDerivAt_sin (Real.pi * x)).comp x hkx
    have hlin : HasDerivAt (fun y : ℝ => -(1 - y)) 1 x := by
      convert (hasDerivAt_one_sub_b x).neg using 1
      simp
    have hd := (((hlin.mul hcos).div_const 4)).sub (hsin.div_const (4 * Real.pi))
    convert hd using 1
    · have hsin2 := Real.sin_two_mul (Real.pi * x / 2)
      rw [show 2 * (Real.pi * x / 2) = Real.pi * x from by ring] at hsin2
      rw [hsin2]
      field_simp
      ring
  have hcont_m : Continuous (fun x => (1 - x) * (Real.pi / 2) *
      Real.sin (Real.pi * x / 2) * Real.cos (Real.pi * x / 2)) := by
    fun_prop
  have hm_int : ∫ x in (0 : ℝ)..1, (1 - x) * (Real.pi / 2) *
      Real.sin (Real.pi * x / 2) * Real.cos (Real.pi * x / 2) = 1 / 4 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont_m.intervalIntegrable 0 1)]
    simp [F]
    ring
  have hsplit : (fun x => burgersAsympRhs1Param lam1 x * burgersAsympW0 x) =
      fun x => (1 - lam1) * Real.cos (Real.pi * x / 2) ^ 2 +
        (1 - x) * (Real.pi / 2) * Real.sin (Real.pi * x / 2) * Real.cos (Real.pi * x / 2) := by
    ext x
    simp only [burgersAsympRhs1Param, burgersAsympW0, deriv_burgersAsympW0]
    ring
  have hi1 : IntervalIntegrable (fun x => (1 - lam1) * Real.cos (Real.pi * x / 2) ^ 2)
      MeasureTheory.volume 0 1 := by
    have hc : Continuous (fun x => (1 - lam1) * Real.cos (Real.pi * x / 2) ^ 2) := by fun_prop
    exact hc.intervalIntegrable 0 1
  have hint : ∫ x in (0 : ℝ)..1, burgersAsympRhs1Param lam1 x * burgersAsympW0 x =
      (1 - lam1) / 2 + 1 / 4 := by
    rw [hsplit, intervalIntegral.integral_add hi1 (hcont_m.intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, integral_cos_half_pi_sq, hm_int]
    ring
  rw [hint]
  constructor
  · intro h
    linarith
  · intro h
    rw [h]
    ring

private lemma hasDerivAt_burgersA1 :
    ∀ x, HasDerivAt (fun y => -(1 / Real.pi) * (1 - y)) (1 / Real.pi) x := by
  intro x
  convert (hasDerivAt_one_sub_b x).const_mul (-(1 / Real.pi)) using 1
  ring

private lemma hasDerivAt_burgersA1' :
    ∀ x, HasDerivAt (fun _ : ℝ => 1 / Real.pi) 0 x :=
  fun x => hasDerivAt_const x (1 / Real.pi)

private lemma hasDerivAt_burgersB1 :
    ∀ x, HasDerivAt (fun y => -(1 / 4) * (y ^ 2 - 2 * y - 4 / Real.pi ^ 2))
      ((1 - x) / 2) x := by
  intro x
  have h1 : HasDerivAt (fun y : ℝ => y ^ 2 - 2 * y - 4 / Real.pi ^ 2) (2 * x - 2) x := by
    convert (((hasDerivAt_pow 2 x).sub ((hasDerivAt_id x).const_mul 2)).sub_const
      (4 / Real.pi ^ 2)) using 1
    · ext y; simp
    · ring
  convert h1.const_mul (-(1 / 4 : ℝ)) using 1
  ring

private lemma hasDerivAt_burgersB1' :
    ∀ x, HasDerivAt (fun y : ℝ => (1 - y) / 2) (-1 / 2) x := by
  intro x
  exact (hasDerivAt_one_sub_b x).div_const 2

private lemma deriv_burgersAsympW1 (x : ℝ) :
    deriv burgersAsympW1 x =
      (1 / (2 * Real.pi) + (Real.pi / 8) * (x ^ 2 - 2 * x)) * Real.sin (Real.pi * x / 2) := by
  have hd := deriv_polyTrig (Real.pi / 2) hasDerivAt_burgersA1 hasDerivAt_burgersB1 x
  have hfun : (fun y => -(1 / Real.pi) * (1 - y) * Real.sin (Real.pi / 2 * y) +
      -(1 / 4) * (y ^ 2 - 2 * y - 4 / Real.pi ^ 2) * Real.cos (Real.pi / 2 * y)) =
      burgersAsympW1 := by
    ext y
    simp only [burgersAsympW1]
    ring_nf
  rw [hfun] at hd
  rw [hd]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [show Real.pi / 2 * x = Real.pi * x / 2 from by ring]
  field_simp
  ring

/-- The first-order Burgers correction $w_1$ satisfies $\mathcal{L} w_1 = f_1$ on $\mathbb{R}$. -/
theorem burgersAsympW1_op_eq (x : ℝ) :
    burgersAsympOp burgersAsympW1 x = burgersAsympRhs1 x := by
  have hop := op_polyTrig (Real.pi / 2) hasDerivAt_burgersA1 hasDerivAt_burgersA1'
    hasDerivAt_burgersB1 hasDerivAt_burgersB1' x
  have hw1 : (fun y => -(1 / Real.pi) * (1 - y) * Real.sin (Real.pi / 2 * y) +
      -(1 / 4) * (y ^ 2 - 2 * y - 4 / Real.pi ^ 2) * Real.cos (Real.pi / 2 * y)) =
      burgersAsympW1 := by
    ext y
    simp only [burgersAsympW1]
    ring_nf
  rw [hw1] at hop
  rw [burgersAsympOp_def]
  have hop' : -(Real.pi ^ 2 / 4) * burgersAsympW1 x - deriv (deriv burgersAsympW1) x =
      (2 * (Real.pi / 2) * ((1 - x) / 2) - 0) * Real.sin (Real.pi / 2 * x) +
        (-2 * (Real.pi / 2) * (1 / Real.pi) - (-1 / 2)) * Real.cos (Real.pi / 2 * x) := by
    rw [show -(Real.pi ^ 2 / 4) = -(Real.pi / 2) ^ 2 from by ring]
    simpa [burgersAsympW1, sub_eq_add_neg,
      show Real.pi / 2 * x = Real.pi * x / 2 from by ring] using hop
  rw [hop']
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [burgersAsympRhs1, burgersAsympRhs1Param, burgersAsympLam1, burgersAsympW0,
    deriv_burgersAsympW0]
  rw [show Real.pi / 2 * x = Real.pi * x / 2 from by ring]
  field_simp
  ring

/-- The first-order Burgers correction satisfies $w_1'(0) = w_1(1) = 0$. -/
theorem burgersAsympW1_bc : deriv burgersAsympW1 0 = 0 ∧ burgersAsympW1 1 = 0 := by
  rw [deriv_burgersAsympW1]
  simp [burgersAsympW1]

private lemma burgersAsympRhs2Param_eq (lam2 x : ℝ) :
    burgersAsympRhs2Param burgersAsympLam1 lam2 burgersAsympW1 x =
      (Real.pi * (1 - x) / 8 - 5 * Real.pi * (1 - x) ^ 3 / 24) * Real.sin (Real.pi * x / 2) +
        (-(3 / 8) * (1 - x) ^ 2 - 1 / 8 - 1 / (2 * Real.pi ^ 2) - lam2) *
          Real.cos (Real.pi * x / 2) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [burgersAsympRhs2Param, burgersAsympLam1, burgersAsympW1, burgersAsympW0,
    deriv_burgersAsympW1, deriv_burgersAsympW0]
  field_simp
  ring

/-- Second-order Burgers Fredholm solvability characterizes $\lambda_2 = -1 / 3$. -/
theorem burgersAsymp_solvability_j2 (lam2 : ℝ) :
    (∫ x in (0 : ℝ)..1,
      burgersAsympRhs2Param burgersAsympLam1 lam2 burgersAsympW1 x * burgersAsympW0 x = 0) ↔
      lam2 = -1 / 3 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  let p : ℝ → ℝ := fun t => (-1 / 16 - 5 / (8 * Real.pi ^ 2)) * t + (5 / 48) * t ^ 3
  let q : ℝ → ℝ := fun t => (-1 / (16 * Real.pi) - 5 / (8 * Real.pi ^ 3)) +
    (5 / (16 * Real.pi)) * t ^ 2
  let r : ℝ → ℝ := fun t => -(3 / (16 * Real.pi)) * t ^ 2 - 1 / (16 * Real.pi) +
    1 / (8 * Real.pi ^ 3)
  let s : ℝ → ℝ := fun t => (3 / (8 * Real.pi ^ 2)) * t
  let G : ℝ → ℝ := fun x =>
    p (1 - x) * Real.cos (Real.pi * x) + q (1 - x) * Real.sin (Real.pi * x) +
    ((1 / 16) * (1 - x) ^ 3 + (1 / 16 + 1 / (4 * Real.pi ^ 2)) * (1 - x)) +
    (r (1 - x) * Real.sin (Real.pi * x) + s (1 - x) * Real.cos (Real.pi * x))
  let g0 : ℝ → ℝ := fun x =>
    (Real.pi * (1 - x) / 16 - 5 * Real.pi * (1 - x) ^ 3 / 48) * Real.sin (Real.pi * x) +
    (-(3 / 16) * (1 - x) ^ 2 - 1 / 16 - 1 / (4 * Real.pi ^ 2)) * (1 + Real.cos (Real.pi * x))
  have hG : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (g0 x) x := by
    intro x _
    have ht := hasDerivAt_one_sub_b x
    have hkx : HasDerivAt (fun y => Real.pi * y) Real.pi x := by
      simpa using (hasDerivAt_id x).const_mul Real.pi
    have hcos := (Real.hasDerivAt_cos (Real.pi * x)).comp x hkx
    have hsin := (Real.hasDerivAt_sin (Real.pi * x)).comp x hkx
    have hp_d : HasDerivAt (fun y => p (1 - y))
        (-((-1 / 16 - 5 / (8 * Real.pi ^ 2)) + (5 / 16) * (1 - x) ^ 2)) x := by
      convert ((ht.const_mul (-1 / 16 - 5 / (8 * Real.pi ^ 2))).add
        ((ht.pow 3).const_mul (5 / 48))) using 1
      ring
    have hq_d : HasDerivAt (fun y => q (1 - y)) (-(5 / (8 * Real.pi)) * (1 - x)) x := by
      convert (((ht.pow 2).const_mul (5 / (16 * Real.pi))).const_add
        (-1 / (16 * Real.pi) - 5 / (8 * Real.pi ^ 3))) using 1
      ring
    have hg2_d : HasDerivAt
        (fun y => (1 / 16) * (1 - y) ^ 3 + (1 / 16 + 1 / (4 * Real.pi ^ 2)) * (1 - y))
        (-(3 / 16) * (1 - x) ^ 2 - (1 / 16 + 1 / (4 * Real.pi ^ 2))) x := by
      convert ((ht.pow 3).const_mul (1 / 16)).add
        (ht.const_mul (1 / 16 + 1 / (4 * Real.pi ^ 2))) using 1
      ring
    have hr_d : HasDerivAt (fun y => r (1 - y)) ((3 / (8 * Real.pi)) * (1 - x)) x := by
      convert (((ht.pow 2).const_mul (-(3 / (16 * Real.pi)))).sub_const
        (1 / (16 * Real.pi))).add_const (1 / (8 * Real.pi ^ 3)) using 1
      ring
    have hs_d : HasDerivAt (fun y => s (1 - y)) (-(3 / (8 * Real.pi ^ 2))) x := by
      convert (ht.const_mul (3 / (8 * Real.pi ^ 2))) using 1
      ring
    have htot := ((hp_d.mul hcos).add (hq_d.mul hsin)).add
      (hg2_d.add ((hr_d.mul hsin).add (hs_d.mul hcos)))
    have hGeq : ((fun y => p (1 - y)) * (Real.cos ∘ (Real.pi * ·)) +
        (fun y => q (1 - y)) * (Real.sin ∘ (Real.pi * ·)) +
        ((fun y => (1 / 16) * (1 - y) ^ 3 + (1 / 16 + 1 / (4 * Real.pi ^ 2)) * (1 - y)) +
        ((fun y => r (1 - y)) * (Real.sin ∘ (Real.pi * ·)) +
        (fun y => s (1 - y)) * (Real.cos ∘ (Real.pi * ·))))) = G := by
      ext y
      simp only [G, Pi.add_apply, Pi.mul_apply, Function.comp_apply]
      ring
    rw [hGeq] at htot
    convert htot using 1
    simp only [p, q, r, s, g0, Function.comp_apply]
    field_simp
    ring
  have hcont0 : Continuous g0 := by
    change Continuous (fun x =>
      (Real.pi * (1 - x) / 16 - 5 * Real.pi * (1 - x) ^ 3 / 48) * Real.sin (Real.pi * x) +
      (-(3 / 16) * (1 - x) ^ 2 - 1 / 16 - 1 / (4 * Real.pi ^ 2)) * (1 + Real.cos (Real.pi * x)))
    fun_prop
  have hg0_int : ∫ x in (0 : ℝ)..1, g0 x = -1 / 6 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hcont0.intervalIntegrable 0 1)]
    have hG1 : G 1 = 0 := by simp [G, p, q, r, s]
    have hG0 : G 0 = 1 / 6 := by
      simp only [G, p, q, r, s, sub_zero, mul_zero, Real.cos_zero, Real.sin_zero, one_pow,
        mul_one, add_zero]
      field_simp
      ring
    rw [hG1, hG0]
    ring
  have hsplit : (fun x => burgersAsympRhs2Param burgersAsympLam1 lam2 burgersAsympW1 x *
      burgersAsympW0 x) = fun x => g0 x + (-lam2) * Real.cos (Real.pi * x / 2) ^ 2 := by
    ext x
    rw [burgersAsympRhs2Param_eq]
    have hsin2 := Real.sin_two_mul (Real.pi * x / 2)
    rw [show 2 * (Real.pi * x / 2) = Real.pi * x from by ring] at hsin2
    have hcos2 := Real.cos_two_mul (Real.pi * x / 2)
    rw [show 2 * (Real.pi * x / 2) = Real.pi * x from by ring] at hcos2
    simp only [g0, burgersAsympW0]
    rw [hsin2, hcos2]
    ring
  have hi2 : IntervalIntegrable (fun x => (-lam2) * Real.cos (Real.pi * x / 2) ^ 2)
      MeasureTheory.volume 0 1 := by
    have hc : Continuous (fun x => (-lam2) * Real.cos (Real.pi * x / 2) ^ 2) := by fun_prop
    exact hc.intervalIntegrable 0 1
  have hint : ∫ x in (0 : ℝ)..1,
      burgersAsympRhs2Param burgersAsympLam1 lam2 burgersAsympW1 x * burgersAsympW0 x =
      -1 / 6 - lam2 / 2 := by
    rw [hsplit, intervalIntegral.integral_add (hcont0.intervalIntegrable 0 1) hi2,
      intervalIntegral.integral_const_mul, hg0_int, integral_cos_half_pi_sq]
    ring
  rw [hint]
  constructor
  · intro h
    linarith
  · intro h
    rw [h]
    ring

/-- The two-mode ansatz $\sum_{j=1}^2 (K_j \sin((2j-1)\pi x/2) + L_j \cos((2j-1)\pi x/2))$. -/
def burgersTwoModeAnsatz (K L : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 2,
    (K j * Real.sin ((2 * (j : ℝ) - 1) * Real.pi * x / 2) +
      L j * Real.cos ((2 * (j : ℝ) - 1) * Real.pi * x / 2))

private lemma burgersAsympOp_twoMode (K₁ K₂ L₁ L₂ x : ℝ) :
    burgersAsympOp (fun y =>
        K₁ * Real.sin (Real.pi * y / 2) + L₁ * Real.cos (Real.pi * y / 2) +
          (K₂ * Real.sin (3 * Real.pi * y / 2) + L₂ * Real.cos (3 * Real.pi * y / 2))) x =
      2 * Real.pi ^ 2 * (K₂ * Real.sin (3 * Real.pi * x / 2) +
        L₂ * Real.cos (3 * Real.pi * x / 2)) := by
  let g1 : ℝ → ℝ := fun y => K₁ * Real.sin (Real.pi * y / 2) + L₁ * Real.cos (Real.pi * y / 2)
  let g2 : ℝ → ℝ := fun y =>
    K₂ * Real.sin (3 * Real.pi * y / 2) + L₂ * Real.cos (3 * Real.pi * y / 2)
  have hg1_sm : ContDiff ℝ 2 g1 := by fun_prop
  have hg2_sm : ContDiff ℝ 2 g2 := by fun_prop
  have hop1 : -(Real.pi / 2) ^ 2 * g1 x - deriv (deriv g1) x = 0 := by
    have h := op_polyTrig (Real.pi / 2) (A := fun _ => K₁) (A' := fun _ => 0)
      (A'' := fun _ => 0) (B := fun _ => L₁) (B' := fun _ => 0) (B'' := fun _ => 0)
      (fun _ => hasDerivAt_const _ K₁) (fun _ => hasDerivAt_const _ 0)
      (fun _ => hasDerivAt_const _ L₁) (fun _ => hasDerivAt_const _ 0) x
    have hf : (fun y => K₁ * Real.sin (Real.pi / 2 * y) + L₁ * Real.cos (Real.pi / 2 * y)) =
        g1 := by
      ext y
      simp only [g1]
      ring_nf
    rw [hf] at h
    have h1 : -(Real.pi / 2) ^ 2 * g1 x - deriv (deriv g1) x =
        (2 * (Real.pi / 2) * 0 - 0) * Real.sin (Real.pi / 2 * x) +
          (-2 * (Real.pi / 2) * 0 - 0) * Real.cos (Real.pi / 2 * x) := by
      simpa [g1, show Real.pi / 2 * x = Real.pi * x / 2 from by ring] using h
    rw [h1]
    ring
  have hop2 : -(3 * Real.pi / 2) ^ 2 * g2 x - deriv (deriv g2) x = 0 := by
    have h := op_polyTrig (3 * Real.pi / 2) (A := fun _ => K₂) (A' := fun _ => 0)
      (A'' := fun _ => 0) (B := fun _ => L₂) (B' := fun _ => 0) (B'' := fun _ => 0)
      (fun _ => hasDerivAt_const _ K₂) (fun _ => hasDerivAt_const _ 0)
      (fun _ => hasDerivAt_const _ L₂) (fun _ => hasDerivAt_const _ 0) x
    have hf : (fun y => K₂ * Real.sin (3 * Real.pi / 2 * y) +
        L₂ * Real.cos (3 * Real.pi / 2 * y)) = g2 := by
      ext y
      simp only [g2]
      ring_nf
    rw [hf] at h
    have h1 : -(3 * Real.pi / 2) ^ 2 * g2 x - deriv (deriv g2) x =
        (2 * (3 * Real.pi / 2) * 0 - 0) * Real.sin (3 * Real.pi / 2 * x) +
          (-2 * (3 * Real.pi / 2) * 0 - 0) * Real.cos (3 * Real.pi / 2 * x) := by
      simpa [g2, show 3 * Real.pi / 2 * x = 3 * Real.pi * x / 2 from by ring] using h
    rw [h1]
    ring
  have hd1 : deriv (fun y => g1 y + g2 y) = fun y => deriv g1 y + deriv g2 y := by
    ext y
    exact ((hg1_sm.differentiable (by decide) y).hasDerivAt.add
      (hg2_sm.differentiable (by decide) y).hasDerivAt).deriv
  have hd2 : deriv (deriv (fun y => g1 y + g2 y)) x = deriv (deriv g1) x + deriv (deriv g2) x := by
    rw [hd1]
    exact ((hg1_sm.differentiable_deriv_two x).hasDerivAt.add
      (hg2_sm.differentiable_deriv_two x).hasDerivAt).deriv
  change -(Real.pi ^ 2 / 4) * (g1 x + g2 x) - deriv (deriv (fun y => g1 y + g2 y)) x = _
  rw [hd2]
  have h1 : deriv (deriv g1) x = -(Real.pi ^ 2 / 4) * g1 x := by linarith
  have h2 : deriv (deriv g2) x = -(9 * Real.pi ^ 2 / 4) * g2 x := by linarith
  rw [h1, h2]
  dsimp only [g2]
  ring

private lemma burgersAsympRhs2_at_one : burgersAsympRhs2 1 = 0 := by
  simp only [burgersAsympRhs2, burgersAsympRhs2Param_eq, burgersAsympLam2]
  simp

private lemma burgersAsympRhs2_at_third_pos : 0 < burgersAsympRhs2 (1 / 3) := by
  simp only [burgersAsympRhs2, burgersAsympRhs2Param_eq, burgersAsympLam2]
  have harg : Real.pi * (1 / 3 : ℝ) / 2 = Real.pi / 6 := by ring
  rw [harg, Real.sin_pi_div_six, Real.cos_pi_div_six]
  have hval : (Real.pi * (1 - 1 / 3) / 8 - 5 * Real.pi * (1 - 1 / 3) ^ 3 / 24) * (1 / 2) +
      (-(3 / 8) * (1 - 1 / 3) ^ 2 - 1 / 8 - 1 / (2 * Real.pi ^ 2) - (-1 / 3 : ℝ)) *
        (Real.sqrt 3 / 2) =
      7 * Real.pi / 648 + Real.sqrt 3 * (1 / 48 - 1 / (4 * Real.pi ^ 2)) := by
    ring
  rw [hval]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt 3 := by positivity
  have hsqrt_lt : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h1 : (7 : ℝ) / 216 < 7 * Real.pi / 648 := by linarith
  have h2 : -(1 : ℝ) / 144 < 1 / 48 - 1 / (4 * Real.pi ^ 2) := by
    have hlt : 1 / (4 * Real.pi ^ 2) < 1 / 36 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have h3 : -(1 : ℝ) / 72 < Real.sqrt 3 * (1 / 48 - 1 / (4 * Real.pi ^ 2)) := by
    have ha : Real.sqrt 3 * (1 / 48 - 1 / (4 * Real.pi ^ 2)) > Real.sqrt 3 * (-1 / 144) :=
      mul_lt_mul_of_pos_left h2 hsqrt_pos
    have hb : Real.sqrt 3 * (-1 / 144 : ℝ) > 2 * (-1 / 144) := by nlinarith
    linarith
  linarith

/-- Refutation of the finite two-mode ansatz for $w_2$ in the Burgers expansion: there exist no
constants $K_1, K_2, L_1, L_2$ such that `burgersTwoModeAnsatz K L` solves
$\mathcal{L} w_2 = f_2$ on $[0, 1]$. -/
theorem not_exists_burgersAsympW2_twoMode :
    ¬ ∃ K L : ℕ → ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      burgersAsympOp (burgersTwoModeAnsatz K L) x = burgersAsympRhs2 x := by
  rintro ⟨K, L, h⟩
  have hfun : burgersTwoModeAnsatz K L = fun y =>
      K 1 * Real.sin (Real.pi * y / 2) + L 1 * Real.cos (Real.pi * y / 2) +
        (K 2 * Real.sin (3 * Real.pi * y / 2) + L 2 * Real.cos (3 * Real.pi * y / 2)) := by
    ext y
    simp only [burgersTwoModeAnsatz, show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} from rfl]
    rw [Finset.sum_pair (by decide)]
    push_cast
    ring_nf
  rw [hfun] at h
  have h13 := h (1 / 3) ⟨by norm_num, by norm_num⟩
  have h1 := h 1 ⟨by norm_num, by norm_num⟩
  rw [burgersAsympOp_twoMode] at h13 h1
  have hs13 : Real.sin (3 * Real.pi * (1 / 3) / 2) = 1 := by
    rw [show 3 * Real.pi * (1 / 3 : ℝ) / 2 = Real.pi / 2 from by ring, Real.sin_pi_div_two]
  have hc13 : Real.cos (3 * Real.pi * (1 / 3) / 2) = 0 := by
    rw [show 3 * Real.pi * (1 / 3 : ℝ) / 2 = Real.pi / 2 from by ring, Real.cos_pi_div_two]
  have hs1 : Real.sin (3 * Real.pi * 1 / 2) = -1 := by
    rw [show 3 * Real.pi * (1 : ℝ) / 2 = Real.pi + Real.pi / 2 from by ring,
      Real.sin_add_pi_div_two, Real.cos_pi]
  have hc1 : Real.cos (3 * Real.pi * 1 / 2) = 0 := by
    rw [show 3 * Real.pi * (1 : ℝ) / 2 = Real.pi + Real.pi / 2 from by ring,
      Real.cos_add_pi_div_two, Real.sin_pi, neg_zero]
  rw [hs13, hc13] at h13
  rw [hs1, hc1] at h1
  have hsum : burgersAsympRhs2 (1 / 3) + burgersAsympRhs2 1 = 0 := by linarith
  linarith [burgersAsympRhs2_at_one, burgersAsympRhs2_at_third_pos]

/-- Scalar four-parameter formulation of `not_exists_burgersAsympW2_twoMode`. -/
theorem not_exists_burgersAsympW2_twoMode_scalars :
    ¬ ∃ K₁ K₂ L₁ L₂ : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      burgersAsympOp (fun y => K₁ * Real.sin (Real.pi * y / 2) +
        L₁ * Real.cos (Real.pi * y / 2) +
        (K₂ * Real.sin (3 * Real.pi * y / 2) + L₂ * Real.cos (3 * Real.pi * y / 2))) x =
        burgersAsympRhs2 x := by
  rintro ⟨K₁, K₂, L₁, L₂, h⟩
  apply not_exists_burgersAsympW2_twoMode
  refine ⟨fun j => if j = 1 then K₁ else K₂, fun j => if j = 1 then L₁ else L₂, fun x hx => ?_⟩
  have heq : burgersTwoModeAnsatz (fun j => if j = 1 then K₁ else K₂)
      (fun j => if j = 1 then L₁ else L₂) = fun y =>
      K₁ * Real.sin (Real.pi * y / 2) + L₁ * Real.cos (Real.pi * y / 2) +
        (K₂ * Real.sin (3 * Real.pi * y / 2) + L₂ * Real.cos (3 * Real.pi * y / 2)) := by
    ext y
    simp only [burgersTwoModeAnsatz, show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} from rfl]
    rw [Finset.sum_pair (by decide)]
    simp only [ite_true, show (2 : ℕ) ≠ 1 from by decide, ite_false]
    push_cast
    ring_nf
  rw [heq]
  exact h x hx

private noncomputable def burgersA2 (x : ℝ) : ℝ :=
  (-Real.pi ^ (-3 : ℤ) + Real.pi⁻¹ / 6) + (Real.pi ^ (-3 : ℤ) - Real.pi⁻¹ / 3) * x +
    (Real.pi⁻¹ / 4) * x ^ 2 - (Real.pi⁻¹ / 12) * x ^ 3

private noncomputable def burgersA2' (x : ℝ) : ℝ :=
  (Real.pi ^ (-3 : ℤ) - Real.pi⁻¹ / 3) + (Real.pi⁻¹ / 2) * x - (Real.pi⁻¹ / 4) * x ^ 2

private noncomputable def burgersA2'' (x : ℝ) : ℝ :=
  Real.pi⁻¹ / 2 - (Real.pi⁻¹ / 2) * x

private noncomputable def burgersB2 (x : ℝ) : ℝ :=
  (Real.pi ^ (-2 : ℤ) / 2 - 1 / 12) * x + (-Real.pi ^ (-2 : ℤ) / 4 + 1 / 4) * x ^ 2 -
    (5 / 24) * x ^ 3 + (5 / 96) * x ^ 4

private noncomputable def burgersB2' (x : ℝ) : ℝ :=
  (Real.pi ^ (-2 : ℤ) / 2 - 1 / 12) + (-Real.pi ^ (-2 : ℤ) / 2 + 1 / 2) * x -
    (5 / 8) * x ^ 2 + (5 / 24) * x ^ 3

private noncomputable def burgersB2'' (x : ℝ) : ℝ :=
  (-Real.pi ^ (-2 : ℤ) / 2 + 1 / 2) - (5 / 4) * x + (5 / 8) * x ^ 2

private lemma hasDerivAt_burgersA2 : ∀ x, HasDerivAt burgersA2 (burgersA2' x) x := by
  intro x
  have h1 := ((hasDerivAt_id x).const_mul (Real.pi ^ (-3 : ℤ) - Real.pi⁻¹ / 3)).const_add
    (-Real.pi ^ (-3 : ℤ) + Real.pi⁻¹ / 6)
  have h2 := h1.add ((hasDerivAt_pow 2 x).const_mul (Real.pi⁻¹ / 4))
  have h3 := h2.sub ((hasDerivAt_pow 3 x).const_mul (Real.pi⁻¹ / 12))
  convert h3 using 1
  · ext y; simp only [burgersA2]; simp
  · simp only [burgersA2']; ring

private lemma hasDerivAt_burgersA2' : ∀ x, HasDerivAt burgersA2' (burgersA2'' x) x := by
  intro x
  have h1 := ((hasDerivAt_id x).const_mul (Real.pi⁻¹ / 2)).const_add
    (Real.pi ^ (-3 : ℤ) - Real.pi⁻¹ / 3)
  have h2 := h1.sub ((hasDerivAt_pow 2 x).const_mul (Real.pi⁻¹ / 4))
  convert h2 using 1
  · ext y; simp only [burgersA2']; simp
  · simp only [burgersA2'']; ring

private lemma hasDerivAt_burgersB2 : ∀ x, HasDerivAt burgersB2 (burgersB2' x) x := by
  intro x
  have h1 := ((hasDerivAt_id x).const_mul (Real.pi ^ (-2 : ℤ) / 2 - 1 / 12)).add
    ((hasDerivAt_pow 2 x).const_mul (-Real.pi ^ (-2 : ℤ) / 4 + 1 / 4))
  have h2 := h1.sub ((hasDerivAt_pow 3 x).const_mul (5 / 24 : ℝ))
  have h3 := h2.add ((hasDerivAt_pow 4 x).const_mul (5 / 96 : ℝ))
  convert h3 using 1
  · ext y; simp only [burgersB2]; simp
  · simp only [burgersB2']; ring

private lemma hasDerivAt_burgersB2' : ∀ x, HasDerivAt burgersB2' (burgersB2'' x) x := by
  intro x
  have h1 := ((hasDerivAt_id x).const_mul (-Real.pi ^ (-2 : ℤ) / 2 + 1 / 2)).const_add
    (Real.pi ^ (-2 : ℤ) / 2 - 1 / 12)
  have h2 := h1.sub ((hasDerivAt_pow 2 x).const_mul (5 / 8 : ℝ))
  have h3 := h2.add ((hasDerivAt_pow 3 x).const_mul (5 / 24 : ℝ))
  convert h3 using 1
  · ext y; simp only [burgersB2']; simp
  · simp only [burgersB2'']; ring

private lemma deriv_burgersAsympW2 (x : ℝ) :
    deriv burgersAsympW2 x =
      (burgersA2' x - (Real.pi / 2) * burgersB2 x) * Real.sin (Real.pi * x / 2) +
        (burgersB2' x + (Real.pi / 2) * burgersA2 x) * Real.cos (Real.pi * x / 2) := by
  have hd := deriv_polyTrig (Real.pi / 2) hasDerivAt_burgersA2 hasDerivAt_burgersB2 x
  have hfun : (fun y => burgersA2 y * Real.sin (Real.pi / 2 * y) +
      burgersB2 y * Real.cos (Real.pi / 2 * y)) = burgersAsympW2 := by
    ext y
    simp only [burgersAsympW2, burgersA2, burgersB2]
    ring_nf
  rw [hfun] at hd
  rw [hd]
  rw [show Real.pi / 2 * x = Real.pi * x / 2 from by ring]

/-- The repaired second-order Burgers correction $w_2$ is smooth ($C^\infty$). -/
theorem contDiff_burgersAsympW2 : ContDiff ℝ ⊤ burgersAsympW2 := by
  change ContDiff ℝ ⊤ (fun x =>
    ((-Real.pi ^ (-3 : ℤ) + Real.pi⁻¹ / 6) + (Real.pi ^ (-3 : ℤ) - Real.pi⁻¹ / 3) * x +
        (Real.pi⁻¹ / 4) * x ^ 2 - (Real.pi⁻¹ / 12) * x ^ 3) * Real.sin (Real.pi * x / 2) +
      ((Real.pi ^ (-2 : ℤ) / 2 - 1 / 12) * x + (-Real.pi ^ (-2 : ℤ) / 4 + 1 / 4) * x ^ 2 -
        (5 / 24) * x ^ 3 + (5 / 96) * x ^ 4) * Real.cos (Real.pi * x / 2))
  fun_prop

/-- The repaired second-order Burgers correction $w_2$ satisfies $\mathcal{L} w_2 = f_2$
identically on $\mathbb{R}$. -/
theorem burgersAsympW2_op_eq (x : ℝ) :
    burgersAsympOp burgersAsympW2 x = burgersAsympRhs2 x := by
  have hop := op_polyTrig (Real.pi / 2) hasDerivAt_burgersA2 hasDerivAt_burgersA2'
    hasDerivAt_burgersB2 hasDerivAt_burgersB2' x
  have hfun : (fun y => burgersA2 y * Real.sin (Real.pi / 2 * y) +
      burgersB2 y * Real.cos (Real.pi / 2 * y)) = burgersAsympW2 := by
    ext y
    simp only [burgersAsympW2, burgersA2, burgersB2]
    ring_nf
  rw [hfun] at hop
  rw [burgersAsympOp_def]
  have hop' : -(Real.pi ^ 2 / 4) * burgersAsympW2 x - deriv (deriv burgersAsympW2) x =
      (2 * (Real.pi / 2) * burgersB2' x - burgersA2'' x) * Real.sin (Real.pi / 2 * x) +
        (-2 * (Real.pi / 2) * burgersA2' x - burgersB2'' x) * Real.cos (Real.pi / 2 * x) := by
    rw [show -(Real.pi ^ 2 / 4) = -(Real.pi / 2) ^ 2 from by ring]
    simpa [burgersAsympW2, burgersA2, burgersB2,
      show Real.pi / 2 * x = Real.pi * x / 2 from by ring] using hop
  rw [hop']
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [burgersAsympRhs2, burgersAsympRhs2Param_eq, burgersAsympLam2, burgersA2',
    burgersA2'', burgersB2', burgersB2'', zpow_neg]
  rw [show Real.pi / 2 * x = Real.pi * x / 2 from by ring]
  field_simp
  ring

/-- The repaired second-order Burgers correction satisfies the mixed boundary conditions
$w_2'(0) = w_2(1) = 0$. -/
theorem burgersAsympW2_bc : deriv burgersAsympW2 0 = 0 ∧ burgersAsympW2 1 = 0 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor
  · rw [deriv_burgersAsympW2]
    simp only [mul_zero, zero_div, Real.sin_zero, Real.cos_zero, mul_one, zero_add]
    simp only [burgersA2, burgersB2', zpow_neg]
    field_simp
    ring
  · simp only [burgersAsympW2, mul_one, Real.sin_pi_div_two, Real.cos_pi_div_two, mul_zero,
      add_zero, zpow_neg]
    field_simp
    ring

/-- Adding any homogeneous kernel multiple $L_1 w_0$ to `burgersAsympW2` preserves
$\mathcal{L} w_2 = f_2$. -/
theorem burgersAsympW2_add_hom_op_eq (L₁ x : ℝ) :
    burgersAsympOp (fun y => burgersAsympW2 y + L₁ * burgersAsympW0 y) x =
      burgersAsympRhs2 x := by
  have hw2_sm : ContDiff ℝ 2 burgersAsympW2 := contDiff_burgersAsympW2.of_le (by simp)
  have hw0_sm : ContDiff ℝ 2 burgersAsympW0 := by
    change ContDiff ℝ 2 (fun y => Real.cos (Real.pi * y / 2))
    fun_prop
  have hd1 : deriv (fun y => burgersAsympW2 y + L₁ * burgersAsympW0 y) =
      fun y => deriv burgersAsympW2 y + L₁ * deriv burgersAsympW0 y := by
    ext y
    exact ((hw2_sm.differentiable (by decide) y).hasDerivAt.add
      ((hw0_sm.differentiable (by decide) y).hasDerivAt.const_mul L₁)).deriv
  have hd2 : deriv (deriv (fun y => burgersAsympW2 y + L₁ * burgersAsympW0 y)) x =
      deriv (deriv burgersAsympW2) x + L₁ * deriv (deriv burgersAsympW0) x := by
    rw [hd1]
    exact ((hw2_sm.differentiable_deriv_two x).hasDerivAt.add
      ((hw0_sm.differentiable_deriv_two x).hasDerivAt.const_mul L₁)).deriv
  have h2 := burgersAsympW2_op_eq x
  have h0 := burgersAsympW0_op_eq x
  rw [burgersAsympOp_def] at h2 h0 ⊢
  rw [hd2]
  calc
    -(Real.pi ^ 2 / 4) * (burgersAsympW2 x + L₁ * burgersAsympW0 x) -
        (deriv (deriv burgersAsympW2) x + L₁ * deriv (deriv burgersAsympW0) x)
      = (-(Real.pi ^ 2 / 4) * burgersAsympW2 x - deriv (deriv burgersAsympW2) x) +
          L₁ * (-(Real.pi ^ 2 / 4) * burgersAsympW0 x - deriv (deriv burgersAsympW0) x) := by ring
    _ = burgersAsympRhs2 x + L₁ * 0 := by rw [h2, h0]
    _ = burgersAsympRhs2 x := by ring

/-- Adding any homogeneous kernel multiple $L_1 w_0$ to `burgersAsympW2` preserves the mixed
boundary conditions. -/
theorem burgersAsympW2_add_hom_bc (L₁ : ℝ) :
    deriv (fun y => burgersAsympW2 y + L₁ * burgersAsympW0 y) 0 = 0 ∧
      (fun y => burgersAsympW2 y + L₁ * burgersAsympW0 y) 1 = 0 := by
  have hw2_sm : ContDiff ℝ 2 burgersAsympW2 := contDiff_burgersAsympW2.of_le (by simp)
  have hw0_sm : ContDiff ℝ 2 burgersAsympW0 := by
    change ContDiff ℝ 2 (fun y => Real.cos (Real.pi * y / 2))
    fun_prop
  have hd0 : deriv (fun y => burgersAsympW2 y + L₁ * burgersAsympW0 y) 0 =
      deriv burgersAsympW2 0 + L₁ * deriv burgersAsympW0 0 :=
    ((hw2_sm.differentiable (by decide) 0).hasDerivAt.add
      ((hw0_sm.differentiable (by decide) 0).hasDerivAt.const_mul L₁)).deriv
  constructor
  · rw [hd0, burgersAsympW2_bc.1, burgersAsympW0_bc.1]
    ring
  · dsimp only
    rw [burgersAsympW2_bc.2, burgersAsympW0_bc.2]
    ring

/-- Three-term asymptotic eigenvalue approximation for the unit-viscosity Burgers problem. -/
def burgersAsympApproxLam (c : ℝ) : ℝ :=
  burgersAsympLam0 + burgersAsympLam1 * c + burgersAsympLam2 * c ^ 2

/-- Three-term asymptotic eigenfunction approximation for the unit-viscosity Burgers problem. -/
def burgersAsympApproxW (c x : ℝ) : ℝ :=
  burgersAsympW0 x + c * burgersAsympW1 x + c ^ 2 * burgersAsympW2 x

/-- The Burgers asymptotic eigenfunction approximation satisfies mixed boundary conditions. -/
theorem burgersAsympApproxW_bc (c : ℝ) :
    deriv (burgersAsympApproxW c) 0 = 0 ∧ burgersAsympApproxW c 1 = 0 := by
  have hw0_sm : ContDiff ℝ 2 burgersAsympW0 := by
    change ContDiff ℝ 2 (fun y => Real.cos (Real.pi * y / 2))
    fun_prop
  have hw1_sm : ContDiff ℝ 2 burgersAsympW1 := by
    change ContDiff ℝ 2 (fun y => -(1 / Real.pi) * (1 - y) * Real.sin (Real.pi * y / 2) -
      (1 / 4) * (y ^ 2 - 2 * y - 4 / Real.pi ^ 2) * Real.cos (Real.pi * y / 2))
    fun_prop
  have hw2_sm : ContDiff ℝ 2 burgersAsympW2 := contDiff_burgersAsympW2.of_le (by simp)
  have hd0 : deriv (burgersAsympApproxW c) 0 =
      deriv burgersAsympW0 0 + c * deriv burgersAsympW1 0 + c ^ 2 * deriv burgersAsympW2 0 := by
    change deriv (fun y => burgersAsympW0 y + c * burgersAsympW1 y + c ^ 2 * burgersAsympW2 y) 0 = _
    exact (((hw0_sm.differentiable (by decide) 0).hasDerivAt.add
      ((hw1_sm.differentiable (by decide) 0).hasDerivAt.const_mul c)).add
      ((hw2_sm.differentiable (by decide) 0).hasDerivAt.const_mul (c ^ 2))).deriv
  constructor
  · rw [hd0, burgersAsympW0_bc.1, burgersAsympW1_bc.1, burgersAsympW2_bc.1]
    ring
  · simp only [burgersAsympApproxW, burgersAsympW0_bc.2, burgersAsympW1_bc.2, burgersAsympW2_bc.2]
    ring

private lemma pi_inv_bounds :
    Real.pi⁻¹ ≤ 1 / 3 ∧ (Real.pi ^ 2)⁻¹ ≤ 1 / 9 ∧ (Real.pi ^ 3)⁻¹ ≤ 1 / 27 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hpi3 : (27 : ℝ) < Real.pi ^ 3 := by nlinarith
  exact ⟨inv_le_of_inv_le₀ (by norm_num) (by linarith),
    inv_le_of_inv_le₀ (by norm_num) (by linarith),
    inv_le_of_inv_le₀ (by norm_num) (by linarith)⟩

private lemma burgersA2_abs_le {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : |burgersA2 x| ≤ 1 := by
  obtain ⟨h1p, _, h3p⟩ := pi_inv_bounds
  have ⟨hx0, hx1⟩ := hx
  have hp1 : 0 ≤ Real.pi⁻¹ := by positivity
  have hp3 : 0 ≤ (Real.pi ^ 3)⁻¹ := by positivity
  have hx2 : x ^ 2 ≤ 1 := by nlinarith
  have hx3 : x ^ 3 ≤ 1 := by nlinarith
  have hz3 : Real.pi ^ (-3 : ℤ) = (Real.pi ^ 3)⁻¹ := by
    rw [show (-3 : ℤ) = -(3 : ℕ) from rfl, zpow_neg, zpow_natCast]
  simp only [burgersA2, hz3]
  have ha1 : -(1 / 9 : ℝ) ≤ (Real.pi ^ 3)⁻¹ - Real.pi⁻¹ / 3 := by linarith
  have ha2 : -(1 / 9 : ℝ) ≤ ((Real.pi ^ 3)⁻¹ - Real.pi⁻¹ / 3) * x := by
    have hm := mul_le_mul_of_nonneg_right ha1 hx0
    nlinarith
  have ha3 : -(1 / 36 : ℝ) ≤ -(Real.pi⁻¹ / 12 * x ^ 3) := by nlinarith
  have ha4 : 0 ≤ Real.pi⁻¹ / 6 + Real.pi⁻¹ / 4 * x ^ 2 := by positivity
  have hb1 : ((Real.pi ^ 3)⁻¹ - Real.pi⁻¹ / 3) * x ≤ 1 / 27 := by nlinarith
  have hb2 : Real.pi⁻¹ / 4 * x ^ 2 ≤ 1 / 12 := by nlinarith
  have hb3 : 0 ≤ Real.pi⁻¹ / 12 * x ^ 3 := by positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma burgersB2_abs_le {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : |burgersB2 x| ≤ 1 := by
  obtain ⟨_, h2p, _⟩ := pi_inv_bounds
  have ⟨hx0, hx1⟩ := hx
  have hp2 : 0 ≤ (Real.pi ^ 2)⁻¹ := by positivity
  have hx2 : x ^ 2 ≤ 1 := by nlinarith
  have hx3 : x ^ 3 ≤ 1 := by nlinarith
  have hx4 : x ^ 4 ≤ 1 := by nlinarith
  have hz2 : Real.pi ^ (-2 : ℤ) = (Real.pi ^ 2)⁻¹ := by
    rw [show (-2 : ℤ) = -(2 : ℕ) from rfl, zpow_neg, zpow_natCast]
  simp only [burgersB2, hz2]
  have ha1 : -(1 / 12 : ℝ) ≤ ((Real.pi ^ 2)⁻¹ / 2 - 1 / 12) * x := by
    have hm := mul_le_mul_of_nonneg_right
      (by linarith : -(1 / 12 : ℝ) ≤ (Real.pi ^ 2)⁻¹ / 2 - 1 / 12) hx0
    nlinarith
  have ha2 : 0 ≤ (-(Real.pi ^ 2)⁻¹ / 4 + 1 / 4) * x ^ 2 := mul_nonneg (by linarith) (sq_nonneg x)
  have ha3 : -(5 / 24 : ℝ) ≤ -(5 / 24 * x ^ 3) := by linarith
  have ha4 : 0 ≤ (5 / 96 : ℝ) * x ^ 4 := by positivity
  have hb1 : ((Real.pi ^ 2)⁻¹ / 2 - 1 / 12) * x ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hx0
  have hb2 : (-(Real.pi ^ 2)⁻¹ / 4 + 1 / 4) * x ^ 2 ≤ 1 / 4 := by
    nlinarith [show -(Real.pi ^ 2)⁻¹ / 4 + 1 / 4 ≤ 1 / 4 by linarith]
  have hb3 : 0 ≤ (5 / 24 : ℝ) * x ^ 3 := by positivity
  have hb4 : (5 / 96 : ℝ) * x ^ 4 ≤ 5 / 96 := by linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma burgersA2'_abs_le {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : |burgersA2' x| ≤ 1 := by
  obtain ⟨h1p, _, h3p⟩ := pi_inv_bounds
  have ⟨hx0, hx1⟩ := hx
  have hp1 : 0 ≤ Real.pi⁻¹ := by positivity
  have hp3 : 0 ≤ (Real.pi ^ 3)⁻¹ := by positivity
  have hx2 : x ^ 2 ≤ 1 := by nlinarith
  have hz3 : Real.pi ^ (-3 : ℤ) = (Real.pi ^ 3)⁻¹ := by
    rw [show (-3 : ℤ) = -(3 : ℕ) from rfl, zpow_neg, zpow_natCast]
  simp only [burgersA2', hz3]
  have ha1 : 0 ≤ (Real.pi ^ 3)⁻¹ + Real.pi⁻¹ / 2 * x := by positivity
  have ha2 : -(1 / 12 : ℝ) ≤ -(Real.pi⁻¹ / 4 * x ^ 2) := by nlinarith
  have hb1 : Real.pi⁻¹ / 2 * x ≤ 1 / 6 := by nlinarith
  have hb2 : 0 ≤ Real.pi⁻¹ / 4 * x ^ 2 := by positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma burgersB2'_abs_le {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : |burgersB2' x| ≤ 1 := by
  obtain ⟨_, h2p, _⟩ := pi_inv_bounds
  have ⟨hx0, hx1⟩ := hx
  have hp2 : 0 ≤ (Real.pi ^ 2)⁻¹ := by positivity
  have hx2 : x ^ 2 ≤ 1 := by nlinarith
  have hx3 : x ^ 3 ≤ 1 := by nlinarith
  have hz2 : Real.pi ^ (-2 : ℤ) = (Real.pi ^ 2)⁻¹ := by
    rw [show (-2 : ℤ) = -(2 : ℕ) from rfl, zpow_neg, zpow_natCast]
  simp only [burgersB2', hz2]
  have hp_pos : 0 ≤ -(Real.pi ^ 2)⁻¹ / 2 + 1 / 2 := by linarith
  have h1 : (-(Real.pi ^ 2)⁻¹ / 2 + 1 / 2) * x ≤ 1 / 2 := by nlinarith
  have h1_lo : 0 ≤ (-(Real.pi ^ 2)⁻¹ / 2 + 1 / 2) * x := mul_nonneg hp_pos hx0
  have h2 : -(5 / 8 : ℝ) ≤ -(5 / 8 * x ^ 2) := by linarith
  have h2_nn : 0 ≤ 5 / 8 * x ^ 2 := by positivity
  have h3 : 5 / 24 * x ^ 3 ≤ 5 / 24 := by linarith
  have h3_nn : 0 ≤ 5 / 24 * x ^ 3 := by positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma burgersAsymp_modes_bounds {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |burgersAsympW0 x| ≤ 1 ∧ |deriv burgersAsympW0 x| ≤ 2 ∧
      |burgersAsympW1 x| ≤ 1 ∧ |deriv burgersAsympW1 x| ≤ 1 ∧
      |burgersAsympW2 x| ≤ 2 ∧ |deriv burgersAsympW2 x| ≤ 6 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hx0 : 0 ≤ x := hx.1
  have hx1 : x ≤ 1 := hx.2
  have hw0 : |burgersAsympW0 x| ≤ 1 := Real.abs_cos_le_one _
  have hdw0 : |deriv burgersAsympW0 x| ≤ 2 := by
    rw [deriv_burgersAsympW0, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    calc
      Real.pi / 2 * |Real.sin (Real.pi * x / 2)| ≤ 2 * 1 := by
        gcongr
        · linarith [Real.pi_lt_four]
        · exact Real.abs_sin_le_one _
      _ = 2 := by norm_num
  have hw1 : |burgersAsympW1 x| ≤ 1 := by
    have hp1 : |-(1 / Real.pi) * (1 - x)| ≤ 1 / 3 := by
      rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
      have h1r : 1 / Real.pi ≤ 1 / 3 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have h1x : |1 - x| ≤ 1 := (abs_le_of_Icc_b hx).2
      calc
        1 / Real.pi * |1 - x| ≤ (1 / 3) * 1 := mul_le_mul h1r h1x (abs_nonneg _) (by norm_num)
        _ = 1 / 3 := by norm_num
    have hp2 : |(1 / 4 : ℝ) * (x ^ 2 - 2 * x - 4 / Real.pi ^ 2)| ≤ 1 / 2 := by
      have hlo : -2 ≤ x ^ 2 - 2 * x - 4 / Real.pi ^ 2 := by
        have h1 : -1 ≤ x ^ 2 - 2 * x := by nlinarith
        have h2 : 4 / Real.pi ^ 2 ≤ 4 / 9 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        linarith
      have hhi : x ^ 2 - 2 * x - 4 / Real.pi ^ 2 ≤ 2 := by
        have h1 : x ^ 2 - 2 * x ≤ 0 := by nlinarith
        have h2 : 0 ≤ 4 / Real.pi ^ 2 := by positivity
        linarith
      have hpoly : |x ^ 2 - 2 * x - 4 / Real.pi ^ 2| ≤ 2 := abs_le.mpr ⟨hlo, hhi⟩
      rw [abs_mul, abs_of_nonneg (by norm_num)]
      linarith
    have htri := abs_sub (-(1 / Real.pi) * (1 - x) * Real.sin (Real.pi * x / 2))
      ((1 / 4) * (x ^ 2 - 2 * x - 4 / Real.pi ^ 2) * Real.cos (Real.pi * x / 2))
    rw [abs_mul, abs_mul] at htri
    calc
      |burgersAsympW1 x|
        = |-(1 / Real.pi) * (1 - x) * Real.sin (Real.pi * x / 2) -
            (1 / 4) * (x ^ 2 - 2 * x - 4 / Real.pi ^ 2) * Real.cos (Real.pi * x / 2)| := rfl
      _ ≤ |-(1 / Real.pi) * (1 - x)| * |Real.sin (Real.pi * x / 2)| +
          |(1 / 4) * (x ^ 2 - 2 * x - 4 / Real.pi ^ 2)| * |Real.cos (Real.pi * x / 2)| := by
          simpa [abs_mul] using htri
      _ ≤ (1 / 3) * 1 + (1 / 2) * 1 := by
          gcongr <;> [exact Real.abs_sin_le_one _; exact Real.abs_cos_le_one _]
      _ ≤ 1 := by norm_num
  have hdw1 : |deriv burgersAsympW1 x| ≤ 1 := by
    rw [deriv_burgersAsympW1]
    have hlo : -1 ≤ 1 / (2 * Real.pi) + (Real.pi / 8) * (x ^ 2 - 2 * x) := by
      have h1 : -1 ≤ x ^ 2 - 2 * x := by nlinarith
      have h2 : -(1 / 2 : ℝ) < (Real.pi / 8) * (x ^ 2 - 2 * x) := by
        nlinarith [Real.pi_lt_four]
      have h3 : 0 < 1 / (2 * Real.pi) := by positivity
      linarith
    have hhi : 1 / (2 * Real.pi) + (Real.pi / 8) * (x ^ 2 - 2 * x) ≤ 1 := by
      have h1 : x ^ 2 - 2 * x ≤ 0 := by nlinarith
      have h2 : (Real.pi / 8) * (x ^ 2 - 2 * x) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) h1
      have h3 : 1 / (2 * Real.pi) ≤ 1 / 6 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    rw [abs_mul]
    calc
      |1 / (2 * Real.pi) + (Real.pi / 8) * (x ^ 2 - 2 * x)| * |Real.sin (Real.pi * x / 2)|
        ≤ 1 * 1 := by
          gcongr
          · exact abs_le.mpr ⟨hlo, hhi⟩
          · exact Real.abs_sin_le_one _
      _ = 1 := by norm_num
  have ha : |burgersA2 x| ≤ 1 := burgersA2_abs_le hx
  have hb : |burgersB2 x| ≤ 1 := burgersB2_abs_le hx
  have ha' : |burgersA2' x| ≤ 1 := burgersA2'_abs_le hx
  have hb' : |burgersB2' x| ≤ 1 := burgersB2'_abs_le hx
  have hw2 : |burgersAsympW2 x| ≤ 2 := by
    have hfun : burgersAsympW2 x =
        burgersA2 x * Real.sin (Real.pi * x / 2) + burgersB2 x * Real.cos (Real.pi * x / 2) := by
      simp [burgersAsympW2, burgersA2, burgersB2]
    rw [hfun]
    have htri := abs_add_le (burgersA2 x * Real.sin (Real.pi * x / 2))
      (burgersB2 x * Real.cos (Real.pi * x / 2))
    rw [abs_mul, abs_mul] at htri
    calc
      |burgersA2 x * Real.sin (Real.pi * x / 2) + burgersB2 x * Real.cos (Real.pi * x / 2)|
        ≤ |burgersA2 x| * |Real.sin (Real.pi * x / 2)| +
          |burgersB2 x| * |Real.cos (Real.pi * x / 2)| := htri
      _ ≤ 1 * 1 + 1 * 1 := by gcongr <;> [exact Real.abs_sin_le_one _; exact Real.abs_cos_le_one _]
      _ = 2 := by norm_num
  have hdw2 : |deriv burgersAsympW2 x| ≤ 6 := by
    rw [deriv_burgersAsympW2]
    have hpihalf : |Real.pi / 2| ≤ 2 := by
      rw [abs_of_nonneg (by positivity)]
      linarith [Real.pi_lt_four]
    have hc1 : |burgersA2' x - (Real.pi / 2) * burgersB2 x| ≤ 3 := by
      have hm : |(Real.pi / 2) * burgersB2 x| ≤ 2 := by
        rw [abs_mul]
        calc
          |Real.pi / 2| * |burgersB2 x| ≤ 2 * 1 := by gcongr
          _ = 2 := by norm_num
      linarith [abs_sub (burgersA2' x) ((Real.pi / 2) * burgersB2 x)]
    have hc2 : |burgersB2' x + (Real.pi / 2) * burgersA2 x| ≤ 3 := by
      have hm : |(Real.pi / 2) * burgersA2 x| ≤ 2 := by
        rw [abs_mul]
        calc
          |Real.pi / 2| * |burgersA2 x| ≤ 2 * 1 := by gcongr
          _ = 2 := by norm_num
      linarith [abs_add_le (burgersB2' x) ((Real.pi / 2) * burgersA2 x)]
    have htri := abs_add_le
      ((burgersA2' x - (Real.pi / 2) * burgersB2 x) * Real.sin (Real.pi * x / 2))
      ((burgersB2' x + (Real.pi / 2) * burgersA2 x) * Real.cos (Real.pi * x / 2))
    rw [abs_mul, abs_mul] at htri
    calc
      |(burgersA2' x - (Real.pi / 2) * burgersB2 x) * Real.sin (Real.pi * x / 2) +
          (burgersB2' x + (Real.pi / 2) * burgersA2 x) * Real.cos (Real.pi * x / 2)|
        ≤ |burgersA2' x - (Real.pi / 2) * burgersB2 x| * |Real.sin (Real.pi * x / 2)| +
          |burgersB2' x + (Real.pi / 2) * burgersA2 x| * |Real.cos (Real.pi * x / 2)| := htri
      _ ≤ 3 * 1 + 3 * 1 := by gcongr <;> [exact Real.abs_sin_le_one _; exact Real.abs_cos_le_one _]
      _ = 6 := by norm_num
  exact ⟨hw0, hdw0, hw1, hdw1, hw2, hdw2⟩

/-- Uniform $O(c^3)$ eigenvalue-problem residual bound for the three-term Burgers asymptotic
expansion on $c \in [0, 1]$ and $x \in [0, 1]$. -/
theorem burgersAsymp_residual_bound :
    ∃ C₁ ≥ 0, ∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |deriv (deriv (burgersAsympApproxW c)) x -
          burgersAsympSteady c x * deriv (burgersAsympApproxW c) x -
          deriv (burgersAsympSteady c) x * burgersAsympApproxW c x -
          burgersAsympApproxLam c * burgersAsympApproxW c x| ≤
        C₁ * c ^ 3 := by
  have hw0_sm : ContDiff ℝ 2 burgersAsympW0 := by
    change ContDiff ℝ 2 (fun y => Real.cos (Real.pi * y / 2))
    fun_prop
  have hw1_sm : ContDiff ℝ 2 burgersAsympW1 := by
    change ContDiff ℝ 2 (fun y => -(1 / Real.pi) * (1 - y) * Real.sin (Real.pi * y / 2) -
      (1 / 4) * (y ^ 2 - 2 * y - 4 / Real.pi ^ 2) * Real.cos (Real.pi * y / 2))
    fun_prop
  have hw2_sm : ContDiff ℝ 2 burgersAsympW2 := contDiff_burgersAsympW2.of_le (by simp)
  refine ⟨24, by norm_num, fun c hc x hx => ?_⟩
  have hc0 : 0 ≤ c := hc.1
  have hc1 : c ≤ 1 := hc.2
  have hd1 : ∀ y, deriv (burgersAsympApproxW c) y =
      deriv burgersAsympW0 y + c * deriv burgersAsympW1 y + c ^ 2 * deriv burgersAsympW2 y := by
    intro y
    change deriv (fun z => burgersAsympW0 z + c * burgersAsympW1 z + c ^ 2 * burgersAsympW2 z) y = _
    exact (((hw0_sm.differentiable (by decide) y).hasDerivAt.add
      ((hw1_sm.differentiable (by decide) y).hasDerivAt.const_mul c)).add
      ((hw2_sm.differentiable (by decide) y).hasDerivAt.const_mul (c ^ 2))).deriv
  have hd2 : deriv (deriv (burgersAsympApproxW c)) x =
      deriv (deriv burgersAsympW0) x + c * deriv (deriv burgersAsympW1) x +
        c ^ 2 * deriv (deriv burgersAsympW2) x := by
    have hfun : deriv (burgersAsympApproxW c) = fun y =>
        deriv burgersAsympW0 y + c * deriv burgersAsympW1 y + c ^ 2 * deriv burgersAsympW2 y :=
      funext hd1
    rw [hfun]
    exact (((hw0_sm.differentiable_deriv_two x).hasDerivAt.add
      ((hw1_sm.differentiable_deriv_two x).hasDerivAt.const_mul c)).add
      ((hw2_sm.differentiable_deriv_two x).hasDerivAt.const_mul (c ^ 2))).deriv
  have hop0 : deriv (deriv burgersAsympW0) x = burgersAsympLam0 * burgersAsympW0 x := by
    have h := burgersAsympW0_op_eq x
    rw [burgersAsympOp_def] at h
    simp only [burgersAsympLam0]
    linarith
  have hop1 : deriv (deriv burgersAsympW1) x =
      burgersAsympLam0 * burgersAsympW1 x - burgersAsympRhs1 x := by
    have h := burgersAsympW1_op_eq x
    rw [burgersAsympOp_def] at h
    simp only [burgersAsympLam0]
    linarith
  have hop2 : deriv (deriv burgersAsympW2) x =
      burgersAsympLam0 * burgersAsympW2 x - burgersAsympRhs2 x := by
    have h := burgersAsympW2_op_eq x
    rw [burgersAsympOp_def] at h
    simp only [burgersAsympLam0]
    linarith
  let Ru := burgersAsympSteady c x - ((1 - x) * c - (1 / 6) * (1 - x) ^ 3 * c ^ 2)
  let Rdu := deriv (burgersAsympSteady c) x - (-c + (1 / 2) * (1 - x) ^ 2 * c ^ 2)
  have hRu : |Ru| ≤ (1 / 30) * c ^ 3 := burgersAsymp_potential_taylor_bound hc0 hx
  have hRdu : |Rdu| ≤ (1 / 6) * c ^ 3 := burgersAsymp_potential_deriv_taylor_bound hc0 hx
  let T1 := -((1 - x) * deriv burgersAsympW2 x -
    (1 / 6) * (1 - x) ^ 3 * deriv burgersAsympW1 x -
    (1 / 6) * (1 - x) ^ 3 * c * deriv burgersAsympW2 x)
  let T2 := -burgersAsympW2 x + (1 / 2) * (1 - x) ^ 2 * burgersAsympW1 x +
    (1 / 2) * (1 - x) ^ 2 * c * burgersAsympW2 x
  let T3 := burgersAsympLam1 * burgersAsympW2 x + burgersAsympLam2 * burgersAsympW1 x +
    burgersAsympLam2 * c * burgersAsympW2 x
  have hdecomp : deriv (deriv (burgersAsympApproxW c)) x -
      burgersAsympSteady c x * deriv (burgersAsympApproxW c) x -
      deriv (burgersAsympSteady c) x * burgersAsympApproxW c x -
      burgersAsympApproxLam c * burgersAsympApproxW c x =
      -Ru * deriv (burgersAsympApproxW c) x - Rdu * burgersAsympApproxW c x +
      c ^ 3 * (T1 - T2 - T3) := by
    rw [hd2, hd1 x, hop0, hop1, hop2]
    simp only [T1, T2, T3, Ru, Rdu, burgersAsympApproxW, burgersAsympApproxLam, burgersAsympRhs1,
      burgersAsympRhs1Param, burgersAsympRhs2, burgersAsympRhs2Param]
    ring
  obtain ⟨hw0, hdw0, hw1, hdw1, hw2, hdw2⟩ := burgersAsymp_modes_bounds hx
  have h1x : |1 - x| ≤ 1 := (abs_le_of_Icc_b hx).2
  have h1x2 : |(1 - x) ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) h1x
  have h1x3 : |(1 - x) ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) h1x
  have hc2 : c ^ 2 ≤ 1 := by nlinarith
  have hdW : |deriv (burgersAsympApproxW c) x| ≤ 9 := by
    rw [hd1 x]
    have htri := abs_add_le (deriv burgersAsympW0 x + c * deriv burgersAsympW1 x)
      (c ^ 2 * deriv burgersAsympW2 x)
    have htri0 := abs_add_le (deriv burgersAsympW0 x) (c * deriv burgersAsympW1 x)
    rw [abs_mul, abs_of_nonneg hc0] at htri0
    rw [abs_mul, abs_of_nonneg (sq_nonneg c)] at htri
    have hmul1 : c * |deriv burgersAsympW1 x| ≤ 1 := by
      calc c * |deriv burgersAsympW1 x| ≤ 1 * 1 := by gcongr
        _ = 1 := by norm_num
    have hmul2 : c ^ 2 * |deriv burgersAsympW2 x| ≤ 6 := by
      calc c ^ 2 * |deriv burgersAsympW2 x| ≤ 1 * 6 := by gcongr
        _ = 6 := by norm_num
    linarith
  have hW : |burgersAsympApproxW c x| ≤ 4 := by
    simp only [burgersAsympApproxW]
    have htri := abs_add_le (burgersAsympW0 x + c * burgersAsympW1 x) (c ^ 2 * burgersAsympW2 x)
    have htri0 := abs_add_le (burgersAsympW0 x) (c * burgersAsympW1 x)
    rw [abs_mul, abs_of_nonneg hc0] at htri0
    rw [abs_mul, abs_of_nonneg (sq_nonneg c)] at htri
    have hmul1 : c * |burgersAsympW1 x| ≤ 1 := by
      calc c * |burgersAsympW1 x| ≤ 1 * 1 := by gcongr
        _ = 1 := by norm_num
    have hmul2 : c ^ 2 * |burgersAsympW2 x| ≤ 2 := by
      calc c ^ 2 * |burgersAsympW2 x| ≤ 1 * 2 := by gcongr
        _ = 2 := by norm_num
    linarith
  have hpoly1 : |T1| ≤ 8 := by
    dsimp only [T1]
    rw [abs_neg]
    have ha1 : |(1 - x) * deriv burgersAsympW2 x| ≤ 6 := by
      rw [abs_mul]
      calc |1 - x| * |deriv burgersAsympW2 x| ≤ 1 * 6 := by gcongr
        _ = 6 := by norm_num
    have ha2 : |(1 / 6 : ℝ) * (1 - x) ^ 3 * deriv burgersAsympW1 x| ≤ 1 / 6 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
      calc (1 / 6 : ℝ) * |(1 - x) ^ 3| * |deriv burgersAsympW1 x| ≤ (1 / 6) * 1 * 1 := by gcongr
        _ = 1 / 6 := by norm_num
    have ha3 : |(1 / 6 : ℝ) * (1 - x) ^ 3 * c * deriv burgersAsympW2 x| ≤ 1 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg hc0]
      calc (1 / 6 : ℝ) * |(1 - x) ^ 3| * c * |deriv burgersAsympW2 x| ≤ (1 / 6) * 1 * 1 * 6 := by
            gcongr
        _ = 1 := by norm_num
    have ht1 := abs_sub ((1 - x) * deriv burgersAsympW2 x)
      ((1 / 6) * (1 - x) ^ 3 * deriv burgersAsympW1 x)
    have ht2 := abs_sub ((1 - x) * deriv burgersAsympW2 x -
      (1 / 6) * (1 - x) ^ 3 * deriv burgersAsympW1 x)
      ((1 / 6) * (1 - x) ^ 3 * c * deriv burgersAsympW2 x)
    linarith
  have hpoly2 : |T2| ≤ 4 := by
    dsimp only [T2]
    have ha1 : |-burgersAsympW2 x| ≤ 2 := by simpa [abs_neg] using hw2
    have ha2 : |(1 / 2 : ℝ) * (1 - x) ^ 2 * burgersAsympW1 x| ≤ 1 / 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
      calc (1 / 2 : ℝ) * |(1 - x) ^ 2| * |burgersAsympW1 x| ≤ (1 / 2) * 1 * 1 := by gcongr
        _ = 1 / 2 := by norm_num
    have ha3 : |(1 / 2 : ℝ) * (1 - x) ^ 2 * c * burgersAsympW2 x| ≤ 1 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg hc0]
      calc (1 / 2 : ℝ) * |(1 - x) ^ 2| * c * |burgersAsympW2 x| ≤ (1 / 2) * 1 * 1 * 2 := by gcongr
        _ = 1 := by norm_num
    have ht1 := abs_add_le (-burgersAsympW2 x) ((1 / 2) * (1 - x) ^ 2 * burgersAsympW1 x)
    have ht2 := abs_add_le (-burgersAsympW2 x + (1 / 2) * (1 - x) ^ 2 * burgersAsympW1 x)
      ((1 / 2) * (1 - x) ^ 2 * c * burgersAsympW2 x)
    linarith
  have hpoly3 : |T3| ≤ 4 := by
    dsimp only [T3]
    have ha1 : |burgersAsympLam1 * burgersAsympW2 x| ≤ 3 := by
      rw [abs_mul, show |burgersAsympLam1| = 3 / 2 from by norm_num [burgersAsympLam1]]; linarith
    have ha2 : |burgersAsympLam2 * burgersAsympW1 x| ≤ 1 / 3 := by
      rw [abs_mul, show |burgersAsympLam2| = 1 / 3 from by norm_num [burgersAsympLam2]]; linarith
    have ha3 : |burgersAsympLam2 * c * burgersAsympW2 x| ≤ 2 / 3 := by
      rw [abs_mul, abs_mul, show |burgersAsympLam2| = 1 / 3 from by norm_num [burgersAsympLam2],
        abs_of_nonneg hc0]
      calc (1 / 3 : ℝ) * c * |burgersAsympW2 x| ≤ (1 / 3) * 1 * 2 := by gcongr
        _ = 2 / 3 := by norm_num
    have ht1 := abs_add_le (burgersAsympLam1 * burgersAsympW2 x)
      (burgersAsympLam2 * burgersAsympW1 x)
    have ht2 := abs_add_le (burgersAsympLam1 * burgersAsympW2 x +
      burgersAsympLam2 * burgersAsympW1 x) (burgersAsympLam2 * c * burgersAsympW2 x)
    linarith
  have hc3_nonneg : 0 ≤ c ^ 3 := pow_nonneg hc0 3
  have htA : |-Ru * deriv (burgersAsympApproxW c) x| ≤ (3 / 10) * c ^ 3 := by
    rw [abs_mul, abs_neg]
    calc |Ru| * |deriv (burgersAsympApproxW c) x| ≤ ((1 / 30) * c ^ 3) * 9 := by gcongr
      _ = (3 / 10) * c ^ 3 := by ring
  have htB : |Rdu * burgersAsympApproxW c x| ≤ (2 / 3) * c ^ 3 := by
    rw [abs_mul]
    calc |Rdu| * |burgersAsympApproxW c x| ≤ ((1 / 6) * c ^ 3) * 4 := by gcongr
      _ = (2 / 3) * c ^ 3 := by ring
  have htC : |c ^ 3 * (T1 - T2 - T3)| ≤ 16 * c ^ 3 := by
    rw [abs_mul, abs_of_nonneg hc3_nonneg]
    have hsum : |T1 - T2 - T3| ≤ 16 := by
      linarith [abs_sub T1 T2, abs_sub (T1 - T2) T3]
    calc c ^ 3 * |T1 - T2 - T3| ≤ c ^ 3 * 16 := by gcongr
      _ = 16 * c ^ 3 := by ring
  rw [hdecomp]
  have hmain1 := abs_sub (-Ru * deriv (burgersAsympApproxW c) x) (Rdu * burgersAsympApproxW c x)
  have hmain2 := abs_add_le (-Ru * deriv (burgersAsympApproxW c) x - Rdu * burgersAsympApproxW c x)
    (c ^ 3 * (T1 - T2 - T3))
  linarith

end Papers.arxiv_2407_19707
