module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Herty, Kai Hinzmann, Siegfried
   Müller, and Ferdinand Thein, "Numerical Boundary Control of Multi-Dimensional Hyperbolic
   Equations", arXiv:2410.21890 (v1), https://arxiv.org/abs/2410.21890. Original paper copyright
   (c) 2024 Michael Herty, Kai Hinzmann, Siegfried Müller, and Ferdinand Thein, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2410_21890.ContinuousLyapunov

import PaperLib.Analysis.Spectral.WeightedRobinSteklov.Trace
import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.BoundedVariation.Convex

/-!
# Two-Dimensional Analytical Benchmark Configuration and Non-Vacuity Witnesses

This module formalizes the two-dimensional analytical benchmark configuration from Section 4.2 of
`arXiv:2410.21890v1`:

* The open box `euclideanOpenBox` and open unit square $\Omega = (0, 1)^2 \subset \mathbb{R}^2$
  (`unitSquare2D`), proved to have locally finite De Giorgi perimeter via convex perimeter bounds.
* The $2 \times 2$ constant diagonal advection system $\mathbf{a}_1 = (4, 2)$,
  $\mathbf{a}_2 = (2, -2)$ with $\mathbf{B} \equiv \mathbf{0}$, linear Lyapunov weight exponents
  $\mu_1, \mu_2$, and smooth initial profile $\mathbf{w}_0(\mathbf{x}) = (\sin(2\pi x_1)
  \sin(2\pi x_2), \sin(2\pi x_1)\sin(2\pi x_2))$.
* Exact derivation of the boundary feedback control law $u(t) = \sqrt{I(t) / (6(e - 1))}$
  achieving equality in the boundary Lyapunov dissipation inequality.
* Explicit nonzero $2 \times 2$ smooth intended-domain witnesses (`testEigenmodeSolution`) on both
  `unitSquare2D` and the bounded Lipschitz unit disk $B(0, 1) \subset \mathbb{R}^2$.

## Main declarations

* `Papers.arxiv_2410_21890.euclideanOpenBox`, `Papers.arxiv_2410_21890.unitSquare2D`,
  `Papers.arxiv_2410_21890.hasLocallyFinitePerimeterOn_unitSquare2D`: open box domains and
  locally finite perimeter of $(0, 1)^2$.
* `Papers.arxiv_2410_21890.pt2D`, `Papers.arxiv_2410_21890.testAdvA`,
  `Papers.arxiv_2410_21890.testReactionB`, `Papers.arxiv_2410_21890.testMu`,
  `Papers.arxiv_2410_21890.testInitialW₀`: benchmark advection matrices, Lyapunov weight
  exponents, and initial profile.
* `Papers.arxiv_2410_21890.testMu_satisfies_lyapunov_pde`: verification of the spatial Lyapunov
  weight identity for all $C_L \in \mathbb{R}$.
* `Papers.arxiv_2410_21890.testOutflowFlux2D`, `Papers.arxiv_2410_21890.testInflowFlux2D`,
  `Papers.arxiv_2410_21890.testFeedbackControlScalar`,
  `Papers.arxiv_2410_21890.testInflowFlux2D_eq_six_exp_mul_sq`,
  `Papers.arxiv_2410_21890.testFeedbackControlScalar_inflow_eq_outflow`: boundary Lyapunov fluxes
  and exact feedback dissipation balance.
* `Papers.arxiv_2410_21890.testEigenmodeSolution`,
  `Papers.arxiv_2410_21890.exists_nonvacuous_witness_unitSquare2D`,
  `Papers.arxiv_2410_21890.exists_nonvacuous_witness_ball2D`: joint non-vacuity witnesses on
  $(0, 1)^2$ and $B(0, 1)$.

## Source correspondence

* `AIMS_HHMT-arxiv-v1.tex` (`arXiv:2410.21890v1`), Section 4.2
  (`\label{sec:SimRes}`, lines 1475–1527):
  `unitSquare2D`, `hasLocallyFinitePerimeterOn_unitSquare2D`, `testAdvA`, `testReactionB`,
  `testMu`, `testInitialW₀`, `testInitialW₀_eq_zero_on_boundary`,
  `testMu_satisfies_lyapunov_pde`, `testOutflowFlux2D`, `testInflowFlux2D`,
  `testFeedbackControlScalar`, `testInflowFlux2D_eq_six_exp_mul_sq`,
  `testFeedbackControlScalar_inflow_eq_outflow`, `testEigenmodeSolution`,
  `exists_nonvacuous_witness_unitSquare2D`, `exists_nonvacuous_witness_ball2D`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2410_21890

open Filter InnerProductSpace MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace Matrix NNReal Topology intervalIntegral

section BenchmarkConfig2D

/-- Open axis-aligned box $\prod_{k=0}^{d-1} (a_k, b_k) \subseteq \mathbb{R}^d$. -/
def euclideanOpenBox {d : ℕ} (aBar bBar : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ k : Fin d, x k ∈ Ioo (aBar k) (bBar k)}

/-- Definitional unfolding of `euclideanOpenBox`. -/
theorem euclideanOpenBox_def {d : ℕ} (aBar bBar : Fin d → ℝ) :
    euclideanOpenBox aBar bBar = {x | ∀ k : Fin d, x k ∈ Ioo (aBar k) (bBar k)} := rfl

@[simp, grind =]
theorem mem_euclideanOpenBox {d : ℕ} {aBar bBar : Fin d → ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ euclideanOpenBox aBar bBar ↔ ∀ k : Fin d, x k ∈ Ioo (aBar k) (bBar k) := Iff.rfl

/-- Every `euclideanOpenBox` is open in `EuclideanSpace ℝ (Fin d)`. -/
theorem isOpen_euclideanOpenBox {d : ℕ} (aBar bBar : Fin d → ℝ) :
    IsOpen (euclideanOpenBox aBar bBar) := by
  have heq : euclideanOpenBox aBar bBar =
      ⋂ k : Fin d, (EuclideanSpace.proj k) ⁻¹' Ioo (aBar k) (bBar k) := by ext x; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun k ↦ isOpen_Ioo.preimage (EuclideanSpace.proj k).continuous

/-- Every `euclideanOpenBox` is bounded in `EuclideanSpace ℝ (Fin d)`. -/
theorem isBounded_euclideanOpenBox {d : ℕ} (aBar bBar : Fin d → ℝ) :
    Bornology.IsBounded (euclideanOpenBox aBar bBar) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨Real.sqrt (∑ k : Fin d, (|aBar k| + |bBar k|) ^ 2), fun x hx ↦ ?_⟩
  rw [mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg x), EuclideanSpace.norm_sq_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [Real.norm_eq_abs]
  have hk := hx k
  have habs : |x k| ≤ |aBar k| + |bBar k| := by
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le (aBar k), abs_nonneg (bBar k), hk.1],
      by linarith [abs_nonneg (aBar k), le_abs_self (bBar k), hk.2]⟩
  exact pow_le_pow_left₀ (abs_nonneg _) habs 2

/-- Every `euclideanOpenBox` is convex in `EuclideanSpace ℝ (Fin d)`. -/
theorem convex_euclideanOpenBox {d : ℕ} (aBar bBar : Fin d → ℝ) :
    Convex ℝ (euclideanOpenBox aBar bBar) :=
  fun _ hx _ hy _ _ hα hβ hαβ k ↦ (convex_Ioo (aBar k) (bBar k)) (hx k) (hy k) hα hβ hαβ

/-- Every `euclideanOpenBox` has locally finite De Giorgi perimeter in $\mathbb{R}^d$. -/
theorem hasLocallyFinitePerimeterOn_euclideanOpenBox {d : ℕ} (aBar bBar : Fin d → ℝ) :
    PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn volume (⊤ : Opens _)
      (euclideanOpenBox aBar bBar) :=
  PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn.of_perimeter_ne_top
    (isOpen_euclideanOpenBox aBar bBar).measurableSet.nullMeasurableSet
    ((convex_euclideanOpenBox aBar bBar).perimeter_lt_top
      (isBounded_euclideanOpenBox aBar bBar)).ne

/-- Open unit square $\Omega = (0, 1) \times (0, 1) \subset \mathbb{R}^2$. -/
def unitSquare2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  euclideanOpenBox (fun _ ↦ 0) (fun _ ↦ 1)

/-- Definitional unfolding of `unitSquare2D`. -/
theorem unitSquare2D_def :
    unitSquare2D = euclideanOpenBox (fun _ ↦ 0) (fun _ ↦ 1) := rfl

/-- `unitSquare2D` is open in $\mathbb{R}^2$. -/
theorem isOpen_unitSquare2D : IsOpen unitSquare2D :=
  isOpen_euclideanOpenBox _ _

/-- `unitSquare2D` is bounded in $\mathbb{R}^2$. -/
theorem isBounded_unitSquare2D : Bornology.IsBounded unitSquare2D :=
  isBounded_euclideanOpenBox _ _

/-- `unitSquare2D` has locally finite De Giorgi perimeter in $\mathbb{R}^2$. -/
theorem hasLocallyFinitePerimeterOn_unitSquare2D :
    PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn volume (⊤ : Opens _)
      unitSquare2D :=
  hasLocallyFinitePerimeterOn_euclideanOpenBox _ _

/-- Planar point constructor $(x_1, x_2) \in \mathbb{R}^2$ in `EuclideanSpace ℝ (Fin 2)`. -/
def pt2D (x₁ x₂ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  x₁ • EuclideanSpace.single 0 1 + x₂ • EuclideanSpace.single 1 1

@[simp, grind =]
theorem pt2D_zero (x₁ x₂ : ℝ) : pt2D x₁ x₂ 0 = x₁ := by
  simp [pt2D]

@[simp, grind =]
theorem pt2D_one (x₁ x₂ : ℝ) : pt2D x₁ x₂ 1 = x₂ := by
  simp [pt2D]

/-- `unitSquare2D` is nonempty (containing the center $(1/2, 1/2)$). -/
theorem nonempty_unitSquare2D : unitSquare2D.Nonempty := by
  refine ⟨pt2D (1 / 2) (1 / 2), fun k ↦ ?_⟩
  fin_cases k <;> simp <;> norm_num

/-- Two-component constant characteristic velocity vectors $\mathbf{a}_1 = (4, 2)$ and
$\mathbf{a}_2 = (2, -2)$ on $\mathbb{R}^2$ corresponding to
$\mathbf{A}^{(1)} = \mathrm{diag}(4, 2)$ and $\mathbf{A}^{(2)} = \mathrm{diag}(2, -2)$. -/
def testAdvA (i : Fin 2) (_ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if i = 0 then pt2D 4 2 else pt2D 2 (-2)

@[simp]
theorem testAdvA_zero_zero (x : EuclideanSpace ℝ (Fin 2)) : testAdvA 0 x 0 = 4 := by
  simp [testAdvA]

@[simp]
theorem testAdvA_zero_one (x : EuclideanSpace ℝ (Fin 2)) : testAdvA 0 x 1 = 2 := by
  simp [testAdvA]

@[simp]
theorem testAdvA_one_zero (x : EuclideanSpace ℝ (Fin 2)) : testAdvA 1 x 0 = 2 := by
  simp [testAdvA]

@[simp]
theorem testAdvA_one_one (x : EuclideanSpace ℝ (Fin 2)) : testAdvA 1 x 1 = -2 := by
  simp [testAdvA]

/-- Zero $2 \times 2$ reaction matrix field $\mathbf{B} \equiv \mathbf{0}$ of the two-dimensional
benchmark configuration. -/
def testReactionB (_ : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ := 0

/-- Linear Lyapunov exponent functions $\mu_1(\mathbf{x}) = x_2 - (\frac{1}{2} + \frac{C_L}{4}) x_1$
and $\mu_2(\mathbf{x}) = x_2 + (1 - \frac{C_L}{2}) x_1$ on $\mathbb{R}^2$. -/
def testMu (C_L : ℝ) (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if i = 0 then x 1 - (1 / 2 + C_L / 4) * x 0 else x 1 + (1 - C_L / 2) * x 0

@[simp, grind =]
theorem testMu_zero (C_L : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    testMu C_L 0 x = x 1 - (1 / 2 + C_L / 4) * x 0 := rfl

@[simp, grind =]
theorem testMu_one (C_L : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    testMu C_L 1 x = x 1 + (1 - C_L / 2) * x 0 := rfl

/-- Smooth benchmark initial profile $w_i(0, \mathbf{x}) = \sin(2\pi x_1)\sin(2\pi x_2)$ ($i = 1,
2$) on $\mathbb{R}^2$. -/
def testInitialW₀ (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let val := Real.sin (2 * Real.pi * x 0) * Real.sin (2 * Real.pi * x 1)
  pt2D val val

/-- `testInitialW₀` vanishes identically along the boundary edges of the unit square
$(0, 1)^2$ and is nonzero at the center $(1/4, 1/4) \in (0, 1)^2$. -/
theorem testInitialW₀_eq_zero_on_boundary :
    (∀ s : ℝ, testInitialW₀ (pt2D 0 s) = 0 ∧ testInitialW₀ (pt2D 1 s) = 0 ∧
      testInitialW₀ (pt2D s 0) = 0 ∧ testInitialW₀ (pt2D s 1) = 0) ∧
    pt2D (1 / 4) (1 / 4) ∈ unitSquare2D ∧
    testInitialW₀ (pt2D (1 / 4) (1 / 4)) 0 = 1 := by
  refine ⟨fun s ↦ ?_, fun k ↦ ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · ext k
      fin_cases k <;>
        simp [testInitialW₀, Real.sin_two_pi]
  · fin_cases k <;> simp <;> norm_num
  · simp only [testInitialW₀, pt2D_zero, pt2D_one, Fin.isValue, one_div]
    rw [show 2 * Real.pi * 4⁻¹ = Real.pi / 2 by ring, Real.sin_pi_div_two, one_mul]

/-- Both linear exponent functions `testMu C_L 0` and `testMu C_L 1` satisfy the exact spatial
Lyapunov weight identity $\langle \mathbf{a}_i(\mathbf{x}), \nabla \mu_i(\mathbf{x}) \rangle +
\mathrm{div}\,\mathbf{a}_i(\mathbf{x}) + \mathbf{0}_{ii} = -C_L$ at every point $\mathbf{x} \in
\mathbb{R}^2$ and for every rate parameter $C_L \in \mathbb{R}$. -/
theorem testMu_satisfies_lyapunov_pde (C_L : ℝ) (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪testAdvA i x, ∇ (testMu C_L i) x⟫_ℝ + TauCeti.PDE.pointwiseDiv (testAdvA i) x +
      (0 : Matrix (Fin 2) (Fin 2) ℝ) i i = -C_L := by
  have hdiv : TauCeti.PDE.pointwiseDiv (testAdvA i) x = 0 := by
    change TauCeti.PDE.pointwiseDiv (fun _ ↦ if i = 0 then pt2D 4 2 else pt2D 2 (-2)) x = 0
    exact TauCeti.PDE.pointwiseDiv_const _ x
  rw [hdiv, inner_gradient_eq_sum_fderiv_single (testAdvA i x), Fin.sum_univ_two]
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · have hfd : HasFDerivAt (testMu C_L 0) (p1 - (1 / 2 + C_L / 4) • p0) x :=
      p1.hasFDerivAt.sub (p0.hasFDerivAt.const_smul (1 / 2 + C_L / 4))
    rw [hfd.fderiv]
    simp only [testAdvA_zero_zero, testAdvA_zero_one, sub_apply,
      smul_apply, p0, p1, PiLp.proj_apply, EuclideanSpace.single, PiLp.single_apply, smul_eq_mul,
      Matrix.zero_apply]
    norm_num; ring
  · have hfd : HasFDerivAt (testMu C_L 1) (p1 + (1 - C_L / 2) • p0) x :=
      p1.hasFDerivAt.add (p0.hasFDerivAt.const_smul (1 - C_L / 2))
    rw [hfd.fderiv]
    simp only [testAdvA_one_zero, testAdvA_one_one, add_apply, smul_apply, p0, p1,
      PiLp.proj_apply, EuclideanSpace.single, PiLp.single_apply, smul_eq_mul, Matrix.zero_apply]
    norm_num; ring

/-- Outflow boundary Lyapunov flux integral
$I(t) = \sum_{i=1}^2 \int_{\Gamma_i^+} w_i(t, \mathbf{x})^2 (\mathbf{a}_i \cdot \mathbf{n})
\exp(\mu_i(\mathbf{x})) \, d\sigma$ on the unit square $(0, 1)^2$, where
$\Gamma_1^+ = (\{1\} \times [0, 1]) \cup ([0, 1] \times \{1\})$ and
$\Gamma_2^+ = ([0, 1] \times \{0\}) \cup (\{1\} \times [0, 1])$. -/
def testOutflowFlux2D (C_L : ℝ)
    (w : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..1, 4 * (w t (pt2D 1 s) 0) ^ 2 * Real.exp (testMu C_L 0 (pt2D 1 s))) +
  (∫ s in (0 : ℝ)..1, 2 * (w t (pt2D s 1) 0) ^ 2 * Real.exp (testMu C_L 0 (pt2D s 1))) +
  (∫ s in (0 : ℝ)..1, 2 * (w t (pt2D s 0) 1) ^ 2 * Real.exp (testMu C_L 1 (pt2D s 0))) +
  (∫ s in (0 : ℝ)..1, 2 * (w t (pt2D 1 s) 1) ^ 2 * Real.exp (testMu C_L 1 (pt2D 1 s)))

/-- Nonnegativity of `testOutflowFlux2D`. -/
theorem testOutflowFlux2D_nonneg (C_L : ℝ)
    (w : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    0 ≤ testOutflowFlux2D C_L w t := by
  unfold testOutflowFlux2D
  refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_ <;>
    exact intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ by positivity

/-- Unsigned inflow boundary Lyapunov flux integral
$-\sum_{i=1}^2 \int_{\Gamma_i^-} u_i(t, \mathbf{x})^2 (\mathbf{a}_i \cdot \mathbf{n})
\exp(\mu_i(\mathbf{x})) \, d\sigma$ on the unit square $(0, 1)^2$, where
$\Gamma_1^- = (\{0\} \times [0, 1]) \cup ([0, 1] \times \{0\})$ and
$\Gamma_2^- = (\{0\} \times [0, 1]) \cup ([0, 1] \times \{1\})$. -/
def testInflowFlux2D (C_L : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..1, 4 * (u t (pt2D 0 s) 0) ^ 2 * Real.exp (testMu C_L 0 (pt2D 0 s))) +
  (∫ s in (0 : ℝ)..1, 2 * (u t (pt2D s 0) 0) ^ 2 * Real.exp (testMu C_L 0 (pt2D s 0))) +
  (∫ s in (0 : ℝ)..1, 2 * (u t (pt2D 0 s) 1) ^ 2 * Real.exp (testMu C_L 1 (pt2D 0 s))) +
  (∫ s in (0 : ℝ)..1, 2 * (u t (pt2D s 1) 1) ^ 2 * Real.exp (testMu C_L 1 (pt2D s 1)))

/-- Scalar boundary feedback control law $u(t) = \sqrt{\frac{I(t)}{6(e - 1)}}$ prescribed on
$\mathcal{C}_1 = \mathcal{C}_2 = \{0\} \times [0, 1]$. -/
def testFeedbackControlScalar (I_val : ℝ) : ℝ :=
  Real.sqrt (I_val / (6 * (Real.exp 1 - 1)))

/-- Strict positivity of the denominator $6(e - 1)$ in `testFeedbackControlScalar`. -/
theorem six_mul_exp_one_sub_one_pos : 0 < 6 * (Real.exp 1 - 1) := by
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  linarith

/-- Exact evaluation of `testInflowFlux2D`: when $u_1 = u_2 = u_{\mathrm{val}}$ on
$\mathcal{C}_1 = \mathcal{C}_2 = \{0\} \times [0, 1]$ and $u_1 = 0$ on
$\mathcal{Z}_1 = [0, 1] \times \{0\}$, $u_2 = 0$ on $\mathcal{Z}_2 = [0, 1] \times \{1\}$, the
inflow Lyapunov flux equals $6(e - 1) u_{\mathrm{val}}^2$ independently of $C_L$. -/
theorem testInflowFlux2D_eq_six_exp_mul_sq (C_L u_val t : ℝ)
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hC₀ : ∀ s ∈ Icc (0 : ℝ) 1, u t (pt2D 0 s) 0 = u_val)
    (hC₁ : ∀ s ∈ Icc (0 : ℝ) 1, u t (pt2D 0 s) 1 = u_val)
    (hZ₀ : ∀ s ∈ Icc (0 : ℝ) 1, u t (pt2D s 0) 0 = 0)
    (hZ₁ : ∀ s ∈ Icc (0 : ℝ) 1, u t (pt2D s 1) 1 = 0) :
    testInflowFlux2D C_L u t = 6 * (Real.exp 1 - 1) * u_val ^ 2 := by
  have h1 : ∫ s in (0 : ℝ)..1, 4 * (u t (pt2D 0 s) 0) ^ 2 * Real.exp (testMu C_L 0 (pt2D 0 s)) =
      4 * u_val ^ 2 * (Real.exp 1 - 1) := by
    have hc : ∫ s in (0 : ℝ)..1,
        4 * (u t (pt2D 0 s) 0) ^ 2 * Real.exp (testMu C_L 0 (pt2D 0 s)) =
        ∫ s in (0 : ℝ)..1, (4 * u_val ^ 2) * Real.exp s :=
      intervalIntegral.integral_congr (by
        rw [uIcc_of_le zero_le_one]
        intro s hs; simp [hC₀ s hs])
    rw [hc, intervalIntegral.integral_const_mul, integral_exp, Real.exp_zero]
  have h2 : ∫ s in (0 : ℝ)..1, 2 * (u t (pt2D s 0) 0) ^ 2 * Real.exp (testMu C_L 0 (pt2D s 0)) =
      0 := by
    have hc : ∫ s in (0 : ℝ)..1,
        2 * (u t (pt2D s 0) 0) ^ 2 * Real.exp (testMu C_L 0 (pt2D s 0)) =
        ∫ _ in (0 : ℝ)..1, (0 : ℝ) :=
      intervalIntegral.integral_congr (by
        rw [uIcc_of_le zero_le_one]
        intro s hs; simp [hZ₀ s hs])
    rw [hc, intervalIntegral.integral_zero]
  have h3 : ∫ s in (0 : ℝ)..1, 2 * (u t (pt2D 0 s) 1) ^ 2 * Real.exp (testMu C_L 1 (pt2D 0 s)) =
      2 * u_val ^ 2 * (Real.exp 1 - 1) := by
    have hc : ∫ s in (0 : ℝ)..1,
        2 * (u t (pt2D 0 s) 1) ^ 2 * Real.exp (testMu C_L 1 (pt2D 0 s)) =
        ∫ s in (0 : ℝ)..1, (2 * u_val ^ 2) * Real.exp s :=
      intervalIntegral.integral_congr (by
        rw [uIcc_of_le zero_le_one]
        intro s hs; simp [hC₁ s hs])
    rw [hc, intervalIntegral.integral_const_mul, integral_exp, Real.exp_zero]
  have h4 : ∫ s in (0 : ℝ)..1, 2 * (u t (pt2D s 1) 1) ^ 2 * Real.exp (testMu C_L 1 (pt2D s 1)) =
      0 := by
    have hc : ∫ s in (0 : ℝ)..1,
        2 * (u t (pt2D s 1) 1) ^ 2 * Real.exp (testMu C_L 1 (pt2D s 1)) =
        ∫ _ in (0 : ℝ)..1, (0 : ℝ) :=
      intervalIntegral.integral_congr (by
        rw [uIcc_of_le zero_le_one]
        intro s hs; simp [hZ₁ s hs])
    rw [hc, intervalIntegral.integral_zero]
  unfold testInflowFlux2D
  rw [h1, h2, h3, h4]; ring

/-- Prescribing $u_1 = u_2 = \mathrm{testFeedbackControlScalar}(I(t))$ on
$\mathcal{C}_1 = \mathcal{C}_2 = \{0\} \times [0, 1]$ and $0$ on $\mathcal{Z}_1, \mathcal{Z}_2$
achieves exact equality `testInflowFlux2D C_L u t = testOutflowFlux2D C_L w t` in the boundary
Lyapunov dissipation condition. -/
theorem testFeedbackControlScalar_inflow_eq_outflow (C_L t : ℝ)
    {u w : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hC₀ : ∀ s ∈ Icc (0 : ℝ) 1,
      u t (pt2D 0 s) 0 = testFeedbackControlScalar (testOutflowFlux2D C_L w t))
    (hC₁ : ∀ s ∈ Icc (0 : ℝ) 1,
      u t (pt2D 0 s) 1 = testFeedbackControlScalar (testOutflowFlux2D C_L w t))
    (hZ₀ : ∀ s ∈ Icc (0 : ℝ) 1, u t (pt2D s 0) 0 = 0)
    (hZ₁ : ∀ s ∈ Icc (0 : ℝ) 1, u t (pt2D s 1) 1 = 0) :
    testInflowFlux2D C_L u t = testOutflowFlux2D C_L w t := by
  rw [testInflowFlux2D_eq_six_exp_mul_sq C_L _ t hC₀ hC₁ hZ₀ hZ₁]
  unfold testFeedbackControlScalar
  have hden : 0 < 6 * (Real.exp 1 - 1) := six_mul_exp_one_sub_one_pos
  have hnn : 0 ≤ testOutflowFlux2D C_L w t / (6 * (Real.exp 1 - 1)) :=
    div_nonneg (testOutflowFlux2D_nonneg C_L w t) hden.le
  rw [Real.sq_sqrt hnn, mul_div_cancel₀ _ hden.ne']

/-! #### Explicit $2 \times 2$ intended-domain non-vacuity witnesses -/

/-- Explicit smooth nonzero $2 \times 2$ traveling-decay solution
$w_1(t, \mathbf{x}) = \exp(-4 t + x_1)$, $w_2(t, \mathbf{x}) = \exp(-6 t + 2 x_1 - x_2)$ of the
benchmark diagonal hyperbolic system $\mathbf{a}_1 = (4, 2)$, $\mathbf{a}_2 = (2, -2)$,
$\mathbf{B} = \mathbf{0}$ on $\mathbb{R}^2$. -/
def testEigenmodeSolution (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  pt2D (Real.exp (-4 * t + x 0)) (Real.exp (-6 * t + 2 * x 0 - x 1))

@[simp]
theorem testEigenmodeSolution_zero (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    testEigenmodeSolution t x 0 = Real.exp (-4 * t + x 0) := by
  simp [testEigenmodeSolution]

@[simp]
theorem testEigenmodeSolution_one (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    testEigenmodeSolution t x 1 = Real.exp (-6 * t + 2 * x 0 - x 1) := by
  simp [testEigenmodeSolution]

private lemma contDiff_uncurry_testEigenmodeSolution :
    ContDiff ℝ (⊤ : ℕ∞ω) (Function.uncurry testEigenmodeSolution) := by
  have heq : Function.uncurry testEigenmodeSolution = fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-4 * p.1 + (EuclideanSpace.proj (0 : Fin 2)) p.2) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      Real.exp (-6 * p.1 + 2 * (EuclideanSpace.proj (0 : Fin 2)) p.2 -
        (EuclideanSpace.proj (1 : Fin 2)) p.2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext ⟨t, x⟩ k; simp [testEigenmodeSolution, pt2D]
  rw [heq]
  fun_prop

private lemma isHyperbolicIBVPSolution_testEigenmodeSolution
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (T : ℝ) :
    IsHyperbolicIBVPSolution Ω T testAdvA testReactionB
      (testEigenmodeSolution 0) testEigenmodeSolution testEigenmodeSolution := by
  refine ⟨⟨univ, isOpen_univ, subset_univ _,
    contDiff_uncurry_testEigenmodeSolution.contDiffOn.of_le (by simp)⟩, ?_,
    fun _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩
  intro t _ x _ i
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · have hdt : HasDerivAt (fun τ ↦ testEigenmodeSolution τ x 0)
        ((-4) * Real.exp (-4 * t + x 0)) t := by
      simp only [testEigenmodeSolution_zero]
      have hlin : HasDerivAt (fun τ : ℝ ↦ -4 * τ + x 0) (-4) t := by
        simpa using ((hasDerivAt_id t).const_mul (-4)).add_const (x 0)
      simpa [mul_comm] using hlin.exp
    have hdx : HasFDerivAt (fun y ↦ testEigenmodeSolution t y 0)
        (Real.exp (-4 * t + x 0) • p0) x := by
      simp only [testEigenmodeSolution_zero]
      have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -4 * t + y 0) p0 x := by
        rw [← zero_add p0]
        exact ((hasFDerivAt_const (-4 * t) x).add p0.hasFDerivAt).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      exact (Real.hasDerivAt_exp (-4 * t + x 0)).comp_hasFDerivAt x hlin
    rw [hdt.deriv, hdx.fderiv]
    simp [testReactionB, p0]
  · have hdt : HasDerivAt (fun τ ↦ testEigenmodeSolution τ x 1)
        ((-6) * Real.exp (-6 * t + 2 * x 0 - x 1)) t := by
      simp only [testEigenmodeSolution_one]
      have hlin : HasDerivAt (fun τ : ℝ ↦ -6 * τ + 2 * x 0 - x 1) (-6) t := by
        simpa using (((hasDerivAt_id t).const_mul (-6)).add_const (2 * x 0)).sub_const (x 1)
      simpa [mul_comm] using hlin.exp
    have hdx : HasFDerivAt (fun y ↦ testEigenmodeSolution t y 1)
        (Real.exp (-6 * t + 2 * x 0 - x 1) • ((2 : ℝ) • p0 - p1)) x := by
      simp only [testEigenmodeSolution_one]
      have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -6 * t + 2 * y 0 - y 1)
          ((2 : ℝ) • p0 - p1) x := by
        rw [← zero_add ((2 : ℝ) • p0 - p1), ← add_sub_assoc]
        exact (((hasFDerivAt_const (-6 * t) x).add (p0.hasFDerivAt.const_smul (2 : ℝ))).sub
          p1.hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      exact (Real.hasDerivAt_exp (-6 * t + 2 * x 0 - x 1)).comp_hasFDerivAt x hlin
    rw [hdt.deriv, hdx.fderiv]
    simp [testReactionB, p0, p1]; ring

private lemma nonvacuous_witness_aux
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hper : PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn volume (⊤ : Opens _) Ω)
    (hne : Ω.Nonempty)
    (T : ℝ) :
    IsHyperbolicIBVPSolution Ω T testAdvA testReactionB
      (testEigenmodeSolution 0) testEigenmodeSolution testEigenmodeSolution ∧
    0 < lyapunovFunctional Ω (testMu 3) testEigenmodeSolution 0 ∧
    (∀ t ∈ Ico 0 T,
      - ∑ i : Fin 2, ∫ x in inflowBoundary Ω testAdvA i,
          (testEigenmodeSolution t x i) ^ 2 *
            ⟪testAdvA i x, TauCeti.outerNormal volume (⊤ : Opens _) Ω x⟫_ℝ *
            Real.exp (testMu 3 i x) ∂μHE[1] ≤
        ∑ i : Fin 2, ∫ x in outflowBoundary Ω testAdvA i,
          (testEigenmodeSolution t x i) ^ 2 *
            ⟪testAdvA i x, TauCeti.outerNormal volume (⊤ : Opens _) Ω x⟫_ℝ *
            Real.exp (testMu 3 i x) ∂μHE[1]) ∧
    (∀ t ∈ Ico 0 T,
      DifferentiableAt ℝ (lyapunovFunctional Ω (testMu 3) testEigenmodeSolution) t ∧
      deriv (lyapunovFunctional Ω (testMu 3) testEigenmodeSolution) t ≤
        -3 * lyapunovFunctional Ω (testMu 3) testEigenmodeSolution t ∧
      lyapunovFunctional Ω (testMu 3) testEigenmodeSolution t ≤
        Real.exp (-3 * t) * lyapunovFunctional Ω (testMu 3) testEigenmodeSolution 0) := by
  have hsol := isHyperbolicIBVPSolution_testEigenmodeSolution Ω T
  have ha_cd : ∀ i : Fin 2, ContDiff ℝ 1 (testAdvA i) := fun i ↦ by
    change ContDiff ℝ 1 (fun _ ↦ if i = 0 then pt2D 4 2 else pt2D 2 (-2))
    exact contDiff_const
  have hμ_cd : ∀ i : Fin 2, ContDiff ℝ 1 (testMu 3 i) := fun i ↦ by
    fin_cases i
    · change ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (EuclideanSpace.proj 1) x - (1 / 2 + (3 : ℝ) / 4) * (EuclideanSpace.proj 0) x)
      fun_prop
    · change ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (EuclideanSpace.proj 1) x + (1 - (3 : ℝ) / 2) * (EuclideanSpace.proj 0) x)
      fun_prop
  have hL0_pos : 0 < lyapunovFunctional Ω (testMu 3) testEigenmodeSolution 0 := by
    obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hx₀)
    set ρ := r / 2
    have hρ : 0 < ρ := half_pos hr
    have hcball_sub : closedBall x₀ ρ ⊆ Ω :=
      (closedBall_subset_ball (half_lt_self hr)).trans hball
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
      ∑ i : Fin 2, (testEigenmodeSolution 0 x i) ^ 2 * Real.exp (testMu 3 i x)
    have hg_cont : Continuous g := by
      refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
      have hwi : Continuous (fun x ↦ testEigenmodeSolution 0 x i) :=
        (EuclideanSpace.proj i).continuous.comp
          (contDiff_uncurry_testEigenmodeSolution.continuous.comp
            (continuous_const.prodMk continuous_id))
      exact (hwi.pow 2).mul (Real.continuous_exp.comp (hμ_cd i).continuous)
    have hg_pos : ∀ x, 0 < g x := fun x ↦ by
      simp only [g, Fin.sum_univ_two, testEigenmodeSolution_zero, testEigenmodeSolution_one]
      positivity
    obtain ⟨xm, _, hxm_min⟩ := (isCompact_closedBall x₀ ρ).exists_isMinOn
      (nonempty_closedBall.mpr hρ.le) hg_cont.continuousOn
    have hg_int_Ω : IntegrableOn g Ω volume :=
      (hg_cont.continuousOn.integrableOn_compact hbdd.isCompact_closure).mono_set subset_closure
    have hvol_pos : 0 < (volume (closedBall x₀ ρ)).toReal :=
      ENNReal.toReal_pos (measure_closedBall_pos volume x₀ hρ).ne' measure_closedBall_lt_top.ne
    calc 0 < (volume (closedBall x₀ ρ)).toReal * g xm := mul_pos hvol_pos (hg_pos xm)
      _ = ∫ _ in closedBall x₀ ρ, g xm := by
            rw [setIntegral_const, measureReal_def, smul_eq_mul]
      _ ≤ ∫ x in closedBall x₀ ρ, g x :=
            setIntegral_mono_on (integrableOn_const measure_closedBall_lt_top.ne)
              (hg_int_Ω.mono_set hcball_sub) measurableSet_closedBall fun x hx ↦ hxm_min hx
      _ ≤ lyapunovFunctional Ω (testMu 3) testEigenmodeSolution 0 :=
            setIntegral_mono_set hg_int_Ω (Eventually.of_forall fun x ↦ (hg_pos x).le)
              (Eventually.of_forall hcball_sub)
  have hBed_u : ∀ t ∈ Ico 0 T,
      - ∑ i : Fin 2, ∫ x in inflowBoundary Ω testAdvA i,
          (testEigenmodeSolution t x i) ^ 2 *
            ⟪testAdvA i x, TauCeti.outerNormal volume (⊤ : Opens _) Ω x⟫_ℝ *
            Real.exp (testMu 3 i x) ∂μHE[1] ≤
        ∑ i : Fin 2, ∫ x in outflowBoundary Ω testAdvA i,
          (testEigenmodeSolution t x i) ^ 2 *
            ⟪testAdvA i x, TauCeti.outerNormal volume (⊤ : Opens _) Ω x⟫_ℝ *
            Real.exp (testMu 3 i x) ∂μHE[1] := by
    intro t _
    suffices hsum_nn : ∀ i : Fin 2,
        0 ≤ (∫ x in inflowBoundary Ω testAdvA i,
              (testEigenmodeSolution t x i) ^ 2 *
                ⟪testAdvA i x, TauCeti.outerNormal volume (⊤ : Opens _) Ω x⟫_ℝ *
                Real.exp (testMu 3 i x) ∂μHE[1]) +
            (∫ x in outflowBoundary Ω testAdvA i,
              (testEigenmodeSolution t x i) ^ 2 *
                ⟪testAdvA i x, TauCeti.outerNormal volume (⊤ : Opens _) Ω x⟫_ℝ *
                Real.exp (testMu 3 i x) ∂μHE[1]) by
      have htot := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hsum_nn i
      rw [Finset.sum_add_distrib] at htot; linarith
    intro i
    let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
      ((testEigenmodeSolution t x i) ^ 2 * Real.exp (testMu 3 i x)) • testAdvA i x
    have hwi_cd : ContDiff ℝ 1 (fun x ↦ testEigenmodeSolution t x i) :=
      (EuclideanSpace.proj i).contDiff.comp
        ((contDiff_uncurry_testEigenmodeSolution.of_le (by simp)).comp
          (contDiff_const.prodMk contDiff_id))
    have hφ_cd : ContDiff ℝ 1 φ :=
      ((hwi_cd.pow 2).mul (Real.contDiff_exp.comp (hμ_cd i))).smul (ha_cd i)
    have hintR := integrableOn_reducedBoundary_inner_outerNormal hbdd isOpen_univ (subset_univ _)
      hφ_cd.continuous.continuousOn
    have hm_in := measurableSet_inflowBoundary (Ω := Ω) isOpen_univ (subset_univ _)
      (ha_cd i).continuous.continuousOn
    have hm_out := measurableSet_outflowBoundary (Ω := Ω) isOpen_univ (subset_univ _)
      (ha_cd i).continuous.continuousOn
    have hsplit : (∫ x in inflowBoundary Ω testAdvA i,
          (testEigenmodeSolution t x i) ^ 2 *
            ⟪testAdvA i x, TauCeti.outerNormal volume (⊤ : Opens _) Ω x⟫_ℝ *
            Real.exp (testMu 3 i x) ∂μHE[1]) +
        (∫ x in outflowBoundary Ω testAdvA i,
          (testEigenmodeSolution t x i) ^ 2 *
            ⟪testAdvA i x, TauCeti.outerNormal volume (⊤ : Opens _) Ω x⟫_ℝ *
            Real.exp (testMu 3 i x) ∂μHE[1]) =
        ∫ x in Ω, TauCeti.PDE.pointwiseDiv φ x := by
      rw [integral_pointwiseDiv_eq_reducedBoundary hΩ hbdd hper isOpen_univ (subset_univ _)
        hφ_cd.contDiffOn, ← inflowBoundary_union_outflowBoundary Ω testAdvA i,
        setIntegral_union (disjoint_inflowBoundary_outflowBoundary Ω testAdvA i) hm_out
          (hintR.mono_set (by
            rw [← inflowBoundary_union_outflowBoundary Ω testAdvA i]
            exact subset_union_left))
          (hintR.mono_set (by
            rw [← inflowBoundary_union_outflowBoundary Ω testAdvA i]
            exact subset_union_right))]
      congr 1
      · refine setIntegral_congr_fun hm_in fun y _ ↦ ?_
        simp only [φ, real_inner_smul_left]; ring
      · refine setIntegral_congr_fun hm_out fun y _ ↦ ?_
        simp only [φ, real_inner_smul_left]; ring
    rw [hsplit]
    refine setIntegral_nonneg hΩ.measurableSet fun x _ ↦ ?_
    have hf_d : DifferentiableAt ℝ
        (fun y ↦ (testEigenmodeSolution t y i) ^ 2 * Real.exp (testMu 3 i y)) x :=
      ((hwi_cd.differentiable one_ne_zero x).pow 2).mul
        (Real.differentiable_exp.differentiableAt.comp x ((hμ_cd i).differentiable one_ne_zero x))
    rw [pointwiseDiv_smul hf_d ((ha_cd i).differentiable one_ne_zero x),
      inner_gradient_sq_mul_exp (testAdvA i x) (hwi_cd.differentiable one_ne_zero x)
        ((hμ_cd i).differentiable one_ne_zero x)]
    have hmu_eq := testMu_satisfies_lyapunov_pde 3 i x
    simp only [Matrix.zero_apply, add_zero] at hmu_eq
    have hdiv_a : TauCeti.PDE.pointwiseDiv (testAdvA i) x = 0 := by
      change TauCeti.PDE.pointwiseDiv (fun _ ↦ if i = 0 then pt2D 4 2 else pt2D 2 (-2)) x = 0
      exact TauCeti.PDE.pointwiseDiv_const _ x
    rw [hdiv_a, add_zero] at hmu_eq
    rw [hdiv_a, mul_zero, add_zero, hmu_eq, inner_gradient_eq_sum_fderiv_single (testAdvA i x),
      Fin.sum_univ_two]
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · have hdx : HasFDerivAt (fun y ↦ testEigenmodeSolution t y 0)
          (Real.exp (-4 * t + x 0) • p0) x := by
        simp only [testEigenmodeSolution_zero]
        have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -4 * t + y 0) p0 x := by
          rw [← zero_add p0]
          exact ((hasFDerivAt_const (-4 * t) x).add p0.hasFDerivAt).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ rfl)
        exact (Real.hasDerivAt_exp (-4 * t + x 0)).comp_hasFDerivAt x hlin
      rw [hdx.fderiv]
      simp only [testEigenmodeSolution_zero, testAdvA_zero_zero, testAdvA_zero_one, smul_apply, p0,
        PiLp.proj_apply, EuclideanSpace.single, PiLp.single_apply, Fin.reduceEq, ite_true,
        ite_false, smul_eq_mul]
      have hpos : 0 ≤ (Real.exp (-4 * t + x 0)) ^ 2 * Real.exp (testMu 3 0 x) := by positivity
      nlinarith
    · have hdx : HasFDerivAt (fun y ↦ testEigenmodeSolution t y 1)
          (Real.exp (-6 * t + 2 * x 0 - x 1) • ((2 : ℝ) • p0 - p1)) x := by
        simp only [testEigenmodeSolution_one]
        have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -6 * t + 2 * y 0 - y 1)
            ((2 : ℝ) • p0 - p1) x := by
          rw [← zero_add ((2 : ℝ) • p0 - p1), ← add_sub_assoc]
          exact (((hasFDerivAt_const (-6 * t) x).add (p0.hasFDerivAt.const_smul (2 : ℝ))).sub
            p1.hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
        exact (Real.hasDerivAt_exp (-6 * t + 2 * x 0 - x 1)).comp_hasFDerivAt x hlin
      rw [hdx.fderiv]
      simp only [testEigenmodeSolution_one, testAdvA_one_zero, testAdvA_one_one, smul_apply,
        sub_apply, p0, p1, PiLp.proj_apply, EuclideanSpace.single, PiLp.single_apply, Fin.reduceEq,
        ite_true, ite_false, smul_eq_mul]
      have hpos : 0 ≤ (Real.exp (-6 * t + 2 * x 0 - x 1)) ^ 2 * Real.exp (testMu 3 1 x) := by
        positivity
      nlinarith
  have hmain := exponential_stability_lyapunov hΩ hbdd hper
    ⟨univ, isOpen_univ, subset_univ _, fun i ↦ (ha_cd i).contDiffOn⟩
    hsol
    ⟨univ, isOpen_univ, subset_univ _, fun i ↦ (hμ_cd i).contDiffOn⟩
    (D := 0) Matrix.isDiag_zero (C_L := 3)
    (fun x _ i ↦ (testMu_satisfies_lyapunov_pde 3 i x).le)
    (fun x _ v ↦ by simp [testReactionB])
    hBed_u
  exact ⟨hsol, hL0_pos, hBed_u, hmain⟩

/-- **Intended-domain joint non-vacuity witness on $(0, 1)^2$**: on `unitSquare2D`, the explicit
smooth $2 \times 2$ solution `testEigenmodeSolution` satisfies all hypotheses of
`exponential_stability_lyapunov` with $C_L = 3$, strictly positive initial Lyapunov energy
$L(0) > 0$, and exponential decay $L(t) \le \exp(-3 t) L(0)$ on $[0, T)$. -/
theorem exists_nonvacuous_witness_unitSquare2D (T : ℝ) :
    IsHyperbolicIBVPSolution unitSquare2D T testAdvA testReactionB
      (testEigenmodeSolution 0) testEigenmodeSolution testEigenmodeSolution ∧
    0 < lyapunovFunctional unitSquare2D (testMu 3) testEigenmodeSolution 0 ∧
    (∀ t ∈ Ico 0 T,
      DifferentiableAt ℝ (lyapunovFunctional unitSquare2D (testMu 3) testEigenmodeSolution) t ∧
      deriv (lyapunovFunctional unitSquare2D (testMu 3) testEigenmodeSolution) t ≤
        -3 * lyapunovFunctional unitSquare2D (testMu 3) testEigenmodeSolution t ∧
      lyapunovFunctional unitSquare2D (testMu 3) testEigenmodeSolution t ≤
        Real.exp (-3 * t) * lyapunovFunctional unitSquare2D (testMu 3) testEigenmodeSolution 0) :=
  let ⟨hsol, hpos, _, hmain⟩ := nonvacuous_witness_aux isOpen_unitSquare2D isBounded_unitSquare2D
    hasLocallyFinitePerimeterOn_unitSquare2D nonempty_unitSquare2D T
  ⟨hsol, hpos, hmain⟩

/-- **Intended-domain joint non-vacuity witness on the bounded Lipschitz unit disk
$B(0, 1) \subset \mathbb{R}^2$**: `testEigenmodeSolution` simultaneously inhabits all hypotheses of
`exponential_stability_lyapunov_lipschitz` with $C_L = 3$ and $L(0) > 0$. -/
theorem exists_nonvacuous_witness_ball2D (T : ℝ) :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    MeasureTheory.IsBoundedLipschitzDomain Ω ∧
    IsHyperbolicIBVPSolution Ω T testAdvA testReactionB
      (testEigenmodeSolution 0) testEigenmodeSolution testEigenmodeSolution ∧
    0 < lyapunovFunctional Ω (testMu 3) testEigenmodeSolution 0 ∧
    (∀ t ∈ Ico 0 T,
      DifferentiableAt ℝ (lyapunovFunctional Ω (testMu 3) testEigenmodeSolution) t ∧
      deriv (lyapunovFunctional Ω (testMu 3) testEigenmodeSolution) t ≤
        -3 * lyapunovFunctional Ω (testMu 3) testEigenmodeSolution t ∧
      lyapunovFunctional Ω (testMu 3) testEigenmodeSolution t ≤
        Real.exp (-3 * t) * lyapunovFunctional Ω (testMu 3) testEigenmodeSolution 0) := by
  intro Ω
  have hLD : MeasureTheory.IsBoundedLipschitzDomain Ω :=
    MeasureTheory.isBoundedLipschitzDomain_ball_fin_two
  obtain ⟨hsol, hpos, _, hmain⟩ := nonvacuous_witness_aux hLD.isOpen
    (PaperLib.Analysis.Sobolev.isBounded_of_isBoundedLipschitzDomain hLD)
    hLD.hasLocallyFinitePerimeterOn (nonempty_ball.mpr one_pos) T
  exact ⟨hLD, hsol, hpos, hmain⟩

end BenchmarkConfig2D

end Papers.arxiv_2410_21890

end
