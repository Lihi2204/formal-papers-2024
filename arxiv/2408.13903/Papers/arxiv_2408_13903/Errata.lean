module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Ghafouri, George Biros, "Inverse
   Problem Regularization for 3D Multi-Species Tumor Growth Models", arXiv:2408.13903 (v1),
   https://arxiv.org/abs/2408.13903v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2408_13903.ForwardPDE
public import Papers.arxiv_2408_13903.Model
public import Papers.arxiv_2408_13903.PeriodicCalculus

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic
import Papers.arxiv_2408_13903.ForwardWitness

/-!
# Statement Discrepancy Counterexamples for 1D Adjoint and Gradient Equations

Formalizes the 1D inverse-problem objective `objective1D` and PDE-constrained Lagrangian
`lagrangian1D`, together with explicit smooth `2π`-periodic counterexamples on the physical
midpoint parameter vector `ModelParams.midpoint` demonstrating four mathematical discrepancies
between the compiled equations of Ghafouri and Biros (`arXiv:2408.13903v1`) and the exact
first-order variations of `lagrangian1D`.

## Main declarations

* `AdjointState1D`, `objective1D`, `lagrangian1D`, `perturbW`: 1D adjoint fields, `L²` mismatch
  objective at `t = 1`, PDE-constrained Lagrangian, and smooth `w`-perturbations.
* `trueAwResidual`, `printedAwResidualMul`, `printedAwResidualOp`, `printedGradRho1D`,
  `printedGradOinv1D`, `printedGradOhyp1D`: the true IBP `a_w` adjoint residual and the printed
  source expressions.
* `erratum_adjoint_aw_pde`, `erratum_grad_rho`, `erratum_grad_oinv`, `erratum_grad_ohyp`:
  formal counterexamples on `ModelParams.midpoint` using `HasDerivAt` of `lagrangian1D`.
* `exists_forwardSolution1D_midpoint`: explicit anchoring witness showing `ModelParams.midpoint`
  admits a classical 1D forward solution in `[0, 1]` with `p + i + n + w = 1`.

## Source correspondence

* `methods.tex` (Eqs. (14)–(15) `eq:inv_problem`, Eq. (16) `eq:forward_problem_1D`,
  Eq. (21) `eq:adjoint_equations_1D`, Eq. (22) `eq:gradeq`).

## Formalization notes

* `methods.tex:255–258` (Eq. (21i)): in the `a_w` adjoint PDE, the
  oxygen term prints `-\delta_c (1 - o)\mathfrak{a}_o` instead of `-\delta_s (1 - o)\mathfrak{a}_o`,
  and the diffusion variation prints `+(\partial(\mathcal{D} i)/\partial w)(\mathfrak{a}_w -
  \mathfrak{a}_i)` without integrating `div(κ δw ∇i)` by parts to `-\kappa \langle
  \nabla(\mathfrak{a}_w - \mathfrak{a}_i), \nabla i \rangle`.
* `methods.tex:273–275` (Eq. (22b)): the `\rho`-gradient replaces
  `(\mathfrak{a}_i - \mathfrak{a}_w)` by `(\mathfrak{a}_p - \mathfrak{a}_w)` in the second term.
* `methods.tex:286–287` (Eq. (22h)): the `o_i`-gradient prints the `o_h` necrosis
  formula `(\partial\gamma/\partial o_h)(1 - n)(p \mathfrak{a}_p - p \mathfrak{a}_n +
  i \mathfrak{a}_i - i \mathfrak{a}_n)` instead of the derivatives of `\alpha`, `\beta`, and
  `\mathcal{R}` with respect to `o_i`.
* `methods.tex:288–289` (Eq. (22i)): the `o_h`-gradient omits the derivatives of
  `\mathcal{R} p` and `\mathcal{R} i` with respect to `o_h` via `o_m = (o_i + o_h)/2` on
  `o_m < o < o_i`.
-/

@[expose] public section

namespace Papers.arxiv_2408_13903

open Filter InnerProductSpace MeasureTheory Set PaperLib.Analysis.PDE
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

/-! ### 1D Inverse Objective, Adjoint State, and Lagrangian -/

/-- Adjoint fields `(a_p, a_i, a_n, a_o, a_w)` for the 1D periodic inverse problem on
`ℝ × EuclideanSpace ℝ (Fin 1)`. -/
@[ext]
structure AdjointState1D where
  /-- Adjoint variable `a_p(t, x)` for proliferative cells. -/
  ap : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ
  /-- Adjoint variable `a_i(t, x)` for infiltrative cells. -/
  ai : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ
  /-- Adjoint variable `a_n(t, x)` for necrotic cells. -/
  an : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ
  /-- Adjoint variable `a_o(t, x)` for oxygen concentration. -/
  ao : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ
  /-- Adjoint variable `a_w(t, x)` for white matter concentration. -/
  aw : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ

/-- Terminal `L²(Ω)` data-misfit objective `J` at `t = 1` in 1D (`g = 0, f = 0`). -/
def objective1D (q : ModelParams) (s : ForwardState1D)
    (pd nd ld : EuclideanSpace ℝ (Fin 1) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in omegaBox 1,
    ((obsP (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 - pd x) ^ 2 +
      (obsN (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 - nd x) ^ 2 +
      (obsL (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 q.iₑ - ld x) ^ 2)

theorem objective1D_def (q : ModelParams) (s : ForwardState1D)
    (pd nd ld : EuclideanSpace ℝ (Fin 1) → ℝ) :
    objective1D q s pd nd ld =
      (1 / 2 : ℝ) * ∫ x in omegaBox 1,
        ((obsP (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 - pd x) ^ 2 +
          (obsN (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 - nd x) ^ 2 +
          (obsL (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 q.iₑ - ld x) ^ 2) := rfl

theorem objective1D_congr_ie {q q' : ModelParams} (h : q'.iₑ = q.iₑ)
    {s : ForwardState1D} {pd nd ld : EuclideanSpace ℝ (Fin 1) → ℝ} :
    objective1D q' s pd nd ld = objective1D q s pd nd ld := by
  simp only [objective1D_def, h]

/-- Spacetime bulk integrand of the 1D PDE-constrained Lagrangian `L`. -/
def lagrangian1DBulkIntegrand (q : ModelParams) (s : ForwardState1D)
    (pt it nt ot wt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ)
    (a : AdjointState1D) (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  let c := s.c t x
  let α := alphaFn q (s.o t x)
  let β := betaFn q (s.o t x)
  let γ := gammaFn q (s.o t x)
  let Rp := reacOp q (s.w t x) 0 c (s.o t x) (s.p t x)
  let Ri := reacOp q (s.w t x) 0 c (s.o t x) (s.i t x)
  let Di := diffOp (fun y ↦ q.κ * s.w t y) (s.i t) x
  a.ap t x * (pt t x - Rp + α * s.p t x * (1 - s.i t x) -
      β * s.i t x * (1 - s.p t x) + γ * s.p t x * (1 - s.n t x)) +
    a.ai t x * (it t x - Di - Ri - α * s.p t x * (1 - s.i t x) +
      β * s.i t x * (1 - s.p t x) + γ * s.i t x * (1 - s.n t x)) +
    a.an t x * (nt t x - γ * (s.i t x + s.p t x) * (1 - s.n t x)) +
    a.ao t x * (ot t x + q.δc * s.o t x * s.p t x - q.δs * (1 - s.o t x) * s.w t x) +
    a.aw t x * (wt t x + Di + Rp + Ri)

theorem lagrangian1DBulkIntegrand_def (q : ModelParams) (s : ForwardState1D)
    (pt it nt ot wt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ)
    (a : AdjointState1D) (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    lagrangian1DBulkIntegrand q s pt it nt ot wt a t x =
      a.ap t x * (pt t x - reacOp q (s.w t x) 0 (s.c t x) (s.o t x) (s.p t x) +
          alphaFn q (s.o t x) * s.p t x * (1 - s.i t x) -
          betaFn q (s.o t x) * s.i t x * (1 - s.p t x) +
          gammaFn q (s.o t x) * s.p t x * (1 - s.n t x)) +
        a.ai t x * (it t x - diffOp (fun y ↦ q.κ * s.w t y) (s.i t) x -
          reacOp q (s.w t x) 0 (s.c t x) (s.o t x) (s.i t x) -
          alphaFn q (s.o t x) * s.p t x * (1 - s.i t x) +
          betaFn q (s.o t x) * s.i t x * (1 - s.p t x) +
          gammaFn q (s.o t x) * s.i t x * (1 - s.n t x)) +
        a.an t x * (nt t x - gammaFn q (s.o t x) * (s.i t x + s.p t x) * (1 - s.n t x)) +
        a.ao t x * (ot t x + q.δc * s.o t x * s.p t x - q.δs * (1 - s.o t x) * s.w t x) +
        a.aw t x * (wt t x + diffOp (fun y ↦ q.κ * s.w t y) (s.i t) x +
          reacOp q (s.w t x) 0 (s.c t x) (s.o t x) (s.p t x) +
          reacOp q (s.w t x) 0 (s.c t x) (s.o t x) (s.i t x)) := rfl

/-- Initial-condition multiplier integrand at `t = 0` for the 1D Lagrangian. -/
def lagrangian1DInitIntegrand (p₀ : EuclideanSpace ℝ (Fin 1) → ℝ)
    (s : ForwardState1D) (a : AdjointState1D) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  a.ap 0 x * (s.p 0 x - p₀ x) +
    a.ai 0 x * s.i 0 x +
    a.an 0 x * s.n 0 x +
    a.ao 0 x * (s.o 0 x - 1) +
    a.aw 0 x * (s.w 0 x - 1 + p₀ x)

theorem lagrangian1DInitIntegrand_def (p₀ : EuclideanSpace ℝ (Fin 1) → ℝ)
    (s : ForwardState1D) (a : AdjointState1D) (x : EuclideanSpace ℝ (Fin 1)) :
    lagrangian1DInitIntegrand p₀ s a x =
      a.ap 0 x * (s.p 0 x - p₀ x) +
        a.ai 0 x * s.i 0 x +
        a.an 0 x * s.n 0 x +
        a.ao 0 x * (s.o 0 x - 1) +
        a.aw 0 x * (s.w 0 x - 1 + p₀ x) := rfl

/-- Full 1D PDE-constrained Lagrangian `L` on `[0, 1] × [0, 2π]`. -/
def lagrangian1D (q : ModelParams) (p₀ pd nd ld : EuclideanSpace ℝ (Fin 1) → ℝ)
    (s : ForwardState1D) (pt it nt ot wt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ)
    (a : AdjointState1D) : ℝ :=
  objective1D q s pd nd ld +
    (∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
      lagrangian1DBulkIntegrand q s pt it nt ot wt a t x) +
    ∫ x in omegaBox 1, lagrangian1DInitIntegrand p₀ s a x

theorem lagrangian1D_def (q : ModelParams) (p₀ pd nd ld : EuclideanSpace ℝ (Fin 1) → ℝ)
    (s : ForwardState1D) (pt it nt ot wt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ)
    (a : AdjointState1D) :
    lagrangian1D q p₀ pd nd ld s pt it nt ot wt a =
      objective1D q s pd nd ld +
        (∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
          lagrangian1DBulkIntegrand q s pt it nt ot wt a t x) +
        ∫ x in omegaBox 1, lagrangian1DInitIntegrand p₀ s a x := rfl

/-- Additive perturbation `w ↦ w + ε • δw` of the white-matter field in `ForwardState1D`. -/
def perturbW (s : ForwardState1D) (δw : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) (ε : ℝ) :
    ForwardState1D :=
  { s with w := fun t x ↦ s.w t x + ε * δw t x }

theorem perturbW_def (s : ForwardState1D) (δw : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) (ε : ℝ) :
    perturbW s δw ε = { s with w := fun t x ↦ s.w t x + ε * δw t x } := rfl

@[simp]
lemma perturbW_p (s : ForwardState1D) (δw : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) (ε : ℝ) :
    (perturbW s δw ε).p = s.p := rfl

@[simp]
lemma perturbW_i (s : ForwardState1D) (δw : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) (ε : ℝ) :
    (perturbW s δw ε).i = s.i := rfl

@[simp]
lemma perturbW_n (s : ForwardState1D) (δw : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) (ε : ℝ) :
    (perturbW s δw ε).n = s.n := rfl

@[simp]
lemma perturbW_o (s : ForwardState1D) (δw : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) (ε : ℝ) :
    (perturbW s δw ε).o = s.o := rfl

@[simp]
lemma perturbW_w (s : ForwardState1D) (δw : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) (ε : ℝ) :
    (perturbW s δw ε).w = fun t x ↦ s.w t x + ε * δw t x := rfl

@[simp]
lemma perturbW_c (s : ForwardState1D) (δw : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) (ε : ℝ) :
    (perturbW s δw ε).c = s.c := rfl

/-- Partial derivative `∂γ/∂o_h = γ₀ * H'_{32}(o_h - o)` of `gammaFn` with respect to `ohyp`. -/
def gammaDerivOhyp (q : ModelParams) (o : ℝ) : ℝ :=
  q.γ₀ * smoothHeavisideDeriv omegaStandard (q.ohyp - o)

theorem gammaDerivOhyp_def (q : ModelParams) (o : ℝ) :
    gammaDerivOhyp q o = q.γ₀ * smoothHeavisideDeriv omegaStandard (q.ohyp - o) := rfl

/-- Partial derivative `∂α/∂o_i = α₀ * H'_{32}(o_i - o)` of `alphaFn` with respect to `oinv`. -/
def alphaDerivOinv (q : ModelParams) (o : ℝ) : ℝ :=
  q.α₀ * smoothHeavisideDeriv omegaStandard (q.oinv - o)

theorem alphaDerivOinv_def (q : ModelParams) (o : ℝ) :
    alphaDerivOinv q o = q.α₀ * smoothHeavisideDeriv omegaStandard (q.oinv - o) := rfl

/-- Exact `HasDerivAt` of `alphaFn` with respect to the invasive threshold `oinv`. -/
lemma hasDerivAt_alphaFn_oinv (q : ModelParams) (o : ℝ) :
    HasDerivAt (fun oinv' ↦ alphaFn { q with oinv := oinv' } o) (alphaDerivOinv q o) q.oinv := by
  have hlin : HasDerivAt (fun oinv' : ℝ ↦ oinv' - o) 1 q.oinv :=
    (hasDerivAt_id q.oinv).sub_const o
  have hcomp :=
    ((hasDerivAt_smoothHeaviside omegaStandard (q.oinv - o)).comp q.oinv hlin).const_mul q.α₀
  have heq : (fun oinv' ↦ alphaFn { q with oinv := oinv' } o) =
      fun oinv' ↦ q.α₀ * smoothHeaviside omegaStandard (oinv' - o) := by
    ext oinv'; simp only [alphaFn_def]
  rw [heq]
  rw [show q.α₀ * (omegaStandard * smoothHeaviside omegaStandard (q.oinv - o) *
      (1 - smoothHeaviside omegaStandard (q.oinv - o)) * 1) = alphaDerivOinv q o by
    rw [alphaDerivOinv_def, smoothHeavisideDeriv_def]; ring] at hcomp
  exact hcomp

/-! ### Printed Expressions from the Source Paper and True `a_w` Adjoint Residual -/

/-- Exact `L²`-paired `a_w` adjoint PDE residual obtained by integrating `lagrangian1D` by parts
with respect to time and space. -/
def trueAwResidual (q : ModelParams) (s : ForwardState1D) (a : AdjointState1D)
    (awt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  -(awt t x) -
    q.κ * ⟪spatialGrad (fun y ↦ a.aw t y - a.ai t y) x, spatialGrad (s.i t) x⟫_ℝ -
    q.δs * (1 - s.o t x) * a.ao t x +
    reacOpDerivW q (s.c t x) (s.o t x) (s.p t x) * (a.aw t x - a.ap t x) +
    reacOpDerivW q (s.c t x) (s.o t x) (s.i t x) * (a.aw t x - a.ai t x)

theorem trueAwResidual_def (q : ModelParams) (s : ForwardState1D) (a : AdjointState1D)
    (awt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    trueAwResidual q s a awt t x =
      -(awt t x) -
        q.κ * ⟪spatialGrad (fun y ↦ a.aw t y - a.ai t y) x, spatialGrad (s.i t) x⟫_ℝ -
        q.δs * (1 - s.o t x) * a.ao t x +
        reacOpDerivW q (s.c t x) (s.o t x) (s.p t x) * (a.aw t x - a.ap t x) +
        reacOpDerivW q (s.c t x) (s.o t x) (s.i t x) * (a.aw t x - a.ai t x) := rfl

/-- Printed `a_w` adjoint PDE left-hand side interpreting the un-integrated diffusion term
pointwise as `div(κ ∇ i) * (a_w - a_i)` and using `δ_c` in the oxygen term. -/
def printedAwResidualMul (q : ModelParams) (s : ForwardState1D) (a : AdjointState1D)
    (awt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  -(awt t x) +
    diffOp (fun _ ↦ q.κ) (s.i t) x * (a.aw t x - a.ai t x) -
    q.δc * (1 - s.o t x) * a.ao t x +
    reacOpDerivW q (s.c t x) (s.o t x) (s.p t x) * (a.aw t x - a.ap t x) +
    reacOpDerivW q (s.c t x) (s.o t x) (s.i t x) * (a.aw t x - a.ai t x)

theorem printedAwResidualMul_def (q : ModelParams) (s : ForwardState1D) (a : AdjointState1D)
    (awt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    printedAwResidualMul q s a awt t x =
      -(awt t x) +
        diffOp (fun _ ↦ q.κ) (s.i t) x * (a.aw t x - a.ai t x) -
        q.δc * (1 - s.o t x) * a.ao t x +
        reacOpDerivW q (s.c t x) (s.o t x) (s.p t x) * (a.aw t x - a.ap t x) +
        reacOpDerivW q (s.c t x) (s.o t x) (s.i t x) * (a.aw t x - a.ai t x) := rfl

/-- Printed `a_w` adjoint PDE left-hand side interpreting the un-integrated diffusion term
as `div(κ (a_w - a_i) ∇ i)` and using `δ_c` in the oxygen term. -/
def printedAwResidualOp (q : ModelParams) (s : ForwardState1D) (a : AdjointState1D)
    (awt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  -(awt t x) +
    diffOp (fun y ↦ q.κ * (a.aw t y - a.ai t y)) (s.i t) x -
    q.δc * (1 - s.o t x) * a.ao t x +
    reacOpDerivW q (s.c t x) (s.o t x) (s.p t x) * (a.aw t x - a.ap t x) +
    reacOpDerivW q (s.c t x) (s.o t x) (s.i t x) * (a.aw t x - a.ai t x)

theorem printedAwResidualOp_def (q : ModelParams) (s : ForwardState1D) (a : AdjointState1D)
    (awt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    printedAwResidualOp q s a awt t x =
      -(awt t x) +
        diffOp (fun y ↦ q.κ * (a.aw t y - a.ai t y)) (s.i t) x -
        q.δc * (1 - s.o t x) * a.ao t x +
        reacOpDerivW q (s.c t x) (s.o t x) (s.p t x) * (a.aw t x - a.ap t x) +
        reacOpDerivW q (s.c t x) (s.o t x) (s.i t x) * (a.aw t x - a.ai t x) := rfl

/-- Printed `ρ`-gradient expression featuring `(a_p - a_w)` in both reaction terms. -/
def printedGradRho1D (q : ModelParams) (s : ForwardState1D) (a : AdjointState1D) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
    (-reacOpDerivRho1D q (s.w t x) (s.c t x) (s.o t x) (s.p t x) * (a.ap t x - a.aw t x) -
      reacOpDerivRho1D q (s.w t x) (s.c t x) (s.o t x) (s.i t x) * (a.ap t x - a.aw t x))

theorem printedGradRho1D_def (q : ModelParams) (s : ForwardState1D) (a : AdjointState1D) :
    printedGradRho1D q s a =
      ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
        (-reacOpDerivRho1D q (s.w t x) (s.c t x) (s.o t x) (s.p t x) * (a.ap t x - a.aw t x) -
          reacOpDerivRho1D q (s.w t x) (s.c t x) (s.o t x) (s.i t x) *
            (a.ap t x - a.aw t x)) := rfl

/-- Printed `o_i`-gradient expression duplicating the `o_h` necrosis gradient formula. -/
def printedGradOinv1D (q : ModelParams) (s : ForwardState1D) (a : AdjointState1D) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
    gammaDerivOhyp q (s.o t x) * (1 - s.n t x) *
      (s.p t x * a.ap t x - s.p t x * a.an t x +
        s.i t x * a.ai t x - s.i t x * a.an t x)

theorem printedGradOinv1D_def (q : ModelParams) (s : ForwardState1D) (a : AdjointState1D) :
    printedGradOinv1D q s a =
      ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
        gammaDerivOhyp q (s.o t x) * (1 - s.n t x) *
          (s.p t x * a.ap t x - s.p t x * a.an t x +
            s.i t x * a.ai t x - s.i t x * a.an t x) := rfl

/-- Printed `o_h`-gradient expression containing only the `∂γ/∂o_h` term. -/
def printedGradOhyp1D (q : ModelParams) (s : ForwardState1D) (a : AdjointState1D) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
    gammaDerivOhyp q (s.o t x) * (1 - s.n t x) *
      (s.p t x * a.ap t x - s.p t x * a.an t x +
        s.i t x * a.ai t x - s.i t x * a.an t x)

theorem printedGradOhyp1D_def (q : ModelParams) (s : ForwardState1D) (a : AdjointState1D) :
    printedGradOhyp1D q s a =
      ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
        gammaDerivOhyp q (s.o t x) * (1 - s.n t x) *
          (s.p t x * a.ap t x - s.p t x * a.an t x +
            s.i t x * a.ai t x - s.i t x * a.an t x) := rfl

/-! ### Private 1D Calculus, Diffusion, and Integration Helpers -/

private lemma reacOpDerivW_eq (q : ModelParams) (c o s w : ℝ) :
    reacOpDerivW q c o s = reacOxygenFactor q o * q.ρ * s * (1 - c) := by
  have h1 := hasDerivAt_reacOp_w1D q c o s w
  have h2 : HasDerivAt (fun w' ↦ reacOp q w' 0 c o s)
      (reacOxygenFactor q o * q.ρ * s * (1 - c)) w := by
    have hlin : HasDerivAt (fun w' : ℝ ↦ reacOxygenFactor q o * (q.ρ * w') * s * (1 - c))
        (reacOxygenFactor q o * q.ρ * s * (1 - c)) w := by
      have ha := (((hasDerivAt_id w).const_mul q.ρ).const_mul (reacOxygenFactor q o)).mul_const s
      simpa using ha.mul_const (1 - c)
    refine hlin.congr_of_eventuallyEq (Eventually.of_forall fun w' ↦ ?_)
    dsimp only
    rw [reacOp_def, reacRate_zero_gray]
  exact h1.unique h2

private lemma reacOpDerivW_midpoint_half (c u : ℝ) :
    reacOpDerivW ModelParams.midpoint c (1 / 2) u = 0 := by
  have hof0 : reacOxygenFactor ModelParams.midpoint (1 / 2) = 0 :=
    reacOxygenFactor_of_lt ModelParams.isPhysical_midpoint.2
      (by rw [ModelParams.midpoint_om]; norm_num)
  rw [reacOpDerivW_eq (w := 0), hof0]
  ring

private lemma integral_omegaBox_one (f : ℝ → ℝ) :
    ∫ x in omegaBox 1, f (x 0) = ∫ t in (0 : ℝ)..2 * Real.pi, f t := by
  let eL : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] (Fin 1 → ℝ) := EuclideanSpace.equiv (Fin 1) ℝ
  let eU : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ := eL.toHomeomorph.toMeasurableEquiv.trans eU
  have he_mp : MeasurePreserving e volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))
  have he_emb : MeasurableEmbedding e := e.measurableEmbedding
  have hpre : e ⁻¹' Set.Icc (0 : ℝ) (2 * Real.pi) = omegaBox 1 := by
    ext x
    rw [mem_preimage, mem_Icc, mem_omegaBox_iff, Fin.forall_fin_one]
    rfl
  have hset : ∫ x in omegaBox 1, f (x 0) = ∫ t in Set.Icc (0 : ℝ) (2 * Real.pi), f t := by
    rw [← hpre]
    exact he_mp.setIntegral_preimage_emb he_emb f (Set.Icc 0 (2 * Real.pi))
  rw [hset, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by positivity)]

private lemma integral_omegaBox_one_const (c : ℝ) :
    ∫ _ in omegaBox 1, c = 2 * Real.pi * c := by
  have h := integral_omegaBox_one (fun _ ↦ c)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  exact h

private lemma isPeriodicBox_one_cos_nat (k : ℕ) :
    IsPeriodicBox 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.cos ((k : ℝ) * x 0)) := by
  rw [isPeriodicBox_def]
  intro i x
  obtain rfl : i = 0 := Fin.eq_zero i
  have hx0 : (x + (2 * Real.pi) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 =
      x 0 + 2 * Real.pi := by
    simp [PiLp.add_apply, PiLp.smul_apply, PiLp.single_eq_same]
  rw [hx0, mul_add, Real.cos_add_nat_mul_two_pi]

private lemma isPeriodicBox_one_cos :
    IsPeriodicBox 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.cos (x 0)) := by
  simpa only [Nat.cast_one, one_mul] using isPeriodicBox_one_cos_nat 1

private lemma contDiff_one_cos_mul (c : ℝ) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.cos (c * x 0)) :=
  Real.contDiff_cos.comp
    (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff)

private lemma contDiff_one_cos :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.cos (x 0)) := by
  simpa only [one_mul] using contDiff_one_cos_mul 1

private lemma partialDeriv_one_of_hasDerivAt {f f' : ℝ → ℝ}
    (hf : ∀ u : ℝ, HasDerivAt f (f' u) u) (x : EuclideanSpace ℝ (Fin 1)) :
    partialDeriv 0 (fun y ↦ f (y 0)) x = f' (x 0) := by
  let p₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hcomp : HasFDerivAt (fun y ↦ f (y 0)) ((f' (x 0)) • p₀) x := by
    change HasFDerivAt (f ∘ p₀) ((f' (x 0)) • p₀) x
    simpa [smul_eq_mul] using (hf (x 0)).comp_hasFDerivAt x p₀.hasFDerivAt
  rw [partialDeriv_apply, hcomp.fderiv]
  change (f' (x 0)) * (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = f' (x 0)
  simp [PiLp.single_eq_same]

private lemma spatialGrad_one_of_hasDerivAt {f f' : ℝ → ℝ}
    (hf : ∀ u : ℝ, HasDerivAt f (f' u) u) (x : EuclideanSpace ℝ (Fin 1)) :
    spatialGrad (fun y ↦ f (y 0)) x = f' (x 0) • EuclideanSpace.single (0 : Fin 1) 1 := by
  ext j
  obtain rfl : j = 0 := Fin.eq_zero j
  rw [spatialGrad_apply, partialDeriv_one_of_hasDerivAt hf x]
  simp [PiLp.smul_apply, PiLp.single_eq_same]

private lemma diffOp_one_const_fn {k : EuclideanSpace ℝ (Fin 1) → ℝ} (c : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    diffOp k (fun _ ↦ c) x = 0 := by
  rw [diffOp_def, spatialDiv_apply, Fin.sum_univ_one]
  have hflux : (fun y : EuclideanSpace ℝ (Fin 1) ↦
      (k y • spatialGrad (fun _ ↦ c) y) 0) = fun _ ↦ (0 : ℝ) := by
    ext y
    simp [PiLp.smul_apply, spatialGrad_apply]
  rw [hflux, partialDeriv_const]

private lemma diffOp_one_add_const_mul (k₁ k₂ : EuclideanSpace ℝ (Fin 1) → ℝ)
    (u : EuclideanSpace ℝ (Fin 1) → ℝ) (c : ℝ)
    (hk₁ : ContDiff ℝ 1 k₁) (hk₂ : ContDiff ℝ 1 k₂) (hu : ContDiff ℝ 2 u)
    (x : EuclideanSpace ℝ (Fin 1)) :
    diffOp (fun y ↦ k₁ y + c * k₂ y) u x =
      diffOp k₁ u x + c * diffOp k₂ u x := by
  have hgu : ContDiff ℝ 1 (spatialGrad u) := contDiff_spatialGrad hu (by norm_num)
  have hd1 : DifferentiableAt ℝ (fun y ↦ (k₁ y • spatialGrad u y) 0) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).differentiableAt.comp x
      ((hk₁.smul hgu).differentiable one_ne_zero x))
  have hd2 : DifferentiableAt ℝ (fun y ↦ (k₂ y • spatialGrad u y) 0) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).differentiableAt.comp x
      ((hk₂.smul hgu).differentiable one_ne_zero x))
  have hflux : (fun y ↦ ((k₁ y + c * k₂ y) • spatialGrad u y) 0) =
      fun y ↦ (k₁ y • spatialGrad u y) 0 + c * (k₂ y • spatialGrad u y) 0 := by
    ext y; simp [PiLp.smul_apply]; ring
  rw [diffOp_def, spatialDiv_apply, Fin.sum_univ_one, hflux,
    partialDeriv_add 0 hd1 (hd2.const_mul c)]
  have hsmul : partialDeriv 0 (fun y ↦ c * (k₂ y • spatialGrad u y) 0) x =
      c * partialDeriv 0 (fun y ↦ (k₂ y • spatialGrad u y) 0) x := by
    simpa only [smul_eq_mul] using partialDeriv_const_smul 0 c hd2
  rw [hsmul]
  simp only [diffOp_def, spatialDiv_apply, Fin.sum_univ_one]

private lemma diffOp_one_const_cos (κ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    diffOp (fun _ ↦ κ) (fun y ↦ (1 / 4 : ℝ) * (1 + Real.cos (y 0))) x =
      -(κ / 4) * Real.cos (x 0) := by
  have hi : ∀ u : ℝ, HasDerivAt (fun t ↦ (1 / 4 : ℝ) * (1 + Real.cos t))
      (-(1 / 4 : ℝ) * Real.sin u) u := fun u ↦ by
    have h := ((Real.hasDerivAt_cos u).const_add 1).const_mul (1 / 4 : ℝ)
    convert h using 1; ring
  have hfun : (fun y : EuclideanSpace ℝ (Fin 1) ↦
      (κ • spatialGrad (fun z ↦ (1 / 4 : ℝ) * (1 + Real.cos (z 0))) y) 0) =
      fun y ↦ -(κ / 4) * Real.sin (y 0) := by
    ext y
    rw [PiLp.smul_apply, spatialGrad_one_of_hasDerivAt hi y]
    simp [PiLp.smul_apply, PiLp.single_eq_same]; ring
  have hdiv : ∀ u : ℝ, HasDerivAt (fun t ↦ -(κ / 4) * Real.sin t) (-(κ / 4) * Real.cos u) u :=
    fun u ↦ (Real.hasDerivAt_sin u).const_mul (-(κ / 4))
  rw [diffOp_def, spatialDiv_apply, Fin.sum_univ_one, hfun]
  exact partialDeriv_one_of_hasDerivAt hdiv x

private lemma diffOp_one_cos_cos (κ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    diffOp (fun y ↦ κ * Real.cos (y 0)) (fun y ↦ (1 / 4 : ℝ) * (1 + Real.cos (y 0))) x =
      -(κ / 4) * Real.cos (2 * x 0) := by
  have hi : ∀ u : ℝ, HasDerivAt (fun t ↦ (1 / 4 : ℝ) * (1 + Real.cos t))
      (-(1 / 4 : ℝ) * Real.sin u) u := fun u ↦ by
    have h := ((Real.hasDerivAt_cos u).const_add 1).const_mul (1 / 4 : ℝ)
    convert h using 1; ring
  have hfun : (fun y : EuclideanSpace ℝ (Fin 1) ↦
      ((κ * Real.cos (y 0)) •
        spatialGrad (fun z ↦ (1 / 4 : ℝ) * (1 + Real.cos (z 0))) y) 0) =
      fun y ↦ -(κ / 4) * (Real.cos (y 0) * Real.sin (y 0)) := by
    ext y
    rw [PiLp.smul_apply, spatialGrad_one_of_hasDerivAt hi y]
    simp [PiLp.smul_apply, PiLp.single_eq_same]; ring
  have hdiv : ∀ u : ℝ, HasDerivAt (fun t ↦ -(κ / 4) * (Real.cos t * Real.sin t))
      (-(κ / 4) * Real.cos (2 * u)) u := fun u ↦ by
    have h := ((Real.hasDerivAt_cos u).mul (Real.hasDerivAt_sin u)).const_mul (-(κ / 4))
    convert h using 1
    rw [Real.cos_two_mul']
    ring
  rw [diffOp_def, spatialDiv_apply, Fin.sum_univ_one, hfun]
  exact partialDeriv_one_of_hasDerivAt hdiv x

private lemma integral_unit_mul_one_sub :
    ∫ t in (0 : ℝ)..1, t * (1 - t) = (1 / 6 : ℝ) := by
  have h : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2 - u ^ 3 / 3) (t * (1 - t)) t := fun t _ ↦ by
    have h2 := ((hasDerivAt_pow 2 t).div_const 2).sub ((hasDerivAt_pow 3 t).div_const 3)
    convert h2 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((continuous_id.mul (continuous_const.sub continuous_id)).intervalIntegrable 0 1)]
  norm_num

private lemma integral_unit_one_sub_two :
    ∫ t in (0 : ℝ)..1, (1 - 2 * t) = (0 : ℝ) := by
  have h : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ u - u ^ 2) (1 - 2 * t) t := fun t _ ↦ by
    refine ((hasDerivAt_id t).fun_sub (hasDerivAt_pow 2 t)).congr_deriv ?_
    norm_num
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
  norm_num

private lemma integral_sin_sq_two_pi :
    ∫ t in (0 : ℝ)..2 * Real.pi, Real.sin t ^ 2 = Real.pi := by
  rw [integral_sin_sq]
  simp [Real.sin_two_pi]

private lemma integral_cos_sq_two_pi :
    ∫ t in (0 : ℝ)..2 * Real.pi, Real.cos t ^ 2 = Real.pi := by
  rw [integral_cos_sq]
  simp [Real.sin_two_pi]

private lemma integral_sin_sq_mul_cos_two_mul :
    ∫ t in (0 : ℝ)..2 * Real.pi, Real.sin t ^ 2 * Real.cos (2 * t) = -(Real.pi / 2) := by
  have hfun : (fun t : ℝ ↦ Real.sin t ^ 2 * Real.cos (2 * t)) =
      fun t ↦ Real.sin t ^ 2 - 2 * Real.sin t ^ 4 := by
    ext t
    rw [Real.cos_two_mul', Real.cos_sq']
    ring
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ Real.sin t ^ 2) volume 0 (2 * Real.pi) :=
    (Real.continuous_sin.pow 2).intervalIntegrable 0 (2 * Real.pi)
  have hint4 : IntervalIntegrable (fun t : ℝ ↦ 2 * Real.sin t ^ 4) volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Real.continuous_sin.pow 4)).intervalIntegrable 0 (2 * Real.pi)
  have hsin4 : ∫ t in (0 : ℝ)..2 * Real.pi, Real.sin t ^ 4 = 3 / 4 * Real.pi := by
    have hred := integral_sin_pow (a := 0) (b := 2 * Real.pi) (n := 2)
    rw [Real.sin_zero, Real.sin_two_pi] at hred
    norm_num at hred
    linarith [integral_sin_sq_two_pi]
  rw [hfun, intervalIntegral.integral_sub hint2 hint4,
    intervalIntegral.integral_const_mul, integral_sin_sq_two_pi, hsin4]
  ring

private lemma integral_cos_sq_mul_cos_two_mul :
    ∫ t in (0 : ℝ)..2 * Real.pi, Real.cos t ^ 2 * Real.cos (2 * t) = Real.pi / 2 := by
  have hfun : (fun t : ℝ ↦ Real.cos t ^ 2 * Real.cos (2 * t)) =
      fun t ↦ 2 * Real.cos t ^ 4 - Real.cos t ^ 2 := by
    ext t
    rw [Real.cos_two_mul]
    ring
  have hint4 : IntervalIntegrable (fun t : ℝ ↦ 2 * Real.cos t ^ 4) volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Real.continuous_cos.pow 4)).intervalIntegrable 0 (2 * Real.pi)
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ Real.cos t ^ 2) volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.pow 2).intervalIntegrable 0 (2 * Real.pi)
  have hcos4 : ∫ t in (0 : ℝ)..2 * Real.pi, Real.cos t ^ 4 = 3 / 4 * Real.pi := by
    have hred := integral_cos_pow (a := 0) (b := 2 * Real.pi) (n := 2)
    rw [Real.sin_zero, Real.sin_two_pi] at hred
    norm_num at hred
    linarith [integral_cos_sq_two_pi]
  rw [hfun, intervalIntegral.integral_sub hint4 hint2,
    intervalIntegral.integral_const_mul, hcos4, integral_cos_sq_two_pi]
  ring

private lemma integral_cos_two_mul_sq :
    ∫ t in (0 : ℝ)..2 * Real.pi, Real.cos (2 * t) ^ 2 = Real.pi := by
  have hcomp := intervalIntegral.integral_comp_mul_left (fun u ↦ Real.cos u ^ 2)
    (a := (0 : ℝ)) (b := 2 * Real.pi) (c := 2) (by norm_num)
  rw [mul_zero, show (2 : ℝ) * (2 * Real.pi) = 4 * Real.pi by ring, integral_cos_sq] at hcomp
  have hsin : Real.sin (4 * Real.pi) = 0 := by simpa using Real.sin_nat_mul_pi 4
  rw [hsin, Real.sin_zero] at hcomp
  simp only [smul_eq_mul] at hcomp
  linarith

private lemma integral_cos_two_mul_zero :
    ∫ t in (0 : ℝ)..2 * Real.pi, Real.cos (2 * t) = 0 := by
  have hcomp := intervalIntegral.integral_comp_mul_left Real.cos
    (a := (0 : ℝ)) (b := 2 * Real.pi) (c := 2) (by norm_num)
  rw [mul_zero, show (2 : ℝ) * (2 * Real.pi) = 4 * Real.pi by ring, integral_cos] at hcomp
  have hsin : Real.sin (4 * Real.pi) = 0 := by simpa using Real.sin_nat_mul_pi 4
  rw [hsin, Real.sin_zero] at hcomp
  simp only [smul_eq_mul] at hcomp
  linarith

private lemma integral_spacetime_witness (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g) (a b : ℝ) :
    ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
      (a * f (x 0) - b) * (t * (1 - t) * g (x 0)) =
      (1 / 6 : ℝ) * (a * (∫ u in (0 : ℝ)..2 * Real.pi, f u * g u) -
        b * (∫ u in (0 : ℝ)..2 * Real.pi, g u)) := by
  let hp := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  have h1 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 1) ↦ a * (f (x 0) * g (x 0)))
      (omegaBox 1) volume :=
    (continuous_const.mul ((hf.comp hp).mul (hg.comp hp))).continuousOn.integrableOn_compact
      (isCompact_omegaBox 1)
  have h2 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 1) ↦ b * g (x 0))
      (omegaBox 1) volume :=
    (continuous_const.mul (hg.comp hp)).continuousOn.integrableOn_compact (isCompact_omegaBox 1)
  have hsp : ∀ t, ∫ x in omegaBox 1, (a * f (x 0) - b) * (t * (1 - t) * g (x 0)) =
      (t * (1 - t)) * (a * (∫ u in (0 : ℝ)..2 * Real.pi, f u * g u) -
        b * (∫ u in (0 : ℝ)..2 * Real.pi, g u)) := fun t ↦ by
    have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦
        (a * f (x 0) - b) * (t * (1 - t) * g (x 0))) =
        fun x ↦ (t * (1 - t)) * (a * (f (x 0) * g (x 0)) - b * g (x 0)) := by
      ext x; ring
    rw [setIntegral_congr_fun (measurableSet_omegaBox 1) (fun x _ ↦ congrFun heq x),
      integral_const_mul, integral_sub h1 h2, integral_const_mul, integral_const_mul,
      integral_omegaBox_one (fun u ↦ f u * g u), integral_omegaBox_one g]
  simp_rw [hsp]
  rw [intervalIntegral.integral_mul_const, integral_unit_mul_one_sub]

private lemma hasDerivAt_reacOxygenFactor_midpoint_oinv :
    HasDerivAt
      (fun oinv' ↦ reacOxygenFactor { ModelParams.midpoint with oinv := oinv' } 0.55)
      (2 * (0.4005 - 0.55) / (0.6 - 0.4005) ^ 2)
      ModelParams.midpoint.oinv := by
  have hmem : Set.Ioo (0.59 : ℝ) 0.61 ∈ 𝓝 ModelParams.midpoint.oinv := by
    rw [ModelParams.midpoint_oinv]
    exact Ioo_mem_nhds (by norm_num) (by norm_num)
  have hev : (fun oinv' ↦ reacOxygenFactor { ModelParams.midpoint with oinv := oinv' } 0.55) =ᶠ[
      𝓝 ModelParams.midpoint.oinv]
      fun oinv' ↦ (2 * 0.55 - oinv' - 0.4005) / (oinv' - 0.4005) := by
    filter_upwards [hmem] with oinv' ho
    let q' := { ModelParams.midpoint with oinv := oinv' }
    have hohyp : q'.ohyp = 0.4005 := ModelParams.midpoint_ohyp
    have hoinv : q'.oinv = oinv' := rfl
    have hom : q'.om = (oinv' + 0.4005) / 2 := by
      rw [ModelParams.om_def, hohyp, hoinv]
    have h1 : q'.om ≤ 0.55 := by rw [hom]; linarith [ho.2]
    have h2 : (0.55 : ℝ) ≤ q'.oinv := by rw [hoinv]; linarith [ho.1]
    rw [reacOxygenFactor_of_between h1 h2, hom, hoinv,
      div_eq_div_iff (by linarith [ho.1]) (by linarith [ho.1])]
    ring
  have hnum : HasDerivAt (fun oinv' : ℝ ↦ 2 * 0.55 - oinv' - 0.4005) (-1) 0.6 := by
    simpa using (((hasDerivAt_id (0.6 : ℝ)).const_sub (2 * 0.55)).sub_const 0.4005)
  have hden : HasDerivAt (fun oinv' : ℝ ↦ oinv' - 0.4005) 1 0.6 :=
    (hasDerivAt_id (0.6 : ℝ)).sub_const 0.4005
  have hdiv := hnum.div hden (by norm_num)
  rw [ModelParams.midpoint_oinv]
  refine hdiv.congr_of_eventuallyEq (by rwa [← ModelParams.midpoint_oinv]) |>.congr_deriv ?_
  ring

private lemma hasDerivAt_reacOxygenFactor_midpoint_ohyp :
    HasDerivAt
      (fun ohyp' ↦ reacOxygenFactor { ModelParams.midpoint with ohyp := ohyp' } 0.55)
      (2 * (0.55 - 0.6) / (0.6 - 0.4005) ^ 2)
      ModelParams.midpoint.ohyp := by
  have hmem : Set.Ioo (0.39 : ℝ) 0.41 ∈ 𝓝 ModelParams.midpoint.ohyp := by
    rw [ModelParams.midpoint_ohyp]
    exact Ioo_mem_nhds (by norm_num) (by norm_num)
  have hev : (fun ohyp' ↦ reacOxygenFactor { ModelParams.midpoint with ohyp := ohyp' } 0.55) =ᶠ[
      𝓝 ModelParams.midpoint.ohyp]
      fun ohyp' ↦ (2 * 0.55 - 0.6 - ohyp') / (0.6 - ohyp') := by
    filter_upwards [hmem] with ohyp' ho
    let q' := { ModelParams.midpoint with ohyp := ohyp' }
    have hohyp : q'.ohyp = ohyp' := rfl
    have hoinv : q'.oinv = 0.6 := ModelParams.midpoint_oinv
    have hom : q'.om = (0.6 + ohyp') / 2 := by
      rw [ModelParams.om_def, hohyp, hoinv]
    have h1 : q'.om ≤ 0.55 := by rw [hom]; linarith [ho.2]
    have h2 : (0.55 : ℝ) ≤ q'.oinv := by rw [hoinv]; norm_num
    rw [reacOxygenFactor_of_between h1 h2, hom, hoinv,
      div_eq_div_iff (by linarith [ho.2]) (by linarith [ho.2])]
    ring
  have hnum : HasDerivAt (fun ohyp' : ℝ ↦ 2 * 0.55 - 0.6 - ohyp') (-1) 0.4005 :=
    (hasDerivAt_id (0.4005 : ℝ)).const_sub (2 * 0.55 - 0.6)
  have hden : HasDerivAt (fun ohyp' : ℝ ↦ 0.6 - ohyp') (-1) 0.4005 :=
    (hasDerivAt_id (0.4005 : ℝ)).const_sub 0.6
  have hdiv := hnum.div hden (by norm_num)
  rw [ModelParams.midpoint_ohyp]
  refine hdiv.congr_of_eventuallyEq (by rwa [← ModelParams.midpoint_ohyp]) |>.congr_deriv ?_
  ring

private noncomputable def awWitnessState : ForwardState1D := {
  p := 0
  i := fun _ x ↦ (1 / 4 : ℝ) * (1 + Real.cos (x 0))
  n := 0
  o := fun _ _ ↦ 1 / 2
  w := fun _ _ ↦ 1 / 2 }

private noncomputable def awWitnessAdjoint : AdjointState1D := {
  ap := 0
  ai := 0
  an := 0
  ao := fun _ _ ↦ 1
  aw := fun _ x ↦ Real.cos (x 0) }

private lemma trueAwResidual_awWitness (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    trueAwResidual ModelParams.midpoint awWitnessState awWitnessAdjoint 0 t x =
      -(ModelParams.midpoint.κ / 4) * Real.sin (x 0) ^ 2 - ModelParams.midpoint.δs * (1 / 2) := by
  have hgrad_cos : spatialGrad (fun y ↦ Real.cos (y 0)) x =
      (-Real.sin (x 0)) • EuclideanSpace.single (0 : Fin 1) 1 :=
    spatialGrad_one_of_hasDerivAt Real.hasDerivAt_cos x
  have hgrad_i : spatialGrad (fun y ↦ (1 / 4 : ℝ) * (1 + Real.cos (y 0))) x =
      (-(1 / 4 : ℝ) * Real.sin (x 0)) • EuclideanSpace.single (0 : Fin 1) 1 := by
    refine spatialGrad_one_of_hasDerivAt (f := fun u ↦ (1 / 4 : ℝ) * (1 + Real.cos u))
      (f' := fun u ↦ -(1 / 4 : ℝ) * Real.sin u) (fun u ↦ ?_) x
    have h := ((Real.hasDerivAt_cos u).const_add 1).const_mul (1 / 4 : ℝ)
    convert h using 1; ring
  rw [trueAwResidual_def]
  simp only [awWitnessState, awWitnessAdjoint, Pi.zero_apply, sub_zero]
  rw [reacOpDerivW_midpoint_half, reacOpDerivW_midpoint_half, hgrad_cos, hgrad_i,
    real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_left,
    PiLp.single_eq_same, conj_trivial]
  ring

private lemma hasDerivAt_lagrangian1D_awWitness (g : ℝ → ℝ)
    (hg_cd : ContDiff ℝ 1 g) (hg_per : IsPeriodicBox 1 (fun x ↦ g (x 0))) :
    let δw : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t x ↦ t * (1 - t) * g (x 0)
    let δwt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t x ↦ (1 - 2 * t) * g (x 0)
    let d : ℝ := ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
      trueAwResidual ModelParams.midpoint awWitnessState awWitnessAdjoint 0 t x * δw t x
    HasDerivAt
      (fun ε ↦ lagrangian1D ModelParams.midpoint 0 0 0 0
        (perturbW awWitnessState δw ε) 0 0 0 0 (fun t x ↦ ε * δwt t x) awWitnessAdjoint)
      d 0 := by
  intro δw δwt d
  let q := ModelParams.midpoint
  have hom_eq : q.om = 0.50025 := ModelParams.midpoint_om
  have hof0 : reacOxygenFactor q (1 / 2) = 0 :=
    reacOxygenFactor_of_lt ModelParams.isPhysical_midpoint.2 (by rw [hom_eq]; norm_num)
  let gx : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ g (x 0)
  have hgx_cd : ContDiff ℝ 1 gx :=
    hg_cd.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.of_le le_top)
  have hi_cd : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 1) ↦
      (1 / 4 : ℝ) * (1 + Real.cos (y 0))) :=
    (contDiff_const.mul (contDiff_const.add contDiff_one_cos)).of_le le_top
  have hi_per : IsPeriodicBox 1 (fun y : EuclideanSpace ℝ (Fin 1) ↦
      (1 / 4 : ℝ) * (1 + Real.cos (y 0))) :=
    (IsPeriodicBox.const 1 |>.add isPeriodicBox_one_cos).comp ((1 / 4 : ℝ) * ·)
  have hbulk : ∀ ε t (x : EuclideanSpace ℝ (Fin 1)),
      lagrangian1DBulkIntegrand q (perturbW awWitnessState δw ε) 0 0 0 0
          (fun τ y ↦ ε * δwt τ y) awWitnessAdjoint t x =
        (Real.cos (x 0) * diffOp (fun _ ↦ q.κ * (1 / 2)) (awWitnessState.i t) x -
          q.δs * (1 / 2) * (1 / 2)) +
        ε * ((1 - 2 * t) * (Real.cos (x 0) * gx x) +
          (t * (1 - t)) * (Real.cos (x 0) * diffOp (fun y ↦ q.κ * gx y) (awWitnessState.i 0) x -
            q.δs * (1 / 2) * gx x)) := fun ε t x ↦ by
    have hdiff : diffOp (fun y ↦ q.κ * (1 / 2 + ε * δw t y))
        (fun y ↦ (1 / 4 : ℝ) * (1 + Real.cos (y 0))) x =
        diffOp (fun _ ↦ q.κ * (1 / 2)) (fun y ↦ (1 / 4 : ℝ) * (1 + Real.cos (y 0))) x +
          ε * (t * (1 - t)) * diffOp (fun y ↦ q.κ * gx y)
            (fun y ↦ (1 / 4 : ℝ) * (1 + Real.cos (y 0))) x := by
      have hfun : (fun y ↦ q.κ * (1 / 2 + ε * δw t y)) =
          fun y ↦ (q.κ * (1 / 2)) + (ε * (t * (1 - t))) * (q.κ * gx y) := by
        ext y; dsimp [δw, gx]; ring
      rw [hfun]
      exact diffOp_one_add_const_mul _ _ _ _ contDiff_const (contDiff_const.mul hgx_cd) hi_cd x
    rw [lagrangian1DBulkIntegrand_def]
    simp only [perturbW_p, perturbW_i, perturbW_n, perturbW_o, perturbW_w, perturbW_c,
      awWitnessState, awWitnessAdjoint, Pi.zero_apply]
    rw [reacOp_def, reacOp_def, hof0, hdiff]
    dsimp [δw, δwt, gx]
    ring
  let Icos : ℝ := ∫ x in omegaBox 1, Real.cos (x 0) * gx x
  let Idiff : ℝ := ∫ x in omegaBox 1,
    (Real.cos (x 0) * diffOp (fun y ↦ q.κ * gx y) (awWitnessState.i 0) x - q.δs * (1 / 2) * gx x)
  have hI_eq : ∫ x in omegaBox 1,
      trueAwResidual q awWitnessState awWitnessAdjoint 0 0 x * gx x = Idiff := by
    have hibp := integral_mul_diffOp_variation q.κ (contDiff_one_cos.of_le le_top) hgx_cd hi_cd
      isPeriodicBox_one_cos hg_per hi_per
    have hgrad_cos : ∀ y : EuclideanSpace ℝ (Fin 1),
        spatialGrad (fun z ↦ Real.cos (z 0)) y =
          (-Real.sin (y 0)) • EuclideanSpace.single (0 : Fin 1) 1 := fun y ↦
      spatialGrad_one_of_hasDerivAt Real.hasDerivAt_cos y
    have hgrad_i : ∀ y : EuclideanSpace ℝ (Fin 1),
        spatialGrad (fun z ↦ (1 / 4 : ℝ) * (1 + Real.cos (z 0))) y =
          (-(1 / 4 : ℝ) * Real.sin (y 0)) • EuclideanSpace.single (0 : Fin 1) 1 := fun y ↦ by
      refine spatialGrad_one_of_hasDerivAt (f := fun u ↦ (1 / 4 : ℝ) * (1 + Real.cos u))
        (f' := fun u ↦ -(1 / 4 : ℝ) * Real.sin u) (fun u ↦ ?_) y
      have h := ((Real.hasDerivAt_cos u).const_add 1).const_mul (1 / 4 : ℝ)
      convert h using 1; ring
    have hmatch : (fun x ↦ -(gx x * (q.κ * ⟪spatialGrad (fun z ↦ Real.cos (z 0)) x,
        spatialGrad (fun z ↦ (1 / 4 : ℝ) * (1 + Real.cos (z 0))) x⟫_ℝ))) =
        fun x ↦ -(q.κ / 4) * Real.sin (x 0) ^ 2 * gx x := by
      ext x
      rw [hgrad_cos x, hgrad_i x, real_inner_smul_left, real_inner_smul_right,
        EuclideanSpace.inner_single_left, PiLp.single_eq_same, conj_trivial]
      ring
    have hibp' : ∫ x in omegaBox 1,
        Real.cos (x 0) * diffOp (fun y ↦ q.κ * gx y) (awWitnessState.i 0) x =
        ∫ x in omegaBox 1, -(q.κ / 4) * Real.sin (x 0) ^ 2 * gx x := by
      change ∫ x in omegaBox 1,
          Real.cos (x 0) * diffOp (fun y ↦ q.κ * gx y)
            (fun z ↦ (1 / 4 : ℝ) * (1 + Real.cos (z 0))) x = _
      rw [hibp, ← integral_neg]
      exact setIntegral_congr_fun (measurableSet_omegaBox 1) fun x _ ↦ congrFun hmatch x
    have h1 : IntegrableOn (fun x ↦
        Real.cos (x 0) * diffOp (fun y ↦ q.κ * gx y) (awWitnessState.i 0) x)
        (omegaBox 1) volume :=
      (contDiff_one_cos.continuous.mul
        (continuous_diffOp (contDiff_const.mul hgx_cd) hi_cd)).continuousOn.integrableOn_compact
        (isCompact_omegaBox 1)
    have h2 : IntegrableOn (fun x ↦ q.δs * (1 / 2) * gx x) (omegaBox 1) volume :=
      (continuous_const.mul hgx_cd.continuous).continuousOn.integrableOn_compact
        (isCompact_omegaBox 1)
    have h1' : IntegrableOn (fun x ↦ -(q.κ / 4) * Real.sin (x 0) ^ 2 * gx x)
        (omegaBox 1) volume :=
      ((continuous_const.mul ((Real.continuous_sin.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous).pow 2)).mul
        hgx_cd.continuous).continuousOn.integrableOn_compact (isCompact_omegaBox 1)
    have htrue_congr : (fun x ↦ trueAwResidual q awWitnessState awWitnessAdjoint 0 0 x * gx x) =
        fun x ↦ -(q.κ / 4) * Real.sin (x 0) ^ 2 * gx x - q.δs * (1 / 2) * gx x := by
      ext x; rw [trueAwResidual_awWitness]; ring
    rw [htrue_congr, integral_sub h1' h2, ← hibp']
    exact (integral_sub h1 h2).symm
  have hd_eq : d = (1 / 6 : ℝ) * Idiff := by
    have hsp : ∀ t, ∫ x in omegaBox 1,
        trueAwResidual q awWitnessState awWitnessAdjoint 0 t x * δw t x =
        (t * (1 - t)) * Idiff := fun t ↦ by
      have heq : (fun x ↦ trueAwResidual q awWitnessState awWitnessAdjoint 0 t x * δw t x) =
          fun x ↦ (t * (1 - t)) *
            (trueAwResidual q awWitnessState awWitnessAdjoint 0 0 x * gx x) := by
        ext x; rw [trueAwResidual_awWitness 0 x, trueAwResidual_awWitness t x]; dsimp [δw, gx]; ring
      rw [setIntegral_congr_fun (measurableSet_omegaBox 1) (fun x _ ↦ congrFun heq x),
        integral_const_mul, hI_eq]
    change ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
      trueAwResidual q awWitnessState awWitnessAdjoint 0 t x * δw t x = (1 / 6 : ℝ) * Idiff
    simp_rw [hsp]
    rw [intervalIntegral.integral_mul_const, integral_unit_mul_one_sub]
  let L0 := lagrangian1D q 0 0 0 0 awWitnessState 0 0 0 0 0 awWitnessAdjoint
  have hL_eq : ∀ ε : ℝ,
      lagrangian1D q 0 0 0 0 (perturbW awWitnessState δw ε) 0 0 0 0
        (fun t x ↦ ε * δwt t x) awWitnessAdjoint = L0 + ε * d := fun ε ↦ by
    have hobj : objective1D q (perturbW awWitnessState δw ε) 0 0 0 =
        objective1D q awWitnessState 0 0 0 := by
      have h1 : ∀ x, (perturbW awWitnessState δw ε).w 1 x = awWitnessState.w 1 x := fun x ↦ by
        simp [perturbW_w, δw]
      simp only [objective1D_def, perturbW_p, perturbW_i, perturbW_n, h1]
    have hinit : (∫ x in omegaBox 1,
        lagrangian1DInitIntegrand 0 (perturbW awWitnessState δw ε) awWitnessAdjoint x) =
        ∫ x in omegaBox 1, lagrangian1DInitIntegrand 0 awWitnessState awWitnessAdjoint x := by
      have h0 : ∀ x, (perturbW awWitnessState δw ε).w 0 x = awWitnessState.w 0 x := fun x ↦ by
        simp [perturbW_w, δw]
      refine setIntegral_congr_fun (measurableSet_omegaBox 1) fun x _ ↦ ?_
      simp only [lagrangian1DInitIntegrand_def, perturbW_p, perturbW_i, perturbW_n, perturbW_o, h0]
    have hInt0 : ∀ t, IntegrableOn (fun x ↦
        Real.cos (x 0) * diffOp (fun _ ↦ q.κ * (1 / 2)) (awWitnessState.i t) x -
          q.δs * (1 / 2) * (1 / 2)) (omegaBox 1) volume := fun t ↦
      ((contDiff_one_cos.continuous.mul
        (continuous_diffOp contDiff_const hi_cd)).sub
        continuous_const).continuousOn.integrableOn_compact (isCompact_omegaBox 1)
    have hInt1 : IntegrableOn (fun x ↦ Real.cos (x 0) * gx x) (omegaBox 1) volume :=
      (contDiff_one_cos.continuous.mul hgx_cd.continuous).continuousOn.integrableOn_compact
        (isCompact_omegaBox 1)
    have hInt2 : IntegrableOn (fun x ↦
        Real.cos (x 0) * diffOp (fun y ↦ q.κ * gx y) (awWitnessState.i 0) x -
          q.δs * (1 / 2) * gx x) (omegaBox 1) volume :=
      (((contDiff_one_cos.continuous.mul
        (continuous_diffOp (contDiff_const.mul hgx_cd) hi_cd))).sub
        (continuous_const.mul hgx_cd.continuous)).continuousOn.integrableOn_compact
        (isCompact_omegaBox 1)
    have hspatial : ∀ t, ∫ x in omegaBox 1,
        lagrangian1DBulkIntegrand q (perturbW awWitnessState δw ε) 0 0 0 0
          (fun τ y ↦ ε * δwt τ y) awWitnessAdjoint t x =
        (∫ x in omegaBox 1, lagrangian1DBulkIntegrand q awWitnessState 0 0 0 0 0
          awWitnessAdjoint t x) +
        ε * ((1 - 2 * t) * Icos + (t * (1 - t)) * Idiff) := fun t ↦ by
      have hL0t : (fun x ↦ lagrangian1DBulkIntegrand q awWitnessState 0 0 0 0 0
          awWitnessAdjoint t x) =
          fun x ↦ Real.cos (x 0) * diffOp (fun _ ↦ q.κ * (1 / 2)) (awWitnessState.i t) x -
            q.δs * (1 / 2) * (1 / 2) := by
        ext x
        have h0 : perturbW awWitnessState δw 0 = awWitnessState := by
          ext τ y <;> simp [perturbW]
        have h0t : (fun τ (y : EuclideanSpace ℝ (Fin 1)) ↦ (0 : ℝ) * δwt τ y) = 0 :=
          funext fun _ ↦ funext fun _ ↦ zero_mul _
        have h := hbulk 0 t x
        rw [h0, h0t, zero_mul, add_zero] at h
        exact h
      have hadd1 := integral_add (hInt0 t)
        (((hInt1.const_mul (1 - 2 * t)).add (hInt2.const_mul (t * (1 - t)))).const_mul ε)
      have hadd2 := integral_add (hInt1.const_mul (1 - 2 * t)) (hInt2.const_mul (t * (1 - t)))
      dsimp only at hadd1 hadd2
      rw [setIntegral_congr_fun (measurableSet_omegaBox 1) (fun x _ ↦ hbulk ε t x)]
      erw [hadd1]
      rw [hL0t, integral_const_mul]
      erw [hadd2]
      rw [integral_const_mul, integral_const_mul]
    have ht0 : IntervalIntegrable (fun t ↦
        ∫ x in omegaBox 1, lagrangian1DBulkIntegrand q awWitnessState 0 0 0 0 0
          awWitnessAdjoint t x) volume 0 1 := by
      have hconst_t : ∀ t, (∫ x in omegaBox 1, lagrangian1DBulkIntegrand q awWitnessState 0 0 0 0 0
          awWitnessAdjoint t x) =
          ∫ x in omegaBox 1, lagrangian1DBulkIntegrand q awWitnessState 0 0 0 0 0
            awWitnessAdjoint 0 x := fun t ↦ rfl
      simp_rw [hconst_t]
      exact intervalIntegrable_const
    have ht1 : IntervalIntegrable (fun t ↦
        ε * ((1 - 2 * t) * Icos + (t * (1 - t)) * Idiff)) volume 0 1 := by
      have hcont : Continuous (fun t : ℝ ↦
          ε * ((1 - 2 * t) * Icos + (t * (1 - t)) * Idiff)) := by fun_prop
      exact hcont.intervalIntegrable 0 1
    have ht1' : IntervalIntegrable (fun t : ℝ ↦ (1 - 2 * t) * Icos) volume 0 1 := by
      have hcont : Continuous (fun t : ℝ ↦ (1 - 2 * t) * Icos) := by fun_prop
      exact hcont.intervalIntegrable 0 1
    have ht2' : IntervalIntegrable (fun t : ℝ ↦ (t * (1 - t)) * Idiff) volume 0 1 := by
      have hcont : Continuous (fun t : ℝ ↦ (t * (1 - t)) * Idiff) := by fun_prop
      exact hcont.intervalIntegrable 0 1
    rw [lagrangian1D_def, hobj, hinit]
    simp_rw [hspatial]
    rw [intervalIntegral.integral_add ht0 ht1, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ht1' ht2', intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const, integral_unit_one_sub_two, integral_unit_mul_one_sub,
      zero_mul, zero_add, ← hd_eq]
    dsimp [L0, lagrangian1D]
    ring
  have hderiv : HasDerivAt (fun ε : ℝ ↦ L0 + ε * d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add L0
  exact hderiv.congr_of_eventuallyEq (Eventually.of_forall hL_eq)

/-! ### Formal Counterexamples to the Printed 1D Adjoint and Gradient Equations -/

/-- Counterexample for the printed 1D `a_w` adjoint PDE on `ModelParams.midpoint` and a smooth
`2π`-periodic trajectory `(s, a)`:
1. With `δwOxy(t, x) = t(1 - t)`, the Gateaux derivative of `lagrangian1D` matches the true
   `L²`-pairing with `trueAwResidual` and differs from both printed equations because
   `δ_s = 4.5 ≠ 10.5 = δ_c`.
2. With `δwDiff(t, x) = t(1 - t) cos(2 x₀)`, `i(t, x) = (1 + cos(x₀))/4`, and
   `a_w(t, x) - a_i(t, x) = cos(x₀)`, the Gateaux derivative of `lagrangian1D` is strictly
   positive (`κ π / 48 > 0`), whereas both readings of the un-integrated diffusion term give
   strictly negative values (`-κ π / 48` and `-κ π / 24`), and they also disagree pointwise at
   `(1/2, 0)`. -/
theorem erratum_adjoint_aw_pde :
    ∃ (s : ForwardState1D) (a : AdjointState1D)
      (δwOxy δwtOxy δwDiff δwtDiff : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (dOxy dDiff : ℝ),
      ModelParams.midpoint.IsPhysical ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x,
        0 ≤ s.p t x ∧ 0 ≤ s.i t x ∧ 0 ≤ s.n t x ∧ s.c t x ≤ 1 ∧
        0 ≤ s.o t x ∧ s.o t x ≤ 1 ∧ 0 ≤ s.w t x ∧ s.w t x ≤ 1 ∧
        s.c t x + s.w t x ≤ 1) ∧
      (∀ t, IsPeriodicBox 1 (s.i t) ∧ IsPeriodicBox 1 (a.aw t) ∧
        IsPeriodicBox 1 (δwOxy t) ∧ IsPeriodicBox 1 (δwDiff t)) ∧
      (∀ x, δwOxy 0 x = 0 ∧ δwOxy 1 x = 0 ∧ δwDiff 0 x = 0 ∧ δwDiff 1 x = 0) ∧
      (∀ x t, HasDerivAt (fun τ ↦ δwOxy τ x) (δwtOxy t x) t ∧
        HasDerivAt (fun τ ↦ δwDiff τ x) (δwtDiff t x) t) ∧
      HasDerivAt
        (fun ε ↦ lagrangian1D ModelParams.midpoint 0 0 0 0
          (perturbW s δwOxy ε) 0 0 0 0 (fun t x ↦ ε * δwtOxy t x) a)
        dOxy 0 ∧
      HasDerivAt
        (fun ε ↦ lagrangian1D ModelParams.midpoint 0 0 0 0
          (perturbW s δwDiff ε) 0 0 0 0 (fun t x ↦ ε * δwtDiff t x) a)
        dDiff 0 ∧
      dOxy = ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
          trueAwResidual ModelParams.midpoint s a 0 t x * δwOxy t x ∧
      dDiff = ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
          trueAwResidual ModelParams.midpoint s a 0 t x * δwDiff t x ∧
      dOxy ≠ ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
          printedAwResidualMul ModelParams.midpoint s a 0 t x * δwOxy t x ∧
      dOxy ≠ ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
          printedAwResidualOp ModelParams.midpoint s a 0 t x * δwOxy t x ∧
      0 < dDiff ∧
      (∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
          printedAwResidualMul ModelParams.midpoint s a 0 t x * δwDiff t x) < 0 ∧
      (∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
          printedAwResidualOp ModelParams.midpoint s a 0 t x * δwDiff t x) < 0 ∧
      trueAwResidual ModelParams.midpoint s a 0 (1 / 2) 0 ≠
        printedAwResidualMul ModelParams.midpoint s a 0 (1 / 2) 0 ∧
      trueAwResidual ModelParams.midpoint s a 0 (1 / 2) 0 ≠
        printedAwResidualOp ModelParams.midpoint s a 0 (1 / 2) 0 := by
  let q := ModelParams.midpoint
  have hκ : q.κ = 0.0505 := ModelParams.midpoint_κ
  have hδc : q.δc = 10.5 := ModelParams.midpoint_δc
  have hδs : q.δs = 4.5 := ModelParams.midpoint_δs
  let s := awWitnessState
  let a := awWitnessAdjoint
  let δwOxy : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t _ ↦ t * (1 - t) * 1
  let δwtOxy : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t _ ↦ (1 - 2 * t) * 1
  let δwDiff : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t x ↦ t * (1 - t) * Real.cos (2 * x 0)
  let δwtDiff : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t x ↦ (1 - 2 * t) * Real.cos (2 * x 0)
  let dOxy : ℝ := ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
    trueAwResidual q s a 0 t x * δwOxy t x
  let dDiff : ℝ := ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
    trueAwResidual q s a 0 t x * δwDiff t x
  have hpmul : ∀ t x, printedAwResidualMul q s a 0 t x =
      -(q.κ / 4) * Real.cos (x 0) ^ 2 - q.δc * (1 / 2) := fun t x ↦ by
    rw [printedAwResidualMul_def]
    simp only [s, a, awWitnessState, awWitnessAdjoint, Pi.zero_apply, sub_zero]
    rw [reacOpDerivW_midpoint_half, reacOpDerivW_midpoint_half, diffOp_one_const_cos q.κ x]
    ring
  have hpop : ∀ t x, printedAwResidualOp q s a 0 t x =
      -(q.κ / 4) * Real.cos (2 * x 0) - q.δc * (1 / 2) := fun t x ↦ by
    rw [printedAwResidualOp_def]
    simp only [s, a, awWitnessState, awWitnessAdjoint, Pi.zero_apply, sub_zero]
    rw [reacOpDerivW_midpoint_half, reacOpDerivW_midpoint_half, diffOp_one_cos_cos q.κ x]
    ring
  have hdOxy_val : dOxy = -(3 * Real.pi / 4 + q.κ * Real.pi / 24) := by
    have hcongr : dOxy = ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
        (-(q.κ / 4) * Real.sin (x 0) ^ 2 - q.δs * (1 / 2)) * (t * (1 - t) * 1) := by
      refine intervalIntegral.integral_congr fun t _ ↦
        setIntegral_congr_fun (measurableSet_omegaBox 1) fun x _ ↦ ?_
      rw [trueAwResidual_awWitness]
    rw [hcongr, integral_spacetime_witness (fun u ↦ Real.sin u ^ 2) (fun _ ↦ 1)
      (Real.continuous_sin.pow 2) continuous_const]
    simp only [mul_one, integral_sin_sq_two_pi, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul]
    rw [hδs]; ring
  have hdDiff_val : dDiff = q.κ * Real.pi / 48 := by
    have hcongr : dDiff = ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
        (-(q.κ / 4) * Real.sin (x 0) ^ 2 - q.δs * (1 / 2)) *
          (t * (1 - t) * Real.cos (2 * x 0)) := by
      refine intervalIntegral.integral_congr fun t _ ↦
        setIntegral_congr_fun (measurableSet_omegaBox 1) fun x _ ↦ ?_
      rw [trueAwResidual_awWitness]
    rw [hcongr, integral_spacetime_witness (fun u ↦ Real.sin u ^ 2) (fun u ↦ Real.cos (2 * u))
      (Real.continuous_sin.pow 2) (Real.continuous_cos.comp (continuous_const.mul continuous_id)),
      integral_sin_sq_mul_cos_two_mul, integral_cos_two_mul_zero]
    ring
  refine ⟨s, a, δwOxy, δwtOxy, δwDiff, δwtDiff, dOxy, dDiff,
    ModelParams.isPhysical_midpoint, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _ x
    have hcos := Real.cos_le_one (x 0)
    have hcos' := Real.neg_one_le_cos (x 0)
    simp only [ForwardState1D.c_apply, s, awWitnessState, Pi.zero_apply]
    refine ⟨le_rfl, by linarith, le_rfl, by linarith, by norm_num, by norm_num, by norm_num,
      by norm_num, by linarith⟩
  · intro t
    refine ⟨(IsPeriodicBox.const 1 |>.add isPeriodicBox_one_cos).comp ((1 / 4 : ℝ) * ·),
      isPeriodicBox_one_cos, IsPeriodicBox.const _, ?_⟩
    exact (by simpa using isPeriodicBox_one_cos_nat 2 :
      IsPeriodicBox 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.cos (2 * x 0))).comp
        (t * (1 - t) * ·)
  · intro x; simp [δwOxy, δwDiff]
  · intro x t
    constructor
    · refine (((hasDerivAt_id t).fun_mul
        ((hasDerivAt_id t).const_sub 1)).mul_const (1 : ℝ)).congr_deriv ?_
      dsimp [δwtOxy]; ring
    · refine (((hasDerivAt_id t).fun_mul ((hasDerivAt_id t).const_sub 1)).mul_const
        (Real.cos (2 * x 0))).congr_deriv ?_
      dsimp [δwtDiff]; ring
  · exact hasDerivAt_lagrangian1D_awWitness (fun _ ↦ 1) contDiff_const (IsPeriodicBox.const 1)
  · exact hasDerivAt_lagrangian1D_awWitness (fun u ↦ Real.cos (2 * u))
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
      (by simpa using isPeriodicBox_one_cos_nat 2)
  · have hcongr : (∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
        printedAwResidualMul q s a 0 t x * δwOxy t x) =
        ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
          (-(q.κ / 4) * Real.cos (x 0) ^ 2 - q.δc * (1 / 2)) * (t * (1 - t) * 1) := by
      refine intervalIntegral.integral_congr fun t _ ↦
        setIntegral_congr_fun (measurableSet_omegaBox 1) fun x _ ↦ ?_
      rw [hpmul]
    rw [hcongr, integral_spacetime_witness (fun u ↦ Real.cos u ^ 2) (fun _ ↦ 1)
      (Real.continuous_cos.pow 2) continuous_const]
    simp only [mul_one, integral_cos_sq_two_pi, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul]
    rw [hdOxy_val, hδc]
    have hpi : 0 < Real.pi := Real.pi_pos
    linarith
  · have hcongr : (∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
        printedAwResidualOp q s a 0 t x * δwOxy t x) =
        ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
          (-(q.κ / 4) * Real.cos (2 * x 0) - q.δc * (1 / 2)) * (t * (1 - t) * 1) := by
      refine intervalIntegral.integral_congr fun t _ ↦
        setIntegral_congr_fun (measurableSet_omegaBox 1) fun x _ ↦ ?_
      rw [hpop]
    rw [hcongr, integral_spacetime_witness (fun u ↦ Real.cos (2 * u)) (fun _ ↦ 1)
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)) continuous_const]
    simp only [mul_one, integral_cos_two_mul_zero, mul_zero, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul]
    rw [hdOxy_val, hκ, hδc]
    have hpi : 0 < Real.pi := Real.pi_pos
    linarith
  · rw [hdDiff_val, hκ]; positivity
  · have hcongr : (∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
        printedAwResidualMul q s a 0 t x * δwDiff t x) =
        ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
          (-(q.κ / 4) * Real.cos (x 0) ^ 2 - q.δc * (1 / 2)) *
            (t * (1 - t) * Real.cos (2 * x 0)) := by
      refine intervalIntegral.integral_congr fun t _ ↦
        setIntegral_congr_fun (measurableSet_omegaBox 1) fun x _ ↦ ?_
      rw [hpmul]
    rw [hcongr, integral_spacetime_witness (fun u ↦ Real.cos u ^ 2) (fun u ↦ Real.cos (2 * u))
      (Real.continuous_cos.pow 2) (Real.continuous_cos.comp (continuous_const.mul continuous_id)),
      integral_cos_sq_mul_cos_two_mul, integral_cos_two_mul_zero, hκ]
    have hpi : 0 < Real.pi := Real.pi_pos
    linarith
  · have hcongr : (∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
        printedAwResidualOp q s a 0 t x * δwDiff t x) =
        ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
          (-(q.κ / 4) * Real.cos (2 * x 0) - q.δc * (1 / 2)) *
            (t * (1 - t) * Real.cos (2 * x 0)) := by
      refine intervalIntegral.integral_congr fun t _ ↦
        setIntegral_congr_fun (measurableSet_omegaBox 1) fun x _ ↦ ?_
      rw [hpop]
    rw [hcongr, integral_spacetime_witness (fun u ↦ Real.cos (2 * u)) (fun u ↦ Real.cos (2 * u))
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)),
      show (fun u ↦ Real.cos (2 * u) * Real.cos (2 * u)) = fun u ↦ Real.cos (2 * u) ^ 2 by
        ext u; ring,
      integral_cos_two_mul_sq, integral_cos_two_mul_zero, hκ]
    have hpi : 0 < Real.pi := Real.pi_pos
    linarith
  · rw [trueAwResidual_awWitness, hpmul]
    simp only [PiLp.zero_apply, Real.sin_zero, Real.cos_zero]
    dsimp only [q]
    rw [hκ, hδs, hδc]
    norm_num
  · rw [trueAwResidual_awWitness, hpop]
    simp only [PiLp.zero_apply, Real.sin_zero, mul_zero, Real.cos_zero]
    dsimp only [q]
    rw [hκ, hδs, hδc]
    norm_num

/-- Counterexample for the printed `ρ`-gradient expression on `ModelParams.midpoint` with constant
admissible concentrations `p = 1/4, i = 1/4, n = 0, o = 1, w = 1/2` (`c + w = 1`) and adjoint
`a_p = 0, a_i = 1, a_n = 0, a_o = 0, a_w = 0`: the exact derivative of `lagrangian1D` with
respect to `ρ` is `-(π / 8) < 0`, whereas `printedGradRho1D` vanishes because it uses `(a_p - a_w)`
instead of `(a_i - a_w)` in the second reaction term. -/
theorem erratum_grad_rho :
    ∃ (p₀ : EuclideanSpace ℝ (Fin 1) → ℝ) (s : ForwardState1D) (a : AdjointState1D) (dρ : ℝ),
      ModelParams.midpoint.IsPhysical ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x,
        0 ≤ s.p t x ∧ 0 ≤ s.i t x ∧ 0 ≤ s.n t x ∧ s.c t x ≤ 1 ∧
        0 ≤ s.o t x ∧ s.o t x ≤ 1 ∧ 0 ≤ s.w t x ∧ s.w t x ≤ 1 ∧
        s.c t x + s.w t x = 1) ∧
      HasDerivAt
        (fun ρ' ↦ lagrangian1D { ModelParams.midpoint with ρ := ρ' }
          p₀ 0 0 0 s 0 0 0 0 0 a)
        dρ ModelParams.midpoint.ρ ∧
      dρ < 0 ∧
      printedGradRho1D ModelParams.midpoint s a = 0 ∧
      dρ ≠ printedGradRho1D ModelParams.midpoint s a := by
  let p₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1 / 4
  let s : ForwardState1D := {
    p := fun _ _ ↦ 1 / 4
    i := fun _ _ ↦ 1 / 4
    n := 0
    o := fun _ _ ↦ 1
    w := fun _ _ ↦ 1 / 2 }
  let a : AdjointState1D := {
    ap := 0
    ai := fun _ _ ↦ 1
    an := 0
    ao := 0
    aw := 0 }
  refine ⟨p₀, s, a, -(Real.pi / 8), ModelParams.isPhysical_midpoint, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _ x
    simp only [ForwardState1D.c_apply, s, Pi.zero_apply]
    norm_num
  · have hoinv : ModelParams.midpoint.oinv = 0.6 := ModelParams.midpoint_oinv
    have hof : ∀ ρ' : ℝ, reacOxygenFactor { ModelParams.midpoint with ρ := ρ' } 1 = 1 := fun ρ' ↦
      reacOxygenFactor_of_gt (by change ModelParams.midpoint.oinv < 1; rw [hoinv]; norm_num)
    let C₀ : ℝ :=
      -alphaFn ModelParams.midpoint 1 * (1 / 4) * (1 - 1 / 4) +
        betaFn ModelParams.midpoint 1 * (1 / 4) * (1 - 1 / 4) +
        gammaFn ModelParams.midpoint 1 * (1 / 4) * (1 - 0)
    have hL_eq : ∀ ρ' : ℝ,
        lagrangian1D { ModelParams.midpoint with ρ := ρ' } p₀ 0 0 0 s 0 0 0 0 0 a =
          (objective1D ModelParams.midpoint s 0 0 0 + 2 * Real.pi * C₀ +
            ∫ x in omegaBox 1, lagrangian1DInitIntegrand p₀ s a x) +
          ρ' * -(Real.pi / 8) := fun ρ' ↦ by
      have hobj : objective1D { ModelParams.midpoint with ρ := ρ' } s 0 0 0 =
          objective1D ModelParams.midpoint s 0 0 0 := objective1D_congr_ie rfl
      have hα : alphaFn { ModelParams.midpoint with ρ := ρ' } 1 =
          alphaFn ModelParams.midpoint 1 := by simp only [alphaFn_def]
      have hβ : betaFn { ModelParams.midpoint with ρ := ρ' } 1 =
          betaFn ModelParams.midpoint 1 := by simp only [betaFn_def]
      have hγ : gammaFn { ModelParams.midpoint with ρ := ρ' } 1 =
          gammaFn ModelParams.midpoint 1 := by simp only [gammaFn_def]
      have hbulk : ∀ t x, lagrangian1DBulkIntegrand { ModelParams.midpoint with ρ := ρ' }
          s 0 0 0 0 0 a t x = C₀ - ρ' * (1 / 16) := fun t x ↦ by
        have hreac : reacOp { ModelParams.midpoint with ρ := ρ' } (1 / 2) 0 (1 / 2) 1 (1 / 4) =
            ρ' * (1 / 16) := by
          rw [reacOp_def, hof ρ', reacRate_zero_gray]
          change (1 : ℝ) * (ρ' * (1 / 2)) * (1 / 4) * (1 - 1 / 2) = ρ' * (1 / 16)
          ring
        have hdiff0 : diffOp (fun _ ↦ ({ ModelParams.midpoint with ρ := ρ' }).κ * (1 / 2))
            (s.i t) x = 0 := diffOp_one_const_fn (1 / 4) x
        have hct : s.c t x = 1 / 2 := by
          simp only [ForwardState1D.c_apply, s, Pi.zero_apply]; norm_num
        rw [lagrangian1DBulkIntegrand_def]
        simp only [s, a, Pi.zero_apply, hct, zero_mul, add_zero, zero_add, sub_zero, one_mul,
          hdiff0, hreac, hα, hβ, hγ, C₀]
        ring
      rw [lagrangian1D_def, hobj]
      have hsp : ∀ t, ∫ x in omegaBox 1,
          lagrangian1DBulkIntegrand { ModelParams.midpoint with ρ := ρ' } s 0 0 0 0 0 a t x =
          2 * Real.pi * (C₀ - ρ' * (1 / 16)) := fun t ↦ by
        rw [setIntegral_congr_fun (measurableSet_omegaBox 1) (fun x _ ↦ hbulk t x),
          integral_omegaBox_one_const]
      simp_rw [hsp]
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
      ring
    let C₁ : ℝ := objective1D ModelParams.midpoint s 0 0 0 + 2 * Real.pi * C₀ +
      ∫ x in omegaBox 1, lagrangian1DInitIntegrand p₀ s a x
    have hderiv : HasDerivAt (fun ρ' : ℝ ↦ C₁ + ρ' * -(Real.pi / 8))
        (-(Real.pi / 8)) ModelParams.midpoint.ρ := by
      simpa using ((hasDerivAt_id ModelParams.midpoint.ρ).mul_const (-(Real.pi / 8))).const_add C₁
    exact hderiv.congr_of_eventuallyEq (Eventually.of_forall hL_eq)
  · linarith [Real.pi_pos]
  · rw [printedGradRho1D_def]; simp [a]
  · have hp0 : printedGradRho1D ModelParams.midpoint s a = 0 := by
      rw [printedGradRho1D_def]; simp [a]
    rw [hp0]
    linarith [Real.pi_pos]

/-- Counterexample for the printed `o_i`-gradient expression on `ModelParams.midpoint` with
constant admissible concentrations `p = 1/4, i = 0, n = 0, o = 0.55 ∈ (o_m, o_i), w = 1/2`
and adjoint `a_p = 1, a_i = 0, a_n = 1, a_o = 0, a_w = 0`: `printedGradOinv1D` vanishes,
whereas the true derivative of `lagrangian1D` with respect to `oinv` is strictly positive due to
the `∂α/∂o_i` and `∂(R p)/∂o_i` contributions. -/
theorem erratum_grad_oinv :
    ∃ (p₀ : EuclideanSpace ℝ (Fin 1) → ℝ) (s : ForwardState1D) (a : AdjointState1D) (doi : ℝ),
      ModelParams.midpoint.IsPhysical ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x,
        0 ≤ s.p t x ∧ 0 ≤ s.i t x ∧ 0 ≤ s.n t x ∧ s.c t x ≤ 1 ∧
        0 ≤ s.o t x ∧ s.o t x ≤ 1 ∧ 0 ≤ s.w t x ∧ s.w t x ≤ 1 ∧
        s.c t x + s.w t x ≤ 1) ∧
      HasDerivAt
        (fun oinv' ↦ lagrangian1D { ModelParams.midpoint with oinv := oinv' }
          p₀ 0 0 0 s 0 0 0 0 0 a)
        doi ModelParams.midpoint.oinv ∧
      0 < doi ∧
      printedGradOinv1D ModelParams.midpoint s a = 0 ∧
      doi ≠ printedGradOinv1D ModelParams.midpoint s a := by
  let p₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1 / 4
  let s : ForwardState1D := {
    p := fun _ _ ↦ 1 / 4
    i := 0
    n := 0
    o := fun _ _ ↦ 0.55
    w := fun _ _ ↦ 1 / 2 }
  let a : AdjointState1D := {
    ap := fun _ _ ↦ 1
    ai := 0
    an := fun _ _ ↦ 1
    ao := 0
    aw := 0 }
  let rDeriv : ℝ :=
    (2 * (0.4005 - 0.55) / (0.6 - 0.4005) ^ 2) *
      ModelParams.midpoint.ρ * (1 / 2) * (1 / 4) * (1 - 1 / 4)
  let doi : ℝ := 2 * Real.pi * (alphaDerivOinv ModelParams.midpoint 0.55 * (1 / 4) - rDeriv)
  have hdoi_pos : 0 < doi := by
    have hα_pos : 0 < alphaDerivOinv ModelParams.midpoint 0.55 := by
      rw [alphaDerivOinv_def]
      exact mul_pos ModelParams.isPhysical_midpoint.pos_all.2.2.1
        (smoothHeavisideDeriv_pos (by rw [omegaStandard_def]; norm_num) _)
    have hρ : ModelParams.midpoint.ρ = 15 := ModelParams.midpoint_ρ
    have hr_neg : rDeriv < 0 := by dsimp [rDeriv]; rw [hρ]; norm_num
    have hpi : 0 < Real.pi := Real.pi_pos
    dsimp [doi]
    nlinarith
  refine ⟨p₀, s, a, doi, ModelParams.isPhysical_midpoint, ?_, ?_, hdoi_pos, ?_, ?_⟩
  · intro t _ x
    simp only [ForwardState1D.c_apply, s, Pi.zero_apply]
    norm_num
  · have hL_eq : ∀ oinv' : ℝ,
        lagrangian1D { ModelParams.midpoint with oinv := oinv' } p₀ 0 0 0 s 0 0 0 0 0 a =
          objective1D ModelParams.midpoint s 0 0 0 +
            2 * Real.pi * (alphaFn { ModelParams.midpoint with oinv := oinv' } 0.55 * (1 / 4) -
              reacOp { ModelParams.midpoint with oinv := oinv' } (1 / 2) 0 (1 / 4) 0.55 (1 / 4)) +
            ∫ x in omegaBox 1, lagrangian1DInitIntegrand p₀ s a x := fun oinv' ↦ by
      have hobj : objective1D { ModelParams.midpoint with oinv := oinv' } s 0 0 0 =
          objective1D ModelParams.midpoint s 0 0 0 := objective1D_congr_ie rfl
      have hbulk : ∀ t x,
          lagrangian1DBulkIntegrand { ModelParams.midpoint with oinv := oinv' }
              s 0 0 0 0 0 a t x =
            alphaFn { ModelParams.midpoint with oinv := oinv' } 0.55 * (1 / 4) -
              reacOp { ModelParams.midpoint with oinv := oinv' }
                (1 / 2) 0 (1 / 4) 0.55 (1 / 4) := fun t x ↦ by
        have hct : s.c t x = 1 / 4 := by
          simp only [ForwardState1D.c_apply, s, Pi.zero_apply]; norm_num
        rw [lagrangian1DBulkIntegrand_def]
        simp only [s, a, Pi.zero_apply, hct, zero_mul, mul_zero, mul_one, sub_zero, add_zero,
          zero_add, one_mul]
        ring
      have hsp : ∀ t, ∫ x in omegaBox 1,
          lagrangian1DBulkIntegrand { ModelParams.midpoint with oinv := oinv' }
            s 0 0 0 0 0 a t x =
          2 * Real.pi * (alphaFn { ModelParams.midpoint with oinv := oinv' } 0.55 * (1 / 4) -
            reacOp { ModelParams.midpoint with oinv := oinv' }
              (1 / 2) 0 (1 / 4) 0.55 (1 / 4)) := fun t ↦ by
        rw [setIntegral_congr_fun (measurableSet_omegaBox 1) (fun x _ ↦ hbulk t x),
          integral_omegaBox_one_const]
      rw [lagrangian1D_def, hobj]
      simp_rw [hsp]
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    have hd_reac : HasDerivAt
        (fun oinv' ↦ reacOp { ModelParams.midpoint with oinv := oinv' }
          (1 / 2) 0 (1 / 4) 0.55 (1 / 4))
        rDeriv ModelParams.midpoint.oinv := by
      have h := (((hasDerivAt_reacOxygenFactor_midpoint_oinv.mul_const
        ModelParams.midpoint.ρ).mul_const (1 / 2 : ℝ)).mul_const (1 / 4 : ℝ)).mul_const
          (1 - 1 / 4 : ℝ)
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun oinv' ↦ ?_)
      dsimp only
      rw [reacOp_def, reacRate_zero_gray]
      dsimp only
      ring
    have hd_alpha := (hasDerivAt_alphaFn_oinv ModelParams.midpoint 0.55).mul_const (1 / 4 : ℝ)
    have hd_full :=
      (((hd_alpha.fun_sub hd_reac).const_mul (2 * Real.pi)).const_add
        (objective1D ModelParams.midpoint s 0 0 0)).add_const
          (∫ x in omegaBox 1, lagrangian1DInitIntegrand p₀ s a x)
    refine (hd_full.congr_of_eventuallyEq (Eventually.of_forall fun oinv' ↦ ?_)).congr_deriv
      (by ring)
    dsimp only
    exact hL_eq oinv'
  · rw [printedGradOinv1D_def]; simp [s, a]
  · have hp0 : printedGradOinv1D ModelParams.midpoint s a = 0 := by
      rw [printedGradOinv1D_def]; simp [s, a]
    rw [hp0]
    exact hdoi_pos.ne'

/-- Counterexample for the printed `o_h`-gradient expression on `ModelParams.midpoint` with
constant admissible concentrations `p = 1/4, i = 0, n = 0, o = 0.55 ∈ (o_m, o_i), w = 1/2`
and adjoint `a_p = 1, a_i = 1, a_n = 1, a_o = 0, a_w = 0`: `printedGradOhyp1D` vanishes,
whereas the true derivative of `lagrangian1D` with respect to `ohyp` is strictly positive due to
the omitted `∂(R p)/∂o_h` contribution through `o_m = (o_i + o_h)/2`. -/
theorem erratum_grad_ohyp :
    ∃ (p₀ : EuclideanSpace ℝ (Fin 1) → ℝ) (s : ForwardState1D) (a : AdjointState1D) (doh : ℝ),
      ModelParams.midpoint.IsPhysical ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x,
        0 ≤ s.p t x ∧ 0 ≤ s.i t x ∧ 0 ≤ s.n t x ∧ s.c t x ≤ 1 ∧
        0 ≤ s.o t x ∧ s.o t x ≤ 1 ∧ 0 ≤ s.w t x ∧ s.w t x ≤ 1 ∧
        s.c t x + s.w t x ≤ 1) ∧
      HasDerivAt
        (fun ohyp' ↦ lagrangian1D { ModelParams.midpoint with ohyp := ohyp' }
          p₀ 0 0 0 s 0 0 0 0 0 a)
        doh ModelParams.midpoint.ohyp ∧
      0 < doh ∧
      printedGradOhyp1D ModelParams.midpoint s a = 0 ∧
      doh ≠ printedGradOhyp1D ModelParams.midpoint s a := by
  let p₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1 / 4
  let s : ForwardState1D := {
    p := fun _ _ ↦ 1 / 4
    i := 0
    n := 0
    o := fun _ _ ↦ 0.55
    w := fun _ _ ↦ 1 / 2 }
  let a : AdjointState1D := {
    ap := fun _ _ ↦ 1
    ai := fun _ _ ↦ 1
    an := fun _ _ ↦ 1
    ao := 0
    aw := 0 }
  let rDeriv : ℝ :=
    (2 * (0.55 - 0.6) / (0.6 - 0.4005) ^ 2) *
      ModelParams.midpoint.ρ * (1 / 2) * (1 / 4) * (1 - 1 / 4)
  let doh : ℝ := 2 * Real.pi * (-rDeriv)
  have hdoh_pos : 0 < doh := by
    have hρ : ModelParams.midpoint.ρ = 15 := ModelParams.midpoint_ρ
    have hr_neg : rDeriv < 0 := by dsimp [rDeriv]; rw [hρ]; norm_num
    have hpi : 0 < Real.pi := Real.pi_pos
    dsimp [doh]
    nlinarith
  refine ⟨p₀, s, a, doh, ModelParams.isPhysical_midpoint, ?_, ?_, hdoh_pos, ?_, ?_⟩
  · intro t _ x
    simp only [ForwardState1D.c_apply, s, Pi.zero_apply]
    norm_num
  · have hL_eq : ∀ ohyp' : ℝ,
        lagrangian1D { ModelParams.midpoint with ohyp := ohyp' } p₀ 0 0 0 s 0 0 0 0 0 a =
          objective1D ModelParams.midpoint s 0 0 0 +
            2 * Real.pi * (-reacOp { ModelParams.midpoint with ohyp := ohyp' }
              (1 / 2) 0 (1 / 4) 0.55 (1 / 4)) +
            ∫ x in omegaBox 1, lagrangian1DInitIntegrand p₀ s a x := fun ohyp' ↦ by
      have hobj : objective1D { ModelParams.midpoint with ohyp := ohyp' } s 0 0 0 =
          objective1D ModelParams.midpoint s 0 0 0 := objective1D_congr_ie rfl
      have hreac_i : reacOp { ModelParams.midpoint with ohyp := ohyp' }
          (1 / 2) 0 (1 / 4) 0.55 0 = 0 := by
        rw [reacOp_def]; ring
      have hbulk : ∀ t x,
          lagrangian1DBulkIntegrand { ModelParams.midpoint with ohyp := ohyp' }
              s 0 0 0 0 0 a t x =
            -reacOp { ModelParams.midpoint with ohyp := ohyp' } (1 / 2) 0 (1 / 4) 0.55 (1 / 4) :=
        fun t x ↦ by
        have hdiff0 : diffOp (fun _ ↦ ModelParams.midpoint.κ * (1 / 2))
            0 x = 0 := diffOp_one_const_fn 0 x
        have hct : s.c t x = 1 / 4 := by
          simp only [ForwardState1D.c_apply, s, Pi.zero_apply]; norm_num
        rw [lagrangian1DBulkIntegrand_def]
        simp only [s, a, Pi.zero_apply, hct, zero_mul, mul_zero, sub_zero, add_zero, zero_add,
          one_mul]
        rw [hreac_i, hdiff0]
        ring
      have hsp : ∀ t, ∫ x in omegaBox 1,
          lagrangian1DBulkIntegrand { ModelParams.midpoint with ohyp := ohyp' }
            s 0 0 0 0 0 a t x =
          2 * Real.pi * (-reacOp { ModelParams.midpoint with ohyp := ohyp' }
            (1 / 2) 0 (1 / 4) 0.55 (1 / 4)) := fun t ↦ by
        rw [setIntegral_congr_fun (measurableSet_omegaBox 1) (fun x _ ↦ hbulk t x),
          integral_omegaBox_one_const]
      rw [lagrangian1D_def, hobj]
      simp_rw [hsp]
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    have hd_reac : HasDerivAt
        (fun ohyp' ↦ reacOp { ModelParams.midpoint with ohyp := ohyp' }
          (1 / 2) 0 (1 / 4) 0.55 (1 / 4))
        rDeriv ModelParams.midpoint.ohyp := by
      have h := (((hasDerivAt_reacOxygenFactor_midpoint_ohyp.mul_const
        ModelParams.midpoint.ρ).mul_const (1 / 2 : ℝ)).mul_const (1 / 4 : ℝ)).mul_const
          (1 - 1 / 4 : ℝ)
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun ohyp' ↦ ?_)
      dsimp only
      rw [reacOp_def, reacRate_zero_gray]
      dsimp only
      ring
    have hd_full := ((hd_reac.fun_neg.const_mul (2 * Real.pi)).const_add
      (objective1D ModelParams.midpoint s 0 0 0)).add_const
        (∫ x in omegaBox 1, lagrangian1DInitIntegrand p₀ s a x)
    refine (hd_full.congr_of_eventuallyEq (Eventually.of_forall fun ohyp' ↦ ?_)).congr_deriv
      (by ring)
    dsimp only
    exact hL_eq ohyp'
  · rw [printedGradOhyp1D_def]; simp [s, a]
  · have hp0 : printedGradOhyp1D ModelParams.midpoint s a = 0 := by
      rw [printedGradOhyp1D_def]; simp [s, a]
    rw [hp0]
    exact hdoh_pos.ne'

/-! ### Physical Domain Anchor on `ModelParams.midpoint` -/

/-- The physical parameter witness `ModelParams.midpoint` admits a genuine spatially homogeneous
1D classical forward solution starting at `p₀ = 1/2` with all concentrations in `[0, 1]` and
total mass conservation `p + i + n + w = 1` on `[0, 1] × [0, 2π]`. -/
theorem exists_forwardSolution1D_midpoint :
    ∃ (s : ForwardState1D) (pt it nt ot wt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ),
      IsForwardSolution1D ModelParams.midpoint (fun _ ↦ (1 / 2 : ℝ)) s pt it nt ot wt ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ omegaBox 1,
        0 ≤ s.p t x ∧ 0 ≤ s.i t x ∧ 0 ≤ s.n t x ∧ s.c t x ≤ 1 ∧
        0 ≤ s.o t x ∧ s.o t x ≤ 1 ∧ 0 ≤ s.w t x ∧ s.w t x ≤ 1 ∧
        s.c t x + s.w t x = 1) := by
  obtain ⟨s, pt, it, nt, ot, wt, hsol, hbounds⟩ :=
    exists_spatiallyConst_forwardSolution1D ModelParams.isPhysical_midpoint
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  refine ⟨s, pt, it, nt, ot, wt, hsol, fun t ht x hx ↦ ?_⟩
  obtain ⟨hp0, hi0, hn0, hc1, ho0, ho1, hw0, hw1⟩ := hbounds t ht x
  exact ⟨hp0, hi0, hn0, hc1, ho0, ho1, hw0, hw1, mass_conservation_1D hsol ht hx⟩

end

end Papers.arxiv_2408_13903
