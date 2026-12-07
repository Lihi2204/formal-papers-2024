module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Gao, Jinxin Xiong, Akang Wang, Qihong
   Duan, Jiang Xue, Qingjiang Shi, "IPM-LSTM: A Learning-Based Interior Point Method for Solving
   Nonlinear Programs", arXiv:2410.15731 (arXiv:2410.15731v1), https://arxiv.org/abs/2410.15731.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.InteriorPoint.StandardFormQP
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# General Bounded Nonlinear Programming, Perturbed KKT System, and Fraction-to-Boundary Steps

Formalization of Appendix A of Gao et al.
(`arXiv:2410.15731`, `arXiv:2410.15731v1`):

1. **General bounded NLP formulation**: `BoundedNLP` with `Option ℝ`
   variable bounds, `LowerIdx`/`UpperIdx` active bound index types, `IsC2`, `IsFeasible`,
   `BoundedNLP.lagrangian`, and a direct equivalence bridge to `Optimization.NonlinearProgram` on
   primal-slack pairs `(x, s)` at perturbation `μ = 0`.
2. **Full perturbed KKT map and 6×6 block Newton Jacobian**: `BoundedKKTPoint`, the 6-block
   perturbed KKT residual `boundedKKTResidual`, the Lagrangian Hessian
   `boundedKKTLagrangianHessian`, the 6×6 block Jacobian `boundedKKTJacobian`, the Newton linear
   system `IsBoundedNewtonStep`, and `hasFDerivAt_boundedKKTResidual` under `P.IsC2`.
3. **Initial points and bound-violation witness**: both the literal primal initialization formula
   `literalInitPrimal` (using dual variables `z^L, z^U` rather than bounds `x^L, x^U`) with a
   concrete bound-violation counterexample `literalInitPrimal_violates_bounds_witness`, and the
   repaired bound-based initialization `repairedInitPrimal` / `repairedInitPoint` with strict
   interior feasibility `repairedInitPrimal_strictInterior`.
4. **Fraction-to-boundary step lengths (`f&b_eta`–`f&b_zu`)**: supremum step rules
   `alphaNonneg`, `alphaBox`, and `boundedStepLength`, bridged to
   `Optimization.InteriorPoint.stepToBoundary`, with strict positivity and damped strict
   interiority preservation for `0 ≤ τ < 1`.
5. **Concrete `Fin 2` bounded NLP benchmark**: non-degenerate `n = 2, mIneq = 1, mEq = 1`
   instantiation with finite lower and upper bounds verifying `IsC2`, feasibility, strict interior
   initialization, KKT Jacobian differentiability, and exact positive step length `< 1`.

## Main declarations

- `Papers.arxiv_2410_15731.BoundedNLP`, `BoundedNLP.LowerIdx`, `BoundedNLP.UpperIdx`,
  `BoundedNLP.lbVal`, `BoundedNLP.ubVal`, `BoundedNLP.IsC2`, `BoundedNLP.IsFeasible`,
  `BoundedNLP.lagrangian`, `BoundedNLP.toNonlinearProgram`.
- `Papers.arxiv_2410_15731.BoundedKKTPoint`, `BoundedNLP.boundedKKTResidual`,
  `BoundedNLP.IsPerturbedKKT`, `BoundedNLP.isKKTPoint_toNonlinearProgram_iff`,
  `BoundedNLP.boundedKKTLagrangianHessian`, `BoundedNLP.boundedKKTJacobian`,
  `BoundedNLP.IsBoundedNewtonStep`, `BoundedNLP.hasFDerivAt_boundedKKTResidual`.
- `Papers.arxiv_2410_15731.BoundedNLP.literalInitPrimal`,
  `Papers.arxiv_2410_15731.literalInitPrimal_violates_bounds_witness`,
  `Papers.arxiv_2410_15731.BoundedNLP.repairedInitPrimal`,
  `Papers.arxiv_2410_15731.BoundedNLP.repairedInitPrimal_strictInterior`.
- `Papers.arxiv_2410_15731.alphaNonneg`, `alphaNonneg_eq_min_stepToBoundary`,
  `Papers.arxiv_2410_15731.BoundedNLP.alphaBox`, `BoundedNLP.boundedStepLength`,
  `BoundedNLP.boundedStepLength_pos`, `BoundedNLP.boundedStepLength_damped_strictBox`.
- `Papers.arxiv_2410_15731.benchmarkBoundedNLP` and associated verified properties.

## Source correspondence

Anchored to `main.tex` Appendix A
(`sec:appendix_implementation_detail`, lines 716–841):
`prob:general`, `f&b_zu`.

## Formalization Notes

In Appendix A initial points, the compiled paper writes `x_i` in terms of dual multipliers
`z_i^L, z_i^U` instead of primal bounds `x_i^L, x_i^U`; `literalInitPrimal_violates_bounds_witness`
constructs an explicit feasible `C^2` problem where this literal formula violates `x_0 ≥ x_0^L`,
while `repairedInitPrimal` restores strict interior feasibility under `x^L < x^U`.
-/

public section

open Filter Set Matrix
open scoped Topology BigOperators Gradient InnerProductSpace

namespace Papers.arxiv_2410_15731

/-! ### 1. General Bounded NLP, Feasibility, Lagrangian, and KKT Bridge -/

/-- General bounded nonlinear program with objective `f`, inequality constraints `g(x) + s = 0`,
equality constraints `h(x) = 0`, and optional variable bounds `lb` (`none = -∞`) and `ub`
(`none = +∞`). -/
@[ext]
structure BoundedNLP (n mIneq mEq : ℕ) where
  /-- Objective function `f : ℝ^n → ℝ`. -/
  obj : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Inequality constraint map `g : ℝ^n → ℝ^{mIneq}` (`g(x) + s = 0, s ≥ 0`). -/
  ineqCon : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin mIneq)
  /-- Equality constraint map `h : ℝ^n → ℝ^{mEq}` (`h(x) = 0`). -/
  eqCon : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin mEq)
  /-- Optional coordinatewise lower bounds (`none` represents `-∞`). -/
  lb : Fin n → Option ℝ
  /-- Optional coordinatewise upper bounds (`none` represents `+∞`). -/
  ub : Fin n → Option ℝ

namespace BoundedNLP
section Basic
variable {n mIneq mEq : ℕ}

/-- Index type `I^L` of variables carrying a finite lower bound. -/
abbrev LowerIdx (P : BoundedNLP n mIneq mEq) : Type := {i : Fin n // (P.lb i).isSome}
/-- Index type `I^U` of variables carrying a finite upper bound. -/
abbrev UpperIdx (P : BoundedNLP n mIneq mEq) : Type := {i : Fin n // (P.ub i).isSome}

/-- Finite lower bound `x_i^L` associated with `i : P.LowerIdx`. -/
@[expose] def lbVal (P : BoundedNLP n mIneq mEq) (i : P.LowerIdx) : ℝ := (P.lb i.1).get i.2
theorem lbVal_def (P : BoundedNLP n mIneq mEq) (i : P.LowerIdx) :
    P.lbVal i = (P.lb i.1).get i.2 := rfl
theorem lbVal_eq_of_eq_some (P : BoundedNLP n mIneq mEq) {i : P.LowerIdx} {l : ℝ}
    (hl : P.lb i.1 = some l) : P.lbVal i = l := by simp [lbVal_def, hl]

/-- Finite upper bound `x_i^U` associated with `i : P.UpperIdx`. -/
@[expose] def ubVal (P : BoundedNLP n mIneq mEq) (i : P.UpperIdx) : ℝ := (P.ub i.1).get i.2
theorem ubVal_def (P : BoundedNLP n mIneq mEq) (i : P.UpperIdx) :
    P.ubVal i = (P.ub i.1).get i.2 := rfl
theorem ubVal_eq_of_eq_some (P : BoundedNLP n mIneq mEq) {i : P.UpperIdx} {u : ℝ}
    (hu : P.ub i.1 = some u) : P.ubVal i = u := by simp [ubVal_def, hu]

/-- Second-order continuous differentiability (`C^2`) of `obj`, `ineqCon`, and `eqCon`. -/
@[expose] def IsC2 (P : BoundedNLP n mIneq mEq) : Prop :=
  ContDiff ℝ 2 P.obj ∧ ContDiff ℝ 2 P.ineqCon ∧ ContDiff ℝ 2 P.eqCon
theorem isC2_def (P : BoundedNLP n mIneq mEq) :
    P.IsC2 = (ContDiff ℝ 2 P.obj ∧ ContDiff ℝ 2 P.ineqCon ∧ ContDiff ℝ 2 P.eqCon) := rfl
@[grind =] theorem isC2_iff (P : BoundedNLP n mIneq mEq) :
    P.IsC2 ↔ ContDiff ℝ 2 P.obj ∧ ContDiff ℝ 2 P.ineqCon ∧ ContDiff ℝ 2 P.eqCon := Iff.rfl
theorem IsC2.contDiff_obj {P : BoundedNLP n mIneq mEq} (h : P.IsC2) : ContDiff ℝ 2 P.obj := h.1
theorem IsC2.contDiff_ineqCon_coord {P : BoundedNLP n mIneq mEq} (h : P.IsC2) (j : Fin mIneq) :
    ContDiff ℝ 2 (fun x ↦ (P.ineqCon x).ofLp j) := (contDiff_piLp (p := 2)).1 h.2.1 j
theorem IsC2.contDiff_eqCon_coord {P : BoundedNLP n mIneq mEq} (h : P.IsC2) (l : Fin mEq) :
    ContDiff ℝ 2 (fun x ↦ (P.eqCon x).ofLp l) := (contDiff_piLp (p := 2)).1 h.2.2 l
theorem IsC2.differentiableAt_obj {P : BoundedNLP n mIneq mEq} (h : P.IsC2)
    (x : EuclideanSpace ℝ (Fin n)) : DifferentiableAt ℝ P.obj x :=
  (h.1.differentiable (by norm_num)).differentiableAt
theorem IsC2.differentiableAt_ineqCon {P : BoundedNLP n mIneq mEq} (h : P.IsC2)
    (x : EuclideanSpace ℝ (Fin n)) : DifferentiableAt ℝ P.ineqCon x :=
  (h.2.1.differentiable (by norm_num)).differentiableAt
theorem IsC2.differentiableAt_eqCon {P : BoundedNLP n mIneq mEq} (h : P.IsC2)
    (x : EuclideanSpace ℝ (Fin n)) : DifferentiableAt ℝ P.eqCon x :=
  (h.2.2.differentiable (by norm_num)).differentiableAt

/-- Primal-slack feasibility for `P`: `g(x) + s = 0`, `h(x) = 0`, `s ≥ 0`, and box bounds. -/
@[expose] def IsFeasible (P : BoundedNLP n mIneq mEq) (x : EuclideanSpace ℝ (Fin n))
    (s : EuclideanSpace ℝ (Fin mIneq)) : Prop :=
  P.ineqCon x + s = 0 ∧ P.eqCon x = 0 ∧ (∀ j, 0 ≤ s.ofLp j) ∧
    (∀ i : P.LowerIdx, P.lbVal i ≤ x.ofLp i.1) ∧ (∀ i : P.UpperIdx, x.ofLp i.1 ≤ P.ubVal i)
theorem isFeasible_def (P : BoundedNLP n mIneq mEq) (x : EuclideanSpace ℝ (Fin n))
    (s : EuclideanSpace ℝ (Fin mIneq)) :
    P.IsFeasible x s = (P.ineqCon x + s = 0 ∧ P.eqCon x = 0 ∧ (∀ j, 0 ≤ s.ofLp j) ∧
      (∀ i : P.LowerIdx, P.lbVal i ≤ x.ofLp i.1) ∧
      (∀ i : P.UpperIdx, x.ofLp i.1 ≤ P.ubVal i)) := rfl
@[grind =] theorem isFeasible_iff (P : BoundedNLP n mIneq mEq)
    (x : EuclideanSpace ℝ (Fin n)) (s : EuclideanSpace ℝ (Fin mIneq)) :
    P.IsFeasible x s ↔ P.ineqCon x + s = 0 ∧ P.eqCon x = 0 ∧ (∀ j, 0 ≤ s.ofLp j) ∧
      (∀ i : P.LowerIdx, P.lbVal i ≤ x.ofLp i.1) ∧
      (∀ i : P.UpperIdx, x.ofLp i.1 ≤ P.ubVal i) := Iff.rfl

/-- Lagrangian function `L(x, η, λ, s, z^L, z^U)` associated with `P`. -/
@[expose] def lagrangian (P : BoundedNLP n mIneq mEq) (x : EuclideanSpace ℝ (Fin n))
    (eta : EuclideanSpace ℝ (Fin mIneq)) (lam : EuclideanSpace ℝ (Fin mEq))
    (_s : EuclideanSpace ℝ (Fin mIneq)) (zL : EuclideanSpace ℝ P.LowerIdx)
    (zU : EuclideanSpace ℝ P.UpperIdx) : ℝ :=
  P.obj x + (∑ j : Fin mIneq, eta.ofLp j * (P.ineqCon x).ofLp j) +
    (∑ l : Fin mEq, lam.ofLp l * (P.eqCon x).ofLp l) -
    (∑ i : P.LowerIdx, zL.ofLp i * (x.ofLp i.1 - P.lbVal i)) -
    (∑ i : P.UpperIdx, zU.ofLp i * (P.ubVal i - x.ofLp i.1))
theorem lagrangian_def (P : BoundedNLP n mIneq mEq) :
    P.lagrangian = fun x eta lam _s zL zU ↦
      P.obj x + (∑ j : Fin mIneq, eta.ofLp j * (P.ineqCon x).ofLp j) +
        (∑ l : Fin mEq, lam.ofLp l * (P.eqCon x).ofLp l) -
        (∑ i : P.LowerIdx, zL.ofLp i * (x.ofLp i.1 - P.lbVal i)) -
        (∑ i : P.UpperIdx, zU.ofLp i * (P.ubVal i - x.ofLp i.1)) := rfl
@[simp, grind =] theorem lagrangian_apply (P : BoundedNLP n mIneq mEq)
    (x : EuclideanSpace ℝ (Fin n)) (eta : EuclideanSpace ℝ (Fin mIneq))
    (lam : EuclideanSpace ℝ (Fin mEq)) (s : EuclideanSpace ℝ (Fin mIneq))
    (zL : EuclideanSpace ℝ P.LowerIdx) (zU : EuclideanSpace ℝ P.UpperIdx) :
    P.lagrangian x eta lam s zL zU =
      P.obj x + (∑ j : Fin mIneq, eta.ofLp j * (P.ineqCon x).ofLp j) +
        (∑ l : Fin mEq, lam.ofLp l * (P.eqCon x).ofLp l) -
        (∑ i : P.LowerIdx, zL.ofLp i * (x.ofLp i.1 - P.lbVal i)) -
        (∑ i : P.UpperIdx, zU.ofLp i * (P.ubVal i - x.ofLp i.1)) := rfl

end Basic
end BoundedNLP

section NonlinearProgramBridge
variable {n mIneq mEq : ℕ}

/-- Combine primal `x` and slack `s` into `EuclideanSpace ℝ (Fin n ⊕ Fin mIneq)`. -/
def joinPrimalSlack (x : EuclideanSpace ℝ (Fin n)) (s : EuclideanSpace ℝ (Fin mIneq)) :
    EuclideanSpace ℝ (Fin n ⊕ Fin mIneq) := WithLp.toLp 2 (Sum.elim x.ofLp s.ofLp)
/-- Extract the primal component `x` from `(x, s) : EuclideanSpace ℝ (Fin n ⊕ Fin mIneq)`. -/
def splitPrimal (z : EuclideanSpace ℝ (Fin n ⊕ Fin mIneq)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (z.ofLp ∘ Sum.inl)
/-- Extract the slack component `s` from `(x, s) : EuclideanSpace ℝ (Fin n ⊕ Fin mIneq)`. -/
def splitSlack (z : EuclideanSpace ℝ (Fin n ⊕ Fin mIneq)) : EuclideanSpace ℝ (Fin mIneq) :=
  WithLp.toLp 2 (z.ofLp ∘ Sum.inr)
@[simp, grind =] theorem splitPrimal_joinPrimalSlack (x : EuclideanSpace ℝ (Fin n))
    (s : EuclideanSpace ℝ (Fin mIneq)) : splitPrimal (joinPrimalSlack x s) = x := by ext i; rfl
@[simp, grind =] theorem splitSlack_joinPrimalSlack (x : EuclideanSpace ℝ (Fin n))
    (s : EuclideanSpace ℝ (Fin mIneq)) : splitSlack (joinPrimalSlack x s) = s := by ext j; rfl
@[simp, grind =] theorem joinPrimalSlack_split (z : EuclideanSpace ℝ (Fin n ⊕ Fin mIneq)) :
    joinPrimalSlack (splitPrimal z) (splitSlack z) = z := by ext (i | j) <;> rfl

/-- Embed `P : BoundedNLP n mIneq mEq` into `Optimization.NonlinearProgram` over `(x, s)`. -/
def BoundedNLP.toNonlinearProgram (P : BoundedNLP n mIneq mEq) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin n ⊕ Fin mIneq))
      (Fin mIneq ⊕ Fin mEq) (Fin mIneq ⊕ P.LowerIdx ⊕ P.UpperIdx) where
  obj := fun z ↦ P.obj (splitPrimal z)
  eqCon := Sum.elim (fun j z ↦ (P.ineqCon (splitPrimal z)).ofLp j + (splitSlack z).ofLp j)
    (fun l z ↦ (P.eqCon (splitPrimal z)).ofLp l)
  ineqCon := Sum.elim (fun j z ↦ (splitSlack z).ofLp j)
    (Sum.elim (fun i z ↦ (splitPrimal z).ofLp i.1 - P.lbVal i)
      (fun i z ↦ P.ubVal i - (splitPrimal z).ofLp i.1))

/-- Exact feasibility equivalence between `P` and `P.toNonlinearProgram` on `(x, s)`. -/
theorem BoundedNLP.toNonlinearProgram_isFeasible_iff (P : BoundedNLP n mIneq mEq)
    (x : EuclideanSpace ℝ (Fin n)) (s : EuclideanSpace ℝ (Fin mIneq)) :
    P.toNonlinearProgram.IsFeasible (joinPrimalSlack x s) ↔ P.IsFeasible x s := by
  rw [Optimization.NonlinearProgram.isFeasible_iff, BoundedNLP.isFeasible_iff]
  simp only [BoundedNLP.toNonlinearProgram, splitPrimal_joinPrimalSlack,
    splitSlack_joinPrimalSlack, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun ⟨⟨hg, hh⟩, hs, hL, hU⟩ ↦ ⟨by ext j; exact hg j, by ext l; exact hh l, hs,
      fun i ↦ sub_nonneg.1 (hL i), fun i ↦ sub_nonneg.1 (hU i)⟩,
    fun ⟨hg, hh, hs, hL, hU⟩ ↦ ⟨⟨fun j ↦ congr_arg (fun v : EuclideanSpace ℝ _ ↦ v.ofLp j) hg,
      fun l ↦ congr_arg (fun v : EuclideanSpace ℝ _ ↦ v.ofLp l) hh⟩, hs,
      fun i ↦ sub_nonneg.2 (hL i), fun i ↦ sub_nonneg.2 (hU i)⟩⟩

/-- Exact Lagrangian equivalence between `P.toNonlinearProgram` and `P.lagrangian`. -/
theorem BoundedNLP.toNonlinearProgram_lagrangian_eq (P : BoundedNLP n mIneq mEq)
    (x : EuclideanSpace ℝ (Fin n)) (eta : EuclideanSpace ℝ (Fin mIneq))
    (lam : EuclideanSpace ℝ (Fin mEq)) (s : EuclideanSpace ℝ (Fin mIneq))
    (zL : EuclideanSpace ℝ P.LowerIdx) (zU : EuclideanSpace ℝ P.UpperIdx) :
    P.toNonlinearProgram.lagrangian (joinPrimalSlack x s)
        (Sum.elim (fun j ↦ -eta.ofLp j) (fun l ↦ -lam.ofLp l))
        (Sum.elim eta.ofLp (Sum.elim zL.ofLp zU.ofLp)) =
      P.lagrangian x eta lam s zL zU := by
  rw [Optimization.NonlinearProgram.lagrangian_apply, BoundedNLP.lagrangian_apply]
  simp only [BoundedNLP.toNonlinearProgram, splitPrimal_joinPrimalSlack,
    splitSlack_joinPrimalSlack, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_mul,
    mul_add, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  ring

end NonlinearProgramBridge

/-! ### 2. Perturbed KKT Residual, 6×6 Block Jacobian, and Fréchet Derivative -/

section PerturbedKKT
variable {n mIneq mEq : ℕ}

/-- Six-block column index type `(x, η, λ, s, z^L, z^U)`, grouped in two 3-block halves so
`DecidableEq` synthesizes within depth bounds. -/
abbrev ColIdx (P : BoundedNLP n mIneq mEq) : Type :=
  (Fin n ⊕ Fin mIneq ⊕ Fin mEq) ⊕ (Fin mIneq ⊕ P.LowerIdx ⊕ P.UpperIdx)

/-- Six-block row index type `(∇_x L, g + s, η s - μ, h, z^L(x - x^L) - μ, z^U(x^U - x) - μ)`. -/
abbrev RowIdx (P : BoundedNLP n mIneq mEq) : Type :=
  (Fin n ⊕ Fin mIneq ⊕ Fin mIneq) ⊕ (Fin mEq ⊕ P.LowerIdx ⊕ P.UpperIdx)

/-- Bundled primal-dual-slack state `(x, η, λ, s, z^L, z^U)` for a `BoundedNLP`. -/
@[ext]
structure BoundedKKTPoint (P : BoundedNLP n mIneq mEq) where
  /-- Primal variable vector `x ∈ ℝ^n`. -/
  x : EuclideanSpace ℝ (Fin n)
  /-- Inequality-constraint multiplier vector `η ∈ ℝ^{mIneq}`. -/
  eta : EuclideanSpace ℝ (Fin mIneq)
  /-- Equality-constraint multiplier vector `λ ∈ ℝ^{mEq}`. -/
  lam : EuclideanSpace ℝ (Fin mEq)
  /-- Inequality slack vector `s ∈ ℝ^{mIneq}`. -/
  s : EuclideanSpace ℝ (Fin mIneq)
  /-- Lower-bound dual multiplier vector `z^L` over `P.LowerIdx`. -/
  zL : EuclideanSpace ℝ P.LowerIdx
  /-- Upper-bound dual multiplier vector `z^U` over `P.UpperIdx`. -/
  zU : EuclideanSpace ℝ P.UpperIdx

/-- Pack `BoundedKKTPoint P` into `EuclideanSpace ℝ (ColIdx P)`. -/
@[expose] def BoundedKKTPoint.toVec {P : BoundedNLP n mIneq mEq} (w : BoundedKKTPoint P) :
    EuclideanSpace ℝ (ColIdx P) :=
  WithLp.toLp 2 (Sum.elim (Sum.elim w.x.ofLp (Sum.elim w.eta.ofLp w.lam.ofLp))
    (Sum.elim w.s.ofLp (Sum.elim w.zL.ofLp w.zU.ofLp)))

/-- Unpack a flat vector `w : EuclideanSpace ℝ (ColIdx P)` into a `BoundedKKTPoint P`. -/
@[expose] def BoundedKKTPoint.ofVec (P : BoundedNLP n mIneq mEq)
    (w : EuclideanSpace ℝ (ColIdx P)) : BoundedKKTPoint P where
  x := WithLp.toLp 2 fun k ↦ w.ofLp (Sum.inl (Sum.inl k))
  eta := WithLp.toLp 2 fun j ↦ w.ofLp (Sum.inl (Sum.inr (Sum.inl j)))
  lam := WithLp.toLp 2 fun l ↦ w.ofLp (Sum.inl (Sum.inr (Sum.inr l)))
  s := WithLp.toLp 2 fun j ↦ w.ofLp (Sum.inr (Sum.inl j))
  zL := WithLp.toLp 2 fun i ↦ w.ofLp (Sum.inr (Sum.inr (Sum.inl i)))
  zU := WithLp.toLp 2 fun i ↦ w.ofLp (Sum.inr (Sum.inr (Sum.inr i)))

@[simp, grind =] theorem BoundedKKTPoint.ofVec_toVec {P : BoundedNLP n mIneq mEq}
    (w : BoundedKKTPoint P) : BoundedKKTPoint.ofVec P w.toVec = w := by ext <;> rfl
@[simp, grind =] theorem BoundedKKTPoint.toVec_ofVec (P : BoundedNLP n mIneq mEq)
    (w : EuclideanSpace ℝ (ColIdx P)) : (BoundedKKTPoint.ofVec P w).toVec = w := by
  ext ((k | j | l) | (j | i | i)) <;> rfl

/-- Zero-pad a vector on `P.LowerIdx` to `Fin n`. -/
@[expose] def padLower (P : BoundedNLP n mIneq mEq) (zL : P.LowerIdx → ℝ) (k : Fin n) : ℝ :=
  if h : (P.lb k).isSome then zL ⟨k, h⟩ else 0
theorem padLower_def (P : BoundedNLP n mIneq mEq) (zL : P.LowerIdx → ℝ) (k : Fin n) :
    padLower P zL k = if h : (P.lb k).isSome then zL ⟨k, h⟩ else 0 := rfl

/-- Zero-pad a vector on `P.UpperIdx` to `Fin n`. -/
@[expose] def padUpper (P : BoundedNLP n mIneq mEq) (zU : P.UpperIdx → ℝ) (k : Fin n) : ℝ :=
  if h : (P.ub k).isSome then zU ⟨k, h⟩ else 0
theorem padUpper_def (P : BoundedNLP n mIneq mEq) (zU : P.UpperIdx → ℝ) (k : Fin n) :
    padUpper P zU k = if h : (P.ub k).isSome then zU ⟨k, h⟩ else 0 := rfl

namespace BoundedNLP

/-- Row-wise formula for the 6-block perturbed KKT residual `F_μ`. -/
@[expose] noncomputable def boundedKKTResidualFun (P : BoundedNLP n mIneq mEq) (μ : ℝ)
    (w : EuclideanSpace ℝ (ColIdx P)) : RowIdx P → ℝ :=
  let st := BoundedKKTPoint.ofVec P w
  Sum.elim
    (Sum.elim
      (fun k ↦ (∇ P.obj st.x).ofLp k +
        (∑ j : Fin mIneq, st.eta.ofLp j * (∇ (fun y ↦ (P.ineqCon y).ofLp j) st.x).ofLp k) +
        (∑ l : Fin mEq, st.lam.ofLp l * (∇ (fun y ↦ (P.eqCon y).ofLp l) st.x).ofLp k) -
        padLower P st.zL.ofLp k + padUpper P st.zU.ofLp k)
      (Sum.elim (fun j ↦ (P.ineqCon st.x).ofLp j + st.s.ofLp j)
        (fun j ↦ st.eta.ofLp j * st.s.ofLp j - μ)))
    (Sum.elim (fun l ↦ (P.eqCon st.x).ofLp l)
      (Sum.elim (fun i ↦ st.zL.ofLp i * (st.x.ofLp i.1 - P.lbVal i) - μ)
        (fun i ↦ st.zU.ofLp i * (P.ubVal i - st.x.ofLp i.1) - μ)))

/-- Perturbed 6-block KKT residual `F(x, η, λ, s, z^L, z^U)` for barrier parameter `μ`. -/
@[expose] noncomputable def boundedKKTResidual (P : BoundedNLP n mIneq mEq) (μ : ℝ)
    (w : EuclideanSpace ℝ (ColIdx P)) : EuclideanSpace ℝ (RowIdx P) :=
  WithLp.toLp 2 (P.boundedKKTResidualFun μ w)
theorem boundedKKTResidual_def (P : BoundedNLP n mIneq mEq) (μ : ℝ)
    (w : EuclideanSpace ℝ (ColIdx P)) :
    P.boundedKKTResidual μ w = WithLp.toLp 2 (P.boundedKKTResidualFun μ w) := rfl

@[simp, grind =] theorem boundedKKTResidual_block1 (P : BoundedNLP n mIneq mEq) (μ : ℝ)
    (w : EuclideanSpace ℝ (ColIdx P)) (k : Fin n) :
    (P.boundedKKTResidual μ w).ofLp (Sum.inl (Sum.inl k)) =
      let st := BoundedKKTPoint.ofVec P w
      (∇ P.obj st.x).ofLp k +
        (∑ j : Fin mIneq, st.eta.ofLp j * (∇ (fun y ↦ (P.ineqCon y).ofLp j) st.x).ofLp k) +
        (∑ l : Fin mEq, st.lam.ofLp l * (∇ (fun y ↦ (P.eqCon y).ofLp l) st.x).ofLp k) -
        padLower P st.zL.ofLp k + padUpper P st.zU.ofLp k := rfl
@[simp, grind =] theorem boundedKKTResidual_block2 (P : BoundedNLP n mIneq mEq) (μ : ℝ)
    (w : EuclideanSpace ℝ (ColIdx P)) (j : Fin mIneq) :
    (P.boundedKKTResidual μ w).ofLp (Sum.inl (Sum.inr (Sum.inl j))) =
      (P.ineqCon (BoundedKKTPoint.ofVec P w).x).ofLp j +
        (BoundedKKTPoint.ofVec P w).s.ofLp j := rfl
@[simp, grind =] theorem boundedKKTResidual_block3 (P : BoundedNLP n mIneq mEq) (μ : ℝ)
    (w : EuclideanSpace ℝ (ColIdx P)) (j : Fin mIneq) :
    (P.boundedKKTResidual μ w).ofLp (Sum.inl (Sum.inr (Sum.inr j))) =
      (BoundedKKTPoint.ofVec P w).eta.ofLp j * (BoundedKKTPoint.ofVec P w).s.ofLp j - μ := rfl
@[simp, grind =] theorem boundedKKTResidual_block4 (P : BoundedNLP n mIneq mEq) (μ : ℝ)
    (w : EuclideanSpace ℝ (ColIdx P)) (l : Fin mEq) :
    (P.boundedKKTResidual μ w).ofLp (Sum.inr (Sum.inl l)) =
      (P.eqCon (BoundedKKTPoint.ofVec P w).x).ofLp l := rfl
@[simp, grind =] theorem boundedKKTResidual_block5 (P : BoundedNLP n mIneq mEq) (μ : ℝ)
    (w : EuclideanSpace ℝ (ColIdx P)) (i : P.LowerIdx) :
    (P.boundedKKTResidual μ w).ofLp (Sum.inr (Sum.inr (Sum.inl i))) =
      (BoundedKKTPoint.ofVec P w).zL.ofLp i *
        ((BoundedKKTPoint.ofVec P w).x.ofLp i.1 - P.lbVal i) - μ := rfl
@[simp, grind =] theorem boundedKKTResidual_block6 (P : BoundedNLP n mIneq mEq) (μ : ℝ)
    (w : EuclideanSpace ℝ (ColIdx P)) (i : P.UpperIdx) :
    (P.boundedKKTResidual μ w).ofLp (Sum.inr (Sum.inr (Sum.inr i))) =
      (BoundedKKTPoint.ofVec P w).zU.ofLp i *
        (P.ubVal i - (BoundedKKTPoint.ofVec P w).x.ofLp i.1) - μ := rfl

/-- Full perturbed KKT conditions (`F_μ = 0` with primal-dual bound and sign nonnegativity). -/
@[expose] def IsPerturbedKKT (P : BoundedNLP n mIneq mEq) (μ : ℝ) (w : BoundedKKTPoint P) :
    Prop :=
  P.boundedKKTResidual μ w.toVec = 0 ∧
    (∀ j, 0 ≤ w.eta.ofLp j) ∧ (∀ j, 0 ≤ w.s.ofLp j) ∧
    (∀ i, 0 ≤ w.zL.ofLp i) ∧ (∀ i, 0 ≤ w.zU.ofLp i) ∧
    (∀ i : P.LowerIdx, P.lbVal i ≤ w.x.ofLp i.1) ∧ (∀ i : P.UpperIdx, w.x.ofLp i.1 ≤ P.ubVal i)
theorem isPerturbedKKT_def (P : BoundedNLP n mIneq mEq) (μ : ℝ) (w : BoundedKKTPoint P) :
    P.IsPerturbedKKT μ w =
      (P.boundedKKTResidual μ w.toVec = 0 ∧ (∀ j, 0 ≤ w.eta.ofLp j) ∧
        (∀ j, 0 ≤ w.s.ofLp j) ∧ (∀ i, 0 ≤ w.zL.ofLp i) ∧ (∀ i, 0 ≤ w.zU.ofLp i) ∧
        (∀ i : P.LowerIdx, P.lbVal i ≤ w.x.ofLp i.1) ∧
        (∀ i : P.UpperIdx, w.x.ofLp i.1 ≤ P.ubVal i)) := rfl
@[grind =] theorem isPerturbedKKT_iff (P : BoundedNLP n mIneq mEq) (μ : ℝ)
    (w : BoundedKKTPoint P) :
    P.IsPerturbedKKT μ w ↔ P.boundedKKTResidual μ w.toVec = 0 ∧
      (∀ j, 0 ≤ w.eta.ofLp j) ∧ (∀ j, 0 ≤ w.s.ofLp j) ∧ (∀ i, 0 ≤ w.zL.ofLp i) ∧
      (∀ i, 0 ≤ w.zU.ofLp i) ∧ (∀ i : P.LowerIdx, P.lbVal i ≤ w.x.ofLp i.1) ∧
      (∀ i : P.UpperIdx, w.x.ofLp i.1 ≤ P.ubVal i) := Iff.rfl

end BoundedNLP

private noncomputable def coordMapCLM {α β : Type*} [Fintype α] [Fintype β] (f : β → α) :
    EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ WithLp.toLp 2 fun b ↦ w.ofLp (f b)
      map_add' := fun _ _ ↦ by ext b; rfl
      map_smul' := fun _ _ ↦ by ext b; rfl }

private lemma fderiv_comp_splitPrimal {E_out : Type*} [NormedAddCommGroup E_out]
    [NormedSpace ℝ E_out] {φ : EuclideanSpace ℝ (Fin n) → E_out}
    {x : EuclideanSpace ℝ (Fin n)} {s : EuclideanSpace ℝ (Fin mIneq)}
    (hφ : DifferentiableAt ℝ φ x) (v : EuclideanSpace ℝ (Fin n ⊕ Fin mIneq)) :
    fderiv ℝ (fun z ↦ φ (splitPrimal z)) (joinPrimalSlack x s) v =
      fderiv ℝ φ x (splitPrimal v) := by
  let L : EuclideanSpace ℝ (Fin n ⊕ Fin mIneq) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    coordMapCLM Sum.inl
  have hL : L (joinPrimalSlack x s) = x := by ext i; rfl
  have hLv : L v = splitPrimal v := by ext i; rfl
  have hfd : HasFDerivAt (fun z ↦ φ (splitPrimal z)) ((fderiv ℝ φ x).comp L)
      (joinPrimalSlack x s) := (hL ▸ hφ.hasFDerivAt).comp (joinPrimalSlack x s) L.hasFDerivAt
  rw [hfd.fderiv, ContinuousLinearMap.comp_apply, hLv]

private lemma inner_gradient_eq_sum (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x u : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ φ x u = ∑ k : Fin n, (∇ φ x).ofLp k * u.ofLp k := by
  have hg : fderiv ℝ φ x u = ⟪∇ φ x, u⟫_ℝ := by
    change fderiv ℝ φ x u = InnerProductSpace.toDual ℝ _ (∇ φ x) u; simp [gradient]
  rw [hg, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]

private lemma sum_padLower_eq (P : BoundedNLP n mIneq mEq) (zL : P.LowerIdx → ℝ) (k : Fin n) :
    (∑ i : P.LowerIdx, (if k = i.1 then (1 : ℝ) else 0) * zL i) = padLower P zL k := by
  by_cases h : (P.lb k).isSome
  · simp only [padLower, h, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨k, h⟩]
    · simp
    · intro i _ hi; simp [show k ≠ i.1 from fun heq ↦ hi (Subtype.ext heq.symm)]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp only [padLower, h]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [show k ≠ i.1 from fun heq ↦ h (heq ▸ i.2)]

private lemma sum_padUpper_eq (P : BoundedNLP n mIneq mEq) (zU : P.UpperIdx → ℝ) (k : Fin n) :
    (∑ i : P.UpperIdx, (if k = i.1 then (1 : ℝ) else 0) * zU i) = padUpper P zU k := by
  by_cases h : (P.ub k).isSome
  · simp only [padUpper, h, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨k, h⟩]
    · simp
    · intro i _ hi; simp [show k ≠ i.1 from fun heq ↦ hi (Subtype.ext heq.symm)]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp only [padUpper, h]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [show k ≠ i.1 from fun heq ↦ h (heq ▸ i.2)]

/-- Exact KKT equivalence at `μ = 0` between `P.toNonlinearProgram` on `(x, s)` and
`P.IsPerturbedKKT 0`. -/
theorem BoundedNLP.isKKTPoint_toNonlinearProgram_iff (P : BoundedNLP n mIneq mEq)
    {x : EuclideanSpace ℝ (Fin n)} {s : EuclideanSpace ℝ (Fin mIneq)}
    (hf : DifferentiableAt ℝ P.obj x) (hg : DifferentiableAt ℝ P.ineqCon x)
    (hh : DifferentiableAt ℝ P.eqCon x) (mu : Fin mIneq ⊕ Fin mEq → ℝ)
    (lamNP : Fin mIneq ⊕ P.LowerIdx ⊕ P.UpperIdx → ℝ) :
    P.toNonlinearProgram.IsKKTPoint (joinPrimalSlack x s) mu lamNP ↔
      (∀ j, mu (Sum.inl j) = -lamNP (Sum.inl j)) ∧
      P.IsPerturbedKKT 0
        { x := x, eta := WithLp.toLp 2 fun j ↦ lamNP (Sum.inl j),
          lam := WithLp.toLp 2 fun l ↦ -mu (Sum.inr l), s := s,
          zL := WithLp.toLp 2 fun i ↦ lamNP (Sum.inr (Sum.inl i)),
          zU := WithLp.toLp 2 fun i ↦ lamNP (Sum.inr (Sum.inr i)) } := by
  have hg_c : ∀ j : Fin mIneq, DifferentiableAt ℝ (fun y ↦ (P.ineqCon y).ofLp j) x :=
    fun j ↦ ((EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt).comp x hg
  have hh_c : ∀ l : Fin mEq, DifferentiableAt ℝ (fun y ↦ (P.eqCon y).ofLp l) x :=
    fun l ↦ ((EuclideanSpace.proj (𝕜 := ℝ) l).differentiableAt).comp x hh
  let z₀ := joinPrimalSlack x s
  let xCLM : EuclideanSpace ℝ (Fin n ⊕ Fin mIneq) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    coordMapCLM Sum.inl
  let sCLM : EuclideanSpace ℝ (Fin n ⊕ Fin mIneq) →L[ℝ] EuclideanSpace ℝ (Fin mIneq) :=
    coordMapCLM Sum.inr
  have hxCLM : xCLM z₀ = x := by ext i; rfl
  have hstat_eval : ∀ v : EuclideanSpace ℝ (Fin n ⊕ Fin mIneq),
      (fderiv ℝ P.toNonlinearProgram.obj z₀ -
        (∑ r : Fin mIneq ⊕ Fin mEq, mu r • fderiv ℝ (P.toNonlinearProgram.eqCon r) z₀) -
        (∑ r : Fin mIneq ⊕ P.LowerIdx ⊕ P.UpperIdx,
          lamNP r • fderiv ℝ (P.toNonlinearProgram.ineqCon r) z₀)) v =
      (∑ k : Fin n, ((∇ P.obj x).ofLp k -
        (∑ j : Fin mIneq, mu (Sum.inl j) * (∇ (fun y ↦ (P.ineqCon y).ofLp j) x).ofLp k) -
        (∑ l : Fin mEq, mu (Sum.inr l) * (∇ (fun y ↦ (P.eqCon y).ofLp l) x).ofLp k) -
        padLower P (fun i ↦ lamNP (Sum.inr (Sum.inl i))) k +
        padUpper P (fun i ↦ lamNP (Sum.inr (Sum.inr i))) k) * v.ofLp (Sum.inl k)) +
      (∑ j : Fin mIneq, (-mu (Sum.inl j) - lamNP (Sum.inl j)) * v.ofLp (Sum.inr j)) := by
    intro v
    have hfd_obj : fderiv ℝ P.toNonlinearProgram.obj z₀ v =
        ∑ k : Fin n, (∇ P.obj x).ofLp k * v.ofLp (Sum.inl k) := by
      change fderiv ℝ (fun z ↦ P.obj (splitPrimal z)) z₀ v = _
      rw [fderiv_comp_splitPrimal hf v, inner_gradient_eq_sum]; rfl
    have hfd_eq1 : ∀ j : Fin mIneq, fderiv ℝ (P.toNonlinearProgram.eqCon (Sum.inl j)) z₀ v =
        (∑ k : Fin n, (∇ (fun y ↦ (P.ineqCon y).ofLp j) x).ofLp k * v.ofLp (Sum.inl k)) +
        v.ofLp (Sum.inr j) := fun j ↦ by
      let f2 := (EuclideanSpace.proj (𝕜 := ℝ) j).comp sCLM
      have hf1 : HasFDerivAt (fun z ↦ (P.ineqCon (splitPrimal z)).ofLp j)
          ((fderiv ℝ (fun y ↦ (P.ineqCon y).ofLp j) x).comp xCLM) z₀ :=
        (hxCLM ▸ (hg_c j).hasFDerivAt).comp z₀ xCLM.hasFDerivAt
      change fderiv ℝ (fun z ↦ (P.ineqCon (splitPrimal z)).ofLp j + f2 z) z₀ v = _
      rw [(hf1.fun_add f2.hasFDerivAt).fderiv, add_apply, ContinuousLinearMap.comp_apply,
        inner_gradient_eq_sum]; rfl
    have hfd_eq2 : ∀ l : Fin mEq, fderiv ℝ (P.toNonlinearProgram.eqCon (Sum.inr l)) z₀ v =
        ∑ k : Fin n, (∇ (fun y ↦ (P.eqCon y).ofLp l) x).ofLp k * v.ofLp (Sum.inl k) := fun l ↦ by
      change fderiv ℝ (fun z ↦ (P.eqCon (splitPrimal z)).ofLp l) z₀ v = _
      rw [fderiv_comp_splitPrimal (hh_c l) v, inner_gradient_eq_sum]; rfl
    have hfd_in1 : ∀ j : Fin mIneq, fderiv ℝ (P.toNonlinearProgram.ineqCon (Sum.inl j)) z₀ v =
        v.ofLp (Sum.inr j) := fun j ↦ by
      let L := (EuclideanSpace.proj (𝕜 := ℝ) j).comp sCLM
      change fderiv ℝ L z₀ v = _; rw [L.hasFDerivAt.fderiv]; rfl
    have hfd_in2 : ∀ i : P.LowerIdx,
        fderiv ℝ (P.toNonlinearProgram.ineqCon (Sum.inr (Sum.inl i))) z₀ v =
          v.ofLp (Sum.inl i.1) := fun i ↦ by
      let L := (EuclideanSpace.proj (𝕜 := ℝ) i.1).comp xCLM
      change fderiv ℝ (fun z ↦ L z - P.lbVal i) z₀ v = _
      rw [(L.hasFDerivAt.sub_const (P.lbVal i)).fderiv]; rfl
    have hfd_in3 : ∀ i : P.UpperIdx,
        fderiv ℝ (P.toNonlinearProgram.ineqCon (Sum.inr (Sum.inr i))) z₀ v =
          -v.ofLp (Sum.inl i.1) := fun i ↦ by
      let L := (EuclideanSpace.proj (𝕜 := ℝ) i.1).comp xCLM
      have hsub : fderiv ℝ (fun z ↦ P.ubVal i - L z) z₀ = -L :=
        (hasFDerivAt_const (P.ubVal i) z₀ |>.sub L.hasFDerivAt).fderiv.trans (by ext; simp)
      change fderiv ℝ (fun z ↦ P.ubVal i - L z) z₀ v = _; rw [hsub]; rfl
    simp only [sub_apply, add_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, Fintype.sum_sum_type]
    rw [hfd_obj]; simp_rw [hfd_eq1, hfd_eq2, hfd_in1, hfd_in2, hfd_in3]
    have hLsum : (∑ i : P.LowerIdx, lamNP (Sum.inr (Sum.inl i)) * v.ofLp (Sum.inl i.1)) =
        ∑ k : Fin n, padLower P (fun i ↦ lamNP (Sum.inr (Sum.inl i))) k * v.ofLp (Sum.inl k) := by
      simp_rw [← sum_padLower_eq P (fun i ↦ lamNP (Sum.inr (Sum.inl i))), Finset.sum_mul,
        mul_assoc]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Finset.sum_ite_eq']
    have hUsum : (∑ i : P.UpperIdx, lamNP (Sum.inr (Sum.inr i)) * (-v.ofLp (Sum.inl i.1))) =
        -(∑ k : Fin n, padUpper P (fun i ↦ lamNP (Sum.inr (Sum.inr i))) k *
          v.ofLp (Sum.inl k)) := by
      simp_rw [← sum_padUpper_eq P (fun i ↦ lamNP (Sum.inr (Sum.inr i))), Finset.sum_mul,
        mul_assoc, mul_neg, Finset.sum_neg_distrib]; congr 1; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Finset.sum_ite_eq']
    rw [hLsum, hUsum]; simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    have hswap1 : (∑ j : Fin mIneq, ∑ k : Fin n,
        mu (Sum.inl j) * ((∇ (fun y ↦ (P.ineqCon y).ofLp j) x).ofLp k * v.ofLp (Sum.inl k))) =
        ∑ k : Fin n, (∑ j : Fin mIneq,
          mu (Sum.inl j) * (∇ (fun y ↦ (P.ineqCon y).ofLp j) x).ofLp k) * v.ofLp (Sum.inl k) := by
      rw [Finset.sum_comm]; simp_rw [Finset.sum_mul, mul_assoc]
    have hswap2 : (∑ l : Fin mEq, ∑ k : Fin n,
        mu (Sum.inr l) * ((∇ (fun y ↦ (P.eqCon y).ofLp l) x).ofLp k * v.ofLp (Sum.inl k))) =
        ∑ k : Fin n, (∑ l : Fin mEq,
          mu (Sum.inr l) * (∇ (fun y ↦ (P.eqCon y).ofLp l) x).ofLp k) * v.ofLp (Sum.inl k) := by
      rw [Finset.sum_comm]; simp_rw [Finset.sum_mul, mul_assoc]
    rw [hswap1, hswap2]
    simp only [sub_mul, add_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_neg_distrib]; ring
  rw [Optimization.NonlinearProgram.isKKTPoint_iff, P.toNonlinearProgram_isFeasible_iff,
    BoundedNLP.isPerturbedKKT_iff, BoundedNLP.isFeasible_iff]
  let st : BoundedKKTPoint P :=
    { x := x, eta := WithLp.toLp 2 fun j ↦ lamNP (Sum.inl j),
      lam := WithLp.toLp 2 fun l ↦ -mu (Sum.inr l), s := s,
      zL := WithLp.toLp 2 fun i ↦ lamNP (Sum.inr (Sum.inl i)),
      zU := WithLp.toLp 2 fun i ↦ lamNP (Sum.inr (Sum.inr i)) }
  constructor
  · rintro ⟨⟨hg0, hh0, hs0, hL0, hU0⟩, hnonneg, hcomp, hstat⟩
    have hmu : ∀ j, mu (Sum.inl j) = -lamNP (Sum.inl j) := fun j ↦ by
      have hv := congr_arg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin n ⊕ Fin mIneq)) ↦
        L (EuclideanSpace.single (Sum.inr j) (1 : ℝ))) hstat
      rw [hstat_eval] at hv; simp at hv; linarith
    refine ⟨hmu, ?_, fun j ↦ hnonneg (Sum.inl j), hs0,
      fun i ↦ hnonneg (Sum.inr (Sum.inl i)), fun i ↦ hnonneg (Sum.inr (Sum.inr i)), hL0, hU0⟩
    ext ((k | j | j) | (l | i | i))
    · let ek : EuclideanSpace ℝ (Fin n ⊕ Fin mIneq) := EuclideanSpace.single (Sum.inl k) (1 : ℝ)
      have hv := congr_arg
        (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin n ⊕ Fin mIneq)) ↦ L ek) hstat
      rw [hstat_eval] at hv; simp only [zero_apply] at hv
      have h1 : ∀ j' : Fin mIneq, ek.ofLp (Sum.inr j') = 0 := fun _ ↦ by simp [ek]
      have h2 : ∀ k' : Fin n, ek.ofLp (Sum.inl k') = if k' = k then 1 else 0 :=
        fun k' ↦ by simp [ek, eq_comm]
      simp only [h1, h2, mul_zero, Finset.sum_const_zero, add_zero, mul_ite, mul_one,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hv
      rw [P.boundedKKTResidual_block1, BoundedKKTPoint.ofVec_toVec]
      simp only [hmu, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add, PiLp.zero_apply] at hv ⊢
      linarith
    · rw [P.boundedKKTResidual_block2, BoundedKKTPoint.ofVec_toVec]
      exact congr_arg (fun v : EuclideanSpace ℝ (Fin mIneq) ↦ v.ofLp j) hg0
    · rw [P.boundedKKTResidual_block3, BoundedKKTPoint.ofVec_toVec, sub_zero]
      exact hcomp (Sum.inl j)
    · rw [P.boundedKKTResidual_block4, BoundedKKTPoint.ofVec_toVec]
      exact congr_arg (fun v : EuclideanSpace ℝ (Fin mEq) ↦ v.ofLp l) hh0
    · rw [P.boundedKKTResidual_block5, BoundedKKTPoint.ofVec_toVec, sub_zero]
      exact hcomp (Sum.inr (Sum.inl i))
    · rw [P.boundedKKTResidual_block6, BoundedKKTPoint.ofVec_toVec, sub_zero]
      exact hcomp (Sum.inr (Sum.inr i))
  · rintro ⟨hmu, hres, heta, hs0, hzL, hzU, hL0, hU0⟩
    have hg0 : P.ineqCon x + s = 0 := by
      ext j; simpa [st] using congr_arg (fun v : EuclideanSpace ℝ (RowIdx P) ↦
        v.ofLp (Sum.inl (Sum.inr (Sum.inl j)))) hres
    have hh0 : P.eqCon x = 0 := by
      ext l; simpa [st] using congr_arg (fun v : EuclideanSpace ℝ (RowIdx P) ↦
        v.ofLp (Sum.inr (Sum.inl l))) hres
    refine ⟨⟨hg0, hh0, hs0, hL0, hU0⟩, fun r ↦ ?_, fun r ↦ ?_, ?_⟩
    · rcases r with j | i | i <;> [exact heta j; exact hzL i; exact hzU i]
    · rcases r with j | i | i
      · simpa [st, z₀, BoundedNLP.toNonlinearProgram] using congr_arg
          (fun v : EuclideanSpace ℝ (RowIdx P) ↦ v.ofLp (Sum.inl (Sum.inr (Sum.inr j)))) hres
      · simpa [st, z₀, BoundedNLP.toNonlinearProgram] using congr_arg
          (fun v : EuclideanSpace ℝ (RowIdx P) ↦ v.ofLp (Sum.inr (Sum.inr (Sum.inl i)))) hres
      · simpa [st, z₀, BoundedNLP.toNonlinearProgram] using congr_arg
          (fun v : EuclideanSpace ℝ (RowIdx P) ↦ v.ofLp (Sum.inr (Sum.inr (Sum.inr i)))) hres
    · ext v; rw [hstat_eval]
      have hk : ∀ k : Fin n, (∇ P.obj x).ofLp k -
          (∑ j : Fin mIneq, mu (Sum.inl j) * (∇ (fun y ↦ (P.ineqCon y).ofLp j) x).ofLp k) -
          (∑ l : Fin mEq, mu (Sum.inr l) * (∇ (fun y ↦ (P.eqCon y).ofLp l) x).ofLp k) -
          padLower P (fun i ↦ lamNP (Sum.inr (Sum.inl i))) k +
          padUpper P (fun i ↦ lamNP (Sum.inr (Sum.inr i))) k = 0 := fun k ↦ by
        have hr := congr_arg (fun v : EuclideanSpace ℝ (RowIdx P) ↦
          v.ofLp (Sum.inl (Sum.inl k))) hres
        rw [P.boundedKKTResidual_block1, BoundedKKTPoint.ofVec_toVec] at hr
        simp only [PiLp.zero_apply] at hr
        simp_rw [hmu, neg_mul, Finset.sum_neg_distrib] at hr ⊢; linarith
      simp_rw [hk, hmu]; simp

namespace BoundedNLP

/-- Hessian `∇² L(x, η, λ) = ∇² f(x) + ∑ η_j ∇² g_j(x) + ∑ λ_l ∇² h_l(x)` of the bounded
NLP Lagrangian. -/
@[expose] noncomputable def boundedKKTLagrangianHessian (P : BoundedNLP n mIneq mEq)
    (x : EuclideanSpace ℝ (Fin n)) (eta : EuclideanSpace ℝ (Fin mIneq))
    (lam : EuclideanSpace ℝ (Fin mEq)) : Matrix (Fin n) (Fin n) ℝ :=
  Optimization.hessianMatrix P.obj x +
    (∑ j : Fin mIneq, eta.ofLp j • Optimization.hessianMatrix (fun y ↦ (P.ineqCon y).ofLp j) x) +
    (∑ l : Fin mEq, lam.ofLp l • Optimization.hessianMatrix (fun y ↦ (P.eqCon y).ofLp l) x)

theorem boundedKKTLagrangianHessian_def (P : BoundedNLP n mIneq mEq)
    (x : EuclideanSpace ℝ (Fin n)) (eta : EuclideanSpace ℝ (Fin mIneq))
    (lam : EuclideanSpace ℝ (Fin mEq)) :
    P.boundedKKTLagrangianHessian x eta lam =
      Optimization.hessianMatrix P.obj x +
        (∑ j : Fin mIneq,
          eta.ofLp j • Optimization.hessianMatrix (fun y ↦ (P.ineqCon y).ofLp j) x) +
        (∑ l : Fin mEq,
          lam.ofLp l • Optimization.hessianMatrix (fun y ↦ (P.eqCon y).ofLp l) x) := rfl

/-- Under `P.IsC2`, `boundedKKTLagrangianHessian` is symmetric. -/
theorem boundedKKTLagrangianHessian_isSymm {P : BoundedNLP n mIneq mEq} (hC2 : P.IsC2)
    (x : EuclideanSpace ℝ (Fin n)) (eta : EuclideanSpace ℝ (Fin mIneq))
    (lam : EuclideanSpace ℝ (Fin mEq)) :
    (P.boundedKKTLagrangianHessian x eta lam).IsSymm := by
  rw [boundedKKTLagrangianHessian_def]
  refine ((Optimization.hessianMatrix_isSymm hC2.contDiff_obj.contDiffAt).add ?_).add ?_
  · rw [Matrix.IsSymm, Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Matrix.transpose_smul, (Optimization.hessianMatrix_isSymm
        (hC2.contDiff_ineqCon_coord j).contDiffAt).eq]
  · rw [Matrix.IsSymm, Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [Matrix.transpose_smul, (Optimization.hessianMatrix_isSymm
        (hC2.contDiff_eqCon_coord l).contDiffAt).eq]

/-- Under `P.IsC2`, `boundedKKTLagrangianHessian` agrees entrywise with
`Optimization.hessianMatrix` of `P.lagrangian`. -/
theorem boundedKKTLagrangianHessian_eq_hessianMatrix_lagrangian {P : BoundedNLP n mIneq mEq}
    (hC2 : P.IsC2) (x : EuclideanSpace ℝ (Fin n)) (eta : EuclideanSpace ℝ (Fin mIneq))
    (lam : EuclideanSpace ℝ (Fin mEq)) (s : EuclideanSpace ℝ (Fin mIneq))
    (zL : EuclideanSpace ℝ P.LowerIdx) (zU : EuclideanSpace ℝ P.UpperIdx) :
    P.boundedKKTLagrangianHessian x eta lam =
      Optimization.hessianMatrix (fun y ↦ P.lagrangian y eta lam s zL zU) x := by
  have hg1 : ∀ j y, DifferentiableAt ℝ (fun z ↦ (P.ineqCon z).ofLp j) y :=
    fun j y ↦ ((hC2.contDiff_ineqCon_coord j).differentiable (by norm_num)).differentiableAt
  have hh1 : ∀ l y, DifferentiableAt ℝ (fun z ↦ (P.eqCon z).ofLp l) y :=
    fun l y ↦ ((hC2.contDiff_eqCon_coord l).differentiable (by norm_num)).differentiableAt
  have hL_fderiv : fderiv ℝ (fun y ↦ P.lagrangian y eta lam s zL zU) = fun y ↦
      fderiv ℝ P.obj y +
        (∑ j : Fin mIneq, eta.ofLp j • fderiv ℝ (fun z ↦ (P.ineqCon z).ofLp j) y) +
        (∑ l : Fin mEq, lam.ofLp l • fderiv ℝ (fun z ↦ (P.eqCon z).ofLp l) y) -
        (∑ i : P.LowerIdx, zL.ofLp i • EuclideanSpace.proj (𝕜 := ℝ) i.1) +
        (∑ i : P.UpperIdx, zU.ofLp i • EuclideanSpace.proj (𝕜 := ℝ) i.1) := by
    ext y v
    have hd_g := HasFDerivAt.fun_sum (u := Finset.univ)
      fun j _ ↦ (hg1 j y).hasFDerivAt.const_mul (eta.ofLp j)
    have hd_h := HasFDerivAt.fun_sum (u := Finset.univ)
      fun l _ ↦ (hh1 l y).hasFDerivAt.const_mul (lam.ofLp l)
    have hdL := HasFDerivAt.fun_sum (u := Finset.univ) fun i : P.LowerIdx ↦ fun _ ↦
      (((EuclideanSpace.proj (𝕜 := ℝ) i.1).hasFDerivAt (x := y)).sub_const (P.lbVal i)).const_mul
        (zL.ofLp i)
    have hdU : HasFDerivAt (fun z ↦ ∑ i : P.UpperIdx, zU.ofLp i * (P.ubVal i - z.ofLp i.1))
        (-(∑ i : P.UpperIdx, zU.ofLp i • EuclideanSpace.proj (𝕜 := ℝ) i.1)) y := by
      rw [← Finset.sum_neg_distrib]
      exact HasFDerivAt.fun_sum fun i _ ↦ by
        simpa [smul_neg] using ((hasFDerivAt_const (P.ubVal i) y).sub
          (EuclideanSpace.proj (𝕜 := ℝ) i.1).hasFDerivAt).const_mul (zU.ofLp i)
    have hd := ((((hC2.differentiableAt_obj y).hasFDerivAt.fun_add hd_g).fun_add hd_h).fun_sub
      hdL).fun_sub hdU
    simpa [lagrangian_def, sub_neg_eq_add] using congr_arg (fun L : StrongDual ℝ _ ↦ L v) hd.fderiv
  have hf2 : DifferentiableAt ℝ (fderiv ℝ P.obj) x :=
    ((hC2.contDiff_obj.fderiv_right (m := 1)
      (by norm_num)).differentiable one_ne_zero).differentiableAt
  have hg2 : ∀ j, DifferentiableAt ℝ (fderiv ℝ (fun z ↦ (P.ineqCon z).ofLp j)) x := fun j ↦
    (((hC2.contDiff_ineqCon_coord j).fderiv_right (m := 1)
      (by norm_num)).differentiable one_ne_zero).differentiableAt
  have hh2 : ∀ l, DifferentiableAt ℝ (fderiv ℝ (fun z ↦ (P.eqCon z).ofLp l)) x := fun l ↦
    (((hC2.contDiff_eqCon_coord l).fderiv_right (m := 1)
      (by norm_num)).differentiable one_ne_zero).differentiableAt
  have hsec : fderiv ℝ (fderiv ℝ (fun y ↦ P.lagrangian y eta lam s zL zU)) x =
      fderiv ℝ (fderiv ℝ P.obj) x +
        (∑ j : Fin mIneq, eta.ofLp j • fderiv ℝ (fderiv ℝ (fun z ↦ (P.ineqCon z).ofLp j)) x) +
        (∑ l : Fin mEq, lam.ofLp l • fderiv ℝ (fderiv ℝ (fun z ↦ (P.eqCon z).ofLp l)) x) := by
    rw [hL_fderiv]
    have hd_g2 := HasFDerivAt.fun_sum (u := Finset.univ)
      fun j _ ↦ (hg2 j).hasFDerivAt.const_smul (eta.ofLp j)
    have hd_h2 := HasFDerivAt.fun_sum (u := Finset.univ)
      fun l _ ↦ (hh2 l).hasFDerivAt.const_smul (lam.ofLp l)
    have hc1 := hasFDerivAt_const (𝕜 := ℝ)
      (∑ i : P.LowerIdx, zL.ofLp i • EuclideanSpace.proj (𝕜 := ℝ) i.1) x
    have hc2 := hasFDerivAt_const (𝕜 := ℝ)
      (∑ i : P.UpperIdx, zU.ofLp i • EuclideanSpace.proj (𝕜 := ℝ) i.1) x
    simpa using ((((hf2.hasFDerivAt.fun_add hd_g2).fun_add hd_h2).fun_sub hc1).fun_add hc2).fderiv
  ext k m
  rw [boundedKKTLagrangianHessian_def, Optimization.hessianMatrix_apply, hsec]
  simp [Matrix.sum_apply, Optimization.hessianMatrix_apply]

/-- Entrywise specification of the 6×6 block Newton Jacobian `J(x, η, λ, s, z^L, z^U)`. -/
@[expose] noncomputable def boundedKKTJacobianEntry (P : BoundedNLP n mIneq mEq)
    (w : EuclideanSpace ℝ (ColIdx P)) (r : RowIdx P) (c : ColIdx P) : ℝ :=
  let st := BoundedKKTPoint.ofVec P w
  match r, c with
  | Sum.inl (Sum.inl k), Sum.inl (Sum.inl m) => P.boundedKKTLagrangianHessian st.x st.eta st.lam k m
  | Sum.inl (Sum.inl k), Sum.inl (Sum.inr (Sum.inl j)) =>
      (∇ (fun y ↦ (P.ineqCon y).ofLp j) st.x).ofLp k
  | Sum.inl (Sum.inl k), Sum.inl (Sum.inr (Sum.inr l)) =>
      (∇ (fun y ↦ (P.eqCon y).ofLp l) st.x).ofLp k
  | Sum.inl (Sum.inl _), Sum.inr (Sum.inl _) => 0
  | Sum.inl (Sum.inl k), Sum.inr (Sum.inr (Sum.inl i)) => if k = i.1 then -1 else 0
  | Sum.inl (Sum.inl k), Sum.inr (Sum.inr (Sum.inr i)) => if k = i.1 then 1 else 0
  | Sum.inl (Sum.inr (Sum.inl j)), Sum.inl (Sum.inl m) =>
      (∇ (fun y ↦ (P.ineqCon y).ofLp j) st.x).ofLp m
  | Sum.inl (Sum.inr (Sum.inl j)), Sum.inr (Sum.inl j') => if j = j' then 1 else 0
  | Sum.inl (Sum.inr (Sum.inl _)), _ => 0
  | Sum.inl (Sum.inr (Sum.inr j)), Sum.inl (Sum.inr (Sum.inl j')) =>
      if j = j' then st.s.ofLp j else 0
  | Sum.inl (Sum.inr (Sum.inr j)), Sum.inr (Sum.inl j') => if j = j' then st.eta.ofLp j else 0
  | Sum.inl (Sum.inr (Sum.inr _)), _ => 0
  | Sum.inr (Sum.inl l), Sum.inl (Sum.inl m) => (∇ (fun y ↦ (P.eqCon y).ofLp l) st.x).ofLp m
  | Sum.inr (Sum.inl _), _ => 0
  | Sum.inr (Sum.inr (Sum.inl i)), Sum.inl (Sum.inl m) => if i.1 = m then st.zL.ofLp i else 0
  | Sum.inr (Sum.inr (Sum.inl i)), Sum.inr (Sum.inr (Sum.inl i')) =>
      if i = i' then st.x.ofLp i.1 - P.lbVal i else 0
  | Sum.inr (Sum.inr (Sum.inl _)), _ => 0
  | Sum.inr (Sum.inr (Sum.inr i)), Sum.inl (Sum.inl m) => if i.1 = m then -st.zU.ofLp i else 0
  | Sum.inr (Sum.inr (Sum.inr i)), Sum.inr (Sum.inr (Sum.inr i')) =>
      if i = i' then P.ubVal i - st.x.ofLp i.1 else 0
  | Sum.inr (Sum.inr (Sum.inr _)), _ => 0

/-- 6×6 block Newton Jacobian matrix `J(x, η, λ, s, z^L, z^U)` of `boundedKKTResidual`. -/
@[expose] noncomputable def boundedKKTJacobian (P : BoundedNLP n mIneq mEq)
    (w : EuclideanSpace ℝ (ColIdx P)) : Matrix (RowIdx P) (ColIdx P) ℝ :=
  Matrix.of (P.boundedKKTJacobianEntry w)

theorem boundedKKTJacobian_def (P : BoundedNLP n mIneq mEq) (w : EuclideanSpace ℝ (ColIdx P)) :
    P.boundedKKTJacobian w = Matrix.of (P.boundedKKTJacobianEntry w) := rfl

@[simp, grind =] theorem boundedKKTJacobian_apply (P : BoundedNLP n mIneq mEq)
    (w : EuclideanSpace ℝ (ColIdx P)) (r : RowIdx P) (c : ColIdx P) :
    P.boundedKKTJacobian w r c = P.boundedKKTJacobianEntry w r c := rfl

/-- One-step primal-dual Newton linear system `J(w) y = -F_μ(w)`. -/
@[expose] def IsBoundedNewtonStep (P : BoundedNLP n mIneq mEq) (μ : ℝ)
    (w y : EuclideanSpace ℝ (ColIdx P)) : Prop :=
  Matrix.toEuclideanLin (P.boundedKKTJacobian w) y = -P.boundedKKTResidual μ w

theorem isBoundedNewtonStep_def (P : BoundedNLP n mIneq mEq) (μ : ℝ)
    (w y : EuclideanSpace ℝ (ColIdx P)) :
    P.IsBoundedNewtonStep μ w y =
      (Matrix.toEuclideanLin (P.boundedKKTJacobian w) y = -P.boundedKKTResidual μ w) := rfl

@[simp, grind =] theorem isBoundedNewtonStep_iff (P : BoundedNLP n mIneq mEq) (μ : ℝ)
    (w y : EuclideanSpace ℝ (ColIdx P)) :
    P.IsBoundedNewtonStep μ w y ↔
      P.boundedKKTJacobian w *ᵥ y.ofLp = -(P.boundedKKTResidual μ w).ofLp := by
  rw [isBoundedNewtonStep_def]
  exact ⟨fun h ↦ congr_arg WithLp.ofLp h, fun h ↦ by ext r; exact congr_fun h r⟩

end BoundedNLP

private lemma hasFDerivAt_piLp {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite ι] {f : E → EuclideanSpace ℝ ι} {f' : E →L[ℝ] EuclideanSpace ℝ ι} {y : E} :
    HasFDerivAt f f' y ↔
      ∀ i : ι, HasFDerivAt (fun x ↦ (f x).ofLp i) (EuclideanSpace.proj (𝕜 := ℝ) i ∘L f') y := by
  simp only [← hasFDerivWithinAt_univ]; exact hasFDerivWithinAt_piLp (p := 2)

private lemma hasFDerivAt_grad_coord {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : ContDiff ℝ 2 φ) (k : Fin n) :
    ∃ D : StrongDual ℝ (EuclideanSpace ℝ (Fin n)),
      HasFDerivAt (fun y ↦ (∇ φ y).ofLp k) D x ∧
        ∀ v, D v = (Optimization.hessianMatrix φ x *ᵥ v.ofLp) k := by
  have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero).differentiableAt
  let toDualInv :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap
  have hgrad : (∇ φ) = toDualInv ∘ fderiv ℝ φ := by ext y; rfl
  have hd_grad : HasFDerivAt (∇ φ) (toDualInv.comp (fderiv ℝ (fderiv ℝ φ) x)) x := by
    rw [hgrad]; exact toDualInv.hasFDerivAt.comp x hdiff_fd.hasFDerivAt
  refine ⟨(EuclideanSpace.proj (𝕜 := ℝ) k).comp (toDualInv.comp (fderiv ℝ (fderiv ℝ φ) x)),
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp x hd_grad, fun v ↦ ?_⟩
  have hv_sum : ∑ j : Fin n, v.ofLp j • EuclideanSpace.single j (1 : ℝ) = v := by
    ext j; simp [Pi.single_apply]
  change ((toDualInv (fderiv ℝ (fderiv ℝ φ) x v))).ofLp k = _
  rw [show toDualInv (fderiv ℝ (fderiv ℝ φ) x v) = fderiv ℝ (∇ φ) x v from
    congr_arg (fun L : _ →L[ℝ] _ ↦ L v) hd_grad.fderiv.symm]
  conv_lhs => rw [← hv_sum]
  rw [map_sum]
  have hproj : ∀ u : EuclideanSpace ℝ (Fin n), u.ofLp k = EuclideanSpace.proj (𝕜 := ℝ) k u :=
    fun _ ↦ rfl
  rw [hproj, map_sum, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, ContinuousLinearMap.map_smul, smul_eq_mul]
  change v.ofLp j * (fderiv ℝ (∇ φ) x (EuclideanSpace.single j (1 : ℝ))).ofLp k = _
  rw [← Optimization.hessianMatrix_eq_fderiv_gradient hdiff_fd j k]
  have hsymm : Optimization.hessianMatrix φ x j k = Optimization.hessianMatrix φ x k j :=
    (Matrix.transpose_apply (Optimization.hessianMatrix φ x) k j).symm.trans
      (congr_fun (congr_fun (Optimization.hessianMatrix_isSymm (x := x) hφ.contDiffAt).eq k) j)
  rw [hsymm, mul_comm]

private lemma mulVec_row_split {P : BoundedNLP n mIneq mEq} (M : Matrix (RowIdx P) (ColIdx P) ℝ)
    (v : EuclideanSpace ℝ (ColIdx P)) (r : RowIdx P) :
    (M *ᵥ v.ofLp) r =
      (∑ m : Fin n, M r (Sum.inl (Sum.inl m)) * v.ofLp (Sum.inl (Sum.inl m))) +
      (∑ j : Fin mIneq, M r (Sum.inl (Sum.inr (Sum.inl j))) *
        v.ofLp (Sum.inl (Sum.inr (Sum.inl j)))) +
      (∑ l : Fin mEq, M r (Sum.inl (Sum.inr (Sum.inr l))) *
        v.ofLp (Sum.inl (Sum.inr (Sum.inr l)))) +
      (∑ j : Fin mIneq, M r (Sum.inr (Sum.inl j)) * v.ofLp (Sum.inr (Sum.inl j))) +
      (∑ i : P.LowerIdx, M r (Sum.inr (Sum.inr (Sum.inl i))) *
        v.ofLp (Sum.inr (Sum.inr (Sum.inl i)))) +
      (∑ i : P.UpperIdx, M r (Sum.inr (Sum.inr (Sum.inr i))) *
        v.ofLp (Sum.inr (Sum.inr (Sum.inr i)))) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]; ring

private noncomputable def colXC (P : BoundedNLP n mIneq mEq) :
    EuclideanSpace ℝ (ColIdx P) →L[ℝ] EuclideanSpace ℝ (Fin n) := coordMapCLM (Sum.inl ∘ Sum.inl)
private noncomputable def colEtaC (P : BoundedNLP n mIneq mEq) :
    EuclideanSpace ℝ (ColIdx P) →L[ℝ] EuclideanSpace ℝ (Fin mIneq) :=
  coordMapCLM (Sum.inl ∘ Sum.inr ∘ Sum.inl)
private noncomputable def colLamC (P : BoundedNLP n mIneq mEq) :
    EuclideanSpace ℝ (ColIdx P) →L[ℝ] EuclideanSpace ℝ (Fin mEq) :=
  coordMapCLM (Sum.inl ∘ Sum.inr ∘ Sum.inr)
private noncomputable def colSC (P : BoundedNLP n mIneq mEq) :
    EuclideanSpace ℝ (ColIdx P) →L[ℝ] EuclideanSpace ℝ (Fin mIneq) :=
  coordMapCLM (Sum.inr ∘ Sum.inl)
private noncomputable def colZLC (P : BoundedNLP n mIneq mEq) :
    EuclideanSpace ℝ (ColIdx P) →L[ℝ] EuclideanSpace ℝ P.LowerIdx :=
  coordMapCLM (Sum.inr ∘ Sum.inr ∘ Sum.inl)
private noncomputable def colZUC (P : BoundedNLP n mIneq mEq) :
    EuclideanSpace ℝ (ColIdx P) →L[ℝ] EuclideanSpace ℝ P.UpperIdx :=
  coordMapCLM (Sum.inr ∘ Sum.inr ∘ Sum.inr)

private lemma hasFDerivAt_boundedKKTResidual_block1 (P : BoundedNLP n mIneq mEq) (hC2 : P.IsC2)
    (μ : ℝ) (w : EuclideanSpace ℝ (ColIdx P)) (k : Fin n) :
    HasFDerivAt (fun z ↦ (P.boundedKKTResidual μ z).ofLp (Sum.inl (Sum.inl k)))
      ((EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl (Sum.inl k))).comp
        (Matrix.toEuclideanLin (P.boundedKKTJacobian w)).toContinuousLinearMap) w := by
  let st := BoundedKKTPoint.ofVec P w
  have hx_eq : colXC P w = st.x := by ext m; rfl
  have heta_eq : colEtaC P w = st.eta := by ext j; rfl
  have hlam_eq : colLamC P w = st.lam := by ext l; rfl
  obtain ⟨Df, hDf, hDf_val⟩ := hasFDerivAt_grad_coord hC2.contDiff_obj k (x := st.x)
  choose Dg hDg hDg_val using
    fun j ↦ hasFDerivAt_grad_coord (hC2.contDiff_ineqCon_coord j) k (x := st.x)
  choose Dh hDh hDh_val using
    fun l ↦ hasFDerivAt_grad_coord (hC2.contDiff_eqCon_coord l) k (x := st.x)
  have h1 : HasFDerivAt (fun z ↦ (∇ P.obj (colXC P z)).ofLp k) (Df.comp (colXC P)) w :=
    (hx_eq ▸ hDf).comp w (colXC P).hasFDerivAt
  have h2 : HasFDerivAt (fun z ↦ ∑ j : Fin mIneq,
      (colEtaC P z).ofLp j * (∇ (fun y ↦ (P.ineqCon y).ofLp j) (colXC P z)).ofLp k)
      (∑ j : Fin mIneq, ((colEtaC P w).ofLp j • ((Dg j).comp (colXC P)) +
        (∇ (fun y ↦ (P.ineqCon y).ofLp j) st.x).ofLp k •
          ((EuclideanSpace.proj (𝕜 := ℝ) j).comp (colEtaC P)))) w :=
    HasFDerivAt.fun_sum fun j _ ↦ by
      convert ((EuclideanSpace.proj (𝕜 := ℝ) j).comp (colEtaC P)).hasFDerivAt.fun_mul
        ((hx_eq ▸ hDg j).comp w (colXC P).hasFDerivAt) using 1
      · rfl
      · rw [← hx_eq]; rfl
  have h3 : HasFDerivAt (fun z ↦ ∑ l : Fin mEq,
      (colLamC P z).ofLp l * (∇ (fun y ↦ (P.eqCon y).ofLp l) (colXC P z)).ofLp k)
      (∑ l : Fin mEq, ((colLamC P w).ofLp l • ((Dh l).comp (colXC P)) +
        (∇ (fun y ↦ (P.eqCon y).ofLp l) st.x).ofLp k •
          ((EuclideanSpace.proj (𝕜 := ℝ) l).comp (colLamC P)))) w :=
    HasFDerivAt.fun_sum fun l _ ↦ by
      convert ((EuclideanSpace.proj (𝕜 := ℝ) l).comp (colLamC P)).hasFDerivAt.fun_mul
        ((hx_eq ▸ hDh l).comp w (colXC P).hasFDerivAt) using 1
      · rfl
      · rw [← hx_eq]; rfl
  let LzL : StrongDual ℝ (EuclideanSpace ℝ (ColIdx P)) :=
    if h : (P.lb k).isSome then (EuclideanSpace.proj (𝕜 := ℝ) ⟨k, h⟩).comp (colZLC P) else 0
  let LzU : StrongDual ℝ (EuclideanSpace ℝ (ColIdx P)) :=
    if h : (P.ub k).isSome then (EuclideanSpace.proj (𝕜 := ℝ) ⟨k, h⟩).comp (colZUC P) else 0
  have h4 : HasFDerivAt (fun z ↦ padLower P (colZLC P z).ofLp k) LzL w := by
    by_cases h : (P.lb k).isSome <;> simp only [padLower_def, h, ↓reduceDIte, LzL]
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) ⟨k, h⟩).comp (colZLC P)).hasFDerivAt
    · exact hasFDerivAt_const 0 w
  have h5 : HasFDerivAt (fun z ↦ padUpper P (colZUC P z).ofLp k) LzU w := by
    by_cases h : (P.ub k).isSome <;> simp only [padUpper_def, h, ↓reduceDIte, LzU]
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) ⟨k, h⟩).comp (colZUC P)).hasFDerivAt
    · exact hasFDerivAt_const 0 w
  refine (((((h1.fun_add h2).fun_add h3).fun_sub h4).fun_add h5).congr_fderiv ?_)
  ext v; change _ = (P.boundedKKTJacobian w *ᵥ v.ofLp) (Sum.inl (Sum.inl k)); rw [mulVec_row_split]
  simp only [add_apply, sub_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, hDf_val, hDg_val, hDh_val]
  have hLzL : LzL v = padLower P (colZLC P v).ofLp k := by
    by_cases h : (P.lb k).isSome <;> simp [LzL, padLower_def, h]
  have hLzU : LzU v = padUpper P (colZUC P v).ofLp k := by
    by_cases h : (P.ub k).isSome <;> simp [LzU, padUpper_def, h]
  rw [hLzL, hLzU]
  have hsumL : (∑ i : P.LowerIdx, P.boundedKKTJacobian w (Sum.inl (Sum.inl k))
      (Sum.inr (Sum.inr (Sum.inl i))) * v.ofLp (Sum.inr (Sum.inr (Sum.inl i)))) =
      -padLower P (colZLC P v).ofLp k := by
    rw [← sum_padLower_eq P (colZLC P v).ofLp k, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [BoundedNLP.boundedKKTJacobian_apply, BoundedNLP.boundedKKTJacobianEntry]
      split_ifs
      · have hv : (colZLC P v).ofLp i = v.ofLp (Sum.inr (Sum.inr (Sum.inl i))) := rfl
        rw [hv]; ring
      · simp
  have hsumU : (∑ i : P.UpperIdx, P.boundedKKTJacobian w (Sum.inl (Sum.inl k))
      (Sum.inr (Sum.inr (Sum.inr i))) * v.ofLp (Sum.inr (Sum.inr (Sum.inr i)))) =
      padUpper P (colZUC P v).ofLp k := by
    rw [← sum_padUpper_eq P (colZUC P v).ofLp k]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [BoundedNLP.boundedKKTJacobian_apply, BoundedNLP.boundedKKTJacobianEntry]
      split_ifs
      · have hv : (colZUC P v).ofLp i = v.ofLp (Sum.inr (Sum.inr (Sum.inr i))) := rfl
        rw [hv]
      · simp
  have hsumHess : (Optimization.hessianMatrix P.obj st.x *ᵥ (colXC P v).ofLp) k +
      ∑ j : Fin mIneq, (colEtaC P w).ofLp j *
        (Optimization.hessianMatrix (fun y ↦ (P.ineqCon y).ofLp j) st.x *ᵥ
          (colXC P v).ofLp) k +
      ∑ l : Fin mEq, (colLamC P w).ofLp l *
        (Optimization.hessianMatrix (fun y ↦ (P.eqCon y).ofLp l) st.x *ᵥ
          (colXC P v).ofLp) k =
      ∑ m : Fin n, P.boundedKKTJacobian w (Sum.inl (Sum.inl k)) (Sum.inl (Sum.inl m)) *
        v.ofLp (Sum.inl (Sum.inl m)) := by
    simp only [BoundedNLP.boundedKKTJacobian_apply, BoundedNLP.boundedKKTJacobianEntry,
      BoundedNLP.boundedKKTLagrangianHessian_def, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum,
      add_mul, Finset.sum_add_distrib, heta_eq, hlam_eq]
    congr 1
    · congr 1
      rw [Finset.sum_comm]; simp_rw [mul_assoc]; rfl
    · rw [Finset.sum_comm]; simp_rw [mul_assoc]; rfl
  have hsumS : ∑ j : Fin mIneq, P.boundedKKTJacobian w (Sum.inl (Sum.inl k))
      (Sum.inr (Sum.inl j)) * v.ofLp (Sum.inr (Sum.inl j)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      simp [BoundedNLP.boundedKKTJacobian_apply, BoundedNLP.boundedKKTJacobianEntry]
  rw [hsumL, hsumU, hsumS, ← hsumHess]
  simp only [Finset.sum_add_distrib, BoundedNLP.boundedKKTJacobian_apply,
    BoundedNLP.boundedKKTJacobianEntry]
  have heta_v : ∀ j, (EuclideanSpace.proj (𝕜 := ℝ) j) (colEtaC P v) =
      v.ofLp (Sum.inl (Sum.inr (Sum.inl j))) := fun _ ↦ rfl
  have hlam_v : ∀ l, (EuclideanSpace.proj (𝕜 := ℝ) l) (colLamC P v) =
      v.ofLp (Sum.inl (Sum.inr (Sum.inr l))) := fun _ ↦ rfl
  simp_rw [heta_v, hlam_v]; dsimp only [st]; ring

/-- Under `P.IsC2`, `P.boundedKKTResidual μ` is Fréchet differentiable everywhere with derivative
given by the 6×6 block Jacobian `P.boundedKKTJacobian w`. -/
theorem BoundedNLP.hasFDerivAt_boundedKKTResidual (P : BoundedNLP n mIneq mEq) (hC2 : P.IsC2)
    (μ : ℝ) (w : EuclideanSpace ℝ (ColIdx P)) :
    HasFDerivAt (P.boundedKKTResidual μ)
      (Matrix.toEuclideanLin (P.boundedKKTJacobian w)).toContinuousLinearMap w := by
  rw [hasFDerivAt_piLp]
  let JCLM := (Matrix.toEuclideanLin (P.boundedKKTJacobian w)).toContinuousLinearMap
  have hJ_apply : ∀ (r : RowIdx P) (v : EuclideanSpace ℝ (ColIdx P)),
      ((EuclideanSpace.proj (𝕜 := ℝ) r).comp JCLM) v = (P.boundedKKTJacobian w *ᵥ v.ofLp) r :=
    fun _ _ ↦ rfl
  let st := BoundedKKTPoint.ofVec P w
  have hx_eq : colXC P w = st.x := by ext k; rfl
  have heta_eq : colEtaC P w = st.eta := by ext j; rfl
  have hs_eq : colSC P w = st.s := by ext j; rfl
  have hzL_eq : colZLC P w = st.zL := by ext i; rfl
  have hzU_eq : colZUC P w = st.zU := by ext i; rfl
  have hx_v : ∀ v m, (colXC P v).ofLp m = v.ofLp (Sum.inl (Sum.inl m)) := fun _ _ ↦ rfl
  have heta_v : ∀ v j,
      (colEtaC P v).ofLp j = v.ofLp (Sum.inl (Sum.inr (Sum.inl j))) := fun _ _ ↦ rfl
  have hs_v : ∀ v j, (colSC P v).ofLp j = v.ofLp (Sum.inr (Sum.inl j)) := fun _ _ ↦ rfl
  have hzL_v : ∀ v i,
      (colZLC P v).ofLp i = v.ofLp (Sum.inr (Sum.inr (Sum.inl i))) := fun _ _ ↦ rfl
  have hzU_v : ∀ v i,
      (colZUC P v).ofLp i = v.ofLp (Sum.inr (Sum.inr (Sum.inr i))) := fun _ _ ↦ rfl
  rintro ((k | j | j) | (l | i | i))
  · exact hasFDerivAt_boundedKKTResidual_block1 P hC2 μ w k
  · have hg_diff : DifferentiableAt ℝ (fun y ↦ (P.ineqCon y).ofLp j) st.x :=
      ((hC2.contDiff_ineqCon_coord j).differentiable (by norm_num)).differentiableAt
    have hd := ((hx_eq ▸ hg_diff.hasFDerivAt).comp w (colXC P).hasFDerivAt).fun_add
      (((EuclideanSpace.proj (𝕜 := ℝ) j).comp (colSC P)).hasFDerivAt (x := w))
    refine hd.congr_fderiv ?_; ext v; rw [hJ_apply, mulVec_row_split]
    simp [boundedKKTJacobianEntry, inner_gradient_eq_sum, Finset.sum_ite_eq, hx_eq, hx_v, hs_v]
    rfl
  · have hd : HasFDerivAt (fun z ↦ (colEtaC P z).ofLp j * (colSC P z).ofLp j - μ)
        ((colEtaC P w).ofLp j • ((EuclideanSpace.proj (𝕜 := ℝ) j).comp (colSC P)) +
          (colSC P w).ofLp j • ((EuclideanSpace.proj (𝕜 := ℝ) j).comp (colEtaC P))) w := by
      convert ((((EuclideanSpace.proj (𝕜 := ℝ) j).comp (colEtaC P)).hasFDerivAt (x := w)).fun_mul
        (((EuclideanSpace.proj (𝕜 := ℝ) j).comp (colSC P)).hasFDerivAt (x := w))).sub_const μ
        using 1 <;> rfl
    refine hd.congr_fderiv ?_; ext v; rw [hJ_apply, mulVec_row_split]
    simp [boundedKKTJacobianEntry, heta_eq, hs_eq, Finset.sum_ite_eq, heta_v, hs_v]; ring
  · have hh_diff : DifferentiableAt ℝ (fun y ↦ (P.eqCon y).ofLp l) st.x :=
      ((hC2.contDiff_eqCon_coord l).differentiable (by norm_num)).differentiableAt
    have hd := (hx_eq ▸ hh_diff.hasFDerivAt).comp w (colXC P).hasFDerivAt
    refine hd.congr_fderiv ?_; ext v; rw [hJ_apply, mulVec_row_split]
    simp [boundedKKTJacobianEntry, inner_gradient_eq_sum, hx_eq, hx_v]; rfl
  · have hd : HasFDerivAt
        (fun z ↦ (colZLC P z).ofLp i * ((colXC P z).ofLp i.1 - P.lbVal i) - μ)
        ((colZLC P w).ofLp i • ((EuclideanSpace.proj (𝕜 := ℝ) i.1).comp (colXC P)) +
          ((colXC P w).ofLp i.1 - P.lbVal i) •
            ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (colZLC P))) w := by
      convert ((((EuclideanSpace.proj (𝕜 := ℝ) i).comp (colZLC P)).hasFDerivAt (x := w)).fun_mul
        ((((EuclideanSpace.proj (𝕜 := ℝ) i.1).comp (colXC P)).hasFDerivAt (x := w)).sub_const
          (P.lbVal i))).sub_const μ using 1 <;> rfl
    refine hd.congr_fderiv ?_; ext v; rw [hJ_apply, mulVec_row_split]
    simp [boundedKKTJacobianEntry, hx_eq, hzL_eq, Finset.sum_ite_eq, hx_v, hzL_v]; ring
  · have hd : HasFDerivAt
        (fun z ↦ (colZUC P z).ofLp i * (P.ubVal i - (colXC P z).ofLp i.1) - μ)
        ((colZUC P w).ofLp i • (0 - ((EuclideanSpace.proj (𝕜 := ℝ) i.1).comp (colXC P))) +
          (P.ubVal i - (colXC P w).ofLp i.1) •
            ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (colZUC P))) w := by
      convert ((((EuclideanSpace.proj (𝕜 := ℝ) i).comp (colZUC P)).hasFDerivAt (x := w)).fun_mul
        ((hasFDerivAt_const (P.ubVal i) w).sub
          (((EuclideanSpace.proj (𝕜 := ℝ) i.1).comp (colXC P)).hasFDerivAt
            (x := w)))).sub_const μ using 1 <;> rfl
    refine hd.congr_fderiv ?_; ext v; rw [hJ_apply, mulVec_row_split]
    simp [boundedKKTJacobianEntry, hx_eq, hzU_eq, Finset.sum_ite_eq, hx_v, hzU_v]; ring

end PerturbedKKT

/-! ### 3. Initial Points and Literal Formula Bound-Violation Witness -/

section InitialPoints
variable {n mIneq mEq : ℕ}

namespace BoundedNLP

/-- Initial inequality dual vector `η = 1`. -/
def initEta (mIneq : ℕ) : EuclideanSpace ℝ (Fin mIneq) := WithLp.toLp 2 fun _ ↦ 1
/-- Initial equality dual vector `λ = 0`. -/
def initLam (mEq : ℕ) : EuclideanSpace ℝ (Fin mEq) := 0
/-- Initial inequality slack vector `s = 1`. -/
def initS (mIneq : ℕ) : EuclideanSpace ℝ (Fin mIneq) := WithLp.toLp 2 fun _ ↦ 1
/-- Initial lower-bound dual vector `z^L = 1`. -/
def initZL (P : BoundedNLP n mIneq mEq) : EuclideanSpace ℝ P.LowerIdx := WithLp.toLp 2 fun _ ↦ 1
/-- Initial upper-bound dual vector `z^U = 1`. -/
def initZU (P : BoundedNLP n mIneq mEq) : EuclideanSpace ℝ P.UpperIdx := WithLp.toLp 2 fun _ ↦ 1

/-- Literal dual-based primal initialization formula using `z_i^L, z_i^U` on each bound
partition `I^L \ I^U`, `I^U \ I^L`, `I^L ∩ I^U`, and `(I^L ∪ I^U)ᶜ`. -/
@[expose] noncomputable def literalInitPrimal (P : BoundedNLP n mIneq mEq)
    (zL : EuclideanSpace ℝ P.LowerIdx) (zU : EuclideanSpace ℝ P.UpperIdx) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦
    match hL : P.lb i, hU : P.ub i with
    | some _, none => zL.ofLp ⟨i, by simp [hL]⟩ + 1
    | none, some _ => zU.ofLp ⟨i, by simp [hU]⟩ - 1
    | some _, some _ => (zL.ofLp ⟨i, by simp [hL]⟩ + zU.ofLp ⟨i, by simp [hU]⟩) / 2
    | none, none => 0

theorem literalInitPrimal_def (P : BoundedNLP n mIneq mEq)
    (zL : EuclideanSpace ℝ P.LowerIdx) (zU : EuclideanSpace ℝ P.UpperIdx) :
    P.literalInitPrimal zL zU = WithLp.toLp 2 fun i ↦
      match hL : P.lb i, hU : P.ub i with
      | some _, none => zL.ofLp ⟨i, by simp [hL]⟩ + 1
      | none, some _ => zU.ofLp ⟨i, by simp [hU]⟩ - 1
      | some _, some _ => (zL.ofLp ⟨i, by simp [hL]⟩ + zU.ofLp ⟨i, by simp [hU]⟩) / 2
      | none, none => 0 := rfl

/-- Repaired primal initialization formula using primal bounds `x_i^L, x_i^U` instead of
dual multipliers `z_i^L, z_i^U`. -/
@[expose] noncomputable def repairedInitPrimal (P : BoundedNLP n mIneq mEq) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦
    match P.lb i, P.ub i with
    | some l, none => l + 1
    | none, some u => u - 1
    | some l, some u => (l + u) / 2
    | none, none => 0

theorem repairedInitPrimal_def (P : BoundedNLP n mIneq mEq) :
    P.repairedInitPrimal = WithLp.toLp 2 fun i ↦
      match P.lb i, P.ub i with
      | some l, none => l + 1
      | none, some u => u - 1
      | some l, some u => (l + u) / 2
      | none, none => 0 := rfl

/-- Repaired primal-dual initial state `(x^0, η^0, λ^0, s^0, (z^L)^0, (z^U)^0)`. -/
noncomputable def repairedInitPoint (P : BoundedNLP n mIneq mEq) : BoundedKKTPoint P where
  x := P.repairedInitPrimal
  eta := initEta mIneq
  lam := initLam mEq
  s := initS mIneq
  zL := P.initZL
  zU := P.initZU

/-- Under strict consistency `x_i^L < x_i^U` whenever both bounds are finite, `repairedInitPrimal`
lies strictly in the interior of all variable bounds. -/
theorem repairedInitPrimal_strictInterior (P : BoundedNLP n mIneq mEq)
    (hstrict : ∀ i l u, P.lb i = some l → P.ub i = some u → l < u) :
    (∀ i : P.LowerIdx, P.lbVal i < P.repairedInitPrimal.ofLp i.1) ∧
      (∀ i : P.UpperIdx, P.repairedInitPrimal.ofLp i.1 < P.ubVal i) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · cases hL : P.lb i.1 with
    | none => exact absurd i.2 (by simp [hL])
    | some l =>
      rw [P.lbVal_eq_of_eq_some hL, repairedInitPrimal_def]
      change l < match P.lb i.1, P.ub i.1 with
        | some l, none => l + 1 | none, some u => u - 1
        | some l, some u => (l + u) / 2 | none, none => 0
      cases hU : P.ub i.1 with
      | none => simp [hL]
      | some u =>
        simp only [hL]; have hlt := hstrict i.1 l u hL hU; rw [lt_div_iff₀ zero_lt_two]; linarith
  · cases hU : P.ub i.1 with
    | none => exact absurd i.2 (by simp [hU])
    | some u =>
      rw [P.ubVal_eq_of_eq_some hU, repairedInitPrimal_def]
      change (match P.lb i.1, P.ub i.1 with
        | some l, none => l + 1 | none, some u => u - 1
        | some l, some u => (l + u) / 2 | none, none => 0) < u
      cases hL : P.lb i.1 with
      | none => simp [hU]
      | some l =>
        simp only [hU]; have hlt := hstrict i.1 l u hL hU; rw [div_lt_iff₀ zero_lt_two]; linarith

/-- `repairedInitPoint` satisfies strict interior box bounds on `x` and strict positivity on
`η, s, z^L, z^U`. -/
theorem repairedInitPoint_strictInterior (P : BoundedNLP n mIneq mEq)
    (hstrict : ∀ i l u, P.lb i = some l → P.ub i = some u → l < u) :
    (∀ i : P.LowerIdx, P.lbVal i < P.repairedInitPoint.x.ofLp i.1) ∧
      (∀ i : P.UpperIdx, P.repairedInitPoint.x.ofLp i.1 < P.ubVal i) ∧
      (∀ j, 0 < P.repairedInitPoint.eta.ofLp j) ∧ (∀ j, 0 < P.repairedInitPoint.s.ofLp j) ∧
      (∀ i, 0 < P.repairedInitPoint.zL.ofLp i) ∧ (∀ i, 0 < P.repairedInitPoint.zU.ofLp i) := by
  obtain ⟨hL, hU⟩ := P.repairedInitPrimal_strictInterior hstrict
  exact ⟨hL, hU, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one,
    fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one⟩

end BoundedNLP
end InitialPoints

/-- Concrete feasible `C^2` bounded NLP (`n = 1`, `x_0^L = 10`, `I^U = ∅`) where the literal
dual-based initialization `literalInitPrimal` with `z^L = 1, z^U = 1` sets `x_0 = 2 < 10`,
violating the lower bound `x_0 ≥ x_0^L`. -/
theorem literalInitPrimal_violates_bounds_witness :
    ∃ (P : BoundedNLP 1 0 0),
      P.IsC2 ∧ (∃ x s, P.IsFeasible x s) ∧
      (P.literalInitPrimal P.initZL P.initZU).ofLp 0 = 2 ∧
      ∃ i : P.LowerIdx, (P.literalInitPrimal P.initZL P.initZU).ofLp i.1 < P.lbVal i := by
  let P : BoundedNLP 1 0 0 :=
    { obj := fun x ↦ (x.ofLp 0) ^ 2, ineqCon := fun _ ↦ 0, eqCon := fun _ ↦ 0,
      lb := fun _ ↦ some 10, ub := fun _ ↦ none }
  have hC2 : P.IsC2 :=
    ⟨(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.pow 2, contDiff_const, contDiff_const⟩
  have hfeas : P.IsFeasible (WithLp.toLp 2 ![10]) 0 := by
    refine ⟨by ext j; exact Fin.elim0 j, by ext l; exact Fin.elim0 l,
      fun j ↦ Fin.elim0 j, fun i ↦ ?_, fun i ↦ absurd i.2 Bool.false_ne_true⟩
    rw [P.lbVal_eq_of_eq_some (l := 10) rfl]; norm_num [Fin.fin_one_eq_zero i.1]
  have hinit : (P.literalInitPrimal P.initZL P.initZU).ofLp 0 = 2 := by
    change (P.initZL.ofLp ⟨0, rfl⟩) + 1 = 2; simp [BoundedNLP.initZL]; norm_num
  refine ⟨P, hC2, ⟨WithLp.toLp 2 ![10], 0, hfeas⟩, hinit, ⟨0, rfl⟩, ?_⟩
  rw [hinit, P.lbVal_eq_of_eq_some (l := 10) rfl]; norm_num

/-! ### 4. Fraction-to-Boundary Step Lengths -/

section StepLengths

/-- Fraction-to-boundary supremum step length enforcing `0 ≤ v i + α * dv i` on `(0, 1]`. -/
@[expose] noncomputable def alphaNonneg {ι : Type*} (v dv : ι → ℝ) : ℝ :=
  sSup {α : ℝ | α ∈ Set.Ioc 0 1 ∧ ∀ i, 0 ≤ v i + α * dv i}

theorem alphaNonneg_def {ι : Type*} (v dv : ι → ℝ) :
    alphaNonneg v dv = sSup {α : ℝ | α ∈ Set.Ioc 0 1 ∧ ∀ i, 0 ≤ v i + α * dv i} := rfl

/-- Exact bridge between `alphaNonneg` and `Optimization.InteriorPoint.stepToBoundary` for
strictly positive `v`. -/
theorem alphaNonneg_eq_min_stepToBoundary {ι : Type*} [Fintype ι] {v dv : ι → ℝ}
    (hv : ∀ i, 0 < v i) :
    alphaNonneg v dv = min 1 (Optimization.InteriorPoint.stepToBoundary v dv) := by
  let S : Set ℝ := {α : ℝ | α ∈ Set.Ioc 0 1 ∧ ∀ i, 0 ≤ v i + α * dv i}
  let b := min 1 (Optimization.InteriorPoint.stepToBoundary v dv)
  have hb_pos : 0 < b := lt_min zero_lt_one (Optimization.InteriorPoint.stepToBoundary_pos hv)
  have hb_mem : b ∈ S := by
    refine ⟨⟨hb_pos, min_le_left _ _⟩, fun i ↦ ?_⟩
    by_cases hi : dv i < 0
    · have hb_le : b ≤ -v i / dv i :=
        (min_le_right _ _).trans (Optimization.InteriorPoint.stepToBoundary_le_neg_div hi)
      have hmul := mul_le_mul_of_nonpos_right hb_le hi.le
      have hne : dv i ≠ 0 := hi.ne; have hsimp : (-v i / dv i) * dv i = -v i := by field_simp
      linarith
    · linarith [hv i, mul_nonneg hb_pos.le (le_of_not_gt hi)]
  have hb_ub : b ∈ upperBounds S := by
    rintro α ⟨⟨_, hα1⟩, hα_nonneg⟩; refine le_min hα1 ?_
    by_cases hneg : ∃ j, dv j < 0
    · rw [Optimization.InteriorPoint.stepToBoundary_def]
      simp only [hneg, ↓reduceDIte, Finset.le_inf'_iff, Finset.mem_filter,
        Finset.mem_univ, true_and]
      intro j hj; have hj0 := hα_nonneg j; have hpos : 0 < -dv j := neg_pos.mpr hj
      calc α ≤ v j / (-dv j) := (le_div_iff₀ hpos).2 (by linarith)
        _ = -v j / dv j := by rw [div_neg, neg_div]
    · rw [Optimization.InteriorPoint.stepToBoundary_def]; simpa [hneg] using hα1
  exact le_antisymm (csSup_le ⟨b, hb_mem⟩ hb_ub) (le_csSup ⟨b, hb_ub⟩ hb_mem)

theorem alphaNonneg_pos {ι : Type*} [Finite ι] {v dv : ι → ℝ} (hv : ∀ i, 0 < v i) :
    0 < alphaNonneg v dv := by
  cases nonempty_fintype ι; rw [alphaNonneg_eq_min_stepToBoundary hv]
  exact lt_min zero_lt_one (Optimization.InteriorPoint.stepToBoundary_pos hv)

theorem alphaNonneg_le_one {ι : Type*} [Finite ι] {v dv : ι → ℝ} (hv : ∀ i, 0 < v i) :
    alphaNonneg v dv ≤ 1 := by
  cases nonempty_fintype ι; rw [alphaNonneg_eq_min_stepToBoundary hv]; exact min_le_left _ _

theorem add_smul_nonneg_alphaNonneg {ι : Type*} [Finite ι] {v dv : ι → ℝ}
    (hv : ∀ i, 0 < v i) (i : ι) : 0 ≤ v i + alphaNonneg v dv * dv i := by
  cases nonempty_fintype ι; rw [alphaNonneg_eq_min_stepToBoundary hv]
  by_cases hi : dv i < 0
  · have hle : min 1 (Optimization.InteriorPoint.stepToBoundary v dv) ≤ -v i / dv i :=
      (min_le_right _ _).trans (Optimization.InteriorPoint.stepToBoundary_le_neg_div hi)
    have hmul := mul_le_mul_of_nonpos_right hle hi.le
    have hne : dv i ≠ 0 := hi.ne; have hsimp : (-v i / dv i) * dv i = -v i := by field_simp
    linarith
  · have hpos : 0 ≤ min 1 (Optimization.InteriorPoint.stepToBoundary v dv) :=
      (lt_min zero_lt_one (Optimization.InteriorPoint.stepToBoundary_pos hv)).le
    linarith [hv i, mul_nonneg hpos (le_of_not_gt hi)]

theorem add_smul_pos_of_lt_alphaNonneg {ι : Type*} [Finite ι] {v dv : ι → ℝ}
    (hv : ∀ i, 0 < v i) {α : ℝ} (hα0 : 0 ≤ α) (hα : α < alphaNonneg v dv) (i : ι) :
    0 < v i + α * dv i := by
  cases nonempty_fintype ι; rw [alphaNonneg_eq_min_stepToBoundary hv] at hα
  exact Optimization.InteriorPoint.add_smul_pos_of_lt_stepToBoundary hv hα0
    (lt_of_lt_of_le hα (min_le_right _ _)) i

theorem add_smul_pos_damped_alphaNonneg {ι : Type*} [Finite ι] {v dv : ι → ℝ}
    (hv : ∀ i, 0 < v i) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (i : ι) :
    0 < v i + (τ * alphaNonneg v dv) * dv i := by
  have hpos : 0 < alphaNonneg v dv := alphaNonneg_pos hv
  exact add_smul_pos_of_lt_alphaNonneg hv (mul_nonneg hτ0 hpos.le)
    (by simpa only [one_mul] using mul_lt_mul_of_pos_right hτ1 hpos) i

namespace BoundedNLP
variable {n mIneq mEq : ℕ}

/-- Inequality-dual step length `α^η`. -/
noncomputable def alphaEta (eta dEta : EuclideanSpace ℝ (Fin mIneq)) : ℝ :=
  alphaNonneg eta.ofLp dEta.ofLp
/-- Slack step length `α^s`. -/
noncomputable def alphaS (s dS : EuclideanSpace ℝ (Fin mIneq)) : ℝ := alphaNonneg s.ofLp dS.ofLp
/-- Lower-bound dual step length `α^{z^L}`. -/
noncomputable def alphaZL (P : BoundedNLP n mIneq mEq) (zL dZL : EuclideanSpace ℝ P.LowerIdx) :
    ℝ := alphaNonneg zL.ofLp dZL.ofLp
/-- Upper-bound dual step length `α^{z^U}`. -/
noncomputable def alphaZU (P : BoundedNLP n mIneq mEq) (zU dZU : EuclideanSpace ℝ P.UpperIdx) :
    ℝ := alphaNonneg zU.ofLp dZU.ofLp

/-- Combined box-bound slack vector `(x_L - x^L, x^U - x_U)` over `P.LowerIdx ⊕ P.UpperIdx`. -/
def boxSlackVec (P : BoundedNLP n mIneq mEq) (x : EuclideanSpace ℝ (Fin n)) :
    P.LowerIdx ⊕ P.UpperIdx → ℝ :=
  Sum.elim (fun i ↦ x.ofLp i.1 - P.lbVal i) (fun i ↦ P.ubVal i - x.ofLp i.1)

/-- Combined box-bound step direction `(dx_L, -dx_U)` over `P.LowerIdx ⊕ P.UpperIdx`. -/
def boxSlackDir (P : BoundedNLP n mIneq mEq) (dx : EuclideanSpace ℝ (Fin n)) :
    P.LowerIdx ⊕ P.UpperIdx → ℝ :=
  Sum.elim (fun i ↦ dx.ofLp i.1) (fun i ↦ -dx.ofLp i.1)

/-- Fraction-to-boundary step length for primal `x` (and equality dual `λ`) respecting box
bounds `x_i^L ≤ x_i + α Δx_i ≤ x_i^U`. -/
@[expose] noncomputable def alphaBox (P : BoundedNLP n mIneq mEq)
    (x dx : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup {α : ℝ | α ∈ Set.Ioc 0 1 ∧
    (∀ i : P.LowerIdx, P.lbVal i ≤ x.ofLp i.1 + α * dx.ofLp i.1) ∧
    (∀ i : P.UpperIdx, x.ofLp i.1 + α * dx.ofLp i.1 ≤ P.ubVal i)}

theorem alphaBox_def (P : BoundedNLP n mIneq mEq) (x dx : EuclideanSpace ℝ (Fin n)) :
    P.alphaBox x dx = sSup {α : ℝ | α ∈ Set.Ioc 0 1 ∧
      (∀ i : P.LowerIdx, P.lbVal i ≤ x.ofLp i.1 + α * dx.ofLp i.1) ∧
      (∀ i : P.UpperIdx, x.ofLp i.1 + α * dx.ofLp i.1 ≤ P.ubVal i)} := rfl

theorem alphaBox_eq_alphaNonneg (P : BoundedNLP n mIneq mEq) (x dx : EuclideanSpace ℝ (Fin n)) :
    P.alphaBox x dx = alphaNonneg (P.boxSlackVec x) (P.boxSlackDir dx) := by
  rw [alphaBox_def, alphaNonneg_def]; congr 1; ext α; simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨hL, hU⟩ (i | i) <;> simp only [boxSlackVec, boxSlackDir, Sum.elim_inl, Sum.elim_inr]
    · linarith [hL i]
    · linarith [hU i]
  · intro h
    exact ⟨fun i ↦ by have hi := h (Sum.inl i); simp [boxSlackVec, boxSlackDir] at hi; linarith,
      fun i ↦ by have hi := h (Sum.inr i); simp [boxSlackVec, boxSlackDir] at hi; linarith⟩

theorem alphaBox_eq_min_stepToBoundary (P : BoundedNLP n mIneq mEq)
    {x dx : EuclideanSpace ℝ (Fin n)} (hL : ∀ i : P.LowerIdx, P.lbVal i < x.ofLp i.1)
    (hU : ∀ i : P.UpperIdx, x.ofLp i.1 < P.ubVal i) :
    P.alphaBox x dx = min 1 (Optimization.InteriorPoint.stepToBoundary
      (P.boxSlackVec x) (P.boxSlackDir dx)) := by
  rw [P.alphaBox_eq_alphaNonneg]
  exact alphaNonneg_eq_min_stepToBoundary
    fun r ↦ match r with | Sum.inl i => sub_pos.mpr (hL i) | Sum.inr i => sub_pos.mpr (hU i)

theorem alphaBox_pos (P : BoundedNLP n mIneq mEq) {x dx : EuclideanSpace ℝ (Fin n)}
    (hL : ∀ i : P.LowerIdx, P.lbVal i < x.ofLp i.1)
    (hU : ∀ i : P.UpperIdx, x.ofLp i.1 < P.ubVal i) : 0 < P.alphaBox x dx := by
  rw [P.alphaBox_eq_alphaNonneg]
  exact alphaNonneg_pos
    fun r ↦ match r with | Sum.inl i => sub_pos.mpr (hL i) | Sum.inr i => sub_pos.mpr (hU i)

theorem alphaBox_le_one (P : BoundedNLP n mIneq mEq) {x dx : EuclideanSpace ℝ (Fin n)}
    (hL : ∀ i : P.LowerIdx, P.lbVal i < x.ofLp i.1)
    (hU : ∀ i : P.UpperIdx, x.ofLp i.1 < P.ubVal i) : P.alphaBox x dx ≤ 1 := by
  rw [P.alphaBox_eq_alphaNonneg]
  exact alphaNonneg_le_one
    fun r ↦ match r with | Sum.inl i => sub_pos.mpr (hL i) | Sum.inr i => sub_pos.mpr (hU i)

theorem add_smul_box_strict_damped_alphaBox (P : BoundedNLP n mIneq mEq)
    {x dx : EuclideanSpace ℝ (Fin n)} (hL : ∀ i : P.LowerIdx, P.lbVal i < x.ofLp i.1)
    (hU : ∀ i : P.UpperIdx, x.ofLp i.1 < P.ubVal i) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) :
    (∀ i : P.LowerIdx, P.lbVal i < x.ofLp i.1 + (τ * P.alphaBox x dx) * dx.ofLp i.1) ∧
      (∀ i : P.UpperIdx, x.ofLp i.1 + (τ * P.alphaBox x dx) * dx.ofLp i.1 < P.ubVal i) := by
  have hv : ∀ r : P.LowerIdx ⊕ P.UpperIdx, 0 < P.boxSlackVec x r :=
    fun r ↦ match r with | Sum.inl i => sub_pos.mpr (hL i) | Sum.inr i => sub_pos.mpr (hU i)
  rw [P.alphaBox_eq_alphaNonneg]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have hi := add_smul_pos_damped_alphaNonneg (dv := P.boxSlackDir dx) hv hτ0 hτ1 (Sum.inl i)
    change 0 < (x.ofLp i.1 - P.lbVal i) +
      (τ * alphaNonneg (P.boxSlackVec x) (P.boxSlackDir dx)) * dx.ofLp i.1 at hi
    linarith
  · have hi := add_smul_pos_damped_alphaNonneg (dv := P.boxSlackDir dx) hv hτ0 hτ1 (Sum.inr i)
    change 0 < (P.ubVal i - x.ofLp i.1) +
      (τ * alphaNonneg (P.boxSlackVec x) (P.boxSlackDir dx)) * (-dx.ofLp i.1) at hi
    linarith

/-- Primal and equality-dual step length `α^x, α^λ`: `alphaBox` when `x` has finite bounds,
`alphaNonneg s ds` when `x` is unbounded and `0 < mIneq`, and `1` when `x` is unbounded and
`mIneq = 0`. -/
@[expose] noncomputable def boundedStepLength (P : BoundedNLP n mIneq mEq)
    (x dx : EuclideanSpace ℝ (Fin n)) (s ds : EuclideanSpace ℝ (Fin mIneq)) : ℝ :=
  if (∃ i : Fin n, (P.lb i).isSome) ∨ (∃ i : Fin n, (P.ub i).isSome) then P.alphaBox x dx
  else if 0 < mIneq then alphaNonneg s.ofLp ds.ofLp else 1
theorem boundedStepLength_def (P : BoundedNLP n mIneq mEq)
    (x dx : EuclideanSpace ℝ (Fin n)) (s ds : EuclideanSpace ℝ (Fin mIneq)) :
    P.boundedStepLength x dx s ds =
      if (∃ i : Fin n, (P.lb i).isSome) ∨ (∃ i : Fin n, (P.ub i).isSome) then P.alphaBox x dx
      else if 0 < mIneq then alphaNonneg s.ofLp ds.ofLp else 1 := rfl
theorem boundedStepLength_pos (P : BoundedNLP n mIneq mEq)
    {x dx : EuclideanSpace ℝ (Fin n)} {s ds : EuclideanSpace ℝ (Fin mIneq)}
    (hL : ∀ i : P.LowerIdx, P.lbVal i < x.ofLp i.1)
    (hU : ∀ i : P.UpperIdx, x.ofLp i.1 < P.ubVal i)
    (hs : ∀ j, 0 < s.ofLp j) : 0 < P.boundedStepLength x dx s ds := by
  rw [boundedStepLength_def]; split_ifs
  · exact P.alphaBox_pos hL hU
  · exact alphaNonneg_pos hs
  · exact zero_lt_one
theorem boundedStepLength_le_one (P : BoundedNLP n mIneq mEq)
    {x dx : EuclideanSpace ℝ (Fin n)} {s ds : EuclideanSpace ℝ (Fin mIneq)}
    (hL : ∀ i : P.LowerIdx, P.lbVal i < x.ofLp i.1)
    (hU : ∀ i : P.UpperIdx, x.ofLp i.1 < P.ubVal i)
    (hs : ∀ j, 0 < s.ofLp j) : P.boundedStepLength x dx s ds ≤ 1 := by
  rw [boundedStepLength_def]; split_ifs
  · exact P.alphaBox_le_one hL hU
  · exact alphaNonneg_le_one hs
  · exact le_rfl
theorem boundedStepLength_damped_strictBox (P : BoundedNLP n mIneq mEq)
    {x dx : EuclideanSpace ℝ (Fin n)} {s ds : EuclideanSpace ℝ (Fin mIneq)}
    (hL : ∀ i : P.LowerIdx, P.lbVal i < x.ofLp i.1)
    (hU : ∀ i : P.UpperIdx, x.ofLp i.1 < P.ubVal i)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) :
    (∀ i : P.LowerIdx,
      P.lbVal i < x.ofLp i.1 + (τ * P.boundedStepLength x dx s ds) * dx.ofLp i.1) ∧
      (∀ i : P.UpperIdx,
        x.ofLp i.1 + (τ * P.boundedStepLength x dx s ds) * dx.ofLp i.1 < P.ubVal i) := by
  rw [boundedStepLength_def]
  by_cases hbd : (∃ i : Fin n, (P.lb i).isSome) ∨ (∃ i : Fin n, (P.ub i).isSome)
  · simp only [hbd, ↓reduceIte]; exact P.add_smul_box_strict_damped_alphaBox hL hU hτ0 hτ1
  · push Not at hbd
    exact ⟨fun i ↦ False.elim (hbd.1 i.1 i.2), fun i ↦ False.elim (hbd.2 i.1 i.2)⟩

end BoundedNLP
end StepLengths

/-! ### 5. Concrete Non-Degenerate `Fin 2` Benchmark Instantiation -/

section Benchmark

/-- Concrete bounded `Fin 2` nonlinear program (`n = 2`, `mIneq = 1`, `mEq = 1`) with finite
box bounds `0 ≤ x_0 ≤ 2` and `0 ≤ x_1 ≤ 4`. -/
def benchmarkBoundedNLP : BoundedNLP 2 1 1 where
  obj := fun x ↦ (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2
  ineqCon := fun x ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 - 4
  eqCon := fun x ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ x.ofLp 0 + x.ofLp 1 - 2
  lb := ![some 0, some 0]
  ub := ![some 2, some 4]

theorem benchmarkBoundedNLP_isC2 : benchmarkBoundedNLP.IsC2 := by
  refine ⟨?_, (contDiff_piLp (p := 2)).2 fun _ ↦ ?_, (contDiff_piLp (p := 2)).2 fun _ ↦ ?_⟩
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
  · exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)).sub contDiff_const
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.add
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).sub contDiff_const

theorem benchmarkBoundedNLP_feasible :
    benchmarkBoundedNLP.IsFeasible (WithLp.toLp 2 ![1, 1]) (WithLp.toLp 2 ![2]) := by
  refine ⟨?_, ?_, fun j ↦ by fin_cases j; norm_num, fun i ↦ ?_, fun i ↦ ?_⟩
  · ext j; fin_cases j; norm_num [benchmarkBoundedNLP]
  · ext l; fin_cases l; norm_num [benchmarkBoundedNLP]
  · rcases i with ⟨k, hk⟩; fin_cases k <;>
      [rw [benchmarkBoundedNLP.lbVal_eq_of_eq_some (l := 0) rfl];
       rw [benchmarkBoundedNLP.lbVal_eq_of_eq_some (l := 0) rfl]] <;> norm_num
  · rcases i with ⟨k, hk⟩; fin_cases k <;>
      [rw [benchmarkBoundedNLP.ubVal_eq_of_eq_some (u := 2) rfl];
       rw [benchmarkBoundedNLP.ubVal_eq_of_eq_some (u := 4) rfl]] <;> norm_num

theorem benchmarkBoundedNLP_repairedInit_strictInterior :
    benchmarkBoundedNLP.repairedInitPrimal = WithLp.toLp 2 ![1, 2] ∧
      (∀ i : benchmarkBoundedNLP.LowerIdx,
        benchmarkBoundedNLP.lbVal i < benchmarkBoundedNLP.repairedInitPoint.x.ofLp i.1) ∧
      (∀ i : benchmarkBoundedNLP.UpperIdx,
        benchmarkBoundedNLP.repairedInitPoint.x.ofLp i.1 < benchmarkBoundedNLP.ubVal i) ∧
      (∀ j, 0 < benchmarkBoundedNLP.repairedInitPoint.eta.ofLp j) ∧
      (∀ j, 0 < benchmarkBoundedNLP.repairedInitPoint.s.ofLp j) ∧
      (∀ i, 0 < benchmarkBoundedNLP.repairedInitPoint.zL.ofLp i) ∧
      (∀ i, 0 < benchmarkBoundedNLP.repairedInitPoint.zU.ofLp i) := by
  have hprimal : benchmarkBoundedNLP.repairedInitPrimal = WithLp.toLp 2 ![1, 2] := by
    ext i; fin_cases i <;> norm_num [BoundedNLP.repairedInitPrimal_def, benchmarkBoundedNLP]
  have hstrict : ∀ i l u, benchmarkBoundedNLP.lb i = some l →
      benchmarkBoundedNLP.ub i = some u → l < u := by
    intro i l u hl hu; fin_cases i <;> simp [benchmarkBoundedNLP] at hl hu <;> linarith
  exact ⟨hprimal, benchmarkBoundedNLP.repairedInitPoint_strictInterior hstrict⟩

theorem benchmarkBoundedNLP_hasFDerivAt (μ : ℝ)
    (w : EuclideanSpace ℝ (ColIdx benchmarkBoundedNLP)) :
    HasFDerivAt (benchmarkBoundedNLP.boundedKKTResidual μ)
      (Matrix.toEuclideanLin (benchmarkBoundedNLP.boundedKKTJacobian w)).toContinuousLinearMap
      w :=
  benchmarkBoundedNLP.hasFDerivAt_boundedKKTResidual benchmarkBoundedNLP_isC2 μ w

theorem benchmarkBoundedNLP_stepLength_witness :
    let x0 := benchmarkBoundedNLP.repairedInitPrimal
    let dx : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-2, 2]
    let s0 : EuclideanSpace ℝ (Fin 1) := BoundedNLP.initS 1
    let ds : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-2]
    benchmarkBoundedNLP.boundedStepLength x0 dx s0 ds = 1 / 2 ∧
      0 < benchmarkBoundedNLP.boundedStepLength x0 dx s0 ds ∧
      ∀ {τ : ℝ}, 0 ≤ τ → τ < 1 →
        (∀ i : benchmarkBoundedNLP.LowerIdx,
          benchmarkBoundedNLP.lbVal i <
            x0.ofLp i.1 + (τ * benchmarkBoundedNLP.boundedStepLength x0 dx s0 ds) * dx.ofLp i.1) ∧
        (∀ i : benchmarkBoundedNLP.UpperIdx,
          x0.ofLp i.1 + (τ * benchmarkBoundedNLP.boundedStepLength x0 dx s0 ds) * dx.ofLp i.1 <
            benchmarkBoundedNLP.ubVal i) ∧
        (∀ j, 0 < s0.ofLp j + (τ * alphaNonneg s0.ofLp ds.ofLp) * ds.ofLp j) := by
  have hx0 := benchmarkBoundedNLP_repairedInit_strictInterior.1
  have hL : ∀ i : benchmarkBoundedNLP.LowerIdx,
      benchmarkBoundedNLP.lbVal i < benchmarkBoundedNLP.repairedInitPrimal.ofLp i.1 :=
    benchmarkBoundedNLP_repairedInit_strictInterior.2.1
  have hU : ∀ i : benchmarkBoundedNLP.UpperIdx,
      benchmarkBoundedNLP.repairedInitPrimal.ofLp i.1 < benchmarkBoundedNLP.ubVal i :=
    benchmarkBoundedNLP_repairedInit_strictInterior.2.2.1
  have hs0 : ∀ j : Fin 1, 0 < (BoundedNLP.initS 1).ofLp j := fun _ ↦ zero_lt_one
  have hne : (∃ i : Fin 2, (benchmarkBoundedNLP.lb i).isSome) ∨
      (∃ i : Fin 2, (benchmarkBoundedNLP.ub i).isSome) :=
    Or.inl ⟨0, by simp [benchmarkBoundedNLP]⟩
  have hstep : benchmarkBoundedNLP.boundedStepLength benchmarkBoundedNLP.repairedInitPrimal
      (WithLp.toLp 2 ![-2, 2]) (BoundedNLP.initS 1) (WithLp.toLp 2 ![-2]) = 1 / 2 := by
    simp only [BoundedNLP.boundedStepLength_def, hne, ↓reduceIte, BoundedNLP.alphaBox_def]
    have hmem : (1 / 2 : ℝ) ∈ {α : ℝ | α ∈ Set.Ioc 0 1 ∧
        (∀ i : benchmarkBoundedNLP.LowerIdx, benchmarkBoundedNLP.lbVal i ≤
          benchmarkBoundedNLP.repairedInitPrimal.ofLp i.1 +
            α * (WithLp.toLp 2 ![-2, 2] : EuclideanSpace ℝ (Fin 2)).ofLp i.1) ∧
        (∀ i : benchmarkBoundedNLP.UpperIdx,
          benchmarkBoundedNLP.repairedInitPrimal.ofLp i.1 +
            α * (WithLp.toLp 2 ![-2, 2] : EuclideanSpace ℝ (Fin 2)).ofLp i.1 ≤
              benchmarkBoundedNLP.ubVal i)} := by
      refine ⟨⟨by norm_num, by norm_num⟩, fun ⟨k, _⟩ ↦ ?_, fun ⟨k, _⟩ ↦ ?_⟩
      · fin_cases k
        · rw [hx0]; simp [BoundedNLP.lbVal_def, benchmarkBoundedNLP]
        · rw [hx0]; simp [BoundedNLP.lbVal_def, benchmarkBoundedNLP]; norm_num
      · fin_cases k
        · rw [hx0]; simp [BoundedNLP.ubVal_def, benchmarkBoundedNLP]
        · rw [hx0]; simp [BoundedNLP.ubVal_def, benchmarkBoundedNLP]; norm_num
    refine le_antisymm (csSup_le ⟨1 / 2, hmem⟩ ?_) (le_csSup ⟨1, fun _ h ↦ h.1.2⟩ hmem)
    rintro α ⟨_, hL', _⟩
    have h0 := hL' ⟨0, by simp [benchmarkBoundedNLP]⟩
    rw [hx0] at h0; simp [BoundedNLP.lbVal_def, benchmarkBoundedNLP] at h0; linarith
  refine ⟨hstep, by rw [hstep]; norm_num, fun hτ0 hτ1 ↦ ?_⟩
  obtain ⟨hL', hU'⟩ := benchmarkBoundedNLP.boundedStepLength_damped_strictBox hL hU hτ0 hτ1
  exact ⟨hL', hU', fun j ↦ add_smul_pos_damped_alphaNonneg hs0 hτ0 hτ1 j⟩

end Benchmark

end Papers.arxiv_2410_15731
