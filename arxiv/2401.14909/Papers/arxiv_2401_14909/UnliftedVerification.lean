module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Aspeel, Necmiye Ozay, "A Simulation
   Preorder for Koopman-like Lifted Control Systems", arXiv:2401.14909 (v1),
   https://arxiv.org/abs/2401.14909. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.SumOfSquares.GramMatrix
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2401_14909.Simulation

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Verification of Unlifted Simulation, SOS / SDP Relaxations, and Hybridization

Formalizes Section 4.1 (Assumption 1, polyhedral H-representation equivalence, polynomial
multiplier conditions (8a)–(8b), canonical sum-of-squares and Gram-matrix semidefinite
programming relaxations, and convexity and soundness of co-optimization problem (9)) and Remark 2
in Section 4.2 (piecewise affine lifted systems and equivalence with Girard–Martin hybridization)
of Antoine Aspeel and Necmiye Ozay, *A Simulation Preorder for Koopman-like Lifted Control
Systems* (`arXiv:2401.14909v1`).

## Main declarations

- `Papers.arxiv_2401_14909.IsPolynomialFn`, `Papers.arxiv_2401_14909.IsPolynomialVecMap`,
  `Papers.arxiv_2401_14909.IsPolynomialStateInputFn`,
  `Papers.arxiv_2401_14909.IsPolynomialDynamics`,
  `Papers.arxiv_2401_14909.System.ofSingleValued`,
  `Papers.arxiv_2401_14909.UnliftedComputationAssumption`,
  `Papers.arxiv_2401_14909.isConvexPolyhedron_iff_exists_halfspacePolyhedron`
- `Papers.arxiv_2401_14909.unlifted_dyn_iff_halfspacePolyhedron_ineq`,
  `Papers.arxiv_2401_14909.toLiftedSystem_refinesWith_preimage_iff_halfspacePolyhedron_ineq`,
  `Papers.arxiv_2401_14909.UnliftedMultiplierCond`,
  `Papers.arxiv_2401_14909.refinesWith_preimage_of_unliftedMultiplierCond`,
  `Papers.arxiv_2401_14909.unliftedResidualPoly`,
  `Papers.arxiv_2401_14909.UnliftedSOSCond`,
  `Papers.arxiv_2401_14909.UnliftedBoundedSOSCond`,
  `Papers.arxiv_2401_14909.UnliftedSDPCond`,
  `Papers.arxiv_2401_14909.unliftedBoundedSOSCond_iff_unliftedSDPCond`,
  `Papers.arxiv_2401_14909.refinesWith_preimage_of_sos_cond`,
  `Papers.arxiv_2401_14909.refinesWith_preimage_of_sdp_cond`,
  `Papers.arxiv_2401_14909.unliftedOptObjective`,
  `Papers.arxiv_2401_14909.convexOn_unliftedOptObjective`,
  `Papers.arxiv_2401_14909.convex_unliftedMultiplierFeasible`,
  `Papers.arxiv_2401_14909.convex_unliftedSOSFeasible`,
  `Papers.arxiv_2401_14909.IsUnliftedOptSolution`,
  `Papers.arxiv_2401_14909.refines_of_isUnliftedOptSolution`
- `Papers.arxiv_2401_14909.LiftedSystem.ofPiecewiseAffine`,
  `Papers.arxiv_2401_14909.modeCell`, `Papers.arxiv_2401_14909.IsHybridization`,
  `Papers.arxiv_2401_14909.piecewiseAffine_unlifted_dyn_iff_isHybridization`,
  `Papers.arxiv_2401_14909.refines_of_isHybridization`

## Source correspondence

In `arxiv_v2.tex` (`arXiv:2401.14909v1`):
- Remark 1 polynomial lifting specialization (line 184):
  `LiftedSystem.not_refinesWith_candidate_of_poly_volume_pos`.
- `\label{sec:computation:unlifted}`, `\label{assumption:computation:unlifted}` (lines 304–323):
  `IsPolynomialFn`, `IsPolynomialVecMap`, `IsPolynomialStateInputFn`, `IsPolynomialDynamics`,
  `System.ofSingleValued`, `UnliftedComputationAssumption`.
- H-representation reformulation of `\eqref{eq:unlifted:dyn}` (lines 325–328):
  `isConvexPolyhedron_iff_exists_halfspacePolyhedron`,
  `unlifted_dyn_iff_halfspacePolyhedron_ineq`,
  `toLiftedSystem_refinesWith_preimage_iff_halfspacePolyhedron_ineq`.
- `\label{eq:unlifted:sos}`, SOS relaxation, and SDP formulation (lines 329–338):
  `UnliftedMultiplierCond`, `refinesWith_preimage_of_unliftedMultiplierCond`,
  `unliftedResidualPoly`, `exists_poly_unliftedResidual_of_assumption1`,
  `UnliftedSOSCond`, `UnliftedBoundedSOSCond`, `UnliftedSDPCond`,
  `unliftedBoundedSOSCond_iff_unliftedSDPCond`, `refinesWith_preimage_of_sos_cond`,
  `refinesWith_preimage_of_sdp_cond`.
- `\label{eq:unlifted:optiProb}` and convexity (lines 339–343):
  `unliftedOptObjective`, `convexOn_unliftedOptObjective`, `convex_unliftedMultiplierFeasible`,
  `convex_unliftedSOSFeasible`, `halfspacePolyhedron_nonempty_of_unliftedMultiplierCond`,
  `IsUnliftedOptSolution`, `refines_of_isUnliftedOptSolution`.
- Remark 2 on piecewise affine lifted systems and hybridization (lines 419–425):
  `LiftedSystem.ofPiecewiseAffine`, `modeCell`, `IsHybridization`,
  `piecewiseAffine_unlifted_dyn_iff_isHybridization`, `refines_of_isHybridization`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2401_14909

open Set Function Matrix BigOperators
open scoped Pointwise

/-! ### Polynomial Maps, Composition, Differentiability, and Assumption 1 -/

section PolynomialMaps

variable {ι κ : Type*} {nX nU nZ : ℕ}

/-- A scalar function `p : (ι → ℝ) → ℝ` is polynomial if it is the evaluation of a multivariate
polynomial `P : MvPolynomial ι ℝ`. -/
def IsPolynomialFn (p : (ι → ℝ) → ℝ) : Prop :=
  ∃ P : MvPolynomial ι ℝ, ∀ v : ι → ℝ, p v = MvPolynomial.eval v P

theorem isPolynomialFn_def (p : (ι → ℝ) → ℝ) :
    IsPolynomialFn p = ∃ P : MvPolynomial ι ℝ, ∀ v : ι → ℝ, p v = MvPolynomial.eval v P := rfl

/-- A vector-valued map `F : (ι → ℝ) → (κ → ℝ)` is polynomial if each component function is
polynomial. -/
def IsPolynomialVecMap (F : (ι → ℝ) → (κ → ℝ)) : Prop :=
  ∀ k : κ, IsPolynomialFn (fun v ↦ F v k)

theorem isPolynomialVecMap_def (F : (ι → ℝ) → (κ → ℝ)) :
    IsPolynomialVecMap F = ∀ k : κ, IsPolynomialFn (fun v ↦ F v k) := rfl

/-- A state-input scalar function `p : ℝ^{n_X} → ℝ^{n_U} → ℝ` is polynomial if it is the evaluation
of a multivariate polynomial in `MvPolynomial (Fin nX ⊕ Fin nU) ℝ` on `Sum.elim x u`. -/
def IsPolynomialStateInputFn (p : (Fin nX → ℝ) → (Fin nU → ℝ) → ℝ) : Prop :=
  ∃ P : MvPolynomial (Fin nX ⊕ Fin nU) ℝ,
    ∀ (x : Fin nX → ℝ) (u : Fin nU → ℝ), p x u = MvPolynomial.eval (Sum.elim x u) P

theorem isPolynomialStateInputFn_def (p : (Fin nX → ℝ) → (Fin nU → ℝ) → ℝ) :
    IsPolynomialStateInputFn p =
      ∃ P : MvPolynomial (Fin nX ⊕ Fin nU) ℝ,
        ∀ (x : Fin nX → ℝ) (u : Fin nU → ℝ), p x u = MvPolynomial.eval (Sum.elim x u) P := rfl

/-- A deterministic state-input dynamics `f_det : ℝ^{n_X} → ℝ^{n_U} → ℝ^{n_X}` is polynomial if
each coordinate function is a polynomial in `(x, u)`. -/
def IsPolynomialDynamics
    (f_det : (Fin nX → ℝ) → (Fin nU → ℝ) → (Fin nX → ℝ)) : Prop :=
  ∀ i : Fin nX, IsPolynomialStateInputFn (fun x u ↦ f_det x u i)

theorem isPolynomialDynamics_def
    (f_det : (Fin nX → ℝ) → (Fin nU → ℝ) → (Fin nX → ℝ)) :
    IsPolynomialDynamics f_det =
      ∀ i : Fin nX, IsPolynomialStateInputFn (fun x u ↦ f_det x u i) := rfl

/-- Coordinate projections are polynomial functions. -/
theorem isPolynomialFn_proj (i : ι) :
    IsPolynomialFn (fun v : ι → ℝ ↦ v i) :=
  ⟨MvPolynomial.X i, fun v ↦ by simp⟩

/-- Constant functions are polynomial functions. -/
theorem isPolynomialFn_const (c : ℝ) :
    IsPolynomialFn (fun _ : ι → ℝ ↦ c) :=
  ⟨MvPolynomial.C c, fun v ↦ by simp⟩

/-- Sums of polynomial functions are polynomial. -/
theorem IsPolynomialFn.add {p q : (ι → ℝ) → ℝ}
    (hp : IsPolynomialFn p) (hq : IsPolynomialFn q) :
    IsPolynomialFn (fun v ↦ p v + q v) := by
  rcases hp with ⟨P, hP⟩
  rcases hq with ⟨Q, hQ⟩
  exact ⟨P + Q, fun v ↦ by simp [hP v, hQ v]⟩

/-- Differences of polynomial functions are polynomial. -/
theorem IsPolynomialFn.sub {p q : (ι → ℝ) → ℝ}
    (hp : IsPolynomialFn p) (hq : IsPolynomialFn q) :
    IsPolynomialFn (fun v ↦ p v - q v) := by
  rcases hp with ⟨P, hP⟩
  rcases hq with ⟨Q, hQ⟩
  exact ⟨P - Q, fun v ↦ by simp [hP v, hQ v]⟩

/-- Negations of polynomial functions are polynomial. -/
theorem IsPolynomialFn.neg {p : (ι → ℝ) → ℝ} (hp : IsPolynomialFn p) :
    IsPolynomialFn (fun v ↦ -p v) := by
  rcases hp with ⟨P, hP⟩
  exact ⟨-P, fun v ↦ by simp [hP v]⟩

/-- Scalar multiples of polynomial functions are polynomial. -/
theorem IsPolynomialFn.smul (c : ℝ) {p : (ι → ℝ) → ℝ} (hp : IsPolynomialFn p) :
    IsPolynomialFn (fun v ↦ c * p v) := by
  rcases hp with ⟨P, hP⟩
  exact ⟨MvPolynomial.C c * P, fun v ↦ by simp [hP v]⟩

/-- Products of polynomial functions are polynomial. -/
theorem IsPolynomialFn.mul {p q : (ι → ℝ) → ℝ}
    (hp : IsPolynomialFn p) (hq : IsPolynomialFn q) :
    IsPolynomialFn (fun v ↦ p v * q v) := by
  rcases hp with ⟨P, hP⟩
  rcases hq with ⟨Q, hQ⟩
  exact ⟨P * Q, fun v ↦ by simp [hP v, hQ v]⟩

/-- Powers of polynomial functions are polynomial. -/
theorem IsPolynomialFn.pow {p : (ι → ℝ) → ℝ}
    (hp : IsPolynomialFn p) (d : ℕ) :
    IsPolynomialFn (fun v ↦ (p v) ^ d) := by
  rcases hp with ⟨P, hP⟩
  exact ⟨P ^ d, fun v ↦ by simp [hP v]⟩

/-- Substitution evaluation lemma for `MvPolynomial.eval₂ MvPolynomial.C`. -/
theorem eval_eval₂_C {τ : Type*} (v : τ → ℝ) (F : ι → MvPolynomial τ ℝ)
    (Q : MvPolynomial ι ℝ) :
    MvPolynomial.eval v (MvPolynomial.eval₂ MvPolynomial.C F Q) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval v (F i)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- Composition of a polynomial scalar function with a polynomial vector map is polynomial. -/
theorem IsPolynomialFn.comp_vec {τ : Type*} {p : (ι → ℝ) → ℝ}
    (hp : IsPolynomialFn p) {F : (τ → ℝ) → (ι → ℝ)}
    (hF : IsPolynomialVecMap F) :
    IsPolynomialFn (fun v ↦ p (F v)) := by
  classical
  choose G hG using hF
  rcases hp with ⟨P, hP⟩
  refine ⟨MvPolynomial.eval₂ MvPolynomial.C G P, fun v ↦ ?_⟩
  dsimp only
  rw [eval_eval₂_C, hP]
  exact congrArg (fun fn ↦ MvPolynomial.eval fn P) (funext fun i ↦ hG i v)

/-- State coordinate projections `(x, u) ↦ x i` are polynomial state-input functions. -/
theorem isPolynomialStateInputFn_stateProj (i : Fin nX) :
    IsPolynomialStateInputFn (fun (x : Fin nX → ℝ) (_u : Fin nU → ℝ) ↦ x i) :=
  ⟨MvPolynomial.X (Sum.inl i), fun x u ↦ by simp⟩

/-- Input coordinate projections `(x, u) ↦ u j` are polynomial state-input functions. -/
theorem isPolynomialStateInputFn_inputProj (j : Fin nU) :
    IsPolynomialStateInputFn (fun (_x : Fin nX → ℝ) (u : Fin nU → ℝ) ↦ u j) :=
  ⟨MvPolynomial.X (Sum.inr j), fun x u ↦ by simp⟩

/-- Constant state-input functions are polynomial. -/
theorem isPolynomialStateInputFn_const (c : ℝ) :
    IsPolynomialStateInputFn (fun (_x : Fin nX → ℝ) (_u : Fin nU → ℝ) ↦ c) :=
  ⟨MvPolynomial.C c, fun x u ↦ by simp⟩

/-- Sums of polynomial state-input functions are polynomial. -/
theorem IsPolynomialStateInputFn.add {p q : (Fin nX → ℝ) → (Fin nU → ℝ) → ℝ}
    (hp : IsPolynomialStateInputFn p) (hq : IsPolynomialStateInputFn q) :
    IsPolynomialStateInputFn (fun x u ↦ p x u + q x u) := by
  rcases hp with ⟨P, hP⟩
  rcases hq with ⟨Q, hQ⟩
  exact ⟨P + Q, fun x u ↦ by simp [hP x u, hQ x u]⟩

/-- Differences of polynomial state-input functions are polynomial. -/
theorem IsPolynomialStateInputFn.sub {p q : (Fin nX → ℝ) → (Fin nU → ℝ) → ℝ}
    (hp : IsPolynomialStateInputFn p) (hq : IsPolynomialStateInputFn q) :
    IsPolynomialStateInputFn (fun x u ↦ p x u - q x u) := by
  rcases hp with ⟨P, hP⟩
  rcases hq with ⟨Q, hQ⟩
  exact ⟨P - Q, fun x u ↦ by simp [hP x u, hQ x u]⟩

/-- Negations of polynomial state-input functions are polynomial. -/
theorem IsPolynomialStateInputFn.neg {p : (Fin nX → ℝ) → (Fin nU → ℝ) → ℝ}
    (hp : IsPolynomialStateInputFn p) :
    IsPolynomialStateInputFn (fun x u ↦ -p x u) := by
  rcases hp with ⟨P, hP⟩
  exact ⟨-P, fun x u ↦ by simp [hP x u]⟩

/-- Scalar multiples of polynomial state-input functions are polynomial. -/
theorem IsPolynomialStateInputFn.smul (c : ℝ) {p : (Fin nX → ℝ) → (Fin nU → ℝ) → ℝ}
    (hp : IsPolynomialStateInputFn p) :
    IsPolynomialStateInputFn (fun x u ↦ c * p x u) := by
  rcases hp with ⟨P, hP⟩
  exact ⟨MvPolynomial.C c * P, fun x u ↦ by simp [hP x u]⟩

/-- Products of polynomial state-input functions are polynomial. -/
theorem IsPolynomialStateInputFn.mul {p q : (Fin nX → ℝ) → (Fin nU → ℝ) → ℝ}
    (hp : IsPolynomialStateInputFn p) (hq : IsPolynomialStateInputFn q) :
    IsPolynomialStateInputFn (fun x u ↦ p x u * q x u) := by
  rcases hp with ⟨P, hP⟩
  rcases hq with ⟨Q, hQ⟩
  exact ⟨P * Q, fun x u ↦ by simp [hP x u, hQ x u]⟩

/-- Powers of polynomial state-input functions are polynomial. -/
theorem IsPolynomialStateInputFn.pow {p : (Fin nX → ℝ) → (Fin nU → ℝ) → ℝ}
    (hp : IsPolynomialStateInputFn p) (d : ℕ) :
    IsPolynomialStateInputFn (fun x u ↦ (p x u) ^ d) := by
  rcases hp with ⟨P, hP⟩
  exact ⟨P ^ d, fun x u ↦ by simp [hP x u]⟩

/-- Composition of a polynomial function with a family of polynomial state-input functions is a
polynomial state-input function. -/
theorem IsPolynomialFn.comp_stateInput {m : ℕ} {p : (Fin m → ℝ) → ℝ}
    (hp : IsPolynomialFn p) {F : (Fin nX → ℝ) → (Fin nU → ℝ) → (Fin m → ℝ)}
    (hF : ∀ i : Fin m, IsPolynomialStateInputFn (fun x u ↦ F x u i)) :
    IsPolynomialStateInputFn (fun x u ↦ p (F x u)) := by
  classical
  choose G hG using hF
  rcases hp with ⟨P, hP⟩
  refine ⟨MvPolynomial.eval₂ MvPolynomial.C G P, fun x u ↦ ?_⟩
  dsimp only
  rw [eval_eval₂_C, hP]
  exact congrArg (fun fn ↦ MvPolynomial.eval fn P) (funext fun i ↦ hG i x u)

/-- Every multivariate real polynomial defines a Fréchet-differentiable function on `Fin n → ℝ`. -/
theorem differentiable_eval_mvPolynomial {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    Differentiable ℝ (fun v : Fin n → ℝ ↦ MvPolynomial.eval v P) := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    simp only [MvPolynomial.eval_C]
    exact differentiable_const r
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    have hproj : Differentiable ℝ (fun v : Fin n → ℝ ↦ v i) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).differentiable
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul hproj

/-- Every polynomial vector map `ψ : ℝ^{n_X} → ℝ^{n_Y}` is differentiable. -/
theorem IsPolynomialVecMap.differentiable {nY : ℕ} {ψ : (Fin nX → ℝ) → (Fin nY → ℝ)}
    (hpoly : IsPolynomialVecMap ψ) : Differentiable ℝ ψ := by
  refine differentiable_pi.mpr fun k ↦ ?_
  rcases hpoly k with ⟨P, hP⟩
  have hfun : (fun v ↦ ψ v k) = fun v ↦ MvPolynomial.eval v P := funext hP
  rw [hfun]
  exact differentiable_eval_mvPolynomial P

/-- Remark 1 (`arxiv_v2.tex:184`), polynomial lifting specialization: when `n_X < n_Y`, `X` and
`U'` are nonempty, `ψ_Y` is polynomial, and `LifSys_Y` is affine with positive-volume disturbance
set `W_Y`, the candidate refinement map `ρ(z) = ψ_Y(ψ_Z⁻¹[z])` cannot witness
`LifSys_Y ≼_ρ LifSys_Z`. -/
theorem LiftedSystem.not_refinesWith_candidate_of_poly_volume_pos
    {nY : ℕ} {X : Set (Fin nX → ℝ)} {U' : Set (Fin nU → ℝ)}
    (lsysY : LiftedSystem X U' nY) (lsysZ : LiftedSystem X U' nZ)
    (hn : nX < nY) (hX : X.Nonempty) (hU : U'.Nonempty)
    (hpoly : IsPolynomialVecMap lsysY.ψ)
    (A_Y : Matrix (Fin nY) (Fin nY) ℝ) (B_Y : Matrix (Fin nY) (Fin nU) ℝ)
    (W_Y : Set (Fin nY → ℝ))
    (hfY : ∀ y u, lsysY.f y u = {A_Y *ᵥ y + B_Y *ᵥ u} + W_Y)
    (hvolW : 0 < MeasureTheory.volume W_Y) :
    ¬ lsysY.RefinesWith lsysZ (lsysY.candidateRefinement lsysZ) :=
  lsysY.not_refinesWith_candidate_of_diff_volume_pos lsysZ hn hX hU
    hpoly.differentiable A_Y B_Y W_Y hfY hvolW

/-- A deterministic (single-valued) system `Sys_X` constructed from a function
`f_det : ℝ^{n_X} → U_amb → ℝ^{n_X}` via singleton sets `f_X(x, u) = {f_det(x, u)}`. -/
def System.ofSingleValued {U_amb : Type*}
    (X : Set (Fin nX → ℝ)) (U : Set U_amb)
    (f_det : (Fin nX → ℝ) → U_amb → (Fin nX → ℝ)) : System X U where
  f := fun x u ↦ {f_det x u}

@[simp, grind =]
theorem System.ofSingleValued_f {U_amb : Type*}
    (X : Set (Fin nX → ℝ)) (U : Set U_amb)
    (f_det : (Fin nX → ℝ) → U_amb → (Fin nX → ℝ))
    (x : Fin nX → ℝ) (u : U_amb) :
    (System.ofSingleValued X U f_det).f x u = {f_det x u} := rfl

/-- For a single-valued system `System.ofSingleValued`, `f_X(x, u) ≠ ∅` for all `(x, u)`, so
condition (6b) holds automatically. -/
theorem System.unlifted_block_ofSingleValued {U_amb : Type*}
    (X : Set (Fin nX → ℝ)) (U : Set U_amb)
    (f_det : (Fin nX → ℝ) → U_amb → (Fin nX → ℝ))
    (lsysZ : LiftedSystem X U nZ) :
    ∀ x ∈ X, ∀ u ∈ U,
      (System.ofSingleValued X U f_det).f x u = ∅ →
        lsysZ.f (lsysZ.ψ x) u = ∅ := by
  intro x _hx u _hu hfx
  exact False.elim ((singleton_nonempty (f_det x u)).ne_empty hfx)

/-- Equivalence connecting canonical `TauCeti.IsConvexPolyhedron W` in `ℝ^n` to a finite
matrix H-representation `W = H.halfspacePolyhedron h = {x | H *ᵥ x ≤ h}`. -/
theorem isConvexPolyhedron_iff_exists_halfspacePolyhedron {n : ℕ} {W : Set (Fin n → ℝ)} :
    TauCeti.IsConvexPolyhedron W ↔
      ∃ (m : ℕ) (H : Matrix (Fin m) (Fin n) ℝ) (h : Fin m → ℝ),
        W = H.halfspacePolyhedron h := by
  constructor
  · intro hW
    rcases TauCeti.isConvexPolyhedron_iff.mp hW with ⟨m, g, rfl⟩
    let H : Matrix (Fin m) (Fin n) ℝ := fun i j ↦ (g i).linear (Pi.single j (1 : ℝ))
    let h : Fin m → ℝ := fun i ↦ -(g i 0)
    refine ⟨m, H, h, ?_⟩
    ext x
    simp only [mem_ofPred_eq, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
    refine forall_congr' fun i ↦ ?_
    have hx_decomp : x = ∑ j : Fin n, x j • Pi.single j (1 : ℝ) := by
      ext k
      simp [Pi.single_apply]
    have hg_eval : g i x = (H *ᵥ x) i - h i := by
      have hlin : (g i).linear x = (H *ᵥ x) i := by
        conv_lhs => rw [hx_decomp]
        rw [map_sum]
        simp [H, Matrix.mulVec, dotProduct, smul_eq_mul, mul_comm]
      have haff : (g i).linear x = g i x - g i 0 := by
        simpa using (g i).toAffineMap.linear_apply_vsub x 0
      dsimp [h]
      linarith
    rw [hg_eval]
    exact sub_nonpos
  · rintro ⟨m, H, h, rfl⟩
    let ℓ : Fin m → ((Fin n → ℝ) →L[ℝ] ℝ) := fun i ↦
      ∑ j : Fin n, H i j • ContinuousLinearMap.proj j
    let g : Fin m → ((Fin n → ℝ) →ᴬ[ℝ] ℝ) := fun i ↦
      (ℓ i).toContinuousAffineMap - ContinuousAffineMap.const ℝ (Fin n → ℝ) (h i)
    refine TauCeti.isConvexPolyhedron_iff.mpr ⟨m, g, ?_⟩
    ext x
    simp [g, ℓ, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Matrix.mulVec, dotProduct]

/-- Canonical `MvPolynomial.basicClosedSet` bridge: when
`l_j(x, u) = eval (Sum.elim x u) (lPoly j)`, the semialgebraic state-input domain
`{p | ∀ j, 0 ≤ l_j p.1 p.2}` is the preimage of `MvPolynomial.basicClosedSet (Set.range lPoly)`
under `Sum.elim`. -/
theorem semialgebraic_eq_preimage_basicClosedSet {J : Type*}
    (lPoly : J → MvPolynomial (Fin nX ⊕ Fin nU) ℝ) :
    {p : (Fin nX → ℝ) × (Fin nU → ℝ) |
        ∀ j : J, 0 ≤ MvPolynomial.eval (Sum.elim p.1 p.2) (lPoly j)} =
      (fun p : (Fin nX → ℝ) × (Fin nU → ℝ) ↦ Sum.elim p.1 p.2) ⁻¹'
        MvPolynomial.basicClosedSet (Set.range lPoly) := by
  ext ⟨x, u⟩
  simp [MvPolynomial.mem_basicClosedSet_iff]

/-- Assumption 1:
1. `X × U = {(x, u) ∈ ℝ^{n_X} × ℝ^{n_U} | ∀ j ∈ J, l_j(x, u) ≥ 0}` for a finite index type `J`
   and polynomials `l_j : ℝ^{n_X} × ℝ^{n_U} → ℝ`.
2. `Sys_X` has single-valued polynomial dynamics `f_X(x, u) = {f_det(x, u)}`.
3. `LifSys_Z` has affine dynamics `f_Z(z, u) = A_Z z + B_Z u ⊕ W_Z` with nonempty convex polyhedron
   `W_Z`, linear output map `g_Z(z) = C_Z z`, and polynomial lifting function `ψ_Z`. -/
structure UnliftedComputationAssumption
    {J : Type*} [Fintype J]
    (X : Set (Fin nX → ℝ)) (U : Set (Fin nU → ℝ))
    (sys : System X U) (lsysZ : LiftedSystem X U nZ)
    (l : J → (Fin nX → ℝ) → (Fin nU → ℝ) → ℝ)
    (f_det : (Fin nX → ℝ) → (Fin nU → ℝ) → (Fin nX → ℝ))
    (A_Z : Matrix (Fin nZ) (Fin nZ) ℝ) (B_Z : Matrix (Fin nZ) (Fin nU) ℝ)
    (C_Z : Matrix (Fin nX) (Fin nZ) ℝ) (W_Z : Set (Fin nZ → ℝ)) : Prop where
  /-- Semialgebraic description of `X × U` via `l_j(x, u) ≥ 0`. -/
  domain_eq : X ×ˢ U = {p : (Fin nX → ℝ) × (Fin nU → ℝ) | ∀ j : J, 0 ≤ l j p.1 p.2}
  /-- Each constraint function `l_j` is polynomial. -/
  poly_l : ∀ j : J, IsPolynomialStateInputFn (l j)
  /-- `sys` is single-valued with deterministic map `f_det`. -/
  single_valued : sys = System.ofSingleValued X U f_det
  /-- The deterministic dynamics `f_det` is polynomial. -/
  poly_f : IsPolynomialDynamics f_det
  /-- `W_Z` is a convex polyhedron. -/
  polyhedron_W : TauCeti.IsConvexPolyhedron W_Z
  /-- `W_Z` is nonempty. -/
  nonempty_W : W_Z.Nonempty
  /-- `LifSys_Z` has affine dynamics `A_Z z + B_Z u ⊕ W_Z`. -/
  affine_f : ∀ z u, lsysZ.f z u = {A_Z *ᵥ z + B_Z *ᵥ u} + W_Z
  /-- `LifSys_Z` has linear output map `C_Z z`. -/
  linear_g : ∀ z, lsysZ.g z = C_Z *ᵥ z
  /-- The lifting map `ψ_Z` is polynomial. -/
  poly_ψ : IsPolynomialVecMap lsysZ.ψ

/-- Any `LifSys_Z` satisfying Assumption 1 is an affine lifted system (`LiftedSystem.IsAffine`). -/
theorem UnliftedComputationAssumption.isAffine
    {J : Type*} [Fintype J] {X : Set (Fin nX → ℝ)} {U : Set (Fin nU → ℝ)}
    {sys : System X U} {lsysZ : LiftedSystem X U nZ}
    {l : J → (Fin nX → ℝ) → (Fin nU → ℝ) → ℝ}
    {f_det : (Fin nX → ℝ) → (Fin nU → ℝ) → (Fin nX → ℝ)}
    {A_Z : Matrix (Fin nZ) (Fin nZ) ℝ} {B_Z : Matrix (Fin nZ) (Fin nU) ℝ}
    {C_Z : Matrix (Fin nX) (Fin nZ) ℝ} {W_Z : Set (Fin nZ → ℝ)}
    (hassump : UnliftedComputationAssumption X U sys lsysZ l f_det A_Z B_Z C_Z W_Z) :
    lsysZ.IsAffine :=
  ⟨A_Z, B_Z, C_Z, W_Z, hassump.polyhedron_W, hassump.affine_f, hassump.linear_g⟩

/-- Under Assumption 1, the disturbance polyhedron `W_Z` admits an explicit matrix
H-representation `W_Z = H_Z.halfspacePolyhedron h_Z`. -/
theorem UnliftedComputationAssumption.exists_halfspacePolyhedron
    {J : Type*} [Fintype J] {X : Set (Fin nX → ℝ)} {U : Set (Fin nU → ℝ)}
    {sys : System X U} {lsysZ : LiftedSystem X U nZ}
    {l : J → (Fin nX → ℝ) → (Fin nU → ℝ) → ℝ}
    {f_det : (Fin nX → ℝ) → (Fin nU → ℝ) → (Fin nX → ℝ)}
    {A_Z : Matrix (Fin nZ) (Fin nZ) ℝ} {B_Z : Matrix (Fin nZ) (Fin nU) ℝ}
    {C_Z : Matrix (Fin nX) (Fin nZ) ℝ} {W_Z : Set (Fin nZ → ℝ)}
    (hassump : UnliftedComputationAssumption X U sys lsysZ l f_det A_Z B_Z C_Z W_Z) :
    ∃ (m : ℕ) (H_Z : Matrix (Fin m) (Fin nZ) ℝ) (h_Z : Fin m → ℝ),
      W_Z = H_Z.halfspacePolyhedron h_Z :=
  isConvexPolyhedron_iff_exists_halfspacePolyhedron.mp hassump.polyhedron_W

end PolynomialMaps

/-! ### Section 4.1: H-Representation, Polynomial Multipliers, SOS / SDP, and Co-Optimization -/

section UnliftedVerification

variable {nX nU nZ : ℕ} {I J : Type*} [Fintype J]
variable {X : Set (Fin nX → ℝ)} {U : Set (Fin nU → ℝ)}

/-- When `sys` has single-valued dynamics `f_det` and `LifSys_Z` is an affine lifted system with
disturbance polyhedron in H-representation `W_Z = H_Z.halfspacePolyhedron h_Z = {z | H_Z z ≤ h_Z}`,
condition (6a) holds if and only if for all `(x, u) ∈ X × U` and all
`i ∈ I`, `0 ≤ h_{Z, i} - (H_Z *ᵥ (ψ_Z(f_det(x, u)) - A_Z *ᵥ ψ_Z(x) - B_Z *ᵥ u))_i`. -/
theorem unlifted_dyn_iff_halfspacePolyhedron_ineq
    (f_det : (Fin nX → ℝ) → (Fin nU → ℝ) → (Fin nX → ℝ))
    (ψ_Z : (Fin nX → ℝ) → (Fin nZ → ℝ))
    (A_Z : Matrix (Fin nZ) (Fin nZ) ℝ) (B_Z : Matrix (Fin nZ) (Fin nU) ℝ)
    (C_Z : Matrix (Fin nX) (Fin nZ) ℝ)
    (H_Z : Matrix I (Fin nZ) ℝ) (h_Z : I → ℝ)
    (hleft : ∀ x : Fin nX → ℝ, C_Z *ᵥ ψ_Z x = x) :
    (∀ x ∈ X, ∀ u ∈ U,
      (LiftedSystem.ofAffine X U ψ_Z A_Z B_Z C_Z (H_Z.halfspacePolyhedron h_Z) hleft).ψ ''
        (System.ofSingleValued X U f_det).f x u ⊆
      (LiftedSystem.ofAffine X U ψ_Z A_Z B_Z C_Z (H_Z.halfspacePolyhedron h_Z) hleft).f
        ((LiftedSystem.ofAffine X U ψ_Z A_Z B_Z C_Z (H_Z.halfspacePolyhedron h_Z) hleft).ψ x)
        u) ↔
      ∀ x ∈ X, ∀ u ∈ U, ∀ i : I,
        0 ≤ h_Z i - (H_Z *ᵥ (ψ_Z (f_det x u) - A_Z *ᵥ ψ_Z x - B_Z *ᵥ u)) i := by
  constructor
  · intro h x hx u hu i
    have hmem : ψ_Z (f_det x u) ∈
        ({A_Z *ᵥ ψ_Z x + B_Z *ᵥ u} : Set (Fin nZ → ℝ)) + H_Z.halfspacePolyhedron h_Z :=
      h x hx u hu ⟨f_det x u, rfl, rfl⟩
    rcases Set.mem_add.mp hmem with ⟨v, hv, w, hw, heq⟩
    rw [mem_singleton_iff] at hv
    subst hv
    have hw_eq : w = ψ_Z (f_det x u) - A_Z *ᵥ ψ_Z x - B_Z *ᵥ u := by
      rw [← heq]
      abel
    rw [← hw_eq]
    have hle : (H_Z *ᵥ w) i ≤ h_Z i := hw i
    linarith
  · rintro h x hx u hu _ ⟨xPlus, hxPlus, rfl⟩
    rw [System.ofSingleValued_f, mem_singleton_iff] at hxPlus
    subst hxPlus
    refine Set.mem_add.mpr
      ⟨A_Z *ᵥ ψ_Z x + B_Z *ᵥ u, mem_singleton _,
        ψ_Z (f_det x u) - A_Z *ᵥ ψ_Z x - B_Z *ᵥ u, ?_, by abel⟩
    intro i
    have hi := h x hx u hu i
    linarith

/-- Under the H-representation `W_Z = H_Z.halfspacePolyhedron h_Z` and single-valued dynamics
`f_det`, `LifSys_X ≼_{ψ_Z⁻¹} LifSys_Z` holds if and only if
`0 ≤ h_{Z, i} - (H_Z *ᵥ (ψ_Z(f_det(x, u)) - A_Z *ᵥ ψ_Z(x) - B_Z *ᵥ u))_i` for all
`(x, u) ∈ X × U` and `i ∈ I`. -/
theorem toLiftedSystem_refinesWith_preimage_iff_halfspacePolyhedron_ineq
    (f_det : (Fin nX → ℝ) → (Fin nU → ℝ) → (Fin nX → ℝ))
    (ψ_Z : (Fin nX → ℝ) → (Fin nZ → ℝ))
    (A_Z : Matrix (Fin nZ) (Fin nZ) ℝ) (B_Z : Matrix (Fin nZ) (Fin nU) ℝ)
    (C_Z : Matrix (Fin nX) (Fin nZ) ℝ)
    (H_Z : Matrix I (Fin nZ) ℝ) (h_Z : I → ℝ)
    (hleft : ∀ x : Fin nX → ℝ, C_Z *ᵥ ψ_Z x = x) :
    (System.ofSingleValued X U f_det).toLiftedSystem.RefinesWith
      (LiftedSystem.ofAffine X U ψ_Z A_Z B_Z C_Z (H_Z.halfspacePolyhedron h_Z) hleft)
      (preimageRefinement ψ_Z) ↔
      ∀ x ∈ X, ∀ u ∈ U, ∀ i : I,
        0 ≤ h_Z i - (H_Z *ᵥ (ψ_Z (f_det x u) - A_Z *ᵥ ψ_Z x - B_Z *ᵥ u)) i := by
  change (System.ofSingleValued X U f_det).toLiftedSystem.RefinesWith
      (LiftedSystem.ofAffine X U ψ_Z A_Z B_Z C_Z (H_Z.halfspacePolyhedron h_Z) hleft)
      (preimageRefinement
        (LiftedSystem.ofAffine X U ψ_Z A_Z B_Z C_Z (H_Z.halfspacePolyhedron h_Z) hleft).ψ) ↔ _
  rw [System.toLiftedSystem_refinesWith_preimage_iff,
    unlifted_dyn_iff_halfspacePolyhedron_ineq f_det ψ_Z A_Z B_Z C_Z H_Z h_Z hleft]
  exact and_iff_left (System.unlifted_block_ofSingleValued X U f_det _)

/-- Polynomial multiplier positivity conditions (8a)–(8b) with
multivariate polynomial multipliers `lam : I → J → MvPolynomial (Fin nX ⊕ Fin nU) ℝ`:
- (8a) `∀ i j x u, 0 ≤ MvPolynomial.eval (Sum.elim x u) (lam i j)`
- (8b) `∀ i x u, 0 ≤ h_{Z, i} - H_{Z, i}(ψ_Z(f_X(x, u)) - A_Z ψ_Z(x) - B_Z u)`
  `- ∑_j λ_{i, j}(x, u) l_j(x, u)`. -/
structure UnliftedMultiplierCond
    (l : J → (Fin nX → ℝ) → (Fin nU → ℝ) → ℝ)
    (f_det : (Fin nX → ℝ) → (Fin nU → ℝ) → (Fin nX → ℝ))
    (ψ_Z : (Fin nX → ℝ) → (Fin nZ → ℝ))
    (A_Z : Matrix (Fin nZ) (Fin nZ) ℝ) (B_Z : Matrix (Fin nZ) (Fin nU) ℝ)
    (H_Z : Matrix I (Fin nZ) ℝ) (h_Z : I → ℝ)
    (lam : I → J → MvPolynomial (Fin nX ⊕ Fin nU) ℝ) : Prop where
  /-- Condition (8a): nonnegativity of the polynomial multipliers `λ_{i, j}(x, u) ≥ 0`. -/
  lam_nonneg : ∀ (i : I) (j : J) (x : Fin nX → ℝ) (u : Fin nU → ℝ),
    0 ≤ MvPolynomial.eval (Sum.elim x u) (lam i j)
  /-- Condition (8b): Positivstellensatz certificate inequality for each facet `i ∈ I`. -/
  cert_nonneg : ∀ (i : I) (x : Fin nX → ℝ) (u : Fin nU → ℝ),
    0 ≤ h_Z i - (H_Z *ᵥ (ψ_Z (f_det x u) - A_Z *ᵥ ψ_Z x - B_Z *ᵥ u)) i -
      ∑ j : J, MvPolynomial.eval (Sum.elim x u) (lam i j) * l j x u

/-- Soundness of condition (8a)–(8b): if `l_j(x, u) ≥ 0` on `X × U`
and `UnliftedMultiplierCond` holds, then `LifSys_X ≼_{ψ_Z⁻¹} LifSys_Z`. -/
theorem refinesWith_preimage_of_unliftedMultiplierCond
    {l : J → (Fin nX → ℝ) → (Fin nU → ℝ) → ℝ}
    (hXU : ∀ x ∈ X, ∀ u ∈ U, ∀ j : J, 0 ≤ l j x u)
    (f_det : (Fin nX → ℝ) → (Fin nU → ℝ) → (Fin nX → ℝ))
    (ψ_Z : (Fin nX → ℝ) → (Fin nZ → ℝ))
    (A_Z : Matrix (Fin nZ) (Fin nZ) ℝ) (B_Z : Matrix (Fin nZ) (Fin nU) ℝ)
    (C_Z : Matrix (Fin nX) (Fin nZ) ℝ)
    (H_Z : Matrix I (Fin nZ) ℝ) (h_Z : I → ℝ)
    (hleft : ∀ x : Fin nX → ℝ, C_Z *ᵥ ψ_Z x = x)
    {lam : I → J → MvPolynomial (Fin nX ⊕ Fin nU) ℝ}
    (hmult : UnliftedMultiplierCond l f_det ψ_Z A_Z B_Z H_Z h_Z lam) :
    (System.ofSingleValued X U f_det).toLiftedSystem.RefinesWith
      (LiftedSystem.ofAffine X U ψ_Z A_Z B_Z C_Z (H_Z.halfspacePolyhedron h_Z) hleft)
      (preimageRefinement ψ_Z) := by
  rw [toLiftedSystem_refinesWith_preimage_iff_halfspacePolyhedron_ineq]
  intro x hx u hu i
  have hcert := hmult.cert_nonneg i x u
  have hsum : 0 ≤ ∑ j : J, MvPolynomial.eval (Sum.elim x u) (lam i j) * l j x u :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hmult.lam_nonneg i j x u) (hXU x hx u hu j)
  linarith

/-- Corollary of `refinesWith_preimage_of_unliftedMultiplierCond`: feasibility of (8a)–(8b) implies
`LifSys_X ≼ LifSys_Z`. -/
theorem refines_of_unliftedMultiplierCond
    {l : J → (Fin nX → ℝ) → (Fin nU → ℝ) → ℝ}
    (hXU : ∀ x ∈ X, ∀ u ∈ U, ∀ j : J, 0 ≤ l j x u)
    (f_det : (Fin nX → ℝ) → (Fin nU → ℝ) → (Fin nX → ℝ))
    (ψ_Z : (Fin nX → ℝ) → (Fin nZ → ℝ))
    (A_Z : Matrix (Fin nZ) (Fin nZ) ℝ) (B_Z : Matrix (Fin nZ) (Fin nU) ℝ)
    (C_Z : Matrix (Fin nX) (Fin nZ) ℝ)
    (H_Z : Matrix I (Fin nZ) ℝ) (h_Z : I → ℝ)
    (hleft : ∀ x : Fin nX → ℝ, C_Z *ᵥ ψ_Z x = x)
    {lam : I → J → MvPolynomial (Fin nX ⊕ Fin nU) ℝ}
    (hmult : UnliftedMultiplierCond l f_det ψ_Z A_Z B_Z H_Z h_Z lam) :
    (System.ofSingleValued X U f_det).toLiftedSystem.Refines
      (LiftedSystem.ofAffine X U ψ_Z A_Z B_Z C_Z (H_Z.halfspacePolyhedron h_Z) hleft) :=
  ⟨_, refinesWith_preimage_of_unliftedMultiplierCond hXU f_det ψ_Z A_Z B_Z C_Z H_Z h_Z hleft hmult⟩

/-- If `(X × U).Nonempty` and `UnliftedMultiplierCond` holds, then the disturbance polyhedron
`H_Z.halfspacePolyhedron h_Z` is nonempty (Section 4.1, line 343). -/
theorem halfspacePolyhedron_nonempty_of_unliftedMultiplierCond
    {l : J → (Fin nX → ℝ) → (Fin nU → ℝ) → ℝ}
    (hne_XU : (X ×ˢ U).Nonempty)
    (hXU : ∀ x ∈ X, ∀ u ∈ U, ∀ j : J, 0 ≤ l j x u)
    {f_det : (Fin nX → ℝ) → (Fin nU → ℝ) → (Fin nX → ℝ)}
    {ψ_Z : (Fin nX → ℝ) → (Fin nZ → ℝ)}
    {A_Z : Matrix (Fin nZ) (Fin nZ) ℝ} {B_Z : Matrix (Fin nZ) (Fin nU) ℝ}
    {H_Z : Matrix I (Fin nZ) ℝ} {h_Z : I → ℝ}
    {lam : I → J → MvPolynomial (Fin nX ⊕ Fin nU) ℝ}
    (hmult : UnliftedMultiplierCond l f_det ψ_Z A_Z B_Z H_Z h_Z lam) :
    (H_Z.halfspacePolyhedron h_Z).Nonempty := by
  rcases hne_XU with ⟨⟨x₀, u₀⟩, hx₀, hu₀⟩
  refine ⟨ψ_Z (f_det x₀ u₀) - A_Z *ᵥ ψ_Z x₀ - B_Z *ᵥ u₀, fun i ↦ ?_⟩
  have hcert := hmult.cert_nonneg i x₀ u₀
  have hsum : 0 ≤ ∑ j : J, MvPolynomial.eval (Sum.elim x₀ u₀) (lam i j) * l j x₀ u₀ :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hmult.lam_nonneg i j x₀ u₀) (hXU x₀ hx₀ u₀ hu₀ j)
  linarith

/-- Explicit residual polynomial expression on the left-hand side of (8b) in
`MvPolynomial (Fin nX ⊕ Fin nU) ℝ`, constructed from polynomial representations `lPoly`, `fPoly`,
and `ψPoly`. -/
noncomputable def unliftedResidualPoly
    (lPoly : J → MvPolynomial (Fin nX ⊕ Fin nU) ℝ)
    (fPoly : Fin nX → MvPolynomial (Fin nX ⊕ Fin nU) ℝ)
    (ψPoly : Fin nZ → MvPolynomial (Fin nX) ℝ)
    (A_Z : Matrix (Fin nZ) (Fin nZ) ℝ) (B_Z : Matrix (Fin nZ) (Fin nU) ℝ)
    (H_Z : Matrix I (Fin nZ) ℝ) (h_Z : I → ℝ)
    (lam : I → J → MvPolynomial (Fin nX ⊕ Fin nU) ℝ) (i : I) :
    MvPolynomial (Fin nX ⊕ Fin nU) ℝ :=
  MvPolynomial.C (h_Z i) -
    ∑ k : Fin nZ, MvPolynomial.C (H_Z i k) *
      (MvPolynomial.eval₂ MvPolynomial.C fPoly (ψPoly k) -
        ∑ r : Fin nZ, MvPolynomial.C (A_Z k r) * MvPolynomial.rename Sum.inl (ψPoly r) -
        ∑ s : Fin nU, MvPolynomial.C (B_Z k s) * MvPolynomial.X (Sum.inr s)) -
    ∑ j : J, lam i j * lPoly j

/-- Pointwise evaluation of `unliftedResidualPoly` matches the exact scalar residual expression of
condition (8b). -/
theorem eval_unliftedResidualPoly
    {l : J → (Fin nX → ℝ) → (Fin nU → ℝ) → ℝ}
    {lPoly : J → MvPolynomial (Fin nX ⊕ Fin nU) ℝ}
    (hl : ∀ j x u, l j x u = MvPolynomial.eval (Sum.elim x u) (lPoly j))
    {f_det : (Fin nX → ℝ) → (Fin nU → ℝ) → (Fin nX → ℝ)}
    {fPoly : Fin nX → MvPolynomial (Fin nX ⊕ Fin nU) ℝ}
    (hf : ∀ r x u, f_det x u r = MvPolynomial.eval (Sum.elim x u) (fPoly r))
    {ψ_Z : (Fin nX → ℝ) → (Fin nZ → ℝ)}
    {ψPoly : Fin nZ → MvPolynomial (Fin nX) ℝ}
    (hψ : ∀ k x, ψ_Z x k = MvPolynomial.eval x (ψPoly k))
    (A_Z : Matrix (Fin nZ) (Fin nZ) ℝ) (B_Z : Matrix (Fin nZ) (Fin nU) ℝ)
    (H_Z : Matrix I (Fin nZ) ℝ) (h_Z : I → ℝ)
    (lam : I → J → MvPolynomial (Fin nX ⊕ Fin nU) ℝ)
    (i : I) (x : Fin nX → ℝ) (u : Fin nU → ℝ) :
    MvPolynomial.eval (Sum.elim x u)
        (unliftedResidualPoly lPoly fPoly ψPoly A_Z B_Z H_Z h_Z lam i) =
      h_Z i - (H_Z *ᵥ (ψ_Z (f_det x u) - A_Z *ᵥ ψ_Z x - B_Z *ᵥ u)) i -
        ∑ j : J, MvPolynomial.eval (Sum.elim x u) (lam i j) * l j x u := by
  have heval_f : ∀ k : Fin nZ,
      MvPolynomial.eval (Sum.elim x u) (MvPolynomial.eval₂ MvPolynomial.C fPoly (ψPoly k)) =
        ψ_Z (f_det x u) k := by
    intro k
    rw [eval_eval₂_C, hψ k]
    exact congrArg (fun fn ↦ MvPolynomial.eval fn (ψPoly k)) (funext fun r ↦ (hf r x u).symm)
  have heval_ren : ∀ r : Fin nZ,
      MvPolynomial.eval (Sum.elim x u) (MvPolynomial.rename Sum.inl (ψPoly r)) = ψ_Z x r := by
    intro r
    rw [MvPolynomial.eval_rename, hψ r]
    rfl
  simp only [unliftedResidualPoly, map_sub, map_sum, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, Sum.elim_inr, heval_f, heval_ren]
  have hmul :
      (H_Z *ᵥ (ψ_Z (f_det x u) - A_Z *ᵥ ψ_Z x - B_Z *ᵥ u)) i =
        ∑ k : Fin nZ, H_Z i k *
          (ψ_Z (f_det x u) k - (∑ r : Fin nZ, A_Z k r * ψ_Z x r) -
            (∑ s : Fin nU, B_Z k s * u s)) := by
    simp [Matrix.mulVec, dotProduct]
  rw [hmul]
  simp_rw [← hl]

/-- Under Assumption 1 (line 337), for any facet `i ∈ I` and polynomial multipliers `lam`, the
left-hand side expression of (8b) is a polynomial function of `(x, u)`. -/
theorem exists_poly_unliftedResidual_of_assumption1
    {sys : System X U} {lsysZ : LiftedSystem X U nZ}
    {l : J → (Fin nX → ℝ) → (Fin nU → ℝ) → ℝ}
    {f_det : (Fin nX → ℝ) → (Fin nU → ℝ) → (Fin nX → ℝ)}
    {A_Z : Matrix (Fin nZ) (Fin nZ) ℝ} {B_Z : Matrix (Fin nZ) (Fin nU) ℝ}
    {C_Z : Matrix (Fin nX) (Fin nZ) ℝ} {W_Z : Set (Fin nZ → ℝ)}
    (hassump : UnliftedComputationAssumption X U sys lsysZ l f_det A_Z B_Z C_Z W_Z)
    (H_Z : Matrix I (Fin nZ) ℝ) (h_Z : I → ℝ)
    (lam : I → J → MvPolynomial (Fin nX ⊕ Fin nU) ℝ) (i : I) :
    IsPolynomialStateInputFn (fun x u ↦
      h_Z i - (H_Z *ᵥ (lsysZ.ψ (f_det x u) - A_Z *ᵥ lsysZ.ψ x - B_Z *ᵥ u)) i -
        ∑ j : J, MvPolynomial.eval (Sum.elim x u) (lam i j) * l j x u) := by
  classical
  choose lPoly hl using hassump.poly_l
  choose fPoly hf using hassump.poly_f
  choose ψPoly hψ using hassump.poly_ψ
  refine ⟨unliftedResidualPoly lPoly fPoly ψPoly A_Z B_Z H_Z h_Z lam i, fun x u ↦ ?_⟩
  exact (eval_unliftedResidualPoly hl hf hψ A_Z B_Z H_Z h_Z lam i x u).symm

/-- Canonical sum-of-squares (SOS) relaxation of conditions (8a)–(8b) using Mathlib's `IsSumSq`:
each multiplier `λ_{i, j}` and each residual polynomial `unliftedResidualPoly ... i` is a sum of
squares in `MvPolynomial (Fin nX ⊕ Fin nU) ℝ`. -/
structure UnliftedSOSCond
    (lPoly : J → MvPolynomial (Fin nX ⊕ Fin nU) ℝ)
    (fPoly : Fin nX → MvPolynomial (Fin nX ⊕ Fin nU) ℝ)
    (ψPoly : Fin nZ → MvPolynomial (Fin nX) ℝ)
    (A_Z : Matrix (Fin nZ) (Fin nZ) ℝ) (B_Z : Matrix (Fin nZ) (Fin nU) ℝ)
    (H_Z : Matrix I (Fin nZ) ℝ) (h_Z : I → ℝ)
    (lam : I → J → MvPolynomial (Fin nX ⊕ Fin nU) ℝ) : Prop where
  /-- Each polynomial multiplier `λ_{i, j}` is a sum of squares. -/
  lam_sos : ∀ (i : I) (j : J), IsSumSq (lam i j)
  /-- Each residual certificate polynomial in (8b) is a sum of squares. -/
  res_sos : ∀ i : I,
    IsSumSq (unliftedResidualPoly lPoly fPoly ψPoly A_Z B_Z H_Z h_Z lam i)

/-- Every SOS-feasible certificate yields a polynomial-multiplier certificate
`UnliftedMultiplierCond` via `MvPolynomial.isSumSq_eval_nonneg`. -/
theorem UnliftedSOSCond.to_multiplierCond
    {l : J → (Fin nX → ℝ) → (Fin nU → ℝ) → ℝ}
    {lPoly : J → MvPolynomial (Fin nX ⊕ Fin nU) ℝ}
    (hl : ∀ j x u, l j x u = MvPolynomial.eval (Sum.elim x u) (lPoly j))
    {f_det : (Fin nX → ℝ) → (Fin nU → ℝ) → (Fin nX → ℝ)}
    {fPoly : Fin nX → MvPolynomial (Fin nX ⊕ Fin nU) ℝ}
    (hf : ∀ r x u, f_det x u r = MvPolynomial.eval (Sum.elim x u) (fPoly r))
    {ψ_Z : (Fin nX → ℝ) → (Fin nZ → ℝ)}
    {ψPoly : Fin nZ → MvPolynomial (Fin nX) ℝ}
    (hψ : ∀ k x, ψ_Z x k = MvPolynomial.eval x (ψPoly k))
    {A_Z : Matrix (Fin nZ) (Fin nZ) ℝ} {B_Z : Matrix (Fin nZ) (Fin nU) ℝ}
    {H_Z : Matrix I (Fin nZ) ℝ} {h_Z : I → ℝ}
    {lam : I → J → MvPolynomial (Fin nX ⊕ Fin nU) ℝ}
    (hsos : UnliftedSOSCond lPoly fPoly ψPoly A_Z B_Z H_Z h_Z lam) :
    UnliftedMultiplierCond l f_det ψ_Z A_Z B_Z H_Z h_Z lam where
  lam_nonneg := fun i j x u ↦ MvPolynomial.isSumSq_eval_nonneg (hsos.lam_sos i j) (Sum.elim x u)
  cert_nonneg := fun i x u ↦ by
    rw [← eval_unliftedResidualPoly hl hf hψ A_Z B_Z H_Z h_Z lam i x u]
    exact MvPolynomial.isSumSq_eval_nonneg (hsos.res_sos i) (Sum.elim x u)

/-- Soundness of the canonical SOS relaxation (`UnliftedSOSCond`, line 337): if every `λ_{i, j}` and
every residual polynomial in (8b) satisfies `IsSumSq`, then `LifSys_X ≼_{ψ_Z⁻¹} LifSys_Z`. -/
theorem refinesWith_preimage_of_sos_cond
    {l : J → (Fin nX → ℝ) → (Fin nU → ℝ) → ℝ}
    (hXU : ∀ x ∈ X, ∀ u ∈ U, ∀ j : J, 0 ≤ l j x u)
    {lPoly : J → MvPolynomial (Fin nX ⊕ Fin nU) ℝ}
    (hl : ∀ j x u, l j x u = MvPolynomial.eval (Sum.elim x u) (lPoly j))
    (f_det : (Fin nX → ℝ) → (Fin nU → ℝ) → (Fin nX → ℝ))
    {fPoly : Fin nX → MvPolynomial (Fin nX ⊕ Fin nU) ℝ}
    (hf : ∀ r x u, f_det x u r = MvPolynomial.eval (Sum.elim x u) (fPoly r))
    (ψ_Z : (Fin nX → ℝ) → (Fin nZ → ℝ))
    {ψPoly : Fin nZ → MvPolynomial (Fin nX) ℝ}
    (hψ : ∀ k x, ψ_Z x k = MvPolynomial.eval x (ψPoly k))
    (A_Z : Matrix (Fin nZ) (Fin nZ) ℝ) (B_Z : Matrix (Fin nZ) (Fin nU) ℝ)
    (C_Z : Matrix (Fin nX) (Fin nZ) ℝ)
    (H_Z : Matrix I (Fin nZ) ℝ) (h_Z : I → ℝ)
    (hleft : ∀ x : Fin nX → ℝ, C_Z *ᵥ ψ_Z x = x)
    {lam : I → J → MvPolynomial (Fin nX ⊕ Fin nU) ℝ}
    (hsos : UnliftedSOSCond lPoly fPoly ψPoly A_Z B_Z H_Z h_Z lam) :
    let sys := System.ofSingleValued X U f_det
    let lsysZ := LiftedSystem.ofAffine X U ψ_Z A_Z B_Z C_Z (H_Z.halfspacePolyhedron h_Z) hleft
    sys.toLiftedSystem.RefinesWith lsysZ (preimageRefinement lsysZ.ψ) :=
  refinesWith_preimage_of_unliftedMultiplierCond hXU f_det ψ_Z A_Z B_Z C_Z H_Z h_Z hleft
    (hsos.to_multiplierCond hl hf hψ)

/-- Bounded-degree SOS relaxation of (8a)–(8b) at half-degree `d` via canonical
`Optimization.SumOfSquares.IsBoundedDegreeSOS`. -/
structure UnliftedBoundedSOSCond (d : ℕ)
    (lPoly : J → MvPolynomial (Fin nX ⊕ Fin nU) ℝ)
    (fPoly : Fin nX → MvPolynomial (Fin nX ⊕ Fin nU) ℝ)
    (ψPoly : Fin nZ → MvPolynomial (Fin nX) ℝ)
    (A_Z : Matrix (Fin nZ) (Fin nZ) ℝ) (B_Z : Matrix (Fin nZ) (Fin nU) ℝ)
    (H_Z : Matrix I (Fin nZ) ℝ) (h_Z : I → ℝ)
    (lam : I → J → MvPolynomial (Fin nX ⊕ Fin nU) ℝ) : Prop where
  /-- Each polynomial multiplier `λ_{i, j}` is SOS of half-degree at most `d`. -/
  lam_bdSos : ∀ (i : I) (j : J), Optimization.SumOfSquares.IsBoundedDegreeSOS d (lam i j)
  /-- Each residual certificate polynomial in (8b) is SOS of half-degree at most `d`. -/
  res_bdSos : ∀ i : I, Optimization.SumOfSquares.IsBoundedDegreeSOS d
    (unliftedResidualPoly lPoly fPoly ψPoly A_Z B_Z H_Z h_Z lam i)

/-- Every bounded-degree SOS certificate is an `UnliftedSOSCond`. -/
theorem UnliftedBoundedSOSCond.to_sosCond {d : ℕ}
    {lPoly : J → MvPolynomial (Fin nX ⊕ Fin nU) ℝ}
    {fPoly : Fin nX → MvPolynomial (Fin nX ⊕ Fin nU) ℝ}
    {ψPoly : Fin nZ → MvPolynomial (Fin nX) ℝ}
    {A_Z : Matrix (Fin nZ) (Fin nZ) ℝ} {B_Z : Matrix (Fin nZ) (Fin nU) ℝ}
    {H_Z : Matrix I (Fin nZ) ℝ} {h_Z : I → ℝ}
    {lam : I → J → MvPolynomial (Fin nX ⊕ Fin nU) ℝ}
    (hbd : UnliftedBoundedSOSCond d lPoly fPoly ψPoly A_Z B_Z H_Z h_Z lam) :
    UnliftedSOSCond lPoly fPoly ψPoly A_Z B_Z H_Z h_Z lam where
  lam_sos := fun i j ↦ (hbd.lam_bdSos i j).isSumSq
  res_sos := fun i ↦ (hbd.res_bdSos i).isSumSq

/-- Gram-matrix semidefinite program (SDP / LMI) relaxation of (8a)–(8b) at half-degree `d`
(Section 4.1, lines 337–338), using canonical `Optimization.SumOfSquares.BoundedDegreeIndex` and
`Optimization.SumOfSquares.gramPoly`. -/
def UnliftedSDPCond (d : ℕ)
    (lPoly : J → MvPolynomial (Fin nX ⊕ Fin nU) ℝ)
    (fPoly : Fin nX → MvPolynomial (Fin nX ⊕ Fin nU) ℝ)
    (ψPoly : Fin nZ → MvPolynomial (Fin nX) ℝ)
    (A_Z : Matrix (Fin nZ) (Fin nZ) ℝ) (B_Z : Matrix (Fin nZ) (Fin nU) ℝ)
    (H_Z : Matrix I (Fin nZ) ℝ) (h_Z : I → ℝ)
    (lam : I → J → MvPolynomial (Fin nX ⊕ Fin nU) ℝ) : Prop :=
  ∃ (Q_lam : I → J → Matrix
      (Optimization.SumOfSquares.BoundedDegreeIndex (Fin nX ⊕ Fin nU) d)
      (Optimization.SumOfSquares.BoundedDegreeIndex (Fin nX ⊕ Fin nU) d) ℝ)
    (Q_res : I → Matrix
      (Optimization.SumOfSquares.BoundedDegreeIndex (Fin nX ⊕ Fin nU) d)
      (Optimization.SumOfSquares.BoundedDegreeIndex (Fin nX ⊕ Fin nU) d) ℝ),
    (∀ i j, (Q_lam i j).PosSemidef ∧
      Optimization.SumOfSquares.gramPoly (Q_lam i j) = lam i j) ∧
    (∀ i, (Q_res i).PosSemidef ∧
      Optimization.SumOfSquares.gramPoly (Q_res i) =
        unliftedResidualPoly lPoly fPoly ψPoly A_Z B_Z H_Z h_Z lam i)

/-- Exact SDP equivalence (Section 4.1, lines 337–338): bounded-degree SOS feasibility of
(8a)–(8b) at half-degree `d` is equivalent to the positive-semidefinite Gram-matrix LMI
feasibility problem `UnliftedSDPCond d`. -/
theorem unliftedBoundedSOSCond_iff_unliftedSDPCond (d : ℕ)
    (lPoly : J → MvPolynomial (Fin nX ⊕ Fin nU) ℝ)
    (fPoly : Fin nX → MvPolynomial (Fin nX ⊕ Fin nU) ℝ)
    (ψPoly : Fin nZ → MvPolynomial (Fin nX) ℝ)
    (A_Z : Matrix (Fin nZ) (Fin nZ) ℝ) (B_Z : Matrix (Fin nZ) (Fin nU) ℝ)
    (H_Z : Matrix I (Fin nZ) ℝ) (h_Z : I → ℝ)
    (lam : I → J → MvPolynomial (Fin nX ⊕ Fin nU) ℝ) :
    UnliftedBoundedSOSCond d lPoly fPoly ψPoly A_Z B_Z H_Z h_Z lam ↔
      UnliftedSDPCond d lPoly fPoly ψPoly A_Z B_Z H_Z h_Z lam := by
  classical
  constructor
  · intro hbd
    have hQ_lam : ∀ i j, ∃ Q,
        Q.PosSemidef ∧ Optimization.SumOfSquares.gramPoly Q = lam i j :=
      fun i j ↦ Optimization.SumOfSquares.isBoundedDegreeSOS_iff_exists_posSemidef.mp
        (hbd.lam_bdSos i j)
    have hQ_res : ∀ i, ∃ Q,
        Q.PosSemidef ∧ Optimization.SumOfSquares.gramPoly Q =
          unliftedResidualPoly lPoly fPoly ψPoly A_Z B_Z H_Z h_Z lam i :=
      fun i ↦ Optimization.SumOfSquares.isBoundedDegreeSOS_iff_exists_posSemidef.mp
        (hbd.res_bdSos i)
    choose Q_lam hlam using hQ_lam
    choose Q_res hres using hQ_res
    exact ⟨Q_lam, Q_res, hlam, hres⟩
  · rintro ⟨Q_lam, Q_res, hlam, hres⟩
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · exact Optimization.SumOfSquares.isBoundedDegreeSOS_iff_exists_posSemidef.mpr
        ⟨Q_lam i j, hlam i j⟩
    · exact Optimization.SumOfSquares.isBoundedDegreeSOS_iff_exists_posSemidef.mpr
        ⟨Q_res i, hres i⟩

/-- Soundness of the Gram-matrix SDP relaxation (`UnliftedSDPCond`): any feasible solution of the
SDP yields `LifSys_X ≼_{ψ_Z⁻¹} LifSys_Z`. -/
theorem refinesWith_preimage_of_sdp_cond (d : ℕ)
    {l : J → (Fin nX → ℝ) → (Fin nU → ℝ) → ℝ}
    (hXU : ∀ x ∈ X, ∀ u ∈ U, ∀ j : J, 0 ≤ l j x u)
    {lPoly : J → MvPolynomial (Fin nX ⊕ Fin nU) ℝ}
    (hl : ∀ j x u, l j x u = MvPolynomial.eval (Sum.elim x u) (lPoly j))
    (f_det : (Fin nX → ℝ) → (Fin nU → ℝ) → (Fin nX → ℝ))
    {fPoly : Fin nX → MvPolynomial (Fin nX ⊕ Fin nU) ℝ}
    (hf : ∀ r x u, f_det x u r = MvPolynomial.eval (Sum.elim x u) (fPoly r))
    (ψ_Z : (Fin nX → ℝ) → (Fin nZ → ℝ))
    {ψPoly : Fin nZ → MvPolynomial (Fin nX) ℝ}
    (hψ : ∀ k x, ψ_Z x k = MvPolynomial.eval x (ψPoly k))
    (A_Z : Matrix (Fin nZ) (Fin nZ) ℝ) (B_Z : Matrix (Fin nZ) (Fin nU) ℝ)
    (C_Z : Matrix (Fin nX) (Fin nZ) ℝ)
    (H_Z : Matrix I (Fin nZ) ℝ) (h_Z : I → ℝ)
    (hleft : ∀ x : Fin nX → ℝ, C_Z *ᵥ ψ_Z x = x)
    {lam : I → J → MvPolynomial (Fin nX ⊕ Fin nU) ℝ}
    (hsdp : UnliftedSDPCond d lPoly fPoly ψPoly A_Z B_Z H_Z h_Z lam) :
    let sys := System.ofSingleValued X U f_det
    let lsysZ := LiftedSystem.ofAffine X U ψ_Z A_Z B_Z C_Z (H_Z.halfspacePolyhedron h_Z) hleft
    sys.toLiftedSystem.RefinesWith lsysZ (preimageRefinement lsysZ.ψ) :=
  refinesWith_preimage_of_sos_cond hXU hl f_det hf ψ_Z hψ A_Z B_Z C_Z H_Z h_Z hleft
    ((unliftedBoundedSOSCond_iff_unliftedSDPCond d lPoly fPoly ψPoly
      A_Z B_Z H_Z h_Z lam).mpr hsdp).to_sosCond

/-- The `ℓ₁` nondeterminism objective `∑_{i ∈ I} |h_{Z, i}|` of optimization problem (9)
(`arxiv_v2.tex:341`). -/
def unliftedOptObjective [Fintype I] (h_Z : I → ℝ) : ℝ :=
  ∑ i : I, |h_Z i|

@[simp, grind =]
theorem unliftedOptObjective_def [Fintype I] (h_Z : I → ℝ) :
    unliftedOptObjective h_Z = ∑ i : I, |h_Z i| := rfl

/-- The objective `∑_{i ∈ I} |h_{Z, i}|` of (9) is always nonnegative. -/
theorem unliftedOptObjective_nonneg [Fintype I] (h_Z : I → ℝ) :
    0 ≤ unliftedOptObjective h_Z :=
  Finset.sum_nonneg fun i _ ↦ abs_nonneg (h_Z i)

/-- Convexity of the `ℓ₁` objective `h_Z ↦ ∑_{i ∈ I} |h_{Z, i}|` in optimization problem (9)
(Section 4.1, line 343). -/
theorem convexOn_unliftedOptObjective [Fintype I] :
    ConvexOn ℝ (Set.univ : Set (I → ℝ)) unliftedOptObjective := by
  refine ⟨convex_univ, fun h₁ _ h₂ _ a b ha hb _ ↦ ?_⟩
  simp only [unliftedOptObjective_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc
    |a * h₁ i + b * h₂ i| ≤ |a * h₁ i| + |b * h₂ i| := abs_add_le _ _
    _ = a * |h₁ i| + b * |h₂ i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- Affine combination property of `unliftedResidualPoly` in `(A_Z, B_Z, h_Z, lam)`: for
`a + b = 1`, `unliftedResidualPoly` commutes with affine combinations. -/
private lemma unliftedResidualPoly_affine
    (lPoly : J → MvPolynomial (Fin nX ⊕ Fin nU) ℝ)
    (fPoly : Fin nX → MvPolynomial (Fin nX ⊕ Fin nU) ℝ)
    (ψPoly : Fin nZ → MvPolynomial (Fin nX) ℝ)
    (H_Z : Matrix I (Fin nZ) ℝ)
    (A₁ A₂ : Matrix (Fin nZ) (Fin nZ) ℝ) (B₁ B₂ : Matrix (Fin nZ) (Fin nU) ℝ)
    (h₁ h₂ : I → ℝ) (lam₁ lam₂ : I → J → MvPolynomial (Fin nX ⊕ Fin nU) ℝ)
    {a b : ℝ} (hab : a + b = 1) (i : I) :
    unliftedResidualPoly lPoly fPoly ψPoly
        (a • A₁ + b • A₂) (a • B₁ + b • B₂) H_Z (a • h₁ + b • h₂) (a • lam₁ + b • lam₂) i =
      a • unliftedResidualPoly lPoly fPoly ψPoly A₁ B₁ H_Z h₁ lam₁ i +
        b • unliftedResidualPoly lPoly fPoly ψPoly A₂ B₂ H_Z h₂ lam₂ i := by
  have hC1 : MvPolynomial.C a + MvPolynomial.C b =
      (1 : MvPolynomial (Fin nX ⊕ Fin nU) ℝ) := by
    rw [← map_add, hab, map_one]
  have hsplit : ∀ P : MvPolynomial (Fin nX ⊕ Fin nU) ℝ,
      P = MvPolynomial.C a * P + MvPolynomial.C b * P := fun P ↦ by
    calc P = (MvPolynomial.C a + MvPolynomial.C b) * P := by rw [hC1, one_mul]
      _ = MvPolynomial.C a * P + MvPolynomial.C b * P := add_mul _ _ _
  simp only [unliftedResidualPoly, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.add_apply, Matrix.smul_apply, map_add, map_mul, MvPolynomial.smul_eq_C_mul]
  have hsum_A : ∀ k : Fin nZ,
      (∑ r : Fin nZ, (MvPolynomial.C a * MvPolynomial.C (A₁ k r) +
          MvPolynomial.C b * MvPolynomial.C (A₂ k r)) *
          MvPolynomial.rename (Sum.inl : Fin nX → Fin nX ⊕ Fin nU) (ψPoly r)) =
        MvPolynomial.C a * (∑ r : Fin nZ, MvPolynomial.C (A₁ k r) *
            MvPolynomial.rename Sum.inl (ψPoly r)) +
        MvPolynomial.C b * (∑ r : Fin nZ, MvPolynomial.C (A₂ k r) *
            MvPolynomial.rename Sum.inl (ψPoly r)) := by
    intro k
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  have hsum_B : ∀ k : Fin nZ,
      (∑ s : Fin nU, (MvPolynomial.C a * MvPolynomial.C (B₁ k s) +
          MvPolynomial.C b * MvPolynomial.C (B₂ k s)) *
          MvPolynomial.X (Sum.inr s : Fin nX ⊕ Fin nU)) =
        MvPolynomial.C a * (∑ s : Fin nU, MvPolynomial.C (B₁ k s) *
            MvPolynomial.X (Sum.inr s)) +
        MvPolynomial.C b * (∑ s : Fin nU, MvPolynomial.C (B₂ k s) *
            MvPolynomial.X (Sum.inr s)) := by
    intro k
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  have hsum_k :
      (∑ k : Fin nZ, MvPolynomial.C (H_Z i k) *
          (MvPolynomial.eval₂ MvPolynomial.C fPoly (ψPoly k) -
            ∑ r : Fin nZ, (MvPolynomial.C a * MvPolynomial.C (A₁ k r) +
              MvPolynomial.C b * MvPolynomial.C (A₂ k r)) *
              MvPolynomial.rename Sum.inl (ψPoly r) -
            ∑ s : Fin nU, (MvPolynomial.C a * MvPolynomial.C (B₁ k s) +
              MvPolynomial.C b * MvPolynomial.C (B₂ k s)) *
              MvPolynomial.X (Sum.inr s))) =
        MvPolynomial.C a * (∑ k : Fin nZ, MvPolynomial.C (H_Z i k) *
            (MvPolynomial.eval₂ MvPolynomial.C fPoly (ψPoly k) -
              ∑ r : Fin nZ, MvPolynomial.C (A₁ k r) * MvPolynomial.rename Sum.inl (ψPoly r) -
              ∑ s : Fin nU, MvPolynomial.C (B₁ k s) * MvPolynomial.X (Sum.inr s))) +
        MvPolynomial.C b * (∑ k : Fin nZ, MvPolynomial.C (H_Z i k) *
            (MvPolynomial.eval₂ MvPolynomial.C fPoly (ψPoly k) -
              ∑ r : Fin nZ, MvPolynomial.C (A₂ k r) * MvPolynomial.rename Sum.inl (ψPoly r) -
              ∑ s : Fin nU, MvPolynomial.C (B₂ k s) * MvPolynomial.X (Sum.inr s))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hsum_A k, hsum_B k]
    conv_lhs => rw [hsplit (MvPolynomial.eval₂ MvPolynomial.C fPoly (ψPoly k))]
    ring
  have hsum_j :
      (∑ j : J, (MvPolynomial.C a * lam₁ i j + MvPolynomial.C b * lam₂ i j) * lPoly j) =
        MvPolynomial.C a * (∑ j : J, lam₁ i j * lPoly j) +
        MvPolynomial.C b * (∑ j : J, lam₂ i j * lPoly j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_k, hsum_j]
  ring

private lemma eval_smul_mvPoly {σ : Type*} (c : ℝ) (p : MvPolynomial σ ℝ) (v : σ → ℝ) :
    MvPolynomial.eval v (c • p) = c * MvPolynomial.eval v p := by
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]

/-- Convexity of the multiplier feasible set of (8a)–(8b) in the decision tuple
`(A_Z, B_Z, h_Z, λ)` (Section 4.1, line 343). -/
theorem convex_unliftedMultiplierFeasible
    (l : J → (Fin nX → ℝ) → (Fin nU → ℝ) → ℝ)
    (f_det : (Fin nX → ℝ) → (Fin nU → ℝ) → (Fin nX → ℝ))
    (ψ_Z : (Fin nX → ℝ) → (Fin nZ → ℝ))
    (H_Z : Matrix I (Fin nZ) ℝ) :
    Convex ℝ
      {p : Matrix (Fin nZ) (Fin nZ) ℝ × Matrix (Fin nZ) (Fin nU) ℝ ×
          (I → ℝ) × (I → J → MvPolynomial (Fin nX ⊕ Fin nU) ℝ) |
        UnliftedMultiplierCond l f_det ψ_Z p.1 p.2.1 H_Z p.2.2.1 p.2.2.2} := by
  rintro ⟨A₁, B₁, h₁, lam₁⟩ hp₁ ⟨A₂, B₂, h₂, lam₂⟩ hp₂ a b ha hb hab
  refine ⟨fun i j x u ↦ ?_, fun i x u ↦ ?_⟩
  · have hval :
        MvPolynomial.eval (Sum.elim x u) (a • lam₁ i j + b • lam₂ i j) =
          a * MvPolynomial.eval (Sum.elim x u) (lam₁ i j) +
            b * MvPolynomial.eval (Sum.elim x u) (lam₂ i j) := by
      simp only [map_add, eval_smul_mvPoly]
    change 0 ≤ MvPolynomial.eval (Sum.elim x u) (a • lam₁ i j + b • lam₂ i j)
    rw [hval]
    exact add_nonneg (mul_nonneg ha (hp₁.lam_nonneg i j x u))
      (mul_nonneg hb (hp₂.lam_nonneg i j x u))
  · have hc₁ := hp₁.cert_nonneg i x u
    have hc₂ := hp₂.cert_nonneg i x u
    have heval :
        ((a • h₁ + b • h₂) i -
            (H_Z *ᵥ (ψ_Z (f_det x u) - (a • A₁ + b • A₂) *ᵥ ψ_Z x -
              (a • B₁ + b • B₂) *ᵥ u)) i -
            ∑ j : J, MvPolynomial.eval (Sum.elim x u) (a • lam₁ i j + b • lam₂ i j) * l j x u) =
          a * (h₁ i - (H_Z *ᵥ (ψ_Z (f_det x u) - A₁ *ᵥ ψ_Z x - B₁ *ᵥ u)) i -
            ∑ j : J, MvPolynomial.eval (Sum.elim x u) (lam₁ i j) * l j x u) +
          b * (h₂ i - (H_Z *ᵥ (ψ_Z (f_det x u) - A₂ *ᵥ ψ_Z x - B₂ *ᵥ u)) i -
            ∑ j : J, MvPolynomial.eval (Sum.elim x u) (lam₂ i j) * l j x u) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mulVec, smul_mulVec,
        map_add, eval_smul_mvPoly, mulVec_sub, mulVec_add, mulVec_smul]
      have hH_comb :
          (H_Z *ᵥ ψ_Z (f_det x u)) i =
            a * (H_Z *ᵥ ψ_Z (f_det x u)) i + b * (H_Z *ᵥ ψ_Z (f_det x u)) i := by
        rw [← add_mul, hab, one_mul]
      have hsum_j :
          (∑ j : J, (a * MvPolynomial.eval (Sum.elim x u) (lam₁ i j) +
              b * MvPolynomial.eval (Sum.elim x u) (lam₂ i j)) * l j x u) =
            a * (∑ j : J, MvPolynomial.eval (Sum.elim x u) (lam₁ i j) * l j x u) +
            b * (∑ j : J, MvPolynomial.eval (Sum.elim x u) (lam₂ i j) * l j x u) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum_j]
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      conv_lhs => rw [hH_comb]
      ring
    change 0 ≤ (a • h₁ + b • h₂) i -
      (H_Z *ᵥ (ψ_Z (f_det x u) - (a • A₁ + b • A₂) *ᵥ ψ_Z x - (a • B₁ + b • B₂) *ᵥ u)) i -
      ∑ j : J, MvPolynomial.eval (Sum.elim x u) (a • lam₁ i j + b • lam₂ i j) * l j x u
    rw [heval]
    exact add_nonneg (mul_nonneg ha hc₁) (mul_nonneg hb hc₂)

/-- Convexity of the SOS-relaxed feasible set of (9) in the decision tuple `(A_Z, B_Z, h_Z, λ)`
(Section 4.1, line 343), using `Optimization.SumOfSquares.convex_setOf_isSumSq`. -/
theorem convex_unliftedSOSFeasible
    (lPoly : J → MvPolynomial (Fin nX ⊕ Fin nU) ℝ)
    (fPoly : Fin nX → MvPolynomial (Fin nX ⊕ Fin nU) ℝ)
    (ψPoly : Fin nZ → MvPolynomial (Fin nX) ℝ)
    (H_Z : Matrix I (Fin nZ) ℝ) :
    Convex ℝ
      {p : Matrix (Fin nZ) (Fin nZ) ℝ × Matrix (Fin nZ) (Fin nU) ℝ ×
          (I → ℝ) × (I → J → MvPolynomial (Fin nX ⊕ Fin nU) ℝ) |
        UnliftedSOSCond lPoly fPoly ψPoly p.1 p.2.1 H_Z p.2.2.1 p.2.2.2} := by
  rintro ⟨A₁, B₁, h₁, lam₁⟩ hp₁ ⟨A₂, B₂, h₂, lam₂⟩ hp₂ a b ha hb hab
  have hconv := Optimization.SumOfSquares.convex_setOf_isSumSq (Fin nX ⊕ Fin nU)
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · exact hconv (hp₁.lam_sos i j) (hp₂.lam_sos i j) ha hb hab
  · change IsSumSq (unliftedResidualPoly lPoly fPoly ψPoly
      (a • A₁ + b • A₂) (a • B₁ + b • B₂) H_Z (a • h₁ + b • h₂) (a • lam₁ + b • lam₂) i)
    rw [unliftedResidualPoly_affine lPoly fPoly ψPoly H_Z A₁ A₂ B₁ B₂ h₁ h₂ lam₁ lam₂ hab i]
    exact hconv (hp₁.res_sos i) (hp₂.res_sos i) ha hb hab

/-- Convexity of the bounded-degree SOS feasible set of (9) in `(A_Z, B_Z, h_Z, λ)` using
`Optimization.SumOfSquares.convex_setOf_isBoundedDegreeSOS`. -/
theorem convex_unliftedBoundedSOSFeasible (d : ℕ)
    (lPoly : J → MvPolynomial (Fin nX ⊕ Fin nU) ℝ)
    (fPoly : Fin nX → MvPolynomial (Fin nX ⊕ Fin nU) ℝ)
    (ψPoly : Fin nZ → MvPolynomial (Fin nX) ℝ)
    (H_Z : Matrix I (Fin nZ) ℝ) :
    Convex ℝ
      {p : Matrix (Fin nZ) (Fin nZ) ℝ × Matrix (Fin nZ) (Fin nU) ℝ ×
          (I → ℝ) × (I → J → MvPolynomial (Fin nX ⊕ Fin nU) ℝ) |
        UnliftedBoundedSOSCond d lPoly fPoly ψPoly p.1 p.2.1 H_Z p.2.2.1 p.2.2.2} := by
  rintro ⟨A₁, B₁, h₁, lam₁⟩ hp₁ ⟨A₂, B₂, h₂, lam₂⟩ hp₂ a b ha hb hab
  have hconv := Optimization.SumOfSquares.convex_setOf_isBoundedDegreeSOS (Fin nX ⊕ Fin nU) d
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · exact hconv (hp₁.lam_bdSos i j) (hp₂.lam_bdSos i j) ha hb hab
  · change Optimization.SumOfSquares.IsBoundedDegreeSOS d
      (unliftedResidualPoly lPoly fPoly ψPoly
        (a • A₁ + b • A₂) (a • B₁ + b • B₂) H_Z (a • h₁ + b • h₂) (a • lam₁ + b • lam₂) i)
    rw [unliftedResidualPoly_affine lPoly fPoly ψPoly H_Z A₁ A₂ B₁ B₂ h₁ h₂ lam₁ lam₂ hab i]
    exact hconv (hp₁.res_bdSos i) (hp₂.res_bdSos i) ha hb hab

/-- A decision tuple `(A_Z, B_Z, h_Z, λ)` (with polynomial multipliers `λ_{i, j}`) is an optimal
solution to co-optimization problem (9) if it satisfies
(8a)–(8b) and minimizes `∑_{i ∈ I} |h_{Z, i}|` among all feasible polynomial-multiplier tuples. -/
structure IsUnliftedOptSolution [Fintype I]
    (l : J → (Fin nX → ℝ) → (Fin nU → ℝ) → ℝ)
    (f_det : (Fin nX → ℝ) → (Fin nU → ℝ) → (Fin nX → ℝ))
    (ψ_Z : (Fin nX → ℝ) → (Fin nZ → ℝ))
    (H_Z : Matrix I (Fin nZ) ℝ)
    (A_Z : Matrix (Fin nZ) (Fin nZ) ℝ) (B_Z : Matrix (Fin nZ) (Fin nU) ℝ)
    (h_Z : I → ℝ) (lam : I → J → MvPolynomial (Fin nX ⊕ Fin nU) ℝ) : Prop where
  /-- Feasibility with respect to constraints (8a)–(8b). -/
  feasible : UnliftedMultiplierCond l f_det ψ_Z A_Z B_Z H_Z h_Z lam
  /-- Global optimality for the objective `∑_{i ∈ I} |h_{Z, i}|`. -/
  minimal : ∀ (A' : Matrix (Fin nZ) (Fin nZ) ℝ) (B' : Matrix (Fin nZ) (Fin nU) ℝ)
    (h' : I → ℝ) (lam' : I → J → MvPolynomial (Fin nX ⊕ Fin nU) ℝ),
    UnliftedMultiplierCond l f_det ψ_Z A' B' H_Z h' lam' →
      unliftedOptObjective h_Z ≤ unliftedOptObjective h'

/-- Any solution `(A_Z, B_Z, h_Z, λ)` to optimization problem (9)
yields an affine lifted dynamics `f_Z` such that `LifSys_X ≼ LifSys_Z`. -/
theorem refines_of_isUnliftedOptSolution [Fintype I]
    {l : J → (Fin nX → ℝ) → (Fin nU → ℝ) → ℝ}
    (hXU : ∀ x ∈ X, ∀ u ∈ U, ∀ j : J, 0 ≤ l j x u)
    (f_det : (Fin nX → ℝ) → (Fin nU → ℝ) → (Fin nX → ℝ))
    (ψ_Z : (Fin nX → ℝ) → (Fin nZ → ℝ))
    (C_Z : Matrix (Fin nX) (Fin nZ) ℝ)
    (H_Z : Matrix I (Fin nZ) ℝ)
    (hleft : ∀ x : Fin nX → ℝ, C_Z *ᵥ ψ_Z x = x)
    {A_Z : Matrix (Fin nZ) (Fin nZ) ℝ} {B_Z : Matrix (Fin nZ) (Fin nU) ℝ}
    {h_Z : I → ℝ} {lam : I → J → MvPolynomial (Fin nX ⊕ Fin nU) ℝ}
    (hopt : IsUnliftedOptSolution l f_det ψ_Z H_Z A_Z B_Z h_Z lam) :
    (System.ofSingleValued X U f_det).toLiftedSystem.Refines
      (LiftedSystem.ofAffine X U ψ_Z A_Z B_Z C_Z (H_Z.halfspacePolyhedron h_Z) hleft) :=
  refines_of_unliftedMultiplierCond hXU f_det ψ_Z A_Z B_Z C_Z H_Z h_Z hleft hopt.feasible

end UnliftedVerification

/-! ### Remark 2: Piecewise Affine Lifted Systems and Hybridization -/

section PiecewiseAffineAndHybridization

variable {nX nU nY : ℕ} {K : Type*}
variable {X : Set (Fin nX → ℝ)} {U : Set (Fin nU → ℝ)}

/-- A piecewise affine lifted system (Remark 2, lines 419–425) with dynamics
`f(y, u) = A_{σ(C y)} y + B_{σ(C y)} u ⊕ W_{σ(C y)}` and output map `g(y) = C y`, where
`σ : ℝ^{n_X} → K` assigns a mode index to each output state `x ∈ X`. -/
def LiftedSystem.ofPiecewiseAffine
    (X : Set (Fin nX → ℝ)) (U : Set (Fin nU → ℝ))
    (ψ : (Fin nX → ℝ) → (Fin nY → ℝ))
    (σ : (Fin nX → ℝ) → K)
    (A : K → Matrix (Fin nY) (Fin nY) ℝ)
    (B : K → Matrix (Fin nY) (Fin nU) ℝ)
    (C : Matrix (Fin nX) (Fin nY) ℝ)
    (W : K → Set (Fin nY → ℝ))
    (hleft : ∀ x : Fin nX → ℝ, C *ᵥ ψ x = x) :
    LiftedSystem X U nY where
  ψ := ψ
  f := fun y u ↦ {A (σ (C *ᵥ y)) *ᵥ y + B (σ (C *ᵥ y)) *ᵥ u} + W (σ (C *ᵥ y))
  g := fun y ↦ C *ᵥ y
  left_inv := hleft

/-- The partition cell `X_k = {x ∈ X | σ(x) = k}` induced by a mode map `σ : ℝ^{n_X} → K`. -/
def modeCell (X : Set (Fin nX → ℝ)) (σ : (Fin nX → ℝ) → K) (k : K) :
    Set (Fin nX → ℝ) :=
  {x ∈ X | σ x = k}

@[simp, grind =]
theorem mem_modeCell_iff {σ : (Fin nX → ℝ) → K} {k : K} {x : Fin nX → ℝ} :
    x ∈ modeCell X σ k ↔ x ∈ X ∧ σ x = k := Iff.rfl

/-- The cells `{X_k}_{k ∈ K}` cover `X`. -/
theorem iUnion_modeCell (X : Set (Fin nX → ℝ)) (σ : (Fin nX → ℝ) → K) :
    (⋃ k : K, modeCell X σ k) = X := by
  ext x
  simp

/-- Distinct cells `X_k` and `X_l` (`k ≠ l`) are disjoint, so `{X_k}` partitions `X`. -/
theorem pairwise_disjoint_modeCell (X : Set (Fin nX → ℝ)) (σ : (Fin nX → ℝ) → K) :
    Pairwise (Disjoint on modeCell X σ) := by
  intro k l hkl
  dsimp [Function.onFun]
  rw [Set.disjoint_left]
  intro x hxk hxl
  exact hkl (hxk.2.symm.trans hxl.2)

/-- Hybridization condition (Girard and Martin, 2011, Def. 3.2; Remark 2, lines 421–424):
for each cell `X_k` (`k ∈ K`) and all `(x, u) ∈ X_k × U`,
`f_det(x, u) ∈ A_k x + B_k u ⊕ W_k`. -/
def IsHybridization
    (X : Set (Fin nX → ℝ)) (U : Set (Fin nU → ℝ))
    (f_det : (Fin nX → ℝ) → (Fin nU → ℝ) → (Fin nX → ℝ))
    (σ : (Fin nX → ℝ) → K)
    (A : K → Matrix (Fin nX) (Fin nX) ℝ)
    (B : K → Matrix (Fin nX) (Fin nU) ℝ)
    (W : K → Set (Fin nX → ℝ)) : Prop :=
  ∀ (k : K), ∀ x ∈ modeCell X σ k, ∀ u ∈ U,
    f_det x u ∈ ({A k *ᵥ x + B k *ᵥ u} : Set (Fin nX → ℝ)) + W k

/-- Remark 2 (lines 421–425): for a piecewise affine unlifted system (`ψ = id`, `C = I_{n_X}`)
simulating a deterministic unlifted system `f_det`, condition (6a)
reduces to `IsHybridization`. -/
theorem piecewiseAffine_unlifted_dyn_iff_isHybridization
    (f_det : (Fin nX → ℝ) → (Fin nU → ℝ) → (Fin nX → ℝ))
    (σ : (Fin nX → ℝ) → K)
    (A : K → Matrix (Fin nX) (Fin nX) ℝ)
    (B : K → Matrix (Fin nX) (Fin nU) ℝ)
    (W : K → Set (Fin nX → ℝ)) :
    let sys := System.ofSingleValued X U f_det
    let lsysPWA := LiftedSystem.ofPiecewiseAffine X U id σ A B (1 : Matrix (Fin nX) (Fin nX) ℝ) W
      (fun x ↦ by simp)
    (∀ x ∈ X, ∀ u ∈ U, lsysPWA.ψ '' sys.f x u ⊆ lsysPWA.f (lsysPWA.ψ x) u) ↔
      IsHybridization X U f_det σ A B W := by
  dsimp only [IsHybridization, LiftedSystem.ofPiecewiseAffine]
  constructor
  · intro h k x hx u hu
    rcases hx with ⟨hxX, hσx⟩
    have hsub := h x hxX u hu ⟨f_det x u, rfl, rfl⟩
    simpa [one_mulVec, hσx] using hsub
  · rintro h x hx u hu _ ⟨xPlus, rfl, rfl⟩
    have hmem := h (σ x) x ⟨hx, rfl⟩ u hu
    simpa [one_mulVec] using hmem

/-- Remark 2 full simulation corollary: whenever `IsHybridization X U f_det σ A B W` holds, the
deterministic system `sys = System.ofSingleValued X U f_det` refines the piecewise affine unlifted
system `lsysPWA` via `preimageRefinement id` (hence `sys.toLiftedSystem ≼ lsysPWA`). -/
theorem refinesWith_preimage_of_isHybridization
    (f_det : (Fin nX → ℝ) → (Fin nU → ℝ) → (Fin nX → ℝ))
    (σ : (Fin nX → ℝ) → K)
    (A : K → Matrix (Fin nX) (Fin nX) ℝ)
    (B : K → Matrix (Fin nX) (Fin nU) ℝ)
    (W : K → Set (Fin nX → ℝ))
    (hhyb : IsHybridization X U f_det σ A B W) :
    let sys := System.ofSingleValued X U f_det
    let lsysPWA := LiftedSystem.ofPiecewiseAffine X U id σ A B (1 : Matrix (Fin nX) (Fin nX) ℝ) W
      (fun x ↦ by simp)
    sys.toLiftedSystem.RefinesWith lsysPWA (preimageRefinement id) := by
  intro sys lsysPWA
  change sys.toLiftedSystem.RefinesWith lsysPWA (preimageRefinement lsysPWA.ψ)
  rw [System.toLiftedSystem_refinesWith_preimage_iff]
  exact ⟨(piecewiseAffine_unlifted_dyn_iff_isHybridization f_det σ A B W).mpr hhyb,
    System.unlifted_block_ofSingleValued X U f_det lsysPWA⟩

/-- Remark 2 simulation corollary: `IsHybridization` implies `sys.toLiftedSystem ≼ lsysPWA`. -/
theorem refines_of_isHybridization
    (f_det : (Fin nX → ℝ) → (Fin nU → ℝ) → (Fin nX → ℝ))
    (σ : (Fin nX → ℝ) → K)
    (A : K → Matrix (Fin nX) (Fin nX) ℝ)
    (B : K → Matrix (Fin nX) (Fin nU) ℝ)
    (W : K → Set (Fin nX → ℝ))
    (hhyb : IsHybridization X U f_det σ A B W) :
    let sys := System.ofSingleValued X U f_det
    let lsysPWA := LiftedSystem.ofPiecewiseAffine X U id σ A B (1 : Matrix (Fin nX) (Fin nX) ℝ) W
      (fun x ↦ by simp)
    sys.toLiftedSystem.Refines lsysPWA :=
  ⟨preimageRefinement id, refinesWith_preimage_of_isHybridization f_det σ A B W hhyb⟩

end PiecewiseAffineAndHybridization

end Papers.arxiv_2401_14909
