module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Regina S. Burachik, C. Yalçın Kaya, Walaa
   M. Moursi, "Infeasible and Critically Feasible Optimal Control", arXiv:2401.08176 (v1),
   https://arxiv.org/abs/2401.08176. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.TimeVarying
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Shared Function Spaces, Problem Formulations, and API Definitions

This module sets up the shared canonical spaces, state trace maps, constraint sets, and problem
predicates for Burachik, Kaya, and Moursi, *Infeasible and Critically Feasible Optimal Control*
(`arXiv:2401.08176v1`).

## Main declarations

- `Papers.arxiv_2401_08176.unitIoo`, `Papers.arxiv_2401_08176.ControlSpace`,
  `Papers.arxiv_2401_08176.StateSpace`: $L^2((0, 1); \mathbb{R}^m)$ and
  $W^{1,2}((0, 1); \mathbb{R}^n)$ spaces.
- `Papers.arxiv_2401_08176.stateContinuousRep`,
  `Papers.arxiv_2401_08176.stateEndpointPair`,
  `Papers.arxiv_2401_08176.stateEndpointPairL`,
  `Papers.arxiv_2401_08176.SolvesStateODE`: continuous Sobolev representatives, endpoint traces,
  and a.e. weak state ODE satisfaction.
- `Papers.arxiv_2401_08176.setA`, `Papers.arxiv_2401_08176.setB`,
  `Papers.arxiv_2401_08176.symmBox`, `Papers.arxiv_2401_08176.IsFeasible`,
  `Papers.arxiv_2401_08176.bestApproxObj`, `Papers.arxiv_2401_08176.IsBestApproxPair`,
  `Papers.arxiv_2401_08176.gapVector`, `Papers.arxiv_2401_08176.setD`,
  `Papers.arxiv_2401_08176.solSetPf`: the affine ODE constraint set $\mathcal{A}$, box constraint
  set $\mathcal{B}$, symmetric boxes $\mathcal{B}_a$, feasibility, best-approximation objective and
  pair predicate, gap vector, and constraint/solution sets $\mathcal{D}, S_f$ of Problem~(Pf).
- `Papers.arxiv_2401_08176.duhamelTerminalState`,
  `Papers.arxiv_2401_08176.inputCol`,
  `Papers.arxiv_2401_08176.IsComponentControllableOn`,
  `Papers.arxiv_2401_08176.IsAdjointSolution`,
  `Papers.arxiv_2401_08176.criticalBound`,
  `Papers.arxiv_2401_08176.IsCriticallyFeasible`,
  `Papers.arxiv_2401_08176.controlLInfNorm`: Duhamel terminal state, input columns $b_i(t)$,
  component-wise controllability, adjoint ODE solutions, critical bound $a_c$, critical
  feasibility, and $L^\infty$ control norm for Problem~(Pcf1).

## Source correspondence

Formalizes the definitions and problem formulations of Section 2, Section 3, and Section 4 of
`infeas_OC.tex` (lines 190–615):
- Eqs. (2), (3), (6): `SolvesStateODE`, `setA`.
- Eqs. (4), (5), (7): `setB`, `symmBox`.
- Eq. (9): `IsFeasible`.
- Eqs. (10), (12), (13): `bestApproxObj`, `IsBestApproxPair`, `gapVector`, `setD`, `solSetPf`.
- Eqs. (15), (24): `inputCol`, `IsAdjointSolution`, `IsComponentControllableOn`.
- Problems `(Pcf)` and `(Pcf1)` (lines 522–541): `criticalBound`, `IsCriticallyFeasible`,
  `controlLInfNorm`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Matrix

namespace Papers.arxiv_2401_08176

/-! ### 1. Function spaces, Sobolev representatives, and endpoint traces -/

section SpacesAndTraces

/-- Open unit time interval $(0, 1) \subseteq \mathbb{R}$. -/
abbrev unitIoo : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩

/-- Control Hilbert space $L^2((0, 1); \mathbb{R}^m)$. -/
abbrev ControlSpace (m : ℕ) :=
  MeasureTheory.Lp (EuclideanSpace ℝ (Fin m)) 2
    (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))

/-- State Sobolev Hilbert space $W^{1,2}((0, 1); \mathbb{R}^n)$. -/
abbrev StateSpace (n : ℕ) := PiLp 2 (fun _ : Fin n ↦ TauCeti.W1p MeasureTheory.volume unitIoo 2)

/-- Unique continuous representative $x \in C([0, 1]; \mathbb{R}^n)$ of a state trajectory in
$W^{1,2}((0, 1); \mathbb{R}^n)$. -/
def stateContinuousRep {n : ℕ} (x : StateSpace n) : C(Set.Icc (0 : ℝ) 1, Fin n → ℝ) where
  toFun t i := TauCeti.W1p.intervalRepresentativeL zero_lt_one (x i) t
  continuous_toFun :=
    continuous_pi fun i ↦ (TauCeti.W1p.intervalRepresentativeL zero_lt_one (x i)).continuous

/-- Definitional formula for `stateContinuousRep`. -/
theorem stateContinuousRep_def {n : ℕ} (x : StateSpace n) :
    (stateContinuousRep x : Set.Icc (0 : ℝ) 1 → Fin n → ℝ) =
      fun t i ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one (x i) t := by rfl

/-- Pointwise evaluation of `stateContinuousRep`. -/
@[simp, grind =] theorem stateContinuousRep_apply {n : ℕ} (x : StateSpace n)
    (t : Set.Icc (0 : ℝ) 1) (i : Fin n) :
    stateContinuousRep x t i = TauCeti.W1p.intervalRepresentativeL zero_lt_one (x i) t := by rfl

/-- Endpoint state pair $(x(0), x(1)) \in \mathbb{R}^n \times \mathbb{R}^n$ via the Sobolev trace
operator. -/
def stateEndpointPair {n : ℕ} (x : StateSpace n) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (fun i ↦ (TauCeti.W1p.intervalTraceL zero_lt_one (x i)).1,
   fun i ↦ (TauCeti.W1p.intervalTraceL zero_lt_one (x i)).2)

/-- Definitional formula for `stateEndpointPair`. -/
theorem stateEndpointPair_def {n : ℕ} (x : StateSpace n) :
    stateEndpointPair x =
      (fun i ↦ (TauCeti.W1p.intervalTraceL zero_lt_one (x i)).1,
       fun i ↦ (TauCeti.W1p.intervalTraceL zero_lt_one (x i)).2) := by rfl

/-- Initial state coordinate of `stateEndpointPair`. -/
@[simp, grind =] theorem stateEndpointPair_fst {n : ℕ} (x : StateSpace n) :
    (stateEndpointPair x).1 = fun i ↦ (TauCeti.W1p.intervalTraceL zero_lt_one (x i)).1 := by rfl

/-- Terminal state coordinate of `stateEndpointPair`. -/
@[simp, grind =] theorem stateEndpointPair_snd {n : ℕ} (x : StateSpace n) :
    (stateEndpointPair x).2 = fun i ↦ (TauCeti.W1p.intervalTraceL zero_lt_one (x i)).2 := by rfl

/-- Continuous linear endpoint trace operator $W^{1,2}((0, 1); \mathbb{R}^n) \to
\mathbb{R}^n \times \mathbb{R}^n$. -/
def stateEndpointPairL {n : ℕ} : StateSpace n →L[ℝ] (Fin n → ℝ) × (Fin n → ℝ) :=
  (ContinuousLinearMap.pi fun i : Fin n ↦
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      ((TauCeti.W1p.intervalTraceL zero_lt_one).comp
        (PiLp.proj 2 (fun _ : Fin n ↦ TauCeti.W1p MeasureTheory.volume unitIoo 2) i))).prod
    (ContinuousLinearMap.pi fun i : Fin n ↦
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        ((TauCeti.W1p.intervalTraceL zero_lt_one).comp
          (PiLp.proj 2 (fun _ : Fin n ↦ TauCeti.W1p MeasureTheory.volume unitIoo 2) i)))

/-- Definitional formula for `stateEndpointPairL`. -/
theorem stateEndpointPairL_def {n : ℕ} :
    (stateEndpointPairL (n := n) : StateSpace n → (Fin n → ℝ) × (Fin n → ℝ)) =
      stateEndpointPair := by rfl

/-- Applying `stateEndpointPairL` evaluates to `stateEndpointPair`. -/
@[simp, grind =] theorem stateEndpointPairL_apply {n : ℕ} (x : StateSpace n) :
    stateEndpointPairL x = stateEndpointPair x := by rfl

@[simp] theorem stateEndpointPair_zero {n : ℕ} :
    stateEndpointPair (0 : StateSpace n) = 0 := map_zero stateEndpointPairL

@[simp] theorem stateEndpointPair_add {n : ℕ} (x y : StateSpace n) :
    stateEndpointPair (x + y) = stateEndpointPair x + stateEndpointPair y :=
  map_add stateEndpointPairL x y

@[simp] theorem stateEndpointPair_sub {n : ℕ} (x y : StateSpace n) :
    stateEndpointPair (x - y) = stateEndpointPair x - stateEndpointPair y :=
  map_sub stateEndpointPairL x y

@[simp] theorem stateEndpointPair_neg {n : ℕ} (x : StateSpace n) :
    stateEndpointPair (-x) = -stateEndpointPair x := map_neg stateEndpointPairL x

@[simp] theorem stateEndpointPair_smul {n : ℕ} (c : ℝ) (x : StateSpace n) :
    stateEndpointPair (c • x) = c • stateEndpointPair x := map_smul stateEndpointPairL c x

end SpacesAndTraces

/-! ### 2. Constraint sets, Problem (Pf), and controllability predicates -/

section ProblemDefinitions

/-- Predicate stating that $x \in W^{1,2}((0, 1); \mathbb{R}^n)$ satisfies $\dot{x}(t) =
A(t) x(t) + B(t) u(t)$ almost everywhere on $(0, 1)$. -/
def SolvesStateODE {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (x : StateSpace n) (u : ControlSpace m) : Prop :=
  ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1), ∀ i : Fin n,
    TauCeti.W1p.gradient (x i) t =
      (A t *ᵥ (fun j ↦ TauCeti.W1p.value (x j) t) + B t *ᵥ ⇑(u t)) i

/-- Definitional formula for `SolvesStateODE`. -/
theorem solvesStateODE_def {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (x : StateSpace n) (u : ControlSpace m) :
    SolvesStateODE A B x u ↔
      ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1), ∀ i : Fin n,
        TauCeti.W1p.gradient (x i) t =
          (A t *ᵥ (fun j ↦ TauCeti.W1p.value (x j) t) + B t *ᵥ ⇑(u t)) i := Iff.rfl

/-- Simp characterization of `SolvesStateODE`. -/
@[simp, grind =] theorem solvesStateODE_iff {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (x : StateSpace n) (u : ControlSpace m) :
    SolvesStateODE A B x u ↔
      ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1), ∀ i : Fin n,
        TauCeti.W1p.gradient (x i) t =
          (A t *ᵥ (fun j ↦ TauCeti.W1p.value (x j) t) + B t *ᵥ ⇑(u t)) i := Iff.rfl

/-- Affine ODE-and-boundary constraint set $\mathcal{A} \subseteq L^2((0, 1); \mathbb{R}^m)$. -/
def setA {n m r : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ)) : Set (ControlSpace m) :=
  {u : ControlSpace m | ∃ x : StateSpace n,
    SolvesStateODE A B x u ∧ φ (stateEndpointPair x) = 0}

/-- Definitional formula for `setA`. -/
theorem setA_def {n m r : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ)) :
    setA A B φ = {u : ControlSpace m | ∃ x : StateSpace n,
      SolvesStateODE A B x u ∧ φ (stateEndpointPair x) = 0} := by rfl

/-- Membership characterization for `setA`. -/
@[simp, grind =] theorem mem_setA_iff {n m r : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ))
    (u : ControlSpace m) :
    u ∈ setA A B φ ↔
      ∃ x : StateSpace n, SolvesStateODE A B x u ∧ φ (stateEndpointPair x) = 0 := Iff.rfl

/-- Control box constraint set $\mathcal{B} \subseteq L^2((0, 1); \mathbb{R}^m)$ with a.e.
bounds $\underline{a}_i(t) \le u_i(t) \le \overline{a}_i(t)$. -/
def setB {m : ℕ} (aLo aHi : ℝ → Fin m → ℝ) : Set (ControlSpace m) :=
  {u : ControlSpace m |
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1), ∀ i : Fin m,
      aLo t i ≤ u t i ∧ u t i ≤ aHi t i}

/-- Definitional formula for `setB`. -/
theorem setB_def {m : ℕ} (aLo aHi : ℝ → Fin m → ℝ) :
    setB aLo aHi = {u : ControlSpace m |
      ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1), ∀ i : Fin m,
        aLo t i ≤ u t i ∧ u t i ≤ aHi t i} := by rfl

/-- Membership characterization for `setB`. -/
@[simp, grind =] theorem mem_setB_iff {m : ℕ} (aLo aHi : ℝ → Fin m → ℝ) (u : ControlSpace m) :
    u ∈ setB aLo aHi ↔
      ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1), ∀ i : Fin m,
        aLo t i ≤ u t i ∧ u t i ≤ aHi t i := Iff.rfl

/-- Symmetric box constraint set $\mathcal{B}_a := \{u \in L^2 : -a \le u_i(t) \le a\text{ a.e.}\}$.
-/
def symmBox {m : ℕ} (a : ℝ) : Set (ControlSpace m) := setB (fun _ _ ↦ -a) (fun _ _ ↦ a)

/-- Definitional formula for `symmBox`. -/
theorem symmBox_def {m : ℕ} (a : ℝ) :
    symmBox (m := m) a = setB (fun _ _ ↦ -a) (fun _ _ ↦ a) := by rfl

/-- Membership characterization for `symmBox`. -/
@[simp, grind =] theorem mem_symmBox_iff {m : ℕ} (a : ℝ) (u : ControlSpace m) :
    u ∈ symmBox a ↔
      ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1), ∀ i : Fin m,
        -a ≤ u t i ∧ u t i ≤ a := Iff.rfl

/-- Feasibility of the optimal control problem: $\mathcal{A} \cap \mathcal{B} \neq \emptyset$. -/
def IsFeasible {n m r : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ)) (aLo aHi : ℝ → Fin m → ℝ) : Prop :=
  (setA A B φ ∩ setB aLo aHi).Nonempty

/-- Definitional formula for `IsFeasible`. -/
theorem isFeasible_def {n m r : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ)) (aLo aHi : ℝ → Fin m → ℝ) :
    IsFeasible A B φ aLo aHi ↔ (setA A B φ ∩ setB aLo aHi).Nonempty := Iff.rfl

/-- Simp characterization of `IsFeasible`. -/
@[simp, grind =] theorem isFeasible_iff {n m r : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ)) (aLo aHi : ℝ → Fin m → ℝ) :
    IsFeasible A B φ aLo aHi ↔ (setA A B φ ∩ setB aLo aHi).Nonempty := Iff.rfl

/-- Half squared $L^2$ distance objective
$\frac{1}{2} \|u_{\mathcal{A}} - u_{\mathcal{B}}\|_{L^2}^2$. -/
def bestApproxObj {m : ℕ} (uA uB : ControlSpace m) : ℝ := (1 / 2 : ℝ) * ‖uA - uB‖ ^ 2

/-- Definitional formula for `bestApproxObj`. -/
theorem bestApproxObj_def {m : ℕ} (uA uB : ControlSpace m) :
    bestApproxObj uA uB = (1 / 2 : ℝ) * ‖uA - uB‖ ^ 2 := by rfl

/-- Evaluation formula for `bestApproxObj`. -/
@[simp, grind =] theorem bestApproxObj_apply {m : ℕ} (uA uB : ControlSpace m) :
    bestApproxObj uA uB = (1 / 2 : ℝ) * ‖uA - uB‖ ^ 2 := by rfl

/-- Predicate stating that $(u_{\mathcal{A}}, u_{\mathcal{B}}) \in \mathcal{A} \times \mathcal{B}$
minimizes $\frac{1}{2} \|w_{\mathcal{A}} - w_{\mathcal{B}}\|_{L^2}^2$ over
$\mathcal{A} \times \mathcal{B}$. -/
def IsBestApproxPair {n m r : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ))
    (aLo aHi : ℝ → Fin m → ℝ) (uA uB : ControlSpace m) : Prop :=
  uA ∈ setA A B φ ∧ uB ∈ setB aLo aHi ∧
    ∀ wA ∈ setA A B φ, ∀ wB ∈ setB aLo aHi, bestApproxObj uA uB ≤ bestApproxObj wA wB

/-- Definitional formula for `IsBestApproxPair`. -/
theorem isBestApproxPair_def {n m r : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ))
    (aLo aHi : ℝ → Fin m → ℝ) (uA uB : ControlSpace m) :
    IsBestApproxPair A B φ aLo aHi uA uB ↔
      uA ∈ setA A B φ ∧ uB ∈ setB aLo aHi ∧
        ∀ wA ∈ setA A B φ, ∀ wB ∈ setB aLo aHi,
          bestApproxObj uA uB ≤ bestApproxObj wA wB := Iff.rfl

/-- Simp characterization of `IsBestApproxPair`. -/
@[simp, grind =] theorem isBestApproxPair_iff {n m r : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ))
    (aLo aHi : ℝ → Fin m → ℝ) (uA uB : ControlSpace m) :
    IsBestApproxPair A B φ aLo aHi uA uB ↔
      uA ∈ setA A B φ ∧ uB ∈ setB aLo aHi ∧
        ∀ wA ∈ setA A B φ, ∀ wB ∈ setB aLo aHi,
          bestApproxObj uA uB ≤ bestApproxObj wA wB := Iff.rfl

/-- Gap function vector $v := u_{\mathcal{A}} - u_{\mathcal{B}}$. -/
def gapVector {m : ℕ} (uA uB : ControlSpace m) : ControlSpace m := uA - uB

/-- Definitional formula for `gapVector`. -/
theorem gapVector_def {m : ℕ} (uA uB : ControlSpace m) : gapVector uA uB = uA - uB := by rfl

/-- Evaluation formula for `gapVector`. -/
@[simp, grind =] theorem gapVector_apply {m : ℕ} (uA uB : ControlSpace m) :
    gapVector uA uB = uA - uB := by rfl

/-- Constraint set $\mathcal{D} := \{(v, u_{\mathcal{B}}) \in L^2 \times L^2 :
v + u_{\mathcal{B}} \in \mathcal{A},\ u_{\mathcal{B}} \in \mathcal{B}\}$. -/
def setD {n m r : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ))
    (aLo aHi : ℝ → Fin m → ℝ) : Set (ControlSpace m × ControlSpace m) :=
  {p : ControlSpace m × ControlSpace m | p.1 + p.2 ∈ setA A B φ ∧ p.2 ∈ setB aLo aHi}

/-- Definitional formula for `setD`. -/
theorem setD_def {n m r : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ)) (aLo aHi : ℝ → Fin m → ℝ) :
    setD A B φ aLo aHi =
      {p : ControlSpace m × ControlSpace m |
        p.1 + p.2 ∈ setA A B φ ∧ p.2 ∈ setB aLo aHi} := by rfl

/-- Membership characterization for `setD`. -/
@[simp, grind =] theorem mem_setD_iff {n m r : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ))
    (aLo aHi : ℝ → Fin m → ℝ) (p : ControlSpace m × ControlSpace m) :
    p ∈ setD A B φ aLo aHi ↔ p.1 + p.2 ∈ setA A B φ ∧ p.2 ∈ setB aLo aHi := Iff.rfl

/-- Solution set $S_f$ of Problem~(Pf): pairs $(v, u_{\mathcal{B}}) \in \mathcal{D}$ minimizing
$\frac{1}{2} \|v\|_{L^2}^2$. -/
def solSetPf {n m r : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ))
    (aLo aHi : ℝ → Fin m → ℝ) : Set (ControlSpace m × ControlSpace m) :=
  {p : ControlSpace m × ControlSpace m |
    p ∈ setD A B φ aLo aHi ∧
      ∀ q ∈ setD A B φ aLo aHi, (1 / 2 : ℝ) * ‖p.1‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖q.1‖ ^ 2}

/-- Definitional formula for `solSetPf`. -/
theorem solSetPf_def {n m r : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ)) (aLo aHi : ℝ → Fin m → ℝ) :
    solSetPf A B φ aLo aHi =
      {p : ControlSpace m × ControlSpace m |
        p ∈ setD A B φ aLo aHi ∧
          ∀ q ∈ setD A B φ aLo aHi,
            (1 / 2 : ℝ) * ‖p.1‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖q.1‖ ^ 2} := by rfl

/-- Membership characterization for `solSetPf`. -/
@[simp, grind =] theorem mem_solSetPf_iff {n m r : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ))
    (aLo aHi : ℝ → Fin m → ℝ) (p : ControlSpace m × ControlSpace m) :
    p ∈ solSetPf A B φ aLo aHi ↔
      p ∈ setD A B φ aLo aHi ∧
        ∀ q ∈ setD A B φ aLo aHi, (1 / 2 : ℝ) * ‖p.1‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖q.1‖ ^ 2 := Iff.rfl

/-- Zero-initial-state Duhamel terminal state
$\int_0^1 \Phi_A(1, s) B(s) u(s)\,ds \in \mathbb{R}^n$. -/
def duhamelTerminalState {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (u : ControlSpace m) : Fin n → ℝ :=
  ∫ s in (0 : ℝ)..1, Matrix.stateTransitionMatrix A 1 s *ᵥ (B s *ᵥ ⇑(u s))

/-- Definitional formula for `duhamelTerminalState`. -/
theorem duhamelTerminalState_def {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (u : ControlSpace m) :
    duhamelTerminalState A B u =
      ∫ s in (0 : ℝ)..1, Matrix.stateTransitionMatrix A 1 s *ᵥ (B s *ᵥ ⇑(u s)) := by rfl

/-- Evaluation formula for `duhamelTerminalState`. -/
@[grind =] theorem duhamelTerminalState_apply {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (u : ControlSpace m) :
    duhamelTerminalState A B u =
      ∫ s in (0 : ℝ)..1, Matrix.stateTransitionMatrix A 1 s *ᵥ (B s *ᵥ ⇑(u s)) := by rfl

/-- The $i$-th input column vector $b_i(t) \in \mathbb{R}^n$ of $B(t)$. -/
def inputCol {n m : ℕ} (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (i : Fin m) (t : ℝ) : Fin n → ℝ :=
  fun k ↦ B t k i

/-- Definitional formula for `inputCol`. -/
theorem inputCol_def {n m : ℕ} (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (i : Fin m) (t : ℝ) :
    inputCol B i t = fun k ↦ B t k i := by rfl

/-- Entrywise evaluation of `inputCol`. -/
@[simp, grind =] theorem inputCol_apply {n m : ℕ} (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (i : Fin m) (t : ℝ) (k : Fin n) :
    inputCol B i t k = B t k i := by rfl

@[simp] theorem dotProduct_inputCol {n m : ℕ} (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (i : Fin m) (t : ℝ) (v : Fin n → ℝ) :
    inputCol B i t ⬝ᵥ v = ((B t)ᵀ *ᵥ v) i := by
  simp [Matrix.mulVec, dotProduct]

@[simp] theorem dotProduct_right_inputCol {n m : ℕ} (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (i : Fin m) (t : ℝ) (v : Fin n → ℝ) :
    v ⬝ᵥ inputCol B i t = ((B t)ᵀ *ᵥ v) i := by
  rw [dotProduct_comm, dotProduct_inputCol]

/-- Component-wise controllability w.r.t. the $i$-th control channel $u_i$ on $[t', t'']$:
continuous-time controllability of $\dot{x}(t) = A(t) x(t) + b_i(t) u_i(t)$ on $[t', t'']$. -/
def IsComponentControllableOn {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (i : Fin m) (t' t'' : ℝ) : Prop :=
  Matrix.IsContinuousControllableOn A (fun t ↦ Matrix.replicateCol (Fin 1) (inputCol B i t))
    t' t''

/-- Definitional formula for `IsComponentControllableOn`. -/
theorem isComponentControllableOn_def {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (i : Fin m) (t' t'' : ℝ) :
    IsComponentControllableOn A B i t' t'' ↔
      Matrix.IsContinuousControllableOn A
        (fun t ↦ Matrix.replicateCol (Fin 1) (inputCol B i t)) t' t'' := Iff.rfl

/-- Simp characterization of `IsComponentControllableOn`. -/
@[simp, grind =] theorem isComponentControllableOn_iff {n m : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (i : Fin m) (t' t'' : ℝ) :
    IsComponentControllableOn A B i t' t'' ↔
      Matrix.IsContinuousControllableOn A
        (fun t ↦ Matrix.replicateCol (Fin 1) (inputCol B i t)) t' t'' := Iff.rfl

/-- Adjoint ODE solution predicate on $[0, 1]$: $\lambda$ is continuous on $[0, 1]$ and
satisfies $\dot{\lambda}(t) = -A(t)^\top \lambda(t)$ within $[0, 1]$ at every $t \in [0, 1]$. -/
def IsAdjointSolution {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (lmd : ℝ → Fin n → ℝ) : Prop :=
  ContinuousOn lmd (Set.Icc (0 : ℝ) 1) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt lmd (-(A t)ᵀ *ᵥ lmd t) (Set.Icc (0 : ℝ) 1) t

/-- Definitional formula for `IsAdjointSolution`. -/
theorem isAdjointSolution_def {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (lmd : ℝ → Fin n → ℝ) :
    IsAdjointSolution A lmd ↔
      ContinuousOn lmd (Set.Icc (0 : ℝ) 1) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          HasDerivWithinAt lmd (-(A t)ᵀ *ᵥ lmd t) (Set.Icc (0 : ℝ) 1) t := Iff.rfl

/-- Simp characterization of `IsAdjointSolution`. -/
@[simp, grind =] theorem isAdjointSolution_iff {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (lmd : ℝ → Fin n → ℝ) :
    IsAdjointSolution A lmd ↔
      ContinuousOn lmd (Set.Icc (0 : ℝ) 1) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          HasDerivWithinAt lmd (-(A t)ᵀ *ᵥ lmd t) (Set.Icc (0 : ℝ) 1) t := Iff.rfl

end ProblemDefinitions

/-! ### 3. Critical feasibility and $L^\infty$ control norm -/

section CriticalFeasibilityDefs

/-- Critical bound $a_c := \inf \{a \ge 0 \mid \mathcal{A} \cap \mathcal{B}_a \neq \emptyset\}$
for the parametric feasibility problem (Pcf). -/
def criticalBound {n m r : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ)) : ℝ :=
  sInf {a : ℝ | 0 ≤ a ∧ (setA A B φ ∩ symmBox a).Nonempty}

/-- Definitional formula for `criticalBound`. -/
theorem criticalBound_def {n m r : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ)) :
    criticalBound A B φ =
      sInf {a : ℝ | 0 ≤ a ∧ (setA A B φ ∩ symmBox a).Nonempty} := by rfl

/-- Predicate stating that $(a, u)$ is critically feasible: $a = a_c$ and
$u \in \mathcal{A} \cap \mathcal{B}_a$. -/
def IsCriticallyFeasible {n m r : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ))
    (a : ℝ) (u : ControlSpace m) : Prop :=
  a = criticalBound A B φ ∧ u ∈ setA A B φ ∩ symmBox a

/-- Definitional formula for `IsCriticallyFeasible`. -/
theorem isCriticallyFeasible_def {n m r : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ))
    (a : ℝ) (u : ControlSpace m) :
    IsCriticallyFeasible A B φ a u ↔
      a = criticalBound A B φ ∧ u ∈ setA A B φ ∩ symmBox a := Iff.rfl

/-- Simp characterization of `IsCriticallyFeasible`. -/
@[simp, grind =] theorem isCriticallyFeasible_iff {n m r : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (φ : (Fin n → ℝ) × (Fin n → ℝ) →ᵃ[ℝ] (Fin r → ℝ))
    (a : ℝ) (u : ControlSpace m) :
    IsCriticallyFeasible A B φ a u ↔
      a = criticalBound A B φ ∧ u ∈ setA A B φ ∩ symmBox a := Iff.rfl

/-- Extended-real $L^\infty$ norm $\|u\|_{L^\infty} = \mathrm{ess\,sup}_{t \in (0, 1)}
\|u(t)\|_{\ell^\infty}$ for Problem~(Pcf1). -/
def controlLInfNorm {m : ℕ} (u : ControlSpace m) : ℝ≥0∞ :=
  MeasureTheory.eLpNormEssSup (fun t ↦ (u t).ofLp)
    (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))

/-- Definitional formula for `controlLInfNorm`. -/
theorem controlLInfNorm_def {m : ℕ} (u : ControlSpace m) :
    controlLInfNorm u =
      MeasureTheory.eLpNormEssSup (fun t ↦ (u t).ofLp)
        (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) := by rfl

/-- Equivalence between symmetric box membership $u \in \mathcal{B}_a$ ($a \ge 0$) and the
essential-supremum bound $\|u\|_{L^\infty} \le a$. -/
theorem mem_symmBox_iff_controlLInfNorm_le {m : ℕ} {a : ℝ} (ha : 0 ≤ a) (u : ControlSpace m) :
    u ∈ symmBox a ↔ controlLInfNorm u ≤ ENNReal.ofReal a := by
  rw [mem_symmBox_iff, controlLInfNorm_def]
  have hpi : ∀ v : EuclideanSpace ℝ (Fin m),
      (∀ i : Fin m, -a ≤ v i ∧ v i ≤ a) ↔ ‖v.ofLp‖ ≤ a := fun v ↦ by
    rw [pi_norm_le_iff_of_nonneg ha]
    refine forall_congr' fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_le]
  constructor
  · intro hu
    refine MeasureTheory.eLpNormEssSup_le_of_ae_bound ?_
    filter_upwards [hu] with t ht
    exact (hpi (u t)).mp ht
  · intro hle
    filter_upwards [MeasureTheory.eNorm_ae_le_eLpNormEssSup
      (fun t ↦ (u t).ofLp) (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))] with t ht
    rw [hpi (u t)]
    exact ENNReal.ofReal_le_ofReal_iff ha |>.mp (by
      have h1 : ENNReal.ofReal ‖(u t).ofLp‖ = ‖(u t).ofLp‖ₑ := ofReal_norm _
      rw [h1]
      exact ht.trans hle)

end CriticalFeasibilityDefs

end Papers.arxiv_2401_08176
