module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tran Anh Tuan, Nguyen Viet Dung, Tran Ngoc
   Thang, "A Hyper-Transformer model for Controllable Pareto Front Learning with Split
   Feasibility Constraints", arXiv:2402.05955 (v1), https://arxiv.org/abs/2402.05955. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.OutcomeEpigraph
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2402_05955.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Split Feasibility, Multi-Objective Optimization, and Outcome-Space Reductions

Formalization of Section 3 (`\label{SFP}` through `\label{p3.5}`) of Tran Anh Tuan, Nguyen Viet
Dung, and Tran Ngoc Thang, *"A Hyper-Transformer model for Controllable Pareto Front Learning with
Split Feasibility Constraints"* (`arXiv:2402.05955v1`), proved under standard Lean axioms.

Covers `(SFP)`, `(SMOP)`, `(SP)`, `(OSP)`, `(OSP+)`, `(\overline{OSP})`, `(\overline{ESP})`,
Propositions 3.1–3.5 with six errata counterexamples and sharp repairs, and the joint `CVX1`
non-vacuity witness (`exists_cvx1_splitFeasibility_joint_witness`).
-/

public section

namespace Papers.arxiv_2402_05955

open Filter Topology
open scoped Pointwise

/-! ### Split feasibility and multi-objective problem formulations -/

section ProblemFormulations

variable {U V ι : Type*}

/-- Feasible set `{x | x ∈ C ∧ F x ∈ Q}` of `(SFP)`. -/
def sfpFeasibleSet (C : Set U) (F : U → V) (Q : Set V) : Set U := {x | x ∈ C ∧ F x ∈ Q}
/-- Definitional equality for `sfpFeasibleSet`. -/
theorem sfpFeasibleSet_def (C : Set U) (F : U → V) (Q : Set V) :
    sfpFeasibleSet C F Q = {x | x ∈ C ∧ F x ∈ Q} := by rfl
/-- Membership characterization for `sfpFeasibleSet`. -/
@[simp, grind =] theorem mem_sfpFeasibleSet_iff {C : Set U} {F : U → V} {Q : Set V} {x : U} :
    x ∈ sfpFeasibleSet C F Q ↔ x ∈ C ∧ F x ∈ Q := by rfl

/-- Solution predicate for `(SFP)`. -/
def IsSfpSolution (C : Set U) (F : U → V) (Q : Set V) (x : U) : Prop := x ∈ C ∧ F x ∈ Q
/-- Definitional equality for `IsSfpSolution`. -/
theorem isSfpSolution_def (C : Set U) (F : U → V) (Q : Set V) (x : U) :
    IsSfpSolution C F Q x = (x ∈ C ∧ F x ∈ Q) := by rfl
/-- Logical characterization of `IsSfpSolution`. -/
@[simp, grind =] theorem isSfpSolution_iff {C : Set U} {F : U → V} {Q : Set V} {x : U} :
    IsSfpSolution C F Q x ↔ x ∈ C ∧ F x ∈ Q := by rfl
/-- Equivalence between `IsSfpSolution` and membership in `sfpFeasibleSet`. -/
theorem isSfpSolution_iff_mem_sfpFeasibleSet {C : Set U} {F : U → V} {Q : Set V} {x : U} :
    IsSfpSolution C F Q x ↔ x ∈ sfpFeasibleSet C F Q := by rfl

/-- Classical linear map `x ↦ A *ᵥ x.ofLp` in `(SFP)`. -/
def sfpLinearMap {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Fin m → ℝ := A.mulVec x.ofLp
/-- Definitional equality for `sfpLinearMap`. -/
theorem sfpLinearMap_def {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    sfpLinearMap A = fun x : EuclideanSpace ℝ (Fin n) ↦ A.mulVec x.ofLp := by rfl
/-- Evaluation formula for `sfpLinearMap`. -/
@[simp, grind =] theorem sfpLinearMap_apply {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : sfpLinearMap A x = A.mulVec x.ofLp := by rfl
/-- Convexity of the linear `(SFP)` feasible set when `C` and `Q` are convex. -/
theorem convex_sfpFeasibleSet_linear {n m : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {A : Matrix (Fin m) (Fin n) ℝ} {Q : Set (Fin m → ℝ)}
    (hC : Convex ℝ C) (hQ : Convex ℝ Q) : Convex ℝ (sfpFeasibleSet C (sfpLinearMap A) Q) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hC hx.1 hy.1 ha hb hab, ?_⟩
  change A.mulVec (a • x.ofLp + b • y.ofLp) ∈ Q
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  exact hQ hx.2 hy.2 ha hb hab

/-- Equality constraint set `{y | y = b}` in `(SFP)`. -/
def sfpEqSet {m : ℕ} (b : Fin m → ℝ) : Set (Fin m → ℝ) := {y | y = b}
/-- Definitional equality for `sfpEqSet`. -/
theorem sfpEqSet_def {m : ℕ} (b : Fin m → ℝ) : sfpEqSet b = {y | y = b} := by rfl
/-- Membership characterization for `sfpEqSet`. -/
@[simp, grind =] theorem mem_sfpEqSet_iff {m : ℕ} {b y : Fin m → ℝ} :
    y ∈ sfpEqSet b ↔ y = b := by rfl
/-- Convexity of `sfpEqSet b`. -/
theorem convex_sfpEqSet {m : ℕ} (b : Fin m → ℝ) : Convex ℝ (sfpEqSet b) := by
  rw [show sfpEqSet b = {b} from Set.ext fun _ ↦ mem_sfpEqSet_iff]; exact convex_singleton b

/-- Euclidean ball constraint set `{y | ‖WithLp.toLp 2 (y - b)‖ ≤ r}` in `(SFP)`. -/
def sfpBallSet {m : ℕ} (b : Fin m → ℝ) (r : ℝ) : Set (Fin m → ℝ) :=
  {y | ‖WithLp.toLp 2 (y - b)‖ ≤ r}
/-- Definitional equality for `sfpBallSet`. -/
theorem sfpBallSet_def {m : ℕ} (b : Fin m → ℝ) (r : ℝ) :
    sfpBallSet b r = {y | ‖WithLp.toLp 2 (y - b)‖ ≤ r} := by rfl
/-- Membership characterization for `sfpBallSet`. -/
@[simp, grind =] theorem mem_sfpBallSet_iff {m : ℕ} {b y : Fin m → ℝ} {r : ℝ} :
    y ∈ sfpBallSet b r ↔ ‖WithLp.toLp 2 (y - b)‖ ≤ r := by rfl
/-- Convexity of `sfpBallSet b r`. -/
theorem convex_sfpBallSet {m : ℕ} (b : Fin m → ℝ) (r : ℝ) : Convex ℝ (sfpBallSet b r) := by
  let e := (EuclideanSpace.equiv (Fin m) ℝ).symm
  rw [show sfpBallSet b r = e.toLinearEquiv.toLinearMap ⁻¹' Metric.closedBall (e b) r from
    Set.ext fun y ↦ by
      simp only [mem_sfpBallSet_iff, Set.mem_preimage, LinearEquiv.coe_coe,
        ContinuousLinearEquiv.coe_toLinearEquiv, Metric.mem_closedBall, dist_eq_norm]
      rw [← map_sub]; rfl]
  exact (convex_closedBall (e b) r).linear_preimage e.toLinearEquiv.toLinearMap

/-- Shifted box constraint set `{y | c ≤ y - b ∧ y - b ≤ d}` in `(SFP)`. -/
def sfpBoxSet {m : ℕ} (b c d : Fin m → ℝ) : Set (Fin m → ℝ) := {y | c ≤ y - b ∧ y - b ≤ d}
/-- Definitional equality for `sfpBoxSet`. -/
theorem sfpBoxSet_def {m : ℕ} (b c d : Fin m → ℝ) :
    sfpBoxSet b c d = {y | c ≤ y - b ∧ y - b ≤ d} := by rfl
/-- Membership characterization for `sfpBoxSet`. -/
@[simp, grind =] theorem mem_sfpBoxSet_iff {m : ℕ} {b c d y : Fin m → ℝ} :
    y ∈ sfpBoxSet b c d ↔ c ≤ y - b ∧ y - b ≤ d := by rfl
/-- Convexity of `sfpBoxSet b c d`. -/
theorem convex_sfpBoxSet {m : ℕ} (b c d : Fin m → ℝ) : Convex ℝ (sfpBoxSet b c d) := by
  rw [show sfpBoxSet b c d = Set.Icc (b + c) (b + d) from Set.ext fun y ↦ by
    simp only [mem_sfpBoxSet_iff, Set.mem_Icc, Pi.le_def, Pi.sub_apply, Pi.add_apply]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ by linarith [h1 i], fun i ↦ by linarith [h2 i]⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ by linarith [h1 i], fun i ↦ by linarith [h2 i]⟩⟩]
  exact convex_Icc _ _

/-- Feasible set `{x | x ∈ Multiobjective.weakParetoSet X F ∧ F x ∈ Q}` of `(SMOP)`. -/
def smopFeasibleSet (X : Set U) (F : U → ι → ℝ) (Q : Set (ι → ℝ)) : Set U :=
  {x | x ∈ Multiobjective.weakParetoSet X F ∧ F x ∈ Q}
/-- Definitional equality for `smopFeasibleSet`. -/
theorem smopFeasibleSet_def (X : Set U) (F : U → ι → ℝ) (Q : Set (ι → ℝ)) :
    smopFeasibleSet X F Q = {x | x ∈ Multiobjective.weakParetoSet X F ∧ F x ∈ Q} := by rfl
/-- Solution predicate for `(SMOP)`. -/
def IsSmopSolution (X : Set U) (F : U → ι → ℝ) (Q : Set (ι → ℝ)) (x : U) : Prop :=
  x ∈ Multiobjective.weakParetoSet X F ∧ F x ∈ Q
/-- Definitional equality for `IsSmopSolution`. -/
theorem isSmopSolution_def (X : Set U) (F : U → ι → ℝ) (Q : Set (ι → ℝ)) (x : U) :
    IsSmopSolution X F Q x = (x ∈ Multiobjective.weakParetoSet X F ∧ F x ∈ Q) := by rfl
/-- Feasible set of problem `(SP)`, coinciding with `smopFeasibleSet X F Q`. -/
def spFeasibleSet (X : Set U) (F : U → ι → ℝ) (Q : Set (ι → ℝ)) : Set U :=
  smopFeasibleSet X F Q
/-- Definitional equality for `spFeasibleSet`. -/
theorem spFeasibleSet_def (X : Set U) (F : U → ι → ℝ) (Q : Set (ι → ℝ)) :
    spFeasibleSet X F Q = smopFeasibleSet X F Q := by rfl
/-- Global optimality predicate for problem `(SP)`. -/
def IsSpOptimal (X : Set U) (F : U → ι → ℝ) (Q : Set (ι → ℝ)) (S : (ι → ℝ) → ℝ)
    (xStar : U) : Prop :=
  xStar ∈ spFeasibleSet X F Q ∧ IsMinOn (fun x ↦ S (F x)) (spFeasibleSet X F Q) xStar
/-- Definitional equality for `IsSpOptimal`. -/
theorem isSpOptimal_def (X : Set U) (F : U → ι → ℝ) (Q : Set (ι → ℝ)) (S : (ι → ℝ) → ℝ)
    (xStar : U) : IsSpOptimal X F Q S xStar =
      (xStar ∈ spFeasibleSet X F Q ∧ IsMinOn (fun x ↦ S (F x)) (spFeasibleSet X F Q) xStar) := by
  rfl

/-- Feasible set `Multiobjective.weakParetoSet (outcomeSet X F) id ∩ Q` of `(OSP)`. -/
def ospFeasibleSet (X : Set U) (F : U → ι → ℝ) (Q : Set (ι → ℝ)) : Set (ι → ℝ) :=
  Multiobjective.weakParetoSet (outcomeSet X F) id ∩ Q
/-- Definitional equality for `ospFeasibleSet`. -/
theorem ospFeasibleSet_def (X : Set U) (F : U → ι → ℝ) (Q : Set (ι → ℝ)) :
    ospFeasibleSet X F Q = Multiobjective.weakParetoSet (outcomeSet X F) id ∩ Q := by rfl
/-- Global optimality predicate for problem `(OSP)`. -/
def IsOspOptimal (X : Set U) (F : U → ι → ℝ) (Q : Set (ι → ℝ)) (S : (ι → ℝ) → ℝ)
    (yStar : ι → ℝ) : Prop :=
  yStar ∈ ospFeasibleSet X F Q ∧ IsMinOn S (ospFeasibleSet X F Q) yStar
/-- Definitional equality for `IsOspOptimal`. -/
theorem isOspOptimal_def (X : Set U) (F : U → ι → ℝ) (Q : Set (ι → ℝ)) (S : (ι → ℝ) → ℝ)
    (yStar : ι → ℝ) : IsOspOptimal X F Q S yStar =
      (yStar ∈ ospFeasibleSet X F Q ∧ IsMinOn S (ospFeasibleSet X F Q) yStar) := by rfl

/-- Feasible set `Multiobjective.weakParetoSet (Multiobjective.upperImage X F) id ∩ Q` of
`(OSP+)`. -/
def ospPlusFeasibleSet (X : Set U) (F : U → ι → ℝ) (Q : Set (ι → ℝ)) : Set (ι → ℝ) :=
  Multiobjective.weakParetoSet (Multiobjective.upperImage X F) id ∩ Q
/-- Definitional equality for `ospPlusFeasibleSet`. -/
theorem ospPlusFeasibleSet_def (X : Set U) (F : U → ι → ℝ) (Q : Set (ι → ℝ)) :
    ospPlusFeasibleSet X F Q =
      Multiobjective.weakParetoSet (Multiobjective.upperImage X F) id ∩ Q := by rfl
/-- Global optimality predicate for problem `(OSP+)`. -/
def IsOspPlusOptimal (X : Set U) (F : U → ι → ℝ) (Q : Set (ι → ℝ)) (S : (ι → ℝ) → ℝ)
    (yStar : ι → ℝ) : Prop :=
  yStar ∈ ospPlusFeasibleSet X F Q ∧ IsMinOn S (ospPlusFeasibleSet X F Q) yStar
/-- Definitional equality for `IsOspPlusOptimal`. -/
theorem isOspPlusOptimal_def (X : Set U) (F : U → ι → ℝ) (Q : Set (ι → ℝ)) (S : (ι → ℝ) → ℝ)
    (yStar : ι → ℝ) : IsOspPlusOptimal X F Q S yStar =
      (yStar ∈ ospPlusFeasibleSet X F Q ∧ IsMinOn S (ospPlusFeasibleSet X F Q) yStar) := by rfl

/-- Feasible set `Multiobjective.upperImage X F ∩ Q` of `(\overline{OSP})`. -/
def ospBarFeasibleSet (X : Set U) (F : U → ι → ℝ) (Q : Set (ι → ℝ)) : Set (ι → ℝ) :=
  Multiobjective.upperImage X F ∩ Q
/-- Definitional equality for `ospBarFeasibleSet`. -/
theorem ospBarFeasibleSet_def (X : Set U) (F : U → ι → ℝ) (Q : Set (ι → ℝ)) :
    ospBarFeasibleSet X F Q = Multiobjective.upperImage X F ∩ Q := by rfl
/-- Global optimality predicate for `(\overline{OSP})`. -/
def IsOspBarOptimal (X : Set U) (F : U → ι → ℝ) (Q : Set (ι → ℝ)) (S : (ι → ℝ) → ℝ)
    (yStar : ι → ℝ) : Prop :=
  yStar ∈ ospBarFeasibleSet X F Q ∧ IsMinOn S (ospBarFeasibleSet X F Q) yStar
/-- Definitional equality for `IsOspBarOptimal`. -/
theorem isOspBarOptimal_def (X : Set U) (F : U → ι → ℝ) (Q : Set (ι → ℝ)) (S : (ι → ℝ) → ℝ)
    (yStar : ι → ℝ) : IsOspBarOptimal X F Q S yStar =
      (yStar ∈ ospBarFeasibleSet X F Q ∧ IsMinOn S (ospBarFeasibleSet X F Q) yStar) := by rfl

/-- Feasible set `{(x, y) | x ∈ X ∧ y ∈ Q ∧ F x ≤ y}` of `(\overline{ESP})`. -/
def espBarFeasibleSet (X : Set U) (F : U → ι → ℝ) (Q : Set (ι → ℝ)) : Set (U × (ι → ℝ)) :=
  {p | p.1 ∈ X ∧ p.2 ∈ Q ∧ F p.1 ≤ p.2}
/-- Definitional equality for `espBarFeasibleSet`. -/
theorem espBarFeasibleSet_def (X : Set U) (F : U → ι → ℝ) (Q : Set (ι → ℝ)) :
    espBarFeasibleSet X F Q = {p | p.1 ∈ X ∧ p.2 ∈ Q ∧ F p.1 ≤ p.2} := by rfl
/-- Global optimality predicate for `(\overline{ESP})`. -/
def IsEspBarOptimal (X : Set U) (F : U → ι → ℝ) (Q : Set (ι → ℝ)) (S : (ι → ℝ) → ℝ)
    (pStar : U × (ι → ℝ)) : Prop :=
  pStar ∈ espBarFeasibleSet X F Q ∧ IsMinOn (fun p ↦ S (F p.1)) (espBarFeasibleSet X F Q) pStar
/-- Definitional equality for `IsEspBarOptimal`. -/
theorem isEspBarOptimal_def (X : Set U) (F : U → ι → ℝ) (Q : Set (ι → ℝ)) (S : (ι → ℝ) → ℝ)
    (pStar : U × (ι → ℝ)) : IsEspBarOptimal X F Q S pStar =
      (pStar ∈ espBarFeasibleSet X F Q ∧
        IsMinOn (fun p ↦ S (F p.1)) (espBarFeasibleSet X F Q) pStar) := by rfl

section ProblemAPIs

variable {X : Set U} {F : U → ι → ℝ} {Q : Set (ι → ℝ)} {S : (ι → ℝ) → ℝ}

/-- Membership characterization for `smopFeasibleSet`. -/
@[simp, grind =] theorem mem_smopFeasibleSet_iff {x : U} :
    x ∈ smopFeasibleSet X F Q ↔ x ∈ Multiobjective.weakParetoSet X F ∧ F x ∈ Q := by rfl
/-- `smopFeasibleSet` as an `(SFP)` feasible set on `weakParetoSet X F`. -/
theorem smopFeasibleSet_eq_sfpFeasibleSet (X : Set U) (F : U → ι → ℝ) (Q : Set (ι → ℝ)) :
    smopFeasibleSet X F Q = sfpFeasibleSet (Multiobjective.weakParetoSet X F) F Q := by rfl
/-- Logical characterization of `IsSmopSolution`. -/
@[simp, grind =] theorem isSmopSolution_iff {x : U} :
    IsSmopSolution X F Q x ↔ x ∈ Multiobjective.weakParetoSet X F ∧ F x ∈ Q := by rfl
/-- Equivalence between `IsSmopSolution` and membership in `smopFeasibleSet`. -/
theorem isSmopSolution_iff_mem_smopFeasibleSet {x : U} :
    IsSmopSolution X F Q x ↔ x ∈ smopFeasibleSet X F Q := by rfl
/-- Membership characterization for `spFeasibleSet`. -/
@[simp, grind =] theorem mem_spFeasibleSet_iff {x : U} :
    x ∈ spFeasibleSet X F Q ↔ x ∈ Multiobjective.weakParetoSet X F ∧ F x ∈ Q := by rfl
/-- Logical characterization of `IsSpOptimal`. -/
@[simp, grind =] theorem isSpOptimal_iff {xStar : U} : IsSpOptimal X F Q S xStar ↔
    (xStar ∈ Multiobjective.weakParetoSet X F ∧ F xStar ∈ Q) ∧
      IsMinOn (fun x ↦ S (F x)) (spFeasibleSet X F Q) xStar := by rfl
/-- Feasibility projection for `IsSpOptimal`. -/
theorem IsSpOptimal.mem {xStar : U} (h : IsSpOptimal X F Q S xStar) :
    xStar ∈ spFeasibleSet X F Q := h.1
/-- Minimality projection for `IsSpOptimal`. -/
theorem IsSpOptimal.isMinOn {xStar : U} (h : IsSpOptimal X F Q S xStar) :
    IsMinOn (fun x ↦ S (F x)) (spFeasibleSet X F Q) xStar := h.2

/-- Membership characterization for `ospFeasibleSet`. -/
@[simp, grind =] theorem mem_ospFeasibleSet_iff {y : ι → ℝ} : y ∈ ospFeasibleSet X F Q ↔
    y ∈ Multiobjective.weakParetoSet (outcomeSet X F) id ∧ y ∈ Q := by rfl
/-- Equivalence `ospFeasibleSet X F Q = Multiobjective.weakParetoFront X F ∩ Q`. -/
theorem ospFeasibleSet_eq_weakParetoFront_inter (X : Set U) (F : U → ι → ℝ) (Q : Set (ι → ℝ)) :
    ospFeasibleSet X F Q = Multiobjective.weakParetoFront X F ∩ Q := by
  rw [ospFeasibleSet_def, weakParetoFront_eq_weakParetoSet_outcomeSet]
/-- The image of `spFeasibleSet X F Q` under `F` equals `ospFeasibleSet X F Q`. -/
theorem image_spFeasibleSet_eq_ospFeasibleSet (X : Set U) (F : U → ι → ℝ) (Q : Set (ι → ℝ)) :
    F '' spFeasibleSet X F Q = ospFeasibleSet X F Q := by
  ext y; simp only [Set.mem_image, mem_spFeasibleSet_iff, ospFeasibleSet_eq_weakParetoFront_inter,
    Set.mem_inter_iff, Multiobjective.mem_weakParetoFront_iff]
  constructor
  · rintro ⟨x, ⟨hxW, hxQ⟩, rfl⟩
    exact ⟨⟨x, Multiobjective.mem_weakParetoSet_iff.mp hxW, rfl⟩, hxQ⟩
  · rintro ⟨⟨x, hxW, rfl⟩, hxQ⟩
    exact ⟨x, ⟨Multiobjective.mem_weakParetoSet_iff.mpr hxW, hxQ⟩, rfl⟩
/-- Logical characterization of `IsOspOptimal`. -/
@[simp, grind =] theorem isOspOptimal_iff {yStar : ι → ℝ} : IsOspOptimal X F Q S yStar ↔
    (yStar ∈ Multiobjective.weakParetoSet (outcomeSet X F) id ∧ yStar ∈ Q) ∧
      IsMinOn S (ospFeasibleSet X F Q) yStar := by rfl
/-- Feasibility projection for `IsOspOptimal`. -/
theorem IsOspOptimal.mem {yStar : ι → ℝ} (h : IsOspOptimal X F Q S yStar) :
    yStar ∈ ospFeasibleSet X F Q := h.1
/-- Weak-Pareto projection for `IsOspOptimal`. -/
theorem IsOspOptimal.mem_weakParetoSet {yStar : ι → ℝ} (h : IsOspOptimal X F Q S yStar) :
    yStar ∈ Multiobjective.weakParetoSet (outcomeSet X F) id := h.1.1
/-- Constraint projection for `IsOspOptimal`. -/
theorem IsOspOptimal.mem_Q {yStar : ι → ℝ} (h : IsOspOptimal X F Q S yStar) : yStar ∈ Q := h.1.2
/-- Minimality projection for `IsOspOptimal`. -/
theorem IsOspOptimal.isMinOn {yStar : ι → ℝ} (h : IsOspOptimal X F Q S yStar) :
    IsMinOn S (ospFeasibleSet X F Q) yStar := h.2

/-- Minkowski-sum bridge `Multiobjective.upperImage X F = outcomeSet X F + Set.Ici 0`. -/
theorem upperImage_eq_outcomeSet_add_nonneg (X : Set U) (F : U → ι → ℝ) :
    Multiobjective.upperImage X F = outcomeSet X F + Set.Ici 0 := by
  rw [Multiobjective.upperImage_eq_image_add, outcomeSet_def]
/-- Order characterization of `Multiobjective.upperImage` via `outcomeSet`. -/
theorem mem_upperImage_iff_exists_le {y : ι → ℝ} :
    y ∈ Multiobjective.upperImage X F ↔ ∃ q ∈ outcomeSet X F, q ≤ y := by
  rw [Multiobjective.mem_upperImage_iff]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨F x, mem_outcomeSet_iff.mpr ⟨x, hx, rfl⟩, hxy⟩,
    fun ⟨q, hq, hqy⟩ ↦ by obtain ⟨x, hx, rfl⟩ := mem_outcomeSet_iff.mp hq; exact ⟨x, hx, hqy⟩⟩

/-- Membership characterization for `ospPlusFeasibleSet`. -/
@[simp, grind =] theorem mem_ospPlusFeasibleSet_iff {y : ι → ℝ} : y ∈ ospPlusFeasibleSet X F Q ↔
    y ∈ Multiobjective.weakParetoSet (Multiobjective.upperImage X F) id ∧ y ∈ Q := by rfl
/-- Logical characterization of `IsOspPlusOptimal`. -/
@[simp, grind =] theorem isOspPlusOptimal_iff {yStar : ι → ℝ} : IsOspPlusOptimal X F Q S yStar ↔
    (yStar ∈ Multiobjective.weakParetoSet (Multiobjective.upperImage X F) id ∧ yStar ∈ Q) ∧
      IsMinOn S (ospPlusFeasibleSet X F Q) yStar := by rfl
/-- Feasibility projection for `IsOspPlusOptimal`. -/
theorem IsOspPlusOptimal.mem {yStar : ι → ℝ} (h : IsOspPlusOptimal X F Q S yStar) :
    yStar ∈ ospPlusFeasibleSet X F Q := h.1
/-- Weak-Pareto-epigraph projection for `IsOspPlusOptimal`. -/
theorem IsOspPlusOptimal.mem_weakParetoSet {yStar : ι → ℝ} (h : IsOspPlusOptimal X F Q S yStar) :
    yStar ∈ Multiobjective.weakParetoSet (Multiobjective.upperImage X F) id := h.1.1
/-- Minimality projection for `IsOspPlusOptimal`. -/
theorem IsOspPlusOptimal.isMinOn {yStar : ι → ℝ} (h : IsOspPlusOptimal X F Q S yStar) :
    IsMinOn S (ospPlusFeasibleSet X F Q) yStar := h.2

/-- Membership characterization for `ospBarFeasibleSet`. -/
@[simp, grind =] theorem mem_ospBarFeasibleSet_iff {y : ι → ℝ} :
    y ∈ ospBarFeasibleSet X F Q ↔ y ∈ Multiobjective.upperImage X F ∧ y ∈ Q := by rfl
/-- Inclusion `ospPlusFeasibleSet X F Q ⊆ ospBarFeasibleSet X F Q`. -/
theorem ospPlusFeasibleSet_subset_ospBarFeasibleSet (X : Set U) (F : U → ι → ℝ)
    (Q : Set (ι → ℝ)) : ospPlusFeasibleSet X F Q ⊆ ospBarFeasibleSet X F Q :=
  Set.inter_subset_inter_left Q (Multiobjective.weakParetoSet_subset _ id)
/-- Logical characterization of `IsOspBarOptimal`. -/
@[simp, grind =] theorem isOspBarOptimal_iff {yStar : ι → ℝ} : IsOspBarOptimal X F Q S yStar ↔
    (yStar ∈ Multiobjective.upperImage X F ∧ yStar ∈ Q) ∧
      IsMinOn S (ospBarFeasibleSet X F Q) yStar := by rfl
/-- Feasibility projection for `IsOspBarOptimal`. -/
theorem IsOspBarOptimal.mem {yStar : ι → ℝ} (h : IsOspBarOptimal X F Q S yStar) :
    yStar ∈ ospBarFeasibleSet X F Q := h.1
/-- Epigraph projection for `IsOspBarOptimal`. -/
theorem IsOspBarOptimal.mem_upperImage {yStar : ι → ℝ} (h : IsOspBarOptimal X F Q S yStar) :
    yStar ∈ Multiobjective.upperImage X F := h.1.1
/-- Constraint projection for `IsOspBarOptimal`. -/
theorem IsOspBarOptimal.mem_Q {yStar : ι → ℝ} (h : IsOspBarOptimal X F Q S yStar) :
    yStar ∈ Q := h.1.2
/-- Minimality projection for `IsOspBarOptimal`. -/
theorem IsOspBarOptimal.isMinOn {yStar : ι → ℝ} (h : IsOspBarOptimal X F Q S yStar) :
    IsMinOn S (ospBarFeasibleSet X F Q) yStar := h.2

/-- Membership characterization for `espBarFeasibleSet`. -/
@[simp, grind =] theorem mem_espBarFeasibleSet_iff {p : U × (ι → ℝ)} :
    p ∈ espBarFeasibleSet X F Q ↔ p.1 ∈ X ∧ p.2 ∈ Q ∧ F p.1 ≤ p.2 := by rfl
/-- Projection identity `ospBarFeasibleSet X F Q = Prod.snd '' espBarFeasibleSet X F Q`. -/
theorem ospBarFeasibleSet_eq_snd_image_espBarFeasibleSet (X : Set U) (F : U → ι → ℝ)
    (Q : Set (ι → ℝ)) : ospBarFeasibleSet X F Q = Prod.snd '' espBarFeasibleSet X F Q := by
  ext y; simp only [mem_ospBarFeasibleSet_iff, Multiobjective.mem_upperImage_iff, Set.mem_image,
    mem_espBarFeasibleSet_iff, Prod.exists]
  exact ⟨fun ⟨⟨x, hx, hxy⟩, hyQ⟩ ↦ ⟨x, y, ⟨hx, hyQ, hxy⟩, rfl⟩,
    fun ⟨x, _, ⟨hx, hyQ, hxy⟩, rfl⟩ ↦ ⟨⟨x, hx, hxy⟩, hyQ⟩⟩
/-- Logical characterization of `IsEspBarOptimal`. -/
@[simp, grind =] theorem isEspBarOptimal_iff {pStar : U × (ι → ℝ)} :
    IsEspBarOptimal X F Q S pStar ↔ (pStar.1 ∈ X ∧ pStar.2 ∈ Q ∧ F pStar.1 ≤ pStar.2) ∧
      IsMinOn (fun p ↦ S (F p.1)) (espBarFeasibleSet X F Q) pStar := by rfl
/-- Feasibility projection for `IsEspBarOptimal`. -/
theorem IsEspBarOptimal.mem {pStar : U × (ι → ℝ)} (h : IsEspBarOptimal X F Q S pStar) :
    pStar ∈ espBarFeasibleSet X F Q := h.1
/-- Minimality projection for `IsEspBarOptimal`. -/
theorem IsEspBarOptimal.isMinOn {pStar : U × (ι → ℝ)} (h : IsEspBarOptimal X F Q S pStar) :
    IsMinOn (fun p ↦ S (F p.1)) (espBarFeasibleSet X F Q) pStar := h.2

/-- Unconditional objective inequality `S (F p.1) ≤ S p.2` along `espBarFeasibleSet`. -/
theorem espBar_obj_le_ospBar_obj (hmono : MonotoneOn S (Multiobjective.upperImage X F))
    {p : U × (ι → ℝ)} (hp : p ∈ espBarFeasibleSet X F Q) : S (F p.1) ≤ S p.2 :=
  hmono (Multiobjective.mem_upperImage_of_mem hp.1)
    (Multiobjective.mem_upperImage_iff.mpr ⟨p.1, hp.1, hp.2.2⟩) hp.2.2

private lemma isOspBarOptimal_to_espBar_aux
    (hdown : ∀ ⦃x : U⦄ ⦃y : ι → ℝ⦄, x ∈ X → y ∈ Q → F x ≤ y → F x ∈ Q)
    (hmono : MonotoneOn S (ospBarFeasibleSet X F Q)) {yStar : ι → ℝ}
    (hyStar : IsOspBarOptimal X F Q S yStar) {xStar : U} (hxStar : xStar ∈ X)
    (hxy : F xStar ≤ yStar) : IsEspBarOptimal X F Q S (xStar, yStar) ∧ S (F xStar) = S yStar := by
  have hFx : F xStar ∈ ospBarFeasibleSet X F Q :=
    ⟨Multiobjective.mem_upperImage_of_mem hxStar, hdown hxStar hyStar.mem_Q hxy⟩
  have heq : S (F xStar) = S yStar := le_antisymm (hmono hFx hyStar.mem hxy) (hyStar.isMinOn hFx)
  refine ⟨⟨⟨hxStar, hyStar.mem_Q, hxy⟩, fun p hp ↦ heq.le.trans (hyStar.isMinOn
    ⟨Multiobjective.mem_upperImage_of_mem hp.1, hdown hp.1 hp.2.1 hp.2.2⟩)⟩, heq⟩

private lemma isEspBarOptimal_to_ospBar_aux
    (hdown : ∀ ⦃x : U⦄ ⦃y : ι → ℝ⦄, x ∈ X → y ∈ Q → F x ≤ y → F x ∈ Q)
    (hmono : MonotoneOn S (ospBarFeasibleSet X F Q)) {pStar : U × (ι → ℝ)}
    (hpStar : IsEspBarOptimal X F Q S pStar) : IsOspBarOptimal X F Q S (F pStar.1) := by
  refine ⟨⟨Multiobjective.mem_upperImage_of_mem hpStar.mem.1,
    hdown hpStar.mem.1 hpStar.mem.2.1 hpStar.mem.2.2⟩, fun y hy ↦ ?_⟩
  obtain ⟨x, hx, hxy⟩ := Multiobjective.mem_upperImage_iff.mp hy.1
  exact (hpStar.isMinOn (a := (x, y)) ⟨hx, hy.2, hxy⟩).trans
    (hmono ⟨Multiobjective.mem_upperImage_of_mem hx, hdown hx hy.2 hxy⟩ hy hxy)

/-- Exact `(\overline{OSP}) → (\overline{ESP})` transfer for `IsNormalInNonneg Q`. -/
theorem IsOspBarOptimal.to_isEspBarOptimal_of_isNormalInNonneg (hF_nn : ∀ x ∈ X, 0 ≤ F x)
    (hQ : Multiobjective.IsNormalInNonneg Q) (hmono : MonotoneOn S (ospBarFeasibleSet X F Q))
    {yStar : ι → ℝ} (hyStar : IsOspBarOptimal X F Q S yStar) {xStar : U} (hxStar : xStar ∈ X)
    (hxy : F xStar ≤ yStar) : IsEspBarOptimal X F Q S (xStar, yStar) ∧ S (F xStar) = S yStar :=
  isOspBarOptimal_to_espBar_aux (fun _ _ hx hy hle ↦ hQ.mem_of_le hy (hF_nn _ hx) hle)
    hmono hyStar hxStar hxy

/-- Exact `(\overline{OSP}) → (\overline{ESP})` transfer for lower sets `Q`. -/
theorem IsOspBarOptimal.to_isEspBarOptimal_of_isLowerSet (hQ : IsLowerSet Q)
    (hmono : MonotoneOn S (ospBarFeasibleSet X F Q)) {yStar : ι → ℝ}
    (hyStar : IsOspBarOptimal X F Q S yStar) {xStar : U} (hxStar : xStar ∈ X)
    (hxy : F xStar ≤ yStar) : IsEspBarOptimal X F Q S (xStar, yStar) ∧ S (F xStar) = S yStar :=
  isOspBarOptimal_to_espBar_aux (fun _ _ _ hy hle ↦ hQ hle hy) hmono hyStar hxStar hxy

/-- Exact `(\overline{ESP}) ↔ (\overline{OSP})` equivalence for `IsNormalInNonneg Q`. -/
theorem isEspBarOptimal_iff_isOspBarOptimal (hF_nn : ∀ x ∈ X, 0 ≤ F x)
    (hQ : Multiobjective.IsNormalInNonneg Q) (hmono : MonotoneOn S (ospBarFeasibleSet X F Q))
    {pStar : U × (ι → ℝ)} (hp : pStar ∈ espBarFeasibleSet X F Q) :
    IsEspBarOptimal X F Q S pStar ↔ IsOspBarOptimal X F Q S (F pStar.1) :=
  ⟨isEspBarOptimal_to_ospBar_aux (fun _ _ hx hy hle ↦ hQ.mem_of_le hy (hF_nn _ hx) hle) hmono,
    fun hy ↦ ⟨hp, fun _ hq ↦ hy.isMinOn ⟨Multiobjective.mem_upperImage_of_mem hq.1,
      hQ.mem_of_le hq.2.1 (hF_nn _ hq.1) hq.2.2⟩⟩⟩

/-- Exact `(\overline{ESP}) ↔ (\overline{OSP})` equivalence for lower sets `Q`. -/
theorem isEspBarOptimal_iff_isOspBarOptimal_of_isLowerSet (hQ : IsLowerSet Q)
    (hmono : MonotoneOn S (ospBarFeasibleSet X F Q)) {pStar : U × (ι → ℝ)}
    (hp : pStar ∈ espBarFeasibleSet X F Q) :
    IsEspBarOptimal X F Q S pStar ↔ IsOspBarOptimal X F Q S (F pStar.1) :=
  ⟨isEspBarOptimal_to_ospBar_aux (fun _ _ _ hy hle ↦ hQ hle hy) hmono, fun hy ↦ ⟨hp,
    fun _ hq ↦ hy.isMinOn ⟨Multiobjective.mem_upperImage_of_mem hq.1, hQ hq.2.2 hq.2.1⟩⟩⟩

/-- Existence equivalence between `(\overline{ESP})` and `(\overline{OSP})` solutions. -/
theorem exists_isEspBarOptimal_iff_exists_isOspBarOptimal (hF_nn : ∀ x ∈ X, 0 ≤ F x)
    (hQ : Multiobjective.IsNormalInNonneg Q) (hmono : MonotoneOn S (ospBarFeasibleSet X F Q)) :
    (∃ pStar, IsEspBarOptimal X F Q S pStar) ↔ (∃ yStar, IsOspBarOptimal X F Q S yStar) :=
  ⟨fun ⟨p, hp⟩ ↦ ⟨F p.1, (isEspBarOptimal_iff_isOspBarOptimal hF_nn hQ hmono hp.mem).mp hp⟩,
   fun ⟨y, hy⟩ ↦ by
    obtain ⟨x, hx, hxy⟩ := Multiobjective.mem_upperImage_iff.mp hy.mem_upperImage
    exact ⟨(x, y), (hy.to_isEspBarOptimal_of_isNormalInNonneg hF_nn hQ hmono hx hxy).1⟩⟩

end ProblemAPIs

end ProblemFormulations

/-! ### Shared private helpers for Euclidean models -/

private lemma convex_interval_fin1 (a b : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc a b} :=
  (convex_Icc a b).linear_preimage
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).toLinearMap

private lemma isCompact_Icc01_fin1 :
    IsCompact {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (0 : ℝ) 1} := by
  rw [show {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (0 : ℝ) 1} = cvx1Set from
    Set.ext fun _ ↦ mem_cvx1Set_iff.symm]
  exact isCompact_cvx1Set

private lemma convexOn_affine_fin1 {X : Set (EuclideanSpace ℝ (Fin 1))} (hX : Convex ℝ X)
    (c d : ℝ) : ConvexOn ℝ X (fun x : EuclideanSpace ℝ (Fin 1) ↦ c * x 0 + d) :=
  ⟨hX, fun x _ y _ a b _ _ hab ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hd : (a + b) * d = d := by rw [hab, one_mul]
    linarith⟩

private lemma isConvexMOP_Icc0_fin1 {m : ℕ} {b : ℝ} (hb : 0 ≤ b)
    {F : EuclideanSpace ℝ (Fin 1) → Fin m → ℝ}
    (hF : ∀ i, ConvexOn ℝ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc 0 b} (fun x ↦ F x i))
    (hB : ∀ i, ∃ c : ℝ, ∀ x : EuclideanSpace ℝ (Fin 1), x 0 ∈ Set.Icc 0 b → c ≤ F x i) :
    IsConvexMOP {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc 0 b} F :=
  isConvexMOP_iff.mpr ⟨⟨0, by simp [hb]⟩, convex_interval_fin1 0 b, hF,
    fun i ↦ let ⟨c, hc⟩ := hB i; ⟨c, by rintro _ ⟨x, hx, rfl⟩; exact hc x hx⟩⟩

private lemma mem_box01_iff {y : Fin 2 → ℝ} :
    y ∈ Set.Icc (![0, 0] : Fin 2 → ℝ) ![1, 1] ↔
      (0 ≤ y 0 ∧ y 0 ≤ 1) ∧ (0 ≤ y 1 ∧ y 1 ≤ 1) := by
  simp only [Set.mem_Icc, Pi.le_def, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  tauto

private lemma hasGradientAt_coord0 {m : ℕ} [NeZero m] {g : ℝ → ℝ} {c : ℝ}
    {z : EuclideanSpace ℝ (Fin m)} (hg : HasDerivAt g c (z 0)) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin m) ↦ g (w 0))
      (EuclideanSpace.single 0 c) z := by
  let p : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin m)
  have hcomp := hg.comp_hasFDerivAt z p.hasFDerivAt
  have hclm : (c • p) =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))) (EuclideanSpace.single 0 c) := by
    ext v; simp [p, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  rw [hclm] at hcomp; exact hasGradientAt_iff_hasFDerivAt.mpr hcomp

private lemma isPseudoConvex_linear_fin2 (a b : ℝ) :
    Optimization.IsPseudoConvex (fun z : EuclideanSpace ℝ (Fin 2) ↦ a * z 0 + b * z 1)
      (gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦ a * z 0 + b * z 1)) := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    a • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
      b • (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
  have hL : (fun z : EuclideanSpace ℝ (Fin 2) ↦ a * z 0 + b * z 1) = L := by ext z; simp [L]
  exact Optimization.isPseudoConvex_iff_isPseudoConvexOn_univ.mpr (convexOn_imp_isPseudoConvexOn
    ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith⟩
    fun z _ ↦ by change DifferentiableAt ℝ _ z; rw [hL]; exact L.differentiableAt)

private lemma isNormalInNonneg_box01 :
    Multiobjective.IsNormalInNonneg (Set.Icc (![0, 0] : Fin 2 → ℝ) ![1, 1]) := by
  simpa [show (![0, 0] : Fin 2 → ℝ) = 0 from by ext i; fin_cases i <;> rfl] using
    Multiobjective.isNormalInNonneg_Icc_zero (![1, 1] : Fin 2 → ℝ)

private lemma sdom_linear_fin2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Multiobjective.IsStrictlyMonotoneDomOn (fun y : Fin 2 → ℝ ↦ a * y 0 + b * y 1) Set.univ :=
  Multiobjective.isStrictlyMonotoneDomOn_iff.mpr fun _ _ _ _ h ↦ by
    have h0 := h 0; have h1 := h 1; nlinarith

private lemma mono_linear_fin2 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Monotone (fun y : Fin 2 → ℝ ↦ a * y 0 + b * y 1) := fun _ _ h ↦ by
  have h0 := h 0; have h1 := h 1; nlinarith

private lemma sdom_univ_imp_inc {U : Type*} {m : ℕ} {X : Set U} {F : U → Fin m → ℝ}
    {S : (Fin m → ℝ) → ℝ} (h : Multiobjective.IsStrictlyMonotoneDomOn S Set.univ) :
    IsMonotonicallyIncreasingOn S (outcomeSet X F) :=
  isMonotonicallyIncreasingOn_iff.mpr fun _ _ _ _ hdom ↦
    (Multiobjective.isStrictlyMonotoneDomOn_iff.mp h) (Set.mem_univ _) (Set.mem_univ _) hdom

/-! ### Proposition 3.1: `(SP)` and `(OSP)` reductions, counterexample, and repairs -/

section Prop31

variable {U ι : Type*} {X : Set U} {F : U → ι → ℝ} {Q : Set (ι → ℝ)} {S : (ι → ℝ) → ℝ}

/-- **Proposition 3.1 (forward direction, unconditional)**. -/
theorem IsSpOptimal.to_isOspOptimal {xStar : U} (h : IsSpOptimal X F Q S xStar) :
    IsOspOptimal X F Q S (F xStar) := by
  refine ⟨image_spFeasibleSet_eq_ospFeasibleSet X F Q ▸ Set.mem_image_of_mem F h.mem,
    fun y hy ↦ ?_⟩
  rw [← image_spFeasibleSet_eq_ospFeasibleSet] at hy
  obtain ⟨x, hx, rfl⟩ := hy; exact h.isMinOn hx

/-- Unconditional weak-Pareto lift in Proposition 3.1. -/
theorem IsOspOptimal.mem_weakParetoSet_of_le {yStar : ι → ℝ} (h : IsOspOptimal X F Q S yStar)
    {xStar : U} (hxStar : xStar ∈ X) (hle : F xStar ≤ yStar) :
    xStar ∈ Multiobjective.weakParetoSet X F := by
  rw [Multiobjective.mem_weakParetoSet_iff, Multiobjective.isWeaklyEfficient_iff]
  exact ⟨hxStar, fun x hx hdom ↦ (Multiobjective.mem_weakParetoSet_iff.mp h.mem_weakParetoSet
    ).not_stronglyDominates (mem_outcomeSet_iff.mpr ⟨x, hx, rfl⟩)
      fun i ↦ lt_of_lt_of_le (hdom i) (hle i)⟩

/-- **Repaired Proposition 3.1 (converse via `MonotoneOn`)**. -/
theorem IsOspOptimal.to_isSpOptimal_of_monotoneOn (hmono : MonotoneOn S (outcomeSet X F))
    {yStar : ι → ℝ} (h : IsOspOptimal X F Q S yStar) {xStar : U} (hxStar : xStar ∈ X)
    (hle : F xStar ≤ yStar) (hxQ : F xStar ∈ Q) : IsSpOptimal X F Q S xStar := by
  have hS_le : S (F xStar) ≤ S yStar := hmono (mem_outcomeSet_iff.mpr ⟨xStar, hxStar, rfl⟩)
    (Multiobjective.weakParetoSet_subset _ id h.mem_weakParetoSet) hle
  refine ⟨⟨h.mem_weakParetoSet_of_le hxStar hle, hxQ⟩, fun x hx ↦ hS_le.trans (h.isMinOn ?_)⟩
  rw [← image_spFeasibleSet_eq_ospFeasibleSet]; exact Set.mem_image_of_mem F hx

/-- **Repaired Proposition 3.1 (converse via `IsNondecreasingOn`)**. -/
theorem IsOspOptimal.to_isSpOptimal_of_isNondecreasingOn {m : ℕ} {X : Set U} {F : U → Fin m → ℝ}
    {Q : Set (Fin m → ℝ)} {S : (Fin m → ℝ) → ℝ} (hmono : IsNondecreasingOn S (outcomeSet X F))
    {yStar : Fin m → ℝ} (h : IsOspOptimal X F Q S yStar) {xStar : U} (hxStar : xStar ∈ X)
    (hle : F xStar ≤ yStar) (hxQ : F xStar ∈ Q) : IsSpOptimal X F Q S xStar :=
  h.to_isSpOptimal_of_monotoneOn (isNondecreasingOn_iff_monotoneOn.mp hmono) hxStar hle hxQ

/-- **Repaired Proposition 3.1 (converse via continuity and strict dominance monotonicity)**. -/
theorem IsOspOptimal.to_isSpOptimal_of_continuousOn_isStrictlyMonotoneDomOn
    (hcont : ContinuousOn S (Multiobjective.upperImage X F))
    (hdom : Multiobjective.IsStrictlyMonotoneDomOn S (Multiobjective.upperImage X F))
    {yStar : ι → ℝ} (h : IsOspOptimal X F Q S yStar) {xStar : U} (hxStar : xStar ∈ X)
    (hle : F xStar ≤ yStar) (hxQ : F xStar ∈ Q) : IsSpOptimal X F Q S xStar :=
  h.to_isSpOptimal_of_monotoneOn ((outcomeSet_def X F).symm ▸
    (hdom.monotoneOn_of_continuousOn (Multiobjective.isUpperSet_upperImage X F) hcont).mono
      (Multiobjective.image_subset_upperImage X F)) hxStar hle hxQ

end Prop31

/-- **Proposition 3.1 erratum counterexample**: on `X = [0, 1]`, `F x = ![0, x 0]`,
`Q = [0, 1]^2`, `S y = y 0 - y 1`, `yStar = ![0, 1]`, `xStar = 0`, `IsMonotonicallyIncreasingOn`
and pseudoconvexity hold and `yStar` is `(OSP)`-optimal, yet `xStar` is not `(SP)`-optimal. -/
theorem counterexample_prop3_1_monotonicallyIncreasing :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (0 : ℝ) 1}
    let F : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ := fun x ↦ ![0, x 0]
    let Q : Set (Fin 2 → ℝ) := Set.Icc (![0, 0] : Fin 2 → ℝ) ![1, 1]
    let S : (Fin 2 → ℝ) → ℝ := fun y ↦ y 0 - y 1
    let yStar : Fin 2 → ℝ := ![0, 1]
    let xStar : EuclideanSpace ℝ (Fin 1) := 0
    IsConvexMOP X F ∧ IsCompact X ∧ Convex ℝ Q ∧ Multiobjective.IsNormalInNonneg Q ∧
      IsMonotonicallyIncreasingOn S (outcomeSet X F) ∧
      Optimization.IsPseudoConvex (fun z : EuclideanSpace ℝ (Fin 2) ↦ S z.ofLp)
        (gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦ S z.ofLp)) ∧
      IsOspOptimal X F Q S yStar ∧ xStar ∈ X ∧ F xStar ≤ yStar ∧ F xStar ∈ Q ∧
      xStar ∈ Multiobjective.weakParetoSet X F ∧ ¬ IsSpOptimal X F Q S xStar := by
  intro X F Q S yStar xStar
  let x₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hx₁_wp : x₁ ∈ Multiobjective.weakParetoSet X F :=
    (Multiobjective.mem_weakParetoSet_iff.trans Multiobjective.isWeaklyEfficient_iff).mpr
      ⟨by simp [X, x₁], fun _ _ hdom ↦ lt_irrefl (0 : ℝ)
        (Multiobjective.stronglyDominates_iff.mp hdom 0)⟩
  have hyStar_osp : IsOspOptimal X F Q S yStar := by
    refine ⟨⟨(Multiobjective.mem_weakParetoSet_iff.trans
        Multiobjective.isWeaklyEfficient_iff).mpr ⟨mem_outcomeSet_iff.mpr ⟨x₁, by simp [X, x₁],
          by ext i; fin_cases i <;> simp [F, yStar, x₁]⟩, fun _ hy hdom ↦ by
          obtain ⟨_, -, rfl⟩ := mem_outcomeSet_iff.mp hy
          exact lt_irrefl (0 : ℝ) (Multiobjective.stronglyDominates_iff.mp hdom 0)⟩,
        mem_box01_iff.mpr (by norm_num [yStar])⟩, fun y hy ↦ ?_⟩
    obtain ⟨x, -, rfl⟩ := mem_outcomeSet_iff.mp (Multiobjective.weakParetoSet_subset _ id hy.1)
    have hx1 : x 0 ≤ 1 := by simpa [F] using hy.2.2 1
    change S yStar ≤ S (F x); simp only [S, F, yStar, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  have hle : F xStar ≤ yStar := fun i ↦ by fin_cases i <;> simp [F, xStar, yStar]
  refine ⟨isConvexMOP_Icc0_fin1 zero_le_one (fun i ↦ by
        fin_cases i
        · simpa [F] using convexOn_const (0 : ℝ) (convex_interval_fin1 0 1)
        · simpa [F] using convexOn_affine_fin1 (convex_interval_fin1 0 1) 1 0)
      fun i ↦ ⟨0, fun x hx ↦ by fin_cases i <;> simp [F, hx.1]⟩,
    isCompact_Icc01_fin1, convex_Icc _ _, isNormalInNonneg_box01,
    isMonotonicallyIncreasingOn_iff.mpr fun _ hy₁ _ hy₂ h ↦ by
      obtain ⟨_, -, rfl⟩ := mem_outcomeSet_iff.mp hy₁
      obtain ⟨_, -, rfl⟩ := mem_outcomeSet_iff.mp hy₂
      exact False.elim (lt_irrefl (0 : ℝ) (by simpa [F] using h 0)),
    by simpa [S, sub_eq_add_neg] using isPseudoConvex_linear_fin2 1 (-1), hyStar_osp,
    by simp [X, xStar], hle, mem_box01_iff.mpr (by simp [F, xStar]),
    hyStar_osp.mem_weakParetoSet_of_le (by simp [X, xStar]) hle, fun hsp ↦ ?_⟩
  have hmin := hsp.isMinOn ⟨hx₁_wp, mem_box01_iff.mpr (by simp [F, x₁])⟩
  simp [S, F, xStar, x₁] at hmin; linarith

/-! ### Proposition 3.2: Outcome epigraph structure, noncompact counterexample, and repairs -/

/-- **Proposition 3.2(i)**: `weakParetoSet (outcomeSet X F) id = weakParetoSet (upperImage X F)
id ∩ outcomeSet X F`. -/
theorem weakParetoSet_outcomeSet_eq_weakParetoSet_upperImage_inter {U ι : Type*}
    (X : Set U) (F : U → ι → ℝ) : Multiobjective.weakParetoSet (outcomeSet X F) id =
      Multiobjective.weakParetoSet (Multiobjective.upperImage X F) id ∩ outcomeSet X F := by
  rw [outcomeSet_def, Multiobjective.upperImage_eq_upperImage_image,
    Multiobjective.weakParetoSet_upperImage_id_inter]

/-- **Proposition 3.2(iii) (convexity)**. -/
theorem convex_upperImage {E ι : Type*} [AddCommMonoid E] [Module ℝ E] {X : Set E}
    {F : E → ι → ℝ} (hX : Convex ℝ X) (hF : ∀ i, ConvexOn ℝ X (fun x ↦ F x i)) :
    Convex ℝ (Multiobjective.upperImage X F) := Multiobjective.convex_upperImage hX hF

/-- **Proposition 3.2(iii) (reverse normality)**. -/
theorem isUpperSet_upperImage {U ι : Type*} (X : Set U) (F : U → ι → ℝ) :
    IsUpperSet (Multiobjective.upperImage X F) := Multiobjective.isUpperSet_upperImage X F

/-- **Repaired Proposition 3.2(iii) (closedness)**. -/
theorem isClosed_upperImage {U ι : Type*} [TopologicalSpace U] {X : Set U} {F : U → ι → ℝ}
    (hX : IsCompact X) (hF : ContinuousOn F X) : IsClosed (Multiobjective.upperImage X F) :=
  Multiobjective.isClosed_upperImage_of_isCompact hX hF

/-- **Repaired Proposition 3.2(ii)**: `frontier (upperImage X F) = weakParetoSet (upperImage X F)
id` under compactness of `X` and continuity of `F`. -/
theorem frontier_upperImage_eq_weakParetoSet {U ι : Type*} [TopologicalSpace U] [Finite ι]
    {X : Set U} {F : U → ι → ℝ} (hX : IsCompact X) (hF : ContinuousOn F X) :
    frontier (Multiobjective.upperImage X F) =
      Multiobjective.weakParetoSet (Multiobjective.upperImage X F) id :=
  Multiobjective.frontier_eq_weakParetoSet_of_isClosed_isUpperSet
    (isClosed_upperImage hX hF) (isUpperSet_upperImage X F)

/-- **Proposition 3.2 erratum counterexample**: on `X = {x | 1 ≤ x 0}` and
`F x = ![0, (x 0)⁻¹]`, `IsConvexMOP X F` holds and `F` is smooth on `X`, yet `upperImage X F` is
not closed (`![0, 0] ∈ frontier (upperImage X F) \ upperImage X F`). -/
theorem counterexample_prop3_2_noncompact :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | 1 ≤ x 0}
    let F : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ := fun x ↦ ![0, (x 0)⁻¹]
    IsClosed X ∧ IsConvexMOP X F ∧ ContinuousOn F X ∧
      (∀ i, DifferentiableOn ℝ (fun x ↦ F x i) X) ∧
      ¬ IsClosed (Multiobjective.upperImage X F) ∧
      (![0, 0] : Fin 2 → ℝ) ∈ frontier (Multiobjective.upperImage X F) ∧
      (![0, 0] : Fin 2 → ℝ) ∉ Multiobjective.upperImage X F ∧
      frontier (Multiobjective.upperImage X F) ≠
        Multiobjective.weakParetoSet (Multiobjective.upperImage X F) id := by
  intro X F
  have hX_conv : Convex ℝ X := (convex_Ici (1 : ℝ)).linear_preimage
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).toLinearMap
  have hF_conv : ∀ i, ConvexOn ℝ X (fun x ↦ F x i) := fun i ↦ by
    fin_cases i
    · simpa [F] using convexOn_const (0 : ℝ) hX_conv
    · refine ⟨hX_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
      have hx1 : (1 : ℝ) ≤ x 0 := hx; have hy1 : (1 : ℝ) ≤ y 0 := hy
      have hx_pos : 0 < x 0 := by linarith
      have hy_pos : 0 < y 0 := by linarith
      have hcomb_pos : 0 < a * x 0 + b * y 0 := by nlinarith
      have hprod : 1 ≤ (a * x 0 + b * y 0) * (a * (x 0)⁻¹ + b * (y 0)⁻¹) := by
        have hb_eq : b = 1 - a := by linarith
        subst hb_eq
        have hident : (a * x 0 + (1 - a) * y 0) * (a * (x 0)⁻¹ + (1 - a) * (y 0)⁻¹) - 1 =
            a * (1 - a) * (x 0 - y 0) ^ 2 / (x 0 * y 0) := by
          field_simp [hx_pos.ne', hy_pos.ne']; ring
        have hsq : 0 ≤ a * (1 - a) * (x 0 - y 0) ^ 2 / (x 0 * y 0) :=
          div_nonneg (mul_nonneg (mul_nonneg ha (by linarith)) (sq_nonneg _))
            (mul_pos hx_pos hy_pos).le
        linarith
      have hsc := mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr hcomb_pos.le)
      rw [← mul_assoc, inv_mul_cancel₀ hcomb_pos.ne', one_mul, mul_one] at hsc
      simpa [F, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hsc
  have hF_diff : ∀ i, DifferentiableOn ℝ (fun x ↦ F x i) X := fun i ↦ by
    fin_cases i
    · simp [F]
    · exact (EuclideanSpace.proj (0 : Fin 1) :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).differentiable.differentiableOn.inv
          fun x hx ↦ by change x 0 ≠ 0; have hx1 : (1 : ℝ) ≤ x 0 := hx; linarith
  have h0_nmem : (![0, 0] : Fin 2 → ℝ) ∉ Multiobjective.upperImage X F := fun hmem ↦ by
    obtain ⟨x, hx, hle⟩ := Multiobjective.mem_upperImage_iff.mp hmem
    have h1 : (x 0)⁻¹ ≤ 0 := by simpa [F] using hle 1
    have hx1 : (1 : ℝ) ≤ x 0 := hx
    linarith [inv_pos.mpr (by linarith : 0 < x 0)]
  have h0_cl : (![0, 0] : Fin 2 → ℝ) ∈ closure (Multiobjective.upperImage X F) :=
    mem_closure_iff_seq_limit.mpr ⟨fun k ↦ ![0, 1 / ((k : ℝ) + 1)],
      fun k ↦ Multiobjective.mem_upperImage_iff.mpr
        ⟨EuclideanSpace.single 0 ((k : ℝ) + 1), by simp [X],
          fun i ↦ by fin_cases i <;> simp [F, one_div]⟩,
      tendsto_pi_nhds.mpr fun i ↦ by
        fin_cases i
        · simp
        · exact tendsto_one_div_add_atTop_nhds_zero_nat⟩
  have h0_fr : (![0, 0] : Fin 2 → ℝ) ∈ frontier (Multiobjective.upperImage X F) :=
    ⟨h0_cl, fun hint ↦ h0_nmem (interior_subset hint)⟩
  exact ⟨isClosed_Ici.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0),
    isConvexMOP_iff.mpr ⟨⟨EuclideanSpace.single 0 1, by simp [X]⟩, hX_conv, hF_conv,
      fun i ↦ ⟨0, by rintro _ ⟨x, hx, rfl⟩; fin_cases i
                     · simp [F]
                     · exact inv_nonneg.mpr (by have : (1 : ℝ) ≤ x 0 := hx; linarith)⟩⟩,
    continuousOn_pi.mpr fun i ↦ (hF_diff i).continuousOn, hF_diff,
    fun hcl ↦ h0_nmem (hcl.closure_eq ▸ h0_cl), h0_fr, h0_nmem,
    fun heq ↦ h0_nmem (Multiobjective.weakParetoSet_subset _ id (heq ▸ h0_fr))⟩

/-! ### Proposition 3.3: `(OSP)` and `(OSP+)` reductions, counterexample, and repairs -/

/-- **Proposition 3.3 erratum counterexample**: on `X = [0, 1]`, `F x = ![x 0, 1 - x 0]`,
`Q = convexHull ℝ {![1, 0], ![0, 2]}`, `S y = 10 * y 0 + y 1`, `![1, 0]` is `(OSP)`-optimal yet
`![0, 2] ∈ ospPlusFeasibleSet X F Q` strictly improves `S`. -/
theorem counterexample_prop3_3_without_normal_Q :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (0 : ℝ) 1}
    let F : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ := fun x ↦ ![x 0, 1 - x 0]
    let Q : Set (Fin 2 → ℝ) := convexHull ℝ ({![1, 0], ![0, 2]} : Set (Fin 2 → ℝ))
    let S : (Fin 2 → ℝ) → ℝ := fun y ↦ 10 * y 0 + y 1
    IsConvexMOP X F ∧ IsCompact X ∧ ContinuousOn F X ∧ (∀ x ∈ X, 0 ≤ F x) ∧
      Convex ℝ Q ∧ IsCompact Q ∧ Q ⊆ Set.Ici 0 ∧ ¬ Multiobjective.IsNormalInNonneg Q ∧
      MonotoneOn S (Multiobjective.upperImage X F) ∧
      Multiobjective.IsStrictlyMonotoneDomOn S (Multiobjective.upperImage X F) ∧
      IsMonotonicallyIncreasingOn S (outcomeSet X F) ∧
      Optimization.IsPseudoConvex (fun z : EuclideanSpace ℝ (Fin 2) ↦ S z.ofLp)
        (gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦ S z.ofLp)) ∧
      IsOspOptimal X F Q S ![1, 0] ∧
      (![0, 2] : Fin 2 → ℝ) ∈ ospPlusFeasibleSet X F Q ∧ ¬ IsOspPlusOptimal X F Q S ![1, 0] := by
  intro X F Q S
  have hF_nn : ∀ x ∈ X, 0 ≤ F x := fun x hx i ↦ by
    fin_cases i <;> simp [F] <;> linarith [hx.1, hx.2]
  have hQ_param : Q = (fun θ : ℝ ↦ ![1 - θ, 2 * θ]) '' Set.Icc (0 : ℝ) 1 := by
    rw [show Q = convexHull ℝ {![1, 0], ![0, 2]} from rfl, convexHull_pair, segment_eq_image]
    ext y; simp only [Set.mem_image]
    exact exists_congr fun θ ↦ and_congr_right fun _ ↦ by
      rw [show (1 - θ) • (![1, 0] : Fin 2 → ℝ) + θ • (![0, 2] : Fin 2 → ℝ) = ![1 - θ, 2 * θ] from
        by ext i; fin_cases i
           · simp
           · simp; ring]
  have hQ_not_normal : ¬ Multiobjective.IsNormalInNonneg Q := fun hN ↦ by
    have h02 : (![0, 2] : Fin 2 → ℝ) ∈ Q :=
      hQ_param ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, by ext i; fin_cases i <;> norm_num⟩
    have h01 := hN.mem_of_le (y' := ![0, 1]) h02 (fun i ↦ by fin_cases i <;> norm_num)
      (fun i ↦ by fin_cases i <;> norm_num)
    rw [hQ_param] at h01; obtain ⟨θ, -, hθ⟩ := h01
    linarith [show 1 - θ = 0 from by simpa using congrFun hθ 0,
      show 2 * θ = 1 from by simpa using congrFun hθ 1]
  have hosp : IsOspOptimal X F Q S ![1, 0] := by
    refine ⟨⟨(Multiobjective.mem_weakParetoSet_iff.trans
        Multiobjective.isWeaklyEfficient_iff).mpr ⟨mem_outcomeSet_iff.mpr
          ⟨EuclideanSpace.single 0 1, by simp [X], by ext i; fin_cases i <;> simp [F]⟩,
          fun _ hy hdom ↦ by
            obtain ⟨x, -, rfl⟩ := mem_outcomeSet_iff.mp hy
            have h0 : F x 0 < 1 := hdom 0; have h1 : F x 1 < 0 := hdom 1
            simp only [F, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1; linarith⟩,
        hQ_param ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, by ext i; fin_cases i <;> norm_num⟩⟩,
      fun y hy ↦ ?_⟩
    obtain ⟨x, -, rfl⟩ := mem_outcomeSet_iff.mp (Multiobjective.weakParetoSet_subset _ id hy.1)
    have hyQ := hy.2; rw [hQ_param] at hyQ; obtain ⟨θ, _, hθ⟩ := hyQ
    have h0 : 1 - θ = x 0 := by simpa [F] using congrFun hθ 0
    have h1 : 2 * θ = 1 - x 0 := by simpa [F] using congrFun hθ 1
    have hF10 : F x = ![1, 0] := by ext i; fin_cases i <;> simp [F] <;> linarith
    change S ![1, 0] ≤ S (F x); rw [hF10]
  have h02_ospPlus : (![0, 2] : Fin 2 → ℝ) ∈ ospPlusFeasibleSet X F Q := by
    refine ⟨(Multiobjective.mem_weakParetoSet_iff.trans Multiobjective.isWeaklyEfficient_iff).mpr
      ⟨Multiobjective.mem_upperImage_iff.mpr ⟨0, by simp [X],
          fun i ↦ by fin_cases i <;> norm_num [F]⟩, fun y hy hdom ↦ by
          obtain ⟨x, hx, hxy⟩ := Multiobjective.mem_upperImage_iff.mp hy
          have h0 : (0 : ℝ) ≤ F x 0 := hF_nn x hx 0
          have h1 : F x 0 ≤ y 0 := hxy 0; have h2 : y 0 < 0 := hdom 0; linarith⟩,
      hQ_param ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, by ext i; fin_cases i <;> norm_num⟩⟩
  have hS_sdom : Multiobjective.IsStrictlyMonotoneDomOn S Set.univ := by
    simpa [S] using sdom_linear_fin2 (by norm_num : (0 : ℝ) < 10) one_pos
  refine ⟨isConvexMOP_Icc0_fin1 zero_le_one (fun i ↦ by
        fin_cases i
        · simpa [F] using convexOn_affine_fin1 (convex_interval_fin1 0 1) 1 0
        · simpa [F, sub_eq_add_neg, add_comm] using
            convexOn_affine_fin1 (convex_interval_fin1 0 1) (-1) 1)
      fun i ↦ ⟨0, fun x hx ↦ hF_nn x hx i⟩,
    isCompact_Icc01_fin1, continuousOn_pi.mpr fun i ↦ by
      have hp0 := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
      fin_cases i
      · exact hp0.continuousOn
      · exact (continuous_const.sub hp0).continuousOn,
    hF_nn, convex_convexHull _ _,
    hQ_param ▸ isCompact_Icc.image (continuous_pi fun i ↦ by fin_cases i <;> continuity),
    by rw [hQ_param]; rintro _ ⟨θ, hθ, rfl⟩ i; fin_cases i <;> simp <;> linarith [hθ.1, hθ.2],
    hQ_not_normal, by simpa [S] using (mono_linear_fin2 (by norm_num : (0 : ℝ) ≤ 10)
      zero_le_one).monotoneOn _, hS_sdom.mono (Set.subset_univ _), sdom_univ_imp_inc hS_sdom,
    by simpa [S] using isPseudoConvex_linear_fin2 10 1, hosp, h02_ospPlus, fun hopt ↦ by
      have hle : S ![1, 0] ≤ S ![0, 2] := hopt.isMinOn h02_ospPlus
      simp only [S, Matrix.cons_val_zero, Matrix.cons_val_one] at hle; linarith⟩

section Prop33_34

variable {U ι : Type*} [TopologicalSpace U] [Finite ι] {X : Set U} {F : U → ι → ℝ}
  {Q : Set (ι → ℝ)} {S : (ι → ℝ) → ℝ}

private lemma to_isOspPlusOptimal_aux (hX : IsCompact X) (hF : ContinuousOn F X)
    (hdown : ∀ ⦃y yBar : ι → ℝ⦄, y ∈ outcomeSet X F → yBar ∈ Q → y ≤ yBar → y ∈ Q)
    (hmono : MonotoneOn S (Multiobjective.upperImage X F)) {yStar : ι → ℝ}
    (h : IsOspOptimal X F Q S yStar) : IsOspPlusOptimal X F Q S yStar := by
  have hy_wp : yStar ∈ Multiobjective.weakParetoSet (Multiobjective.upperImage X F) id := by
    have hm := h.mem_weakParetoSet
    rw [weakParetoSet_outcomeSet_eq_weakParetoSet_upperImage_inter] at hm; exact hm.1
  refine ⟨⟨hy_wp, h.mem_Q⟩, fun yBar hyBar ↦ ?_⟩
  rcases isEmpty_or_nonempty ι with _ | _
  · exact le_of_eq (congrArg S (funext fun i ↦ isEmptyElim i))
  · obtain ⟨q, hq_out, hqy⟩ :=
      mem_upperImage_iff_exists_le.mp (Multiobjective.weakParetoSet_subset _ id hyBar.1)
    have hY_cpt : IsCompact (outcomeSet X F) := outcomeSet_def X F ▸ hX.image_of_continuousOn hF
    obtain ⟨y, hy_wp_out, hyq⟩ :=
      Multiobjective.exists_mem_weakParetoSet_le_of_isCompact hY_cpt hq_out
    have hy_out := Multiobjective.weakParetoSet_subset _ id hy_wp_out
    exact (h.isMinOn ⟨hy_wp_out, hdown hy_out hyBar.2 (hyq.trans hqy)⟩).trans
      (hmono (Multiobjective.image_subset_upperImage X F (outcomeSet_def X F ▸ hy_out))
        (Multiobjective.weakParetoSet_subset _ id hyBar.1) (hyq.trans hqy))

/-- **Repaired Proposition 3.3 (forward direction via `IsNormalInNonneg`)**. -/
theorem IsOspOptimal.to_isOspPlusOptimal_of_isNormalInNonneg (hX : IsCompact X)
    (hF : ContinuousOn F X) (hF_nn : ∀ x ∈ X, 0 ≤ F x) (hQ : Multiobjective.IsNormalInNonneg Q)
    (hmono : MonotoneOn S (Multiobjective.upperImage X F)) {yStar : ι → ℝ}
    (h : IsOspOptimal X F Q S yStar) : IsOspPlusOptimal X F Q S yStar :=
  to_isOspPlusOptimal_aux hX hF (fun _ _ hy hyBar hle ↦ by
    obtain ⟨x, hx, rfl⟩ := mem_outcomeSet_iff.mp hy
    exact hQ.mem_of_le hyBar (hF_nn x hx) hle) hmono h

/-- **Repaired Proposition 3.3 (forward direction via `IsLowerSet`)**. -/
theorem IsOspOptimal.to_isOspPlusOptimal_of_isLowerSet (hX : IsCompact X) (hF : ContinuousOn F X)
    (hQ : IsLowerSet Q) (hmono : MonotoneOn S (Multiobjective.upperImage X F))
    {yStar : ι → ℝ} (h : IsOspOptimal X F Q S yStar) : IsOspPlusOptimal X F Q S yStar :=
  to_isOspPlusOptimal_aux hX hF (fun _ _ _ hyBar hle ↦ hQ hle hyBar) hmono h

end Prop33_34

/-- **Proposition 3.3 (converse)**. -/
theorem IsOspPlusOptimal.to_isOspOptimal {U ι : Type*} {X : Set U} {F : U → ι → ℝ}
    {Q : Set (ι → ℝ)} {S : (ι → ℝ) → ℝ}
    (hmono : MonotoneOn S (Multiobjective.upperImage X F)) {yStar qStar : ι → ℝ}
    (h : IsOspPlusOptimal X F Q S yStar) (hqStar : qStar ∈ ospFeasibleSet X F Q)
    (hqy : qStar ≤ yStar) : IsOspOptimal X F Q S qStar := by
  have hSq_le : S qStar ≤ S yStar := hmono
    (Multiobjective.image_subset_upperImage X F
      (outcomeSet_def X F ▸ Multiobjective.weakParetoSet_subset _ id hqStar.1))
    (Multiobjective.weakParetoSet_subset _ id h.mem_weakParetoSet) hqy
  refine ⟨hqStar, fun y hy ↦ hSq_le.trans (h.isMinOn ?_)⟩
  have hm := hy.1; rw [weakParetoSet_outcomeSet_eq_weakParetoSet_upperImage_inter] at hm
  exact ⟨hm.1, hy.2⟩

/-! ### Proposition 3.4: `(OSP+)` vs `(\overline{OSP})` equivalence and counterexample -/

/-- **Repaired Proposition 3.4 (via `IsNormalInNonneg`)**. -/
theorem ospPlusMinSet_eq_ospBarMinSet_of_isNormalInNonneg {U ι : Type*} [TopologicalSpace U]
    [Finite ι] [Nonempty ι] {X : Set U} {F : U → ι → ℝ} {Q : Set (ι → ℝ)} {S : (ι → ℝ) → ℝ}
    (hX : IsCompact X) (hF : ContinuousOn F X) (hF_nn : ∀ x ∈ X, 0 ≤ F x)
    (hQ : Multiobjective.IsNormalInNonneg Q) (hmono : MonotoneOn S (ospBarFeasibleSet X F Q))
    (hstrict : Multiobjective.IsStrictlyMonotoneDomOn S (ospBarFeasibleSet X F Q)) :
    {y | IsOspPlusOptimal X F Q S y} = {y | IsOspBarOptimal X F Q S y} := by
  have heq := Multiobjective.minSet_weakParetoSet_inter_eq_of_isNormalInNonneg
    (isClosed_upperImage hX hF) (isUpperSet_upperImage X F)
    (Multiobjective.upperImage_subset_Ici_zero hF_nn) hQ hmono hstrict
  simpa [Set.ext_iff, isOspPlusOptimal_def, isOspBarOptimal_def, ospPlusFeasibleSet_def,
    ospBarFeasibleSet_def] using heq

/-- **Repaired Proposition 3.4 (via `IsLowerSet`)**. -/
theorem ospPlusMinSet_eq_ospBarMinSet_of_isLowerSet {U ι : Type*} [TopologicalSpace U] [Finite ι]
    [Nonempty ι] {X : Set U} {F : U → ι → ℝ} {Q : Set (ι → ℝ)} {S : (ι → ℝ) → ℝ}
    (hX : IsCompact X) (hF : ContinuousOn F X) (hQ : IsLowerSet Q)
    (hmono : MonotoneOn S (ospBarFeasibleSet X F Q))
    (hstrict : Multiobjective.IsStrictlyMonotoneDomOn S (ospBarFeasibleSet X F Q)) :
    {y | IsOspPlusOptimal X F Q S y} = {y | IsOspBarOptimal X F Q S y} := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hbdd : BddBelow ((fun y : ι → ℝ ↦ y i₀) '' Multiobjective.upperImage X F) := by
    rcases X.eq_empty_or_nonempty with rfl | _
    · exact ⟨0, by rintro _ ⟨_, hy, rfl⟩
                   exact (Multiobjective.mem_upperImage_iff.mp hy).choose_spec.1.elim⟩
    · obtain ⟨m, hm⟩ := ((hX.image_of_continuousOn hF).image (continuous_apply i₀)).bddBelow
      exact ⟨m, by rintro _ ⟨y, hy, rfl⟩
                   obtain ⟨x, hx, hxy⟩ := Multiobjective.mem_upperImage_iff.mp hy
                   exact (hm ⟨F x, ⟨x, hx, rfl⟩, rfl⟩).trans (hxy i₀)⟩
  have heq := Multiobjective.minSet_weakParetoSet_inter_eq_of_isLowerSet
    (isClosed_upperImage hX hF) (isUpperSet_upperImage X F) hbdd hQ hmono hstrict
  simpa [Set.ext_iff, isOspPlusOptimal_def, isOspBarOptimal_def, ospPlusFeasibleSet_def,
    ospBarFeasibleSet_def] using heq

/-- **Proposition 3.4 erratum counterexample**: on `X = [0, 1]`, `F x = ![x 0 - 1]`,
`Q = Set.Icc 0 1`, `S y = y 0`, `0` is `(\overline{OSP})`-optimal, `ospPlusFeasibleSet = ∅`. -/
theorem counterexample_prop3_4_negative_outcome :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (0 : ℝ) 1}
    let F : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ := fun x ↦ ![x 0 - 1]
    let Q : Set (Fin 1 → ℝ) := Set.Icc (0 : Fin 1 → ℝ) 1
    let S : (Fin 1 → ℝ) → ℝ := fun y ↦ y 0
    IsConvexMOP X F ∧ IsCompact X ∧ ContinuousOn F X ∧ Multiobjective.IsNormalInNonneg Q ∧
      Convex ℝ Q ∧ IsMonotonicallyIncreasingOn S (outcomeSet X F) ∧
      MonotoneOn S (Multiobjective.upperImage X F) ∧
      Multiobjective.IsStrictlyMonotoneDomOn S (Multiobjective.upperImage X F) ∧
      IsOspBarOptimal X F Q S 0 ∧ ospPlusFeasibleSet X F Q = ∅ ∧
      {y | IsOspPlusOptimal X F Q S y} ≠ {y | IsOspBarOptimal X F Q S y} := by
  intro X F Q S
  have hS_sdom : Multiobjective.IsStrictlyMonotoneDomOn S Set.univ :=
    Multiobjective.isStrictlyMonotoneDomOn_iff.mpr fun _ _ _ _ h ↦ h 0
  have h0_ospBar : IsOspBarOptimal X F Q S 0 :=
    ⟨⟨Multiobjective.mem_upperImage_iff.mpr ⟨0, by simp [X],
      fun i ↦ by rw [Subsingleton.elim i 0]; norm_num [F]⟩, ⟨le_rfl, fun _ ↦ zero_le_one⟩⟩,
      fun y hy ↦ hy.2.1 0⟩
  have hospPlus_empty : ospPlusFeasibleSet X F Q = ∅ := Set.eq_empty_iff_forall_notMem.mpr
    fun y hy ↦ by
      have hneg1 : (![-1] : Fin 1 → ℝ) ∈ Multiobjective.upperImage X F :=
        Multiobjective.mem_upperImage_iff.mpr ⟨0, by simp [X], fun i ↦ by
          rw [Subsingleton.elim i 0]; norm_num [F]⟩
      refine (Multiobjective.mem_weakParetoSet_iff.mp hy.1).not_stronglyDominates hneg1
        (Multiobjective.stronglyDominates_iff.mpr fun i ↦ ?_)
      rw [Subsingleton.elim i 0]; have hy0 : 0 ≤ y 0 := hy.2.1 0
      change (-1 : ℝ) < y 0; linarith
  refine ⟨isConvexMOP_Icc0_fin1 zero_le_one (fun i ↦ by
        rw [Subsingleton.elim i 0]
        simpa [F, sub_eq_add_neg] using convexOn_affine_fin1 (convex_interval_fin1 0 1) 1 (-1))
      fun i ↦ ⟨-1, fun x hx ↦ by rw [Subsingleton.elim i 0]; simp [F]; linarith [hx.1]⟩,
    isCompact_Icc01_fin1, continuousOn_pi.mpr fun i ↦ by
      rw [Subsingleton.elim i 0]
      exact ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).sub continuous_const).continuousOn,
    Multiobjective.isNormalInNonneg_Icc_zero 1, convex_Icc _ _, sdom_univ_imp_inc hS_sdom,
    fun _ _ _ _ h ↦ h 0, hS_sdom.mono (Set.subset_univ _), h0_ospBar, hospPlus_empty,
    fun heq ↦ by
      have hmem : (0 : Fin 1 → ℝ) ∈ {y | IsOspBarOptimal X F Q S y} := h0_ospBar
      rw [← heq] at hmem; have h0 : (0 : Fin 1 → ℝ) ∈ ospPlusFeasibleSet X F Q := hmem.mem
      rw [hospPlus_empty] at h0; exact h0⟩

/-! ### Proposition 3.5: Convexity, pseudoconvexity, counterexamples, and repairs -/

/-- **Proposition 3.5 (`(\overline{OSP})` feasible-set convexity)**. -/
theorem convex_ospBarFeasibleSet {E ι : Type*} [AddCommMonoid E] [Module ℝ E] {X : Set E}
    {F : E → ι → ℝ} {Q : Set (ι → ℝ)} (hX : Convex ℝ X)
    (hF : ∀ i, ConvexOn ℝ X (fun x ↦ F x i)) (hQ : Convex ℝ Q) :
    Convex ℝ (ospBarFeasibleSet X F Q) := (convex_upperImage hX hF).inter hQ

/-- **Proposition 3.5 (`(\overline{ESP})` feasible-set convexity)**. -/
theorem convex_espBarFeasibleSet {E ι : Type*} [AddCommMonoid E] [Module ℝ E] {X : Set E}
    {F : E → ι → ℝ} {Q : Set (ι → ℝ)} (hX : Convex ℝ X)
    (hF : ∀ i, ConvexOn ℝ X (fun x ↦ F x i)) (hQ : Convex ℝ Q) :
    Convex ℝ (espBarFeasibleSet X F Q) := fun _ hp₁ _ hp₂ _ _ ha hb hab ↦
  ⟨hX hp₁.1 hp₂.1 ha hb hab, hQ hp₁.2.1 hp₂.2.1 ha hb hab, fun i ↦
    ((hF i).2 hp₁.1 hp₂.1 ha hb hab).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hp₁.2.2 i) ha)
        (mul_le_mul_of_nonneg_left (hp₂.2.2 i) hb))⟩

/-- Hilbert-product feasible set for `(\overline{ESP})`. -/
def espBarL2FeasibleSet {n m : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (Q : Set (Fin m → ℝ)) :
    Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :=
  {p | p.ofLp.1 ∈ X ∧ p.ofLp.2.ofLp ∈ Q ∧ F p.ofLp.1 ≤ p.ofLp.2.ofLp}
/-- Definitional equality for `espBarL2FeasibleSet`. -/
theorem espBarL2FeasibleSet_def {n m : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (Q : Set (Fin m → ℝ)) :
    espBarL2FeasibleSet X F Q =
      {p | p.ofLp.1 ∈ X ∧ p.ofLp.2.ofLp ∈ Q ∧ F p.ofLp.1 ≤ p.ofLp.2.ofLp} := by rfl
/-- Membership characterization for `espBarL2FeasibleSet`. -/
@[simp, grind =] theorem mem_espBarL2FeasibleSet_iff {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {Q : Set (Fin m → ℝ)} {p : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))} :
    p ∈ espBarL2FeasibleSet X F Q ↔
      p.ofLp.1 ∈ X ∧ p.ofLp.2.ofLp ∈ Q ∧ F p.ofLp.1 ≤ p.ofLp.2.ofLp := by rfl
/-- Convexity of `espBarL2FeasibleSet X F Q`. -/
theorem convex_espBarL2FeasibleSet {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {Q : Set (Fin m → ℝ)}
    (hX : Convex ℝ X) (hF : ∀ i, ConvexOn ℝ X (fun x ↦ F x i)) (hQ : Convex ℝ Q) :
    Convex ℝ (espBarL2FeasibleSet X F Q) := fun _ hp₁ _ hp₂ _ _ ha hb hab ↦
  ⟨hX hp₁.1 hp₂.1 ha hb hab, hQ hp₁.2.1 hp₂.2.1 ha hb hab, fun i ↦
    ((hF i).2 hp₁.1 hp₂.1 ha hb hab).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hp₁.2.2 i) ha)
        (mul_le_mul_of_nonneg_left (hp₂.2.2 i) hb))⟩

/-- **Proposition 3.5 (`(\overline{OSP})` pseudoconvexity)**. -/
theorem isPseudoConvexOn_ospBar {U : Type*} {m : ℕ} {X : Set U} {F : U → Fin m → ℝ}
    {Q : Set (Fin m → ℝ)} {S : (Fin m → ℝ) → ℝ}
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hpc : Optimization.IsPseudoConvexOn (WithLp.ofLp ⁻¹' Multiobjective.upperImage X F)
      (fun z : EuclideanSpace ℝ (Fin m) ↦ S z.ofLp) g) :
    Optimization.IsPseudoConvexOn (WithLp.ofLp ⁻¹' ospBarFeasibleSet X F Q)
      (fun z : EuclideanSpace ℝ (Fin m) ↦ S z.ofLp) g :=
  hpc.mono (Set.preimage_mono Set.inter_subset_left)

/-- Monotonicity on `U ∈ 𝓝 y` implies `0 ≤ gradient (fun z ↦ S z.ofLp) (WithLp.toLp 2 y) i`. -/
theorem nonneg_gradient_of_monotoneOn_nhds {m : ℕ} {U : Set (Fin m → ℝ)} {S : (Fin m → ℝ) → ℝ}
    {y : Fin m → ℝ} (hU : U ∈ 𝓝 y) (hmono : MonotoneOn S U)
    (hdiff : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin m) ↦ S z.ofLp)
      (WithLp.toLp 2 y)) (i : Fin m) :
    0 ≤ gradient (fun z : EuclideanSpace ℝ (Fin m) ↦ S z.ofLp) (WithLp.toLp 2 y) i := by
  let S_L2 : EuclideanSpace ℝ (Fin m) → ℝ := fun z ↦ S z.ofLp
  let eᵢ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i 1
  let γ : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ WithLp.toLp 2 y + t • eᵢ
  have hγ : HasDerivAt γ eᵢ 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const eᵢ).const_add (WithLp.toLp 2 y)
  have hcomp : HasDerivAt (fun t ↦ S_L2 (γ t)) (gradient S_L2 (WithLp.toLp 2 y) i) 0 := by
    have h1 := (hasGradientAt_iff_hasFDerivAt.mp hdiff.hasGradientAt).comp_hasDerivAt_of_eq 0 hγ
      (by simp [γ])
    have hinner : ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)))
        (gradient S_L2 (WithLp.toLp 2 y))) eᵢ = gradient S_L2 (WithLp.toLp 2 y) i := by
      rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
      dsimp only [eᵢ]; rw [EuclideanSpace.inner_single_left]; simp
    rwa [hinner] at h1
  have hγ0 : (γ 0).ofLp = y := by ext j; simp [γ]
  have htend : Tendsto (fun t : ℝ ↦ (γ t).ofLp) (𝓝[>] 0) (𝓝 y) := by
    rw [← hγ0]
    exact (((EuclideanSpace.equiv (Fin m) ℝ).continuous.comp (continuous_const.add
      (continuous_id.smul continuous_const))).continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
  refine ge_of_tendsto hcomp.tendsto_slope_zero_right ?_
  filter_upwards [htend.eventually hU, self_mem_nhdsWithin] with t htU ht_pos
  have hle : y ≤ (γ t).ofLp := fun j ↦ by
    classical
    simp only [γ, eᵢ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    split_ifs
    · linarith [show (0 : ℝ) < t from ht_pos]
    · simp
  exact smul_nonneg (inv_nonneg.mpr (le_of_lt ht_pos))
    (by simpa [S_L2, hγ0] using sub_nonneg.mpr (hmono (mem_of_mem_nhds hU) htU hle))

private lemma hasGradientAt_comp_obj {n m : ℕ} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {S : (Fin m → ℝ) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hF : ∀ i, DifferentiableAt ℝ (fun u ↦ F u i) x)
    (hS : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin m) ↦ S z.ofLp)
      (WithLp.toLp 2 (F x))) :
    HasGradientAt (fun u ↦ S (F u)) (∑ i : Fin m,
      gradient (fun z : EuclideanSpace ℝ (Fin m) ↦ S z.ofLp) (WithLp.toLp 2 (F x)) i •
        gradient (fun u ↦ F u i) x) x := by
  let gS := gradient (fun z : EuclideanSpace ℝ (Fin m) ↦ S z.ofLp) (WithLp.toLp 2 (F x))
  let gF := fun i ↦ gradient (fun u ↦ F u i) x
  let e := (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap
  have hcomp := (hasGradientAt_iff_hasFDerivAt.mp hS.hasGradientAt).comp x
    (e.hasFDerivAt.comp x (hasFDerivAt_pi.mpr fun i ↦
      hasGradientAt_iff_hasFDerivAt.mp (hF i).hasGradientAt))
  have hclm : ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))) gS).comp
        (e.comp (ContinuousLinearMap.pi fun i ↦
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) (gF i))) =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) (∑ i : Fin m, gS i • gF i) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply, e,
      ContinuousLinearEquiv.coe_coe, sum_inner, real_inner_smul_left]
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, mul_comm (gS i)]; rfl
  rw [hclm] at hcomp; exact hasGradientAt_iff_hasFDerivAt.mpr hcomp

/-- Chain-rule gradient formula for `x ↦ S (F x)` on `EuclideanSpace ℝ (Fin n)`. -/
theorem gradient_comp_obj {n m : ℕ} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {S : (Fin m → ℝ) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hF : ∀ i, DifferentiableAt ℝ (fun u ↦ F u i) x)
    (hS : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin m) ↦ S z.ofLp)
      (WithLp.toLp 2 (F x))) : gradient (fun u ↦ S (F u)) x = ∑ i : Fin m,
    gradient (fun z : EuclideanSpace ℝ (Fin m) ↦ S z.ofLp) (WithLp.toLp 2 (F x)) i •
      gradient (fun u ↦ F u i) x := (hasGradientAt_comp_obj hF hS).gradient

/-- Explicit product-space gradient formula for `p ↦ S (F p.ofLp.1)`. -/
theorem gradient_espBarL2_eq {n m : ℕ} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {S : (Fin m → ℝ) → ℝ} {p : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hF : ∀ i, DifferentiableAt ℝ (fun u ↦ F u i) p.ofLp.1)
    (hS : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin m) ↦ S z.ofLp)
      (WithLp.toLp 2 (F p.ofLp.1))) :
    gradient (fun q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦
        S (F q.ofLp.1)) p = WithLp.toLp 2 (∑ i : Fin m,
      gradient (fun z : EuclideanSpace ℝ (Fin m) ↦ S z.ofLp) (WithLp.toLp 2 (F p.ofLp.1)) i •
        gradient (fun u ↦ F u i) p.ofLp.1, 0) := by
  let g₁ := ∑ i : Fin m,
    gradient (fun z : EuclideanSpace ℝ (Fin m) ↦ S z.ofLp) (WithLp.toLp 2 (F p.ofLp.1)) i •
      gradient (fun u ↦ F u i) p.ofLp.1
  let fstL := WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))
  have hcomp := (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_comp_obj hF hS)).comp p
    fstL.hasFDerivAt
  have hclm : ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) g₁).comp fstL =
      (InnerProductSpace.toDual ℝ
        (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))))
        (WithLp.toLp 2 (g₁, (0 : EuclideanSpace ℝ (Fin m)))) := by
    ext v; simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
      WithLp.prod_inner_apply, inner_zero_left, add_zero, fstL, WithLp.fstL_apply]; rfl
  rw [hclm] at hcomp; exact (hasGradientAt_iff_hasFDerivAt.mpr hcomp).gradient

private lemma inner_gradient_sub_le_of_convexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {X : Set E} {f : E → ℝ}
    (hf : ConvexOn ℝ X f) {x₁ x₂ : E} (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X)
    (hdiff : DifferentiableAt ℝ f x₁) : inner ℝ (gradient f x₁) (x₂ - x₁) ≤ f x₂ - f x₁ := by
  have hγ : HasDerivAt (fun t : ℝ ↦ x₁ + t • (x₂ - x₁)) (x₂ - x₁) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x₂ - x₁)).const_add x₁
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (x₁ + t • (x₂ - x₁)))
      (inner ℝ (gradient f x₁) (x₂ - x₁)) 0 := by
    have hfd := (hasGradientAt_iff_hasFDerivAt.mp hdiff.hasGradientAt).comp_hasDerivAt_of_eq 0
      hγ (by simp)
    rwa [InnerProductSpace.toDual_apply_apply] at hfd
  refine le_of_tendsto hcomp.tendsto_slope_zero_right ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have hpt : x₁ + t • (x₂ - x₁) = t • x₂ + (1 - t) • x₁ := by module
  have hineq := hf.2 hx₂ hx₁ ht.1.le (sub_nonneg.mpr ht.2.le) (by ring)
  rw [← hpt] at hineq; simp only [smul_eq_mul] at hineq
  rw [zero_add, zero_smul, add_zero, smul_eq_mul, inv_mul_eq_div, div_le_iff₀ ht.1]; linarith

/-- **Repaired Proposition 3.5 (`(\overline{ESP})` pseudoconvexity)**. -/
theorem isPseudoConvexOn_espBar {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {Q : Set (Fin m → ℝ)} {S : (Fin m → ℝ) → ℝ}
    (hF_conv : ∀ i, ConvexOn ℝ X (fun x ↦ F x i))
    (hF_diff : ∀ x ∈ X, ∀ i, DifferentiableAt ℝ (fun u ↦ F u i) x)
    (hS_diff : ∀ y ∈ outcomeSet X F,
      DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin m) ↦ S z.ofLp) (WithLp.toLp 2 y))
    (hS_pc : Optimization.IsPseudoConvexOn (WithLp.ofLp ⁻¹' outcomeSet X F)
      (fun z : EuclideanSpace ℝ (Fin m) ↦ S z.ofLp)
      (gradient (fun z : EuclideanSpace ℝ (Fin m) ↦ S z.ofLp)))
    (hS_grad_nn : ∀ y ∈ outcomeSet X F, ∀ i,
      0 ≤ gradient (fun z : EuclideanSpace ℝ (Fin m) ↦ S z.ofLp) (WithLp.toLp 2 y) i) :
    Optimization.IsPseudoConvexOn (espBarL2FeasibleSet X F Q)
      (fun p ↦ S (F p.ofLp.1)) (gradient (fun p ↦ S (F p.ofLp.1))) := by
  intro p₁ hp₁ p₂ hp₂ hinner
  have hFx₁ : F p₁.ofLp.1 ∈ outcomeSet X F := mem_outcomeSet_iff.mpr ⟨p₁.ofLp.1, hp₁.1, rfl⟩
  have hFx₂ : F p₂.ofLp.1 ∈ outcomeSet X F := mem_outcomeSet_iff.mpr ⟨p₂.ofLp.1, hp₂.1, rfl⟩
  rw [gradient_espBarL2_eq (hF_diff p₁.ofLp.1 hp₁.1) (hS_diff (F p₁.ofLp.1) hFx₁),
    WithLp.prod_inner_apply] at hinner
  simp only [WithLp.ofLp_sub, Prod.fst_sub, inner_zero_left, add_zero, sum_inner,
    real_inner_smul_left] at hinner
  let gS := gradient (fun z : EuclideanSpace ℝ (Fin m) ↦ S z.ofLp) (WithLp.toLp 2 (F p₁.ofLp.1))
  have hinner_S : 0 ≤ inner ℝ gS (WithLp.toLp 2 (F p₂.ofLp.1) - WithLp.toLp 2 (F p₁.ofLp.1)) := by
    rw [PiLp.inner_apply]
    refine (hinner.trans (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (inner_gradient_sub_le_of_convexOn (hF_conv i) hp₁.1 hp₂.1 (hF_diff p₁.ofLp.1 hp₁.1 i))
      (hS_grad_nn (F p₁.ofLp.1) hFx₁ i))).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, mul_comm]
  exact hS_pc (WithLp.toLp 2 (F p₁.ofLp.1)) hFx₁ (WithLp.toLp 2 (F p₂.ofLp.1)) hFx₂ hinner_S

/-- **Proposition 3.5 erratum counterexample (proof)**: on `X = [0, 2]`, `F x = ![x 0]`,
`S y = -(y 0 + 1)⁻¹`, `IsConvexMOP X F` holds and `S` is smooth, strictly increasing, and
pseudoconvex on `upperImage X F`, yet `x ↦ S (F x)` is not convex on `X`. -/
theorem counterexample_prop3_5_comp_not_convex :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (0 : ℝ) 2}
    let F : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ := fun x ↦ ![x 0]
    let S : (Fin 1 → ℝ) → ℝ := fun y ↦ -(y 0 + 1)⁻¹
    IsConvexMOP X F ∧ (∀ y ∈ Multiobjective.upperImage X F,
        DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ S z.ofLp) (WithLp.toLp 2 y)) ∧
      MonotoneOn S (Multiobjective.upperImage X F) ∧
      Multiobjective.IsStrictlyMonotoneDomOn S (Multiobjective.upperImage X F) ∧
      IsMonotonicallyIncreasingOn S (outcomeSet X F) ∧
      Optimization.IsPseudoConvexOn (WithLp.ofLp ⁻¹' Multiobjective.upperImage X F)
        (fun z : EuclideanSpace ℝ (Fin 1) ↦ S z.ofLp)
        (gradient (fun z : EuclideanSpace ℝ (Fin 1) ↦ S z.ofLp)) ∧
      ¬ ConvexOn ℝ X (fun x ↦ S (F x)) := by
  intro X F S
  have hup_nn : ∀ y ∈ Multiobjective.upperImage X F, 0 ≤ y 0 := fun y hy ↦ by
    obtain ⟨x, hx, hxy⟩ := Multiobjective.mem_upperImage_iff.mp hy; exact hx.1.trans (hxy 0)
  have hgrad : ∀ z : EuclideanSpace ℝ (Fin 1), -1 < z 0 →
      HasGradientAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ S w.ofLp)
        (EuclideanSpace.single 0 ((z 0 + 1) ^ 2)⁻¹) z := fun z hz ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -(t + 1)⁻¹) (((z 0 + 1) ^ 2)⁻¹) (z 0) := by
      convert (((hasDerivAt_id' (z 0)).add_const (1 : ℝ)).inv (by linarith)).neg using 1; ring
    exact hasGradientAt_coord0 h1
  have hS_mono : MonotoneOn S (Multiobjective.upperImage X F) := fun y₁ hy₁ _ _ hle ↦
    neg_le_neg (inv_anti₀ (by linarith [hup_nn y₁ hy₁]) (by linarith [hle 0]))
  have hS_sdom : Multiobjective.IsStrictlyMonotoneDomOn S (Multiobjective.upperImage X F) :=
    Multiobjective.isStrictlyMonotoneDomOn_iff.mpr fun y₁ hy₁ _ _ hdom ↦
      neg_lt_neg (inv_strictAnti₀ (by linarith [hup_nn y₁ hy₁]) (by linarith [hdom 0]))
  refine ⟨isConvexMOP_Icc0_fin1 (by norm_num) (fun i ↦ by
        rw [Subsingleton.elim i 0]
        simpa [F] using convexOn_affine_fin1 (convex_interval_fin1 0 2) 1 0)
      fun i ↦ ⟨0, fun x hx ↦ by rw [Subsingleton.elim i 0]; exact hx.1⟩,
    fun y hy ↦ (hgrad (WithLp.toLp 2 y) (by linarith [hup_nn y hy])).differentiableAt,
    hS_mono, hS_sdom, isMonotonicallyIncreasingOn_iff.mpr fun _ hy₁ _ hy₂ hdom ↦
      (Multiobjective.isStrictlyMonotoneDomOn_iff.mp hS_sdom)
        (Multiobjective.image_subset_upperImage X F (outcomeSet_def X F ▸ hy₂))
        (Multiobjective.image_subset_upperImage X F (outcomeSet_def X F ▸ hy₁)) hdom,
    fun z₁ hz₁ z₂ hz₂ hinner ↦ by
      have hz1_pos : 0 < z₁ 0 + 1 := by linarith [hup_nn z₁.ofLp hz₁]
      rw [(hgrad z₁ (by linarith)).gradient, EuclideanSpace.inner_single_left, starRingEnd_apply,
        star_trivial, PiLp.sub_apply] at hinner
      have hdiff_nn : 0 ≤ z₂ 0 - z₁ 0 :=
        (mul_nonneg_iff_of_pos_left (inv_pos.mpr (sq_pos_of_pos hz1_pos))).mp hinner
      exact hS_mono hz₁ hz₂ fun i ↦ by rw [Subsingleton.elim i 0]; linarith,
    fun hconv ↦ by
      let x₂ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 2
      have hineq := hconv.2 (by simp [X] : (0 : EuclideanSpace ℝ (Fin 1)) ∈ X)
        (by simp [X, x₂] : x₂ ∈ X) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have hmid : (((1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 1)) + (1 / 2 : ℝ) • x₂) 0) = 1 := by
        simp [x₂]
      simp only [F, S, Matrix.cons_val_zero, hmid, PiLp.zero_apply, smul_eq_mul,
        show x₂ 0 = 2 from by simp [x₂]] at hineq
      norm_num at hineq⟩

/-- **Proposition 3.5 erratum counterexample (statement)**: on `X = [0, 1]`,
`F x = ![x 0 ^ 2, 1 - x 0]`, `Q = [0, 1]^2`, `S y = -(y 0 + 1) ^ 2`, `IsConvexMOP X F`, `F` and
`S` are smooth, `S` is pseudoconvex and `IsMonotonicallyIncreasingOn` on `outcomeSet X F`,
yet `(\overline{ESP})` fails pseudoconvexity at `x = 0` vs `x' = 1`. -/
theorem counterexample_prop3_5_literal_espBar_not_pseudoconvex :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (0 : ℝ) 1}
    let F : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ := fun x ↦ ![x 0 ^ 2, 1 - x 0]
    let Q : Set (Fin 2 → ℝ) := Set.Icc (![0, 0] : Fin 2 → ℝ) ![1, 1]
    let S : (Fin 2 → ℝ) → ℝ := fun y ↦ -(y 0 + 1) ^ 2
    IsConvexMOP X F ∧ Convex ℝ Q ∧ (∀ i, Differentiable ℝ (fun x ↦ F x i)) ∧
      (∀ z : EuclideanSpace ℝ (Fin 2), DifferentiableAt ℝ (fun w ↦ S w.ofLp) z) ∧
      IsMonotonicallyIncreasingOn S (outcomeSet X F) ∧
      Optimization.IsPseudoConvexOn (WithLp.ofLp ⁻¹' outcomeSet X F)
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ S z.ofLp)
        (gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦ S z.ofLp)) ∧
      ¬ Optimization.IsPseudoConvexOn (espBarL2FeasibleSet X F Q)
        (fun p ↦ S (F p.ofLp.1)) (gradient (fun p ↦ S (F p.ofLp.1))) := by
  intro X F Q S
  have hF_diff : ∀ i, Differentiable ℝ (fun x ↦ F x i) := fun i ↦ by
    have hp0 : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).differentiable
    fin_cases i
    · exact hp0.pow 2
    · exact (differentiable_const 1).sub hp0
  have hS_grad : ∀ z : EuclideanSpace ℝ (Fin 2),
      HasGradientAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ S w.ofLp)
        (EuclideanSpace.single 0 (-2 * (z 0 + 1))) z := fun z ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -(t + 1) ^ 2) (-2 * (z 0 + 1)) (z 0) := by
      simpa [mul_comm, mul_assoc] using
        (((hasDerivAt_id (z 0)).add_const (1 : ℝ)).fun_pow 2).fun_neg
    exact hasGradientAt_coord0 h1
  refine ⟨isConvexMOP_Icc0_fin1 zero_le_one (fun i ↦ by
        fin_cases i
        · refine ⟨convex_interval_fin1 0 1, fun x _ y _ a b ha hb hab ↦ ?_⟩
          simp only [F, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          change (a * x 0 + b * y 0) ^ 2 ≤ a * x 0 ^ 2 + b * y 0 ^ 2
          have hb_eq : b = 1 - a := by linarith
          have hsq : (a * x 0 + b * y 0) ^ 2 - (a * x 0 ^ 2 + b * y 0 ^ 2) =
              -(a * b * (x 0 - y 0) ^ 2) := by subst hb_eq; ring
          nlinarith [mul_nonneg ha hb, sq_nonneg (x 0 - y 0)]
        · simpa [F, sub_eq_add_neg, add_comm] using
            convexOn_affine_fin1 (convex_interval_fin1 0 1) (-1) 1)
      fun i ↦ ⟨0, fun x hx ↦ by
        fin_cases i
        · exact sq_nonneg _
        · simp [F]; linarith [hx.2]⟩,
    convex_Icc _ _, hF_diff, fun z ↦ (hS_grad z).differentiableAt,
    isMonotonicallyIncreasingOn_iff.mpr fun _ hy₁ _ hy₂ hdom ↦ by
      obtain ⟨x₁, hx₁, rfl⟩ := mem_outcomeSet_iff.mp hy₁
      obtain ⟨x₂, hx₂, rfl⟩ := mem_outcomeSet_iff.mp hy₂
      have h0 : x₂ 0 ^ 2 < x₁ 0 ^ 2 := by simpa [F] using hdom 0
      have h1 : 1 - x₂ 0 < 1 - x₁ 0 := by simpa [F] using hdom 1
      have hlt : x₁ 0 < x₂ 0 := by linarith
      nlinarith [hx₁.1, hx₂.1],
    fun z₁ hz₁ z₂ hz₂ hinner ↦ by
      obtain ⟨x₁, -, hx₁⟩ := mem_outcomeSet_iff.mp hz₁
      obtain ⟨x₂, -, hx₂⟩ := mem_outcomeSet_iff.mp hz₂
      have hz1_nn : 0 ≤ z₁ 0 := by
        have h0 := congrFun hx₁ 0; simp only [F, Matrix.cons_val_zero] at h0
        rw [← h0]; exact sq_nonneg _
      have hz2_nn : 0 ≤ z₂ 0 := by
        have h0 := congrFun hx₂ 0; simp only [F, Matrix.cons_val_zero] at h0
        rw [← h0]; exact sq_nonneg _
      rw [(hS_grad z₁).gradient, EuclideanSpace.inner_single_left, starRingEnd_apply,
        star_trivial, PiLp.sub_apply] at hinner
      have hz_le : z₂ 0 ≤ z₁ 0 := by nlinarith
      change S z₁.ofLp ≤ S z₂.ofLp; dsimp only [S]; nlinarith,
    fun hpc ↦ by
      let p₁ : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) :=
        WithLp.toLp 2 (0, WithLp.toLp 2 ![0, 1])
      let p₂ : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) :=
        WithLp.toLp 2 (EuclideanSpace.single 0 1, WithLp.toLp 2 ![1, 0])
      have hgradF0 : gradient (fun u : EuclideanSpace ℝ (Fin 1) ↦ F u 0) 0 = 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (0 : ℝ) ((0 : EuclideanSpace ℝ (Fin 1)) 0) := by
          simpa using (hasDerivAt_id (0 : ℝ)).fun_pow 2
        have hg : HasGradientAt (fun u : EuclideanSpace ℝ (Fin 1) ↦ F u 0)
            (EuclideanSpace.single 0 0) 0 := by simpa [F] using hasGradientAt_coord0 h1
        rw [hg.gradient]; simp
      have hgrad_p₁ : gradient (fun q ↦ S (F q.ofLp.1)) p₁ = 0 := by
        rw [gradient_espBarL2_eq (fun i ↦ (hF_diff i).differentiableAt)
          (hS_grad (WithLp.toLp 2 (F p₁.ofLp.1))).differentiableAt]
        apply WithLp.ofLp_injective; apply Prod.ext
        · ext k
          simp only [p₁, Fin.sum_univ_two, hgradF0, smul_zero, zero_add,
            PiLp.smul_apply, smul_eq_mul]
          rw [(hS_grad _).gradient, PiLp.single_apply]; simp
        · rfl
      have hineq := hpc p₁ ⟨by simp [X, p₁], mem_box01_iff.mpr (by norm_num [p₁]),
          fun i ↦ by fin_cases i <;> simp [F, p₁]⟩
        p₂ ⟨by simp [X, p₂], mem_box01_iff.mpr (by norm_num [p₂]),
          fun i ↦ by fin_cases i <;> simp [F, p₂]⟩
        (by rw [hgrad_p₁, inner_zero_left])
      simp only [p₁, p₂, S, F, PiLp.zero_apply, PiLp.single_apply, ↓reduceIte] at hineq
      norm_num at hineq⟩

/-! ### Joint Section 3 non-vacuity witness on `CVX1` -/

/-- **Joint Section 3 non-vacuity witness on `CVX1`**: all hypotheses of Propositions 3.1–3.5
hold jointly for `cvx1Set`, `cvx1Obj`, `Q = [0, 1]^2`, and `S y = y 0 + y 1`, and
`(EuclideanSpace.single 0 (1 / 2), ![1 / 2, 1 / 4])` is simultaneously optimal for `(SP)`,
`(OSP)`, `(OSP+)`, `(\overline{OSP})`, and `(\overline{ESP})`. -/
theorem exists_cvx1_splitFeasibility_joint_witness :
    let Q : Set (Fin 2 → ℝ) := Set.Icc (![0, 0] : Fin 2 → ℝ) ![1, 1]
    let S : (Fin 2 → ℝ) → ℝ := fun y ↦ y 0 + y 1
    let xStar : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 : ℝ)
    let yStar : Fin 2 → ℝ := ![1 / 2, 1 / 4]
    IsConvexMOP cvx1Set cvx1Obj ∧ IsCompact cvx1Set ∧ ContinuousOn cvx1Obj cvx1Set ∧
      (∀ x ∈ cvx1Set, 0 ≤ cvx1Obj x) ∧ Convex ℝ Q ∧ Multiobjective.IsNormalInNonneg Q ∧
      MonotoneOn S (Multiobjective.upperImage cvx1Set cvx1Obj) ∧
      Multiobjective.IsStrictlyMonotoneDomOn S (Multiobjective.upperImage cvx1Set cvx1Obj) ∧
      IsMonotonicallyIncreasingOn S (outcomeSet cvx1Set cvx1Obj) ∧
      Convex ℝ (ospBarFeasibleSet cvx1Set cvx1Obj Q) ∧
      Convex ℝ (espBarFeasibleSet cvx1Set cvx1Obj Q) ∧
      Optimization.IsPseudoConvexOn (WithLp.ofLp ⁻¹' ospBarFeasibleSet cvx1Set cvx1Obj Q)
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ S z.ofLp)
        (gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦ S z.ofLp)) ∧
      Optimization.IsPseudoConvexOn (espBarL2FeasibleSet cvx1Set cvx1Obj Q)
        (fun p ↦ S (cvx1Obj p.ofLp.1)) (gradient (fun p ↦ S (cvx1Obj p.ofLp.1))) ∧
      IsSmopSolution cvx1Set cvx1Obj Q xStar ∧ IsSpOptimal cvx1Set cvx1Obj Q S xStar ∧
      IsOspOptimal cvx1Set cvx1Obj Q S yStar ∧ IsOspPlusOptimal cvx1Set cvx1Obj Q S yStar ∧
      IsOspBarOptimal cvx1Set cvx1Obj Q S yStar ∧
      IsEspBarOptimal cvx1Set cvx1Obj Q S (xStar, yStar) ∧ cvx1Obj xStar = yStar := by
  intro Q S xStar yStar
  have hF_cont : ContinuousOn cvx1Obj cvx1Set :=
    continuousOn_pi.mpr fun i ↦ (differentiable_cvx1Obj i).continuous.continuousOn
  have hF_nn : ∀ x ∈ cvx1Set, 0 ≤ cvx1Obj x := fun x hx i ↦ by
    fin_cases i <;> simp only [cvx1Obj_apply]
    · exact (mem_cvx1Set_iff.mp hx).1
    · exact sq_nonneg _
  have hS_mono : Monotone S := by simpa [S] using mono_linear_fin2 zero_le_one zero_le_one
  have hS_sdom : Multiobjective.IsStrictlyMonotoneDomOn S Set.univ := by
    simpa [S] using sdom_linear_fin2 one_pos one_pos
  let S_L2 : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ S z.ofLp
  let L_S : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
  have hS_diff : ∀ z : EuclideanSpace ℝ (Fin 2), DifferentiableAt ℝ S_L2 z := fun z ↦ by
    rw [show S_L2 = L_S from by ext w; simp [S_L2, S, L_S]]; exact L_S.differentiableAt
  have hS_pc : Optimization.IsPseudoConvex S_L2 (gradient S_L2) := by
    simpa [S_L2, S] using isPseudoConvex_linear_fin2 1 1
  have hxy_eq : cvx1Obj xStar = yStar := by
    ext i; fin_cases i
    · simp [xStar, yStar]
    · simp [xStar, yStar]; norm_num
  have hxStar_mem : xStar ∈ cvx1Set := by rw [mem_cvx1Set_iff]; simp [xStar]; norm_num
  have hyStar_Q : yStar ∈ Q := mem_box01_iff.mpr (by norm_num [yStar])
  have hospBar : IsOspBarOptimal cvx1Set cvx1Obj Q S yStar := by
    refine ⟨⟨hxy_eq ▸ Multiobjective.mem_upperImage_of_mem hxStar_mem, hyStar_Q⟩, fun y hy ↦ ?_⟩
    obtain ⟨x, _, hxy⟩ := Multiobjective.mem_upperImage_iff.mp hy.1
    have h0 : x 0 ≤ y 0 := by simpa [cvx1Obj_apply] using hxy 0
    have h1 : (x 0 - 1) ^ 2 ≤ y 1 := by simpa [cvx1Obj_apply] using hxy 1
    change S yStar ≤ S y; simp only [S, yStar, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [sq_nonneg (x 0 - 1 / 2)]
  have hospPlus : IsOspPlusOptimal cvx1Set cvx1Obj Q S yStar := (Set.ext_iff.mp
    (ospPlusMinSet_eq_ospBarMinSet_of_isNormalInNonneg isCompact_cvx1Set hF_cont hF_nn
      isNormalInNonneg_box01 (hS_mono.monotoneOn _) (hS_sdom.mono (Set.subset_univ _)))
    yStar).mpr hospBar
  have hyStar_wp_out : yStar ∈ Multiobjective.weakParetoSet (outcomeSet cvx1Set cvx1Obj) id := by
    rw [weakParetoSet_outcomeSet_eq_weakParetoSet_upperImage_inter]
    exact ⟨hospPlus.mem_weakParetoSet, mem_outcomeSet_iff.mpr ⟨xStar, hxStar_mem, hxy_eq⟩⟩
  have hosp : IsOspOptimal cvx1Set cvx1Obj Q S yStar :=
    hospPlus.to_isOspOptimal (hS_mono.monotoneOn _) ⟨hyStar_wp_out, hyStar_Q⟩ le_rfl
  have hsp : IsSpOptimal cvx1Set cvx1Obj Q S xStar :=
    hosp.to_isSpOptimal_of_monotoneOn (hS_mono.monotoneOn _) hxStar_mem (le_of_eq hxy_eq)
      (hxy_eq ▸ hyStar_Q)
  exact ⟨isConvexMOP_cvx1, isCompact_cvx1Set, hF_cont, hF_nn, convex_Icc _ _,
    isNormalInNonneg_box01, hS_mono.monotoneOn _, hS_sdom.mono (Set.subset_univ _),
    sdom_univ_imp_inc hS_sdom,
    convex_ospBarFeasibleSet isConvexMOP_cvx1.convex isConvexMOP_cvx1.convexOn (convex_Icc _ _),
    convex_espBarFeasibleSet isConvexMOP_cvx1.convex isConvexMOP_cvx1.convexOn (convex_Icc _ _),
    isPseudoConvexOn_ospBar (hS_pc.isPseudoConvexOn _),
    isPseudoConvexOn_espBar isConvexMOP_cvx1.convexOn
      (fun _ _ i ↦ (differentiable_cvx1Obj i).differentiableAt) (fun _ _ ↦ hS_diff _)
      (hS_pc.isPseudoConvexOn _) fun y _ i ↦
        nonneg_gradient_of_monotoneOn_nhds Filter.univ_mem (hS_mono.monotoneOn _) (hS_diff _) i,
    hsp.mem, hsp, hosp, hospPlus, hospBar,
    (hospBar.to_isEspBarOptimal_of_isNormalInNonneg hF_nn isNormalInNonneg_box01
      (hS_mono.monotoneOn _) hxStar_mem (le_of_eq hxy_eq)).1, hxy_eq⟩

end Papers.arxiv_2402_05955
