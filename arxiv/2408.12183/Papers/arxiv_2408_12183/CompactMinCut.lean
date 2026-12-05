module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorit S. Hochbaum, Philipp Baumann, Olivier
   Goldschmidt, Yiqing Zhang, "A Fast and Effective Breakpoints Heuristic Algorithm for the
   Quadratic Knapsack Problem", arXiv:2408.12183v2, https://arxiv.org/abs/2408.12183v2, DOI:
   https://doi.org/10.1016/j.ejor.2024.12.019. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Network.ParametricCut
public import PaperLib.Optimization.IntegerProgramming.DifferenceConstraints
public import Papers.arxiv_2408_12183.LagrangianEnvelope

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compact Minimum-Cut Formulations and Total Unimodularity for `λ`-QKP

This module formalizes the two linear/network reformulations of `(\lambda-QKP)` from Section 5
of `arXiv:2408.12183`, together with their total unimodularity and integer-hull exactness proofs,
and the Section 8.1 upper bound `ub` on the Lagrange multiplier `λ`:

- **`(\lambda-QKP1)` (`qkp1Polytope`, `qkp1Obj`, `qkp1ClosureDigraph`, `qkp1ClosureCapacity`)**:
  Models the bipartite linearization with variables `x_i ∈ [0, 1]` (`i ∈ V`) and `y_{ij} ∈ [0, 1]`
  (`(i, j) ∈ A`) subject to `y_{ij} ≤ x_i, y_{ij} ≤ x_j` as a `Matrix.differenceBoxPolyhedron`,
  derives binary extreme points, integer-hull exactness, and zero LP relaxation gap, establishes
  the exact Figure 4 Picard maximum-weight closure equivalence (`maxClosureWeight`,
  `TauCeti.picardCapacity`), and proves the selection-problem specialization when
  `u_{ii} - λ q_i ≤ 0` (`u_{ii} ≤ 0`, `λ ≥ 0`).
- **Compact `s`-excess formulation (`(\lambda-QKP2)`) (`qkp2Matrix`, `qkp2Polytope`, `qkp2Obj`)**:
  Proves Lemma 1 (`relaxedQKPObj_eq_excessObj`), models `(\lambda-QKP2)` with constraints
  `x_i - x_j ≤ z_{ij}` on `[0, 1]^{|V| + |A|}`, proves total unimodularity of the constraint
  matrix `fromCols E (-1)` via Poincaré–Heller–Tompkins
  (`Matrix.isTotallyUnimodular_of_single_sub_single`) and row-transpose stacking
  (`IsTotallyUnimodular.fromRows_neg_one`), and derives binary extreme points, integer-hull
  exactness, and zero LP relaxation gap.
- **Figure 5 `s`-excess network and Lemma 2 (`qkpStCap`, `qkpStLift`)**:
  Instantiates the compact `O(|V|)`-vertex, `O(|A|)`-arc network
  `TauCeti.AuxTerminalHom (Digraph.AdjHom inst.graph) Finset.univ Finset.univ` with fixed topology
  across `λ`, proves the exact cut-capacity identity `W^+(λ) - relaxedQKPObj inst lam S.toLeft`,
  and proves Lemma 2 (`isMinimum_qkpStCap_iff`, `minimumValue_qkpStCap`).
- **Section 8.1 multiplier upper bound (`lambdaUpperBound`)**:
  Proves that above `ub = max_i (d_i^+ + u_{ii}) / q_i`, node excess weights are nonpositive, `∅`
  is `λ`-QKP optimal (and uniquely optimal for `ub < λ`), and `firstBreakpointSlope ≤ max 0 ub`.

## Main declarations

- `qkp1Polytope`, `qkp1Obj`, `qkp1Lift`,
  `Papers.arxiv_2408_12183.extremePoints_qkp1Polytope_subset_isBinaryVec`,
  `Papers.arxiv_2408_12183.integerHull_qkp1Polytope_eq`,
  `Papers.arxiv_2408_12183.sSup_qkp1Obj_polytope_eq_relaxedQKPVal`.
- `Papers.arxiv_2408_12183.qkp1ClosureDigraph`, `Papers.arxiv_2408_12183.qkp1ClosureWeight`,
  `Papers.arxiv_2408_12183.qkp1ClosureCapacity`,
  `Papers.arxiv_2408_12183.maxClosureWeight_qkp1Closure_eq_relaxedQKPVal`,
  `Papers.arxiv_2408_12183.isMinimum_qkp1ClosureCapacity_iff`,
  `Papers.arxiv_2408_12183.qkp1ClosureCapacity_source_inr_eq_zero`.
- `Papers.arxiv_2408_12183.relaxedQKPObj_eq_excessObj`, `Papers.arxiv_2408_12183.qkp2Matrix`,
  `qkp2Polytope`, `qkp2Obj`, `qkp2Lift`,
  `Papers.arxiv_2408_12183.isTotallyUnimodular_qkp2Matrix`,
  `Papers.arxiv_2408_12183.extremePoints_qkp2Polytope_subset_isBinaryVec`,
  `Papers.arxiv_2408_12183.integerHull_qkp2Polytope_eq`,
  `Papers.arxiv_2408_12183.sSup_qkp2Obj_polytope_eq_relaxedQKPVal`.
- `Papers.arxiv_2408_12183.qkpStCap`, `Papers.arxiv_2408_12183.qkpStLift`,
  `Papers.arxiv_2408_12183.qkpStCap_nonneg`, `Papers.arxiv_2408_12183.arrowSum_qkpStCap`,
  `isMinimum_qkpStCap_iff`, `isMinimum_qkpStCap_lift_iff_qkp2`,
  `Papers.arxiv_2408_12183.minimumValue_qkpStCap`.
- `Papers.arxiv_2408_12183.lambdaUpperBound`,
  `Papers.arxiv_2408_12183.isRelaxedQKPOpt_empty_of_lambdaUpperBound_le`,
  `Papers.arxiv_2408_12183.isRelaxedQKPOpt_iff_empty_of_lambdaUpperBound_lt`,
  `Papers.arxiv_2408_12183.firstBreakpointSlope_le_max_zero_lambdaUpperBound`.

## Source correspondence

Corresponds to Section 5 (`\label{sec:compact}`, `(\lambda-QKP1)`, Figure 4 `\label{fig:graph2}`,
Lemma 1 `\label{eqn:QKP-s-excess}`, `(\lambda-QKP2)`, Figure 5 `\label{fig:graph3}`, Lemma 2) and
Section 8.1 (`\label{sec:implementation_bp_approach}`, `\textup{ub}`) of
Hochbaum–Baumann–Goldschmidt–Zhang (`arXiv:2408.12183`).
-/

@[expose] public section

namespace Papers.arxiv_2408_12183

open Finset TauCeti

/-! ### Helper bridge between arc subtypes and weighted digraph sums -/

section ArcHelpers

variable {V : Type*}

private lemma sum_arcSet_filter_eq_sum [DecidableEq V] (inst : QKPInstance V)
    [Fintype ↥inst.graph.arcSet] [DecidableRel inst.graph.Adj] (D₁ D₂ : Finset V)
    (f : V → V → ℝ) :
    (∑ e ∈ (Finset.univ.filter fun e : ↥inst.graph.arcSet ↦ e.1.1 ∈ D₁ ∧ e.1.2 ∈ D₂),
        f e.1.1 e.1.2) =
      ∑ i ∈ D₁, ∑ j ∈ D₂, if inst.graph.Adj i j then f i j else 0 := by
  have hrhs : (∑ i ∈ D₁, ∑ j ∈ D₂, if inst.graph.Adj i j then f i j else 0) =
      ∑ p ∈ (D₁ ×ˢ D₂).filter (fun p : V × V ↦ inst.graph.Adj p.1 p.2), f p.1 p.2 := by
    rw [← Finset.sum_product']
    simp [Finset.sum_filter]
  rw [hrhs]
  refine Finset.sum_bij (fun e _ ↦ e.1) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at he ⊢
    exact ⟨he, e.2⟩
  · intro e₁ _ e₂ _ h
    exact Subtype.ext h
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    refine ⟨⟨p, hp.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1⟩, rfl⟩

private lemma sum_arcSet_compl_eq_pairUtilSum [Fintype V] [DecidableEq V] (inst : QKPInstance V)
    [Fintype ↥inst.graph.arcSet] (S : Finset V) :
    (∑ e ∈ (Finset.univ.filter fun e : ↥inst.graph.arcSet ↦ e.1.1 ∈ S ∧ e.1.2 ∉ S),
        inst.pairUtil e.1.1 e.1.2) = pairUtilSum inst S Sᶜ := by
  classical
  have hfilt : (Finset.univ.filter fun e : ↥inst.graph.arcSet ↦ e.1.1 ∈ S ∧ e.1.2 ∉ S) =
      Finset.univ.filter fun e : ↥inst.graph.arcSet ↦ e.1.1 ∈ S ∧ e.1.2 ∈ Sᶜ := by
    ext e
    simp
  rw [hfilt, sum_arcSet_filter_eq_sum, pairUtilSum_eq_sum]

private lemma sum_arcSet_within_eq_pairUtilSum [DecidableEq V] (inst : QKPInstance V)
    [Fintype ↥inst.graph.arcSet] (S : Finset V) :
    (∑ e ∈ (Finset.univ.filter fun e : ↥inst.graph.arcSet ↦ e.1.1 ∈ S ∧ e.1.2 ∈ S),
        inst.pairUtil e.1.1 e.1.2) = pairUtilSum inst S S := by
  classical
  rw [sum_arcSet_filter_eq_sum, pairUtilSum_eq_sum]

private lemma arrowSum_adjHom_eq_pairUtilSum (inst : QKPInstance V)
    [∀ u v, Fintype (inst.graph.AdjHom u v)] (S T : Finset V) :
    TauCeti.arrowSum (Q := inst.graph.AdjHom) (fun u v _ ↦ inst.pairUtil u v) S T =
      pairUtilSum inst S T := by
  classical
  rw [TauCeti.arrowSum_def, pairUtilSum_eq_sum]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases huv : inst.graph.Adj u v
  · let _ : Unique (inst.graph.AdjHom u v) :=
      ⟨⟨⟨huv⟩⟩, fun e ↦ by cases e; rfl⟩
    simp [huv]
  · let _ : IsEmpty (inst.graph.AdjHom u v) :=
      Digraph.isEmpty_adjHom_iff.mpr huv
    simp [huv]

/-- Predicate asserting that `x : α → ℝ` lies in the unit box `[0, 1]^α`. -/
def IsUnitBoxVec {α : Type*} (x : α → ℝ) : Prop :=
  ∀ i, 0 ≤ x i ∧ x i ≤ 1

lemma isUnitBoxVec_iff {α : Type*} {x : α → ℝ} :
    IsUnitBoxVec x ↔ ∀ i, 0 ≤ x i ∧ x i ≤ 1 := Iff.rfl

lemma convex_isUnitBoxVec {α : Type*} : Convex ℝ {x : α → ℝ | IsUnitBoxVec x} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  intro i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  constructor
  · exact add_nonneg (mul_nonneg ha (hx i).1) (mul_nonneg hb (hy i).1)
  · nlinarith [(hx i).2, (hy i).2]

private lemma isBinaryVec_of_isUnitBox_of_intPoints {α : Type*} {x : α → ℝ}
    (hbox : IsUnitBoxVec x) (hint : x ∈ intPoints α) :
    IsBinaryVec x := by
  intro j
  obtain ⟨z, hz⟩ := mem_intPoints_iff.mp hint j
  obtain ⟨h0, h1⟩ := hbox j
  rw [← hz] at h0 h1 ⊢
  have hz0 : (0 : ℤ) ≤ z := by exact_mod_cast h0
  have hz1 : z ≤ 1 := by exact_mod_cast h1
  have hdec : z = 0 ∨ z = 1 := by omega
  rcases hdec with rfl | rfl <;> simp

end ArcHelpers

/-! ### Section 5 (`λ-QKP1`): Difference polyhedron, integrality, and Figure 4 Picard closure -/

section QKP1AndFigure4

variable {V : Type*}

/-- LP feasible polytope of `(\lambda-QKP1)` in `V ⊕ ↥inst.graph.arcSet → ℝ`, cut out by
box bounds `0 ≤ x_i, y_{ij} ≤ 1` and difference constraints `y_{ij} ≤ x_i`, `y_{ij} ≤ x_j`. -/
def qkp1Polytope (inst : QKPInstance V) : Set (V ⊕ ↥inst.graph.arcSet → ℝ) :=
  Matrix.differenceBoxPolyhedron
    (m := ↥inst.graph.arcSet ⊕ ↥inst.graph.arcSet)
    (n := V ⊕ ↥inst.graph.arcSet)
    (Sum.inr ∘ Sum.elim id id)
    (Sum.elim (fun e ↦ Sum.inl e.1.1) (fun e ↦ Sum.inl e.1.2))
    (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1)

lemma qkp1Polytope_def (inst : QKPInstance V) :
    qkp1Polytope inst =
      Matrix.differenceBoxPolyhedron
        (m := ↥inst.graph.arcSet ⊕ ↥inst.graph.arcSet)
        (n := V ⊕ ↥inst.graph.arcSet)
        (Sum.inr ∘ Sum.elim id id)
        (Sum.elim (fun e ↦ Sum.inl e.1.1) (fun e ↦ Sum.inl e.1.2))
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) := rfl

/-- Membership characterization for `qkp1Polytope`. -/
@[simp, grind =]
theorem mem_qkp1Polytope_iff {inst : QKPInstance V}
    {v : V ⊕ ↥inst.graph.arcSet → ℝ} :
    v ∈ qkp1Polytope inst ↔
      IsUnitBoxVec v ∧
        ∀ e : ↥inst.graph.arcSet,
          v (Sum.inr e) ≤ v (Sum.inl e.1.1) ∧ v (Sum.inr e) ≤ v (Sum.inl e.1.2) := by
  rw [qkp1Polytope_def, Matrix.mem_differenceBoxPolyhedron_iff]
  simp only [isUnitBoxVec_iff, Sum.forall, Function.comp_apply, Sum.elim_inl,
    Sum.elim_inr, id_eq, sub_nonpos]
  exact ⟨fun ⟨hb, h1, h2⟩ ↦ ⟨hb, fun e ↦ ⟨h1 e, h2 e⟩⟩,
    fun ⟨hb, he⟩ ↦ ⟨hb, fun e ↦ (he e).1, fun e ↦ (he e).2⟩⟩

/-- `qkp1Polytope inst` is convex. -/
theorem convex_qkp1Polytope (inst : QKPInstance V) : Convex ℝ (qkp1Polytope inst) := by
  rw [qkp1Polytope_def, Matrix.differenceBoxPolyhedron_eq_differencePolyhedron]
  exact Matrix.convex_differencePolyhedron ..

/-- **Integrality of `(\lambda-QKP1)` extreme points:** when `V` is finite, every extreme point
of `qkp1Polytope inst` is binary (`IsBinaryVec`). -/
theorem extremePoints_qkp1Polytope_subset_isBinaryVec [Finite V] (inst : QKPInstance V) :
    Set.extremePoints ℝ (qkp1Polytope inst) ⊆
      {v : V ⊕ ↥inst.graph.arcSet → ℝ | IsBinaryVec v} := by
  intro v hv
  have hv_mem : v ∈ qkp1Polytope inst := extremePoints_subset hv
  have hv_int : v ∈ intPoints (V ⊕ ↥inst.graph.arcSet) := by
    refine Matrix.extremePoints_differenceBoxPolyhedron_subset_intPoints
      (m := ↥inst.graph.arcSet ⊕ ↥inst.graph.arcSet)
      (n := V ⊕ ↥inst.graph.arcSet)
      (Sum.inr ∘ Sum.elim id id)
      (Sum.elim (fun e ↦ Sum.inl e.1.1) (fun e ↦ Sum.inl e.1.2))
      (fun _ ↦ (0 : ℤ)) (fun _ ↦ (0 : ℤ)) (fun _ ↦ (1 : ℤ)) ?_
    simpa [qkp1Polytope_def] using hv
  exact isBinaryVec_of_isUnitBox_of_intPoints ((mem_qkp1Polytope_iff.mp hv_mem).1) hv_int

/-- **Integer-hull exactness for `(\lambda-QKP1)`:** when `V` is finite, `qkp1Polytope inst`
coincides with its `integerHull`. -/
theorem integerHull_qkp1Polytope_eq [Finite V] (inst : QKPInstance V) :
    integerHull (qkp1Polytope inst) = qkp1Polytope inst := by
  simpa [qkp1Polytope_def] using Matrix.integerHull_differenceBoxPolyhedron_eq
    (m := ↥inst.graph.arcSet ⊕ ↥inst.graph.arcSet)
    (n := V ⊕ ↥inst.graph.arcSet)
    (Sum.inr ∘ Sum.elim id id)
    (Sum.elim (fun e ↦ Sum.inl e.1.1) (fun e ↦ Sum.inl e.1.2))
    (fun _ ↦ (0 : ℤ)) (fun _ ↦ (0 : ℤ)) (fun _ ↦ (1 : ℤ))

/-- Objective of `(\lambda-QKP1)`:
`∑_{(i,j)∈A} u_{ij} y_{ij} + ∑_{i∈V} (u_{ii} - λ q_i) x_i`. -/
noncomputable def qkp1Obj [Fintype V] (inst : QKPInstance V) (lam : ℝ)
    (v : V ⊕ ↥inst.graph.arcSet → ℝ) : ℝ := by
  classical
  let _ : Fintype ↥inst.graph.arcSet := Fintype.ofFinite _
  exact (∑ e : ↥inst.graph.arcSet, inst.pairUtil e.1.1 e.1.2 * v (Sum.inr e)) +
    ∑ i : V, (inst.diagUtil i - lam * inst.cost i) * v (Sum.inl i)

lemma qkp1Obj_def [Fintype V] (inst : QKPInstance V) (lam : ℝ)
    (v : V ⊕ ↥inst.graph.arcSet → ℝ) :
    qkp1Obj inst lam v =
      (by
        classical
        let _ : Fintype ↥inst.graph.arcSet := Fintype.ofFinite _
        exact (∑ e : ↥inst.graph.arcSet, inst.pairUtil e.1.1 e.1.2 * v (Sum.inr e)) +
          ∑ i : V, (inst.diagUtil i - lam * inst.cost i) * v (Sum.inl i)) := rfl

/-- Explicit sum expansion of `qkp1Obj inst lam v` using any `[Fintype ↥inst.graph.arcSet]`
instance. -/
theorem qkp1Obj_eq_sum [Fintype V] (inst : QKPInstance V) [Fintype ↥inst.graph.arcSet]
    (lam : ℝ) (v : V ⊕ ↥inst.graph.arcSet → ℝ) :
    qkp1Obj inst lam v =
      (∑ e : ↥inst.graph.arcSet, inst.pairUtil e.1.1 e.1.2 * v (Sum.inr e)) +
        ∑ i : V, (inst.diagUtil i - lam * inst.cost i) * v (Sum.inl i) := by
  rw [qkp1Obj_def]
  congr!

/-- Linear combination property of `qkp1Obj`. -/
theorem qkp1Obj_add [Fintype V] (inst : QKPInstance V) (lam : ℝ)
    (v₁ v₂ : V ⊕ ↥inst.graph.arcSet → ℝ) :
    qkp1Obj inst lam (v₁ + v₂) = qkp1Obj inst lam v₁ + qkp1Obj inst lam v₂ := by
  classical
  let _ : Fintype ↥inst.graph.arcSet := Fintype.ofFinite _
  simp only [qkp1Obj_eq_sum, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

/-- Scalar homogeneity of `qkp1Obj`. -/
theorem qkp1Obj_smul [Fintype V] (inst : QKPInstance V) (lam c : ℝ)
    (v : V ⊕ ↥inst.graph.arcSet → ℝ) :
    qkp1Obj inst lam (c • v) = c * qkp1Obj inst lam v := by
  classical
  let _ : Fintype ↥inst.graph.arcSet := Fintype.ofFinite _
  simp only [qkp1Obj_eq_sum, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Canonical binary vector lift of a subset `S : Finset V` into `(\lambda-QKP1)` variables:
`x_i = 1_{i ∈ S}` and `y_{(i,j)} = 1_{i ∈ S ∧ j ∈ S}`. -/
def qkp1Lift [DecidableEq V] (inst : QKPInstance V) (S : Finset V) :
    V ⊕ ↥inst.graph.arcSet → ℝ
  | Sum.inl i => if i ∈ S then 1 else 0
  | Sum.inr e => if e.1.1 ∈ S ∧ e.1.2 ∈ S then 1 else 0

lemma qkp1Lift_inl [DecidableEq V] (inst : QKPInstance V) (S : Finset V) (i : V) :
    qkp1Lift inst S (Sum.inl i) = if i ∈ S then 1 else 0 := rfl

lemma qkp1Lift_inr [DecidableEq V] (inst : QKPInstance V) (S : Finset V)
    (e : ↥inst.graph.arcSet) :
    qkp1Lift inst S (Sum.inr e) = if e.1.1 ∈ S ∧ e.1.2 ∈ S then 1 else 0 := rfl

/-- Every canonical lift `qkp1Lift inst S` is an integer feasible point of `qkp1Polytope inst`. -/
theorem qkp1Lift_mem_qkp1Polytope_inter_intPoints [DecidableEq V] (inst : QKPInstance V)
    (S : Finset V) :
    qkp1Lift inst S ∈ qkp1Polytope inst ∩ intPoints (V ⊕ ↥inst.graph.arcSet) := by
  refine ⟨mem_qkp1Polytope_iff.mpr ⟨fun k ↦ ?_, fun e ↦ ?_⟩, ?_⟩
  · cases k with
    | inl i => rw [qkp1Lift_inl]; split_ifs <;> norm_num
    | inr e => rw [qkp1Lift_inr]; split_ifs <;> norm_num
  · simp only [qkp1Lift_inr, qkp1Lift_inl]
    split_ifs with h1 h2 <;> simp_all
  · let z : V ⊕ ↥inst.graph.arcSet → ℤ
      | Sum.inl i => if i ∈ S then 1 else 0
      | Sum.inr e => if e.1.1 ∈ S ∧ e.1.2 ∈ S then 1 else 0
    refine ⟨z, funext fun k ↦ ?_⟩
    cases k with
    | inl i => change (z (Sum.inl i) : ℝ) = _; simp [z, qkp1Lift_inl]
    | inr e => change (z (Sum.inr e) : ℝ) = _; simp [z, qkp1Lift_inr]

/-- Evaluating `qkp1Obj` on `qkp1Lift inst S` recovers `relaxedQKPObj inst lam S`. -/
theorem qkp1Obj_qkp1Lift [Fintype V] [DecidableEq V] (inst : QKPInstance V) (lam : ℝ)
    (S : Finset V) :
    qkp1Obj inst lam (qkp1Lift inst S) = relaxedQKPObj inst lam S := by
  classical
  let _ : Fintype ↥inst.graph.arcSet := Fintype.ofFinite _
  rw [qkp1Obj_eq_sum]
  have he : (∑ e : ↥inst.graph.arcSet,
      inst.pairUtil e.1.1 e.1.2 * qkp1Lift inst S (Sum.inr e)) = pairUtilSum inst S S := by
    simp only [qkp1Lift_inr, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    exact (sum_arcSet_within_eq_pairUtilSum inst S).trans rfl
  have hi : (∑ i : V, (inst.diagUtil i - lam * inst.cost i) * qkp1Lift inst S (Sum.inl i)) =
      diagUtilSum inst S - lam * costSum inst S := by
    simp only [qkp1Lift_inl, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun i : V ↦ i ∈ S) = S := by ext i; simp
    rw [hfilt, diagUtilSum_def, costSum_def, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [he, hi, relaxedQKPObj_def, qkpObj_def]
  ring

/-- Every integer point of `qkp1Polytope inst` has `qkp1Obj` at most `relaxedQKPVal inst lam`. -/
theorem qkp1Obj_le_relaxedQKPVal_of_mem_intPoints [Fintype V] (inst : QKPInstance V) (lam : ℝ)
    {v : V ⊕ ↥inst.graph.arcSet → ℝ}
    (hv : v ∈ qkp1Polytope inst ∩ intPoints (V ⊕ ↥inst.graph.arcSet)) :
    qkp1Obj inst lam v ≤ relaxedQKPVal inst lam := by
  classical
  obtain ⟨hv_poly, hv_int⟩ := hv
  obtain ⟨hbox, harc⟩ := mem_qkp1Polytope_iff.mp hv_poly
  have hv_bin : IsBinaryVec v := isBinaryVec_of_isUnitBox_of_intPoints hbox hv_int
  let S : Finset V := Finset.univ.filter fun i ↦ v (Sum.inl i) = 1
  have he_le : ∀ e : ↥inst.graph.arcSet,
      inst.pairUtil e.1.1 e.1.2 * v (Sum.inr e) ≤
        if e.1.1 ∈ S ∧ e.1.2 ∈ S then inst.pairUtil e.1.1 e.1.2 else 0 := by
    intro e
    rcases hv_bin (Sum.inr e) with h0 | h1
    · rw [h0, mul_zero]
      split_ifs
      · exact inst.pairUtil_nonneg _ _
      · exact le_rfl
    · have hx1 : v (Sum.inl e.1.1) = 1 :=
        le_antisymm (hbox (Sum.inl e.1.1)).2 (h1 ▸ (harc e).1)
      have hx2 : v (Sum.inl e.1.2) = 1 :=
        le_antisymm (hbox (Sum.inl e.1.2)).2 (h1 ▸ (harc e).2)
      have heS : e.1.1 ∈ S ∧ e.1.2 ∈ S := by simp [S, hx1, hx2]
      simp [h1, heS]
  have hi_eq : ∀ i : V,
      (inst.diagUtil i - lam * inst.cost i) * v (Sum.inl i) =
        if i ∈ S then inst.diagUtil i - lam * inst.cost i else 0 := by
    intro i
    rcases hv_bin (Sum.inl i) with h0 | h1
    · have hiS : i ∉ S := by simp [S, h0]
      simp [h0, hiS]
    · have hiS : i ∈ S := by simp [S, h1]
      simp [h1, hiS]
  calc qkp1Obj inst lam v
      = (∑ e : ↥inst.graph.arcSet, inst.pairUtil e.1.1 e.1.2 * v (Sum.inr e)) +
          ∑ i : V, (inst.diagUtil i - lam * inst.cost i) * v (Sum.inl i) := qkp1Obj_eq_sum _ _ _
    _ ≤ (∑ e : ↥inst.graph.arcSet,
          if e.1.1 ∈ S ∧ e.1.2 ∈ S then inst.pairUtil e.1.1 e.1.2 else 0) +
          ∑ i : V, if i ∈ S then inst.diagUtil i - lam * inst.cost i else 0 := by
        refine add_le_add (Finset.sum_le_sum fun e _ ↦ he_le e) ?_
        exact le_of_eq (Finset.sum_congr rfl fun i _ ↦ hi_eq i)
    _ = qkp1Obj inst lam (qkp1Lift inst S) := by
        rw [qkp1Obj_eq_sum]
        congr 1
        · refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [qkp1Lift_inr]
          split_ifs <;> simp
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [qkp1Lift_inl]
          split_ifs <;> simp
    _ = relaxedQKPObj inst lam S := qkp1Obj_qkp1Lift inst lam S
    _ ≤ relaxedQKPVal inst lam := relaxedQKPObj_le_relaxedQKPVal inst lam S

/-- Every fractional point of `qkp1Polytope inst` achieves `qkp1Obj` at most
`relaxedQKPVal inst lam`. -/
theorem qkp1Obj_le_relaxedQKPVal_of_mem_polytope [Fintype V] (inst : QKPInstance V) (lam : ℝ)
    {v : V ⊕ ↥inst.graph.arcSet → ℝ} (hv : v ∈ qkp1Polytope inst) :
    qkp1Obj inst lam v ≤ relaxedQKPVal inst lam := by
  let H : Set (V ⊕ ↥inst.graph.arcSet → ℝ) := {w | qkp1Obj inst lam w ≤ relaxedQKPVal inst lam}
  have hH_conv : Convex ℝ H := by
    rintro x hx y hy a b ha hb hab
    simp only [H, Set.mem_ofPred_eq] at hx hy ⊢
    rw [qkp1Obj_add, qkp1Obj_smul, qkp1Obj_smul]
    calc a * qkp1Obj inst lam x + b * qkp1Obj inst lam y
        ≤ a * relaxedQKPVal inst lam + b * relaxedQKPVal inst lam :=
          add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = (a + b) * relaxedQKPVal inst lam := (add_mul a b _).symm
      _ = relaxedQKPVal inst lam := by rw [hab, one_mul]
  have hsub : qkp1Polytope inst ∩ intPoints (V ⊕ ↥inst.graph.arcSet) ⊆ H :=
    fun _ hw ↦ qkp1Obj_le_relaxedQKPVal_of_mem_intPoints inst lam hw
  have hhull : integerHull (qkp1Polytope inst) ⊆ H := by
    rw [integerHull_def]
    exact convexHull_min hsub hH_conv
  rw [integerHull_qkp1Polytope_eq] at hhull
  exact hhull hv

/-- **Zero LP-relaxation gap for `(\lambda-QKP1)`:** both the LP relaxation and the integer
feasible set of `qkp1Polytope inst` have supremum equal to `relaxedQKPVal inst lam`. -/
theorem sSup_qkp1Obj_polytope_eq_relaxedQKPVal [Fintype V] (inst : QKPInstance V) (lam : ℝ) :
    sSup (qkp1Obj inst lam '' qkp1Polytope inst) = relaxedQKPVal inst lam ∧
      sSup (qkp1Obj inst lam '' (qkp1Polytope inst ∩ intPoints (V ⊕ ↥inst.graph.arcSet))) =
        relaxedQKPVal inst lam := by
  classical
  obtain ⟨S, hS⟩ := exists_isRelaxedQKPOpt inst lam
  have hS_eq : qkp1Obj inst lam (qkp1Lift inst S) = relaxedQKPVal inst lam :=
    (qkp1Obj_qkp1Lift inst lam S).trans hS.relaxedQKPObj_eq_relaxedQKPVal
  have hS_int := qkp1Lift_mem_qkp1Polytope_inter_intPoints inst S
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · refine csSup_le ⟨relaxedQKPVal inst lam, qkp1Lift inst S, hS_int.1, hS_eq⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    exact qkp1Obj_le_relaxedQKPVal_of_mem_polytope inst lam hv
  · exact le_csSup ⟨relaxedQKPVal inst lam, fun _ ⟨_, hv, heq⟩ ↦
      heq ▸ qkp1Obj_le_relaxedQKPVal_of_mem_polytope inst lam hv⟩ ⟨qkp1Lift inst S, hS_int.1, hS_eq⟩
  · refine csSup_le ⟨relaxedQKPVal inst lam, qkp1Lift inst S, hS_int, hS_eq⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    exact qkp1Obj_le_relaxedQKPVal_of_mem_intPoints inst lam hv
  · exact le_csSup ⟨relaxedQKPVal inst lam, fun _ ⟨_, hv, heq⟩ ↦
      heq ▸ qkp1Obj_le_relaxedQKPVal_of_mem_intPoints inst lam hv⟩ ⟨qkp1Lift inst S, hS_int, hS_eq⟩

/-- Directed bipartite implication closure digraph on `↥inst.graph.arcSet ⊕ V` with closure arcs
`y_{ij} → x_i` and `y_{ij} → x_j`. -/
def qkp1ClosureDigraph (inst : QKPInstance V) : Digraph (↥inst.graph.arcSet ⊕ V) where
  Adj x y := match x, y with
    | Sum.inl e, Sum.inr i => i = e.1.1 ∨ i = e.1.2
    | _, _ => False

lemma qkp1ClosureDigraph_def (inst : QKPInstance V) :
    qkp1ClosureDigraph inst =
      ⟨fun x y ↦ match x, y with
        | Sum.inl e, Sum.inr i => i = e.1.1 ∨ i = e.1.2
        | _, _ => False⟩ := rfl

@[simp, grind =]
lemma qkp1ClosureDigraph_adj_inl_inr (inst : QKPInstance V) (e : ↥inst.graph.arcSet) (i : V) :
    (qkp1ClosureDigraph inst).Adj (Sum.inl e) (Sum.inr i) ↔ i = e.1.1 ∨ i = e.1.2 := Iff.rfl

/-- Decidable adjacency for `qkp1ClosureDigraph` when `[DecidableEq V]`. -/
instance instDecidableRelQkp1ClosureDigraph [DecidableEq V] (inst : QKPInstance V) :
    DecidableRel (qkp1ClosureDigraph inst).Adj
  | Sum.inl e, Sum.inr i => inferInstanceAs (Decidable (i = e.1.1 ∨ i = e.1.2))
  | Sum.inl _, Sum.inl _ => inferInstanceAs (Decidable False)
  | Sum.inr _, _ => inferInstanceAs (Decidable False)

/-- Node weights for the `(\lambda-QKP1)` closure formulation: `u_{ij}` on arc-nodes `y_{ij}` and
`u_{ii} - λ q_i` on vertex-nodes `x_i`. -/
def qkp1ClosureWeight (inst : QKPInstance V) (lam : ℝ) : ↥inst.graph.arcSet ⊕ V → ℝ
  | Sum.inl e => inst.pairUtil e.1.1 e.1.2
  | Sum.inr i => inst.diagUtil i - lam * inst.cost i

@[simp, grind =]
lemma qkp1ClosureWeight_inl (inst : QKPInstance V) (lam : ℝ) (e : ↥inst.graph.arcSet) :
    qkp1ClosureWeight inst lam (Sum.inl e) = inst.pairUtil e.1.1 e.1.2 := rfl

@[simp, grind =]
lemma qkp1ClosureWeight_inr (inst : QKPInstance V) (lam : ℝ) (i : V) :
    qkp1ClosureWeight inst lam (Sum.inr i) = inst.diagUtil i - lam * inst.cost i := rfl

/-- Closure-network capacities (`TauCeti.picardCapacity` with arc capacity `M` representing `∞` on
`y_{ij} → x_i, x_j`, `u_{ij}` on `s → y_{ij}`, `0` on `y_{ij} → t`, `max (u_{ii} - λ q_i) 0` on
`s → x_i`, and `max (λ q_i - u_{ii}) 0` on `x_i → t`). -/
noncomputable def qkp1ClosureCapacity [Fintype V] (inst : QKPInstance V)
    [Fintype ↥inst.graph.arcSet] (lam M : ℝ) :
    TauCeti.Assignment
      (TauCeti.AuxTerminalHom (qkp1ClosureDigraph inst).AdjHom Finset.univ Finset.univ) ℝ :=
  TauCeti.picardCapacity (qkp1ClosureDigraph inst).AdjHom (qkp1ClosureWeight inst lam) M

lemma qkp1ClosureCapacity_def [Fintype V] (inst : QKPInstance V) [Fintype ↥inst.graph.arcSet]
    (lam M : ℝ) :
    qkp1ClosureCapacity inst lam M =
      TauCeti.picardCapacity (qkp1ClosureDigraph inst).AdjHom (qkp1ClosureWeight inst lam) M := rfl

/-- Selection-network specialization: whenever `u_{ii} - λ q_i ≤ 0` for a node `i`, its
source-adjacent capacity in `qkp1ClosureCapacity` vanishes and its sink-adjacent capacity equals
`λ q_i - u_{ii}` (when `u_{ii} ≤ 0` and `0 ≤ λ`, this holds for every node and the network reduces
to a pure bipartite selection network). -/
theorem qkp1ClosureCapacity_source_inr_eq_zero [Fintype V] (inst : QKPInstance V)
    [Fintype ↥inst.graph.arcSet] {lam : ℝ} (M : ℝ) {i : V}
    (hi : inst.diagUtil i - lam * inst.cost i ≤ 0) :
    qkp1ClosureCapacity inst lam M
        (TauCeti.AuxTerminalHom.source (Q := (qkp1ClosureDigraph inst).AdjHom)
          (A := Finset.univ) (B := Finset.univ) (Finset.mem_univ (Sum.inr i))) = 0 ∧
      qkp1ClosureCapacity inst lam M
          (TauCeti.AuxTerminalHom.sink (Q := (qkp1ClosureDigraph inst).AdjHom)
            (A := Finset.univ) (B := Finset.univ) (Finset.mem_univ (Sum.inr i))) =
        lam * inst.cost i - inst.diagUtil i := by
  simp only [qkp1ClosureCapacity_def, TauCeti.picardCapacity_source, TauCeti.picardCapacity_sink,
    qkp1ClosureWeight_inr]
  exact ⟨max_eq_right hi, by simpa using max_eq_left (sub_nonneg.mpr (sub_nonpos.mp hi))⟩

/-- Closed subsets of `qkp1ClosureDigraph inst` are characterized by arc-closure
`inl e ∈ U → inr e.1.1 ∈ U ∧ inr e.1.2 ∈ U`. -/
theorem isClosedSet_qkp1ClosureDigraph_iff (inst : QKPInstance V)
    (U : Finset (↥inst.graph.arcSet ⊕ V)) :
    TauCeti.IsClosedSet (qkp1ClosureDigraph inst).AdjHom U ↔
      ∀ e : ↥inst.graph.arcSet, Sum.inl e ∈ U → Sum.inr e.1.1 ∈ U ∧ Sum.inr e.1.2 ∈ U := by
  rw [TauCeti.isClosedSet_iff]
  constructor
  · intro h e he
    exact ⟨h (u := Sum.inl e) (v := Sum.inr e.1.1) ⟨⟨Or.inl rfl⟩⟩ he,
      h (u := Sum.inl e) (v := Sum.inr e.1.2) ⟨⟨Or.inr rfl⟩⟩ he⟩
  · rintro h (e | i) (e' | j) ⟨⟨hadj⟩⟩ hx
    · exact False.elim hadj
    · rcases hadj with rfl | rfl
      · exact (h e hx).1
      · exact (h e hx).2
    · exact False.elim hadj
    · exact False.elim hadj

/-- Closed lift of a vertex subset `S` into `↥inst.graph.arcSet ⊕ V`. -/
def qkp1ClosureLift [DecidableEq V] (inst : QKPInstance V) [Fintype ↥inst.graph.arcSet]
    (S : Finset V) : Finset (↥inst.graph.arcSet ⊕ V) :=
  (Finset.univ.filter fun e : ↥inst.graph.arcSet ↦ e.1.1 ∈ S ∧ e.1.2 ∈ S).map
      Function.Embedding.inl ∪
    S.map Function.Embedding.inr

lemma isClosedSet_qkp1ClosureLift [DecidableEq V] (inst : QKPInstance V)
    [Fintype ↥inst.graph.arcSet] (S : Finset V) :
    TauCeti.IsClosedSet (qkp1ClosureDigraph inst).AdjHom (qkp1ClosureLift inst S) := by
  rw [isClosedSet_qkp1ClosureDigraph_iff]
  intro e he
  simp only [qkp1ClosureLift, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
    true_and, Function.Embedding.inl_apply, Function.Embedding.inr_apply] at he ⊢
  rcases he with ⟨e', hmem, heq⟩ | ⟨i, _, hne⟩
  · cases heq
    exact ⟨Or.inr ⟨e.1.1, hmem.1, rfl⟩, Or.inr ⟨e.1.2, hmem.2, rfl⟩⟩
  · exact absurd hne Sum.inr_ne_inl

lemma closureWeight_qkp1ClosureLift [DecidableEq V] (inst : QKPInstance V)
    [Fintype ↥inst.graph.arcSet] (lam : ℝ) (S : Finset V) :
    TauCeti.closureWeight (qkp1ClosureWeight inst lam) (qkp1ClosureLift inst S) =
      relaxedQKPObj inst lam S := by
  rw [qkp1ClosureLift, TauCeti.closureWeight_apply, Finset.sum_union]
  · rw [Finset.sum_map, Finset.sum_map]
    simp only [Function.Embedding.inl_apply, Function.Embedding.inr_apply, qkp1ClosureWeight_inl,
      qkp1ClosureWeight_inr]
    rw [sum_arcSet_within_eq_pairUtilSum, Finset.sum_sub_distrib, ← Finset.mul_sum,
      relaxedQKPObj_def, qkpObj_def, diagUtilSum_def, costSum_def]
    ring
  · rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_map, Function.Embedding.inl_apply, Function.Embedding.inr_apply] at hx hy
    rcases hx with ⟨_, _, rfl⟩
    rcases hy with ⟨_, _, heq⟩
    exact Sum.inr_ne_inl heq

private lemma closureWeight_le_relaxedQKPObj_toRight [Finite V] (inst : QKPInstance V) (lam : ℝ)
    {U : Finset (↥inst.graph.arcSet ⊕ V)}
    (hU : TauCeti.IsClosedSet (qkp1ClosureDigraph inst).AdjHom U) :
    TauCeti.closureWeight (qkp1ClosureWeight inst lam) U ≤ relaxedQKPObj inst lam U.toRight := by
  classical
  let _ : Fintype ↥inst.graph.arcSet := Fintype.ofFinite _
  have hcl := (isClosedSet_qkp1ClosureDigraph_iff inst U).mp hU
  have hU_sub : U ⊆ qkp1ClosureLift inst U.toRight := by
    rintro (e | i) hx
    · simp only [qkp1ClosureLift, Finset.mem_union, Finset.mem_map, Finset.mem_filter,
        Finset.mem_univ, true_and, Function.Embedding.inl_apply, Finset.mem_toRight]
      exact Or.inl ⟨e, hcl e hx, rfl⟩
    · simp only [qkp1ClosureLift, Finset.mem_union, Finset.mem_map, Function.Embedding.inr_apply,
        Finset.mem_toRight]
      exact Or.inr ⟨i, hx, rfl⟩
  rw [← closureWeight_qkp1ClosureLift inst lam U.toRight, TauCeti.closureWeight_apply,
    TauCeti.closureWeight_apply, ← Finset.sum_sdiff hU_sub]
  refine le_add_of_nonneg_left (Finset.sum_nonneg fun x hx ↦ ?_)
  rw [Finset.mem_sdiff] at hx
  cases x with
  | inl e => simp [inst.pairUtil_nonneg]
  | inr i =>
    exfalso
    simp only [qkp1ClosureLift, Finset.mem_union, Finset.mem_map, Function.Embedding.inr_apply,
      Finset.mem_toRight] at hx
    rcases hx.1 with ⟨_, _, heq⟩ | ⟨j, hj, heq⟩
    · exact absurd heq Sum.inl_ne_inr
    · cases Sum.inr.inj heq
      exact absurd hj hx.2

/-- Equivalence between maximum-weight closure on `qkp1ClosureDigraph` and `(\lambda-QKP)`:
`maxClosureWeight (qkp1ClosureDigraph inst).AdjHom (qkp1ClosureWeight inst lam)` equals
`relaxedQKPVal inst lam`. -/
theorem maxClosureWeight_qkp1Closure_eq_relaxedQKPVal [Finite V] (inst : QKPInstance V)
    (lam : ℝ) :
    TauCeti.maxClosureWeight (qkp1ClosureDigraph inst).AdjHom (qkp1ClosureWeight inst lam) =
      relaxedQKPVal inst lam := by
  classical
  let _ : Fintype ↥inst.graph.arcSet := Fintype.ofFinite _
  refine le_antisymm ?_ ?_
  · obtain ⟨U, hU_closed, hU_eq⟩ :=
      TauCeti.exists_isClosedSet_closureWeight_eq_maxClosureWeight
        (qkp1ClosureDigraph inst).AdjHom (qkp1ClosureWeight inst lam)
    rw [← hU_eq]
    exact (closureWeight_le_relaxedQKPObj_toRight inst lam hU_closed).trans
      (relaxedQKPObj_le_relaxedQKPVal inst lam U.toRight)
  · obtain ⟨S, hS⟩ := exists_isRelaxedQKPOpt inst lam
    rw [← hS.relaxedQKPObj_eq_relaxedQKPVal, ← closureWeight_qkp1ClosureLift inst lam S]
    exact (isClosedSet_qkp1ClosureLift inst S).closureWeight_le_maxClosureWeight _

/-- Min-cut duality for the `(\lambda-QKP1)` closure network: for `M` strictly exceeding the total
positive weight `W⁺`, minimum `{σ}`–`{τ}` cuts of `qkp1ClosureCapacity` correspond to admissible
closed sets achieving `relaxedQKPVal inst lam`. -/
theorem isMinimum_qkp1ClosureCapacity_iff [Fintype V] [DecidableEq V] (inst : QKPInstance V)
    [Fintype ↥inst.graph.arcSet] {lam M : ℝ}
    (hM : TauCeti.posWeightSum (qkp1ClosureWeight inst lam) < M)
    {T : Finset ((↥inst.graph.arcSet ⊕ V) ⊕ Bool)} :
    TauCeti.TerminalCut.IsMinimum
        (fun U ↦ TauCeti.arrowSum (qkp1ClosureCapacity inst lam M) U Uᶜ)
        {Sum.inr false} {Sum.inr true} T ↔
      TauCeti.TerminalCut.IsAdmissible {Sum.inr false} {Sum.inr true} T ∧
        TauCeti.IsClosedSet (qkp1ClosureDigraph inst).AdjHom T.toLeft ∧
          TauCeti.closureWeight (qkp1ClosureWeight inst lam) T.toLeft = relaxedQKPVal inst lam := by
  simpa [qkp1ClosureCapacity_def, maxClosureWeight_qkp1Closure_eq_relaxedQKPVal] using
    (TauCeti.isMinimum_picardCapacity_iff (Q := (qkp1ClosureDigraph inst).AdjHom)
      (w := qkp1ClosureWeight inst lam) hM (S := T))

/-- Projecting any minimum cut in `qkp1ClosureCapacity inst lam M` onto `V` yields an optimal
solution to `λ`-QKP (`IsRelaxedQKPOpt inst lam`). -/
theorem isRelaxedQKPOpt_toRight_of_isMinimum_qkp1ClosureCapacity [Fintype V] [DecidableEq V]
    (inst : QKPInstance V) [Fintype ↥inst.graph.arcSet] {lam M : ℝ}
    (hM : TauCeti.posWeightSum (qkp1ClosureWeight inst lam) < M)
    {T : Finset ((↥inst.graph.arcSet ⊕ V) ⊕ Bool)}
    (hT : TauCeti.TerminalCut.IsMinimum
      (fun U ↦ TauCeti.arrowSum (qkp1ClosureCapacity inst lam M) U Uᶜ)
      {Sum.inr false} {Sum.inr true} T) :
    IsRelaxedQKPOpt inst lam T.toLeft.toRight := by
  obtain ⟨-, hclosed, hwt⟩ := (isMinimum_qkp1ClosureCapacity_iff inst hM).mp hT
  have hle_lift := hwt ▸ closureWeight_le_relaxedQKPObj_toRight inst lam hclosed
  exact (isRelaxedQKPOpt_iff_relaxedQKPObj_eq_relaxedQKPVal inst lam _).mpr
    (le_antisymm (relaxedQKPObj_le_relaxedQKPVal inst lam _) hle_lift)

/-- Exact minimum-cut capacity in `qkp1ClosureCapacity`: `minimumValue = W^+(λ) - g(λ)`. -/
theorem minimumValue_qkp1ClosureCapacity [Fintype V] [DecidableEq V] (inst : QKPInstance V)
    [Fintype ↥inst.graph.arcSet] {lam M : ℝ}
    (hM : TauCeti.posWeightSum (qkp1ClosureWeight inst lam) < M) :
    TauCeti.TerminalCut.minimumValue
        (fun U ↦ TauCeti.arrowSum (qkp1ClosureCapacity inst lam M) U Uᶜ)
        (Finset.disjoint_singleton.mpr (Sum.inr_injective.ne Bool.false_ne_true)) =
      TauCeti.posWeightSum (qkp1ClosureWeight inst lam) - relaxedQKPVal inst lam := by
  have hdual := TauCeti.maxClosureWeight_eq_posWeightSum_sub_minimumValue
    (Q := (qkp1ClosureDigraph inst).AdjHom) hM
  rw [maxClosureWeight_qkp1Closure_eq_relaxedQKPVal, ← qkp1ClosureCapacity_def] at hdual
  linarith

end QKP1AndFigure4

/-! ### Lemma 1, compact `(\lambda-QKP2)`, and total unimodularity -/

section Lemma1AndQKP2

variable {V : Type*}

/-- Excess-weight reformulation of the `λ`-QKP objective: for every subset `S : Finset V`,
`relaxedQKPObj inst lam S = (∑ i ∈ S, nodeExcessWeight inst lam i) - pairUtilSum inst S Sᶜ`. -/
theorem relaxedQKPObj_eq_excessObj [Fintype V] [DecidableEq V] (inst : QKPInstance V)
    (lam : ℝ) (S : Finset V) :
    relaxedQKPObj inst lam S =
      (∑ i ∈ S, nodeExcessWeight inst lam i) - pairUtilSum inst S Sᶜ := by
  have hdeg := outWeightedDegSum_eq_pairUtilSum_add_compl inst S
  rw [outWeightedDegSum_def] at hdeg
  rw [relaxedQKPObj_def, qkpObj_def, diagUtilSum_def, costSum_def]
  simp only [nodeExcessWeight_def, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  have hswap : (∑ i ∈ S, lam * inst.cost i) = lam * ∑ i ∈ S, inst.cost i := by
    rw [Finset.mul_sum]
  linarith

/-- Directed arc-node incidence matrix `E_{(i,j), k} = 1_{k = i} - 1_{k = j}` over `ℤ`. -/
def qkp2IncidenceMatrix (inst : QKPInstance V) [DecidableEq V] :
    Matrix ↥inst.graph.arcSet V ℤ :=
  Matrix.of fun e k ↦
    Pi.single (M := fun _ ↦ ℤ) e.1.1 1 k - Pi.single (M := fun _ ↦ ℤ) e.1.2 1 k

lemma qkp2IncidenceMatrix_def (inst : QKPInstance V) [DecidableEq V] :
    qkp2IncidenceMatrix inst =
      Matrix.of fun e k ↦
        Pi.single (M := fun _ ↦ ℤ) e.1.1 1 k - Pi.single (M := fun _ ↦ ℤ) e.1.2 1 k := rfl

/-- Constraint matrix `[E | -I]` of `(\lambda-QKP2)` corresponding to `x_i - x_j - z_{ij} ≤ 0`. -/
def qkp2Matrix (inst : QKPInstance V) [DecidableEq V] :
    Matrix ↥inst.graph.arcSet (V ⊕ ↥inst.graph.arcSet) ℤ :=
  Matrix.fromCols (qkp2IncidenceMatrix inst)
    (-(1 : Matrix ↥inst.graph.arcSet ↥inst.graph.arcSet ℤ))

lemma qkp2Matrix_def (inst : QKPInstance V) [DecidableEq V] :
    qkp2Matrix inst =
      Matrix.fromCols (qkp2IncidenceMatrix inst)
        (-(1 : Matrix ↥inst.graph.arcSet ↥inst.graph.arcSet ℤ)) := rfl

/-- Total unimodularity of the `(\lambda-QKP2)` constraint matrix `qkp2Matrix inst`: `[E | -I]` is
totally unimodular. -/
theorem isTotallyUnimodular_qkp2Matrix (inst : QKPInstance V) [DecidableEq V] :
    (qkp2Matrix inst).IsTotallyUnimodular := by
  have hE : (qkp2IncidenceMatrix inst).IsTotallyUnimodular := by
    rw [qkp2IncidenceMatrix_def]
    exact Matrix.isTotallyUnimodular_of_single_sub_single
      (fun e : ↥inst.graph.arcSet ↦ e.1.1) (fun e : ↥inst.graph.arcSet ↦ e.1.2)
  have hT : (Matrix.transpose (qkp2Matrix inst)).IsTotallyUnimodular := by
    rw [qkp2Matrix_def, Matrix.transpose_fromCols, Matrix.transpose_neg, Matrix.transpose_one]
    exact hE.transpose.fromRows_neg_one
  exact (Matrix.transpose_isTotallyUnimodular_iff (qkp2Matrix inst)).mp hT

/-- LP feasible polytope of `(\lambda-QKP2)` in `V ⊕ ↥inst.graph.arcSet → ℝ`: box constraints
`0 ≤ x_i, z_{ij} ≤ 1` and difference-excess constraints `x_i - x_j ≤ z_{ij}`. -/
def qkp2Polytope (inst : QKPInstance V) : Set (V ⊕ ↥inst.graph.arcSet → ℝ) :=
  {v | IsUnitBoxVec v ∧
    ∀ e : ↥inst.graph.arcSet, v (Sum.inl e.1.1) - v (Sum.inl e.1.2) ≤ v (Sum.inr e)}

lemma qkp2Polytope_def (inst : QKPInstance V) :
    qkp2Polytope inst =
      {v | IsUnitBoxVec v ∧
        ∀ e : ↥inst.graph.arcSet, v (Sum.inl e.1.1) - v (Sum.inl e.1.2) ≤ v (Sum.inr e)} := rfl

@[simp, grind =]
lemma mem_qkp2Polytope_iff {inst : QKPInstance V} {v : V ⊕ ↥inst.graph.arcSet → ℝ} :
    v ∈ qkp2Polytope inst ↔
      IsUnitBoxVec v ∧
        ∀ e : ↥inst.graph.arcSet, v (Sum.inl e.1.1) - v (Sum.inl e.1.2) ≤ v (Sum.inr e) :=
  Iff.rfl

private lemma qkp2Polytope_eq_box_inter [Fintype V] [DecidableEq V] (inst : QKPInstance V)
    [Fintype ↥inst.graph.arcSet] :
    qkp2Polytope inst =
      {v : V ⊕ ↥inst.graph.arcSet → ℝ |
        (fun _ ↦ ((0 : ℤ) : ℝ)) ≤ v ∧ v ≤ (fun _ ↦ ((1 : ℤ) : ℝ)) ∧
        (fun _ : ↥inst.graph.arcSet ↦ ((-2 : ℤ) : ℝ)) ≤
          Matrix.mulVec ((qkp2Matrix inst).map (Int.cast : ℤ → ℝ)) v ∧
        Matrix.mulVec ((qkp2Matrix inst).map (Int.cast : ℤ → ℝ)) v ≤
          (fun _ : ↥inst.graph.arcSet ↦ ((0 : ℤ) : ℝ))} := by
  have hmul : ∀ (v : V ⊕ ↥inst.graph.arcSet → ℝ) (e : ↥inst.graph.arcSet),
      Matrix.mulVec ((qkp2Matrix inst).map (Int.cast : ℤ → ℝ)) v e =
        v (Sum.inl e.1.1) - v (Sum.inl e.1.2) - v (Sum.inr e) := by
    intro v e
    change dotProduct (((qkp2Matrix inst).map (Int.cast : ℤ → ℝ)) e) v = _
    rw [dotProduct, Fintype.sum_sum_type]
    have h1 : (∑ i : V,
        ((qkp2Matrix inst).map (Int.cast : ℤ → ℝ)) e (Sum.inl i) * v (Sum.inl i)) =
        v (Sum.inl e.1.1) - v (Sum.inl e.1.2) := by
      have hsub : (∑ i : V,
          (((Pi.single (M := fun _ ↦ ℤ) e.1.1 1 i : ℤ) : ℝ) * v (Sum.inl i) -
            ((Pi.single (M := fun _ ↦ ℤ) e.1.2 1 i : ℤ) : ℝ) * v (Sum.inl i))) =
          v (Sum.inl e.1.1) - v (Sum.inl e.1.2) := by
        rw [Finset.sum_sub_distrib]
        congr 1
        · rw [Finset.sum_eq_single e.1.1]
          · simp
          · intro i _ hi
            simp [Pi.single_eq_of_ne hi]
          · simp
        · rw [Finset.sum_eq_single e.1.2]
          · simp
          · intro i _ hi
            simp [Pi.single_eq_of_ne hi]
          · simp
      convert hsub using 2 with i
      simp only [Matrix.map_apply, qkp2Matrix_def, Matrix.fromCols_apply_inl,
        qkp2IncidenceMatrix_def, Matrix.of_apply, Int.cast_sub, sub_mul]
    have h2 : (∑ e' : ↥inst.graph.arcSet,
        ((qkp2Matrix inst).map (Int.cast : ℤ → ℝ)) e (Sum.inr e') * v (Sum.inr e')) =
        -v (Sum.inr e) := by
      rw [Finset.sum_eq_single e]
      · simp [qkp2Matrix_def]
      · intro e' _ he'
        simp [qkp2Matrix_def, Ne.symm he']
      · simp
    change (∑ i : V, _) + (∑ e' : ↥inst.graph.arcSet, _) = _
    rw [h1, h2]
    ring
  ext v
  simp only [mem_qkp2Polytope_iff, Set.mem_ofPred_eq, Pi.le_def, Int.cast_zero, Int.cast_one,
    Int.cast_neg, Int.cast_ofNat, isUnitBoxVec_iff]
  constructor
  · rintro ⟨hbox, harc⟩
    refine ⟨fun j ↦ (hbox j).1, fun j ↦ (hbox j).2, fun e ↦ ?_, fun e ↦ ?_⟩
    · have h0 := (hbox (Sum.inl e.1.1)).1
      have h1 := (hbox (Sum.inl e.1.2)).2
      have hz := (hbox (Sum.inr e)).2
      rw [hmul]
      linarith
    · rw [hmul]
      exact sub_nonpos.mpr (harc e)
  · rintro ⟨hlo, hhi, -, harc⟩
    refine ⟨fun j ↦ ⟨hlo j, hhi j⟩, fun e ↦ sub_nonpos.mp ?_⟩
    have he := harc e
    rwa [hmul] at he

/-- `qkp2Polytope inst` is convex. -/
theorem convex_qkp2Polytope (inst : QKPInstance V) : Convex ℝ (qkp2Polytope inst) := by
  rintro x ⟨hbox_x, harc_x⟩ y ⟨hbox_y, harc_y⟩ a b ha hb hab
  refine ⟨fun i ↦ ?_, fun e ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨add_nonneg (mul_nonneg ha (hbox_x i).1) (mul_nonneg hb (hbox_y i).1),
      by nlinarith [(hbox_x i).2, (hbox_y i).2]⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hx := mul_le_mul_of_nonneg_left (harc_x e) ha
    have hy := mul_le_mul_of_nonneg_left (harc_y e) hb
    linarith

/-- Integrality of `(\lambda-QKP2)` extreme points: every extreme point of `qkp2Polytope inst` is
binary (`IsBinaryVec`). -/
theorem extremePoints_qkp2Polytope_subset_isBinaryVec [Finite V] (inst : QKPInstance V) :
    Set.extremePoints ℝ (qkp2Polytope inst) ⊆
      {v : V ⊕ ↥inst.graph.arcSet → ℝ | IsBinaryVec v} := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype ↥inst.graph.arcSet := Fintype.ofFinite _
  intro v hv
  have hv_mem : v ∈ qkp2Polytope inst := extremePoints_subset hv
  have hv_int : v ∈ intPoints (V ⊕ ↥inst.graph.arcSet) := by
    rw [qkp2Polytope_eq_box_inter inst] at hv
    exact (isTotallyUnimodular_qkp2Matrix inst).extremePoints_box_inter_subset_intPoints
      (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ -2) (fun _ ↦ 0) hv
  exact isBinaryVec_of_isUnitBox_of_intPoints (mem_qkp2Polytope_iff.mp hv_mem).1 hv_int

/-- **Integer-hull exactness for `(\lambda-QKP2)`:**
`integerHull (qkp2Polytope inst) = qkp2Polytope inst`. -/
theorem integerHull_qkp2Polytope_eq [Finite V] (inst : QKPInstance V) :
    integerHull (qkp2Polytope inst) = qkp2Polytope inst := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype ↥inst.graph.arcSet := Fintype.ofFinite _
  rw [qkp2Polytope_eq_box_inter inst]
  exact (isTotallyUnimodular_qkp2Matrix inst).integerHull_box_inter_eq
    (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ -2) (fun _ ↦ 0)

/-- Objective of `(\lambda-QKP2)`:
`∑_{i∈V} (d_i^+ + u_{ii} - λ q_i) x_i - ∑_{(i,j)∈A} u_{ij} z_{ij}`. -/
noncomputable def qkp2Obj [Fintype V] (inst : QKPInstance V) (lam : ℝ)
    (v : V ⊕ ↥inst.graph.arcSet → ℝ) : ℝ := by
  classical
  let _ : Fintype ↥inst.graph.arcSet := Fintype.ofFinite _
  exact (∑ i : V, nodeExcessWeight inst lam i * v (Sum.inl i)) -
    ∑ e : ↥inst.graph.arcSet, inst.pairUtil e.1.1 e.1.2 * v (Sum.inr e)

lemma qkp2Obj_def [Fintype V] (inst : QKPInstance V) (lam : ℝ)
    (v : V ⊕ ↥inst.graph.arcSet → ℝ) :
    qkp2Obj inst lam v =
      (by
        classical
        let _ : Fintype ↥inst.graph.arcSet := Fintype.ofFinite _
        exact (∑ i : V, nodeExcessWeight inst lam i * v (Sum.inl i)) -
          ∑ e : ↥inst.graph.arcSet, inst.pairUtil e.1.1 e.1.2 * v (Sum.inr e)) := rfl

/-- Explicit sum expansion of `qkp2Obj inst lam v` using any `[Fintype ↥inst.graph.arcSet]`
instance. -/
theorem qkp2Obj_eq_sum [Fintype V] (inst : QKPInstance V) [Fintype ↥inst.graph.arcSet]
    (lam : ℝ) (v : V ⊕ ↥inst.graph.arcSet → ℝ) :
    qkp2Obj inst lam v =
      (∑ i : V, nodeExcessWeight inst lam i * v (Sum.inl i)) -
        ∑ e : ↥inst.graph.arcSet, inst.pairUtil e.1.1 e.1.2 * v (Sum.inr e) := by
  rw [qkp2Obj_def]
  congr!

/-- Additivity of `qkp2Obj`. -/
theorem qkp2Obj_add [Fintype V] (inst : QKPInstance V) (lam : ℝ)
    (v₁ v₂ : V ⊕ ↥inst.graph.arcSet → ℝ) :
    qkp2Obj inst lam (v₁ + v₂) = qkp2Obj inst lam v₁ + qkp2Obj inst lam v₂ := by
  classical
  let _ : Fintype ↥inst.graph.arcSet := Fintype.ofFinite _
  simp only [qkp2Obj_eq_sum, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

/-- Scalar homogeneity of `qkp2Obj`. -/
theorem qkp2Obj_smul [Fintype V] (inst : QKPInstance V) (lam c : ℝ)
    (v : V ⊕ ↥inst.graph.arcSet → ℝ) :
    qkp2Obj inst lam (c • v) = c * qkp2Obj inst lam v := by
  classical
  let _ : Fintype ↥inst.graph.arcSet := Fintype.ofFinite _
  simp only [qkp2Obj_eq_sum, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Canonical binary lift of a subset `S : Finset V` into `(\lambda-QKP2)` variables:
`x_i = 1_{i ∈ S}` and `z_{(i,j)} = 1_{i ∈ S ∧ j ∉ S}`. -/
def qkp2Lift [DecidableEq V] (inst : QKPInstance V) (S : Finset V) :
    V ⊕ ↥inst.graph.arcSet → ℝ
  | Sum.inl i => if i ∈ S then 1 else 0
  | Sum.inr e => if e.1.1 ∈ S ∧ e.1.2 ∉ S then 1 else 0

lemma qkp2Lift_inl [DecidableEq V] (inst : QKPInstance V) (S : Finset V) (i : V) :
    qkp2Lift inst S (Sum.inl i) = if i ∈ S then 1 else 0 := rfl

lemma qkp2Lift_inr [DecidableEq V] (inst : QKPInstance V) (S : Finset V)
    (e : ↥inst.graph.arcSet) :
    qkp2Lift inst S (Sum.inr e) = if e.1.1 ∈ S ∧ e.1.2 ∉ S then 1 else 0 := rfl

/-- Every canonical lift `qkp2Lift inst S` is an integer feasible point of `qkp2Polytope inst`. -/
theorem qkp2Lift_mem_qkp2Polytope_inter_intPoints [DecidableEq V] (inst : QKPInstance V)
    (S : Finset V) :
    qkp2Lift inst S ∈ qkp2Polytope inst ∩ intPoints (V ⊕ ↥inst.graph.arcSet) := by
  refine ⟨mem_qkp2Polytope_iff.mpr ⟨fun k ↦ ?_, fun e ↦ ?_⟩, ?_⟩
  · cases k with
    | inl i => rw [qkp2Lift_inl]; split_ifs <;> norm_num
    | inr e => rw [qkp2Lift_inr]; split_ifs <;> norm_num
  · simp only [qkp2Lift_inl, qkp2Lift_inr]
    by_cases h1 : e.1.1 ∈ S <;> by_cases h2 : e.1.2 ∈ S <;> simp [h1, h2]
  · let z : V ⊕ ↥inst.graph.arcSet → ℤ
      | Sum.inl i => if i ∈ S then 1 else 0
      | Sum.inr e => if e.1.1 ∈ S ∧ e.1.2 ∉ S then 1 else 0
    refine ⟨z, funext fun k ↦ ?_⟩
    cases k with
    | inl i => change (z (Sum.inl i) : ℝ) = _; simp [z, qkp2Lift_inl]
    | inr e => change (z (Sum.inr e) : ℝ) = _; simp [z, qkp2Lift_inr]

/-- Evaluating `qkp2Obj` on `qkp2Lift inst S` recovers `relaxedQKPObj inst lam S`. -/
theorem qkp2Obj_qkp2Lift [Fintype V] [DecidableEq V] (inst : QKPInstance V) (lam : ℝ)
    (S : Finset V) :
    qkp2Obj inst lam (qkp2Lift inst S) = relaxedQKPObj inst lam S := by
  classical
  let _ : Fintype ↥inst.graph.arcSet := Fintype.ofFinite _
  rw [qkp2Obj_eq_sum, relaxedQKPObj_eq_excessObj]
  congr 1
  · simp only [qkp2Lift_inl, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun i : V ↦ i ∈ S) = S := by ext i; simp
    rw [hfilt]
  · simp only [qkp2Lift_inr, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    exact sum_arcSet_compl_eq_pairUtilSum inst S

/-- Every integer point of `qkp2Polytope inst` achieves `qkp2Obj ≤ relaxedQKPVal inst lam`. -/
theorem qkp2Obj_le_relaxedQKPVal_of_mem_intPoints [Fintype V] (inst : QKPInstance V) (lam : ℝ)
    {v : V ⊕ ↥inst.graph.arcSet → ℝ}
    (hv : v ∈ qkp2Polytope inst ∩ intPoints (V ⊕ ↥inst.graph.arcSet)) :
    qkp2Obj inst lam v ≤ relaxedQKPVal inst lam := by
  classical
  let _ : Fintype ↥inst.graph.arcSet := Fintype.ofFinite _
  obtain ⟨hv_poly, hv_int⟩ := hv
  obtain ⟨hbox, harc⟩ := mem_qkp2Polytope_iff.mp hv_poly
  have hv_bin : IsBinaryVec v := isBinaryVec_of_isUnitBox_of_intPoints hbox hv_int
  let S : Finset V := Finset.univ.filter fun i ↦ v (Sum.inl i) = 1
  have hi_eq : ∀ i : V,
      nodeExcessWeight inst lam i * v (Sum.inl i) =
        nodeExcessWeight inst lam i * qkp2Lift inst S (Sum.inl i) := by
    intro i
    rcases hv_bin (Sum.inl i) with h0 | h1
    · have hiS : i ∉ S := by simp [S, h0]
      simp [qkp2Lift_inl, h0, hiS]
    · have hiS : i ∈ S := by simp [S, h1]
      simp [qkp2Lift_inl, h1, hiS]
  have he_ge : ∀ e : ↥inst.graph.arcSet,
      inst.pairUtil e.1.1 e.1.2 * qkp2Lift inst S (Sum.inr e) ≤
        inst.pairUtil e.1.1 e.1.2 * v (Sum.inr e) := by
    intro e
    rw [qkp2Lift_inr]
    split_ifs with hcut
    · have hx1 : v (Sum.inl e.1.1) = 1 := by simpa [S] using hcut.1
      have hx2 : v (Sum.inl e.1.2) = 0 := by
        rcases hv_bin (Sum.inl e.1.2) with h0 | h1
        · exact h0
        · exfalso; apply hcut.2; simp [S, h1]
      have hz_ge : 1 ≤ v (Sum.inr e) := by linarith [harc e]
      have hz_eq : v (Sum.inr e) = 1 := le_antisymm (hbox (Sum.inr e)).2 hz_ge
      rw [mul_one, hz_eq, mul_one]
    · rw [mul_zero]
      exact mul_nonneg (inst.pairUtil_nonneg _ _) (hbox (Sum.inr e)).1
  calc qkp2Obj inst lam v
      = (∑ i : V, nodeExcessWeight inst lam i * v (Sum.inl i)) -
          ∑ e : ↥inst.graph.arcSet, inst.pairUtil e.1.1 e.1.2 * v (Sum.inr e) :=
        qkp2Obj_eq_sum _ _ _
    _ ≤ (∑ i : V, nodeExcessWeight inst lam i * qkp2Lift inst S (Sum.inl i)) -
          ∑ e : ↥inst.graph.arcSet, inst.pairUtil e.1.1 e.1.2 * qkp2Lift inst S (Sum.inr e) := by
        refine sub_le_sub (le_of_eq (Finset.sum_congr rfl fun i _ ↦ hi_eq i)) ?_
        exact Finset.sum_le_sum fun e _ ↦ he_ge e
    _ = qkp2Obj inst lam (qkp2Lift inst S) := (qkp2Obj_eq_sum _ _ _).symm
    _ = relaxedQKPObj inst lam S := qkp2Obj_qkp2Lift inst lam S
    _ ≤ relaxedQKPVal inst lam := relaxedQKPObj_le_relaxedQKPVal inst lam S

/-- Every fractional point of `qkp2Polytope inst` achieves `qkp2Obj` at most
`relaxedQKPVal inst lam`. -/
theorem qkp2Obj_le_relaxedQKPVal_of_mem_polytope [Fintype V] (inst : QKPInstance V) (lam : ℝ)
    {v : V ⊕ ↥inst.graph.arcSet → ℝ} (hv : v ∈ qkp2Polytope inst) :
    qkp2Obj inst lam v ≤ relaxedQKPVal inst lam := by
  let H : Set (V ⊕ ↥inst.graph.arcSet → ℝ) := {w | qkp2Obj inst lam w ≤ relaxedQKPVal inst lam}
  have hH_conv : Convex ℝ H := by
    rintro x hx y hy a b ha hb hab
    simp only [H, Set.mem_ofPred_eq] at hx hy ⊢
    rw [qkp2Obj_add, qkp2Obj_smul, qkp2Obj_smul]
    calc a * qkp2Obj inst lam x + b * qkp2Obj inst lam y
        ≤ a * relaxedQKPVal inst lam + b * relaxedQKPVal inst lam :=
          add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = (a + b) * relaxedQKPVal inst lam := (add_mul a b _).symm
      _ = relaxedQKPVal inst lam := by rw [hab, one_mul]
  have hsub : qkp2Polytope inst ∩ intPoints (V ⊕ ↥inst.graph.arcSet) ⊆ H :=
    fun _ hw ↦ qkp2Obj_le_relaxedQKPVal_of_mem_intPoints inst lam hw
  have hhull : integerHull (qkp2Polytope inst) ⊆ H := by
    rw [integerHull_def]
    exact convexHull_min hsub hH_conv
  rw [integerHull_qkp2Polytope_eq] at hhull
  exact hhull hv

/-- **Zero LP-relaxation gap for compact `(\lambda-QKP2)`:** both the LP relaxation and the
binary program over `qkp2Polytope inst` have supremum equal to `relaxedQKPVal inst lam`. -/
theorem sSup_qkp2Obj_polytope_eq_relaxedQKPVal [Fintype V] (inst : QKPInstance V) (lam : ℝ) :
    sSup (qkp2Obj inst lam '' qkp2Polytope inst) = relaxedQKPVal inst lam ∧
      sSup (qkp2Obj inst lam '' (qkp2Polytope inst ∩ intPoints (V ⊕ ↥inst.graph.arcSet))) =
        relaxedQKPVal inst lam := by
  classical
  obtain ⟨S, hS⟩ := exists_isRelaxedQKPOpt inst lam
  have hS_eq : qkp2Obj inst lam (qkp2Lift inst S) = relaxedQKPVal inst lam :=
    (qkp2Obj_qkp2Lift inst lam S).trans hS.relaxedQKPObj_eq_relaxedQKPVal
  have hS_int := qkp2Lift_mem_qkp2Polytope_inter_intPoints inst S
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · refine csSup_le ⟨relaxedQKPVal inst lam, qkp2Lift inst S, hS_int.1, hS_eq⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    exact qkp2Obj_le_relaxedQKPVal_of_mem_polytope inst lam hv
  · exact le_csSup ⟨relaxedQKPVal inst lam, fun _ ⟨_, hv, heq⟩ ↦
      heq ▸ qkp2Obj_le_relaxedQKPVal_of_mem_polytope inst lam hv⟩ ⟨qkp2Lift inst S, hS_int.1, hS_eq⟩
  · refine csSup_le ⟨relaxedQKPVal inst lam, qkp2Lift inst S, hS_int, hS_eq⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    exact qkp2Obj_le_relaxedQKPVal_of_mem_intPoints inst lam hv
  · exact le_csSup ⟨relaxedQKPVal inst lam, fun _ ⟨_, hv, heq⟩ ↦
      heq ▸ qkp2Obj_le_relaxedQKPVal_of_mem_intPoints inst lam hv⟩ ⟨qkp2Lift inst S, hS_int, hS_eq⟩

end Lemma1AndQKP2

/-! ### Figure 5 `s`-excess flow network and Lemma 2 -/

section Figure5AndLemma2

variable {V : Type*}

/-- `s`-excess flow-network capacities on `TauCeti.AuxTerminalHom inst.graph.AdjHom univ univ`:
original arcs carry `u_{ij}`, source arcs `(s, i)` carry `max (w_i(λ)) 0`, and sink arcs
`(j, t)` carry `max (-w_j(λ)) 0`. The underlying network topology is fixed independently of `λ`. -/
noncomputable def qkpStCap [Fintype V] (inst : QKPInstance V) (lam : ℝ) :
    TauCeti.Assignment
      (TauCeti.AuxTerminalHom inst.graph.AdjHom Finset.univ Finset.univ) ℝ :=
  TauCeti.auxTerminalCapacity
    (fun u v _ ↦ inst.pairUtil u v)
    (fun i ↦ max (nodeExcessWeight inst lam i) 0)
    (fun j ↦ max (-nodeExcessWeight inst lam j) 0)

lemma qkpStCap_def [Fintype V] (inst : QKPInstance V) (lam : ℝ) :
    qkpStCap inst lam =
      TauCeti.auxTerminalCapacity
        (fun u v _ ↦ inst.pairUtil u v)
        (fun i ↦ max (nodeExcessWeight inst lam i) 0)
        (fun j ↦ max (-nodeExcessWeight inst lam j) 0) := rfl

@[simp, grind =]
lemma qkpStCap_original [Fintype V] (inst : QKPInstance V) (lam : ℝ) {u v : V}
    (e : inst.graph.AdjHom u v) :
    qkpStCap inst lam (TauCeti.AuxTerminalHom.original (A := Finset.univ) (B := Finset.univ) e) =
      inst.pairUtil u v := by
  rw [qkpStCap_def, TauCeti.auxTerminalCapacity_original]

@[simp, grind =]
lemma qkpStCap_source [Fintype V] (inst : QKPInstance V) (lam : ℝ) {i : V}
    (hi : i ∈ (Finset.univ : Finset V)) :
    qkpStCap inst lam (TauCeti.AuxTerminalHom.source (Q := inst.graph.AdjHom)
      (B := Finset.univ) hi) = max (nodeExcessWeight inst lam i) 0 := by
  rw [qkpStCap_def, TauCeti.auxTerminalCapacity_source]

@[simp, grind =]
lemma qkpStCap_sink [Fintype V] (inst : QKPInstance V) (lam : ℝ) {j : V}
    (hj : j ∈ (Finset.univ : Finset V)) :
    qkpStCap inst lam (TauCeti.AuxTerminalHom.sink (Q := inst.graph.AdjHom)
      (A := Finset.univ) hj) = max (-nodeExcessWeight inst lam j) 0 := by
  rw [qkpStCap_def, TauCeti.auxTerminalCapacity_sink]

/-- All arc capacities of `qkpStCap inst lam` are nonnegative for every `lam : ℝ`. -/
theorem qkpStCap_nonneg [Fintype V] (inst : QKPInstance V) (lam : ℝ) :
    0 ≤ qkpStCap inst lam :=
  TauCeti.auxTerminalCapacity_nonneg
    (fun u v _ ↦ inst.pairUtil_nonneg u v)
    (fun _ _ ↦ le_max_right _ _)
    (fun _ _ ↦ le_max_right _ _)

/-- Lift of a vertex subset `S : Finset V` to an admissible `{Sum.inr false}`–`{Sum.inr true}`
cut `s ∪ S` in `V ⊕ Bool`. -/
def qkpStLift [DecidableEq V] (S : Finset V) : Finset (V ⊕ Bool) :=
  insert (Sum.inr false) (S.map Function.Embedding.inl)

@[simp, grind =]
lemma toLeft_qkpStLift [DecidableEq V] (S : Finset V) : (qkpStLift S).toLeft = S := by
  ext v
  simp [qkpStLift]

lemma isAdmissible_qkpStLift [DecidableEq V] (S : Finset V) :
    TauCeti.TerminalCut.IsAdmissible {Sum.inr false} {Sum.inr true} (qkpStLift S) := by
  rw [TauCeti.TerminalCut.isAdmissible_singleton]
  simp [qkpStLift]

/-- Exact capacity formula for any admissible `{Sum.inr false}`–`{Sum.inr true}` cut `T` in
`qkpStCap inst lam`: `arrowSum (qkpStCap inst lam) T Tᶜ = W^+(λ) - relaxedQKPObj inst lam
T.toLeft`. -/
theorem arrowSum_qkpStCap [Fintype V] [DecidableEq V] (inst : QKPInstance V)
    [∀ u v, Fintype (inst.graph.AdjHom u v)] (lam : ℝ) {T : Finset (V ⊕ Bool)}
    (hT : TauCeti.TerminalCut.IsAdmissible {Sum.inr false} {Sum.inr true} T) :
    TauCeti.arrowSum (qkpStCap inst lam) T Tᶜ =
      TauCeti.posWeightSum (nodeExcessWeight inst lam) - relaxedQKPObj inst lam T.toLeft := by
  obtain ⟨hσ, hτ⟩ := TauCeti.TerminalCut.isAdmissible_singleton.mp hT
  rw [qkpStCap_def, TauCeti.arrowSum_auxTerminalCapacity _ _ _ hσ hτ]
  have huniv_sdiff : (Finset.univ : Finset V) \ T.toLeft = T.toLeftᶜ := by ext v; simp
  have hmax : ∀ x : ℝ, max (-x) 0 = max x 0 - x := fun x ↦ by
    rcases le_total x 0 with hx | hx
    · rw [max_eq_left (neg_nonneg.mpr hx), max_eq_right hx, zero_sub]
    · rw [max_eq_right (neg_nonpos.mpr hx), max_eq_left hx, sub_self]
  have hw_eq :
      (∑ i ∈ Finset.univ \ T.toLeft, max (nodeExcessWeight inst lam i) 0) +
        (∑ j ∈ Finset.univ ∩ T.toLeft, max (-nodeExcessWeight inst lam j) 0) =
      TauCeti.posWeightSum (nodeExcessWeight inst lam) -
        ∑ i ∈ T.toLeft, nodeExcessWeight inst lam i := by
    rw [huniv_sdiff, Finset.univ_inter]
    simp_rw [hmax, Finset.sum_sub_distrib, ← add_sub_assoc,
      add_comm (∑ i ∈ T.toLeftᶜ, max (nodeExcessWeight inst lam i) 0)]
    rw [Finset.sum_add_sum_compl T.toLeft (fun i ↦ max (nodeExcessWeight inst lam i) 0),
      TauCeti.posWeightSum_eq_sum]
  rw [hw_eq, arrowSum_adjHom_eq_pairUtilSum, relaxedQKPObj_eq_excessObj]
  ring

@[simp]
theorem arrowSum_qkpStCap_lift [Fintype V] [DecidableEq V] (inst : QKPInstance V)
    [∀ u v, Fintype (inst.graph.AdjHom u v)] (lam : ℝ) (S : Finset V) :
    TauCeti.arrowSum (qkpStCap inst lam) (qkpStLift S) (qkpStLift S)ᶜ =
      TauCeti.posWeightSum (nodeExcessWeight inst lam) - relaxedQKPObj inst lam S := by
  rw [arrowSum_qkpStCap inst lam (isAdmissible_qkpStLift S), toLeft_qkpStLift]

/-- Minimum-cut equivalence in the `s`-excess network: an admissible `{Sum.inr false}`–`{Sum.inr
true}` cut `T` is a minimum cut in `qkpStCap inst lam` iff `T.toLeft` is an optimal solution to
`λ`-QKP (`IsRelaxedQKPOpt inst lam`). -/
theorem isMinimum_qkpStCap_iff [Fintype V] [DecidableEq V] (inst : QKPInstance V)
    [∀ u v, Fintype (inst.graph.AdjHom u v)] (lam : ℝ) {T : Finset (V ⊕ Bool)} :
    TauCeti.TerminalCut.IsMinimum (fun U ↦ TauCeti.arrowSum (qkpStCap inst lam) U Uᶜ)
        {Sum.inr false} {Sum.inr true} T ↔
      TauCeti.TerminalCut.IsAdmissible {Sum.inr false} {Sum.inr true} T ∧
        IsRelaxedQKPOpt inst lam T.toLeft := by
  rw [TauCeti.TerminalCut.isMinimum_iff]
  constructor
  · rintro ⟨hT, hmin⟩
    refine ⟨hT, fun S ↦ ?_⟩
    have hle := hmin (qkpStLift S) (isAdmissible_qkpStLift S)
    rw [arrowSum_qkpStCap inst lam hT, arrowSum_qkpStCap_lift] at hle
    linarith
  · rintro ⟨hT, hopt⟩
    refine ⟨hT, fun U hU ↦ ?_⟩
    rw [arrowSum_qkpStCap inst lam hT, arrowSum_qkpStCap inst lam hU]
    exact sub_le_sub_left (hopt U.toLeft) _

/-- Lifting `S : Finset V` via `qkpStLift S` yields a minimum `{Sum.inr false}`–`{Sum.inr true}`
cut in `qkpStCap inst lam` iff `IsRelaxedQKPOpt inst lam S`. -/
theorem isMinimum_qkpStCap_lift_iff [Fintype V] [DecidableEq V] (inst : QKPInstance V)
    [∀ u v, Fintype (inst.graph.AdjHom u v)] (lam : ℝ) (S : Finset V) :
    TauCeti.TerminalCut.IsMinimum (fun U ↦ TauCeti.arrowSum (qkpStCap inst lam) U Uᶜ)
        {Sum.inr false} {Sum.inr true} (qkpStLift S) ↔
      IsRelaxedQKPOpt inst lam S := by
  rw [isMinimum_qkpStCap_iff, toLeft_qkpStLift]
  exact and_iff_right (isAdmissible_qkpStLift S)

/-- Minimum-cut equivalence directly in `(\lambda-QKP2)` variables: `qkpStLift S` is a minimum
`{Sum.inr false}`–`{Sum.inr true}` cut in `qkpStCap inst lam` iff `qkp2Lift inst S` maximizes
`qkp2Obj inst lam` over all feasible integer points and all LP-feasible points of
`qkp2Polytope inst`. -/
theorem isMinimum_qkpStCap_lift_iff_qkp2 [Fintype V] [DecidableEq V] (inst : QKPInstance V)
    [∀ u v, Fintype (inst.graph.AdjHom u v)] (lam : ℝ) (S : Finset V) :
    TauCeti.TerminalCut.IsMinimum (fun U ↦ TauCeti.arrowSum (qkpStCap inst lam) U Uᶜ)
        {Sum.inr false} {Sum.inr true} (qkpStLift S) ↔
      (∀ v ∈ qkp2Polytope inst ∩ intPoints (V ⊕ ↥inst.graph.arcSet),
          qkp2Obj inst lam v ≤ qkp2Obj inst lam (qkp2Lift inst S)) ∧
        (∀ v ∈ qkp2Polytope inst,
          qkp2Obj inst lam v ≤ qkp2Obj inst lam (qkp2Lift inst S)) := by
  rw [isMinimum_qkpStCap_lift_iff]
  constructor
  · intro hS
    have hval : relaxedQKPVal inst lam = qkp2Obj inst lam (qkp2Lift inst S) := by
      rw [qkp2Obj_qkp2Lift, hS.relaxedQKPObj_eq_relaxedQKPVal]
    exact ⟨fun v hv ↦ (qkp2Obj_le_relaxedQKPVal_of_mem_intPoints inst lam hv).trans hval.le,
      fun v hv ↦ (qkp2Obj_le_relaxedQKPVal_of_mem_polytope inst lam hv).trans hval.le⟩
  · rintro ⟨hint, _⟩ T
    have hmem := qkp2Lift_mem_qkp2Polytope_inter_intPoints inst T
    have hle := hint (qkp2Lift inst T) hmem
    rwa [qkp2Obj_qkp2Lift, qkp2Obj_qkp2Lift] at hle

/-- Exact minimum-cut value in `qkpStCap inst lam`: `minimumValue = W^+(λ) - g(λ)`. -/
theorem minimumValue_qkpStCap [Fintype V] [DecidableEq V] (inst : QKPInstance V)
    [∀ u v, Fintype (inst.graph.AdjHom u v)] (lam : ℝ) :
    TauCeti.TerminalCut.minimumValue (fun U ↦ TauCeti.arrowSum (qkpStCap inst lam) U Uᶜ)
        (Finset.disjoint_singleton.mpr (Sum.inr_injective.ne Bool.false_ne_true)) =
      TauCeti.posWeightSum (nodeExcessWeight inst lam) - relaxedQKPVal inst lam := by
  obtain ⟨S, hS⟩ := exists_isRelaxedQKPOpt inst lam
  have hmin := (isMinimum_qkpStCap_lift_iff inst lam S).mpr hS
  have hval := ((TauCeti.TerminalCut.isMinimum_iff_value_eq
    (fun U ↦ TauCeti.arrowSum (qkpStCap inst lam) U Uᶜ)
    (Finset.disjoint_singleton.mpr (Sum.inr_injective.ne Bool.false_ne_true))).mp hmin).2
  rw [← hval, arrowSum_qkpStCap_lift, hS.relaxedQKPObj_eq_relaxedQKPVal]

end Figure5AndLemma2

/-! ### Section 8.1 multiplier upper bound `ub` -/

section MultiplierUpperBound

variable {V : Type*}

/-- Upper bound `max_{i ∈ V} (d_i^+ + u_{ii}) / q_i` on the range of relevant Lagrange
multipliers `λ`. Intended for instances with `0 < inst.cost i`. -/
noncomputable def lambdaUpperBound [Fintype V] [Nonempty V] (inst : QKPInstance V) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦
    (outWeightedDeg inst i + inst.diagUtil i) / inst.cost i

/-- Every node's ratio `(outWeightedDeg inst i + inst.diagUtil i) / inst.cost i` is bounded
above by `lambdaUpperBound inst`. -/
theorem le_lambdaUpperBound [Fintype V] [Nonempty V] (inst : QKPInstance V) (i : V) :
    (outWeightedDeg inst i + inst.diagUtil i) / inst.cost i ≤ lambdaUpperBound inst :=
  Finset.le_sup' (f := fun j ↦ (outWeightedDeg inst j + inst.diagUtil j) / inst.cost j)
    (Finset.mem_univ i)

/-- Above `lambdaUpperBound inst`, every node has nonpositive excess weight `w_i(λ) ≤ 0`. -/
theorem nodeExcessWeight_nonpos_of_lambdaUpperBound_le [Fintype V] [Nonempty V]
    (inst : QKPInstance V) (hcost_pos : ∀ i, 0 < inst.cost i) {lam : ℝ}
    (hlam : lambdaUpperBound inst ≤ lam) (i : V) :
    nodeExcessWeight inst lam i ≤ 0 := by
  rw [nodeExcessWeight_def, sub_nonpos]
  exact (div_le_iff₀ (hcost_pos i)).mp ((le_lambdaUpperBound inst i).trans hlam)

/-- Strictly above `lambdaUpperBound inst`, every node has strictly negative excess weight
`w_i(λ) < 0`. -/
theorem nodeExcessWeight_neg_of_lambdaUpperBound_lt [Fintype V] [Nonempty V]
    (inst : QKPInstance V) (hcost_pos : ∀ i, 0 < inst.cost i) {lam : ℝ}
    (hlam : lambdaUpperBound inst < lam) (i : V) :
    nodeExcessWeight inst lam i < 0 := by
  rw [nodeExcessWeight_def, sub_neg]
  exact (div_lt_iff₀ (hcost_pos i)).mp ((le_lambdaUpperBound inst i).trans_lt hlam)

/-- For every `lam ≥ lambdaUpperBound inst`, `∅` is an optimal `λ`-QKP solution. -/
theorem isRelaxedQKPOpt_empty_of_lambdaUpperBound_le [Fintype V] [Nonempty V]
    (inst : QKPInstance V) (hcost_pos : ∀ i, 0 < inst.cost i) {lam : ℝ}
    (hlam : lambdaUpperBound inst ≤ lam) :
    IsRelaxedQKPOpt inst lam ∅ := by
  classical
  intro S
  rw [relaxedQKPObj_empty, relaxedQKPObj_eq_excessObj]
  have hsum : (∑ i ∈ S, nodeExcessWeight inst lam i) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ nodeExcessWeight_nonpos_of_lambdaUpperBound_le inst hcost_pos hlam i
  have hcut := pairUtilSum_nonneg inst S Sᶜ
  linarith

/-- Strictly above `lambdaUpperBound inst`, `∅` is the unique `λ`-QKP optimal solution. -/
theorem isRelaxedQKPOpt_iff_empty_of_lambdaUpperBound_lt [Fintype V] [Nonempty V]
    (inst : QKPInstance V) (hcost_pos : ∀ i, 0 < inst.cost i) {lam : ℝ}
    (hlam : lambdaUpperBound inst < lam) (S : Finset V) :
    IsRelaxedQKPOpt inst lam S ↔ S = ∅ := by
  classical
  refine ⟨fun hS ↦ ?_,
    fun hS ↦ hS ▸ isRelaxedQKPOpt_empty_of_lambdaUpperBound_le inst hcost_pos hlam.le⟩
  by_contra hne
  obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have hsum_neg : (∑ i ∈ S, nodeExcessWeight inst lam i) < 0 := by
    have hlt_single : nodeExcessWeight inst lam i₀ < 0 :=
      nodeExcessWeight_neg_of_lambdaUpperBound_lt inst hcost_pos hlam i₀
    have hrest : (∑ i ∈ S.erase i₀, nodeExcessWeight inst lam i) ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦
        nodeExcessWeight_nonpos_of_lambdaUpperBound_le inst hcost_pos hlam.le i
    have hadd := Finset.add_sum_erase S (fun i ↦ nodeExcessWeight inst lam i) hi₀
    linarith
  have hrel_neg : relaxedQKPObj inst lam S < 0 := by
    rw [relaxedQKPObj_eq_excessObj]
    linarith [pairUtilSum_nonneg inst S Sᶜ]
  have h0 := hS ∅
  rw [relaxedQKPObj_empty] at h0
  linarith

/-- Whenever node costs are strictly positive, the first breakpoint slope satisfies
`firstBreakpointSlope inst ≤ max 0 (lambdaUpperBound inst)`, so
`[0, max 0 (lambdaUpperBound inst)]` contains every positive breakpoint slope. -/
theorem firstBreakpointSlope_le_max_zero_lambdaUpperBound [Fintype V] [Nonempty V]
    (inst : QKPInstance V) (hcost_pos : ∀ i, 0 < inst.cost i) :
    firstBreakpointSlope inst ≤ max 0 (lambdaUpperBound inst) := by
  refine (isRelaxedQKPOpt_empty_iff inst
    (fun S hS ↦ qkpObj_nonpos_of_costSum_eq_zero_of_cost_pos inst hcost_pos hS)
    (le_max_left 0 (lambdaUpperBound inst))).mp ?_
  exact isRelaxedQKPOpt_empty_of_lambdaUpperBound_le inst hcost_pos (le_max_right _ _)

end MultiplierUpperBound

end Papers.arxiv_2408_12183
