module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gioni Mexi, Felipe Serrano, Timo Berthold,
   Ambros Gleixner, Jakob Nordström, "Cut-based Conflict Analysis in Mixed Integer
   Programming", arXiv:2410.15110 (v2), https://arxiv.org/abs/2410.15110. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15110.CuttingPlanes
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conflict Analysis under Tight Propagations, Clausal Resolution, and 1-Row LP Geometry

This module formalizes Section 3 of `arXiv:2410.15110v2`, establishing when positive linear
resolution solves the fundamental conflict analysis problem and characterizing non-tight bound
propagation geometrically via one-row linear programs:

- Single-step conflict analysis (`IsConflictAnalysisSolution`) and global infeasibility detection
  (`global_infeasible_of_isConflictAnalysisSolution`).
- Propositional SAT clauses (`satClause`, `satReasonClause`, `satConflictClause`), unweighted
  additive resolution, validity and local infeasibility of the merged clause, and single-variable
  Fourier–Motzkin elimination over `ℝ` (`exists_update_satisfies_iff_resolve_satisfies`).
- Concrete counterexample on `Fin 5` demonstrating that generalized resolution (sum plus binary
  coefficient tightening) fails to preserve local infeasibility under non-tight binary propagation,
  together with the fractional extreme point `(0, 1, 1/2)` on the `x₁ = 0` face polytope.
- Preservation of local infeasibility by `resolve` whenever the reason constraint propagates
  tightly (`tight_prop_resolution`), proving opposite non-zero signs on the resolved coordinate and
  local infeasibility in both pre- and post-propagation states.
- Exact one-row linear programming characterization of `propBound` (`isLeast_coord_of_pos`),
  equivalence between non-tight propagation on integer variables and fractional one-row LP optima,
  automatic tightness of clausal propagations on `{0, 1}` local boxes, and integrality of all
  extreme points of clausal feasible regions in `[0, 1]^n`.

## Main declarations

- `Papers.«arxiv-2410.15110».IsConflictAnalysisSolution`,
  `Papers.«arxiv-2410.15110».global_infeasible_of_isConflictAnalysisSolution`.
- `Papers.«arxiv-2410.15110».satClause`, `Papers.«arxiv-2410.15110».satReasonClause`,
  `Papers.«arxiv-2410.15110».satConflictClause`,
  `Papers.«arxiv-2410.15110».satReasonClause_add_satConflictClause`,
  `Papers.«arxiv-2410.15110».isConflictAnalysisSolution_satClause_union`,
  `Papers.«arxiv-2410.15110».exists_update_satisfies_iff_resolve_satisfies`,
  `Papers.«arxiv-2410.15110».isInfeasible_resolve_of_relaxCoord_empty`.
- `Papers.«arxiv-2410.15110».ex1Reason`, `Papers.«arxiv-2410.15110».ex1Conflict`,
  `Papers.«arxiv-2410.15110».ex1PreState`, `Papers.«arxiv-2410.15110».ex1PostState`,
  `Papers.«arxiv-2410.15110».ex1FracVertex`, `Papers.«arxiv-2410.15110».ex1_generalized_resolution`,
  `Papers.«arxiv-2410.15110».ex1_face_extremePoint`.
- `Papers.«arxiv-2410.15110».tight_prop_resolution`.
- `Papers.«arxiv-2410.15110».isLeast_coord_of_pos`,
  `Papers.«arxiv-2410.15110».oneRowLP_not_isTightProp_iff`,
  `Papers.«arxiv-2410.15110».satReasonClause_tight_of_propagatesStep`,
  `Papers.«arxiv-2410.15110».isBinaryVec_of_mem_extremePoints_satClause`.

## Source correspondence

Compiled source in `chapters/conflicts01.tex`
(`arXiv:2410.15110v2`):

- `\label{sec:conflict-intuition}` (lines 27–33): `IsConflictAnalysisSolution`,
  `global_infeasible_of_isConflictAnalysisSolution`.
- `\label{eq:theSum}`, `\label{eq:theSum2}`, Remark 1 (lines 34–80): `satClause`,
  `satReasonClause`, `satConflictClause`, `satClause_satisfies_iff`,
  `satReasonClause_add_satConflictClause`, `satResolvent_satisfies_iff`,
  `isInfeasible_satResolvent`, `satClause_union_satisfies_of_isBinaryVec`,
  `isInfeasible_satClause_union`, `isConflictAnalysisSolution_satClause_union`,
  `exists_update_satisfies_iff_resolve_satisfies`, `isInfeasible_resolve_of_relaxCoord_empty`.
- `\label{ex:noconflict}`, `\label{fig:nonintegervertex}` (lines 89–101, 170–216): `ex1Reason`,
  `ex1Conflict`, `ex1PreState`, `ex1PostState`, `ex1FracVertex`, `ex1_propBound`,
  `ex1_not_isTightProp`, `ex1_deducedLower`, `ex1_propagatesStep`, `ex1_conflict_pre_post`,
  `ex1_generalized_resolution`, `ex1FracVertex_mem_and_isLeast`, `ex1_face_extremePoint`.
- `\label{prop:tight-prop-resolution}` (lines 112–142): `tight_prop_resolution`.
- `\label{eq:1-row}` (lines 143–156): `isLeast_coord_of_pos`, `isLeast_coord_eq_propBound_of_le`,
  `oneRowLP_not_isTightProp_iff`, `satReasonClause_tight_of_propagatesStep`,
  `isBinaryVec_of_mem_extremePoints_satClause`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2410_15110

open scoped Matrix
open BoxProjection Optimization

/-! ### Fundamental problem of conflict analysis -/

/-- A constraint `C_learn` solves the single-step conflict analysis problem for
`(C_confl, C_reason)` at local state `ρ` relative to global mixed-integer domain
`boundBox ℓG uG ∩ mixedIntPoints I` if `C_learn` is valid for all global mixed-integer points
satisfying `C_confl` and `C_reason`, and `C_learn` is locally infeasible under `ρ`. -/
def IsConflictAnalysisSolution {n : Type*} [Fintype n] (I : Set n) (ℓG uG : n → EReal)
    (C_confl C_reason : LinearConstraint n) (ρ : NodeState n) (C_learn : LinearConstraint n) :
    Prop :=
  (∀ x ∈ boundBox ℓG uG ∩ mixedIntPoints I,
    C_confl.Satisfies x → C_reason.Satisfies x → C_learn.Satisfies x) ∧
  IsInfeasible C_learn ρ

lemma isConflictAnalysisSolution_def {n : Type*} [Fintype n] (I : Set n) (ℓG uG : n → EReal)
    (C_confl C_reason : LinearConstraint n) (ρ : NodeState n) (C_learn : LinearConstraint n) :
    IsConflictAnalysisSolution I ℓG uG C_confl C_reason ρ C_learn =
      ((∀ x ∈ boundBox ℓG uG ∩ mixedIntPoints I,
        C_confl.Satisfies x → C_reason.Satisfies x → C_learn.Satisfies x) ∧
      IsInfeasible C_learn ρ) := by rfl

@[simp]
lemma isConflictAnalysisSolution_iff {n : Type*} [Fintype n] {I : Set n} {ℓG uG : n → EReal}
    {C_confl C_reason : LinearConstraint n} {ρ : NodeState n} {C_learn : LinearConstraint n} :
    IsConflictAnalysisSolution I ℓG uG C_confl C_reason ρ C_learn ↔
      (∀ x ∈ boundBox ℓG uG ∩ mixedIntPoints I,
        C_confl.Satisfies x → C_reason.Satisfies x → C_learn.Satisfies x) ∧
      IsInfeasible C_learn ρ := by rfl

/-- If a conflict-analysis solution `C_learn` is also infeasible on the global bounds `(ℓG, uG)`,
then no global mixed-integer point satisfies both `C_confl` and `C_reason`. -/
theorem global_infeasible_of_isConflictAnalysisSolution {n : Type*} [Fintype n] {I : Set n}
    {ℓG uG : n → EReal} {C_confl C_reason : LinearConstraint n} {ρ : NodeState n}
    {C_learn : LinearConstraint n}
    (hsol : IsConflictAnalysisSolution I ℓG uG C_confl C_reason ρ C_learn)
    (hboxG : IsExtendedBox ℓG uG)
    (hinfG : IsInfeasible C_learn (NodeState.ofBounds ℓG uG)) :
    ∀ x ∈ boundBox ℓG uG ∩ mixedIntPoints I, ¬ (C_confl.Satisfies x ∧ C_reason.Satisfies x) := by
  intro x hx ⟨hc, hr⟩
  have hlearn := (isConflictAnalysisSolution_iff.mp hsol).1 x hx hc hr
  have hxLoc : x ∈ (NodeState.ofBounds ℓG uG).localBox := by
    rw [NodeState.localBox_def, NodeState.ofBounds_ℓ, NodeState.ofBounds_u]; exact hx.1
  have hboxG' : IsExtendedBox (NodeState.ofBounds ℓG uG).ℓ (NodeState.ofBounds ℓG uG).u := by
    simpa using hboxG
  exact (isInfeasible_iff_forall_not_satisfies hboxG').mp hinfG x hxLoc hlearn

/-! ### Clausal resolution in SAT and Fourier–Motzkin elimination -/

/-- Propositional SAT clause `∑ i ∈ J₀, x i + ∑ j ∈ J₁, (1 - x j) ≥ 1` encoded as the linear
constraint `∑ i ∈ J₀, x i - ∑ j ∈ J₁, x j ≥ 1 - |J₁|` when `J₀` and `J₁` are disjoint. -/
noncomputable def satClause {n : Type*} (J₀ J₁ : Finset n) : LinearConstraint n where
  a := fun k ↦
    @ite ℝ (k ∈ J₀) (Classical.propDecidable (k ∈ J₀)) 1
      (@ite ℝ (k ∈ J₁) (Classical.propDecidable (k ∈ J₁)) (-1) 0)
  rhs := 1 - (J₁.card : ℝ)

lemma satClause_def {n : Type*} (J₀ J₁ : Finset n) :
    satClause J₀ J₁ =
      { a := fun k ↦
          @ite ℝ (k ∈ J₀) (Classical.propDecidable (k ∈ J₀)) 1
            (@ite ℝ (k ∈ J₁) (Classical.propDecidable (k ∈ J₁)) (-1) 0)
        rhs := 1 - (J₁.card : ℝ) } := by rfl

@[simp]
lemma satClause_a_of_mem_left {n : Type*} {J₀ J₁ : Finset n} {k : n} (hk : k ∈ J₀) :
    (satClause J₀ J₁).a k = 1 := by simp [satClause, hk]

@[simp]
lemma satClause_a_of_mem_right {n : Type*} {J₀ J₁ : Finset n} {k : n}
    (hk₀ : k ∉ J₀) (hk₁ : k ∈ J₁) :
    (satClause J₀ J₁).a k = -1 := by simp [satClause, hk₀, hk₁]

@[simp]
lemma satClause_a_of_notMem {n : Type*} {J₀ J₁ : Finset n} {k : n}
    (hk₀ : k ∉ J₀) (hk₁ : k ∉ J₁) :
    (satClause J₀ J₁).a k = 0 := by simp [satClause, hk₀, hk₁]

@[simp]
lemma satClause_rhs {n : Type*} (J₀ J₁ : Finset n) :
    (satClause J₀ J₁).rhs = 1 - (J₁.card : ℝ) := by rfl

/-- Reason clause `x_r + ∑ i ∈ J₀, x i + ∑ j ∈ J₁, (1 - x j) ≥ 1` with positive literal `x_r`. -/
noncomputable def satReasonClause {n : Type*} (r : n) (J₀ J₁ : Finset n) : LinearConstraint n :=
  satClause (@insert n (Finset n) (@Finset.instInsert n (Classical.decEq n)) r J₀) J₁

/-- Conflict clause `(1 - x_r) + ∑ i ∈ J₀', x i + ∑ j ∈ J₁', (1 - x j) ≥ 1` with negated literal
`1 - x_r`. -/
noncomputable def satConflictClause {n : Type*} (r : n) (J₀' J₁' : Finset n) :
    LinearConstraint n :=
  satClause J₀' (@insert n (Finset n) (@Finset.instInsert n (Classical.decEq n)) r J₁')

lemma satReasonClause_def {n : Type*} (r : n) (J₀ J₁ : Finset n) :
    satReasonClause r J₀ J₁ =
      satClause (@insert n (Finset n) (@Finset.instInsert n (Classical.decEq n)) r J₀) J₁ := by rfl

lemma satConflictClause_def {n : Type*} (r : n) (J₀' J₁' : Finset n) :
    satConflictClause r J₀' J₁' =
      satClause J₀' (@insert n (Finset n) (@Finset.instInsert n (Classical.decEq n)) r J₁') := by
  rfl

/-- Identification `satReasonClause r J₀ J₁ = satClause (insert r J₀) J₁`. -/
theorem satReasonClause_eq_insert {n : Type*} [DecidableEq n] (r : n) (J₀ J₁ : Finset n) :
    satReasonClause r J₀ J₁ = satClause (insert r J₀) J₁ := by
  rw [satReasonClause_def]; congr 1; ext k; simp

/-- Identification `satConflictClause r J₀' J₁' = satClause J₀' (insert r J₁')`. -/
theorem satConflictClause_eq_insert {n : Type*} [DecidableEq n] (r : n) (J₀' J₁' : Finset n) :
    satConflictClause r J₀' J₁' = satClause J₀' (insert r J₁') := by
  rw [satConflictClause_def]; congr 1; ext k; simp

@[simp]
lemma satReasonClause_a_self {n : Type*} (r : n) (J₀ J₁ : Finset n) :
    (satReasonClause r J₀ J₁).a r = 1 := by
  classical rw [satReasonClause_eq_insert]; simp

@[simp]
lemma satConflictClause_a_self {n : Type*} {r : n} (J₀' J₁' : Finset n) (hr₀' : r ∉ J₀') :
    (satConflictClause r J₀' J₁').a r = -1 := by
  classical rw [satConflictClause_eq_insert]; simp [hr₀']

@[simp]
lemma satReasonClause_rhs {n : Type*} (r : n) (J₀ J₁ : Finset n) :
    (satReasonClause r J₀ J₁).rhs = 1 - (J₁.card : ℝ) := by
  classical rw [satReasonClause_eq_insert, satClause_rhs]

private lemma dotProduct_satClause {n : Type*} [Fintype n] {J₀ J₁ : Finset n}
    (hdisj : Disjoint J₀ J₁) (x : n → ℝ) :
    (satClause J₀ J₁).a ⬝ᵥ x = (∑ i ∈ J₀, x i) - ∑ j ∈ J₁, x j := by
  classical
  rw [dotProduct, ← Finset.sum_sdiff (Finset.subset_univ (J₀ ∪ J₁))]
  have hout : ∑ k ∈ Finset.univ \ (J₀ ∪ J₁), (satClause J₀ J₁).a k * x k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hnot := (Finset.mem_sdiff.mp hk).2
      rw [Finset.mem_union, not_or] at hnot
      simp [hnot.1, hnot.2]
  rw [hout, zero_add, Finset.sum_union hdisj]
  have h₀ : ∑ i ∈ J₀, (satClause J₀ J₁).a i * x i = ∑ i ∈ J₀, x i :=
    Finset.sum_congr rfl fun i hi ↦ by simp [hi]
  have h₁ : ∑ j ∈ J₁, (satClause J₀ J₁).a j * x j = -∑ j ∈ J₁, x j := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.disjoint_right.mp hdisj hj, hj]
  linarith

/-- For disjoint `J₀` and `J₁`, `satClause J₀ J₁` is satisfied at `x` if and only if
`1 ≤ (∑ i ∈ J₀, x i) + ∑ j ∈ J₁, (1 - x j)`. -/
theorem satClause_satisfies_iff {n : Type*} [Fintype n] {J₀ J₁ : Finset n}
    (hdisj : Disjoint J₀ J₁) (x : n → ℝ) :
    (satClause J₀ J₁).Satisfies x ↔ 1 ≤ (∑ i ∈ J₀, x i) + ∑ j ∈ J₁, (1 - x j) := by
  rw [LinearConstraint.satisfies_iff, dotProduct_satClause hdisj, satClause_rhs]
  have hsub : ∑ j ∈ J₁, (1 - x j) = (J₁.card : ℝ) - ∑ j ∈ J₁, x j := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsub]; constructor <;> intro h <;> linarith

/-- Resolving `satReasonClause r J₀ J₁` with `satConflictClause r J₀' J₁'` on `r ∉ J₀'` coincides
with their unweighted sum and eliminates `r`. -/
theorem satReasonClause_add_satConflictClause {n : Type*} {r : n} {J₀ J₁ J₀' J₁' : Finset n}
    (hr₀' : r ∉ J₀') :
    resolve (satReasonClause r J₀ J₁) (satConflictClause r J₀' J₁') r =
      (satReasonClause r J₀ J₁).add (satConflictClause r J₀' J₁') ∧
    ((satReasonClause r J₀ J₁).add (satConflictClause r J₀' J₁')).a r = 0 := by
  refine ⟨?_, by simp [hr₀']⟩
  ext k <;> simp [hr₀']

/-- Satisfaction of the summed SAT resolvent at `x` is equivalent to
`1 ≤ ∑ i ∈ J₀, x i + ∑ i ∈ J₀', x i + ∑ j ∈ J₁, (1 - x j) + ∑ j ∈ J₁', (1 - x j)`. -/
theorem satResolvent_satisfies_iff {n : Type*} [Fintype n] {r : n} {J₀ J₁ J₀' J₁' : Finset n}
    (hdisj : Disjoint J₀ J₁) (hdisj' : Disjoint J₀' J₁')
    (hr₀ : r ∉ J₀) (hr₁ : r ∉ J₁) (hr₀' : r ∉ J₀') (hr₁' : r ∉ J₁') (x : n → ℝ) :
    ((satReasonClause r J₀ J₁).add (satConflictClause r J₀' J₁')).Satisfies x ↔
      1 ≤ (∑ i ∈ J₀, x i) + (∑ i ∈ J₀', x i) +
        (∑ j ∈ J₁, (1 - x j)) + ∑ j ∈ J₁', (1 - x j) := by
  classical
  rw [LinearConstraint.satisfies_iff, satReasonClause_eq_insert, satConflictClause_eq_insert]
  have hdR : Disjoint (insert r J₀) J₁ := Finset.disjoint_insert_left.mpr ⟨hr₁, hdisj⟩
  have hdC : Disjoint J₀' (insert r J₁') := Finset.disjoint_insert_right.mpr ⟨hr₀', hdisj'⟩
  have hdot : ((satClause (insert r J₀) J₁).add (satClause J₀' (insert r J₁'))).a ⬝ᵥ x =
      (satClause (insert r J₀) J₁).a ⬝ᵥ x + (satClause J₀' (insert r J₁')).a ⬝ᵥ x := by
    simp only [dotProduct, LinearConstraint.add_a, add_mul, Finset.sum_add_distrib]
  rw [hdot, dotProduct_satClause hdR, dotProduct_satClause hdC,
    Finset.sum_insert hr₀, Finset.sum_insert hr₁', LinearConstraint.add_rhs,
    satClause_rhs, satClause_rhs, Finset.card_insert_of_notMem hr₁', Nat.cast_add, Nat.cast_one]
  have hs₁ : ∑ j ∈ J₁, (1 - x j) = (J₁.card : ℝ) - ∑ j ∈ J₁, x j := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hs₁' : ∑ j ∈ J₁', (1 - x j) = (J₁'.card : ℝ) - ∑ j ∈ J₁', x j := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hs₁, hs₁']; constructor <;> intro h <;> linarith

/-- Global continuous validity and local infeasibility of the un-tightened SAT resolvent when
`ρ.u i ≤ 0` on `J₀ ∪ J₀'` and `1 ≤ ρ.ℓ j` on `J₁ ∪ J₁'`. -/
theorem isInfeasible_satResolvent {n : Type*} [Fintype n] [DecidableEq n] {r : n}
    {J₀ J₁ J₀' J₁' : Finset n} (hdisj : Disjoint J₀ J₁) (hdisj' : Disjoint J₀' J₁')
    (hr₀ : r ∉ J₀) (hr₁ : r ∉ J₁) (hr₀' : r ∉ J₀') (hr₁' : r ∉ J₁')
    {ρ : NodeState n} (hbox : IsExtendedBox ρ.ℓ ρ.u)
    (hu₀ : ∀ i ∈ J₀ ∪ J₀', ρ.u i ≤ 0) (hℓ₁ : ∀ j ∈ J₁ ∪ J₁', 1 ≤ ρ.ℓ j) :
    (∀ x : n → ℝ, (satReasonClause r J₀ J₁).Satisfies x →
      (satConflictClause r J₀' J₁').Satisfies x →
      (resolve (satReasonClause r J₀ J₁) (satConflictClause r J₀' J₁') r).Satisfies x) ∧
    IsInfeasible (resolve (satReasonClause r J₀ J₁) (satConflictClause r J₀' J₁') r) ρ := by
  refine ⟨fun x h₁ h₂ ↦ resolve_satisfies r h₁ h₂, ?_⟩
  rw [(satReasonClause_add_satConflictClause hr₀').1, isInfeasible_iff_forall_not_satisfies hbox]
  intro x hx hsat
  rw [satResolvent_satisfies_iff hdisj hdisj' hr₀ hr₁ hr₀' hr₁'] at hsat
  have hs₀ : ∑ i ∈ J₀, x i ≤ 0 := Finset.sum_nonpos fun i hi ↦ by
    exact_mod_cast le_trans (NodeState.mem_localBox_iff.mp hx i).2
      (hu₀ i (Finset.mem_union_left J₀' hi))
  have hs₀' : ∑ i ∈ J₀', x i ≤ 0 := Finset.sum_nonpos fun i hi ↦ by
    exact_mod_cast le_trans (NodeState.mem_localBox_iff.mp hx i).2
      (hu₀ i (Finset.mem_union_right J₀ hi))
  have hs₁ : ∑ j ∈ J₁, (1 - x j) ≤ 0 := Finset.sum_nonpos fun j hj ↦ by
    have h1 : (1 : ℝ) ≤ x j := by
      exact_mod_cast le_trans (hℓ₁ j (Finset.mem_union_left J₁' hj))
        (NodeState.mem_localBox_iff.mp hx j).1
    linarith
  have hs₁' : ∑ j ∈ J₁', (1 - x j) ≤ 0 := Finset.sum_nonpos fun j hj ↦ by
    have h1 : (1 : ℝ) ≤ x j := by
      exact_mod_cast le_trans (hℓ₁ j (Finset.mem_union_right J₁ hj))
        (NodeState.mem_localBox_iff.mp hx j).1
    linarith
  linarith

/-- Validity of the coefficient-tightened clause `satClause (J₀ ∪ J₀') (J₁ ∪ J₁')` on all binary
vectors `x ∈ {0, 1}^n` satisfying both `satReasonClause r J₀ J₁` and
`satConflictClause r J₀' J₁'`. -/
theorem satClause_union_satisfies_of_isBinaryVec {n : Type*} [Fintype n] [DecidableEq n] {r : n}
    {J₀ J₁ J₀' J₁' : Finset n} (hdisj : Disjoint (J₀ ∪ J₀') (J₁ ∪ J₁'))
    (hr₀ : r ∉ J₀) (hr₁ : r ∉ J₁) (hr₀' : r ∉ J₀') (hr₁' : r ∉ J₁')
    {x : n → ℝ} (hx : IsBinaryVec x)
    (hR : (satReasonClause r J₀ J₁).Satisfies x)
    (hC : (satConflictClause r J₀' J₁').Satisfies x) :
    (satClause (J₀ ∪ J₀') (J₁ ∪ J₁')).Satisfies x := by
  have hd : Disjoint J₀ J₁ :=
    hdisj.mono Finset.subset_union_left Finset.subset_union_left
  have hd' : Disjoint J₀' J₁' :=
    hdisj.mono Finset.subset_union_right Finset.subset_union_right
  have hres := resolve_satisfies r hR hC
  rw [(satReasonClause_add_satConflictClause hr₀').1,
    satResolvent_satisfies_iff hd hd' hr₀ hr₁ hr₀' hr₁'] at hres
  rw [satClause_satisfies_iff hdisj]
  have hx01 := isUnitIntervalVec_iff.mp hx.isUnitIntervalVec
  by_cases hex : (∃ i ∈ J₀ ∪ J₀', x i = 1) ∨ ∃ j ∈ J₁ ∪ J₁', x j = 0
  · rcases hex with ⟨i₀, hi₀, hxi₀⟩ | ⟨j₀, hj₀, hxj₀⟩
    · have h1 : 1 ≤ ∑ i ∈ J₀ ∪ J₀', x i := by
        rw [← hxi₀]; exact Finset.single_le_sum (fun i _ ↦ (hx01 i).1) hi₀
      have h2 : 0 ≤ ∑ j ∈ J₁ ∪ J₁', (1 - x j) :=
        Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (hx01 j).2
      linarith
    · have h1 : 0 ≤ ∑ i ∈ J₀ ∪ J₀', x i := Finset.sum_nonneg fun i _ ↦ (hx01 i).1
      have h2 : 1 ≤ ∑ j ∈ J₁ ∪ J₁', (1 - x j) :=
        calc
          (1 : ℝ) = 1 - x j₀ := by linarith
          _ ≤ ∑ j ∈ J₁ ∪ J₁', (1 - x j) :=
            Finset.single_le_sum (fun j _ ↦ sub_nonneg.mpr (hx01 j).2) hj₀
      linarith
  · push Not at hex
    have hall₀ : ∀ i ∈ J₀ ∪ J₀', x i = 0 := fun i hi ↦ by
      rcases hx i with h0 | h1
      · exact h0
      · exact (hex.1 i hi h1).elim
    have hall₁ : ∀ j ∈ J₁ ∪ J₁', 1 - x j = 0 := fun j hj ↦ by
      rcases hx j with h0 | h1
      · exact (hex.2 j hj h0).elim
      · linarith
    have z1 : ∑ i ∈ J₀, x i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ hall₀ i (Finset.mem_union_left J₀' hi)
    have z2 : ∑ i ∈ J₀', x i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ hall₀ i (Finset.mem_union_right J₀ hi)
    have z3 : ∑ j ∈ J₁, (1 - x j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ hall₁ j (Finset.mem_union_left J₁' hj)
    have z4 : ∑ j ∈ J₁', (1 - x j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ hall₁ j (Finset.mem_union_right J₁ hj)
    linarith

/-- Local infeasibility of `satClause (J₀ ∪ J₀') (J₁ ∪ J₁')` when `ρ.u i ≤ 0` on `J₀ ∪ J₀'` and
`1 ≤ ρ.ℓ j` on `J₁ ∪ J₁'`. -/
theorem isInfeasible_satClause_union {n : Type*} [Fintype n] [DecidableEq n]
    {J₀ J₁ J₀' J₁' : Finset n} (hdisj : Disjoint (J₀ ∪ J₀') (J₁ ∪ J₁'))
    {ρ : NodeState n} (hbox : IsExtendedBox ρ.ℓ ρ.u)
    (hu₀ : ∀ i ∈ J₀ ∪ J₀', ρ.u i ≤ 0) (hℓ₁ : ∀ j ∈ J₁ ∪ J₁', 1 ≤ ρ.ℓ j) :
    IsInfeasible (satClause (J₀ ∪ J₀') (J₁ ∪ J₁')) ρ := by
  rw [isInfeasible_iff_forall_not_satisfies hbox]
  intro x hx hsat
  rw [satClause_satisfies_iff hdisj] at hsat
  have hs₀ : ∑ i ∈ J₀ ∪ J₀', x i ≤ 0 := Finset.sum_nonpos fun i hi ↦ by
    exact_mod_cast le_trans (NodeState.mem_localBox_iff.mp hx i).2 (hu₀ i hi)
  have hs₁ : ∑ j ∈ J₁ ∪ J₁', (1 - x j) ≤ 0 := Finset.sum_nonpos fun j hj ↦ by
    have h1 : (1 : ℝ) ≤ x j := by
      exact_mod_cast le_trans (hℓ₁ j hj) (NodeState.mem_localBox_iff.mp hx j).1
    linarith
  linarith

/-- Clausal resolution with coefficient tightening solves `IsConflictAnalysisSolution` for pure
binary programs on `[0, 1]^n`. -/
theorem isConflictAnalysisSolution_satClause_union {n : Type*} [Fintype n] [DecidableEq n] {r : n}
    {J₀ J₁ J₀' J₁' : Finset n} (hdisj : Disjoint (J₀ ∪ J₀') (J₁ ∪ J₁'))
    (hr₀ : r ∉ J₀) (hr₁ : r ∉ J₁) (hr₀' : r ∉ J₀') (hr₁' : r ∉ J₁')
    {ρ : NodeState n} (hbox : IsExtendedBox ρ.ℓ ρ.u)
    (hu₀ : ∀ i ∈ J₀ ∪ J₀', ρ.u i ≤ 0) (hℓ₁ : ∀ j ∈ J₁ ∪ J₁', 1 ≤ ρ.ℓ j) :
    IsConflictAnalysisSolution Set.univ (fun _ ↦ 0) (fun _ ↦ 1)
      (satConflictClause r J₀' J₁') (satReasonClause r J₀ J₁) ρ
      (satClause (J₀ ∪ J₀') (J₁ ∪ J₁')) := by
  rw [isConflictAnalysisSolution_iff]
  refine ⟨fun x hx hC hR ↦ ?_, isInfeasible_satClause_union hdisj hbox hu₀ hℓ₁⟩
  have hbin : IsBinaryVec x := isBinaryVec_iff.mpr fun k ↦ by
    have h01 := mem_boundBox_iff.mp hx.1 k
    have h0 : ((0 : ℤ) : ℝ) ≤ x k := by exact_mod_cast h01.1
    have h1 : x k ≤ ((1 : ℤ) : ℝ) := by exact_mod_cast h01.2
    rcases mem_mixedIntPoints_iff.mp hx.2 k (Set.mem_univ k) with ⟨z, hz⟩
    rw [← hz] at h0 h1 ⊢
    have hz0 : 0 ≤ z := Int.cast_le.mp h0
    have hz1 : z ≤ 1 := Int.cast_le.mp h1
    have hzor : z = 0 ∨ z = 1 := by omega
    rcases hzor with rfl | rfl
    · simp
    · simp
  exact satClause_union_satisfies_of_isBinaryVec hdisj hr₀ hr₁ hr₀' hr₁' hbin hR hC

/-- Single-variable Fourier–Motzkin elimination over `ℝ`: when `0 < C₁.a r` and `C₂.a r < 0`,
`resolve C₁ C₂ r` characterizes the exact projection of `{y | C₁.Satisfies y ∧ C₂.Satisfies y}`
along coordinate `r`. -/
theorem exists_update_satisfies_iff_resolve_satisfies {n : Type*} [Fintype n] [DecidableEq n]
    {C₁ C₂ : LinearConstraint n} {r : n} (h₁ : 0 < C₁.a r) (h₂ : C₂.a r < 0) (x : n → ℝ) :
    (∃ t : ℝ, C₁.Satisfies (Function.update x r t) ∧ C₂.Satisfies (Function.update x r t)) ↔
      (resolve C₁ C₂ r).Satisfies x := by
  have hr0 : (resolve C₁ C₂ r).a r = 0 :=
    resolve_a_self_of_mul_nonpos (le_of_lt (mul_neg_of_pos_of_neg h₁ h₂))
  constructor
  · rintro ⟨t, ht₁, ht₂⟩
    have hres := resolve_satisfies r ht₁ ht₂
    rw [LinearConstraint.satisfies_iff] at hres ⊢
    have heq : (resolve C₁ C₂ r).a ⬝ᵥ Function.update x r t = (resolve C₁ C₂ r).a ⬝ᵥ x := by
      rw [dotProduct, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r), hr0, zero_mul, zero_mul]
      congr 1
      exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
    rwa [heq] at hres
  · intro hres
    let S₁ : ℝ := ∑ j ∈ Finset.univ.erase r, C₁.a j * x j
    let S₂ : ℝ := ∑ j ∈ Finset.univ.erase r, C₂.a j * x j
    let t : ℝ := (C₁.rhs - S₁) / C₁.a r
    refine ⟨t, ?_, ?_⟩
    · rw [LinearConstraint.satisfies_iff, dotProduct,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
      have heq : ∑ j ∈ Finset.univ.erase r, C₁.a j * Function.update x r t j = S₁ :=
        Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
      rw [heq, Function.update_self, mul_div_cancel₀ _ (ne_of_gt h₁)]
      linarith
    · rw [LinearConstraint.satisfies_iff, dotProduct,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
      have heq : ∑ j ∈ Finset.univ.erase r, C₂.a j * Function.update x r t j = S₂ :=
        Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
      rw [heq, Function.update_self]
      rw [LinearConstraint.satisfies_iff, resolve_rhs, dotProduct,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r), hr0, zero_mul, zero_add] at hres
      have hlin : ∑ j ∈ Finset.univ.erase r, (resolve C₁ C₂ r).a j * x j =
          (-C₂.a r) * S₁ + C₁.a r * S₂ := by
        simp only [S₁, S₂, resolve_a, abs_of_pos h₁, abs_of_neg h₂, add_mul, mul_assoc,
          Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [abs_of_pos h₁, abs_of_neg h₂, hlin] at hres
      have hprod : 0 ≤ C₁.a r * (C₂.a r * t + S₂ - C₂.rhs) := by
        have ht_eq : C₁.a r * (C₂.a r * t) = C₂.a r * (C₁.rhs - S₁) := by
          simp only [t]
          rw [← mul_assoc, mul_comm (C₁.a r) (C₂.a r), mul_assoc,
            mul_div_cancel₀ _ (ne_of_gt h₁)]
        linarith
      linarith [nonneg_of_mul_nonneg_right hprod h₁]

/-- If relaxing coordinate `r` of a nonempty state `ρ` to `(-∞, ∞)` leaves `{C₁, C₂}` infeasible,
then Fourier–Motzkin projection `resolve C₁ C₂ r` is locally infeasible in `ρ`. -/
theorem isInfeasible_resolve_of_relaxCoord_empty {n : Type*} [Fintype n]
    {C₁ C₂ : LinearConstraint n} {ρ : NodeState n} {r : n} (hbox : IsExtendedBox ρ.ℓ ρ.u)
    (h₁ : 0 < C₁.a r) (h₂ : C₂.a r < 0)
    (hempty : {x ∈ (ρ.relaxCoord (fun _ ↦ ⊥) (fun _ ↦ ⊤) r).localBox |
      C₁.Satisfies x ∧ C₂.Satisfies x} = ∅) :
    IsInfeasible (resolve C₁ C₂ r) ρ := by
  classical
  rw [isInfeasible_iff_forall_not_satisfies hbox]
  intro x hx hsat
  rcases (exists_update_satisfies_iff_resolve_satisfies h₁ h₂ x).mpr hsat with ⟨t, ht₁, ht₂⟩
  have hmem : Function.update x r t ∈ (ρ.relaxCoord (fun _ ↦ ⊥) (fun _ ↦ ⊤) r).localBox := by
    rw [NodeState.mem_localBox_iff]
    intro k
    by_cases hkr : k = r
    · subst hkr; simp
    · simpa [hkr] using NodeState.mem_localBox_iff.mp hx k
  have hin : Function.update x r t ∈
      {y ∈ (ρ.relaxCoord (fun _ ↦ ⊥) (fun _ ↦ ⊤) r).localBox |
        C₁.Satisfies y ∧ C₂.Satisfies y} := ⟨hmem, ht₁, ht₂⟩
  rw [hempty] at hin
  exact hin

/-! ### Failure of generalized resolution under non-tight binary propagation -/

/-- Reason constraint `x₁ + x₂ + 2 x₃ ≥ 2` on `Fin 5`. -/
def ex1Reason : LinearConstraint (Fin 5) where
  a := ![1, 1, 2, 0, 0]
  rhs := 2

/-- Conflict constraint `x₁ - 2 x₃ + x₄ + x₅ ≥ 1` on `Fin 5`. -/
def ex1Conflict : LinearConstraint (Fin 5) where
  a := ![1, 0, -2, 1, 1]
  rhs := 1

/-- Pre-propagation local state `{0} × [0, 1]⁴` on `Fin 5`. -/
noncomputable def ex1PreState : NodeState (Fin 5) :=
  NodeState.ofBounds ![0, 0, 0, 0, 0] ![0, 1, 1, 1, 1]

/-- Post-propagation local state `{0} × [0, 1] × {1} × [0, 1]²` after tightening `x₃ ≥ 1`. -/
noncomputable def ex1PostState : NodeState (Fin 5) :=
  NodeState.ofBounds ![0, 0, 1, 0, 0] ![0, 1, 1, 1, 1]

/-- Fractional optimal vertex `(0, 1, 1/2, 0, 0)` of the one-row LP for `ex1Reason` over
`ex1PreState`. -/
noncomputable def ex1FracVertex : Fin 5 → ℝ := ![0, 1, 1 / 2, 0, 0]

lemma ex1Reason_def : ex1Reason = { a := ![1, 1, 2, 0, 0], rhs := 2 } := by rfl
lemma ex1Conflict_def : ex1Conflict = { a := ![1, 0, -2, 1, 1], rhs := 1 } := by rfl
lemma ex1PreState_def : ex1PreState = NodeState.ofBounds ![0, 0, 0, 0, 0] ![0, 1, 1, 1, 1] := by rfl
lemma ex1PostState_def :
    ex1PostState = NodeState.ofBounds ![0, 0, 1, 0, 0] ![0, 1, 1, 1, 1] := by rfl
lemma ex1FracVertex_def : ex1FracVertex = ![0, 1, 1 / 2, 0, 0] := by rfl

@[simp] lemma ex1Reason_a : ex1Reason.a = ![1, 1, 2, 0, 0] := by rfl
@[simp] lemma ex1Reason_rhs : ex1Reason.rhs = 2 := by rfl
@[simp] lemma ex1Conflict_a : ex1Conflict.a = ![1, 0, -2, 1, 1] := by rfl
@[simp] lemma ex1Conflict_rhs : ex1Conflict.rhs = 1 := by rfl
@[simp] lemma ex1PreState_ℓ : ex1PreState.ℓ = ![0, 0, 0, 0, 0] := by simp [ex1PreState]
@[simp] lemma ex1PreState_u : ex1PreState.u = ![0, 1, 1, 1, 1] := by simp [ex1PreState]
@[simp] lemma ex1PostState_ℓ : ex1PostState.ℓ = ![0, 0, 1, 0, 0] := by simp [ex1PostState]
@[simp] lemma ex1PostState_u : ex1PostState.u = ![0, 1, 1, 1, 1] := by simp [ex1PostState]

private lemma ereal_zero_le_one : (0 : EReal) ≤ 1 := by
  change ((0 : ℝ) : EReal) ≤ ((1 : ℝ) : EReal); exact EReal.coe_le_coe_iff.mpr zero_le_one

private lemma ereal_zero_lt_one : (0 : EReal) < 1 := by
  change ((0 : ℝ) : EReal) < ((1 : ℝ) : EReal); exact EReal.coe_lt_coe_iff.mpr zero_lt_one

private lemma ereal_one_ne_top : (1 : EReal) ≠ ⊤ := EReal.coe_ne_top 1
private lemma ereal_one_ne_bot : (1 : EReal) ≠ ⊥ := EReal.coe_ne_bot 1

private lemma isExtendedBox_ex1PreState : IsExtendedBox ex1PreState.ℓ ex1PreState.u := by
  rw [isExtendedBox_iff]
  intro i
  fin_cases i <;> simp [ereal_one_ne_bot]

private lemma isExtendedBox_ex1PostState : IsExtendedBox ex1PostState.ℓ ex1PostState.u := by
  rw [isExtendedBox_iff]
  intro i
  fin_cases i <;> simp [ereal_one_ne_top, ereal_one_ne_bot]

private lemma resMaxAct_ex1Reason_pre : resMaxAct ex1Reason ex1PreState 2 = 1 := by
  rw [resMaxAct_eq_sum_erase]
  have herase : (Finset.univ.erase (2 : Fin 5)) = {0, 1, 3, 4} := by decide
  rw [herase]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, ex1Reason_a, ex1PreState_ℓ, ex1PreState_u,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, termMaxAct_zero]
  rw [termMaxAct_of_pos (by norm_num : (0 : ℝ) < 1) le_rfl,
    termMaxAct_of_pos (by norm_num : (0 : ℝ) < 1) ereal_zero_le_one]
  simp

/-- In `ex1PreState`, `ex1Reason` propagates the fractional unrounded lower bound `1 / 2` on
coordinate `2` (`x₃`). -/
theorem ex1_propBound : propBound ex1Reason ex1PreState 2 = 1 / 2 := by
  rw [propBound_def, resMaxAct_ex1Reason_pre]
  change (ex1Reason.rhs - (((1 : ℝ) : EReal)).toReal) / ex1Reason.a 2 = 1 / 2
  simp only [ex1Reason_rhs, ex1Reason_a, EReal.toReal_coe, Matrix.cons_val]
  norm_num

/-- Propagation of coordinate `2` (`x₃`) by `ex1Reason` in `ex1PreState` is non-tight. -/
theorem ex1_not_isTightProp : ¬ IsTightProp Set.univ ex1Reason ex1PreState 2 := by
  rw [isTightProp_iff, ex1_propBound]
  rintro (hmem | ⟨z, hz⟩)
  · exact hmem (Set.mem_univ _)
  · have h2 : ((2 * z : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; rw [hz]; norm_num
    have hz2 : 2 * z = 1 := Int.cast_inj.mp h2
    omega

/-- Integer rounding strengthens the propagated bound `1 / 2` to `deducedLower = 1`. -/
theorem ex1_deducedLower : deducedLower Set.univ ex1Reason ex1PreState 2 = 1 := by
  rw [deducedLower_of_mem _ _ (Set.mem_univ _), ex1_propBound]
  exact_mod_cast Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩

/-- `ex1Reason` validly executes the integer-rounded propagation step
`ex1PreState → ex1PostState` on coordinate `2`. -/
theorem ex1_propagatesStep : PropagatesStep Set.univ ex1Reason ex1PreState ex1PostState 2 := by
  rw [propagatesStep_iff]
  refine ⟨isExtendedBox_ex1PreState, isExtendedBox_ex1PostState, ?_, ?_, ?_, Or.inl ?_⟩
  · rw [isFeasible_iff, maxAct_eq_term_add_resMaxAct _ _ 2, resMaxAct_ex1Reason_pre]
    have ht : termMaxAct (ex1Reason.a 2) (ex1PreState.ℓ 2) (ex1PreState.u 2) =
        ((2 : ℝ) : EReal) := by
      simp only [ex1Reason_a, ex1PreState_ℓ, ex1PreState_u, Matrix.cons_val]
      rw [termMaxAct_of_pos (by norm_num : (0 : ℝ) < 2) ereal_zero_le_one]
      simp
    rw [ht, ex1Reason_rhs]
    change ((2 : ℝ) : EReal) ≤ ((2 : ℝ) : EReal) + ((1 : ℝ) : EReal)
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    norm_num
  · rw [resMaxAct_ex1Reason_pre]; exact EReal.coe_lt_top 1
  · intro j hj; fin_cases j <;> simp_all
  · rw [ex1_deducedLower]; simp

/-- `ex1Conflict` is feasible in `ex1PreState` before propagation, and becomes infeasible in
`ex1PostState` after tightening `x₃ ≥ 1`. -/
theorem ex1_conflict_pre_post :
    IsFeasible ex1Conflict ex1PreState ∧ IsInfeasible ex1Conflict ex1PostState := by
  constructor
  · rw [isFeasible_iff]
    have hmem : (![0, 0, 0, 1, 0] : Fin 5 → ℝ) ∈ ex1PreState.localBox := by
      rw [NodeState.mem_localBox_iff]; intro j; fin_cases j <;> simp
    have hsat : ex1Conflict.Satisfies ![0, 0, 0, 1, 0] := by
      rw [LinearConstraint.satisfies_iff, dotProduct, Fin.sum_univ_five]; norm_num
    have hle : ((ex1Conflict.rhs : ℝ) : EReal) ≤
        ((ex1Conflict.a ⬝ᵥ ![0, 0, 0, 1, 0] : ℝ) : EReal) := by
      exact_mod_cast LinearConstraint.satisfies_iff.mp hsat
    exact le_trans hle (dotProduct_le_maxAct _ hmem)
  · rw [isInfeasible_iff, maxAct_def, Fin.sum_univ_five]
    simp only [ex1Conflict_a, ex1PostState_ℓ, ex1PostState_u, ex1Conflict_rhs,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, termMaxAct_zero]
    rw [termMaxAct_of_pos (by norm_num : (0 : ℝ) < 1) le_rfl,
      termMaxAct_of_neg (by norm_num : (-2 : ℝ) < 0) le_rfl,
      termMaxAct_of_pos (by norm_num : (0 : ℝ) < 1) ereal_zero_le_one]
    simp only [mul_zero, mul_one, zero_add]
    change ((-2 : ℝ) : EReal) + ((1 : ℝ) : EReal) + ((1 : ℝ) : EReal) < ((1 : ℝ) : EReal)
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_lt_coe_iff]
    norm_num

/-- Generalized resolution of `ex1Reason` and `ex1Conflict` on `x₃` yields `2 x₁ + x₂ + x₄ + x₅ ≥ 3`
(both via `coefTightBin (ex1Reason.add ex1Conflict)` and scaled `coefTightBin (resolve ...)`),
which is globally valid on `{0, 1}⁵` yet remains feasible in `ex1PreState` at the binary point
`(0, 1, 0, 1, 1)`. -/
theorem ex1_generalized_resolution :
    coefTightBin (ex1Reason.add ex1Conflict) = { a := ![2, 1, 0, 1, 1], rhs := 3 } ∧
    (coefTightBin (resolve ex1Reason ex1Conflict 2)).scale (1 / 2) =
      coefTightBin (ex1Reason.add ex1Conflict) ∧
    (∀ x : Fin 5 → ℝ, IsBinaryVec x → ex1Reason.Satisfies x → ex1Conflict.Satisfies x →
      (coefTightBin (ex1Reason.add ex1Conflict)).Satisfies x) ∧
    (![0, 1, 0, 1, 1] ∈ ex1PreState.localBox ∧ IsBinaryVec (![0, 1, 0, 1, 1] : Fin 5 → ℝ) ∧
      (coefTightBin (ex1Reason.add ex1Conflict)).Satisfies ![0, 1, 0, 1, 1]) ∧
    IsFeasible (coefTightBin (ex1Reason.add ex1Conflict)) ex1PreState := by
  have hct : coefTightBin (ex1Reason.add ex1Conflict) = { a := ![2, 1, 0, 1, 1], rhs := 3 } := by
    ext j
    · fin_cases j <;> simp <;> norm_num
    · simp; norm_num
  have hmem : (![0, 1, 0, 1, 1] : Fin 5 → ℝ) ∈ ex1PreState.localBox := by
    rw [NodeState.mem_localBox_iff]; intro j; fin_cases j <;> simp
  have hsat : (coefTightBin (ex1Reason.add ex1Conflict)).Satisfies ![0, 1, 0, 1, 1] := by
    rw [hct, LinearConstraint.satisfies_iff, dotProduct, Fin.sum_univ_five]; norm_num
  refine ⟨hct, ?_, ?_, ⟨hmem, ?_, hsat⟩, ?_⟩
  · rw [hct]
    ext j
    · fin_cases j <;> simp <;> norm_num
    · simp; norm_num
  · intro x hx hR hC
    apply coefTightBin_satisfies_of_isBinaryVec
    · intro j; fin_cases j <;> simp
    · simp; norm_num
    · exact hx
    · rw [LinearConstraint.satisfies_iff] at hR hC ⊢
      have hdot : (ex1Reason.add ex1Conflict).a ⬝ᵥ x = ex1Reason.a ⬝ᵥ x + ex1Conflict.a ⬝ᵥ x := by
        simp only [dotProduct, LinearConstraint.add_a, add_mul, Finset.sum_add_distrib]
      rw [hdot, LinearConstraint.add_rhs]; linarith
  · rw [isBinaryVec_iff]
    intro j
    fin_cases j <;>
      [exact isBinary_zero; exact isBinary_one; exact isBinary_zero;
       exact isBinary_one; exact isBinary_one]
  · rw [isFeasible_iff]
    have hle : (((coefTightBin (ex1Reason.add ex1Conflict)).rhs : ℝ) : EReal) ≤
        (((coefTightBin (ex1Reason.add ex1Conflict)).a ⬝ᵥ ![0, 1, 0, 1, 1] : ℝ) : EReal) := by
      exact_mod_cast LinearConstraint.satisfies_iff.mp hsat
    exact le_trans hle (dotProduct_le_maxAct _ hmem)

/-- `ex1FracVertex = ![0, 1, 1/2, 0, 0]` belongs to `ex1PreState.localBox ∩ ex1Reason.halfspace`
and attains the minimum `1 / 2` of coordinate `2` (`x₃`). -/
theorem ex1FracVertex_mem_and_isLeast :
    ex1FracVertex ∈ ex1PreState.localBox ∩ ex1Reason.halfspace ∧
    IsLeast ((fun x : Fin 5 → ℝ ↦ x 2) '' (ex1PreState.localBox ∩ ex1Reason.halfspace))
      (1 / 2) := by
  have hmem : ex1FracVertex ∈ ex1PreState.localBox ∩ ex1Reason.halfspace := by
    refine ⟨?_, ?_⟩
    · rw [NodeState.mem_localBox_iff]
      intro j
      fin_cases j
      · simp [ex1FracVertex_def]
      · simp [ex1FracVertex_def]
      · simp only [ex1PreState_ℓ, ex1PreState_u, ex1FracVertex_def]
        refine ⟨EReal.coe_nonneg.mpr (by norm_num), ?_⟩
        change ((1 / 2 : ℝ) : EReal) ≤ ((1 : ℝ) : EReal)
        exact EReal.coe_le_coe_iff.mpr (by norm_num)
      · simp [ex1FracVertex_def]
      · simp [ex1FracVertex_def]
    · rw [LinearConstraint.mem_halfspace_iff, LinearConstraint.satisfies_iff, dotProduct,
        Fin.sum_univ_five, ex1FracVertex_def]
      norm_num
  refine ⟨hmem, ⟨ex1FracVertex, hmem, by simp [ex1FracVertex_def]⟩, ?_⟩
  rintro _ ⟨x, ⟨hxB, hxH⟩, rfl⟩
  have hx0 : x 0 ≤ 0 := by
    have h := (NodeState.mem_localBox_iff.mp hxB 0).2
    simp only [ex1PreState_u, Matrix.cons_val_zero] at h
    exact_mod_cast h
  have hx1 : x 1 ≤ 1 := by
    have h := (NodeState.mem_localBox_iff.mp hxB 1).2
    simp only [ex1PreState_u, Matrix.cons_val_one, Matrix.cons_val_zero] at h
    exact_mod_cast h
  have hsat := LinearConstraint.satisfies_iff.mp (LinearConstraint.mem_halfspace_iff.mp hxH)
  rw [dotProduct, Fin.sum_univ_five] at hsat
  simp only [ex1Reason_a, ex1Reason_rhs, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hsat
  linarith

/-- The fractional point `(0, 1, 1 / 2)` is an extreme point of the `x₁ = 0` face polytope
`{y : Fin 3 → ℝ | y 0 = 0 ∧ 0 ≤ y 1 ≤ 1 ∧ 0 ≤ y 2 ≤ 1 ∧ y 0 + y 1 + 2 * y 2 ≥ 2}`. -/
theorem ex1_face_extremePoint :
    (![0, 1, 1 / 2] : Fin 3 → ℝ) ∈ Set.extremePoints ℝ
      {y : Fin 3 → ℝ | y 0 = 0 ∧ 0 ≤ y 1 ∧ y 1 ≤ 1 ∧ 0 ≤ y 2 ∧ y 2 ≤ 1 ∧
        y 0 + y 1 + 2 * y 2 ≥ 2} := by
  rw [mem_extremePoints_iff_left]
  refine ⟨by norm_num, ?_⟩
  rintro y₁ ⟨hy₁0, _, hy₁1u, _, _, hy₁s⟩ y₂ ⟨hy₂0, _, hy₂1u, _, _, hy₂s⟩
    ⟨a, b, ha, hb, hab, hcomb⟩
  have hc1 : a * y₁ 1 + b * y₂ 1 = 1 := by simpa using congrFun hcomb 1
  have hc2 : a * y₁ 2 + b * y₂ 2 = 1 / 2 := by simpa using congrFun hcomb 2
  have hy₁1 : y₁ 1 = 1 := by nlinarith
  have hy₁2 : y₁ 2 = 1 / 2 := by nlinarith
  ext i; fin_cases i <;> simp [hy₁0, hy₁1, hy₁2]

/-! ### Conflict analysis under tight propagations -/

private lemma sum_ereal_ne_bot_local {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have hfa := hf a (Finset.mem_insert_self a t)
    have hft := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    generalize f a = x at hfa ⊢
    generalize (∑ i ∈ t, f i) = y at hft ⊢
    induction x using EReal.rec with
    | bot => exact False.elim (hfa rfl)
    | coe _ =>
      induction y using EReal.rec with
      | bot => exact False.elim (hft rfl)
      | coe _ => rw [← EReal.coe_add]; exact EReal.coe_ne_bot _
      | top => rw [EReal.coe_add_top]; exact top_ne_bot
    | top => rw [EReal.top_add_of_ne_bot hft]; exact top_ne_bot

private lemma ereal_coe_finset_sum_local {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, ((f i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [Finset.sum_insert ha, EReal.coe_add, ih, Finset.sum_insert ha]

private lemma resMaxAct_ne_bot_of_box {n : Type*} [Fintype n] (C : LinearConstraint n)
    {ρ : NodeState n} (hbox : IsExtendedBox ρ.ℓ ρ.u) (r : n) : resMaxAct C ρ r ≠ ⊥ := by
  classical
  rw [resMaxAct_eq_sum_erase]
  refine sum_ereal_ne_bot_local _ fun j _ ↦ ?_
  rcases isExtendedBox_iff.mp hbox j with ⟨hlu, hl, hu⟩
  exact termMaxAct_ne_bot _ hlu hl hu

private lemma termMaxAct_ne_top_of_resMaxAct {n : Type*} [Fintype n] {C : LinearConstraint n}
    {ρ : NodeState n} {r : n} (hbox : IsExtendedBox ρ.ℓ ρ.u) (hres : resMaxAct C ρ r ≠ ⊤)
    {j : n} (hjr : j ≠ r) : termMaxAct (C.a j) (ρ.ℓ j) (ρ.u j) ≠ ⊤ := by
  classical
  intro htop
  apply hres
  have hj : j ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hjr, Finset.mem_univ j⟩
  rw [resMaxAct_eq_sum_erase, ← Finset.add_sum_erase _ _ hj, htop,
    EReal.top_add_of_ne_bot (sum_ereal_ne_bot_local _ fun k _ ↦ by
      rcases isExtendedBox_iff.mp hbox k with ⟨hlu, hl, hu⟩
      exact termMaxAct_ne_bot _ hlu hl hu)]

private lemma termMaxAct_linear_comb_le {α α' a₁ a₂ r₁ r₂ : ℝ} (hα : 0 ≤ α) (hα' : 0 ≤ α')
    {l u : EReal} (hlu : l ≤ u) (hl : l ≠ ⊤) (hu : u ≠ ⊥)
    (ht₁ : termMaxAct a₁ l u ≤ (r₁ : EReal)) (ht₂ : termMaxAct a₂ l u ≤ (r₂ : EReal)) :
    termMaxAct (α * a₁ + α' * a₂) l u ≤ ((α * r₁ + α' * r₂ : ℝ) : EReal) := by
  have hpoint : ∀ x ∈ extendedScalarInterval l u,
      (α * a₁ + α' * a₂) * x ≤ α * r₁ + α' * r₂ := by
    intro x hx
    have hx₁ : a₁ * x ≤ r₁ :=
      EReal.coe_le_coe_iff.mp (le_trans (coe_mul_le_termMaxAct a₁ hx) ht₁)
    have hx₂ : a₂ * x ≤ r₂ :=
      EReal.coe_le_coe_iff.mp (le_trans (coe_mul_le_termMaxAct a₂ hx) ht₂)
    nlinarith
  rcases lt_trichotomy (α * a₁ + α' * a₂) 0 with hb | hb0 | hb
  · rw [termMaxAct_of_neg hb hlu]
    have hl_nb : l ≠ ⊥ := by
      intro hbot; subst hbot
      by_cases h1 : 0 < α ∧ a₁ < 0
      · rw [termMaxAct_of_neg h1.2 bot_le, EReal.mul_bot_of_neg (by exact_mod_cast h1.2)] at ht₁
        exact EReal.coe_ne_top r₁ (top_le_iff.mp ht₁)
      · have hm₁ : 0 ≤ α * a₁ := by
          rcases eq_or_lt_of_le hα with rfl | hαp
          · simp
          · exact mul_nonneg hα (not_lt.mp fun hn ↦ h1 ⟨hαp, hn⟩)
        have hm₂ : α' * a₂ < 0 := by linarith
        have ha₂ : a₂ < 0 := neg_of_mul_neg_right hm₂ hα'
        rw [termMaxAct_of_neg ha₂ bot_le, EReal.mul_bot_of_neg (by exact_mod_cast ha₂)] at ht₂
        exact EReal.coe_ne_top r₂ (top_le_iff.mp ht₂)
    lift l to ℝ using ⟨hl, hl_nb⟩ with lr
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
    exact hpoint lr (mem_extendedScalarInterval_iff.mpr ⟨le_rfl, hlu⟩)
  · rw [hb0, termMaxAct_zero]
    rcases nonempty_extendedScalarInterval_iff.mpr ⟨hlu, hl, hu⟩ with ⟨x₀, hx₀⟩
    have h0 := hpoint x₀ hx₀
    rw [hb0, zero_mul] at h0
    exact_mod_cast h0
  · rw [termMaxAct_of_pos hb hlu]
    have hu_nt : u ≠ ⊤ := by
      intro htop; subst htop
      by_cases h1 : 0 < α ∧ 0 < a₁
      · rw [termMaxAct_of_pos h1.2 le_top, EReal.mul_top_of_pos (by exact_mod_cast h1.2)] at ht₁
        exact EReal.coe_ne_top r₁ (top_le_iff.mp ht₁)
      · have hm₁ : α * a₁ ≤ 0 := by
          rcases eq_or_lt_of_le hα with rfl | hαp
          · simp
          · exact mul_nonpos_of_nonneg_of_nonpos hα (not_lt.mp fun hp ↦ h1 ⟨hαp, hp⟩)
        have hm₂ : 0 < α' * a₂ := by linarith
        have ha₂ : 0 < a₂ := pos_of_mul_pos_right hm₂ hα'
        rw [termMaxAct_of_pos ha₂ le_top, EReal.mul_top_of_pos (by exact_mod_cast ha₂)] at ht₂
        exact EReal.coe_ne_top r₂ (top_le_iff.mp ht₂)
    lift u to ℝ using ⟨hu_nt, hu⟩ with ur
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
    exact hpoint ur (mem_extendedScalarInterval_iff.mpr ⟨hlu, le_rfl⟩)

/-- Whenever `C_reason` propagates coordinate `r` tightly from `ρPre` to `ρPost` and `C_confl`
becomes infeasible in `ρPost` (having been feasible in `ρPre`), `C_reason` and `C_confl` have
strictly opposite signs on `r` and their resolvent `resolve C_reason C_confl r` is locally
infeasible in both `ρPre` and `ρPost`. -/
theorem tight_prop_resolution {n : Type*} [Fintype n] {I : Set n}
    {C_reason C_confl : LinearConstraint n} {ρPre ρPost : NodeState n} {r : n}
    (hprop : PropagatesTightlyStep I C_reason ρPre ρPost r)
    (hfeas : IsFeasible C_confl ρPre) (hinf : IsInfeasible C_confl ρPost) :
    C_reason.a r * C_confl.a r < 0 ∧
    IsInfeasible (resolve C_reason C_confl r) ρPre ∧
    IsInfeasible (resolve C_reason C_confl r) ρPost := by
  classical
  rcases propagatesTightlyStep_iff.mp hprop with ⟨hstep, htight⟩
  rcases propagatesStep_iff.mp hstep with ⟨hboxPre, hboxPost, _, hresR_lt, heq_other, hdir⟩
  have hresC_eq : resMaxAct C_confl ρPost r = resMaxAct C_confl ρPre r := by
    rw [resMaxAct_eq_sum_erase, resMaxAct_eq_sum_erase]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rcases heq_other j (Finset.ne_of_mem_erase hj) with ⟨hℓj, huj⟩; rw [hℓj, huj]
  have hopp : C_reason.a r * C_confl.a r < 0 := by
    rcases isExtendedBox_iff.mp hboxPre r with ⟨hluPre, _, _⟩
    rcases isExtendedBox_iff.mp hboxPost r with ⟨hluPost, _, _⟩
    rcases hdir with ⟨haR, _, _, hu_eq⟩ | ⟨haR, _, _, hℓ_eq⟩
    ·refine mul_neg_of_pos_of_neg haR (by
        by_contra hnn; push Not at hnn
        have ht : termMaxAct (C_confl.a r) (ρPost.ℓ r) (ρPost.u r) =
            termMaxAct (C_confl.a r) (ρPre.ℓ r) (ρPre.u r) := by
          rcases eq_or_lt_of_le hnn with ha0 | hapos
          · simp [← ha0]
          · rw [termMaxAct_of_pos hapos hluPost, termMaxAct_of_pos hapos hluPre, hu_eq]
        have hm : maxAct C_confl ρPost = maxAct C_confl ρPre := by
          rw [maxAct_eq_term_add_resMaxAct C_confl ρPost r,
            maxAct_eq_term_add_resMaxAct C_confl ρPre r, ht, hresC_eq]
        exact not_lt_of_ge (hm ▸ isFeasible_iff.mp hfeas) (isInfeasible_iff.mp hinf))
    · refine mul_neg_of_neg_of_pos haR (by
        by_contra hnp; push Not at hnp
        have ht : termMaxAct (C_confl.a r) (ρPost.ℓ r) (ρPost.u r) =
            termMaxAct (C_confl.a r) (ρPre.ℓ r) (ρPre.u r) := by
          rcases eq_or_lt_of_le hnp with ha0 | haneg
          · simp [ha0]
          · rw [termMaxAct_of_neg haneg hluPost, termMaxAct_of_neg haneg hluPre, hℓ_eq]
        have hm : maxAct C_confl ρPost = maxAct C_confl ρPre := by
          rw [maxAct_eq_term_add_resMaxAct C_confl ρPost r,
            maxAct_eq_term_add_resMaxAct C_confl ρPre r, ht, hresC_eq]
        exact not_lt_of_ge (hm ▸ isFeasible_iff.mp hfeas) (isInfeasible_iff.mp hinf))
  have hr_zero : (resolve C_reason C_confl r).a r = 0 :=
    resolve_a_self_of_mul_nonpos (le_of_lt hopp)
  have hmax_res_eq : maxAct (resolve C_reason C_confl r) ρPost =
      maxAct (resolve C_reason C_confl r) ρPre := by
    rw [maxAct_eq_term_add_resMaxAct _ ρPost r, maxAct_eq_term_add_resMaxAct _ ρPre r,
      hr_zero, termMaxAct_zero, termMaxAct_zero, zero_add, zero_add,
      resMaxAct_eq_sum_erase, resMaxAct_eq_sum_erase]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rcases heq_other j (Finset.ne_of_mem_erase hj) with ⟨hℓj, huj⟩; rw [hℓj, huj]
  suffices hinfPre : IsInfeasible (resolve C_reason C_confl r) ρPre by
    exact ⟨hopp, hinfPre, isInfeasible_iff.mpr (hmax_res_eq ▸ isInfeasible_iff.mp hinfPre)⟩
  let Rr := (resMaxAct C_reason ρPre r).toReal
  have hRr : (Rr : EReal) = resMaxAct C_reason ρPre r :=
    EReal.coe_toReal (ne_of_lt hresR_lt) (resMaxAct_ne_bot_of_box C_reason hboxPre r)
  let β : ℝ := propBound C_reason ρPre r
  have htC_eq : termMaxAct (C_confl.a r) (ρPost.ℓ r) (ρPost.u r) =
      ((C_confl.a r * β : ℝ) : EReal) := by
    rcases isExtendedBox_iff.mp hboxPost r with ⟨hluPost, _, _⟩
    rcases hdir with ⟨haR, _, hℓPost, _⟩ | ⟨haR, _, huPost, _⟩
    · rw [deducedLower_eq_propBound_of_tight htight] at hℓPost
      rw [termMaxAct_of_neg (neg_of_mul_neg_right hopp (le_of_lt haR)) hluPost, hℓPost,
        ← EReal.coe_mul]
    · rw [deducedUpper_eq_propBound_of_tight htight] at huPost
      rw [termMaxAct_of_pos (pos_of_mul_neg_right hopp (le_of_lt haR)) hluPost, huPost,
        ← EReal.coe_mul]
  have hinf_eq := isInfeasible_iff.mp hinf
  rw [maxAct_eq_term_add_resMaxAct C_confl ρPost r, htC_eq, hresC_eq] at hinf_eq
  have hresC_nt : resMaxAct C_confl ρPre r ≠ ⊤ := fun htop ↦ by
    rw [htop, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at hinf_eq
    exact not_top_lt hinf_eq
  let Rc := (resMaxAct C_confl ρPre r).toReal
  have hRc : (Rc : EReal) = resMaxAct C_confl ρPre r :=
    EReal.coe_toReal hresC_nt (resMaxAct_ne_bot_of_box C_confl hboxPre r)
  rw [← hRc, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hinf_eq
  let fR : n → ℝ := fun j ↦ (termMaxAct (C_reason.a j) (ρPre.ℓ j) (ρPre.u j)).toReal
  let fC : n → ℝ := fun j ↦ (termMaxAct (C_confl.a j) (ρPre.ℓ j) (ρPre.u j)).toReal
  have hRr_sum : Rr = ∑ j ∈ Finset.univ.erase r, fR j := by
    apply EReal.coe_eq_coe_iff.mp
    rw [hRr, ereal_coe_finset_sum_local, resMaxAct_eq_sum_erase]
    exact Finset.sum_congr rfl fun j hj ↦ (EReal.coe_toReal
      (termMaxAct_ne_top_of_resMaxAct hboxPre (ne_of_lt hresR_lt) (Finset.ne_of_mem_erase hj))
      (by rcases isExtendedBox_iff.mp hboxPre j with ⟨hlu, hl, hu⟩
          exact termMaxAct_ne_bot _ hlu hl hu)).symm
  have hRc_sum : Rc = ∑ j ∈ Finset.univ.erase r, fC j := by
    apply EReal.coe_eq_coe_iff.mp
    rw [hRc, ereal_coe_finset_sum_local, resMaxAct_eq_sum_erase]
    exact Finset.sum_congr rfl fun j hj ↦ (EReal.coe_toReal
      (termMaxAct_ne_top_of_resMaxAct hboxPre hresC_nt (Finset.ne_of_mem_erase hj))
      (by rcases isExtendedBox_iff.mp hboxPre j with ⟨hlu, hl, hu⟩
          exact termMaxAct_ne_bot _ hlu hl hu)).symm
  have hsubadd : maxAct (resolve C_reason C_confl r) ρPre ≤
      ((|C_confl.a r| * Rr + |C_reason.a r| * Rc : ℝ) : EReal) := by
    rw [maxAct_eq_term_add_resMaxAct _ ρPre r, hr_zero, termMaxAct_zero, zero_add,
      resMaxAct_eq_sum_erase, hRr_sum, hRc_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ereal_coe_finset_sum_local]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rcases isExtendedBox_iff.mp hboxPre j with ⟨hluj, hlj, huj⟩
    rw [resolve_a]
    exact termMaxAct_linear_comb_le (abs_nonneg _) (abs_nonneg _) hluj hlj huj
      (le_of_eq (EReal.coe_toReal
        (termMaxAct_ne_top_of_resMaxAct hboxPre (ne_of_lt hresR_lt) (Finset.ne_of_mem_erase hj))
        (termMaxAct_ne_bot _ hluj hlj huj)).symm)
      (le_of_eq (EReal.coe_toReal
        (termMaxAct_ne_top_of_resMaxAct hboxPre hresC_nt (Finset.ne_of_mem_erase hj))
        (termMaxAct_ne_bot _ hluj hlj huj)).symm)
  have hβ_eq : C_reason.a r * β + Rr = C_reason.rhs := by
    have haR_ne : C_reason.a r ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hopp; exact lt_irrefl 0 hopp
    simp only [β, Rr, propBound_def]
    rw [mul_div_cancel₀ _ haR_ne]; ring
  rw [isInfeasible_iff]
  refine lt_of_le_of_lt hsubadd ?_
  rw [resolve_rhs, EReal.coe_lt_coe_iff]
  rcases hdir with ⟨haR, _, _, _⟩ | ⟨haR, _, _, _⟩
  · have haC : C_confl.a r < 0 := neg_of_mul_neg_right hopp (le_of_lt haR)
    rw [abs_of_pos haR, abs_of_neg haC]
    have h1 := congrArg ((-C_confl.a r) * ·) hβ_eq
    have h2 := mul_lt_mul_of_pos_left hinf_eq haR
    have hcancel : (-C_confl.a r) * (C_reason.a r * β + Rr) +
        C_reason.a r * (C_confl.a r * β + Rc) =
        (-C_confl.a r) * Rr + C_reason.a r * Rc := by ring
    linarith
  · have haC : 0 < C_confl.a r := pos_of_mul_neg_right hopp (le_of_lt haR)
    rw [abs_of_neg haR, abs_of_pos haC]
    have h1 := congrArg (C_confl.a r * ·) hβ_eq
    have h2 := mul_lt_mul_of_pos_left hinf_eq (neg_pos.mpr haR)
    have hcancel : C_confl.a r * (C_reason.a r * β + Rr) +
        (-C_reason.a r) * (C_confl.a r * β + Rc) =
        C_confl.a r * Rr + (-C_reason.a r) * Rc := by ring
    linarith

/-! ### Geometric 1-row LP characterization of non-tight propagation -/

private lemma exists_attaining_resMaxAct {n : Type*} [Fintype n] {C : LinearConstraint n}
    {ρ : NodeState n} {r : n} (hbox : IsExtendedBox ρ.ℓ ρ.u) (hres : resMaxAct C ρ r < ⊤)
    (vr : ℝ) (hvr : ρ.ℓ r ≤ (vr : EReal) ∧ (vr : EReal) ≤ ρ.u r)
    (hsat_vr : propBound C ρ r ≤ vr) (ha : 0 < C.a r) :
    ∃ x ∈ ρ.localBox ∩ C.halfspace, x r = vr := by
  classical
  have hex : ∀ j ≠ r, ∃ v : ℝ, (ρ.ℓ j ≤ (v : EReal) ∧ (v : EReal) ≤ ρ.u j) ∧
      ((C.a j * v : ℝ) : EReal) = termMaxAct (C.a j) (ρ.ℓ j) (ρ.u j) := by
    intro j hjr
    rcases isExtendedBox_iff.mp hbox j with ⟨hlu, hl, hu⟩
    have hnt := termMaxAct_ne_top_of_resMaxAct hbox (ne_of_lt hres) hjr
    rcases lt_trichotomy (C.a j) 0 with haj | ha0 | haj
    · rw [termMaxAct_of_neg haj hlu] at hnt ⊢
      have hlj_nb : ρ.ℓ j ≠ ⊥ := fun hb ↦
        hnt (by rw [hb, EReal.mul_bot_of_neg (by exact_mod_cast haj)])
      lift (ρ.ℓ j) to ℝ using ⟨hl, hlj_nb⟩ with lr
      exact ⟨lr, ⟨le_rfl, hlu⟩, by rw [EReal.coe_mul]⟩
    · rcases nonempty_extendedScalarInterval_iff.mpr ⟨hlu, hl, hu⟩ with ⟨v, hv⟩
      exact ⟨v, mem_extendedScalarInterval_iff.mp hv, by simp [ha0]⟩
    · rw [termMaxAct_of_pos haj hlu] at hnt ⊢
      have huj_nt : ρ.u j ≠ ⊤ := fun ht ↦
        hnt (by rw [ht, EReal.mul_top_of_pos (by exact_mod_cast haj)])
      lift (ρ.u j) to ℝ using ⟨huj_nt, hu⟩ with ur
      exact ⟨ur, ⟨hlu, le_rfl⟩, by rw [EReal.coe_mul]⟩
  let x : n → ℝ := fun j ↦ if hj : j = r then vr else (hex j hj).choose
  have hxr : x r = vr := by simp [x]
  have hRr_coe : ((resMaxAct C ρ r).toReal : EReal) = resMaxAct C ρ r :=
    EReal.coe_toReal (ne_of_lt hres) (resMaxAct_ne_bot_of_box C hbox r)
  refine ⟨x, ⟨NodeState.mem_localBox_iff.mpr fun j ↦ ?_, ?_⟩, hxr⟩
  · by_cases hj : j = r
    · subst hj; simpa [x] using hvr
    · simpa [x, hj] using (hex j hj).choose_spec.1
  · rw [LinearConstraint.mem_halfspace_iff, LinearConstraint.satisfies_iff, dotProduct,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r), hxr]
    have hsum_eq : ∑ j ∈ Finset.univ.erase r, C.a j * x j = (resMaxAct C ρ r).toReal := by
      apply EReal.coe_eq_coe_iff.mp
      rw [ereal_coe_finset_sum_local, hRr_coe, resMaxAct_eq_sum_erase]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjr := Finset.ne_of_mem_erase hj
      simpa [x, hjr] using (hex j hjr).choose_spec.2
    rw [hsum_eq]
    rw [propBound_def, div_le_iff₀ ha] at hsat_vr
    linarith

private lemma propBound_coe_le_u {n : Type*} [Fintype n] {C : LinearConstraint n}
    {ρ : NodeState n} {r : n} (hbox : IsExtendedBox ρ.ℓ ρ.u) (hfeas : IsFeasible C ρ)
    (ha : 0 < C.a r) (hres : resMaxAct C ρ r < ⊤) :
    (propBound C ρ r : EReal) ≤ ρ.u r := by
  rcases isExtendedBox_iff.mp hbox r with ⟨hlur, _, hur_nb⟩
  rcases eq_top_or_lt_top (ρ.u r) with hut | hut
  · rw [hut]; exact le_top
  · have hRr_coe : ((resMaxAct C ρ r).toReal : EReal) = resMaxAct C ρ r :=
      EReal.coe_toReal (ne_of_lt hres) (resMaxAct_ne_bot_of_box C hbox r)
    have hf := isFeasible_iff.mp hfeas
    rw [maxAct_eq_term_add_resMaxAct C ρ r, termMaxAct_of_pos ha hlur, ← hRr_coe] at hf
    lift (ρ.u r) to ℝ using ⟨ne_of_lt hut, hur_nb⟩ with ur
    rw [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hf
    rw [EReal.coe_le_coe_iff, propBound_def, div_le_iff₀ ha]
    linarith

/-- When `IsExtendedBox ρ.ℓ ρ.u`, `IsFeasible C ρ`, `0 < C.a r`, `resMaxAct C ρ r < ⊤`, and
`ρ.ℓ r ≠ ⊥`, the minimum of `x r` over `ρ.localBox ∩ C.halfspace` is attained and equals
`max (ρ.ℓ r).toReal (propBound C ρ r)`. -/
theorem isLeast_coord_of_pos {n : Type*} [Fintype n] {C : LinearConstraint n} {ρ : NodeState n}
    {r : n} (hbox : IsExtendedBox ρ.ℓ ρ.u) (hfeas : IsFeasible C ρ) (ha : 0 < C.a r)
    (hres : resMaxAct C ρ r < ⊤) (hℓ_nb : ρ.ℓ r ≠ ⊥) :
    IsLeast ((fun x ↦ x r) '' (ρ.localBox ∩ C.halfspace))
      (max (ρ.ℓ r).toReal (propBound C ρ r)) := by
  rcases isExtendedBox_iff.mp hbox r with ⟨hlur, hlr_nt, _⟩
  have hℓr_coe : ((ρ.ℓ r).toReal : EReal) = ρ.ℓ r := EReal.coe_toReal hlr_nt hℓ_nb
  let m := max (ρ.ℓ r).toReal (propBound C ρ r)
  have hm_bounds : ρ.ℓ r ≤ (m : EReal) ∧ (m : EReal) ≤ ρ.u r := by
    refine ⟨?_, ?_⟩
    · rw [← hℓr_coe, EReal.coe_le_coe_iff]; exact le_max_left _ _
    · rcases le_total (ρ.ℓ r).toReal (propBound C ρ r) with hle | hle
      · simp only [m, max_eq_right hle]
        exact propBound_coe_le_u hbox hfeas ha hres
      · simp only [m, max_eq_left hle, hℓr_coe]
        exact hlur
  rcases exists_attaining_resMaxAct hbox hres m hm_bounds (le_max_right _ _) ha with ⟨x, hx, hxr⟩
  refine ⟨⟨x, hx, hxr⟩, ?_⟩
  rintro _ ⟨y, ⟨hyB, hyH⟩, rfl⟩
  have h1 : (ρ.ℓ r).toReal ≤ y r := by
    have h := (NodeState.mem_localBox_iff.mp hyB r).1
    rwa [← hℓr_coe, EReal.coe_le_coe_iff] at h
  exact max_le h1 (le_of_satisfies_of_pos ha hres hyB (LinearConstraint.mem_halfspace_iff.mp hyH))

/-- When `ρ.ℓ r ≤ (propBound C ρ r : EReal)` (including `ρ.ℓ r = ⊥`), the one-row LP minimum of
`x r` over `ρ.localBox ∩ C.halfspace` equals `propBound C ρ r`. -/
theorem isLeast_coord_eq_propBound_of_le {n : Type*} [Fintype n] {C : LinearConstraint n}
    {ρ : NodeState n} {r : n} (hbox : IsExtendedBox ρ.ℓ ρ.u) (hfeas : IsFeasible C ρ)
    (ha : 0 < C.a r) (hres : resMaxAct C ρ r < ⊤) (hℓ_le : ρ.ℓ r ≤ (propBound C ρ r : EReal)) :
    IsLeast ((fun x ↦ x r) '' (ρ.localBox ∩ C.halfspace)) (propBound C ρ r) := by
  have hbds : ρ.ℓ r ≤ (propBound C ρ r : EReal) ∧ (propBound C ρ r : EReal) ≤ ρ.u r :=
    ⟨hℓ_le, propBound_coe_le_u hbox hfeas ha hres⟩
  rcases exists_attaining_resMaxAct hbox hres (propBound C ρ r) hbds le_rfl ha with ⟨x, hx, hxr⟩
  refine ⟨⟨x, hx, hxr⟩, ?_⟩
  rintro _ ⟨y, ⟨hyB, hyH⟩, rfl⟩
  exact le_of_satisfies_of_pos ha hres hyB (LinearConstraint.mem_halfspace_iff.mp hyH)

/-- One-row LP characterization of non-tight lower-bound propagation on an integer variable
`r ∈ I`: when `ρPre.ℓ r` is `⊥` or an integer, `PropagatesStep I C ρPre ρPost r` with `0 < C.a r`
implies that `propBound C ρPre r` is the exact minimum of `x r` over
`ρPre.localBox ∩ C.halfspace`, and propagation is non-tight if and only if this one-row LP minimum
is fractional. -/
theorem oneRowLP_not_isTightProp_iff {n : Type*} [Fintype n] {I : Set n} {C : LinearConstraint n}
    {ρPre ρPost : NodeState n} {r : n} (hrI : r ∈ I)
    (hprop : PropagatesStep I C ρPre ρPost r) (ha : 0 < C.a r)
    (hℓInt : ρPre.ℓ r = ⊥ ∨ ∃ z : ℤ, ((z : ℝ) : EReal) = ρPre.ℓ r) :
    IsLeast ((fun x ↦ x r) '' (ρPre.localBox ∩ C.halfspace)) (propBound C ρPre r) ∧
    (¬ IsTightProp I C ρPre r ↔ ¬ ∃ z : ℤ, (z : ℝ) = propBound C ρPre r) := by
  rcases propagatesStep_iff.mp hprop with ⟨hboxPre, _, hfeas, hres, _, hdir⟩
  have hℓ_lt : ρPre.ℓ r < (deducedLower I C ρPre r : EReal) := by
    rcases hdir with ⟨_, hlt, _, _⟩ | ⟨haneg, _, _, _⟩
    · exact hlt
    · linarith
  have hℓ_le : ρPre.ℓ r ≤ (propBound C ρPre r : EReal) := by
    rcases hℓInt with hbot | ⟨z, hz⟩
    · rw [hbot]; exact bot_le
    · rw [← hz, deducedLower_of_mem _ _ hrI, EReal.coe_lt_coe_iff] at hℓ_lt
      have hzlt : (z : ℝ) < propBound C ρPre r := Int.lt_ceil.mp (Int.cast_lt.mp hℓ_lt)
      rw [← hz, EReal.coe_le_coe_iff]; exact le_of_lt hzlt
  exact ⟨isLeast_coord_eq_propBound_of_le hboxPre hfeas ha hres hℓ_le,
    by simp [isTightProp_iff, hrI]⟩

/-- Every propagating step of `satReasonClause r J₀ J₁` on a `{0, 1}` local domain is automatically
tight (`propBound = 1`), fixing `x_i = 0` on `J₀` and `x_j = 1` on `J₁`. -/
theorem satReasonClause_tight_of_propagatesStep {n : Type*} [Fintype n] {I : Set n} {r : n}
    {J₀ J₁ : Finset n} (hdisj : Disjoint J₀ J₁) (hr₀ : r ∉ J₀) (hr₁ : r ∉ J₁)
    {ρPre ρPost : NodeState n}
    (hbds : ∀ k, (ρPre.ℓ k = 0 ∨ ρPre.ℓ k = 1) ∧ (ρPre.u k = 0 ∨ ρPre.u k = 1))
    (hprop : PropagatesStep I (satReasonClause r J₀ J₁) ρPre ρPost r) :
    propBound (satReasonClause r J₀ J₁) ρPre r = 1 ∧
    IsTightProp I (satReasonClause r J₀ J₁) ρPre r ∧
    (∀ i ∈ J₀, ρPre.ℓ i = 0 ∧ ρPre.u i = 0) ∧
    (∀ j ∈ J₁, ρPre.ℓ j = 1 ∧ ρPre.u j = 1) := by
  classical
  rcases propagatesStep_iff.mp hprop with ⟨hbox, _, _, _, _, hdir⟩
  have hℓ_lt : ρPre.ℓ r < (deducedLower I (satReasonClause r J₀ J₁) ρPre r : EReal) := by
    rcases hdir with ⟨_, hlt, _, _⟩ | ⟨haneg, _, _, _⟩
    · exact hlt
    · simp at haneg; linarith
  let uR : n → ℝ := fun k ↦ if ρPre.u k = 1 then 1 else 0
  let lR : n → ℝ := fun k ↦ if ρPre.ℓ k = 1 then 1 else 0
  have hu_coe : ∀ k, ρPre.u k = (uR k : EReal) := fun k ↦ by
    rcases (hbds k).2 with h0 | h1
    · simp [uR, h0, ne_of_lt ereal_zero_lt_one]
    · simp [uR, h1]
  have hl_coe : ∀ k, ρPre.ℓ k = (lR k : EReal) := fun k ↦ by
    rcases (hbds k).1 with h0 | h1
    · simp [lR, h0, ne_of_lt ereal_zero_lt_one]
    · simp [lR, h1]
  have hres_val : (resMaxAct (satReasonClause r J₀ J₁) ρPre r).toReal =
      (∑ i ∈ J₀, uR i) - ∑ j ∈ J₁, lR j := by
    have hE : resMaxAct (satReasonClause r J₀ J₁) ρPre r =
        (((∑ i ∈ J₀, uR i) - ∑ j ∈ J₁, lR j : ℝ) : EReal) := by
      rw [resMaxAct_eq_sum_erase, satReasonClause_eq_insert,
        ← Finset.sum_sdiff (s₁ := J₀ ∪ J₁) (s₂ := Finset.univ.erase r) (fun k hk ↦
          Finset.mem_erase.mpr ⟨by
            rintro rfl
            rcases Finset.mem_union.mp hk with h | h <;> [exact hr₀ h; exact hr₁ h],
            Finset.mem_univ k⟩)]
      have hout : ∑ k ∈ (Finset.univ.erase r) \ (J₀ ∪ J₁),
          termMaxAct ((satClause (insert r J₀) J₁).a k) (ρPre.ℓ k) (ρPre.u k) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rcases Finset.mem_sdiff.mp hk with ⟨hkE, hkU⟩
          rw [Finset.mem_union, not_or] at hkU
          simp [Finset.mem_insert, Finset.ne_of_mem_erase hkE, hkU.1, hkU.2]
      rw [hout, zero_add, Finset.sum_union hdisj]
      have h₀ : ∑ i ∈ J₀, termMaxAct ((satClause (insert r J₀) J₁).a i) (ρPre.ℓ i) (ρPre.u i) =
          ∑ i ∈ J₀, (uR i : EReal) :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [satClause_a_of_mem_left (Finset.mem_insert_of_mem hi),
            termMaxAct_of_pos zero_lt_one (isExtendedBox_iff.mp hbox i).1, hu_coe i]
          simp
      have h₁ : ∑ j ∈ J₁, termMaxAct ((satClause (insert r J₀) J₁).a j) (ρPre.ℓ j) (ρPre.u j) =
          ∑ j ∈ J₁, ((-lR j : ℝ) : EReal) :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hj₀ : j ∉ insert r J₀ := by
            rw [Finset.mem_insert, not_or]
            exact ⟨fun h ↦ hr₁ (h ▸ hj), Finset.disjoint_right.mp hdisj hj⟩
          rw [satClause_a_of_mem_right hj₀ hj,
            termMaxAct_of_neg (by norm_num : (-1 : ℝ) < 0) (isExtendedBox_iff.mp hbox j).1,
            hl_coe j, ← EReal.coe_mul]
          congr 1; ring
      rw [h₀, h₁, ← ereal_coe_finset_sum_local, ← ereal_coe_finset_sum_local, ← EReal.coe_add,
        Finset.sum_neg_distrib, sub_eq_add_neg]
    rw [hE, EReal.toReal_coe]
  let Sℤ : ℤ := (∑ i ∈ J₀, if ρPre.u i = 1 then (1 : ℤ) else 0) +
    ∑ j ∈ J₁, if ρPre.ℓ j = 1 then (0 : ℤ) else 1
  have hpb_eq : propBound (satReasonClause r J₀ J₁) ρPre r = ((1 - Sℤ : ℤ) : ℝ) := by
    rw [propBound_def, satReasonClause_a_self, div_one, satReasonClause_rhs, hres_val]
    have h1 : (∑ i ∈ J₀, uR i) = ((∑ i ∈ J₀, if ρPre.u i = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) := by
      rw [Int.cast_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [uR]
    have h2 : (J₁.card : ℝ) - ∑ j ∈ J₁, lR j =
        ((∑ j ∈ J₁, if ρPre.ℓ j = 1 then (0 : ℤ) else 1 : ℤ) : ℝ) := by
      have hc : (J₁.card : ℝ) - ∑ j ∈ J₁, lR j = ∑ j ∈ J₁, (1 - lR j) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hc, Int.cast_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by by_cases h : ρPre.ℓ j = 1 <;> simp [lR, h]
    rw [Int.cast_sub, Int.cast_one]
    dsimp [Sℤ]
    rw [Int.cast_add, ← h1, ← h2]
    ring
  have hded_eq : deducedLower I (satReasonClause r J₀ J₁) ρPre r = ((1 - Sℤ : ℤ) : ℝ) := by
    by_cases hrI : r ∈ I <;> simp [hrI, hpb_eq]
  have h1_nn := Finset.sum_nonneg fun i (_ : i ∈ J₀) ↦ (by split_ifs <;> omega :
    0 ≤ if ρPre.u i = 1 then (1 : ℤ) else 0)
  have h2_nn := Finset.sum_nonneg fun j (_ : j ∈ J₁) ↦ (by split_ifs <;> omega :
    0 ≤ if ρPre.ℓ j = 1 then (0 : ℤ) else 1)
  have hℓr_nn : (0 : EReal) ≤ ρPre.ℓ r := by
    rcases (hbds r).1 with h0 | h1
    · simp [h0]
    · simp [h1]
  have hpos : (0 : ℝ) < ((1 - Sℤ : ℤ) : ℝ) :=
    EReal.coe_lt_coe_iff.mp (lt_of_le_of_lt hℓr_nn (hded_eq ▸ hℓ_lt))
  have hS0 : Sℤ = 0 := by
    have hposZ : ((0 : ℤ) : ℝ) < ((1 - Sℤ : ℤ) : ℝ) := by simpa only [Int.cast_zero] using hpos
    have hltZ : (0 : ℤ) < 1 - Sℤ := Int.cast_lt.mp hposZ
    dsimp [Sℤ] at hltZ ⊢; omega
  have hsum₀ : ∑ i ∈ J₀, (if ρPre.u i = 1 then (1 : ℤ) else 0) = 0 := by
    dsimp [Sℤ] at hS0; omega
  have hsum₁ : ∑ j ∈ J₁, (if ρPre.ℓ j = 1 then (0 : ℤ) else 1) = 0 := by
    dsimp [Sℤ] at hS0; omega
  have hpb1 : propBound (satReasonClause r J₀ J₁) ρPre r = 1 := by
    rw [hpb_eq, hS0]; norm_num
  refine ⟨hpb1, isTightProp_iff.mpr (Or.inr ⟨1, by rw [hpb1]; norm_num⟩), ?_, ?_⟩
  · intro i hi
    have hui_ne1 : ρPre.u i ≠ 1 := fun hu1 ↦ by
      have hle := Finset.single_le_sum
        (fun k _ ↦ (by split_ifs <;> omega : 0 ≤ if ρPre.u k = 1 then (1 : ℤ) else 0)) hi
      simp [hu1, hsum₀] at hle
    have hui0 : ρPre.u i = 0 := by
      rcases (hbds i).2 with h0 | h1
      · exact h0
      · exact (hui_ne1 h1).elim
    refine ⟨?_, hui0⟩
    rcases (hbds i).1 with h0 | h1
    · exact h0
    · have hlu := (isExtendedBox_iff.mp hbox i).1
      rw [h1, hui0] at hlu
      exact False.elim (not_lt_of_ge hlu ereal_zero_lt_one)
  · intro j hj
    have hlj1 : ρPre.ℓ j = 1 := by
      by_contra hne1
      have hle := Finset.single_le_sum
        (fun k _ ↦ (by split_ifs <;> omega : 0 ≤ if ρPre.ℓ k = 1 then (0 : ℤ) else 1)) hj
      simp [hne1, hsum₁] at hle
    refine ⟨hlj1, ?_⟩
    rcases (hbds j).2 with h0 | h1
    · have hlu := (isExtendedBox_iff.mp hbox j).1
      rw [hlj1, h0] at hlu
      exact False.elim (not_lt_of_ge hlu ereal_zero_lt_one)
    · exact h1

/-- Every extreme point of the feasible region `[0, 1]^n ∩ (satClause J₀ J₁).halfspace` of a SAT
clause (with disjoint `J₀, J₁`) is an integral binary vector `x ∈ {0, 1}^n`. -/
theorem isBinaryVec_of_mem_extremePoints_satClause {n : Type*} [Fintype n] {J₀ J₁ : Finset n}
    (hdisj : Disjoint J₀ J₁) {x : n → ℝ}
    (hx : x ∈ Set.extremePoints ℝ
      (boundBox (fun _ ↦ 0) (fun _ ↦ 1) ∩ (satClause J₀ J₁).halfspace)) :
    IsBinaryVec x := by
  classical
  rw [mem_extremePoints_iff_left] at hx
  rcases hx with ⟨⟨hxB, hxH⟩, hext⟩
  have hx01 : ∀ k, 0 ≤ x k ∧ x k ≤ 1 := fun k ↦ by
    have hb := mem_boundBox_iff.mp hxB k
    exact ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩
  have hpert : ∀ d : n → ℝ, (∀ m, |d m| ≤ min (x m) (1 - x m)) →
      (satClause J₀ J₁).Satisfies (x + d) → (satClause J₀ J₁).Satisfies (x - d) → d = 0 := by
    intro d hdb hp hm
    have hbox_d : x + d ∈ boundBox (fun _ ↦ 0) (fun _ ↦ 1) ∧
        x - d ∈ boundBox (fun _ ↦ 0) (fun _ ↦ 1) := by
      refine ⟨mem_boundBox_iff.mpr fun m ↦ ?_, mem_boundBox_iff.mpr fun m ↦ ?_⟩ <;>
        (have hb := abs_le.mp (hdb m)
         have hm1 := min_le_left (x m) (1 - x m)
         have hm2 := min_le_right (x m) (1 - x m)
         simp only [Pi.add_apply, Pi.sub_apply]
         exact ⟨EReal.coe_nonneg.mpr (by linarith), by
           first
           | (change ((x m + d m : ℝ) : EReal) ≤ ((1 : ℝ) : EReal)
              exact EReal.coe_le_coe_iff.mpr (by linarith))
           | (change ((x m - d m : ℝ) : EReal) ≤ ((1 : ℝ) : EReal)
              exact EReal.coe_le_coe_iff.mpr (by linarith))⟩)
    have hseg : x ∈ openSegment ℝ (x + d) (x - d) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext k; simp; ring⟩
    have heq := hext (x + d) ⟨hbox_d.1, LinearConstraint.mem_halfspace_iff.mpr hp⟩
      (x - d) ⟨hbox_d.2, LinearConstraint.mem_halfspace_iff.mpr hm⟩ hseg
    ext k; have hk := congrFun heq k; simp only [Pi.add_apply] at hk; rw [Pi.zero_apply]; linarith
  have hopen : ∀ k, ¬ IsBinary (x k) → 0 < x k ∧ x k < 1 := fun k hnb ↦ by
    have hne : x k ≠ 0 ∧ x k ≠ 1 :=
      ⟨fun h0 ↦ hnb (h0 ▸ isBinary_zero), fun h1 ↦ hnb (h1 ▸ isBinary_one)⟩
    exact ⟨lt_of_le_of_ne (hx01 k).1 (Ne.symm hne.1), lt_of_le_of_ne (hx01 k).2 hne.2⟩
  have hsingle_bds : ∀ (k : n) {t : ℝ}, 0 ≤ t → t ≤ min (x k) (1 - x k) →
      ∀ m, |Pi.single (M := fun _ ↦ ℝ) k t m| ≤ min (x m) (1 - x m) := by
    intro k t ht0 htle m
    by_cases hmk : m = k
    · subst hmk; simpa [abs_of_nonneg ht0] using htle
    · simp only [Pi.single_eq_of_ne hmk, abs_zero]
      exact le_min (hx01 m).1 (sub_nonneg.mpr (hx01 m).2)
  by_contra hnot_bin
  rw [isBinaryVec_iff] at hnot_bin; push Not at hnot_bin
  have hfrac_in : ∀ k, ¬ IsBinary (x k) → k ∈ J₀ ∪ J₁ := fun k hk_nb ↦ by
    by_contra hk_out
    rw [Finset.mem_union, not_or] at hk_out
    rcases hopen k hk_nb with ⟨h0, h1⟩
    let ε := min (x k) (1 - x k)
    have hε : 0 < ε := lt_min h0 (sub_pos.mpr h1)
    have ha0 : (satClause J₀ J₁).a k = 0 := satClause_a_of_notMem hk_out.1 hk_out.2
    have hsat_x := LinearConstraint.satisfies_iff.mp (LinearConstraint.mem_halfspace_iff.mp hxH)
    have hd0 := hpert (Pi.single k ε) (hsingle_bds k (le_of_lt hε) le_rfl)
      (by rw [LinearConstraint.satisfies_iff, dotProduct_add, dotProduct_single, ha0]; linarith)
      (by rw [LinearConstraint.satisfies_iff, dotProduct_sub, dotProduct_single, ha0]; linarith)
    have hk0 := congrFun hd0 k
    simp only [Pi.single_eq_same, Pi.zero_apply] at hk0; linarith
  rcases hnot_bin with ⟨k, hk_nb⟩
  have hk_in := hfrac_in k hk_nb
  rcases hopen k hk_nb with ⟨hk0, hk1⟩
  have hsat_x := LinearConstraint.satisfies_iff.mp (LinearConstraint.mem_halfspace_iff.mp hxH)
  rcases lt_or_eq_of_le hsat_x with hstrict | hactive
  · let ε := min (min (x k) (1 - x k)) ((satClause J₀ J₁).a ⬝ᵥ x - (satClause J₀ J₁).rhs)
    have hε : 0 < ε := lt_min (lt_min hk0 (sub_pos.mpr hk1)) (sub_pos.mpr hstrict)
    have hak_abs : |(satClause J₀ J₁).a k| ≤ 1 := by
      rcases Finset.mem_union.mp hk_in with hk₀ | hk₁
      · simp [hk₀]
      · simp [Finset.disjoint_right.mp hdisj hk₁, hk₁]
    have hmul_le : |(satClause J₀ J₁).a k * ε| ≤ ε := by
      rw [abs_mul, abs_of_pos hε]; nlinarith
    rw [abs_le] at hmul_le
    have hε_sl : ε ≤ (satClause J₀ J₁).a ⬝ᵥ x - (satClause J₀ J₁).rhs := min_le_right _ _
    have hd0 := hpert (Pi.single k ε) (hsingle_bds k (le_of_lt hε) (min_le_left _ _))
      (by rw [LinearConstraint.satisfies_iff, dotProduct_add, dotProduct_single]; linarith)
      (by rw [LinearConstraint.satisfies_iff, dotProduct_sub, dotProduct_single]; linarith)
    have hk0' := congrFun hd0 k
    simp only [Pi.single_eq_same, Pi.zero_apply] at hk0'; linarith
  · have hex_other : ∃ k' ≠ k, ¬ IsBinary (x k') := by
      by_contra hall_bin; push Not at hall_bin
      have hsum1 : (∑ i ∈ J₀, x i) + ∑ j ∈ J₁, (1 - x j) = 1 := by
        have hd := dotProduct_satClause hdisj x
        have hs : ∑ j ∈ J₁, (1 - x j) = (J₁.card : ℝ) - ∑ j ∈ J₁, x j := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [satClause_rhs] at hactive; linarith
      rcases Finset.mem_union.mp hk_in with hk₀ | hk₁
      · rw [← Finset.add_sum_erase J₀ _ hk₀] at hsum1
        let N : ℤ := (∑ i ∈ J₀.erase k, if x i = 1 then 1 else 0) +
          ∑ j ∈ J₁, if x j = 0 then 1 else 0
        have hN_nn : 0 ≤ N := add_nonneg
          (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> omega)
          (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> omega)
        have hN_eq : (∑ i ∈ J₀.erase k, x i) + ∑ j ∈ J₁, (1 - x j) = (N : ℝ) := by
          simp only [N, Int.cast_add, Int.cast_sum]; congr 1
          · refine Finset.sum_congr rfl fun i hi ↦ ?_
            rcases hall_bin i (Finset.ne_of_mem_erase hi) with h0 | h1
            · simp [h0]
            · simp [h1]
          · refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjk : j ≠ k := fun h ↦ Finset.disjoint_left.mp hdisj hk₀ (h ▸ hj)
            rcases hall_bin j hjk with h0 | h1
            · simp [h0]
            · simp [h1]
        rw [add_assoc, hN_eq] at hsum1
        rcases eq_or_lt_of_le hN_nn with hN0 | hNpos
        · rw [← hN0, Int.cast_zero, add_zero] at hsum1; linarith
        · have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hNpos
          linarith
      · rw [← Finset.add_sum_erase J₁ _ hk₁] at hsum1
        let N : ℤ := (∑ i ∈ J₀, if x i = 1 then 1 else 0) +
          ∑ j ∈ J₁.erase k, if x j = 0 then 1 else 0
        have hN_nn : 0 ≤ N := add_nonneg
          (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> omega)
          (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> omega)
        have hN_eq : (∑ i ∈ J₀, x i) + ∑ j ∈ J₁.erase k, (1 - x j) = (N : ℝ) := by
          simp only [N, Int.cast_add, Int.cast_sum]; congr 1
          · refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hik : i ≠ k := fun h ↦ Finset.disjoint_left.mp hdisj (h ▸ hi) hk₁
            rcases hall_bin i hik with h0 | h1
            · simp [h0]
            · simp [h1]
          · refine Finset.sum_congr rfl fun j hj ↦ ?_
            rcases hall_bin j (Finset.ne_of_mem_erase hj) with h0 | h1
            · simp [h0]
            · simp [h1]
        have hrearr : (∑ i ∈ J₀, x i) + ((1 - x k) + ∑ j ∈ J₁.erase k, (1 - x j)) =
            (1 - x k) + ((∑ i ∈ J₀, x i) + ∑ j ∈ J₁.erase k, (1 - x j)) := by ring
        rw [hrearr, hN_eq] at hsum1
        rcases eq_or_lt_of_le hN_nn with hN0 | hNpos
        · rw [← hN0, Int.cast_zero, add_zero] at hsum1; linarith
        · have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hNpos
          linarith
    rcases hex_other with ⟨k', hk'ne, hk'_nb⟩
    have hk'_in := hfrac_in k' hk'_nb
    rcases hopen k' hk'_nb with ⟨hk'0, hk'1⟩
    have hsq : ∀ m ∈ J₀ ∪ J₁, (satClause J₀ J₁).a m * (satClause J₀ J₁).a m = 1 ∧
        |(satClause J₀ J₁).a m| = 1 := fun m hm ↦ by
      rcases Finset.mem_union.mp hm with hm₀ | hm₁
      · simp [hm₀]
      · simp [Finset.disjoint_right.mp hdisj hm₁, hm₁]
    let ε := min (min (x k) (1 - x k)) (min (x k') (1 - x k'))
    have hε : 0 < ε := lt_min (lt_min hk0 (sub_pos.mpr hk1)) (lt_min hk'0 (sub_pos.mpr hk'1))
    let d : n → ℝ :=
      Pi.single k ((satClause J₀ J₁).a k * ε) - Pi.single k' ((satClause J₀ J₁).a k' * ε)
    have hdot_d : (satClause J₀ J₁).a ⬝ᵥ d = 0 := by
      simp only [d, dotProduct_sub, dotProduct_single]
      rw [← mul_assoc, (hsq k hk_in).1, ← mul_assoc, (hsq k' hk'_in).1]; ring
    have hd_bds : ∀ m, |d m| ≤ min (x m) (1 - x m) := fun m ↦ by
      by_cases hmk : m = k
      · subst hmk
        simp only [d, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hk'ne),
          sub_zero, abs_mul, (hsq m hk_in).2, one_mul, abs_of_pos hε]
        exact min_le_left _ _
      · by_cases hmk' : m = k'
        · subst hmk'
          simp only [d, Pi.sub_apply, Pi.single_eq_of_ne hmk, Pi.single_eq_same,
            zero_sub, abs_neg, abs_mul, (hsq m hk'_in).2, one_mul, abs_of_pos hε]
          exact min_le_right _ _
        · simp only [d, Pi.sub_apply, Pi.single_eq_of_ne hmk, Pi.single_eq_of_ne hmk',
            sub_zero, abs_zero]
          exact le_min (hx01 m).1 (sub_nonneg.mpr (hx01 m).2)
    have hd0 := hpert d hd_bds
      (by rw [LinearConstraint.satisfies_iff, dotProduct_add, hdot_d, add_zero, ← hactive])
      (by rw [LinearConstraint.satisfies_iff, dotProduct_sub, hdot_d, sub_zero, ← hactive])
    have hdk := congrFun hd0 k
    simp only [d, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hk'ne),
      sub_zero, Pi.zero_apply] at hdk
    have hmul0 : |(satClause J₀ J₁).a k * ε| = 0 := by rw [hdk, abs_zero]
    rw [abs_mul, (hsq k hk_in).2, one_mul, abs_of_pos hε] at hmul0; linarith

end Papers.arxiv_2410_15110
