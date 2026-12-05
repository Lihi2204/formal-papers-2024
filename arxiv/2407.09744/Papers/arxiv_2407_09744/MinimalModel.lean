module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohimenul Kabir, Kuldeep S Meel, "On Lower
   Bounding Minimal Model Count", arXiv:2407.09744, https://arxiv.org/abs/2407.09744. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF.UnitPropagation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Defs

/-!
# Minimal Models, Justified Assignments, and Unit Propagation

This module formalizes the propositional minimal-model foundations of Kabir and Meel,
*On Lower Bounding Minimal Model Count* (`arXiv:2407.09744`), Sections 2 and 3.1, directly on
top of the upstream `Cslib.Logic.PL.CNF` carrier and unit-propagation API from
`CslibFrontier`.

## Main definitions

* `Papers.arxiv_2407_09744.IsModel`, `Papers.arxiv_2407_09744.IsMinimalModel`,
  `Papers.arxiv_2407_09744.minModels`: models and minimal models of a CNF formula over its
  occurring variables `F.vars.toFinset`.
* `Papers.arxiv_2407_09744.trueVars`, `Papers.arxiv_2407_09744.ofTrueVars`: bijection between
  Boolean assignments on `F.vars.toFinset` and subsets of variables assigned `true`.
* `Papers.arxiv_2407_09744.projectAssignment`, `Papers.arxiv_2407_09744.projMinModels`,
  `Papers.arxiv_2407_09744.condMinModels`, `Papers.arxiv_2407_09744.condProjMinModels`,
  `Papers.arxiv_2407_09744.minModelsWithBlocking`: projections, conditioned projections, and
  blocking-clause filtering (`ProjMinModels` and `MinModelswithBlocking`).
* `Papers.arxiv_2407_09744.justifiedAssign`, `Papers.arxiv_2407_09744.unitPropBy`: justified
  sub-assignment `τ★` (restricting to variables assigned `false`) and unit propagation `F|_{ρ}`.
* `Papers.arxiv_2407_09744.example1Formula`: the CNF formula of Example 1 (`example:example1`,
  `main.tex:353-362`).

## Main results

* `Papers.arxiv_2407_09744.minModels_nonempty_iff_satisfiable`: a CNF formula has a minimal
  model if and only if it is satisfiable.
* `Papers.arxiv_2407_09744.minModels_nonempty_of_isPositiveCNF`: every positive CNF formula
  has at least one minimal model (`main.tex:147`).
* `Papers.arxiv_2407_09744.exists_unsat_clause_of_isMinimalModel`: justification property of
  minimal models (`main.tex:236-238`).
* `Papers.arxiv_2407_09744.minModelsUnitPropEquiv`: for any false-only (in particular
  justified) partial assignment `ρ`, minimal models of `unitPropBy F ρ` correspond bijectively
  to minimal models of `F` agreeing with `ρ` (`main.tex:370-377`).
* `Papers.arxiv_2407_09744.example1_part1`, `Papers.arxiv_2407_09744.example1_part2`:
  verification of both parts of Example 1 (`example:example1`, `main.tex:353-362`).
-/

public section

namespace Papers.arxiv_2407_09744

open Cslib.Logic.PL

variable {V : Type*} [DecidableEq V]

/-! ### Models and Minimal Models -/

/-- An assignment `τ` over the variables of `F` is a model of `F` when its zero-extension
`F.extendAssignment τ` evaluates `F` to `true`. -/
@[expose] def IsModel (F : CNF V) (τ : F.vars.toFinset → Bool) : Prop :=
  F.eval (F.extendAssignment τ) = true

/-- Semantic characterization of `IsModel`. -/
theorem isModel_iff {F : CNF V} {τ : F.vars.toFinset → Bool} :
    IsModel F τ ↔ F.eval (F.extendAssignment τ) = true := by
  rfl

/-- Decidability of `IsModel`. -/
instance instDecidableIsModel (F : CNF V) (τ : F.vars.toFinset → Bool) :
    Decidable (IsModel F τ) :=
  inferInstanceAs (Decidable (F.eval (F.extendAssignment τ) = true))

/-- A model `τ` of `F` is minimal if no strictly smaller model of `F` exists under the pointwise
Boolean order (`false < true`). -/
@[expose] def IsMinimalModel (F : CNF V) (τ : F.vars.toFinset → Bool) : Prop :=
  IsModel F τ ∧ ∀ τ' : F.vars.toFinset → Bool, IsModel F τ' → τ' ≤ τ → τ' = τ

/-- Decidability of `IsMinimalModel`. -/
instance instDecidableIsMinimalModel (F : CNF V) (τ : F.vars.toFinset → Bool) :
    Decidable (IsMinimalModel F τ) :=
  inferInstanceAs (Decidable (IsModel F τ ∧ ∀ τ' : F.vars.toFinset → Bool,
    IsModel F τ' → τ' ≤ τ → τ' = τ))

/-- The finite set of minimal models of a CNF formula `F` (`MinModels(F)`). -/
def minModels (F : CNF V) : Finset (F.vars.toFinset → Bool) :=
  Finset.univ.filter (fun τ ↦ IsMinimalModel F τ)

/-- Membership characterization for `minModels`. -/
theorem mem_minModels_iff {F : CNF V} {τ : F.vars.toFinset → Bool} :
    τ ∈ minModels F ↔ IsMinimalModel F τ := by
  simp [minModels]

/-- Every minimal model is a model. -/
theorem isModel_of_mem_minModels {F : CNF V} {τ : F.vars.toFinset → Bool}
    (hτ : τ ∈ minModels F) : IsModel F τ :=
  (mem_minModels_iff.mp hτ).1

/-- No model of `F` is strictly smaller than a minimal model. -/
theorem eq_of_mem_minModels_of_le {F : CNF V} {τ τ' : F.vars.toFinset → Bool}
    (hτ : τ ∈ minModels F) (hτ' : IsModel F τ') (hle : τ' ≤ τ) : τ' = τ :=
  (mem_minModels_iff.mp hτ).2 τ' hτ' hle

/-- The number of minimal models does not exceed the total model count. -/
theorem card_minModels_le_modelCount (F : CNF V) : (minModels F).card ≤ F.modelCount := by
  unfold minModels CNF.modelCount
  exact Finset.card_le_card fun τ hτ ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hτ).2.1⟩

/-! ### Correspondence with Sets of True Variables -/

/-- The subset of variables of `F` assigned `true` by `τ`. -/
def trueVars (F : CNF V) (τ : F.vars.toFinset → Bool) : Finset V :=
  F.vars.toFinset.filter (fun v ↦ F.extendAssignment τ v = true)

/-- The assignment on `F.vars.toFinset` assigning `true` to variables in `M`. -/
def ofTrueVars (F : CNF V) (M : Finset V) : F.vars.toFinset → Bool :=
  fun v ↦ decide (v.1 ∈ M)

/-- Membership in `trueVars F τ`. -/
theorem mem_trueVars_iff {F : CNF V} {τ : F.vars.toFinset → Bool} {v : V} :
    v ∈ trueVars F τ ↔ ∃ hv : v ∈ F.vars.toFinset, τ ⟨v, hv⟩ = true := by
  simp only [trueVars, Finset.mem_filter]
  constructor
  · rintro ⟨hv, hval⟩
    refine ⟨hv, ?_⟩
    rwa [CNF.extendAssignment_of_mem τ (List.mem_toFinset.mp hv)] at hval
  · rintro ⟨hv, hval⟩
    refine ⟨hv, ?_⟩
    rwa [CNF.extendAssignment_of_mem τ (List.mem_toFinset.mp hv)]

/-- Every variable in `trueVars F τ` occurs in `F`. -/
theorem trueVars_subset_vars (F : CNF V) (τ : F.vars.toFinset → Bool) :
    trueVars F τ ⊆ F.vars.toFinset :=
  Finset.filter_subset _ _

/-- `ofTrueVars` is a left inverse to `trueVars`. -/
@[simp] theorem ofTrueVars_trueVars (F : CNF V) (τ : F.vars.toFinset → Bool) :
    ofTrueVars F (trueVars F τ) = τ := by
  funext ⟨v, hv⟩
  simp only [ofTrueVars]
  cases h : τ ⟨v, hv⟩
  · simp [mem_trueVars_iff, h]
  · simp [mem_trueVars_iff, hv, h]

/-- `trueVars` is a left inverse to `ofTrueVars` on subsets of `F.vars.toFinset`. -/
theorem trueVars_ofTrueVars {F : CNF V} {M : Finset V} (hM : M ⊆ F.vars.toFinset) :
    trueVars F (ofTrueVars F M) = M := by
  ext v
  simp only [mem_trueVars_iff, ofTrueVars, decide_eq_true_eq]
  exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨hM hv, hv⟩⟩

/-- The pointwise order on assignments corresponds to subset inclusion on `trueVars`. -/
theorem trueVars_subset_iff {F : CNF V} {τ₁ τ₂ : F.vars.toFinset → Bool} :
    trueVars F τ₁ ⊆ trueVars F τ₂ ↔ τ₁ ≤ τ₂ := by
  constructor
  · intro hsub ⟨v, hv⟩
    cases h₁ : τ₁ ⟨v, hv⟩
    · exact Bool.false_le _
    · have hmem : v ∈ trueVars F τ₁ := mem_trueVars_iff.mpr ⟨hv, h₁⟩
      obtain ⟨_, h₂⟩ := mem_trueVars_iff.mp (hsub hmem)
      simp [h₂]
  · intro hle v hv
    obtain ⟨hvF, h₁⟩ := mem_trueVars_iff.mp hv
    have h₂ : τ₂ ⟨v, hvF⟩ = true := by
      have := hle ⟨v, hvF⟩
      rw [h₁] at this
      exact Bool.eq_true_of_true_le this
    exact mem_trueVars_iff.mpr ⟨hvF, h₂⟩

/-- Strict pointwise inequality corresponds to strict subset inclusion on `trueVars`. -/
theorem trueVars_ssubset_iff {F : CNF V} {τ₁ τ₂ : F.vars.toFinset → Bool} :
    trueVars F τ₁ ⊂ trueVars F τ₂ ↔ τ₁ < τ₂ := by
  rw [Finset.ssubset_iff_subset_ne, lt_iff_le_and_ne, trueVars_subset_iff]
  refine and_congr_right fun _ ↦ not_congr ?_
  constructor
  · intro h
    simpa only [ofTrueVars_trueVars] using congrArg (ofTrueVars F) h
  · intro h
    rw [h]

/-- Extending `ofTrueVars F M` agrees with membership in `M` when `M ⊆ F.vars.toFinset`. -/
theorem extendAssignment_ofTrueVars {F : CNF V} {M : Finset V} (hM : M ⊆ F.vars.toFinset) :
    F.extendAssignment (ofTrueVars F M) = fun v ↦ decide (v ∈ M) := by
  funext v
  by_cases hv : v ∈ F.vars.toFinset
  · simp [CNF.extendAssignment, hv, ofTrueVars]
  · have hvM : v ∉ M := fun h ↦ hv (hM h)
    simp [CNF.extendAssignment, hv, hvM]

/-- Evaluating `F` at `F.extendAssignment τ` agrees with evaluating `F` at the indicator of
`trueVars F τ`. -/
theorem eval_extendAssignment_eq_eval_trueVars (F : CNF V) (τ : F.vars.toFinset → Bool) :
    F.eval (F.extendAssignment τ) = F.eval (fun v ↦ decide (v ∈ trueVars F τ)) := by
  rw [← extendAssignment_ofTrueVars (trueVars_subset_vars F τ), ofTrueVars_trueVars]

/-- Every model lies above at least one minimal model. -/
theorem exists_mem_minModels_le {F : CNF V} {τ : F.vars.toFinset → Bool} (hτ : IsModel F τ) :
    ∃ σ ∈ minModels F, σ ≤ τ := by
  suffices ∀ n : ℕ, ∀ μ : F.vars.toFinset → Bool,
      (trueVars F μ).card ≤ n → IsModel F μ → ∃ σ ∈ minModels F, σ ≤ μ from
    this (trueVars F τ).card τ le_rfl hτ
  intro n
  induction n with
  | zero =>
    intro μ hcard hμ
    refine ⟨μ, mem_minModels_iff.mpr ⟨hμ, fun μ' _ hle ↦ ?_⟩, le_rfl⟩
    have hsub : trueVars F μ' ⊆ trueVars F μ := trueVars_subset_iff.mpr hle
    have hempty : trueVars F μ = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hsub' : trueVars F μ' = trueVars F μ := by
      rw [hempty] at hsub ⊢
      exact Finset.subset_empty.mp hsub
    simpa only [ofTrueVars_trueVars] using congrArg (ofTrueVars F) hsub'
  | succ k ih =>
    intro μ hcard hμ
    by_cases hmin : IsMinimalModel F μ
    · exact ⟨μ, mem_minModels_iff.mpr hmin, le_rfl⟩
    · unfold IsMinimalModel at hmin
      push Not at hmin
      obtain ⟨μ', hμ', hle, hne⟩ := hmin hμ
      have hssub : trueVars F μ' ⊂ trueVars F μ :=
        trueVars_ssubset_iff.mpr (lt_of_le_of_ne hle hne)
      have hlt : (trueVars F μ').card < (trueVars F μ).card := Finset.card_lt_card hssub
      obtain ⟨σ, hσ, hσle⟩ := ih μ' (by omega) hμ'
      exact ⟨σ, hσ, hσle.trans hle⟩

/-- A CNF formula has a minimal model if and only if it is satisfiable. -/
theorem minModels_nonempty_iff_satisfiable {F : CNF V} :
    (minModels F).Nonempty ↔ F.Satisfiable := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨F.extendAssignment σ, isModel_of_mem_minModels hσ⟩
  · rintro ⟨σ, hσ⟩
    have hmod : IsModel F (fun v : F.vars.toFinset ↦ σ v.1) := by
      simpa only [IsModel, CNF.eval_extendAssignment_restrict] using hσ
    obtain ⟨μ, hμ, _⟩ := exists_mem_minModels_le hmod
    exact ⟨μ, hμ⟩

/-- A CNF formula is positive when every clause contains at least one positive literal
(`main.tex:147`). -/
def IsPositiveCNF (F : CNF V) : Prop :=
  ∀ c ∈ F, ∃ v : V, (v, true) ∈ c

/-- Every positive CNF formula has at least one minimal model (`main.tex:147`). -/
theorem minModels_nonempty_of_isPositiveCNF {F : CNF V} (hpos : IsPositiveCNF F) :
    (minModels F).Nonempty := by
  rw [minModels_nonempty_iff_satisfiable]
  refine ⟨fun _ ↦ true, (CNF.eval_eq_true_iff _ _).mpr fun c hc ↦ ?_⟩
  obtain ⟨v, hv⟩ := hpos c hc
  exact (Clause.eval_eq_true_iff _ _).mpr ⟨(v, true), hv, rfl⟩

/-- Justification property of minimal models (`main.tex:236-238`): for every minimal model `σ`
and every variable `v` assigned `true` by `σ`, flipping `v` to `false` falsifies some clause
of `F`. -/
theorem exists_unsat_clause_of_isMinimalModel {F : CNF V} {σ : F.vars.toFinset → Bool}
    (hσ : σ ∈ minModels F) {v : F.vars.toFinset} (hv : σ v = true) :
    ∃ c ∈ F, c.eval (Function.update (F.extendAssignment σ) v.1 false) = false := by
  let σ' : F.vars.toFinset → Bool := Function.update σ v false
  have hle : σ' ≤ σ := by
    intro u
    by_cases huv : u = v
    · subst huv
      simp [σ']
    · simp [σ', huv]
  have hne : σ' ≠ σ := by
    intro heq
    have hval := congrFun heq v
    simp [σ', hv] at hval
  have hnotmod : ¬ IsModel F σ' := fun hmod ↦ hne (eq_of_mem_minModels_of_le hσ hmod hle)
  have hext : F.extendAssignment σ' = Function.update (F.extendAssignment σ) v.1 false := by
    funext u
    by_cases huv : u = v.1
    · subst huv
      simp [CNF.extendAssignment, v.2, σ']
    · by_cases hu : u ∈ F.vars.toFinset
      · have hne' : (⟨u, hu⟩ : F.vars.toFinset) ≠ v := fun h ↦ huv (congrArg Subtype.val h)
        simp [CNF.extendAssignment, hu, huv, σ', hne']
      · simp [CNF.extendAssignment, hu, huv]
  rw [IsModel, hext, CNF.eval_eq_true_iff] at hnotmod
  push Not at hnotmod
  obtain ⟨c, hc, hceval⟩ := hnotmod
  exact ⟨c, hc, Bool.eq_false_iff.mpr hceval⟩

/-! ### Projections, Conditioned Projections, and Blocking Clauses -/

/-- Projection of an assignment over `F.vars.toFinset` onto a variable set `X` (`τ_{↓ X}`). -/
def projectAssignment (F : CNF V) (X : Finset V) (τ : F.vars.toFinset → Bool) : X → Bool :=
  fun x ↦ F.extendAssignment τ x.1

/-- Pointwise evaluation of `projectAssignment`. -/
theorem projectAssignment_apply (F : CNF V) (X : Finset V) (τ : F.vars.toFinset → Bool) (x : X) :
    projectAssignment F X τ x = F.extendAssignment τ x.1 := by
  rfl

/-- Evaluation of `projectAssignment` on a variable occurring in `F`. -/
theorem projectAssignment_of_mem_vars {F : CNF V} {X : Finset V} (τ : F.vars.toFinset → Bool)
    {v : V} (hvX : v ∈ X) (hvF : v ∈ F.vars.toFinset) :
    projectAssignment F X τ ⟨v, hvX⟩ = τ ⟨v, hvF⟩ := by
  simp [projectAssignment, CNF.extendAssignment, hvF]

/-- Projecting onto `F.vars.toFinset` is the identity. -/
@[simp] theorem projectAssignment_self (F : CNF V) (τ : F.vars.toFinset → Bool) :
    projectAssignment F F.vars.toFinset τ = τ := by
  funext ⟨v, hv⟩
  exact projectAssignment_of_mem_vars τ hv hv

/-- Minimal models of `F` projected onto a variable set `X` (`MinModels(F)_{↓ X}`). -/
def projMinModels (F : CNF V) (X : Finset V) : Finset (X → Bool) :=
  (minModels F).image (projectAssignment F X)

/-- Membership in `projMinModels F X`. -/
theorem mem_projMinModels_iff {F : CNF V} {X : Finset V} {τ : X → Bool} :
    τ ∈ projMinModels F X ↔ ∃ σ ∈ minModels F, projectAssignment F X σ = τ := by
  simp [projMinModels]

/-- Projection of an empty minimal-model set is empty. -/
theorem projMinModels_eq_empty_of_minModels_eq_empty {F : CNF V} {X : Finset V}
    (h : minModels F = ∅) : projMinModels F X = ∅ := by
  simp [projMinModels, h]

/-- Minimal models of `F` whose projection onto `C` equals `τ`. -/
def condMinModels (F : CNF V) (C : Finset V) (τ : C → Bool) :
    Finset (F.vars.toFinset → Bool) :=
  (minModels F).filter (fun σ ↦ projectAssignment F C σ = τ)

/-- Membership in `condMinModels F C τ`. -/
theorem mem_condMinModels_iff {F : CNF V} {C : Finset V} {τ : C → Bool}
    {σ : F.vars.toFinset → Bool} :
    σ ∈ condMinModels F C τ ↔ σ ∈ minModels F ∧ projectAssignment F C σ = τ := by
  simp [condMinModels]

/-- Conditioned projected minimal models (`ProjMinModels(F, τ, X)`): minimal models of `F`
agreeing with `τ` on `C`, projected onto `X`. -/
def condProjMinModels (F : CNF V) (C : Finset V) (τ : C → Bool) (X : Finset V) :
    Finset (X → Bool) :=
  (condMinModels F C τ).image (projectAssignment F X)

/-- Membership in `condProjMinModels F C τ X`. -/
theorem mem_condProjMinModels_iff {F : CNF V} {C : Finset V} {τ : C → Bool} {X : Finset V}
    {μ : X → Bool} :
    μ ∈ condProjMinModels F C τ X ↔ ∃ σ ∈ condMinModels F C τ, projectAssignment F X σ = μ := by
  simp [condProjMinModels]

/-- Conditioned projection onto all variables of `F` equals `condMinModels`. -/
@[simp] theorem condProjMinModels_vars (F : CNF V) (C : Finset V) (τ : C → Bool) :
    condProjMinModels F C τ F.vars.toFinset = condMinModels F C τ := by
  rw [condProjMinModels,
    show projectAssignment F F.vars.toFinset = id from funext (projectAssignment_self F),
    Finset.image_id]

/-- Minimal models of `F` not blocked by any cut assignment in `B`
(`MinModelswithBlocking(F, B)`). -/
def minModelsWithBlocking (F : CNF V) (C : Finset V) (B : Finset (C → Bool)) :
    Finset (F.vars.toFinset → Bool) :=
  (minModels F).filter (fun σ ↦ projectAssignment F C σ ∉ B)

/-- Membership in `minModelsWithBlocking F C B`. -/
theorem mem_minModelsWithBlocking_iff {F : CNF V} {C : Finset V} {B : Finset (C → Bool)}
    {σ : F.vars.toFinset → Bool} :
    σ ∈ minModelsWithBlocking F C B ↔ σ ∈ minModels F ∧ projectAssignment F C σ ∉ B := by
  simp [minModelsWithBlocking]

/-! ### Partial Assignments, Justified Assignments, and Unit Propagation -/

/-- An assignment `σ` agrees with a partial assignment `ρ : V → Option Bool`. -/
def AgreesWithPartial (ρ : V → Option Bool) (σ : V → Bool) : Prop :=
  ∀ v b, ρ v = some b → σ v = b

/-- A partial assignment `ρ` is false-only if every variable it fixes is assigned `false`. -/
def IsFalseOnly (ρ : V → Option Bool) : Prop :=
  ∀ v b, ρ v = some b → b = false

/-- The justified sub-assignment `τ★` of an assignment `τ : C → Bool` (`main.tex:374`):
retains exactly the `false` assignments of `τ`. -/
def justifiedAssign (C : Finset V) (τ : C → Bool) : V → Option Bool :=
  fun v ↦ if h : v ∈ C then if τ ⟨v, h⟩ = false then some false else none else none

/-- Every justified assignment is false-only. -/
theorem isFalseOnly_justifiedAssign (C : Finset V) (τ : C → Bool) :
    IsFalseOnly (justifiedAssign C τ) := by
  intro v b h
  simp only [justifiedAssign] at h
  split_ifs at h
  exact (Option.some.inj h).symm

/-- Agreement with `justifiedAssign C τ` characterizes agreeing on all `false` variables of `τ`. -/
theorem agreesWithPartial_justifiedAssign_iff {C : Finset V} {τ : C → Bool} {σ : V → Bool} :
    AgreesWithPartial (justifiedAssign C τ) σ ↔ ∀ v : C, τ v = false → σ v.1 = false := by
  constructor
  · intro h ⟨v, hv⟩ hfalse
    exact h v false (by simp [justifiedAssign, hv, hfalse])
  · intro h v b hρ
    simp only [justifiedAssign] at hρ
    split_ifs at hρ with hv hfalse
    cases Option.some.inj hρ
    exact h ⟨v, hv⟩ hfalse

/-- Every assignment agreeing with `τ` on `C` agrees with `justifiedAssign C τ`. -/
theorem agreesWithPartial_justifiedAssign_of_proj_eq {F : CNF V} {C : Finset V} {τ : C → Bool}
    {σ : F.vars.toFinset → Bool} (hproj : projectAssignment F C σ = τ) :
    AgreesWithPartial (justifiedAssign C τ) (F.extendAssignment σ) := by
  rw [agreesWithPartial_justifiedAssign_iff]
  intro v hfalse
  have := congrFun hproj v
  simpa only [projectAssignment, hfalse] using this

/-- Unit propagation of a partial assignment `ρ` on a CNF formula `F` (`F|_{ρ}`), defined by
restricting `F` along `ρ` and running iterated unit propagation. -/
def unitPropBy (F : CNF V) (ρ : V → Option Bool) : CNF V :=
  (F.restrictBy ρ).unitPropagate

/-- Every variable of `unitPropBy F ρ` occurs in `F`, is unfixed by `ρ`, and is not on the
unit trail of `F.restrictBy ρ`. -/
theorem mem_vars_unitPropBy {F : CNF V} {ρ : V → Option Bool} {v : V}
    (hv : v ∈ (unitPropBy F ρ).vars) :
    v ∈ F.vars ∧ ρ v = none ∧ v ∉ (F.restrictBy ρ).unitTrail.map Prod.fst := by
  have hsub := CNF.vars_unitPropagate_subset (F.restrictBy ρ) (List.mem_toFinset.mpr hv)
  rw [Finset.mem_sdiff, List.mem_toFinset, List.mem_toFinset] at hsub
  obtain ⟨hvF, hρ⟩ := CNF.vars_restrictBy_subset F ρ v hsub.1
  exact ⟨hvF, hρ, hsub.2⟩

/-- Variables of `unitPropBy F ρ` are a subset of the variables of `F`. -/
theorem vars_unitPropBy_subset (F : CNF V) (ρ : V → Option Bool) :
    (unitPropBy F ρ).vars.toFinset ⊆ F.vars.toFinset := by
  intro v hv
  exact List.mem_toFinset.mpr (mem_vars_unitPropBy (List.mem_toFinset.mp hv)).1

/-- Extending a minimal model `σ'` of `unitPropBy F ρ` back to `F.vars.toFinset` by restoring
the forced unit trail and defaulting all other eliminated variables to `false`. -/
def extendFromUnitProp (F : CNF V) (ρ : V → Option Bool)
    (σ' : (unitPropBy F ρ).vars.toFinset → Bool) : F.vars.toFinset → Bool :=
  fun v ↦ CNF.applyAssignList (F.restrictBy ρ).unitTrail
    ((unitPropBy F ρ).extendAssignment σ') v.1

private theorem applyAssignList_eq_of_notMem {assign : List (Literal V)} {σ : V → Bool} {v : V}
    (hv : v ∉ assign.map Prod.fst) : CNF.applyAssignList assign σ v = σ v := by
  induction assign with
  | nil => rfl
  | cons l ls ih =>
    rw [List.map_cons, List.mem_cons, not_or] at hv
    rw [CNF.applyAssignList_cons, Function.update_of_ne hv.1, ih hv.2]

private theorem extendFromUnitProp_agrees_trail (F : CNF V) (ρ : V → Option Bool)
    (σ' : (unitPropBy F ρ).vars.toFinset → Bool) {l : Literal V}
    (hl : l ∈ (F.restrictBy ρ).unitTrail) :
    F.extendAssignment (extendFromUnitProp F ρ σ') l.1 = l.2 := by
  have hmemR : l.1 ∈ (F.restrictBy ρ).vars := CNF.mem_vars_of_mem_unitTrail _ hl
  have hmemF : l.1 ∈ F.vars := (CNF.vars_restrictBy_subset F ρ l.1 hmemR).1
  rw [CNF.extendAssignment_of_mem _ hmemF]
  exact CNF.applyAssignList_eq_of_nodup (CNF.unitTrail_nodup_vars _) _ hl

private theorem extendFromUnitProp_agrees_partial (F : CNF V) {ρ : V → Option Bool}
    (hρ : IsFalseOnly ρ) (σ' : (unitPropBy F ρ).vars.toFinset → Bool) :
    AgreesWithPartial ρ (F.extendAssignment (extendFromUnitProp F ρ σ')) := by
  intro v b hvb
  have hb : b = false := hρ v b hvb
  subst hb
  by_cases hvF : v ∈ F.vars.toFinset
  · rw [CNF.extendAssignment_of_mem _ (List.mem_toFinset.mp hvF)]
    have hnotTrail : v ∉ (F.restrictBy ρ).unitTrail.map Prod.fst := by
      intro hm
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hm
      have hnone := (CNF.vars_restrictBy_subset F ρ l.1 (CNF.mem_vars_of_mem_unitTrail _ hl)).2
      simp [hvb] at hnone
    have hnotUnit : v ∉ (unitPropBy F ρ).vars := by
      intro hm
      have hnone := (mem_vars_unitPropBy hm).2.1
      simp [hvb] at hnone
    change CNF.applyAssignList (F.restrictBy ρ).unitTrail
      ((unitPropBy F ρ).extendAssignment σ') v = false
    rw [applyAssignList_eq_of_notMem hnotTrail]
    simp [CNF.extendAssignment, List.mem_toFinset, hnotUnit]
  · simp [CNF.extendAssignment, hvF]

private theorem extendFromUnitProp_on_unitPropVars (F : CNF V) (ρ : V → Option Bool)
    (σ' : (unitPropBy F ρ).vars.toFinset → Bool) {v : V} (hv : v ∈ (unitPropBy F ρ).vars) :
    F.extendAssignment (extendFromUnitProp F ρ σ') v = σ' ⟨v, List.mem_toFinset.mpr hv⟩ := by
  obtain ⟨hvF, -, hnotTrail⟩ := mem_vars_unitPropBy hv
  rw [CNF.extendAssignment_of_mem _ hvF]
  change CNF.applyAssignList (F.restrictBy ρ).unitTrail
    ((unitPropBy F ρ).extendAssignment σ') v = σ' ⟨v, List.mem_toFinset.mpr hv⟩
  rw [applyAssignList_eq_of_notMem hnotTrail, CNF.extendAssignment_of_mem _ hv]

private theorem extendFromUnitProp_isModel (F : CNF V) {ρ : V → Option Bool}
    (hρ : IsFalseOnly ρ) {σ' : (unitPropBy F ρ).vars.toFinset → Bool}
    (hσ' : IsModel (unitPropBy F ρ) σ') :
    IsModel F (extendFromUnitProp F ρ σ') := by
  rw [IsModel]
  have hagrees := extendFromUnitProp_agrees_partial F hρ σ'
  rw [← CNF.eval_restrictBy hagrees]
  rw [← CNF.eval_unitPropagate_iff]
  refine ⟨fun l hl ↦ extendFromUnitProp_agrees_trail F ρ σ' hl, ?_⟩
  have hcongr : (unitPropBy F ρ).eval (F.extendAssignment (extendFromUnitProp F ρ σ')) =
      (unitPropBy F ρ).eval ((unitPropBy F ρ).extendAssignment σ') :=
    CNF.eval_congr fun v hv ↦ by
      rw [extendFromUnitProp_on_unitPropVars F ρ σ' hv, CNF.extendAssignment_of_mem _ hv]
  exact hcongr.trans hσ'

/-- Extending a minimal model of `unitPropBy F ρ` (for false-only `ρ`, such as `justifiedAssign`)
always yields a minimal model of `F` agreeing with `ρ` (`main.tex:376-377`). -/
theorem extendFromUnitProp_mem_minModels (F : CNF V) {ρ : V → Option Bool}
    (hρ : IsFalseOnly ρ) {σ' : (unitPropBy F ρ).vars.toFinset → Bool}
    (hσ' : σ' ∈ minModels (unitPropBy F ρ)) :
    extendFromUnitProp F ρ σ' ∈ minModels F ∧
      AgreesWithPartial ρ (F.extendAssignment (extendFromUnitProp F ρ σ')) := by
  refine ⟨mem_minModels_iff.mpr ⟨extendFromUnitProp_isModel F hρ
    (isModel_of_mem_minModels hσ'), fun μ hμ hle ↦ ?_⟩,
    extendFromUnitProp_agrees_partial F hρ σ'⟩
  have hμAgrees : AgreesWithPartial ρ (F.extendAssignment μ) := by
    intro v b hvb
    have hb : b = false := hρ v b hvb
    subst hb
    by_cases hvF : v ∈ F.vars.toFinset
    · have hσfalse : F.extendAssignment (extendFromUnitProp F ρ σ') v = false :=
        extendFromUnitProp_agrees_partial F hρ σ' v false hvb
      rw [CNF.extendAssignment_of_mem _ (List.mem_toFinset.mp hvF)] at hσfalse ⊢
      have hle_v := hle ⟨v, hvF⟩
      rw [hσfalse] at hle_v
      cases hval : μ ⟨v, hvF⟩
      · rfl
      · rw [hval] at hle_v
        exact (Bool.eq_true_of_true_le hle_v).symm
    · simp [CNF.extendAssignment, hvF]
  have hμRest : (F.restrictBy ρ).eval (F.extendAssignment μ) = true := by
    rw [CNF.eval_restrictBy hμAgrees]
    exact hμ
  obtain ⟨hμTrail, hμUnit⟩ := (CNF.eval_unitPropagate_iff (F.restrictBy ρ) _).mpr hμRest
  let μ' : (unitPropBy F ρ).vars.toFinset → Bool :=
    projectAssignment F (unitPropBy F ρ).vars.toFinset μ
  have hμ'Mod : IsModel (unitPropBy F ρ) μ' := by
    rw [IsModel]
    have hcongr : (unitPropBy F ρ).eval ((unitPropBy F ρ).extendAssignment μ') =
        (unitPropBy F ρ).eval (F.extendAssignment μ) :=
      CNF.eval_congr fun v hv ↦ by
        rw [CNF.extendAssignment_of_mem _ hv]
        rfl
    exact hcongr.trans hμUnit
  have hμ'le : μ' ≤ σ' := by
    intro ⟨v, hv⟩
    have hv' := List.mem_toFinset.mp hv
    have hvF := (mem_vars_unitPropBy hv').1
    change F.extendAssignment μ v ≤ σ' ⟨v, hv⟩
    rw [CNF.extendAssignment_of_mem _ hvF, ← extendFromUnitProp_on_unitPropVars F ρ σ' hv',
      CNF.extendAssignment_of_mem _ hvF]
    exact hle ⟨v, List.mem_toFinset.mpr hvF⟩
  have hμ'eq : μ' = σ' := eq_of_mem_minModels_of_le hσ' hμ'Mod hμ'le
  funext ⟨v, hv⟩
  by_cases htrail : v ∈ (F.restrictBy ρ).unitTrail.map Prod.fst
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp htrail
    have h1 := hμTrail l hl
    have h2 := extendFromUnitProp_agrees_trail F ρ σ' hl
    rw [CNF.extendAssignment_of_mem _ (List.mem_toFinset.mp hv)] at h1 h2
    exact h1.trans h2.symm
  · by_cases hvU : v ∈ (unitPropBy F ρ).vars
    · have h1 := congrFun hμ'eq ⟨v, List.mem_toFinset.mpr hvU⟩
      change F.extendAssignment μ v = σ' ⟨v, List.mem_toFinset.mpr hvU⟩ at h1
      rw [CNF.extendAssignment_of_mem _ (List.mem_toFinset.mp hv)] at h1
      have h2 := extendFromUnitProp_on_unitPropVars F ρ σ' hvU
      rw [CNF.extendAssignment_of_mem _ (List.mem_toFinset.mp hv)] at h2
      exact h1.trans h2.symm
    · have hσfalse : extendFromUnitProp F ρ σ' ⟨v, hv⟩ = false := by
        change CNF.applyAssignList (F.restrictBy ρ).unitTrail
          ((unitPropBy F ρ).extendAssignment σ') v = false
        rw [applyAssignList_eq_of_notMem htrail]
        simp [CNF.extendAssignment, List.mem_toFinset, hvU]
      have hle_v := hle ⟨v, hv⟩
      rw [hσfalse] at hle_v ⊢
      cases hval : μ ⟨v, hv⟩
      · rfl
      · rw [hval] at hle_v
        exact (Bool.eq_true_of_true_le hle_v).symm

/-- Restricting a minimal model `σ` of `F` agreeing with a false-only partial assignment `ρ`
to `unitPropBy F ρ` yields a minimal model of `unitPropBy F ρ`, and `σ` is uniquely reconstructed
by `extendFromUnitProp`. -/
theorem project_mem_minModels_unitPropBy (F : CNF V) {ρ : V → Option Bool}
    (hρ : IsFalseOnly ρ) {σ : F.vars.toFinset → Bool} (hσ : σ ∈ minModels F)
    (hagrees : AgreesWithPartial ρ (F.extendAssignment σ)) :
    projectAssignment F (unitPropBy F ρ).vars.toFinset σ ∈ minModels (unitPropBy F ρ) ∧
      extendFromUnitProp F ρ (projectAssignment F (unitPropBy F ρ).vars.toFinset σ) = σ := by
  have hRest : (F.restrictBy ρ).eval (F.extendAssignment σ) = true := by
    rw [CNF.eval_restrictBy hagrees]
    exact isModel_of_mem_minModels hσ
  obtain ⟨hTrail, hUnit⟩ := (CNF.eval_unitPropagate_iff (F.restrictBy ρ) _).mpr hRest
  let σ' : (unitPropBy F ρ).vars.toFinset → Bool :=
    projectAssignment F (unitPropBy F ρ).vars.toFinset σ
  have hσ'Mod : IsModel (unitPropBy F ρ) σ' := by
    rw [IsModel]
    have hcongr : (unitPropBy F ρ).eval ((unitPropBy F ρ).extendAssignment σ') =
        (unitPropBy F ρ).eval (F.extendAssignment σ) :=
      CNF.eval_congr fun v hv ↦ by
        rw [CNF.extendAssignment_of_mem _ hv]
        rfl
    exact hcongr.trans hUnit
  have hExtLe : ∀ μ' : (unitPropBy F ρ).vars.toFinset → Bool, μ' ≤ σ' →
      extendFromUnitProp F ρ μ' ≤ σ := by
    intro μ' hμ'le ⟨v, hv⟩
    by_cases htrail : v ∈ (F.restrictBy ρ).unitTrail.map Prod.fst
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp htrail
      have h1 := extendFromUnitProp_agrees_trail F ρ μ' hl
      have h2 := hTrail l hl
      rw [CNF.extendAssignment_of_mem _ (List.mem_toFinset.mp hv)] at h1 h2
      rw [h1, h2]
    · by_cases hvU : v ∈ (unitPropBy F ρ).vars
      · have h1 := extendFromUnitProp_on_unitPropVars F ρ μ' hvU
        rw [CNF.extendAssignment_of_mem _ (List.mem_toFinset.mp hv)] at h1
        rw [h1]
        have h2 := hμ'le ⟨v, List.mem_toFinset.mpr hvU⟩
        change μ' ⟨v, List.mem_toFinset.mpr hvU⟩ ≤ F.extendAssignment σ v at h2
        rwa [CNF.extendAssignment_of_mem _ (List.mem_toFinset.mp hv)] at h2
      · have hfalse : extendFromUnitProp F ρ μ' ⟨v, hv⟩ = false := by
          change CNF.applyAssignList (F.restrictBy ρ).unitTrail
            ((unitPropBy F ρ).extendAssignment μ') v = false
          rw [applyAssignList_eq_of_notMem htrail]
          simp [CNF.extendAssignment, List.mem_toFinset, hvU]
        rw [hfalse]
        exact Bool.false_le _
  have hσ'Min : σ' ∈ minModels (unitPropBy F ρ) := by
    refine mem_minModels_iff.mpr ⟨hσ'Mod, fun μ' hμ'Mod hμ'le ↦ ?_⟩
    have hExtMod := extendFromUnitProp_isModel F hρ hμ'Mod
    have hExtEq : extendFromUnitProp F ρ μ' = σ :=
      eq_of_mem_minModels_of_le hσ hExtMod (hExtLe μ' hμ'le)
    funext ⟨v, hv⟩
    have hvU := List.mem_toFinset.mp hv
    have hvF := (mem_vars_unitPropBy hvU).1
    have h1 := extendFromUnitProp_on_unitPropVars F ρ μ' hvU
    rw [hExtEq] at h1
    exact h1.symm
  refine ⟨hσ'Min, eq_of_mem_minModels_of_le hσ (extendFromUnitProp_isModel F hρ hσ'Mod)
    (hExtLe σ' le_rfl)⟩

/-- Outside `(unitPropBy F ρ).vars`, `extendFromUnitProp F ρ σ'` is independent of `σ'`. -/
theorem extendFromUnitProp_eq_outside (F : CNF V) (ρ : V → Option Bool)
    (σ₁' σ₂' : (unitPropBy F ρ).vars.toFinset → Bool) {v : V} (hvF : v ∈ F.vars.toFinset)
    (hvNot : v ∉ (unitPropBy F ρ).vars) :
    extendFromUnitProp F ρ σ₁' ⟨v, hvF⟩ = extendFromUnitProp F ρ σ₂' ⟨v, hvF⟩ := by
  change CNF.applyAssignList (F.restrictBy ρ).unitTrail
      ((unitPropBy F ρ).extendAssignment σ₁') v =
    CNF.applyAssignList (F.restrictBy ρ).unitTrail
      ((unitPropBy F ρ).extendAssignment σ₂') v
  by_cases htr : v ∈ (F.restrictBy ρ).unitTrail.map Prod.fst
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp htr
    rw [CNF.applyAssignList_eq_of_nodup (CNF.unitTrail_nodup_vars _) _ hl,
      CNF.applyAssignList_eq_of_nodup (CNF.unitTrail_nodup_vars _) _ hl]
  · rw [applyAssignList_eq_of_notMem htr, applyAssignList_eq_of_notMem htr]
    simp [CNF.extendAssignment, List.mem_toFinset, hvNot]

/-- Projecting `extendFromUnitProp F ρ σ'` onto `(unitPropBy F ρ).vars.toFinset` recovers `σ'`. -/
theorem projectAssignment_extendFromUnitProp (F : CNF V) (ρ : V → Option Bool)
    (σ' : (unitPropBy F ρ).vars.toFinset → Bool) :
    projectAssignment F (unitPropBy F ρ).vars.toFinset (extendFromUnitProp F ρ σ') = σ' := by
  funext ⟨v, hv⟩
  exact extendFromUnitProp_on_unitPropVars F ρ σ' (List.mem_toFinset.mp hv)

/-- Explicit bijection between minimal models of `F` agreeing with a false-only partial
assignment `ρ` (e.g., a justified assignment `τ★`) and minimal models of `unitPropBy F ρ`
(`main.tex:370-377`). -/
def minModelsUnitPropEquiv (F : CNF V) {ρ : V → Option Bool} (hρ : IsFalseOnly ρ) :
    {σ : F.vars.toFinset → Bool //
      σ ∈ minModels F ∧ AgreesWithPartial ρ (F.extendAssignment σ)} ≃
    {σ' : (unitPropBy F ρ).vars.toFinset → Bool // σ' ∈ minModels (unitPropBy F ρ)} where
  toFun σ := ⟨projectAssignment F (unitPropBy F ρ).vars.toFinset σ.1,
    (project_mem_minModels_unitPropBy F hρ σ.2.1 σ.2.2).1⟩
  invFun σ' := ⟨extendFromUnitProp F ρ σ'.1, extendFromUnitProp_mem_minModels F hρ σ'.2⟩
  left_inv σ := Subtype.ext (project_mem_minModels_unitPropBy F hρ σ.2.1 σ.2.2).2
  right_inv σ' := by
    apply Subtype.ext
    funext ⟨v, hv⟩
    exact extendFromUnitProp_on_unitPropVars F ρ σ'.1 (List.mem_toFinset.mp hv)

/-! ### Example 1 (`example:example1`, `main.tex:353-362`) -/

/-- The CNF formula `F = {a ∨ b ∨ c, ¬a ∨ ¬b ∨ d, ¬a ∨ ¬b ∨ e}` of Example 1
(`example:example1`, `main.tex:353-362`), with variables `0 = a, 1 = b, 2 = c, 3 = d, 4 = e`. -/
def example1Formula : CNF (Fin 5) :=
  [ [(0, true), (1, true), (2, true)],
    [(0, false), (1, false), (3, true)],
    [(0, false), (1, false), (4, true)] ]

/-- Part (i) of Example 1 (`main.tex:356-357`): with partial assignment `τ₁ = {e ↦ true}`,
`{a}` is a minimal model of `F|_{τ₁}`, yet `{a, e}` is not a minimal model of `F`. -/
theorem example1_part1 :
    let τ₁ : Fin 5 → Option Bool := fun v ↦ if v = 4 then some true else none
    let F₁ := example1Formula.restrictBy τ₁
    ofTrueVars F₁ {0} ∈ minModels F₁ ∧
      ofTrueVars example1Formula {0, 4} ∉ minModels example1Formula := by
  decide

/-- Part (ii) of Example 1 (`main.tex:358-361`): with partial assignment `τ₂ = {a ↦ true,
b ↦ true}`, `F|_{τ₂}` consists of the two unit clauses `{d}` and `{e}` (on disjoint variable sets
`{d}` and `{e}`), yet `{a, b, d, e}` is not a minimal model of `F` because `{a, d, e}` is a
strictly smaller model of `F`. -/
theorem example1_part2 :
    let τ₂ : Fin 5 → Option Bool :=
      fun v ↦ if v = 0 ∨ v = 1 then some true else none
    let F₂ := example1Formula.restrictBy τ₂
    F₂ = [[(3, true)], [(4, true)]] ∧
      ofTrueVars example1Formula {0, 1, 3, 4} ∉ minModels example1Formula ∧
      IsModel example1Formula (ofTrueVars example1Formula {0, 3, 4}) ∧
      ofTrueVars example1Formula {0, 3, 4} < ofTrueVars example1Formula {0, 1, 3, 4} := by
  refine ⟨by decide, by decide, by decide, lt_of_le_of_ne (by decide) (by decide)⟩

end Papers.arxiv_2407_09744
