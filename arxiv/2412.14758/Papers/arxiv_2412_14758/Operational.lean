module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander V. Gheorghiu, David J. Pym,
   "Semantic Foundations of Reductive Reasoning", arXiv:2412.14758,
   https://arxiv.org/abs/2412.14758. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14758.Bialgebra
public import Papers.arxiv_2412_14758.Tactical

/-!
# Operational Semantics of Reductive Reasoning

Formalization of the structural operational semantics (GSOS) of reduction operators, its
Turi–Plotkin bialgebra model, large-step operational semantics, the process algebra of reduction
patterns (`;`, `+`, `*`), and operational soundness and completeness relative to list-based
deductive systems (Section 4.1) from Gheorghiu and Pym, *"Semantic Foundations of Reductive
Reasoning"* (`arXiv:2412.14758`, `main.tex`). All declarations
reside inside `namespace Papers.arxiv_2412_14758`.

## Main declarations

- **Small-step and large-step operational semantics**:
  `OpSmallStep`, `opSmallStep_nil_iff`, `opSmallStep_singleton_iff`,
  `opSmallStep_iff_exists_forall₂`, `opSmallStep_append_of_nonempty`, `OpLargeStep`,
  `IsOpSound`, `IsOpComplete`.
- **Turi–Plotkin bialgebra model and empty-state discrepancy witness**:
  `opDestructor`, `mem_opDestructor_iff`, `opBialgebra`, `mem_opBialgebra_coalg_iff_opSmallStep`,
  `mem_opBialgebra_coalg_nil_iff`, `opBialgebra_pentagon`, `naiveOpCoalg`,
  `mem_naiveOpCoalg_iff_opSmallStep`, `not_pentagon_naiveOpCoalg`,
  `erratum_bialgebra_empty_counterexample`.
- **Process algebra of reduction patterns**:
  `RedAction`, `ActionStep`, `actionStep_star_iff_reflTransGen`, `actionStep_to_opLargeStep`,
  `actionStep_sound`.
- **List-based deductive systems and operational soundness/completeness**:
  `ListDeductiveSystem`, `ListDeductiveSystem.Provable`, `ListDeductiveSystem.ProvableWithin`,
  `ListDeductiveSystem.IsSound`, `ListDeductiveSystem.IsComplete`,
  `ListDeductiveSystem.toDeductiveSystem`, `IsOpFaithful`, `IsOpAdequate`,
  `opSound_of_isOpFaithful`, `opComplete_of_isOpAdequate`.
- **Intuitionistic sequent examples and non-vacuity**:
  `impLeftListOp`, `axHeadListOp`, `ljImpAxListOps`, `ljImpAxAct`, `ex_operational_step1`,
  `ex_operational_step2`, `ex_operational_largeStep`, `ex_operational_actionStep`,
  `LJImpAxListRule`, `ljImpAxListCalculus`, `isOpFaithful_ljImpAxAct`, `isOpAdequate_ljImpAxAct`,
  `isOpSound_ljImpAxAct`, `isOpComplete_ljImpAxAct`, `isOpSound_ljImpAxListOps_liProves`,
  `not_opLargeStep_var0_var1`, `not_opLargeStep_empty_impLeftListOp`.

## Source correspondence

- `main.tex` (Section 4.1, GSOS
  rules `\uparrow_\rho`, `\uparrow`, and operational semantics `\mathcal{O}`):
  `OpSmallStep`, `opSmallStep_nil_iff`, `opSmallStep_singleton_iff`,
  `opSmallStep_iff_exists_forall₂`, `opSmallStep_append_of_nonempty`.
- `main.tex` (Examples 12–13, small-step and large-step operational examples):
  `impLeftListOp`, `axHeadListOp`, `ljImpAxListOps`, `ljImpAxAct`, `ex_operational_step1`,
  `ex_operational_step2`, `ex_operational_largeStep`.
- `main.tex` (Section 4.1, Turi–Plotkin bialgebra model):
  `opDestructor`, `opBialgebra`, `mem_opBialgebra_coalg_iff_opSmallStep`,
  `mem_opBialgebra_coalg_nil_iff`, `opBialgebra_pentagon`, `naiveOpCoalg`,
  `erratum_bialgebra_empty_counterexample`.
- `main.tex` (Section 4.1, large-step operational semantics):
  `OpLargeStep`, `OpLargeStep.refl`, `OpLargeStep.single`, `OpLargeStep.trans`.
- `main.tex` (Section 4.1, process algebra `;`, `+`, `*` with rules
  `\uparrow_{\seqcomp}`, `\uparrow_+^1`, `\uparrow_+^2`, `\uparrow_\ast^1`, `\uparrow_\ast^2`):
  `RedAction`, `ActionStep`, `actionStep_star_iff_reflTransGen`, `actionStep_to_opLargeStep`,
  `actionStep_sound`, `ex_operational_actionStep`.
- `main.tex` (Section 4.1, operational soundness and completeness):
  `IsOpSound`, `IsOpComplete`, `ListDeductiveSystem`, `ListDeductiveSystem.toDeductiveSystem`,
  `IsOpFaithful`, `IsOpAdequate`, `opSound_of_isOpFaithful`, `opComplete_of_isOpAdequate`,
  `ljImpAxListCalculus`, `isOpSound_ljImpAxAct`, `isOpComplete_ljImpAxAct`.

## Formalization Notes

1. **Bialgebra coalgebra codomain and empty-state discrepancy (`main.tex`, lines 635–637)**:
   In Section 4.1, the coalgebra signature for the Turi–Plotkin bialgebra over state space
   `X = List Goals` is written `β : X → ℘_fin (List X)` instead of `β : X → ℘_fin X` (i.e., an
   `S`-coalgebra for `S = ℘_fin`, matching the pentagonal law `β ∘ α = Sα ∘ λ ∘ Tβ` with
   `T = List` and `λ : List ∘ ℘_fin ⇒ ℘_fin ∘ List`), and `β(S)` is defined by collecting one-step
   reductions `S ↦ {S' | ∃ ρ, S ⟶^ρ S'}` (which also evaluates to `∅` on `S = []` under the rules
   `\uparrow_\rho` and `\uparrow`). Because the free bialgebra algebra map sends `[] : List X` to
   `[] : X` (`List.flatten [] = []`) while `(finsetFunctor.map List.flatten ∘ λ ∘ listFunctor.map β)
   [] = {[]}`, any `β` satisfying the pentagonal law must satisfy `β([]) = {[]}`. In `opBialgebra`,
   `(opBialgebra R).coalg` agrees with `OpSmallStep` on all nonempty states `S ≠ []`
   (`mem_opBialgebra_coalg_iff_opSmallStep`) and maps `[]` to `{[]}`
   (`mem_opBialgebra_coalg_nil_iff`), whereas `naiveOpCoalg` (sending `[] ↦ ∅`) fails the
   pentagonal law at `[]` (`erratum_bialgebra_empty_counterexample`).
-/

public section

universe u v w

namespace Papers.arxiv_2412_14758

/-! ### Small-Step and Large-Step Operational Semantics -/

section OperationalSemantics

variable {Goals : Type u} {Act : Type v}

/-- Small-step structural operational semantics $\mathcal{O}$ generated by an indexed family
`ops : Act → ListRedOp Goals` of list-valued reduction operators: rule `single` ($\uparrow_\rho$)
reduces a singleton goal `[G]` via `ops ρ G = some L`, and rule `append` ($\uparrow$) reduces
concatenated states `S₁ ++ S₂` synchronously in parallel. -/
inductive OpSmallStep (ops : Act → ListRedOp Goals) : List Goals → List Goals → Prop
  /-- Single-goal reduction ($\uparrow_\rho$): `[G]` steps to `L` whenever `ops ρ G = some L`. -/
  | single {ρ : Act} {G : Goals} {L : List Goals} :
      ops ρ G = some L → OpSmallStep ops [G] L
  /-- Parallel state composition ($\uparrow$): `S₁ ++ S₂` steps to `S₁' ++ S₂'` when `S₁` steps
  to `S₁'` and `S₂` steps to `S₂'`. -/
  | append {S₁ S₁' S₂ S₂' : List Goals} :
      OpSmallStep ops S₁ S₁' → OpSmallStep ops S₂ S₂' →
      OpSmallStep ops (S₁ ++ S₂) (S₁' ++ S₂')

private theorem opSmallStep_nil_left {ops : Act → ListRedOp Goals} {S S' : List Goals}
    (h : OpSmallStep ops S S') : S = [] → False := by
  induction h with
  | single _ => intro hs; cases hs
  | append _ _ ih₁ _ =>
    intro hs
    exact ih₁ (List.append_eq_nil_iff.mp hs).1

/-- No small-step operational transition can originate from the empty state `[]`. -/
@[simp, grind =]
theorem opSmallStep_nil_iff {ops : Act → ListRedOp Goals} {S' : List Goals} :
    OpSmallStep ops [] S' ↔ False :=
  ⟨fun h ↦ opSmallStep_nil_left h rfl, False.elim⟩

/-- Any source state admitting an `OpSmallStep` transition is nonempty. -/
theorem OpSmallStep.ne_nil {ops : Act → ListRedOp Goals} {S S' : List Goals}
    (h : OpSmallStep ops S S') : S ≠ [] :=
  fun hnil ↦ opSmallStep_nil_left h hnil

private theorem opSmallStep_singleton_left {ops : Act → ListRedOp Goals} {S L : List Goals}
    (h : OpSmallStep ops S L) : ∀ {G : Goals}, S = [G] → ∃ ρ : Act, ops ρ G = some L := by
  induction h with
  | single hρ =>
    intro G hS
    cases hS
    exact ⟨_, hρ⟩
  | append h₁ h₂ _ _ =>
    intro G hS
    rcases List.append_eq_singleton_iff.mp hS with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact False.elim (opSmallStep_nil_left h₁ rfl)
    · exact False.elim (opSmallStep_nil_left h₂ rfl)

/-- A small-step transition from a singleton state `[G]` to `L` holds if and only if some
reduction operator `ops ρ` maps `G` to `some L`. -/
@[simp, grind =]
theorem opSmallStep_singleton_iff {ops : Act → ListRedOp Goals} {G : Goals} {L : List Goals} :
    OpSmallStep ops [G] L ↔ ∃ ρ : Act, ops ρ G = some L :=
  ⟨fun h ↦ opSmallStep_singleton_left h rfl, fun ⟨_, hρ⟩ ↦ OpSmallStep.single hρ⟩

/-- Monotonicity of `OpSmallStep` under pointwise inclusion of operator families. -/
theorem OpSmallStep.mono {Act₂ : Type w} {ops₁ : Act → ListRedOp Goals}
    {ops₂ : Act₂ → ListRedOp Goals}
    (h : ∀ a G L, ops₁ a G = some L → ∃ b, ops₂ b G = some L)
    {S S' : List Goals} (hstep : OpSmallStep ops₁ S S') : OpSmallStep ops₂ S S' := by
  induction hstep with
  | single ha =>
    obtain ⟨b, hb⟩ := h _ _ _ ha
    exact OpSmallStep.single hb
  | append _ _ ih₁ ih₂ =>
    exact OpSmallStep.append ih₁ ih₂

/-- Two operator families with the same single-goal reduction relation induce identical
`OpSmallStep` relations. -/
theorem opSmallStep_iff_of_range_eq {Act₂ : Type w} {ops₁ : Act → ListRedOp Goals}
    {ops₂ : Act₂ → ListRedOp Goals}
    (h : ∀ G L, (∃ a, ops₁ a G = some L) ↔ (∃ b, ops₂ b G = some L))
    {S S' : List Goals} : OpSmallStep ops₁ S S' ↔ OpSmallStep ops₂ S S' :=
  ⟨OpSmallStep.mono (fun a G L ha ↦ (h G L).mp ⟨a, ha⟩),
    OpSmallStep.mono (fun b G L hb ↦ (h G L).mpr ⟨b, hb⟩)⟩

private theorem forall₂_append {α : Type u} {β : Type w} {R : α → β → Prop} :
    ∀ {l₁ : List α} {m₁ : List β} {l₂ : List α} {m₂ : List β},
      List.Forall₂ R l₁ m₁ → List.Forall₂ R l₂ m₂ → List.Forall₂ R (l₁ ++ l₂) (m₁ ++ m₂)
  | [], [], _, _, .nil, h₂ => h₂
  | _ :: _, _ :: _, _, _, .cons ha h₁, h₂ => .cons ha (forall₂_append h₁ h₂)

/-- Pointwise `List.Forall₂` characterization of `OpSmallStep`: for every nonempty goal list
`S ≠ []`, `OpSmallStep ops S S'` holds if and only if `S'` is the flattening of a list `Ls` of
subgoal lists obtained elementwise by applying operators from `ops` to the goals of `S`. -/
theorem opSmallStep_iff_exists_forall₂ {ops : Act → ListRedOp Goals} {S S' : List Goals}
    (hS : S ≠ []) :
    OpSmallStep ops S S' ↔
      ∃ Ls : List (List Goals),
        S' = Ls.flatten ∧ List.Forall₂ (fun G L ↦ ∃ ρ, ops ρ G = some L) S Ls := by
  constructor
  · intro hstep
    induction hstep with
    | @single ρ G L hρ =>
      exact ⟨[L], List.flatten_singleton.symm, List.Forall₂.cons ⟨ρ, hρ⟩ List.Forall₂.nil⟩
    | @append S₁ _ S₂ _ h₁ h₂ ih₁ ih₂ =>
      obtain ⟨Ls₁, hL₁, hF₁⟩ := ih₁ h₁.ne_nil
      obtain ⟨Ls₂, hL₂, hF₂⟩ := ih₂ h₂.ne_nil
      refine ⟨Ls₁ ++ Ls₂, ?_, forall₂_append hF₁ hF₂⟩
      rw [List.flatten_append, hL₁, hL₂]
  · rintro ⟨Ls, rfl, hF⟩
    induction hF with
    | nil => exact False.elim (hS rfl)
    | @cons G L Srest Lsrest hG hrest ih =>
      rcases hG with ⟨ρ, hρ⟩
      cases Srest with
      | nil =>
        cases hrest
        simpa using OpSmallStep.single hρ
      | cons G' S'' =>
        have hstep1 : OpSmallStep ops [G] L := OpSmallStep.single hρ
        have hstep2 : OpSmallStep ops (G' :: S'') Lsrest.flatten :=
          ih (List.cons_ne_nil G' S'')
        simpa using OpSmallStep.append hstep1 hstep2

private theorem forall₂_append_left_iff {α : Type u} {β : Type w} {R : α → β → Prop} :
    ∀ {l₁ l₂ : List α} {m : List β},
      List.Forall₂ R (l₁ ++ l₂) m ↔
        ∃ m₁ m₂, m = m₁ ++ m₂ ∧ List.Forall₂ R l₁ m₁ ∧ List.Forall₂ R l₂ m₂
  | [], l₂, m => by
    constructor
    · intro h
      exact ⟨[], m, rfl, .nil, h⟩
    · rintro ⟨m₁, m₂, rfl, hm₁, hm₂⟩
      cases hm₁
      exact hm₂
  | a :: l₁, l₂, m => by
    constructor
    · intro h
      cases h with
      | cons ha hrest =>
        obtain ⟨m₁, m₂, rfl, hm₁, hm₂⟩ := (forall₂_append_left_iff (l₁ := l₁)).mp hrest
        exact ⟨_ :: m₁, m₂, rfl, .cons ha hm₁, hm₂⟩
    · rintro ⟨m₁, m₂, rfl, hm₁, hm₂⟩
      cases hm₁ with
      | cons ha hrest =>
        exact .cons ha ((forall₂_append_left_iff (l₁ := l₁)).mpr ⟨_, m₂, rfl, hrest, hm₂⟩)

/-- Concatenation inversion for `OpSmallStep` when both components are nonempty: `S₁ ++ S₂` steps
to `S'` if and only if `S'` splits as `S₁' ++ S₂'` with `S₁` stepping to `S₁'` and `S₂` stepping
to `S₂'`. -/
theorem opSmallStep_append_of_nonempty {ops : Act → ListRedOp Goals}
    {S₁ S₂ S' : List Goals} (h₁ : S₁ ≠ []) (h₂ : S₂ ≠ []) :
    OpSmallStep ops (S₁ ++ S₂) S' ↔
      ∃ S₁' S₂', S' = S₁' ++ S₂' ∧ OpSmallStep ops S₁ S₁' ∧ OpSmallStep ops S₂ S₂' := by
  have hne : S₁ ++ S₂ ≠ [] := fun h ↦ h₁ (List.append_eq_nil_iff.mp h).1
  rw [opSmallStep_iff_exists_forall₂ hne]
  constructor
  · rintro ⟨Ls, rfl, hF⟩
    obtain ⟨Ls₁, Ls₂, rfl, hF₁, hF₂⟩ := (forall₂_append_left_iff).mp hF
    refine ⟨Ls₁.flatten, Ls₂.flatten, List.flatten_append, ?_, ?_⟩
    · exact (opSmallStep_iff_exists_forall₂ h₁).mpr ⟨Ls₁, rfl, hF₁⟩
    · exact (opSmallStep_iff_exists_forall₂ h₂).mpr ⟨Ls₂, rfl, hF₂⟩
  · rintro ⟨S₁', S₂', rfl, hs₁, hs₂⟩
    obtain ⟨Ls₁, rfl, hF₁⟩ := (opSmallStep_iff_exists_forall₂ h₁).mp hs₁
    obtain ⟨Ls₂, rfl, hF₂⟩ := (opSmallStep_iff_exists_forall₂ h₂).mp hs₂
    exact ⟨Ls₁ ++ Ls₂, List.flatten_append.symm, forall₂_append hF₁ hF₂⟩

/-- Large-step operational semantics of reduction: the reflexive-transitive closure of
`OpSmallStep ops`. -/
@[expose]
def OpLargeStep (ops : Act → ListRedOp Goals) : List Goals → List Goals → Prop :=
  Relation.ReflTransGen (OpSmallStep ops)

/-- Definitional expansion of `OpLargeStep`. -/
lemma opLargeStep_def (ops : Act → ListRedOp Goals) :
    OpLargeStep ops = Relation.ReflTransGen (OpSmallStep ops) := rfl

/-- Characterization of `OpLargeStep` as `Relation.ReflTransGen (OpSmallStep ops)`. -/
@[grind =]
theorem opLargeStep_iff {ops : Act → ListRedOp Goals} {S S' : List Goals} :
    OpLargeStep ops S S' ↔ Relation.ReflTransGen (OpSmallStep ops) S S' := Iff.rfl

/-- Reflexivity of `OpLargeStep`. -/
@[simp]
theorem OpLargeStep.refl (ops : Act → ListRedOp Goals) (S : List Goals) :
    OpLargeStep ops S S :=
  Relation.ReflTransGen.refl

/-- A single `OpSmallStep` yields an `OpLargeStep` derivation. -/
theorem OpLargeStep.single {ops : Act → ListRedOp Goals} {S S' : List Goals}
    (h : OpSmallStep ops S S') : OpLargeStep ops S S' :=
  Relation.ReflTransGen.single h

/-- Prepending an `OpSmallStep` to an `OpLargeStep` derivation. -/
theorem OpLargeStep.head {ops : Act → ListRedOp Goals} {S₁ S₂ S₃ : List Goals}
    (h₁₂ : OpSmallStep ops S₁ S₂) (h₂₃ : OpLargeStep ops S₂ S₃) :
    OpLargeStep ops S₁ S₃ :=
  Relation.ReflTransGen.head h₁₂ h₂₃

/-- Transitivity of `OpLargeStep`. -/
theorem OpLargeStep.trans {ops : Act → ListRedOp Goals} {S₁ S₂ S₃ : List Goals}
    (h₁₂ : OpLargeStep ops S₁ S₂) (h₂₃ : OpLargeStep ops S₂ S₃) :
    OpLargeStep ops S₁ S₃ :=
  Relation.ReflTransGen.trans h₁₂ h₂₃

/-- Monotonicity of `OpLargeStep` under pointwise inclusion of operator families. -/
theorem OpLargeStep.mono {Act₂ : Type w} {ops₁ : Act → ListRedOp Goals}
    {ops₂ : Act₂ → ListRedOp Goals}
    (h : ∀ a G L, ops₁ a G = some L → ∃ b, ops₂ b G = some L)
    {S S' : List Goals} (hstep : OpLargeStep ops₁ S S') : OpLargeStep ops₂ S S' := by
  induction hstep with
  | refl => exact OpLargeStep.refl _ _
  | tail _ hs ih => exact ih.trans (OpLargeStep.single (hs.mono h))

/-- Two operator families with identical single-goal reduction relations induce identical
`OpLargeStep` relations. -/
theorem opLargeStep_iff_of_range_eq {Act₂ : Type w} {ops₁ : Act → ListRedOp Goals}
    {ops₂ : Act₂ → ListRedOp Goals}
    (h : ∀ G L, (∃ a, ops₁ a G = some L) ↔ (∃ b, ops₂ b G = some L))
    {S S' : List Goals} : OpLargeStep ops₁ S S' ↔ OpLargeStep ops₂ S S' :=
  ⟨OpLargeStep.mono (fun a G L ha ↦ (h G L).mp ⟨a, ha⟩),
    OpLargeStep.mono (fun b G L hb ↦ (h G L).mpr ⟨b, hb⟩)⟩

/-- Operational soundness of `ops` relative to `Valid`: every goal `G` whose singleton state `[G]`
terminates at `[]` in `OpLargeStep ops` is valid. -/
@[expose]
def IsOpSound (ops : Act → ListRedOp Goals) (Valid : Goals → Prop) : Prop :=
  ∀ G : Goals, OpLargeStep ops [G] [] → Valid G

/-- Definitional expansion of `IsOpSound`. -/
lemma isOpSound_def (ops : Act → ListRedOp Goals) (Valid : Goals → Prop) :
    IsOpSound ops Valid = (∀ G : Goals, OpLargeStep ops [G] [] → Valid G) := rfl

/-- Characterization of `IsOpSound`. -/
@[simp, grind =]
theorem isOpSound_iff {ops : Act → ListRedOp Goals} {Valid : Goals → Prop} :
    IsOpSound ops Valid ↔ ∀ G : Goals, OpLargeStep ops [G] [] → Valid G := Iff.rfl

/-- Operational completeness of `ops` relative to `Valid`: every valid goal `G` admits a
large-step reduction `OpLargeStep ops [G] []`. -/
@[expose]
def IsOpComplete (ops : Act → ListRedOp Goals) (Valid : Goals → Prop) : Prop :=
  ∀ G : Goals, Valid G → OpLargeStep ops [G] []

/-- Definitional expansion of `IsOpComplete`. -/
lemma isOpComplete_def (ops : Act → ListRedOp Goals) (Valid : Goals → Prop) :
    IsOpComplete ops Valid = (∀ G : Goals, Valid G → OpLargeStep ops [G] []) := rfl

/-- Characterization of `IsOpComplete`. -/
@[simp, grind =]
theorem isOpComplete_iff {ops : Act → ListRedOp Goals} {Valid : Goals → Prop} :
    IsOpComplete ops Valid ↔ ∀ G : Goals, Valid G → OpLargeStep ops [G] [] := Iff.rfl

end OperationalSemantics

/-! ### Turi–Plotkin Bialgebra Model -/

section BialgebraModel

open scoped _root_.CategoryTheory

variable {Goals : Type u}

/-- One-step destructor induced by a finite set `R` of list-valued reduction operators: collects
all subgoal lists `L` reachable from `G` via some `ρ ∈ R`. -/
@[expose]
noncomputable def opDestructor (R : Finset (ListRedOp Goals)) (G : Goals) :
    Finset (List Goals) :=
  @Finset.biUnion (ListRedOp Goals) (List Goals) (Classical.decEq _) R
    (fun ρ ↦ match ρ G with
      | none => ∅
      | some L => {L})

/-- Definitional expansion of `opDestructor`. -/
lemma opDestructor_def (R : Finset (ListRedOp Goals)) (G : Goals) :
    opDestructor R G = @Finset.biUnion (ListRedOp Goals) (List Goals) (Classical.decEq _) R
      (fun ρ ↦ match ρ G with | none => ∅ | some L => {L}) := rfl

/-- Membership characterization for `opDestructor R G`. -/
@[simp, grind =]
theorem mem_opDestructor_iff {R : Finset (ListRedOp Goals)} {G : Goals} {L : List Goals} :
    L ∈ opDestructor R G ↔ ∃ ρ ∈ R, ρ G = some L := by
  classical
  simp only [opDestructor_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨ρ, hρ, hmem⟩
    cases hρG : ρ G with
    | none =>
      rw [hρG] at hmem
      exact False.elim (Finset.notMem_empty _ hmem)
    | some L' =>
      rw [hρG] at hmem
      rw [Finset.mem_singleton.mp hmem]
      exact ⟨ρ, hρ, hρG⟩
  · rintro ⟨ρ, hρ, hρG⟩
    refine ⟨ρ, hρ, ?_⟩
    rw [hρG]
    exact Finset.mem_singleton_self L

/-- Turi–Plotkin free bialgebra associated to a finite set `R : Finset (ListRedOp Goals)` over
`CategoryTheory.listFinsetDistributiveLaw`, with carrier `List Goals`, concatenation algebra
`List.flatten`, and branching coalgebra induced by `opDestructor R`. -/
@[expose]
noncomputable def opBialgebra (R : Finset (ListRedOp Goals)) :
    CategoryTheory.Bialgebra
      CategoryTheory.listFinsetDistributiveLaw.{u}.toFunctorDistributiveLaw :=
  CategoryTheory.listFinsetFreeBialgebra (opDestructor R)

/-- Definitional expansion of `opBialgebra`. -/
lemma opBialgebra_def (R : Finset (ListRedOp Goals)) :
    opBialgebra R = CategoryTheory.listFinsetFreeBialgebra (opDestructor R) := rfl

/-- Carrier of `opBialgebra R` is `List Goals`. -/
@[simp, grind =]
lemma opBialgebra_X (R : Finset (ListRedOp Goals)) :
    (opBialgebra R).X = List Goals :=
  CategoryTheory.listFinsetFreeBialgebra_X (opDestructor R)

/-- Algebra map of `opBialgebra R` is `List.flatten`. -/
@[simp, grind =]
lemma opBialgebra_alg_apply (R : Finset (ListRedOp Goals)) (L : List (List Goals)) :
    (dsimp% (opBialgebra R).alg L) = L.flatten :=
  CategoryTheory.listFinsetFreeBialgebra_alg_apply (opDestructor R) L

/-- Coalgebra map of `opBialgebra R` is `CategoryTheory.listFinsetFreeCoalg (opDestructor R)`. -/
@[simp, grind =]
lemma opBialgebra_coalg_apply (R : Finset (ListRedOp Goals)) (S : List Goals) :
    (dsimp% (opBialgebra R).coalg S : Finset (List Goals)) =
      CategoryTheory.listFinsetFreeCoalg (opDestructor R) S :=
  CategoryTheory.listFinsetFreeBialgebra_coalg_apply (opDestructor R) S

/-- Empty-state behavior of `(opBialgebra R).coalg`: the bialgebra pentagon forces `[] ↦ {[]}`. -/
theorem mem_opBialgebra_coalg_nil_iff (R : Finset (ListRedOp Goals)) (S' : List Goals) :
    S' ∈ (dsimp% (opBialgebra R).coalg [] : Finset (List Goals)) ↔ S' = [] := by
  change S' ∈ (dsimp% (CategoryTheory.listFinsetFreeBialgebra (opDestructor R)).coalg [] :
    Finset (List Goals)) ↔ S' = []
  exact CategoryTheory.mem_listFinsetFreeBialgebra_coalg_nil_iff (opDestructor R) S'

/-- For every nonempty state `S ≠ []`, the coalgebra map `(opBialgebra R).coalg S` coincides
exactly with the one-step successors of `S` under `OpSmallStep (Subtype.val : R → ListRedOp Goals)`.
-/
theorem mem_opBialgebra_coalg_iff_opSmallStep (R : Finset (ListRedOp Goals))
    {S S' : List Goals} (hS : S ≠ []) :
    S' ∈ (dsimp% (opBialgebra R).coalg S : Finset (List Goals)) ↔
      OpSmallStep (Subtype.val : R → ListRedOp Goals) S S' := by
  have h1 : S' ∈ (dsimp% (opBialgebra R).coalg S : Finset (List Goals)) ↔
      ∃ L : List (List Goals),
        List.Forall₂ (fun w g ↦ w ∈ opDestructor R g) L S ∧ L.flatten = S' :=
    CategoryTheory.mem_listFinsetFreeBialgebra_coalg_iff (opDestructor R) S S'
  have h2 : OpSmallStep (Subtype.val : R → ListRedOp Goals) S S' ↔
      ∃ Ls : List (List Goals),
        S' = Ls.flatten ∧
          List.Forall₂ (fun G L ↦ ∃ ρ : R, (Subtype.val : R → ListRedOp Goals) ρ G = some L)
            S Ls :=
    opSmallStep_iff_exists_forall₂ hS
  have hrel : ∀ g w, w ∈ opDestructor R g ↔
      ∃ ρ : R, (Subtype.val : R → ListRedOp Goals) ρ g = some w := by
    intro g w
    rw [mem_opDestructor_iff]
    exact ⟨fun ⟨ρ, hρ, h⟩ ↦ ⟨⟨ρ, hρ⟩, h⟩, fun ⟨ρ, h⟩ ↦ ⟨ρ.1, ρ.2, h⟩⟩
  refine h1.trans (Iff.trans ?_ h2.symm)
  constructor
  · rintro ⟨L, hL, rfl⟩
    refine ⟨L, rfl, ?_⟩
    exact (List.Forall₂.flip hL).imp (fun {g w} hgw ↦ (hrel g w).mp hgw)
  · rintro ⟨Ls, rfl, hLs⟩
    refine ⟨Ls, ?_, rfl⟩
    exact (List.Forall₂.flip hLs).imp (fun {w g} hwg ↦ (hrel g w).mpr hwg)

/-- The pentagonal bialgebra law for `opBialgebra R`. -/
theorem opBialgebra_pentagon (R : Finset (ListRedOp Goals)) :
    (opBialgebra R).alg ≫ (opBialgebra R).coalg =
      CategoryTheory.listMonad.map (opBialgebra R).coalg ≫
        CategoryTheory.listFinsetDistributiveLaw.app (opBialgebra R).X ≫
        CategoryTheory.finsetFunctor.map (opBialgebra R).alg :=
  (opBialgebra R).pentagon

/-- Naive coalgebra map sending `[] ↦ ∅` and nonempty states `S ↦ (opBialgebra R).coalg S`,
modeling the direct one-step rule set `{S' | OpSmallStep ... S S'}` on all states. -/
@[expose]
noncomputable def naiveOpCoalg (R : Finset (ListRedOp Goals)) :
    List Goals → Finset (List Goals)
  | [] => ∅
  | G :: S => (dsimp% (opBialgebra R).coalg (G :: S) : Finset (List Goals))

/-- Value of `naiveOpCoalg R` on the empty state `[]`. -/
@[simp, grind =]
theorem naiveOpCoalg_nil (R : Finset (ListRedOp Goals)) : naiveOpCoalg R [] = ∅ := rfl

/-- Value of `naiveOpCoalg R` on a nonempty state `G :: S`. -/
theorem naiveOpCoalg_cons (R : Finset (ListRedOp Goals)) (G : Goals) (S : List Goals) :
    naiveOpCoalg R (G :: S) = (dsimp% (opBialgebra R).coalg (G :: S) : Finset (List Goals)) := rfl

/-- `naiveOpCoalg R` characterizes `OpSmallStep (Subtype.val : R → ListRedOp Goals)` on every
state `S` (both empty and nonempty). -/
theorem mem_naiveOpCoalg_iff_opSmallStep (R : Finset (ListRedOp Goals)) (S S' : List Goals) :
    S' ∈ naiveOpCoalg R S ↔ OpSmallStep (Subtype.val : R → ListRedOp Goals) S S' := by
  cases S with
  | nil => simp
  | cons G S =>
    rw [naiveOpCoalg_cons]
    exact mem_opBialgebra_coalg_iff_opSmallStep R (List.cons_ne_nil G S)

/-- General empty-state counterexample: for every goal type `Goals` and operator set `R`,
`naiveOpCoalg R` violates the pentagonal bialgebra law at `[] : List (List Goals)` because
`naiveOpCoalg R ([].flatten) = ∅` while the distributive-law composite evaluates to `{[]}`. -/
theorem not_pentagon_naiveOpCoalg (R : Finset (ListRedOp Goals)) :
    let X := List Goals
    let alg : CategoryTheory.listFunctor.{u}.obj X ⟶ X := TypeCat.ofHom List.flatten
    let coalg : X ⟶ CategoryTheory.finsetFunctor.{u}.obj X := TypeCat.ofHom (naiveOpCoalg R)
    naiveOpCoalg R ([] : List X).flatten = ∅ ∧
      (dsimp% (CategoryTheory.listFunctor.map coalg ≫
          CategoryTheory.listFinsetDistributiveLaw.app X ≫
          CategoryTheory.finsetFunctor.map alg) ([] : List X) : Finset X) = {[]} ∧
      alg ≫ coalg ≠
        CategoryTheory.listFunctor.map coalg ≫
          CategoryTheory.listFinsetDistributiveLaw.app X ≫
          CategoryTheory.finsetFunctor.map alg := by
  intro X alg coalg
  have hlhs : naiveOpCoalg R ([] : List X).flatten = ∅ := rfl
  have hrhs : (dsimp% (CategoryTheory.listFunctor.map coalg ≫
      CategoryTheory.listFinsetDistributiveLaw.app X ≫
      CategoryTheory.finsetFunctor.map alg) ([] : List X) : Finset X) = {[]} := by
    have h1 : (dsimp% CategoryTheory.listFunctor.map coalg ([] : List X)) =
        ([] : List (Finset X)) :=
      (CategoryTheory.listFunctor_map_apply coalg ([] : List X)).trans List.map_nil
    have h2 : (dsimp% CategoryTheory.listFinsetDistributiveLaw.app X ([] : List (Finset X))) =
        ({[]} : Finset (List X)) :=
      (CategoryTheory.listFinsetDistributiveLaw_app_apply X ([] : List (Finset X))).trans
        (CategoryTheory.listFinsetDist_nil X)
    have h3 : (dsimp% CategoryTheory.finsetFunctor.map alg ({[]} : Finset (List X)) :
        Finset X) = {[]} := by
      refine Finset.ext fun l ↦ ?_
      have hmem := CategoryTheory.mem_finsetFunctor_map_iff alg ({[]} : Finset (List X)) l
      refine hmem.trans ?_
      exact ⟨fun ⟨_, hx, hxl⟩ ↦ Finset.mem_singleton.mpr (Finset.mem_singleton.mp hx ▸ hxl).symm,
        fun hl ↦ ⟨[], Finset.mem_singleton_self _, (Finset.mem_singleton.mp hl).symm⟩⟩
    calc (dsimp% (CategoryTheory.listFunctor.map coalg ≫
          CategoryTheory.listFinsetDistributiveLaw.app X ≫
          CategoryTheory.finsetFunctor.map alg) ([] : List X) : Finset X)
        = (dsimp% CategoryTheory.finsetFunctor.map alg
            (dsimp% CategoryTheory.listFinsetDistributiveLaw.app X
              (dsimp% CategoryTheory.listFunctor.map coalg ([] : List X))) : Finset X) := rfl
      _ = (dsimp% CategoryTheory.finsetFunctor.map alg
            (dsimp% CategoryTheory.listFinsetDistributiveLaw.app X ([] : List (Finset X))) :
            Finset X) :=
          congrArg (fun y ↦ (dsimp% CategoryTheory.finsetFunctor.map alg
            (dsimp% CategoryTheory.listFinsetDistributiveLaw.app X y) : Finset X)) h1
      _ = (dsimp% CategoryTheory.finsetFunctor.map alg ({[]} : Finset (List X)) : Finset X) :=
          congrArg (fun z ↦ (dsimp% CategoryTheory.finsetFunctor.map alg z : Finset X)) h2
      _ = {[]} := h3
  refine ⟨hlhs, hrhs, fun hpent ↦ ?_⟩
  have h0 := congrArg (fun f ↦ f ([] : List X)) hpent
  have h0' : naiveOpCoalg R ([] : List X).flatten =
      (dsimp% (CategoryTheory.listFunctor.map coalg ≫
        CategoryTheory.listFinsetDistributiveLaw.app X ≫
        CategoryTheory.finsetFunctor.map alg) ([] : List X) : Finset X) := h0
  rw [hlhs, hrhs] at h0'
  exact Finset.empty_ne_singleton [] h0'

end BialgebraModel

/-! ### Process Algebra of Reduction Patterns -/

section ProcessAlgebra

/-- Process-algebra actions over an atomic label type `Act`: atomic reductions `atom`, sequential
composition `seq` (`;`), nondeterministic choice `choice` (`+`), and Kleene iteration `star`
(`*`). -/
inductive RedAction (Act : Type v) : Type v
  /-- Atomic reduction action `ρ ∈ Act`. -/
  | atom (a : Act) : RedAction Act
  /-- Sequential composition `a ; b`. -/
  | seq (a b : RedAction Act) : RedAction Act
  /-- Nondeterministic choice `a + b`. -/
  | choice (a b : RedAction Act) : RedAction Act
  /-- Kleene iteration `a*` (zero or more applications of `a`). -/
  | star (a : RedAction Act) : RedAction Act
  deriving DecidableEq

/-- `RedAction Act` is inhabited whenever `Act` is inhabited. -/
instance {Act : Type v} [Inhabited Act] : Inhabited (RedAction Act) := ⟨.atom default⟩

variable {Goals : Type u} {Act : Type v}

/-- Operational semantics for compound reduction patterns `RedAction Act` relative to
`ops : Act → ListRedOp Goals`. -/
inductive ActionStep (ops : Act → ListRedOp Goals) :
    RedAction Act → List Goals → List Goals → Prop
  /-- Atomic step: parallel small-step reduction using solely the operator `ops ρ`. -/
  | atom {ρ : Act} {S S' : List Goals} :
      OpSmallStep (fun _ : Unit ↦ ops ρ) S S' → ActionStep ops (.atom ρ) S S'
  /-- Sequential composition ($\uparrow_;$): execute `a` from `S` to `S'`, then `b` from `S'` to
  `S''`. -/
  | seq {a b : RedAction Act} {S S' S'' : List Goals} :
      ActionStep ops a S S' → ActionStep ops b S' S'' → ActionStep ops (.seq a b) S S''
  /-- Left choice ($\uparrow_+^1$): execute `a` from `S` to `S'`. -/
  | choiceLeft {a b : RedAction Act} {S S' : List Goals} :
      ActionStep ops a S S' → ActionStep ops (.choice a b) S S'
  /-- Right choice ($\uparrow_+^2$): execute `b` from `S` to `S'`. -/
  | choiceRight {a b : RedAction Act} {S S' : List Goals} :
      ActionStep ops b S S' → ActionStep ops (.choice a b) S S'
  /-- Iteration step ($\uparrow_*^1$): execute `a` once from `S` to `S'`, then `a*` from `S'` to
  `S''`. -/
  | starStep {a : RedAction Act} {S S' S'' : List Goals} :
      ActionStep ops a S S' → ActionStep ops (.star a) S' S'' → ActionStep ops (.star a) S S''
  /-- Iteration base ($\uparrow_*^2$): zero iterations leave `S` unchanged. -/
  | starRefl {a : RedAction Act} {S : List Goals} :
      ActionStep ops (.star a) S S

/-- Characterization of `ActionStep` on atomic actions `.atom ρ`. -/
@[simp, grind =]
theorem actionStep_atom_iff {ops : Act → ListRedOp Goals} {ρ : Act} {S S' : List Goals} :
    ActionStep ops (.atom ρ) S S' ↔ OpSmallStep (fun _ : Unit ↦ ops ρ) S S' := by
  constructor
  · intro h
    cases h with
    | atom hs => exact hs
  · exact ActionStep.atom

/-- Characterization of `ActionStep` on sequential compositions `.seq a b`. -/
@[simp, grind =]
theorem actionStep_seq_iff {ops : Act → ListRedOp Goals} {a b : RedAction Act}
    {S S'' : List Goals} :
    ActionStep ops (.seq a b) S S'' ↔
      ∃ S' : List Goals, ActionStep ops a S S' ∧ ActionStep ops b S' S'' := by
  constructor
  · intro h
    cases h with
    | seq ha hb => exact ⟨_, ha, hb⟩
  · rintro ⟨S', ha, hb⟩
    exact ActionStep.seq ha hb

/-- Characterization of `ActionStep` on nondeterministic choices `.choice a b`. -/
@[simp, grind =]
theorem actionStep_choice_iff {ops : Act → ListRedOp Goals} {a b : RedAction Act}
    {S S' : List Goals} :
    ActionStep ops (.choice a b) S S' ↔ ActionStep ops a S S' ∨ ActionStep ops b S S' := by
  constructor
  · intro h
    cases h with
    | choiceLeft ha => exact Or.inl ha
    | choiceRight hb => exact Or.inr hb
  · rintro (ha | hb)
    · exact ActionStep.choiceLeft ha
    · exact ActionStep.choiceRight hb

private theorem actionStep_star_to_reflTransGen {ops : Act → ListRedOp Goals}
    {c : RedAction Act} {S S' : List Goals} (h : ActionStep ops c S S') :
    ∀ {a : RedAction Act}, c = .star a → Relation.ReflTransGen (ActionStep ops a) S S' := by
  induction h with
  | atom _ | seq _ _ | choiceLeft _ | choiceRight _ =>
    intro _ hc
    cases hc
  | starStep ha _ _ ih =>
    intro a hc
    cases hc
    exact Relation.ReflTransGen.head ha (ih rfl)
  | starRefl =>
    intro _ _
    exact Relation.ReflTransGen.refl

/-- Kleene star action steps coincide with the reflexive-transitive closure of single `a`-steps. -/
@[simp, grind =]
theorem actionStep_star_iff_reflTransGen {ops : Act → ListRedOp Goals} {a : RedAction Act}
    {S S' : List Goals} :
    ActionStep ops (.star a) S S' ↔ Relation.ReflTransGen (ActionStep ops a) S S' := by
  constructor
  · intro h
    exact actionStep_star_to_reflTransGen h rfl
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ActionStep.starRefl
    | head hstep _ ih => exact ActionStep.starStep hstep ih

/-- Every compound process-algebra step `ActionStep ops a S S'` induces a large-step operational
reduction `OpLargeStep ops S S'`. -/
theorem actionStep_to_opLargeStep {ops : Act → ListRedOp Goals} {a : RedAction Act}
    {S S' : List Goals} (h : ActionStep ops a S S') : OpLargeStep ops S S' := by
  induction h with
  | @atom ρ _ _ hstep =>
    exact OpLargeStep.single (hstep.mono (fun _ _ _ hρ ↦ ⟨ρ, hρ⟩))
  | seq _ _ ih₁ ih₂ =>
    exact ih₁.trans ih₂
  | choiceLeft _ ih =>
    exact ih
  | choiceRight _ ih =>
    exact ih
  | starStep _ _ ih₁ ih₂ =>
    exact ih₁.trans ih₂
  | starRefl =>
    exact OpLargeStep.refl ops _

end ProcessAlgebra

/-! ### Operational Soundness and Completeness -/

section OperationalSoundnessCompleteness

/-- Deductive system over `Goals` specified by a set of inference rules `(P, G)` deriving
conclusion `G` from an ordered list of premises `P`. -/
structure ListDeductiveSystem (Goals : Type u) : Type u where
  /-- Set of inference rules `(P, G)` deriving conclusion `G` from premise list `P`. -/
  rules : Set (List Goals × Goals)

/-- `L.HasRule P G` holds when `L` has an inference rule from premise list `P` to `G`. -/
@[expose]
def ListDeductiveSystem.HasRule {Goals : Type u} (L : ListDeductiveSystem Goals)
    (P : List Goals) (G : Goals) : Prop :=
  (P, G) ∈ L.rules

/-- Extensionality for `ListDeductiveSystem`: two list-based deductive systems with the same
inference rules are equal. -/
@[ext]
theorem ListDeductiveSystem.ext {Goals : Type u} {L₁ L₂ : ListDeductiveSystem Goals}
    (h : ∀ P G, L₁.HasRule P G ↔ L₂.HasRule P G) : L₁ = L₂ := by
  rcases L₁ with ⟨r₁⟩
  rcases L₂ with ⟨r₂⟩
  congr 1
  ext ⟨P, G⟩
  exact h P G

/-- Inductive provability of goals in a list-based deductive system `L`. -/
inductive ListDeductiveSystem.Provable {Goals : Type u} (L : ListDeductiveSystem Goals) :
    Goals → Prop
  /-- Deduction step from an inference rule `L.HasRule P G` whose premises are all provable. -/
  | step {P : List Goals} {G : Goals} :
      L.HasRule P G → (∀ G' ∈ P, L.Provable G') → L.Provable G

/-- Any zero-premise rule (`L.HasRule [] G`) makes `G` provable in `L`. -/
theorem ListDeductiveSystem.provable_of_nil_rule {Goals : Type u}
    {L : ListDeductiveSystem Goals} {G : Goals} (h : L.HasRule [] G) : L.Provable G :=
  .step h (fun _ hmem ↦ nomatch hmem)

/-- Depth-bounded inductive provability in `L`: `L.ProvableWithin n G` holds when `G` admits a
derivation in `L` of height at most `n` (with `0` unattainable and axioms having height `1`). -/
inductive ListDeductiveSystem.ProvableWithin {Goals : Type u} (L : ListDeductiveSystem Goals) :
    ℕ → Goals → Prop
  /-- Deduction step of height `n + 1` from `L.HasRule P G` whose premises have height `≤ n`. -/
  | step {n : ℕ} {P : List Goals} {G : Goals} :
      L.HasRule P G → (∀ G' ∈ P, L.ProvableWithin n G') → L.ProvableWithin (n + 1) G

/-- No goal is provable within depth `0`. -/
@[simp, grind =]
theorem ListDeductiveSystem.provableWithin_zero_iff {Goals : Type u}
    {L : ListDeductiveSystem Goals} {G : Goals} :
    L.ProvableWithin 0 G ↔ False :=
  ⟨(fun h ↦ by cases h), False.elim⟩

/-- Depth-bounded provability is upward closed under incrementing the bound. -/
theorem ListDeductiveSystem.ProvableWithin.succ {Goals : Type u}
    {L : ListDeductiveSystem Goals} {n : ℕ} {G : Goals}
    (h : L.ProvableWithin n G) : L.ProvableWithin (n + 1) G := by
  induction h with
  | step hrule _ ih => exact .step hrule ih

/-- Depth-bounded provability is monotone in the depth bound `n`. -/
theorem ListDeductiveSystem.ProvableWithin.mono {Goals : Type u}
    {L : ListDeductiveSystem Goals} {m n : ℕ} (hmn : m ≤ n) {G : Goals}
    (h : L.ProvableWithin m G) : L.ProvableWithin n G := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact ih.succ

private theorem provableWithin_list_bound {Goals : Type u} {L : ListDeductiveSystem Goals} :
    ∀ {P : List Goals}, (∀ G' ∈ P, ∃ n, L.ProvableWithin n G') →
      ∃ N : ℕ, ∀ G' ∈ P, L.ProvableWithin N G'
  | [], _ => ⟨0, fun _ hmem ↦ nomatch hmem⟩
  | G :: P, h => by
    obtain ⟨n₀, hn₀⟩ := h G List.mem_cons_self
    obtain ⟨N, hN⟩ := provableWithin_list_bound (fun x hx ↦ h x (List.mem_cons_of_mem G hx))
    refine ⟨max n₀ N, fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact hn₀.mono (Nat.le_max_left n₀ N)
    · exact (hN x hmem).mono (Nat.le_max_right n₀ N)

/-- Provability in `L` coincides with existence of a finite derivation depth bound. -/
theorem ListDeductiveSystem.provable_iff_exists_provableWithin {Goals : Type u}
    {L : ListDeductiveSystem Goals} {G : Goals} :
    L.Provable G ↔ ∃ n : ℕ, L.ProvableWithin n G := by
  constructor
  · intro hp
    induction hp with
    | @step P G hrule _ ih =>
      obtain ⟨N, hN⟩ := provableWithin_list_bound ih
      exact ⟨N + 1, .step hrule hN⟩
  · rintro ⟨n, hn⟩
    induction hn with
    | step hrule _ ih => exact .step hrule ih

/-- Soundness of a list-based deductive system `L` with respect to `Valid`. -/
@[expose]
def ListDeductiveSystem.IsSound {Goals : Type u} (L : ListDeductiveSystem Goals)
    (Valid : Goals → Prop) : Prop :=
  ∀ G : Goals, L.Provable G → Valid G

/-- Definitional expansion of `ListDeductiveSystem.IsSound`. -/
lemma ListDeductiveSystem.isSound_def {Goals : Type u} (L : ListDeductiveSystem Goals)
    (Valid : Goals → Prop) :
    L.IsSound Valid = (∀ G : Goals, L.Provable G → Valid G) := rfl

/-- Characterization of `ListDeductiveSystem.IsSound`. -/
@[simp, grind =]
theorem ListDeductiveSystem.isSound_iff {Goals : Type u} {L : ListDeductiveSystem Goals}
    {Valid : Goals → Prop} :
    L.IsSound Valid ↔ ∀ G : Goals, L.Provable G → Valid G := Iff.rfl

/-- Completeness of a list-based deductive system `L` with respect to `Valid`. -/
@[expose]
def ListDeductiveSystem.IsComplete {Goals : Type u} (L : ListDeductiveSystem Goals)
    (Valid : Goals → Prop) : Prop :=
  ∀ G : Goals, Valid G → L.Provable G

/-- Definitional expansion of `ListDeductiveSystem.IsComplete`. -/
lemma ListDeductiveSystem.isComplete_def {Goals : Type u} (L : ListDeductiveSystem Goals)
    (Valid : Goals → Prop) :
    L.IsComplete Valid = (∀ G : Goals, Valid G → L.Provable G) := rfl

/-- Characterization of `ListDeductiveSystem.IsComplete`. -/
@[simp, grind =]
theorem ListDeductiveSystem.isComplete_iff {Goals : Type u} {L : ListDeductiveSystem Goals}
    {Valid : Goals → Prop} :
    L.IsComplete Valid ↔ ∀ G : Goals, Valid G → L.Provable G := Iff.rfl

/-- Bridges a list-based deductive system `L` to a `Finset`-based `DeductiveSystem` by identifying
premise lists `Q` with finite premise sets `P` having the same elements. -/
@[expose]
def ListDeductiveSystem.toDeductiveSystem {Goals : Type u} (L : ListDeductiveSystem Goals) :
    DeductiveSystem Goals where
  rules := { p | ∃ Q : List Goals, (∀ x : Goals, x ∈ Q ↔ x ∈ p.1) ∧ L.HasRule Q p.2 }

/-- Definitional expansion of `(L.toDeductiveSystem).HasRule`. -/
lemma ListDeductiveSystem.toDeductiveSystem_hasRule_def {Goals : Type u}
    (L : ListDeductiveSystem Goals) (P : Finset Goals) (G : Goals) :
    L.toDeductiveSystem.HasRule P G =
      (∃ Q : List Goals, (∀ x : Goals, x ∈ Q ↔ x ∈ P) ∧ L.HasRule Q G) := rfl

/-- Characterization of `(L.toDeductiveSystem).HasRule`. -/
@[simp, grind =]
theorem ListDeductiveSystem.toDeductiveSystem_hasRule_iff {Goals : Type u}
    {L : ListDeductiveSystem Goals} {P : Finset Goals} {G : Goals} :
    L.toDeductiveSystem.HasRule P G ↔
      ∃ Q : List Goals, (∀ x : Goals, x ∈ Q ↔ x ∈ P) ∧ L.HasRule Q G := Iff.rfl

/-- Provability in `L.toDeductiveSystem` coincides with provability in `L`. -/
@[simp, grind =]
theorem ListDeductiveSystem.toDeductiveSystem_provable_iff {Goals : Type u}
    {L : ListDeductiveSystem Goals} {G : Goals} :
    L.toDeductiveSystem.Provable G ↔ L.Provable G := by
  constructor
  · intro hp
    induction hp with
    | @step P G hrule _ ih =>
      rcases (ListDeductiveSystem.toDeductiveSystem_hasRule_iff).mp hrule with ⟨Q, hQP, hQ⟩
      exact .step hQ (fun x hx ↦ ih x ((hQP x).mp hx))
  · intro hp
    induction hp with
    | @step Q G hQ _ ih =>
      classical
      refine .step ?_ (fun x hx ↦ ih x (List.mem_toFinset.mp hx))
      exact (ListDeductiveSystem.toDeductiveSystem_hasRule_iff).mpr
        ⟨Q, fun x ↦ List.mem_toFinset.symm, hQ⟩

/-- Soundness of `L.toDeductiveSystem` coincides with soundness of `L`. -/
@[grind =]
theorem ListDeductiveSystem.toDeductiveSystem_isSound_iff {Goals : Type u}
    {L : ListDeductiveSystem Goals} {Valid : Goals → Prop} :
    L.toDeductiveSystem.IsSound Valid ↔ L.IsSound Valid := by
  simp only [DeductiveSystem.isSound_iff, ListDeductiveSystem.isSound_iff,
    ListDeductiveSystem.toDeductiveSystem_provable_iff]

/-- Completeness of `L.toDeductiveSystem` coincides with completeness of `L`. -/
@[grind =]
theorem ListDeductiveSystem.toDeductiveSystem_isComplete_iff {Goals : Type u}
    {L : ListDeductiveSystem Goals} {Valid : Goals → Prop} :
    L.toDeductiveSystem.IsComplete Valid ↔ L.IsComplete Valid := by
  simp only [DeductiveSystem.isComplete_iff, ListDeductiveSystem.isComplete_iff,
    ListDeductiveSystem.toDeductiveSystem_provable_iff]

variable {Goals : Type u} {Act : Type v}

/-- Operational faithfulness of `ops : Act → ListRedOp Goals` for `L : ListDeductiveSystem Goals`:
every successful reduction `ops ρ G = some L'` corresponds to a rule `L.HasRule L' G`. -/
@[expose]
def IsOpFaithful (ops : Act → ListRedOp Goals) (L : ListDeductiveSystem Goals) : Prop :=
  ∀ ρ G L', ops ρ G = some L' → L.HasRule L' G

/-- Definitional expansion of `IsOpFaithful`. -/
lemma isOpFaithful_def (ops : Act → ListRedOp Goals) (L : ListDeductiveSystem Goals) :
    IsOpFaithful ops L = (∀ ρ G L', ops ρ G = some L' → L.HasRule L' G) := rfl

/-- Characterization of `IsOpFaithful`. -/
@[simp, grind =]
theorem isOpFaithful_iff {ops : Act → ListRedOp Goals} {L : ListDeductiveSystem Goals} :
    IsOpFaithful ops L ↔ ∀ ρ G L', ops ρ G = some L' → L.HasRule L' G := Iff.rfl

/-- Operational adequacy of `ops : Act → ListRedOp Goals` for `L : ListDeductiveSystem Goals`:
every rule `L.HasRule L' G` is realized by some `ρ : Act` with `ops ρ G = some L'`. -/
@[expose]
def IsOpAdequate (ops : Act → ListRedOp Goals) (L : ListDeductiveSystem Goals) : Prop :=
  ∀ G L', L.HasRule L' G → ∃ ρ, ops ρ G = some L'

/-- Definitional expansion of `IsOpAdequate`. -/
lemma isOpAdequate_def (ops : Act → ListRedOp Goals) (L : ListDeductiveSystem Goals) :
    IsOpAdequate ops L = (∀ G L', L.HasRule L' G → ∃ ρ, ops ρ G = some L') := rfl

/-- Characterization of `IsOpAdequate`. -/
@[simp, grind =]
theorem isOpAdequate_iff {ops : Act → ListRedOp Goals} {L : ListDeductiveSystem Goals} :
    IsOpAdequate ops L ↔ ∀ G L', L.HasRule L' G → ∃ ρ, ops ρ G = some L' := Iff.rfl

private theorem provable_of_opSmallStep {ops : Act → ListRedOp Goals}
    {L : ListDeductiveSystem Goals} (hops : IsOpFaithful ops L)
    {S S' : List Goals} (hstep : OpSmallStep ops S S') :
    (∀ G ∈ S', L.Provable G) → ∀ G ∈ S, L.Provable G := by
  induction hstep with
  | @single ρ G₀ L' hρ =>
    intro hL' G hG
    rw [List.mem_singleton.mp hG]
    exact .step (hops ρ G₀ L' hρ) hL'
  | @append S₁ S₁' S₂ S₂' _ _ ih₁ ih₂ =>
    intro hS' G hG
    rcases List.mem_append.mp hG with h1 | h2
    · exact ih₁ (fun x hx ↦ hS' x (List.mem_append_left S₂' hx)) G h1
    · exact ih₂ (fun x hx ↦ hS' x (List.mem_append_right S₁' hx)) G h2

/-- Under operational faithfulness, any goal in a state reaching `[]` via `OpLargeStep` is
provable in `L`. -/
theorem provable_of_opLargeStep_nil {ops : Act → ListRedOp Goals}
    {L : ListDeductiveSystem Goals} (hops : IsOpFaithful ops L)
    {S : List Goals} (hred : OpLargeStep ops S []) : ∀ G ∈ S, L.Provable G := by
  have haux : ∀ {S₁ S₂ : List Goals}, OpLargeStep ops S₁ S₂ →
      (∀ G ∈ S₂, L.Provable G) → ∀ G ∈ S₁, L.Provable G := by
    intro S₁ S₂ h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun hS₂ G hG ↦ hS₂ G hG
    | head hstep _ ih => exact fun hS₂ ↦ provable_of_opSmallStep hops hstep (ih hS₂)
  exact haux hred (fun _ hmem ↦ nomatch hmem)

/-- Operational soundness from faithfulness: if `L` is sound for `Valid` and `ops` is faithful for
`L`, then `ops` is operationally sound for `Valid`. -/
theorem opSound_of_isOpFaithful {ops : Act → ListRedOp Goals} {L : ListDeductiveSystem Goals}
    {Valid : Goals → Prop} (hL : L.IsSound Valid) (hops : IsOpFaithful ops L) :
    IsOpSound ops Valid := fun G hred ↦
  hL G (provable_of_opLargeStep_nil hops hred G List.mem_cons_self)

/-- Soundness of compound process-algebra actions under faithfulness: if `L` is sound for `Valid`
and `ops` is faithful for `L`, any goal `G` closed by `ActionStep ops a [G] []` is valid. -/
theorem actionStep_sound {ops : Act → ListRedOp Goals} {L : ListDeductiveSystem Goals}
    {Valid : Goals → Prop} (hL : L.IsSound Valid) (hops : IsOpFaithful ops L)
    {a : RedAction Act} {G : Goals} (hact : ActionStep ops a [G] []) : Valid G :=
  opSound_of_isOpFaithful hL hops G (actionStep_to_opLargeStep hact)

private theorem exists_forall₂_opStep_of_provableWithin {ops : Act → ListRedOp Goals}
    {L : ListDeductiveSystem Goals} (hops : IsOpAdequate ops L) (d : ℕ) :
    ∀ T : List Goals, (∀ g ∈ T, L.ProvableWithin (d + 1) g) →
      ∃ Ls : List (List Goals),
        List.Forall₂ (fun g P ↦ ∃ ρ, ops ρ g = some P) T Ls ∧
        ∀ g' ∈ Ls.flatten, L.ProvableWithin d g'
  | [], _ => ⟨[], .nil, fun _ hmem ↦ nomatch hmem⟩
  | g :: T, hT => by
    have hg : L.ProvableWithin (d + 1) g := hT g List.mem_cons_self
    cases hg with
    | @step _ P _ hrule hP =>
      obtain ⟨ρ, hρ⟩ := hops g P hrule
      obtain ⟨Ls', hF', hflat'⟩ :=
        exists_forall₂_opStep_of_provableWithin hops d T
          (fun x hx ↦ hT x (List.mem_cons_of_mem g hx))
      refine ⟨P :: Ls', .cons ⟨ρ, hρ⟩ hF', fun x hx ↦ ?_⟩
      rw [List.flatten_cons, List.mem_append] at hx
      rcases hx with hxP | hxLs'
      · exact hP x hxP
      · exact hflat' x hxLs'

/-- Synchronized depth induction: if every goal in `S` is provable in `L` within depth `d`, then
`S` reduces to `[]` in `OpLargeStep ops`. -/
theorem opLargeStep_empty_of_forall_provableWithin {ops : Act → ListRedOp Goals}
    {L : ListDeductiveSystem Goals} (hops : IsOpAdequate ops L) :
    ∀ (d : ℕ) (S : List Goals), (∀ G ∈ S, L.ProvableWithin d G) → OpLargeStep ops S []
  | 0, [], _ => OpLargeStep.refl ops []
  | 0, G :: _, hS => False.elim ((L.provableWithin_zero_iff).mp (hS G List.mem_cons_self))
  | _ + 1, [], _ => OpLargeStep.refl ops []
  | d + 1, G :: S, hS => by
    obtain ⟨Ls, hF, hflat⟩ := exists_forall₂_opStep_of_provableWithin hops d (G :: S) hS
    have hstep : OpSmallStep ops (G :: S) Ls.flatten :=
      (opSmallStep_iff_exists_forall₂ (List.cons_ne_nil G S)).mpr ⟨Ls, rfl, hF⟩
    exact OpLargeStep.head hstep
      (opLargeStep_empty_of_forall_provableWithin hops d Ls.flatten hflat)

/-- Operational completeness from adequacy: if `L` is complete for `Valid` and `ops` is adequate
for `L`, then `ops` is operationally complete for `Valid`. -/
theorem opComplete_of_isOpAdequate {ops : Act → ListRedOp Goals} {L : ListDeductiveSystem Goals}
    {Valid : Goals → Prop} (hL : L.IsComplete Valid) (hops : IsOpAdequate ops L) :
    IsOpComplete ops Valid := by
  intro G hvalid
  obtain ⟨d, hd⟩ := (L.provable_iff_exists_provableWithin).mp (hL G hvalid)
  exact opLargeStep_empty_of_forall_provableWithin hops d [G] (fun x hx ↦ by
    rw [List.mem_singleton.mp hx]
    exact hd)

end OperationalSoundnessCompleteness

/-! ### Concrete Examples, Erratum Counterexample, and Non-Vacuity -/

section ConcreteExamples

open scoped _root_.CategoryTheory

/-- List-valued left-implication reduction operator: selects the rightmost implication `a ⊃ b` in
`G.antecedent` and reduces `G` to `[G.antecedent ▷ a, (b :: G.antecedent) ▷ G.succedent]`. -/
@[expose]
def impLeftListOp {α : Type u} : ListRedOp (LJSequent α) :=
  fun G ↦
    match lastImp? G.antecedent with
    | none => none
    | some (a, b) => some [G.antecedent ▷ a, (b :: G.antecedent) ▷ G.succedent]

/-- Definitional expansion of `impLeftListOp`. -/
lemma impLeftListOp_def {α : Type u} (G : LJSequent α) :
    impLeftListOp G =
      match lastImp? G.antecedent with
      | none => none
      | some (a, b) => some [G.antecedent ▷ a, (b :: G.antecedent) ▷ G.succedent] := rfl

/-- Evaluation of `impLeftListOp` on `[a.imp b] ▷ χ`. -/
@[simp, grind =]
theorem impLeftListOp_singleton_imp {α : Type u} (a b χ : PropForm α) :
    impLeftListOp ([a.imp b] ▷ χ) = some [[a.imp b] ▷ a, [b, a.imp b] ▷ χ] := rfl

/-- Evaluation of `impLeftListOp` on `[φ, a.imp b] ▷ χ`. -/
@[simp, grind =]
theorem impLeftListOp_pair_imp {α : Type u} (φ a b χ : PropForm α) :
    impLeftListOp ([φ, a.imp b] ▷ χ) = some [[φ, a.imp b] ▷ a, [b, φ, a.imp b] ▷ χ] := rfl

/-- List-valued head-identity reduction operator: closes `(φ :: Γ) ▷ φ` to `[]`. -/
@[expose]
def axHeadListOp {α : Type u} [DecidableEq α] : ListRedOp (LJSequent α)
  | ⟨φ :: _, ψ⟩ => if φ = ψ then some [] else none
  | ⟨[], _⟩ => none

/-- Evaluation of `axHeadListOp` on a nonempty antecedent. -/
@[simp, grind =]
theorem axHeadListOp_cons {α : Type u} [DecidableEq α] (φ ψ : PropForm α)
    (Γ : List (PropForm α)) :
    axHeadListOp ((φ :: Γ) ▷ ψ) = if φ = ψ then some [] else none := rfl

/-- Evaluation of `axHeadListOp` on an empty antecedent. -/
@[simp, grind =]
theorem axHeadListOp_nil {α : Type u} [DecidableEq α] (ψ : PropForm α) :
    axHeadListOp ([] ▷ ψ) = none := rfl

/-- `impLeftListOp` and `axHeadListOp` are distinct list-valued reduction operators. -/
theorem impLeftListOp_ne_axHeadListOp {α : Type u} [DecidableEq α] :
    (impLeftListOp : ListRedOp (LJSequent α)) ≠ axHeadListOp := by
  intro h
  have hval := congrArg (fun ρ ↦ ρ ([PropForm.bot.imp .bot] ▷ .bot)) h
  simp only [impLeftListOp_singleton_imp, axHeadListOp_cons] at hval
  split_ifs at hval with heq
  · cases heq
  · simp at hval

/-- Finite set `{impLeftListOp, axHeadListOp}` of list-valued reduction operators on `LJSequent α`.
-/
@[expose]
def ljImpAxListOps {α : Type u} [DecidableEq α] : Finset (ListRedOp (LJSequent α)) :=
  Finset.cons impLeftListOp {axHeadListOp} (by
    rw [Finset.mem_singleton]
    exact impLeftListOp_ne_axHeadListOp)

/-- Definitional expansion of `ljImpAxListOps`. -/
lemma ljImpAxListOps_def {α : Type u} [DecidableEq α] :
    (ljImpAxListOps : Finset (ListRedOp (LJSequent α))) =
      Finset.cons impLeftListOp {axHeadListOp} (by
        rw [Finset.mem_singleton]
        exact impLeftListOp_ne_axHeadListOp) := rfl

/-- Membership characterization for `ljImpAxListOps`. -/
@[simp, grind =]
theorem mem_ljImpAxListOps_iff {α : Type u} [DecidableEq α] {ρ : ListRedOp (LJSequent α)} :
    ρ ∈ (ljImpAxListOps : Finset (ListRedOp (LJSequent α))) ↔
      ρ = impLeftListOp ∨ ρ = axHeadListOp := by
  simp [ljImpAxListOps]

/-- Indexed `Fin 2` action family assigning `0 ↦ impLeftListOp` and `1 ↦ axHeadListOp`. -/
@[expose]
def ljImpAxAct {α : Type u} [DecidableEq α] : Fin 2 → ListRedOp (LJSequent α)
  | 0 => impLeftListOp
  | 1 => axHeadListOp

/-- Evaluation of `ljImpAxAct` at action label `0`. -/
@[simp, grind =]
theorem ljImpAxAct_zero {α : Type u} [DecidableEq α] :
    (ljImpAxAct (α := α)) 0 = impLeftListOp := rfl

/-- Evaluation of `ljImpAxAct` at action label `1`. -/
@[simp, grind =]
theorem ljImpAxAct_one {α : Type u} [DecidableEq α] :
    (ljImpAxAct (α := α)) 1 = axHeadListOp := rfl

/-- `Subtype.val : ljImpAxListOps → ListRedOp (LJSequent α)` and `ljImpAxAct` generate the exact
same small-step operational semantics. -/
theorem opSmallStep_ljImpAxListOps_iff_ljImpAxAct {α : Type u} [DecidableEq α]
    {S S' : List (LJSequent α)} :
    OpSmallStep (Subtype.val : ljImpAxListOps (α := α) → ListRedOp (LJSequent α)) S S' ↔
      OpSmallStep (ljImpAxAct (α := α)) S S' := by
  refine opSmallStep_iff_of_range_eq (fun G L ↦ ?_)
  constructor
  · rintro ⟨⟨ρ, hρ⟩, h⟩
    rcases (mem_ljImpAxListOps_iff).mp hρ with rfl | rfl
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  · rintro ⟨⟨i, hi⟩, hstep⟩
    rcases i with _ | _ | k
    · exact ⟨⟨impLeftListOp, (mem_ljImpAxListOps_iff).mpr (Or.inl rfl)⟩, hstep⟩
    · exact ⟨⟨axHeadListOp, (mem_ljImpAxListOps_iff).mpr (Or.inr rfl)⟩, hstep⟩
    · omega

/-- First small-step transition of `ex:operational`: `[φ, φ ⊃ ψ ▷ ψ]` reduces via `impLeftListOp`
to `[[φ, φ ⊃ ψ] ▷ φ, [ψ, φ, φ ⊃ ψ] ▷ ψ]`. -/
theorem ex_operational_step1 {α : Type u} [DecidableEq α] (φ ψ : PropForm α) :
    OpSmallStep (ljImpAxAct (α := α)) [[φ, φ.imp ψ] ▷ ψ]
      [[φ, φ.imp ψ] ▷ φ, [ψ, φ, φ.imp ψ] ▷ ψ] :=
  OpSmallStep.single (ρ := (0 : Fin 2)) (impLeftListOp_pair_imp φ φ ψ ψ)

/-- Second small-step transition of `ex:operational`: the two-sequent state
`[[φ, φ ⊃ ψ] ▷ φ, [ψ, φ, φ ⊃ ψ] ▷ ψ]` reduces in parallel via `axHeadListOp` (`↑`) to `[]`. -/
theorem ex_operational_step2 {α : Type u} [DecidableEq α] (φ ψ : PropForm α) :
    OpSmallStep (ljImpAxAct (α := α)) [[φ, φ.imp ψ] ▷ φ, [ψ, φ, φ.imp ψ] ▷ ψ] [] :=
  OpSmallStep.append
    (S₁ := [[φ, φ.imp ψ] ▷ φ]) (S₁' := [])
    (S₂ := [[ψ, φ, φ.imp ψ] ▷ ψ]) (S₂' := [])
    (OpSmallStep.single (ρ := (1 : Fin 2)) (by simp))
    (OpSmallStep.single (ρ := (1 : Fin 2)) (by simp))

/-- Large-step operational witness: `[[φ, φ ⊃ ψ] ▷ ψ]` reduces to `[]` in `OpLargeStep`. -/
theorem ex_operational_largeStep {α : Type u} [DecidableEq α] (φ ψ : PropForm α) :
    OpLargeStep (ljImpAxAct (α := α)) [[φ, φ.imp ψ] ▷ ψ] [] :=
  OpLargeStep.head (ex_operational_step1 φ ψ) (OpLargeStep.single (ex_operational_step2 φ ψ))

/-- Process-algebra witness: the sequential pattern `(.atom 0).seq (.atom 1)` reduces
`[[φ, φ ⊃ ψ] ▷ ψ]` directly to `[]` in `ActionStep`. -/
theorem ex_operational_actionStep {α : Type u} [DecidableEq α] (φ ψ : PropForm α) :
    ActionStep (ljImpAxAct (α := α)) (.seq (.atom 0) (.atom 1)) [[φ, φ.imp ψ] ▷ ψ] [] := by
  refine ActionStep.seq
    (ActionStep.atom (OpSmallStep.single (ρ := ()) (impLeftListOp_pair_imp φ φ ψ ψ))) ?_
  refine ActionStep.atom ?_
  exact OpSmallStep.append
    (S₁ := [[φ, φ.imp ψ] ▷ φ]) (S₁' := [])
    (S₂ := [[ψ, φ, φ.imp ψ] ▷ ψ]) (S₂' := [])
    (OpSmallStep.single (ρ := ()) (by simp))
    (OpSmallStep.single (ρ := ()) (by simp))

/-- Process-algebra Kleene-star and choice witness: the pattern `(.star (.choice (.atom 0)
(.atom 1)))` reduces `[[φ, φ ⊃ ψ] ▷ ψ]` to `[]`. -/
theorem ex_operational_star_choice {α : Type u} [DecidableEq α] (φ ψ : PropForm α) :
    ActionStep (ljImpAxAct (α := α)) (.star (.choice (.atom 0) (.atom 1)))
      [[φ, φ.imp ψ] ▷ ψ] [] := by
  refine ActionStep.starStep (ActionStep.choiceLeft (ActionStep.atom
    (OpSmallStep.single (ρ := ()) (impLeftListOp_pair_imp φ φ ψ ψ)))) ?_
  refine ActionStep.starStep (ActionStep.choiceRight (ActionStep.atom ?_)) ActionStep.starRefl
  exact OpSmallStep.append
    (S₁ := [[φ, φ.imp ψ] ▷ φ]) (S₁' := [])
    (S₂ := [[ψ, φ, φ.imp ψ] ▷ ψ]) (S₂' := [])
    (OpSmallStep.single (ρ := ()) (by simp))
    (OpSmallStep.single (ρ := ()) (by simp))

/-- Concrete erratum counterexample on `LJSequent ℕ` with `R = ljImpAxListOps`: `naiveOpCoalg R`
violates the Turi–Plotkin pentagonal bialgebra law at `[] : List (List (LJSequent ℕ))` because
`naiveOpCoalg R ([].flatten) = ∅` whereas `(finsetFunctor.map List.flatten ∘ λ ∘ listFunctor.map
(naiveOpCoalg R)) [] = {[]}`. -/
theorem erratum_bialgebra_empty_counterexample :
    let X := List (LJSequent ℕ)
    let R : Finset (ListRedOp (LJSequent ℕ)) := ljImpAxListOps
    let alg : CategoryTheory.listFunctor.{0}.obj X ⟶ X := TypeCat.ofHom List.flatten
    let coalg : X ⟶ CategoryTheory.finsetFunctor.{0}.obj X := TypeCat.ofHom (naiveOpCoalg R)
    naiveOpCoalg R ([] : List X).flatten = ∅ ∧
      (dsimp% (CategoryTheory.listFunctor.map coalg ≫
          CategoryTheory.listFinsetDistributiveLaw.app X ≫
          CategoryTheory.finsetFunctor.map alg) ([] : List X) : Finset X) = {[]} ∧
      alg ≫ coalg ≠
        CategoryTheory.listFunctor.map coalg ≫
          CategoryTheory.listFinsetDistributiveLaw.app X ≫
          CategoryTheory.finsetFunctor.map alg :=
  not_pentagon_naiveOpCoalg (ljImpAxListOps (α := ℕ))

/-- List-based inference rules corresponding to `axHeadListOp` and `impLeftListOp`. -/
inductive LJImpAxListRule {α : Type u} : List (LJSequent α) → LJSequent α → Prop
  /-- Head identity axiom deriving `(φ :: Γ) ▷ φ` from `[]`. -/
  | axHead (φ : PropForm α) (Γ : List (PropForm α)) : LJImpAxListRule [] ((φ :: Γ) ▷ φ)
  /-- Left implication rule deriving `G` from `[G.antecedent ▷ a, (b :: G.antecedent) ▷
  G.succedent]` whenever `lastImp? G.antecedent = some (a, b)`. -/
  | impLeft (G : LJSequent α) (a b : PropForm α) :
      lastImp? G.antecedent = some (a, b) →
      LJImpAxListRule [G.antecedent ▷ a, (b :: G.antecedent) ▷ G.succedent] G

/-- List-based deductive system on `LJSequent α` whose rules are `LJImpAxListRule`. -/
@[expose]
def ljImpAxListCalculus (α : Type u) : ListDeductiveSystem (LJSequent α) :=
  ⟨{ p | LJImpAxListRule p.1 p.2 }⟩

/-- Definitional expansion of `(ljImpAxListCalculus α).HasRule`. -/
lemma ljImpAxListCalculus_hasRule_def {α : Type u} (P : List (LJSequent α)) (G : LJSequent α) :
    (ljImpAxListCalculus α).HasRule P G = LJImpAxListRule P G := rfl

/-- Characterization of `(ljImpAxListCalculus α).HasRule`. -/
@[simp, grind =]
theorem ljImpAxListCalculus_hasRule_iff {α : Type u} {P : List (LJSequent α)}
    {G : LJSequent α} :
    (ljImpAxListCalculus α).HasRule P G ↔ LJImpAxListRule P G := Iff.rfl

/-- Bridging `(ljImpAxListCalculus α).toDeductiveSystem` recovers `ljImpAxCalculus α` from
`Denotational`. -/
theorem ljImpAxListCalculus_toDeductiveSystem_eq (α : Type u) [DecidableEq α] :
    (ljImpAxListCalculus α).toDeductiveSystem = ljImpAxCalculus α := by
  ext P G
  rw [ListDeductiveSystem.toDeductiveSystem_hasRule_iff, ljImpAxCalculus_hasRule_iff]
  constructor
  · rintro ⟨Q, hQP, hrule⟩
    rw [ljImpAxListCalculus_hasRule_iff] at hrule
    cases hrule with
    | axHead φ Γ =>
      have hP : P = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun x hx ↦
        List.not_mem_nil ((hQP x).mpr hx))
      rw [hP]
      exact .axHead φ Γ
    | impLeft G a b hlast =>
      have hP : P = {G.antecedent ▷ a, (b :: G.antecedent) ▷ G.succedent} := by
        ext x
        rw [← hQP x, Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.mem_singleton]
      rw [hP]
      exact .impLeft G a b hlast
  · intro hrule
    cases hrule with
    | axHead φ Γ =>
      exact ⟨[], fun x ↦ by simp, .axHead φ Γ⟩
    | impLeft G a b hlast =>
      refine ⟨[G.antecedent ▷ a, (b :: G.antecedent) ▷ G.succedent], fun x ↦ ?_,
        .impLeft G a b hlast⟩
      simp

/-- `ljImpAxAct` is operationally faithful for `ljImpAxListCalculus α`. -/
theorem isOpFaithful_ljImpAxAct {α : Type u} [DecidableEq α] :
    IsOpFaithful (ljImpAxAct (α := α)) (ljImpAxListCalculus α) := by
  intro ⟨ρ, hρ⟩ G L' hGL'
  rcases ρ with _ | _ | k
  · have h0 : (⟨0, hρ⟩ : Fin 2) = 0 := rfl
    rw [h0, ljImpAxAct_zero, impLeftListOp_def] at hGL'
    cases hlast : lastImp? G.antecedent with
    | none => simp [hlast] at hGL'
    | some ab =>
      simp only [hlast, Option.some.injEq] at hGL'
      rw [← hGL', ljImpAxListCalculus_hasRule_iff]
      exact .impLeft G ab.1 ab.2 hlast
  · have h1 : (⟨1, hρ⟩ : Fin 2) = 1 := rfl
    rw [h1, ljImpAxAct_one] at hGL'
    rcases G with ⟨Γ, ψ⟩
    cases Γ with
    | nil => simp at hGL'
    | cons φ Γ' =>
      simp only [axHeadListOp_cons] at hGL'
      split_ifs at hGL' with heq
      · cases hGL'
        subst heq
        exact .axHead φ Γ'
  · omega

/-- `ljImpAxAct` is operationally adequate for `ljImpAxListCalculus α`. -/
theorem isOpAdequate_ljImpAxAct {α : Type u} [DecidableEq α] :
    IsOpAdequate (ljImpAxAct (α := α)) (ljImpAxListCalculus α) := by
  intro G L' hrule
  rw [ljImpAxListCalculus_hasRule_iff] at hrule
  cases hrule with
  | axHead φ Γ => exact ⟨1, by simp⟩
  | impLeft G a b hlast =>
    refine ⟨0, ?_⟩
    rw [ljImpAxAct_zero, impLeftListOp_def, hlast]

/-- Operational soundness of `ljImpAxAct` for `(ljImpAxListCalculus α).Provable`. -/
theorem isOpSound_ljImpAxAct {α : Type u} [DecidableEq α] :
    IsOpSound (ljImpAxAct (α := α)) (ljImpAxListCalculus α).Provable :=
  opSound_of_isOpFaithful (fun _ h ↦ h) isOpFaithful_ljImpAxAct

/-- Operational completeness of `ljImpAxAct` for `(ljImpAxListCalculus α).Provable`. -/
theorem isOpComplete_ljImpAxAct {α : Type u} [DecidableEq α] :
    IsOpComplete (ljImpAxAct (α := α)) (ljImpAxListCalculus α).Provable :=
  opComplete_of_isOpAdequate (fun _ h ↦ h) isOpAdequate_ljImpAxAct

/-- Operational soundness of `ljImpAxAct` relative to Gentzen's intuitionistic sequent calculus
$\mathfrak{LI}$ (`PropForm.LIProves`). -/
theorem isOpSound_ljImpAxListOps_liProves {α : Type u} [DecidableEq α] :
    IsOpSound (ljImpAxAct (α := α)) (fun G ↦ PropForm.LIProves G.antecedent [G.succedent]) := by
  intro G hred
  have hprov : (ljImpAxListCalculus α).Provable G := isOpSound_ljImpAxAct G hred
  have hprov' : (ljImpAxCalculus α).Provable G := by
    rw [← ljImpAxListCalculus_toDeductiveSystem_eq α]
    exact (ListDeductiveSystem.toDeductiveSystem_provable_iff).mpr hprov
  exact ljImpAxCalculus_provable_liProves hprov'

/-- Negative non-vacuity witness: `[PropForm.var 0] ▷ PropForm.var 1` is not provable in
`ljImpAxListCalculus ℕ` and does not reduce to `[]` under `ljImpAxAct`. -/
theorem not_opLargeStep_var0_var1 :
    ¬ (ljImpAxListCalculus ℕ).Provable ([.var 0] ▷ .var 1) ∧
      ¬ OpLargeStep (ljImpAxAct (α := ℕ)) [[.var 0] ▷ .var 1] [] := by
  have hnp : ¬ (ljImpAxListCalculus ℕ).Provable ([.var 0] ▷ .var 1) := by
    intro hp
    have hp' : (ljImpAxCalculus ℕ).Provable ([.var 0] ▷ .var 1) := by
      rw [← ljImpAxListCalculus_toDeductiveSystem_eq ℕ]
      exact (ListDeductiveSystem.toDeductiveSystem_provable_iff).mpr hp
    exact not_provable_var0_var1 hp'
  exact ⟨hnp, fun hred ↦ hnp (isOpSound_ljImpAxAct _ hred)⟩

/-- Negative operational witness: `impLeftListOp` alone can never reduce a nonempty goal list `S`
to `[]`. -/
theorem not_opLargeStep_empty_impLeftListOp {α : Type u} (S : List (LJSequent α)) (hS : S ≠ []) :
    ¬ OpLargeStep (fun _ : Unit ↦ (impLeftListOp : ListRedOp (LJSequent α))) S [] := by
  intro hred
  have haux : ∀ {S₁ S₂ : List (LJSequent α)},
      OpLargeStep (fun _ : Unit ↦ (impLeftListOp : ListRedOp (LJSequent α))) S₁ S₂ →
      S₁ ≠ [] → S₂ ≠ [] := by
    intro S₁ S₂ h
    induction h with
    | refl => exact id
    | tail _ hstep _ =>
      intro _
      have hne : ∀ {A B : List (LJSequent α)},
          OpSmallStep (fun _ : Unit ↦ (impLeftListOp : ListRedOp (LJSequent α))) A B → B ≠ [] := by
        intro A B hs
        induction hs with
        | @single _ G _ hρ =>
          rw [impLeftListOp_def] at hρ
          cases hlast : lastImp? G.antecedent with
          | none => simp [hlast] at hρ
          | some ab =>
            simp only [hlast, Option.some.injEq] at hρ
            rw [← hρ]
            exact List.cons_ne_nil _ _
        | append _ _ ih₁ _ =>
          intro hnil
          exact ih₁ (List.append_eq_nil_iff.mp hnil).1
      exact hne hstep
  exact haux hred hS rfl

end ConcreteExamples

end Papers.arxiv_2412_14758
