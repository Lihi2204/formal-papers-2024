module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir I. Danilov, "Sequential choice
   functions and stability problems", arXiv:2401.00748 (v1), https://arxiv.org/abs/2401.00748v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2401_00748/README.md.
-/

public import Papers.arxiv_2401_00748.ContractNetwork
import Mathlib.Data.Fintype.Prod

/-!
# Two-Stage Disaggregation of a Sequential Worker and Stability Equivalence

This module formalizes the single-worker two-stage disaggregation of a Plott stability problem
under standard Lean axioms, proving that splitting a distinguished agent `a₀` with sequential
choice decomposition `C₁ * C₂` into two prioritized subagents induces a canonical bijection
`St(Ĩ) ≃ St(I)` on stable contract systems and preserves the Blair revealed-preference relation of
every remaining agent.

## Main declarations

* `Papers.arxiv_2401_00748.DisaggAgent`,
  `Papers.arxiv_2401_00748.DisaggContract`,
  `Papers.arxiv_2401_00748.Problem.disaggFrame`,
  `Papers.arxiv_2401_00748.Problem.disaggProblem`: two-stage disaggregation of a distinguished
  agent `a₀`, duplicating `E(a₀)` into prioritized stages `0` (first floor, preferred in every firm
  fiber) and `1` (second floor) and equipping remaining agents with fiber-integrated Plott choice
  functions.
* `Papers.arxiv_2401_00748.Problem.isAcceptableFor_disaggProblem_inl_iff`,
  `Papers.arxiv_2401_00748.Problem.isAcceptableFor_disaggProblem_inl_iff_bijOn_proj`,
  `Papers.arxiv_2401_00748.Problem.isAcceptableFor_disaggProblem_inr_iff`,
  `Papers.arxiv_2401_00748.Problem.disagg_stage_one_choice_union_singleton_eq`,
  `Papers.arxiv_2401_00748.Problem.disagg_stage_menus_eq`,
  `Papers.arxiv_2401_00748.Problem.isAcceptableFor_a₀_of_disaggProblem`: characterization of
  firm-avatar and subagent acceptability, priority non-interference across stages, and recovery of
  the canonical sequential stage decomposition `S(1) = C₁(S(a₀))`, `S(2) = C₂(S(a₀) \ C₁(S(a₀)))`.
* `Papers.arxiv_2401_00748.Problem.bijOn_proj_and_isStable_of_disaggProblem`,
  `Papers.arxiv_2401_00748.Problem.disaggPiStar`,
  `Papers.arxiv_2401_00748.Problem.disaggLift`,
  `Papers.arxiv_2401_00748.Problem.isStable_disaggLift`,
  `Papers.arxiv_2401_00748.Problem.bijective_disaggPiStar`,
  `Papers.arxiv_2401_00748.Problem.disaggStableEquiv`,
  `Papers.arxiv_2401_00748.Problem.agentLe_of_disaggProblem_inl`: projection stability, canonical
  inverse lift, bijection `St(Ĩ) ≃ St(I)` between stable systems of the two-stage disaggregated and
  initial problems, and monotonicity of projection with respect to each non-distinguished agent's
  Blair order.

## Source correspondence

* Section 4 of `arXiv:2401.00748v1` (`sequent-3.tex`,
  lines 211–283, 307–312):
  - Single-worker two-stage disaggregation (`DisaggAgent`, `DisaggContract`, `disaggFrame`,
    `disaggProblem`), Theorem 1 (`bijOn_proj_and_isStable_of_disaggProblem`), Theorem 2
    (`disaggPiStar`, `isStable_disaggLift`, `bijective_disaggPiStar`, `disaggStableEquiv`), and
    Proposition 3 (`agentLe_of_disaggProblem_inl`).
* Section 6 of `arXiv:2401.00748v1` (`sequent-3.tex`, lines 405–492):
  - Lemma 2 (`isAcceptableFor_disaggProblem_inl_iff`,
    `isAcceptableFor_disaggProblem_inl_iff_bijOn_proj`), Lemma 3
    (`isAcceptableFor_disaggProblem_inr_iff`), Lemma 4
    (`disagg_stage_one_choice_union_singleton_eq`), Corollary (`disagg_stage_menus_eq`,
    `isAcceptableFor_a₀_of_disaggProblem`), and direct proofs of Theorems 1 and 2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_00748

/-! ### Two-stage single-worker disaggregation -/

/-- Agent type of the two-stage disaggregation of a distinguished agent `a₀ : N`, consisting of
avatars `Sum.inl m` of agents `m ≠ a₀` and two prioritized subagents `Sum.inr 0` (stage 1, ground
floor) and `Sum.inr 1` (stage 2, second floor). -/
abbrev DisaggAgent (N : Type*) (a₀ : N) : Type _ := {m : N // m ≠ a₀} ⊕ Fin 2

/-- Contract type of the two-stage disaggregation of agent `a₀` in problem `I`: contracts not
involving `a₀` remain unchanged (`rest`), while contracts in `E(a₀)` are duplicated across the two
stages `i : Fin 2` (`clone i e`). -/
inductive DisaggContract {N E : Type*} (I : Problem N E) (a₀ : N) where
  /-- A contract of `I` in which the distinguished agent `a₀` does not participate. -/
  | rest (e : {e : E // ¬ I.participates a₀ e})
  /-- Stage-`i` copy (`i : Fin 2`) of a contract `e ∈ E(a₀)` involving `a₀`. -/
  | clone (i : Fin 2) (e : I.AgentContract a₀)

namespace DisaggContract

variable {N E : Type*} {I : Problem N E} {a₀ : N}

/-- Natural projection `π : Ẽ → E` forgetting the stage index on duplicated contracts. -/
@[expose] def proj : DisaggContract I a₀ → E | rest e => e.val | clone _ e => e.val

theorem proj_def (te : DisaggContract I a₀) :
    te.proj = match te with | rest e => e.val | clone _ e => e.val := by rfl

@[simp, grind =] theorem proj_rest (e : {e : E // ¬ I.participates a₀ e}) :
    (rest e : DisaggContract I a₀).proj = e := by rfl

@[simp, grind =] theorem proj_clone (i : Fin 2) (e : I.AgentContract a₀) :
    (clone i e : DisaggContract I a₀).proj = e := by rfl

/-- Stage index in `Fin 2` (`0` on `rest`, `i` on `clone i e`) used to orient firm fibers so that
stage `0` (first floor) strictly dominates stage `1` (second floor). -/
@[expose] def stage : DisaggContract I a₀ → Fin 2 | rest _ => 0 | clone i _ => i

theorem stage_def (te : DisaggContract I a₀) :
    te.stage = match te with | rest _ => 0 | clone i _ => i := by rfl

@[simp, grind =] theorem stage_rest (e : {e : E // ¬ I.participates a₀ e}) :
    (rest e : DisaggContract I a₀).stage = 0 := by rfl

@[simp, grind =] theorem stage_clone (i : Fin 2) (e : I.AgentContract a₀) :
    (clone i e : DisaggContract I a₀).stage = i := by rfl

/-- Two disaggregated contracts with the same projection and stage index are equal. -/
theorem ext_proj_stage {te₁ te₂ : DisaggContract I a₀} (hp : te₁.proj = te₂.proj)
    (hs : te₁.stage = te₂.stage) : te₁ = te₂ := by
  cases te₁ with
  | rest e₁ =>
    cases te₂ with
    | rest e₂ => exact congrArg rest (Subtype.ext hp)
    | clone _ e₂ => change e₁.val = e₂.val at hp; exact False.elim (e₁.2 (hp.symm ▸ e₂.2))
  | clone i₁ e₁ =>
    cases te₂ with
    | rest e₂ => change e₁.val = e₂.val at hp; exact False.elim (e₂.2 (hp ▸ e₁.2))
    | clone _ e₂ => cases hs; exact congrArg (clone i₁) (Subtype.ext hp)

/-- Equivalence between `DisaggContract I a₀` and
`{e // ¬ I.participates a₀ e} ⊕ (Fin 2 × E(a₀))`. -/
def equivSum (I : Problem N E) (a₀ : N) :
    DisaggContract I a₀ ≃ {e : E // ¬ I.participates a₀ e} ⊕ (Fin 2 × I.AgentContract a₀) where
  toFun | rest e => Sum.inl e | clone i e => Sum.inr (i, e)
  invFun | Sum.inl e => rest e | Sum.inr (i, e) => clone i e
  left_inv te := by cases te <;> rfl
  right_inv x := by rcases x with e | ⟨i, e⟩ <;> rfl

/-- On a finite contract type `E`, `DisaggContract I a₀` is finite. -/
instance instFinite [Finite E] : Finite (DisaggContract I a₀) :=
  Finite.of_injective (fun te : DisaggContract I a₀ ↦ (te.proj, te.stage)) fun _ _ h ↦
    ext_proj_stage (congrArg Prod.fst h) (congrArg Prod.snd h)

end DisaggContract

namespace Problem

private theorem _root_.Papers.arxiv_2401_00748.ChoiceFunction.IsPlott.cons {X : Type*}
    {C : ChoiceFunction X} (h : C.IsPlott) : C.IsConsistent :=
  ((ChoiceFunction.isPlott_iff C).mp h).1

private theorem _root_.Papers.arxiv_2401_00748.ChoiceFunction.IsPlott.sub {X : Type*}
    {C : ChoiceFunction X} (h : C.IsPlott) : C.IsSubstitutable :=
  ((ChoiceFunction.isPlott_iff C).mp h).2

private theorem _root_.Papers.arxiv_2401_00748.ChoiceFunction.IsConsistent.eq_of_subset
    {X : Type*} {C : ChoiceFunction X} (h : C.IsConsistent) {A B : Set X}
    (h1 : C A ⊆ B) (h2 : B ⊆ A) : C B = C A := (ChoiceFunction.isConsistent_iff C).mp h h1 h2

private theorem _root_.Papers.arxiv_2401_00748.ChoiceFunction.IsSubstitutable.mem_of_subset
    {X : Type*} {C : ChoiceFunction X} (h : C.IsSubstitutable) {A B : Set X}
    (hBA : B ⊆ A) {x : X} (hxA : x ∈ C A) (hxB : x ∈ B) : x ∈ C B :=
  (ChoiceFunction.isSubstitutable_iff C).mp h hBA ⟨hxA, hxB⟩

private theorem fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by rcases i with ⟨_, _⟩; omega

section TwoStage

variable {N E : Type*}

/-- Stage choice function family indexing `C₁` at `0 : Fin 2` and `C₂` at `1 : Fin 2`. -/
@[expose] def disaggStageCF {X : Type*} (C₁ C₂ : ChoiceFunction X) : Fin 2 → ChoiceFunction X :=
  Fin.cases C₁ (fun _ ↦ C₂)

theorem disaggStageCF_def {X : Type*} (C₁ C₂ : ChoiceFunction X) :
    disaggStageCF C₁ C₂ = Fin.cases C₁ (fun _ ↦ C₂) := by rfl

@[simp, grind =] theorem disaggStageCF_zero {X : Type*} (C₁ C₂ : ChoiceFunction X) :
    disaggStageCF C₁ C₂ 0 = C₁ := by rfl

@[simp, grind =] theorem disaggStageCF_one {X : Type*} (C₁ C₂ : ChoiceFunction X) :
    disaggStageCF C₁ C₂ 1 = C₂ := by rfl

variable (I : Problem N E) (a₀ : N)

/-- Network frame of the two-stage disaggregation of agent `a₀`: an avatar `Sum.inl m` (`m ≠ a₀`)
participates in `te` iff `m` participates in `te.proj`, while subagent `Sum.inr i` participates in
`te` iff `te` is a stage-`i` clone of a contract in `E(a₀)`. -/
@[expose]
def disaggFrame : Frame (DisaggAgent N a₀) (DisaggContract I a₀) where
  participates a te := match a with
    | Sum.inl m => I.participates m.val te.proj
    | Sum.inr i => ∃ e : I.AgentContract a₀, te = .clone i e
  exists_ne_participates te := by
    cases te with
    | rest e =>
      rcases I.exists_ne_participates e.val with ⟨a₁, a₂, hne, ha₁, ha₂⟩
      refine ⟨Sum.inl ⟨a₁, fun h ↦ e.2 (h ▸ ha₁)⟩, Sum.inl ⟨a₂, fun h ↦ e.2 (h ▸ ha₂)⟩,
        fun hEq ↦ hne (congrArg Subtype.val (Sum.inl.inj hEq)), ha₁, ha₂⟩
    | clone i e =>
      rcases I.exists_ne_participates e.val with ⟨a₁, a₂, hne, ha₁, ha₂⟩
      by_cases h₁ : a₁ = a₀
      · exact ⟨Sum.inl ⟨a₂, fun h ↦ hne (h₁.trans h.symm)⟩, Sum.inr i, Sum.inl_ne_inr,
          ha₂, ⟨e, rfl⟩⟩
      · exact ⟨Sum.inl ⟨a₁, h₁⟩, Sum.inr i, Sum.inl_ne_inr, ha₁, ⟨e, rfl⟩⟩

@[simp, grind =] theorem participates_disaggFrame_inl (m : {m : N // m ≠ a₀})
    (te : DisaggContract I a₀) :
    (I.disaggFrame a₀).participates (Sum.inl m) te ↔ I.participates m.val te.proj := Iff.rfl

@[simp, grind =] theorem participates_disaggFrame_inr (i : Fin 2) (te : DisaggContract I a₀) :
    (I.disaggFrame a₀).participates (Sum.inr i) te ↔ ∃ e, te = .clone i e := Iff.rfl

/-- Natural projection `π : Ẽ(m̃) → E(m)` on the contract subtype of an avatar `Sum.inl m`. -/
@[expose] def disaggFirmProj (m : {m : N // m ≠ a₀}) :
    (I.disaggFrame a₀).AgentContract (Sum.inl m) → I.AgentContract m.val :=
  fun te ↦ ⟨te.val.proj, te.2⟩

theorem disaggFirmProj_def (m : {m : N // m ≠ a₀})
    (te : (I.disaggFrame a₀).AgentContract (Sum.inl m)) :
    disaggFirmProj I a₀ m te = ⟨te.val.proj, te.2⟩ := by rfl

@[simp, grind =] theorem coe_disaggFirmProj (m : {m : N // m ≠ a₀})
    (te : (I.disaggFrame a₀).AgentContract (Sum.inl m)) :
    (disaggFirmProj I a₀ m te : E) = te.val.proj := by rfl

/-- Projecting the restricted menu `S̃(m̃)` along `disaggFirmProj` always equals `(π '' S̃)(m)`. -/
theorem image_disaggFirmProj_agentMenu (m : {m : N // m ≠ a₀}) (S : Set (DisaggContract I a₀)) :
    disaggFirmProj I a₀ m '' (I.disaggFrame a₀).agentMenu (Sum.inl m) S =
      I.agentMenu m.val (DisaggContract.proj '' S) := by
  ext ⟨e, hm⟩
  simp only [Set.mem_image, Frame.mem_agentMenu_iff, Subtype.ext_iff, coe_disaggFirmProj]
  refine ⟨fun ⟨⟨te, _⟩, hS, hp⟩ ↦ ⟨te, hS, hp⟩, fun ⟨te, hS, hp⟩ ↦ ?_⟩
  have hm' : (I.disaggFrame a₀).participates (Sum.inl m) te := by
    change I.participates m.val te.proj; rwa [hp]
  exact ⟨⟨te, hm'⟩, hS, hp⟩

private theorem disaggFirmFiber_stage_injective (m : {m : N // m ≠ a₀})
    (x : I.AgentContract m.val) :
    Function.Injective
      (fun y : {y : (I.disaggFrame a₀).AgentContract (Sum.inl m) // disaggFirmProj I a₀ m y = x} ↦
        y.val.val.stage) := by
  intro y₁ y₂ hs; apply Subtype.ext; apply Subtype.ext
  exact DisaggContract.ext_proj_stage
    ((congrArg Subtype.val y₁.2).trans (congrArg Subtype.val y₂.2).symm) hs

/-- Every fiber of `disaggFirmProj I a₀ m` has at most two elements and is therefore finite. -/
instance instFiniteDisaggFirmFiber (m : {m : N // m ≠ a₀}) (x : I.AgentContract m.val) :
    Finite {y : (I.disaggFrame a₀).AgentContract (Sum.inl m) // disaggFirmProj I a₀ m y = x} :=
  Finite.of_injective _ (disaggFirmFiber_stage_injective I a₀ m x)

/-- Fiber linear order on `{y ∈ Ẽ(m̃) // π y = x}` placing stage `0` (first floor) strictly above
stage `1` (second floor). -/
@[instance_reducible]
noncomputable def disaggFirmFiberLinearOrder (m : {m : N // m ≠ a₀}) (x : I.AgentContract m.val) :
    LinearOrder
      {y : (I.disaggFrame a₀).AgentContract (Sum.inl m) // disaggFirmProj I a₀ m y = x} where
  le y₁ y₂ := y₂.val.val.stage ≤ y₁.val.val.stage
  lt y₁ y₂ := y₂.val.val.stage < y₁.val.val.stage
  le_refl _ := le_rfl
  le_trans _ _ _ h₁₂ h₂₃ := le_trans h₂₃ h₁₂
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h₁₂ h₂₁ := disaggFirmFiber_stage_injective I a₀ m x (le_antisymm h₂₁ h₁₂)
  le_total y₁ y₂ := le_total y₂.val.val.stage y₁.val.val.stage
  toDecidableLE := Classical.decRel _
  toDecidableEq := Classical.decEq _
  toDecidableLT := Classical.decRel _

/-- Canonical equivalence `Ẽ(i) ≃ E(a₀)` identifying subagent `Sum.inr i`'s contracts with
`E(a₀)` via `DisaggContract.proj`. -/
@[expose] def disaggCloneEquiv (i : Fin 2) :
    (I.disaggFrame a₀).AgentContract (Sum.inr i) ≃ I.AgentContract a₀ where
  toFun te := ⟨te.val.proj, by rcases te.2 with ⟨e, he⟩; rw [he]; exact e.2⟩
  invFun e := ⟨.clone i e, ⟨e, rfl⟩⟩
  left_inv te := by rcases te with ⟨_, ⟨e, rfl⟩⟩; rfl
  right_inv _ := Subtype.ext rfl

@[simp, grind =] theorem coe_disaggCloneEquiv (i : Fin 2)
    (te : (I.disaggFrame a₀).AgentContract (Sum.inr i)) :
    (disaggCloneEquiv I a₀ i te : E) = te.val.proj := by rfl

@[simp, grind =] theorem coe_disaggCloneEquiv_symm (i : Fin 2) (e : I.AgentContract a₀) :
    ((disaggCloneEquiv I a₀ i).symm e : DisaggContract I a₀) = .clone i e := by rfl

/-- Projected stage-`i` menu `S(i) ⊆ E(a₀)` of a disaggregated contract set `S̃`. -/
def disaggStageMenu (i : Fin 2) (S : Set (DisaggContract I a₀)) : Set (I.AgentContract a₀) :=
  {e : I.AgentContract a₀ | DisaggContract.clone i e ∈ S}

theorem disaggStageMenu_def (i : Fin 2) (S : Set (DisaggContract I a₀)) :
    I.disaggStageMenu a₀ i S = {e : I.AgentContract a₀ | DisaggContract.clone i e ∈ S} := by rfl

@[simp, grind =] theorem mem_disaggStageMenu_iff (i : Fin 2) (S : Set (DisaggContract I a₀))
    (e : I.AgentContract a₀) : e ∈ I.disaggStageMenu a₀ i S ↔ DisaggContract.clone i e ∈ S :=
  Iff.rfl

/-- `disaggStageMenu` coincides with the image of `S̃(Sum.inr i)` under `disaggCloneEquiv`. -/
theorem image_disaggCloneEquiv_agentMenu (i : Fin 2) (S : Set (DisaggContract I a₀)) :
    disaggCloneEquiv I a₀ i '' (I.disaggFrame a₀).agentMenu (Sum.inr i) S =
      I.disaggStageMenu a₀ i S := by
  ext e; simp only [Set.mem_image, Frame.mem_agentMenu_iff, mem_disaggStageMenu_iff]
  refine ⟨fun ⟨⟨_, ⟨e', rfl⟩⟩, hS, hEq⟩ ↦ Subtype.ext (congrArg Subtype.val hEq) ▸ hS,
    fun hS ↦ ⟨⟨.clone i e, ⟨e, rfl⟩⟩, hS, Subtype.ext rfl⟩⟩

/-- The projected `a₀`-menu `(π '' S̃)(a₀)` is the union of the two stage menus `S(1) ∪ S(2)`. -/
theorem agentMenu_a₀_image_proj (S : Set (DisaggContract I a₀)) :
    I.agentMenu a₀ (DisaggContract.proj '' S) =
      I.disaggStageMenu a₀ 0 S ∪ I.disaggStageMenu a₀ 1 S := by
  ext e; simp only [Frame.mem_agentMenu_iff, Set.mem_image, Set.mem_union, mem_disaggStageMenu_iff]
  refine ⟨fun ⟨te, hS, hp⟩ ↦ ?_, fun h ↦ h.elim (⟨.clone 0 e, ·, rfl⟩) (⟨.clone 1 e, ·, rfl⟩)⟩
  cases te with
  | rest er => change er.val = e.val at hp; exact False.elim (er.2 (hp.symm ▸ e.2))
  | clone i ec =>
    have he : ec = e := Subtype.ext hp; subst he
    exact (fin2_eq_zero_or_one i).elim (fun h0 ↦ Or.inl (h0 ▸ hS)) (fun h1 ↦ Or.inr (h1 ▸ hS))

/-- Two-stage disaggregated stability problem `Ĩ` obtained from `I` by splitting agent `a₀` into
two subagents equipped with Plott choice functions `C₁` (stage `0`, preferred in firm fibers) and
`C₂` (stage `1`), while equipping each avatar `Sum.inl m` (`m ≠ a₀`) with the fiber integration of
`disaggFirmFiberLinearOrder` over `I.choice m.val`. -/
@[expose]
noncomputable def disaggProblem (C₁ C₂ : ChoiceFunction (I.AgentContract a₀))
    (hC₁ : C₁.IsPlott) (hC₂ : C₂.IsPlott) :
    Problem (DisaggAgent N a₀) (DisaggContract I a₀) where
  toFrame := I.disaggFrame a₀
  choice a := match a with
    | Sum.inl m =>
      ChoiceFunction.integrate (disaggFirmProj I a₀ m) (I.choice m.val)
        (fun x ↦ ChoiceFunction.ofLinearOrder (disaggFirmFiberLinearOrder I a₀ m x))
    | Sum.inr i => (disaggStageCF C₁ C₂ i).mapEquiv (disaggCloneEquiv I a₀ i).symm
  isPlott a := by
    cases a with
    | inl m =>
      exact (I.isPlott m.val).integrate
        (fun x ↦ ChoiceFunction.isPlott_ofLinearOrder (disaggFirmFiberLinearOrder I a₀ m x))
        (fun x ↦ ChoiceFunction.isNonemptyValued_ofLinearOrder
          (disaggFirmFiberLinearOrder I a₀ m x))
    | inr i =>
      rcases fin2_eq_zero_or_one i with rfl | rfl
      · exact hC₁.mapEquiv (disaggCloneEquiv I a₀ 0).symm
      · exact hC₂.mapEquiv (disaggCloneEquiv I a₀ 1).symm

section DisaggAPI

variable (C₁ C₂ : ChoiceFunction (I.AgentContract a₀)) (hC₁ : C₁.IsPlott) (hC₂ : C₂.IsPlott)

@[simp, grind =] theorem toFrame_disaggProblem :
    (I.disaggProblem a₀ C₁ C₂ hC₁ hC₂).toFrame = I.disaggFrame a₀ := by rfl

@[simp] theorem choice_disaggProblem_inl (m : {m : N // m ≠ a₀}) :
    (I.disaggProblem a₀ C₁ C₂ hC₁ hC₂).choice (Sum.inl m) =
      ChoiceFunction.integrate (disaggFirmProj I a₀ m) (I.choice m.val)
        (fun x ↦ ChoiceFunction.ofLinearOrder (disaggFirmFiberLinearOrder I a₀ m x)) := by rfl

@[simp] theorem choice_disaggProblem_inr (i : Fin 2) :
    (I.disaggProblem a₀ C₁ C₂ hC₁ hC₂).choice (Sum.inr i) =
      (disaggStageCF C₁ C₂ i).mapEquiv (disaggCloneEquiv I a₀ i).symm := by rfl

/-- Projecting a firm avatar's choice in `disaggProblem` commutes with `disaggFirmProj`. -/
theorem image_disaggFirmProj_choice_inl (m : {m : N // m ≠ a₀})
    (B : Set ((I.disaggFrame a₀).AgentContract (Sum.inl m))) :
    disaggFirmProj I a₀ m '' (I.disaggProblem a₀ C₁ C₂ hC₁ hC₂).choice (Sum.inl m) B =
      I.choice m.val (disaggFirmProj I a₀ m '' B) :=
  ChoiceFunction.image_integrate_eq
    (fun x ↦ ChoiceFunction.isNonemptyValued_ofLinearOrder (disaggFirmFiberLinearOrder I a₀ m x)) B

/-- Acceptability of `S̃` for a firm avatar `Sum.inl m` holds if and only if `disaggFirmProj` maps
`S̃(m̃)` bijectively onto `(π '' S̃)(m)` and `π '' S̃` is acceptable for `m.val` in `I`. -/
theorem isAcceptableFor_disaggProblem_inl_iff (m : {m : N // m ≠ a₀})
    (S : Set (DisaggContract I a₀)) :
    (I.disaggProblem a₀ C₁ C₂ hC₁ hC₂).IsAcceptableFor (Sum.inl m) S ↔
      Set.BijOn (disaggFirmProj I a₀ m) ((I.disaggFrame a₀).agentMenu (Sum.inl m) S)
        (I.agentMenu m.val (DisaggContract.proj '' S)) ∧
      I.IsAcceptableFor m.val (DisaggContract.proj '' S) := by
  have hlin : ∀ x : I.AgentContract m.val,
      (ChoiceFunction.ofLinearOrder (disaggFirmFiberLinearOrder I a₀ m x)).IsLinear :=
    fun x ↦ (ChoiceFunction.isLinear_iff _).mpr ⟨disaggFirmFiberLinearOrder I a₀ m x, rfl⟩
  rw [isAcceptableFor_iff, ChoiceFunction.isAcceptable_iff]
  change ChoiceFunction.integrate (disaggFirmProj I a₀ m) (I.choice m.val)
      (fun x ↦ ChoiceFunction.ofLinearOrder (disaggFirmFiberLinearOrder I a₀ m x))
      ((I.disaggFrame a₀).agentMenu (Sum.inl m) S) =
      (I.disaggFrame a₀).agentMenu (Sum.inl m) S ↔ _
  rw [ChoiceFunction.integrate_eq_self_iff hlin, image_disaggFirmProj_agentMenu,
    isAcceptableFor_iff, ChoiceFunction.isAcceptable_iff, eq_comm]

/-- Contract-set formulation of firm-avatar acceptability: `S̃` is acceptable for `Sum.inl m` iff
`DisaggContract.proj` maps `S̃ ∩ Ẽ(m̃)` bijectively onto `(π '' S̃) ∩ E(m)` and `π '' S̃` is
acceptable for `m.val` in `I`. -/
theorem isAcceptableFor_disaggProblem_inl_iff_bijOn_proj (m : {m : N // m ≠ a₀})
    (S : Set (DisaggContract I a₀)) :
    (I.disaggProblem a₀ C₁ C₂ hC₁ hC₂).IsAcceptableFor (Sum.inl m) S ↔
      Set.BijOn DisaggContract.proj (S ∩ (I.disaggFrame a₀).contractsOf (Sum.inl m))
        ((DisaggContract.proj '' S) ∩ I.contractsOf m.val) ∧
      I.IsAcceptableFor m.val (DisaggContract.proj '' S) := by
  rw [isAcceptableFor_disaggProblem_inl_iff]
  refine and_congr_left fun _ ↦ ?_
  constructor
  · intro hBij
    refine ⟨fun te hte ↦ ?_, fun te₁ h₁ te₂ h₂ hp ↦ ?_, fun e he ↦ ?_⟩
    · exact ⟨⟨te, hte.1, rfl⟩, (I.mem_contractsOf_iff m.val te.proj).mpr
        (((I.disaggFrame a₀).mem_contractsOf_iff (Sum.inl m) te).mp hte.2)⟩
    · have hm₁ := ((I.disaggFrame a₀).mem_contractsOf_iff (Sum.inl m) te₁).mp h₁.2
      have hm₂ := ((I.disaggFrame a₀).mem_contractsOf_iff (Sum.inl m) te₂).mp h₂.2
      exact congrArg Subtype.val (hBij.injOn
        (((I.disaggFrame a₀).mem_agentMenu_iff _ S ⟨te₁, hm₁⟩).mpr h₁.1)
        (((I.disaggFrame a₀).mem_agentMenu_iff _ S ⟨te₂, hm₂⟩).mpr h₂.1) (Subtype.ext hp))
    · rcases he with ⟨⟨te, hS, rfl⟩, hmC⟩
      exact ⟨te, ⟨hS, ((I.disaggFrame a₀).mem_contractsOf_iff _ te).mpr
        ((I.mem_contractsOf_iff m.val te.proj).mp hmC)⟩, rfl⟩
  · intro hBij
    refine ⟨fun ⟨te, _⟩ hS ↦ ?_, fun ⟨te₁, hm₁⟩ h₁ ⟨te₂, hm₂⟩ h₂ hp ↦ ?_, ?_⟩
    · exact (I.mem_agentMenu_iff m.val _ _).mpr
        ⟨te, ((I.disaggFrame a₀).mem_agentMenu_iff _ S _).mp hS, rfl⟩
    · exact Subtype.ext (hBij.injOn
        ⟨((I.disaggFrame a₀).mem_agentMenu_iff _ S _).mp h₁,
          ((I.disaggFrame a₀).mem_contractsOf_iff _ te₁).mpr hm₁⟩
        ⟨((I.disaggFrame a₀).mem_agentMenu_iff _ S _).mp h₂,
          ((I.disaggFrame a₀).mem_contractsOf_iff _ te₂).mpr hm₂⟩ (congrArg Subtype.val hp))
    · rw [← image_disaggFirmProj_agentMenu]; exact Set.surjOn_image _ _

/-- Acceptability of `S̃` for subagent `Sum.inr i` (`i = 0, 1`) holds if and only if its projected
stage menu `S(i)` is fixed by the stage choice function (`C_i(S(i)) = S(i)`). -/
theorem isAcceptableFor_disaggProblem_inr_iff (i : Fin 2) (S : Set (DisaggContract I a₀)) :
    (I.disaggProblem a₀ C₁ C₂ hC₁ hC₂).IsAcceptableFor (Sum.inr i) S ↔
      disaggStageCF C₁ C₂ i (I.disaggStageMenu a₀ i S) = I.disaggStageMenu a₀ i S := by
  rw [isAcceptableFor_iff]
  change ((disaggStageCF C₁ C₂ i).mapEquiv (disaggCloneEquiv I a₀ i).symm).IsAcceptable
    ((I.disaggFrame a₀).agentMenu (Sum.inr i) S) ↔ _
  rw [ChoiceFunction.isAcceptable_mapEquiv_iff, Equiv.symm_symm, image_disaggCloneEquiv_agentMenu,
    ChoiceFunction.isAcceptable_iff]

private theorem isDesirableFor_disaggProblem_inl_iff (m : {m : N // m ≠ a₀})
    (S : Set (DisaggContract I a₀)) (te : DisaggContract I a₀)
    (hm : (I.disaggProblem a₀ C₁ C₂ hC₁ hC₂).participates (Sum.inl m) te) :
    (I.disaggProblem a₀ C₁ C₂ hC₁ hC₂).IsDesirableFor (Sum.inl m) S te hm ↔
      I.IsDesirableFor m.val (DisaggContract.proj '' S) te.proj
        ((I.participates_disaggFrame_inl a₀ m te).mp hm) ∧
        ∀ b : (I.disaggFrame a₀).AgentContract (Sum.inl m),
          b.val ∈ S → b.val.proj = te.proj → te.stage ≤ b.val.stage := by
  rw [isDesirableFor_iff, ChoiceFunction.isDesirable_iff]
  change (⟨te, hm⟩ : (I.disaggFrame a₀).AgentContract (Sum.inl m)) ∈
    ChoiceFunction.integrate (disaggFirmProj I a₀ m) (I.choice m.val)
      (fun x ↦ ChoiceFunction.ofLinearOrder (disaggFirmFiberLinearOrder I a₀ m x))
      ((I.disaggFrame a₀).agentMenu (Sum.inl m) S ∪ {⟨te, hm⟩}) ↔ _
  rw [ChoiceFunction.mem_integrate_iff, Set.image_union, image_disaggFirmProj_agentMenu,
    Set.image_singleton, ChoiceFunction.mem_ofLinearOrder_iff, I.isDesirableFor_iff,
    ChoiceFunction.isDesirable_iff]
  refine and_congr_right fun _ ↦ ⟨fun hFib b hbS hbp ↦
    hFib.2 ⟨b, Subtype.ext hbp⟩
      (Set.mem_union_left _ (((I.disaggFrame a₀).mem_agentMenu_iff _ S b).mpr hbS)),
    fun hFib ↦ ⟨Set.mem_union_right _ (Set.mem_singleton _), fun b hb ↦ hb.elim
      (fun hbS ↦ hFib b.val (((I.disaggFrame a₀).mem_agentMenu_iff _ S b.val).mp hbS)
        (congrArg Subtype.val b.2))
      (fun hbEq ↦ by
        have hb' : b.val = ⟨te, hm⟩ := hbEq; change te.stage ≤ b.val.val.stage; rw [hb'])⟩⟩

private theorem isDesirableFor_disaggProblem_inr_iff (i : Fin 2) (S : Set (DisaggContract I a₀))
    (e : I.AgentContract a₀)
    (ha : (I.disaggProblem a₀ C₁ C₂ hC₁ hC₂).participates (Sum.inr i) (.clone i e)) :
    (I.disaggProblem a₀ C₁ C₂ hC₁ hC₂).IsDesirableFor (Sum.inr i) S (.clone i e) ha ↔
      e ∈ disaggStageCF C₁ C₂ i (I.disaggStageMenu a₀ i S ∪ {e}) := by
  rw [isDesirableFor_iff]
  change ((disaggStageCF C₁ C₂ i).mapEquiv (disaggCloneEquiv I a₀ i).symm).IsDesirable
    ((I.disaggFrame a₀).agentMenu (Sum.inr i) S) ⟨.clone i e, ha⟩ ↔ _
  rw [ChoiceFunction.isDesirable_mapEquiv_iff, Equiv.symm_symm,
    image_disaggCloneEquiv_agentMenu, ChoiceFunction.isDesirable_iff]
  have hEq : disaggCloneEquiv I a₀ i ⟨.clone i e, ha⟩ = e := Subtype.ext rfl
  rw [hEq]

private theorem singleton_sdiff_eq_of_notMem {α : Type*} {x : α} {A : Set α} (hx : x ∉ A) :
    ({x} : Set α) \ A = {x} := by
  ext y; simp only [Set.mem_sdiff, Set.mem_singleton_iff, and_iff_left_iff_imp]
  rintro rfl; exact hx

private theorem exists_firm_avatar_participates (e : E) :
    ∃ m : {m : N // m ≠ a₀}, I.participates m.val e := by
  rcases I.exists_ne_participates e with ⟨a₁, a₂, hne, ha₁, ha₂⟩
  by_cases h₁ : a₁ = a₀
  · exact ⟨⟨a₂, fun h₂ ↦ hne (h₁.trans h₂.symm)⟩, ha₂⟩
  · exact ⟨⟨a₁, h₁⟩, ha₁⟩

/-- Whenever `S̃` is acceptable for every firm avatar `Sum.inl m`, `DisaggContract.proj` maps `S̃`
bijectively onto `π '' S̃`. -/
theorem bijOn_proj_of_forall_inl_isAcceptableFor {S : Set (DisaggContract I a₀)}
    (hAcc : ∀ m : {m : N // m ≠ a₀},
      (I.disaggProblem a₀ C₁ C₂ hC₁ hC₂).IsAcceptableFor (Sum.inl m) S) :
    Set.BijOn DisaggContract.proj S (DisaggContract.proj '' S) := by
  refine ⟨Set.mapsTo_image _ _, fun te₁ h₁ te₂ h₂ hp ↦ ?_, Set.surjOn_image _ _⟩
  rcases exists_firm_avatar_participates I a₀ te₁.proj with ⟨m, hm₁⟩
  have hm₂ : I.participates m.val te₂.proj := hp ▸ hm₁
  have hBij := ((I.isAcceptableFor_disaggProblem_inl_iff a₀ C₁ C₂ hC₁ hC₂ m S).mp (hAcc m)).1
  exact congrArg Subtype.val (hBij.injOn
    (((I.disaggFrame a₀).mem_agentMenu_iff (Sum.inl m) S ⟨te₁, hm₁⟩).mpr h₁)
    (((I.disaggFrame a₀).mem_agentMenu_iff (Sum.inl m) S ⟨te₂, hm₂⟩).mpr h₂) (Subtype.ext hp))

/-- Projection preserves the Blair revealed-preference relation for every non-distinguished agent
`m ≠ a₀`: if `S̃ ≼_{m̃} T̃` in `disaggProblem`, then `π '' S̃ ≼_m π '' T̃` in `I`. -/
theorem agentLe_of_disaggProblem_inl (m : {m : N // m ≠ a₀}) {S T : Set (DisaggContract I a₀)}
    (hLe : (I.disaggProblem a₀ C₁ C₂ hC₁ hC₂).AgentLe (Sum.inl m) S T) :
    I.AgentLe m.val (DisaggContract.proj '' S) (DisaggContract.proj '' T) := by
  rw [agentLe_iff, ChoiceFunction.blairLe_iff] at hLe ⊢
  change (I.disaggProblem a₀ C₁ C₂ hC₁ hC₂).choice (Sum.inl m)
      ((I.disaggFrame a₀).agentMenu (Sum.inl m) S ∪
        (I.disaggFrame a₀).agentMenu (Sum.inl m) T) ⊆
      (I.disaggFrame a₀).agentMenu (Sum.inl m) T at hLe
  rw [← I.image_disaggFirmProj_agentMenu a₀ m S, ← I.image_disaggFirmProj_agentMenu a₀ m T,
    ← Set.image_union, ← I.image_disaggFirmProj_choice_inl a₀ C₁ C₂ hC₁ hC₂ m]
  exact Set.image_mono hLe

/-- Priority non-interference across stages: if `S̃` is stable in `disaggProblem` and `e ∈ S(2)`,
then `C₁ (S(1) ∪ {e}) = S(1)`. -/
theorem disagg_stage_one_choice_union_singleton_eq {S : Set (DisaggContract I a₀)}
    (hStable : (I.disaggProblem a₀ C₁ C₂ hC₁ hC₂).IsStable S)
    {e : I.AgentContract a₀} (he : e ∈ I.disaggStageMenu a₀ 1 S) :
    C₁ (I.disaggStageMenu a₀ 0 S ∪ {e}) = I.disaggStageMenu a₀ 0 S := by
  rcases ((I.disaggProblem a₀ C₁ C₂ hC₁ hC₂).isStable_iff S).mp hStable with ⟨hAcc, hNoBlk⟩
  have hBij := I.bijOn_proj_of_forall_inl_isAcceptableFor a₀ C₁ C₂ hC₁ hC₂ (fun m ↦ hAcc (.inl m))
  have hAcc0 : C₁ (I.disaggStageMenu a₀ 0 S) = I.disaggStageMenu a₀ 0 S :=
    (I.isAcceptableFor_disaggProblem_inr_iff a₀ C₁ C₂ hC₁ hC₂ 0 S).mp (hAcc (.inr 0))
  have hNotMem : e ∉ C₁ (I.disaggStageMenu a₀ 0 S ∪ {e}) := fun heC ↦ by
    have hNotS : DisaggContract.clone 0 e ∉ S := fun h0 ↦ by
      have hEq : (0 : Fin 2) = 1 := congrArg DisaggContract.stage (hBij.injOn h0 he rfl)
      exact absurd hEq (by decide)
    refine hNoBlk (.clone 0 e)
      (((I.disaggProblem a₀ C₁ C₂ hC₁ hC₂).isBlocking_iff S _).mpr ⟨hNotS, fun a ha ↦ ?_⟩)
    cases a with
    | inl m =>
      rw [isDesirableFor_disaggProblem_inl_iff]
      exact ⟨(((I.isAcceptableFor_disaggProblem_inl_iff a₀ C₁ C₂ hC₁ hC₂ m S).mp
        (hAcc (.inl m))).2).isDesirableFor_of_mem ⟨.clone 1 e, he, rfl⟩ _,
        fun _ _ _ ↦ Fin.zero_le _⟩
    | inr i =>
      rcases ha with ⟨_, hEq⟩
      have hi : 0 = i := congrArg DisaggContract.stage hEq; subst hi
      exact (I.isDesirableFor_disaggProblem_inr_iff a₀ C₁ C₂ hC₁ hC₂ 0 S e ⟨e, rfl⟩).mpr heC
  have hSub : C₁ (I.disaggStageMenu a₀ 0 S ∪ {e}) ⊆ I.disaggStageMenu a₀ 0 S := fun x hx ↦
    (C₁.apply_subset _ hx).elim id fun hxe ↦
      False.elim (hNotMem (Set.mem_singleton_iff.mp hxe ▸ hx))
  rw [← hC₁.cons.eq_of_subset hSub Set.subset_union_left, hAcc0]

/-- Canonical sequential stage decomposition for a stable set `S̃` of `disaggProblem`: with
`S = π '' S̃`, `S(1) = C₁(S(a₀))` and `S(2) = C₂(S(a₀) \ C₁(S(a₀)))`. -/
theorem disagg_stage_menus_eq {S : Set (DisaggContract I a₀)}
    (hStable : (I.disaggProblem a₀ C₁ C₂ hC₁ hC₂).IsStable S) :
    I.disaggStageMenu a₀ 0 S = C₁ (I.agentMenu a₀ (DisaggContract.proj '' S)) ∧
      I.disaggStageMenu a₀ 1 S =
        C₂ (I.agentMenu a₀ (DisaggContract.proj '' S) \
          C₁ (I.agentMenu a₀ (DisaggContract.proj '' S))) := by
  rcases ((I.disaggProblem a₀ C₁ C₂ hC₁ hC₂).isStable_iff S).mp hStable with ⟨hAcc, _⟩
  have hBij := I.bijOn_proj_of_forall_inl_isAcceptableFor a₀ C₁ C₂ hC₁ hC₂ (fun m ↦ hAcc (.inl m))
  let S₀ := I.agentMenu a₀ (DisaggContract.proj '' S)
  let S₁ := I.disaggStageMenu a₀ 0 S
  let S₂ := I.disaggStageMenu a₀ 1 S
  have hAcc0 : C₁ S₁ = S₁ :=
    (I.isAcceptableFor_disaggProblem_inr_iff a₀ C₁ C₂ hC₁ hC₂ 0 S).mp (hAcc (.inr 0))
  have hAcc1 : C₂ S₂ = S₂ :=
    (I.isAcceptableFor_disaggProblem_inr_iff a₀ C₁ C₂ hC₁ hC₂ 1 S).mp (hAcc (.inr 1))
  have hUnion : S₀ = S₁ ∪ S₂ := I.agentMenu_a₀_image_proj a₀ S
  have hDisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun e h0 h1 ↦ by
    have hEq : (0 : Fin 2) = 1 := congrArg DisaggContract.stage (hBij.injOn h0 h1 rfl)
    exact absurd hEq (by decide)
  have hSub1 : C₁ S₀ ⊆ S₁ := fun e heC ↦ by
    have heU : e ∈ S₁ ∪ S₂ := hUnion ▸ C₁.apply_subset S₀ heC
    rcases heU with he1 | he2
    · exact he1
    · have heSub := hC₁.sub.mem_of_subset
        (Set.union_subset (hUnion ▸ Set.subset_union_left)
          (Set.singleton_subset_iff.mpr (C₁.apply_subset S₀ heC)))
        heC (Set.mem_union_right _ (Set.mem_singleton e))
      rwa [I.disagg_stage_one_choice_union_singleton_eq a₀ C₁ C₂ hC₁ hC₂ hStable he2] at heSub
  have hS1 : S₁ = C₁ S₀ :=
    hAcc0.symm.trans (hC₁.cons.eq_of_subset hSub1 (hUnion ▸ Set.subset_union_left))
  have hDiff : S₀ \ C₁ S₀ = S₂ := by
    rw [← hS1, hUnion, Set.union_sdiff_distrib, Set.sdiff_self, Set.empty_union,
      hDisj.symm.sdiff_eq_left]
  have hS2 : S₂ = C₂ (S₀ \ C₁ S₀) := by rw [hDiff, hAcc1]
  exact ⟨hS1, hS2⟩

/-- Under `I.choice a₀ = C₁.seq C₂`, the projection `π '' S̃` of any stable set `S̃` in
`disaggProblem` is acceptable for `a₀` in `I`. -/
theorem isAcceptableFor_a₀_of_disaggProblem (hSeq : I.choice a₀ = C₁.seq C₂)
    {S : Set (DisaggContract I a₀)} (hStable : (I.disaggProblem a₀ C₁ C₂ hC₁ hC₂).IsStable S) :
    I.IsAcceptableFor a₀ (DisaggContract.proj '' S) := by
  rcases I.disagg_stage_menus_eq a₀ C₁ C₂ hC₁ hC₂ hStable with ⟨hS1, hS2⟩
  rw [isAcceptableFor_iff, ChoiceFunction.isAcceptable_iff, hSeq, ChoiceFunction.seq_apply,
    ← hS2, ← hS1, ← I.agentMenu_a₀_image_proj]

/-- Projection stability for two-stage disaggregation: if `I.choice a₀ = C₁.seq C₂` and `S̃` is
stable in `I.disaggProblem a₀ C₁ C₂ hC₁ hC₂`, then `DisaggContract.proj` maps `S̃` bijectively onto
`π '' S̃` and `π '' S̃` is stable in `I`. -/
theorem bijOn_proj_and_isStable_of_disaggProblem (hSeq : I.choice a₀ = C₁.seq C₂)
    {S : Set (DisaggContract I a₀)} (hStable : (I.disaggProblem a₀ C₁ C₂ hC₁ hC₂).IsStable S) :
    Set.BijOn DisaggContract.proj S (DisaggContract.proj '' S) ∧
      I.IsStable (DisaggContract.proj '' S) := by
  rcases ((I.disaggProblem a₀ C₁ C₂ hC₁ hC₂).isStable_iff S).mp hStable with ⟨hAcc, hNoBlk⟩
  have hBij := I.bijOn_proj_of_forall_inl_isAcceptableFor a₀ C₁ C₂ hC₁ hC₂ (fun m ↦ hAcc (.inl m))
  refine ⟨hBij, (I.isStable_iff _).mpr ⟨fun a ↦ ?_, fun e hBlock ↦ ?_⟩⟩
  · by_cases ha : a = a₀
    · rw [ha]; exact I.isAcceptableFor_a₀_of_disaggProblem a₀ C₁ C₂ hC₁ hC₂ hSeq hStable
    · exact ((I.isAcceptableFor_disaggProblem_inl_iff a₀ C₁ C₂ hC₁ hC₂ ⟨a, ha⟩ S).mp
        (hAcc (.inl ⟨a, ha⟩))).2
  · rcases (I.isBlocking_iff _ e).mp hBlock with ⟨heNotS, hDes⟩
    have hFirmDes : ∀ (te : DisaggContract I a₀) (m : {m : N // m ≠ a₀})
        (hm : (I.disaggProblem a₀ C₁ C₂ hC₁ hC₂).participates (Sum.inl m) te), te.proj = e →
        (I.disaggProblem a₀ C₁ C₂ hC₁ hC₂).IsDesirableFor (Sum.inl m) S te hm := by
      intro te m hm hpe; rw [isDesirableFor_disaggProblem_inl_iff]
      refine ⟨?_, fun b hbS hbp ↦ False.elim (heNotS ⟨b.val, hbS, hbp.trans hpe⟩)⟩
      subst e; exact hDes m.val _
    by_cases ha₀ : I.participates a₀ e
    · let e₀ : I.AgentContract a₀ := ⟨e, ha₀⟩
      let S₀ := I.agentMenu a₀ (DisaggContract.proj '' S)
      let S₁ := I.disaggStageMenu a₀ 0 S
      let S₂ := I.disaggStageMenu a₀ 1 S
      have hMenus := I.disagg_stage_menus_eq a₀ C₁ C₂ hC₁ hC₂ hStable
      have hS1 : S₁ = C₁ S₀ := hMenus.1
      have hS2 : S₂ = C₂ (S₀ \ C₁ S₀) := hMenus.2
      have hS₁Sub : S₁ ⊆ S₀ := by rw [hS1]; exact C₁.apply_subset S₀
      have hS₂Sub : S₂ ⊆ S₀ \ C₁ S₀ := by rw [hS2]; exact C₂.apply_subset _
      have heNotS₀ : e₀ ∉ S₀ := fun h0 ↦ heNotS ((I.mem_agentMenu_iff a₀ _ e₀).mp h0)
      have heChoice : e₀ ∈ (C₁.seq C₂) (S₀ ∪ {e₀}) := by
        rw [← hSeq]
        exact (ChoiceFunction.isDesirable_iff _ _ _).mp
          ((I.isDesirableFor_iff a₀ _ e ha₀).mp (hDes a₀ ha₀))
      have hNotClone : ∀ i : Fin 2, e₀ ∉ disaggStageCF C₁ C₂ i (I.disaggStageMenu a₀ i S ∪ {e₀}) :=
        fun i hIn ↦ hNoBlk (.clone i e₀) <|
          ((I.disaggProblem a₀ C₁ C₂ hC₁ hC₂).isBlocking_iff S _).mpr
            ⟨fun hi ↦ heNotS ⟨.clone i e₀, hi, rfl⟩, fun a ha ↦ match a with
              | Sum.inl m => hFirmDes (.clone i e₀) m ha rfl
              | Sum.inr j => by
                rcases ha with ⟨_, hEq⟩
                have hij : i = j := congrArg DisaggContract.stage hEq; subst hij
                exact (I.isDesirableFor_disaggProblem_inr_iff a₀ C₁ C₂ hC₁ hC₂ i S e₀
                  ⟨e₀, rfl⟩).mpr hIn⟩
      by_cases heC₁ : e₀ ∈ C₁ (S₀ ∪ {e₀})
      · exact hNotClone 0 (hC₁.sub.mem_of_subset (Set.union_subset_union_left _ hS₁Sub) heC₁
          (Set.mem_union_right _ (Set.mem_singleton e₀)))
      · have hSub0 : C₁ (S₀ ∪ {e₀}) ⊆ S₀ := fun x hx ↦
          (C₁.apply_subset _ hx).elim id fun hxe ↦
            False.elim (heC₁ (Set.mem_singleton_iff.mp hxe ▸ hx))
        have hC₁Eq : C₁ (S₀ ∪ {e₀}) = S₁ :=
          (hC₁.cons.eq_of_subset hSub0 Set.subset_union_left).symm.trans hS1.symm
        have heNotS₁ : e₀ ∉ S₁ := fun h1 ↦ heNotS₀ (hS₁Sub h1)
        have heC₂ : e₀ ∈ C₂ ((S₀ ∪ {e₀}) \ S₁) := by
          rw [ChoiceFunction.seq_apply, hC₁Eq] at heChoice
          exact heChoice.resolve_left heNotS₁
        have hDiffEq : (S₀ ∪ {e₀}) \ S₁ = (S₀ \ C₁ S₀) ∪ {e₀} := by
          rw [← hS1, Set.union_sdiff_distrib, singleton_sdiff_eq_of_notMem heNotS₁]
        rw [hDiffEq] at heC₂
        exact hNotClone 1 (hC₂.sub.mem_of_subset (Set.union_subset_union_left _ hS₂Sub) heC₂
          (Set.mem_union_right _ (Set.mem_singleton e₀)))
    · exact hNoBlk (.rest ⟨e, ha₀⟩)
        (((I.disaggProblem a₀ C₁ C₂ hC₁ hC₂).isBlocking_iff S _).mpr
          ⟨fun hr ↦ heNotS ⟨.rest ⟨e, ha₀⟩, hr, rfl⟩, fun a ha ↦ match a with
            | Sum.inl m => hFirmDes _ m ha rfl
            | Sum.inr _ => by rcases ha with ⟨_, hEq⟩; cases hEq⟩)

/-- Canonical map `π_* : St(Ĩ) → St(I)` sending a stable system of the two-stage disaggregation to
its projection in `I`. -/
def disaggPiStar (hSeq : I.choice a₀ = C₁.seq C₂) :
    StableSystem (I.disaggProblem a₀ C₁ C₂ hC₁ hC₂) → StableSystem I :=
  fun S ↦ ⟨DisaggContract.proj '' S.contracts,
    (I.bijOn_proj_and_isStable_of_disaggProblem a₀ C₁ C₂ hC₁ hC₂ hSeq S.isStable).2⟩

theorem disaggPiStar_def (hSeq : I.choice a₀ = C₁.seq C₂)
    (S : StableSystem (I.disaggProblem a₀ C₁ C₂ hC₁ hC₂)) :
    I.disaggPiStar a₀ C₁ C₂ hC₁ hC₂ hSeq S =
      ⟨DisaggContract.proj '' S.contracts,
        (I.bijOn_proj_and_isStable_of_disaggProblem a₀ C₁ C₂ hC₁ hC₂ hSeq S.isStable).2⟩ := by
  rfl

@[simp, grind =] theorem disaggPiStar_contracts (hSeq : I.choice a₀ = C₁.seq C₂)
    (S : StableSystem (I.disaggProblem a₀ C₁ C₂ hC₁ hC₂)) :
    (I.disaggPiStar a₀ C₁ C₂ hC₁ hC₂ hSeq S).contracts = DisaggContract.proj '' S.contracts := by
  rfl

end DisaggAPI

/-- Canonical lift of a contract set `S ⊆ E` to `DisaggContract I a₀`, keeping `S \ E(a₀)` on
`rest`, lifting `C₁(S(a₀))` to stage `0`, and lifting `C₂(S(a₀) \ C₁(S(a₀)))` to stage `1`. -/
def disaggLift (C₁ C₂ : ChoiceFunction (I.AgentContract a₀)) (S : Set E) :
    Set (DisaggContract I a₀) :=
  {te | match te with
    | .rest e => (e : E) ∈ S
    | .clone 0 e => e ∈ C₁ (I.agentMenu a₀ S)
    | .clone 1 e => e ∈ C₂ (I.agentMenu a₀ S \ C₁ (I.agentMenu a₀ S))}

theorem disaggLift_def (C₁ C₂ : ChoiceFunction (I.AgentContract a₀)) (S : Set E) :
    I.disaggLift a₀ C₁ C₂ S =
      {te | match te with
        | .rest e => (e : E) ∈ S
        | .clone 0 e => e ∈ C₁ (I.agentMenu a₀ S)
        | .clone 1 e => e ∈ C₂ (I.agentMenu a₀ S \ C₁ (I.agentMenu a₀ S))} := by rfl

@[simp, grind =] theorem rest_mem_disaggLift_iff (C₁ C₂ : ChoiceFunction (I.AgentContract a₀))
    (S : Set E) (e : {e : E // ¬ I.participates a₀ e}) :
    DisaggContract.rest e ∈ I.disaggLift a₀ C₁ C₂ S ↔ (e : E) ∈ S := Iff.rfl

@[simp, grind =] theorem clone_zero_mem_disaggLift_iff (C₁ C₂ : ChoiceFunction (I.AgentContract a₀))
    (S : Set E) (e : I.AgentContract a₀) :
    DisaggContract.clone 0 e ∈ I.disaggLift a₀ C₁ C₂ S ↔ e ∈ C₁ (I.agentMenu a₀ S) := Iff.rfl

@[simp, grind =] theorem clone_one_mem_disaggLift_iff (C₁ C₂ : ChoiceFunction (I.AgentContract a₀))
    (S : Set E) (e : I.AgentContract a₀) :
    DisaggContract.clone 1 e ∈ I.disaggLift a₀ C₁ C₂ S ↔
      e ∈ C₂ (I.agentMenu a₀ S \ C₁ (I.agentMenu a₀ S)) := Iff.rfl

private theorem bijOn_proj_disaggLift (C₁ C₂ : ChoiceFunction (I.AgentContract a₀))
    (hSeq : I.choice a₀ = C₁.seq C₂) {S : Set E} (hAcc0 : I.IsAcceptableFor a₀ S) :
    Set.BijOn DisaggContract.proj (I.disaggLift a₀ C₁ C₂ S) S := by
  let S₀ := I.agentMenu a₀ S
  refine ⟨fun te hte ↦ ?_, fun te₁ h₁ te₂ h₂ hp ↦ ?_, fun e heS ↦ ?_⟩
  · cases te with
    | rest _ => exact hte
    | clone i ec =>
      rcases fin2_eq_zero_or_one i with rfl | rfl
      · exact (I.mem_agentMenu_iff a₀ S ec).mp (C₁.apply_subset S₀ hte)
      · exact (I.mem_agentMenu_iff a₀ S ec).mp (C₂.apply_subset _ hte).1
  · cases te₁ with
    | rest e₁ =>
      cases te₂ with
      | rest e₂ => exact congrArg DisaggContract.rest (Subtype.ext hp)
      | clone _ e₂ => change e₁.val = e₂.val at hp; exact False.elim (e₁.2 (hp.symm ▸ e₂.2))
    | clone i₁ e₁ =>
      cases te₂ with
      | rest e₂ => change e₁.val = e₂.val at hp; exact False.elim (e₂.2 (hp ▸ e₁.2))
      | clone i₂ e₂ =>
        have he : e₁ = e₂ := Subtype.ext hp; subst he
        rcases fin2_eq_zero_or_one i₁ with rfl | rfl <;>
          rcases fin2_eq_zero_or_one i₂ with rfl | rfl
        · rfl
        · exact False.elim ((C₂.apply_subset _ h₂).2 h₁)
        · exact False.elim ((C₂.apply_subset _ h₁).2 h₂)
        · rfl
  · by_cases ha₀ : I.participates a₀ e
    · have heMenu : (⟨e, ha₀⟩ : I.AgentContract a₀) ∈ (C₁.seq C₂) S₀ := by
        rw [← hSeq, hAcc0.choice_eq]; exact (I.mem_agentMenu_iff a₀ S _).mpr heS
      rw [ChoiceFunction.seq_apply] at heMenu
      rcases heMenu with h0 | h1
      · exact ⟨.clone 0 ⟨e, ha₀⟩, h0, rfl⟩
      · exact ⟨.clone 1 ⟨e, ha₀⟩, h1, rfl⟩
    · exact ⟨.rest ⟨e, ha₀⟩, heS, rfl⟩

section TwoStageEquivAPI

variable (C₁ C₂ : ChoiceFunction (I.AgentContract a₀)) (hC₁ : C₁.IsPlott) (hC₂ : C₂.IsPlott)

/-- Lifting any stable set `S` of `I` via `disaggLift` produces a stable set of `disaggProblem`. -/
theorem isStable_disaggLift (hSeq : I.choice a₀ = C₁.seq C₂) {S : Set E} (hStable : I.IsStable S) :
    (I.disaggProblem a₀ C₁ C₂ hC₁ hC₂).IsStable (I.disaggLift a₀ C₁ C₂ S) := by
  rcases (I.isStable_iff S).mp hStable with ⟨hAccS, _⟩
  let S' := I.disaggLift a₀ C₁ C₂ S
  let S₀ := I.agentMenu a₀ S
  have hBij := I.bijOn_proj_disaggLift a₀ C₁ C₂ hSeq (hAccS a₀)
  have hImg : DisaggContract.proj '' S' = S := hBij.image_eq
  have hMenu1 : I.disaggStageMenu a₀ 1 S' = C₂ (S₀ \ C₁ S₀) := rfl
  rw [isStable_iff_forall_mem_of_desirable]
  refine ⟨fun a ↦ ?_, fun te hDes ↦ ?_⟩
  · cases a with
    | inl m =>
      rw [isAcceptableFor_disaggProblem_inl_iff]
      refine ⟨⟨fun x hx ↦ ?_, fun x₁ h₁ x₂ h₂ hp ↦ Subtype.ext (hBij.injOn
        (((I.disaggFrame a₀).mem_agentMenu_iff _ S' x₁).mp h₁)
        (((I.disaggFrame a₀).mem_agentMenu_iff _ S' x₂).mp h₂) (congrArg Subtype.val hp)),
        ?_⟩, by rw [hImg]; exact hAccS m.val⟩
      · rw [hImg]
        exact (I.mem_agentMenu_iff m.val S _).mpr
          (hBij.mapsTo (((I.disaggFrame a₀).mem_agentMenu_iff _ S' x).mp hx))
      · rw [← image_disaggFirmProj_agentMenu]; exact Set.surjOn_image _ _
    | inr i =>
      rw [isAcceptableFor_disaggProblem_inr_iff]
      rcases fin2_eq_zero_or_one i with rfl | rfl
      · exact hC₁.idem S₀
      · exact hC₂.idem (S₀ \ C₁ S₀)
  · have hDesFirm : ∀ (m : {m : N // m ≠ a₀}) (hm : I.participates m.val te.proj),
        I.IsDesirableFor m.val S te.proj hm := fun m hm ↦ by
      have hMem := ((I.isDesirableFor_disaggProblem_inl_iff a₀ C₁ C₂ hC₁ hC₂ m S' te hm).mp
        (hDes (.inl m) hm)).1
      rwa [hImg] at hMem
    cases te with
    | rest er =>
      exact ((I.isStable_iff_forall_mem_of_desirable S).mp hStable).2 er.val fun a ha ↦ by
        have hne : a ≠ a₀ := fun hEq ↦ er.2 (hEq ▸ ha)
        exact hDesFirm ⟨a, hne⟩ ha
    | clone i e =>
      have hMemOfSeq :
          e ∈ C₁ (S₀ ∪ {e}) ∪ C₂ ((S₀ ∪ {e}) \ C₁ (S₀ ∪ {e})) → e ∈ S₀ := fun hSeqE ↦
        (I.mem_agentMenu_iff a₀ S e).mpr <|
          ((I.isStable_iff_forall_mem_of_desirable S).mp hStable).2 e.val fun a ha ↦ by
            by_cases ha0 : a = a₀
            · subst ha0
              rwa [isDesirableFor_iff, ChoiceFunction.isDesirable_iff, hSeq,
                ChoiceFunction.seq_apply]
            · exact hDesFirm ⟨a, ha0⟩ ha
      rcases fin2_eq_zero_or_one i with rfl | rfl
      · have heC₁ : e ∈ C₁ (S₀ ∪ {e}) := by
          rw [← hC₁.apply_union_left]
          exact (I.isDesirableFor_disaggProblem_inr_iff a₀ C₁ C₂ hC₁ hC₂ 0 S' e ⟨e, rfl⟩).mp
            (hDes (.inr 0) ⟨e, rfl⟩)
        have heS₀ : e ∈ S₀ := hMemOfSeq (Or.inl heC₁)
        rwa [Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr heS₀)] at heC₁
      · have heC₂ : e ∈ C₂ ((S₀ \ C₁ S₀) ∪ {e}) := by
          rw [← hC₂.apply_union_left, ← hMenu1]
          exact (I.isDesirableFor_disaggProblem_inr_iff a₀ C₁ C₂ hC₁ hC₂ 1 S' e ⟨e, rfl⟩).mp
            (hDes (.inr 1) ⟨e, rfl⟩)
        have heNotC₁ : e ∉ C₁ S₀ := fun he0 ↦ by
          rcases exists_firm_avatar_participates I a₀ e.val with ⟨m, hm⟩
          have hle : (1 : Fin 2) ≤ 0 :=
            ((I.isDesirableFor_disaggProblem_inl_iff a₀ C₁ C₂ hC₁ hC₂ m S'
              (.clone 1 e) hm).mp (hDes (.inl m) hm)).2 ⟨.clone 0 e, hm⟩ he0 rfl
          exact absurd hle (by decide)
        by_cases heC₁U : e ∈ C₁ (S₀ ∪ {e})
        · have heS₀ : e ∈ S₀ := hMemOfSeq (Or.inl heC₁U)
          rw [Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr heS₀)] at heC₁U
          exact False.elim (heNotC₁ heC₁U)
        · have hSub0 : C₁ (S₀ ∪ {e}) ⊆ S₀ := fun x hx ↦
            (C₁.apply_subset _ hx).elim id fun hxe ↦
              False.elim (heC₁U (Set.mem_singleton_iff.mp hxe ▸ hx))
          have hC₁Eq : C₁ (S₀ ∪ {e}) = C₁ S₀ :=
            (hC₁.cons.eq_of_subset hSub0 Set.subset_union_left).symm
          have hDiffEq : (S₀ ∪ {e}) \ C₁ (S₀ ∪ {e}) = (S₀ \ C₁ S₀) ∪ {e} := by
            rw [hC₁Eq, Set.union_sdiff_distrib, singleton_sdiff_eq_of_notMem heNotC₁]
          have heS₀ : e ∈ S₀ := hMemOfSeq (Or.inr (hDiffEq.symm ▸ heC₂))
          have heDiff : e ∈ S₀ \ C₁ S₀ := ⟨heS₀, heNotC₁⟩
          rwa [Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr heDiff)] at heC₂

/-- Under `I.choice a₀ = C₁.seq C₂`, `disaggPiStar : St(Ĩ) → St(I)` is bijective. -/
theorem bijective_disaggPiStar (hSeq : I.choice a₀ = C₁.seq C₂) :
    Function.Bijective (I.disaggPiStar a₀ C₁ C₂ hC₁ hC₂ hSeq) := by
  have hLeftInv : ∀ S : StableSystem (I.disaggProblem a₀ C₁ C₂ hC₁ hC₂),
      I.disaggLift a₀ C₁ C₂ (DisaggContract.proj '' S.contracts) = S.contracts := fun S ↦ by
    rcases I.disagg_stage_menus_eq a₀ C₁ C₂ hC₁ hC₂ S.isStable with ⟨hS1, hS2⟩
    ext te; cases te with
    | rest er =>
      simp only [rest_mem_disaggLift_iff, Set.mem_image]
      refine ⟨fun ⟨te', hte', hp⟩ ↦ ?_, fun h ↦ ⟨.rest er, h, rfl⟩⟩
      cases te' with
      | rest er' => exact congrArg DisaggContract.rest (Subtype.ext hp) ▸ hte'
      | clone _ ec => change ec.val = er.val at hp; exact False.elim (er.2 (hp ▸ ec.2))
    | clone i ec =>
      rcases fin2_eq_zero_or_one i with rfl | rfl
      · simp only [clone_zero_mem_disaggLift_iff, ← hS1, mem_disaggStageMenu_iff]
      · simp only [clone_one_mem_disaggLift_iff, ← hS2, mem_disaggStageMenu_iff]
  refine ⟨fun S₁ S₂ hEq ↦ StableSystem.ext ?_, fun S ↦ ⟨⟨I.disaggLift a₀ C₁ C₂ S.contracts,
    I.isStable_disaggLift a₀ C₁ C₂ hC₁ hC₂ hSeq S.isStable⟩,
    StableSystem.ext (I.bijOn_proj_disaggLift a₀ C₁ C₂ hSeq (S.isAcceptableFor a₀)).image_eq⟩⟩
  have hSetEq : DisaggContract.proj '' S₁.contracts = DisaggContract.proj '' S₂.contracts :=
    congrArg StableSystem.contracts hEq
  rw [← hLeftInv S₁, hSetEq, hLeftInv S₂]

/-- Canonical equivalence `St(Ĩ) ≃ St(I)` between stable contract systems of the two-stage
disaggregated problem and stable contract systems of `I`. -/
noncomputable def disaggStableEquiv (hSeq : I.choice a₀ = C₁.seq C₂) :
    StableSystem (I.disaggProblem a₀ C₁ C₂ hC₁ hC₂) ≃ StableSystem I where
  toFun := I.disaggPiStar a₀ C₁ C₂ hC₁ hC₂ hSeq
  invFun S := ⟨I.disaggLift a₀ C₁ C₂ S.contracts,
    I.isStable_disaggLift a₀ C₁ C₂ hC₁ hC₂ hSeq S.isStable⟩
  left_inv S := (I.bijective_disaggPiStar a₀ C₁ C₂ hC₁ hC₂ hSeq).1 <| StableSystem.ext <|
    (I.bijOn_proj_disaggLift a₀ C₁ C₂ hSeq
      ((I.disaggPiStar a₀ C₁ C₂ hC₁ hC₂ hSeq S).isAcceptableFor a₀)).image_eq
  right_inv S := StableSystem.ext
    (I.bijOn_proj_disaggLift a₀ C₁ C₂ hSeq (S.isAcceptableFor a₀)).image_eq

@[simp, grind =] theorem disaggStableEquiv_apply_contracts (hSeq : I.choice a₀ = C₁.seq C₂)
    (S : StableSystem (I.disaggProblem a₀ C₁ C₂ hC₁ hC₂)) :
    (I.disaggStableEquiv a₀ C₁ C₂ hC₁ hC₂ hSeq S).contracts =
      DisaggContract.proj '' S.contracts := by rfl

@[simp, grind =] theorem disaggStableEquiv_symm_apply_contracts (hSeq : I.choice a₀ = C₁.seq C₂)
    (S : StableSystem I) :
    ((I.disaggStableEquiv a₀ C₁ C₂ hC₁ hC₂ hSeq).symm S).contracts =
      I.disaggLift a₀ C₁ C₂ S.contracts := by rfl

end TwoStageEquivAPI

end TwoStage

end Problem

end Papers.arxiv_2401_00748
