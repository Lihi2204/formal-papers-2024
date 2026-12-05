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
import Mathlib.Data.Fintype.Sigma

/-!
# Multi-Worker Disaggregation and Linearization of Sequential Workers

This module formalizes the simultaneous multi-stage disaggregation of non-interacting workers in
Plott stability problems and the canonical linearization of sequential workers under standard Lean
axioms, establishing the stability bijection `St(Ĩ) ≃ St(I)`, preservation of firm-side structural
properties, and monotonicity with respect to the firm-side Blair order.

## Main declarations

* `Papers.arxiv_2401_00748.MultiDisaggWorker`,
  `Papers.arxiv_2401_00748.multiAgentProj`,
  `Papers.arxiv_2401_00748.multiAgentFirmEquiv`,
  `Papers.arxiv_2401_00748.multiAgentWorkerFiberEquiv`,
  `Papers.arxiv_2401_00748.ncard_multiAgentWorkerFiber`: disaggregated worker-clone index type
  `⨆ w : W, Fin (q w)`, natural agent projection `π : M ⊕ MultiDisaggWorker W q → M ⊕ W`, bijection
  on the firm side `M̃ ≃ M`, and worker fiber equivalences of cardinality `q(w)`.
* `Papers.arxiv_2401_00748.MultiDisaggContract`,
  `Papers.arxiv_2401_00748.Problem.multiDisaggFrame`,
  `Papers.arxiv_2401_00748.Problem.multiDisaggProblem`: contract duplication across `q(w)`
  prioritized worker stages, fiber-integrated firm choice functions, and preservation of worker/firm
  non-interaction, bipartiteness, cardinal monotonicity, and firm linearity.
* `Papers.arxiv_2401_00748.Problem.bijOn_proj_and_isStable_of_multiDisaggProblem`,
  `Papers.arxiv_2401_00748.Problem.multiDisaggPiStar`,
  `Papers.arxiv_2401_00748.Problem.multiDisaggLift`,
  `Papers.arxiv_2401_00748.Problem.isStable_multiDisaggLift`,
  `Papers.arxiv_2401_00748.Problem.bijective_multiDisaggPiStar`,
  `Papers.arxiv_2401_00748.Problem.multiDisaggStableEquiv`,
  `Papers.arxiv_2401_00748.Problem.monotone_multiDisaggStableEquiv`: projection stability,
  canonical lift of stable contract systems, bijection `St(Ĩ) ≃ St(I)`, and monotonicity with
  respect to the firm-side Blair preorder `FirmLe`.
* `Papers.arxiv_2401_00748.Problem.sequentialWorkerQuota`,
  `Papers.arxiv_2401_00748.Problem.sequentialWorkerStageCF`,
  `Papers.arxiv_2401_00748.Problem.linearizeSequentialWorkers`,
  `Papers.arxiv_2401_00748.Problem.linearizeSequentialWorkers_stableEquiv`: canonical replacement
  of non-interacting sequential workers by prioritized linear clones, preserving bipartiteness,
  firm cardinal monotonicity, and firm linearity while inducing a firm-Blair monotone equivalence on
  stable systems.

## Source correspondence

* Section 4 of `arXiv:2401.00748v1` (`sequent-3.tex`, lines 284–316):
  - Multi-stage and multi-worker disaggregation under `WorkersNonInteracting` (`MultiDisaggWorker`,
    `MultiDisaggContract`, `multiDisaggFrame`, `multiDisaggProblem`).
  - Theorem 3 (`multiAgentFirmEquiv`, `multiAgentWorkerFiberEquiv`, `ncard_multiAgentWorkerFiber`,
    `choice_multiDisaggProblem_inr`, `bijOn_proj_and_isStable_of_multiDisaggProblem`,
    `bijective_multiDisaggPiStar`, `multiDisaggStableEquiv`, `linearizeSequentialWorkers`,
    `linearizeSequentialWorkers_isLinearAgent_inr`, `linearizeSequentialWorkers_stableEquiv`).
  - Proposition 3 and firm-group Blair monotonicity (`agentLe_of_multiDisaggProblem_inl`,
    `firmLe_of_multiDisaggProblem`, `monotone_multiDisaggPiStar`, `monotone_multiDisaggStableEquiv`,
    `monotone_linearizeSequentialWorkers_stableEquiv`).
* Section 5 of `arXiv:2401.00748v1` (`sequent-3.tex`, lines 403–404):
  - Preservation of firm linearity when linearizing sequential workers
    (`multiDisaggProblem_isLinearAgent_inl`, `linearizeSequentialWorkers_isLinearAgent_inl`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_00748

/-! ### Multi-worker multi-stage disaggregation -/

/-- Disaggregated worker-clone index type `⨆ w : W, Fin (q w)` with `q w` prioritized subagents per
worker `w : W`. -/
abbrev MultiDisaggWorker (W : Type*) (q : W → ℕ) : Type _ := Sigma fun w : W ↦ Fin (q w)

/-- Natural agent projection `π : M ⊕ MultiDisaggWorker W q → M ⊕ W` mapping firm avatars
`Sum.inl m` to `Sum.inl m` and worker clones `Sum.inr ⟨w, j⟩` to `Sum.inr w`. -/
@[expose]
def multiAgentProj {M W : Type*} (q : W → ℕ) : M ⊕ MultiDisaggWorker W q → M ⊕ W :=
  Sum.map id Sigma.fst

theorem multiAgentProj_def {M W : Type*} (q : W → ℕ) (a : M ⊕ MultiDisaggWorker W q) :
    multiAgentProj q a = Sum.map id Sigma.fst a := by rfl

@[simp, grind =]
theorem multiAgentProj_inl {M W : Type*} (q : W → ℕ) (m : M) :
    multiAgentProj q (Sum.inl m) = Sum.inl m := by rfl

@[simp, grind =]
theorem multiAgentProj_inr {M W : Type*} (q : W → ℕ) (wj : MultiDisaggWorker W q) :
    multiAgentProj q (Sum.inr wj : M ⊕ MultiDisaggWorker W q) = (Sum.inr wj.1 : M ⊕ W) := by rfl

/-- Bijection between the disaggregated firm-side agents `M̃` and the initial firm set `M`. -/
@[expose]
def multiAgentFirmEquiv {M W : Type*} (q : W → ℕ) :
    {a : M ⊕ MultiDisaggWorker W q // ∃ m : M, multiAgentProj q a = Sum.inl m} ≃ M where
  toFun a := match a with
    | ⟨Sum.inl m, _⟩ => m
    | ⟨Sum.inr _, ha⟩ => False.elim (by rcases ha with ⟨_, hm⟩; exact Sum.inr_ne_inl hm)
  invFun m := ⟨Sum.inl m, ⟨m, rfl⟩⟩
  left_inv a := by
    rcases a with ⟨m | _, ha⟩
    · rfl
    · rcases ha with ⟨_, hm⟩; exact False.elim (Sum.inr_ne_inl hm)
  right_inv _ := rfl

/-- Canonical equivalence between the `multiAgentProj`-fiber over worker `Sum.inr w` and
`Fin (q w)`. -/
@[expose]
def multiAgentWorkerFiberEquiv {M W : Type*} (q : W → ℕ) (w : W) :
    {a : M ⊕ MultiDisaggWorker W q // multiAgentProj q a = Sum.inr w} ≃ Fin (q w) where
  toFun a := match a with
    | ⟨Sum.inl _, ha⟩ => False.elim (Sum.inl_ne_inr ha)
    | ⟨Sum.inr ⟨_, j⟩, ha⟩ => Sum.inr.inj ha ▸ j
  invFun j := ⟨Sum.inr ⟨w, j⟩, rfl⟩
  left_inv a := by
    rcases a with ⟨_ | ⟨w', j⟩, ha⟩
    · exact False.elim (Sum.inl_ne_inr ha)
    · have hw : w' = w := Sum.inr.inj ha; subst hw; rfl
  right_inv _ := rfl

/-- Every worker `w : W` has exactly `q w` disaggregated clones in its `multiAgentProj`-fiber. -/
theorem ncard_multiAgentWorkerFiber {M W : Type*} (q : W → ℕ) (w : W) :
    {a : M ⊕ MultiDisaggWorker W q | multiAgentProj q a = Sum.inr w}.ncard = q w := by
  have hEq : {a : M ⊕ MultiDisaggWorker W q | multiAgentProj q a = Sum.inr w} =
      (fun j : Fin (q w) ↦ (Sum.inr ⟨w, j⟩ : M ⊕ MultiDisaggWorker W q)) '' Set.univ := by
    ext a; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and]
    refine ⟨fun ha ↦ ?_, fun ⟨j, hj⟩ ↦ hj ▸ rfl⟩
    cases a with
    | inl _ => exact False.elim (Sum.inl_ne_inr ha)
    | inr wj =>
      rcases wj with ⟨w', j⟩; have hw : w' = w := Sum.inr.inj ha; subst hw; exact ⟨j, rfl⟩
  rw [hEq, Set.ncard_image_of_injective _ fun i j hij ↦
    eq_of_heq (Sigma.ext_iff.mp (Sum.inr.inj hij)).2, Set.ncard_univ, Nat.card_fin]

/-- Contract type of the multi-worker multi-stage disaggregation of `I` with stage counts
`q : W → ℕ`: contracts involving no worker in `W` stay unchanged (`rest`), while each contract
`e ∈ E(w)` of worker `w` is duplicated into `q w` prioritized copies `clone w j e`. -/
inductive MultiDisaggContract {M W E : Type*} (I : Problem (M ⊕ W) E) (q : W → ℕ) where
  /-- A contract of `I` in which no worker `w : W` participates. -/
  | rest (e : {e : E // ∀ w : W, ¬ I.participates (Sum.inr w) e})
  /-- Stage-`j` copy (`j : Fin (q w)`) of a contract `e ∈ E(w)` involving worker `w`. -/
  | clone (w : W) (j : Fin (q w)) (e : I.AgentContract (Sum.inr w))

namespace MultiDisaggContract

variable {M W E : Type*} {I : Problem (M ⊕ W) E} {q : W → ℕ}

/-- Natural projection `π : Ẽ → E` forgetting worker-clone stage indices. -/
@[expose] def proj : MultiDisaggContract I q → E | rest e => e.val | clone _ _ e => e.val

theorem proj_def (te : MultiDisaggContract I q) :
    te.proj = match te with | rest e => e.val | clone _ _ e => e.val := by rfl

@[simp, grind =] theorem proj_rest (e : {e : E // ∀ w : W, ¬ I.participates (Sum.inr w) e}) :
    (rest e : MultiDisaggContract I q).proj = e := by rfl

@[simp, grind =] theorem proj_clone (w : W) (j : Fin (q w)) (e : I.AgentContract (Sum.inr w)) :
    (clone w j e : MultiDisaggContract I q).proj = e := by rfl

/-- Numerical stage index (`0` on `rest`, `j.val` on `clone w j e`) orienting firm fibers so that
earlier stages `j₁ < j₂` strictly dominate later stages. -/
@[expose] def stageIdx : MultiDisaggContract I q → ℕ | rest _ => 0 | clone _ j _ => j.val

theorem stageIdx_def (te : MultiDisaggContract I q) :
    te.stageIdx = match te with | rest _ => 0 | clone _ j _ => j.val := by rfl

@[simp, grind =] theorem stageIdx_rest (e : {e : E // ∀ w : W, ¬ I.participates (Sum.inr w) e}) :
    (rest e : MultiDisaggContract I q).stageIdx = 0 := by rfl

@[simp, grind =] theorem stageIdx_clone (w : W) (j : Fin (q w)) (e : I.AgentContract (Sum.inr w)) :
    (clone w j e : MultiDisaggContract I q).stageIdx = j.val := by rfl

/-- When workers in `I` do not interact, a disaggregated contract is uniquely determined by its
projection in `E` and its numerical stage index. -/
theorem ext_of_workersNonInteracting (hNI : I.WorkersNonInteracting)
    {te₁ te₂ : MultiDisaggContract I q} (hp : te₁.proj = te₂.proj)
    (hs : te₁.stageIdx = te₂.stageIdx) : te₁ = te₂ := by
  have hNI' := (Frame.workersNonInteracting_iff I.toFrame).mp hNI
  cases te₁ with
  | rest e₁ =>
    cases te₂ with
    | rest e₂ => exact congrArg rest (Subtype.ext hp)
    | clone w₂ _ e₂ => change e₁.val = e₂.val at hp; exact False.elim (e₁.2 w₂ (hp.symm ▸ e₂.2))
  | clone w₁ j₁ e₁ =>
    cases te₂ with
    | rest e₂ => change e₁.val = e₂.val at hp; exact False.elim (e₂.2 w₁ (hp ▸ e₁.2))
    | clone w₂ j₂ e₂ =>
      change e₁.val = e₂.val at hp
      have hw : w₁ = w₂ := hNI' e₁.val e₁.2 (hp.symm ▸ e₂.2); subst hw
      have hj : j₁ = j₂ := Fin.ext hs; subst hj
      exact congrArg (clone w₁ j₁) (Subtype.ext hp)

private noncomputable def fiberBound (I : Problem (M ⊕ W) E) (q : W → ℕ) (x : E) : ℕ := by
  classical exact if h : ∃ w : W, I.participates (Sum.inr w) x then q h.choose else 1

private theorem stageIdx_lt_fiberBound (hNI : I.WorkersNonInteracting)
    (te : MultiDisaggContract I q) : te.stageIdx < fiberBound I q te.proj := by
  classical
  have hNI' := (Frame.workersNonInteracting_iff I.toFrame).mp hNI
  dsimp [fiberBound]; cases te with
  | rest er =>
    split_ifs with h
    · rcases h with ⟨w, hw⟩; exact False.elim (er.2 w hw)
    · exact Nat.zero_lt_one
  | clone w j ec =>
    change j.val < if h : ∃ w' : W, I.participates (Sum.inr w') ec.val then q h.choose else 1
    split_ifs with h
    · rw [hNI' ec.val h.choose_spec ec.2]; exact j.isLt
    · exact False.elim (h ⟨w, ec.2⟩)

/-- When workers do not interact and `E` is finite, `MultiDisaggContract I q` is finite without any
finiteness assumption on `W` or global bound on `q`. -/
theorem finite_of_workersNonInteracting (hNI : I.WorkersNonInteracting) [Finite E] :
    Finite (MultiDisaggContract I q) := by
  classical
  have := Fintype.ofFinite E
  exact Finite.of_injective
    (fun te : MultiDisaggContract I q ↦
      (⟨te.proj, ⟨te.stageIdx, stageIdx_lt_fiberBound hNI te⟩⟩ :
        Sigma fun x : E ↦ Fin (fiberBound I q x)))
    fun _ _ h ↦ ext_of_workersNonInteracting hNI (congrArg Sigma.fst h)
      (congrArg (fun s : Sigma fun x : E ↦ Fin (fiberBound I q x) ↦ s.2.val) h)

instance instFinite [Finite E] [hNI : Fact I.WorkersNonInteracting] :
    Finite (MultiDisaggContract I q) := finite_of_workersNonInteracting hNI.out

end MultiDisaggContract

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

private theorem singleton_sdiff_eq_of_notMem {α : Type*} {x : α} {A : Set α} (hx : x ∉ A) :
    ({x} : Set α) \ A = {x} := by
  ext y; simp only [Set.mem_sdiff, Set.mem_singleton_iff, and_iff_left_iff_imp]
  rintro rfl; exact hx

section MultiStage

variable {M W E : Type*}

/-- Network frame of the multi-worker multi-stage disaggregation of `I`: firms `Sum.inl m`
participate via `MultiDisaggContract.proj`, while subagent `Sum.inr ⟨w, j⟩` participates in
stage-`j` clones of worker `w`'s contracts. -/
@[expose]
def multiDisaggFrame (I : Problem (M ⊕ W) E) (hNI : I.WorkersNonInteracting) (q : W → ℕ) :
    Frame (M ⊕ MultiDisaggWorker W q) (MultiDisaggContract I q) where
  participates a te := match a with
    | Sum.inl m => I.participates (Sum.inl m) te.proj
    | Sum.inr wj => ∃ e : I.AgentContract (Sum.inr wj.1), te = .clone wj.1 wj.2 e
  exists_ne_participates te := by
    cases te with
    | rest er =>
      rcases I.exists_ne_participates er.val with ⟨a₁ | w₁, a₂ | w₂, hne, ha₁, ha₂⟩
      · exact ⟨Sum.inl a₁, Sum.inl a₂, fun h ↦ hne (congrArg Sum.inl (Sum.inl.inj h)), ha₁, ha₂⟩
      · exact False.elim (er.2 w₂ ha₂)
      · exact False.elim (er.2 w₁ ha₁)
      · exact False.elim (er.2 w₁ ha₁)
    | clone w j ec =>
      rcases hNI.exists_firm_participates ec.val with ⟨m, hm⟩
      exact ⟨Sum.inl m, Sum.inr ⟨w, j⟩, Sum.inl_ne_inr, hm, ⟨ec, rfl⟩⟩

@[simp, grind =] theorem participates_multiDisaggFrame_inl (I : Problem (M ⊕ W) E)
    (hNI : I.WorkersNonInteracting) (q : W → ℕ) (m : M) (te : MultiDisaggContract I q) :
    (I.multiDisaggFrame hNI q).participates (Sum.inl m) te ↔
      I.participates (Sum.inl m) te.proj := Iff.rfl

@[simp, grind =] theorem participates_multiDisaggFrame_inr (I : Problem (M ⊕ W) E)
    (hNI : I.WorkersNonInteracting) (q : W → ℕ) (w : W) (j : Fin (q w))
    (te : MultiDisaggContract I q) :
    (I.multiDisaggFrame hNI q).participates (Sum.inr ⟨w, j⟩) te ↔ ∃ e, te = .clone w j e := Iff.rfl

/-- Natural projection `π : Ẽ(m̃) → E(m)` on firm `m`'s contract subtype. -/
@[expose] def multiFirmProj (I : Problem (M ⊕ W) E) (hNI : I.WorkersNonInteracting)
    (q : W → ℕ) (m : M) :
    (I.multiDisaggFrame hNI q).AgentContract (Sum.inl m) → I.AgentContract (Sum.inl m) :=
  fun te ↦ ⟨te.val.proj, te.2⟩

theorem multiFirmProj_def (I : Problem (M ⊕ W) E) (hNI : I.WorkersNonInteracting)
    (q : W → ℕ) (m : M) (te : (I.multiDisaggFrame hNI q).AgentContract (Sum.inl m)) :
    multiFirmProj I hNI q m te = ⟨te.val.proj, te.2⟩ := by rfl

@[simp, grind =] theorem coe_multiFirmProj (I : Problem (M ⊕ W) E) (hNI : I.WorkersNonInteracting)
    (q : W → ℕ) (m : M) (te : (I.multiDisaggFrame hNI q).AgentContract (Sum.inl m)) :
    (multiFirmProj I hNI q m te : E) = te.val.proj := by rfl

/-- Projecting firm `m`'s restricted menu `S̃(m̃)` along `multiFirmProj` equals `(π '' S̃)(m)`. -/
theorem image_multiFirmProj_agentMenu (I : Problem (M ⊕ W) E) (hNI : I.WorkersNonInteracting)
    (q : W → ℕ) (m : M) (S : Set (MultiDisaggContract I q)) :
    multiFirmProj I hNI q m '' (I.multiDisaggFrame hNI q).agentMenu (Sum.inl m) S =
      I.agentMenu (Sum.inl m) (MultiDisaggContract.proj '' S) := by
  ext ⟨e, hm⟩
  simp only [Set.mem_image, Frame.mem_agentMenu_iff, Subtype.ext_iff, coe_multiFirmProj]
  refine ⟨fun ⟨⟨te, _⟩, hS, hp⟩ ↦ ⟨te, hS, hp⟩, fun ⟨te, hS, hp⟩ ↦ ?_⟩
  have hm' : (I.multiDisaggFrame hNI q).participates (Sum.inl m) te := by
    change I.participates (Sum.inl m) te.proj; rwa [hp]
  exact ⟨⟨te, hm'⟩, hS, hp⟩

private theorem multiFirmFiber_stageIdx_injective (I : Problem (M ⊕ W) E)
    (hNI : I.WorkersNonInteracting) (q : W → ℕ) (m : M) (x : I.AgentContract (Sum.inl m)) :
    Function.Injective
      (fun y : {y : (I.multiDisaggFrame hNI q).AgentContract (Sum.inl m) //
          multiFirmProj I hNI q m y = x} ↦ y.val.val.stageIdx) := by
  intro y₁ y₂ hs; apply Subtype.ext; apply Subtype.ext
  exact MultiDisaggContract.ext_of_workersNonInteracting hNI
    ((congrArg Subtype.val y₁.2).trans (congrArg Subtype.val y₂.2).symm) hs

/-- Every firm fiber of `multiFirmProj` is finite unconditionally. -/
instance instFiniteMultiFirmFiber (I : Problem (M ⊕ W) E) (hNI : I.WorkersNonInteracting)
    (q : W → ℕ) (m : M) (x : I.AgentContract (Sum.inl m)) :
    Finite {y : (I.multiDisaggFrame hNI q).AgentContract (Sum.inl m) //
      multiFirmProj I hNI q m y = x} :=
  Finite.of_injective
    (fun y ↦ (⟨y.val.val.stageIdx, congrArg Subtype.val y.2 ▸
      MultiDisaggContract.stageIdx_lt_fiberBound hNI y.val.val⟩ :
      Fin (MultiDisaggContract.fiberBound I q x.val)))
    fun _ _ h ↦ multiFirmFiber_stageIdx_injective I hNI q m x (congrArg Fin.val h)

/-- Fiber linear order on `{y ∈ Ẽ(m̃) // π y = x}` preferring earlier worker stages. -/
@[instance_reducible]
noncomputable def multiFirmFiberLinearOrder (I : Problem (M ⊕ W) E) (hNI : I.WorkersNonInteracting)
    (q : W → ℕ) (m : M) (x : I.AgentContract (Sum.inl m)) :
    LinearOrder {y : (I.multiDisaggFrame hNI q).AgentContract (Sum.inl m) //
      multiFirmProj I hNI q m y = x} where
  le y₁ y₂ := y₂.val.val.stageIdx ≤ y₁.val.val.stageIdx
  lt y₁ y₂ := y₂.val.val.stageIdx < y₁.val.val.stageIdx
  le_refl _ := le_rfl
  le_trans _ _ _ h₁₂ h₂₃ := le_trans h₂₃ h₁₂
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h₁₂ h₂₁ := multiFirmFiber_stageIdx_injective I hNI q m x (le_antisymm h₂₁ h₁₂)
  le_total y₁ y₂ := le_total y₂.val.val.stageIdx y₁.val.val.stageIdx
  toDecidableLE := Classical.decRel _
  toDecidableEq := Classical.decEq _
  toDecidableLT := Classical.decRel _

/-- Canonical equivalence `Ẽ(w, j) ≃ E(w)` identifying subagent `Sum.inr ⟨w, j⟩`'s contracts with
`E(w)` via `MultiDisaggContract.proj`. -/
@[expose] def multiCloneEquiv (I : Problem (M ⊕ W) E) (hNI : I.WorkersNonInteracting) (q : W → ℕ)
    (w : W) (j : Fin (q w)) :
    (I.multiDisaggFrame hNI q).AgentContract (Sum.inr ⟨w, j⟩) ≃ I.AgentContract (Sum.inr w) where
  toFun te := ⟨te.val.proj, by rcases te.2 with ⟨e, he⟩; rw [he]; exact e.2⟩
  invFun e := ⟨.clone w j e, ⟨e, rfl⟩⟩
  left_inv te := by rcases te with ⟨_, ⟨e, rfl⟩⟩; rfl
  right_inv _ := Subtype.ext rfl

@[simp, grind =] theorem coe_multiCloneEquiv (I : Problem (M ⊕ W) E) (hNI : I.WorkersNonInteracting)
    (q : W → ℕ) (w : W) (j : Fin (q w))
    (te : (I.multiDisaggFrame hNI q).AgentContract (Sum.inr ⟨w, j⟩)) :
    (multiCloneEquiv I hNI q w j te : E) = te.val.proj := by rfl

@[simp, grind =] theorem coe_multiCloneEquiv_symm (I : Problem (M ⊕ W) E)
    (hNI : I.WorkersNonInteracting) (q : W → ℕ) (w : W) (j : Fin (q w))
    (e : I.AgentContract (Sum.inr w)) :
    ((multiCloneEquiv I hNI q w j).symm e : MultiDisaggContract I q) =
      MultiDisaggContract.clone w j e := by rfl

/-- Multi-worker multi-stage disaggregated stability problem `Ĩ`: each worker `w : W` is split into
`q w` prioritized subagents `Sum.inr ⟨w, j⟩` equipped with Plott choice functions `Cw w j`, while
each firm `Sum.inl m` integrates `multiFirmFiberLinearOrder` over `I.choice (Sum.inl m)`. -/
@[expose]
noncomputable def multiDisaggProblem (I : Problem (M ⊕ W) E) (hNI : I.WorkersNonInteracting)
    (q : W → ℕ) (Cw : ∀ w : W, Fin (q w) → ChoiceFunction (I.AgentContract (Sum.inr w)))
    (hCwPlott : ∀ w j, (Cw w j).IsPlott) :
    Problem (M ⊕ MultiDisaggWorker W q) (MultiDisaggContract I q) where
  toFrame := I.multiDisaggFrame hNI q
  choice a := match a with
    | Sum.inl m =>
      have := fun x ↦ instFiniteMultiFirmFiber I hNI q m x
      ChoiceFunction.integrate (multiFirmProj I hNI q m) (I.choice (Sum.inl m))
        (fun x ↦ ChoiceFunction.ofLinearOrder (multiFirmFiberLinearOrder I hNI q m x))
    | Sum.inr ⟨w, j⟩ =>
      (Cw w j).mapEquiv (multiCloneEquiv I hNI q w j).symm
  isPlott a := by
    cases a with
    | inl m =>
      have := fun x ↦ instFiniteMultiFirmFiber I hNI q m x
      exact (I.isPlott (Sum.inl m)).integrate
        (fun x ↦ ChoiceFunction.isPlott_ofLinearOrder (multiFirmFiberLinearOrder I hNI q m x))
        (fun x ↦ ChoiceFunction.isNonemptyValued_ofLinearOrder
          (multiFirmFiberLinearOrder I hNI q m x))
    | inr wj => exact (hCwPlott wj.1 wj.2).mapEquiv (multiCloneEquiv I hNI q wj.1 wj.2).symm

section MultiDisaggAPI

variable (I : Problem (M ⊕ W) E) (hNI : I.WorkersNonInteracting) (q : W → ℕ)
  (Cw : ∀ w : W, Fin (q w) → ChoiceFunction (I.AgentContract (Sum.inr w)))
  (hCwPlott : ∀ w j, (Cw w j).IsPlott)

@[simp, grind =] theorem toFrame_multiDisaggProblem :
    (I.multiDisaggProblem hNI q Cw hCwPlott).toFrame = I.multiDisaggFrame hNI q := by rfl

@[simp] theorem choice_multiDisaggProblem_inl (m : M) :
    (I.multiDisaggProblem hNI q Cw hCwPlott).choice (Sum.inl m) =
      have := fun x ↦ instFiniteMultiFirmFiber I hNI q m x
      ChoiceFunction.integrate (multiFirmProj I hNI q m) (I.choice (Sum.inl m))
        (fun x ↦ ChoiceFunction.ofLinearOrder (multiFirmFiberLinearOrder I hNI q m x)) := by rfl

@[simp] theorem choice_multiDisaggProblem_inr (w : W) (j : Fin (q w)) :
    (I.multiDisaggProblem hNI q Cw hCwPlott).choice (Sum.inr ⟨w, j⟩) =
      (Cw w j).mapEquiv (multiCloneEquiv I hNI q w j).symm := by rfl

/-- When stage `(w, j)` is linear on `E(w)`, subagent `Sum.inr ⟨w, j⟩` is a linear agent in
`multiDisaggProblem`. -/
theorem multiDisaggProblem_isLinearAgent_inr {w : W} {j : Fin (q w)} (hLin : (Cw w j).IsLinear) :
    (I.multiDisaggProblem hNI q Cw hCwPlott).IsLinearAgent (Sum.inr ⟨w, j⟩) := by
  rw [isLinearAgent_iff]; exact hLin.mapEquiv (multiCloneEquiv I hNI q w j).symm

/-- Worker clones in `multiDisaggProblem` never interact. -/
theorem multiDisaggProblem_workersNonInteracting :
    (I.multiDisaggProblem hNI q Cw hCwPlott).WorkersNonInteracting := by
  rw [Frame.workersNonInteracting_iff]
  rintro te ⟨w₁, j₁⟩ ⟨_, h₁⟩ ⟨w₂, j₂⟩ ⟨_, h₂⟩
  rw [h₁] at h₂; injection h₂ with hw hj _; subst hw; exact Sigma.ext rfl hj

instance instFactMultiDisaggWorkersNonInteracting :
    Fact (I.multiDisaggProblem hNI q Cw hCwPlott).WorkersNonInteracting :=
  ⟨I.multiDisaggProblem_workersNonInteracting hNI q Cw hCwPlott⟩

/-- Multi-worker disaggregation preserves non-interaction among firms `M`. -/
theorem multiDisaggProblem_firmsNonInteracting (hFNI : I.FirmsNonInteracting) :
    (I.multiDisaggProblem hNI q Cw hCwPlott).FirmsNonInteracting := by
  rw [Frame.firmsNonInteracting_iff] at hFNI ⊢
  exact fun te _ hm₁ _ hm₂ ↦ hFNI te.proj hm₁ hm₂

/-- Multi-worker disaggregation preserves bipartiteness between `M` and the worker side. -/
theorem multiDisaggProblem_isBipartite (hBip : I.IsBipartite) :
    (I.multiDisaggProblem hBip.workersNonInteracting q Cw hCwPlott).IsBipartite := by
  have hBip' := (Frame.isBipartite_iff I.toFrame).mp hBip
  rw [Frame.isBipartite_iff]; intro te; cases te with
  | rest er => rcases (hBip' er.val).2 with ⟨w, hw, _⟩; exact False.elim (er.2 w hw)
  | clone w j ec =>
    refine ⟨(hBip' ec.val).1, ⟨⟨w, j⟩, ⟨ec, rfl⟩, ?_⟩⟩
    rintro ⟨w', j'⟩ ⟨_, hEq⟩; injection hEq with hw hj _; subst hw; exact Sigma.ext rfl hj.symm

/-- Multi-worker disaggregation preserves cardinal monotonicity for every firm `Sum.inl m`. -/
theorem multiDisaggProblem_isCardinallyMonotoneAgent_inl {m : M}
    (hCM : I.IsCardinallyMonotoneAgent (Sum.inl m)) :
    (I.multiDisaggProblem hNI q Cw hCwPlott).IsCardinallyMonotoneAgent (Sum.inl m) := by
  have := fun x ↦ instFiniteMultiFirmFiber I hNI q m x
  rw [isCardinallyMonotoneAgent_iff] at hCM ⊢
  exact hCM.integrate (π := multiFirmProj I hNI q m) fun x ↦
    (ChoiceFunction.isLinear_iff _).mpr ⟨multiFirmFiberLinearOrder I hNI q m x, rfl⟩

/-- Multi-worker disaggregation preserves linearity for every firm `Sum.inl m`. -/
theorem multiDisaggProblem_isLinearAgent_inl {m : M} (hLin : I.IsLinearAgent (Sum.inl m)) :
    (I.multiDisaggProblem hNI q Cw hCwPlott).IsLinearAgent (Sum.inl m) := by
  have := fun x ↦ instFiniteMultiFirmFiber I hNI q m x
  rw [isLinearAgent_iff] at hLin ⊢
  exact hLin.integrate fun x ↦
    (ChoiceFunction.isLinear_iff _).mpr ⟨multiFirmFiberLinearOrder I hNI q m x, rfl⟩

/-- Projecting firm `m`'s restricted menu `S̃(m̃)` in `multiDisaggProblem` equals `(π '' S̃)(m)`. -/
theorem image_proj_agentMenu_inl (m : M) (S : Set (MultiDisaggContract I q)) :
    multiFirmProj I hNI q m ''
        (I.multiDisaggProblem hNI q Cw hCwPlott).agentMenu (Sum.inl m) S =
      I.agentMenu (Sum.inl m) (MultiDisaggContract.proj '' S) :=
  I.image_multiFirmProj_agentMenu hNI q m S

/-- Projecting firm `m`'s choice in `multiDisaggProblem` commutes with `multiFirmProj`. -/
theorem image_proj_choice_inl (m : M)
    (B : Set ((I.multiDisaggFrame hNI q).AgentContract (Sum.inl m))) :
    multiFirmProj I hNI q m '' (I.multiDisaggProblem hNI q Cw hCwPlott).choice (Sum.inl m) B =
      I.choice (Sum.inl m) (multiFirmProj I hNI q m '' B) := by
  have := fun x ↦ instFiniteMultiFirmFiber I hNI q m x
  exact ChoiceFunction.image_integrate_eq
    (fun x ↦ ChoiceFunction.isNonemptyValued_ofLinearOrder
      (multiFirmFiberLinearOrder I hNI q m x)) B

/-- Projection preserves the Blair preference relation of every firm `Sum.inl m`. -/
theorem agentLe_of_multiDisaggProblem_inl (m : M) {S T : Set (MultiDisaggContract I q)}
    (hLe : (I.multiDisaggProblem hNI q Cw hCwPlott).AgentLe (Sum.inl m) S T) :
    I.AgentLe (Sum.inl m) (MultiDisaggContract.proj '' S) (MultiDisaggContract.proj '' T) := by
  rw [agentLe_iff, ChoiceFunction.blairLe_iff] at hLe ⊢
  change (I.multiDisaggProblem hNI q Cw hCwPlott).choice (Sum.inl m)
      ((I.multiDisaggFrame hNI q).agentMenu (Sum.inl m) S ∪
        (I.multiDisaggFrame hNI q).agentMenu (Sum.inl m) T) ⊆
      (I.multiDisaggFrame hNI q).agentMenu (Sum.inl m) T at hLe
  rw [← I.image_multiFirmProj_agentMenu hNI q m S, ← I.image_multiFirmProj_agentMenu hNI q m T,
    ← Set.image_union, ← I.image_proj_choice_inl hNI q Cw hCwPlott m]
  exact Set.image_mono hLe

/-- Projection preserves the unanimous firm-side Blair preorder `FirmLe`. -/
theorem firmLe_of_multiDisaggProblem {S T : Set (MultiDisaggContract I q)}
    (hLe : (I.multiDisaggProblem hNI q Cw hCwPlott).FirmLe S T) :
    I.FirmLe (MultiDisaggContract.proj '' S) (MultiDisaggContract.proj '' T) := by
  rw [firmLe_iff] at hLe ⊢
  exact fun m ↦ I.agentLe_of_multiDisaggProblem_inl hNI q Cw hCwPlott m (hLe m)

/-- Projected stage-`j` menu `S(w, j) ⊆ E(w)` of worker `w` in a disaggregated contract set `S̃`. -/
def multiStageMenu (w : W) (j : Fin (q w)) (S : Set (MultiDisaggContract I q)) :
    Set (I.AgentContract (Sum.inr w)) := {e | MultiDisaggContract.clone w j e ∈ S}

theorem multiStageMenu_def (w : W) (j : Fin (q w)) (S : Set (MultiDisaggContract I q)) :
    I.multiStageMenu q w j S = {e | MultiDisaggContract.clone w j e ∈ S} := by rfl

@[simp, grind =] theorem mem_multiStageMenu_iff (w : W) (j : Fin (q w))
    (S : Set (MultiDisaggContract I q)) (e : I.AgentContract (Sum.inr w)) :
    e ∈ I.multiStageMenu q w j S ↔ MultiDisaggContract.clone w j e ∈ S := Iff.rfl

private theorem image_multiCloneEquiv_agentMenu (w : W) (j : Fin (q w))
    (S : Set (MultiDisaggContract I q)) :
    multiCloneEquiv I hNI q w j '' (I.multiDisaggFrame hNI q).agentMenu (Sum.inr ⟨w, j⟩) S =
      I.multiStageMenu q w j S := by
  ext e; simp only [Set.mem_image, Frame.mem_agentMenu_iff, mem_multiStageMenu_iff]
  refine ⟨fun ⟨⟨_, ⟨e', rfl⟩⟩, hS, hEq⟩ ↦ Subtype.ext (congrArg Subtype.val hEq) ▸ hS,
    fun hS ↦ ⟨⟨.clone w j e, ⟨e, rfl⟩⟩, hS, Subtype.ext rfl⟩⟩

private theorem isAcceptableFor_multi_inl_iff (m : M) (S : Set (MultiDisaggContract I q)) :
    (I.multiDisaggProblem hNI q Cw hCwPlott).IsAcceptableFor (Sum.inl m) S ↔
      Set.BijOn (multiFirmProj I hNI q m) ((I.multiDisaggFrame hNI q).agentMenu (Sum.inl m) S)
        (I.agentMenu (Sum.inl m) (MultiDisaggContract.proj '' S)) ∧
      I.IsAcceptableFor (Sum.inl m) (MultiDisaggContract.proj '' S) := by
  have := fun x ↦ instFiniteMultiFirmFiber I hNI q m x
  have hlin : ∀ x : I.AgentContract (Sum.inl m),
      (ChoiceFunction.ofLinearOrder (multiFirmFiberLinearOrder I hNI q m x)).IsLinear :=
    fun x ↦ (ChoiceFunction.isLinear_iff _).mpr ⟨multiFirmFiberLinearOrder I hNI q m x, rfl⟩
  rw [isAcceptableFor_iff, ChoiceFunction.isAcceptable_iff]
  change ChoiceFunction.integrate (multiFirmProj I hNI q m) (I.choice (Sum.inl m))
      (fun x ↦ ChoiceFunction.ofLinearOrder (multiFirmFiberLinearOrder I hNI q m x))
      ((I.multiDisaggFrame hNI q).agentMenu (Sum.inl m) S) =
      (I.multiDisaggFrame hNI q).agentMenu (Sum.inl m) S ↔ _
  rw [ChoiceFunction.integrate_eq_self_iff hlin, image_multiFirmProj_agentMenu,
    isAcceptableFor_iff, ChoiceFunction.isAcceptable_iff, eq_comm]

private theorem isAcceptableFor_multi_inr_iff (w : W) (j : Fin (q w))
    (S : Set (MultiDisaggContract I q)) :
    (I.multiDisaggProblem hNI q Cw hCwPlott).IsAcceptableFor (Sum.inr ⟨w, j⟩) S ↔
      Cw w j (I.multiStageMenu q w j S) = I.multiStageMenu q w j S := by
  rw [isAcceptableFor_iff]
  change ((Cw w j).mapEquiv (multiCloneEquiv I hNI q w j).symm).IsAcceptable
    ((I.multiDisaggFrame hNI q).agentMenu (Sum.inr ⟨w, j⟩) S) ↔ _
  rw [ChoiceFunction.isAcceptable_mapEquiv_iff, Equiv.symm_symm,
    I.image_multiCloneEquiv_agentMenu hNI q w j S, ChoiceFunction.isAcceptable_iff]

private theorem isDesirableFor_multi_inl_iff (m : M) (S : Set (MultiDisaggContract I q))
    (te : MultiDisaggContract I q)
    (hm : (I.multiDisaggProblem hNI q Cw hCwPlott).participates (Sum.inl m) te) :
    (I.multiDisaggProblem hNI q Cw hCwPlott).IsDesirableFor (Sum.inl m) S te hm ↔
      I.IsDesirableFor (Sum.inl m) (MultiDisaggContract.proj '' S) te.proj
        ((I.participates_multiDisaggFrame_inl hNI q m te).mp hm) ∧
        ∀ b : (I.multiDisaggFrame hNI q).AgentContract (Sum.inl m),
          b.val ∈ S → b.val.proj = te.proj → te.stageIdx ≤ b.val.stageIdx := by
  have := fun x ↦ instFiniteMultiFirmFiber I hNI q m x
  rw [isDesirableFor_iff, ChoiceFunction.isDesirable_iff]
  change (⟨te, hm⟩ : (I.multiDisaggFrame hNI q).AgentContract (Sum.inl m)) ∈
    ChoiceFunction.integrate (multiFirmProj I hNI q m) (I.choice (Sum.inl m))
      (fun x ↦ ChoiceFunction.ofLinearOrder (multiFirmFiberLinearOrder I hNI q m x))
      ((I.multiDisaggFrame hNI q).agentMenu (Sum.inl m) S ∪ {⟨te, hm⟩}) ↔ _
  rw [ChoiceFunction.mem_integrate_iff, Set.image_union, image_multiFirmProj_agentMenu,
    Set.image_singleton, ChoiceFunction.mem_ofLinearOrder_iff, I.isDesirableFor_iff,
    ChoiceFunction.isDesirable_iff]
  refine and_congr_right fun _ ↦ ⟨fun hFib b hbS hbp ↦
    hFib.2 ⟨b, Subtype.ext hbp⟩
      (Set.mem_union_left _ (((I.multiDisaggFrame hNI q).mem_agentMenu_iff _ S b).mpr hbS)),
    fun hFib ↦ ⟨Set.mem_union_right _ (Set.mem_singleton _), fun b hb ↦ hb.elim
      (fun hbS ↦ hFib b.val (((I.multiDisaggFrame hNI q).mem_agentMenu_iff _ S b.val).mp hbS)
        (congrArg Subtype.val b.2))
      (fun hbEq ↦ by
        have hb' : b.val = ⟨te, hm⟩ := hbEq; change te.stageIdx ≤ b.val.val.stageIdx; rw [hb'])⟩⟩

private theorem isDesirableFor_multi_inr_iff (w : W) (j : Fin (q w))
    (S : Set (MultiDisaggContract I q)) (e : I.AgentContract (Sum.inr w))
    (ha : (I.multiDisaggProblem hNI q Cw hCwPlott).participates (Sum.inr ⟨w, j⟩) (.clone w j e)) :
    (I.multiDisaggProblem hNI q Cw hCwPlott).IsDesirableFor (Sum.inr ⟨w, j⟩) S (.clone w j e) ha ↔
      e ∈ Cw w j (I.multiStageMenu q w j S ∪ {e}) := by
  rw [isDesirableFor_iff]
  change ((Cw w j).mapEquiv (multiCloneEquiv I hNI q w j).symm).IsDesirable
    ((I.multiDisaggFrame hNI q).agentMenu (Sum.inr ⟨w, j⟩) S) ⟨.clone w j e, ha⟩ ↔ _
  rw [ChoiceFunction.isDesirable_mapEquiv_iff, Equiv.symm_symm,
    I.image_multiCloneEquiv_agentMenu hNI q w j S, ChoiceFunction.isDesirable_iff]
  have hEq : multiCloneEquiv I hNI q w j ⟨.clone w j e, ha⟩ = e := Subtype.ext rfl
  rw [hEq]

private theorem bijOn_proj_of_forall_multi_inl {S : Set (MultiDisaggContract I q)}
    (hAcc : ∀ m : M, (I.multiDisaggProblem hNI q Cw hCwPlott).IsAcceptableFor (Sum.inl m) S) :
    Set.BijOn MultiDisaggContract.proj S (MultiDisaggContract.proj '' S) := by
  refine ⟨Set.mapsTo_image _ _, fun te₁ h₁ te₂ h₂ hp ↦ ?_, Set.surjOn_image _ _⟩
  rcases hNI.exists_firm_participates te₁.proj with ⟨m, hm₁⟩
  have hm₂ : I.participates (Sum.inl m) te₂.proj := hp ▸ hm₁
  have hBij := ((I.isAcceptableFor_multi_inl_iff hNI q Cw hCwPlott m S).mp (hAcc m)).1
  exact congrArg Subtype.val (hBij.injOn
    (((I.multiDisaggFrame hNI q).mem_agentMenu_iff (Sum.inl m) S ⟨te₁, hm₁⟩).mpr h₁)
    (((I.multiDisaggFrame hNI q).mem_agentMenu_iff (Sum.inl m) S ⟨te₂, hm₂⟩).mpr h₂)
    (Subtype.ext hp))

private theorem multiStage_choice_union_singleton_eq {S : Set (MultiDisaggContract I q)}
    (hStable : (I.multiDisaggProblem hNI q Cw hCwPlott).IsStable S) {w : W}
    {j₁ j₂ : Fin (q w)} (hlt : j₁ < j₂) {e : I.AgentContract (Sum.inr w)}
    (he : e ∈ I.multiStageMenu q w j₂ S) :
    Cw w j₁ (I.multiStageMenu q w j₁ S ∪ {e}) = I.multiStageMenu q w j₁ S := by
  rcases ((I.multiDisaggProblem hNI q Cw hCwPlott).isStable_iff S).mp hStable with ⟨hAcc, hNoBlk⟩
  have hBij := I.bijOn_proj_of_forall_multi_inl hNI q Cw hCwPlott (fun m ↦ hAcc (Sum.inl m))
  have hAcc1 := (I.isAcceptableFor_multi_inr_iff hNI q Cw hCwPlott w j₁ S).mp
    (hAcc (Sum.inr ⟨w, j₁⟩))
  have hNotMem : e ∉ Cw w j₁ (I.multiStageMenu q w j₁ S ∪ {e}) := fun heC ↦ by
    have hNotS : MultiDisaggContract.clone w j₁ e ∉ S := fun h1 ↦
      hlt.ne (Fin.ext (congrArg MultiDisaggContract.stageIdx (hBij.injOn h1 he rfl)))
    refine hNoBlk (.clone w j₁ e)
      (((I.multiDisaggProblem hNI q Cw hCwPlott).isBlocking_iff S _).mpr ⟨hNotS, fun a ha ↦ ?_⟩)
    cases a with
    | inl m =>
      rw [isDesirableFor_multi_inl_iff]
      refine ⟨(((I.isAcceptableFor_multi_inl_iff hNI q Cw hCwPlott m S).mp
        (hAcc (Sum.inl m))).2).isDesirableFor_of_mem ⟨.clone w j₂ e, he, rfl⟩ _,
        fun b hbS hbp ↦ ?_⟩
      rw [hBij.injOn hbS he hbp]; exact Nat.le_of_lt hlt
    | inr wj =>
      rcases wj with ⟨w', j'⟩; rcases ha with ⟨_, hEq⟩
      injection hEq with hw _ _; subst hw
      have hj' : j₁ = j' := Fin.ext (congrArg MultiDisaggContract.stageIdx hEq); subst hj'
      exact (I.isDesirableFor_multi_inr_iff hNI q Cw hCwPlott w j₁ S e ⟨e, rfl⟩).mpr heC
  have hSub : Cw w j₁ (I.multiStageMenu q w j₁ S ∪ {e}) ⊆ I.multiStageMenu q w j₁ S := fun x hx ↦
    ((Cw w j₁).apply_subset _ hx).elim id fun hxe ↦
      False.elim (hNotMem (Set.mem_singleton_iff.mp hxe ▸ hx))
  rw [← (hCwPlott w j₁).cons.eq_of_subset hSub Set.subset_union_left, hAcc1]

private theorem agentMenu_inr_image_proj_of_nonInteracting (hNI' : I.WorkersNonInteracting)
    (w : W) (S : Set (MultiDisaggContract I q)) :
    I.agentMenu (Sum.inr w) (MultiDisaggContract.proj '' S) =
      ⋃ j : Fin (q w), I.multiStageMenu q w j S := by
  have hSub := (Frame.workersNonInteracting_iff I.toFrame).mp hNI'
  ext e; simp only [Frame.mem_agentMenu_iff, Set.mem_image, Set.mem_iUnion, mem_multiStageMenu_iff]
  refine ⟨fun ⟨te, hS, hp⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ⟨.clone w j e, hj, rfl⟩⟩
  cases te with
  | rest er => change er.val = e.val at hp; exact False.elim (er.2 w (hp.symm ▸ e.2))
  | clone w' j ec =>
    change ec.val = e.val at hp
    have hw : w' = w := hSub ec.val ec.2 (hp.symm ▸ e.2); subst hw
    exact ⟨j, Subtype.ext hp ▸ hS⟩

private theorem multiDisagg_seqPrefix_and_stage_eq {S : Set (MultiDisaggContract I q)}
    (hStable : (I.multiDisaggProblem hNI q Cw hCwPlott).IsStable S) (w : W) :
    let S₀ := I.agentMenu (Sum.inr w) (MultiDisaggContract.proj '' S)
    (∀ k : ℕ, k ≤ q w → ChoiceFunction.seqPrefix (Cw w) k S₀ =
      ⋃ (j : Fin (q w)) (_ : j.val < k), I.multiStageMenu q w j S) ∧
    (∀ j : Fin (q w), I.multiStageMenu q w j S =
      Cw w j (S₀ \ ChoiceFunction.seqPrefix (Cw w) j.val S₀)) := by
  rcases ((I.multiDisaggProblem hNI q Cw hCwPlott).isStable_iff S).mp hStable with ⟨hAcc, _⟩
  have hBij := I.bijOn_proj_of_forall_multi_inl hNI q Cw hCwPlott (fun m ↦ hAcc (Sum.inl m))
  let S₀ := I.agentMenu (Sum.inr w) (MultiDisaggContract.proj '' S)
  have hUnion : S₀ = ⋃ j : Fin (q w), I.multiStageMenu q w j S :=
    I.agentMenu_inr_image_proj_of_nonInteracting q hNI w S
  have hDisj : ∀ i j : Fin (q w), i ≠ j →
      Disjoint (I.multiStageMenu q w i S) (I.multiStageMenu q w j S) := fun i j hij ↦
    Set.disjoint_left.mpr fun e hi hj ↦
      hij (Fin.ext (congrArg MultiDisaggContract.stageIdx (hBij.injOn hi hj rfl)))
  have hStep : ∀ (k : ℕ) (hk : k < q w),
      ChoiceFunction.seqPrefix (Cw w) k S₀ =
        (⋃ (j : Fin (q w)) (_ : j.val < k), I.multiStageMenu q w j S) →
      I.multiStageMenu q w ⟨k, hk⟩ S =
        Cw w ⟨k, hk⟩ (S₀ \ ChoiceFunction.seqPrefix (Cw w) k S₀) := by
    intro k hk hPref
    let jk : Fin (q w) := ⟨k, hk⟩
    have hDiff : S₀ \ ChoiceFunction.seqPrefix (Cw w) k S₀ =
        ⋃ (j : Fin (q w)) (_ : k ≤ j.val), I.multiStageMenu q w j S := by
      rw [hPref, hUnion]; ext e; simp only [Set.mem_sdiff, Set.mem_iUnion]; constructor
      · rintro ⟨⟨j, hj⟩, hNot⟩; exact ⟨j, not_lt.mp fun hlt ↦ hNot ⟨j, hlt, hj⟩, hj⟩
      · rintro ⟨j, hge, hj⟩
        exact ⟨⟨j, hj⟩, fun ⟨j', hlt, hj'⟩ ↦ Set.disjoint_left.mp
          (hDisj j' j (Fin.ne_of_val_ne (lt_of_lt_of_le hlt hge).ne)) hj' hj⟩
    have hSubStage : I.multiStageMenu q w jk S ⊆ S₀ \ ChoiceFunction.seqPrefix (Cw w) k S₀ := by
      rw [hDiff]; exact fun e he ↦ Set.mem_iUnion.mpr ⟨jk, Set.mem_iUnion.mpr ⟨le_rfl, he⟩⟩
    have hSubCw : Cw w jk (S₀ \ ChoiceFunction.seqPrefix (Cw w) k S₀) ⊆
        I.multiStageMenu q w jk S := fun e heC ↦ by
      have heD := (Cw w jk).apply_subset _ heC; rw [hDiff] at heD
      rcases Set.mem_iUnion.mp heD with ⟨j₂, hj₂⟩; rcases Set.mem_iUnion.mp hj₂ with ⟨hge, hej₂⟩
      rcases lt_or_eq_of_le hge with hlt | hEq
      · have heSub := (hCwPlott w jk).sub.mem_of_subset
          (Set.union_subset hSubStage (Set.singleton_subset_iff.mpr ((Cw w jk).apply_subset _ heC)))
          heC (Set.mem_union_right _ (Set.mem_singleton e))
        rwa [I.multiStage_choice_union_singleton_eq hNI q Cw hCwPlott hStable hlt hej₂] at heSub
      · have hjEq : j₂ = jk := Fin.ext hEq.symm; exact hjEq ▸ hej₂
    rw [← (hCwPlott w jk).cons.eq_of_subset hSubCw hSubStage,
      (I.isAcceptableFor_multi_inr_iff hNI q Cw hCwPlott w jk S).mp (hAcc (Sum.inr ⟨w, jk⟩))]
  have hInd : ∀ k : ℕ, k ≤ q w → ChoiceFunction.seqPrefix (Cw w) k S₀ =
      ⋃ (j : Fin (q w)) (_ : j.val < k), I.multiStageMenu q w j S := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hkLe
      have hk : k < q w := Nat.lt_of_succ_le hkLe
      have hPref := ih (Nat.le_of_lt hk)
      rw [ChoiceFunction.seqPrefix_succ_of_lt (Cw w) hk S₀, ← hStep k hk hPref, hPref]
      ext e; simp only [Set.mem_union, Set.mem_iUnion]; constructor
      · rintro (⟨j, hj, he⟩ | he)
        · exact ⟨j, Nat.lt_succ_of_lt hj, he⟩
        · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, he⟩
      · rintro ⟨j, hj, he⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | hEq
        · exact Or.inl ⟨j, hlt, he⟩
        · have hjEq : j = ⟨k, hk⟩ := Fin.ext hEq; exact Or.inr (hjEq ▸ he)
  exact ⟨hInd, fun j ↦ hStep j.val j.isLt (hInd j.val (Nat.le_of_lt j.isLt))⟩

private theorem seqPrefix_mono_le {X : Type*} {r : ℕ} (F : Fin r → ChoiceFunction X)
    {m n : ℕ} (hmn : m ≤ n) (hn : n ≤ r) (A : Set X) :
    ChoiceFunction.seqPrefix F m A ⊆ ChoiceFunction.seqPrefix F n A := by
  induction hmn with
  | refl => exact Set.Subset.rfl
  | @step l _ ih =>
    refine subset_trans (ih (Nat.le_of_succ_le hn)) ?_
    rw [ChoiceFunction.seqPrefix_succ_of_lt F (Nat.lt_of_succ_le hn)]; exact Set.subset_union_left

private theorem seqPrefix_union_singleton_eq_of_forall_notMem {X : Type*} {r : ℕ}
    (F : Fin r → ChoiceFunction X) (hPlott : ∀ j, (F j).IsPlott) {A : Set X} {e : X}
    {m : ℕ} (hm : m ≤ r)
    (hNotP : ∀ k : ℕ, k < m → e ∉ ChoiceFunction.seqPrefix F k A)
    (hNotF : ∀ (k : ℕ) (hk : k < r), k < m →
      e ∉ F ⟨k, hk⟩ ((A \ ChoiceFunction.seqPrefix F k A) ∪ {e})) :
    ChoiceFunction.seqPrefix F m (A ∪ {e}) = ChoiceFunction.seqPrefix F m A := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hk : k < r := Nat.lt_of_succ_le hm
    have hIH := ih (Nat.le_of_lt hk) (fun l hl ↦ hNotP l (Nat.lt_succ_of_lt hl))
      (fun l hl hlk ↦ hNotF l hl (Nat.lt_succ_of_lt hlk))
    have hDiff : (A ∪ {e}) \ ChoiceFunction.seqPrefix F k (A ∪ {e}) =
        (A \ ChoiceFunction.seqPrefix F k A) ∪ {e} := by
      rw [hIH, Set.union_sdiff_distrib, singleton_sdiff_eq_of_notMem (hNotP k (Nat.lt_succ_self k))]
    have hNotK := hNotF k hk (Nat.lt_succ_self k)
    have hSub : F ⟨k, hk⟩ ((A \ ChoiceFunction.seqPrefix F k A) ∪ {e}) ⊆
        A \ ChoiceFunction.seqPrefix F k A := fun x hx ↦
      ((F ⟨k, hk⟩).apply_subset _ hx).elim id fun hxe ↦
        False.elim (hNotK (Set.mem_singleton_iff.mp hxe ▸ hx))
    rw [ChoiceFunction.seqPrefix_succ_of_lt F hk (A ∪ {e}),
      ChoiceFunction.seqPrefix_succ_of_lt F hk A, hDiff, hIH,
      (hPlott ⟨k, hk⟩).cons.eq_of_subset hSub Set.subset_union_left]

/-- Projection stability for multi-worker multi-stage disaggregation: when workers do not interact
and `I.choice (Sum.inr w) = seqFin (Cw w)` for all `w : W`, `MultiDisaggContract.proj` maps every
stable set `S̃` of `multiDisaggProblem` bijectively onto a stable set `π '' S̃` of `I`. -/
theorem bijOn_proj_and_isStable_of_multiDisaggProblem
    (hCwSeq : ∀ w : W, I.choice (Sum.inr w) = ChoiceFunction.seqFin (Cw w))
    {S : Set (MultiDisaggContract I q)}
    (hStable : (I.multiDisaggProblem hNI q Cw hCwPlott).IsStable S) :
    Set.BijOn MultiDisaggContract.proj S (MultiDisaggContract.proj '' S) ∧
      I.IsStable (MultiDisaggContract.proj '' S) := by
  rcases ((I.multiDisaggProblem hNI q Cw hCwPlott).isStable_iff S).mp hStable with ⟨hAcc, hNoBlk⟩
  have hBij := I.bijOn_proj_of_forall_multi_inl hNI q Cw hCwPlott (fun m ↦ hAcc (Sum.inl m))
  refine ⟨hBij, (I.isStable_iff _).mpr ⟨fun a ↦ ?_, fun e hBlock ↦ ?_⟩⟩
  · cases a with
    | inl m =>
      exact ((I.isAcceptableFor_multi_inl_iff hNI q Cw hCwPlott m S).mp (hAcc (Sum.inl m))).2
    | inr w =>
      rcases I.multiDisagg_seqPrefix_and_stage_eq hNI q Cw hCwPlott hStable w with ⟨hPref, _⟩
      rw [isAcceptableFor_iff, ChoiceFunction.isAcceptable_iff, hCwSeq w,
        ← ChoiceFunction.seqPrefix_self, hPref (q w) le_rfl,
        I.agentMenu_inr_image_proj_of_nonInteracting q hNI w S]
      ext x; simp
  · rcases (I.isBlocking_iff _ e).mp hBlock with ⟨heNotS, hDes⟩
    have hFirmDes : ∀ (te : MultiDisaggContract I q) (m : M)
        (hm : (I.multiDisaggProblem hNI q Cw hCwPlott).participates (Sum.inl m) te), te.proj = e →
        (I.multiDisaggProblem hNI q Cw hCwPlott).IsDesirableFor (Sum.inl m) S te hm := by
      intro te m hm hpe; rw [isDesirableFor_multi_inl_iff]
      refine ⟨?_, fun b hbS hbp ↦ False.elim (heNotS ⟨b.val, hbS, hbp.trans hpe⟩)⟩
      subst e; exact hDes (Sum.inl m) _
    by_cases hwEx : ∃ w : W, I.participates (Sum.inr w) e
    · rcases hwEx with ⟨w, hw⟩
      let e₀ : I.AgentContract (Sum.inr w) := ⟨e, hw⟩
      let S₀ := I.agentMenu (Sum.inr w) (MultiDisaggContract.proj '' S)
      rcases I.multiDisagg_seqPrefix_and_stage_eq hNI q Cw hCwPlott hStable w with ⟨_, hStage⟩
      have hNotStage : ∀ j : Fin (q w), e₀ ∉ Cw w j (I.multiStageMenu q w j S ∪ {e₀}) :=
        fun j hIn ↦ hNoBlk (.clone w j e₀) <|
          ((I.multiDisaggProblem hNI q Cw hCwPlott).isBlocking_iff S _).mpr
            ⟨fun hj ↦ heNotS ⟨.clone w j e₀, hj, rfl⟩, fun a ha ↦ match a with
              | Sum.inl m => hFirmDes (.clone w j e₀) m ha rfl
              | Sum.inr ⟨w', j'⟩ => by
                rcases ha with ⟨_, hEq⟩; injection hEq with hw' _ _; subst hw'
                have hj' : j = j' := Fin.ext (congrArg MultiDisaggContract.stageIdx hEq)
                subst hj'
                exact (I.isDesirableFor_multi_inr_iff hNI q Cw hCwPlott w j S e₀ ⟨e₀, rfl⟩).mpr hIn⟩
      have heNotS₀ : e₀ ∉ S₀ := fun h0 ↦ heNotS ((I.mem_agentMenu_iff (Sum.inr w) _ e₀).mp h0)
      have hPrefEq := seqPrefix_union_singleton_eq_of_forall_notMem (Cw w) (hCwPlott w) le_rfl
        (fun k _ hp ↦ heNotS₀ (ChoiceFunction.seqPrefix_subset (Cw w) k S₀ hp))
        (fun k hk _ hIn ↦ hNotStage ⟨k, hk⟩ <| (hCwPlott w ⟨k, hk⟩).sub.mem_of_subset
          (Set.union_subset_union_left _
            (by rw [hStage ⟨k, hk⟩]; exact (Cw w ⟨k, hk⟩).apply_subset _))
          hIn (Set.mem_union_right _ (Set.mem_singleton e₀)))
      have hDesW : e₀ ∈ ChoiceFunction.seqFin (Cw w) (S₀ ∪ {e₀}) := by
        rw [← hCwSeq w]
        exact (ChoiceFunction.isDesirable_iff _ _ _).mp
          ((I.isDesirableFor_iff (Sum.inr w) _ e hw).mp (hDes (Sum.inr w) hw))
      rw [← ChoiceFunction.seqPrefix_self, hPrefEq, ChoiceFunction.seqPrefix_self] at hDesW
      exact heNotS₀ ((ChoiceFunction.seqFin (Cw w)).apply_subset S₀ hDesW)
    · refine hNoBlk (.rest ⟨e, fun w hw ↦ hwEx ⟨w, hw⟩⟩)
        (((I.multiDisaggProblem hNI q Cw hCwPlott).isBlocking_iff S _).mpr
          ⟨fun hr ↦ heNotS ⟨.rest ⟨e, _⟩, hr, rfl⟩, fun a ha ↦ match a with
            | Sum.inl m => hFirmDes _ m ha rfl
            | Sum.inr _ => by rcases ha with ⟨_, hEq⟩; cases hEq⟩)

/-- Canonical map `π_* : St(Ĩ) → St(I)` projecting stable systems of `multiDisaggProblem`
to `I`. -/
def multiDisaggPiStar
    (hCwSeq : ∀ w : W, I.choice (Sum.inr w) = ChoiceFunction.seqFin (Cw w)) :
    StableSystem (I.multiDisaggProblem hNI q Cw hCwPlott) → StableSystem I :=
  fun S ↦ ⟨MultiDisaggContract.proj '' S.contracts,
    (I.bijOn_proj_and_isStable_of_multiDisaggProblem hNI q Cw hCwPlott hCwSeq S.isStable).2⟩

theorem multiDisaggPiStar_def
    (hCwSeq : ∀ w : W, I.choice (Sum.inr w) = ChoiceFunction.seqFin (Cw w))
    (S : StableSystem (I.multiDisaggProblem hNI q Cw hCwPlott)) :
    I.multiDisaggPiStar hNI q Cw hCwPlott hCwSeq S =
      ⟨MultiDisaggContract.proj '' S.contracts,
        (I.bijOn_proj_and_isStable_of_multiDisaggProblem hNI q Cw hCwPlott hCwSeq S.isStable).2⟩ :=
  by rfl

@[simp, grind =] theorem multiDisaggPiStar_contracts
    (hCwSeq : ∀ w : W, I.choice (Sum.inr w) = ChoiceFunction.seqFin (Cw w))
    (S : StableSystem (I.multiDisaggProblem hNI q Cw hCwPlott)) :
    (I.multiDisaggPiStar hNI q Cw hCwPlott hCwSeq S).contracts =
      MultiDisaggContract.proj '' S.contracts := by rfl

/-- Canonical lift of a contract set `S ⊆ E` to `MultiDisaggContract I q`. -/
def multiDisaggLift (S : Set E) : Set (MultiDisaggContract I q) :=
  {te | match te with
    | .rest e => (e : E) ∈ S
    | .clone w j e =>
      e ∈ Cw w j (I.agentMenu (Sum.inr w) S \
        ChoiceFunction.seqPrefix (Cw w) j.val (I.agentMenu (Sum.inr w) S))}

theorem multiDisaggLift_def (S : Set E) :
    I.multiDisaggLift q Cw S =
      {te | match te with
        | .rest e => (e : E) ∈ S
        | .clone w j e =>
          e ∈ Cw w j (I.agentMenu (Sum.inr w) S \
            ChoiceFunction.seqPrefix (Cw w) j.val (I.agentMenu (Sum.inr w) S))} := by rfl

@[simp, grind =] theorem rest_mem_multiDisaggLift_iff (S : Set E)
    (e : {e : E // ∀ w : W, ¬ I.participates (Sum.inr w) e}) :
    MultiDisaggContract.rest e ∈ I.multiDisaggLift q Cw S ↔ (e : E) ∈ S := Iff.rfl

@[simp, grind =] theorem clone_mem_multiDisaggLift_iff (S : Set E) (w : W) (j : Fin (q w))
    (e : I.AgentContract (Sum.inr w)) :
    MultiDisaggContract.clone w j e ∈ I.multiDisaggLift q Cw S ↔
      e ∈ Cw w j (I.agentMenu (Sum.inr w) S \
        ChoiceFunction.seqPrefix (Cw w) j.val (I.agentMenu (Sum.inr w) S)) := Iff.rfl

private theorem bijOn_proj_multiDisaggLift (hNI' : I.WorkersNonInteracting)
    (hCwSeq : ∀ w : W, I.choice (Sum.inr w) = ChoiceFunction.seqFin (Cw w)) {S : Set E}
    (hAccW : ∀ w : W, I.IsAcceptableFor (Sum.inr w) S) :
    Set.BijOn MultiDisaggContract.proj (I.multiDisaggLift q Cw S) S := by
  have hSub := (Frame.workersNonInteracting_iff I.toFrame).mp hNI'
  refine ⟨fun te hte ↦ ?_, fun te₁ h₁ te₂ h₂ hp ↦ ?_, fun e heS ↦ ?_⟩
  · cases te with
    | rest _ => exact hte
    | clone w j ec =>
      exact (I.mem_agentMenu_iff (Sum.inr w) S ec).mp ((Cw w j).apply_subset _ hte).1
  · cases te₁ with
    | rest e₁ =>
      cases te₂ with
      | rest e₂ => exact congrArg MultiDisaggContract.rest (Subtype.ext hp)
      | clone w₂ _ e₂ => change e₁.val = e₂.val at hp; exact False.elim (e₁.2 w₂ (hp.symm ▸ e₂.2))
    | clone w₁ j₁ e₁ =>
      cases te₂ with
      | rest e₂ => change e₁.val = e₂.val at hp; exact False.elim (e₂.2 w₁ (hp ▸ e₁.2))
      | clone w₂ j₂ e₂ =>
        change e₁.val = e₂.val at hp
        have hw : w₁ = w₂ := hSub e₁.val e₁.2 (hp.symm ▸ e₂.2); subst hw
        have he : e₁ = e₂ := Subtype.ext hp; subst he
        by_cases hj : j₁ = j₂
        · subst hj; rfl
        · exact False.elim <| Set.disjoint_left.mp
            (ChoiceFunction.pairwise_disjoint_seqPrefix_stage (Cw w₁) _ hj) h₁ h₂
  · by_cases hwEx : ∃ w : W, I.participates (Sum.inr w) e
    · rcases hwEx with ⟨w, hw⟩
      have heMenu : (⟨e, hw⟩ : I.AgentContract (Sum.inr w)) ∈
          ChoiceFunction.seqFin (Cw w) (I.agentMenu (Sum.inr w) S) := by
        rw [← hCwSeq w, (hAccW w).choice_eq]; exact (I.mem_agentMenu_iff (Sum.inr w) S _).mpr heS
      rw [ChoiceFunction.seqFin_apply_eq_iUnion] at heMenu
      rcases Set.mem_iUnion.mp heMenu with ⟨j, hj⟩
      exact ⟨.clone w j ⟨e, hw⟩, hj, rfl⟩
    · exact ⟨.rest ⟨e, fun w hw ↦ hwEx ⟨w, hw⟩⟩, heS, rfl⟩

/-- Lifting any stable set `S` of `I` via `multiDisaggLift` yields a stable set of
`multiDisaggProblem`. -/
theorem isStable_multiDisaggLift
    (hCwSeq : ∀ w : W, I.choice (Sum.inr w) = ChoiceFunction.seqFin (Cw w)) {S : Set E}
    (hStable : I.IsStable S) :
    (I.multiDisaggProblem hNI q Cw hCwPlott).IsStable (I.multiDisaggLift q Cw S) := by
  have hNI' := (Frame.workersNonInteracting_iff I.toFrame).mp hNI
  rcases (I.isStable_iff S).mp hStable with ⟨hAccS, _⟩
  let S' := I.multiDisaggLift q Cw S
  have hBij := I.bijOn_proj_multiDisaggLift q Cw hNI hCwSeq (fun w ↦ hAccS (Sum.inr w))
  have hImg : MultiDisaggContract.proj '' S' = S := hBij.image_eq
  rw [isStable_iff_forall_mem_of_desirable]
  refine ⟨fun a ↦ ?_, fun te hDes ↦ ?_⟩
  · cases a with
    | inl m =>
      rw [isAcceptableFor_multi_inl_iff]
      refine ⟨⟨fun x hx ↦ ?_, fun x₁ h₁ x₂ h₂ hp ↦ Subtype.ext (hBij.injOn
        (((I.multiDisaggFrame hNI q).mem_agentMenu_iff _ S' x₁).mp h₁)
        (((I.multiDisaggFrame hNI q).mem_agentMenu_iff _ S' x₂).mp h₂) (congrArg Subtype.val hp)),
        ?_⟩, by rw [hImg]; exact hAccS (Sum.inl m)⟩
      · rw [hImg]
        exact (I.mem_agentMenu_iff (Sum.inl m) S _).mpr
          (hBij.mapsTo (((I.multiDisaggFrame hNI q).mem_agentMenu_iff _ S' x).mp hx))
      · rw [← image_multiFirmProj_agentMenu]; exact Set.surjOn_image _ _
    | inr wj => rw [isAcceptableFor_multi_inr_iff]; exact (hCwPlott wj.1 wj.2).idem _
  · have hDesFirm : ∀ (m : M) (hm : I.participates (Sum.inl m) te.proj),
        I.IsDesirableFor (Sum.inl m) S te.proj hm := fun m hm ↦ by
      have hMem := ((I.isDesirableFor_multi_inl_iff hNI q Cw hCwPlott m S' te hm).mp
        (hDes (Sum.inl m) hm)).1
      rwa [hImg] at hMem
    cases te with
    | rest er =>
      exact ((I.isStable_iff_forall_mem_of_desirable S).mp hStable).2 er.val fun a ha ↦
        match a with
        | Sum.inl m => hDesFirm m ha
        | Sum.inr w => False.elim (er.2 w ha)
    | clone w j e =>
      let S₀ := I.agentMenu (Sum.inr w) S
      have hMemOfSeq : e ∈ ChoiceFunction.seqFin (Cw w) (S₀ ∪ {e}) → e ∈ S₀ := fun hSeqE ↦
        (I.mem_agentMenu_iff (Sum.inr w) S e).mpr <|
          ((I.isStable_iff_forall_mem_of_desirable S).mp hStable).2 e.val fun a ha ↦
            match a with
            | Sum.inl m => hDesFirm m ha
            | Sum.inr w' => by
              have hw : w' = w := hNI' e.val ha e.2; subst hw
              rwa [isDesirableFor_iff, ChoiceFunction.isDesirable_iff, hCwSeq w']
      have hPrefMem : ∀ k : ℕ, k ≤ q w → ∀ x ∈ ChoiceFunction.seqPrefix (Cw w) k S₀,
          ∃ j' : Fin (q w), j'.val < k ∧
            x ∈ Cw w j' (S₀ \ ChoiceFunction.seqPrefix (Cw w) j'.val S₀) := by
        intro k; induction k with
        | zero => intro _ _ hx; simp at hx
        | succ k ih =>
          intro hkLe x hx
          have hk : k < q w := Nat.lt_of_succ_le hkLe
          rw [ChoiceFunction.seqPrefix_succ_of_lt (Cw w) hk S₀] at hx
          exact hx.elim (fun hp ↦ let ⟨j', hj', hxj'⟩ := ih (Nat.le_of_lt hk) x hp
            ⟨j', Nat.lt_succ_of_lt hj', hxj'⟩) (⟨⟨k, hk⟩, Nat.lt_succ_self k, ·⟩)
      have hNotPref : e ∉ ChoiceFunction.seqPrefix (Cw w) j.val S₀ := fun heP ↦ by
        rcases hPrefMem j.val (Nat.le_of_lt j.isLt) e heP with ⟨j', hj', hej'⟩
        rcases hNI.exists_firm_participates e.val with ⟨m, hm⟩
        have hle := ((I.isDesirableFor_multi_inl_iff hNI q Cw hCwPlott m S' (.clone w j e) hm).mp
          (hDes (Sum.inl m) hm)).2 ⟨.clone w j' e, hm⟩ hej' rfl
        change j.val ≤ j'.val at hle; omega
      have heCj : e ∈ Cw w j ((S₀ \ ChoiceFunction.seqPrefix (Cw w) j.val S₀) ∪ {e}) := by
        rw [← (hCwPlott w j).apply_union_left]
        exact (I.isDesirableFor_multi_inr_iff hNI q Cw hCwPlott w j S' e ⟨e, rfl⟩).mp
          (hDes (Sum.inr ⟨w, j⟩) ⟨e, rfl⟩)
      by_cases hePUnion : e ∈ ChoiceFunction.seqPrefix (Cw w) j.val (S₀ ∪ {e})
      · have heSeq : e ∈ ChoiceFunction.seqFin (Cw w) (S₀ ∪ {e}) := by
          rw [← ChoiceFunction.seqPrefix_self]
          exact seqPrefix_mono_le (Cw w) (Nat.le_of_lt j.isLt) le_rfl _ hePUnion
        have heS₀ := hMemOfSeq heSeq
        rw [Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr heS₀)] at hePUnion
        exact False.elim (hNotPref hePUnion)
      · have hPrefEq : ChoiceFunction.seqPrefix (Cw w) j.val (S₀ ∪ {e}) =
            ChoiceFunction.seqPrefix (Cw w) j.val S₀ := by
          have hInd : ∀ k : ℕ, k ≤ j.val →
              ChoiceFunction.seqPrefix (Cw w) k (S₀ ∪ {e}) =
                ChoiceFunction.seqPrefix (Cw w) k S₀ := by
            intro k; induction k with
            | zero => intro _; simp
            | succ k ih =>
              intro hkLe
              have hk : k < q w := lt_of_lt_of_le hkLe (Nat.le_of_lt j.isLt)
              have hIH := ih (Nat.le_of_succ_le hkLe)
              have heNotK : e ∉ ChoiceFunction.seqPrefix (Cw w) (k + 1) (S₀ ∪ {e}) := fun heK ↦
                hePUnion (seqPrefix_mono_le (Cw w) hkLe (Nat.le_of_lt j.isLt) _ heK)
              have heNotPk : e ∉ ChoiceFunction.seqPrefix (Cw w) k S₀ := fun hp ↦ heNotK <| by
                rw [ChoiceFunction.seqPrefix_succ_of_lt (Cw w) hk (S₀ ∪ {e}), hIH]
                exact Or.inl hp
              have hDiff : (S₀ ∪ {e}) \ ChoiceFunction.seqPrefix (Cw w) k (S₀ ∪ {e}) =
                  (S₀ \ ChoiceFunction.seqPrefix (Cw w) k S₀) ∪ {e} := by
                rw [hIH, Set.union_sdiff_distrib, singleton_sdiff_eq_of_notMem heNotPk]
              have heNotFk :
                  e ∉ Cw w ⟨k, hk⟩ ((S₀ \ ChoiceFunction.seqPrefix (Cw w) k S₀) ∪ {e}) :=
                fun hIn ↦ heNotK <| by
                  rw [ChoiceFunction.seqPrefix_succ_of_lt (Cw w) hk (S₀ ∪ {e}), hDiff]
                  exact Or.inr hIn
              have hSub : Cw w ⟨k, hk⟩ ((S₀ \ ChoiceFunction.seqPrefix (Cw w) k S₀) ∪ {e}) ⊆
                  S₀ \ ChoiceFunction.seqPrefix (Cw w) k S₀ := fun x hx ↦
                ((Cw w ⟨k, hk⟩).apply_subset _ hx).elim id fun hxe ↦
                  False.elim (heNotFk (Set.mem_singleton_iff.mp hxe ▸ hx))
              rw [ChoiceFunction.seqPrefix_succ_of_lt (Cw w) hk (S₀ ∪ {e}),
                ChoiceFunction.seqPrefix_succ_of_lt (Cw w) hk S₀, hDiff, hIH,
                (hCwPlott w ⟨k, hk⟩).cons.eq_of_subset hSub Set.subset_union_left]
          exact hInd j.val le_rfl
        have hDiffJ : (S₀ ∪ {e}) \ ChoiceFunction.seqPrefix (Cw w) j.val (S₀ ∪ {e}) =
            (S₀ \ ChoiceFunction.seqPrefix (Cw w) j.val S₀) ∪ {e} := by
          rw [hPrefEq, Set.union_sdiff_distrib, singleton_sdiff_eq_of_notMem hNotPref]
        have heSeq : e ∈ ChoiceFunction.seqFin (Cw w) (S₀ ∪ {e}) := by
          rw [ChoiceFunction.seqFin_apply_eq_iUnion]
          exact Set.mem_iUnion.mpr ⟨j, hDiffJ.symm ▸ heCj⟩
        have heS₀ := hMemOfSeq heSeq
        have heDiff : e ∈ S₀ \ ChoiceFunction.seqPrefix (Cw w) j.val S₀ := ⟨heS₀, hNotPref⟩
        rwa [Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr heDiff)] at heCj

/-- Under `∀ w, I.choice (Sum.inr w) = seqFin (Cw w)`, `multiDisaggPiStar` is bijective. -/
theorem bijective_multiDisaggPiStar
    (hCwSeq : ∀ w : W, I.choice (Sum.inr w) = ChoiceFunction.seqFin (Cw w)) :
    Function.Bijective (I.multiDisaggPiStar hNI q Cw hCwPlott hCwSeq) := by
  have hLeftInv : ∀ S : StableSystem (I.multiDisaggProblem hNI q Cw hCwPlott),
      I.multiDisaggLift q Cw (MultiDisaggContract.proj '' S.contracts) = S.contracts := fun S ↦ by
    ext te; cases te with
    | rest er =>
      change (er : E) ∈ MultiDisaggContract.proj '' S.contracts ↔ _
      simp only [Set.mem_image]
      refine ⟨fun ⟨te', hte', hp⟩ ↦ ?_, fun h ↦ ⟨.rest er, h, rfl⟩⟩
      cases te' with
      | rest er' => exact congrArg MultiDisaggContract.rest (Subtype.ext hp) ▸ hte'
      | clone w _ ec => change ec.val = er.val at hp; exact False.elim (er.2 w (hp ▸ ec.2))
    | clone w j ec =>
      rcases I.multiDisagg_seqPrefix_and_stage_eq hNI q Cw hCwPlott S.isStable w with ⟨_, hStage⟩
      change ec ∈ Cw w j _ ↔ MultiDisaggContract.clone w j ec ∈ S.contracts
      rw [← hStage j, mem_multiStageMenu_iff]
  refine ⟨fun S₁ S₂ hEq ↦ StableSystem.ext ?_, fun S ↦ ⟨⟨I.multiDisaggLift q Cw S.contracts,
    I.isStable_multiDisaggLift hNI q Cw hCwPlott hCwSeq S.isStable⟩,
    StableSystem.ext (I.bijOn_proj_multiDisaggLift q Cw hNI hCwSeq
      (fun w ↦ S.isAcceptableFor (Sum.inr w))).image_eq⟩⟩
  have hSetEq : MultiDisaggContract.proj '' S₁.contracts =
      MultiDisaggContract.proj '' S₂.contracts := congrArg StableSystem.contracts hEq
  rw [← hLeftInv S₁, hSetEq, hLeftInv S₂]

/-- Canonical equivalence `St(Ĩ) ≃ St(I)` between stable contract systems of `multiDisaggProblem`
and stable contract systems of `I`. -/
noncomputable def multiDisaggStableEquiv
    (hCwSeq : ∀ w : W, I.choice (Sum.inr w) = ChoiceFunction.seqFin (Cw w)) :
    StableSystem (I.multiDisaggProblem hNI q Cw hCwPlott) ≃ StableSystem I where
  toFun := I.multiDisaggPiStar hNI q Cw hCwPlott hCwSeq
  invFun S := ⟨I.multiDisaggLift q Cw S.contracts,
    I.isStable_multiDisaggLift hNI q Cw hCwPlott hCwSeq S.isStable⟩
  left_inv S := (I.bijective_multiDisaggPiStar hNI q Cw hCwPlott hCwSeq).1 <| StableSystem.ext <|
    (I.bijOn_proj_multiDisaggLift q Cw hNI hCwSeq fun w ↦
      (I.multiDisaggPiStar hNI q Cw hCwPlott hCwSeq S).isAcceptableFor (Sum.inr w)).image_eq
  right_inv S := StableSystem.ext
    (I.bijOn_proj_multiDisaggLift q Cw hNI hCwSeq
      (fun w ↦ S.isAcceptableFor (Sum.inr w))).image_eq

@[simp, grind =] theorem multiDisaggStableEquiv_apply_contracts
    (hCwSeq : ∀ w : W, I.choice (Sum.inr w) = ChoiceFunction.seqFin (Cw w))
    (S : StableSystem (I.multiDisaggProblem hNI q Cw hCwPlott)) :
    (I.multiDisaggStableEquiv hNI q Cw hCwPlott hCwSeq S).contracts =
      MultiDisaggContract.proj '' S.contracts := by rfl

@[simp, grind =] theorem multiDisaggStableEquiv_symm_apply_contracts
    (hCwSeq : ∀ w : W, I.choice (Sum.inr w) = ChoiceFunction.seqFin (Cw w)) (S : StableSystem I) :
    ((I.multiDisaggStableEquiv hNI q Cw hCwPlott hCwSeq).symm S).contracts =
      I.multiDisaggLift q Cw S.contracts := by rfl

/-- `multiDisaggPiStar` is monotone with respect to the firm-side Blair order on stable systems. -/
theorem monotone_multiDisaggPiStar
    (hCwSeq : ∀ w : W, I.choice (Sum.inr w) = ChoiceFunction.seqFin (Cw w)) :
    Monotone (I.multiDisaggPiStar hNI q Cw hCwPlott hCwSeq) :=
  fun _ _ hLe ↦ I.firmLe_of_multiDisaggProblem hNI q Cw hCwPlott hLe

/-- `multiDisaggStableEquiv` is monotone with respect to the firm-side Blair order on `St`. -/
theorem monotone_multiDisaggStableEquiv
    (hCwSeq : ∀ w : W, I.choice (Sum.inr w) = ChoiceFunction.seqFin (Cw w)) :
    Monotone (I.multiDisaggStableEquiv hNI q Cw hCwPlott hCwSeq) :=
  I.monotone_multiDisaggPiStar hNI q Cw hCwPlott hCwSeq

end MultiDisaggAPI

section LinearizeSequentialWorkers

variable (I : Problem (M ⊕ W) E)

/-- Chosen positive stage quota `q(w)` for a profile of sequential workers `W`. -/
noncomputable def sequentialWorkerQuota
    (hSeqW : ∀ w : W, I.IsSequentialAgent (Sum.inr w)) (w : W) : ℕ :=
  ((ChoiceFunction.isSequential_iff _).mp
    ((I.isSequentialAgent_iff (Sum.inr w)).mp (hSeqW w))).choose

private theorem sequentialWorkerQuota_spec
    (hSeqW : ∀ w : W, I.IsSequentialAgent (Sum.inr w)) (w : W) :
    0 < I.sequentialWorkerQuota hSeqW w ∧
      ∃ F : Fin (I.sequentialWorkerQuota hSeqW w) →
          ChoiceFunction (I.AgentContract (Sum.inr w)),
        (∀ i, (F i).IsLinear) ∧ I.choice (Sum.inr w) = ChoiceFunction.seqFin F :=
  (ChoiceFunction.isSequentialWithQuota_iff _ _).mp
    ((ChoiceFunction.isSequential_iff _).mp
      ((I.isSequentialAgent_iff (Sum.inr w)).mp (hSeqW w))).choose_spec

/-- Every sequential worker's chosen stage quota is strictly positive. -/
theorem sequentialWorkerQuota_pos
    (hSeqW : ∀ w : W, I.IsSequentialAgent (Sum.inr w)) (w : W) :
    0 < I.sequentialWorkerQuota hSeqW w :=
  (I.sequentialWorkerQuota_spec hSeqW w).1

/-- Chosen linear stage choice functions witnessing `I.choice (Sum.inr w) = seqFin (Cw w)`. -/
noncomputable def sequentialWorkerStageCF
    (hSeqW : ∀ w : W, I.IsSequentialAgent (Sum.inr w)) (w : W) :
    Fin (I.sequentialWorkerQuota hSeqW w) → ChoiceFunction (I.AgentContract (Sum.inr w)) :=
  (I.sequentialWorkerQuota_spec hSeqW w).2.choose

/-- Each chosen stage choice function of a sequential worker is linear. -/
theorem sequentialWorkerStageCF_isLinear
    (hSeqW : ∀ w : W, I.IsSequentialAgent (Sum.inr w)) (w : W)
    (j : Fin (I.sequentialWorkerQuota hSeqW w)) :
    (I.sequentialWorkerStageCF hSeqW w j).IsLinear :=
  (I.sequentialWorkerQuota_spec hSeqW w).2.choose_spec.1 j

/-- Each sequential worker's choice function equals the sequential composition of its chosen linear
stage choice functions. -/
theorem choice_inr_eq_seqFin_sequentialWorkerStageCF
    (hSeqW : ∀ w : W, I.IsSequentialAgent (Sum.inr w)) (w : W) :
    I.choice (Sum.inr w) = ChoiceFunction.seqFin (I.sequentialWorkerStageCF hSeqW w) :=
  (I.sequentialWorkerQuota_spec hSeqW w).2.choose_spec.2

/-- Canonical disaggregated problem linearizing all sequential, non-interacting workers `W` on a
finite contract set `E`: every worker `w : W` is replaced by `sequentialWorkerQuota hSeqW w`
prioritized linear subagents while firms `M` keep their fiber-integrated choice functions. -/
@[expose]
noncomputable def linearizeSequentialWorkers [Finite E] (hNI : I.WorkersNonInteracting)
    (hSeqW : ∀ w : W, I.IsSequentialAgent (Sum.inr w)) :
    Problem (M ⊕ MultiDisaggWorker W (I.sequentialWorkerQuota hSeqW))
      (MultiDisaggContract I (I.sequentialWorkerQuota hSeqW)) :=
  I.multiDisaggProblem hNI (I.sequentialWorkerQuota hSeqW) (I.sequentialWorkerStageCF hSeqW)
    (fun w j ↦ (I.sequentialWorkerStageCF_isLinear hSeqW w j).isPlott)

theorem linearizeSequentialWorkers_def [Finite E] (hNI : I.WorkersNonInteracting)
    (hSeqW : ∀ w : W, I.IsSequentialAgent (Sum.inr w)) :
    I.linearizeSequentialWorkers hNI hSeqW =
      I.multiDisaggProblem hNI (I.sequentialWorkerQuota hSeqW) (I.sequentialWorkerStageCF hSeqW)
        (fun w j ↦ (I.sequentialWorkerStageCF_isLinear hSeqW w j).isPlott) := by rfl

/-- Linearizing sequential workers preserves bipartiteness between `M` and the worker side. -/
theorem linearizeSequentialWorkers_isBipartite [Finite E] (hBip : I.IsBipartite)
    (hSeqW : ∀ w : W, I.IsSequentialAgent (Sum.inr w)) :
    (I.linearizeSequentialWorkers hBip.workersNonInteracting hSeqW).IsBipartite :=
  I.multiDisaggProblem_isBipartite _ _ _ hBip

/-- Linearizing sequential workers preserves cardinal monotonicity for every firm `Sum.inl m`. -/
theorem linearizeSequentialWorkers_isCardinallyMonotoneAgent_inl [Finite E]
    (hNI : I.WorkersNonInteracting) (hSeqW : ∀ w : W, I.IsSequentialAgent (Sum.inr w)) {m : M}
    (hCM : I.IsCardinallyMonotoneAgent (Sum.inl m)) :
    (I.linearizeSequentialWorkers hNI hSeqW).IsCardinallyMonotoneAgent (Sum.inl m) :=
  I.multiDisaggProblem_isCardinallyMonotoneAgent_inl hNI _ _ _ hCM

/-- Linearizing sequential workers preserves linearity for every firm `Sum.inl m`. -/
theorem linearizeSequentialWorkers_isLinearAgent_inl [Finite E]
    (hNI : I.WorkersNonInteracting) (hSeqW : ∀ w : W, I.IsSequentialAgent (Sum.inr w)) {m : M}
    (hLin : I.IsLinearAgent (Sum.inl m)) :
    (I.linearizeSequentialWorkers hNI hSeqW).IsLinearAgent (Sum.inl m) :=
  I.multiDisaggProblem_isLinearAgent_inl hNI _ _ _ hLin

/-- Every worker subagent in `linearizeSequentialWorkers` is a linear agent. -/
theorem linearizeSequentialWorkers_isLinearAgent_inr [Finite E] (hNI : I.WorkersNonInteracting)
    (hSeqW : ∀ w : W, I.IsSequentialAgent (Sum.inr w))
    (wj : MultiDisaggWorker W (I.sequentialWorkerQuota hSeqW)) :
    (I.linearizeSequentialWorkers hNI hSeqW).IsLinearAgent (Sum.inr wj) :=
  I.multiDisaggProblem_isLinearAgent_inr hNI _ _ _
    (I.sequentialWorkerStageCF_isLinear hSeqW wj.1 wj.2)

/-- Canonical stability equivalence `St(linearizeSequentialWorkers) ≃ St(I)`. -/
noncomputable def linearizeSequentialWorkers_stableEquiv
    [Finite E] (hNI : I.WorkersNonInteracting)
    (hSeqW : ∀ w : W, I.IsSequentialAgent (Sum.inr w)) :
    StableSystem (I.linearizeSequentialWorkers hNI hSeqW) ≃ StableSystem I :=
  I.multiDisaggStableEquiv hNI _ _ _ (I.choice_inr_eq_seqFin_sequentialWorkerStageCF hSeqW)

@[simp, grind =] theorem linearizeSequentialWorkers_stableEquiv_apply_contracts
    [Finite E] (hNI : I.WorkersNonInteracting)
    (hSeqW : ∀ w : W, I.IsSequentialAgent (Sum.inr w))
    (S : StableSystem (I.linearizeSequentialWorkers hNI hSeqW)) :
    (I.linearizeSequentialWorkers_stableEquiv hNI hSeqW S).contracts =
      MultiDisaggContract.proj '' S.contracts := by rfl

@[simp, grind =] theorem linearizeSequentialWorkers_stableEquiv_symm_apply_contracts
    [Finite E] (hNI : I.WorkersNonInteracting)
    (hSeqW : ∀ w : W, I.IsSequentialAgent (Sum.inr w)) (S : StableSystem I) :
    ((I.linearizeSequentialWorkers_stableEquiv hNI hSeqW).symm S).contracts =
      I.multiDisaggLift (I.sequentialWorkerQuota hSeqW) (I.sequentialWorkerStageCF hSeqW)
        S.contracts := by rfl

/-- `linearizeSequentialWorkers_stableEquiv` is monotone with respect to the firm-side Blair
order. -/
theorem monotone_linearizeSequentialWorkers_stableEquiv [Finite E] (hNI : I.WorkersNonInteracting)
    (hSeqW : ∀ w : W, I.IsSequentialAgent (Sum.inr w)) :
    Monotone (I.linearizeSequentialWorkers_stableEquiv hNI hSeqW) :=
  I.monotone_multiDisaggStableEquiv hNI _ _ _
    (I.choice_inr_eq_seqFin_sequentialWorkerStageCF hSeqW)

end LinearizeSequentialWorkers

end MultiStage

end Problem

end Papers.arxiv_2401_00748
