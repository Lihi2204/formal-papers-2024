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

/-!
# Worker Deletion, Gale–Shapley Insertion, and Loner Phenomena

This module formalizes worker deletion `I(-w₀)`, well-founded inductive Gale–Shapley worker
insertion and existence of stable contract systems for finite bipartite Plott stability problems
with linear workers and cardinally monotone firms, and the three-contract loner diagram example
exhibiting initiator loner termination and strict expansion of the stable set upon deleting an
unmatched worker under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_00748.Frame.deleteWorker`, `Papers.arxiv_2401_00748.Problem.deleteWorker`,
  `Papers.arxiv_2401_00748.Problem.IsStableWithout`,
  `Papers.arxiv_2401_00748.Problem.deleteWorkerStableEquiv`: deleted-worker problem `I(-w₀)` and
  equivalence with ambient contract sets disjoint from `E(w₀)` and unblocked outside `E(w₀)`.
* `Papers.arxiv_2401_00748.Problem.interestedContracts`,
  `Papers.arxiv_2401_00748.Problem.bestInterestedContract`,
  `Papers.arxiv_2401_00748.Problem.insertWorkerFrom`,
  `Papers.arxiv_2401_00748.Problem.insertWorker`,
  `Papers.arxiv_2401_00748.Problem.firmLe_insertWorker`,
  `Papers.arxiv_2401_00748.Problem.nonempty_stableSystem_of_bipartite`: Gale–Shapley worker
  insertion, firm-Blair monotonicity `S₀ ≼_M S`, and inductive existence of stable contract
  systems.
* `Papers.arxiv_2401_00748.lonerProblem`, `Papers.arxiv_2401_00748.lonerProblem_isStable_iff`,
  `Papers.arxiv_2401_00748.lonerProblem_isStableWithout_w0_iff`,
  `Papers.arxiv_2401_00748.lonerProblem_ncard_stableSystem_lt_deleteWorker`,
  `Papers.arxiv_2401_00748.lonerProblem_insertWorker_r_trace_and_loner`,
  `Papers.arxiv_2401_00748.lonerProblem_insertWorker_r_loner`: three-contract loner diagram,
  trajectory `{r} ↦ {e} ↦ {l}`, initiator loner phenomenon, and strict expansion of `St` from `1`
  to `2` upon deleting `w₀`.

## Source correspondence

* Section 3 of `arXiv:2401.00748v1` (`sequent-3.tex`, lines 158–209):
  worker deletion `I(-w₀)`, Situations 0–2, finite termination via strict firm-Blair improvement,
  `S₀ ≼_M S`, inductive existence of stable systems, and the three-contract loner diagram.
* Section 5 of `arXiv:2401.00748v1` (`sequent-3.tex`, line 334):
  strict expansion of `St` upon deleting an unmatched worker
  (`lonerProblem_ncard_stableSystem_lt_deleteWorker`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_00748

/-! ### Injective Restriction of Choice Functions and Worker Deletion `I(-w₀)` -/

section ComapInj

private def comapInjChoice {X Y : Type*} (f : Y → X) (hf : Function.Injective f)
    (C : ChoiceFunction X) : ChoiceFunction Y where
  choice B := f ⁻¹' C (f '' B)
  subset_self B _ hy := by rcases C.apply_subset (f '' B) hy with ⟨_, hy', h⟩; exact hf h ▸ hy'

@[simp] private theorem comapInjChoice_apply {X Y : Type*} (f : Y → X) (hf : Function.Injective f)
    (C : ChoiceFunction X) (B : Set Y) : comapInjChoice f hf C B = f ⁻¹' C (f '' B) := by rfl

private theorem image_comapInjChoice {X Y : Type*} {f : Y → X} (hf : Function.Injective f)
    (C : ChoiceFunction X) (B : Set Y) : f '' comapInjChoice f hf C B = C (f '' B) := by
  ext x; refine ⟨fun ⟨_, hy, hEq⟩ ↦ hEq ▸ hy, fun hx ↦ ?_⟩
  rcases C.apply_subset (f '' B) hx with ⟨y, _, rfl⟩; exact ⟨y, hx, rfl⟩

private theorem isPlott_comapInjChoice {X Y : Type*} {f : Y → X} (hf : Function.Injective f)
    {C : ChoiceFunction X} (hC : C.IsPlott) : (comapInjChoice f hf C).IsPlott := by
  rw [ChoiceFunction.isPlott_iff, ChoiceFunction.isConsistent_iff,
    ChoiceFunction.isSubstitutable_iff] at hC ⊢
  refine ⟨fun A B hCAB hBA ↦ ?_,
    fun _ _ hBA y ⟨hyA, hyB⟩ ↦ hC.2 (Set.image_mono hBA) ⟨hyA, ⟨y, hyB, rfl⟩⟩⟩
  simp only [comapInjChoice_apply,
    hC.1 (image_comapInjChoice hf C A ▸ Set.image_mono hCAB) (Set.image_mono hBA)]

private theorem isLinear_comapInjChoice {X Y : Type*} {f : Y → X} (hf : Function.Injective f)
    {C : ChoiceFunction X} (hC : C.IsLinear) : (comapInjChoice f hf C).IsLinear := by
  classical
  rw [ChoiceFunction.isLinear_iff] at hC ⊢; rcases hC with ⟨l, rfl⟩
  refine ⟨LinearOrder.lift' f hf, ?_⟩; ext B y
  simp only [comapInjChoice_apply, Set.mem_preimage, ChoiceFunction.mem_ofLinearOrder_iff,
    hf.mem_set_image]
  exact ⟨fun ⟨hyB, hTop⟩ ↦ ⟨hyB, fun b hb ↦ hTop (f b) ⟨b, hb, rfl⟩⟩,
    fun ⟨hyB, hTop⟩ ↦ ⟨hyB, by rintro _ ⟨b, hb, rfl⟩; exact hTop b hb⟩⟩

private theorem isCardinallyMonotone_comapInjChoice {X Y : Type*} {f : Y → X}
    (hf : Function.Injective f) {C : ChoiceFunction X} (hC : C.IsCardinallyMonotone) :
    (comapInjChoice f hf C).IsCardinallyMonotone := by
  rw [ChoiceFunction.isCardinallyMonotone_iff] at hC ⊢; intro A B hAB
  rw [← hf.encard_image, image_comapInjChoice hf C A,
    ← hf.encard_image (comapInjChoice f hf C B), image_comapInjChoice hf C B]
  exact hC (Set.image_mono hAB)

private theorem isAcceptable_comapInjChoice_iff {X Y : Type*} {f : Y → X}
    {hf : Function.Injective f} {C : ChoiceFunction X} {B : Set Y} :
    (comapInjChoice f hf C).IsAcceptable B ↔ C.IsAcceptable (f '' B) := by
  rw [ChoiceFunction.isAcceptable_iff, ChoiceFunction.isAcceptable_iff]
  exact ⟨fun h ↦ by rw [← image_comapInjChoice hf C B, h],
    fun h ↦ by rw [comapInjChoice_apply, h, Set.preimage_image_eq B hf]⟩

private theorem isDesirable_comapInjChoice_iff {X Y : Type*} {f : Y → X}
    {hf : Function.Injective f} {C : ChoiceFunction X} {B : Set Y} {y : Y} :
    (comapInjChoice f hf C).IsDesirable B y ↔ C.IsDesirable (f '' B) (f y) := by
  rw [ChoiceFunction.isDesirable_iff, ChoiceFunction.isDesirable_iff, comapInjChoice_apply,
    Set.mem_preimage, Set.image_union, Set.image_singleton]

end ComapInj

namespace Frame

variable {M W E : Type*}

/-- Delete worker `w₀ : W` and its contract bouquet `E(w₀)` from a partitioned frame on `M ⊕ W`. -/
@[expose] def deleteWorker (F : Frame (M ⊕ W) E) (w₀ : W) :
    Frame (M ⊕ {w : W // w ≠ w₀}) {e : E // ¬ F.participates (Sum.inr w₀) e} where
  participates a e := F.participates (Sum.map id Subtype.val a) e.val
  exists_ne_participates := by
    intro e; rcases F.exists_ne_participates e.val with ⟨a₁, a₂, hne, ha₁, ha₂⟩
    let lift : ∀ a : M ⊕ W, F.participates a e.val → M ⊕ {w : W // w ≠ w₀}
      | Sum.inl m, _ => Sum.inl m
      | Sum.inr w, hw => Sum.inr ⟨w, fun hEq ↦ e.property (hEq ▸ hw)⟩
    have hMap : ∀ (a : M ⊕ W) (ha : F.participates a e.val),
        Sum.map id Subtype.val (lift a ha) = a := by rintro (m | w) _ <;> rfl
    exact ⟨lift a₁ ha₁, lift a₂ ha₂, fun hEq ↦ hne (by rw [← hMap a₁ ha₁, ← hMap a₂ ha₂, hEq]),
      (hMap a₁ ha₁).symm ▸ ha₁, (hMap a₂ ha₂).symm ▸ ha₂⟩

/-- Participation relation of `F.deleteWorker w₀`. -/
theorem deleteWorker_def (F : Frame (M ⊕ W) E) (w₀ : W) :
    (F.deleteWorker w₀).participates =
      fun a e ↦ F.participates (Sum.map id Subtype.val a) e.val := by rfl

/-- Firm participation in `F.deleteWorker w₀` agrees with participation in `F`. -/
@[simp, grind =] theorem participates_deleteWorker_inl (F : Frame (M ⊕ W) E) (w₀ : W) (m : M)
    (e : {e : E // ¬ F.participates (Sum.inr w₀) e}) :
    (F.deleteWorker w₀).participates (Sum.inl m) e ↔ F.participates (Sum.inl m) e.val := Iff.rfl

/-- Remaining-worker participation in `F.deleteWorker w₀` agrees with participation in `F`. -/
@[simp, grind =] theorem participates_deleteWorker_inr (F : Frame (M ⊕ W) E) (w₀ : W)
    (w : {w : W // w ≠ w₀}) (e : {e : E // ¬ F.participates (Sum.inr w₀) e}) :
    (F.deleteWorker w₀).participates (Sum.inr w) e ↔ F.participates (Sum.inr w.val) e.val := Iff.rfl

private def deleteWorkerContractEmbed (F : Frame (M ⊕ W) E) (w₀ : W)
    (a : M ⊕ {w : W // w ≠ w₀}) (x : (F.deleteWorker w₀).AgentContract a) :
    F.AgentContract (Sum.map id Subtype.val a) := ⟨x.val.val, x.property⟩
private theorem injective_deleteWorkerContractEmbed (F : Frame (M ⊕ W) E) (w₀ : W)
    (a : M ⊕ {w : W // w ≠ w₀}) : Function.Injective (F.deleteWorkerContractEmbed w₀ a) :=
  fun _ _ hEq ↦ Subtype.ext (Subtype.ext (congrArg (fun z : F.AgentContract _ ↦ z.val) hEq))
private theorem image_deleteWorkerContractEmbed_agentMenu (F : Frame (M ⊕ W) E) (w₀ : W)
    (a : M ⊕ {w : W // w ≠ w₀}) (T : Set {e : E // ¬ F.participates (Sum.inr w₀) e}) :
    F.deleteWorkerContractEmbed w₀ a '' (F.deleteWorker w₀).agentMenu a T =
      F.agentMenu (Sum.map id Subtype.val a) (Subtype.val '' T) := by
  ext ⟨e, ha⟩; simp only [Set.mem_image, Frame.mem_agentMenu_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨⟨⟨e', he'⟩, _⟩, hT, hEq⟩; cases hEq; exact ⟨⟨e', he'⟩, hT, rfl⟩
  · rintro ⟨⟨e', he'⟩, hT, rfl⟩; exact ⟨⟨⟨e', he'⟩, ha⟩, hT, rfl⟩

/-- Deleting a worker preserves bipartiteness of a frame. -/
theorem IsBipartite.deleteWorker {F : Frame (M ⊕ W) E} (hBip : F.IsBipartite) (w₀ : W) :
    (F.deleteWorker w₀).IsBipartite := (Frame.isBipartite_iff _).mpr fun e ↦
  ⟨(F.isBipartite_iff.mp hBip e.val).1, ⟨⟨hBip.worker e.val,
    fun hEq ↦ e.property (hBip.participates_inr_iff.mpr hEq.symm)⟩, hBip.participates_worker e.val,
    fun ⟨_, _⟩ hw' ↦ Subtype.ext (hBip.participates_inr_iff.mp hw')⟩⟩

/-- Firm endpoint of a contract in `F.deleteWorker w₀`. -/
@[simp, grind =] theorem IsBipartite.firm_deleteWorker {F : Frame (M ⊕ W) E} (hBip : F.IsBipartite)
    (w₀ : W) (e : {e : E // ¬ F.participates (Sum.inr w₀) e}) :
    (hBip.deleteWorker w₀).firm e = hBip.firm e.val :=
  ((hBip.deleteWorker w₀).participates_inl_iff.mp (hBip.participates_firm e.val)).symm

/-- Worker endpoint of a contract in `F.deleteWorker w₀`. -/
@[simp, grind =] theorem IsBipartite.val_worker_deleteWorker {F : Frame (M ⊕ W) E}
    (hBip : F.IsBipartite) (w₀ : W) (e : {e : E // ¬ F.participates (Sum.inr w₀) e}) :
    ((hBip.deleteWorker w₀).worker e).val = hBip.worker e.val :=
  hBip.participates_inr_iff.mp ((hBip.deleteWorker w₀).participates_worker e)

/-- Deleting an active worker strictly decreases the cardinality of `activeWorkers`. -/
theorem IsBipartite.card_activeWorkers_deleteWorker_lt [Finite E] {F : Frame (M ⊕ W) E}
    (hBip : F.IsBipartite) {w₀ : W} (hw₀ : w₀ ∈ hBip.activeWorkers) :
    (hBip.deleteWorker w₀).activeWorkers.card < hBip.activeWorkers.card := by
  classical
  have hSub : (hBip.deleteWorker w₀).activeWorkers.image Subtype.val ⊆
      hBip.activeWorkers.erase w₀ := fun w hw ↦ by
    rcases Finset.mem_image.mp hw with ⟨w', hw'Mem, rfl⟩
    rcases (hBip.deleteWorker w₀).mem_activeWorkers_iff.mp hw'Mem with ⟨e, he⟩
    exact Finset.mem_erase.mpr ⟨w'.property,
      hBip.mem_activeWorkers_iff.mpr ⟨e.val, by rw [← hBip.val_worker_deleteWorker w₀ e, he]⟩⟩
  rw [← Finset.card_image_of_injective (hBip.deleteWorker w₀).activeWorkers Subtype.val_injective]
  exact lt_of_le_of_lt (Finset.card_le_card hSub) (Finset.card_erase_lt_of_mem hw₀)

end Frame

namespace Problem

variable {M W E : Type*}

/-- The stability problem `I(-w₀)` obtained by deleting worker `w₀ : W` and its contract bouquet
`E(w₀)`, restricting every remaining agent's choice function to contracts outside `E(w₀)`. -/
def deleteWorker (I : Problem (M ⊕ W) E) (w₀ : W) :
    Problem (M ⊕ {w : W // w ≠ w₀}) {e : E // ¬ I.participates (Sum.inr w₀) e} where
  toFrame := I.toFrame.deleteWorker w₀
  choice a := comapInjChoice (I.toFrame.deleteWorkerContractEmbed w₀ a)
    (I.toFrame.injective_deleteWorkerContractEmbed w₀ a) (I.choice (Sum.map id Subtype.val a))
  isPlott a := isPlott_comapInjChoice (I.toFrame.injective_deleteWorkerContractEmbed w₀ a)
    (I.isPlott (Sum.map id Subtype.val a))

/-- Underlying frame of `I.deleteWorker w₀`. -/
@[simp, grind =] theorem toFrame_deleteWorker (I : Problem (M ⊕ W) E) (w₀ : W) :
    (I.deleteWorker w₀).toFrame = I.toFrame.deleteWorker w₀ := by rfl

/-- Deleting worker `w₀` preserves bipartiteness of a stability problem. -/
theorem isBipartite_deleteWorker {I : Problem (M ⊕ W) E} (hBip : I.IsBipartite) (w₀ : W) :
    (I.deleteWorker w₀).IsBipartite := hBip.deleteWorker w₀

/-- Deleting worker `w₀` preserves linearity of every agent. -/
theorem IsLinearAgent.deleteWorker {I : Problem (M ⊕ W) E} (w₀ : W)
    {a : M ⊕ {w : W // w ≠ w₀}} (hLin : I.IsLinearAgent (Sum.map id Subtype.val a)) :
    (I.deleteWorker w₀).IsLinearAgent a :=
  (Problem.isLinearAgent_iff _ _).mpr (isLinear_comapInjChoice
    (I.toFrame.injective_deleteWorkerContractEmbed w₀ a) ((I.isLinearAgent_iff _).mp hLin))

/-- Deleting worker `w₀` preserves linearity of every remaining worker. -/
theorem IsLinearAgent.deleteWorker_inr {I : Problem (M ⊕ W) E} (w₀ : W)
    {w : {w : W // w ≠ w₀}} (hLin : I.IsLinearAgent (Sum.inr w.val)) :
    (I.deleteWorker w₀).IsLinearAgent (Sum.inr w) := hLin.deleteWorker w₀ (a := Sum.inr w)

/-- Deleting worker `w₀` preserves cardinal monotonicity of every agent. -/
theorem IsCardinallyMonotoneAgent.deleteWorker {I : Problem (M ⊕ W) E} (w₀ : W)
    {a : M ⊕ {w : W // w ≠ w₀}} (hCard : I.IsCardinallyMonotoneAgent (Sum.map id Subtype.val a)) :
    (I.deleteWorker w₀).IsCardinallyMonotoneAgent a :=
  (Problem.isCardinallyMonotoneAgent_iff _ _).mpr (isCardinallyMonotone_comapInjChoice
    (I.toFrame.injective_deleteWorkerContractEmbed w₀ a)
    ((I.isCardinallyMonotoneAgent_iff _).mp hCard))

/-- Deleting worker `w₀` preserves cardinal monotonicity of every firm. -/
theorem IsCardinallyMonotoneAgent.deleteWorker_inl {I : Problem (M ⊕ W) E} (w₀ : W)
    {m : M} (hCard : I.IsCardinallyMonotoneAgent (Sum.inl m)) :
    (I.deleteWorker w₀).IsCardinallyMonotoneAgent (Sum.inl m) :=
  hCard.deleteWorker w₀ (a := Sum.inl m)

/-- Subset characterization of stability in `I(-w₀)`: `S₀ ⊆ E` is disjoint from `E(w₀)`, acceptable
for all agents in `I`, and unblocked by every contract outside `E(w₀)`. -/
@[expose] def IsStableWithout (I : Problem (M ⊕ W) E) (w₀ : W) (S₀ : Set E) : Prop :=
  Disjoint S₀ (I.contractsOf (Sum.inr w₀)) ∧ (∀ a : M ⊕ W, I.IsAcceptableFor a S₀) ∧
    ∀ e : E, ¬ I.participates (Sum.inr w₀) e → ¬ I.IsBlocking S₀ e

/-- Definitional unfolding of `IsStableWithout`. -/
theorem isStableWithout_def (I : Problem (M ⊕ W) E) (w₀ : W) (S₀ : Set E) :
    I.IsStableWithout w₀ S₀ = (Disjoint S₀ (I.contractsOf (Sum.inr w₀)) ∧
      (∀ a : M ⊕ W, I.IsAcceptableFor a S₀) ∧
      ∀ e : E, ¬ I.participates (Sum.inr w₀) e → ¬ I.IsBlocking S₀ e) := by rfl

/-- Logical characterization of `IsStableWithout`. -/
@[simp, grind =] theorem isStableWithout_iff (I : Problem (M ⊕ W) E) (w₀ : W) (S₀ : Set E) :
    I.IsStableWithout w₀ S₀ ↔ Disjoint S₀ (I.contractsOf (Sum.inr w₀)) ∧
      (∀ a : M ⊕ W, I.IsAcceptableFor a S₀) ∧
      ∀ e : E, ¬ I.participates (Sum.inr w₀) e → ¬ I.IsBlocking S₀ e := Iff.rfl

/-- Disjointness of `S₀` from `E(w₀)` when `I.IsStableWithout w₀ S₀` holds. -/
theorem IsStableWithout.disjoint {I : Problem (M ⊕ W) E} {w₀ : W} {S₀ : Set E}
    (h : I.IsStableWithout w₀ S₀) : Disjoint S₀ (I.contractsOf (Sum.inr w₀)) := h.1

/-- Agent acceptability of `S₀` when `I.IsStableWithout w₀ S₀` holds. -/
theorem IsStableWithout.isAcceptableFor {I : Problem (M ⊕ W) E} {w₀ : W} {S₀ : Set E}
    (h : I.IsStableWithout w₀ S₀) (a : M ⊕ W) : I.IsAcceptableFor a S₀ := h.2.1 a

/-- Non-blocking of `S₀` outside `E(w₀)` when `I.IsStableWithout w₀ S₀` holds. -/
theorem IsStableWithout.not_isBlocking {I : Problem (M ⊕ W) E} {w₀ : W} {S₀ : Set E}
    (h : I.IsStableWithout w₀ S₀) {e : E} (he : ¬ I.participates (Sum.inr w₀) e) :
    ¬ I.IsBlocking S₀ e := h.2.2 e he

/-- If `S₀` is disjoint from `E(w₀)`, `w₀`'s restricted menu `S₀(w₀)` is empty. -/
theorem agentMenu_inr_eq_empty_of_disjoint (I : Problem (M ⊕ W) E) {w₀ : W} {S₀ : Set E}
    (hDisj : Disjoint S₀ (I.contractsOf (Sum.inr w₀))) : I.agentMenu (Sum.inr w₀) S₀ = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun ⟨_, hw₀⟩ heS₀ ↦ Set.disjoint_left.mp hDisj
    ((I.mem_agentMenu_iff _ _ _).mp heS₀) ((I.mem_contractsOf_iff _ _).mpr hw₀)

/-- Stability of `T` in `I.deleteWorker w₀` is equivalent to `I.IsStableWithout w₀` on the ambient
image `Subtype.val '' T`. -/
theorem isStable_deleteWorker_iff (I : Problem (M ⊕ W) E) (w₀ : W)
    (T : Set {e : E // ¬ I.participates (Sum.inr w₀) e}) :
    (I.deleteWorker w₀).IsStable T ↔ I.IsStableWithout w₀ (Subtype.val '' T) := by
  classical
  have hDisj : Disjoint (Subtype.val '' T) (I.contractsOf (Sum.inr w₀)) :=
    Set.disjoint_left.mpr fun _ ⟨e, _, hEq⟩ heW₀ ↦
      e.property (hEq ▸ (I.mem_contractsOf_iff _ _).mp heW₀)
  have hAccAgent : ∀ a' : M ⊕ {w : W // w ≠ w₀}, (I.deleteWorker w₀).IsAcceptableFor a' T ↔
      I.IsAcceptableFor (Sum.map id Subtype.val a') (Subtype.val '' T) := fun a' ↦
    ((I.deleteWorker w₀).isAcceptableFor_iff a' T).trans ((isAcceptable_comapInjChoice_iff
      (hf := I.toFrame.injective_deleteWorkerContractEmbed w₀ a')).trans
      ((Eq.to_iff (congrArg (I.choice _).IsAcceptable
        (I.toFrame.image_deleteWorkerContractEmbed_agentMenu w₀ a' T))).trans
        (I.isAcceptableFor_iff _ _).symm))
  have hAcc : (∀ a' : M ⊕ {w : W // w ≠ w₀}, (I.deleteWorker w₀).IsAcceptableFor a' T) ↔
      ∀ a : M ⊕ W, I.IsAcceptableFor a (Subtype.val '' T) :=
    ⟨fun h a ↦ a.casesOn (fun m ↦ (hAccAgent (Sum.inl m)).mp (h (Sum.inl m))) fun w ↦
      if hw : w = w₀ then by
        subst hw; rw [Problem.isAcceptableFor_iff, I.agentMenu_inr_eq_empty_of_disjoint hDisj]
        exact (I.choice _).isAcceptable_empty
      else (hAccAgent (Sum.inr ⟨w, hw⟩)).mp (h (Sum.inr ⟨w, hw⟩)),
      fun h a' ↦ (hAccAgent a').mpr (h _)⟩
  have hDesAgent : ∀ (a' : M ⊕ {w : W // w ≠ w₀})
      (e : {e : E // ¬ I.participates (Sum.inr w₀) e})
      (ha' : (I.deleteWorker w₀).participates a' e), (I.deleteWorker w₀).IsDesirableFor a' T e ha' ↔
        I.IsDesirableFor (Sum.map id Subtype.val a') (Subtype.val '' T) e.val ha' := fun a' e ha' ↦
    ((I.deleteWorker w₀).isDesirableFor_iff a' T e ha').trans ((isDesirable_comapInjChoice_iff
      (hf := I.toFrame.injective_deleteWorkerContractEmbed w₀ a')).trans
      ((Eq.to_iff (congrArg (fun M ↦ (I.choice _).IsDesirable M ⟨e.val, ha'⟩)
        (I.toFrame.image_deleteWorkerContractEmbed_agentMenu w₀ a' T))).trans
        (I.isDesirableFor_iff _ _ _ _).symm))
  have hBlock : ∀ e : {e : E // ¬ I.participates (Sum.inr w₀) e},
      (I.deleteWorker w₀).IsBlocking T e ↔ I.IsBlocking (Subtype.val '' T) e.val := fun e ↦ by
    rw [Problem.isBlocking_iff, Problem.isBlocking_iff, Subtype.val_injective.mem_set_image]
    refine and_congr_right fun _ ↦ ⟨fun hDes a ha ↦ ?_,
      fun hDes a' ha' ↦ (hDesAgent a' e ha').mpr (hDes _ ha')⟩
    cases a with
    | inl m => exact (hDesAgent (Sum.inl m) e ha).mp (hDes (Sum.inl m) ha)
    | inr w =>
      let w' : {w : W // w ≠ w₀} := ⟨w, fun hEq ↦ e.property (hEq ▸ ha)⟩
      exact (hDesAgent (Sum.inr w') e ha).mp (hDes (Sum.inr w') ha)
  rw [Problem.isStable_iff, isStableWithout_iff]
  exact ⟨fun ⟨hA, hB⟩ ↦ ⟨hDisj, hAcc.mp hA, fun e he ↦ (hBlock ⟨e, he⟩).not.mp (hB ⟨e, he⟩)⟩,
    fun ⟨_, hA, hB⟩ ↦ ⟨hAcc.mpr hA, fun e ↦ (hBlock e).not.mpr (hB e.val e.property)⟩⟩

private theorem image_preimage_eq_of_disjoint (I : Problem (M ⊕ W) E) (w₀ : W) {S₀ : Set E}
    (hDisj : Disjoint S₀ (I.contractsOf (Sum.inr w₀))) :
    Subtype.val '' (Subtype.val ⁻¹' S₀ : Set {e : E // ¬ I.participates (Sum.inr w₀) e}) = S₀ := by
  ext e; simp only [Set.mem_image, Set.mem_preimage]
  exact ⟨fun ⟨_, hx, hEq⟩ ↦ hEq ▸ hx, fun he ↦ ⟨⟨e, fun hw₀ ↦ Set.disjoint_left.mp hDisj he
    ((I.mem_contractsOf_iff _ _).mpr hw₀)⟩, he, rfl⟩⟩

/-- Canonical equivalence between stable systems of `I.deleteWorker w₀` and ambient contract sets
`S₀ : Set E` satisfying `I.IsStableWithout w₀ S₀`, carrying `S₀ ↦ Subtype.val '' S₀.contracts`. -/
@[expose] def deleteWorkerStableEquiv (I : Problem (M ⊕ W) E) (w₀ : W) :
    StableSystem (I.deleteWorker w₀) ≃ {S₀ : Set E // I.IsStableWithout w₀ S₀} where
  toFun S := ⟨Subtype.val '' S.contracts, by
    exact (I.isStable_deleteWorker_iff w₀ S.contracts).mp S.isStable⟩
  invFun S₀ := ⟨Subtype.val ⁻¹' S₀.val, by
    rw [I.isStable_deleteWorker_iff w₀, I.image_preimage_eq_of_disjoint w₀ S₀.property.1]
    exact S₀.property⟩
  left_inv := by intro S; exact StableSystem.ext (Set.preimage_image_eq _ Subtype.val_injective)
  right_inv := by intro S₀; exact Subtype.ext (I.image_preimage_eq_of_disjoint w₀ S₀.property.1)

/-- Forward map of `deleteWorkerStableEquiv` on contract sets. -/
@[simp, grind =] theorem coe_deleteWorkerStableEquiv (I : Problem (M ⊕ W) E) (w₀ : W)
    (S : StableSystem (I.deleteWorker w₀)) :
    (I.deleteWorkerStableEquiv w₀ S).val = Subtype.val '' S.contracts := by rfl

/-- Inverse map of `deleteWorkerStableEquiv` on contract sets. -/
@[simp, grind =] theorem contracts_deleteWorkerStableEquiv_symm (I : Problem (M ⊕ W) E) (w₀ : W)
    (S₀ : {S₀ : Set E // I.IsStableWithout w₀ S₀}) :
    ((I.deleteWorkerStableEquiv w₀).symm S₀).contracts = Subtype.val ⁻¹' S₀.val := by rfl

/-! ### Gale–Shapley Worker-Insertion Step, Finite Termination, and Existence -/

/-- Contracts `e ∈ E(w₀)` that are desirable for their participating firm `hBip.firm e.val` given
the current contract set `S₀`. -/
@[expose] def interestedContracts (I : Problem (M ⊕ W) E) (hBip : I.IsBipartite) (w₀ : W)
    (S₀ : Set E) : Set (I.AgentContract (Sum.inr w₀)) :=
  {e | I.IsDesirableFor (Sum.inl (hBip.firm e.val)) S₀ e.val (hBip.participates_firm e.val)}

/-- Definitional unfolding of `interestedContracts`. -/
theorem interestedContracts_def (I : Problem (M ⊕ W) E) (hBip : I.IsBipartite) (w₀ : W)
    (S₀ : Set E) : I.interestedContracts hBip w₀ S₀ =
      {e | I.IsDesirableFor (Sum.inl (hBip.firm e.val)) S₀ e.val (hBip.participates_firm e.val)} :=
  rfl

/-- Membership characterization for `interestedContracts`. -/
@[simp, grind =] theorem mem_interestedContracts_iff (I : Problem (M ⊕ W) E) (hBip : I.IsBipartite)
    (w₀ : W) (S₀ : Set E) (e : I.AgentContract (Sum.inr w₀)) :
    e ∈ I.interestedContracts hBip w₀ S₀ ↔
      I.IsDesirableFor (Sum.inl (hBip.firm e.val)) S₀ e.val (hBip.participates_firm e.val) :=
  Iff.rfl

/-- Decomposition `D = ⋃_m D(m)` of `interestedContracts` across firms `m : M`. -/
theorem interestedContracts_eq_iUnion (I : Problem (M ⊕ W) E) (hBip : I.IsBipartite) (w₀ : W)
    (S₀ : Set E) : I.interestedContracts hBip w₀ S₀ = ⋃ m : M, {e : I.AgentContract (Sum.inr w₀) |
      ∃ hm : I.participates (Sum.inl m) e.val, I.IsDesirableFor (Sum.inl m) S₀ e.val hm} := by
  ext e; simp only [mem_interestedContracts_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
  refine ⟨fun hDes ↦ ⟨hBip.firm e.val, hBip.participates_firm e.val, hDes⟩, ?_⟩
  rintro ⟨m, hm, hDes⟩; have hEq := hBip.participates_inl_iff.mp hm; subst hEq; exact hDes

/-- When no firm is interested in any contract with `w₀` (`D = ∅`), `S₀` is stable in `I`. -/
theorem IsStableWithout.isStable_of_interestedContracts_eq_empty {I : Problem (M ⊕ W) E}
    (hBip : I.IsBipartite) {w₀ : W} {S₀ : Set E} (hSt₀ : I.IsStableWithout w₀ S₀)
    (hEmpty : I.interestedContracts hBip w₀ S₀ = ∅) : I.IsStable S₀ := by
  rw [Problem.isStable_iff]; refine ⟨hSt₀.isAcceptableFor, fun e hBlock ↦ ?_⟩
  by_cases hw₀ : I.participates (Sum.inr w₀) e
  · have hMem : (⟨e, hw₀⟩ : I.AgentContract (Sum.inr w₀)) ∈ I.interestedContracts hBip w₀ S₀ :=
      ((Problem.isBlocking_iff I S₀ e).mp hBlock).2 _ (hBip.participates_firm e)
    rw [hEmpty] at hMem; exact hMem
  · exact hSt₀.not_isBlocking hw₀ hBlock

/-- Unique best contract `d ∈ D` selected by linear worker `w₀` when `D` is nonempty. -/
noncomputable def bestInterestedContract [Finite E] (I : Problem (M ⊕ W) E) (hBip : I.IsBipartite)
    {w₀ : W} (hLinW₀ : I.IsLinearAgent (Sum.inr w₀)) {S₀ : Set E}
    (hNE : (I.interestedContracts hBip w₀ S₀).Nonempty) : I.AgentContract (Sum.inr w₀) :=
  ((ChoiceFunction.isNonemptyValued_iff _).mp
    ((I.isLinearAgent_iff _).mp hLinW₀).isNonemptyValued hNE).choose

private theorem bestInterestedContract_mem_choice [Finite E] (I : Problem (M ⊕ W) E)
    (hBip : I.IsBipartite) {w₀ : W} (hLinW₀ : I.IsLinearAgent (Sum.inr w₀)) {S₀ : Set E}
    (hNE : (I.interestedContracts hBip w₀ S₀).Nonempty) :
    I.bestInterestedContract hBip hLinW₀ hNE ∈
      I.choice (Sum.inr w₀) (I.interestedContracts hBip w₀ S₀) :=
  ((ChoiceFunction.isNonemptyValued_iff _).mp
    ((I.isLinearAgent_iff _).mp hLinW₀).isNonemptyValued hNE).choose_spec

private theorem bestInterestedContract_mem [Finite E] (I : Problem (M ⊕ W) E) (hBip : I.IsBipartite)
    {w₀ : W} (hLinW₀ : I.IsLinearAgent (Sum.inr w₀)) {S₀ : Set E}
    (hNE : (I.interestedContracts hBip w₀ S₀).Nonempty) :
    I.bestInterestedContract hBip hLinW₀ hNE ∈ I.interestedContracts hBip w₀ S₀ :=
  (I.choice (Sum.inr w₀)).apply_subset _ (I.bestInterestedContract_mem_choice hBip hLinW₀ hNE)

private theorem bestInterestedContract_val_notMem [Finite E] {I : Problem (M ⊕ W) E}
    (hBip : I.IsBipartite) {w₀ : W} (hLinW₀ : I.IsLinearAgent (Sum.inr w₀)) {S₀ : Set E}
    (hDisj : Disjoint S₀ (I.contractsOf (Sum.inr w₀)))
    (hNE : (I.interestedContracts hBip w₀ S₀).Nonempty) :
    (I.bestInterestedContract hBip hLinW₀ hNE).val ∉ S₀ := fun heS₀ ↦
  Set.disjoint_left.mp hDisj heS₀
    ((I.mem_contractsOf_iff _ _).mpr (I.bestInterestedContract hBip hLinW₀ hNE).property)

private theorem not_mem_interestedContracts_of_desirable_singleton [Finite E]
    {I : Problem (M ⊕ W) E} (hBip : I.IsBipartite) {w₀ : W} (hLinW₀ : I.IsLinearAgent (Sum.inr w₀))
    {S₀ : Set E} (hNE : (I.interestedContracts hBip w₀ S₀).Nonempty) {e : E}
    (hw₀ : I.participates (Sum.inr w₀) e)
    (heNe : e ≠ (I.bestInterestedContract hBip hLinW₀ hNE).val)
    (hDesW₀ : (I.choice (Sum.inr w₀)).IsDesirable
      {I.bestInterestedContract hBip hLinW₀ hNE} ⟨e, hw₀⟩) :
    (⟨e, hw₀⟩ : I.AgentContract (Sum.inr w₀)) ∉ I.interestedContracts hBip w₀ S₀ := by
  intro heD; let d := I.bestInterestedContract hBip hLinW₀ hNE
  have hSub : ({d, ⟨e, hw₀⟩} : Set (I.AgentContract (Sum.inr w₀))) ⊆
      I.interestedContracts hBip w₀ S₀ := fun x hx ↦
    hx.elim (fun h ↦ h ▸ I.bestInterestedContract_mem hBip hLinW₀ hNE)
      fun h ↦ (Set.mem_singleton_iff.mp h) ▸ heD
  have hdPair : d ∈ I.choice (Sum.inr w₀) ({d} ∪ {⟨e, hw₀⟩}) :=
    (ChoiceFunction.isSubstitutable_iff _).mp (I.isSubstitutable _) hSub
      ⟨I.bestInterestedContract_mem_choice hBip hLinW₀ hNE, Set.mem_insert d _⟩
  exact heNe (congrArg Subtype.val (((I.isLinearAgent_iff _).mp hLinW₀).subsingleton_apply _
    ((ChoiceFunction.isDesirable_iff _ _ _).mp hDesW₀) hdPair))

section InsertionSteps

variable [Finite E] {I : Problem (M ⊕ W) E} (hBip : I.IsBipartite)
  (hLinW : ∀ w : W, I.IsLinearAgent (Sum.inr w))

private theorem isStable_union_singleton_of_isAcceptableFor {w₀ : W} {S₀ : Set E}
    (hSt₀ : I.IsStableWithout w₀ S₀) (hNE : (I.interestedContracts hBip w₀ S₀).Nonempty)
    (hAccM : I.IsAcceptableFor
      (Sum.inl (hBip.firm (I.bestInterestedContract hBip (hLinW w₀) hNE).val))
      (S₀ ∪ {(I.bestInterestedContract hBip (hLinW w₀) hNE).val})) :
    I.IsStable (S₀ ∪ {(I.bestInterestedContract hBip (hLinW w₀) hNE).val}) := by
  let d := I.bestInterestedContract hBip (hLinW w₀) hNE
  rw [Problem.isStable_iff]; refine ⟨fun a ↦ ?_, fun e hBlock ↦ ?_⟩
  · cases a with
    | inl m' =>
      by_cases hm' : m' = hBip.firm d.val
      · subst hm'; exact hAccM
      · rw [Problem.isAcceptableFor_iff, I.agentMenu_union_singleton_of_not_participates
          (fun hp ↦ hm' (hBip.participates_inl_iff.mp hp))]
        exact (I.isAcceptableFor_iff _ _).mp (hSt₀.isAcceptableFor (Sum.inl m'))
    | inr w' =>
      by_cases hw' : w' = w₀
      · subst hw'
        rw [Problem.isAcceptableFor_iff, I.agentMenu_union_singleton_of_participates d.property,
          I.agentMenu_inr_eq_empty_of_disjoint hSt₀.disjoint, Set.empty_union,
          ((I.isLinearAgent_iff _).mp (hLinW w')).isAcceptable_iff_subsingleton]
        exact Set.subsingleton_singleton
      · rw [Problem.isAcceptableFor_iff, I.agentMenu_union_singleton_of_not_participates
          (fun hp ↦ hw' ((hBip.participates_inr_iff.mp hp).trans
            (hBip.participates_inr_iff.mp d.property).symm))]
        exact (I.isAcceptableFor_iff _ _).mp (hSt₀.isAcceptableFor (Sum.inr w'))
  · rcases (Problem.isBlocking_iff I _ e).mp hBlock with ⟨heNotU, hDesU⟩
    have hDesS₀ : ∀ (a : M ⊕ W) (ha : I.participates a e), I.IsDesirableFor a S₀ e ha :=
      fun a ha ↦ I.isDesirableFor_of_subset Set.subset_union_left (hDesU a ha)
    by_cases hw₀ : I.participates (Sum.inr w₀) e
    · have hd' := (I.isDesirableFor_iff (Sum.inr w₀) (S₀ ∪ {d.val}) e hw₀).mp (hDesU _ hw₀)
      rw [I.agentMenu_union_singleton_of_participates d.property,
        I.agentMenu_inr_eq_empty_of_disjoint hSt₀.disjoint, Set.empty_union] at hd'
      exact not_mem_interestedContracts_of_desirable_singleton hBip (hLinW w₀) hNE hw₀
        (fun hEq ↦ heNotU (Or.inr (Set.mem_singleton_iff.mpr hEq))) hd'
        (hDesS₀ _ (hBip.participates_firm e))
    · exact hSt₀.not_isBlocking hw₀ ((Problem.isBlocking_iff I S₀ e).mpr
        ⟨fun heS₀ ↦ heNotU (Or.inl heS₀), hDesS₀⟩)

private theorem firmLe_union_singleton_of_isAcceptableFor {w₀ : W} {S₀ : Set E}
    (hNE : (I.interestedContracts hBip w₀ S₀).Nonempty) :
    I.FirmLe S₀ (S₀ ∪ {(I.bestInterestedContract hBip (hLinW w₀) hNE).val}) := by
  rw [Problem.firmLe_iff]; intro m; rw [Problem.agentLe_iff_choice_union_subset,
    Set.union_eq_self_of_subset_left Set.subset_union_left]
  exact (I.choice (Sum.inl m)).apply_subset _

section Situation2

variable (hCardM : ∀ m : M, I.IsCardinallyMonotoneAgent (Sum.inl m)) {w₀ : W} {S₀ : Set E}
  (hSt₀ : I.IsStableWithout w₀ S₀) (hNE : (I.interestedContracts hBip w₀ S₀).Nonempty)
  (hNotAccM : ¬ I.IsAcceptableFor
    (Sum.inl (hBip.firm (I.bestInterestedContract hBip (hLinW w₀) hNE).val))
    (S₀ ∪ {(I.bestInterestedContract hBip (hLinW w₀) hNE).val}))

include hCardM hSt₀ hNotAccM in
private theorem exists_rejectedContract :
    let d := I.bestInterestedContract hBip (hLinW w₀) hNE
    let m := hBip.firm d.val
    ∃ s : E, ∃ hmS : I.participates (Sum.inl m) s, s ∈ S₀ ∧
      I.choice (Sum.inl m) (I.agentMenu (Sum.inl m) (S₀ ∪ {d.val})) =
        (I.agentMenu (Sum.inl m) S₀ \ {⟨s, hmS⟩}) ∪ {⟨d.val, hBip.participates_firm d.val⟩} := by
  intro d m
  let dm : I.AgentContract (Sum.inl m) := ⟨d.val, hBip.participates_firm d.val⟩
  let Am := I.agentMenu (Sum.inl m) S₀
  have hMenuEq : I.agentMenu (Sum.inl m) (S₀ ∪ {d.val}) = Am ∪ {dm} :=
    I.agentMenu_union_singleton_of_participates (hBip.participates_firm d.val) S₀
  have hdmNotAm : dm ∉ Am := fun h ↦ I.bestInterestedContract_val_notMem hBip (hLinW w₀)
    hSt₀.disjoint hNE ((I.mem_agentMenu_iff (Sum.inl m) S₀ dm).mp h)
  have hdmChosen : dm ∈ I.choice (Sum.inl m) (Am ∪ {dm}) := (ChoiceFunction.isDesirable_iff ..).mp
    ((I.isDesirableFor_iff ..).mp (I.bestInterestedContract_mem hBip (hLinW w₀) hNE))
  have hSub := (I.choice (Sum.inl m)).apply_subset (Am ∪ {dm})
  have hNe : I.choice (Sum.inl m) (Am ∪ {dm}) ≠ Am ∪ {dm} := by
    rwa [Problem.isAcceptableFor_iff, ChoiceFunction.isAcceptable_iff, hMenuEq] at hNotAccM
  have hCardGe : Am.ncard ≤ (I.choice (Sum.inl m) (Am ∪ {dm})).ncard := by
    have hAccS₀ : I.choice (Sum.inl m) Am = Am := (hSt₀.isAcceptableFor (Sum.inl m)).choice_eq
    simpa only [hAccS₀] using (ChoiceFunction.isCardinallyMonotone_iff_ncard _).mp
      ((I.isCardinallyMonotoneAgent_iff _).mp (hCardM m)) (Set.subset_union_left (s := Am))
  have hCardU : (Am ∪ {dm}).ncard = Am.ncard + 1 := by
    rw [Set.union_singleton, Set.ncard_insert_of_notMem hdmNotAm (Set.toFinite Am)]
  have hCardLt : (I.choice (Sum.inl m) (Am ∪ {dm})).ncard < Am.ncard + 1 :=
    hCardU ▸ Set.ncard_lt_ncard (lt_of_le_of_ne hSub hNe) (Set.toFinite _)
  have hDiff1 : ((Am ∪ {dm}) \ I.choice (Sum.inl m) (Am ∪ {dm})).ncard = 1 := by
    rw [Set.ncard_sdiff hSub (Set.toFinite _), hCardU]; omega
  rcases Set.ncard_eq_one.mp hDiff1 with ⟨sm, hsmEq⟩
  have hsmDiff : sm ∈ (Am ∪ {dm}) \ I.choice (Sum.inl m) (Am ∪ {dm}) :=
    hsmEq ▸ Set.mem_singleton sm
  have hsmNeDm : sm ≠ dm := fun hEq ↦ hsmDiff.2 (hEq ▸ hdmChosen)
  have hsmAm : sm ∈ Am :=
    hsmDiff.1.elim id fun hDm ↦ False.elim (hsmNeDm (Set.mem_singleton_iff.mp hDm))
  refine ⟨sm.val, sm.property, (I.mem_agentMenu_iff _ _ sm).mp hsmAm, ?_⟩
  rw [hMenuEq]; ext x
  refine ⟨fun hx ↦ (hSub hx).elim (fun hxAm ↦ Or.inl ⟨hxAm, fun hMem ↦ ?_⟩) Or.inr,
    fun hx ↦ by_contra fun hxNotC ↦ ?_⟩
  · have hEqSm : x = sm := (Set.mem_singleton_iff.mp hMem).trans (Subtype.ext rfl)
    exact hsmDiff.2 (hEqSm ▸ hx)
  · have hxDiff : x ∈ (Am ∪ {dm}) \ I.choice (Sum.inl m) (Am ∪ {dm}) :=
      ⟨hx.elim (fun h ↦ Or.inl h.1) Or.inr, hxNotC⟩
    rw [hsmEq, Set.mem_singleton_iff] at hxDiff; subst hxDiff
    exact hx.elim (fun h ↦ h.2 rfl) fun h ↦ hsmNeDm (Set.mem_singleton_iff.mp h)

private noncomputable def rejectedContract : E :=
  (exists_rejectedContract hBip hLinW hCardM hSt₀ hNE hNotAccM).choose
private noncomputable def nextContracts : Set E :=
  (S₀ \ {rejectedContract hBip hLinW hCardM hSt₀ hNE hNotAccM}) ∪
    {(I.bestInterestedContract hBip (hLinW w₀) hNE).val}

private theorem agentMenu_nextContracts_firm :
    let d := I.bestInterestedContract hBip (hLinW w₀) hNE
    let m := hBip.firm d.val
    I.agentMenu (Sum.inl m) (nextContracts hBip hLinW hCardM hSt₀ hNE hNotAccM) =
      I.choice (Sum.inl m) (I.agentMenu (Sum.inl m) (S₀ ∪ {d.val})) := by
  intro d m
  rcases (exists_rejectedContract hBip hLinW hCardM hSt₀ hNE hNotAccM).choose_spec with
    ⟨hmS, _, hEq⟩
  have hSing : I.agentMenu (Sum.inl m) {d.val} = {⟨d.val, hBip.participates_firm d.val⟩} := by
    rw [← Set.empty_union {d.val},
      I.agentMenu_union_singleton_of_participates (hBip.participates_firm d.val),
      I.agentMenu_empty, Set.empty_union]
  rw [nextContracts, rejectedContract, I.agentMenu_union,
    I.agentMenu_sdiff_singleton_of_participates hmS, hSing]; exact hEq.symm

private theorem agentMenu_nextContracts_inl_of_ne {m' : M}
    (hm' : m' ≠ hBip.firm (I.bestInterestedContract hBip (hLinW w₀) hNE).val) :
    I.agentMenu (Sum.inl m') (nextContracts hBip hLinW hCardM hSt₀ hNE hNotAccM) =
      I.agentMenu (Sum.inl m') S₀ := by
  rcases (exists_rejectedContract hBip hLinW hCardM hSt₀ hNE hNotAccM).choose_spec with ⟨hmS, _, _⟩
  rw [nextContracts, rejectedContract, I.agentMenu_union_singleton_of_not_participates
      (fun hp ↦ hm' (hBip.participates_inl_iff.mp hp)),
    I.agentMenu_sdiff_singleton_of_not_participates
      (fun hp ↦ hm' ((hBip.participates_inl_iff.mp hp).trans
        (hBip.participates_inl_iff.mp hmS).symm))]

private theorem firmLe_nextContracts :
    I.FirmLe S₀ (nextContracts hBip hLinW hCardM hSt₀ hNE hNotAccM) := by
  rw [Problem.firmLe_iff]; intro m'
  by_cases hm' : m' = hBip.firm (I.bestInterestedContract hBip (hLinW w₀) hNE).val
  · subst hm'
    rw [Problem.agentLe_iff, ChoiceFunction.blairLe_iff,
      agentMenu_nextContracts_firm hBip hLinW hCardM hSt₀ hNE hNotAccM,
      (I.isPlott _).apply_union_right,
      Set.union_eq_self_of_subset_left (I.agentMenu_mono _ Set.subset_union_left)]
  · rw [Problem.agentLe_iff,
      agentMenu_nextContracts_inl_of_ne hBip hLinW hCardM hSt₀ hNE hNotAccM hm']
    exact (I.choice (Sum.inl m')).blairLe_refl _

private theorem isStableWithout_nextContracts :
    I.IsStableWithout (hBip.worker (rejectedContract hBip hLinW hCardM hSt₀ hNE hNotAccM))
      (nextContracts hBip hLinW hCardM hSt₀ hNE hNotAccM) := by
  let d := I.bestInterestedContract hBip (hLinW w₀) hNE
  let s := rejectedContract hBip hLinW hCardM hSt₀ hNE hNotAccM
  let w₁ := hBip.worker s
  let S₁ := nextContracts hBip hLinW hCardM hSt₀ hNE hNotAccM
  have hsS₀ : s ∈ S₀ :=
    (exists_rejectedContract hBip hLinW hCardM hSt₀ hNE hNotAccM).choose_spec.2.1
  have hNotPartW₀S : ¬ I.participates (Sum.inr w₀) s :=
    fun hp ↦ Set.disjoint_left.mp hSt₀.disjoint hsS₀ ((I.mem_contractsOf_iff _ _).mpr hp)
  have hw₁NeW₀ : w₁ ≠ w₀ := fun hEq ↦ hNotPartW₀S (by rw [← hEq]; exact hBip.participates_worker s)
  have hDisj : Disjoint S₁ (I.contractsOf (Sum.inr w₁)) := Set.disjoint_left.mpr fun e heS₁ heW₁ ↦
    heS₁.elim (fun ⟨heS₀, heNeS⟩ ↦ heNeS ((((hLinW w₁).isAcceptableFor_iff_subsingleton S₀).mp
        (hSt₀.isAcceptableFor (Sum.inr w₁))) ⟨heS₀, heW₁⟩
        ⟨hsS₀, (I.mem_contractsOf_iff _ _).mpr (hBip.participates_worker s)⟩))
      fun heEqD ↦ hw₁NeW₀ ((hBip.participates_inr_iff.mp ((I.mem_contractsOf_iff _ _).mp
        (heEqD ▸ heW₁))).trans (hBip.participates_inr_iff.mp d.property).symm)
  have hMenuW₀ : I.agentMenu (Sum.inr w₀) S₁ = {d} := by
    dsimp only [S₁, nextContracts]
    rw [I.agentMenu_union_singleton_of_participates d.property,
      I.agentMenu_sdiff_singleton_of_not_participates hNotPartW₀S,
      I.agentMenu_inr_eq_empty_of_disjoint hSt₀.disjoint, Set.empty_union]
  have hMenuOther : ∀ {w' : W}, w' ≠ w₀ → w' ≠ w₁ →
      I.agentMenu (Sum.inr w') S₁ = I.agentMenu (Sum.inr w') S₀ := fun {w'} hw₀' hw₁' ↦ by
    dsimp only [S₁, nextContracts]
    rw [I.agentMenu_union_singleton_of_not_participates (fun hp ↦ hw₀'
          ((hBip.participates_inr_iff.mp hp).trans
            (hBip.participates_inr_iff.mp d.property).symm)),
      I.agentMenu_sdiff_singleton_of_not_participates
        (fun hp ↦ hw₁' (hBip.participates_inr_iff.mp hp))]
  refine ⟨hDisj, fun a ↦ ?_, fun e heNotW₁ hBlock ↦ ?_⟩
  · cases a with
    | inl m' =>
      by_cases hm' : m' = hBip.firm d.val
      · subst hm'; rw [Problem.isAcceptableFor_iff,
          agentMenu_nextContracts_firm hBip hLinW hCardM hSt₀ hNE hNotAccM]
        exact (I.isPlott _).isAcceptable_apply _
      · rw [Problem.isAcceptableFor_iff,
          agentMenu_nextContracts_inl_of_ne hBip hLinW hCardM hSt₀ hNE hNotAccM hm']
        exact (I.isAcceptableFor_iff _ _).mp (hSt₀.isAcceptableFor (Sum.inl m'))
    | inr w' =>
      by_cases hw'₁ : w' = w₁
      · subst hw'₁; rw [Problem.isAcceptableFor_iff, I.agentMenu_inr_eq_empty_of_disjoint hDisj]
        exact (I.choice _).isAcceptable_empty
      · by_cases hw'₀ : w' = w₀
        · subst hw'₀; rw [Problem.isAcceptableFor_iff, hMenuW₀,
            ((I.isLinearAgent_iff _).mp (hLinW w')).isAcceptable_iff_subsingleton]
          exact Set.subsingleton_singleton
        · rw [Problem.isAcceptableFor_iff, hMenuOther hw'₀ hw'₁]
          exact (I.isAcceptableFor_iff _ _).mp (hSt₀.isAcceptableFor (Sum.inr w'))
  · rcases (hBip.isBlocking_iff S₁ e).mp hBlock with ⟨heNotS₁, hDesFirmS₁, hDesWorkerS₁⟩
    have heNeS : e ≠ s := fun hEq ↦ heNotW₁ (hEq ▸ hBip.participates_worker s)
    have hDesFirmS₀ := ((I.firmLe_iff _ _).mp
      (firmLe_nextContracts hBip hLinW hCardM hSt₀ hNE hNotAccM)
      (hBip.firm e)).isDesirableFor_of_notMem heNotS₁ hDesFirmS₁
    by_cases hw₀ : I.participates (Sum.inr w₀) e
    · have hwEq : hBip.worker e = w₀ := (hBip.participates_inr_iff.mp hw₀).symm
      have hd' : I.IsDesirableFor (Sum.inr w₀) S₁ e hw₀ := by simpa only [hwEq] using hDesWorkerS₁
      rw [Problem.isDesirableFor_iff, hMenuW₀] at hd'
      exact not_mem_interestedContracts_of_desirable_singleton hBip (hLinW w₀) hNE hw₀
        (fun hEq ↦ heNotS₁ (Or.inr (Set.mem_singleton_iff.mpr hEq))) hd' hDesFirmS₀
    · have hMenuEq := hMenuOther (fun hEq ↦ hw₀ (hEq ▸ hBip.participates_worker e))
        (fun hEq ↦ heNotW₁ (by have hp := hBip.participates_worker e; rwa [hEq] at hp))
      have hDesWorkerS₀ : I.IsDesirableFor (Sum.inr (hBip.worker e)) S₀ e
          (hBip.participates_worker e) := by
        rw [Problem.isDesirableFor_iff] at hDesWorkerS₁ ⊢; rwa [hMenuEq] at hDesWorkerS₁
      exact hSt₀.not_isBlocking hw₀ ((hBip.isBlocking_iff S₀ e).mpr
        ⟨fun heS₀ ↦ heNotS₁ (Or.inl ⟨heS₀, heNeS⟩), hDesFirmS₀, hDesWorkerS₀⟩)

end Situation2

private instance instFiniteAcceptableMenu {X : Type*} [Finite X] (C : ChoiceFunction X) :
    Finite (ChoiceFunction.AcceptableMenu C) :=
  Finite.of_injective ChoiceFunction.AcceptableMenu.menu fun _ _ ↦ ChoiceFunction.AcceptableMenu.ext

private abbrev InsertionState (I : Problem (M ⊕ W) E) : Type _ :=
  Σ w₀ : W, {S₀ : Set E // I.IsStableWithout w₀ S₀}

private noncomputable def firmProfile (st : InsertionState I) :
    ∀ m : hBip.activeFirms, ChoiceFunction.AcceptableMenu (I.choice (Sum.inl m.val)) := fun m ↦
  ⟨I.agentMenu (Sum.inl m.val) st.2.val,
    (I.isAcceptableFor_iff _ _).mp (st.2.property.isAcceptableFor (Sum.inl m.val))⟩

private theorem firmProfile_lt_next (hCardM : ∀ m : M, I.IsCardinallyMonotoneAgent (Sum.inl m))
    (st : InsertionState I) (hNE : (I.interestedContracts hBip st.1 st.2.val).Nonempty)
    (hNotAccM : ¬ I.IsAcceptableFor
      (Sum.inl (hBip.firm (I.bestInterestedContract hBip (hLinW st.1) hNE).val))
      (st.2.val ∪ {(I.bestInterestedContract hBip (hLinW st.1) hNE).val})) :
    firmProfile hBip st < firmProfile hBip
      ⟨hBip.worker (rejectedContract hBip hLinW hCardM st.2.property hNE hNotAccM),
        ⟨nextContracts hBip hLinW hCardM st.2.property hNE hNotAccM,
          isStableWithout_nextContracts hBip hLinW hCardM st.2.property hNE hNotAccM⟩⟩ := by
  let d := I.bestInterestedContract hBip (hLinW st.1) hNE
  let S₁ := nextContracts hBip hLinW hCardM st.2.property hNE hNotAccM
  refine lt_of_le_of_ne (fun m' ↦ (I.agentLe_iff _ _ _).mp ((I.firmLe_iff _ _).mp
      (firmLe_nextContracts hBip hLinW hCardM st.2.property hNE hNotAccM) m'.val)) fun hEq ↦ ?_
  have hMenuEq : I.agentMenu (Sum.inl (hBip.firm d.val)) st.2.val =
      I.agentMenu (Sum.inl (hBip.firm d.val)) S₁ := congrArg ChoiceFunction.AcceptableMenu.menu
    (congrFun hEq ⟨hBip.firm d.val, hBip.mem_activeFirms_iff.mpr ⟨d.val, rfl⟩⟩)
  have hdIn : (⟨d.val, hBip.participates_firm d.val⟩ : I.AgentContract _) ∈
      I.agentMenu (Sum.inl (hBip.firm d.val)) S₁ := (I.mem_agentMenu_iff _ _ _).mpr (Or.inr rfl)
  rw [← hMenuEq, Frame.mem_agentMenu_iff] at hdIn
  exact I.bestInterestedContract_val_notMem hBip (hLinW st.1) st.2.property.disjoint hNE hdIn

private theorem wellFounded_firmProfile_gt :
    WellFounded (fun st₁ st₂ : InsertionState I ↦ firmProfile hBip st₂ < firmProfile hBip st₁) := by
  let upperCount (st : InsertionState I) : ℕ :=
    {p : ∀ m : hBip.activeFirms, ChoiceFunction.AcceptableMenu (I.choice (Sum.inl m.val)) |
      firmProfile hBip st ≤ p}.ncard
  refine Subrelation.wf (r := InvImage (· < ·) upperCount) (fun {st₁ st₂} hlt ↦ ?_)
    (InvImage.wf upperCount Nat.lt_wfRel.wf)
  refine Set.ncard_lt_ncard (lt_of_le_of_ne (fun p hp ↦ le_trans (le_of_lt hlt) hp) fun hEq ↦ ?_)
    (Set.toFinite _)
  have hSelf : firmProfile hBip st₂ ∈ {p | firmProfile hBip st₂ ≤ p} :=
    Set.mem_ofPred_eq.mpr (le_refl _)
  rw [← hEq] at hSelf; exact not_le_of_gt hlt hSelf

end InsertionSteps

/-- Well-founded Gale–Shapley worker-insertion recursion starting from any ambient contract set
`S₀` satisfying `I.IsStableWithout w₀ S₀`. -/
noncomputable def insertWorkerFrom [Finite E] (I : Problem (M ⊕ W) E) (hBip : I.IsBipartite)
    (hLinW : ∀ w : W, I.IsLinearAgent (Sum.inr w))
    (hCardM : ∀ m : M, I.IsCardinallyMonotoneAgent (Sum.inl m))
    (w₀ : W) (S₀ : Set E) (hSt₀ : I.IsStableWithout w₀ S₀) : StableSystem I :=
  (wellFounded_firmProfile_gt hBip).fix (C := fun _ ↦ StableSystem I)
    (fun st rec ↦ by
      classical
      exact if hNE : (I.interestedContracts hBip st.1 st.2.val).Nonempty then
        if hAcc : I.IsAcceptableFor
            (Sum.inl (hBip.firm (I.bestInterestedContract hBip (hLinW st.1) hNE).val))
            (st.2.val ∪ {(I.bestInterestedContract hBip (hLinW st.1) hNE).val}) then
          ⟨st.2.val ∪ {(I.bestInterestedContract hBip (hLinW st.1) hNE).val},
            isStable_union_singleton_of_isAcceptableFor hBip hLinW st.2.property hNE hAcc⟩
        else rec ⟨hBip.worker (rejectedContract hBip hLinW hCardM st.2.property hNE hAcc),
            ⟨nextContracts hBip hLinW hCardM st.2.property hNE hAcc,
              isStableWithout_nextContracts hBip hLinW hCardM st.2.property hNE hAcc⟩⟩
          (firmProfile_lt_next hBip hLinW hCardM st hNE hAcc)
      else ⟨st.2.val, st.2.property.isStable_of_interestedContracts_eq_empty hBip
        (Set.not_nonempty_iff_eq_empty.mp hNE)⟩) ⟨w₀, ⟨S₀, hSt₀⟩⟩

/-- Unfolding equation for `insertWorkerFrom` when `interestedContracts = ∅`. -/
theorem insertWorkerFrom_of_empty [Finite E] {I : Problem (M ⊕ W) E} (hBip : I.IsBipartite)
    (hLinW : ∀ w : W, I.IsLinearAgent (Sum.inr w))
    (hCardM : ∀ m : M, I.IsCardinallyMonotoneAgent (Sum.inl m)) {w₀ : W} {S₀ : Set E}
    (hSt₀ : I.IsStableWithout w₀ S₀) (hEmpty : I.interestedContracts hBip w₀ S₀ = ∅) :
    (I.insertWorkerFrom hBip hLinW hCardM w₀ S₀ hSt₀).contracts = S₀ := by
  have hNotNE : ¬ (I.interestedContracts hBip w₀ S₀).Nonempty := by simp [hEmpty]
  rw [insertWorkerFrom, WellFounded.fix_eq]; dsimp only; split_ifs; rfl

/-- For firms, the stable system produced by `insertWorkerFrom` is no worse than `S₀`. -/
theorem firmLe_insertWorkerFrom [Finite E] {I : Problem (M ⊕ W) E} (hBip : I.IsBipartite)
    (hLinW : ∀ w : W, I.IsLinearAgent (Sum.inr w))
    (hCardM : ∀ m : M, I.IsCardinallyMonotoneAgent (Sum.inl m))
    (w₀ : W) (S₀ : Set E) (hSt₀ : I.IsStableWithout w₀ S₀) :
    I.FirmLe S₀ (I.insertWorkerFrom hBip hLinW hCardM w₀ S₀ hSt₀).contracts := by
  refine (wellFounded_firmProfile_gt hBip).induction
    (C := fun st ↦ I.FirmLe st.2.val
      (I.insertWorkerFrom hBip hLinW hCardM st.1 st.2.val st.2.property).contracts)
    ⟨w₀, ⟨S₀, hSt₀⟩⟩ fun st ih ↦ ?_
  classical
  conv_rhs => rw [insertWorkerFrom, WellFounded.fix_eq]
  dsimp only; split_ifs with hNE hAcc
  · exact firmLe_union_singleton_of_isAcceptableFor hBip hLinW hNE
  · exact I.firmLe_trans (firmLe_nextContracts hBip hLinW hCardM st.2.property hNE hAcc)
      (ih _ (firmProfile_lt_next hBip hLinW hCardM st hNE hAcc))
  · exact I.firmLe_refl st.2.val

/-- Canonical Gale–Shapley worker-insertion map rebuilding any stable system `S₀` of
`I.deleteWorker w₀` into a stable system of `I`. -/
@[expose] noncomputable def insertWorker [Finite E] (I : Problem (M ⊕ W) E) (hBip : I.IsBipartite)
    (hLinW : ∀ w : W, I.IsLinearAgent (Sum.inr w))
    (hCardM : ∀ m : M, I.IsCardinallyMonotoneAgent (Sum.inl m))
    (w₀ : W) (S₀ : StableSystem (I.deleteWorker w₀)) : StableSystem I :=
  I.insertWorkerFrom hBip hLinW hCardM w₀
    (I.deleteWorkerStableEquiv w₀ S₀).val (I.deleteWorkerStableEquiv w₀ S₀).property

/-- Definitional unfolding of `insertWorker`. -/
theorem insertWorker_def [Finite E] (I : Problem (M ⊕ W) E) (hBip : I.IsBipartite)
    (hLinW : ∀ w : W, I.IsLinearAgent (Sum.inr w))
    (hCardM : ∀ m : M, I.IsCardinallyMonotoneAgent (Sum.inl m))
    (w₀ : W) (S₀ : StableSystem (I.deleteWorker w₀)) :
    I.insertWorker hBip hLinW hCardM w₀ S₀ = I.insertWorkerFrom hBip hLinW hCardM w₀
      (Subtype.val '' S₀.contracts) (I.deleteWorkerStableEquiv w₀ S₀).property := by rfl

/-- For firms, the stable state `I.insertWorker ... w₀ S₀` is no worse than `S₀`. -/
theorem firmLe_insertWorker [Finite E] (I : Problem (M ⊕ W) E) (hBip : I.IsBipartite)
    (hLinW : ∀ w : W, I.IsLinearAgent (Sum.inr w))
    (hCardM : ∀ m : M, I.IsCardinallyMonotoneAgent (Sum.inl m))
    (w₀ : W) (S₀ : StableSystem (I.deleteWorker w₀)) :
    I.FirmLe (Subtype.val '' S₀.contracts) (I.insertWorker hBip hLinW hCardM w₀ S₀).contracts :=
  firmLe_insertWorkerFrom hBip hLinW hCardM w₀
    (Subtype.val '' S₀.contracts) (I.deleteWorkerStableEquiv w₀ S₀).property

/-- Inductive existence of a stable contract system in any finite bipartite stability problem with
linear workers and cardinally monotone firms, proved by iterating `insertWorker` over active
workers. -/
theorem nonempty_stableSystem_of_bipartite [Finite E] (I : Problem (M ⊕ W) E)
    (hBip : I.IsBipartite) (hLinW : ∀ w : W, I.IsLinearAgent (Sum.inr w))
    (hCardM : ∀ m : M, I.IsCardinallyMonotoneAgent (Sum.inl m)) : Nonempty (StableSystem I) := by
  have hInd : ∀ (n : ℕ) {W' E' : Type _} [Finite E'] (I' : Problem (M ⊕ W') E')
      (hBip' : I'.IsBipartite), (∀ w : W', I'.IsLinearAgent (Sum.inr w)) →
      (∀ m : M, I'.IsCardinallyMonotoneAgent (Sum.inl m)) → hBip'.activeWorkers.card = n →
      Nonempty (StableSystem I') := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro W' E' _ I' hBip' hLinW' hCardM' hCard
      rcases hBip'.activeWorkers.eq_empty_or_nonempty with hEmpty | ⟨w₀, hw₀⟩
      · exact ⟨⟨∅, (I'.isStable_iff ∅).mpr ⟨I'.isAcceptableFor_empty, fun e _ ↦
          Finset.notMem_empty _ (hEmpty ▸ hBip'.mem_activeWorkers_iff.mpr ⟨e, rfl⟩)⟩⟩⟩
      · rcases ih _ (hCard ▸ hBip'.card_activeWorkers_deleteWorker_lt hw₀) (I'.deleteWorker w₀)
          (I'.isBipartite_deleteWorker hBip' w₀) (fun w ↦ (hLinW' w.val).deleteWorker_inr w₀)
          (fun m ↦ (hCardM' m).deleteWorker_inl w₀) rfl with ⟨S₀⟩
        exact ⟨I'.insertWorker hBip' hLinW' hCardM' w₀ S₀⟩
  exact hInd hBip.activeWorkers.card I hBip hLinW hCardM rfl

end Problem

/-! ### Three-Contract Loner Diagram Example -/

section LonerExample

/-- Workers in the three-contract loner diagram: regular worker `wReg` and initiator `w0`. -/
inductive LonerWorker : Type | wReg | w0 deriving DecidableEq

/-- Contracts in the three-contract loner diagram: `r` and `l` between `(m, wReg)` and `e` between
`(m, w0)`. -/
inductive LonerContract : Type | r | e | l deriving DecidableEq

/-- `LonerWorker` is finite. -/
instance instFiniteLonerWorker : Finite LonerWorker :=
  Finite.of_injective (fun | .wReg => false | .w0 => true)
    (by intro x y h; cases x <;> cases y <;> simp at h ⊢)

/-- `LonerContract` is finite. -/
instance instFiniteLonerContract : Finite LonerContract :=
  Finite.of_injective (fun | .r => (0 : Fin 3) | .e => 1 | .l => 2)
    (by intro x y h; cases x <;> cases y <;> simp at h ⊢)

/-- Firm endpoint map sending all three contracts to `()`. -/
def lonerFirm : LonerContract → Unit := fun _ ↦ ()

/-- Worker endpoint map sending `r, l` to `wReg` and `e` to `w0`. -/
def lonerWorker : LonerContract → LonerWorker | .r => .wReg | .e => .w0 | .l => .wReg

private def lonerFirmRank : LonerContract → ℕ | .r => 0 | .e => 1 | .l => 2
private def lonerWorkerPrefRank : LonerContract → ℕ | .l => 0 | .e => 1 | .r => 2

@[instance_reducible] private def lonerFirmLinOrder (m : Unit) :
    LinearOrder {c : LonerContract // lonerFirm c = m} :=
  LinearOrder.lift' (fun c ↦ lonerFirmRank c.val)
    (by rintro ⟨x, _⟩ ⟨y, _⟩ h; apply Subtype.ext; cases x <;> cases y <;>
        simp [lonerFirmRank] at h ⊢)

@[instance_reducible] private def lonerWorkerLinOrder (w : LonerWorker) :
    LinearOrder {c : LonerContract // lonerWorker c = w} :=
  LinearOrder.lift' (fun c ↦ lonerWorkerPrefRank c.val)
    (by rintro ⟨x, _⟩ ⟨y, _⟩ h; apply Subtype.ext; cases x <;> cases y <;>
        simp [lonerWorkerPrefRank] at h ⊢)

/-- The three-contract bipartite stability problem: firm `()` ranks `l > e > r`, worker `wReg`
ranks `r > l`, and worker `w0` participates only in `e`. -/
def lonerProblem : Problem (Unit ⊕ LonerWorker) LonerContract :=
  Problem.ofBipartite lonerFirm lonerWorker
    (fun m ↦ ChoiceFunction.ofLinearOrder (lonerFirmLinOrder m))
    (fun m ↦ ChoiceFunction.isPlott_ofLinearOrder (lonerFirmLinOrder m))
    (fun w ↦ ChoiceFunction.ofLinearOrder (lonerWorkerLinOrder w))
    (fun w ↦ ChoiceFunction.isPlott_ofLinearOrder (lonerWorkerLinOrder w))

/-- `lonerProblem` is bipartite. -/
theorem lonerProblem_isBipartite : lonerProblem.IsBipartite :=
  Problem.isBipartite_ofBipartite _ _ _ _ _ _

/-- Every agent in `lonerProblem` has a linear choice function. -/
theorem lonerProblem_isLinearAgent (a : Unit ⊕ LonerWorker) : lonerProblem.IsLinearAgent a := by
  rw [Problem.isLinearAgent_iff]
  exact a.casesOn (fun m ↦ (ChoiceFunction.isLinear_iff _).mpr ⟨lonerFirmLinOrder m, rfl⟩)
    (fun w ↦ (ChoiceFunction.isLinear_iff _).mpr ⟨lonerWorkerLinOrder w, rfl⟩)

/-- Every worker in `lonerProblem` is linear. -/
theorem lonerProblem_isLinearWorker (w : LonerWorker) :
    lonerProblem.IsLinearAgent (Sum.inr w) := lonerProblem_isLinearAgent (Sum.inr w)

/-- Every firm in `lonerProblem` is cardinally monotone. -/
theorem lonerProblem_isCardinallyMonotoneFirm (m : Unit) :
    lonerProblem.IsCardinallyMonotoneAgent (Sum.inl m) :=
  (lonerProblem_isLinearAgent (Sum.inl m)).isCardinallyMonotoneAgent

private theorem isDesirable_ofLinearOrder_iff {X : Type*} (l : LinearOrder X) (A : Set X) (x : X) :
    (ChoiceFunction.ofLinearOrder l).IsDesirable A x ↔ ∀ y ∈ A, @LE.le X l.toLE y x := by
  rw [ChoiceFunction.isDesirable_iff, ChoiceFunction.mem_ofLinearOrder_iff]
  exact ⟨fun ⟨_, h⟩ y hy ↦ h y (Or.inl hy), fun h ↦ ⟨Or.inr rfl,
    fun y hy ↦ hy.elim (h y) fun hEq ↦ (Set.mem_singleton_iff.mp hEq) ▸ l.le_refl x⟩⟩

private theorem lonerProblem_desirable_firm_iff (S : Set LonerContract) (c : LonerContract)
    (hm : lonerProblem.participates (Sum.inl ()) c) :
    lonerProblem.IsDesirableFor (Sum.inl ()) S c hm ↔
      ∀ c' ∈ S, lonerFirmRank c' ≤ lonerFirmRank c := by
  refine (lonerProblem.isDesirableFor_iff (Sum.inl ()) S c hm).trans
    ((isDesirable_ofLinearOrder_iff (lonerFirmLinOrder ()) _ _).trans
      ⟨fun h c' hc' ↦ h ⟨c', rfl⟩ ((Frame.mem_agentMenu_iff lonerProblem.toFrame _ S _).mpr hc'),
        fun h ⟨c', _⟩ hc' ↦ h c' ((Frame.mem_agentMenu_iff lonerProblem.toFrame _ S _).mp hc')⟩)

private theorem lonerProblem_desirable_worker_iff (w : LonerWorker) (S : Set LonerContract)
    (c : LonerContract) (hw : lonerProblem.participates (Sum.inr w) c) :
    lonerProblem.IsDesirableFor (Sum.inr w) S c hw ↔
      ∀ c' ∈ S, lonerWorker c' = w → lonerWorkerPrefRank c' ≤ lonerWorkerPrefRank c := by
  refine (lonerProblem.isDesirableFor_iff (Sum.inr w) S c hw).trans
    ((isDesirable_ofLinearOrder_iff (lonerWorkerLinOrder w) _ _).trans
      ⟨fun h c' hc' hw' ↦ h ⟨c', hw'⟩
          ((Frame.mem_agentMenu_iff lonerProblem.toFrame _ S _).mpr hc'),
        fun h ⟨c', hw'⟩ hc' ↦ h c'
          ((Frame.mem_agentMenu_iff lonerProblem.toFrame _ S _).mp hc') hw'⟩)

private theorem lonerProblem_subsingleton_of_acc {S : Set LonerContract}
    (hAcc : lonerProblem.IsAcceptableFor (Sum.inl ()) S) : S.Subsingleton := fun _ hx _ hy ↦
  (((lonerProblem_isLinearAgent (Sum.inl ())).isAcceptableFor_iff_subsingleton S).mp hAcc)
    ⟨hx, (lonerProblem.mem_contractsOf_iff _ _).mpr rfl⟩
    ⟨hy, (lonerProblem.mem_contractsOf_iff _ _).mpr rfl⟩

private theorem lonerProblem_acceptable_of_subsingleton {S : Set LonerContract}
    (hSub : S.Subsingleton) (a : Unit ⊕ LonerWorker) : lonerProblem.IsAcceptableFor a S :=
  ((lonerProblem_isLinearAgent a).isAcceptableFor_iff_subsingleton S).mpr
    (hSub.anti Set.inter_subset_left)

private theorem lonerProblem_isBlocking_iff (S : Set LonerContract) (c : LonerContract) :
    lonerProblem.IsBlocking S c ↔ c ∉ S ∧ (∀ c' ∈ S, lonerFirmRank c' ≤ lonerFirmRank c) ∧
      ∀ c' ∈ S, lonerWorker c' = lonerWorker c →
        lonerWorkerPrefRank c' ≤ lonerWorkerPrefRank c := by
  have hwEq : lonerProblem_isBipartite.worker c = lonerWorker c :=
    (lonerProblem_isBipartite.participates_inr_iff.mp
      (by rfl : lonerProblem.participates (Sum.inr (lonerWorker c)) c)).symm
  rw [lonerProblem_isBipartite.isBlocking_iff]
  refine and_congr_right fun _ ↦ and_congr (lonerProblem_desirable_firm_iff S c _)
    ⟨fun h ↦ (lonerProblem_desirable_worker_iff (lonerWorker c) S c rfl).mp
      (by simpa only [hwEq] using h), fun h ↦ ?_⟩
  have h' := (lonerProblem_desirable_worker_iff (lonerWorker c) S c rfl).mpr h
  simpa only [hwEq] using h'

/-- `{.l}` is the unique stable contract set of `lonerProblem`. -/
theorem lonerProblem_isStable_iff (S : Set LonerContract) :
    lonerProblem.IsStable S ↔ S = {.l} := by
  refine ⟨fun hSt ↦ ?_, ?_⟩
  · rcases (lonerProblem.isStable_iff S).mp hSt with ⟨hAcc, hNoBlock⟩
    have hSub := lonerProblem_subsingleton_of_acc (hAcc (Sum.inl ()))
    rcases S.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
    · exact False.elim (hNoBlock .e ((lonerProblem_isBlocking_iff ∅ .e).mpr
        ⟨Set.notMem_empty _, fun _ h ↦ False.elim h, fun _ h _ ↦ False.elim h⟩))
    · have hEq : S = {c} :=
        Set.Subset.antisymm (fun x hx ↦ hSub hx hc ▸ rfl) (Set.singleton_subset_iff.mpr hc)
      subst hEq; cases c with
      | l => rfl
      | r => exact False.elim (hNoBlock .e ((lonerProblem_isBlocking_iff {.r} .e).mpr
          ⟨by simp, fun _ h ↦ by rw [Set.mem_singleton_iff.mp h]; decide,
            fun _ h hw ↦ by rw [Set.mem_singleton_iff.mp h] at hw; cases hw⟩))
      | e => exact False.elim (hNoBlock .l ((lonerProblem_isBlocking_iff {.e} .l).mpr
          ⟨by simp, fun _ h ↦ by rw [Set.mem_singleton_iff.mp h]; decide,
            fun _ h hw ↦ by rw [Set.mem_singleton_iff.mp h] at hw; cases hw⟩))
  · rintro rfl; rw [Problem.isStable_iff]
    refine ⟨lonerProblem_acceptable_of_subsingleton Set.subsingleton_singleton, fun c hB ↦ ?_⟩
    rcases (lonerProblem_isBlocking_iff {.l} c).mp hB with ⟨hcNot, hM, _⟩
    have hle := hM .l (Set.mem_singleton LonerContract.l)
    cases c with
    | l => exact hcNot (Set.mem_singleton LonerContract.l)
    | e => revert hle; decide
    | r => revert hle; decide

/-- In `lonerProblem` without `w0`, the ambient stable contract sets are `{.r}` and `{.l}`. -/
theorem lonerProblem_isStableWithout_w0_iff (S₀ : Set LonerContract) :
    lonerProblem.IsStableWithout .w0 S₀ ↔ S₀ = {.r} ∨ S₀ = {.l} := by
  refine ⟨fun hSt ↦ ?_, ?_⟩
  · have hSub := lonerProblem_subsingleton_of_acc (hSt.isAcceptableFor (Sum.inl ()))
    rcases S₀.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
    · refine False.elim (hSt.not_isBlocking
        (fun h ↦ by dsimp [lonerProblem, lonerWorker] at h; cases h)
        ((lonerProblem_isBlocking_iff ∅ .r).mpr
          ⟨Set.notMem_empty _, fun _ h ↦ False.elim h, fun _ h _ ↦ False.elim h⟩))
    · have hEq : S₀ = {c} :=
        Set.Subset.antisymm (fun x hx ↦ hSub hx hc ▸ rfl) (Set.singleton_subset_iff.mpr hc)
      subst hEq; cases c with
      | r => exact Or.inl rfl
      | l => exact Or.inr rfl
      | e => exact False.elim (Set.disjoint_left.mp hSt.disjoint
          (Set.mem_singleton LonerContract.e)
          ((lonerProblem.mem_contractsOf_iff _ .e).mpr rfl))
  · rintro (rfl | rfl)
    · refine ⟨Set.disjoint_singleton_left.mpr (fun h ↦ by
          have hp := (lonerProblem.mem_contractsOf_iff _ .r).mp h
          dsimp [lonerProblem, lonerWorker] at hp; cases hp),
        lonerProblem_acceptable_of_subsingleton Set.subsingleton_singleton,
        fun c hcNotW0 hB ↦ ?_⟩
      rcases (lonerProblem_isBlocking_iff {.r} c).mp hB with ⟨hcNot, _, hW⟩
      cases c with
      | r => exact hcNot (Set.mem_singleton LonerContract.r)
      | e => exact hcNotW0 rfl
      | l => have hle := hW .r (Set.mem_singleton LonerContract.r) rfl; revert hle; decide
    · rcases (lonerProblem.isStable_iff {.l}).mp ((lonerProblem_isStable_iff {.l}).mpr rfl) with
        ⟨hAcc, hNoBlock⟩
      refine ⟨Set.disjoint_singleton_left.mpr fun h ↦ ?_, hAcc, fun c _ ↦ hNoBlock c⟩
      have hp := (lonerProblem.mem_contractsOf_iff _ .l).mp h
      dsimp [lonerProblem, lonerWorker] at hp; cases hp

/-- Deleting the unmatched worker `w0` in `lonerProblem` strictly expands the number of stable
systems from `1` (`{{.l}}`) to `2` (`{{.r}, {.l}}`). -/
theorem lonerProblem_ncard_stableSystem_lt_deleteWorker :
    (Set.univ : Set (StableSystem lonerProblem)).ncard = 1 ∧
      (Set.univ : Set (StableSystem (lonerProblem.deleteWorker .w0))).ncard = 2 := by
  have hFull : (Set.univ : Set (StableSystem lonerProblem)) =
      {⟨{.l}, (lonerProblem_isStable_iff {.l}).mpr rfl⟩} := by
    ext S; simp only [Set.mem_univ, Set.mem_singleton_iff, true_iff]
    exact StableSystem.ext ((lonerProblem_isStable_iff S.contracts).mp S.isStable)
  let e0 := lonerProblem.deleteWorkerStableEquiv .w0
  let SR := e0.symm ⟨{.r}, (lonerProblem_isStableWithout_w0_iff {.r}).mpr (Or.inl rfl)⟩
  let SL := e0.symm ⟨{.l}, (lonerProblem_isStableWithout_w0_iff {.l}).mpr (Or.inr rfl)⟩
  have hNe : SR ≠ SL := fun hEq ↦ by
    have hSetEq : ({LonerContract.r} : Set LonerContract) = {LonerContract.l} :=
      congrArg Subtype.val ((e0.apply_symm_apply _).symm.trans
        ((congrArg e0 hEq).trans (e0.apply_symm_apply _)))
    have hr : LonerContract.r ∈ ({LonerContract.r} : Set LonerContract) := Set.mem_singleton _
    rw [hSetEq] at hr; simp at hr
  have hDel : (Set.univ : Set (StableSystem (lonerProblem.deleteWorker .w0))) = {SR, SL} := by
    ext S; simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff]
    exact ((lonerProblem_isStableWithout_w0_iff (e0 S).val).mp (e0 S).property).imp
      (fun hR ↦ e0.injective (by simpa [SR] using Subtype.ext hR))
      (fun hL ↦ e0.injective (by simpa [SL] using Subtype.ext hL))
  exact ⟨by rw [hFull, Set.ncard_singleton], by rw [hDel, Set.ncard_pair hNe]⟩

/-- The stable system `{.r}` of `lonerProblem.deleteWorker .w0`. -/
def lonerDeletedStableR : StableSystem (lonerProblem.deleteWorker .w0) :=
  (lonerProblem.deleteWorkerStableEquiv .w0).symm
    ⟨{.r}, (lonerProblem_isStableWithout_w0_iff {.r}).mpr (Or.inl rfl)⟩

/-- Inserting worker `w0` starting from `{.r}` in `lonerProblem.deleteWorker .w0` terminates at
`{.l}`. -/
theorem lonerProblem_insertWorker_r_contracts :
    (lonerProblem.insertWorker lonerProblem_isBipartite lonerProblem_isLinearWorker
      lonerProblem_isCardinallyMonotoneFirm .w0 lonerDeletedStableR).contracts = {.l} :=
  (lonerProblem_isStable_iff _).mp
    (lonerProblem.insertWorker lonerProblem_isBipartite lonerProblem_isLinearWorker
      lonerProblem_isCardinallyMonotoneFirm .w0 lonerDeletedStableR).isStable

/-- Explicit step-by-step verification of the worker-insertion trajectory `{.r} ↦ {.e} ↦ {.l}`:
`(w0, {.r})` and `(wReg, {.e})` have nonempty interested sets, `(w0, {.l})` has empty interested
set, and `insertWorker` leaves `w0` with an empty contract menu. -/
theorem lonerProblem_insertWorker_r_trace_and_loner :
    (lonerProblem.interestedContracts lonerProblem_isBipartite .w0 {.r}).Nonempty ∧
      (lonerProblem.interestedContracts lonerProblem_isBipartite .wReg {.e}).Nonempty ∧
      lonerProblem.interestedContracts lonerProblem_isBipartite .w0 {.l} = ∅ ∧
      lonerProblem.agentMenu (Sum.inr .w0)
        (lonerProblem.insertWorker lonerProblem_isBipartite lonerProblem_isLinearWorker
          lonerProblem_isCardinallyMonotoneFirm .w0 lonerDeletedStableR).contracts = ∅ := by
  refine ⟨⟨⟨.e, rfl⟩, (Problem.mem_interestedContracts_iff ..).mpr
      ((lonerProblem_desirable_firm_iff {.r} .e _).mpr fun _ h ↦ by
        rw [Set.mem_singleton_iff.mp h]; decide)⟩,
    ⟨⟨.l, rfl⟩, (Problem.mem_interestedContracts_iff ..).mpr
      ((lonerProblem_desirable_firm_iff {.e} .l _).mpr fun _ h ↦ by
        rw [Set.mem_singleton_iff.mp h]; decide)⟩, ?_, ?_⟩
  · ext ⟨c, hc⟩; simp only [Problem.mem_interestedContracts_iff, Set.mem_empty_iff_false, iff_false]
    cases c with
    | r => dsimp [lonerProblem, lonerWorker] at hc; cases hc
    | l => dsimp [lonerProblem, lonerWorker] at hc; cases hc
    | e => intro h; have hle := (lonerProblem_desirable_firm_iff {.l} .e _).mp h .l rfl
           revert hle; decide
  · rw [lonerProblem_insertWorker_r_contracts]
    exact lonerProblem.agentMenu_inr_eq_empty_of_disjoint
      ((lonerProblem_isStableWithout_w0_iff {.l}).mpr (Or.inr rfl)).disjoint

/-- Initiator `w0` is left without contracts (`agentMenu = ∅`) after inserting `w0` into `{.r}`. -/
theorem lonerProblem_insertWorker_r_loner :
    lonerProblem.agentMenu (Sum.inr .w0)
      (lonerProblem.insertWorker lonerProblem_isBipartite lonerProblem_isLinearWorker
        lonerProblem_isCardinallyMonotoneFirm .w0 lonerDeletedStableR).contracts = ∅ :=
  lonerProblem_insertWorker_r_trace_and_loner.2.2.2

end LonerExample

end Papers.arxiv_2401_00748
