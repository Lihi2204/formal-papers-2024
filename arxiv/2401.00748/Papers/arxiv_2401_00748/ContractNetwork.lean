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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Set.Finite.Range
public import Papers.arxiv_2401_00748.ChoiceFunction

/-!
# Contract Networks, Stability Problems, and Blair Order on Stable Systems

This module formalizes contract-network frames, Plott stability problems, stable contract systems,
bipartite and non-interacting agent partitions, and the firm-side and worker-side Blair orders on
stable systems under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_00748.Frame`: contract-network frames (skeletons) on agent set `N` and
  contract set `E`, where each contract involves at least two distinct participating agents, with
  participant sets `participants` (`P(e)`), agent contract sets `contractsOf` (`E(a)`), agent
  contract subtypes `AgentContract`, and restricted menus `agentMenu` (`S(a) = S ∩ E(a)`).
* `Papers.arxiv_2401_00748.Frame.WorkersNonInteracting`,
  `Papers.arxiv_2401_00748.Frame.FirmsNonInteracting`,
  `Papers.arxiv_2401_00748.Frame.IsBipartite`,
  `Papers.arxiv_2401_00748.Frame.isBipartite_iff_nonInteracting`: partitioned agent frames on
  `M ⊕ W`, equivalence between non-interaction within both sides and paired `M`–`W` contracts,
  canonical bipartite constructor `ofBipartite`, and finite double-counting identities
  `IsBipartite.ncard_eq_sum_activeFirms` and `IsBipartite.ncard_eq_sum_activeWorkers`.
* `Papers.arxiv_2401_00748.Problem`: stability problems equipping each agent `a : N` of a frame
  with a Plott choice function `C_a` on `E(a)`, together with agent-level linearity, sequentiality,
  quotability, and cardinal-monotonicity predicates.
* `Papers.arxiv_2401_00748.Problem.IsAcceptableFor`,
  `Papers.arxiv_2401_00748.Problem.IsDesirableFor`,
  `Papers.arxiv_2401_00748.Problem.IsBlocking`,
  `Papers.arxiv_2401_00748.Problem.IsStable`: individual acceptability, desirability, blocking
  contracts, and stable contract systems.
* `Papers.arxiv_2401_00748.Problem.AgentLe`,
  `Papers.arxiv_2401_00748.Problem.FirmLe`,
  `Papers.arxiv_2401_00748.Problem.WorkerLe`,
  `Papers.arxiv_2401_00748.StableSystem`: carrier of stable contract systems, the firm-side
  Blair preorder `StableSystem.instPreorder`, and the partial order
  `StableSystem.partialOrderOfWorkersNonInteracting` (`StableSystem.instPartialOrder`) when workers
  do not interact directly, together with sharpness when workers interact directly.

## Source correspondence

* Section 3 of `arXiv:2401.00748v1` (`sequent-3.tex`, lines 144–159):
  - Network frame, participant sets `P(e)`, agent contract sets `E(a)`, Plott stability problems,
    and linear/sequential/cardinally-monotone agents (`Frame`, `Problem`, `IsLinearAgent`,
    `IsSequentialAgent`, `IsCardinallyMonotoneAgent`).
  - Definition of stability (`IsAcceptableFor`, `IsDesirableFor`, `IsBlocking`, `IsStable`,
    `isStable_iff_forall_mem_of_desirable`) and bipartite framing (`Frame.IsBipartite`,
    `Frame.IsBipartite.isBlocking_iff`).
* Section 4 of `arXiv:2401.00748v1` (`sequent-3.tex`,
  lines 278, 286, 307–318):
  - Set `St(I)` of stable contract systems (`StableSystem`).
  - Non-interacting workers `|P(e) ∩ W| ≤ 1` (`Frame.WorkersNonInteracting`,
    `Frame.workersNonInteracting_iff_ncard_le_one`).
  - Agent-wise and group-wise Blair orders `≼_m` and `≼_M` (`Problem.AgentLe`, `Problem.FirmLe`,
    `Problem.WorkerLe`, `StableSystem.instPreorder`,
    `StableSystem.partialOrderOfWorkersNonInteracting`, `StableSystem.instPartialOrder`).
  - Characterization of bipartite frames by non-interaction within `M` and `W`
    (`Frame.isBipartite_iff_nonInteracting`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_00748

/-- A contract-network frame (skeleton) on agent type `N` and contract type `E`, specifying which
agents participate in each contract so that every contract involves at least two distinct agents. -/
@[ext]
structure Frame (N E : Type*) where
  /-- Incidence relation `a ∈ P(e)` (equivalently `e ∈ E(a)`). -/
  participates : N → E → Prop
  /-- Every contract in the network is concluded between at least two distinct agents. -/
  exists_ne_participates :
    ∀ e : E, ∃ a₁ a₂ : N, a₁ ≠ a₂ ∧ participates a₁ e ∧ participates a₂ e

namespace Frame

section Basic

variable {N E : Type*}

/-- The set `P(e)` of agents participating in contract `e`. -/
def participants (F : Frame N E) (e : E) : Set N := {a : N | F.participates a e}

theorem participants_def (F : Frame N E) (e : E) :
    F.participants e = {a : N | F.participates a e} := by rfl

@[simp, grind =]
theorem mem_participants_iff (F : Frame N E) (e : E) (a : N) :
    a ∈ F.participants e ↔ F.participates a e := Iff.rfl

/-- Every contract has at least one participating agent. -/
theorem participants_nonempty (F : Frame N E) (e : E) : (F.participants e).Nonempty := by
  rcases F.exists_ne_participates e with ⟨a₁, _, _, ha₁, _⟩
  exact ⟨a₁, ha₁⟩

/-- On a finite agent set, every contract has at least two distinct participants. -/
theorem two_le_ncard_participants [Finite N] (F : Frame N E) (e : E) :
    2 ≤ (F.participants e).ncard := by
  rcases F.exists_ne_participates e with ⟨a₁, a₂, hne, ha₁, ha₂⟩
  have hsub : ({a₁, a₂} : Set N) ⊆ F.participants e := by
    intro a ha
    rcases ha with rfl | ha'
    · exact ha₁
    · exact Set.mem_singleton_iff.mp ha' ▸ ha₂
  calc
    2 = ({a₁, a₂} : Set N).ncard := (Set.ncard_pair hne).symm
    _ ≤ (F.participants e).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)

/-- The set `E(a)` of contracts in which agent `a` participates. -/
def contractsOf (F : Frame N E) (a : N) : Set E := {e : E | F.participates a e}

theorem contractsOf_def (F : Frame N E) (a : N) :
    F.contractsOf a = {e : E | F.participates a e} := by rfl

@[simp, grind =]
theorem mem_contractsOf_iff (F : Frame N E) (a : N) (e : E) :
    e ∈ F.contractsOf a ↔ F.participates a e := Iff.rfl

/-- Incidence duality between `E(a)` and `P(e)`: `e ∈ E(a)` iff `a ∈ P(e)`. -/
theorem mem_contractsOf_iff_mem_participants (F : Frame N E) (a : N) (e : E) :
    e ∈ F.contractsOf a ↔ a ∈ F.participants e := Iff.rfl

/-- Subtype of contracts `E(a)` in which agent `a` participates. -/
abbrev AgentContract (F : Frame N E) (a : N) : Type _ := {e : E // F.participates a e}

/-- The restricted menu `S(a) = S ∩ E(a)` of contracts in `S` involving agent `a`, viewed as a
subset of `F.AgentContract a`. -/
def agentMenu (F : Frame N E) (a : N) (S : Set E) : Set (F.AgentContract a) :=
  {e | (e : E) ∈ S}

theorem agentMenu_def (F : Frame N E) (a : N) (S : Set E) :
    F.agentMenu a S = {e : F.AgentContract a | (e : E) ∈ S} := by rfl

@[simp, grind =]
theorem mem_agentMenu_iff (F : Frame N E) (a : N) (S : Set E) (e : F.AgentContract a) :
    e ∈ F.agentMenu a S ↔ (e : E) ∈ S := Iff.rfl

/-- Restricting the empty contract set to any agent yields the empty menu. -/
@[simp, grind =]
theorem agentMenu_empty (F : Frame N E) (a : N) : F.agentMenu a ∅ = ∅ := by
  ext e; simp

/-- Restricting the full contract set to any agent yields the full subtype menu. -/
@[simp, grind =]
theorem agentMenu_univ (F : Frame N E) (a : N) : F.agentMenu a Set.univ = Set.univ := by
  ext e; simp

/-- `agentMenu` distributes over binary union. -/
theorem agentMenu_union (F : Frame N E) (a : N) (S T : Set E) :
    F.agentMenu a (S ∪ T) = F.agentMenu a S ∪ F.agentMenu a T := by
  ext e; simp

/-- `agentMenu` distributes over binary intersection. -/
theorem agentMenu_inter (F : Frame N E) (a : N) (S T : Set E) :
    F.agentMenu a (S ∩ T) = F.agentMenu a S ∩ F.agentMenu a T := by
  ext e; simp

/-- `agentMenu` distributes over set difference. -/
theorem agentMenu_sdiff (F : Frame N E) (a : N) (S T : Set E) :
    F.agentMenu a (S \ T) = F.agentMenu a S \ F.agentMenu a T := by
  ext e; simp

/-- `agentMenu` is monotone with respect to inclusion of contract sets. -/
theorem agentMenu_mono (F : Frame N E) (a : N) {S T : Set E} (hST : S ⊆ T) :
    F.agentMenu a S ⊆ F.agentMenu a T :=
  fun _ he ↦ hST he

/-- Restricting `S ∪ {e}` to a participating agent `a` adjoins `⟨e, ha⟩` to `S(a)`. -/
theorem agentMenu_union_singleton_of_participates (F : Frame N E) {a : N} {e : E}
    (ha : F.participates a e) (S : Set E) :
    F.agentMenu a (S ∪ {e}) = F.agentMenu a S ∪ {⟨e, ha⟩} := by
  ext x; simp [Subtype.ext_iff]

/-- Restricting `S ∪ {e}` to a non-participating agent `a` leaves `S(a)` unchanged. -/
theorem agentMenu_union_singleton_of_not_participates (F : Frame N E) {a : N} {e : E}
    (ha : ¬ F.participates a e) (S : Set E) :
    F.agentMenu a (S ∪ {e}) = F.agentMenu a S := by
  ext ⟨e', ha'⟩
  simp only [mem_agentMenu_iff, Set.mem_union, Set.mem_singleton_iff, or_iff_left_iff_imp]
  rintro rfl
  exact False.elim (ha ha')

/-- Restricting `S \ {e}` to a participating agent `a` removes `⟨e, ha⟩` from `S(a)`. -/
theorem agentMenu_sdiff_singleton_of_participates (F : Frame N E) {a : N} {e : E}
    (ha : F.participates a e) (S : Set E) :
    F.agentMenu a (S \ {e}) = F.agentMenu a S \ {⟨e, ha⟩} := by
  ext x; simp [Subtype.ext_iff]

/-- Restricting `S \ {e}` to a non-participating agent `a` leaves `S(a)` unchanged. -/
theorem agentMenu_sdiff_singleton_of_not_participates (F : Frame N E) {a : N} {e : E}
    (ha : ¬ F.participates a e) (S : Set E) :
    F.agentMenu a (S \ {e}) = F.agentMenu a S := by
  ext ⟨e', ha'⟩
  simp only [mem_agentMenu_iff, Set.mem_sdiff, Set.mem_singleton_iff, and_iff_left_iff_imp]
  rintro _ rfl
  exact ha ha'

/-- Pushing `F.agentMenu a S` back to `Set E` via `Subtype.val` recovers `S ∩ E(a)`. -/
theorem image_val_agentMenu (F : Frame N E) (a : N) (S : Set E) :
    Subtype.val '' F.agentMenu a S = S ∩ F.contractsOf a := by
  ext e
  simp only [Set.mem_image, mem_agentMenu_iff, Set.mem_inter_iff, mem_contractsOf_iff]
  exact ⟨fun ⟨⟨_, ha⟩, heS, rfl⟩ ↦ ⟨heS, ha⟩, fun ⟨heS, ha⟩ ↦ ⟨⟨e, ha⟩, heS, rfl⟩⟩

/-- Two contract sets induce the same menu for agent `a` if and only if they have the same
intersection with `E(a)`. -/
theorem agentMenu_eq_iff (F : Frame N E) (a : N) (S T : Set E) :
    F.agentMenu a S = F.agentMenu a T ↔ S ∩ F.contractsOf a = T ∩ F.contractsOf a := by
  rw [← F.image_val_agentMenu a S, ← F.image_val_agentMenu a T]
  exact (Set.image_injective.mpr Subtype.val_injective).eq_iff.symm

/-- Cardinality of `F.agentMenu a S` equals the cardinality of `S ∩ E(a)`. -/
theorem ncard_agentMenu (F : Frame N E) (a : N) (S : Set E) :
    (F.agentMenu a S).ncard = (S ∩ F.contractsOf a).ncard := by
  rw [← F.image_val_agentMenu a S, Set.ncard_image_of_injective _ Subtype.val_injective]

end Basic

section Partitioned

variable {M W E : Type*}

/-- Workers in `W` do not interact directly (`|P(e) ∩ W| ≤ 1` for every contract `e`). -/
def WorkersNonInteracting (F : Frame (M ⊕ W) E) : Prop :=
  ∀ e : E, {w : W | F.participates (Sum.inr w) e}.Subsingleton

theorem workersNonInteracting_def (F : Frame (M ⊕ W) E) :
    F.WorkersNonInteracting =
      ∀ e : E, {w : W | F.participates (Sum.inr w) e}.Subsingleton := by rfl

@[simp, grind =]
theorem workersNonInteracting_iff (F : Frame (M ⊕ W) E) :
    F.WorkersNonInteracting ↔
      ∀ e : E, {w : W | F.participates (Sum.inr w) e}.Subsingleton := Iff.rfl

/-- On a finite worker type `W`, `WorkersNonInteracting` is equivalent to every contract having at
most one worker participant (`|P(e) ∩ W| ≤ 1`). -/
theorem workersNonInteracting_iff_ncard_le_one [Finite W] (F : Frame (M ⊕ W) E) :
    F.WorkersNonInteracting ↔
      ∀ e : E, {w : W | F.participates (Sum.inr w) e}.ncard ≤ 1 := by
  refine forall_congr' fun e ↦ ?_
  rw [Set.ncard_le_one_iff (Set.toFinite _)]
  exact ⟨fun h _ _ ha hb ↦ h ha hb, fun h _ ha _ hb ↦ h ha hb⟩

/-- Firms in `M` do not interact directly (`|P(e) ∩ M| ≤ 1` for every contract `e`). -/
def FirmsNonInteracting (F : Frame (M ⊕ W) E) : Prop :=
  ∀ e : E, {m : M | F.participates (Sum.inl m) e}.Subsingleton

theorem firmsNonInteracting_def (F : Frame (M ⊕ W) E) :
    F.FirmsNonInteracting =
      ∀ e : E, {m : M | F.participates (Sum.inl m) e}.Subsingleton := by rfl

@[simp, grind =]
theorem firmsNonInteracting_iff (F : Frame (M ⊕ W) E) :
    F.FirmsNonInteracting ↔
      ∀ e : E, {m : M | F.participates (Sum.inl m) e}.Subsingleton := Iff.rfl

/-- On a finite firm type `M`, `FirmsNonInteracting` is equivalent to every contract having at most
one firm participant (`|P(e) ∩ M| ≤ 1`). -/
theorem firmsNonInteracting_iff_ncard_le_one [Finite M] (F : Frame (M ⊕ W) E) :
    F.FirmsNonInteracting ↔
      ∀ e : E, {m : M | F.participates (Sum.inl m) e}.ncard ≤ 1 := by
  refine forall_congr' fun e ↦ ?_
  rw [Set.ncard_le_one_iff (Set.toFinite _)]
  exact ⟨fun h _ _ ha hb ↦ h ha hb, fun h _ ha _ hb ↦ h ha hb⟩

/-- When workers do not interact directly, every contract involves at least one firm in `M`. -/
theorem WorkersNonInteracting.exists_firm_participates {F : Frame (M ⊕ W) E}
    (hNI : F.WorkersNonInteracting) (e : E) :
    ∃ m : M, F.participates (Sum.inl m) e := by
  rcases F.exists_ne_participates e with ⟨a₁, a₂, hne, ha₁, ha₂⟩
  cases a₁ with
  | inl m₁ => exact ⟨m₁, ha₁⟩
  | inr w₁ =>
    cases a₂ with
    | inl m₂ => exact ⟨m₂, ha₂⟩
    | inr w₂ => exact False.elim (hne (congrArg Sum.inr (hNI e ha₁ ha₂)))

/-- When firms do not interact directly, every contract involves at least one worker in `W`. -/
theorem FirmsNonInteracting.exists_worker_participates {F : Frame (M ⊕ W) E}
    (hNI : F.FirmsNonInteracting) (e : E) :
    ∃ w : W, F.participates (Sum.inr w) e := by
  rcases F.exists_ne_participates e with ⟨a₁, a₂, hne, ha₁, ha₂⟩
  cases a₁ with
  | inr w₁ => exact ⟨w₁, ha₁⟩
  | inl m₁ =>
    cases a₂ with
    | inr w₂ => exact ⟨w₂, ha₂⟩
    | inl m₂ => exact False.elim (hne (congrArg Sum.inl (hNI e ha₁ ha₂)))

/-- When workers do not interact directly, every contract set `S` is covered by the firm menus
`S(m)` for `m : M`. -/
theorem WorkersNonInteracting.iUnion_image_agentMenu_inl {F : Frame (M ⊕ W) E}
    (hNI : F.WorkersNonInteracting) (S : Set E) :
    (⋃ m : M, Subtype.val '' F.agentMenu (Sum.inl m) S) = S := by
  ext e
  simp only [Set.mem_iUnion, F.image_val_agentMenu, Set.mem_inter_iff, mem_contractsOf_iff]
  exact ⟨fun ⟨_, heS, _⟩ ↦ heS,
    fun heS ↦ let ⟨m, hm⟩ := hNI.exists_firm_participates e; ⟨m, heS, hm⟩⟩

/-- When firms do not interact directly, every contract set `S` is covered by the worker menus
`S(w)` for `w : W`. -/
theorem FirmsNonInteracting.iUnion_image_agentMenu_inr {F : Frame (M ⊕ W) E}
    (hNI : F.FirmsNonInteracting) (S : Set E) :
    (⋃ w : W, Subtype.val '' F.agentMenu (Sum.inr w) S) = S := by
  ext e
  simp only [Set.mem_iUnion, F.image_val_agentMenu, Set.mem_inter_iff, mem_contractsOf_iff]
  exact ⟨fun ⟨_, heS, _⟩ ↦ heS,
    fun heS ↦ let ⟨w, hw⟩ := hNI.exists_worker_participates e; ⟨w, heS, hw⟩⟩

/-- When firms do not interact directly, assembling a family of firm menus `Am m ⊆ E(m)` via union
recovers `Am m` as the `m`-menu of the union for every firm `m`. -/
theorem FirmsNonInteracting.agentMenu_iUnion_inl {F : Frame (M ⊕ W) E}
    (hNI : F.FirmsNonInteracting) (Am : ∀ m : M, Set (F.AgentContract (Sum.inl m))) (m : M) :
    F.agentMenu (Sum.inl m) (⋃ m' : M, Subtype.val '' Am m') = Am m := by
  ext ⟨e, hm⟩
  simp only [mem_agentMenu_iff, Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨m', ⟨e', hm'⟩, he'Mem, rfl⟩
    have hEq : m' = m := hNI e' hm' hm
    subst hEq
    exact he'Mem
  · intro heMem
    exact ⟨m, ⟨e, hm⟩, heMem, rfl⟩

/-- When workers do not interact directly, assembling a family of worker menus `Aw w ⊆ E(w)` via
union recovers `Aw w` as the `w`-menu of the union for every worker `w`. -/
theorem WorkersNonInteracting.agentMenu_iUnion_inr {F : Frame (M ⊕ W) E}
    (hNI : F.WorkersNonInteracting) (Aw : ∀ w : W, Set (F.AgentContract (Sum.inr w))) (w : W) :
    F.agentMenu (Sum.inr w) (⋃ w' : W, Subtype.val '' Aw w') = Aw w := by
  ext ⟨e, hw⟩
  simp only [mem_agentMenu_iff, Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨w', ⟨e', hw'⟩, he'Mem, rfl⟩
    have hEq : w' = w := hNI e' hw' hw
    subst hEq
    exact he'Mem
  · intro heMem
    exact ⟨w, ⟨e, hw⟩, heMem, rfl⟩

/-- A frame on `M ⊕ W` is bipartite if every contract involves a unique firm in `M` and a unique
worker in `W`. -/
def IsBipartite (F : Frame (M ⊕ W) E) : Prop :=
  ∀ e : E, (∃! m : M, F.participates (Sum.inl m) e) ∧ (∃! w : W, F.participates (Sum.inr w) e)

theorem isBipartite_def (F : Frame (M ⊕ W) E) :
    F.IsBipartite =
      ∀ e : E, (∃! m : M, F.participates (Sum.inl m) e) ∧
        (∃! w : W, F.participates (Sum.inr w) e) := by rfl

@[simp, grind =]
theorem isBipartite_iff (F : Frame (M ⊕ W) E) :
    F.IsBipartite ↔
      ∀ e : E, (∃! m : M, F.participates (Sum.inl m) e) ∧
        (∃! w : W, F.participates (Sum.inr w) e) := Iff.rfl

/-- A frame on `M ⊕ W` is bipartite (all contracts are paired between `M` and `W`) if and only if
agents within `M` and agents within `W` do not interact directly. -/
theorem isBipartite_iff_nonInteracting (F : Frame (M ⊕ W) E) :
    F.IsBipartite ↔ F.FirmsNonInteracting ∧ F.WorkersNonInteracting := by
  constructor
  · intro hB
    refine ⟨fun e _ hm₁ _ hm₂ ↦ (hB e).1.unique hm₁ hm₂,
      fun e _ hw₁ _ hw₂ ↦ (hB e).2.unique hw₁ hw₂⟩
  · rintro ⟨hM, hW⟩ e
    rcases hW.exists_firm_participates e with ⟨m, hm⟩
    rcases hM.exists_worker_participates e with ⟨w, hw⟩
    exact ⟨⟨m, hm, fun _ hm' ↦ hM e hm' hm⟩, ⟨w, hw, fun _ hw' ↦ hW e hw' hw⟩⟩

/-- Every bipartite frame has non-interacting firms. -/
theorem IsBipartite.firmsNonInteracting {F : Frame (M ⊕ W) E} (h : F.IsBipartite) :
    F.FirmsNonInteracting := (F.isBipartite_iff_nonInteracting.mp h).1

/-- Every bipartite frame has non-interacting workers. -/
theorem IsBipartite.workersNonInteracting {F : Frame (M ⊕ W) E} (h : F.IsBipartite) :
    F.WorkersNonInteracting := (F.isBipartite_iff_nonInteracting.mp h).2

/-- The unique firm in `M` participating in contract `e` in a bipartite frame. -/
noncomputable def IsBipartite.firm {F : Frame (M ⊕ W) E} (h : F.IsBipartite) (e : E) : M :=
  (h e).1.choose

/-- The unique worker in `W` participating in contract `e` in a bipartite frame. -/
noncomputable def IsBipartite.worker {F : Frame (M ⊕ W) E} (h : F.IsBipartite) (e : E) : W :=
  (h e).2.choose

/-- `h.firm e` participates in contract `e`. -/
theorem IsBipartite.participates_firm {F : Frame (M ⊕ W) E} (h : F.IsBipartite) (e : E) :
    F.participates (Sum.inl (h.firm e)) e :=
  (h e).1.choose_spec.1

/-- `h.worker e` participates in contract `e`. -/
theorem IsBipartite.participates_worker {F : Frame (M ⊕ W) E} (h : F.IsBipartite) (e : E) :
    F.participates (Sum.inr (h.worker e)) e :=
  (h e).2.choose_spec.1

/-- A firm `m : M` participates in contract `e` if and only if `m = h.firm e`. -/
theorem IsBipartite.participates_inl_iff {F : Frame (M ⊕ W) E} (h : F.IsBipartite)
    {m : M} {e : E} :
    F.participates (Sum.inl m) e ↔ m = h.firm e :=
  ⟨(h e).1.choose_spec.2 m, fun hm ↦ hm ▸ h.participates_firm e⟩

/-- A worker `w : W` participates in contract `e` if and only if `w = h.worker e`. -/
theorem IsBipartite.participates_inr_iff {F : Frame (M ⊕ W) E} (h : F.IsBipartite)
    {w : W} {e : E} :
    F.participates (Sum.inr w) e ↔ w = h.worker e :=
  ⟨(h e).2.choose_spec.2 w, fun hw ↦ hw ▸ h.participates_worker e⟩

/-- In a bipartite frame, `P(e)` equals `{Sum.inl (h.firm e), Sum.inr (h.worker e)}`. -/
theorem IsBipartite.participants_eq {F : Frame (M ⊕ W) E} (h : F.IsBipartite) (e : E) :
    F.participants e = {Sum.inl (h.firm e), Sum.inr (h.worker e)} := by
  ext a
  cases a with
  | inl m => simp [h.participates_inl_iff]
  | inr w => simp [h.participates_inr_iff]

/-- Every contract in a bipartite frame has exactly two participants. -/
theorem IsBipartite.ncard_participants {F : Frame (M ⊕ W) E} (h : F.IsBipartite) (e : E) :
    (F.participants e).ncard = 2 := by
  rw [h.participants_eq e, Set.ncard_pair Sum.inl_ne_inr]

/-- Canonical constructor of a bipartite frame from endpoint maps `firm : E → M` and
`worker : E → W`. -/
@[expose]
def ofBipartite (firm : E → M) (worker : E → W) : Frame (M ⊕ W) E where
  participates := Sum.elim (fun m e ↦ firm e = m) (fun w e ↦ worker e = w)
  exists_ne_participates e := by
    exact ⟨Sum.inl (firm e), Sum.inr (worker e), Sum.inl_ne_inr, rfl, rfl⟩

theorem ofBipartite_def (firm : E → M) (worker : E → W) :
    ofBipartite firm worker =
      ⟨Sum.elim (fun m e ↦ firm e = m) (fun w e ↦ worker e = w),
        fun e ↦ ⟨Sum.inl (firm e), Sum.inr (worker e), Sum.inl_ne_inr, rfl, rfl⟩⟩ := by rfl

@[simp, grind =]
theorem participates_ofBipartite_inl (firm : E → M) (worker : E → W) (m : M) (e : E) :
    (ofBipartite firm worker).participates (Sum.inl m) e ↔ firm e = m := Iff.rfl

@[simp, grind =]
theorem participates_ofBipartite_inr (firm : E → M) (worker : E → W) (w : W) (e : E) :
    (ofBipartite firm worker).participates (Sum.inr w) e ↔ worker e = w := Iff.rfl

/-- Every frame built by `ofBipartite` is bipartite. -/
theorem isBipartite_ofBipartite (firm : E → M) (worker : E → W) :
    (ofBipartite firm worker).IsBipartite :=
  fun e ↦ ⟨⟨firm e, rfl, fun _ hm ↦ hm.symm⟩, ⟨worker e, rfl, fun _ hw ↦ hw.symm⟩⟩

@[simp, grind =]
theorem firm_ofBipartite (firm : E → M) (worker : E → W) (e : E) :
    (isBipartite_ofBipartite firm worker).firm e = firm e :=
  ((isBipartite_ofBipartite firm worker).participates_inl_iff.mp rfl).symm

@[simp, grind =]
theorem worker_ofBipartite (firm : E → M) (worker : E → W) (e : E) :
    (isBipartite_ofBipartite firm worker).worker e = worker e :=
  ((isBipartite_ofBipartite firm worker).participates_inr_iff.mp rfl).symm

/-- In a bipartite frame, every contract set `S` decomposes as the union of its firm menus. -/
theorem IsBipartite.iUnion_image_agentMenu_inl {F : Frame (M ⊕ W) E} (h : F.IsBipartite)
    (S : Set E) :
    (⋃ m : M, Subtype.val '' F.agentMenu (Sum.inl m) S) = S :=
  h.workersNonInteracting.iUnion_image_agentMenu_inl S

/-- In a bipartite frame, every contract set `S` decomposes as the union of its worker menus. -/
theorem IsBipartite.iUnion_image_agentMenu_inr {F : Frame (M ⊕ W) E} (h : F.IsBipartite)
    (S : Set E) :
    (⋃ w : W, Subtype.val '' F.agentMenu (Sum.inr w) S) = S :=
  h.firmsNonInteracting.iUnion_image_agentMenu_inr S

/-- Finite set of firms participating in at least one contract of a bipartite frame on a finite
contract type `E`. -/
noncomputable def IsBipartite.activeFirms {F : Frame (M ⊕ W) E} (h : F.IsBipartite) [Finite E] :
    Finset M :=
  (Set.toFinite (Set.range h.firm)).toFinset

theorem IsBipartite.activeFirms_def {F : Frame (M ⊕ W) E} (h : F.IsBipartite) [Finite E] :
    h.activeFirms = (Set.toFinite (Set.range h.firm)).toFinset := by rfl

@[simp, grind =]
theorem IsBipartite.mem_activeFirms_iff {F : Frame (M ⊕ W) E} (h : F.IsBipartite) [Finite E]
    {m : M} :
    m ∈ h.activeFirms ↔ ∃ e : E, h.firm e = m := by
  simp [IsBipartite.activeFirms]

/-- Finite set of workers participating in at least one contract of a bipartite frame on a finite
contract type `E`. -/
noncomputable def IsBipartite.activeWorkers {F : Frame (M ⊕ W) E} (h : F.IsBipartite) [Finite E] :
    Finset W :=
  (Set.toFinite (Set.range h.worker)).toFinset

theorem IsBipartite.activeWorkers_def {F : Frame (M ⊕ W) E} (h : F.IsBipartite) [Finite E] :
    h.activeWorkers = (Set.toFinite (Set.range h.worker)).toFinset := by rfl

@[simp, grind =]
theorem IsBipartite.mem_activeWorkers_iff {F : Frame (M ⊕ W) E} (h : F.IsBipartite) [Finite E]
    {w : W} :
    w ∈ h.activeWorkers ↔ ∃ e : E, h.worker e = w := by
  simp [IsBipartite.activeWorkers]

private theorem ncard_eq_sum_range_fiber {α : Type*} [Finite E] (f : E → α) (S : Set E) :
    S.ncard = ∑ a ∈ (Set.toFinite (Set.range f)).toFinset, {e ∈ S | f e = a}.ncard := by
  classical
  let s : Finset E := (Set.toFinite S).toFinset
  have hS : S.ncard = s.card := Set.ncard_eq_toFinset_card S (Set.toFinite S)
  have hMaps : ∀ e ∈ s, f e ∈ (Set.toFinite (Set.range f)).toFinset :=
    fun e _ ↦ (Set.Finite.mem_toFinset (Set.toFinite (Set.range f))).mpr (Set.mem_range_self e)
  rw [hS, Finset.card_eq_sum_card_fiberwise hMaps]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hFib : ({e ∈ S | f e = a} : Set E) = ↑({e ∈ s | f e = a} : Finset E) := by
    ext e; simp [s]
  rw [hFib, Set.ncard_coe_finset]

/-- Firm-side partition counting in a finite bipartite frame: `|S|` equals the sum of `|S(m)|`
over all active firms `m`. -/
theorem IsBipartite.ncard_eq_sum_activeFirms {F : Frame (M ⊕ W) E} (h : F.IsBipartite)
    [Finite E] (S : Set E) :
    S.ncard = ∑ m ∈ h.activeFirms, (F.agentMenu (Sum.inl m) S).ncard := by
  rw [ncard_eq_sum_range_fiber h.firm S, IsBipartite.activeFirms_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [F.ncard_agentMenu]
  congr 1
  ext e
  simp [h.participates_inl_iff, eq_comm]

/-- Worker-side partition counting in a finite bipartite frame: `|S|` equals the sum of `|S(w)|`
over all active workers `w`. -/
theorem IsBipartite.ncard_eq_sum_activeWorkers {F : Frame (M ⊕ W) E} (h : F.IsBipartite)
    [Finite E] (S : Set E) :
    S.ncard = ∑ w ∈ h.activeWorkers, (F.agentMenu (Sum.inr w) S).ncard := by
  rw [ncard_eq_sum_range_fiber h.worker S, IsBipartite.activeWorkers_def]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [F.ncard_agentMenu]
  congr 1
  ext e
  simp [h.participates_inr_iff, eq_comm]

/-- Double-counting identity equating the sum of firm menu sizes to the sum of worker menu sizes in
a finite bipartite frame. -/
theorem IsBipartite.sum_activeFirms_ncard_eq_sum_activeWorkers {F : Frame (M ⊕ W) E}
    (h : F.IsBipartite) [Finite E] (S : Set E) :
    (∑ m ∈ h.activeFirms, (F.agentMenu (Sum.inl m) S).ncard) =
      ∑ w ∈ h.activeWorkers, (F.agentMenu (Sum.inr w) S).ncard := by
  rw [← h.ncard_eq_sum_activeFirms S, ← h.ncard_eq_sum_activeWorkers S]

end Partitioned

end Frame

/-- A stability problem on agent type `N` and contract type `E`, equipping a contract-network
frame with a Plott choice function `C_a` on `E(a)` for each agent `a : N`. -/
@[ext]
structure Problem (N E : Type*) extends Frame N E where
  /-- Plott choice function `C_a` of each agent `a` on the contract set `E(a)`. -/
  choice : ∀ a : N, ChoiceFunction (toFrame.AgentContract a)
  /-- Every agent's choice function is Plott (consistent and substitutable). -/
  isPlott : ∀ a : N, (choice a).IsPlott

namespace Problem

section AgentsAndStability

variable {N E : Type*}

/-- `Fact` instance witnessing that each agent's choice function in `I` is Plott. -/
instance instFactIsPlott (I : Problem N E) (a : N) : Fact ((I.choice a).IsPlott) :=
  ⟨I.isPlott a⟩

/-- Every agent's choice function in a stability problem is consistent. -/
theorem isConsistent (I : Problem N E) (a : N) : (I.choice a).IsConsistent :=
  ((ChoiceFunction.isPlott_iff (I.choice a)).mp (I.isPlott a)).1

/-- Every agent's choice function in a stability problem satisfies substitution. -/
theorem isSubstitutable (I : Problem N E) (a : N) : (I.choice a).IsSubstitutable :=
  ((ChoiceFunction.isPlott_iff (I.choice a)).mp (I.isPlott a)).2

/-- Agent `a` is linear if `I.choice a` maximizes a linear order on `E(a)`. -/
def IsLinearAgent (I : Problem N E) (a : N) : Prop := (I.choice a).IsLinear

theorem isLinearAgent_def (I : Problem N E) (a : N) :
    I.IsLinearAgent a = (I.choice a).IsLinear := by rfl

@[simp, grind =]
theorem isLinearAgent_iff (I : Problem N E) (a : N) :
    I.IsLinearAgent a ↔ (I.choice a).IsLinear := Iff.rfl

/-- Agent `a` is sequential with positive quota `q` if `I.choice a` is a `q`-stage sequential
composition of linear choice functions on `E(a)`. -/
def IsSequentialWithQuotaAgent (I : Problem N E) (a : N) (q : ℕ) : Prop :=
  (I.choice a).IsSequentialWithQuota q

theorem isSequentialWithQuotaAgent_def (I : Problem N E) (a : N) (q : ℕ) :
    I.IsSequentialWithQuotaAgent a q = (I.choice a).IsSequentialWithQuota q := by rfl

@[simp, grind =]
theorem isSequentialWithQuotaAgent_iff (I : Problem N E) (a : N) (q : ℕ) :
    I.IsSequentialWithQuotaAgent a q ↔ (I.choice a).IsSequentialWithQuota q := Iff.rfl

/-- Agent `a` is sequential if `I.choice a` is sequential with some positive quota. -/
def IsSequentialAgent (I : Problem N E) (a : N) : Prop := (I.choice a).IsSequential

theorem isSequentialAgent_def (I : Problem N E) (a : N) :
    I.IsSequentialAgent a = (I.choice a).IsSequential := by rfl

@[simp, grind =]
theorem isSequentialAgent_iff (I : Problem N E) (a : N) :
    I.IsSequentialAgent a ↔ (I.choice a).IsSequential := Iff.rfl

/-- Agent `a` is cardinally monotone if `I.choice a` is cardinally monotone on `E(a)`. -/
def IsCardinallyMonotoneAgent (I : Problem N E) (a : N) : Prop :=
  (I.choice a).IsCardinallyMonotone

theorem isCardinallyMonotoneAgent_def (I : Problem N E) (a : N) :
    I.IsCardinallyMonotoneAgent a = (I.choice a).IsCardinallyMonotone := by rfl

@[simp, grind =]
theorem isCardinallyMonotoneAgent_iff (I : Problem N E) (a : N) :
    I.IsCardinallyMonotoneAgent a ↔ (I.choice a).IsCardinallyMonotone := Iff.rfl

/-- Agent `a` is `q`-quotable if `I.choice a` has quota `q` on `E(a)`. -/
def IsQuotableAgent (I : Problem N E) (a : N) (q : ℕ) : Prop := (I.choice a).IsQuotable q

theorem isQuotableAgent_def (I : Problem N E) (a : N) (q : ℕ) :
    I.IsQuotableAgent a q = (I.choice a).IsQuotable q := by rfl

@[simp, grind =]
theorem isQuotableAgent_iff (I : Problem N E) (a : N) (q : ℕ) :
    I.IsQuotableAgent a q ↔ (I.choice a).IsQuotable q := Iff.rfl

/-- Every linear agent is sequential with quota `1`. -/
theorem IsLinearAgent.isSequentialWithQuotaAgent_one {I : Problem N E} {a : N}
    (h : I.IsLinearAgent a) : I.IsSequentialWithQuotaAgent a 1 :=
  h.isSequentialWithQuota_one

/-- Every linear agent is sequential. -/
theorem IsLinearAgent.isSequentialAgent {I : Problem N E} {a : N} (h : I.IsLinearAgent a) :
    I.IsSequentialAgent a :=
  h.isSequential

/-- Every agent sequential with quota `q` is sequential. -/
theorem IsSequentialWithQuotaAgent.isSequentialAgent {I : Problem N E} {a : N} {q : ℕ}
    (h : I.IsSequentialWithQuotaAgent a q) : I.IsSequentialAgent a :=
  (ChoiceFunction.isSequential_iff (I.choice a)).mpr ⟨q, h⟩

/-- On a finite contract set, every linear agent is `1`-quotable. -/
theorem IsLinearAgent.isQuotableAgent_one [Finite E] {I : Problem N E} {a : N}
    (h : I.IsLinearAgent a) : I.IsQuotableAgent a 1 :=
  h.isQuotable_one

/-- On a finite contract set, every linear agent is cardinally monotone. -/
theorem IsLinearAgent.isCardinallyMonotoneAgent [Finite E] {I : Problem N E} {a : N}
    (h : I.IsLinearAgent a) : I.IsCardinallyMonotoneAgent a :=
  h.isCardinallyMonotone

/-- On a finite contract set, every agent sequential with quota `q` is `q`-quotable. -/
theorem IsSequentialWithQuotaAgent.isQuotableAgent [Finite E] {I : Problem N E} {a : N} {q : ℕ}
    (h : I.IsSequentialWithQuotaAgent a q) : I.IsQuotableAgent a q :=
  h.isQuotable

/-- Every `q`-quotable agent is cardinally monotone. -/
theorem IsQuotableAgent.isCardinallyMonotoneAgent {I : Problem N E} {a : N} {q : ℕ}
    (h : I.IsQuotableAgent a q) : I.IsCardinallyMonotoneAgent a :=
  h.isCardinallyMonotone

/-- On a finite contract set, every sequential agent is cardinally monotone. -/
theorem IsSequentialAgent.isCardinallyMonotoneAgent [Finite E] {I : Problem N E} {a : N}
    (h : I.IsSequentialAgent a) : I.IsCardinallyMonotoneAgent a :=
  h.isCardinallyMonotone

/-- A contract system `S` is acceptable for agent `a` if `C_a(S(a)) = S(a)`. -/
def IsAcceptableFor (I : Problem N E) (a : N) (S : Set E) : Prop :=
  (I.choice a).IsAcceptable (I.agentMenu a S)

theorem isAcceptableFor_def (I : Problem N E) (a : N) (S : Set E) :
    I.IsAcceptableFor a S = (I.choice a).IsAcceptable (I.agentMenu a S) := by rfl

@[simp, grind =]
theorem isAcceptableFor_iff (I : Problem N E) (a : N) (S : Set E) :
    I.IsAcceptableFor a S ↔ (I.choice a).IsAcceptable (I.agentMenu a S) := Iff.rfl

/-- An `a`-acceptable contract system `S` satisfies `C_a(S(a)) = S(a)`. -/
theorem IsAcceptableFor.choice_eq {I : Problem N E} {a : N} {S : Set E}
    (hS : I.IsAcceptableFor a S) : I.choice a (I.agentMenu a S) = I.agentMenu a S :=
  (ChoiceFunction.isAcceptable_iff (I.choice a) (I.agentMenu a S)).mp hS

/-- The empty contract set is acceptable for every agent. -/
theorem isAcceptableFor_empty (I : Problem N E) (a : N) : I.IsAcceptableFor a ∅ := by simp

/-- For a linear agent `a`, a contract system `S` is acceptable if and only if `S ∩ E(a)` contains
at most one contract. -/
theorem IsLinearAgent.isAcceptableFor_iff_subsingleton {I : Problem N E} {a : N}
    (h : I.IsLinearAgent a) (S : Set E) :
    I.IsAcceptableFor a S ↔ (S ∩ I.contractsOf a).Subsingleton := by
  rw [isAcceptableFor_iff, h.isAcceptable_iff_subsingleton, ← I.image_val_agentMenu a S]
  constructor
  · rintro hSub _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact congrArg Subtype.val (hSub hx hy)
  · intro hSub x hx y hy
    exact Subtype.ext (hSub ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩)

/-- Contract `e` (with `ha : I.participates a e`) is desirable for agent `a` given `S` if `e` is
chosen by `C_a` from `S(a) ∪ {e}`. -/
def IsDesirableFor (I : Problem N E) (a : N) (S : Set E) (e : E) (ha : I.participates a e) :
    Prop :=
  (I.choice a).IsDesirable (I.agentMenu a S) ⟨e, ha⟩

theorem isDesirableFor_def (I : Problem N E) (a : N) (S : Set E) (e : E)
    (ha : I.participates a e) :
    I.IsDesirableFor a S e ha = (I.choice a).IsDesirable (I.agentMenu a S) ⟨e, ha⟩ := by rfl

@[simp, grind =]
theorem isDesirableFor_iff (I : Problem N E) (a : N) (S : Set E) (e : E)
    (ha : I.participates a e) :
    I.IsDesirableFor a S e ha ↔ (I.choice a).IsDesirable (I.agentMenu a S) ⟨e, ha⟩ := Iff.rfl

/-- `e` is desirable for participant `a` given `S` if and only if `⟨e, ha⟩` belongs to
`C_a((S ∪ {e})(a))`. -/
theorem isDesirableFor_iff_mem_choice_union_singleton (I : Problem N E) (a : N) (S : Set E)
    (e : E) (ha : I.participates a e) :
    I.IsDesirableFor a S e ha ↔ ⟨e, ha⟩ ∈ I.choice a (I.agentMenu a (S ∪ {e})) := by
  rw [isDesirableFor_iff, ChoiceFunction.isDesirable_iff,
    I.agentMenu_union_singleton_of_participates ha S]

/-- Every contract already in an `a`-acceptable system `S` is desirable for `a` given `S`. -/
theorem IsAcceptableFor.isDesirableFor_of_mem {I : Problem N E} {a : N} {S : Set E}
    (hS : I.IsAcceptableFor a S) {e : E} (he : e ∈ S) (ha : I.participates a e) :
    I.IsDesirableFor a S e ha := by
  have heMenu : (⟨e, ha⟩ : I.AgentContract a) ∈ I.agentMenu a S := he
  rw [isDesirableFor_iff, ChoiceFunction.isDesirable_iff,
    Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr heMenu), hS.choice_eq]
  exact heMenu

/-- By substitution of `C_a`, desirability for `a` is downward-hereditary in the contract menu. -/
theorem isDesirableFor_of_subset {I : Problem N E} {a : N} {S T : Set E} (hST : S ⊆ T)
    {e : E} {ha : I.participates a e} (hDes : I.IsDesirableFor a T e ha) :
    I.IsDesirableFor a S e ha := by
  rw [isDesirableFor_iff, ChoiceFunction.isDesirable_iff] at hDes ⊢
  exact (ChoiceFunction.isSubstitutable_iff (I.choice a)).mp (I.isSubstitutable a)
    (Set.union_subset_union_left _ (I.agentMenu_mono a hST))
    ⟨hDes, Set.mem_union_right _ (Set.mem_singleton _)⟩

/-- For an `a`-acceptable system `S` and `e ∉ S` with `ha : I.participates a e`, `e` is
undesirable for `a` given `S` if and only if `C_a((S ∪ {e})(a)) = S(a)`. -/
theorem IsAcceptableFor.not_isDesirableFor_iff_choice_union_singleton_eq {I : Problem N E}
    {a : N} {S : Set E} (hS : I.IsAcceptableFor a S) {e : E} (he : e ∉ S)
    (ha : I.participates a e) :
    ¬ I.IsDesirableFor a S e ha ↔
      I.choice a (I.agentMenu a (S ∪ {e})) = I.agentMenu a S := by
  rw [isDesirableFor_iff, ChoiceFunction.isDesirable_iff,
    I.agentMenu_union_singleton_of_participates ha S]
  constructor
  · intro hNotMem
    have hSub : I.choice a (I.agentMenu a S ∪ {⟨e, ha⟩}) ⊆ I.agentMenu a S := by
      intro x hx
      rcases (I.choice a).apply_subset _ hx with hxS | hxe
      · exact hxS
      · exact False.elim (hNotMem (Set.mem_singleton_iff.mp hxe ▸ hx))
    rw [← (ChoiceFunction.isConsistent_iff (I.choice a)).mp (I.isConsistent a)
      hSub Set.subset_union_left, hS.choice_eq]
  · intro hEq hMem
    rw [hEq] at hMem
    exact he hMem

/-- Contract `e` blocks `S` if `e ∉ S` and `e` is desirable given `S` for every participant of
`e`. -/
def IsBlocking (I : Problem N E) (S : Set E) (e : E) : Prop :=
  e ∉ S ∧ ∀ (a : N) (ha : I.participates a e), I.IsDesirableFor a S e ha

theorem isBlocking_def (I : Problem N E) (S : Set E) (e : E) :
    I.IsBlocking S e =
      (e ∉ S ∧ ∀ (a : N) (ha : I.participates a e), I.IsDesirableFor a S e ha) := by rfl

@[simp, grind =]
theorem isBlocking_iff (I : Problem N E) (S : Set E) (e : E) :
    I.IsBlocking S e ↔
      e ∉ S ∧ ∀ (a : N) (ha : I.participates a e), I.IsDesirableFor a S e ha := Iff.rfl

/-- A contract system `S` is stable (a solution of `I`) if `S(a)` is acceptable for every agent
`a` and no contract blocks `S`. -/
def IsStable (I : Problem N E) (S : Set E) : Prop :=
  (∀ a : N, I.IsAcceptableFor a S) ∧ ∀ e : E, ¬ I.IsBlocking S e

theorem isStable_def (I : Problem N E) (S : Set E) :
    I.IsStable S = ((∀ a : N, I.IsAcceptableFor a S) ∧ ∀ e : E, ¬ I.IsBlocking S e) := by rfl

@[simp, grind =]
theorem isStable_iff (I : Problem N E) (S : Set E) :
    I.IsStable S ↔ (∀ a : N, I.IsAcceptableFor a S) ∧ ∀ e : E, ¬ I.IsBlocking S e := Iff.rfl

/-- Equivalent characterization of stability: `S` is acceptable for all agents and every contract
desirable for all its participants already belongs to `S`. -/
theorem isStable_iff_forall_mem_of_desirable (I : Problem N E) (S : Set E) :
    I.IsStable S ↔
      (∀ a : N, I.IsAcceptableFor a S) ∧
        ∀ e : E, (∀ (a : N) (ha : I.participates a e), I.IsDesirableFor a S e ha) → e ∈ S := by
  rw [isStable_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun e ↦ ?_
  rw [isBlocking_iff]
  exact ⟨fun hNoBlock hAll ↦ Classical.byContradiction fun heNot ↦ hNoBlock ⟨heNot, hAll⟩,
    fun hMem ⟨heNot, hAll⟩ ↦ heNot (hMem hAll)⟩

/-- Agent `a`'s Blair revealed-preference relation on contract systems: `S ≼_a T` holds when
`C_a(S(a) ∪ T(a)) ⊆ T(a)`. -/
def AgentLe (I : Problem N E) (a : N) (S T : Set E) : Prop :=
  (I.choice a).BlairLe (I.agentMenu a S) (I.agentMenu a T)

theorem agentLe_def (I : Problem N E) (a : N) (S T : Set E) :
    I.AgentLe a S T = (I.choice a).BlairLe (I.agentMenu a S) (I.agentMenu a T) := by rfl

@[simp, grind =]
theorem agentLe_iff (I : Problem N E) (a : N) (S T : Set E) :
    I.AgentLe a S T ↔ (I.choice a).BlairLe (I.agentMenu a S) (I.agentMenu a T) := Iff.rfl

/-- `S ≼_a T` holds if and only if `C_a((S ∪ T)(a)) ⊆ T(a)`. -/
theorem agentLe_iff_choice_union_subset (I : Problem N E) (a : N) (S T : Set E) :
    I.AgentLe a S T ↔ I.choice a (I.agentMenu a (S ∪ T)) ⊆ I.agentMenu a T := by
  rw [agentLe_iff, ChoiceFunction.blairLe_iff, I.agentMenu_union]

/-- `AgentLe` is reflexive for every agent and contract system. -/
theorem agentLe_refl (I : Problem N E) (a : N) (S : Set E) : I.AgentLe a S S :=
  (I.choice a).blairLe_refl (I.agentMenu a S)

/-- `AgentLe` is transitive for every agent. -/
theorem agentLe_trans {I : Problem N E} {a : N} {S T U : Set E}
    (hST : I.AgentLe a S T) (hTU : I.AgentLe a T U) : I.AgentLe a S U :=
  (I.isPlott a).blairLe_trans hST hTU

/-- Mutual Blair dominance for agent `a` between `a`-acceptable contract systems implies equality
of their `a`-menus `S(a) = T(a)`. -/
theorem eq_agentMenu_of_agentLe {I : Problem N E} {a : N} {S T : Set E}
    (hS : I.IsAcceptableFor a S) (hT : I.IsAcceptableFor a T)
    (hST : I.AgentLe a S T) (hTS : I.AgentLe a T S) :
    I.agentMenu a S = I.agentMenu a T :=
  (I.isPlott a).eq_of_blairLe_of_isAcceptable hS hT hST hTS

/-- If `S ≼_a T` and a contract `e ∉ T` is desirable for `a` given `T`, then `e` is also desirable
for `a` given `S`. -/
theorem AgentLe.isDesirableFor_of_notMem {I : Problem N E} {a : N} {S T : Set E}
    (hST : I.AgentLe a S T) {e : E} (heT : e ∉ T) {ha : I.participates a e}
    (hDes : I.IsDesirableFor a T e ha) :
    I.IsDesirableFor a S e ha := by
  by_contra hNotDes
  have hLeS : (I.choice a).BlairLe (I.agentMenu a S ∪ {⟨e, ha⟩}) (I.agentMenu a S) := by
    rw [ChoiceFunction.blairLe_iff, Set.union_right_comm, Set.union_self]
    intro x hx
    rcases (I.choice a).apply_subset _ hx with hxS | hxe
    · exact hxS
    · have hMem : ⟨e, ha⟩ ∈ I.choice a (I.agentMenu a S ∪ {⟨e, ha⟩}) :=
        Set.mem_singleton_iff.mp hxe ▸ hx
      exact False.elim (hNotDes ((I.isDesirableFor_iff a S e ha).mpr
        ((ChoiceFunction.isDesirable_iff _ _ _).mpr hMem)))
  have hLeT : (I.choice a).BlairLe (I.agentMenu a S ∪ {⟨e, ha⟩}) (I.agentMenu a T) :=
    (I.isPlott a).blairLe_trans hLeS hST
  have hEqUnion : (I.agentMenu a S ∪ {⟨e, ha⟩}) ∪ I.agentMenu a T =
      (I.agentMenu a S ∪ I.agentMenu a T) ∪ {⟨e, ha⟩} := by
    ext x; simp [or_assoc, or_left_comm]
  have hEqChoice :
      I.choice a ((I.agentMenu a S ∪ {⟨e, ha⟩}) ∪ I.agentMenu a T) =
        I.choice a (I.agentMenu a T ∪ {⟨e, ha⟩}) := by
    rw [hEqUnion, ← (I.isPlott a).apply_union_left,
      (I.isConsistent a).apply_union_eq_of_blairLe hST, (I.isPlott a).apply_union_left]
  rw [ChoiceFunction.blairLe_iff, hEqChoice] at hLeT
  have hDesMem : ⟨e, ha⟩ ∈ I.choice a (I.agentMenu a T ∪ {⟨e, ha⟩}) :=
    (ChoiceFunction.isDesirable_iff _ _ _).mp ((I.isDesirableFor_iff a T e ha).mp hDes)
  exact heT (hLeT hDesMem)

end AgentsAndStability

section Partitioned

variable {M W E : Type*}

/-- Uniform Blair preference relation for all firms in `M`: `S ≼_M T` holds when `S ≼_m T` for
every `m : M`. -/
def FirmLe (I : Problem (M ⊕ W) E) (S T : Set E) : Prop :=
  ∀ m : M, I.AgentLe (Sum.inl m) S T

theorem firmLe_def (I : Problem (M ⊕ W) E) (S T : Set E) :
    I.FirmLe S T = ∀ m : M, I.AgentLe (Sum.inl m) S T := by rfl

@[simp, grind =]
theorem firmLe_iff (I : Problem (M ⊕ W) E) (S T : Set E) :
    I.FirmLe S T ↔ ∀ m : M, I.AgentLe (Sum.inl m) S T := Iff.rfl

/-- `FirmLe` is reflexive. -/
theorem firmLe_refl (I : Problem (M ⊕ W) E) (S : Set E) : I.FirmLe S S :=
  fun m ↦ I.agentLe_refl (Sum.inl m) S

/-- `FirmLe` is transitive. -/
theorem firmLe_trans {I : Problem (M ⊕ W) E} {S T U : Set E}
    (hST : I.FirmLe S T) (hTU : I.FirmLe T U) : I.FirmLe S U :=
  fun m ↦ I.agentLe_trans (hST m) (hTU m)

/-- Uniform Blair preference relation for all workers in `W`: `S ≼_W T` holds when `S ≼_w T` for
every `w : W`. -/
def WorkerLe (I : Problem (M ⊕ W) E) (S T : Set E) : Prop :=
  ∀ w : W, I.AgentLe (Sum.inr w) S T

theorem workerLe_def (I : Problem (M ⊕ W) E) (S T : Set E) :
    I.WorkerLe S T = ∀ w : W, I.AgentLe (Sum.inr w) S T := by rfl

@[simp, grind =]
theorem workerLe_iff (I : Problem (M ⊕ W) E) (S T : Set E) :
    I.WorkerLe S T ↔ ∀ w : W, I.AgentLe (Sum.inr w) S T := Iff.rfl

/-- `WorkerLe` is reflexive. -/
theorem workerLe_refl (I : Problem (M ⊕ W) E) (S : Set E) : I.WorkerLe S S :=
  fun w ↦ I.agentLe_refl (Sum.inr w) S

/-- `WorkerLe` is transitive. -/
theorem workerLe_trans {I : Problem (M ⊕ W) E} {S T U : Set E}
    (hST : I.WorkerLe S T) (hTU : I.WorkerLe T U) : I.WorkerLe S U :=
  fun w ↦ I.agentLe_trans (hST w) (hTU w)

/-- When workers do not interact directly, every contract involves at least one firm, so `FirmLe`
is antisymmetric on contract systems that are acceptable for all firms. -/
theorem FirmLe.eq_of_workersNonInteracting {I : Problem (M ⊕ W) E}
    (hNI : I.WorkersNonInteracting) {S T : Set E}
    (hS : ∀ m : M, I.IsAcceptableFor (Sum.inl m) S)
    (hT : ∀ m : M, I.IsAcceptableFor (Sum.inl m) T)
    (hST : I.FirmLe S T) (hTS : I.FirmLe T S) : S = T := by
  have hMenus : ∀ m : M, I.agentMenu (Sum.inl m) S = I.agentMenu (Sum.inl m) T :=
    fun m ↦ I.eq_agentMenu_of_agentLe (hS m) (hT m) (hST m) (hTS m)
  calc
    S = ⋃ m : M, Subtype.val '' I.agentMenu (Sum.inl m) S :=
      (hNI.iUnion_image_agentMenu_inl S).symm
    _ = ⋃ m : M, Subtype.val '' I.agentMenu (Sum.inl m) T := by
      simp only [hMenus]
    _ = T := hNI.iUnion_image_agentMenu_inl T

/-- When firms do not interact directly, every contract involves at least one worker, so
`WorkerLe` is antisymmetric on contract systems that are acceptable for all workers. -/
theorem WorkerLe.eq_of_firmsNonInteracting {I : Problem (M ⊕ W) E}
    (hNI : I.FirmsNonInteracting) {S T : Set E}
    (hS : ∀ w : W, I.IsAcceptableFor (Sum.inr w) S)
    (hT : ∀ w : W, I.IsAcceptableFor (Sum.inr w) T)
    (hST : I.WorkerLe S T) (hTS : I.WorkerLe T S) : S = T := by
  have hMenus : ∀ w : W, I.agentMenu (Sum.inr w) S = I.agentMenu (Sum.inr w) T :=
    fun w ↦ I.eq_agentMenu_of_agentLe (hS w) (hT w) (hST w) (hTS w)
  calc
    S = ⋃ w : W, Subtype.val '' I.agentMenu (Sum.inr w) S :=
      (hNI.iUnion_image_agentMenu_inr S).symm
    _ = ⋃ w : W, Subtype.val '' I.agentMenu (Sum.inr w) T := by
      simp only [hMenus]
    _ = T := hNI.iUnion_image_agentMenu_inr T

/-- Canonical constructor of a bipartite stability problem from endpoint maps `firm : E → M` and
`worker : E → W` together with Plott choice functions for firms and workers. -/
@[expose]
def ofBipartite (firm : E → M) (worker : E → W)
    (choiceM : ∀ m : M, ChoiceFunction {e : E // firm e = m})
    (hPlottM : ∀ m : M, (choiceM m).IsPlott)
    (choiceW : ∀ w : W, ChoiceFunction {e : E // worker e = w})
    (hPlottW : ∀ w : W, (choiceW w).IsPlott) : Problem (M ⊕ W) E where
  toFrame := Frame.ofBipartite firm worker
  choice a := match a with
    | Sum.inl m => choiceM m
    | Sum.inr w => choiceW w
  isPlott a := by
    cases a with
    | inl m => exact hPlottM m
    | inr w => exact hPlottW w

@[simp, grind =]
theorem toFrame_ofBipartite (firm : E → M) (worker : E → W)
    (choiceM : ∀ m : M, ChoiceFunction {e : E // firm e = m})
    (hPlottM : ∀ m : M, (choiceM m).IsPlott)
    (choiceW : ∀ w : W, ChoiceFunction {e : E // worker e = w})
    (hPlottW : ∀ w : W, (choiceW w).IsPlott) :
    (ofBipartite firm worker choiceM hPlottM choiceW hPlottW).toFrame =
      Frame.ofBipartite firm worker := by rfl

@[simp, grind =]
theorem choice_ofBipartite_inl (firm : E → M) (worker : E → W)
    (choiceM : ∀ m : M, ChoiceFunction {e : E // firm e = m})
    (hPlottM : ∀ m : M, (choiceM m).IsPlott)
    (choiceW : ∀ w : W, ChoiceFunction {e : E // worker e = w})
    (hPlottW : ∀ w : W, (choiceW w).IsPlott) (m : M) :
    (ofBipartite firm worker choiceM hPlottM choiceW hPlottW).choice (Sum.inl m) =
      choiceM m := by rfl

@[simp, grind =]
theorem choice_ofBipartite_inr (firm : E → M) (worker : E → W)
    (choiceM : ∀ m : M, ChoiceFunction {e : E // firm e = m})
    (hPlottM : ∀ m : M, (choiceM m).IsPlott)
    (choiceW : ∀ w : W, ChoiceFunction {e : E // worker e = w})
    (hPlottW : ∀ w : W, (choiceW w).IsPlott) (w : W) :
    (ofBipartite firm worker choiceM hPlottM choiceW hPlottW).choice (Sum.inr w) =
      choiceW w := by rfl

/-- Every stability problem built via `Problem.ofBipartite` has a bipartite frame. -/
theorem isBipartite_ofBipartite (firm : E → M) (worker : E → W)
    (choiceM : ∀ m : M, ChoiceFunction {e : E // firm e = m})
    (hPlottM : ∀ m : M, (choiceM m).IsPlott)
    (choiceW : ∀ w : W, ChoiceFunction {e : E // worker e = w})
    (hPlottW : ∀ w : W, (choiceW w).IsPlott) :
    (ofBipartite firm worker choiceM hPlottM choiceW hPlottW).IsBipartite :=
  Frame.isBipartite_ofBipartite firm worker

end Partitioned

end Problem

/-- In a bipartite stability problem, contract `e` blocks `S` if and only if `e ∉ S` and `e` is
desirable given `S` for both its unique firm `h.firm e` and its unique worker `h.worker e`. -/
theorem Frame.IsBipartite.isBlocking_iff {M W E : Type*} {I : Problem (M ⊕ W) E}
    (h : I.IsBipartite) (S : Set E) (e : E) :
    I.IsBlocking S e ↔
      e ∉ S ∧
        I.IsDesirableFor (Sum.inl (h.firm e)) S e (h.participates_firm e) ∧
        I.IsDesirableFor (Sum.inr (h.worker e)) S e (h.participates_worker e) := by
  rw [Problem.isBlocking_iff]
  refine and_congr_right fun _ ↦
    ⟨fun hAll ↦ ⟨hAll _ _, hAll _ _⟩, fun ⟨hFirm, hWorker⟩ a ha ↦ ?_⟩
  cases a with
  | inl m =>
    have hm : m = h.firm e := h.participates_inl_iff.mp ha
    subst hm
    exact hFirm
  | inr w =>
    have hw : w = h.worker e := h.participates_inr_iff.mp ha
    subst hw
    exact hWorker

/-- Carrier `St(I)` of stable contract systems (solutions) of a stability problem `I`. -/
@[ext]
structure StableSystem {N E : Type*} (I : Problem N E) where
  /-- Underlying set of contracts `S ⊆ E`. -/
  contracts : Set E
  /-- Proof that `contracts` is acceptable for all agents and admits no blocking contract. -/
  isStable : I.IsStable contracts

namespace StableSystem

section General

variable {N E : Type*}

/-- Every stable system is acceptable for every agent `a : N`. -/
theorem isAcceptableFor {I : Problem N E} (S : StableSystem I) (a : N) :
    I.IsAcceptableFor a S.contracts :=
  S.isStable.1 a

/-- No contract blocks a stable system. -/
theorem not_isBlocking {I : Problem N E} (S : StableSystem I) (e : E) :
    ¬ I.IsBlocking S.contracts e :=
  S.isStable.2 e

/-- Any contract desirable given `S.contracts` for all its participants already belongs to
`S.contracts`. -/
theorem mem_of_forall_isDesirableFor {I : Problem N E} (S : StableSystem I) {e : E}
    (h : ∀ (a : N) (ha : I.participates a e), I.IsDesirableFor a S.contracts e ha) :
    e ∈ S.contracts :=
  ((I.isStable_iff_forall_mem_of_desirable S.contracts).mp S.isStable).2 e h

/-- On a finite contract type `E`, the type `StableSystem I` of stable systems is finite. -/
instance instFinite [Finite E] {I : Problem N E} : Finite (StableSystem I) :=
  Finite.of_injective StableSystem.contracts (fun _ _ ↦ StableSystem.ext)

end General

section Partitioned

variable {M W E : Type*}

/-- Firm-side Blair preorder `≼_M` on stable contract systems of a partitioned problem `I`. -/
instance instPreorder {I : Problem (M ⊕ W) E} : Preorder (StableSystem I) where
  le S T := I.FirmLe S.contracts T.contracts
  le_refl S := by exact I.firmLe_refl S.contracts
  le_trans _ _ _ hST hTU := by exact I.firmLe_trans hST hTU

@[simp, grind =]
theorem le_iff {I : Problem (M ⊕ W) E} (S T : StableSystem I) :
    S ≤ T ↔ I.FirmLe S.contracts T.contracts := Iff.rfl

/-- Partial order on `StableSystem I` under the firm-side Blair relation when workers in `W` do
not interact directly, extending `StableSystem.instPreorder` definitionally. -/
@[expose, instance_reducible]
def partialOrderOfWorkersNonInteracting {I : Problem (M ⊕ W) E}
    (hNI : I.WorkersNonInteracting) : PartialOrder (StableSystem I) :=
  { instPreorder with
    le_antisymm := by
      intro S T hST hTS
      exact StableSystem.ext (Problem.FirmLe.eq_of_workersNonInteracting hNI
        (fun m ↦ S.isAcceptableFor (Sum.inl m)) (fun m ↦ T.isAcceptableFor (Sum.inl m))
        hST hTS) }

/-- Partial order instance on `StableSystem I` when `[Fact I.WorkersNonInteracting]` is in scope. -/
instance instPartialOrder {I : Problem (M ⊕ W) E} [hNI : Fact I.WorkersNonInteracting] :
    PartialOrder (StableSystem I) :=
  partialOrderOfWorkersNonInteracting hNI.out

/-- Sharpness of `WorkersNonInteracting` for antisymmetry of the firm-side Blair preorder on
`StableSystem`: when workers can conclude contracts directly without firm participation, two
distinct stable systems can be mutually Blair-equivalent for all firms. -/
theorem exists_ne_and_le_and_ge_without_workersNonInteracting :
    ∃ (I : Problem (Unit ⊕ Bool) Bool) (S T : StableSystem I),
      S ≠ T ∧ S ≤ T ∧ T ≤ S := by
  let F : Frame (Unit ⊕ Bool) Bool :=
    { participates := Sum.elim (fun _ _ ↦ False) (fun _ _ ↦ True)
      exists_ne_participates := fun _ ↦
        ⟨Sum.inr false, Sum.inr true, by decide, trivial, trivial⟩ }
  let ev : Bool ≃ F.AgentContract (Sum.inr false) :=
    ⟨fun b ↦ ⟨b, trivial⟩, Subtype.val, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let ew : Bool ≃ F.AgentContract (Sum.inr true) :=
    ⟨fun b ↦ ⟨!b, trivial⟩, fun x ↦ !x.val,
      fun b ↦ Bool.not_not b, fun ⟨b, _⟩ ↦ Subtype.ext (Bool.not_not b)⟩
  let linBool : ChoiceFunction Bool := ChoiceFunction.ofLinearOrder inferInstance
  have hPlottBool : linBool.IsPlott := ChoiceFunction.isPlott_ofLinearOrder inferInstance
  have hLinBool : linBool.IsLinear :=
    (ChoiceFunction.isLinear_iff linBool).mpr ⟨inferInstance, rfl⟩
  have hPlottEmpty :
      (ChoiceFunction.empty : ChoiceFunction (F.AgentContract (Sum.inl ()))).IsPlott := by
    simp
  let I : Problem (Unit ⊕ Bool) Bool :=
    { toFrame := F
      choice := fun a ↦ match a with
        | Sum.inl () => ChoiceFunction.empty
        | Sum.inr false => linBool.mapEquiv ev
        | Sum.inr true => linBool.mapEquiv ew
      isPlott := fun a ↦ match a with
        | Sum.inl () => hPlottEmpty
        | Sum.inr false => hPlottBool.mapEquiv ev
        | Sum.inr true => hPlottBool.mapEquiv ew }
  have hLinF : I.IsLinearAgent (Sum.inr false) := hLinBool.mapEquiv ev
  have hLinT : I.IsLinearAgent (Sum.inr true) := hLinBool.mapEquiv ew
  have hAccFirm : ∀ b : Bool, I.IsAcceptableFor (Sum.inl ()) {b} := fun b ↦
    (I.isAcceptableFor_iff _ _).mpr ((ChoiceFunction.isAcceptable_iff _ _).mpr
      (by ext ⟨_, h⟩; exact False.elim h))
  have hStableFalse : I.IsStable {false} := by
    refine ⟨fun a ↦ ?_, fun e ⟨heNot, hDes⟩ ↦ ?_⟩
    · cases a with
      | inl u => cases u; exact hAccFirm false
      | inr w =>
        cases w
        · exact (hLinF.isAcceptableFor_iff_subsingleton {false}).mpr
            (Set.subsingleton_singleton.anti Set.inter_subset_left)
        · exact (hLinT.isAcceptableFor_iff_subsingleton {false}).mpr
            (Set.subsingleton_singleton.anti Set.inter_subset_left)
    · cases e
      · exact heNot (Set.mem_singleton false)
      · have hDesT :
            (⟨true, trivial⟩ : F.AgentContract (Sum.inr true)) ∈
              linBool.mapEquiv ew (I.agentMenu (Sum.inr true) {false} ∪ {⟨true, trivial⟩}) :=
          (ChoiceFunction.isDesirable_iff _ _ _).mp
            ((I.isDesirableFor_iff (Sum.inr true) {false} true trivial).mp
              (hDes (Sum.inr true) trivial))
        rw [ChoiceFunction.mem_mapEquiv_iff, ChoiceFunction.mem_ofLinearOrder_iff] at hDesT
        have hle : (true : Bool) ≤ ew.symm ⟨true, trivial⟩ :=
          hDesT.2 true ⟨⟨false, trivial⟩, Set.mem_union_left _ (Set.mem_singleton false), rfl⟩
        change (true : Bool) ≤ false at hle
        revert hle; decide
  have hStableTrue : I.IsStable {true} := by
    refine ⟨fun a ↦ ?_, fun e ⟨heNot, hDes⟩ ↦ ?_⟩
    · cases a with
      | inl u => cases u; exact hAccFirm true
      | inr w =>
        cases w
        · exact (hLinF.isAcceptableFor_iff_subsingleton {true}).mpr
            (Set.subsingleton_singleton.anti Set.inter_subset_left)
        · exact (hLinT.isAcceptableFor_iff_subsingleton {true}).mpr
            (Set.subsingleton_singleton.anti Set.inter_subset_left)
    · cases e
      · have hDesF :
            (⟨false, trivial⟩ : F.AgentContract (Sum.inr false)) ∈
              linBool.mapEquiv ev (I.agentMenu (Sum.inr false) {true} ∪ {⟨false, trivial⟩}) :=
          (ChoiceFunction.isDesirable_iff _ _ _).mp
            ((I.isDesirableFor_iff (Sum.inr false) {true} false trivial).mp
              (hDes (Sum.inr false) trivial))
        rw [ChoiceFunction.mem_mapEquiv_iff, ChoiceFunction.mem_ofLinearOrder_iff] at hDesF
        have hle : (true : Bool) ≤ ev.symm ⟨false, trivial⟩ :=
          hDesF.2 true ⟨⟨true, trivial⟩, Set.mem_union_left _ (Set.mem_singleton true), rfl⟩
        change (true : Bool) ≤ false at hle
        revert hle; decide
      · exact heNot (Set.mem_singleton true)
  refine ⟨I, ⟨{false}, hStableFalse⟩, ⟨{true}, hStableTrue⟩, ?_, ?_, ?_⟩
  · intro hEq
    have hSetEq : ({false} : Set Bool) = {true} := congrArg StableSystem.contracts hEq
    have hMem : false ∈ ({false} : Set Bool) := Set.mem_singleton false
    rw [hSetEq] at hMem
    simp at hMem
  · rw [le_iff, Problem.firmLe_iff]
    rintro ⟨⟩
    rw [Problem.agentLe_iff, ChoiceFunction.blairLe_iff]
    rintro ⟨_, h⟩ _
    exact False.elim h
  · rw [le_iff, Problem.firmLe_iff]
    rintro ⟨⟩
    rw [Problem.agentLe_iff, ChoiceFunction.blairLe_iff]
    rintro ⟨_, h⟩ _
    exact False.elim h

end Partitioned

end StableSystem

end Papers.arxiv_2401_00748
