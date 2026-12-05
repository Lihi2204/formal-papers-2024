module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosenjit Bose, Jean-Lou De Carufel, Anil
   Maheshwari, Karthik Murali, "On 1-Planar Graphs with Bounded Cop-Number", arXiv:2409.16279,
   https://arxiv.org/abs/2409.16279, DOI: https://doi.org/10.1016/j.tcs.2025.115160. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16279.Defs
public import Papers.arxiv_2409_16279.PlanarSeparation
public import Papers.arxiv_2409_16279.ShortestPathGuard
public import Papers.arxiv_2409_16279.Territory

/-!
# Guarding Teams, $\mathbb{P}$- and $\mathbb{C}$-Configurations, and Iteration Invariants

Team partitioning, uniform 7-cop team specifications, $\mathbb{P}$- and $\mathbb{C}$-guarding
configurations, iteration invariants (`I1–I4`), the 1-step-aligned free-team synchronization
combinator, and the base iteration ($\eta = 1$) for Prosenjit Bose, Jean-Lou De Carufel, Anil
Maheshwari, and Karthik Murali, *On 1-Planar Graphs with Bounded Cop-Number* (`arXiv:2409.16279`),
formalized under standard Lean axioms on `SimpleGraph`, `PlanarizedOnePlane`, `CycleDecomp`, and
`Digraph.CopCapturesFrom`.

## Main declarations

- Three 7-cop teams inside `Fin 21`: `teamSlot`, `teamOfIdx`, `slotOfIdx`, `teamIndices`,
  `teamSub`, `otherTeam`, `thirdTeam`, `capturesImmediately_of_teamSub`.
- Uniform 7-cop team specification: `CopTarget.CleanAt`, `CopTarget.ValidOnStep.anti`,
  `TeamSpec`, `TeamSpec.target`, `TeamSpec.primaryTarget`, `TeamSpec.ValidOnStep`,
  `TeamSpec.IsSyncedAt`, `TeamSpec.nextPos`, `TeamSpec.nextPos_legal`,
  `TeamSpec.nextPos_isSyncedAt`, `TeamSpec.isSyncedAt_of_sync_team_step`.
- Guarding configurations and iteration state: `walkVerts`, `IsPathConfig`, `IsCycleConfig`,
  `GuardConfig`, `IterationState`, `IterationState.robberVerts`, `IterationState.robberGraph`,
  `IterationState.robberStep`, `IterationState.Active`, `IterationState.sync_free_team`.
- Base iteration: `base_iteration_captures`.
-/

@[expose] public section

namespace Papers.arxiv_2409_16279

open Function Set SimpleGraph

universe u

/-! ### 1. Three 7-Cop Teams Inside `Fin 21` -/

section Teams

variable {V : Type*}

/-- Global cop index in `Fin 21` corresponding to slot `j : Fin 7` of team `t : Fin 3`. -/
def teamSlot (t : Fin 3) (j : Fin 7) : Fin 21 :=
  ⟨7 * t.1 + j.1, by omega⟩

/-- Team index in `Fin 3` owning cop `i : Fin 21`. -/
def teamOfIdx (i : Fin 21) : Fin 3 :=
  ⟨i.1 / 7, by omega⟩

/-- Local slot index in `Fin 7` of cop `i : Fin 21` within its team. -/
def slotOfIdx (i : Fin 21) : Fin 7 :=
  ⟨i.1 % 7, by omega⟩

/-- Set of global cop indices in `Fin 21` belonging to team `t : Fin 3`. -/
def teamIndices (t : Fin 3) : Set (Fin 21) :=
  {i | teamOfIdx i = t}

/-- Restriction of a 21-cop configuration `c : Fin 21 → V` to the 7 cops of team `t : Fin 3`. -/
def teamSub (c : Fin 21 → V) (t : Fin 3) : Fin 7 → V :=
  fun j ↦ c (teamSlot t j)

/-- A team index in `Fin 3` distinct from `t` (`0 ↦ 1`, `1 ↦ 0`, `2 ↦ 0`). -/
def otherTeam (t : Fin 3) : Fin 3 :=
  match t.1 with
  | 0 => 1
  | _ => 0

/-- Given two teams `t₁, t₂ : Fin 3`, returns the unique remaining team distinct from both when
`t₁ ≠ t₂` (and `otherTeam t₁` when `t₁ = t₂`). -/
def thirdTeam (t₁ t₂ : Fin 3) : Fin 3 :=
  if h : t₁ = t₂ then otherTeam t₁
  else ⟨3 - (t₁.1 + t₂.1), by have : t₁.1 ≠ t₂.1 := fun heq ↦ h (Fin.ext heq); omega⟩

/-- `otherTeam t` is always distinct from `t`. -/
@[simp]
theorem otherTeam_ne (t : Fin 3) : otherTeam t ≠ t := by
  fin_cases t <;> decide

/-- `thirdTeam t₁ t₂` is always distinct from `t₁`. -/
@[simp]
theorem thirdTeam_ne_left (t₁ t₂ : Fin 3) : thirdTeam t₁ t₂ ≠ t₁ := by
  fin_cases t₁ <;> fin_cases t₂ <;> decide

/-- `thirdTeam t₁ t₂` is always distinct from `t₂`. -/
@[simp]
theorem thirdTeam_ne_right (t₁ t₂ : Fin 3) : thirdTeam t₁ t₂ ≠ t₂ := by
  fin_cases t₁ <;> fin_cases t₂ <;> decide

/-- `thirdTeam` is symmetric in its two arguments. -/
theorem thirdTeam_comm (t₁ t₂ : Fin 3) : thirdTeam t₁ t₂ = thirdTeam t₂ t₁ := by
  fin_cases t₁ <;> fin_cases t₂ <;> decide

/-- Extracting the team of `teamSlot t j` recovers `t`. -/
@[simp]
theorem teamOfIdx_teamSlot (t : Fin 3) (j : Fin 7) : teamOfIdx (teamSlot t j) = t := by
  apply Fin.ext
  change (7 * t.1 + j.1) / 7 = t.1
  omega

/-- Extracting the slot of `teamSlot t j` recovers `j`. -/
@[simp]
theorem slotOfIdx_teamSlot (t : Fin 3) (j : Fin 7) : slotOfIdx (teamSlot t j) = j := by
  apply Fin.ext
  change (7 * t.1 + j.1) % 7 = j.1
  omega

/-- Recombining `teamOfIdx i` and `slotOfIdx i` recovers `i`. -/
@[simp]
theorem teamSlot_teamOfIdx_slotOfIdx (i : Fin 21) :
    teamSlot (teamOfIdx i) (slotOfIdx i) = i := by
  apply Fin.ext
  change 7 * (i.1 / 7) + i.1 % 7 = i.1
  omega

/-- Equality of `teamSlot` indices is equivalent to equality of team and slot components. -/
@[simp]
theorem teamSlot_eq_iff {t₁ t₂ : Fin 3} {j₁ j₂ : Fin 7} :
    teamSlot t₁ j₁ = teamSlot t₂ j₂ ↔ t₁ = t₂ ∧ j₁ = j₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨ht, hj⟩ ↦ ht ▸ hj ▸ rfl⟩
  have ht : t₁ = t₂ := by
    simpa only [teamOfIdx_teamSlot] using congrArg teamOfIdx h
  have hj : j₁ = j₂ := by
    simpa only [slotOfIdx_teamSlot] using congrArg slotOfIdx h
  exact ⟨ht, hj⟩

/-- `teamSlot` is jointly injective in team and slot indices. -/
theorem teamSlot_injective {t₁ t₂ : Fin 3} {j₁ j₂ : Fin 7}
    (h : teamSlot t₁ j₁ = teamSlot t₂ j₂) : t₁ = t₂ ∧ j₁ = j₂ :=
  teamSlot_eq_iff.mp h

/-- Membership characterization for `teamIndices`. -/
@[simp]
theorem mem_teamIndices_iff {t : Fin 3} {i : Fin 21} :
    i ∈ teamIndices t ↔ teamOfIdx i = t :=
  Iff.rfl

/-- Every slot of team `t` belongs to `teamIndices t`. -/
theorem teamSlot_mem_teamIndices (t : Fin 3) (j : Fin 7) :
    teamSlot t j ∈ teamIndices t :=
  teamOfIdx_teamSlot t j

/-- Distinct teams have disjoint global index sets in `Fin 21`. -/
theorem disjoint_teamIndices {t₁ t₂ : Fin 3} (h : t₁ ≠ t₂) :
    Disjoint (teamIndices t₁) (teamIndices t₂) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h (h₁.symm.trans h₂)

/-- Evaluation lemma for `teamSub`. -/
@[simp]
theorem teamSub_apply (c : Fin 21 → V) (t : Fin 3) (j : Fin 7) :
    teamSub c t j = c (teamSlot t j) :=
  rfl

/-- Immediate capture by a 7-cop sub-team implies immediate capture by the full 21-cop
configuration. -/
theorem capturesImmediately_of_teamSub {G : SimpleGraph V} {c : Fin 21 → V} {t : Fin 3} {r : V}
    (h : CapturesImmediately G (teamSub c t) r) : CapturesImmediately G c r :=
  let ⟨j, hj⟩ := h
  ⟨teamSlot t j, hj⟩

end Teams

/-! ### 2. Uniform 7-Cop Team Specification (`TeamSpec G`) -/

section TeamSpecSection

variable {V : Type*}

/-- Single-cop clean-state invariant at `r` guaranteed after one uncaptured round by a cop
assigned target `T`: a stationary cop at `x` ensures `r ≠ x` and `¬ G.Adj x r`, a primary cop
on a shortest path `p` ensures `r ∉ p.support`, and free or single-slot window targets impose no
standalone single-cop cleanliness constraint (full five-cop window cleanliness is tracked directly
on `TeamSpec.IsSyncedAt`). -/
def CopTarget.CleanAt (G : SimpleGraph V) : CopTarget G → V → Prop
  | .free, _ => True
  | .stationary x, r => r ≠ x ∧ ¬ G.Adj x r
  | .primaryOnPath _ _ p _, r => r ∉ p.support
  | .windowOnPath _ _ _ _ _, _ => True

/-- `CopTarget.CleanAt` is trivial for `.free`. -/
@[simp]
theorem CopTarget.cleanAt_free {G : SimpleGraph V} (r : V) :
    (CopTarget.free (G := G)).CleanAt G r :=
  trivial

/-- `CopTarget.CleanAt` characterization for `.stationary`. -/
@[simp]
theorem CopTarget.cleanAt_stationary {G : SimpleGraph V} (x r : V) :
    (CopTarget.stationary (G := G) x).CleanAt G r ↔ r ≠ x ∧ ¬ G.Adj x r :=
  Iff.rfl

/-- `CopTarget.CleanAt` characterization for `.primaryOnPath`. -/
@[simp]
theorem CopTarget.cleanAt_primaryOnPath {G H : SimpleGraph V} (hle : H ≤ G) {u v : V}
    (p : H.Walk u v) (hp : IsShortestPath H p) (r : V) :
    (CopTarget.primaryOnPath H hle p hp).CleanAt G r ↔ r ∉ p.support :=
  Iff.rfl

/-- `CopTarget.CleanAt` is trivial for an isolated `.windowOnPath` slot. -/
@[simp]
theorem CopTarget.cleanAt_windowOnPath {G H : SimpleGraph V} (hle : H ≤ G) {u v : V}
    (p : H.Walk u v) (hp : IsShortestPath H p) (slot : Fin 5) (r : V) :
    (CopTarget.windowOnPath H hle p hp slot).CleanAt G r :=
  trivial

/-- `CopTarget.ValidOnStep` is antitone in both the confinement region `R` and step relation
`Step`. -/
theorem CopTarget.ValidOnStep.anti {G : SimpleGraph V} {T : CopTarget G}
    {R₁ R₂ : Set V} {Step₁ Step₂ : V → V → Prop}
    (h : T.ValidOnStep R₂ Step₂) (hR : R₁ ⊆ R₂)
    (hStep : ∀ a ∈ R₁, ∀ b ∈ R₁, Step₁ a b → Step₂ a b) :
    T.ValidOnStep R₁ Step₁ := by
  cases T with
  | free | stationary _ => trivial
  | primaryOnPath _ _ _ _ | windowOnPath _ _ _ _ _ =>
    exact ⟨fun r hr ↦ h.1 r (hR hr),
      fun r₁ hr₁ r₂ hr₂ hst ↦ h.2 r₁ (hR hr₁) r₂ (hR hr₂) (hStep r₁ hr₁ r₂ hr₂ hst)⟩

/-- Specification of a 7-cop guarding team in `G`: slots `0..4` form a five-cop window along a
shortest path `p : H.Walk u v` in a spanning subgraph `H ≤ G`, and slots `5` and `6` carry
auxiliary targets `aux5` and `aux6`. -/
structure TeamSpec {V : Type u} (G : SimpleGraph V) where
  /-- Spanning subgraph of `G` in which the team's shortest path `p` is taken. -/
  H : SimpleGraph V
  /-- Inclusion of `H` as a spanning subgraph of `G`. -/
  hle : H ≤ G
  /-- Start vertex of the team's shortest path `p`. -/
  u : V
  /-- End vertex of the team's shortest path `p`. -/
  v : V
  /-- Shortest path in `H` guarded by slots `0..4` of the team. -/
  p : H.Walk u v
  /-- Proof that `p` is a shortest path in `H`. -/
  hp : IsShortestPath H p
  /-- Assignment target for auxiliary slot `5` of the team. -/
  aux5 : CopTarget G
  /-- Assignment target for auxiliary slot `6` of the team. -/
  aux6 : CopTarget G

namespace TeamSpec

variable {V : Type u} {G : SimpleGraph V}

/-- Target assigned to slot `j : Fin 7` of team `T`: slots `0..4` form the five-cop window along
`T.p`, slot `5` is `T.aux5`, and slot `6` is `T.aux6`. -/
def target (T : TeamSpec G) (j : Fin 7) : CopTarget G :=
  if h : j.1 < 5 then .windowOnPath T.H T.hle T.p T.hp ⟨j.1, h⟩
  else if j.1 = 5 then T.aux5
  else T.aux6

/-- Slot `j < 5` of `T.target` is the corresponding five-cop window target on `T.p`. -/
@[simp]
theorem target_window (T : TeamSpec G) (slot : Fin 5) :
    T.target ⟨slot.1, by omega⟩ = .windowOnPath T.H T.hle T.p T.hp slot := by
  simp [target, slot.2]

/-- Slot `5` of `T.target` is `T.aux5`. -/
@[simp]
theorem target_five (T : TeamSpec G) : T.target 5 = T.aux5 :=
  rfl

/-- Slot `6` of `T.target` is `T.aux6`. -/
@[simp]
theorem target_six (T : TeamSpec G) : T.target 6 = T.aux6 :=
  rfl

/-- Primary-cop target tracking `T.p` (used when an auxiliary cop of another team moves in
lockstep with `T`'s primary cop). -/
def primaryTarget (T : TeamSpec G) : CopTarget G :=
  .primaryOnPath T.H T.hle T.p T.hp

/-- Definitional unfolding lemma for `TeamSpec.primaryTarget`. -/
theorem primaryTarget_def (T : TeamSpec G) :
    T.primaryTarget = .primaryOnPath T.H T.hle T.p T.hp :=
  rfl

/-- A 7-cop team specification `T` is valid on `(R, Step)` if every slot target `T.target j` is
valid on `(R, Step)`. -/
def ValidOnStep (T : TeamSpec G) (R : Set V) (Step : V → V → Prop) : Prop :=
  ∀ j : Fin 7, (T.target j).ValidOnStep R Step

/-- Definitional unfolding lemma for `TeamSpec.ValidOnStep`. -/
theorem validOnStep_def (T : TeamSpec G) (R : Set V) (Step : V → V → Prop) :
    T.ValidOnStep R Step = ∀ j : Fin 7, (T.target j).ValidOnStep R Step :=
  rfl

/-- Componentwise characterization of `TeamSpec.ValidOnStep`. -/
theorem validOnStep_iff (T : TeamSpec G) (R : Set V) (Step : V → V → Prop) :
    T.ValidOnStep R Step ↔
      ((∀ r ∈ R, T.H.Reachable T.u r) ∧
        ∀ r₁ ∈ R, ∀ r₂ ∈ R, Step r₁ r₂ → T.H.Adj r₁ r₂) ∧
      T.aux5.ValidOnStep R Step ∧ T.aux6.ValidOnStep R Step := by
  refine ⟨fun h ↦ ⟨h 0, h 5, h 6⟩, fun ⟨hwin, h5, h6⟩ j ↦ ?_⟩
  by_cases hj : j.1 < 5
  · simpa [target, hj] using hwin
  · by_cases hj5 : j.1 = 5
    · simpa [target, hj, hj5] using h5
    · simpa [target, hj, hj5] using h6

/-- `TeamSpec.ValidOnStep` is antitone in `(R, Step)`. -/
theorem ValidOnStep.anti {T : TeamSpec G} {R₁ R₂ : Set V} {Step₁ Step₂ : V → V → Prop}
    (h : T.ValidOnStep R₂ Step₂) (hR : R₁ ⊆ R₂)
    (hStep : ∀ a ∈ R₁, ∀ b ∈ R₁, Step₁ a b → Step₂ a b) :
    T.ValidOnStep R₁ Step₁ :=
  fun j ↦ (h j).anti hR hStep

/-- Every vertex in `R` is reachable from `T.u` in `T.H` when `T.ValidOnStep R Step`. -/
theorem ValidOnStep.window_reachable {T : TeamSpec G} {R : Set V} {Step : V → V → Prop}
    (h : T.ValidOnStep R Step) {r : V} (hr : r ∈ R) : T.H.Reachable T.u r :=
  (h 0).1 r hr

/-- Every `Step`-transition within `R` is an edge of `T.H` when `T.ValidOnStep R Step`. -/
theorem ValidOnStep.window_step {T : TeamSpec G} {R : Set V} {Step : V → V → Prop}
    (h : T.ValidOnStep R Step) {r₁ r₂ : V} (hr₁ : r₁ ∈ R) (hr₂ : r₂ ∈ R) (hst : Step r₁ r₂) :
    T.H.Adj r₁ r₂ :=
  (h 0).2 r₁ hr₁ r₂ hr₂ hst

/-- Validity of `T` implies validity of `T.primaryTarget`. -/
theorem ValidOnStep.primaryTarget {T : TeamSpec G} {R : Set V} {Step : V → V → Prop}
    (h : T.ValidOnStep R Step) : T.primaryTarget.ValidOnStep R Step :=
  ⟨fun _ hr ↦ h.window_reachable hr, fun _ hr₁ _ hr₂ hst ↦ h.window_step hr₁ hr₂ hst⟩

/-- Validity of `T` implies validity of `T.aux5`. -/
theorem ValidOnStep.aux5 {T : TeamSpec G} {R : Set V} {Step : V → V → Prop}
    (h : T.ValidOnStep R Step) : T.aux5.ValidOnStep R Step :=
  h 5

/-- Validity of `T` implies validity of `T.aux6`. -/
theorem ValidOnStep.aux6 {T : TeamSpec G} {R : Set V} {Step : V → V → Prop}
    (h : T.ValidOnStep R Step) : T.aux6.ValidOnStep R Step :=
  h 6

/-- A 7-cop team configuration `c₇ : Fin 7 → V` is synchronized with `T` at robber reference
vertex `r_prev` if every slot is synced to `r_prev`, `r_prev` avoids `T.p` and its
`T.H`-neighbors, and both auxiliary targets `T.aux5` and `T.aux6` are clean at `r_prev`. -/
def IsSyncedAt (T : TeamSpec G) (c₇ : Fin 7 → V) (r_prev : V) : Prop :=
  (∀ j : Fin 7, (T.target j).IsSynced (c₇ j) r_prev) ∧
    r_prev ∉ T.p.support ∧
    (∀ z ∈ T.p.support, ¬ T.H.Adj r_prev z) ∧
    T.aux5.CleanAt G r_prev ∧
    T.aux6.CleanAt G r_prev

/-- Definitional unfolding lemma for `TeamSpec.IsSyncedAt`. -/
theorem isSyncedAt_def (T : TeamSpec G) (c₇ : Fin 7 → V) (r_prev : V) :
    T.IsSyncedAt c₇ r_prev =
      ((∀ j : Fin 7, (T.target j).IsSynced (c₇ j) r_prev) ∧
        r_prev ∉ T.p.support ∧
        (∀ z ∈ T.p.support, ¬ T.H.Adj r_prev z) ∧
        T.aux5.CleanAt G r_prev ∧
        T.aux6.CleanAt G r_prev) :=
  rfl

/-- In a synced 7-cop team, the central primary cop (slot `2`) stands at
`retractVert T.H T.p r_prev`. -/
theorem IsSyncedAt.primary_eq {T : TeamSpec G} {c₇ : Fin 7 → V} {r_prev : V}
    (h : T.IsSyncedAt c₇ r_prev) :
    c₇ ⟨2, by decide⟩ = retractVert T.H T.p r_prev := by
  have h2 : c₇ ⟨2, by decide⟩ = pathWindowPos T.p (retractIdx T.H T.p r_prev) ⟨2, by decide⟩ :=
    h.1 ⟨2, by decide⟩
  rw [h2, pathWindowPos_primary T.p (retractIdx_le_length T.H T.p r_prev), retractVert_def]

/-- In a synced 7-cop team, slots `0..4` coincide with `pathWindowPos T.p (retractIdx T.H T.p
r_prev)`. -/
theorem IsSyncedAt.window_eq {T : TeamSpec G} {c₇ : Fin 7 → V} {r_prev : V}
    (h : T.IsSyncedAt c₇ r_prev) :
    (fun slot : Fin 5 ↦ c₇ ⟨slot.1, by omega⟩) =
      pathWindowPos T.p (retractIdx T.H T.p r_prev) := by
  funext slot
  have hs := h.1 ⟨slot.1, by omega⟩
  simpa only [target_window, CopTarget.isSynced_windowOnPath] using hs

/-- In a synced 7-cop team, `r_prev` lies outside `T.p.support`. -/
theorem IsSyncedAt.notMem_support {T : TeamSpec G} {c₇ : Fin 7 → V} {r_prev : V}
    (h : T.IsSyncedAt c₇ r_prev) : r_prev ∉ T.p.support :=
  h.2.1

/-- In a synced 7-cop team, `r_prev` has no `T.H`-neighbor on `T.p.support`. -/
theorem IsSyncedAt.no_adj_support {T : TeamSpec G} {c₇ : Fin 7 → V} {r_prev : V}
    (h : T.IsSyncedAt c₇ r_prev) : ∀ z ∈ T.p.support, ¬ T.H.Adj r_prev z :=
  h.2.2.1

/-- In a synced 7-cop team, slot `5` is synced to `T.aux5`. -/
theorem IsSyncedAt.aux5_synced {T : TeamSpec G} {c₇ : Fin 7 → V} {r_prev : V}
    (h : T.IsSyncedAt c₇ r_prev) : T.aux5.IsSynced (c₇ 5) r_prev :=
  h.1 5

/-- In a synced 7-cop team, slot `6` is synced to `T.aux6`. -/
theorem IsSyncedAt.aux6_synced {T : TeamSpec G} {c₇ : Fin 7 → V} {r_prev : V}
    (h : T.IsSyncedAt c₇ r_prev) : T.aux6.IsSynced (c₇ 6) r_prev :=
  h.1 6

/-- In a synced 7-cop team, `T.aux5` is clean at `r_prev`. -/
theorem IsSyncedAt.aux5_clean {T : TeamSpec G} {c₇ : Fin 7 → V} {r_prev : V}
    (h : T.IsSyncedAt c₇ r_prev) : T.aux5.CleanAt G r_prev :=
  h.2.2.2.1

/-- In a synced 7-cop team, `T.aux6` is clean at `r_prev`. -/
theorem IsSyncedAt.aux6_clean {T : TeamSpec G} {c₇ : Fin 7 → V} {r_prev : V}
    (h : T.IsSyncedAt c₇ r_prev) : T.aux6.CleanAt G r_prev :=
  h.2.2.2.2

/-- Single-round advancement of a 7-cop team `c₇` tracking `T` to the new robber vertex `r`:
each non-free slot moves to `(T.target j).desiredPos r`, while `.free` slots stay at `c₇ j`. -/
noncomputable def nextPos (T : TeamSpec G) (c₇ : Fin 7 → V) (r : V) (j : Fin 7) : V :=
  match T.target j with
  | .free => c₇ j
  | t => t.desiredPos r

/-- Advancing a synced 7-cop team via `TeamSpec.nextPos` is a legal single-round move in `G`. -/
theorem nextPos_legal {T : TeamSpec G} {R : Set V} {Step : V → V → Prop}
    (hval : T.ValidOnStep R Step) {c₇ : Fin 7 → V} {r_prev r : V}
    (hsync : T.IsSyncedAt c₇ r_prev) (hr_prev : r_prev ∈ R) (hr : r ∈ R)
    (hstep : r = r_prev ∨ Step r_prev r) :
    ∀ j : Fin 7, T.nextPos c₇ r j = c₇ j ∨ G.Adj (c₇ j) (T.nextPos c₇ r j) := by
  intro j
  have hvalj := hval j
  have hsyncj := hsync.1 j
  simp only [nextPos]
  cases htj : T.target j with
  | free => exact .inl rfl
  | stationary x =>
    rw [htj, CopTarget.isSynced_stationary] at hsyncj
    exact .inl hsyncj.symm
  | primaryOnPath H hle p _ =>
    rw [htj, CopTarget.validOnStep_primaryOnPath] at hvalj
    rw [htj, CopTarget.isSynced_primaryOnPath] at hsyncj
    rcases hstep with rfl | hst
    · exact .inl hsyncj.symm
    · have hadj : H.Adj r_prev r := hvalj.2 r_prev hr_prev r hr hst
      simp only [CopTarget.desiredPos_primaryOnPath, hsyncj]
      exact (retractVert_step_legal (p := p) (hvalj.1 r_prev hr_prev) hadj).imp id fun h ↦ hle h
  | windowOnPath H hle p _ slot =>
    rw [htj, CopTarget.validOnStep_windowOnPath] at hvalj
    rw [htj, CopTarget.isSynced_windowOnPath] at hsyncj
    rcases hstep with rfl | hst
    · exact .inl hsyncj.symm
    · have hadj : H.Adj r_prev r := hvalj.2 r_prev hr_prev r hr hst
      simp only [CopTarget.desiredPos_windowOnPath, hsyncj]
      exact (pathWindowPos_step_legal p
        (retractIdx_adj_step (p := p) (hvalj.1 r_prev hr_prev) hadj) slot).imp id fun h ↦ hle h

private lemma copTarget_cleanAt_of_not_captures {t : CopTarget G} {R : Set V} {Step : V → V → Prop}
    (hval : t.ValidOnStep R Step) {pos r_prev r : V} (hsync : t.IsSynced pos r_prev)
    (hr_prev : r_prev ∈ R) (hr : r ∈ R) (hstep : r = r_prev ∨ Step r_prev r)
    (hnocap : ¬ (r = pos ∨ G.Adj pos r)) :
    t.CleanAt G r := by
  cases t with
  | free | windowOnPath _ _ _ _ _ => trivial
  | stationary x =>
    rw [CopTarget.isSynced_stationary] at hsync
    subst hsync
    push Not at hnocap
    exact hnocap
  | primaryOnPath H hle p hp =>
    rw [CopTarget.isSynced_primaryOnPath] at hsync
    intro hr_mem
    have hstep_H : r = r_prev ∨ H.Adj r_prev r :=
      hstep.imp id fun hst ↦ hval.2 r_prev hr_prev r hr hst
    have hcap := primary_captures_of_mem_support hp (hval.1 r_prev hr_prev) hstep_H hr_mem
    exact hnocap (hsync ▸ hcap.imp id fun hadj ↦ hle hadj)

/-- Advancing a synced 7-cop team via `TeamSpec.nextPos` when `r` is not immediately captured
yields a team synchronized at `r`. -/
theorem nextPos_isSyncedAt {T : TeamSpec G} {R : Set V} {Step : V → V → Prop}
    (hval : T.ValidOnStep R Step) {c₇ : Fin 7 → V} {r_prev r : V}
    (hsync : T.IsSyncedAt c₇ r_prev) (hr_prev : r_prev ∈ R) (hr : r ∈ R)
    (hstep : r = r_prev ∨ Step r_prev r) (hnocap : ¬ CapturesImmediately G c₇ r) :
    T.IsSyncedAt (T.nextPos c₇ r) r := by
  have hslots : ∀ j : Fin 7, (T.target j).IsSynced (T.nextPos c₇ r j) r := fun j ↦ by
    simp only [nextPos]
    cases T.target j <;> simp
  have hnocap5 : ¬ CapturesImmediately G (fun slot : Fin 5 ↦ c₇ ⟨slot.1, by omega⟩) r := by
    rintro ⟨slot, hslot⟩
    exact hnocap ⟨⟨slot.1, by omega⟩, hslot⟩
  have hstep_H : r = r_prev ∨ T.H.Adj r_prev r :=
    hstep.imp id fun hst ↦ hval.window_step hr_prev hr hst
  have hwin := lemma_five_cops_guard_path_next_invariant T.hle T.hp
    (hval.window_reachable hr_prev) hsync.window_eq hstep_H hnocap5
  have hclean5 : T.aux5.CleanAt G r :=
    copTarget_cleanAt_of_not_captures hval.aux5 hsync.aux5_synced hr_prev hr hstep
      fun h ↦ hnocap ⟨5, h⟩
  have hclean6 : T.aux6.CleanAt G r :=
    copTarget_cleanAt_of_not_captures hval.aux6 hsync.aux6_synced hr_prev hr hstep
      fun h ↦ hnocap ⟨6, h⟩
  exact ⟨hslots, hwin.1, hwin.2, hclean5, hclean6⟩

/-- Extract `T.IsSyncedAt (teamSub c' t_new) r_prev'` directly from the post-bootstrap hypotheses
provided by `copCapturesFrom_sync_team_step` when slots of `t_new` are assigned `T.target`. -/
theorem isSyncedAt_of_sync_team_step (T : TeamSpec G) {Act : Set (Fin 21)}
    {target : Fin 21 → CopTarget G} {t_new : Fin 3}
    (ht_disj : ∀ j : Fin 7, teamSlot t_new j ∉ Act)
    (ht_eq : ∀ j : Fin 7, target (teamSlot t_new j) = T.target j)
    {c' : Fin 21 → V} {r_prev' : V}
    (hsync : ∀ i ∉ Act, (target i).IsSynced (c' i) r_prev')
    (hwin_b : ∀ (H : SimpleGraph V) (hle : H ≤ G) {u v : V} (p : H.Walk u v)
      (hp : IsShortestPath H p),
      (∀ slot : Fin 5, ∃ i ∉ Act, target i = .windowOnPath H hle p hp slot) →
      r_prev' ∉ p.support ∧ ∀ z ∈ p.support, ¬ H.Adj r_prev' z)
    (hprim_b : ∀ (H : SimpleGraph V) (hle : H ≤ G) {u v : V} (p : H.Walk u v)
      (hp : IsShortestPath H p),
      (∃ i ∉ Act, target i = .primaryOnPath H hle p hp) →
      r_prev' ∉ p.support)
    (hstat_b : ∀ x : V, (∃ i ∉ Act, target i = .stationary x) →
      r_prev' ≠ x ∧ ¬ G.Adj x r_prev') :
    T.IsSyncedAt (teamSub c' t_new) r_prev' := by
  have hslots : ∀ j : Fin 7, (T.target j).IsSynced (teamSub c' t_new j) r_prev' := fun j ↦ by
    simpa only [teamSub_apply, ht_eq j] using hsync (teamSlot t_new j) (ht_disj j)
  have hwin : r_prev' ∉ T.p.support ∧ ∀ z ∈ T.p.support, ¬ T.H.Adj r_prev' z :=
    hwin_b T.H T.hle T.p T.hp fun slot ↦
      ⟨teamSlot t_new ⟨slot.1, by omega⟩, ht_disj _, by rw [ht_eq, target_window]⟩
  have hclean_aux : ∀ (j : Fin 7), (T.target j).CleanAt G r_prev' := fun j ↦ by
    cases htj : T.target j with
    | free | windowOnPath _ _ _ _ _ => trivial
    | stationary x =>
      exact hstat_b x ⟨teamSlot t_new j, ht_disj j, (ht_eq j).trans htj⟩
    | primaryOnPath H hle p hp =>
      exact hprim_b H hle p hp ⟨teamSlot t_new j, ht_disj j, (ht_eq j).trans htj⟩
  exact ⟨hslots, hwin.1, hwin.2, hclean_aux 5, hclean_aux 6⟩

end TeamSpec

end TeamSpecSection

/-! ### 3. $\mathbb{P}$-Configuration, $\mathbb{C}$-Configuration, and Iteration Invariants -/

section Configurations

variable {V : Type u} {G : SimpleGraph V}

/-- Set of vertices in `V ⊕ P.C` supported by a walk `p` in `P.pGraph`. -/
def walkVerts {P : PlanarizedOnePlane G} {s t : V ⊕ P.C} (p : P.pGraph.Walk s t) :
    Set (V ⊕ P.C) :=
  {x | x ∈ p.support}

/-- Definitional unfolding lemma for `walkVerts`. -/
theorem walkVerts_def {P : PlanarizedOnePlane G} {s t : V ⊕ P.C} (p : P.pGraph.Walk s t) :
    walkVerts p = {x | x ∈ p.support} :=
  rfl

/-- Membership characterization for `walkVerts`. -/
@[simp, grind =]
theorem mem_walkVerts_iff {P : PlanarizedOnePlane G} {s t : V ⊕ P.C} (p : P.pGraph.Walk s t)
    {x : V ⊕ P.C} : x ∈ walkVerts p ↔ x ∈ p.support :=
  Iff.rfl

/-- Every walk's vertex set is nonempty (it contains its start vertex). -/
theorem walkVerts_nonempty {P : PlanarizedOnePlane G} {s t : V ⊕ P.C} (p : P.pGraph.Walk s t) :
    (walkVerts p).Nonempty :=
  ⟨s, p.start_mem_support⟩

/-- `walkVerts D.p₁` coincides definitionally with `D.p₁Verts`. -/
theorem walkVerts_p₁ {P : PlanarizedOnePlane G} (D : CycleDecomp P) :
    walkVerts D.p₁ = D.p₁Verts :=
  rfl

/-- `walkVerts D.p₂` coincides definitionally with `D.p₂Verts`. -/
theorem walkVerts_p₂ {P : PlanarizedOnePlane G} (D : CycleDecomp P) :
    walkVerts D.p₂ = D.p₂Verts :=
  rfl

private lemma isOpposite_of_inr_mem_traceVerts {P : PlanarizedOnePlane G} {e : KiteEdge P}
    {a b : V} (hp : e.edgePair = s(a, b)) {d : P.C} (hd : .inr d ∈ e.traceVerts) :
    (P.quad d).IsOpposite a b := by
  have hcross := (e.mem_traceVerts_inr_iff d).mp hd
  cases e with
  | uncrossed => simp at hcross
  | crossedOne c =>
    simp only [KiteEdge.crossing?_crossedOne, Option.some.injEq] at hcross
    subst hcross
    exact ((P.quad c).isOpposite_iff_mk_eq a b).mpr (.inl hp.symm)
  | crossedTwo c =>
    simp only [KiteEdge.crossing?_crossedTwo, Option.some.injEq] at hcross
    subst hcross
    exact ((P.quad c).isOpposite_iff_mk_eq a b).mpr (.inr hp.symm)

private lemma eq_endpoints_of_inl_mem_traceVerts {P : PlanarizedOnePlane G} {e : KiteEdge P}
    {a b w : V} (hp : e.edgePair = s(a, b)) (hw : .inl w ∈ e.traceVerts) :
    w = a ∨ w = b := by
  have h1 := (e.mem_traceVerts_inl_iff w).mp hw
  rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h1
  · exact h1.symm

/-- A $\mathbb{P}$-configuration for a 7-cop team `T` guarding a walk `p` in `P.pGraph` relative
to robber reference vertex `r_ref`. -/
structure IsPathConfig (P : PlanarizedOnePlane G) (T : TeamSpec G)
    {s t : V ⊕ P.C} (p : P.pGraph.Walk s t) (r_ref : V) : Prop where
  /-- The reference robber vertex lies outside `walkVerts p`. -/
  hr_not : .inl r_ref ∉ walkVerts p
  /-- Team `T` is valid on the robber territory determined by `walkVerts p`. -/
  valid : T.ValidOnStep (robberTerritoryVerts P (walkVerts p) r_ref)
    (robberTerritory P (walkVerts p) r_ref).Adj
  /-- The primary cop of `T` guards every original vertex on `p` against single-step entry from
  the robber territory. -/
  primary_guards_G : ∀ r_prev ∈ robberTerritoryVerts P (walkVerts p) r_ref,
    ∀ r : V, G.Adj r_prev r → .inl r ∈ walkVerts p →
      r = retractVert T.H T.p r_prev ∨ G.Adj (retractVert T.H T.p r_prev) r
  /-- A synced team `T` immediately captures any robber move crossing a dummy vertex on `p`. -/
  team_guards_dummy : ∀ r_prev ∈ robberTerritoryVerts P (walkVerts p) r_ref,
    ∀ r : V, G.Adj r_prev r → ∀ c₇ : Fin 7 → V, T.IsSyncedAt c₇ r_prev →
      (∃ d : P.C, .inr d ∈ walkVerts p ∧ (P.quad d).IsOpposite r_prev r) →
        CapturesImmediately G c₇ r

/-- Changing the robber reference vertex within the same robber territory preserves
`IsPathConfig`. -/
theorem IsPathConfig.change_ref {P : PlanarizedOnePlane G} {T : TeamSpec G}
    {s t : V ⊕ P.C} {p : P.pGraph.Walk s t} {r_ref r_ref' : V}
    (h : IsPathConfig P T p r_ref)
    (hr_ref' : r_ref' ∈ robberTerritoryVerts P (walkVerts p) r_ref) :
    IsPathConfig P T p r_ref' := by
  have hV := robberTerritoryVerts_eq_of_mem P hr_ref'
  have hG := robberTerritory_eq_of_mem P hr_ref'
  refine ⟨robberTerritoryVerts_disjoint_H P h.hr_not r_ref' hr_ref', ?_, ?_, ?_⟩
  · simpa only [hV, hG] using h.valid
  · simpa only [hV] using h.primary_guards_G
  · simpa only [hV] using h.team_guards_dummy

/-- Trapping property of a $\mathbb{P}$-configuration: any uncaptured robber move in `G` from
`r_prev ∈ R` stays in `R` and uses a robber-territory step. -/
theorem IsPathConfig.trapping {P : PlanarizedOnePlane G} {T : TeamSpec G}
    {s t : V ⊕ P.C} {p : P.pGraph.Walk s t} {r_ref : V}
    (h : IsPathConfig P T p r_ref) {c₇ : Fin 7 → V} {r_prev r : V}
    (hr_prev : r_prev ∈ robberTerritoryVerts P (walkVerts p) r_ref)
    (hsync : T.IsSyncedAt c₇ r_prev)
    (hstep : r = r_prev ∨ G.Adj r_prev r)
    (hnocap : ¬ CapturesImmediately G c₇ r) :
    r ∈ robberTerritoryVerts P (walkVerts p) r_ref ∧
      (r = r_prev ∨ (robberTerritory P (walkVerts p) r_ref).Adj r_prev r) := by
  rcases hstep with rfl | hadj
  · exact ⟨hr_prev, .inl rfl⟩
  · obtain ⟨e, -, hp⟩ :=
      show (graphOfEdges P Set.univ).Adj r_prev r from (graphOfEdges_univ P).symm ▸ hadj
    have hdisj : Disjoint e.traceVerts (walkVerts p) := by
      rw [Set.disjoint_left]
      intro x hxe hxp
      cases x with
      | inl w =>
        rcases eq_endpoints_of_inl_mem_traceVerts hp hxe with hw | hw
        · exact robberTerritoryVerts_disjoint_H P h.hr_not r_prev hr_prev (hw ▸ hxp)
        · exact hnocap
            ⟨⟨2, by decide⟩, hsync.primary_eq ▸ h.primary_guards_G r_prev hr_prev r hadj (hw ▸ hxp)⟩
      | inr d =>
        exact hnocap (h.team_guards_dummy r_prev hr_prev r hadj c₇ hsync
          ⟨d, hxp, isOpposite_of_inr_mem_traceVerts hp hxe⟩)
    have hamb : (robberAmbientGraph P (walkVerts p)).Adj r_prev r := ⟨e, hdisj, hp⟩
    have hr_mem : r ∈ robberTerritoryVerts P (walkVerts p) r_ref :=
      mem_robberTerritoryVerts_of_adj P hr_prev hamb
    exact ⟨hr_mem, .inr ((robberTerritory_adj_iff P (walkVerts p)).mpr ⟨hr_prev, hr_mem, hamb⟩)⟩

/-- A $\mathbb{C}$-configuration for two 7-cop teams `T₁, T₂` guarding the two paths `D.p₁, D.p₂`
of a two-path cycle decomposition `D : CycleDecomp P` relative to robber reference vertex
`r_ref`. -/
structure IsCycleConfig (P : PlanarizedOnePlane G) (T₁ T₂ : TeamSpec G)
    (D : CycleDecomp P) (r_ref : V) : Prop where
  /-- The reference robber vertex lies outside `D.verts`. -/
  hr_not : .inl r_ref ∉ D.verts
  /-- Team `T₁` is valid on the robber territory determined by `D.verts`. -/
  valid₁ : T₁.ValidOnStep (robberTerritoryVerts P D.verts r_ref)
    (robberTerritory P D.verts r_ref).Adj
  /-- Team `T₂` is valid on the robber territory determined by `D.verts`. -/
  valid₂ : T₂.ValidOnStep (robberTerritoryVerts P D.verts r_ref)
    (robberTerritory P D.verts r_ref).Adj
  /-- Primary cop of `T₁` guards original vertices on `D.p₁` for kite edges avoiding `D.p₂` whose
  dummy vertices on `D.p₁` (if any) have at least two neighbors in the robber territory. -/
  primary₁_guards_G : ∀ r_prev ∈ robberTerritoryVerts P D.verts r_ref,
    ∀ r : V, G.Adj r_prev r → ∀ e : KiteEdge P, e.edgePair = s(r_prev, r) →
      .inl r ∈ walkVerts D.p₁ → Disjoint e.traceVerts (walkVerts D.p₂) →
      (∀ d : P.C, .inr d ∈ walkVerts D.p₁ → (P.quad d).IsOpposite r_prev r →
        (adjVertsDummy P D.verts r_ref d).Nontrivial) →
        r = retractVert T₁.H T₁.p r_prev ∨ G.Adj (retractVert T₁.H T₁.p r_prev) r
  /-- A synced team `T₁` immediately captures any robber move crossing a dummy vertex on
  `D.p₁`. -/
  team₁_guards_dummy : ∀ r_prev ∈ robberTerritoryVerts P D.verts r_ref,
    ∀ r : V, G.Adj r_prev r → ∀ c₇ : Fin 7 → V, T₁.IsSyncedAt c₇ r_prev →
      (∃ d : P.C, .inr d ∈ walkVerts D.p₁ ∧ (P.quad d).IsOpposite r_prev r) →
        CapturesImmediately G c₇ r
  /-- Primary cop of `T₂` guards original vertices on `D.p₂` for kite edges avoiding `D.p₁` whose
  dummy vertices on `D.p₂` (if any) have at least two neighbors in the robber territory. -/
  primary₂_guards_G : ∀ r_prev ∈ robberTerritoryVerts P D.verts r_ref,
    ∀ r : V, G.Adj r_prev r → ∀ e : KiteEdge P, e.edgePair = s(r_prev, r) →
      .inl r ∈ walkVerts D.p₂ → Disjoint e.traceVerts (walkVerts D.p₁) →
      (∀ d : P.C, .inr d ∈ walkVerts D.p₂ → (P.quad d).IsOpposite r_prev r →
        (adjVertsDummy P D.verts r_ref d).Nontrivial) →
        r = retractVert T₂.H T₂.p r_prev ∨ G.Adj (retractVert T₂.H T₂.p r_prev) r
  /-- A synced team `T₂` immediately captures any robber move crossing a dummy vertex on
  `D.p₂`. -/
  team₂_guards_dummy : ∀ r_prev ∈ robberTerritoryVerts P D.verts r_ref,
    ∀ r : V, G.Adj r_prev r → ∀ c₇ : Fin 7 → V, T₂.IsSyncedAt c₇ r_prev →
      (∃ d : P.C, .inr d ∈ walkVerts D.p₂ ∧ (P.quad d).IsOpposite r_prev r) →
        CapturesImmediately G c₇ r

/-- Symmetry of `IsCycleConfig` under swapping the two paths and two guarding teams. -/
theorem IsCycleConfig.swap {P : PlanarizedOnePlane G} {T₁ T₂ : TeamSpec G} {D : CycleDecomp P}
    {r_ref : V} (h : IsCycleConfig P T₁ T₂ D r_ref) :
    IsCycleConfig P T₂ T₁ D.swap r_ref := by
  have hV : D.swap.verts = D.verts := D.swap_verts
  have hp₁ : walkVerts D.swap.p₁ = walkVerts D.p₂ := rfl
  have hp₂ : walkVerts D.swap.p₂ = walkVerts D.p₁ := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hV] using h.hr_not
  · simpa only [hV] using h.valid₂
  · simpa only [hV] using h.valid₁
  · simpa only [hV, hp₁, hp₂] using h.primary₂_guards_G
  · simpa only [hV, hp₁] using h.team₂_guards_dummy
  · simpa only [hV, hp₁, hp₂] using h.primary₁_guards_G
  · simpa only [hV, hp₂] using h.team₁_guards_dummy

/-- Changing the robber reference vertex within the same robber territory preserves
`IsCycleConfig`. -/
theorem IsCycleConfig.change_ref {P : PlanarizedOnePlane G} {T₁ T₂ : TeamSpec G}
    {D : CycleDecomp P} {r_ref r_ref' : V} (h : IsCycleConfig P T₁ T₂ D r_ref)
    (hr_ref' : r_ref' ∈ robberTerritoryVerts P D.verts r_ref) :
    IsCycleConfig P T₁ T₂ D r_ref' := by
  have hV := robberTerritoryVerts_eq_of_mem P hr_ref'
  have hG := robberTerritory_eq_of_mem P hr_ref'
  have hD : ∀ d : P.C, adjVertsDummy P D.verts r_ref' d = adjVertsDummy P D.verts r_ref d :=
    fun d ↦ by simp only [adjVertsDummy_def, hV]
  refine ⟨robberTerritoryVerts_disjoint_H P h.hr_not r_ref' hr_ref', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hV, hG] using h.valid₁
  · simpa only [hV, hG] using h.valid₂
  · simpa only [hV, hD] using h.primary₁_guards_G
  · simpa only [hV] using h.team₁_guards_dummy
  · simpa only [hV, hD] using h.primary₂_guards_G
  · simpa only [hV] using h.team₂_guards_dummy

/-- Trapping property of a $\mathbb{C}$-configuration: any uncaptured robber move in `G` from
`r_prev ∈ R` stays in `R` and uses a robber-territory step. -/
theorem IsCycleConfig.trapping {P : PlanarizedOnePlane G} {T₁ T₂ : TeamSpec G}
    {D : CycleDecomp P} {r_ref : V} (h : IsCycleConfig P T₁ T₂ D r_ref)
    {c : Fin 21 → V} {t₁ t₂ : Fin 3} {r_prev r : V}
    (hr_prev : r_prev ∈ robberTerritoryVerts P D.verts r_ref)
    (hsync₁ : T₁.IsSyncedAt (teamSub c t₁) r_prev)
    (hsync₂ : T₂.IsSyncedAt (teamSub c t₂) r_prev)
    (hstep : r = r_prev ∨ G.Adj r_prev r)
    (hnocap : ¬ CapturesImmediately G c r) :
    r ∈ robberTerritoryVerts P D.verts r_ref ∧
      (r = r_prev ∨ (robberTerritory P D.verts r_ref).Adj r_prev r) := by
  rcases hstep with rfl | hadj
  · exact ⟨hr_prev, .inl rfl⟩
  · obtain ⟨e, -, hp⟩ :=
      show (graphOfEdges P Set.univ).Adj r_prev r from (graphOfEdges_univ P).symm ▸ hadj
    have hno_dummy : ∀ d : P.C, .inr d ∈ e.traceVerts → .inr d ∉ D.verts := by
      intro d hde hdD
      have hopp := isOpposite_of_inr_mem_traceVerts hp hde
      rcases hdD with hd1 | hd2
      · exact hnocap (capturesImmediately_of_teamSub
          (h.team₁_guards_dummy r_prev hr_prev r hadj (teamSub c t₁) hsync₁ ⟨d, hd1, hopp⟩))
      · exact hnocap (capturesImmediately_of_teamSub
          (h.team₂_guards_dummy r_prev hr_prev r hadj (teamSub c t₂) hsync₂ ⟨d, hd2, hopp⟩))
    have hdisj : Disjoint e.traceVerts D.verts := by
      rw [Set.disjoint_left]
      intro x hxe hxD
      cases x with
      | inr d => exact hno_dummy d hxe hxD
      | inl w =>
        rcases eq_endpoints_of_inl_mem_traceVerts hp hxe with hw | hw
        · exact robberTerritoryVerts_disjoint_H P h.hr_not r_prev hr_prev (hw ▸ hxD)
        · rw [hw] at hxD
          rcases hxD with hr1 | hr2
          · have hdisj₂ : Disjoint e.traceVerts (walkVerts D.p₂) := by
              rw [Set.disjoint_left]
              intro y hye hyp₂
              cases y with
              | inr d => exact hno_dummy d hye (Or.inr hyp₂)
              | inl z =>
                rcases eq_endpoints_of_inl_mem_traceVerts hp hye with hz | hz
                · exact robberTerritoryVerts_disjoint_H P h.hr_not r_prev hr_prev
                    (Or.inr (hz ▸ hyp₂))
                · exact D.disjoint hr1 (hz ▸ hyp₂)
            have hguard := h.primary₁_guards_G r_prev hr_prev r hadj e hp hr1 hdisj₂
              fun d hd hopp ↦ (hnocap (capturesImmediately_of_teamSub
                (h.team₁_guards_dummy r_prev hr_prev r hadj (teamSub c t₁) hsync₁
                  ⟨d, hd, hopp⟩))).elim
            exact hnocap (capturesImmediately_of_teamSub
              ⟨⟨2, by decide⟩, hsync₁.primary_eq ▸ hguard⟩)
          · have hdisj₁ : Disjoint e.traceVerts (walkVerts D.p₁) := by
              rw [Set.disjoint_left]
              intro y hye hyp₁
              cases y with
              | inr d => exact hno_dummy d hye (Or.inl hyp₁)
              | inl z =>
                rcases eq_endpoints_of_inl_mem_traceVerts hp hye with hz | hz
                · exact robberTerritoryVerts_disjoint_H P h.hr_not r_prev hr_prev
                    (Or.inl (hz ▸ hyp₁))
                · exact D.disjoint (hz ▸ hyp₁) hr2
            have hguard := h.primary₂_guards_G r_prev hr_prev r hadj e hp hr2 hdisj₁
              fun d hd hopp ↦ (hnocap (capturesImmediately_of_teamSub
                (h.team₂_guards_dummy r_prev hr_prev r hadj (teamSub c t₂) hsync₂
                  ⟨d, hd, hopp⟩))).elim
            exact hnocap (capturesImmediately_of_teamSub
              ⟨⟨2, by decide⟩, hsync₂.primary_eq ▸ hguard⟩)
    have hamb : (robberAmbientGraph P D.verts).Adj r_prev r := ⟨e, hdisj, hp⟩
    have hr_mem : r ∈ robberTerritoryVerts P D.verts r_ref :=
      mem_robberTerritoryVerts_of_adj P hr_prev hamb
    exact ⟨hr_mem, .inr ((robberTerritory_adj_iff P D.verts).mpr ⟨hr_prev, hr_mem, hamb⟩)⟩

/-- Active guarding configuration of the cops relative to robber reference vertex `r_ref`: either
a $\mathbb{P}$-configuration with one active team `t₁` guarding a simple path `p`, or a
$\mathbb{C}$-configuration with two distinct active teams `t₁ ≠ t₂` guarding a two-path cycle
`D`. -/
inductive GuardConfig {V : Type u} {G : SimpleGraph V} (P : PlanarizedOnePlane G) (r_ref : V)
  where
  /-- A $\mathbb{P}$-configuration guarded by team `t₁` along a simple path `p`. -/
  | path (t₁ : Fin 3) (T₁ : TeamSpec G) {s t : V ⊕ P.C} (p : P.pGraph.Walk s t)
      (hp : p.IsPath) (hcfg : IsPathConfig P T₁ p r_ref)
  /-- A $\mathbb{C}$-configuration guarded by distinct teams `t₁ ≠ t₂` along `D`. -/
  | cycle (t₁ t₂ : Fin 3) (hne : t₁ ≠ t₂) (T₁ T₂ : TeamSpec G)
      (D : CycleDecomp P) (hcfg : IsCycleConfig P T₁ T₂ D r_ref)

namespace GuardConfig

variable {P : PlanarizedOnePlane G}

/-- The guarded boundary interface $J \subseteq V \oplus P.C$ of a configuration: `walkVerts p`
in a $\mathbb{P}$-configuration or `D.verts` in a $\mathbb{C}$-configuration. -/
def interface {r_ref : V} : GuardConfig P r_ref → Set (V ⊕ P.C)
  | .path _ _ p _ _ => walkVerts p
  | .cycle _ _ _ _ _ D _ => D.verts

/-- Interface of a `.path` configuration is `walkVerts p`. -/
@[simp]
theorem interface_path {r_ref : V} (t₁ : Fin 3) (T₁ : TeamSpec G) {s t : V ⊕ P.C}
    (p : P.pGraph.Walk s t) (hp : p.IsPath) (hcfg : IsPathConfig P T₁ p r_ref) :
    (GuardConfig.path t₁ T₁ p hp hcfg).interface = walkVerts p :=
  rfl

/-- Interface of a `.cycle` configuration is `D.verts`. -/
@[simp]
theorem interface_cycle {r_ref : V} (t₁ t₂ : Fin 3) (hne : t₁ ≠ t₂) (T₁ T₂ : TeamSpec G)
    (D : CycleDecomp P) (hcfg : IsCycleConfig P T₁ T₂ D r_ref) :
    (GuardConfig.cycle t₁ t₂ hne T₁ T₂ D hcfg).interface = D.verts :=
  rfl

/-- Every guarding configuration has a nonempty interface. -/
theorem interface_nonempty {r_ref : V} (cfg : GuardConfig P r_ref) :
    cfg.interface.Nonempty := by
  cases cfg with
  | path _ _ p _ _ => exact walkVerts_nonempty p
  | cycle _ _ _ _ _ D _ => exact ⟨D.s₁, Or.inl D.p₁.start_mem_support⟩

/-- The reference robber vertex lies outside `cfg.interface`. -/
theorem hr_not {r_ref : V} (cfg : GuardConfig P r_ref) :
    .inl r_ref ∉ cfg.interface := by
  cases cfg with
  | path _ _ _ _ hcfg => exact hcfg.hr_not
  | cycle _ _ _ _ _ _ hcfg => exact hcfg.hr_not

/-- Active team indices in `Fin 3`: `{t₁}` for `.path` and `{t₁, t₂}` for `.cycle`. -/
def activeTeams {r_ref : V} : GuardConfig P r_ref → Set (Fin 3)
  | .path t₁ _ _ _ _ => {t₁}
  | .cycle t₁ t₂ _ _ _ _ _ => {t₁, t₂}

/-- Active teams of a `.path` configuration. -/
@[simp]
theorem activeTeams_path {r_ref : V} (t₁ : Fin 3) (T₁ : TeamSpec G) {s t : V ⊕ P.C}
    (p : P.pGraph.Walk s t) (hp : p.IsPath) (hcfg : IsPathConfig P T₁ p r_ref) :
    (GuardConfig.path t₁ T₁ p hp hcfg).activeTeams = {t₁} :=
  rfl

/-- Active teams of a `.cycle` configuration. -/
@[simp]
theorem activeTeams_cycle {r_ref : V} (t₁ t₂ : Fin 3) (hne : t₁ ≠ t₂) (T₁ T₂ : TeamSpec G)
    (D : CycleDecomp P) (hcfg : IsCycleConfig P T₁ T₂ D r_ref) :
    (GuardConfig.cycle t₁ t₂ hne T₁ T₂ D hcfg).activeTeams = {t₁, t₂} :=
  rfl

/-- Set of active cop indices in `Fin 21` belonging to `cfg.activeTeams`. -/
def activeIndices {r_ref : V} (cfg : GuardConfig P r_ref) : Set (Fin 21) :=
  {i | teamOfIdx i ∈ cfg.activeTeams}

/-- Membership characterization for `GuardConfig.activeIndices`. -/
@[simp]
theorem mem_activeIndices_iff {r_ref : V} (cfg : GuardConfig P r_ref) {i : Fin 21} :
    i ∈ cfg.activeIndices ↔ teamOfIdx i ∈ cfg.activeTeams :=
  Iff.rfl

/-- Slots of a free team `t ∉ cfg.activeTeams` lie outside `cfg.activeIndices`. -/
theorem teamSlot_notMem_activeIndices {r_ref : V} {cfg : GuardConfig P r_ref} {t : Fin 3}
    (ht : t ∉ cfg.activeTeams) (j : Fin 7) :
    teamSlot t j ∉ cfg.activeIndices := by
  simpa only [mem_activeIndices_iff, teamOfIdx_teamSlot] using ht

/-- Synchronization predicate stating that all active team(s) of `cfg` are synced to `r_prev`
in the 21-cop configuration `c`. -/
def Synced {r_ref : V} : GuardConfig P r_ref → (Fin 21 → V) → V → Prop
  | .path t₁ T₁ _ _ _, c, r_prev => T₁.IsSyncedAt (teamSub c t₁) r_prev
  | .cycle t₁ t₂ _ T₁ T₂ _ _, c, r_prev =>
      T₁.IsSyncedAt (teamSub c t₁) r_prev ∧ T₂.IsSyncedAt (teamSub c t₂) r_prev

/-- `Synced` characterization for a `.path` configuration. -/
@[simp]
theorem synced_path {r_ref : V} (t₁ : Fin 3) (T₁ : TeamSpec G) {s t : V ⊕ P.C}
    (p : P.pGraph.Walk s t) (hp : p.IsPath) (hcfg : IsPathConfig P T₁ p r_ref)
    (c : Fin 21 → V) (r_prev : V) :
    (GuardConfig.path t₁ T₁ p hp hcfg).Synced c r_prev ↔
      T₁.IsSyncedAt (teamSub c t₁) r_prev :=
  Iff.rfl

/-- `Synced` characterization for a `.cycle` configuration. -/
@[simp]
theorem synced_cycle {r_ref : V} (t₁ t₂ : Fin 3) (hne : t₁ ≠ t₂) (T₁ T₂ : TeamSpec G)
    (D : CycleDecomp P) (hcfg : IsCycleConfig P T₁ T₂ D r_ref)
    (c : Fin 21 → V) (r_prev : V) :
    (GuardConfig.cycle t₁ t₂ hne T₁ T₂ D hcfg).Synced c r_prev ↔
      T₁.IsSyncedAt (teamSub c t₁) r_prev ∧ T₂.IsSyncedAt (teamSub c t₂) r_prev :=
  Iff.rfl

/-- Uniform trapping lemma for `GuardConfig`: any uncaptured robber move in `G` from `r_prev ∈ R`
remains in `R` and uses a robber-territory step. -/
theorem trapping {r_ref : V} (cfg : GuardConfig P r_ref) {c : Fin 21 → V} {r_prev r : V}
    (hr_prev : r_prev ∈ robberTerritoryVerts P cfg.interface r_ref)
    (hsync : cfg.Synced c r_prev) (hstep : r = r_prev ∨ G.Adj r_prev r)
    (hnocap : ¬ CapturesImmediately G c r) :
    r ∈ robberTerritoryVerts P cfg.interface r_ref ∧
      (r = r_prev ∨ (robberTerritory P cfg.interface r_ref).Adj r_prev r) := by
  cases cfg with
  | path t₁ T₁ p _ hcfg =>
    exact hcfg.trapping hr_prev hsync hstep fun hcap ↦ hnocap (capturesImmediately_of_teamSub hcap)
  | cycle t₁ t₂ _ T₁ T₂ D hcfg =>
    exact hcfg.trapping hr_prev hsync.1 hsync.2 hstep hnocap

/-- Single-round advancement of `cfg`'s active team(s) to the new robber vertex `r`, leaving all
inactive cops stationary at `c i`. -/
noncomputable def nextPos {r_ref : V} : GuardConfig P r_ref → (Fin 21 → V) → V → Fin 21 → V
  | .path t₁ T₁ _ _ _, c, r => fun i ↦
      if teamOfIdx i = t₁ then T₁.nextPos (teamSub c t₁) r (slotOfIdx i) else c i
  | .cycle t₁ t₂ _ T₁ T₂ _ _, c, r => fun i ↦
      if teamOfIdx i = t₁ then T₁.nextPos (teamSub c t₁) r (slotOfIdx i)
      else if teamOfIdx i = t₂ then T₂.nextPos (teamSub c t₂) r (slotOfIdx i)
      else c i

/-- Advancing `cfg`'s active team(s) via `GuardConfig.nextPos` is a legal cop move on all 21
cops. -/
theorem nextPos_legal {r_ref : V} (cfg : GuardConfig P r_ref) {c : Fin 21 → V} {r_prev r : V}
    (hsync : cfg.Synced c r_prev)
    (hr_prev : r_prev ∈ robberTerritoryVerts P cfg.interface r_ref)
    (hr : r ∈ robberTerritoryVerts P cfg.interface r_ref)
    (hstep : r = r_prev ∨ (robberTerritory P cfg.interface r_ref).Adj r_prev r) :
    ∀ i : Fin 21, cfg.nextPos c r i = c i ∨ G.Adj (c i) (cfg.nextPos c r i) := by
  intro i
  cases cfg with
  | path t₁ T₁ p _ hcfg =>
    simp only [nextPos]
    by_cases h1 : teamOfIdx i = t₁
    · simp only [h1, ↓reduceIte]
      have hci : teamSub c t₁ (slotOfIdx i) = c i := by
        simp only [teamSub_apply, ← h1, teamSlot_teamOfIdx_slotOfIdx]
      simpa only [hci] using T₁.nextPos_legal hcfg.valid hsync hr_prev hr hstep (slotOfIdx i)
    · simp [h1]
  | cycle t₁ t₂ _ T₁ T₂ D hcfg =>
    simp only [nextPos]
    by_cases h1 : teamOfIdx i = t₁
    · simp only [h1, ↓reduceIte]
      have hci : teamSub c t₁ (slotOfIdx i) = c i := by
        simp only [teamSub_apply, ← h1, teamSlot_teamOfIdx_slotOfIdx]
      simpa only [hci] using T₁.nextPos_legal hcfg.valid₁ hsync.1 hr_prev hr hstep (slotOfIdx i)
    · simp only [h1, ↓reduceIte]
      by_cases h2 : teamOfIdx i = t₂
      · simp only [h2, ↓reduceIte]
        have hci : teamSub c t₂ (slotOfIdx i) = c i := by
          simp only [teamSub_apply, ← h2, teamSlot_teamOfIdx_slotOfIdx]
        simpa only [hci] using T₂.nextPos_legal hcfg.valid₂ hsync.2 hr_prev hr hstep (slotOfIdx i)
      · simp [h2]

/-- Any configuration `c'` agreeing with `cfg.nextPos c r` on `cfg.activeIndices` is synced with
`cfg` at `r` whenever `c` does not immediately capture `r`. -/
theorem nextPos_synced {r_ref : V} (cfg : GuardConfig P r_ref) {c c' : Fin 21 → V} {r_prev r : V}
    (hsync : cfg.Synced c r_prev)
    (hr_prev : r_prev ∈ robberTerritoryVerts P cfg.interface r_ref)
    (hr : r ∈ robberTerritoryVerts P cfg.interface r_ref)
    (hstep : r = r_prev ∨ (robberTerritory P cfg.interface r_ref).Adj r_prev r)
    (hnocap : ¬ CapturesImmediately G c r)
    (hagree : ∀ i ∈ cfg.activeIndices, c' i = cfg.nextPos c r i) :
    cfg.Synced c' r := by
  cases cfg with
  | path t₁ T₁ p _ hcfg =>
    have hsub : teamSub c' t₁ = T₁.nextPos (teamSub c t₁) r := by
      funext j
      have hmem : teamSlot t₁ j ∈
          (GuardConfig.path t₁ T₁ p ‹_› hcfg).activeIndices := by
        simp
      rw [teamSub_apply, hagree _ hmem]
      simp [nextPos]
    rw [synced_path, hsub]
    exact T₁.nextPos_isSyncedAt hcfg.valid hsync hr_prev hr hstep
      fun hcap ↦ hnocap (capturesImmediately_of_teamSub hcap)
  | cycle t₁ t₂ hne T₁ T₂ D hcfg =>
    have hsub₁ : teamSub c' t₁ = T₁.nextPos (teamSub c t₁) r := by
      funext j
      have hmem : teamSlot t₁ j ∈
          (GuardConfig.cycle t₁ t₂ hne T₁ T₂ D hcfg).activeIndices := by
        simp
      rw [teamSub_apply, hagree _ hmem]
      simp [nextPos]
    have hsub₂ : teamSub c' t₂ = T₂.nextPos (teamSub c t₂) r := by
      funext j
      have hmem : teamSlot t₂ j ∈
          (GuardConfig.cycle t₁ t₂ hne T₁ T₂ D hcfg).activeIndices := by
        simp
      rw [teamSub_apply, hagree _ hmem]
      simp [nextPos, hne.symm]
    rw [synced_cycle, hsub₁, hsub₂]
    exact ⟨T₁.nextPos_isSyncedAt hcfg.valid₁ hsync.1 hr_prev hr hstep
        fun hcap ↦ hnocap (capturesImmediately_of_teamSub hcap),
      T₂.nextPos_isSyncedAt hcfg.valid₂ hsync.2 hr_prev hr hstep
        fun hcap ↦ hnocap (capturesImmediately_of_teamSub hcap)⟩

/-- Rebase a `GuardConfig` to a new reference vertex `r_ref'` in the same robber territory. -/
def change_ref {r_ref r_ref' : V} :
    (cfg : GuardConfig P r_ref) → r_ref' ∈ robberTerritoryVerts P cfg.interface r_ref →
    GuardConfig P r_ref'
  | .path t₁ T₁ p hp hcfg, hr' => .path t₁ T₁ p hp (hcfg.change_ref hr')
  | .cycle t₁ t₂ hne T₁ T₂ D hcfg, hr' => .cycle t₁ t₂ hne T₁ T₂ D (hcfg.change_ref hr')

end GuardConfig

/-- Full induction state (Invariants I1–I4): cumulative guarded vertex set `L`, reference robber
vertex `r_ref ∉ L`, active guarding configuration `cfg`, and interface shielding `I2–I3`. -/
structure IterationState {V : Type u} {G : SimpleGraph V} (P : PlanarizedOnePlane G) where
  /-- Cumulative set of guarded vertices `L ⊆ V ⊕ P.C`. -/
  L : Set (V ⊕ P.C)
  /-- Reference robber vertex outside `L` identifying the current robber territory. -/
  r_ref : V
  /-- Active $\mathbb{P}$- or $\mathbb{C}$-configuration guarding the interface `cfg.interface`. -/
  cfg : GuardConfig P r_ref
  /-- Invariant I2: the active interface is contained in `L`. -/
  hJ_sub : cfg.interface ⊆ L
  /-- Reference robber vertex lies outside `L`. -/
  hr_not : .inl r_ref ∉ L
  /-- Invariant I3 (territory equality): `L` and `cfg.interface` determine the same robber
  territory vertices. -/
  hI3_eq : robberTerritoryVerts P L r_ref = robberTerritoryVerts P cfg.interface r_ref
  /-- Invariant I3 (interface shielding): no vertex of `L \ cfg.interface` has a neighbor in the
  robber territory of `L`. -/
  hI3_no : ∀ x ∈ L \ cfg.interface, ¬ HasNeighborInRobber P L r_ref x

namespace IterationState

variable {P : PlanarizedOnePlane G}

/-- Vertex set of the current robber territory `robberTerritoryVerts P st.cfg.interface st.r_ref`
(equal to `robberTerritoryVerts P st.L st.r_ref` by `st.hI3_eq`). -/
def robberVerts (st : IterationState P) : Set V :=
  robberTerritoryVerts P st.cfg.interface st.r_ref

/-- Definitional unfolding lemma for `IterationState.robberVerts`. -/
theorem robberVerts_def (st : IterationState P) :
    st.robberVerts = robberTerritoryVerts P st.cfg.interface st.r_ref :=
  rfl

/-- `st.robberVerts` equals the robber territory vertex set defined by `st.L`. -/
theorem robberVerts_eq_L (st : IterationState P) :
    st.robberVerts = robberTerritoryVerts P st.L st.r_ref :=
  st.hI3_eq.symm

/-- Current robber territory graph `robberTerritory P st.cfg.interface st.r_ref`. -/
def robberGraph (st : IterationState P) : SimpleGraph V :=
  robberTerritory P st.cfg.interface st.r_ref

/-- Definitional unfolding lemma for `IterationState.robberGraph`. -/
theorem robberGraph_def (st : IterationState P) :
    st.robberGraph = robberTerritory P st.cfg.interface st.r_ref :=
  rfl

/-- `st.robberGraph` equals the robber territory graph defined by `st.L`. -/
theorem robberGraph_eq_L (st : IterationState P) :
    st.robberGraph = robberTerritory P st.L st.r_ref :=
  (robberTerritory_eq_of_no_extra_neighbor P st.hJ_sub st.hr_not st.hI3_no).symm

/-- Single-step robber adjacency relation inside the current robber territory. -/
def robberStep (st : IterationState P) : V → V → Prop :=
  (robberTerritory P st.cfg.interface st.r_ref).Adj

/-- Definitional unfolding lemma for `IterationState.robberStep`. -/
theorem robberStep_def (st : IterationState P) :
    st.robberStep = (robberTerritory P st.cfg.interface st.r_ref).Adj :=
  rfl

/-- `st.robberStep` equals adjacency in `robberTerritory P st.L st.r_ref`. -/
theorem robberStep_eq_L (st : IterationState P) :
    st.robberStep = (robberTerritory P st.L st.r_ref).Adj := by
  rw [robberStep_def, ← robberGraph_def, robberGraph_eq_L]

/-- Every robber-territory step is an edge of `G`. -/
theorem robberStep_le (st : IterationState P) {a b : V} (h : st.robberStep a b) : G.Adj a b :=
  robberTerritory_le P st.cfg.interface st.r_ref h

/-- Active game invariant for `IterationState`: the robber's current position `r` was reached in
at most one robber-territory step from a vertex `r_prev ∈ st.robberVerts` to which all active
team(s) of `st.cfg` are synchronized. -/
def Active (st : IterationState P) (c : Fin 21 → V) (r : V) : Prop :=
  ∃ r_prev ∈ st.robberVerts, (r = r_prev ∨ st.robberStep r_prev r) ∧ st.cfg.Synced c r_prev

/-- Definitional unfolding lemma for `IterationState.Active`. -/
theorem active_def (st : IterationState P) (c : Fin 21 → V) (r : V) :
    st.Active c r =
      ∃ r_prev ∈ st.robberVerts, (r = r_prev ∨ st.robberStep r_prev r) ∧ st.cfg.Synced c r_prev :=
  rfl

/-- Single-round invariant maintenance for `st.Active`: either `c` immediately captures `r`, or
`r ∈ st.robberVerts` and advancing `st.cfg.activeIndices` via `st.cfg.nextPos c r` maintains
`st.Active` (and confines uncaptured robber moves to `st.robberStep`). -/
theorem active_step (st : IterationState P) (c : Fin 21 → V) (r : V) (hact : st.Active c r) :
    CapturesImmediately G c r ∨
      (r ∈ st.robberVerts ∧ ∃ c_act : Fin 21 → V,
        (∀ i ∈ st.cfg.activeIndices, c_act i = c i ∨ G.Adj (c i) (c_act i)) ∧
        ∀ (c' : Fin 21 → V), G.toDigraph.IsLegalCopMove c c' →
          (∀ i ∈ st.cfg.activeIndices, c' i = c_act i) →
          ∀ r' : V, G.toDigraph.RobberReachable 1 (Set.range c') r r' →
            CapturesImmediately G c' r' ∨ (st.Active c' r' ∧ (r' = r ∨ st.robberStep r r'))) := by
  by_cases hcap : CapturesImmediately G c r
  · exact .inl hcap
  · obtain ⟨r_prev, hr_prev, hstep, hsync⟩ := hact
    have hr : r ∈ st.robberVerts := by
      rcases hstep with rfl | hst
      · exact hr_prev
      · exact ((robberTerritory_adj_iff P st.cfg.interface).mp hst).2.1
    refine .inr ⟨hr, st.cfg.nextPos c r,
      fun i _ ↦ st.cfg.nextPos_legal hsync hr_prev hr hstep i,
      fun c' _ hagree r' hr' ↦ ?_⟩
    by_cases hcap' : CapturesImmediately G c' r'
    · exact .inl hcap'
    · have hsync' : st.cfg.Synced c' r :=
        st.cfg.nextPos_synced hsync hr_prev hr hstep hcap hagree
      have hstep_G : r' = r ∨ G.Adj r r' := (robberReachable_one_iff.mp hr').2.2
      obtain ⟨_, hstep'⟩ := st.cfg.trapping hr hsync' hstep_G hcap'
      exact .inr ⟨⟨r, hr, hstep', hsync'⟩, hstep'⟩

/-- **Master 1-step-aligned free-team synchronization combinator**: starting from `st.Active c₀ r₀`,
synchronize a free team `t_new ∉ st.cfg.activeTeams` onto a new valid team specification `T_new`,
then execute one alignment round advancing both `st.cfg`'s active team(s) and `t_new` together so
that the continuation `hwin` receives `(c', r_prev', r')` with both `st.cfg.Synced c' r_prev'` and
`T_new.IsSyncedAt (teamSub c' t_new) r_prev'` aligned at the exact same `r_prev'`. -/
theorem sync_free_team (hconn : G.Connected) (st : IterationState P)
    (t_new : Fin 3) (ht_free : t_new ∉ st.cfg.activeTeams)
    (T_new : TeamSpec G) (hval_new : T_new.ValidOnStep st.robberVerts st.robberStep)
    {c₀ : Fin 21 → V} {r₀ : V} (hact₀ : st.Active c₀ r₀)
    (hwin : ∀ (c' : Fin 21 → V) (r_prev' r' : V),
      r_prev' ∈ st.robberVerts →
      r' ∈ st.robberVerts →
      (r' = r_prev' ∨ st.robberStep r_prev' r') →
      ¬ CapturesImmediately G c' r' →
      st.cfg.Synced c' r_prev' →
      T_new.IsSyncedAt (teamSub c' t_new) r_prev' →
      G.toDigraph.CopCapturesFrom 1 c' r') :
    G.toDigraph.CopCapturesFrom 1 c₀ r₀ := by
  let target : Fin 21 → CopTarget G := fun i ↦
    if teamOfIdx i = t_new then T_new.target (slotOfIdx i) else .free
  have hvalid : ∀ i ∉ st.cfg.activeIndices,
      (target i).ValidOnStep st.robberVerts st.robberStep := by
    intro i _
    simp only [target]
    by_cases h : teamOfIdx i = t_new
    · simp only [h, ↓reduceIte]
      exact hval_new (slotOfIdx i)
    · simp only [h, ↓reduceIte, CopTarget.validOnStep_free]
  refine copCapturesFrom_sync_team_step hconn st.cfg.activeIndices st.robberVerts st.robberStep
    st.Active st.active_step target hvalid hact₀ ?_
  intro c₁ r_prev₁ r₁ hact₁ hr_prev₁ hstep₁ _ _ hsync_all hwin_b hprim_b hstat_b
  by_cases hcap₁ : CapturesImmediately G c₁ r₁
  · exact copCapturesFrom_of_capturesImmediately hcap₁
  · have hr₁ : r₁ ∈ st.robberVerts := by
      rcases hstep₁ with rfl | hst
      · exact hr_prev₁
      · exact ((robberTerritory_adj_iff P st.cfg.interface).mp hst).2.1
    have hsync_new₁ : T_new.IsSyncedAt (teamSub c₁ t_new) r_prev₁ :=
      T_new.isSyncedAt_of_sync_team_step
        (fun j ↦ st.cfg.teamSlot_notMem_activeIndices ht_free j)
        (fun j ↦ by simp [target])
        hsync_all hwin_b hprim_b hstat_b
    obtain ⟨r_act₁, hr_act₁, hstep_act₁, hsync_cfg₁⟩ := hact₁
    let c₂ : Fin 21 → V := fun i ↦
      if teamOfIdx i = t_new then T_new.nextPos (teamSub c₁ t_new) r₁ (slotOfIdx i)
      else st.cfg.nextPos c₁ r₁ i
    have hmove : G.toDigraph.IsLegalCopMove c₁ c₂ := fun i ↦ by
      simp only [c₂]
      by_cases h : teamOfIdx i = t_new
      · simp only [h, ↓reduceIte]
        have hci : teamSub c₁ t_new (slotOfIdx i) = c₁ i := by
          simp only [teamSub_apply, ← h, teamSlot_teamOfIdx_slotOfIdx]
        have hleg := T_new.nextPos_legal hval_new hsync_new₁ hr_prev₁ hr₁ hstep₁ (slotOfIdx i)
        rw [hci] at hleg
        exact hleg
      · simp only [h, ↓reduceIte]
        exact st.cfg.nextPos_legal hsync_cfg₁ hr_act₁ hr₁ hstep_act₁ i
    have hagree_cfg : ∀ i ∈ st.cfg.activeIndices, c₂ i = st.cfg.nextPos c₁ r₁ i := fun i hi ↦ by
      have hne : teamOfIdx i ≠ t_new := fun heq ↦ ht_free (heq ▸ hi)
      simp only [c₂, hne, ↓reduceIte]
    have hsync_cfg₂ : st.cfg.Synced c₂ r₁ :=
      st.cfg.nextPos_synced hsync_cfg₁ hr_act₁ hr₁ hstep_act₁ hcap₁ hagree_cfg
    have hsub_new₂ : teamSub c₂ t_new = T_new.nextPos (teamSub c₁ t_new) r₁ := by
      funext j
      simp [c₂]
    have hsync_new₂ : T_new.IsSyncedAt (teamSub c₂ t_new) r₁ := by
      rw [hsub_new₂]
      exact T_new.nextPos_isSyncedAt hval_new hsync_new₁ hr_prev₁ hr₁ hstep₁
        fun hcap ↦ hcap₁ (capturesImmediately_of_teamSub hcap)
    refine .step c₂ hmove fun r₂ hr₂ ↦ ?_
    by_cases hcap₂ : CapturesImmediately G c₂ r₂
    · exact copCapturesFrom_of_capturesImmediately hcap₂
    · have hstep_G₂ : r₂ = r₁ ∨ G.Adj r₁ r₂ := (robberReachable_one_iff.mp hr₂).2.2
      obtain ⟨hr₂_mem, hstep₂⟩ := st.cfg.trapping hr₁ hsync_cfg₂ hstep_G₂ hcap₂
      exact hwin c₂ r₁ r₂ hr₁ hr₂_mem hstep₂ hcap₂ hsync_cfg₂ hsync_new₂

end IterationState

end Configurations

/-! ### 4. Base Iteration ($\eta = 1$) -/

section BaseIteration

variable {V : Type u}

/-- **Base iteration ($\eta = 1$)**: starting with all 21 cops at `v₀` and the robber at `r₀` in a
connected graph `G`, either `r₀` is captured immediately or the singleton interface `{.inl v₀}`
guarded by team `0` forms an active `IterationState P`, reducing capture to the inductive
continuation `hcont`. -/
theorem base_iteration_captures {G : SimpleGraph V} (hconn : G.Connected)
    (P : PlanarizedOnePlane G) (v₀ r₀ : V)
    (hcont : ∀ (st : IterationState P) (c : Fin 21 → V) (r : V),
      st.Active c r → G.toDigraph.CopCapturesFrom 1 c r) :
    G.toDigraph.CopCapturesFrom 1 (fun _ : Fin 21 ↦ v₀) r₀ := by
  let c₀ : Fin 21 → V := fun _ ↦ v₀
  by_cases hcap : CapturesImmediately G c₀ r₀
  · exact copCapturesFrom_of_capturesImmediately hcap
  · have hr₀_ne : r₀ ≠ v₀ := fun heq ↦ hcap ⟨0, .inl heq⟩
    have hr₀_nadj : ¬ G.Adj v₀ r₀ := fun hadj ↦ hcap ⟨0, .inr hadj⟩
    let pG : G.Walk v₀ v₀ := .nil
    have hpG : IsShortestPath G pG := ⟨SimpleGraph.Walk.IsPath.nil, fun _ ↦ Nat.zero_le _⟩
    let T₀ : TeamSpec G :=
      { H := G
        hle := le_rfl
        u := v₀
        v := v₀
        p := pG
        hp := hpG
        aux5 := .free
        aux6 := .free }
    let pP : P.pGraph.Walk (.inl v₀) (.inl v₀) := .nil
    have hpP : pP.IsPath := SimpleGraph.Walk.IsPath.nil
    have hret : ∀ r : V, retractVert G pG r = v₀ := fun r ↦ by
      simp [retractVert_def, retractIdx_def, pG]
    have hwin_pos : ∀ (r : V) (slot : Fin 5),
        pathWindowPos pG (retractIdx G pG r) slot = v₀ := fun r slot ↦ by
      simp [pathWindowPos_def, pG]
    have hcfg : IsPathConfig P T₀ pP r₀ := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hr_mem
        simp only [mem_walkVerts_iff, pP, SimpleGraph.Walk.support_nil, List.mem_singleton,
          Sum.inl.injEq] at hr_mem
        exact hr₀_ne hr_mem
      · rw [TeamSpec.validOnStep_iff]
        exact ⟨⟨fun r _ ↦ hconn v₀ r, fun _ _ _ _ h ↦ robberTerritory_le P _ _ h⟩,
          trivial, trivial⟩
      · intro r_prev _ r _ hr_mem
        simp only [mem_walkVerts_iff, pP, SimpleGraph.Walk.support_nil, List.mem_singleton,
          Sum.inl.injEq] at hr_mem
        exact .inl (hr_mem.trans (hret r_prev).symm)
      · rintro _ _ _ _ _ _ ⟨d, hd, _⟩
        simp only [mem_walkVerts_iff, pP, SimpleGraph.Walk.support_nil, List.mem_singleton] at hd
        cases hd
    have hsync : T₀.IsSyncedAt (teamSub c₀ 0) r₀ := by
      refine ⟨fun j ↦ ?_, ?_, ?_, trivial, trivial⟩
      · by_cases hj : j.1 < 5
        · have hj_eq : j = ⟨j.1, by omega⟩ := rfl
          simp only [T₀, TeamSpec.target, hj, ↓reduceDIte, CopTarget.isSynced_windowOnPath,
            teamSub_apply, c₀]
          exact (hwin_pos r₀ ⟨j.1, hj⟩).symm
        · by_cases hj5 : j.1 = 5 <;> simp [T₀, TeamSpec.target, hj, hj5]
      · simp only [T₀, pG, SimpleGraph.Walk.support_nil, List.mem_singleton]
        exact hr₀_ne
      · intro z hz hadj
        simp only [T₀, pG, SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
        exact hr₀_nadj (hz ▸ hadj.symm)
    let st : IterationState P :=
      { L := walkVerts pP
        r_ref := r₀
        cfg := .path 0 T₀ pP hpP hcfg
        hJ_sub := Subset.rfl
        hr_not := hcfg.hr_not
        hI3_eq := rfl
        hI3_no := fun _ hx ↦ (hx.2 hx.1).elim }
    exact hcont st c₀ r₀ ⟨r₀, mem_robberTerritoryVerts_self P _ r₀, .inl rfl, hsync⟩

end BaseIteration

end Papers.arxiv_2409_16279

end
