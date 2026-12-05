module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bilò, Luciano Gualà, Stefano Leucci,
   Guido Proietti, Alessandro Straziota, "Temporal queries for dynamic temporal forests",
   arXiv:2409.18750, https://arxiv.org/abs/2409.18750. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_18750.ActiveTopTree
public import Papers.arxiv_2409_18750.LatencyUpdates

/-!
# Dynamic Latency Temporal Forest State and Single-Copy Queries (Section 4)

This module defines the dynamic latency-temporal-forest state (`DynamicLatencyForestState`),
its single-copy lower specification `(auxF, dictD, dictB, dictH)` (`main.tex:539-544`), and
verified `CostHoare` programs for upward EA (`O(log M)`), upward LD (`O(log L · log M)` via
`O(1)` BST cursor descent), and Phase-3 `FixParent` linking with head-dictionary maintenance
(`O(log M)` per node).

## Main definitions

* `DynamicLatencyForestState`: dynamic latency temporal forest with edge nonemptiness (`|E| ≤ M`).
* `latCopyLowerSpec`, `latCopyCharge`, `latCopySpace`, `latCopyImpl`, `latCopyInv`,
  `latCopySubforestInv`: single-copy auxiliary forest + `(D_v, ℬ_v, ℋ_v)` dictionaries.
* `latCopyUpwardEA`, `latCopyUpwardLD`: single-copy upward EA (`O(log M)`) and upward LD
  (`O(log L · log M)`) query clients.
* `latCopyLinkFromDict`, `latCopyLinkList`: Phase-3 `FixParent` link + `ℋ_v` update clients.

## Main results

* `latCopyUpwardEA_spec`: `O(log M)` correctness via `lat_lemma_correctness_ea_query`.
* `latCopyUpwardLD_spec`: `O(log L · log M)` correctness via `avlCursorDescent_eq_or` and
  `latLD_upward_eq_max_EA_le`.
* `latCopyLinkFromDict_spec`, `latCopyLinkList_spec`: `O(log M)` per-node Phase-3 verification.
-/

public section

namespace Papers.arxiv_2409_18750

open Cslib.DataStructure Cslib.DataStructure.AVLTree

/-! ### Dynamic Latency Temporal Forest Abstract State (`main.tex:489-505`) -/

/-- A dynamic temporal forest with nonnegative edge latencies maintaining edge nonemptiness
(`|λ(e)| ≥ 1` on every forest edge), ensuring `|E(F)| ≤ M`. -/
@[ext]
structure DynamicLatencyForestState (V : Type) [DecidableEq V] where
  /-- Underlying rooted latency temporal forest. -/
  F : LatencyTemporalForest V
  /-- Every existing forest edge carries at least one `(ℓ, α)` label. -/
  edges_nonempty : ∀ v p, F.forest.parent v = some p → (F.labels v).Nonempty

namespace DynamicLatencyForestState

variable {V : Type} [DecidableEq V]

/-- Empty dynamic latency temporal forest. -/
@[expose] def empty : DynamicLatencyForestState V where
  F :=
    { forest :=
        { verts := ∅
          parent := fun _ => none
          parent_of_notMem := fun _ _ => rfl
          parent_mem := fun h => by cases h
          acyclic := WellFounded.intro fun _ => Acc.intro _ fun _ h => by cases h }
      labels := fun _ => ∅
      labels_empty_of_root := fun _ _ => rfl
      labels_valid := fun _ _ h => by simp at h }
  edges_nonempty _ _ h := by cases h

@[simp] theorem empty_F_forest_verts : (empty (V := V)).F.forest.verts = ∅ := rfl

@[simp] theorem empty_F_forest_parent (v : V) : (empty (V := V)).F.forest.parent v = none := rfl

@[simp] theorem empty_F_labels (v : V) : (empty (V := V)).F.labels v = ∅ := rfl

/-- Total number of labels `M`. -/
abbrev totalLabels (S : DynamicLatencyForestState V) : ℕ := S.F.totalLabels

theorem totalLabels_eq (S : DynamicLatencyForestState V) :
    S.totalLabels = S.F.totalLabels := rfl

/-- Maximum number of labels `L` on any single edge. -/
abbrev maxEdgeLabels (S : DynamicLatencyForestState V) : ℕ := S.F.maxEdgeLabels

theorem maxEdgeLabels_eq (S : DynamicLatencyForestState V) :
    S.maxEdgeLabels = S.F.maxEdgeLabels := rfl

theorem activeVerts_card_le_two_mul_totalLabels (S : DynamicLatencyForestState V) :
    (activeVerts S.F.forest).card ≤ 2 * S.totalLabels := by
  have h1 := activeVerts_card_le_two_mul_nonRoots S.F.forest
  have h2 : (nonRootVerts S.F.forest).card ≤ S.totalLabels := by
    unfold totalLabels
    rw [LatencyTemporalForest.totalLabels_eq]
    calc (nonRootVerts S.F.forest).card
        = (nonRootVerts S.F.forest).sum (fun _ => 1) := by simp
      _ ≤ (nonRootVerts S.F.forest).sum (fun v => (S.F.labels v).card) := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hne := ((mem_nonRootVerts_iff S.F.forest v).mp hv).2
          cases hp : S.F.forest.parent v with
          | none => exact (hne hp).elim
          | some p => exact Finset.card_pos.mpr (S.edges_nonempty v p hp)
      _ ≤ S.F.forest.verts.sum (fun v => (S.F.labels v).card) :=
          Finset.sum_le_sum_of_subset fun v hv =>
            ((mem_nonRootVerts_iff S.F.forest v).mp hv).1
  omega

/-- Negated dynamic latency forest `-S` (`(ℓ, α) ↦ (-α, -ℓ)`). -/
@[expose] def neg (S : DynamicLatencyForestState V) : DynamicLatencyForestState V where
  F := S.F.neg
  edges_nonempty v p hp := by
    obtain ⟨q, hq⟩ := S.edges_nonempty v p hp
    exact ⟨(-q.2, -q.1), Finset.mem_image.mpr ⟨q, hq, rfl⟩⟩

@[simp] theorem neg_F (S : DynamicLatencyForestState V) : S.neg.F = S.F.neg := rfl

private theorem negPair_inj : Function.Injective (fun p : ℤ × ℤ => (-p.2, -p.1)) := by
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have h1 : -b₁ = -b₂ := congrArg Prod.fst h
  have h2 : -a₁ = -a₂ := congrArg Prod.snd h
  exact Prod.ext (neg_injective h2) (neg_injective h1)

theorem totalLabels_neg (S : DynamicLatencyForestState V) : S.neg.totalLabels = S.totalLabels := by
  unfold totalLabels neg
  rw [LatencyTemporalForest.totalLabels_eq, LatencyTemporalForest.totalLabels_eq]
  refine Finset.sum_congr rfl fun v _ => Finset.card_image_of_injective _ negPair_inj

theorem maxEdgeLabels_neg (S : DynamicLatencyForestState V) :
    S.neg.maxEdgeLabels = S.maxEdgeLabels := by
  unfold maxEdgeLabels neg
  rw [LatencyTemporalForest.maxEdgeLabels_eq, LatencyTemporalForest.maxEdgeLabels_eq]
  refine Finset.sup_congr rfl fun v _ => Finset.card_image_of_injective _ negPair_inj

/-- Insert isolated singleton vertex `u`. -/
@[expose] def addSingleton (S : DynamicLatencyForestState V) (u : V) :
    DynamicLatencyForestState V where
  F :=
    { forest := S.F.forest.addSingleton u
      labels := S.F.labels
      labels_empty_of_root := fun v hv => by
        rw [RootedForest.parent_addSingleton] at hv
        exact S.F.labels_empty_of_root v hv
      labels_valid := S.F.labels_valid }
  edges_nonempty v p hp := by
    rw [RootedForest.parent_addSingleton] at hp
    exact S.edges_nonempty v p hp

@[simp] theorem addSingleton_F_forest (S : DynamicLatencyForestState V) (u : V) :
    (S.addSingleton u).F.forest = S.F.forest.addSingleton u := rfl

@[simp] theorem addSingleton_F_labels (S : DynamicLatencyForestState V) (u : V) :
    (S.addSingleton u).F.labels = S.F.labels := rfl

/-- Delete isolated singleton vertex `u` (no-op if invalid). -/
@[expose] noncomputable def delSingleton (S : DynamicLatencyForestState V) (u : V) :
    DynamicLatencyForestState V :=
  @dite _ (u ∈ S.F.forest.verts ∧ S.F.forest.parent u = none ∧
      ∀ x, S.F.forest.parent x ≠ some u) (Classical.propDecidable _)
    (fun h =>
      { F :=
          { forest := S.F.forest.delSingleton u h.2.2
            labels := S.F.labels
            labels_empty_of_root := fun v hv => by
              by_cases hvu : v = u
              · subst hvu; exact S.F.labels_empty_of_root v h.2.1
              · simp only [RootedForest.parent_delSingleton, hvu, ↓reduceIte] at hv
                exact S.F.labels_empty_of_root v hv
            labels_valid := S.F.labels_valid }
        edges_nonempty := fun v p hp => by
          by_cases hvu : v = u
          · simp [RootedForest.parent_delSingleton, hvu] at hp
          · simp only [RootedForest.parent_delSingleton, hvu, ↓reduceIte] at hp
            exact S.edges_nonempty v p hp })
    (fun _ => S)

/-- Insert latency label `(ℓ, α)` (`ℓ ≤ α`) onto existing edge `e_u`. -/
@[expose] def addLabel (S : DynamicLatencyForestState V) (u : V) (ℓ α : ℤ) :
    DynamicLatencyForestState V :=
  if h : S.F.forest.parent u ≠ none ∧ ℓ ≤ α then
    { F :=
        { forest := S.F.forest
          labels := fun x => if x = u then insert (ℓ, α) (S.F.labels u) else S.F.labels x
          labels_empty_of_root := fun x hx => by
            have hxu : x ≠ u := fun heq => h.1 (heq ▸ hx)
            simp [hxu, S.F.labels_empty_of_root x hx]
          labels_valid := fun x p hp => by
            by_cases hxu : x = u
            · subst hxu; simp only [↓reduceIte, Finset.mem_insert] at hp
              rcases hp with rfl | hp'
              · exact h.2
              · exact S.F.labels_valid x p hp'
            · simp only [hxu, ↓reduceIte] at hp; exact S.F.labels_valid x p hp }
      edges_nonempty := fun v p hp => by
        by_cases hvu : v = u
        · subst hvu; simp
        · simp [hvu, S.edges_nonempty v p hp] }
  else S

/-- Delete latency label `(ℓ, α)` from edge `e_u` when `|(S.F.labels u).erase (ℓ, α)| ≥ 1`. -/
@[expose] def delLabel (S : DynamicLatencyForestState V) (u : V) (ℓ α : ℤ) :
    DynamicLatencyForestState V :=
  if h : S.F.forest.parent u ≠ none ∧ ((S.F.labels u).erase (ℓ, α)).Nonempty then
    { F :=
        { forest := S.F.forest
          labels := fun x => if x = u then (S.F.labels u).erase (ℓ, α) else S.F.labels x
          labels_empty_of_root := fun x hx => by
            have hxu : x ≠ u := fun heq => h.1 (heq ▸ hx)
            simp [hxu, S.F.labels_empty_of_root x hx]
          labels_valid := fun x p hp => by
            by_cases hxu : x = u
            · subst hxu; simp only [↓reduceIte, Finset.mem_erase] at hp
              exact S.F.labels_valid x p hp.2
            · simp only [hxu, ↓reduceIte] at hp; exact S.F.labels_valid x p hp }
      edges_nonempty := fun v p hp => by
        by_cases hvu : v = u
        · subst hvu; simp [h.2]
        · simp [hvu, S.edges_nonempty v p hp] }
  else S

/-- Link root `u` to vertex `v` in a different tree with singleton label `{(ℓ, α)}` (`ℓ ≤ α`). -/
@[expose] noncomputable def link (S : DynamicLatencyForestState V) (u v : V) (ℓ α : ℤ) :
    DynamicLatencyForestState V :=
  if h : u ∈ S.F.forest.verts ∧ v ∈ S.F.forest.verts ∧ S.F.forest.parent u = none ∧
      S.F.forest.rootOf u ≠ S.F.forest.rootOf v ∧ ℓ ≤ α then
    { F :=
        { forest := S.F.forest.link u v h.1 h.2.1 h.2.2.1 h.2.2.2.1
          labels := fun x => if x = u then {(ℓ, α)} else S.F.labels x
          labels_empty_of_root := fun x hx => by
            rw [RootedForest.parent_link] at hx
            by_cases hxu : x = u
            · simp [hxu] at hx
            · simp only [hxu, ↓reduceIte] at hx ⊢; exact S.F.labels_empty_of_root x hx
          labels_valid := fun x p hp => by
            by_cases hxu : x = u
            · subst hxu
              simp only [↓reduceIte, Finset.mem_singleton] at hp; rw [hp]; exact h.2.2.2.2
            · simp only [hxu, ↓reduceIte] at hp; exact S.F.labels_valid x p hp }
      edges_nonempty := fun x p hp => by
        rw [RootedForest.parent_link] at hp
        by_cases hxu : x = u
        · subst hxu; simp
        · simp only [hxu, ↓reduceIte] at hp ⊢; exact S.edges_nonempty x p hp }
  else S

/-- Cut edge `e_u = (u, p(u))`, clearing its labels. -/
@[expose] def cut (S : DynamicLatencyForestState V) (u : V) : DynamicLatencyForestState V :=
  if _h : S.F.forest.parent u ≠ none then
    { F :=
        { forest := S.F.forest.cut u
          labels := fun x => if x = u then ∅ else S.F.labels x
          labels_empty_of_root := fun x hx => by
            rw [RootedForest.parent_cut] at hx
            by_cases hxu : x = u
            · simp [hxu]
            · simp only [hxu, ↓reduceIte] at hx ⊢; exact S.F.labels_empty_of_root x hx
          labels_valid := fun x p hp => by
            by_cases hxu : x = u
            · simp [hxu] at hp
            · simp only [hxu, ↓reduceIte] at hp; exact S.F.labels_valid x p hp }
      edges_nonempty := fun x p hp => by
        rw [RootedForest.parent_cut] at hp
        by_cases hxu : x = u
        · simp [hxu] at hp
        · simp only [hxu, ↓reduceIte] at hp ⊢; exact S.edges_nonempty x p hp }
  else S

theorem neg_addSingleton (S : DynamicLatencyForestState V) (u : V) :
    (S.addSingleton u).neg = S.neg.addSingleton u := by ext <;> rfl

private theorem lat_dite_true_eq {α : Sort*} {p : Prop} {inst : Decidable p}
    {t : p → α} {e : ¬p → α} (h : p) : (@dite α p inst t e) = t h := by
  split
  · rfl
  · rename_i hn; exact (hn h).elim

private theorem lat_dite_false_eq {α : Sort*} {p : Prop} {inst : Decidable p}
    {t : p → α} {e : ¬p → α} (h : ¬p) : (@dite α p inst t e) = e h := by
  split
  · rename_i hp; exact (h hp).elim
  · rfl

theorem delSingleton_F_forest_of_valid (S : DynamicLatencyForestState V) {u : V}
    (h : u ∈ S.F.forest.verts ∧ S.F.forest.parent u = none ∧
      ∀ x, S.F.forest.parent x ≠ some u) :
    (S.delSingleton u).F.forest = S.F.forest.delSingleton u h.2.2 := by
  unfold delSingleton; rw [lat_dite_true_eq h]

theorem delSingleton_F_labels_of_valid (S : DynamicLatencyForestState V) {u : V}
    (h : u ∈ S.F.forest.verts ∧ S.F.forest.parent u = none ∧
      ∀ x, S.F.forest.parent x ≠ some u) :
    (S.delSingleton u).F.labels = S.F.labels := by
  unfold delSingleton; rw [lat_dite_true_eq h]

theorem addLabel_F_forest_of_valid (S : DynamicLatencyForestState V) {u : V} {ℓ α : ℤ}
    (h : S.F.forest.parent u ≠ none ∧ ℓ ≤ α) : (S.addLabel u ℓ α).F.forest = S.F.forest := by
  unfold addLabel; rw [lat_dite_true_eq h]

theorem addLabel_F_labels_of_valid (S : DynamicLatencyForestState V) {u : V} {ℓ α : ℤ}
    (h : S.F.forest.parent u ≠ none ∧ ℓ ≤ α) (x : V) :
    (S.addLabel u ℓ α).F.labels x =
      if x = u then insert (ℓ, α) (S.F.labels u) else S.F.labels x := by
  unfold addLabel; rw [lat_dite_true_eq h]

theorem delLabel_F_forest_of_valid (S : DynamicLatencyForestState V) {u : V} {ℓ α : ℤ}
    (h : S.F.forest.parent u ≠ none ∧ ((S.F.labels u).erase (ℓ, α)).Nonempty) :
    (S.delLabel u ℓ α).F.forest = S.F.forest := by
  unfold delLabel; rw [lat_dite_true_eq h]

theorem delLabel_F_labels_of_valid (S : DynamicLatencyForestState V) {u : V} {ℓ α : ℤ}
    (h : S.F.forest.parent u ≠ none ∧ ((S.F.labels u).erase (ℓ, α)).Nonempty) (x : V) :
    (S.delLabel u ℓ α).F.labels x =
      if x = u then (S.F.labels u).erase (ℓ, α) else S.F.labels x := by
  unfold delLabel; rw [lat_dite_true_eq h]

theorem link_F_forest_of_valid (S : DynamicLatencyForestState V) {u v : V} {ℓ α : ℤ}
    (h : u ∈ S.F.forest.verts ∧ v ∈ S.F.forest.verts ∧ S.F.forest.parent u = none ∧
      S.F.forest.rootOf u ≠ S.F.forest.rootOf v ∧ ℓ ≤ α) :
    (S.link u v ℓ α).F.forest = S.F.forest.link u v h.1 h.2.1 h.2.2.1 h.2.2.2.1 := by
  unfold link; rw [lat_dite_true_eq h]

theorem link_F_labels_of_valid (S : DynamicLatencyForestState V) {u v : V} {ℓ α : ℤ}
    (h : u ∈ S.F.forest.verts ∧ v ∈ S.F.forest.verts ∧ S.F.forest.parent u = none ∧
      S.F.forest.rootOf u ≠ S.F.forest.rootOf v ∧ ℓ ≤ α) (x : V) :
    (S.link u v ℓ α).F.labels x = if x = u then {(ℓ, α)} else S.F.labels x := by
  unfold link; rw [lat_dite_true_eq h]

theorem cut_F_forest_of_ne (S : DynamicLatencyForestState V) {u : V}
    (h : S.F.forest.parent u ≠ none) : (S.cut u).F.forest = S.F.forest.cut u := by
  unfold cut; rw [lat_dite_true_eq h]

theorem cut_F_labels_of_ne (S : DynamicLatencyForestState V) {u : V}
    (h : S.F.forest.parent u ≠ none) (x : V) :
    (S.cut u).F.labels x = if x = u then ∅ else S.F.labels x := by
  unfold cut; rw [lat_dite_true_eq h]

theorem delSingleton_F_labels (S : DynamicLatencyForestState V) (u : V) :
    (S.delSingleton u).F.labels = S.F.labels := by
  unfold delSingleton
  by_cases h : u ∈ S.F.forest.verts ∧ S.F.forest.parent u = none ∧
      ∀ x, S.F.forest.parent x ≠ some u
  · rw [lat_dite_true_eq h]
  · rw [lat_dite_false_eq h]

theorem addLabel_eq_self_of_not_valid (S : DynamicLatencyForestState V) {u : V} {ℓ α : ℤ}
    (h : ¬(S.F.forest.parent u ≠ none ∧ ℓ ≤ α)) : S.addLabel u ℓ α = S := by
  unfold addLabel; rw [lat_dite_false_eq h]

theorem delLabel_eq_self_of_not_valid (S : DynamicLatencyForestState V) {u : V} {ℓ α : ℤ}
    (h : ¬(S.F.forest.parent u ≠ none ∧ ((S.F.labels u).erase (ℓ, α)).Nonempty)) :
    S.delLabel u ℓ α = S := by
  unfold delLabel; rw [lat_dite_false_eq h]

theorem link_eq_self_of_not_valid (S : DynamicLatencyForestState V) {u v : V} {ℓ α : ℤ}
    (h : ¬(u ∈ S.F.forest.verts ∧ v ∈ S.F.forest.verts ∧ S.F.forest.parent u = none ∧
      S.F.forest.rootOf u ≠ S.F.forest.rootOf v ∧ ℓ ≤ α)) :
    S.link u v ℓ α = S := by
  unfold link; rw [lat_dite_false_eq h]

theorem cut_eq_self_of_eq_none (S : DynamicLatencyForestState V) {u : V}
    (h : S.F.forest.parent u = none) : S.cut u = S := by
  unfold cut; rw [lat_dite_false_eq (not_not.mpr h)]

theorem neg_delSingleton (S : DynamicLatencyForestState V) (u : V) :
    (S.delSingleton u).neg = S.neg.delSingleton u := by
  unfold delSingleton neg
  by_cases h : u ∈ S.F.forest.verts ∧ S.F.forest.parent u = none ∧
      ∀ x, S.F.forest.parent x ≠ some u
  · have h' : u ∈ S.F.neg.forest.verts ∧ S.F.neg.forest.parent u = none ∧
        ∀ x, S.F.neg.forest.parent x ≠ some u := h
    rw [lat_dite_true_eq h, lat_dite_true_eq h']
    apply DynamicLatencyForestState.ext; apply LatencyTemporalForest.ext
    · apply RootedForest.ext
      · simp [RootedForest.verts_delSingleton]
      · simp
    · rfl
  · have h' : ¬(u ∈ S.F.neg.forest.verts ∧ S.F.neg.forest.parent u = none ∧
        ∀ x, S.F.neg.forest.parent x ≠ some u) := h
    rw [lat_dite_false_eq h, lat_dite_false_eq h']

theorem neg_addLabel (S : DynamicLatencyForestState V) (u : V) (ℓ α : ℤ) :
    (S.addLabel u ℓ α).neg = S.neg.addLabel u (-α) (-ℓ) := by
  unfold addLabel neg
  by_cases h : S.F.forest.parent u ≠ none ∧ ℓ ≤ α
  · have h' : S.F.neg.forest.parent u ≠ none ∧ -α ≤ -ℓ := ⟨h.1, by omega⟩
    rw [lat_dite_true_eq h, lat_dite_true_eq h']
    apply DynamicLatencyForestState.ext; apply LatencyTemporalForest.ext
    · rfl
    · funext v; simp only [LatencyTemporalForest.neg_labels]; by_cases hvu : v = u <;> simp [hvu]
  · have h' : ¬(S.F.neg.forest.parent u ≠ none ∧ -α ≤ -ℓ) := fun ⟨h1, h2⟩ => h ⟨h1, by omega⟩
    rw [lat_dite_false_eq h, lat_dite_false_eq h']

theorem neg_delLabel (S : DynamicLatencyForestState V) (u : V) (ℓ α : ℤ) :
    (S.delLabel u ℓ α).neg = S.neg.delLabel u (-α) (-ℓ) := by
  have himg : ((S.F.labels u).erase (ℓ, α)).image (fun p => (-p.2, -p.1)) =
      (S.F.neg.labels u).erase (-α, -ℓ) := by
    ext p; simp only [LatencyTemporalForest.neg_labels, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
      exact ⟨fun h => hq1 (negPair_inj h), q, hq2, rfl⟩
    · rintro ⟨hp, q, hq, rfl⟩
      exact ⟨q, ⟨fun h => hp (by rw [h]), hq⟩, rfl⟩
  have hne_iff : ((S.F.labels u).erase (ℓ, α)).Nonempty ↔
      ((S.F.neg.labels u).erase (-α, -ℓ)).Nonempty := by
    rw [← himg]; exact Finset.image_nonempty.symm
  unfold delLabel neg
  by_cases h : S.F.forest.parent u ≠ none ∧ ((S.F.labels u).erase (ℓ, α)).Nonempty
  · have h' : S.F.neg.forest.parent u ≠ none ∧ ((S.F.neg.labels u).erase (-α, -ℓ)).Nonempty :=
      ⟨h.1, hne_iff.mp h.2⟩
    rw [lat_dite_true_eq h, lat_dite_true_eq h']
    apply DynamicLatencyForestState.ext; apply LatencyTemporalForest.ext
    · rfl
    · funext v; simp only [LatencyTemporalForest.neg_labels]
      by_cases hvu : v = u
      · subst hvu; simp only [↓reduceIte]; exact himg
      · simp [hvu]
  · have h' : ¬(S.F.neg.forest.parent u ≠ none ∧ ((S.F.neg.labels u).erase (-α, -ℓ)).Nonempty) :=
      fun ⟨h1, h2⟩ => h ⟨h1, hne_iff.mpr h2⟩
    rw [lat_dite_false_eq h, lat_dite_false_eq h']

theorem neg_link (S : DynamicLatencyForestState V) (u v : V) (ℓ α : ℤ) :
    (S.link u v ℓ α).neg = S.neg.link u v (-α) (-ℓ) := by
  unfold link neg
  by_cases h : u ∈ S.F.forest.verts ∧ v ∈ S.F.forest.verts ∧ S.F.forest.parent u = none ∧
      S.F.forest.rootOf u ≠ S.F.forest.rootOf v ∧ ℓ ≤ α
  · have h' : u ∈ S.F.neg.forest.verts ∧ v ∈ S.F.neg.forest.verts ∧ S.F.neg.forest.parent u = none ∧
        S.F.neg.forest.rootOf u ≠ S.F.neg.forest.rootOf v ∧ -α ≤ -ℓ :=
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by omega⟩
    rw [lat_dite_true_eq h, lat_dite_true_eq h']
    apply DynamicLatencyForestState.ext; apply LatencyTemporalForest.ext
    · apply RootedForest.ext
      · simp [RootedForest.verts_link]
      · simp
    · funext x; simp only [LatencyTemporalForest.neg_labels]; by_cases hxu : x = u <;> simp [hxu]
  · have h' : ¬(u ∈ S.F.neg.forest.verts ∧ v ∈ S.F.neg.forest.verts ∧
        S.F.neg.forest.parent u = none ∧ S.F.neg.forest.rootOf u ≠ S.F.neg.forest.rootOf v ∧
        -α ≤ -ℓ) := fun ⟨h1, h2, h3, h4, h5⟩ => h ⟨h1, h2, h3, h4, by omega⟩
    rw [lat_dite_false_eq h, lat_dite_false_eq h']

theorem neg_cut (S : DynamicLatencyForestState V) (u : V) :
    (S.cut u).neg = S.neg.cut u := by
  unfold cut neg
  by_cases h : S.F.forest.parent u ≠ none
  · have h' : S.F.neg.forest.parent u ≠ none := h
    rw [lat_dite_true_eq h, lat_dite_true_eq h']
    apply DynamicLatencyForestState.ext; apply LatencyTemporalForest.ext
    · rfl
    · funext x; simp only [LatencyTemporalForest.neg_labels]; by_cases hxu : x = u <;> simp [hxu]
  · have h' : ¬S.F.neg.forest.parent u ≠ none := h
    rw [lat_dite_false_eq h, lat_dite_false_eq h']

end DynamicLatencyForestState

section LatencyBlockSize

variable {V : Type} [LinearOrder V]

/-- Maximum size `B_max = max_v |ℬ_v|` of any sibling block in `F`. -/
def DynamicLatencyForestState.maxBlockSize (S : DynamicLatencyForestState V) : ℕ :=
  S.F.forest.verts.sup fun v => (latAuxBlock S.F v).card

theorem DynamicLatencyForestState.card_latAuxBlock_le_maxBlockSize
    (S : DynamicLatencyForestState V) {v : V} (hv : v ∈ S.F.forest.verts) :
    (latAuxBlock S.F v).card ≤ S.maxBlockSize :=
  Finset.le_sup (f := fun x => (latAuxBlock S.F x).card) hv

theorem DynamicLatencyForestState.maxBlockSize_neg (S : DynamicLatencyForestState V) :
    S.neg.maxBlockSize = S.maxBlockSize := by
  unfold maxBlockSize neg
  refine Finset.sup_congr rfl fun v _ => ?_
  have himg : latAuxBlock S.F.neg v =
      (latAuxBlock S.F v).image
        (fun a : LatNode V => (⟨-a.departure, -a.arrival, a.vertex⟩ : LatNode V)) := by
    ext ⟨α, ℓ, x⟩
    simp only [mem_latAuxBlock_iff, LatencyTemporalForest.neg_forest,
      LatencyTemporalForest.neg_labels, Finset.mem_image]
    constructor
    · rintro ⟨hp, ⟨⟨ℓ₀, α₀⟩, hq, heq⟩⟩
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      exact ⟨⟨α₀, ℓ₀, x⟩, ⟨hp, hq⟩, LatNode.ext h2 h1 rfl⟩
    · rintro ⟨⟨α₀, ℓ₀, y⟩, ⟨hp, hq⟩, h⟩
      cases h
      exact ⟨hp, ⟨(ℓ₀, α₀), hq, rfl⟩⟩
  rw [himg]
  exact Finset.card_image_of_injective _ fun ⟨a₁, l₁, x₁⟩ ⟨a₂, l₂, x₂⟩ h => by
    have h1 := neg_injective (congrArg LatNode.arrival h)
    have h2 := neg_injective (congrArg LatNode.departure h)
    have h3 := congrArg LatNode.vertex h
    exact LatNode.ext h2 h1 h3

end LatencyBlockSize

/-! ### Single-Copy Latency Forest Lower Spec & Invariant (`main.tex:539-544`) -/

section LatencyCopy

/-- Single-copy lower spec for a latency temporal forest:
`(auxF : dwfSpec (LatNode V)) × (dictD : latDictSpec V) × (dictB : ℬ_v) × (dictH : ℋ_v)`. -/
noncomputable abbrev latCopyLowerSpec (V : Type) [LinearOrder V] :
    StateTransitionSpec.{0, 0, 0} :=
  product (dwfSpec (LatNode V))
    (product (latDictSpec V)
      (product (avlDictSpec V (LatNode V)) (avlDictSpec V (LatNode V))))

/-- Lower charge for a single latency-forest copy. -/
@[expose] noncomputable def latCopyCharge (V : Type) [LinearOrder V] :
    (latCopyLowerSpec V).State → (latCopyLowerSpec V).Op → ℕ :=
  productCharge (dwfCharge (K := LatNode V))
    (productCharge (latDictCharge (I := V))
      (productCharge (avlDictCharge (I := V) (K := LatNode V))
        (avlDictCharge (I := V) (K := LatNode V))))

/-- Linear space measure for a single latency-forest copy (`≤ 5 * M`). -/
@[expose] def latCopySpace (V : Type) [LinearOrder V]
    (e : (latCopyLowerSpec V).State) : ℕ :=
  dwfSpace e.1 + e.2.1.totalNodes + e.2.2.1.totalNodes + e.2.2.2.totalNodes

/-- Concrete lower implementation for a single latency-forest copy. -/
noncomputable def latCopyImpl (V : Type) [LinearOrder V] :=
  productImpl (dwfSemanticImpl (LatNode V))
    (productImpl (latDictImpl V)
      (productImpl (avlDictImpl V (LatNode V)) (avlDictImpl V (LatNode V))))

theorem latCopyImpl_rep_eq (V : Type) [LinearOrder V]
    {e c : (latCopyLowerSpec V).State} (hr : (latCopyImpl V).rep e c) : e = c := by
  unfold latCopyImpl at hr
  rw [productImpl_rep_iff, productImpl_rep_iff, productImpl_rep_iff,
    dwfSemanticImpl_rep_iff, latDictImpl_rep_iff, avlDictImpl_rep_iff, avlDictImpl_rep_iff] at hr
  exact Prod.ext hr.1 (Prod.ext hr.2.1 (Prod.ext hr.2.2.1 hr.2.2.2))

theorem latCopyImpl_bound (V : Type) [LinearOrder V] :
    Bound (latCopyImpl V) id (latCopyCharge V) :=
  productBound (dwfSemanticImpl_bound (LatNode V))
    (productBound (latDict_nodeVisitBound V)
      (productBound (avlDict_nodeVisitBound V (LatNode V))
        (avlDict_nodeVisitBound V (LatNode V))))

variable {V : Type} [LinearOrder V]

/-- Single-copy invariant coupling `(auxF, dictD, dictB, dictH)` to `F`. -/
@[expose] def latCopyInv (F : LatencyTemporalForest V) (e : (latCopyLowerSpec V).State) : Prop :=
  e.1 = WeightedRootedForest.ofLatAuxForest F ∧
  (∀ v, e.2.1.setAt v = F.labels v) ∧
  (∀ v, e.2.2.1.setAt v = latAuxBlock F v) ∧
  (∀ v, e.2.2.2.setAt v = latHeads F v)

theorem latCopySpace_le {F : LatencyTemporalForest V} {e : (latCopyLowerSpec V).State}
    (hi : latCopyInv F e) : latCopySpace V e ≤ 5 * F.totalLabels := by
  obtain ⟨h1, hD, hB, hH⟩ := hi
  unfold latCopySpace
  rw [dwfSpace_eq_card, h1, LatencyDictFamilyState.totalNodes_eq_two_mul_sum_card,
    AVLDictFamilyState.totalNodes_eq_sum_card, AVLDictFamilyState.totalNodes_eq_sum_card]
  have haux : (WeightedRootedForest.ofLatAuxForest F).forest.verts.card = F.totalLabels := by
    change (latAuxForest F).verts.card = F.totalLabels
    rw [latAuxForest_verts, latAuxNodes_card]
  have hD_le : e.2.1.keys.sum (fun v => (e.2.1.setAt v).card) ≤ F.totalLabels := by
    rw [LatencyTemporalForest.totalLabels_eq]
    calc e.2.1.keys.sum (fun v => (e.2.1.setAt v).card)
        = (e.2.1.keys ∩ F.forest.verts).sum (fun v => (F.labels v).card) := by
          rw [Finset.sum_subset Finset.inter_subset_left]
          · exact Finset.sum_congr rfl fun v _ => by rw [hD v]
          · intro v hv hnot
            have hvF : v ∉ F.forest.verts := fun h => hnot (Finset.mem_inter.mpr ⟨hv, h⟩)
            rw [F.labels_empty_of_root v (F.forest.parent_of_notMem v hvF), Finset.card_empty]
      _ ≤ F.forest.verts.sum (fun v => (F.labels v).card) :=
          Finset.sum_le_sum_of_subset Finset.inter_subset_right
  have hdisj_B : ∀ S : Finset V, ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      Disjoint (latAuxBlock F x) (latAuxBlock F y) := by
    intro _ x _ y _ hxy; rw [Finset.disjoint_left]; intro a hax hay
    rw [mem_latAuxBlock_iff] at hax hay; rw [hax.1] at hay; exact hxy (Option.some.inj hay.1)
  have hB_le : e.2.2.1.keys.sum (fun v => (e.2.2.1.setAt v).card) ≤ F.totalLabels := by
    have hsum : e.2.2.1.keys.sum (fun v => (e.2.2.1.setAt v).card) =
        (e.2.2.1.keys.biUnion (latAuxBlock F)).card := by
      rw [Finset.card_biUnion (hdisj_B _)]
      exact Finset.sum_congr rfl fun v _ => by rw [hB v]
    rw [hsum, ← latAuxNodes_card F]
    refine Finset.card_le_card fun a ha => ?_
    rcases Finset.mem_biUnion.mp ha with ⟨v, _, hav⟩
    exact mem_latAuxNodes_of_mem_latAuxBlock F hav
  have hH_le : e.2.2.2.keys.sum (fun v => (e.2.2.2.setAt v).card) ≤ F.totalLabels := by
    calc e.2.2.2.keys.sum (fun v => (e.2.2.2.setAt v).card)
        ≤ e.2.2.2.keys.sum (fun v => (latAuxBlock F v).card) := by
          refine Finset.sum_le_sum fun v _ => ?_
          rw [hH v]; exact Finset.card_le_card (latHeads_subset_latAuxBlock F v)
      _ = (e.2.2.2.keys.biUnion (latAuxBlock F)).card := (Finset.card_biUnion (hdisj_B _)).symm
      _ ≤ (latAuxNodes F).card := Finset.card_le_card fun a ha => by
          rcases Finset.mem_biUnion.mp ha with ⟨v, _, hav⟩
          exact mem_latAuxNodes_of_mem_latAuxBlock F hav
      _ = F.totalLabels := latAuxNodes_card F
  omega

/-- Subforest intermediate invariant during Phase 2–3 updates on a single latency copy:
nodes in `U` are cut in `auxF` AND removed from `dictH`, while all nodes outside `U` already
match `F`'s target parents, edge weights, and head membership. -/
@[expose] def latCopySubforestInv (F : LatencyTemporalForest V) (U : Finset (LatNode V))
    (e : (latCopyLowerSpec V).State) : Prop :=
  e.1.forest.verts = latAuxNodes F ∧
  (∀ x, e.1.forest.parent x = if x ∈ U then none else latSigma F x) ∧
  (∀ x, e.1.weight x = if x ∈ U then 0 else (WeightedRootedForest.ofLatAuxForest F).weight x) ∧
  (∀ v, e.2.1.setAt v = F.labels v) ∧
  (∀ v, e.2.2.1.setAt v = latAuxBlock F v) ∧
  (∀ v, e.2.2.2.setAt v = (latHeads F v).filter (· ∉ U))

theorem latCopySubforestInv_empty {F : LatencyTemporalForest V}
    {e : (latCopyLowerSpec V).State} (h : latCopySubforestInv F ∅ e) : latCopyInv F e := by
  obtain ⟨hv, hp, hw, hD, hB, hH⟩ := h
  refine ⟨?_, hD, hB, fun v => by simpa using hH v⟩
  apply WeightedRootedForest.ext
  · apply RootedForest.ext
    · rw [hv]; exact (latAuxForest_verts F).symm
    · funext x
      have hpx := hp x
      simp only [Finset.notMem_empty, ↓reduceIte] at hpx
      rw [hpx]; exact (latAuxForest_parent F x).symm
  · funext x
    have hwx := hw x
    simpa only [Finset.notMem_empty, ↓reduceIte] using hwx

/-! #### Component Call Wrappers & `CostHoare` Helpers -/

/-- Lift an auxiliary-forest `dwfSpec` operation into `latCopyLowerSpec V`. -/
@[expose] noncomputable def lcAux (o : DynamicWeightedForestOp (LatNode V)) :
    (latCopyLowerSpec V).Client o.Result :=
  (latCopyLowerSpec V).call (Sum.inl o)

/-- Lift an edge-label dictionary `latDictSpec` operation into `latCopyLowerSpec V`. -/
@[expose] noncomputable def lcDictD (o : LatencyDictFamilyOp V) :
    (latCopyLowerSpec V).Client o.Result :=
  (latCopyLowerSpec V).call (Sum.inr (Sum.inl o))

/-- Lift a block-dictionary `avlDictSpec` operation (`ℬ_v`) into `latCopyLowerSpec V`. -/
@[expose] noncomputable def lcDictB (o : AVLDictFamilyOp V (LatNode V)) :
    (latCopyLowerSpec V).Client o.Result :=
  (latCopyLowerSpec V).call (Sum.inr (Sum.inr (Sum.inl o)))

/-- Lift a head-dictionary `avlDictSpec` operation (`ℋ_v`) into `latCopyLowerSpec V`. -/
@[expose] noncomputable def lcDictH (o : AVLDictFamilyOp V (LatNode V)) :
    (latCopyLowerSpec V).Client o.Result :=
  (latCopyLowerSpec V).call (Sum.inr (Sum.inr (Sum.inr o)))

theorem lcAux_costHoare (o : DynamicWeightedForestOp (LatNode V))
    (P : (latCopyLowerSpec V).State → Prop)
    (Q : o.Result → (latCopyLowerSpec V).State → Prop)
    (B : (latCopyLowerSpec V).State → ℕ)
    (h : ∀ e, P e → dwfValid e.1 o ∧
      Q (dwfStep e.1 o).2 ((dwfStep e.1 o).1, e.2) ∧ dwfCharge e.1 o ≤ B e) :
    StateTransitionSpec.CostHoare (latCopyCharge V) P (lcAux o) Q B :=
  (StateTransitionSpec.CostHoare.call_ofFn (D := latCopyLowerSpec V) (charge := latCopyCharge V)
    (Sum.inl o) (fun e hP => ⟨(h e hP).1, (h e hP).2.1⟩)).consequence
    (fun _ hP => hP) (fun _ _ hq => hq) (fun e hP => (h e hP).2.2)

theorem lcDictD_costHoare (o : LatencyDictFamilyOp V)
    (P : (latCopyLowerSpec V).State → Prop)
    (Q : o.Result → (latCopyLowerSpec V).State → Prop)
    (B : (latCopyLowerSpec V).State → ℕ)
    (h : ∀ e, P e → Q (latDictStep e.2.1 o).2 (e.1, ((latDictStep e.2.1 o).1, e.2.2)) ∧
      latDictCharge e.2.1 o ≤ B e) :
    StateTransitionSpec.CostHoare (latCopyCharge V) P (lcDictD o) Q B :=
  (StateTransitionSpec.CostHoare.call_ofFn (D := latCopyLowerSpec V) (charge := latCopyCharge V)
    (Sum.inr (Sum.inl o)) (fun e hP => ⟨trivial, (h e hP).1⟩)).consequence
    (fun _ hP => hP) (fun _ _ hq => hq) (fun e hP => (h e hP).2)

theorem lcDictB_costHoare (o : AVLDictFamilyOp V (LatNode V))
    (P : (latCopyLowerSpec V).State → Prop)
    (Q : o.Result → (latCopyLowerSpec V).State → Prop)
    (B : (latCopyLowerSpec V).State → ℕ)
    (h : ∀ e, P e →
      Q (avlDictStep e.2.2.1 o).2 (e.1, (e.2.1, ((avlDictStep e.2.2.1 o).1, e.2.2.2))) ∧
      avlDictCharge e.2.2.1 o ≤ B e) :
    StateTransitionSpec.CostHoare (latCopyCharge V) P (lcDictB o) Q B :=
  (StateTransitionSpec.CostHoare.call_ofFn (D := latCopyLowerSpec V) (charge := latCopyCharge V)
    (Sum.inr (Sum.inr (Sum.inl o))) (fun e hP => ⟨trivial, (h e hP).1⟩)).consequence
    (fun _ hP => hP) (fun _ _ hq => hq) (fun e hP => (h e hP).2)

theorem lcDictH_costHoare (o : AVLDictFamilyOp V (LatNode V))
    (P : (latCopyLowerSpec V).State → Prop)
    (Q : o.Result → (latCopyLowerSpec V).State → Prop)
    (B : (latCopyLowerSpec V).State → ℕ)
    (h : ∀ e, P e →
      Q (avlDictStep e.2.2.2 o).2 (e.1, (e.2.1, (e.2.2.1, (avlDictStep e.2.2.2 o).1))) ∧
      avlDictCharge e.2.2.2 o ≤ B e) :
    StateTransitionSpec.CostHoare (latCopyCharge V) P (lcDictH o) Q B :=
  (StateTransitionSpec.CostHoare.call_ofFn (D := latCopyLowerSpec V) (charge := latCopyCharge V)
    (Sum.inr (Sum.inr (Sum.inr o))) (fun e hP => ⟨trivial, (h e hP).1⟩)).consequence
    (fun _ hP => hP) (fun _ _ hq => hq) (fun e hP => (h e hP).2)

theorem card_latAuxBlock_le (F : LatencyTemporalForest V) (x : V) :
    (latAuxBlock F x).card ≤ F.totalLabels := by
  rw [← latAuxNodes_card F]
  exact Finset.card_le_card fun a ha => mem_latAuxNodes_of_mem_latAuxBlock F ha

theorem card_latHeads_le (F : LatencyTemporalForest V) (x : V) :
    (latHeads F x).card ≤ F.totalLabels :=
  (Finset.card_le_card (latHeads_subset_latAuxBlock F x)).trans (card_latAuxBlock_le F x)

theorem card_latLabels_le (F : LatencyTemporalForest V) (x : V) :
    (F.labels x).card ≤ F.totalLabels := by
  by_cases hx : x ∈ F.forest.verts
  · rw [LatencyTemporalForest.totalLabels_eq]
    exact Finset.single_le_sum (f := fun y => (F.labels y).card) (fun _ _ => Nat.zero_le _) hx
  · rw [F.labels_empty_of_root x (F.forest.parent_of_notMem x hx), Finset.card_empty]
    exact Nat.zero_le _

/-! #### Upward EA Query (`main.tex:546`, `O(log M)`) -/

/-- Single-copy upward EA query with latencies (`main.tex:546`): `O(log M)` worst-case. -/
noncomputable def latCopyUpwardEA (u : V) (steps : ℕ) (t : ExtInt) :
    (latCopyLowerSpec V).Client ExtInt := do
  let nhOpt ← lcDictD (.nextHopQuery u t)
  match nhOpt with
  | none => pure ⊤
  | some p => do
    let anc ← lcAux (.weightedLA ⟨p.2, p.1, u⟩ steps)
    pure (match anc with | none => ⊤ | some a => ofInt a.arrival)

/-- Exact state-preserving single-copy upward EA specification with latencies (`O(log M)`). -/
theorem latCopyUpwardEA_spec_eq (F : LatencyTemporalForest V) {u v : V}
    (hanc : F.forest.IsProperAncestor v u) (t : ExtInt) (e₀ : (latCopyLowerSpec V).State)
    (hi_e : latCopyInv F e₀) :
    StateTransitionSpec.CostHoare (latCopyCharge V)
      (fun e => e = e₀)
      (latCopyUpwardEA u (F.forest.depth u - F.forest.depth v - 1) t)
      (fun res e' => res = latEA F u v t ∧ e' = e₀)
      (fun _ => 3 * logBound F.totalLabels) := by
  unfold latCopyUpwardEA
  have hcard_aux : e₀.1.forest.verts.card = F.totalLabels := by
    rw [hi_e.1]; change (latAuxForest F).verts.card = _; rw [latAuxForest_verts, latAuxNodes_card]
  let nhVal := extNextHopLabel (F.labels u) t
  have hnh_eq : avlSuffixBest t (e₀.2.1.depTrees u) = nhVal := by
    rw [avlSuffixBest_eq_extNextHopLabel t (e₀.2.1.depValid u).ordered]
    have := hi_e.2.1 u; rw [LatencyDictFamilyState.setAt_eq_image] at this; rw [this]
  have hs1 : StateTransitionSpec.CostHoare (latCopyCharge V) (fun e => e = e₀)
      (lcDictD (.nextHopQuery u t)) (fun r e => r = nhVal ∧ e = e₀)
      (fun _ => 2 * logBound F.totalLabels) :=
    lcDictD_costHoare _ _ _ _ fun e he => by
      subst e
      refine ⟨⟨hnh_eq, rfl⟩, ?_⟩
      rw [latDictCharge_nextHopQuery, hi_e.2.1 u]
      exact Nat.mul_le_mul_left 2 (logBound_mono (card_latLabels_le F u))
  refine costHoare_bind_val hs1 (next := fun _ => logBound F.totalLabels) ?_
    (fun _ _ _ _ => by omega)
  clear hnh_eq hs1
  have hlem := lat_lemma_correctness_ea_query F hanc t
  cases hnh : nhVal with
  | none =>
    refine (StateTransitionSpec.CostHoare.pure ⊤ fun e he => ?_).consequence
      (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
    subst e; exact ⟨(hlem.1 hnh).symm, rfl⟩
  | some p =>
    obtain ⟨hnone, hsome⟩ := hlem.2 p.1 p.2 hnh
    let ancVal := latWeightedLA F ⟨p.2, p.1, u⟩ (F.forest.depth u - F.forest.depth v - 1)
    have ha : StateTransitionSpec.CostHoare (latCopyCharge V) (fun e => e = e₀)
        (lcAux (.weightedLA ⟨p.2, p.1, u⟩ (F.forest.depth u - F.forest.depth v - 1)))
        (fun a e => a = ancVal ∧ e = e₀) (fun _ => logBound F.totalLabels) :=
      lcAux_costHoare _ _ _ _ fun e he => by
        subst e
        refine ⟨trivial, ⟨?_, rfl⟩, by rw [dwfCharge_eq_logBound, hcard_aux]⟩
        rw [dwfStep_weightedLA, hi_e.1, WeightedRootedForest.ofLatAuxForest_weightedLA]
    refine costHoare_bind_val ha (next := fun _ => 0) ?_ (fun _ _ _ _ => by omega)
    refine StateTransitionSpec.CostHoare.pure _ fun e he => ?_
    subst e
    refine ⟨?_, rfl⟩
    cases hanc_eq : ancVal with
    | none => exact (hnone hanc_eq).symm
    | some a => exact (hsome a hanc_eq).2.2.symm

theorem latCopyUpwardEA_spec (F : LatencyTemporalForest V) {u v : V}
    (hanc : F.forest.IsProperAncestor v u) (t : ExtInt) :
    StateTransitionSpec.CostHoare (latCopyCharge V)
      (latCopyInv F)
      (latCopyUpwardEA u (F.forest.depth u - F.forest.depth v - 1) t)
      (fun res e' => res = latEA F u v t ∧ latCopyInv F e')
      (fun _ => 3 * logBound F.totalLabels) :=
  costHoare_of_pointwise fun e₀ hi_e =>
    (latCopyUpwardEA_spec_eq F hanc t e₀ hi_e).consequence
      (fun _ h => h) (fun _ _ ⟨hr, he⟩ => ⟨hr, he ▸ hi_e⟩) (fun _ _ => le_rfl)

/-! #### Upward LD Query via `O(1)` BST Cursor Descent (`main.tex:546`, `O(log L · log M)`) -/

/-- Recursive `fuel`-step cursor descent over `depTrees u` for upward `latLD(u, v, t)`. -/
noncomputable def latCopyUpwardLDLoop (u : V) (steps : ℕ) (t : ExtInt) :
    ℕ → Option (ℤ × ℤ) → (latCopyLowerSpec V).Client (Option (ℤ × ℤ))
  | 0, best => pure best
  | fuel + 1, best => do
    let kOpt ← lcDictD .cursorKey
    match kOpt with
    | none => pure best
    | some p => do
      let ea ← latCopyUpwardEA u steps (ofInt p.1)
      let ok := decide (ea ≤ t ∧ ea ≠ ⊤)
      lcDictD (.cursorStep ok)
      latCopyUpwardLDLoop u steps t fuel (if ok then some p else best)

/-- Full single-copy upward LD query with latencies: `O(log L · log M)` worst-case. -/
noncomputable def latCopyUpwardLD (u : V) (steps : ℕ) (t : ExtInt) :
    (latCopyLowerSpec V).Client ExtInt := do
  let h ← lcDictD (.height u)
  lcDictD (.cursorReset u)
  let best ← latCopyUpwardLDLoop u steps t h none
  pure (match best with | none => ⊥ | some p => ofInt p.1)

private theorem latCopyUpwardLDLoop_spec (F : LatencyTemporalForest V) {u v : V}
    (hanc : F.forest.IsProperAncestor v u) (t : ExtInt) :
    ∀ (fuel : ℕ) (best : Option (ℤ ×ₗ ℤ)) (cur : AVLTree (ℤ ×ₗ ℤ)),
      StateTransitionSpec.CostHoare (latCopyCharge V)
        (fun e => latCopyInv F e ∧ e.2.1.cursor = cur)
        (latCopyUpwardLDLoop u (F.forest.depth u - F.forest.depth v - 1) t fuel (best.map ofLex))
        (fun res e' =>
          res = (avlCursorDescent
            (fun x : ℤ ×ₗ ℤ =>
              decide (latEA F u v (ofInt (ofLex x).1) ≤ t ∧ latEA F u v (ofInt (ofLex x).1) ≠ ⊤))
            fuel cur best).map ofLex ∧
          latCopyInv F e')
        (fun _ => fuel * (3 * logBound F.totalLabels + 2)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro best cur
    exact (StateTransitionSpec.CostHoare.pure (best.map ofLex) fun _ h => ⟨rfl, h.1⟩).consequence
      (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
  | succ f ih =>
    intro best cur
    refine costHoare_of_pointwise fun e₀ ⟨hi_e, hcur⟩ => ?_
    unfold latCopyUpwardLDLoop
    have hkey : StateTransitionSpec.CostHoare (latCopyCharge V) (fun e => e = e₀)
        (lcDictD .cursorKey) (fun a e => a = (avlCursorKey cur).map ofLex ∧ e = e₀) (fun _ => 1) :=
      lcDictD_costHoare _ _ _ _ fun e he => by
        subst e; exact ⟨⟨by simp [hcur], rfl⟩, le_rfl⟩
    cases hcur_eq : cur with
    | nil =>
      refine costHoare_bind_val (hcur_eq ▸ hkey) (next := fun _ => 0) ?_ (fun _ _ _ _ => ?_)
      · simp only [avlCursorKey_nil, Option.map_none, avlCursorDescent_nil]
        exact StateTransitionSpec.CostHoare.pure _ fun e he => ⟨rfl, he ▸ hi_e⟩
      · have hpos : 1 ≤ (f + 1) * (3 * logBound F.totalLabels + 2) :=
          Nat.mul_pos (Nat.succ_pos f) (by omega)
        omega
    | node a h l r =>
      let eaVal := latEA F u v (ofInt (ofLex a).1)
      let okVal := decide (eaVal ≤ t ∧ eaVal ≠ ⊤)
      refine costHoare_bind_val (hcur_eq ▸ hkey)
        (next := fun _ => 3 * logBound F.totalLabels + 1 + f * (3 * logBound F.totalLabels + 2))
        ?_ (fun _ _ _ _ => ?_)
      · simp only [avlCursorKey_node, Option.map_some]
        have hea := latCopyUpwardEA_spec_eq F hanc (ofInt (ofLex a).1) e₀ hi_e
        refine costHoare_bind_val hea
          (next := fun _ => 1 + f * (3 * logBound F.totalLabels + 2)) ?_ (fun _ _ _ _ => by omega)
        have hstep : StateTransitionSpec.CostHoare (latCopyCharge V) (fun e => e = e₀)
            (lcDictD (.cursorStep okVal))
            (fun _ e' =>
              latCopyInv F e' ∧ e'.2.1.cursor = avlCursorStep okVal (AVLTree.node a h l r))
            (fun _ => 1) :=
          lcDictD_costHoare _ _ _ _ fun e he => by
            subst e
            refine ⟨⟨⟨hi_e.1, fun x => hi_e.2.1 x, hi_e.2.2.1, hi_e.2.2.2⟩, ?_⟩, le_rfl⟩
            simp [hcur, hcur_eq]
        have hopt_eq : (if okVal then some (ofLex a) else best.map ofLex) =
            (if okVal then some a else best).map ofLex := by split_ifs <;> rfl
        have hrec := ih (if okVal then some a else best)
          (avlCursorStep okVal (AVLTree.node a h l r))
        rw [← hopt_eq] at hrec
        refine costHoare_seq hstep (next := fun _ => f * (3 * logBound F.totalLabels + 2))
          ?_ (fun _ _ _ _ => by omega)
        refine hrec.consequence (fun _ h => h) (fun res e' ⟨hres, hi'⟩ => ⟨?_, hi'⟩)
          (fun _ _ => le_rfl)
        rw [hres]
        simp only [avlCursorDescent_node, avlCursorStep_node, okVal, eaVal]
        split_ifs <;> rfl
      · have hmul : (f + 1) * (3 * logBound F.totalLabels + 2) =
            f * (3 * logBound F.totalLabels + 2) + (3 * logBound F.totalLabels + 2) := by
          rw [Nat.add_mul, Nat.one_mul]
        omega

theorem latCopyUpwardLD_spec (F : LatencyTemporalForest V) {u v : V}
    (hanc : F.forest.IsProperAncestor v u) (t : ExtInt) :
    StateTransitionSpec.CostHoare (latCopyCharge V)
      (latCopyInv F)
      (latCopyUpwardLD u (F.forest.depth u - F.forest.depth v - 1) t)
      (fun res e' => res = latLD F u v t ∧ latCopyInv F e')
      (fun _ => 12 * logBound F.maxEdgeLabels * logBound F.totalLabels) := by
  unfold latCopyUpwardLD
  refine costHoare_of_pointwise fun e₀ hi_e => ?_
  let hVal := (e₀.2.1.depTrees u).cachedHeight
  have hL_u : (F.labels u).card ≤ F.maxEdgeLabels := by
    rw [LatencyTemporalForest.maxEdgeLabels_eq]
    obtain ⟨p, hpu, _⟩ := F.forest.parent_some_of_isProperAncestor hanc
    exact Finset.le_sup (f := fun x => (F.labels x).card) (F.forest.mem_of_parent_some hpu)
  have hh_le : hVal ≤ 2 * logBound F.maxEdgeLabels := by
    have h1 := (e₀.2.1.depValid u).cachedHeight_le_two_mul_log
    rw [e₀.2.1.dep_card_eq_setAt_card u, hi_e.2.1 u] at h1
    have h3 : Nat.log 2 ((F.labels u).card + 1) ≤ Nat.log 2 (F.maxEdgeLabels + 1) :=
      Nat.log_mono_right (Nat.add_le_add_right hL_u 1)
    rw [logBound_eq]; dsimp only [hVal]; omega
  have hs1 : StateTransitionSpec.CostHoare (latCopyCharge V) (fun e => e = e₀)
      (lcDictD (.height u)) (fun a e => a = hVal ∧ e = e₀) (fun _ => 1) :=
    lcDictD_costHoare _ _ _ _ fun e he => by subst e; exact ⟨⟨rfl, rfl⟩, le_rfl⟩
  have hs2 : StateTransitionSpec.CostHoare (latCopyCharge V) (fun e => e = e₀)
      (lcDictD (.cursorReset u))
      (fun _ e' => latCopyInv F e' ∧ e'.2.1.cursor = e₀.2.1.depTrees u) (fun _ => 1) :=
    lcDictD_costHoare _ _ _ _ fun e he => by
      subst e; exact ⟨⟨⟨hi_e.1, fun x => hi_e.2.1 x, hi_e.2.2.1, hi_e.2.2.2⟩, rfl⟩, le_rfl⟩
  let p : ℤ ×ₗ ℤ → Bool := fun x =>
    decide (latEA F u v (ofInt (ofLex x).1) ≤ t ∧ latEA F u v (ofInt (ofLex x).1) ≠ ⊤)
  have hp_anti : ∀ x y : ℤ ×ₗ ℤ, x ≤ y → p y = true → p x = true := by
    intro x y hxy hy
    simp only [p, decide_eq_true_eq] at hy ⊢
    have hfst : (ofLex x).1 ≤ (ofLex y).1 := by
      rcases Prod.Lex.le_iff.mp hxy with h | ⟨h, _⟩ <;> omega
    have hle := latEA_mono_time F u v (ofInt_le_ofInt.mpr hfst)
    exact ⟨hle.trans hy.1, fun htop => hy.2 (top_unique (htop ▸ hle))⟩
  have hld_eq : (match (avlCursorDescent p hVal (e₀.2.1.depTrees u) none).map ofLex with
      | none => (⊥ : ExtInt)
      | some q => ofInt q.1) = latLD F u v t := by
    rw [avlCursorDescent_eq_or p hVal (e₀.2.1.depTrees u) none
        (e₀.2.1.depValid u).heightConsistent le_rfl,
      Option.or_none, avlMaxPrefix_eq_max p hp_anti (e₀.2.1.depValid u).ordered,
      latLD_upward_eq_max_EA_le F hanc t]
    have hdom : (e₀.2.1.depTrees u).elements.image ofLex = F.labels u := hi_e.2.1 u
    let S1 := (e₀.2.1.depTrees u).elements.filter (fun x => p x = true)
    let S2 := ((F.labels u).image Prod.fst).filter
      (fun ℓ => latEA F u v (ofInt ℓ) ≤ t ∧ latEA F u v (ofInt ℓ) ≠ ⊤)
    have himg_eq : S1.image (fun x => (ofLex x).1) = S2 := by
      ext ℓ
      simp only [S1, S2, Finset.mem_image, Finset.mem_filter, ← hdom, p, decide_eq_true_eq]
      constructor
      · rintro ⟨x, ⟨hx, hcond⟩, rfl⟩
        exact ⟨⟨ofLex x, ⟨x, hx, rfl⟩, rfl⟩, hcond⟩
      · rintro ⟨⟨q, ⟨x, hx, rfl⟩, rfl⟩, hcond⟩
        exact ⟨x, ⟨hx, hcond⟩, rfl⟩
    cases hm1 : S1.max with
    | bot =>
      rw [Finset.max_eq_bot] at hm1
      have hm2 : S2.max = ⊥ := by rw [← himg_eq, hm1]; simp
      change (match (⊥ : WithBot (ℤ ×ₗ ℤ)).map ofLex with
        | none => (⊥ : ExtInt) | some q => ofInt q.1) =
        match S2.max with | ⊥ => (⊥ : ExtInt) | (ℓ : ℤ) => ofInt ℓ
      rw [hm2]; rfl
    | coe m =>
      have hm_in := Finset.mem_of_max hm1
      have hm2 : S2.max = ((ofLex m).1 : WithBot ℤ) := by
        rw [← himg_eq]
        refine le_antisymm ?_ (Finset.le_max (Finset.mem_image.mpr ⟨m, hm_in, rfl⟩))
        rw [Finset.max_le_iff]
        intro d hd
        rcases Finset.mem_image.mp hd with ⟨x, hx, rfl⟩
        have hxm : x ≤ m := Finset.le_max_of_eq hx hm1
        rcases Prod.Lex.le_iff.mp hxm with h | ⟨h, _⟩ <;> exact WithBot.coe_le_coe.mpr (by omega)
      change (match (some m : Option (ℤ ×ₗ ℤ)).map ofLex with
        | none => (⊥ : ExtInt) | some q => ofInt q.1) =
        match S2.max with | ⊥ => (⊥ : ExtInt) | (ℓ : ℤ) => ofInt ℓ
      rw [hm2]; rfl
  have hs3 := latCopyUpwardLDLoop_spec F hanc t hVal none (e₀.2.1.depTrees u)
  simp only [Option.map_none] at hs3
  have hs34 : StateTransitionSpec.CostHoare (latCopyCharge V)
      (fun e => latCopyInv F e ∧ e.2.1.cursor = e₀.2.1.depTrees u)
      (do
        let best ← latCopyUpwardLDLoop u (F.forest.depth u - F.forest.depth v - 1) t hVal none
        pure (match best with | none => ⊥ | some q => ofInt q.1))
      (fun res e' => res = latLD F u v t ∧ latCopyInv F e')
      (fun _ => hVal * (3 * logBound F.totalLabels + 2)) :=
    hs3.bind (fun best =>
      StateTransitionSpec.CostHoare.pure (match best with | none => ⊥ | some q => ofInt q.1)
        fun e' ⟨hres, hi'⟩ => ⟨by rw [hres]; exact hld_eq, hi'⟩)
      (fun _ _ _ _ _ => by omega)
  have hs234 := costHoare_seq hs2 hs34
    (budget := fun _ => 1 + hVal * (3 * logBound F.totalLabels + 2)) (fun _ _ _ _ => by omega)
  refine costHoare_bind_val hs1 hs234 (fun _ _ _ _ => ?_)
  have h1L := one_le_logBound F.maxEdgeLabels
  have h1M := one_le_logBound F.totalLabels
  have hstep1 : hVal * (3 * logBound F.totalLabels + 2) ≤
      (2 * logBound F.maxEdgeLabels) * (5 * logBound F.totalLabels) :=
    Nat.mul_le_mul hh_le (by omega)
  have hstep2 : (2 * logBound F.maxEdgeLabels) * (5 * logBound F.totalLabels) =
      10 * (logBound F.maxEdgeLabels * logBound F.totalLabels) := by ring
  have hstep3 : 12 * logBound F.maxEdgeLabels * logBound F.totalLabels =
      12 * (logBound F.maxEdgeLabels * logBound F.totalLabels) := by ring
  have hprod_ge : 1 ≤ logBound F.maxEdgeLabels * logBound F.totalLabels :=
    Nat.mul_le_mul h1L h1M
  omega

/-! #### Phase-3 `FixParent` Link Helper (`main.tex:549`, `O(log M)`) -/

/-- Phase-3 `FixParent` link on a single latency copy: computes `latSigma F a` from `ℬ_{pa}`
and (when `gpa.isSome`) `D_{pa}`, links `a` in `auxF`, and inserts `a` into `ℋ_{pa}` iff `a` is
a head (root or blue-edged) (`main.tex:549`). -/
noncomputable def latCopyLinkFromDict (a : LatNode V) (pa : V) (gpa : Option V) :
    (latCopyLowerSpec V).Client Unit := do
  let sOpt ← lcDictB (.minSuffix pa (fun b => decide (a < b)))
  if gpa.isSome then do
    let nhOpt ← lcDictD (.nextHopQuery pa (ofInt a.arrival))
    match sOpt, nhOpt with
    | some s, some p =>
      if s.arrival ≤ p.1 then lcAux (.link a s 0)
      else do
        lcAux (.link a ⟨p.2, p.1, pa⟩ 1)
        lcDictH (.insert pa a)
    | some s, none => lcAux (.link a s 0)
    | none, some p => do
      lcAux (.link a ⟨p.2, p.1, pa⟩ 1)
      lcDictH (.insert pa a)
    | none, none => lcDictH (.insert pa a)
  else
    match sOpt with
    | some s => lcAux (.link a s 0)
    | none => lcDictH (.insert pa a)

theorem latCopyLinkFromDict_spec (F : LatencyTemporalForest V) (U : Finset (LatNode V))
    (a : LatNode V) (pa : V) (gpa : Option V)
    (ha_mem : a ∈ latAuxNodes F) (ha_U : a ∈ U)
    (hpa : F.forest.parent a.vertex = some pa) (hgpa : F.forest.parent pa = gpa) :
    StateTransitionSpec.CostHoare (latCopyCharge V)
      (latCopySubforestInv F U)
      (latCopyLinkFromDict a pa gpa)
      (fun _ e' => latCopySubforestInv F (U.erase a) e')
      (fun _ => 7 * logBound F.totalLabels) := by
  unfold latCopyLinkFromDict
  refine costHoare_of_pointwise fun e₀ hi_e => ?_
  obtain ⟨hverts, hpar, hwt, hD, hB, hH⟩ := hi_e
  have hcard_aux : e₀.1.forest.verts.card = F.totalLabels := by
    rw [hverts, latAuxNodes_card]
  have hcard_H_le : ∀ v, (e₀.2.2.2.setAt v).card ≤ F.totalLabels := fun v => by
    rw [hH v]; exact (Finset.card_filter_le _ _).trans (card_latHeads_le F v)
  let sVal := finsetStrictSucc (latAuxBlock F pa) a
  have hs_eq : avlMinSuffix (fun b => decide (a < b)) (e₀.2.2.1.trees pa) = sVal := by
    have hmono : ∀ x y : LatNode V, x ≤ y → decide (a < x) = true → decide (a < y) = true := by
      intro x y hxy hx; simp only [decide_eq_true_eq] at hx ⊢; exact lt_of_lt_of_le hx hxy
    rw [avlMinSuffix_eq_min _ hmono (e₀.2.2.1.valid pa).ordered]
    have hfilt : (e₀.2.2.1.trees pa).elements.filter (fun b => decide (a < b) = true) =
        (latAuxBlock F pa).filter (fun b => a < b) := by
      have := hB pa; rw [AVLDictFamilyState.setAt_eq_elements] at this; ext b; simp [← this]
    rw [hfilt]
    exact min_filter_lt_eq_finsetStrictSucc (latAuxBlock F pa) a
  have hstep1 : StateTransitionSpec.CostHoare (latCopyCharge V) (fun e => e = e₀)
      (lcDictB (.minSuffix pa (fun b => decide (a < b))))
      (fun r e => r = sVal ∧ e = e₀) (fun _ => 2 * logBound F.totalLabels) :=
    lcDictB_costHoare _ _ _ _ fun e he => by
      subst e; refine ⟨⟨hs_eq, rfl⟩, ?_⟩
      rw [avlDictCharge_minSuffix, hB pa]
      exact Nat.mul_le_mul_left 2 (logBound_mono (card_latAuxBlock_le F pa))
  have hH_notHead : ¬latIsHead F a →
      ∀ v, e₀.2.2.2.setAt v = (latHeads F v).filter (· ∉ U.erase a) := by
    intro hnot v; rw [hH v]; ext x
    simp only [Finset.mem_filter, Finset.mem_erase, not_and]
    constructor
    · rintro ⟨hx, hxU⟩; exact ⟨hx, fun _ => hxU⟩
    · rintro ⟨hx, h⟩
      refine ⟨hx, fun hxU => ?_⟩
      have hxa : x = a := by by_contra hne; exact h hne hxU
      subst hxa; exact hnot ((mem_latHeads_iff F v x).mp hx).2
  have hH_isHead : latIsHead F a →
      ∀ v, (e₀.2.2.2.insertKey pa a).setAt v = (latHeads F v).filter (· ∉ U.erase a) := by
    intro hhead v
    rw [AVLDictFamilyState.insertKey_setAt, hH pa, hH v]
    have ha_blk : a ∈ latAuxBlock F pa := (mem_latAuxBlock_iff F).mpr
      ⟨hpa, ((mem_latAuxNodes_iff F).mp ha_mem).2⟩
    have ha_head_pa : a ∈ latHeads F pa := (mem_latHeads_iff F pa a).mpr ⟨ha_blk, hhead⟩
    ext x
    by_cases hv : v = pa
    · subst hv; simp only [↓reduceIte, Finset.mem_insert, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨hx, hxU⟩)
        · exact ⟨ha_head_pa, by simp⟩
        · exact ⟨hx, fun h => hxU h.2⟩
      · rintro ⟨hx, hnot⟩
        by_cases hxa : x = a
        · exact Or.inl hxa
        · exact Or.inr ⟨hx, fun hxU => hnot ⟨hxa, hxU⟩⟩
    · simp only [hv, ↓reduceIte, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hx, hxU⟩; exact ⟨hx, fun h => hxU h.2⟩
      · rintro ⟨hx, hnot⟩
        refine ⟨hx, fun hxU => ?_⟩
        by_cases hxa : x = a
        · subst hxa
          have hpv := ((mem_latAuxBlock_iff F).mp ((mem_latHeads_iff F v x).mp hx).1).1
          rw [hpa] at hpv; exact hv (Option.some.inj hpv).symm
        · exact hnot ⟨hxa, hxU⟩
  have hlink_red : ∀ (s : LatNode V),
      latSigma F a = some s → latEdgeWeight F a s = 0 →
      StateTransitionSpec.CostHoare (latCopyCharge V) (fun e => e = e₀)
        (lcAux (.link a s 0))
        (fun _ e' => latCopySubforestInv F (U.erase a) e')
        (fun _ => 3 * logBound F.totalLabels) := by
    intro s hsig hw0
    have hnotHead : ¬latIsHead F a := fun hh => by
      have := ((latIsHead_iff F a).mp hh).2 s hsig; omega
    refine lcAux_costHoare _ _ _ _ fun e he => ?_
    subst e
    have ha_v : a ∈ e₀.1.forest.verts := hverts ▸ ha_mem
    have hs_v : s ∈ e₀.1.forest.verts := hverts ▸ latSigma_mem F hsig
    have ha_root : e₀.1.forest.parent a = none := by simp [hpar a, ha_U]
    have hdiff : e₀.1.forest.rootOf a ≠ e₀.1.forest.rootOf s := by
      refine WeightedRootedForest.rootOf_ne_of_subforest_parent (G := e₀.1.forest)
        (T := latAuxForest F) (fun x q hx => ?_) ha_root (by rw [latAuxForest_parent]; exact hsig)
      rw [hpar x] at hx
      by_cases hxU : x ∈ U
      · simp [hxU] at hx
      · simp only [hxU, ↓reduceIte] at hx; rw [latAuxForest_parent]; exact hx
    obtain ⟨hlv, hlp, hlw⟩ := e₀.1.link_of_valid (w := 0) ha_v hs_v ha_root hdiff
    refine ⟨⟨ha_v, hs_v, ha_root, hdiff⟩, ?_,
      by rw [dwfCharge_eq_logBound, hcard_aux]; omega⟩
    rw [dwfStep_link]
    refine ⟨hlv.trans hverts, fun x => ?_, fun x => ?_, hD, hB, hH_notHead hnotHead⟩
    · rw [hlp x]; by_cases hxa : x = a
      · subst hxa; simp [hsig]
      · simp only [hxa, ↓reduceIte, Finset.mem_erase, hpar x]
        by_cases hxU : x ∈ U <;> simp [hxa, hxU]
    · rw [hlw x]; by_cases hxa : x = a
      · subst hxa; simp [hsig, hw0]
      · simp only [hxa, ↓reduceIte, Finset.mem_erase, hwt x]
        by_cases hxU : x ∈ U <;> simp [hxa, hxU]
  have hlink_blue : ∀ (p : LatNode V),
      latSigma F a = some p → latEdgeWeight F a p = 1 →
      StateTransitionSpec.CostHoare (latCopyCharge V) (fun e => e = e₀)
        (do lcAux (.link a p 1); lcDictH (.insert pa a))
        (fun _ e' => latCopySubforestInv F (U.erase a) e')
        (fun _ => 3 * logBound F.totalLabels) := by
    intro p hsig hw1
    have hisHead : latIsHead F a := (latIsHead_iff F a).mpr ⟨ha_mem, fun b hb => by
      have heq := Option.some.inj (hb.symm.trans hsig); subst heq; exact hw1⟩
    have ha_v : a ∈ e₀.1.forest.verts := hverts ▸ ha_mem
    have hp_v : p ∈ e₀.1.forest.verts := hverts ▸ latSigma_mem F hsig
    have ha_root : e₀.1.forest.parent a = none := by simp [hpar a, ha_U]
    have hdiff : e₀.1.forest.rootOf a ≠ e₀.1.forest.rootOf p := by
      refine WeightedRootedForest.rootOf_ne_of_subforest_parent (G := e₀.1.forest)
        (T := latAuxForest F) (fun x q hx => ?_) ha_root (by rw [latAuxForest_parent]; exact hsig)
      rw [hpar x] at hx
      by_cases hxU : x ∈ U
      · simp [hxU] at hx
      · simp only [hxU, ↓reduceIte] at hx; rw [latAuxForest_parent]; exact hx
    obtain ⟨hlv, hlp, hlw⟩ := e₀.1.link_of_valid (w := 1) ha_v hp_v ha_root hdiff
    have ha1 : StateTransitionSpec.CostHoare (latCopyCharge V) (fun e => e = e₀)
        (lcAux (.link a p 1)) (fun _ e => e = (e₀.1.link a p 1, e₀.2))
        (fun _ => logBound F.totalLabels) :=
      lcAux_costHoare _ _ _ _ fun e he => by
        subst e
        exact ⟨⟨ha_v, hp_v, ha_root, hdiff⟩, rfl, by rw [dwfCharge_eq_logBound, hcard_aux]⟩
    have ha2 : StateTransitionSpec.CostHoare (latCopyCharge V)
        (fun e => e = (e₀.1.link a p 1, e₀.2))
        (lcDictH (.insert pa a)) (fun _ e' => latCopySubforestInv F (U.erase a) e')
        (fun _ => 2 * logBound F.totalLabels) :=
      lcDictH_costHoare _ _ _ _ fun e he => by
        subst e
        refine ⟨⟨hlv.trans hverts, fun x => ?_, fun x => ?_, hD, hB, hH_isHead hisHead⟩, ?_⟩
        · rw [hlp x]; by_cases hxa : x = a
          · subst hxa; simp [hsig]
          · simp only [hxa, ↓reduceIte, Finset.mem_erase, hpar x]
            by_cases hxU : x ∈ U <;> simp [hxa, hxU]
        · rw [hlw x]; by_cases hxa : x = a
          · subst hxa; simp [hsig, hw1]
          · simp only [hxa, ↓reduceIte, Finset.mem_erase, hwt x]
            by_cases hxU : x ∈ U <;> simp [hxa, hxU]
        · rw [avlDictCharge_insert]; exact Nat.mul_le_mul_left 2 (logBound_mono (hcard_H_le pa))
    exact costHoare_seq ha1 ha2 (fun _ _ _ _ => by omega)
  have hlink_root : latSigma F a = none →
      StateTransitionSpec.CostHoare (latCopyCharge V) (fun e => e = e₀)
        (lcDictH (.insert pa a))
        (fun _ e' => latCopySubforestInv F (U.erase a) e')
        (fun _ => 3 * logBound F.totalLabels) := by
    intro hsig
    have hisHead : latIsHead F a :=
      (latIsHead_iff F a).mpr ⟨ha_mem, fun b hb => by rw [hsig] at hb; cases hb⟩
    refine lcDictH_costHoare _ _ _ _ fun e he => ?_
    subst e
    refine ⟨⟨hverts, fun x => ?_, fun x => ?_, hD, hB, hH_isHead hisHead⟩, ?_⟩
    · by_cases hxa : x = a
      · subst hxa; simp [hpar x, ha_U, hsig]
      · simp [hpar x, hxa]
    · by_cases hxa : x = a
      · subst hxa; simp [hwt x, ha_U, hsig]
      · simp [hwt x, hxa]
    · rw [avlDictCharge_insert]
      have := Nat.mul_le_mul_left 2 (logBound_mono (hcard_H_le pa)); omega
  refine costHoare_bind_val hstep1 (next := fun _ => 5 * logBound F.totalLabels)
    ?_ (fun _ _ _ _ => by omega)
  clear hs_eq hstep1
  cases hgpa_eq : gpa with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    have hsig_eq := latSigma_of_parent_root F ha_mem hpa (hgpa.trans hgpa_eq)
    cases hs : sVal with
    | none =>
      exact (hlink_root (by rw [hsig_eq]; exact hs)).consequence
        (fun _ h => h) (fun _ _ h => h) (fun _ _ => by omega)
    | some s =>
      have hpa_s := ((mem_latAuxBlock_iff F).mp (finsetStrictSucc_eq_some_iff.mp hs).1).1
      have hw0 : latEdgeWeight F a s = 0 := by rw [latEdgeWeight_eq, hpa, hpa_s]; simp
      exact (hlink_red s (by rw [hsig_eq]; exact hs) hw0).consequence
        (fun _ h => h) (fun _ _ h => h) (fun _ _ => by omega)
  | some gp =>
    simp only [Option.isSome_some, ↓reduceIte]
    let nhVal := nextHopLabel (F.labels pa) a.arrival
    have hnh_eq : avlSuffixBest (ofInt a.arrival) (e₀.2.1.depTrees pa) = nhVal := by
      rw [avlSuffixBest_eq_extNextHopLabel _ (e₀.2.1.depValid pa).ordered]
      have := hD pa; rw [LatencyDictFamilyState.setAt_eq_image] at this
      rw [this, extNextHopLabel_ofInt]
    have hstep2 : StateTransitionSpec.CostHoare (latCopyCharge V) (fun e => e = e₀)
        (lcDictD (.nextHopQuery pa (ofInt a.arrival)))
        (fun r e => r = nhVal ∧ e = e₀) (fun _ => 2 * logBound F.totalLabels) :=
      lcDictD_costHoare _ _ _ _ fun e he => by
        subst e; refine ⟨⟨hnh_eq, rfl⟩, ?_⟩
        rw [latDictCharge_nextHopQuery, hD pa]
        exact Nat.mul_le_mul_left 2 (logBound_mono (card_latLabels_le F pa))
    have hsig_eq := latSigma_of_parent_nonroot F ha_mem hpa (hgpa.trans hgpa_eq)
    have hpa_ne_gp : some pa ≠ some gp := fun h => by
      have := F.forest.depth_lt_of_parent_some (hgpa.trans hgpa_eq)
      rw [Option.some.inj h] at this; omega
    refine costHoare_bind_val hstep2 (next := fun _ => 3 * logBound F.totalLabels)
      ?_ (fun _ _ _ _ => by omega)
    clear hnh_eq hstep2
    cases hs : sVal with
    | none =>
      dsimp only [sVal] at hs
      cases hnh : nhVal with
      | none => dsimp only [nhVal] at hnh; exact hlink_root (by rw [hsig_eq, hs, hnh])
      | some p =>
        dsimp only [nhVal] at hnh
        have hw1 : latEdgeWeight F a ⟨p.2, p.1, pa⟩ = 1 := by
          rw [latEdgeWeight_eq, hpa, hgpa, hgpa_eq]; simp [hpa_ne_gp]
        exact hlink_blue ⟨p.2, p.1, pa⟩ (by rw [hsig_eq, hs, hnh]) hw1
    | some s =>
      dsimp only [sVal] at hs
      have hpa_s := ((mem_latAuxBlock_iff F).mp (finsetStrictSucc_eq_some_iff.mp hs).1).1
      cases hnh : nhVal with
      | none =>
        dsimp only [nhVal] at hnh
        have hw0 : latEdgeWeight F a s = 0 := by rw [latEdgeWeight_eq, hpa, hpa_s]; simp
        exact hlink_red s (by rw [hsig_eq, hs, hnh]) hw0
      | some p =>
        dsimp only [nhVal] at hnh
        by_cases hle : s.arrival ≤ p.1
        · simp only [hle, ↓reduceIte]
          have hw0 : latEdgeWeight F a s = 0 := by rw [latEdgeWeight_eq, hpa, hpa_s]; simp
          exact hlink_red s (by rw [hsig_eq, hs, hnh]; simp [hle]) hw0
        · simp only [hle, ↓reduceIte]
          have hw1 : latEdgeWeight F a ⟨p.2, p.1, pa⟩ = 1 := by
            rw [latEdgeWeight_eq, hpa, hgpa, hgpa_eq]; simp [hpa_ne_gp]
          exact hlink_blue ⟨p.2, p.1, pa⟩ (by rw [hsig_eq, hs, hnh]; simp [hle]) hw1

/-- Link a list of nodes all belonging to block `ℬ_{pa}` (with parent `pa` and grandparent `gpa`)
via `latCopyLinkFromDict`. -/
noncomputable def latCopyLinkList (pa : V) (gpa : Option V) :
    List (LatNode V) → (latCopyLowerSpec V).Client Unit
  | [] => pure ()
  | a :: xs => do
    latCopyLinkFromDict a pa gpa
    latCopyLinkList pa gpa xs

theorem latCopyLinkList_spec (F : LatencyTemporalForest V) (pa : V) (gpa : Option V)
    (hgpa : F.forest.parent pa = gpa) :
    ∀ (xs : List (LatNode V)) (U : Finset (LatNode V)),
      xs.Nodup →
      (∀ a ∈ xs, a ∈ latAuxNodes F ∧ a ∈ U ∧ F.forest.parent a.vertex = some pa) →
      StateTransitionSpec.CostHoare (latCopyCharge V)
        (latCopySubforestInv F U)
        (latCopyLinkList pa gpa xs)
        (fun _ e' => latCopySubforestInv F (U \ xs.toFinset) e')
        (fun _ => xs.length * (7 * logBound F.totalLabels)) := by
  intro xs
  induction xs with
  | nil =>
    intro U _ _
    refine (StateTransitionSpec.CostHoare.pure () fun _ h => by simpa using h).consequence
      (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
  | cons a rest ih =>
    intro U hnd hall
    rw [List.nodup_cons] at hnd
    have ha := hall a (List.mem_cons_self ..)
    have h1 := latCopyLinkFromDict_spec F U a pa gpa ha.1 ha.2.1 ha.2.2 hgpa
    have hrest := ih (U.erase a) hnd.2 fun b hb => by
      have hba := hall b (List.mem_cons_of_mem _ hb)
      exact ⟨hba.1, Finset.mem_erase.mpr ⟨fun heq => hnd.1 (heq ▸ hb), hba.2.1⟩, hba.2.2⟩
    have hset : (U.erase a) \ rest.toFinset = U \ (a :: rest).toFinset := by
      ext x; simp [Finset.mem_sdiff, Finset.mem_erase]; tauto
    rw [hset] at hrest
    refine costHoare_seq h1 hrest (fun _ _ _ _ => ?_)
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega

end LatencyCopy

end Papers.arxiv_2409_18750
