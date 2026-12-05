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

/-!
# Dynamic Temporal Forest State and Single-Copy Queries (Section 3)

This module defines the latency-free dynamic temporal forest state (`DynamicTemporalForestState`),
its single-copy lower specification `(auxF, dictD, dictB)`, and verified `CostHoare` programs for
upward EA (`O(log M)`), upward LD (`O(log L · log M)` via `O(1)` BST cursor descent), and Phase-3
`FixParent` linking (`O(log M)`).

## Main definitions

* `DynamicTemporalForestState`: latency-free temporal forest maintaining edge nonemptiness
  (`|λ(e)| ≥ 1` on every edge, `main.tex:150-158`).
* `dynCopyLowerSpec`, `dynCopyCharge`, `dynCopySpace`, `dynCopyImpl`, `dynCopyInv`: single-copy
  auxiliary forest + `(D_v, ℬ_v)` AVL dictionary structure (`main.tex:346-356`).
* `dynCopyUpwardEA`: `O(log M)` upward EA query (`main.tex:445-447`).
* `dynCopyUpwardLD`: `O(log L · log M)` upward LD query via `O(1)` BST cursor descent
  (`main.tex:460`).
* `dynCopyLinkFromDict`: `O(log M)` Phase-3 `FixParent` link helper (`main.tex:359-364`).

## Main results

* `DynamicTemporalForestState.activeVerts_card_le_two_mul_totalLabels`: `|V(F_top)| ≤ 2M`.
* `dynCopyUpwardEA_spec`: `O(log M)` correctness via `lemma_correctness_ea_query`.
* `dynCopyUpwardLD_spec`: `O(log L · log M)` correctness via `avlCursorDescent_eq_or` and
  `LD_upward_eq_max_EA_le`.
* `dynCopyLinkFromDict_spec`: `O(log M)` Phase-3 link correctness.
-/

public section

namespace Papers.arxiv_2409_18750

open Cslib.DataStructure Cslib.DataStructure.AVLTree

/-! ### Dynamic Temporal Forest Abstract State (`main.tex:150-158, 294-296`) -/

/-- A dynamic latency-free temporal forest maintaining the paper's edge-nonemptiness invariant
`|λ(e)| ≥ 1` on every forest edge (`main.tex:150-158`), ensuring `|E(F)| ≤ M`. -/
@[ext]
structure DynamicTemporalForestState (V : Type) [DecidableEq V] where
  /-- Underlying rooted temporal forest. -/
  F : TemporalForest V
  /-- Every existing forest edge carries at least one time label (`main.tex:152`). -/
  edges_nonempty : ∀ v p, F.forest.parent v = some p → (F.labels v).Nonempty

namespace DynamicTemporalForestState

variable {V : Type} [DecidableEq V]

/-- Empty dynamic temporal forest with zero vertices and zero labels. -/
def empty : DynamicTemporalForestState V where
  F :=
    { forest :=
        { verts := ∅
          parent := fun _ => none
          parent_of_notMem := fun _ _ => rfl
          parent_mem := fun h => by cases h
          acyclic := WellFounded.intro fun _ => Acc.intro _ fun _ h => by cases h }
      labels := fun _ => ∅
      labels_empty_of_root := fun _ _ => rfl }
  edges_nonempty _ _ h := by cases h

/-- Total number of labels `M`. -/
abbrev totalLabels (S : DynamicTemporalForestState V) : ℕ := S.F.totalLabels

theorem totalLabels_eq (S : DynamicTemporalForestState V) :
    S.totalLabels = S.F.totalLabels := rfl

/-- Maximum number of labels `L` on any single edge. -/
abbrev maxEdgeLabels (S : DynamicTemporalForestState V) : ℕ := S.F.maxEdgeLabels

theorem maxEdgeLabels_eq (S : DynamicTemporalForestState V) :
    S.maxEdgeLabels = S.F.maxEdgeLabels := rfl

/-- Every non-root vertex contributes at least one label, so `|activeVerts F| ≤ 2 * M`
(`main.tex:473`, footnote 4). -/
theorem activeVerts_card_le_two_mul_totalLabels (S : DynamicTemporalForestState V) :
    (activeVerts S.F.forest).card ≤ 2 * S.totalLabels := by
  have h1 := activeVerts_card_le_two_mul_nonRoots S.F.forest
  have h2 : (nonRootVerts S.F.forest).card ≤ S.totalLabels := by
    unfold totalLabels
    rw [TemporalForest.totalLabels_eq]
    calc (nonRootVerts S.F.forest).card
        = (nonRootVerts S.F.forest).sum (fun _ => 1) := by simp
      _ ≤ (nonRootVerts S.F.forest).sum (fun v => (S.F.labels v).card) := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hne := (mem_nonRootVerts_iff S.F.forest v).mp hv |>.2
          cases hp : S.F.forest.parent v with
          | none => exact (hne hp).elim
          | some p => exact Finset.card_pos.mpr (S.edges_nonempty v p hp)
      _ ≤ S.F.forest.verts.sum (fun v => (S.F.labels v).card) :=
          Finset.sum_le_sum_of_subset fun v hv =>
            ((mem_nonRootVerts_iff S.F.forest v).mp hv).1
  omega

/-- Negated dynamic temporal forest `-S` (`main.tex:164`). -/
@[expose] def neg (S : DynamicTemporalForestState V) : DynamicTemporalForestState V where
  F := S.F.neg
  edges_nonempty v p hp := by
    obtain ⟨ℓ, hℓ⟩ := S.edges_nonempty v p hp
    exact ⟨-ℓ, Finset.mem_image.mpr ⟨ℓ, hℓ, rfl⟩⟩

@[simp] theorem neg_F (S : DynamicTemporalForestState V) : S.neg.F = S.F.neg := rfl

theorem totalLabels_neg (S : DynamicTemporalForestState V) : S.neg.totalLabels = S.totalLabels := by
  unfold totalLabels neg
  rw [TemporalForest.totalLabels_eq, TemporalForest.totalLabels_eq]
  refine Finset.sum_congr rfl fun v _ => ?_
  exact Finset.card_image_of_injective _ neg_injective

theorem maxEdgeLabels_neg (S : DynamicTemporalForestState V) :
    S.neg.maxEdgeLabels = S.maxEdgeLabels := by
  unfold maxEdgeLabels neg
  rw [TemporalForest.maxEdgeLabels_eq, TemporalForest.maxEdgeLabels_eq]
  refine Finset.sup_congr rfl fun v _ => ?_
  exact Finset.card_image_of_injective _ neg_injective

/-- Insert isolated singleton vertex `u`. -/
@[expose] def addSingleton (S : DynamicTemporalForestState V) (u : V) :
    DynamicTemporalForestState V where
  F :=
    { forest := S.F.forest.addSingleton u
      labels := S.F.labels
      labels_empty_of_root := fun v hv => by
        rw [RootedForest.parent_addSingleton] at hv
        exact S.F.labels_empty_of_root v hv }
  edges_nonempty v p hp := by
    rw [RootedForest.parent_addSingleton] at hp
    exact S.edges_nonempty v p hp

@[simp] theorem addSingleton_F_forest (S : DynamicTemporalForestState V) (u : V) :
    (S.addSingleton u).F.forest = S.F.forest.addSingleton u := rfl

@[simp] theorem addSingleton_F_labels (S : DynamicTemporalForestState V) (u : V) :
    (S.addSingleton u).F.labels = S.F.labels := rfl

/-- Delete isolated singleton vertex `u` (no-op if invalid). -/
@[expose] noncomputable def delSingleton (S : DynamicTemporalForestState V) (u : V) :
    DynamicTemporalForestState V :=
  @dite _ (u ∈ S.F.forest.verts ∧ S.F.forest.parent u = none ∧
      ∀ x, S.F.forest.parent x ≠ some u) (Classical.propDecidable _)
    (fun h =>
      { F :=
          { forest := S.F.forest.delSingleton u h.2.2
            labels := S.F.labels
            labels_empty_of_root := fun v hv => by
              by_cases hvu : v = u
              · subst hvu; exact S.F.labels_empty_of_root v h.2.1
              · rw [RootedForest.parent_delSingleton] at hv
                simp only [hvu, ↓reduceIte] at hv
                exact S.F.labels_empty_of_root v hv }
        edges_nonempty := fun v p hp => by
          by_cases hvu : v = u
          · simp [RootedForest.parent_delSingleton, hvu] at hp
          · simp only [RootedForest.parent_delSingleton, hvu, ↓reduceIte] at hp
            exact S.edges_nonempty v p hp })
    (fun _ => S)

/-- Insert label `ℓ` onto existing edge `e_u = (u, p(u))` (no-op if `u` is a root). -/
@[expose] def addLabel (S : DynamicTemporalForestState V) (u : V) (ℓ : ℤ) :
    DynamicTemporalForestState V :=
  if h : S.F.forest.parent u ≠ none then
    { F :=
        { forest := S.F.forest
          labels := fun x => if x = u then insert ℓ (S.F.labels u) else S.F.labels x
          labels_empty_of_root := fun x hx => by
            have hxu : x ≠ u := fun heq => h (heq ▸ hx)
            simp [hxu, S.F.labels_empty_of_root x hx] }
      edges_nonempty := fun v p hp => by
        by_cases hvu : v = u
        · subst hvu; simp
        · simp [hvu, S.edges_nonempty v p hp] }
  else S

/-- Delete label `ℓ` from edge `e_u` when `|(S.F.labels u).erase ℓ| ≥ 1` (no-op otherwise). -/
@[expose] def delLabel (S : DynamicTemporalForestState V) (u : V) (ℓ : ℤ) :
    DynamicTemporalForestState V :=
  if h : S.F.forest.parent u ≠ none ∧ ((S.F.labels u).erase ℓ).Nonempty then
    { F :=
        { forest := S.F.forest
          labels := fun x => if x = u then (S.F.labels u).erase ℓ else S.F.labels x
          labels_empty_of_root := fun x hx => by
            have hxu : x ≠ u := fun heq => h.1 (heq ▸ hx)
            simp [hxu, S.F.labels_empty_of_root x hx] }
      edges_nonempty := fun v p hp => by
        by_cases hvu : v = u
        · subst hvu; simp [h.2]
        · simp [hvu, S.edges_nonempty v p hp] }
  else S

/-- Link root `u` to vertex `v` in a different tree with singleton `{ℓ}` (no-op if invalid). -/
@[expose] noncomputable def link (S : DynamicTemporalForestState V) (u v : V) (ℓ : ℤ) :
    DynamicTemporalForestState V :=
  if h : u ∈ S.F.forest.verts ∧ v ∈ S.F.forest.verts ∧ S.F.forest.parent u = none ∧
      S.F.forest.rootOf u ≠ S.F.forest.rootOf v then
    { F :=
        { forest := S.F.forest.link u v h.1 h.2.1 h.2.2.1 h.2.2.2
          labels := fun x => if x = u then {ℓ} else S.F.labels x
          labels_empty_of_root := fun x hx => by
            rw [RootedForest.parent_link] at hx
            by_cases hxu : x = u
            · simp [hxu] at hx
            · simp only [hxu, ↓reduceIte] at hx ⊢
              exact S.F.labels_empty_of_root x hx }
      edges_nonempty := fun x p hp => by
        rw [RootedForest.parent_link] at hp
        by_cases hxu : x = u
        · subst hxu; simp
        · simp only [hxu, ↓reduceIte] at hp ⊢
          exact S.edges_nonempty x p hp }
  else S

/-- Cut edge `e_u = (u, p(u))`, clearing its labels (no-op if `u` is a root). -/
@[expose] def cut (S : DynamicTemporalForestState V) (u : V) :
    DynamicTemporalForestState V :=
  if _h : S.F.forest.parent u ≠ none then
    { F :=
        { forest := S.F.forest.cut u
          labels := fun x => if x = u then ∅ else S.F.labels x
          labels_empty_of_root := fun x hx => by
            rw [RootedForest.parent_cut] at hx
            by_cases hxu : x = u
            · simp [hxu]
            · simp only [hxu, ↓reduceIte] at hx ⊢
              exact S.F.labels_empty_of_root x hx }
      edges_nonempty := fun x p hp => by
        rw [RootedForest.parent_cut] at hp
        by_cases hxu : x = u
        · simp [hxu] at hp
        · simp only [hxu, ↓reduceIte] at hp ⊢
          exact S.edges_nonempty x p hp }
  else S

theorem neg_addSingleton (S : DynamicTemporalForestState V) (u : V) :
    (S.addSingleton u).neg = S.neg.addSingleton u := by
  ext <;> rfl

private theorem dite_true_eq {α : Sort*} {p : Prop} {inst : Decidable p} {t : p → α} {e : ¬p → α}
    (h : p) : (@dite α p inst t e) = t h := by
  split
  · rfl
  · rename_i hn; exact (hn h).elim

private theorem dite_false_eq {α : Sort*} {p : Prop} {inst : Decidable p} {t : p → α} {e : ¬p → α}
    (h : ¬p) : (@dite α p inst t e) = e h := by
  split
  · rename_i hp; exact (h hp).elim
  · rfl

theorem delSingleton_F_forest_of_valid (S : DynamicTemporalForestState V) {u : V}
    (h : u ∈ S.F.forest.verts ∧ S.F.forest.parent u = none ∧
      ∀ x, S.F.forest.parent x ≠ some u) :
    (S.delSingleton u).F.forest = S.F.forest.delSingleton u h.2.2 := by
  unfold delSingleton; rw [dite_true_eq h]

theorem delSingleton_F_labels_of_valid (S : DynamicTemporalForestState V) {u : V}
    (h : u ∈ S.F.forest.verts ∧ S.F.forest.parent u = none ∧
      ∀ x, S.F.forest.parent x ≠ some u) :
    (S.delSingleton u).F.labels = S.F.labels := by
  unfold delSingleton; rw [dite_true_eq h]

theorem addLabel_F_forest_of_ne (S : DynamicTemporalForestState V) {u : V} (ℓ : ℤ)
    (h : S.F.forest.parent u ≠ none) : (S.addLabel u ℓ).F.forest = S.F.forest := by
  unfold addLabel; rw [dite_true_eq h]

theorem addLabel_F_labels_of_ne (S : DynamicTemporalForestState V) {u : V} (ℓ : ℤ)
    (h : S.F.forest.parent u ≠ none) (x : V) :
    (S.addLabel u ℓ).F.labels x = if x = u then insert ℓ (S.F.labels u) else S.F.labels x := by
  unfold addLabel; rw [dite_true_eq h]

theorem delLabel_F_forest_of_valid (S : DynamicTemporalForestState V) {u : V} {ℓ : ℤ}
    (h : S.F.forest.parent u ≠ none ∧ ((S.F.labels u).erase ℓ).Nonempty) :
    (S.delLabel u ℓ).F.forest = S.F.forest := by
  unfold delLabel; rw [dite_true_eq h]

theorem delLabel_F_labels_of_valid (S : DynamicTemporalForestState V) {u : V} {ℓ : ℤ}
    (h : S.F.forest.parent u ≠ none ∧ ((S.F.labels u).erase ℓ).Nonempty) (x : V) :
    (S.delLabel u ℓ).F.labels x = if x = u then (S.F.labels u).erase ℓ else S.F.labels x := by
  unfold delLabel; rw [dite_true_eq h]

theorem link_F_forest_of_valid (S : DynamicTemporalForestState V) {u v : V} (ℓ : ℤ)
    (h : u ∈ S.F.forest.verts ∧ v ∈ S.F.forest.verts ∧ S.F.forest.parent u = none ∧
      S.F.forest.rootOf u ≠ S.F.forest.rootOf v) :
    (S.link u v ℓ).F.forest = S.F.forest.link u v h.1 h.2.1 h.2.2.1 h.2.2.2 := by
  unfold link; rw [dite_true_eq h]

theorem link_F_labels_of_valid (S : DynamicTemporalForestState V) {u v : V} (ℓ : ℤ)
    (h : u ∈ S.F.forest.verts ∧ v ∈ S.F.forest.verts ∧ S.F.forest.parent u = none ∧
      S.F.forest.rootOf u ≠ S.F.forest.rootOf v) (x : V) :
    (S.link u v ℓ).F.labels x = if x = u then {ℓ} else S.F.labels x := by
  unfold link; rw [dite_true_eq h]

theorem cut_F_forest_of_ne (S : DynamicTemporalForestState V) {u : V}
    (h : S.F.forest.parent u ≠ none) : (S.cut u).F.forest = S.F.forest.cut u := by
  unfold cut; rw [dite_true_eq h]

theorem cut_F_labels_of_ne (S : DynamicTemporalForestState V) {u : V}
    (h : S.F.forest.parent u ≠ none) (x : V) :
    (S.cut u).F.labels x = if x = u then ∅ else S.F.labels x := by
  unfold cut; rw [dite_true_eq h]

theorem neg_delSingleton (S : DynamicTemporalForestState V) (u : V) :
    (S.delSingleton u).neg = S.neg.delSingleton u := by
  unfold delSingleton neg
  by_cases h : u ∈ S.F.forest.verts ∧ S.F.forest.parent u = none ∧
      ∀ x, S.F.forest.parent x ≠ some u
  · have h' : u ∈ S.F.neg.forest.verts ∧ S.F.neg.forest.parent u = none ∧
        ∀ x, S.F.neg.forest.parent x ≠ some u := h
    rw [dite_true_eq h, dite_true_eq h']
    apply DynamicTemporalForestState.ext; apply TemporalForest.ext
    · apply RootedForest.ext
      · simp [RootedForest.verts_delSingleton]
      · simp
    · rfl
  · have h' : ¬(u ∈ S.F.neg.forest.verts ∧ S.F.neg.forest.parent u = none ∧
        ∀ x, S.F.neg.forest.parent x ≠ some u) := h
    rw [dite_false_eq h, dite_false_eq h']

theorem neg_addLabel (S : DynamicTemporalForestState V) (u : V) (ℓ : ℤ) :
    (S.addLabel u ℓ).neg = S.neg.addLabel u (-ℓ) := by
  unfold addLabel neg
  by_cases h : S.F.forest.parent u ≠ none
  · have h' : S.F.neg.forest.parent u ≠ none := h
    rw [dite_true_eq h, dite_true_eq h']
    apply DynamicTemporalForestState.ext; apply TemporalForest.ext
    · rfl
    · funext v; simp only [TemporalForest.neg_labels]; by_cases hvu : v = u <;> simp [hvu]
  · have h' : ¬S.F.neg.forest.parent u ≠ none := h
    rw [dite_false_eq h, dite_false_eq h']

theorem neg_delLabel (S : DynamicTemporalForestState V) (u : V) (ℓ : ℤ) :
    (S.delLabel u ℓ).neg = S.neg.delLabel u (-ℓ) := by
  have himg : ((S.F.labels u).erase ℓ).image (fun z => -z) =
      (S.F.neg.labels u).erase (-ℓ) := by
    ext z; simp only [TemporalForest.neg_labels, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩; exact ⟨fun h => hk1 (neg_injective h), k, hk2, rfl⟩
    · rintro ⟨hz, k, hk, rfl⟩; exact ⟨k, ⟨fun h => hz (by rw [h]), hk⟩, rfl⟩
  have hne_iff : ((S.F.labels u).erase ℓ).Nonempty ↔
      ((S.F.neg.labels u).erase (-ℓ)).Nonempty := by
    rw [← himg]; exact Finset.image_nonempty.symm
  unfold delLabel neg
  by_cases h : S.F.forest.parent u ≠ none ∧ ((S.F.labels u).erase ℓ).Nonempty
  · have h' : S.F.neg.forest.parent u ≠ none ∧ ((S.F.neg.labels u).erase (-ℓ)).Nonempty :=
      ⟨h.1, hne_iff.mp h.2⟩
    rw [dite_true_eq h, dite_true_eq h']
    apply DynamicTemporalForestState.ext; apply TemporalForest.ext
    · rfl
    · funext v; simp only [TemporalForest.neg_labels]
      by_cases hvu : v = u
      · subst hvu; simp only [↓reduceIte]; exact himg
      · simp [hvu]
  · have h' : ¬(S.F.neg.forest.parent u ≠ none ∧ ((S.F.neg.labels u).erase (-ℓ)).Nonempty) :=
      fun ⟨h1, h2⟩ => h ⟨h1, hne_iff.mpr h2⟩
    rw [dite_false_eq h, dite_false_eq h']

theorem neg_link (S : DynamicTemporalForestState V) (u v : V) (ℓ : ℤ) :
    (S.link u v ℓ).neg = S.neg.link u v (-ℓ) := by
  unfold link neg
  by_cases h : u ∈ S.F.forest.verts ∧ v ∈ S.F.forest.verts ∧ S.F.forest.parent u = none ∧
      S.F.forest.rootOf u ≠ S.F.forest.rootOf v
  · have h' : u ∈ S.F.neg.forest.verts ∧ v ∈ S.F.neg.forest.verts ∧ S.F.neg.forest.parent u = none ∧
        S.F.neg.forest.rootOf u ≠ S.F.neg.forest.rootOf v := h
    rw [dite_true_eq h, dite_true_eq h']
    apply DynamicTemporalForestState.ext; apply TemporalForest.ext
    · apply RootedForest.ext
      · simp [RootedForest.verts_link]
      · simp
    · funext x; simp only [TemporalForest.neg_labels]; by_cases hxu : x = u <;> simp [hxu]
  · have h' : ¬(u ∈ S.F.neg.forest.verts ∧ v ∈ S.F.neg.forest.verts ∧
        S.F.neg.forest.parent u = none ∧ S.F.neg.forest.rootOf u ≠ S.F.neg.forest.rootOf v) := h
    rw [dite_false_eq h, dite_false_eq h']

theorem neg_cut (S : DynamicTemporalForestState V) (u : V) :
    (S.cut u).neg = S.neg.cut u := by
  unfold cut neg
  by_cases h : S.F.forest.parent u ≠ none
  · have h' : S.F.neg.forest.parent u ≠ none := h
    rw [dite_true_eq h, dite_true_eq h']
    apply DynamicTemporalForestState.ext; apply TemporalForest.ext
    · rfl
    · funext x; simp only [TemporalForest.neg_labels]; by_cases hxu : x = u <;> simp [hxu]
  · have h' : ¬S.F.neg.forest.parent u ≠ none := h
    rw [dite_false_eq h, dite_false_eq h']

end DynamicTemporalForestState

section DynamicBlockSize

variable {V : Type} [LinearOrder V]

/-- Maximum size `B_max = max_v |ℬ_v|` of any sibling block in `F`. -/
def DynamicTemporalForestState.maxBlockSize (S : DynamicTemporalForestState V) : ℕ :=
  S.F.forest.verts.sup fun v => (auxBlock S.F v).card

theorem DynamicTemporalForestState.card_auxBlock_le_maxBlockSize
    (S : DynamicTemporalForestState V) {v : V} (hv : v ∈ S.F.forest.verts) :
    (auxBlock S.F v).card ≤ S.maxBlockSize :=
  Finset.le_sup (f := fun x => (auxBlock S.F x).card) hv

theorem DynamicTemporalForestState.maxBlockSize_neg (S : DynamicTemporalForestState V) :
    S.neg.maxBlockSize = S.maxBlockSize := by
  unfold maxBlockSize neg
  refine Finset.sup_congr rfl fun v _ => ?_
  have himg : auxBlock S.F.neg v =
      (auxBlock S.F v).image (fun a : AuxNode V => (⟨-a.time, a.vertex⟩ : AuxNode V)) := by
    ext ⟨t, x⟩
    simp only [mem_auxBlock_iff, TemporalForest.neg_forest, TemporalForest.neg_labels,
      Finset.mem_image]
    constructor
    · rintro ⟨hp, ⟨ℓ, hℓ, rfl⟩⟩
      exact ⟨⟨ℓ, x⟩, ⟨hp, hℓ⟩, rfl⟩
    · rintro ⟨⟨ℓ, y⟩, ⟨hp, hℓ⟩, h⟩
      cases h
      exact ⟨hp, ⟨ℓ, hℓ, rfl⟩⟩
  rw [himg]
  exact Finset.card_image_of_injective _ fun ⟨t₁, x₁⟩ ⟨t₂, x₂⟩ h => by
    have ht : -t₁ = -t₂ := congrArg AuxNode.time h
    have hx : x₁ = x₂ := congrArg AuxNode.vertex h
    exact AuxNode.ext (neg_injective ht) hx

end DynamicBlockSize

/-! ### Single-Copy Dynamic Forest Lower Spec & Invariant (`main.tex:346-356`) -/

section DynamicCopy

/-- Single-copy lower spec for a dynamic temporal forest:
`(auxF : dwfSpec (AuxNode V)) × (dictD × dictB)`. -/
noncomputable abbrev dynCopyLowerSpec (V : Type) [LinearOrder V] :
    StateTransitionSpec.{0, 0, 0} :=
  product (dwfSpec (AuxNode V)) (product (avlDictSpec V ℤ) (avlDictSpec V (AuxNode V)))

/-- Lower charge for a single dynamic-forest copy. -/
@[expose] noncomputable def dynCopyCharge (V : Type) [LinearOrder V] :
    (dynCopyLowerSpec V).State → (dynCopyLowerSpec V).Op → ℕ :=
  productCharge (dwfCharge (K := AuxNode V))
    (productCharge (avlDictCharge (I := V) (K := ℤ)) (avlDictCharge (I := V) (K := AuxNode V)))

/-- Linear space measure for a single dynamic-forest copy:
`|V(auxF)| + |nodes(dictD)| + |nodes(dictB)| ≤ 3 * M`. -/
@[expose] def dynCopySpace (V : Type) [LinearOrder V]
    (e : (dynCopyLowerSpec V).State) : ℕ :=
  dwfSpace e.1 + e.2.1.totalNodes + e.2.2.totalNodes

/-- Concrete lower implementation for a single dynamic-forest copy. -/
noncomputable def dynCopyImpl (V : Type) [LinearOrder V] :=
  productImpl (dwfSemanticImpl (AuxNode V))
    (productImpl (avlDictImpl V ℤ) (avlDictImpl V (AuxNode V)))

theorem dynCopyImpl_bound (V : Type) [LinearOrder V] :
    Bound (dynCopyImpl V) id (dynCopyCharge V) :=
  productBound (dwfSemanticImpl_bound (AuxNode V))
    (productBound (avlDict_nodeVisitBound V ℤ) (avlDict_nodeVisitBound V (AuxNode V)))

variable {V : Type} [LinearOrder V]

/-- Single-copy invariant coupling `(auxF, dictD, dictB)` to `F : TemporalForest V`. -/
@[expose] def dynCopyInv (F : TemporalForest V) (e : (dynCopyLowerSpec V).State) : Prop :=
  e.1 = WeightedRootedForest.ofAuxForest F ∧
  (∀ v, e.2.1.setAt v = F.labels v) ∧
  (∀ v, e.2.2.setAt v = auxBlock F v)

theorem dynCopySpace_le {F : TemporalForest V} {e : (dynCopyLowerSpec V).State}
    (hi : dynCopyInv F e) : dynCopySpace V e ≤ 3 * F.totalLabels := by
  obtain ⟨h1, hD, hB⟩ := hi
  unfold dynCopySpace
  rw [dwfSpace_eq_card, h1, AVLDictFamilyState.totalNodes_eq_sum_card,
    AVLDictFamilyState.totalNodes_eq_sum_card]
  have haux : (WeightedRootedForest.ofAuxForest F).forest.verts.card = F.totalLabels := by
    change (auxForest F).verts.card = F.totalLabels
    rw [auxForest_verts, auxNodes_card]
  have hD_le : e.2.1.keys.sum (fun v => (e.2.1.setAt v).card) ≤ F.totalLabels := by
    rw [TemporalForest.totalLabels_eq]
    calc e.2.1.keys.sum (fun v => (e.2.1.setAt v).card)
        = (e.2.1.keys ∩ F.forest.verts).sum (fun v => (F.labels v).card) := by
          rw [Finset.sum_subset Finset.inter_subset_left]
          · exact Finset.sum_congr rfl fun v _ => by rw [hD v]
          · intro v hv hnot
            have hvF : v ∉ F.forest.verts := fun h => hnot (Finset.mem_inter.mpr ⟨hv, h⟩)
            rw [F.labels_empty_of_root v (F.forest.parent_of_notMem v hvF), Finset.card_empty]
      _ ≤ F.forest.verts.sum (fun v => (F.labels v).card) :=
          Finset.sum_le_sum_of_subset Finset.inter_subset_right
  have hB_le : e.2.2.keys.sum (fun v => (e.2.2.setAt v).card) ≤ F.totalLabels := by
    have hdisj : ∀ x ∈ e.2.2.keys, ∀ y ∈ e.2.2.keys, x ≠ y →
        Disjoint (auxBlock F x) (auxBlock F y) := by
      intro x _ y _ hxy
      rw [Finset.disjoint_left]
      intro a hax hay
      rw [mem_auxBlock_iff] at hax hay
      rw [hax.1] at hay
      exact hxy (Option.some.inj hay.1)
    have hsum : e.2.2.keys.sum (fun v => (e.2.2.setAt v).card) =
        (e.2.2.keys.biUnion (auxBlock F)).card := by
      rw [Finset.card_biUnion hdisj]
      exact Finset.sum_congr rfl fun v _ => by rw [hB v]
    rw [hsum, ← auxNodes_card F]
    refine Finset.card_le_card fun a ha => ?_
    rcases Finset.mem_biUnion.mp ha with ⟨v, _, hav⟩
    rw [mem_auxBlock_iff] at hav
    exact (mem_auxNodes_iff F).mpr ⟨F.forest.mem_of_parent_some hav.1, hav.2⟩
  omega

/-- Subforest intermediate invariant during Phase 2–3 updates on a single dynamic copy. -/
@[expose] def dynCopySubforestInv (F : TemporalForest V) (U : Finset (AuxNode V))
    (e : (dynCopyLowerSpec V).State) : Prop :=
  e.1.forest.verts = auxNodes F ∧
  (∀ x, e.1.forest.parent x = if x ∈ U then none else auxSigma F x) ∧
  (∀ x, e.1.weight x = if x ∈ U then 0 else (WeightedRootedForest.ofAuxForest F).weight x) ∧
  (∀ v, e.2.1.setAt v = F.labels v) ∧
  (∀ v, e.2.2.setAt v = auxBlock F v)

theorem dynCopySubforestInv_empty {F : TemporalForest V} {e : (dynCopyLowerSpec V).State}
    (h : dynCopySubforestInv F ∅ e) : dynCopyInv F e := by
  obtain ⟨hv, hp, hw, hD, hB⟩ := h
  refine ⟨?_, hD, hB⟩
  apply WeightedRootedForest.ext
  · apply RootedForest.ext
    · rw [hv]; exact (auxForest_verts F).symm
    · funext x
      have hpx := hp x
      simp only [Finset.notMem_empty, ↓reduceIte] at hpx
      rw [hpx]; exact (auxForest_parent F x).symm
  · funext x
    have hwx := hw x
    simpa only [Finset.notMem_empty, ↓reduceIte] using hwx

/-! #### Component Call Wrappers & `CostHoare` Helpers -/

/-- Call an operation on `auxF` inside `dynCopyLowerSpec V`. -/
@[expose] noncomputable def dcAux (o : DynamicWeightedForestOp (AuxNode V)) :
    (dynCopyLowerSpec V).Client o.Result :=
  (dynCopyLowerSpec V).call (Sum.inl o)

/-- Call an operation on `dictD` inside `dynCopyLowerSpec V`. -/
@[expose] noncomputable def dcDictD (o : AVLDictFamilyOp V ℤ) :
    (dynCopyLowerSpec V).Client o.Result :=
  (dynCopyLowerSpec V).call (Sum.inr (Sum.inl o))

/-- Call an operation on `dictB` inside `dynCopyLowerSpec V`. -/
@[expose] noncomputable def dcDictB (o : AVLDictFamilyOp V (AuxNode V)) :
    (dynCopyLowerSpec V).Client o.Result :=
  (dynCopyLowerSpec V).call (Sum.inr (Sum.inr o))

theorem dcAux_costHoare (o : DynamicWeightedForestOp (AuxNode V))
    (P : (dynCopyLowerSpec V).State → Prop)
    (Q : o.Result → (dynCopyLowerSpec V).State → Prop)
    (B : (dynCopyLowerSpec V).State → ℕ)
    (h : ∀ e, P e → dwfValid e.1 o ∧
      Q (dwfStep e.1 o).2 ((dwfStep e.1 o).1, e.2) ∧ dwfCharge e.1 o ≤ B e) :
    StateTransitionSpec.CostHoare (dynCopyCharge V) P (dcAux o) Q B :=
  (StateTransitionSpec.CostHoare.call_ofFn (D := dynCopyLowerSpec V) (charge := dynCopyCharge V)
    (Sum.inl o) (fun e hP => ⟨(h e hP).1, (h e hP).2.1⟩)).consequence
    (fun _ hP => hP) (fun _ _ hq => hq) (fun e hP => (h e hP).2.2)

theorem dcDictD_costHoare (o : AVLDictFamilyOp V ℤ)
    (P : (dynCopyLowerSpec V).State → Prop)
    (Q : o.Result → (dynCopyLowerSpec V).State → Prop)
    (B : (dynCopyLowerSpec V).State → ℕ)
    (h : ∀ e, P e → Q (avlDictStep e.2.1 o).2 (e.1, ((avlDictStep e.2.1 o).1, e.2.2)) ∧
      avlDictCharge e.2.1 o ≤ B e) :
    StateTransitionSpec.CostHoare (dynCopyCharge V) P (dcDictD o) Q B :=
  (StateTransitionSpec.CostHoare.call_ofFn (D := dynCopyLowerSpec V) (charge := dynCopyCharge V)
    (Sum.inr (Sum.inl o)) (fun e hP => ⟨trivial, (h e hP).1⟩)).consequence
    (fun _ hP => hP) (fun _ _ hq => hq) (fun e hP => (h e hP).2)

theorem dcDictB_costHoare (o : AVLDictFamilyOp V (AuxNode V))
    (P : (dynCopyLowerSpec V).State → Prop)
    (Q : o.Result → (dynCopyLowerSpec V).State → Prop)
    (B : (dynCopyLowerSpec V).State → ℕ)
    (h : ∀ e, P e → Q (avlDictStep e.2.2 o).2 (e.1, (e.2.1, (avlDictStep e.2.2 o).1)) ∧
      avlDictCharge e.2.2 o ≤ B e) :
    StateTransitionSpec.CostHoare (dynCopyCharge V) P (dcDictB o) Q B :=
  (StateTransitionSpec.CostHoare.call_ofFn (D := dynCopyLowerSpec V) (charge := dynCopyCharge V)
    (Sum.inr (Sum.inr o)) (fun e hP => ⟨trivial, (h e hP).1⟩)).consequence
    (fun _ hP => hP) (fun _ _ hq => hq) (fun e hP => (h e hP).2)

/-! #### Upward EA Query (`main.tex:445-447`, `O(log M)`) -/

private noncomputable def dynCopyUpwardEAStep (u : V) (steps : ℕ) (q : ℤ → Bool) :
    (dynCopyLowerSpec V).Client ExtInt := do
  let ℓOpt ← dcDictD (.minSuffix u q)
  match ℓOpt with
  | none => pure ⊤
  | some ℓ => do
    let anc ← dcAux (.weightedLA ⟨ℓ, u⟩ steps)
    pure (match anc with | none => ⊤ | some a => ofInt a.time)

/-- Single-copy upward EA query given vertex `u`, hop count `steps = depth u - depth v - 1`,
and departure time `t` (`main.tex:447`). -/
noncomputable def dynCopyUpwardEA (u : V) (steps : ℕ) (t : ExtInt) :
    (dynCopyLowerSpec V).Client ExtInt :=
  WithTop.recTopCoe (pure (⊤ : ExtInt))
    (WithBot.recBotCoe
      (dynCopyUpwardEAStep u steps (fun _ => true))
      (fun z => dynCopyUpwardEAStep u steps (fun x => decide (z ≤ x))))
    t

/-- Exact state-preserving single-copy upward EA specification (`O(log M)`). -/
theorem dynCopyUpwardEA_spec_eq (F : TemporalForest V) {u v : V}
    (hanc : F.forest.IsProperAncestor v u) (t : ExtInt) (e₀ : (dynCopyLowerSpec V).State)
    (hi_e : dynCopyInv F e₀) :
    StateTransitionSpec.CostHoare (dynCopyCharge V)
      (fun e => e = e₀)
      (dynCopyUpwardEA u (F.forest.depth u - F.forest.depth v - 1) t)
      (fun res e' => res = EA F u v t ∧ e' = e₀)
      (fun _ => 3 * logBound F.totalLabels) := by
  have hcard_u : (F.labels u).card ≤ F.totalLabels := by
    rw [TemporalForest.totalLabels_eq]
    obtain ⟨p, hpu, _⟩ := F.forest.parent_some_of_isProperAncestor hanc
    exact Finset.single_le_sum (f := fun x => (F.labels x).card) (fun _ _ => Nat.zero_le _)
      (F.forest.mem_of_parent_some hpu)
  have hcard_aux : e₀.1.forest.verts.card = F.totalLabels := by
    rw [hi_e.1]; change (auxForest F).verts.card = _; rw [auxForest_verts, auxNodes_card]
  have hstep_body : ∀ (q : ℤ → Bool)
      (hext : (match avlMinSuffix q (e₀.2.1.trees u) with
         | none => (⊤ : ExtInt)
         | some ℓ => ofInt ℓ) = extSucc (F.labels u) t),
      StateTransitionSpec.CostHoare (dynCopyCharge V)
        (fun e => e = e₀)
        (dynCopyUpwardEAStep u (F.forest.depth u - F.forest.depth v - 1) q)
        (fun res e' => res = EA F u v t ∧ e' = e₀)
        (fun _ => 3 * logBound F.totalLabels) := by
    intro q hext
    unfold dynCopyUpwardEAStep
    let ℓOpt := avlMinSuffix q (e₀.2.1.trees u)
    have h1 : StateTransitionSpec.CostHoare (dynCopyCharge V) (fun e => e = e₀)
        (dcDictD (.minSuffix u q)) (fun a e => a = ℓOpt ∧ e = e₀)
        (fun _ => 2 * logBound F.totalLabels) :=
      dcDictD_costHoare _ _ _ _ fun e he => by
        subst e
        refine ⟨⟨rfl, rfl⟩, ?_⟩
        rw [avlDictCharge_minSuffix, hi_e.2.1 u]
        exact Nat.mul_le_mul_left 2 (logBound_mono hcard_u)
    refine costHoare_bind_val h1 (next := fun _ => logBound F.totalLabels) ?_
      (fun _ _ _ _ => by omega)
    have hlem := lemma_correctness_ea_query F hanc t
    cases hℓ : ℓOpt with
    | none =>
      have hsucc : (⊤ : ExtInt) = extSucc (F.labels u) t := by
        simpa only [ℓOpt, hℓ] using hext
      refine (StateTransitionSpec.CostHoare.pure ⊤ fun e he => ?_).consequence
        (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
      subst e
      exact ⟨(hlem.1 hsucc.symm).symm, rfl⟩
    | some ℓ =>
      have hsucc : ofInt ℓ = extSucc (F.labels u) t := by
        simpa only [ℓOpt, hℓ] using hext
      obtain ⟨hnone, hsome⟩ := hlem.2 ℓ hsucc.symm
      let ancVal := weightedLA F ⟨ℓ, u⟩ (F.forest.depth u - F.forest.depth v - 1)
      have ha : StateTransitionSpec.CostHoare (dynCopyCharge V) (fun e => e = e₀)
          (dcAux (.weightedLA ⟨ℓ, u⟩ (F.forest.depth u - F.forest.depth v - 1)))
          (fun a e => a = ancVal ∧ e = e₀) (fun _ => logBound F.totalLabels) :=
        dcAux_costHoare _ _ _ _ fun e he => by
          subst e
          refine ⟨trivial, ⟨?_, rfl⟩, by rw [dwfCharge_eq_logBound, hcard_aux]⟩
          rw [dwfStep_weightedLA, hi_e.1, WeightedRootedForest.ofAuxForest_weightedLA]
      refine costHoare_bind_val ha (next := fun _ => 0) ?_ (fun _ _ _ _ => by omega)
      refine StateTransitionSpec.CostHoare.pure _ fun e he => ?_
      subst e
      refine ⟨?_, rfl⟩
      cases hanc_eq : ancVal with
      | none => exact (hnone hanc_eq).symm
      | some a => exact (hsome a hanc_eq).2.2.symm
  cases t using extInt_cases with
  | htop =>
    unfold dynCopyUpwardEA
    simp only [WithTop.recTopCoe_top]
    refine (StateTransitionSpec.CostHoare.pure ⊤ fun e he => ?_).consequence
      (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
    exact ⟨(EA_top F u v).symm, he⟩
  | hbot =>
    have hprog : dynCopyUpwardEA u (F.forest.depth u - F.forest.depth v - 1) ⊥ =
        dynCopyUpwardEAStep u (F.forest.depth u - F.forest.depth v - 1) (fun _ => true) := by
      unfold dynCopyUpwardEA
      rw [← WithTop.coe_bot, WithTop.recTopCoe_coe, WithBot.recBotCoe_bot]
    rw [hprog]
    refine hstep_body (fun _ => true) ?_
    rw [avlMinSuffix_eq_min _ (fun _ _ _ _ => rfl) (e₀.2.1.valid u).ordered]
    have hfilt : (e₀.2.1.trees u).elements.filter (fun _ => true = true) = F.labels u := by
      have := hi_e.2.1 u; rw [AVLDictFamilyState.setAt_eq_elements] at this; simpa using this
    rw [hfilt, extSucc_bot]
    cases (F.labels u).min <;> rfl
  | hfin z =>
    have hprog : dynCopyUpwardEA u (F.forest.depth u - F.forest.depth v - 1) (ofInt z) =
        dynCopyUpwardEAStep u (F.forest.depth u - F.forest.depth v - 1)
          (fun x => decide (z ≤ x)) := rfl
    rw [hprog]
    have hmono : ∀ x y : ℤ, x ≤ y → decide (z ≤ x) = true → decide (z ≤ y) = true := by
      intro x y hxy hx; simp only [decide_eq_true_eq] at hx ⊢; omega
    refine hstep_body (fun x => decide (z ≤ x)) ?_
    rw [avlMinSuffix_eq_min _ hmono (e₀.2.1.valid u).ordered]
    have hfilt : (e₀.2.1.trees u).elements.filter (fun x => decide (z ≤ x) = true) =
        (F.labels u).filter (fun x => z ≤ x) := by
      have := hi_e.2.1 u; rw [AVLDictFamilyState.setAt_eq_elements] at this; ext x; simp [← this]
    rw [hfilt, min_filter_le_eq_finsetSucc, extSucc_ofInt]
    cases finsetSucc (F.labels u) z <;> rfl

theorem dynCopyUpwardEA_spec (F : TemporalForest V) {u v : V}
    (hanc : F.forest.IsProperAncestor v u) (t : ExtInt) :
    StateTransitionSpec.CostHoare (dynCopyCharge V)
      (dynCopyInv F)
      (dynCopyUpwardEA u (F.forest.depth u - F.forest.depth v - 1) t)
      (fun res e' => res = EA F u v t ∧ dynCopyInv F e')
      (fun _ => 3 * logBound F.totalLabels) :=
  costHoare_of_pointwise fun e₀ hi_e =>
    (dynCopyUpwardEA_spec_eq F hanc t e₀ hi_e).consequence
      (fun _ h => h) (fun _ _ ⟨hr, he⟩ => ⟨hr, he ▸ hi_e⟩) (fun _ _ => le_rfl)

/-! #### Upward LD Query via `O(1)` BST Cursor Descent (`main.tex:460`, `O(log L · log M)`) -/

/-- Recursive `fuel`-step cursor descent in `D_u` for upward `LD(u, v, t)` (`main.tex:460`):
each step reads `cursorKey` (`O(1)`), runs `dynCopyUpwardEA` (`O(log M)`), and advances the
cursor left or right (`O(1)`). -/
noncomputable def dynCopyUpwardLDLoop (u : V) (steps : ℕ) (t : ExtInt) :
    ℕ → Option ℤ → (dynCopyLowerSpec V).Client (Option ℤ)
  | 0, best => pure best
  | fuel + 1, best => do
    let kOpt ← dcDictD .cursorKey
    match kOpt with
    | none => pure best
    | some ℓ => do
      let ea ← dynCopyUpwardEA u steps (ofInt ℓ)
      let ok := decide (ea ≤ t ∧ ea ≠ ⊤)
      dcDictD (.cursorStep ok)
      dynCopyUpwardLDLoop u steps t fuel (if ok then some ℓ else best)

/-- Full single-copy upward LD query (`main.tex:460`): `O(log L · log M)` worst-case time. -/
noncomputable def dynCopyUpwardLD (u : V) (steps : ℕ) (t : ExtInt) :
    (dynCopyLowerSpec V).Client ExtInt := do
  let h ← dcDictD (.height u)
  dcDictD (.cursorReset u)
  let best ← dynCopyUpwardLDLoop u steps t h none
  pure (match best with | none => ⊥ | some ℓ => ofInt ℓ)

private theorem dynCopyUpwardLDLoop_spec (F : TemporalForest V) {u v : V}
    (hanc : F.forest.IsProperAncestor v u) (t : ExtInt) :
    ∀ (fuel : ℕ) (best : Option ℤ) (cur : AVLTree ℤ),
      StateTransitionSpec.CostHoare (dynCopyCharge V)
        (fun e => dynCopyInv F e ∧ e.2.1.cursor = cur)
        (dynCopyUpwardLDLoop u (F.forest.depth u - F.forest.depth v - 1) t fuel best)
        (fun res e' =>
          res = avlCursorDescent
            (fun ℓ => decide (EA F u v (ofInt ℓ) ≤ t ∧ EA F u v (ofInt ℓ) ≠ ⊤)) fuel cur best ∧
          dynCopyInv F e')
        (fun _ => fuel * (3 * logBound F.totalLabels + 2)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro best cur
    exact (StateTransitionSpec.CostHoare.pure best fun _ h => ⟨rfl, h.1⟩).consequence
      (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
  | succ f ih =>
    intro best cur
    refine costHoare_of_pointwise fun e₀ ⟨hi_e, hcur⟩ => ?_
    unfold dynCopyUpwardLDLoop
    have hkey : StateTransitionSpec.CostHoare (dynCopyCharge V) (fun e => e = e₀)
        (dcDictD .cursorKey) (fun a e => a = avlCursorKey cur ∧ e = e₀) (fun _ => 1) :=
      dcDictD_costHoare _ _ _ _ fun e he => by
        subst e; exact ⟨⟨by simp [hcur], rfl⟩, le_rfl⟩
    cases hcur_eq : cur with
    | nil =>
      refine costHoare_bind_val (hcur_eq ▸ hkey) (next := fun _ => 0) ?_ (fun _ _ _ _ => ?_)
      · simp only [avlCursorKey_nil, avlCursorDescent_nil]
        exact StateTransitionSpec.CostHoare.pure best fun e he => ⟨rfl, he ▸ hi_e⟩
      · have hpos : 1 ≤ (f + 1) * (3 * logBound F.totalLabels + 2) :=
          Nat.mul_pos (Nat.succ_pos f) (by omega)
        omega
    | node a h l r =>
      let eaVal := EA F u v (ofInt a)
      let okVal := decide (eaVal ≤ t ∧ eaVal ≠ ⊤)
      refine costHoare_bind_val (hcur_eq ▸ hkey)
        (next := fun _ => 3 * logBound F.totalLabels + 1 + f * (3 * logBound F.totalLabels + 2))
        ?_ (fun _ _ _ _ => ?_)
      · simp only [avlCursorKey_node]
        have hea := dynCopyUpwardEA_spec_eq F hanc (ofInt a) e₀ hi_e
        refine costHoare_bind_val hea
          (next := fun _ => 1 + f * (3 * logBound F.totalLabels + 2)) ?_ (fun _ _ _ _ => by omega)
        have hstep : StateTransitionSpec.CostHoare (dynCopyCharge V) (fun e => e = e₀)
            (dcDictD (.cursorStep okVal))
            (fun _ e' =>
              dynCopyInv F e' ∧ e'.2.1.cursor = avlCursorStep okVal (AVLTree.node a h l r))
            (fun _ => 1) :=
          dcDictD_costHoare _ _ _ _ fun e he => by
            subst e
            refine ⟨⟨⟨hi_e.1, fun x => by simpa using hi_e.2.1 x, hi_e.2.2⟩, ?_⟩, le_rfl⟩
            simp [hcur, hcur_eq]
        refine costHoare_seq hstep (next := fun _ => f * (3 * logBound F.totalLabels + 2))
          ?_ (fun _ _ _ _ => by omega)
        refine (ih (if okVal then some a else best)
          (avlCursorStep okVal (AVLTree.node a h l r))).consequence
          (fun _ h => h) (fun res e' ⟨hres, hi'⟩ => ⟨?_, hi'⟩) (fun _ _ => le_rfl)
        rw [hres]
        simp only [avlCursorDescent_node, avlCursorStep_node, okVal, eaVal]
        split_ifs <;> rfl
      · have hmul : (f + 1) * (3 * logBound F.totalLabels + 2) =
            f * (3 * logBound F.totalLabels + 2) + (3 * logBound F.totalLabels + 2) := by
          rw [Nat.add_mul, Nat.one_mul]
        omega

theorem dynCopyUpwardLD_spec (F : TemporalForest V) {u v : V}
    (hanc : F.forest.IsProperAncestor v u) (t : ExtInt) :
    StateTransitionSpec.CostHoare (dynCopyCharge V)
      (dynCopyInv F)
      (dynCopyUpwardLD u (F.forest.depth u - F.forest.depth v - 1) t)
      (fun res e' => res = LD F u v t ∧ dynCopyInv F e')
      (fun _ => 12 * logBound F.maxEdgeLabels * logBound F.totalLabels) := by
  unfold dynCopyUpwardLD
  refine costHoare_of_pointwise fun e₀ hi_e => ?_
  let hVal := (e₀.2.1.trees u).cachedHeight
  have hL_u : (F.labels u).card ≤ F.maxEdgeLabels := by
    rw [TemporalForest.maxEdgeLabels_eq]
    obtain ⟨p, hpu, _⟩ := F.forest.parent_some_of_isProperAncestor hanc
    exact Finset.le_sup (f := fun x => (F.labels x).card) (F.forest.mem_of_parent_some hpu)
  have hh_le : hVal ≤ 2 * logBound F.maxEdgeLabels := by
    have h1 := (e₀.2.1.valid u).cachedHeight_le_two_mul_log
    have h2 : (e₀.2.1.trees u).elements = F.labels u := hi_e.2.1 u
    rw [h2] at h1
    have h3 : Nat.log 2 ((F.labels u).card + 1) ≤ Nat.log 2 (F.maxEdgeLabels + 1) :=
      Nat.log_mono_right (Nat.add_le_add_right hL_u 1)
    rw [logBound_eq]
    dsimp only [hVal]
    omega
  have hs1 : StateTransitionSpec.CostHoare (dynCopyCharge V) (fun e => e = e₀)
      (dcDictD (.height u)) (fun a e => a = hVal ∧ e = e₀) (fun _ => 1) :=
    dcDictD_costHoare _ _ _ _ fun e he => by subst e; exact ⟨⟨rfl, rfl⟩, le_rfl⟩
  have hs2 : StateTransitionSpec.CostHoare (dynCopyCharge V) (fun e => e = e₀)
      (dcDictD (.cursorReset u))
      (fun _ e' => dynCopyInv F e' ∧ e'.2.1.cursor = e₀.2.1.trees u) (fun _ => 1) :=
    dcDictD_costHoare _ _ _ _ fun e he => by
      subst e
      refine ⟨⟨⟨hi_e.1, fun x => by simpa using hi_e.2.1 x, hi_e.2.2⟩, rfl⟩, le_rfl⟩
  have hs3 := dynCopyUpwardLDLoop_spec F hanc t hVal none (e₀.2.1.trees u)
  let p : ℤ → Bool := fun ℓ => decide (EA F u v (ofInt ℓ) ≤ t ∧ EA F u v (ofInt ℓ) ≠ ⊤)
  have hp_anti : ∀ x y : ℤ, x ≤ y → p y = true → p x = true := by
    intro x y hxy hy
    simp only [p, decide_eq_true_eq] at hy ⊢
    have hle : EA F u v (ofInt x) ≤ EA F u v (ofInt y) :=
      EA_mono_time F u v (ofInt_le_ofInt.mpr hxy)
    refine ⟨hle.trans hy.1, fun htop => hy.2 (top_unique (htop ▸ hle))⟩
  have hld_eq : (match avlCursorDescent p hVal (e₀.2.1.trees u) none with
      | none => (⊥ : ExtInt)
      | some ℓ => ofInt ℓ) = LD F u v t := by
    rw [avlCursorDescent_eq_or p hVal (e₀.2.1.trees u) none
        (e₀.2.1.valid u).heightConsistent le_rfl,
      Option.or_none, avlMaxPrefix_eq_max p hp_anti (e₀.2.1.valid u).ordered,
      LD_upward_eq_max_EA_le F hanc t]
    have hset : (e₀.2.1.trees u).elements.filter (fun ℓ => p ℓ = true) =
        (F.labels u).filter (fun ℓ => EA F u v (ofInt ℓ) ≤ t ∧ EA F u v (ofInt ℓ) ≠ ⊤) := by
      have := hi_e.2.1 u; rw [AVLDictFamilyState.setAt_eq_elements] at this
      ext ℓ; simp [← this, p]
    rw [hset]
    cases ((F.labels u).filter (fun ℓ => EA F u v (ofInt ℓ) ≤ t ∧ EA F u v (ofInt ℓ) ≠ ⊤)).max with
    | bot => rfl
    | coe ℓ => rfl
  refine costHoare_bind_val hs1
    (next := fun _ => 1 + hVal * (3 * logBound F.totalLabels + 2)) ?_ (fun _ _ _ _ => ?_)
  · refine costHoare_seq hs2 (next := fun _ => hVal * (3 * logBound F.totalLabels + 2))
      ?_ (fun _ _ _ _ => by omega)
    exact hs3.bind (fun best =>
      StateTransitionSpec.CostHoare.pure (match best with | none => ⊥ | some ℓ => ofInt ℓ)
        fun e' ⟨hres, hi'⟩ => ⟨by rw [hres]; exact hld_eq, hi'⟩)
      (fun _ _ _ _ _ => by omega)
  · have h1L := one_le_logBound F.maxEdgeLabels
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

/-! #### Phase-3 `FixParent` Link Helper (`main.tex:359-364`, `O(log M)`) -/

/-- Phase-3 `FixParent` link on a single dynamic copy: given node `a = ⟨ℓ, x⟩`, its tree parent
`pa = p(x)` and optional grandparent `gpa = p(pa)`, looks up `strictSucc(a, ℬ_{pa})` and
(when `gpa.isSome`) `succ(a.time, D_{pa})`, then links `a` to `auxSigma F a` with its `{0, 1}`
edge weight (`main.tex:362-363`). -/
noncomputable def dynCopyLinkFromDict (a : AuxNode V) (pa : V) (gpa : Option V) :
    (dynCopyLowerSpec V).Client Unit := do
  let sOpt ← dcDictB (.minSuffix pa (fun b => decide (a < b)))
  if gpa.isSome then do
    let dOpt ← dcDictD (.minSuffix pa (fun x => decide (a.time ≤ x)))
    match sOpt, dOpt with
    | some s, some d =>
      if s.time ≤ d then dcAux (.link a s 0) else dcAux (.link a ⟨d, pa⟩ 1)
    | some s, none => dcAux (.link a s 0)
    | none, some d => dcAux (.link a ⟨d, pa⟩ 1)
    | none, none => pure ()
  else
    doOpt sOpt fun s => dcAux (.link a s 0)

theorem dynCopyLinkFromDict_spec (F : TemporalForest V) (U : Finset (AuxNode V))
    (a : AuxNode V) (pa : V) (gpa : Option V)
    (ha_mem : a ∈ auxNodes F) (ha_U : a ∈ U)
    (hpa : F.forest.parent a.vertex = some pa) (hgpa : F.forest.parent pa = gpa) :
    StateTransitionSpec.CostHoare (dynCopyCharge V)
      (dynCopySubforestInv F U)
      (dynCopyLinkFromDict a pa gpa)
      (fun _ e' => dynCopySubforestInv F (U.erase a) e')
      (fun _ => 5 * logBound F.totalLabels) := by
  unfold dynCopyLinkFromDict
  refine costHoare_of_pointwise fun e₀ hi_e => ?_
  obtain ⟨hverts, hpar, hwt, hD, hB⟩ := hi_e
  have hcard_aux : e₀.1.forest.verts.card = F.totalLabels := by
    rw [hverts, auxNodes_card]
  have hcard_B : (auxBlock F pa).card ≤ F.totalLabels := by
    rw [← auxNodes_card F]
    exact Finset.card_le_card fun b hb =>
      (mem_auxNodes_iff F).mpr ⟨F.forest.mem_of_parent_some ((mem_auxBlock_iff F).mp hb).1,
        ((mem_auxBlock_iff F).mp hb).2⟩
  have hcard_D : (F.labels pa).card ≤ F.totalLabels := by
    rw [TemporalForest.totalLabels_eq]
    exact Finset.single_le_sum (f := fun x => (F.labels x).card) (fun _ _ => Nat.zero_le _)
      (F.forest.parent_mem hpa)
  let sVal := finsetStrictSucc (auxBlock F pa) a
  have hs_eq : avlMinSuffix (fun b => decide (a < b)) (e₀.2.2.trees pa) = sVal := by
    have hmono : ∀ x y : AuxNode V, x ≤ y → decide (a < x) = true → decide (a < y) = true := by
      intro x y hxy hx; simp only [decide_eq_true_eq] at hx ⊢; exact lt_of_lt_of_le hx hxy
    rw [avlMinSuffix_eq_min _ hmono (e₀.2.2.valid pa).ordered]
    have hfilt : (e₀.2.2.trees pa).elements.filter (fun b => decide (a < b) = true) =
        (auxBlock F pa).filter (fun b => a < b) := by
      have := hB pa; rw [AVLDictFamilyState.setAt_eq_elements] at this; ext b; simp [← this]
    rw [hfilt]
    exact min_filter_lt_eq_finsetStrictSucc (auxBlock F pa) a
  have hstep1 : StateTransitionSpec.CostHoare (dynCopyCharge V) (fun e => e = e₀)
      (dcDictB (.minSuffix pa (fun b => decide (a < b))))
      (fun r e => r = sVal ∧ e = e₀)
      (fun _ => 2 * logBound F.totalLabels) :=
    dcDictB_costHoare _ _ _ _ fun e he => by
      subst e
      refine ⟨⟨hs_eq, rfl⟩, ?_⟩
      rw [avlDictCharge_minSuffix, hB pa]; exact Nat.mul_le_mul_left 2 (logBound_mono hcard_B)
  have hlink_target : ∀ (p : AuxNode V) (w : ℕ),
      auxSigma F a = some p → auxEdgeWeight F a p = w →
      StateTransitionSpec.CostHoare (dynCopyCharge V) (fun e => e = e₀)
        (dcAux (.link a p w))
        (fun _ e' => dynCopySubforestInv F (U.erase a) e')
        (fun _ => logBound F.totalLabels) := by
    intro p w hsig hwa
    refine dcAux_costHoare _ _ _ _ fun e he => ?_
    subst e
    have ha_v : a ∈ e₀.1.forest.verts := hverts ▸ ha_mem
    have hp_mem : p ∈ auxNodes F := auxSigma_mem F hsig
    have hp_v : p ∈ e₀.1.forest.verts := hverts ▸ hp_mem
    have ha_root : e₀.1.forest.parent a = none := by simp [hpar a, ha_U]
    have hdiff : e₀.1.forest.rootOf a ≠ e₀.1.forest.rootOf p := by
      refine WeightedRootedForest.rootOf_ne_of_subforest_parent (G := e₀.1.forest)
        (T := auxForest F) (fun x q hx => ?_) ha_root (by rw [auxForest_parent]; exact hsig)
      rw [hpar x] at hx
      by_cases hxU : x ∈ U
      · simp [hxU] at hx
      · simp only [hxU, ↓reduceIte] at hx; rw [auxForest_parent]; exact hx
    obtain ⟨hlv, hlp, hlw⟩ := e₀.1.link_of_valid (w := w) ha_v hp_v ha_root hdiff
    refine ⟨⟨ha_v, hp_v, ha_root, hdiff⟩, ?_, by rw [dwfCharge_eq_logBound, hcard_aux]⟩
    rw [dwfStep_link]
    refine ⟨hlv.trans hverts, fun x => ?_, fun x => ?_, hD, hB⟩
    · rw [hlp x]
      by_cases hxa : x = a
      · subst hxa; simp [hsig]
      · simp only [hxa, ↓reduceIte, Finset.mem_erase, hpar x]
        by_cases hxU : x ∈ U <;> simp [hxa, hxU]
    · rw [hlw x]
      by_cases hxa : x = a
      · subst hxa; simp [hsig, hwa]
      · simp only [hxa, ↓reduceIte, Finset.mem_erase, hwt x]
        by_cases hxU : x ∈ U <;> simp [hxa, hxU]
  have hnoop_target : auxSigma F a = none →
      StateTransitionSpec.CostHoare (dynCopyCharge V) (fun e => e = e₀)
        (pure ())
        (fun _ e' => dynCopySubforestInv F (U.erase a) e')
        (fun _ => logBound F.totalLabels) := by
    intro hsig
    refine (StateTransitionSpec.CostHoare.pure () fun e he => ?_).consequence
      (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
    subst e
    refine ⟨hverts, fun x => ?_, fun x => ?_, hD, hB⟩
    · by_cases hxa : x = a
      · subst hxa; simp [hpar x, ha_U, hsig]
      · simp [hpar x, hxa]
    · by_cases hxa : x = a
      · subst hxa; simp [hwt x, ha_U, hsig]
      · simp [hwt x, hxa]
  refine costHoare_bind_val hstep1 (next := fun _ => 3 * logBound F.totalLabels)
    ?_ (fun _ _ _ _ => by omega)
  clear hs_eq hstep1
  cases hgpa_eq : gpa with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    have hsig_eq := auxSigma_of_parent_root F ha_mem hpa (hgpa.trans hgpa_eq)
    cases hs : sVal with
    | none =>
      rw [doOpt_none]
      refine (hnoop_target (by rw [hsig_eq]; exact hs)).consequence
        (fun _ h => h) (fun _ _ h => h) (fun _ _ => by omega)
    | some s =>
      rw [doOpt_some]
      have hpa_s : F.forest.parent s.vertex = some pa :=
        ((mem_auxBlock_iff F).mp (finsetStrictSucc_eq_some_iff.mp hs).1).1
      have hwa : auxEdgeWeight F a s = 0 := by rw [auxEdgeWeight_eq, hpa, hpa_s]; simp
      refine (hlink_target s 0 (by rw [hsig_eq]; exact hs) hwa).consequence
        (fun _ h => h) (fun _ _ h => h) (fun _ _ => by omega)
  | some gp =>
    simp only [Option.isSome_some, ↓reduceIte]
    let dVal := finsetSucc (F.labels pa) a.time
    have hd_eq : avlMinSuffix (fun x => decide (a.time ≤ x)) (e₀.2.1.trees pa) = dVal := by
      have hmono : ∀ x y : ℤ, x ≤ y → decide (a.time ≤ x) = true →
          decide (a.time ≤ y) = true := by
        intro x y hxy hx; simp only [decide_eq_true_eq] at hx ⊢; omega
      rw [avlMinSuffix_eq_min _ hmono (e₀.2.1.valid pa).ordered]
      have hfilt : (e₀.2.1.trees pa).elements.filter (fun x => decide (a.time ≤ x) = true) =
          (F.labels pa).filter (fun x => a.time ≤ x) := by
        have := hD pa; rw [AVLDictFamilyState.setAt_eq_elements] at this; ext x; simp [← this]
      rw [hfilt]
      exact min_filter_le_eq_finsetSucc (F.labels pa) a.time
    have hstep2 : StateTransitionSpec.CostHoare (dynCopyCharge V) (fun e => e = e₀)
        (dcDictD (.minSuffix pa (fun x => decide (a.time ≤ x))))
        (fun r e => r = dVal ∧ e = e₀)
        (fun _ => 2 * logBound F.totalLabels) :=
      dcDictD_costHoare _ _ _ _ fun e he => by
        subst e
        refine ⟨⟨hd_eq, rfl⟩, ?_⟩
        rw [avlDictCharge_minSuffix, hD pa]
        exact Nat.mul_le_mul_left 2 (logBound_mono hcard_D)
    have hsig_eq := auxSigma_of_parent_nonroot F ha_mem hpa (hgpa.trans hgpa_eq)
    have hpa_ne_gp : some pa ≠ some gp := fun h => by
      have heq := Option.some.inj h
      have := F.forest.depth_lt_of_parent_some (hgpa.trans hgpa_eq)
      rw [heq] at this; omega
    refine costHoare_bind_val hstep2 (next := fun _ => logBound F.totalLabels)
      ?_ (fun _ _ _ _ => by omega)
    clear hd_eq hstep2
    cases hs : sVal with
    | none =>
      dsimp only [sVal] at hs
      cases hd : dVal with
      | none => dsimp only [dVal] at hd; exact hnoop_target (by rw [hsig_eq, hs, hd])
      | some d =>
        dsimp only [dVal] at hd
        have hwa : auxEdgeWeight F a ⟨d, pa⟩ = 1 := by
          rw [auxEdgeWeight_eq, hpa, hgpa, hgpa_eq]; simp [hpa_ne_gp]
        exact hlink_target ⟨d, pa⟩ 1 (by rw [hsig_eq, hs, hd]) hwa
    | some s =>
      dsimp only [sVal] at hs
      have hpa_s : F.forest.parent s.vertex = some pa :=
        ((mem_auxBlock_iff F).mp (finsetStrictSucc_eq_some_iff.mp hs).1).1
      cases hd : dVal with
      | none =>
        dsimp only [dVal] at hd
        have hwa : auxEdgeWeight F a s = 0 := by rw [auxEdgeWeight_eq, hpa, hpa_s]; simp
        exact hlink_target s 0 (by rw [hsig_eq, hs, hd]) hwa
      | some d =>
        dsimp only [dVal] at hd
        by_cases hle : s.time ≤ d
        · simp only [hle, ↓reduceIte]
          have hwa : auxEdgeWeight F a s = 0 := by rw [auxEdgeWeight_eq, hpa, hpa_s]; simp
          exact hlink_target s 0 (by rw [hsig_eq, hs, hd]; simp [hle]) hwa
        · simp only [hle, ↓reduceIte]
          have hwa : auxEdgeWeight F a ⟨d, pa⟩ = 1 := by
            rw [auxEdgeWeight_eq, hpa, hgpa, hgpa_eq]; simp [hpa_ne_gp]
          exact hlink_target ⟨d, pa⟩ 1 (by rw [hsig_eq, hs, hd]; simp [hle]) hwa

end DynamicCopy

end Papers.arxiv_2409_18750
