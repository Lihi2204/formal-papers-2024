module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiran Lyu, Raghavendra Sridharamurthy,
   Jeff M. Phillips, Bei Wang, "Fast Comparative Analysis of Merge Trees Using Locality
   Sensitive Hashing", arXiv:2409.08519, https://arxiv.org/abs/2409.08519, DOI:
   https://doi.org/10.1109/TVCG.2024.3456383. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Max
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

/-!
# Finite Rooted Trees and Unit-Cost Tree Edit Distance (`d_E`)

This module formalizes finite rooted parent-pointer trees (`FinRootedTree`) and the unit-cost
tree edit distance `d_E` (`main.tex:218-223, 293-298`) of Lyu, Sridharamurthy, Phillips, and Wang
(`arXiv:2409.08519`), supporting insertion, deletion, relabeling, and subtree-move operations
(plus 0-cost vertex reindexing).

## Main definitions

* `Papers.arxiv_2409_08519.FinRootedTree`: finite rooted labeled tree with explicit parent
  pointers and depth-certified acyclicity.
* `Papers.arxiv_2409_08519.FinRootedTree.IsAncestor`: ancestor relation with computable
  decidability (`instDecidableIsAncestor`).
* `Papers.arxiv_2409_08519.FinRootedTree.relabel`,
  `Papers.arxiv_2409_08519.FinRootedTree.subtreeMove`,
  `Papers.arxiv_2409_08519.FinRootedTree.insertLeaf`,
  `Papers.arxiv_2409_08519.FinRootedTree.insertNode`,
  `Papers.arxiv_2409_08519.FinRootedTree.insertRoot`,
  `Papers.arxiv_2409_08519.FinRootedTree.reindex`: primitive unit-cost edit operations and
  0-cost vertex isomorphism.
* `Papers.arxiv_2409_08519.TreeEditReach` and `Papers.arxiv_2409_08519.treeEditDist`:
  cost-accumulating edit reachability and tree edit distance `d_E`.

## Main results

* `Papers.arxiv_2409_08519.TreeEditReach.symm`,
  `Papers.arxiv_2409_08519.TreeEditReach.exists_delete_node`, and
  `Papers.arxiv_2409_08519.TreeEditReach.exists_reach`: reversibility, unit-cost internal-node
  deletion with reparenting, and universal reachability of edit sequences.
* `Papers.arxiv_2409_08519.treeEditDist_self`, `Papers.arxiv_2409_08519.treeEditDist_comm`,
  `Papers.arxiv_2409_08519.treeEditDist_triangle`: pseudometric axioms for `d_E`.
-/

public section

namespace Papers.arxiv_2409_08519

/-- A finite rooted labeled tree on vertex set `Fin size` with parent pointers and certified
depths (`depth root = 0`, `depth child = depth parent + 1`, certifying acyclicity). -/
structure FinRootedTree (α : Type*) where
  /-- Number of vertices `n = |V(T)|`. -/
  size : ℕ
  /-- The designated root vertex. -/
  root : Fin size
  /-- Parent pointer (`none` at the root, `some p` at every non-root vertex). -/
  parent : Fin size → Option (Fin size)
  /-- Vertex label map. -/
  label : Fin size → α
  /-- Vertex depth (edge distance from the root). -/
  depth : Fin size → ℕ
  /-- The root has no parent. -/
  parent_root : parent root = none
  /-- Every non-root vertex has a parent. -/
  parent_isSome_of_ne_root : ∀ v, v ≠ root → (parent v).isSome
  /-- The root sits at depth `0`. -/
  depth_root : depth root = 0
  /-- Every child has depth exactly one more than its parent. -/
  depth_of_parent : ∀ v p, parent v = some p → depth v = depth p + 1

namespace FinRootedTree

variable {α : Type*}

/-- Every vertex of depth `0` is the root. -/
theorem eq_root_of_depth_zero (T : FinRootedTree α) {v : Fin T.size} (h : T.depth v = 0) :
    v = T.root := by
  by_contra hne
  have hsome := T.parent_isSome_of_ne_root v hne
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hsome
  have hd := T.depth_of_parent v p hp
  omega

/-- Every non-root vertex has positive depth. -/
theorem depth_pos_of_ne_root (T : FinRootedTree α) {v : Fin T.size} (h : v ≠ T.root) :
    0 < T.depth v := by
  by_contra h0
  exact h (T.eq_root_of_depth_zero (by omega))

/-- Every vertex whose parent is `none` is the root. -/
theorem eq_root_of_parent_none (T : FinRootedTree α) {v : Fin T.size} (h : T.parent v = none) :
    v = T.root := by
  by_contra hne
  have hsome := T.parent_isSome_of_ne_root v hne
  rw [h] at hsome
  simp at hsome

/-- Depth is uniquely determined by `(root, parent)`. -/
theorem depth_unique {n : ℕ} {r : Fin n} {par : Fin n → Option (Fin n)} {d₁ d₂ : Fin n → ℕ}
    (hr₁ : d₁ r = 0) (hr₂ : d₂ r = 0)
    (hp₁ : ∀ v p, par v = some p → d₁ v = d₁ p + 1)
    (hp₂ : ∀ v p, par v = some p → d₂ v = d₂ p + 1)
    (hsome : ∀ v, v ≠ r → (par v).isSome) : d₁ = d₂ := by
  funext v
  suffices h : ∀ k (w : Fin n), d₁ w ≤ k → d₁ w = d₂ w from h (d₁ v) v le_rfl
  intro k
  induction k with
  | zero =>
    intro w hw
    by_cases hwr : w = r
    · subst hwr; rw [hr₁, hr₂]
    · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (hsome w hwr)
      have := hp₁ w p hp
      omega
  | succ k ih =>
    intro w hw
    by_cases hwr : w = r
    · subst hwr; rw [hr₁, hr₂]
    · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (hsome w hwr)
      have h1 := hp₁ w p hp
      have h2 := hp₂ w p hp
      have hpk : d₁ p ≤ k := by omega
      rw [h1, h2, ih p hpk]

/-- Extensionality for `FinRootedTree` of equal `size`, determined by `root`, `parent`, `label`. -/
theorem ext_same_size {n : ℕ} {r₁ r₂ : Fin n} {p₁ p₂ : Fin n → Option (Fin n)}
    {l₁ l₂ : Fin n → α} {d₁ d₂ : Fin n → ℕ}
    (hpr₁ : p₁ r₁ = none) (hpr₂ : p₂ r₂ = none)
    (hs₁ : ∀ v, v ≠ r₁ → (p₁ v).isSome) (hs₂ : ∀ v, v ≠ r₂ → (p₂ v).isSome)
    (hdr₁ : d₁ r₁ = 0) (hdr₂ : d₂ r₂ = 0)
    (hd₁ : ∀ v p, p₁ v = some p → d₁ v = d₁ p + 1)
    (hd₂ : ∀ v p, p₂ v = some p → d₂ v = d₂ p + 1)
    (hr : r₁ = r₂) (hp : p₁ = p₂) (hl : l₁ = l₂) :
    (⟨n, r₁, p₁, l₁, d₁, hpr₁, hs₁, hdr₁, hd₁⟩ : FinRootedTree α) =
      ⟨n, r₂, p₂, l₂, d₂, hpr₂, hs₂, hdr₂, hd₂⟩ := by
  subst hr hp hl
  have hd : d₁ = d₂ := depth_unique hdr₁ hdr₂ hd₁ hd₂ hs₁
  subst hd
  rfl

/-- Extensionality for two `FinRootedTree`s with identical `size = n`. -/
private theorem eq_of_same_size {n : ℕ} {T₁ T₂ : FinRootedTree α}
    (h1 : T₁.size = n) (h2 : T₂.size = n)
    (hr : T₁.root.val = T₂.root.val)
    (hp : ∀ (i₁ : Fin T₁.size) (i₂ : Fin T₂.size), i₁.val = i₂.val →
        (T₁.parent i₁).map Fin.val = (T₂.parent i₂).map Fin.val)
    (hl : ∀ (i₁ : Fin T₁.size) (i₂ : Fin T₂.size), i₁.val = i₂.val →
        T₁.label i₁ = T₂.label i₂) :
    T₁ = T₂ := by
  rcases T₁ with ⟨n₁, r₁, p₁, l₁, d₁, hpr₁, hs₁, hdr₁, hd₁⟩
  rcases T₂ with ⟨n₂, r₂, p₂, l₂, d₂, hpr₂, hs₂, hdr₂, hd₂⟩
  dsimp only at h1 h2 hr hp hl
  subst h1 h2
  refine ext_same_size _ _ _ _ _ _ _ _ (Fin.ext hr) (funext fun i => ?_)
    (funext fun i => hl i i rfl)
  have hpi := hp i i rfl
  cases h1' : p₁ i <;> cases h2' : p₂ i <;> simp_all [Fin.ext_iff]

/-- Ancestor relation in a `FinRootedTree`: `u` is an ancestor of `v`. -/
inductive IsAncestor (T : FinRootedTree α) : Fin T.size → Fin T.size → Prop
  | refl (v : Fin T.size) : IsAncestor T v v
  | step {u p v : Fin T.size} : T.parent v = some p → IsAncestor T u p → IsAncestor T u v

/-- `IsAncestor` is transitive. -/
theorem IsAncestor.trans {T : FinRootedTree α} {u v w : Fin T.size}
    (huv : T.IsAncestor u v) (hvw : T.IsAncestor v w) : T.IsAncestor u w := by
  induction hvw with
  | refl => exact huv
  | step hp _ ih => exact IsAncestor.step hp ih

/-- Ancestors have depth at most their descendants. -/
theorem depth_le_of_isAncestor {T : FinRootedTree α} {u v : Fin T.size}
    (h : T.IsAncestor u v) : T.depth u ≤ T.depth v := by
  induction h with
  | refl => exact le_rfl
  | step hp _ ih =>
    have := T.depth_of_parent _ _ hp
    omega

/-- Proper ancestors have strictly smaller depth. -/
theorem depth_lt_of_isAncestor_ne {T : FinRootedTree α} {u v : Fin T.size}
    (h : T.IsAncestor u v) (hne : u ≠ v) : T.depth u < T.depth v := by
  cases h with
  | refl => exact absurd rfl hne
  | step hp hup =>
    have hd := T.depth_of_parent _ _ hp
    have hle := depth_le_of_isAncestor hup
    omega

/-- `IsAncestor` is antisymmetric. -/
theorem isAncestor_antisymm {T : FinRootedTree α} {u v : Fin T.size}
    (huv : T.IsAncestor u v) (hvu : T.IsAncestor v u) : u = v := by
  by_contra hne
  have h1 := depth_lt_of_isAncestor_ne huv hne
  have h2 := depth_le_of_isAncestor hvu
  omega

/-- The root is an ancestor of every vertex. -/
theorem isAncestor_root (T : FinRootedTree α) (v : Fin T.size) : T.IsAncestor T.root v := by
  suffices h : ∀ k (w : Fin T.size), T.depth w ≤ k → T.IsAncestor T.root w from
    h (T.depth v) v le_rfl
  intro k
  induction k with
  | zero =>
    intro w hw
    have hwr : w = T.root := T.eq_root_of_depth_zero (v := w) (by omega)
    rw [hwr]
    exact IsAncestor.refl _
  | succ k ih =>
    intro w hw
    by_cases hwr : w = T.root
    · subst hwr; exact IsAncestor.refl _
    · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (T.parent_isSome_of_ne_root w hwr)
      have hd := T.depth_of_parent w p hp
      exact IsAncestor.step hp (ih p (by omega))

/-- If `u` is a proper ancestor of `v` and `T.parent v = some p`, then `u` is an ancestor of `p`. -/
theorem isAncestor_parent_of_ne {T : FinRootedTree α} {u v p : Fin T.size}
    (h : T.IsAncestor u v) (hne : u ≠ v) (hp : T.parent v = some p) : T.IsAncestor u p := by
  cases h with
  | refl => exact absurd rfl hne
  | step hp' hup =>
    rw [hp] at hp'
    injection hp' with hpeq
    exact hpeq ▸ hup

/-- Computable fuel-bounded ancestor test for `FinRootedTree`. -/
def isAncestorFuel (T : FinRootedTree α) : ℕ → Fin T.size → Fin T.size → Bool
  | 0, u, v => decide (u = v)
  | k + 1, u, v =>
    if u = v then true
    else match T.parent v with
      | some p => T.isAncestorFuel k u p
      | none => false

/-- Correctness of `isAncestorFuel` whenever fuel `k ≥ T.depth v`. -/
theorem isAncestorFuel_eq_true_iff (T : FinRootedTree α) {k : ℕ} {u v : Fin T.size}
    (hk : T.depth v ≤ k) : T.isAncestorFuel k u v = true ↔ T.IsAncestor u v := by
  induction k generalizing v with
  | zero =>
    simp only [isAncestorFuel, decide_eq_true_eq]
    have hvr : v = T.root := T.eq_root_of_depth_zero (v := v) (by omega)
    constructor
    · rintro rfl; exact IsAncestor.refl _
    · intro h
      have hle := depth_le_of_isAncestor h
      have hur : u = T.root := T.eq_root_of_depth_zero (v := u) (by omega)
      exact hur.trans hvr.symm
  | succ k ih =>
    simp only [isAncestorFuel]
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte, true_iff]
      exact IsAncestor.refl _
    · simp only [huv, ↓reduceIte]
      cases hp : T.parent v with
      | none =>
        simp only [Bool.false_eq_true, false_iff]
        intro h
        have hvr := T.eq_root_of_parent_none hp
        have hle := depth_le_of_isAncestor h
        rw [hvr, T.depth_root] at hle
        exact huv ((T.eq_root_of_depth_zero (v := u) (by omega)).trans hvr.symm)
      | some p =>
        have hd := T.depth_of_parent v p hp
        rw [ih (by omega)]
        exact ⟨fun h => IsAncestor.step hp h, fun h => isAncestor_parent_of_ne h huv hp⟩

/-- Computable decidability of `IsAncestor`. -/
instance instDecidableIsAncestor (T : FinRootedTree α) (u v : Fin T.size) :
    Decidable (T.IsAncestor u v) :=
  decidable_of_iff (T.isAncestorFuel (T.depth v) u v = true)
    (T.isAncestorFuel_eq_true_iff le_rfl)

/-! ### Primitive Edit Operations (`relabel`, `subtreeMove`, `insertLeaf`, `reindex`) -/

/-- Relabel vertex `v` with label `a` (unit cost `1`, `main.tex:219, 294`). -/
@[expose] def relabel (T : FinRootedTree α) (v : Fin T.size) (a : α) : FinRootedTree α where
  size := T.size
  root := T.root
  parent := T.parent
  label := fun w => if w = v then a else T.label w
  depth := T.depth
  parent_root := T.parent_root
  parent_isSome_of_ne_root := T.parent_isSome_of_ne_root
  depth_root := T.depth_root
  depth_of_parent := T.depth_of_parent

/-- Vertex-index isomorphism reindexing a `FinRootedTree` by `e : Fin T.size ≃ Fin T.size`
(cost `0`). -/
@[expose] def reindex (T : FinRootedTree α) (e : Fin T.size ≃ Fin T.size) : FinRootedTree α where
  size := T.size
  root := e T.root
  parent := fun w => (T.parent (e.symm w)).map e
  label := fun w => T.label (e.symm w)
  depth := fun w => T.depth (e.symm w)
  parent_root := by simp [T.parent_root]
  parent_isSome_of_ne_root := fun w hw => by
    have hne : e.symm w ≠ T.root := fun h => hw (by rw [← h, Equiv.apply_symm_apply])
    simpa [Option.isSome_map] using T.parent_isSome_of_ne_root (e.symm w) hne
  depth_root := by simp [T.depth_root]
  depth_of_parent := fun w p hp => by
    simp only [Option.map_eq_some_iff] at hp
    rcases hp with ⟨q, hq, rfl⟩
    simpa using T.depth_of_parent (e.symm w) q hq

/-- Parent pointer in `T.reindex e`. -/
theorem reindex_parent (T : FinRootedTree α) (e : Fin T.size ≃ Fin T.size) (w : Fin T.size) :
    (T.reindex e).parent w = (T.parent (e.symm w)).map e := rfl

/-- Vertex label in `T.reindex e`. -/
theorem reindex_label (T : FinRootedTree α) (e : Fin T.size ≃ Fin T.size) (w : Fin T.size) :
    (T.reindex e).label w = T.label (e.symm w) := rfl

/-- **Subtree move** (unit cost `1`, `main.tex:294`): re-parent a non-root vertex `v` (carrying its
entire subtree) beneath a target vertex `p` that is not a descendant of `v`. -/
@[expose] def subtreeMove (T : FinRootedTree α) (v p : Fin T.size) (hv : v ≠ T.root)
    (hnot : ¬ T.IsAncestor v p) : FinRootedTree α where
  size := T.size
  root := T.root
  parent := fun w => if w = v then some p else T.parent w
  label := T.label
  depth := fun w => if T.IsAncestor v w then T.depth p + 1 + (T.depth w - T.depth v) else T.depth w
  parent_root := by
    have hrv : T.root ≠ v := Ne.symm hv
    simp [hrv, T.parent_root]
  parent_isSome_of_ne_root := fun w hw => by
    by_cases hwv : w = v
    · simp [hwv]
    · simp [hwv, T.parent_isSome_of_ne_root w hw]
  depth_root := by
    have hnr : ¬ T.IsAncestor v T.root := by
      intro h
      have h1 := depth_le_of_isAncestor h
      have h2 := T.depth_pos_of_ne_root hv
      rw [T.depth_root] at h1
      omega
    simp [hnr, T.depth_root]
  depth_of_parent := fun w q hq => by
    by_cases hwv : w = v
    · subst hwv
      simp only [↓reduceIte, Option.some.injEq] at hq
      subst hq
      simp only [IsAncestor.refl, hnot, ↓reduceIte, Nat.sub_self, add_zero]
    · simp only [hwv, ↓reduceIte] at hq
      by_cases hvw : T.IsAncestor v w
      · have hvq : T.IsAncestor v q := isAncestor_parent_of_ne hvw (Ne.symm hwv) hq
        have hd := T.depth_of_parent w q hq
        have hle := depth_le_of_isAncestor hvq
        simp only [hvw, hvq, ↓reduceIte]
        omega
      · have hnvq : ¬ T.IsAncestor v q := fun hvq => hvw (IsAncestor.step hq hvq)
        simp only [hvw, hnvq, ↓reduceIte]
        exact T.depth_of_parent w q hq

/-- Moving `v` does not change which vertices lie in `v`'s subtree. -/
theorem isAncestor_subtreeMove_self_iff {T : FinRootedTree α} {v p : Fin T.size}
    (hv : v ≠ T.root) (hnot : ¬ T.IsAncestor v p) (w : Fin T.size) :
    (T.subtreeMove v p hv hnot).IsAncestor v w ↔ T.IsAncestor v w := by
  let T' := T.subtreeMove v p hv hnot
  constructor
  · intro h
    suffices ∀ a b : Fin T'.size, T'.IsAncestor a b → a = v → T.IsAncestor v b from
      this v w h rfl
    intro a b hab
    induction hab with
    | refl =>
      intro ha
      exact ha ▸ IsAncestor.refl _
    | @step p' b' hpar _ ih =>
      intro ha
      let b'' : Fin T.size := b'
      let p'' : Fin T.size := p'
      by_cases hbv : b'' = v
      · exact hbv ▸ IsAncestor.refl _
      · have hpar' : (if b'' = v then some p else T.parent b'') = some p'' := hpar
        simp only [hbv, ↓reduceIte] at hpar'
        exact IsAncestor.step hpar' (ih ha)
  · intro h
    suffices ∀ a b : Fin T.size, T.IsAncestor a b → a = v → T'.IsAncestor v b from
      this v w h rfl
    intro a b hab
    induction hab with
    | refl =>
      intro ha
      exact ha ▸ IsAncestor.refl _
    | @step p' b' hpar _ ih =>
      intro ha
      by_cases hbv : b' = v
      · exact hbv ▸ IsAncestor.refl _
      · have hpar' : T'.parent b' = some p' := by
          change (if b' = v then some p else T.parent b') = some p'
          simp only [hbv, ↓reduceIte, hpar]
        exact IsAncestor.step hpar' (ih ha)

/-- Moving `v` back to its original parent `p₀` recovers the exact tree `T`. -/
theorem subtreeMove_undo {T : FinRootedTree α} {v p p₀ : Fin T.size}
    (hv : v ≠ T.root) (hnot : ¬ T.IsAncestor v p) (hp₀ : T.parent v = some p₀) :
    ∃ hnot₀ : ¬ (T.subtreeMove v p hv hnot).IsAncestor v p₀,
      (T.subtreeMove v p hv hnot).subtreeMove v p₀ hv hnot₀ = T := by
  have hnot₀_T : ¬ T.IsAncestor v p₀ := by
    intro h
    have h1 := depth_le_of_isAncestor h
    have h2 := T.depth_of_parent v p₀ hp₀
    omega
  have hnot₀ : ¬ (T.subtreeMove v p hv hnot).IsAncestor v p₀ := by
    rwa [isAncestor_subtreeMove_self_iff]
  refine ⟨hnot₀, ?_⟩
  rcases T with ⟨n, r, par, lbl, dep, hpr, hs, hdr, hd⟩
  dsimp only [subtreeMove] at hp₀ ⊢
  refine ext_same_size _ _ _ _ _ _ _ _ rfl ?_ rfl
  funext w
  by_cases hwv : w = v
  · subst hwv
    simp [hp₀]
  · simp [hwv]

/-- Insert a new leaf vertex with label `a` as a child of existing vertex `p` (unit cost `1`,
`main.tex:219, 294`). -/
@[expose] def insertLeaf (T : FinRootedTree α) (p : Fin T.size) (a : α) : FinRootedTree α where
  size := T.size + 1
  root := T.root.castSucc
  parent := Fin.lastCases (some p.castSucc) fun i => (T.parent i).map Fin.castSucc
  label := Fin.lastCases a T.label
  depth := Fin.lastCases (T.depth p + 1) T.depth
  parent_root := by simp [T.parent_root]
  parent_isSome_of_ne_root := fun w hw => by
    refine Fin.lastCases ?_ (fun i hi => ?_) w hw
    · simp
    · have hne : i ≠ T.root := fun h => hi (by rw [h])
      simpa [Option.isSome_map] using T.parent_isSome_of_ne_root i hne
  depth_root := by simp [T.depth_root]
  depth_of_parent := fun w q hq => by
    refine Fin.lastCases (fun hq' => ?_) (fun i hq' => ?_) w hq
    · simp only [Fin.lastCases_last, Option.some.injEq] at hq'
      subst hq'
      simp
    · simp only [Fin.lastCases_castSucc, Option.map_eq_some_iff] at hq'
      rcases hq' with ⟨r, hr, rfl⟩
      simpa using T.depth_of_parent i r hr

/-- Insert a new vertex with label `a` as a child of existing vertex `p`, reparenting every child
`w` of `p` in `reparent` to become a child of the newly inserted vertex (unit cost `1`,
Zhang-Shasha internal-node insertion; `insertLeaf` is the special case `reparent = ∅`). -/
@[expose] def insertNode (T : FinRootedTree α) (p : Fin T.size) (a : α)
    (reparent : Finset (Fin T.size)) : FinRootedTree α where
  size := T.size + 1
  root := T.root.castSucc
  parent := Fin.lastCases (some p.castSucc) fun i =>
    if T.parent i = some p ∧ i ∈ reparent then some (Fin.last T.size)
    else (T.parent i).map Fin.castSucc
  label := Fin.lastCases a T.label
  depth := Fin.lastCases (T.depth p + 1) fun i =>
    if ∃ w ∈ reparent, T.parent w = some p ∧ T.IsAncestor w i then T.depth i + 1
    else T.depth i
  parent_root := by
    simp [T.parent_root]
  parent_isSome_of_ne_root := fun w hw => by
    refine Fin.lastCases ?_ (fun i hi => ?_) w hw
    · simp
    · have hne : i ≠ T.root := fun h => hi (by rw [h])
      by_cases hrep : T.parent i = some p ∧ i ∈ reparent
      · simp [hrep]
      · simpa [hrep, Option.isSome_map] using T.parent_isSome_of_ne_root i hne
  depth_root := by
    have hno : ¬ ∃ w ∈ reparent, T.parent w = some p ∧ T.IsAncestor w T.root := by
      rintro ⟨w, _, hwp, hanc⟩
      have hd := T.depth_of_parent w p hwp
      have hle := depth_le_of_isAncestor hanc
      rw [T.depth_root] at hle
      omega
    simp [hno, T.depth_root]
  depth_of_parent := fun w q hq => by
    refine Fin.lastCases (fun hq' => ?_) (fun i hq' => ?_) w hq
    · simp only [Fin.lastCases_last, Option.some.injEq] at hq'
      subst hq'
      have hno : ¬ ∃ u ∈ reparent, T.parent u = some p ∧ T.IsAncestor u p := by
        rintro ⟨u, _, hup, hanc⟩
        have hd := T.depth_of_parent u p hup
        have hle := depth_le_of_isAncestor hanc
        omega
      simp [hno]
    · simp only [Fin.lastCases_castSucc] at hq'
      by_cases hrep : T.parent i = some p ∧ i ∈ reparent
      · simp only [hrep.1, hrep.2, and_self, ↓reduceIte, Option.some.injEq] at hq'
        subst hq'
        have hex : ∃ u ∈ reparent, T.parent u = some p ∧ T.IsAncestor u i :=
          ⟨i, hrep.2, hrep.1, IsAncestor.refl i⟩
        have hd := T.depth_of_parent i p hrep.1
        simp [hex, hd]
      · simp only [hrep, ↓reduceIte, Option.map_eq_some_iff] at hq'
        rcases hq' with ⟨r, hr, rfl⟩
        have heq_iff : (∃ u ∈ reparent, T.parent u = some p ∧ T.IsAncestor u i) ↔
            (∃ u ∈ reparent, T.parent u = some p ∧ T.IsAncestor u r) := by
          constructor
          · rintro ⟨u, hu, hup, hanc⟩
            have hne : u ≠ i := by
              rintro rfl
              exact hrep ⟨hup, hu⟩
            exact ⟨u, hu, hup, isAncestor_parent_of_ne hanc hne hr⟩
          · rintro ⟨u, hu, hup, hanc⟩
            exact ⟨u, hu, hup, IsAncestor.step hr hanc⟩
        have hd := T.depth_of_parent i r hr
        by_cases hex : ∃ u ∈ reparent, T.parent u = some p ∧ T.IsAncestor u r
        · have hex' : ∃ u ∈ reparent, T.parent u = some p ∧ T.IsAncestor u i := heq_iff.mpr hex
          simp only [Fin.lastCases_castSucc, hex, hex', ↓reduceIte]
          omega
        · have hex' : ¬ ∃ u ∈ reparent, T.parent u = some p ∧ T.IsAncestor u i :=
            fun h => hex (heq_iff.mp h)
          simp only [Fin.lastCases_castSucc, hex, hex', ↓reduceIte]
          omega

/-- `insertLeaf` is the special case `reparent = ∅` of `insertNode`. -/
theorem insertNode_empty (T : FinRootedTree α) (p : Fin T.size) (a : α) :
    T.insertNode p a ∅ = T.insertLeaf p a := by
  refine eq_of_same_size (n := T.size + 1) rfl rfl rfl (fun i₁ i₂ hi => ?_) (fun i₁ i₂ hi => ?_)
  · have h12 : i₁ = i₂ := Fin.ext hi
    subst h12
    refine Fin.lastCases ?_ (fun i => ?_) i₁ <;> simp [insertNode, insertLeaf]
  · have h12 : i₁ = i₂ := Fin.ext hi
    subst h12
    refine Fin.lastCases ?_ (fun i => ?_) i₁ <;> simp [insertNode, insertLeaf]

/-- Insert a new root vertex with label `a` directly above the current root `T.root`
(unit cost `1`). -/
@[expose] def insertRoot (T : FinRootedTree α) (a : α) : FinRootedTree α where
  size := T.size + 1
  root := Fin.last T.size
  parent := Fin.lastCases none fun i =>
    match T.parent i with
    | none => some (Fin.last T.size)
    | some p => some p.castSucc
  label := Fin.lastCases a T.label
  depth := Fin.lastCases 0 fun i => T.depth i + 1
  parent_root := by simp
  parent_isSome_of_ne_root := fun w hw => by
    refine Fin.lastCases (fun h => absurd rfl h) (fun i _ => ?_) w hw
    simp only [Fin.lastCases_castSucc]
    cases T.parent i <;> simp
  depth_root := by simp
  depth_of_parent := fun w q hq => by
    refine Fin.lastCases (fun hq' => ?_) (fun i hq' => ?_) w hq
    · simp at hq'
    · simp only [Fin.lastCases_castSucc] at hq'
      cases hpi : T.parent i with
      | none =>
        rw [hpi] at hq'
        simp only [Option.some.injEq] at hq'
        subst hq'
        have hir : i = T.root := T.eq_root_of_parent_none hpi
        simp [hir, T.depth_root]
      | some p =>
        rw [hpi] at hq'
        simp only [Option.some.injEq] at hq'
        subst hq'
        have hd := T.depth_of_parent i p hpi
        simp [hd]

/-- A 1-node tree with root label `a`. -/
@[expose] def singleton (a : α) : FinRootedTree α where
  size := 1
  root := ⟨0, by omega⟩
  parent := fun _ => none
  label := fun _ => a
  depth := fun _ => 0
  parent_root := rfl
  parent_isSome_of_ne_root := fun v hv => absurd (Fin.ext (by omega)) hv
  depth_root := rfl
  depth_of_parent := fun _ _ h => by simp at h

end FinRootedTree

/-! ### Edit Reachability and Tree Edit Distance `d_E` -/

/-- Inductive cost-accumulating edit reachability between finite rooted trees under unit-cost
relabeling, subtree move, leaf and internal-node insertion/deletion with Zhang-Shasha reparenting,
and root insertion/deletion (plus 0-cost vertex isomorphism), modeling `Q ∈ Q(T₁, T₂)` with total
cost `γ(Q)` (`main.tex:218-223, 294`). -/
inductive TreeEditReach {α : Type*} : FinRootedTree α → FinRootedTree α → ℕ → Prop
  | refl (T : FinRootedTree α) : TreeEditReach T T 0
  | iso (T : FinRootedTree α) (e : Fin T.size ≃ Fin T.size) :
      TreeEditReach T (T.reindex e) 0
  | relabel (T : FinRootedTree α) (v : Fin T.size) (a : α) :
      TreeEditReach T (T.relabel v a) 1
  | subtreeMove (T : FinRootedTree α) (v p : Fin T.size) (hv : v ≠ T.root)
      (hnot : ¬ T.IsAncestor v p) :
      TreeEditReach T (T.subtreeMove v p hv hnot) 1
  | insertLeaf (T : FinRootedTree α) (p : Fin T.size) (a : α) :
      TreeEditReach T (T.insertLeaf p a) 1
  | deleteLeaf (T : FinRootedTree α) (p : Fin T.size) (a : α) :
      TreeEditReach (T.insertLeaf p a) T 1
  | insertNode (T : FinRootedTree α) (p : Fin T.size) (a : α)
      (reparent : Finset (Fin T.size)) :
      TreeEditReach T (T.insertNode p a reparent) 1
  | deleteNode (T : FinRootedTree α) (p : Fin T.size) (a : α)
      (reparent : Finset (Fin T.size)) :
      TreeEditReach (T.insertNode p a reparent) T 1
  | insertRoot (T : FinRootedTree α) (a : α) :
      TreeEditReach T (T.insertRoot a) 1
  | deleteRoot (T : FinRootedTree α) (a : α) :
      TreeEditReach (T.insertRoot a) T 1
  | trans {T₁ T₂ T₃ : FinRootedTree α} {c₁ c₂ : ℕ} :
      TreeEditReach T₁ T₂ c₁ → TreeEditReach T₂ T₃ c₂ → TreeEditReach T₁ T₃ (c₁ + c₂)

namespace TreeEditReach

variable {α : Type*}

/-- Every edit sequence can be reversed at the exact same total cost. -/
theorem symm {T₁ T₂ : FinRootedTree α} {c : ℕ} (h : TreeEditReach T₁ T₂ c) :
    TreeEditReach T₂ T₁ c := by
  induction h with
  | refl T => exact refl T
  | iso T e =>
    have hback : (T.reindex e).reindex e.symm = T := by
      rcases T with ⟨n, r, par, lbl, dep, hpr, hs, hdr, hd⟩
      dsimp only [FinRootedTree.reindex]
      refine FinRootedTree.ext_same_size _ _ _ _ _ _ _ _ (by simp) ?_ ?_
      · funext w
        simp [Option.map_map]
      · funext w
        simp
    have hstep := iso (T.reindex e) e.symm
    rw [hback] at hstep
    exact hstep
  | relabel T v a =>
    have hback : (T.relabel v a).relabel v (T.label v) = T := by
      rcases T with ⟨n, r, par, lbl, dep, hpr, hs, hdr, hd⟩
      dsimp only [FinRootedTree.relabel]
      refine FinRootedTree.ext_same_size _ _ _ _ _ _ _ _ rfl rfl ?_
      funext w
      by_cases hwv : w = v
      · subst hwv; simp
      · simp [hwv]
    have hstep := relabel (T.relabel v a) v (T.label v)
    rw [hback] at hstep
    exact hstep
  | subtreeMove T v p hv hnot =>
    obtain ⟨p₀, hp₀⟩ := Option.isSome_iff_exists.mp (T.parent_isSome_of_ne_root v hv)
    obtain ⟨hnot₀, hback⟩ := T.subtreeMove_undo hv hnot hp₀
    have hstep := subtreeMove (T.subtreeMove v p hv hnot) v p₀ hv hnot₀
    rw [hback] at hstep
    exact hstep
  | insertLeaf T p a => exact deleteLeaf T p a
  | deleteLeaf T p a => exact insertLeaf T p a
  | insertNode T p a reparent => exact deleteNode T p a reparent
  | deleteNode T p a reparent => exact insertNode T p a reparent
  | insertRoot T a => exact deleteRoot T a
  | deleteRoot T a => exact insertRoot T a
  | trans _ _ ih₁ ih₂ =>
    rw [Nat.add_comm]
    exact trans ih₂ ih₁

/-- Deleting a non-root leaf vertex of a `(m + 1)`-vertex tree (`m ≥ 1`) reduces size by `1` at
cost `1`. -/
private theorem exists_delete_leaf_succ {m : ℕ} (hm_pos : 0 < m)
    (T : FinRootedTree α) (hsz : T.size = m + 1) :
    ∃ T' : FinRootedTree α, T'.size = m ∧ TreeEditReach T T' 1 := by
  rcases T with ⟨sz, r, par, lbl, dep, hpr, hs, hdr, hd⟩
  dsimp only at hsz
  subst hsz
  let T : FinRootedTree α := ⟨m + 1, r, par, lbl, dep, hpr, hs, hdr, hd⟩
  have hne : (Finset.univ : Finset (Fin (m + 1))).Nonempty := ⟨r, Finset.mem_univ _⟩
  obtain ⟨v, _, hvmax⟩ := Finset.exists_max_image Finset.univ dep hne
  have hv_ne_root : v ≠ r := by
    intro hvr
    obtain ⟨w, hw⟩ : ∃ w : Fin (m + 1), w ≠ r := by
      by_cases h0 : (⟨0, by omega⟩ : Fin (m + 1)) = r
      · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
        have h10 := congrArg Fin.val (h.trans h0.symm)
        simp at h10
      · exact ⟨⟨0, by omega⟩, h0⟩
    have hpos : 0 < dep w := T.depth_pos_of_ne_root hw
    have hle := hvmax w (Finset.mem_univ w)
    rw [hvr, hdr] at hle
    omega
  have hnochild : ∀ w : Fin (m + 1), par w ≠ some v := by
    intro w hw
    have hdw := hd w v hw
    have hle := hvmax w (Finset.mem_univ w)
    omega
  let lastV : Fin (m + 1) := Fin.last m
  let e : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap v lastV
  let T₁ := T.reindex e
  have hlast_ne_root : lastV ≠ T₁.root := by
    intro h
    have h1 : e.symm lastV = r := by
      rw [h]
      simp [T₁, FinRootedTree.reindex, T]
    simp only [e, Equiv.symm_swap, Equiv.swap_apply_right] at h1
    exact hv_ne_root h1
  have hlast_nochild : ∀ w : Fin (m + 1), T₁.parent w ≠ some lastV := by
    intro w hw
    simp only [T₁, FinRootedTree.reindex, T, Option.map_eq_some_iff] at hw
    rcases hw with ⟨q, hq, hqe⟩
    have hqv : q = v := by
      have h1 := congrArg e hqe
      simp only [e, Equiv.swap_apply_self, Equiv.swap_apply_right] at h1
      exact h1
    subst hqv
    exact hnochild (e.symm w) hq
  obtain ⟨p₁, hp₁⟩ := Option.isSome_iff_exists.mp (T₁.parent_isSome_of_ne_root lastV hlast_ne_root)
  have hp₁_ne_last : p₁ ≠ lastV := fun h => hlast_nochild lastV (h ▸ hp₁)
  let shrink : ∀ x : Fin (m + 1), x ≠ lastV → Fin m := fun x hx =>
    ⟨x.val, by
      have hlt := x.isLt
      have hne : x.val ≠ m := fun h => hx (Fin.ext h)
      omega⟩
  have hcast_shrink : ∀ (x : Fin (m + 1)) (hx : x ≠ lastV), (shrink x hx).castSucc = x := by
    intro x hx
    apply Fin.ext
    rfl
  let p_pre : Fin m := shrink p₁ hp₁_ne_last
  let root_pre : Fin m := shrink T₁.root hlast_ne_root.symm
  let parent_pre : Fin m → Option (Fin m) := fun i =>
    match h : T₁.parent i.castSucc with
    | none => none
    | some q => some (shrink q (fun hq => hlast_nochild i.castSucc (hq ▸ h)))
  let T' : FinRootedTree α :=
    { size := m
      root := root_pre
      parent := parent_pre
      label := fun i => T₁.label i.castSucc
      depth := fun i => T₁.depth i.castSucc
      parent_root := by
        dsimp only [parent_pre]
        split
        · rfl
        · rename_i q hq
          rw [hcast_shrink T₁.root hlast_ne_root.symm, T₁.parent_root] at hq
          simp at hq
      parent_isSome_of_ne_root := fun i hi => by
        have hne : i.castSucc ≠ T₁.root := by
          intro h
          apply hi
          apply Fin.ext
          have := congrArg Fin.val h
          simpa [root_pre, shrink] using this
        obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (T₁.parent_isSome_of_ne_root _ hne)
        dsimp only [parent_pre]
        split
        · rename_i hnone
          rw [hq] at hnone
          simp at hnone
        · rfl
      depth_root := by
        rw [hcast_shrink T₁.root hlast_ne_root.symm]
        exact T₁.depth_root
      depth_of_parent := fun i q hq => by
        dsimp only [parent_pre] at hq
        split at hq
        · simp at hq
        · rename_i q₁ hq₁
          injection hq with hqeq
          have hqcast : q.castSucc = q₁ := by
            rw [← hqeq]
            exact hcast_shrink q₁ (fun h => hlast_nochild i.castSucc (h ▸ hq₁))
          rw [hqcast]
          exact T₁.depth_of_parent i.castSucc q₁ hq₁ }
  have hT1_eq : T'.insertLeaf p_pre (T₁.label lastV) = T₁ := by
    refine FinRootedTree.eq_of_same_size (n := m + 1) rfl rfl ?_ ?_ ?_
    · rfl
    · intro i₁ i₂ hi
      have h12 : i₁ = i₂ := Fin.ext hi
      subst h12
      refine Fin.lastCases ?_ (fun i => ?_) i₁
      · simp only [FinRootedTree.insertLeaf, Fin.lastCases_last]
        change (some p_pre.castSucc).map Fin.val = (T₁.parent lastV).map Fin.val
        rw [hp₁]
        simp [p_pre, shrink]
      · simp only [FinRootedTree.insertLeaf, Fin.lastCases_castSucc]
        dsimp only [T', parent_pre]
        split
        · rename_i hnone
          rw [hnone]
          rfl
        · rename_i q hq
          simpa [shrink] using congrArg (Option.map Fin.val) hq.symm
    · intro i₁ i₂ hi
      have h12 : i₁ = i₂ := Fin.ext hi
      subst h12
      refine Fin.lastCases ?_ (fun i => ?_) i₁
      · simp only [FinRootedTree.insertLeaf, Fin.lastCases_last]
        rfl
      · simp only [FinRootedTree.insertLeaf, Fin.lastCases_castSucc]
        rfl
  have hdel : TreeEditReach T₁ T' 1 := by
    rw [← hT1_eq]
    exact deleteLeaf T' p_pre (T₁.label lastV)
  exact ⟨T', rfl, by simpa using trans (iso T e) hdel⟩

/-- Every `FinRootedTree α` can reach a 1-node tree in finitely many steps. -/
private theorem exists_reach_singleton (T : FinRootedTree α) :
    ∃ a : α, ∃ c : ℕ, TreeEditReach T (FinRootedTree.singleton a) c := by
  suffices h : ∀ n (S : FinRootedTree α), S.size = n →
      ∃ a : α, ∃ c : ℕ, TreeEditReach S (FinRootedTree.singleton a) c from
    h T.size T rfl
  intro n
  induction n with
  | zero =>
    intro S hsz
    exact absurd S.root.isLt (by omega)
  | succ m ih =>
    intro S hsz
    cases m with
    | zero =>
      have hS : S = FinRootedTree.singleton (S.label S.root) := by
        rcases S with ⟨sz, r, par, lbl, dep, hpr, hs, hdr, hd⟩
        cases hsz
        refine FinRootedTree.ext_same_size _ _ _ _ _ _ _ _ (Fin.eq_zero r) ?_ ?_
        · funext w
          have hw : w = r := (Fin.eq_zero w).trans (Fin.eq_zero r).symm
          rw [hw, hpr]
        · funext w
          have hw : w = r := (Fin.eq_zero w).trans (Fin.eq_zero r).symm
          rw [hw]
      exact ⟨S.label S.root, 0, hS ▸ refl _⟩
    | succ k =>
      obtain ⟨S', hsz', hstep⟩ := exists_delete_leaf_succ (by omega) S hsz
      obtain ⟨a, c, hrest⟩ := ih S' hsz'
      exact ⟨a, 1 + c, trans hstep hrest⟩

/-- Any two `FinRootedTree α`s are mutually reachable by a finite edit sequence. -/
theorem exists_reach (T₁ T₂ : FinRootedTree α) : ∃ c : ℕ, TreeEditReach T₁ T₂ c := by
  obtain ⟨a₁, c₁, h₁⟩ := exists_reach_singleton T₁
  obtain ⟨a₂, c₂, h₂⟩ := exists_reach_singleton T₂
  let v0 : Fin 1 := ⟨0, Nat.zero_lt_one⟩
  have hrel : (FinRootedTree.singleton a₁).relabel v0 a₂ = FinRootedTree.singleton a₂ := by
    refine FinRootedTree.eq_of_same_size (n := 1) rfl rfl rfl (fun _ _ _ => rfl) ?_
    intro i₁ _ _
    have hi : i₁ = v0 := Fin.eq_zero i₁
    subst hi
    change (if v0 = v0 then a₂ else a₁) = a₂
    simp only [↓reduceIte]
  have hmid : TreeEditReach (FinRootedTree.singleton a₁) (FinRootedTree.singleton a₂) 1 := by
    rw [← hrel]
    exact relabel _ _ _
  exact ⟨c₁ + 1 + c₂, trans (trans h₁ hmid) h₂.symm⟩

/-- **Unit-cost internal-node deletion with Zhang-Shasha reparenting**: deleting any non-root
vertex `v` (with parent `p₀`) yields a tree `T'` of size `T.size - 1` embedded into `V(T) \ {v}`
via `ι` in which every child of `v` is reparented to `p₀` and all other parent pointers, root,
and labels are preserved, with `TreeEditReach T T' 1`. -/
theorem exists_delete_node (T : FinRootedTree α) {v p₀ : Fin T.size} (hv : v ≠ T.root)
    (hp₀ : T.parent v = some p₀) :
    ∃ (T' : FinRootedTree α) (ι : Fin T'.size ↪ Fin T.size),
      T'.size + 1 = T.size ∧
      (∀ i, ι i ≠ v) ∧
      ι T'.root = T.root ∧
      (∀ i, T'.label i = T.label (ι i)) ∧
      (∀ i, (T'.parent i).map ι =
        if T.parent (ι i) = some v then some p₀ else T.parent (ι i)) ∧
      TreeEditReach T T' 1 := by
  rcases T with ⟨sz, r, par, lbl, dep, hpr, hs, hdr, hd⟩
  dsimp only at hv hp₀ ⊢
  cases sz with
  | zero => exact absurd r.isLt (by omega)
  | succ m =>
    classical
    let T : FinRootedTree α := ⟨m + 1, r, par, lbl, dep, hpr, hs, hdr, hd⟩
    let lastV : Fin (m + 1) := Fin.last m
    let e : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap v lastV
    let T₁ := T.reindex e
    let par₁ : Fin (m + 1) → Option (Fin (m + 1)) := T₁.parent
    have hlast_ne_root : lastV ≠ T₁.root := by
      intro h
      have h1 : e.symm lastV = r := by
        rw [h]
        simp [T₁, FinRootedTree.reindex, T]
      simp only [e, Equiv.symm_swap, Equiv.swap_apply_right] at h1
      exact hv h1
    let p₁ : Fin (m + 1) := e p₀
    have hp₁ : par₁ lastV = some p₁ := by
      change (par (e.symm lastV)).map e = some (e p₀)
      simp only [e, Equiv.symm_swap, Equiv.swap_apply_right]
      rw [hp₀]
      rfl
    have hp₀_ne_v : p₀ ≠ v := by
      intro h
      subst h
      have hdv := hd p₀ p₀ hp₀
      omega
    have hp₁_ne_last : p₁ ≠ lastV := by
      intro h
      have h1 : p₀ = v := by
        have h2 := congrArg e.symm h
        simpa [p₁, e] using h2
      exact hp₀_ne_v h1
    let shrink : ∀ x : Fin (m + 1), x ≠ lastV → Fin m := fun x hx =>
      ⟨x.val, by
        have hlt := x.isLt
        have hne : x.val ≠ m := fun h => hx (Fin.ext h)
        omega⟩
    have hcast_shrink : ∀ (x : Fin (m + 1)) (hx : x ≠ lastV), (shrink x hx).castSucc = x := by
      intro x hx
      exact Fin.ext rfl
    let shrinkOr (p : Fin m) (x : Fin (m + 1)) : Fin m :=
      if hx : x = lastV then p else shrink x hx
    have hshrinkOr_self : ∀ p, shrinkOr p lastV = p := fun p => by
      simp [shrinkOr]
    have hshrinkOr_ne : ∀ p {x : Fin (m + 1)} (hx : x ≠ lastV),
        shrinkOr p x = shrink x hx := fun p x hx => by
      simp [shrinkOr, hx]
    let p_pre : Fin m := shrink p₁ hp₁_ne_last
    let root_pre : Fin m := shrink T₁.root hlast_ne_root.symm
    let parent_pre : Fin m → Option (Fin m) := fun i =>
      (par₁ i.castSucc).map (shrinkOr p_pre)
    let depth_pre : Fin m → ℕ := fun i =>
      if T₁.IsAncestor lastV i.castSucc then T₁.depth i.castSucc - 1 else T₁.depth i.castSucc
    let T' : FinRootedTree α :=
      { size := m
        root := root_pre
        parent := parent_pre
        label := fun i => T₁.label i.castSucc
        depth := depth_pre
        parent_root := by
          dsimp only [parent_pre]
          change (T₁.parent root_pre.castSucc).map (shrinkOr p_pre) = none
          rw [hcast_shrink T₁.root hlast_ne_root.symm, T₁.parent_root]
          rfl
        parent_isSome_of_ne_root := fun i hi => by
          have hne : i.castSucc ≠ T₁.root := by
            intro h
            apply hi
            apply Fin.ext
            simpa [root_pre, shrink] using congrArg Fin.val h
          obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (T₁.parent_isSome_of_ne_root _ hne)
          dsimp only [parent_pre]
          change ((T₁.parent i.castSucc).map (shrinkOr p_pre)).isSome = true
          rw [hq]
          rfl
        depth_root := by
          dsimp only [depth_pre]
          rw [hcast_shrink T₁.root hlast_ne_root.symm]
          have hnot : ¬ T₁.IsAncestor lastV T₁.root := by
            intro h
            have h1 := T₁.depth_le_of_isAncestor h
            have h2 := T₁.depth_pos_of_ne_root hlast_ne_root
            rw [T₁.depth_root] at h1
            omega
          simp [hnot, T₁.depth_root]
        depth_of_parent := fun i q hq => by
          dsimp only [parent_pre] at hq
          cases hpar_i : par₁ i.castSucc with
          | none =>
            rw [hpar_i] at hq
            simp at hq
          | some q₁ =>
            rw [hpar_i] at hq
            simp only [Option.map_some, Option.some.injEq] at hq
            by_cases hlast : q₁ = lastV
            · subst hlast
              rw [hshrinkOr_self] at hq
              subst hq
              have hpar_i' : T₁.parent i.castSucc = some lastV := hpar_i
              have hanc_i : T₁.IsAncestor lastV i.castSucc :=
                FinRootedTree.IsAncestor.step hpar_i' (FinRootedTree.IsAncestor.refl (T := T₁) _)
              have hnot_p : ¬ T₁.IsAncestor lastV p₁ := by
                intro h
                have h1 := T₁.depth_le_of_isAncestor h
                have h2 := T₁.depth_of_parent lastV p₁ hp₁
                omega
              have hdi := T₁.depth_of_parent i.castSucc lastV hpar_i
              have hdl := T₁.depth_of_parent lastV p₁ hp₁
              dsimp only [depth_pre]
              rw [hcast_shrink p₁ hp₁_ne_last]
              simp only [hanc_i, hnot_p, ↓reduceIte]
              omega
            · rw [hshrinkOr_ne p_pre hlast] at hq
              have hqcast : q.castSucc = q₁ := by
                rw [← hq]
                exact hcast_shrink q₁ hlast
              have hne_i : lastV ≠ i.castSucc := (Fin.castSucc_lt_last i).ne.symm
              have hiff : T₁.IsAncestor lastV i.castSucc ↔ T₁.IsAncestor lastV q.castSucc := by
                rw [hqcast]
                exact ⟨fun h => FinRootedTree.isAncestor_parent_of_ne h hne_i hpar_i,
                  fun h => FinRootedTree.IsAncestor.step hpar_i h⟩
              have hd_i := T₁.depth_of_parent i.castSucc q₁ hpar_i
              rw [← hqcast] at hd_i
              dsimp only [depth_pre]
              by_cases hanc : T₁.IsAncestor lastV q.castSucc
              · have hanc_i : T₁.IsAncestor lastV i.castSucc := hiff.mpr hanc
                have hdl := T₁.depth_pos_of_ne_root hlast_ne_root
                have hle := T₁.depth_le_of_isAncestor hanc
                simp only [hanc, hanc_i, ↓reduceIte]
                omega
              · have hanc_i : ¬ T₁.IsAncestor lastV i.castSucc := fun h => hanc (hiff.mp h)
                simp only [hanc, hanc_i, ↓reduceIte]
                omega }
    let reparent : Finset (Fin m) :=
      Finset.univ.filter fun i => par₁ i.castSucc = some lastV
    have hT1_eq : T'.insertNode p_pre (T₁.label lastV) reparent = T₁ := by
      refine FinRootedTree.eq_of_same_size (n := m + 1) rfl rfl ?_ ?_ ?_
      · exact congrArg Fin.val (hcast_shrink T₁.root hlast_ne_root.symm)
      · intro i₁ i₂ hi
        have h12 : i₁ = i₂ := Fin.ext hi
        subst h12
        refine Fin.lastCases ?_ (fun i => ?_) i₁
        · simp only [FinRootedTree.insertNode, Fin.lastCases_last]
          change (some p_pre.castSucc).map Fin.val = (par₁ lastV).map Fin.val
          rw [hp₁, hcast_shrink p₁ hp₁_ne_last]
        · simp only [FinRootedTree.insertNode, Fin.lastCases_castSucc]
          change Option.map Fin.val
              (if T'.parent i = some p_pre ∧ i ∈ reparent then some (Fin.last m)
               else (T'.parent i).map Fin.castSucc) =
            Option.map Fin.val (par₁ i.castSucc)
          cases hpar_i : par₁ i.castSucc with
          | none =>
            have hpi : T'.parent i = none := by
              dsimp [T', parent_pre]
              rw [hpar_i]
              rfl
            have hnmem : i ∉ reparent := by
              simp [reparent, hpar_i]
            simp [hpi, hnmem]
          | some q₁ =>
            by_cases hlast : q₁ = lastV
            · subst hlast
              have hpi : T'.parent i = some p_pre := by
                dsimp [T', parent_pre]
                rw [hpar_i]
                simp [hshrinkOr_self]
              have hmem : i ∈ reparent := by
                simp [reparent, hpar_i]
              simp [hpi, hmem, lastV]
            · have hpi : T'.parent i = some (shrink q₁ hlast) := by
                dsimp [T', parent_pre]
                rw [hpar_i]
                simp [hshrinkOr_ne _ hlast]
              have hnmem : i ∉ reparent := by
                simp [reparent, hpar_i, hlast]
              simp [hpi, hnmem, shrink]
      · intro i₁ i₂ hi
        have h12 : i₁ = i₂ := Fin.ext hi
        subst h12
        refine Fin.lastCases ?_ (fun i => ?_) i₁
        · simp only [FinRootedTree.insertNode, Fin.lastCases_last]
          exact congrArg T₁.label (Fin.ext rfl)
        · simp only [FinRootedTree.insertNode, Fin.lastCases_castSucc]
          rfl
    have hdel : TreeEditReach T₁ T' 1 := by
      rw [← hT1_eq]
      exact deleteNode T' p_pre (T₁.label lastV) reparent
    let ι : Fin T'.size ↪ Fin T.size :=
      { toFun := fun i => e.symm i.castSucc
        inj' := fun i j hij => Fin.ext (by
          exact congrArg Fin.val (Fin.castSucc_injective _ (e.symm.injective hij))) }
    refine ⟨T', ι, rfl, fun i => ?_, ?_, fun i => rfl, fun i => ?_, ?_⟩
    · intro h
      have h1 : i.castSucc = lastV := by
        simpa [ι, e] using congrArg e h
      exact (Fin.castSucc_lt_last i).ne h1
    · change e.symm root_pre.castSucc = r
      rw [hcast_shrink T₁.root hlast_ne_root.symm]
      simp [T₁, FinRootedTree.reindex, T]
    · by_cases hvi : T.parent (ι i) = some v
      · have hlast : par₁ i.castSucc = some lastV := by
          change (T.parent (e.symm i.castSucc)).map e = some lastV
          rw [show e.symm i.castSucc = ι i from rfl, hvi]
          simp [e]
        have hpi : T'.parent i = some p_pre := by
          dsimp [T', parent_pre]
          rw [hlast]
          simp [hshrinkOr_self]
        split_ifs with h
        · rw [hpi]
          change some (e.symm p_pre.castSucc) = some p₀
          rw [hcast_shrink p₁ hp₁_ne_last]
          simp [p₁]
        · exact absurd hvi h
      · split_ifs with h
        · exact absurd h hvi
        · cases hpar0 : T.parent (ι i) with
          | none =>
            have hpar1 : par₁ i.castSucc = none := by
              change (T.parent (ι i)).map e = none
              rw [hpar0]
              rfl
            have hpi : T'.parent i = none := by
              dsimp [T', parent_pre]
              rw [hpar1]
              rfl
            change (T'.parent i).map ι = T.parent (ι i)
            rw [hpi, hpar0]
            rfl
          | some q₀ =>
            have hq₀_ne : q₀ ≠ v := fun heq => hvi (heq ▸ hpar0)
            have hpar1 : par₁ i.castSucc = some (e q₀) := by
              change (T.parent (ι i)).map e = some (e q₀)
              rw [hpar0]
              rfl
            have heq_ne : e q₀ ≠ lastV := by
              intro heq
              have h1 : q₀ = v := by
                have h2 := congrArg e.symm heq
                simpa [e] using h2
              exact hq₀_ne h1
            have hpi : T'.parent i = some (shrink (e q₀) heq_ne) := by
              dsimp [T', parent_pre]
              rw [hpar1]
              simp [hshrinkOr_ne _ heq_ne]
            change (T'.parent i).map ι = T.parent (ι i)
            rw [hpi, hpar0]
            change some (e.symm (shrink (e q₀) heq_ne).castSucc) = some q₀
            rw [hcast_shrink (e q₀) heq_ne]
            simp
    · simpa using trans (iso T e) hdel

/-- **Unit-cost deletion of a root with a unique child**: if `T.root` has a single child `c`,
deleting `T.root` promotes `c` to the root of a tree `T'` of size `T.size - 1` with
`TreeEditReach T T' 1`. -/
theorem exists_delete_root (T : FinRootedTree α) {c : Fin T.size}
    (hc : T.parent c = some T.root) (huniq : ∀ w, T.parent w = some T.root → w = c) :
    ∃ (T' : FinRootedTree α) (ι : Fin T'.size ↪ Fin T.size),
      T'.size + 1 = T.size ∧
      (∀ i, ι i ≠ T.root) ∧
      ι T'.root = c ∧
      (∀ i, T'.label i = T.label (ι i)) ∧
      (∀ i, i ≠ T'.root → (T'.parent i).map ι = T.parent (ι i)) ∧
      TreeEditReach T T' 1 := by
  rcases T with ⟨sz, r, par, lbl, dep, hpr, hs, hdr, hd⟩
  dsimp only at hc huniq ⊢
  cases sz with
  | zero => exact absurd r.isLt (by omega)
  | succ m =>
    classical
    let T : FinRootedTree α := ⟨m + 1, r, par, lbl, dep, hpr, hs, hdr, hd⟩
    let lastV : Fin (m + 1) := Fin.last m
    let e : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap r lastV
    let T₁ := T.reindex e
    let par₁ : Fin (m + 1) → Option (Fin (m + 1)) := T₁.parent
    have hT1_root : T₁.root = lastV := by
      simp [T₁, FinRootedTree.reindex, T, e]
    let c₁ : Fin (m + 1) := e c
    have hc_ne_r : c ≠ r := by
      intro h
      rw [h] at hc
      rw [hpr] at hc
      simp at hc
    have hc₁_ne_last : c₁ ≠ lastV := by
      intro h
      exact hc_ne_r (by simpa [c₁, e] using congrArg e.symm h)
    have hc₁_par : par₁ c₁ = some lastV := by
      change (par (e.symm (e c))).map e = some lastV
      simp only [Equiv.symm_apply_apply]
      rw [hc]
      simp [e]
    let shrink : ∀ x : Fin (m + 1), x ≠ lastV → Fin m := fun x hx =>
      ⟨x.val, by
        have hlt := x.isLt
        have hne : x.val ≠ m := fun h => hx (Fin.ext h)
        omega⟩
    have hcast_shrink : ∀ (x : Fin (m + 1)) (hx : x ≠ lastV), (shrink x hx).castSucc = x := by
      intro x hx
      exact Fin.ext rfl
    let c_pre : Fin m := shrink c₁ hc₁_ne_last
    have hpar_last_eq : ∀ i : Fin m, par₁ i.castSucc = some lastV → i = c_pre := by
      intro i hi
      have hpar0 : T.parent (e.symm i.castSucc) = some r := by
        change (par (e.symm i.castSucc)).map e = some lastV at hi
        cases hq : par (e.symm i.castSucc) with
        | none => rw [hq] at hi; simp at hi
        | some q₀ =>
          rw [hq] at hi
          simp only [Option.map_some, Option.some.injEq] at hi
          have hq₀ : q₀ = r := by simpa [e] using congrArg e.symm hi
          change par (e.symm i.castSucc) = some r
          rw [hq, hq₀]
      have hwc : e.symm i.castSucc = c := huniq _ hpar0
      have hi1 : i.castSucc = c₁ := by simpa [c₁] using congrArg e hwc
      exact Fin.ext (by
        have := congrArg Fin.val hi1
        simpa [c_pre, shrink] using this)
    let parent_pre : Fin m → Option (Fin m) := fun i =>
      (par₁ i.castSucc).bind fun q =>
        if hq : q = lastV then none else some (shrink q hq)
    let T' : FinRootedTree α :=
      { size := m
        root := c_pre
        parent := parent_pre
        label := fun i => T₁.label i.castSucc
        depth := fun i => T₁.depth i.castSucc - 1
        parent_root := by
          dsimp only [parent_pre]
          rw [hcast_shrink c₁ hc₁_ne_last, hc₁_par]
          simp
        parent_isSome_of_ne_root := fun i hi => by
          have hnot_last : par₁ i.castSucc ≠ some lastV :=
            fun h => hi (hpar_last_eq i h)
          have hne_root : i.castSucc ≠ T₁.root := by
            rw [hT1_root]
            exact (Fin.castSucc_lt_last i).ne
          have his : (par₁ i.castSucc).isSome = true := T₁.parent_isSome_of_ne_root _ hne_root
          obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp his
          have hq_ne : q ≠ lastV := fun h => hnot_last (h ▸ hq)
          dsimp only [parent_pre]
          rw [hq]
          simp [hq_ne]
        depth_root := by
          rw [hcast_shrink c₁ hc₁_ne_last]
          have hd_c := T₁.depth_of_parent c₁ lastV hc₁_par
          rw [← hT1_root, T₁.depth_root] at hd_c
          omega
        depth_of_parent := fun i q hq => by
          dsimp only [parent_pre] at hq
          cases hpar : par₁ i.castSucc with
          | none =>
            rw [hpar] at hq
            simp at hq
          | some q₁ =>
            rw [hpar] at hq
            by_cases hlast : q₁ = lastV
            · simp [hlast] at hq
            · simp only [Option.bind_some, hlast, ↓reduceDIte, Option.some.injEq] at hq
              have hqcast : q.castSucc = q₁ := by
                rw [← hq]
                exact hcast_shrink q₁ hlast
              have hq_ne_root : q₁ ≠ T₁.root := hT1_root ▸ hlast
              have hpos_q : 0 < T₁.depth q₁ := T₁.depth_pos_of_ne_root hq_ne_root
              have hd_i := T₁.depth_of_parent i.castSucc q₁ hpar
              rw [hqcast]
              omega }
    have hT1_eq : T'.insertRoot (T₁.label lastV) = T₁ := by
      refine FinRootedTree.eq_of_same_size (n := m + 1) rfl rfl ?_ ?_ ?_
      · exact hT1_root.symm ▸ rfl
      · intro i₁ i₂ hi
        have h12 : i₁ = i₂ := Fin.ext hi
        subst h12
        refine Fin.lastCases ?_ (fun i => ?_) i₁
        · simp only [FinRootedTree.insertRoot, Fin.lastCases_last]
          change Option.map Fin.val none = Option.map Fin.val (T₁.parent lastV)
          rw [← hT1_root, T₁.parent_root]
          rfl
        · simp only [FinRootedTree.insertRoot, Fin.lastCases_castSucc]
          change Option.map Fin.val
              (match T'.parent i with
               | none => some (Fin.last m)
               | some p => some p.castSucc) =
            Option.map Fin.val (par₁ i.castSucc)
          by_cases hlast : par₁ i.castSucc = some lastV
          · have hpi : T'.parent i = none := by
              dsimp [T', parent_pre]
              rw [hlast]
              simp
            rw [hpi, hlast]
          · have hne_root : i.castSucc ≠ T₁.root := by
              rw [hT1_root]
              exact (Fin.castSucc_lt_last i).ne
            have his : (par₁ i.castSucc).isSome = true := T₁.parent_isSome_of_ne_root _ hne_root
            obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp his
            have hq_ne_last : q ≠ lastV := fun h => hlast (h ▸ hq)
            have hpi : T'.parent i = some (shrink q hq_ne_last) := by
              dsimp [T', parent_pre]
              rw [hq]
              simp [hq_ne_last]
            rw [hpi, hq]
            simp [shrink]
      · intro i₁ i₂ hi
        have h12 : i₁ = i₂ := Fin.ext hi
        subst h12
        refine Fin.lastCases ?_ (fun i => ?_) i₁
        · simp only [FinRootedTree.insertRoot, Fin.lastCases_last]
          exact congrArg T₁.label (Fin.ext rfl)
        · simp only [FinRootedTree.insertRoot, Fin.lastCases_castSucc]
          rfl
    have hdel : TreeEditReach T₁ T' 1 := by
      rw [← hT1_eq]
      exact deleteRoot T' (T₁.label lastV)
    let ι : Fin T'.size ↪ Fin T.size :=
      { toFun := fun i => e.symm i.castSucc
        inj' := fun i j hij => Fin.ext (by
          exact congrArg Fin.val (Fin.castSucc_injective _ (e.symm.injective hij))) }
    refine ⟨T', ι, rfl, fun i => ?_, ?_, fun i => rfl, fun i hi => ?_, ?_⟩
    · intro h
      have h1 : i.castSucc = lastV := by
        simpa [ι, e] using congrArg e h
      exact (Fin.castSucc_lt_last i).ne h1
    · change e.symm c_pre.castSucc = c
      rw [hcast_shrink c₁ hc₁_ne_last]
      simp [c₁]
    · have hne_last : par₁ i.castSucc ≠ some lastV := fun h => hi (hpar_last_eq i h)
      have hne_root : i.castSucc ≠ T₁.root := by
        rw [hT1_root]
        exact (Fin.castSucc_lt_last i).ne
      have his : (par₁ i.castSucc).isSome = true := T₁.parent_isSome_of_ne_root _ hne_root
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp his
      have hq_ne_last : q ≠ lastV := fun h => hne_last (h ▸ hq)
      have hpi : T'.parent i = some (shrink q hq_ne_last) := by
        dsimp [T', parent_pre]
        rw [hq]
        simp [hq_ne_last]
      rw [hpi]
      change some (e.symm (shrink q hq_ne_last).castSucc) = T.parent (e.symm i.castSucc)
      rw [hcast_shrink q hq_ne_last]
      have hq_map : (T.parent (e.symm i.castSucc)).map e = some q := hq
      cases hpar0 : (T.parent (e.symm i.castSucc) : Option (Fin (m + 1))) with
      | none => rw [hpar0] at hq_map; simp at hq_map
      | some q₀ =>
        rw [hpar0] at hq_map
        simp only [Option.map_some, Option.some.injEq] at hq_map
        have hq_symm : e.symm q = q₀ := by
          rw [← hq_map, Equiv.symm_apply_apply]
        rw [hq_symm]
    · simpa using trans (iso T e) hdel

/-- Any 0-cost edit sequence preserves tree vertex count `size`. -/
theorem size_eq_of_treeEditReach_zero {T₁ T₂ : FinRootedTree α}
    (h : TreeEditReach T₁ T₂ 0) : T₁.size = T₂.size := by
  suffices key : ∀ {A B : FinRootedTree α} {c : ℕ},
      TreeEditReach A B c → c = 0 → A.size = B.size from key h rfl
  intro A B c hc
  induction hc with
  | refl => intro _; rfl
  | iso => intro _; rfl
  | relabel => intro h0; omega
  | subtreeMove => intro h0; omega
  | insertLeaf => intro h0; omega
  | deleteLeaf => intro h0; omega
  | insertNode => intro h0; omega
  | deleteNode => intro h0; omega
  | insertRoot => intro h0; omega
  | deleteRoot => intro h0; omega
  | trans _ _ ih₁ ih₂ =>
    intro h0
    exact (ih₁ (by omega)).trans (ih₂ (by omega))

end TreeEditReach

/-- **Unit-cost tree edit distance `d_E(T₁, T₂)`** (`main.tex:218-223, 294`) under insertion
(leaf, internal node with Zhang-Shasha reparenting, and root), deletion (leaf, internal node,
and unique-child root), relabeling, and subtree-move operations. -/
noncomputable def treeEditDist {α : Type*} (T₁ T₂ : FinRootedTree α) : ℕ :=
  sInf { c : ℕ | TreeEditReach T₁ T₂ c }

/-- Any valid edit sequence of cost `c` upper-bounds `treeEditDist`. -/
theorem treeEditDist_le_of_reach {α : Type*} {T₁ T₂ : FinRootedTree α} {c : ℕ}
    (h : TreeEditReach T₁ T₂ c) : treeEditDist T₁ T₂ ≤ c :=
  Nat.sInf_le h

/-- `treeEditDist` is attained by some edit sequence. -/
theorem treeEditDist_mem_reach {α : Type*} (T₁ T₂ : FinRootedTree α) :
    TreeEditReach T₁ T₂ (treeEditDist T₁ T₂) := by
  have hne : { c : ℕ | TreeEditReach T₁ T₂ c }.Nonempty := TreeEditReach.exists_reach T₁ T₂
  exact Nat.sInf_mem hne

/-- Tree edit distance from a tree to itself is `0`. -/
@[simp]
theorem treeEditDist_self {α : Type*} (T : FinRootedTree α) : treeEditDist T T = 0 :=
  Nat.eq_zero_of_le_zero (treeEditDist_le_of_reach (TreeEditReach.refl T))

/-- Tree edit distance is symmetric. -/
theorem treeEditDist_comm {α : Type*} (T₁ T₂ : FinRootedTree α) :
    treeEditDist T₁ T₂ = treeEditDist T₂ T₁ :=
  le_antisymm
    (treeEditDist_le_of_reach (treeEditDist_mem_reach T₂ T₁).symm)
    (treeEditDist_le_of_reach (treeEditDist_mem_reach T₁ T₂).symm)

/-- Tree edit distance satisfies the triangle inequality. -/
theorem treeEditDist_triangle {α : Type*} (T₁ T₂ T₃ : FinRootedTree α) :
    treeEditDist T₁ T₃ ≤ treeEditDist T₁ T₂ + treeEditDist T₂ T₃ :=
  treeEditDist_le_of_reach
    (TreeEditReach.trans (treeEditDist_mem_reach T₁ T₂) (treeEditDist_mem_reach T₂ T₃))

/-- Inserting a node (leaf or internal node with reparenting) incurs exact edit distance `1`. -/
theorem treeEditDist_insertNode_eq_one {α : Type*} (T : FinRootedTree α) (p : Fin T.size)
    (a : α) (reparent : Finset (Fin T.size)) :
    treeEditDist T (T.insertNode p a reparent) = 1 := by
  have hle : treeEditDist T (T.insertNode p a reparent) ≤ 1 :=
    treeEditDist_le_of_reach (TreeEditReach.insertNode T p a reparent)
  have hne0 : treeEditDist T (T.insertNode p a reparent) ≠ 0 := by
    intro h0
    have hreach := treeEditDist_mem_reach T (T.insertNode p a reparent)
    rw [h0] at hreach
    have hsz := TreeEditReach.size_eq_of_treeEditReach_zero hreach
    change T.size = T.size + 1 at hsz
    omega
  omega

/-- Inserting a new root above `T.root` incurs exact edit distance `1`. -/
theorem treeEditDist_insertRoot_eq_one {α : Type*} (T : FinRootedTree α) (a : α) :
    treeEditDist T (T.insertRoot a) = 1 := by
  have hle : treeEditDist T (T.insertRoot a) ≤ 1 :=
    treeEditDist_le_of_reach (TreeEditReach.insertRoot T a)
  have hne0 : treeEditDist T (T.insertRoot a) ≠ 0 := by
    intro h0
    have hreach := treeEditDist_mem_reach T (T.insertRoot a)
    rw [h0] at hreach
    have hsz := TreeEditReach.size_eq_of_treeEditReach_zero hreach
    change T.size = T.size + 1 at hsz
    omega
  omega

/-- Concrete non-vacuity witness for internal-node insertion/deletion with Zhang-Shasha
reparenting: inserting an internal node with label `10` beneath the root `0` of a 3-node tree
(reparenting both leaf children `1` and `2` beneath the new node) produces a 4-node tree at exact
unit edit distance `treeEditDist = 1`. -/
theorem treeEditDist_internalNode_witness :
    ∃ (T : FinRootedTree ℕ) (p : Fin T.size) (reparent : Finset (Fin T.size)),
      T.size = 3 ∧
      (T.insertNode p 10 reparent).size = 4 ∧
      reparent.card = 2 ∧
      (∀ w ∈ reparent,
        (T.insertNode p 10 reparent).parent w.castSucc = some (Fin.last T.size)) ∧
      (T.insertNode p 10 reparent).parent (Fin.last T.size) = some p.castSucc ∧
      treeEditDist T (T.insertNode p 10 reparent) = 1 := by
  let T : FinRootedTree ℕ :=
    { size := 3
      root := 0
      parent := fun v => if v = 0 then none else some 0
      label := fun v => v.val
      depth := fun v => if v = 0 then 0 else 1
      parent_root := rfl
      parent_isSome_of_ne_root := fun v hv => by simp [hv]
      depth_root := rfl
      depth_of_parent := fun v p hp => by
        by_cases h0 : v = 0
        · simp [h0] at hp
        · simp only [h0, ↓reduceIte, Option.some.injEq] at hp
          subst hp
          simp [h0] }
  let reparent : Finset (Fin T.size) := {(1 : Fin 3), (2 : Fin 3)}
  refine ⟨T, (0 : Fin 3), reparent, rfl, rfl, rfl, ?_, ?_,
    treeEditDist_insertNode_eq_one T (0 : Fin 3) 10 reparent⟩
  · intro w hw
    simp only [reparent, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;>
      · dsimp only [FinRootedTree.insertNode]
        rw [Fin.lastCases_castSucc]
        simp [T, reparent]
  · simp [FinRootedTree.insertNode]

end Papers.arxiv_2409_08519
