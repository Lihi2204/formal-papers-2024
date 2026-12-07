module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Kees van Berkel, "Proof Theory
   and Decision Procedures for Deontic STIT Logics", arXiv:2402.03148 (v2),
   https://arxiv.org/abs/2402.03148. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03148.StabilityModel
public import Mathlib.Data.Fintype.Pi

/-!
# Computable Tree Ancestors, `R^i`-Components, and Saturation Checkers

Formalizes computable (`Bool`) generation-tree ancestors and depth, `R^i`-path reachability,
loop-checking predicates (`DirectlyBlocked`, `IndirectlyBlocked`, `Unblocked`), and the repaired
saturation and stability predicates for Section 5 of Lyon and van Berkel (`arXiv:2402.03148v2`)
under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2402_03148.GenTree.parentStep`, `GenTree.properAncestorsFinset`,
  `GenTree.depth`: Computable ancestors and depth in a rooted generation tree.
- `Papers.arxiv_2402_03148.riComponent`: Computable `R^i`-path connected component.
- `Papers.arxiv_2402_03148.decideUnblocked`, `decideActiveUnblocked`,
  `decideEligibleAgBoxTarget`, `decideRepStable`: Computable (`Bool`) blocking and repaired
  stability checkers with exact `_eq_true_iff` bridges.

## Source correspondence
- `proofsearch_new.tex` (blocking and decidability of stability, lines 419–479).
-/

namespace Papers.arxiv_2402_03148

public section

/-! ### Generation-Tree Ancestors and Depth -/

namespace GenTree

/-- Iterate `T.parent` for `k` steps starting at `u`. -/
def parentStep (T : GenTree) : ℕ → ℕ → Option ℕ
  | 0, u => some u
  | k + 1, u =>
    match T.parent u with
    | none => none
    | some p => parentStep T k p

/-- Finite set of proper ancestors of `u` reachable within `m` parent steps. -/
def ancestorsUpTo (T : GenTree) : ℕ → ℕ → Finset ℕ
  | 0, _ => ∅
  | m + 1, u =>
    match T.parent u with
    | none => ∅
    | some p => insert p (ancestorsUpTo T m p)

/-- Computable finite set of all proper ancestors of `u` in `T`. -/
def properAncestorsFinset (T : GenTree) (u : ℕ) : Finset ℕ :=
  ancestorsUpTo T T.vertices.card u

/-- Depth counter iterating `T.parent` up to `m` steps. -/
def depthAux (T : GenTree) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, u =>
    match T.parent u with
    | none => 0
    | some p => depthAux T m p + 1

/-- Depth of `u` in `T` (distance from `T.root` when `T.IsTree` and `u ∈ T.vertices`). -/
def depth (T : GenTree) (u : ℕ) : ℕ :=
  depthAux T T.vertices.card u

theorem parentStep_add (T : GenTree) (a b u : ℕ) :
    parentStep T (a + b) u = (parentStep T a u).bind (parentStep T b) := by
  induction a generalizing u with
  | zero => simp [parentStep]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [parentStep]
    cases h : T.parent u with
    | none => rfl
    | some p => exact ih p

theorem parentStep_some_imp_properAncestor {T : GenTree} {k u v : ℕ}
    (hk : 0 < k) (h : parentStep T k u = some v) : T.ProperAncestor v u := by
  induction k generalizing u with
  | zero => omega
  | succ k ih =>
    simp only [parentStep] at h
    cases hp : T.parent u with
    | none => rw [hp] at h; cases h
    | some p =>
      rw [hp] at h
      cases k with
      | zero =>
        simp only [parentStep, Option.some.injEq] at h
        subst h
        exact properAncestor_single hp
      | succ k' =>
        exact properAncestor_trans (ih (Nat.succ_pos k') h) (properAncestor_single hp)

theorem parentStep_some_le {T : GenTree} {k j u v : ℕ} (hjk : j ≤ k)
    (h : parentStep T k u = some v) : ∃ w, parentStep T j u = some w := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [parentStep_add] at h
  cases hj : parentStep T j u with
  | none => rw [hj] at h; cases h
  | some w => exact ⟨w, rfl⟩

theorem parentStep_len_lt_card {T : GenTree} (hT : T.IsTree) {k u v : ℕ}
    (hk : 0 < k) (h : parentStep T k u = some v) : k < T.vertices.card := by
  have hacyc := (T.isTree_iff).mp hT |>.1
  by_contra hge
  have hlt : T.vertices.card < k + 1 := by omega
  have hex : ∀ j : Fin (k + 1), ∃ w, parentStep T j.1 u = some w :=
    fun j ↦ parentStep_some_le (Nat.lt_succ_iff.mp j.2) h
  let f : Fin (k + 1) → ℕ := fun j ↦ (parentStep T j.1 u).getD 0
  have hf_eq : ∀ j : Fin (k + 1), parentStep T j.1 u = some (f j) := by
    intro j; rcases hex j with ⟨w, hw⟩; simp [f, hw]
  have hf_mem : ∀ j : Fin (k + 1), f j ∈ T.vertices := by
    intro j
    by_cases hj : j.1 = 0
    · have h0 : f j = u := by
        have := hf_eq j; rw [hj, parentStep, Option.some.injEq] at this; exact this.symm
      rw [h0]
      exact properAncestor_mem_right (parentStep_some_imp_properAncestor hk h)
    · exact properAncestor_mem_left
        (parentStep_some_imp_properAncestor (Nat.pos_of_ne_zero hj) (hf_eq j))
  have hmaps : Set.MapsTo f (Finset.univ : Finset (Fin (k + 1))) T.vertices :=
    fun j _ ↦ hf_mem j
  have hcard : T.vertices.card < (Finset.univ : Finset (Fin (k + 1))).card := by
    simpa using hlt
  rcases Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps with ⟨j₁, _, j₂, _, hne, heq⟩
  have hstep_of_lt : ∀ a b : Fin (k + 1), a.1 < b.1 → f a = f b → False := by
    intro a b hab hfab
    have hadd : a.1 + (b.1 - a.1) = b.1 := Nat.add_sub_of_le (Nat.le_of_lt hab)
    have h2 := hf_eq b
    rw [← hadd, parentStep_add, hf_eq a] at h2
    have hanc : T.ProperAncestor (f b) (f a) :=
      parentStep_some_imp_properAncestor (Nat.sub_pos_of_lt hab) (by simpa using h2)
    rw [hfab] at hanc
    exact hacyc (f b) hanc
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt' | hgt'
  · exact hstep_of_lt j₁ j₂ hlt' heq
  · exact hstep_of_lt j₂ j₁ hgt' heq.symm

theorem mem_ancestorsUpTo_imp {T : GenTree} {m u v : ℕ}
    (h : v ∈ ancestorsUpTo T m u) : T.ProperAncestor v u := by
  induction m generalizing u with
  | zero => simp [ancestorsUpTo] at h
  | succ m ih =>
    simp only [ancestorsUpTo] at h
    cases hp : T.parent u with
    | none => rw [hp] at h; simp at h
    | some p =>
      rw [hp, Finset.mem_insert] at h
      rcases h with rfl | h'
      · exact properAncestor_single hp
      · exact properAncestor_trans (ih h') (properAncestor_single hp)

theorem mem_ancestorsUpTo_of_parentStep {T : GenTree} {k m u v : ℕ}
    (hk : 0 < k) (hkm : k ≤ m) (h : parentStep T k u = some v) : v ∈ ancestorsUpTo T m u := by
  induction k generalizing m u with
  | zero => omega
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [parentStep] at h
      simp only [ancestorsUpTo]
      cases hp : T.parent u with
      | none => rw [hp] at h; cases h
      | some p =>
        rw [hp] at h
        rw [Finset.mem_insert]
        cases k with
        | zero =>
          simp only [parentStep, Option.some.injEq] at h
          exact Or.inl h.symm
        | succ k' =>
          exact Or.inr (ih (Nat.succ_pos k') (Nat.le_of_succ_le_succ hkm) h)

theorem exists_parentStep_of_properAncestor {T : GenTree} {v u : ℕ}
    (h : T.ProperAncestor v u) : ∃ k, 0 < k ∧ parentStep T k u = some v := by
  rw [T.properAncestor_iff] at h
  induction h with
  | single hp => exact ⟨1, Nat.one_pos, by simp [parentStep, hp]⟩
  | tail _ hp ih =>
    rcases ih with ⟨k, hk, hstep⟩
    exact ⟨k + 1, Nat.succ_pos k, by simp [parentStep, hp, hstep]⟩

theorem exists_parentStep_root {T : GenTree} (hT : T.IsTree) {u : ℕ} (hu : u ∈ T.vertices) :
    ∃ d, parentStep T d u = some T.root := by
  have hreach := ((T.isTree_iff).mp hT).2 u hu
  induction hreach with
  | refl => exact ⟨0, rfl⟩
  | tail _ hp ih =>
    rcases ih (T.parent_mem hp).2 with ⟨d, hd⟩
    exact ⟨d + 1, by simp [parentStep, hp, hd]⟩

/-- Exact equivalence between `properAncestorsFinset` and `ProperAncestor` on rooted trees. -/
theorem mem_properAncestorsFinset_iff {T : GenTree} (hT : T.IsTree) {u v : ℕ} :
    v ∈ T.properAncestorsFinset u ↔ T.ProperAncestor v u := by
  constructor
  · exact mem_ancestorsUpTo_imp
  · intro h
    rcases exists_parentStep_of_properAncestor h with ⟨k, hk, hstep⟩
    have hlt := parentStep_len_lt_card hT hk hstep
    exact mem_ancestorsUpTo_of_parentStep hk (Nat.le_of_lt hlt) hstep

theorem depthAux_of_parentStep_root {T : GenTree} {d m u : ℕ}
    (hdm : d ≤ m) (h : parentStep T d u = some T.root) : depthAux T m u = d := by
  induction d generalizing m u with
  | zero =>
    simp only [parentStep, Option.some.injEq] at h
    subst h
    cases m with
    | zero => rfl
    | succ m => simp [depthAux, T.parent_root]
  | succ d ih =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [parentStep] at h
      cases hp : T.parent u with
      | none => rw [hp] at h; cases h
      | some p =>
        rw [hp] at h
        simp [depthAux, hp, ih (Nat.le_of_succ_le_succ hdm) h]

theorem depth_eq_of_parentStep_root {T : GenTree} (hT : T.IsTree) {d u : ℕ}
    (h : parentStep T d u = some T.root) : T.depth u = d := by
  by_cases hd : d = 0
  · subst hd
    exact depthAux_of_parentStep_root (Nat.zero_le _) h
  · have hlt := parentStep_len_lt_card hT (Nat.pos_of_ne_zero hd) h
    exact depthAux_of_parentStep_root (Nat.le_of_lt hlt) h

theorem parentStep_depth_root {T : GenTree} (hT : T.IsTree) {u : ℕ} (hu : u ∈ T.vertices) :
    parentStep T (T.depth u) u = some T.root := by
  rcases exists_parentStep_root hT hu with ⟨d, hd⟩
  rwa [depth_eq_of_parentStep_root hT hd]

theorem depth_root (T : GenTree) : T.depth T.root = 0 :=
  depthAux_of_parentStep_root (Nat.zero_le _) rfl

theorem depth_eq_succ_of_parent {T : GenTree} (hT : T.IsTree) {u p : ℕ}
    (hp : T.parent u = some p) : T.depth u = T.depth p + 1 := by
  have hp_mem : p ∈ T.vertices := (T.parent_mem hp).2
  have hstep : parentStep T (T.depth p + 1) u = some T.root := by
    simp [parentStep, hp, parentStep_depth_root hT hp_mem]
  exact depth_eq_of_parentStep_root hT hstep

theorem parentStep_addEdge_of_mem {T : GenTree} {p u : ℕ}
    (hp : p ∈ T.vertices) (hu : u ∉ T.vertices) {d x y : ℕ}
    (hx : x ∈ T.vertices) (h : parentStep T d x = some y) :
    parentStep (T.addEdge p u) d x = some y := by
  induction d generalizing x with
  | zero => exact h
  | succ d ih =>
    have hne : x ≠ u := fun h' ↦ hu (h' ▸ hx)
    simp only [parentStep] at h ⊢
    rw [addEdge_parent_ne hp hu hne]
    cases hpx : T.parent x with
    | none => rw [hpx] at h; cases h
    | some q =>
      rw [hpx] at h
      exact ih (T.parent_mem hpx).2 h

theorem depth_addEdge_of_mem {T : GenTree} (hT : T.IsTree) {p u x : ℕ}
    (hp : p ∈ T.vertices) (hu : u ∉ T.vertices) (hx : x ∈ T.vertices) :
    (T.addEdge p u).depth x = T.depth x := by
  have hT' := addEdge_isTree hT hp hu
  have hstep : parentStep (T.addEdge p u) (T.depth x) x = some (T.addEdge p u).root := by
    rw [addEdge_root]
    exact parentStep_addEdge_of_mem hp hu hx (parentStep_depth_root hT hx)
  exact depth_eq_of_parentStep_root hT' hstep

theorem depth_addEdge_self {T : GenTree} (hT : T.IsTree) {p u : ℕ}
    (hp : p ∈ T.vertices) (hu : u ∉ T.vertices) :
    (T.addEdge p u).depth u = T.depth p + 1 := by
  have hT' := addEdge_isTree hT hp hu
  rw [depth_eq_succ_of_parent hT' (addEdge_parent_self hp hu), depth_addEdge_of_mem hT hp hu hp]

end GenTree

/-! ### Computable `R^i`-Path Component -/

/-- One undirected `R_{[i]}` neighborhood expansion step inside `labs`. -/
def riStepFinset {n : ℕ} (R : Finset (Fin n × ℕ × ℕ)) (labs : Finset ℕ) (i : Fin n)
    (S : Finset ℕ) : Finset ℕ :=
  S ∪ labs.filter (fun y ↦ ∃ x ∈ S, (i, x, y) ∈ R ∨ (i, y, x) ∈ R)

/-- Iterate `riStepFinset` `m` times. -/
def riComponentAux {n : ℕ} (R : Finset (Fin n × ℕ × ℕ)) (labs : Finset ℕ) (i : Fin n) :
    ℕ → Finset ℕ → Finset ℕ
  | 0, S => S
  | m + 1, S => riComponentAux R labs i m (riStepFinset R labs i S)

/-- Computable `R^i`-path component of `w` within `labs`. -/
def riComponent {n : ℕ} (R : Finset (Fin n × ℕ × ℕ)) (labs : Finset ℕ) (i : Fin n)
    (w : ℕ) : Finset ℕ :=
  riComponentAux R labs i labs.card {w}

private theorem subset_riStepFinset {n : ℕ} (R : Finset (Fin n × ℕ × ℕ)) (labs : Finset ℕ)
    (i : Fin n) (S : Finset ℕ) : S ⊆ riStepFinset R labs i S :=
  Finset.subset_union_left

private theorem riStepFinset_subset {n : ℕ} (R : Finset (Fin n × ℕ × ℕ)) (labs : Finset ℕ)
    (i : Fin n) {S : Finset ℕ} (hS : S ⊆ labs) : riStepFinset R labs i S ⊆ labs :=
  Finset.union_subset hS (Finset.filter_subset _ _)

private theorem subset_riComponentAux {n : ℕ} (R : Finset (Fin n × ℕ × ℕ)) (labs : Finset ℕ)
    (i : Fin n) (m : ℕ) (S : Finset ℕ) : S ⊆ riComponentAux R labs i m S := by
  induction m generalizing S with
  | zero => exact Finset.Subset.rfl
  | succ m ih => exact (subset_riStepFinset R labs i S).trans (ih _)

private theorem riComponentAux_eq_of_fixed {n : ℕ} (R : Finset (Fin n × ℕ × ℕ)) (labs : Finset ℕ)
    (i : Fin n) (m : ℕ) {S : Finset ℕ} (hfix : riStepFinset R labs i S = S) :
    riComponentAux R labs i m S = S := by
  induction m with
  | zero => rfl
  | succ m ih => simp [riComponentAux, hfix, ih]

private theorem riComponentAux_fixed {n : ℕ} (R : Finset (Fin n × ℕ × ℕ)) (labs : Finset ℕ)
    (i : Fin n) (m : ℕ) {S : Finset ℕ} (hS : S ⊆ labs) (hm : labs.card - S.card ≤ m) :
    riStepFinset R labs i (riComponentAux R labs i m S) = riComponentAux R labs i m S := by
  induction m generalizing S with
  | zero =>
    have hle : labs.card ≤ S.card := by omega
    have heq : S = labs := Finset.eq_of_subset_of_card_le hS hle
    rw [heq]
    exact Finset.Subset.antisymm (riStepFinset_subset R labs i Finset.Subset.rfl)
      (subset_riStepFinset R labs i labs)
  | succ m ih =>
    simp only [riComponentAux]
    by_cases hfix : riStepFinset R labs i S = S
    · rw [hfix, riComponentAux_eq_of_fixed R labs i m hfix, hfix]
    · have hss : S ⊂ riStepFinset R labs i S :=
        Finset.ssubset_iff_subset_ne.mpr ⟨subset_riStepFinset R labs i S, Ne.symm hfix⟩
      have hlt : S.card < (riStepFinset R labs i S).card := Finset.card_lt_card hss
      exact ih (riStepFinset_subset R labs i hS) (by omega)

private theorem riComponentAux_sound {n : ℕ} (R : Finset (Fin n × ℕ × ℕ)) (labs : Finset ℕ)
    (i : Fin n) (w : ℕ) (m : ℕ) {S : Finset ℕ} (hS : ∀ x ∈ S, RiPath R i w x) :
    ∀ u ∈ riComponentAux R labs i m S, RiPath R i w u := by
  induction m generalizing S with
  | zero => exact hS
  | succ m ih =>
    apply ih
    intro y hy
    simp only [riStepFinset, Finset.mem_union, Finset.mem_filter] at hy
    rcases hy with hy | ⟨_, x, hx, hstep⟩
    · exact hS y hy
    · exact riPath_tail (hS x hx) hstep

/-- Exact equivalence between `riComponent` and `RiPath` on `Λ.labels`. -/
theorem mem_riComponent_iff {n : ℕ} {Λ : Sequent n} {i : Fin n} {w u : ℕ}
    (hw : w ∈ Λ.labels) :
    u ∈ riComponent Λ.rel Λ.labels i w ↔ RiPath Λ.rel i w u := by
  constructor
  · intro hu
    exact riComponentAux_sound Λ.rel Λ.labels i w Λ.labels.card
      (fun x hx ↦ by simp only [Finset.mem_singleton] at hx; subst hx; exact riPath_refl _ _ _)
      u hu
  · intro hpath
    have hfix : riStepFinset Λ.rel Λ.labels i (riComponent Λ.rel Λ.labels i w) =
        riComponent Λ.rel Λ.labels i w :=
      riComponentAux_fixed Λ.rel Λ.labels i Λ.labels.card
        (Finset.singleton_subset_iff.mpr hw) (by omega)
    induction hpath using riPath_ind with
    | refl =>
      exact subset_riComponentAux Λ.rel Λ.labels i Λ.labels.card {w} (Finset.mem_singleton_self w)
    | @tail a b _ hstep ih =>
      have hb : b ∈ Λ.labels := by
        rcases hstep with h | h
        · exact Sequent.mem_labels_iff.mpr (Or.inr (Or.inl ⟨i, a, h⟩))
        · exact Sequent.mem_labels_iff.mpr (Or.inl ⟨i, a, h⟩)
      rw [← hfix]
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, a, ih, hstep⟩)

/-! ### Computable (`Bool`) Blocking and Repaired Saturation Checkers -/

/-- Computable checker for `DirectlyBlockedBy Λ T v u`. -/
def decideDirectlyBlockedBy {n : ℕ} (Λ : Sequent n) (T : GenTree) (v u : ℕ) : Bool :=
  decide (u ∈ T.properAncestorsFinset v ∧ u ≠ T.root ∧
    (∀ i : Fin n, (i, v) ∈ Λ.ideal ↔ (i, u) ∈ Λ.ideal) ∧ Λ.restrict v = Λ.restrict u)

theorem decideDirectlyBlockedBy_eq_true_iff {n : ℕ} {Λ : Sequent n} {T : GenTree} (hT : T.IsTree)
    {v u : ℕ} :
    decideDirectlyBlockedBy Λ T v u = true ↔ DirectlyBlockedBy Λ T v u := by
  simp [decideDirectlyBlockedBy, directlyBlockedBy_iff, T.mem_properAncestorsFinset_iff hT]

/-- Computable checker for `DirectlyBlocked Λ T v`. -/
def decideDirectlyBlocked {n : ℕ} (Λ : Sequent n) (T : GenTree) (v : ℕ) : Bool :=
  decide (∃ u ∈ T.properAncestorsFinset v, decideDirectlyBlockedBy Λ T v u = true)

theorem decideDirectlyBlocked_eq_true_iff {n : ℕ} {Λ : Sequent n} {T : GenTree} (hT : T.IsTree)
    {v : ℕ} :
    decideDirectlyBlocked Λ T v = true ↔ DirectlyBlocked Λ T v := by
  simp only [decideDirectlyBlocked, decide_eq_true_eq, directlyBlocked_iff]
  constructor
  · rintro ⟨u, _, h⟩
    exact ⟨u, (decideDirectlyBlockedBy_eq_true_iff hT).mp h⟩
  · rintro ⟨u, h⟩
    exact ⟨u, (T.mem_properAncestorsFinset_iff hT).mpr ((directlyBlockedBy_iff Λ T v u).mp h).1,
      (decideDirectlyBlockedBy_eq_true_iff hT).mpr h⟩

/-- Computable checker for `IndirectlyBlocked Λ T v`. -/
def decideIndirectlyBlocked {n : ℕ} (Λ : Sequent n) (T : GenTree) (v : ℕ) : Bool :=
  decide (∃ w ∈ T.properAncestorsFinset v, decideDirectlyBlocked Λ T w = true)

theorem decideIndirectlyBlocked_eq_true_iff {n : ℕ} {Λ : Sequent n} {T : GenTree} (hT : T.IsTree)
    {v : ℕ} :
    decideIndirectlyBlocked Λ T v = true ↔ IndirectlyBlocked Λ T v := by
  simp [decideIndirectlyBlocked, indirectlyBlocked_iff, T.mem_properAncestorsFinset_iff hT,
    decideDirectlyBlocked_eq_true_iff hT]

/-- Computable checker for `Blocked Λ T v`. -/
def decideBlocked {n : ℕ} (Λ : Sequent n) (T : GenTree) (v : ℕ) : Bool :=
  decideDirectlyBlocked Λ T v || decideIndirectlyBlocked Λ T v

theorem decideBlocked_eq_true_iff {n : ℕ} {Λ : Sequent n} {T : GenTree} (hT : T.IsTree) {v : ℕ} :
    decideBlocked Λ T v = true ↔ Blocked Λ T v := by
  simp [decideBlocked, blocked_iff, decideDirectlyBlocked_eq_true_iff hT,
    decideIndirectlyBlocked_eq_true_iff hT]

/-- Computable checker for `Unblocked Λ T v`. -/
def decideUnblocked {n : ℕ} (Λ : Sequent n) (T : GenTree) (v : ℕ) : Bool :=
  !decideBlocked Λ T v

theorem decideUnblocked_eq_true_iff {n : ℕ} {Λ : Sequent n} {T : GenTree} (hT : T.IsTree) {v : ℕ} :
    decideUnblocked Λ T v = true ↔ Unblocked Λ T v := by
  simp [decideUnblocked, unblocked_iff, ← Bool.not_eq_true, decideBlocked_eq_true_iff hT]

/-- Computable checker for `IsActiveUnblocked Λ T ioa anchor w`. -/
def decideActiveUnblocked {n : ℕ} (Λ : Sequent n) (T : GenTree) (ioa : Finset ℕ)
    (anchor : ℕ → Fin n → ℕ) (w : ℕ) : Bool :=
  decide (w ∈ Λ.labels ∧
    (if w ∈ ioa then ∀ i : Fin n, decideUnblocked Λ T (anchor w i) = true
     else decideUnblocked Λ T w = true))

theorem decideActiveUnblocked_eq_true_iff {n : ℕ} {Λ : Sequent n} {T : GenTree} (hT : T.IsTree)
    {ioa : Finset ℕ} {anchor : ℕ → Fin n → ℕ} {w : ℕ} :
    decideActiveUnblocked Λ T ioa anchor w = true ↔ IsActiveUnblocked Λ T ioa anchor w := by
  simp only [decideActiveUnblocked, decide_eq_true_eq, isActiveUnblocked_iff]
  by_cases hw : w ∈ ioa <;> simp [hw, decideUnblocked_eq_true_iff hT]

/-- Computable checker for `EligibleAgBoxTarget Λ T ioa anchor w`. -/
def decideEligibleAgBoxTarget {n : ℕ} (Λ : Sequent n) (T : GenTree) (ioa : Finset ℕ)
    (anchor : ℕ → Fin n → ℕ) (w : ℕ) : Bool :=
  decideActiveUnblocked Λ T ioa anchor w ||
    decide (w ∉ ioa ∧ decideDirectlyBlocked Λ T w = true ∧ decideIndirectlyBlocked Λ T w = false)

theorem decideEligibleAgBoxTarget_eq_true_iff {n : ℕ} {Λ : Sequent n} {T : GenTree} (hT : T.IsTree)
    {ioa : Finset ℕ} {anchor : ℕ → Fin n → ℕ} {w : ℕ} :
    decideEligibleAgBoxTarget Λ T ioa anchor w = true ↔ EligibleAgBoxTarget Λ T ioa anchor w := by
  simp [decideEligibleAgBoxTarget, eligibleAgBoxTarget_iff,
    decideActiveUnblocked_eq_true_iff hT, decideDirectlyBlocked_eq_true_iff hT,
    ← Bool.not_eq_true, decideIndirectlyBlocked_eq_true_iff hT]

/-- Computable checker for `(C_id)`. -/
def decideSatCId {n : ℕ} (Λ : Sequent n) : Bool :=
  decide (∀ p ∈ Λ.gamma, (p.1, p.2.neg) ∉ Λ.gamma)

theorem decideSatCId_eq_true_iff {n : ℕ} (Λ : Sequent n) :
    decideSatCId Λ = true ↔ SatCId Λ := by
  simp only [decideSatCId, decide_eq_true_eq, satCId_iff]
  constructor
  · intro h w _ φ hmem; exact h (w, φ) hmem
  · intro h ⟨w, φ⟩ hmem
    exact h w (Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inr ⟨φ, hmem⟩)))) φ hmem

/-- Computable checker for `(C_∨)`. -/
def decideSatCDis {n : ℕ} (Λ : Sequent n) : Bool :=
  decide (∀ p ∈ Λ.gamma,
    (match p.2 with
    | .or φ ψ => decide ((p.1, φ) ∈ Λ.gamma ∧ (p.1, ψ) ∈ Λ.gamma)
    | _ => true) = true)

theorem decideSatCDis_eq_true_iff {n : ℕ} (Λ : Sequent n) :
    decideSatCDis Λ = true ↔ SatCDis Λ := by
  simp only [decideSatCDis, decide_eq_true_eq, satCDis_iff]
  constructor
  · intro h w _ φ ψ hmem; simpa using h (w, .or φ ψ) hmem
  · intro h ⟨w, χ⟩ hmem
    cases χ with
    | or φ ψ =>
      simpa using
        h w (Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inr ⟨_, hmem⟩)))) φ ψ hmem
    | _ => rfl

/-- Computable checker for `(C_∧)`. -/
def decideSatCCon {n : ℕ} (Λ : Sequent n) : Bool :=
  decide (∀ p ∈ Λ.gamma,
    (match p.2 with
    | .and φ ψ => decide ((p.1, φ) ∈ Λ.gamma ∨ (p.1, ψ) ∈ Λ.gamma)
    | _ => true) = true)

theorem decideSatCCon_eq_true_iff {n : ℕ} (Λ : Sequent n) :
    decideSatCCon Λ = true ↔ SatCCon Λ := by
  simp only [decideSatCCon, decide_eq_true_eq, satCCon_iff]
  constructor
  · intro h w _ φ ψ hmem; simpa using h (w, .and φ ψ) hmem
  · intro h ⟨w, χ⟩ hmem
    cases χ with
    | and φ ψ =>
      simpa using
        h w (Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inr ⟨_, hmem⟩)))) φ ψ hmem
    | _ => rfl

/-- Computable checker for `(C_◇)`. -/
def decideSatCDia {n : ℕ} (Λ : Sequent n) : Bool :=
  decide (∀ p ∈ Λ.gamma,
    (match p.2 with
    | .dia φ => decide (∀ u ∈ Λ.labels, (u, φ) ∈ Λ.gamma)
    | _ => true) = true)

theorem decideSatCDia_eq_true_iff {n : ℕ} (Λ : Sequent n) :
    decideSatCDia Λ = true ↔ SatCDia Λ := by
  simp only [decideSatCDia, decide_eq_true_eq, satCDia_iff]
  constructor
  · intro h w _ u hu φ hmem
    have h' := h (w, .dia φ) hmem
    simp only [decide_eq_true_eq] at h'
    exact h' u hu
  · intro h ⟨w, χ⟩ hmem
    cases χ with
    | dia φ =>
      simp only [decide_eq_true_eq]
      intro u hu
      exact h w (Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inr ⟨_, hmem⟩)))) u hu φ hmem
    | _ => rfl

/-- Computable checker for repaired `(C_□)`. -/
def decideSatCBoxRep {n : ℕ} (Λ : Sequent n) (T : GenTree) (ioa : Finset ℕ)
    (anchor : ℕ → Fin n → ℕ) : Bool :=
  decide (∀ p ∈ Λ.gamma,
    (match p.2 with
    | .box φ => decide (∃ u ∈ Λ.labels,
        decideActiveUnblocked Λ T ioa anchor u = true ∧ (u, φ) ∈ Λ.gamma)
    | _ => true) = true)

theorem decideSatCBoxRep_eq_true_iff {n : ℕ} {Λ : Sequent n} {T : GenTree} (hT : T.IsTree)
    (ioa : Finset ℕ) (anchor : ℕ → Fin n → ℕ) :
    decideSatCBoxRep Λ T ioa anchor = true ↔ SatCBoxRep Λ T ioa anchor := by
  simp only [decideSatCBoxRep, decide_eq_true_eq, satCBoxRep_iff]
  constructor
  · intro h w _ φ hmem
    have h' := h (w, .box φ) hmem
    simp only [decide_eq_true_eq] at h'
    rcases h' with ⟨u, _, hu, hφ⟩
    exact ⟨u, (decideActiveUnblocked_eq_true_iff hT).mp hu, hφ⟩
  · intro h ⟨w, χ⟩ hmem
    cases χ with
    | box φ =>
      simp only [decide_eq_true_eq]
      rcases h w (Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inr ⟨_, hmem⟩)))) φ hmem with
        ⟨u, hu, hφ⟩
      exact ⟨u, ((isActiveUnblocked_iff Λ T ioa anchor u).mp hu).1,
        (decideActiveUnblocked_eq_true_iff hT).mpr hu, hφ⟩
    | _ => rfl

/-- Computable checker for `(C_⟨i⟩)`. -/
def decideSatCAgDia {n : ℕ} (Λ : Sequent n) : Bool :=
  decide (∀ p ∈ Λ.gamma,
    (match p.2 with
    | .agDia i φ => decide (∀ r ∈ Λ.rel, r.1 = i → r.2.1 = p.1 →
        (r.2.2, φ) ∈ Λ.gamma ∧ (r.2.2, .agDia i φ) ∈ Λ.gamma)
    | _ => true) = true)

theorem decideSatCAgDia_eq_true_iff {n : ℕ} (Λ : Sequent n) :
    decideSatCAgDia Λ = true ↔ SatCAgDia Λ := by
  simp only [decideSatCAgDia, decide_eq_true_eq, satCAgDia_iff]
  constructor
  · intro h w _ u _ i φ hmem hrel
    have h' := h (w, .agDia i φ) hmem
    simp only [decide_eq_true_eq] at h'
    exact h' (i, w, u) hrel rfl rfl
  · intro h ⟨w, χ⟩ hmem
    cases χ with
    | agDia i φ =>
      simp only [decide_eq_true_eq]
      rintro ⟨j, a, b⟩ hrel rfl rfl
      exact h a (Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inr ⟨_, hmem⟩))))
        b (Sequent.mem_labels_iff.mpr (Or.inr (Or.inl ⟨j, a, hrel⟩))) j φ hmem hrel
    | _ => rfl

/-- Computable checker for repaired `(C_[i])`. -/
def decideSatCAgBoxRep {n : ℕ} (Λ : Sequent n) (T : GenTree) (ioa : Finset ℕ)
    (anchor : ℕ → Fin n → ℕ) : Bool :=
  decide (∀ p ∈ Λ.gamma,
    (match p.2 with
    | .agBox i φ => decide (decideActiveUnblocked Λ T ioa anchor p.1 = true →
        ∃ u ∈ Λ.labels, decideEligibleAgBoxTarget Λ T ioa anchor u = true ∧
          (i, p.1, u) ∈ Λ.rel ∧ (u, φ) ∈ Λ.gamma)
    | _ => true) = true)

theorem decideSatCAgBoxRep_eq_true_iff {n : ℕ} {Λ : Sequent n} {T : GenTree} (hT : T.IsTree)
    (ioa : Finset ℕ) (anchor : ℕ → Fin n → ℕ) :
    decideSatCAgBoxRep Λ T ioa anchor = true ↔ SatCAgBoxRep Λ T ioa anchor := by
  simp only [decideSatCAgBoxRep, decide_eq_true_eq, satCAgBoxRep_iff]
  constructor
  · intro h w hw i φ hmem
    have h' := h (w, .agBox i φ) hmem
    simp only [decide_eq_true_eq] at h'
    rcases h' ((decideActiveUnblocked_eq_true_iff hT).mpr hw) with ⟨u, _, hu, hrel, hφ⟩
    exact ⟨u, (decideEligibleAgBoxTarget_eq_true_iff hT).mp hu, hrel, hφ⟩
  · intro h ⟨w, χ⟩ hmem
    cases χ with
    | agBox i φ =>
      simp only [decide_eq_true_eq]
      intro hw
      rcases h w ((decideActiveUnblocked_eq_true_iff hT).mp hw) i φ hmem with ⟨u, hu, hrel, hφ⟩
      exact ⟨u, Sequent.mem_labels_iff.mpr (Or.inr (Or.inl ⟨i, w, hrel⟩)),
        (decideEligibleAgBoxTarget_eq_true_iff hT).mpr hu, hrel, hφ⟩
    | _ => rfl

/-- Computable checker for `(C_ref)`. -/
def decideSatCRef {n : ℕ} (Λ : Sequent n) : Bool :=
  decide (∀ w ∈ Λ.labels, ∀ i : Fin n, (i, w, w) ∈ Λ.rel)

theorem decideSatCRef_eq_true_iff {n : ℕ} (Λ : Sequent n) :
    decideSatCRef Λ = true ↔ SatCRef Λ := by
  simp [decideSatCRef, satCRef_iff]

/-- Computable checker for `(C_euc)`. -/
def decideSatCEuc {n : ℕ} (Λ : Sequent n) : Bool :=
  decide (∀ r₁ ∈ Λ.rel, ∀ r₂ ∈ Λ.rel, r₁.1 = r₂.1 → r₁.2.1 = r₂.2.1 →
    (r₁.1, r₁.2.2, r₂.2.2) ∈ Λ.rel)

theorem decideSatCEuc_eq_true_iff {n : ℕ} (Λ : Sequent n) :
    decideSatCEuc Λ = true ↔ SatCEuc Λ := by
  simp only [decideSatCEuc, decide_eq_true_eq, satCEuc_iff]
  constructor
  · intro h w _ u _ v _ i hwu hwv; exact h (i, w, u) hwu (i, w, v) hwv rfl rfl
  · rintro h ⟨i₁, w₁, u₁⟩ h₁ ⟨i₂, w₂, v₂⟩ h₂ rfl rfl
    exact h w₁ (Sequent.mem_labels_iff.mpr (Or.inl ⟨i₁, u₁, h₁⟩))
      u₁ (Sequent.mem_labels_iff.mpr (Or.inr (Or.inl ⟨i₁, w₁, h₁⟩)))
      v₂ (Sequent.mem_labels_iff.mpr (Or.inr (Or.inl ⟨i₁, w₁, h₂⟩))) i₁ h₁ h₂

/-- Computable checker for `(C_⟐)`. -/
def decideSatCODi {n : ℕ} (Λ : Sequent n) : Bool :=
  decide (∀ p ∈ Λ.gamma,
    (match p.2 with
    | .perm i φ => decide (∀ q ∈ Λ.ideal, q.1 = i → (q.2, φ) ∈ Λ.gamma)
    | _ => true) = true)

theorem decideSatCODi_eq_true_iff {n : ℕ} (Λ : Sequent n) :
    decideSatCODi Λ = true ↔ SatCODi Λ := by
  simp only [decideSatCODi, decide_eq_true_eq, satCODi_iff]
  constructor
  · intro h w _ u _ i φ hmem hid
    have h' := h (w, .perm i φ) hmem
    simp only [decide_eq_true_eq] at h'
    exact h' (i, u) hid rfl
  · intro h ⟨w, χ⟩ hmem
    cases χ with
    | perm i φ =>
      simp only [decide_eq_true_eq]
      rintro ⟨j, u⟩ hid rfl
      exact h w (Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inr ⟨_, hmem⟩))))
        u (Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inl ⟨j, hid⟩)))) j φ hmem hid
    | _ => rfl

/-- Computable checker for repaired `(C_⊗)`. -/
def decideSatCOiRep {n : ℕ} (Λ : Sequent n) (T : GenTree) (ioa : Finset ℕ)
    (anchor : ℕ → Fin n → ℕ) : Bool :=
  decide (∀ p ∈ Λ.gamma,
    (match p.2 with
    | .ought i φ => decide (∃ u ∈ Λ.labels, decideActiveUnblocked Λ T ioa anchor u = true ∧
        (i, u) ∈ Λ.ideal ∧ (u, φ) ∈ Λ.gamma)
    | _ => true) = true)

theorem decideSatCOiRep_eq_true_iff {n : ℕ} {Λ : Sequent n} {T : GenTree} (hT : T.IsTree)
    (ioa : Finset ℕ) (anchor : ℕ → Fin n → ℕ) :
    decideSatCOiRep Λ T ioa anchor = true ↔ SatCOiRep Λ T ioa anchor := by
  simp only [decideSatCOiRep, decide_eq_true_eq, satCOiRep_iff]
  constructor
  · intro h w _ i φ hmem
    have h' := h (w, .ought i φ) hmem
    simp only [decide_eq_true_eq] at h'
    rcases h' with ⟨u, _, hu, hid, hφ⟩
    exact ⟨u, (decideActiveUnblocked_eq_true_iff hT).mp hu, hid, hφ⟩
  · intro h ⟨w, χ⟩ hmem
    cases χ with
    | ought i φ =>
      simp only [decide_eq_true_eq]
      rcases h w (Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inr ⟨_, hmem⟩)))) i φ hmem with
        ⟨u, hu, hid, hφ⟩
      exact ⟨u, ((isActiveUnblocked_iff Λ T ioa anchor u).mp hu).1,
        (decideActiveUnblocked_eq_true_iff hT).mpr hu, hid, hφ⟩
    | _ => rfl

/-- Computable checker for repaired `(C_D2)`. -/
def decideSatCD2Rep {n : ℕ} (Λ : Sequent n) (T : GenTree) (ioa : Finset ℕ)
    (anchor : ℕ → Fin n → ℕ) : Bool :=
  decide (∀ i : Fin n, ∃ w ∈ Λ.labels,
    decideActiveUnblocked Λ T ioa anchor w = true ∧ (i, w) ∈ Λ.ideal)

theorem decideSatCD2Rep_eq_true_iff {n : ℕ} {Λ : Sequent n} {T : GenTree} (hT : T.IsTree)
    (ioa : Finset ℕ) (anchor : ℕ → Fin n → ℕ) :
    decideSatCD2Rep Λ T ioa anchor = true ↔ SatCD2Rep Λ T ioa anchor := by
  simp only [decideSatCD2Rep, decide_eq_true_eq, satCD2Rep_iff]
  constructor
  · intro h i
    rcases h i with ⟨w, _, hw, hid⟩
    exact ⟨w, (decideActiveUnblocked_eq_true_iff hT).mp hw, hid⟩
  · intro h i
    rcases h i with ⟨w, hw, hid⟩
    exact ⟨w, ((isActiveUnblocked_iff Λ T ioa anchor w).mp hw).1,
      (decideActiveUnblocked_eq_true_iff hT).mpr hw, hid⟩

/-- Computable checker for `(C_D3)`. -/
def decideSatCD3 {n : ℕ} (Λ : Sequent n) : Bool :=
  decide (∀ q ∈ Λ.ideal, ∀ r ∈ Λ.rel, r.1 = q.1 → r.2.1 = q.2 → (q.1, r.2.2) ∈ Λ.ideal)

theorem decideSatCD3_eq_true_iff {n : ℕ} (Λ : Sequent n) :
    decideSatCD3 Λ = true ↔ SatCD3 Λ := by
  simp only [decideSatCD3, decide_eq_true_eq, satCD3_iff]
  constructor
  · intro h w _ u _ i hid hrel; exact h (i, w) hid (i, w, u) hrel rfl rfl
  · rintro h ⟨i₁, w₁⟩ hid ⟨i₂, w₂, u₂⟩ hrel rfl rfl
    exact h w₂ (Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inl ⟨i₂, hid⟩))))
      u₂ (Sequent.mem_labels_iff.mpr (Or.inr (Or.inl ⟨i₂, w₂, hrel⟩))) i₂ hid hrel

/-- Computable checker for `(C_APC)`. -/
def decideSatCAPC {n : ℕ} (k : ℕ) (Λ : Sequent n) : Bool :=
  decide (0 < k → ∀ i : Fin n,
    ∀ w ∈ Fintype.piFinset (fun _ : Fin (k + 1) ↦ Λ.labels),
      ∃ m j : Fin (k + 1), m ≠ j ∧ (i, w m, w j) ∈ Λ.rel)

theorem decideSatCAPC_eq_true_iff {n : ℕ} (k : ℕ) (Λ : Sequent n) :
    decideSatCAPC k Λ = true ↔ SatCAPC k Λ := by
  simp only [decideSatCAPC, decide_eq_true_eq, satCAPC_iff, Fintype.mem_piFinset]

/-- Computable checker for repaired `Ioa^T`-satisfiability. -/
def decideRepIoaSatisfied {n : ℕ} (Λ : Sequent n) (T : GenTree) (ioa : Finset ℕ)
    (anchor : ℕ → Fin n → ℕ) : Bool :=
  decide (∀ w ∈ Fintype.piFinset (fun _ : Fin n ↦
      Λ.labels.filter (fun x ↦ decideActiveUnblocked Λ T ioa anchor x = true)),
    ∃ u ∈ Λ.labels, decideActiveUnblocked Λ T ioa anchor u = true ∧
      ∀ i : Fin n, u ∈ riComponent Λ.rel Λ.labels i (w i))

theorem decideRepIoaSatisfied_eq_true_iff {n : ℕ} {Λ : Sequent n} {T : GenTree} (hT : T.IsTree)
    (ioa : Finset ℕ) (anchor : ℕ → Fin n → ℕ) :
    decideRepIoaSatisfied Λ T ioa anchor = true ↔ RepIoaSatisfied Λ T ioa anchor := by
  simp only [decideRepIoaSatisfied, decide_eq_true_eq, repIoaSatisfied_iff, Fintype.mem_piFinset,
    Finset.mem_filter]
  constructor
  · intro h w hw
    have hw' : ∀ i : Fin n, w i ∈ Λ.labels ∧ decideActiveUnblocked Λ T ioa anchor (w i) = true :=
      fun i ↦ ⟨((isActiveUnblocked_iff Λ T ioa anchor (w i)).mp (hw i)).1,
        (decideActiveUnblocked_eq_true_iff hT).mpr (hw i)⟩
    rcases h w hw' with ⟨u, _, hu, hpath⟩
    exact ⟨u, (decideActiveUnblocked_eq_true_iff hT).mp hu,
      fun i ↦ (mem_riComponent_iff (hw' i).1).mp (hpath i)⟩
  · intro h w hw
    rcases h w (fun i ↦ (decideActiveUnblocked_eq_true_iff hT).mp (hw i).2) with ⟨u, hu, hpath⟩
    exact ⟨u, ((isActiveUnblocked_iff Λ T ioa anchor u).mp hu).1,
      (decideActiveUnblocked_eq_true_iff hT).mpr hu,
      fun i ↦ (mem_riComponent_iff (hw i).1).mpr (hpath i)⟩

/-- Computable checker for `IsRepStable k Λ T ioa anchor`. -/
def decideRepStable {n : ℕ} (k : ℕ) (Λ : Sequent n) (T : GenTree) (ioa : Finset ℕ)
    (anchor : ℕ → Fin n → ℕ) : Bool :=
  decideSatCId Λ && decideSatCDis Λ && decideSatCCon Λ && decideSatCDia Λ &&
  decideSatCBoxRep Λ T ioa anchor && decideSatCAgDia Λ && decideSatCAgBoxRep Λ T ioa anchor &&
  decideSatCRef Λ && decideSatCEuc Λ && decideSatCODi Λ && decideSatCOiRep Λ T ioa anchor &&
  decideSatCD2Rep Λ T ioa anchor && decideSatCD3 Λ && decideSatCAPC k Λ &&
  decideRepIoaSatisfied Λ T ioa anchor

theorem decideRepStable_eq_true_iff {n : ℕ} {k : ℕ} {Λ : Sequent n} {T : GenTree} (hT : T.IsTree)
    {ioa : Finset ℕ} {anchor : ℕ → Fin n → ℕ} :
    decideRepStable k Λ T ioa anchor = true ↔ IsRepStable k Λ T ioa anchor := by
  simp only [decideRepStable, Bool.and_eq_true, decideSatCId_eq_true_iff,
    decideSatCDis_eq_true_iff, decideSatCCon_eq_true_iff, decideSatCDia_eq_true_iff,
    decideSatCBoxRep_eq_true_iff hT, decideSatCAgDia_eq_true_iff,
    decideSatCAgBoxRep_eq_true_iff hT, decideSatCRef_eq_true_iff, decideSatCEuc_eq_true_iff,
    decideSatCODi_eq_true_iff, decideSatCOiRep_eq_true_iff hT, decideSatCD2Rep_eq_true_iff hT,
    decideSatCD3_eq_true_iff, decideSatCAPC_eq_true_iff, decideRepIoaSatisfied_eq_true_iff hT]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
      h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
      h11⟩, h12⟩, h13⟩, h14⟩, h15⟩

end

end Papers.arxiv_2402_03148
