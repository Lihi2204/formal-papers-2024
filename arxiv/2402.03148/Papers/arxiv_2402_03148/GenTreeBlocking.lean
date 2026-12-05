module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Kees van Berkel, "Proof Theory
   and Decision Procedures for Deontic STIT Logics", arXiv:2402.03148 (v1),
   https://arxiv.org/abs/2402.03148. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03148.ProofSearchDefs

/-!
# Generation Trees, Blocking, and Saturation Conditions

Formalizes generation trees (`def:generation-tree`, `lem:gen-tree-is-tree`), direct and indirect
blocking (`def:blocking`, `rmk:ioat-label-unblocked`), and both the literal and repaired
saturation conditions (`proofsearch_new.tex:435-470`) for Section 5 of Lyon and van Berkel
(`arXiv:2402.03148v1`).

## Main declarations
- `Papers.arxiv_2402_03148.GenTree`, `GenTree.IsTree`, `Thread.genTree`,
  `Thread.genTree_isTree`: Generation trees of proof-search threads.
- `Papers.arxiv_2402_03148.DirectlyBlockedBy`, `DirectlyBlocked`, `IndirectlyBlocked`,
  `Blocked`, `Unblocked`, `Thread.ioa_unblocked`: Loop-checking predicates.
- `Papers.arxiv_2402_03148.IsStable`: Literal saturation conditions (`proofsearch_new.tex:435`).
- `Papers.arxiv_2402_03148.IsActiveUnblocked`, `EligibleAgBoxTarget`, `IsRepStable`:
  Repaired saturation conditions closing indirect-blocking and `Ioa^T`-anchor gaps.

## Source correspondence
- `proofsearch_new.tex` (`def:generation-tree`, `lem:gen-tree-is-tree`, `def:blocking`,
  `rmk:ioat-label-unblocked`, saturation conditions, lines 378–470).
-/

namespace Papers.arxiv_2402_03148

public section

/-! ### Generation Tree and Blocking (`proofsearch_new.tex:378-428`) -/

/-- Generation tree `G_Λ^T = (V, E)` tracking non-`Ioa^T` label creation along a thread
(`def:generation-tree`, `proofsearch_new.tex:378-397`). -/
structure GenTree where
  /-- Finite set `V` of vertices (generated non-`Ioa^T` labels). -/
  vertices : Finset ℕ
  /-- Root label `w₀` of the generation tree. -/
  root : ℕ
  /-- Parent map encoding directed edge `(p, u) ∈ E` as `parent u = some p`. -/
  parent : ℕ → Option ℕ
  /-- The root belongs to `vertices`. -/
  root_mem : root ∈ vertices
  /-- The root has no parent. -/
  parent_root : parent root = none
  /-- Every edge `(p, u)` connects vertices inside `vertices`. -/
  parent_mem : ∀ {u p : ℕ}, parent u = some p → u ∈ vertices ∧ p ∈ vertices

namespace GenTree

/-- Single-vertex generation tree rooted at `w`. -/
def singleton (w : ℕ) : GenTree where
  vertices := {w}
  root := w
  parent := fun _ ↦ none
  root_mem := Finset.mem_singleton_self w
  parent_root := rfl
  parent_mem := fun h ↦ by cases h

@[simp] theorem singleton_vertices (w : ℕ) : (singleton w).vertices = {w} := by rfl
@[simp] theorem singleton_root (w : ℕ) : (singleton w).root = w := by rfl
@[simp] theorem singleton_parent (w x : ℕ) : (singleton w).parent x = none := by rfl

/-- Add a fresh leaf `u` as a child of an existing vertex `p` in `T` (no-op if side conditions
fail). -/
def addEdge (T : GenTree) (p u : ℕ) : GenTree :=
  if h : p ∈ T.vertices ∧ u ∉ T.vertices then
    { vertices := insert u T.vertices
      root := T.root
      parent := fun x ↦ if x = u then some p else T.parent x
      root_mem := Finset.mem_insert_of_mem T.root_mem
      parent_root := by
        have hru : T.root ≠ u := fun h' ↦ h.2 (h' ▸ T.root_mem)
        simp [hru, T.parent_root]
      parent_mem := by
        intro x q hxq
        by_cases hxu : x = u
        · subst hxu
          simp only [↓reduceIte, Option.some.injEq] at hxq
          subst hxq
          exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem h.1⟩
        · simp only [hxu, ↓reduceIte] at hxq
          have hmem := T.parent_mem hxq
          exact ⟨Finset.mem_insert_of_mem hmem.1, Finset.mem_insert_of_mem hmem.2⟩ }
  else T

theorem addEdge_vertices {T : GenTree} {p u : ℕ} (hp : p ∈ T.vertices) (hu : u ∉ T.vertices) :
    (T.addEdge p u).vertices = insert u T.vertices := by simp [addEdge, hp, hu]

theorem addEdge_root (T : GenTree) (p u : ℕ) : (T.addEdge p u).root = T.root := by
  by_cases h : p ∈ T.vertices ∧ u ∉ T.vertices <;> simp [addEdge, h]

theorem addEdge_parent_self {T : GenTree} {p u : ℕ} (hp : p ∈ T.vertices) (hu : u ∉ T.vertices) :
    (T.addEdge p u).parent u = some p := by simp [addEdge, hp, hu]

theorem addEdge_parent_ne {T : GenTree} {p u x : ℕ} (hp : p ∈ T.vertices) (hu : u ∉ T.vertices)
    (hx : x ≠ u) : (T.addEdge p u).parent x = T.parent x := by simp [addEdge, hp, hu, hx]

/-- Proper ancestor relation in `T`: `T.ProperAncestor v u` means `v` is a proper ancestor of `u`
(there is a non-empty directed path from `v` to `u`). -/
def ProperAncestor (T : GenTree) : ℕ → ℕ → Prop :=
  Relation.TransGen (fun v u ↦ T.parent u = some v)

theorem properAncestor_iff (T : GenTree) (v u : ℕ) :
    T.ProperAncestor v u ↔ Relation.TransGen (fun a b ↦ T.parent b = some a) v u := by rfl

theorem properAncestor_single {T : GenTree} {v u : ℕ} (h : T.parent u = some v) :
    T.ProperAncestor v u := Relation.TransGen.single h

theorem properAncestor_trans {T : GenTree} {a b c : ℕ}
    (h₁ : T.ProperAncestor a b) (h₂ : T.ProperAncestor b c) : T.ProperAncestor a c :=
  Relation.TransGen.trans h₁ h₂

theorem properAncestor_mem_left {T : GenTree} {v u : ℕ} (h : T.ProperAncestor v u) :
    v ∈ T.vertices := by
  induction h with
  | single h' => exact (T.parent_mem h').2
  | tail _ _ ih => exact ih

theorem properAncestor_mem_right {T : GenTree} {v u : ℕ} (h : T.ProperAncestor v u) :
    u ∈ T.vertices := by
  induction h with
  | single h' => exact (T.parent_mem h').1
  | tail _ h' _ => exact (T.parent_mem h').1

theorem not_properAncestor_root (T : GenTree) (v : ℕ) : ¬ T.ProperAncestor v T.root := by
  intro h
  cases h with
  | single h1 => rw [T.parent_root] at h1; cases h1
  | tail _ h2 => rw [T.parent_root] at h2; cases h2

/-- Rooted tree property (`lem:gen-tree-is-tree`): `T` is acyclic and every vertex in
`T.vertices` is reachable from `T.root`. -/
def IsTree (T : GenTree) : Prop :=
  (∀ v : ℕ, ¬ T.ProperAncestor v v) ∧
  (∀ v ∈ T.vertices, Relation.ReflTransGen (fun p u ↦ T.parent u = some p) T.root v)

theorem isTree_iff (T : GenTree) :
    T.IsTree ↔
      (∀ v : ℕ, ¬ T.ProperAncestor v v) ∧
      (∀ v ∈ T.vertices, Relation.ReflTransGen (fun p u ↦ T.parent u = some p) T.root v) := by rfl

theorem singleton_isTree (w : ℕ) : (singleton w).IsTree := by
  refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · cases hv with
    | single h1 => simp at h1
    | tail _ h2 => simp at h2
  · simp only [singleton_vertices, Finset.mem_singleton] at hv
    subst hv
    exact Relation.ReflTransGen.refl

private theorem transGen_head {α : Type*} {R : α → α → Prop} {a b : α}
    (h : Relation.TransGen R a b) : ∃ c, R a c := by
  induction h with
  | single h1 => exact ⟨_, h1⟩
  | tail _ _ ih => exact ih

private theorem addEdge_parent_mem_old {T : GenTree} {p u x q : ℕ}
    (hp : p ∈ T.vertices) (hu : u ∉ T.vertices) (hxq : (T.addEdge p u).parent x = some q) :
    q ∈ T.vertices := by
  by_cases hxu : x = u
  · subst hxu
    rw [addEdge_parent_self hp hu, Option.some.injEq] at hxq
    exact hxq ▸ hp
  · rw [addEdge_parent_ne hp hu hxu] at hxq
    exact (T.parent_mem hxq).2

private theorem addEdge_properAncestor_of_ne {T : GenTree} {p u a b : ℕ}
    (hp : p ∈ T.vertices) (hu : u ∉ T.vertices)
    (h : (T.addEdge p u).ProperAncestor a b) (hb : b ≠ u) : T.ProperAncestor a b := by
  induction h with
  | single h' =>
    rw [addEdge_parent_ne hp hu hb] at h'
    exact Relation.TransGen.single h'
  | tail _ hstep ih =>
    have hc_ne : _ ≠ u := fun h' ↦ hu (h' ▸ addEdge_parent_mem_old hp hu hstep)
    rw [addEdge_parent_ne hp hu hb] at hstep
    exact Relation.TransGen.tail (ih hc_ne) hstep

private theorem addEdge_reflTransGen_mono {T : GenTree} {p u a b : ℕ}
    (hp : p ∈ T.vertices) (hu : u ∉ T.vertices)
    (h : Relation.ReflTransGen (fun q x ↦ T.parent x = some q) a b) :
    Relation.ReflTransGen (fun q x ↦ (T.addEdge p u).parent x = some q) a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    have hne : _ ≠ u := fun h' ↦ hu (h' ▸ (T.parent_mem hstep).1)
    exact Relation.ReflTransGen.tail ih (by rw [addEdge_parent_ne hp hu hne]; exact hstep)

/-- Adding a fresh leaf `u` to a vertex `p ∈ T.vertices` preserves the rooted tree property. -/
theorem addEdge_isTree {T : GenTree} {p u : ℕ} (hT : T.IsTree)
    (hp : p ∈ T.vertices) (hu : u ∉ T.vertices) : (T.addEdge p u).IsTree := by
  refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · by_cases hvu : v = u
    · subst hvu
      rcases transGen_head hv with ⟨_, h1⟩
      exact hu (addEdge_parent_mem_old hp hu h1)
    · exact hT.1 v (addEdge_properAncestor_of_ne hp hu hv hvu)
  · rw [addEdge_root]
    rw [addEdge_vertices hp hu, Finset.mem_insert] at hv
    rcases hv with rfl | hv
    · exact Relation.ReflTransGen.tail (addEdge_reflTransGen_mono hp hu (hT.2 p hp))
        (addEdge_parent_self hp hu)
    · exact addEdge_reflTransGen_mono hp hu (hT.2 v hv)

end GenTree

/-- Generation tree `G_Λ^T` constructed from a thread starting at `∅ ⇒ w₀ : φ`
(`def:generation-tree`, `proofsearch_new.tex:378-397`). -/
def Thread.genTree {n k : ℕ} {w₀ : ℕ} {φ : Formula n} {Λ : Sequent n} {ioa : Finset ℕ} :
    Thread n k (Sequent.singleton n w₀ φ) Λ ioa → GenTree
  | .nil => GenTree.singleton w₀
  | .snoc .nonGen t _ => t.genTree
  | .snoc (.boxR _ u _) t _ => t.genTree.addEdge w₀ u
  | .snoc (.oughtR _ _ u _) t _ => t.genTree.addEdge w₀ u
  | .snoc (.d2 _ u) t _ => t.genTree.addEdge w₀ u
  | .snoc (.agBoxR _ u v _) t _ => t.genTree.addEdge u v
  | .snoc (.stitlc _ u _ z _) t _ => t.genTree.addEdge u z
  | .snoc (.ioa _ _) t _ => t.genTree

@[simp] theorem Thread.genTree_nil {n k : ℕ} {w₀ : ℕ} {φ : Formula n} :
    (Thread.nil (n := n) (k := k) (start := Sequent.singleton n w₀ φ)).genTree =
      GenTree.singleton w₀ := by rfl

@[simp] theorem Thread.genTree_snoc_nonGen {n k : ℕ} {w₀ : ℕ} {φ : Formula n}
    {Λ Λ' : Sequent n} {ioa ioa' : Finset ℕ}
    (t : Thread n k (Sequent.singleton n w₀ φ) Λ ioa)
    (step : ThreadStep n k Λ ioa .nonGen Λ' ioa') :
    (Thread.snoc .nonGen t step).genTree = t.genTree := by rfl

@[simp] theorem Thread.genTree_snoc_boxR {n k : ℕ} {w₀ : ℕ} {φ ψ : Formula n}
    {Λ Λ' : Sequent n} {ioa ioa' : Finset ℕ} {w u : ℕ}
    (t : Thread n k (Sequent.singleton n w₀ φ) Λ ioa)
    (step : ThreadStep n k Λ ioa (.boxR w u ψ) Λ' ioa') :
    (Thread.snoc (.boxR w u ψ) t step).genTree = t.genTree.addEdge w₀ u := by rfl

@[simp] theorem Thread.genTree_snoc_oughtR {n k : ℕ} {w₀ : ℕ} {φ ψ : Formula n}
    {Λ Λ' : Sequent n} {ioa ioa' : Finset ℕ} {i : Fin n} {w u : ℕ}
    (t : Thread n k (Sequent.singleton n w₀ φ) Λ ioa)
    (step : ThreadStep n k Λ ioa (.oughtR i w u ψ) Λ' ioa') :
    (Thread.snoc (.oughtR i w u ψ) t step).genTree = t.genTree.addEdge w₀ u := by rfl

@[simp] theorem Thread.genTree_snoc_d2 {n k : ℕ} {w₀ : ℕ} {φ : Formula n}
    {Λ Λ' : Sequent n} {ioa ioa' : Finset ℕ} {i : Fin n} {u : ℕ}
    (t : Thread n k (Sequent.singleton n w₀ φ) Λ ioa)
    (step : ThreadStep n k Λ ioa (.d2 i u) Λ' ioa') :
    (Thread.snoc (.d2 i u) t step).genTree = t.genTree.addEdge w₀ u := by rfl

@[simp] theorem Thread.genTree_snoc_agBoxR {n k : ℕ} {w₀ : ℕ} {φ ψ : Formula n}
    {Λ Λ' : Sequent n} {ioa ioa' : Finset ℕ} {i : Fin n} {u v : ℕ}
    (t : Thread n k (Sequent.singleton n w₀ φ) Λ ioa)
    (step : ThreadStep n k Λ ioa (.agBoxR i u v ψ) Λ' ioa') :
    (Thread.snoc (.agBoxR i u v ψ) t step).genTree = t.genTree.addEdge u v := by rfl

@[simp] theorem Thread.genTree_snoc_stitlc {n k : ℕ} {w₀ : ℕ} {φ ψ : Formula n}
    {Λ Λ' : Sequent n} {ioa ioa' : Finset ℕ} {i : Fin n} {u v z : ℕ}
    (t : Thread n k (Sequent.singleton n w₀ φ) Λ ioa)
    (step : ThreadStep n k Λ ioa (.stitlc i u v z ψ) Λ' ioa') :
    (Thread.snoc (.stitlc i u v z ψ) t step).genTree = t.genTree.addEdge u z := by rfl

@[simp] theorem Thread.genTree_snoc_ioa {n k : ℕ} {w₀ : ℕ} {φ : Formula n}
    {Λ Λ' : Sequent n} {ioa ioa' : Finset ℕ} {w : Fin n → ℕ} {u : ℕ}
    (t : Thread n k (Sequent.singleton n w₀ φ) Λ ioa)
    (step : ThreadStep n k Λ ioa (.ioa w u) Λ' ioa') :
    (Thread.snoc (.ioa w u) t step).genTree = t.genTree := by rfl

theorem Thread.genTree_root {n k : ℕ} {w₀ : ℕ} {φ : Formula n} {Λ : Sequent n} {ioa : Finset ℕ}
    (t : Thread n k (Sequent.singleton n w₀ φ) Λ ioa) : t.genTree.root = w₀ := by
  induction t with
  | nil => rfl
  | snoc kind _ _ ih => cases kind <;> simp [Thread.genTree, GenTree.addEdge_root, ih]

private theorem addEdge_invariants {n : ℕ} {T : GenTree} {Λ Λ' : Sequent n} {ioa : Finset ℕ}
    {p u : ℕ} (hTree : T.IsTree) (hsub : T.vertices ⊆ Λ.labels)
    (hcov : ∀ x ∈ Λ.labels, x ∉ ioa → x ∈ T.vertices) (hdisj : ∀ x ∈ T.vertices, x ∉ ioa)
    (hp : p ∈ T.vertices) (hu : u ∉ Λ.labels) (hu_ioa : u ∉ ioa) (hΛ : Λ ⊆ Λ')
    (hu_mem : u ∈ Λ'.labels) (hnew : ∀ x ∈ Λ'.labels, x = u ∨ x ∈ Λ.labels) :
    (T.addEdge p u).IsTree ∧ (T.addEdge p u).vertices ⊆ Λ'.labels ∧
      (∀ x ∈ Λ'.labels, x ∉ ioa → x ∈ (T.addEdge p u).vertices) ∧
      (∀ x ∈ (T.addEdge p u).vertices, x ∉ ioa) := by
  have hu_nmem : u ∉ T.vertices := fun h ↦ hu (hsub h)
  refine ⟨GenTree.addEdge_isTree hTree hp hu_nmem, ?_, ?_, ?_⟩
  · intro x hx
    rw [GenTree.addEdge_vertices hp hu_nmem, Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact hu_mem
    · exact Sequent.labels_mono hΛ (hsub hx)
  · intro x hx hnioa
    rw [GenTree.addEdge_vertices hp hu_nmem, Finset.mem_insert]
    rcases hnew x hx with rfl | hx'
    · exact Or.inl rfl
    · exact Or.inr (hcov x hx' hnioa)
  · intro x hx
    rw [GenTree.addEdge_vertices hp hu_nmem, Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact hu_ioa
    · exact hdisj x hx

/-- Structural invariants of `t.genTree`: it is a rooted tree whose vertex set equals
`Λ.labels \ ioa` (disjoint from `ioa`, contained in `Λ.labels`). -/
theorem Thread.genTree_invariants {n k : ℕ} {w₀ : ℕ} {φ : Formula n} {Λ : Sequent n}
    {ioa : Finset ℕ} (t : Thread n k (Sequent.singleton n w₀ φ) Λ ioa) :
    t.genTree.IsTree ∧ t.genTree.vertices ⊆ Λ.labels ∧
      (∀ x ∈ Λ.labels, x ∉ ioa → x ∈ t.genTree.vertices) ∧
      (∀ x ∈ t.genTree.vertices, x ∉ ioa) := by
  induction t with
  | nil =>
    refine ⟨GenTree.singleton_isTree w₀, ?_, ?_, fun _ _ h ↦ by simp at h⟩
    · intro x hx
      simp only [Thread.genTree, GenTree.singleton_vertices, Finset.mem_singleton] at hx
      subst hx
      exact Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inr ⟨φ, by simp⟩)))
    · intro x hx _
      rw [Sequent.mem_labels_iff] at hx
      simp only [Sequent.singleton_rel, Sequent.singleton_ideal, Sequent.singleton_gamma,
        Finset.notMem_empty, exists_false, false_or, Finset.mem_singleton, Prod.mk.injEq] at hx
      rcases hx with ⟨_, rfl, _⟩
      simp [Thread.genTree]
  | snoc kind t step ih =>
    rcases ih with ⟨hTree, hsub, hcov, hdisj⟩
    have hΛ := step.subset
    have hroot : w₀ ∈ t.genTree.vertices :=
      Eq.mp (congrArg (· ∈ t.genTree.vertices) t.genTree_root) t.genTree.root_mem
    cases step with
    | nonGen h' =>
      refine ⟨hTree, hsub.trans (Sequent.labels_mono hΛ), ?_, hdisj⟩
      intro x hx hnioa; rw [h'.labels_eq] at hx; exact hcov x hx hnioa
    | boxR _ u ψ _ hu hu_ioa =>
      exact addEdge_invariants hTree hsub hcov hdisj hroot
        hu hu_ioa hΛ (mem_labels_insert_gamma.mpr (Or.inl rfl))
        (fun _ hx ↦ mem_labels_insert_gamma.mp hx)
    | oughtR i _ u ψ _ hu hu_ioa =>
      refine addEdge_invariants hTree hsub hcov hdisj hroot
        hu hu_ioa hΛ (mem_labels_insert_gamma.mpr (Or.inl rfl)) (fun _ hx ↦ ?_)
      rcases mem_labels_insert_gamma.mp hx with rfl | hx'
      · exact Or.inl rfl
      · exact mem_labels_insert_ideal.mp hx'
    | d2 i u hu hu_ioa =>
      exact addEdge_invariants hTree hsub hcov hdisj hroot
        hu hu_ioa hΛ (mem_labels_insert_ideal.mpr (Or.inl rfl))
        (fun _ hx ↦ mem_labels_insert_ideal.mp hx)
    | agBoxR i u v ψ hmem hu_nioa hv hv_ioa =>
      have hu_lab : u ∈ _ :=
        Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inr ⟨.agBox i ψ, hmem⟩)))
      refine addEdge_invariants hTree hsub hcov hdisj (hcov u hu_lab hu_nioa)
        hv hv_ioa hΛ (mem_labels_insert_gamma.mpr (Or.inl rfl)) (fun _ hx ↦ ?_)
      rcases mem_labels_insert_gamma.mp hx with rfl | hx'
      · exact Or.inl rfl
      · rcases mem_labels_insert_rel.mp hx' with rfl | rfl | hx''
        · exact Or.inr hu_lab
        · exact Or.inl rfl
        · exact Or.inr hx''
    | stitlc i u v z ψ hrel _ hu_nioa hz hz_ioa =>
      have hu_lab : u ∈ _ := Sequent.mem_labels_iff.mpr (Or.inl ⟨i, v, hrel⟩)
      refine addEdge_invariants hTree hsub hcov hdisj (hcov u hu_lab hu_nioa)
        hz hz_ioa hΛ (mem_labels_insert_gamma.mpr (Or.inl rfl)) (fun _ hx ↦ ?_)
      rcases mem_labels_insert_gamma.mp hx with rfl | hx'
      · exact Or.inl rfl
      · rcases mem_labels_insert_rel.mp hx' with rfl | rfl | hx''
        · exact Or.inr hu_lab
        · exact Or.inl rfl
        · exact Or.inr hx''
    | ioa w u hw hu _ =>
      refine ⟨hTree, hsub.trans (Sequent.labels_mono hΛ), ?_, ?_⟩
      · intro x hx hnioa
        simp only [Finset.mem_insert, not_or] at hnioa
        rcases mem_labels_union_ioa hx with h' | ⟨j, hxw⟩ | hxu
        · exact hcov x h' hnioa.2
        · exact hxw ▸ hcov (w j) (hw j).1 (hw j).2
        · exact absurd hxu hnioa.1
      · intro x hx
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun hxu ↦ hu (hxu ▸ hsub hx), hdisj x hx⟩

/-- `lem:gen-tree-is-tree` (`proofsearch_new.tex:400-409`): the generation tree of any thread
starting from `∅ ⇒ w₀ : φ` is a rooted tree. -/
theorem Thread.genTree_isTree {n k : ℕ} {w₀ : ℕ} {φ : Formula n} {Λ : Sequent n} {ioa : Finset ℕ}
    (t : Thread n k (Sequent.singleton n w₀ φ) Λ ioa) : t.genTree.IsTree :=
  t.genTree_invariants.1

/-- `DirectlyBlockedBy Λ T v u` (`def:blocking`, `proofsearch_new.tex:419-423`):
loop node `v` is directly blocked by its proper non-root ancestor `u` when they have identical
deontic ideality profiles and identical formula restrictions `Γ ↾ v = Γ ↾ u`. -/
def DirectlyBlockedBy {n : ℕ} (Λ : Sequent n) (T : GenTree) (v u : ℕ) : Prop :=
  T.ProperAncestor u v ∧ u ≠ T.root ∧
    (∀ i : Fin n, (i, v) ∈ Λ.ideal ↔ (i, u) ∈ Λ.ideal) ∧ Λ.restrict v = Λ.restrict u

theorem directlyBlockedBy_iff {n : ℕ} (Λ : Sequent n) (T : GenTree) (v u : ℕ) :
    DirectlyBlockedBy Λ T v u ↔
      T.ProperAncestor u v ∧ u ≠ T.root ∧
        (∀ i : Fin n, (i, v) ∈ Λ.ideal ↔ (i, u) ∈ Λ.ideal) ∧ Λ.restrict v = Λ.restrict u := by rfl

/-- `v` is directly blocked (a loop node) in `T` (`def:blocking`). -/
def DirectlyBlocked {n : ℕ} (Λ : Sequent n) (T : GenTree) (v : ℕ) : Prop :=
  ∃ u : ℕ, DirectlyBlockedBy Λ T v u

theorem directlyBlocked_iff {n : ℕ} (Λ : Sequent n) (T : GenTree) (v : ℕ) :
    DirectlyBlocked Λ T v ↔ ∃ u : ℕ, DirectlyBlockedBy Λ T v u := by rfl

/-- `v` is indirectly blocked in `T` if it has a directly blocked proper ancestor. -/
def IndirectlyBlocked {n : ℕ} (Λ : Sequent n) (T : GenTree) (v : ℕ) : Prop :=
  ∃ w : ℕ, T.ProperAncestor w v ∧ DirectlyBlocked Λ T w

theorem indirectlyBlocked_iff {n : ℕ} (Λ : Sequent n) (T : GenTree) (v : ℕ) :
    IndirectlyBlocked Λ T v ↔ ∃ w : ℕ, T.ProperAncestor w v ∧ DirectlyBlocked Λ T w := by rfl

/-- `v` is blocked in `T` if it is directly or indirectly blocked (`def:blocking`). -/
def Blocked {n : ℕ} (Λ : Sequent n) (T : GenTree) (v : ℕ) : Prop :=
  DirectlyBlocked Λ T v ∨ IndirectlyBlocked Λ T v

theorem blocked_iff {n : ℕ} (Λ : Sequent n) (T : GenTree) (v : ℕ) :
    Blocked Λ T v ↔ DirectlyBlocked Λ T v ∨ IndirectlyBlocked Λ T v := by rfl

/-- `v` is unblocked in `T` if it is not blocked (`def:blocking`). -/
def Unblocked {n : ℕ} (Λ : Sequent n) (T : GenTree) (v : ℕ) : Prop :=
  ¬ Blocked Λ T v

theorem unblocked_iff {n : ℕ} (Λ : Sequent n) (T : GenTree) (v : ℕ) :
    Unblocked Λ T v ↔ ¬ Blocked Λ T v := by rfl

/-- Any label outside `T.vertices` is unblocked (`rmk:ioat-label-unblocked`). -/
theorem unblocked_of_not_mem_vertices {n : ℕ} {Λ : Sequent n} {T : GenTree} {w : ℕ}
    (hw : w ∉ T.vertices) : Unblocked Λ T w := by
  rintro (⟨_, hanc, _⟩ | ⟨_, hanc, _⟩) <;> exact hw (GenTree.properAncestor_mem_right hanc)

/-- `rmk:ioat-label-unblocked` (`proofsearch_new.tex:427-428`): every `Ioa^T`-label of a thread
is unblocked in its generation tree. -/
theorem Thread.ioa_unblocked {n k : ℕ} {w₀ : ℕ} {φ : Formula n} {Λ : Sequent n} {ioa : Finset ℕ}
    (t : Thread n k (Sequent.singleton n w₀ φ) Λ ioa) {u : ℕ} (hu : u ∈ ioa) :
    Unblocked Λ t.genTree u :=
  unblocked_of_not_mem_vertices (fun hmem ↦ t.genTree_invariants.2.2.2 u hmem hu)

/-- The root of a generation tree is always unblocked. -/
theorem unblocked_root {n : ℕ} (Λ : Sequent n) (T : GenTree) : Unblocked Λ T T.root := by
  rintro (⟨u, hanc, _⟩ | ⟨u, hanc, _⟩) <;> exact T.not_properAncestor_root u hanc

/-- Every child of the root in a generation tree is unblocked (`rmk:admiss-rules-use`). -/
theorem unblocked_of_parent_root {n : ℕ} {Λ : Sequent n} {T : GenTree} {u : ℕ}
    (hp : T.parent u = some T.root) : Unblocked Λ T u := by
  have hanc_eq : ∀ z, T.ProperAncestor z u → z = T.root := by
    intro z hanc
    cases hanc with
    | single h1 => rw [hp, Option.some.injEq] at h1; exact h1.symm
    | tail hprev h2 =>
      rw [hp, Option.some.injEq] at h2; subst h2; exact absurd hprev (T.not_properAncestor_root z)
  rintro (⟨z, hanc, hz_ne, _⟩ | ⟨z, hanc, ⟨w, hw_anc, _⟩⟩)
  · exact hz_ne (hanc_eq z hanc)
  · rw [hanc_eq z hanc] at hw_anc; exact T.not_properAncestor_root w hw_anc

/-- If `v` is not indirectly blocked and is directly blocked by `u`, then `u` is unblocked. -/
theorem unblocked_of_directlyBlockedBy_of_not_indirectlyBlocked {n : ℕ} {Λ : Sequent n}
    {T : GenTree} {v u : ℕ} (hv : ¬ IndirectlyBlocked Λ T v) (hdb : DirectlyBlockedBy Λ T v u) :
    Unblocked Λ T u := by
  rintro (hdir | ⟨z, hzu, hzdir⟩)
  · exact hv ⟨u, hdb.1, hdir⟩
  · exact hv ⟨z, GenTree.properAncestor_trans hzu hdb.1, hzdir⟩

/-! ### Saturation Conditions: Literal and Repaired (`proofsearch_new.tex:435-470`) -/

/-- `(C_id)`: no label carries complementary formulae. -/
def SatCId {n : ℕ} (Λ : Sequent n) : Prop :=
  ∀ w ∈ Λ.labels, ∀ φ : Formula n, (w, φ) ∈ Λ.gamma → (w, φ.neg) ∉ Λ.gamma

theorem satCId_iff {n : ℕ} (Λ : Sequent n) :
    SatCId Λ ↔ ∀ w ∈ Λ.labels, ∀ φ : Formula n, (w, φ) ∈ Λ.gamma → (w, φ.neg) ∉ Λ.gamma := by
  rfl

/-- `(C_∨)`: disjunctions are decomposed at every label. -/
def SatCDis {n : ℕ} (Λ : Sequent n) : Prop :=
  ∀ w ∈ Λ.labels, ∀ φ ψ : Formula n,
    (w, .or φ ψ) ∈ Λ.gamma → (w, φ) ∈ Λ.gamma ∧ (w, ψ) ∈ Λ.gamma

theorem satCDis_iff {n : ℕ} (Λ : Sequent n) :
    SatCDis Λ ↔
      ∀ w ∈ Λ.labels, ∀ φ ψ : Formula n,
        (w, .or φ ψ) ∈ Λ.gamma → (w, φ) ∈ Λ.gamma ∧ (w, ψ) ∈ Λ.gamma := by
  rfl

/-- `(C_∧)`: conjunctions have at least one conjunct present. -/
def SatCCon {n : ℕ} (Λ : Sequent n) : Prop :=
  ∀ w ∈ Λ.labels, ∀ φ ψ : Formula n,
    (w, .and φ ψ) ∈ Λ.gamma → (w, φ) ∈ Λ.gamma ∨ (w, ψ) ∈ Λ.gamma

theorem satCCon_iff {n : ℕ} (Λ : Sequent n) :
    SatCCon Λ ↔
      ∀ w ∈ Λ.labels, ∀ φ ψ : Formula n,
        (w, .and φ ψ) ∈ Λ.gamma → (w, φ) ∈ Λ.gamma ∨ (w, ψ) ∈ Λ.gamma := by
  rfl

/-- `(C_◇)`: `◇φ` propagates `φ` to every label in `Λ`. -/
def SatCDia {n : ℕ} (Λ : Sequent n) : Prop :=
  ∀ w ∈ Λ.labels, ∀ u ∈ Λ.labels, ∀ φ : Formula n, (w, .dia φ) ∈ Λ.gamma → (u, φ) ∈ Λ.gamma

theorem satCDia_iff {n : ℕ} (Λ : Sequent n) :
    SatCDia Λ ↔
      ∀ w ∈ Λ.labels, ∀ u ∈ Λ.labels, ∀ φ : Formula n,
        (w, .dia φ) ∈ Λ.gamma → (u, φ) ∈ Λ.gamma := by
  rfl

/-- `(C_□)` (literal): `□φ` has an unblocked witness `u : φ ∈ Γ`. -/
def SatCBox {n : ℕ} (Λ : Sequent n) (T : GenTree) : Prop :=
  ∀ w ∈ Λ.labels, ∀ φ : Formula n,
    (w, .box φ) ∈ Λ.gamma → ∃ u ∈ Λ.labels, Unblocked Λ T u ∧ (u, φ) ∈ Λ.gamma

theorem satCBox_iff {n : ℕ} (Λ : Sequent n) (T : GenTree) :
    SatCBox Λ T ↔
      ∀ w ∈ Λ.labels, ∀ φ : Formula n,
        (w, .box φ) ∈ Λ.gamma → ∃ u ∈ Λ.labels, Unblocked Λ T u ∧ (u, φ) ∈ Λ.gamma := by
  rfl

/-- `(C_⟨i⟩)`: `⟨i⟩φ` propagates both `φ` and `⟨i⟩φ` along `R_{[i]}`. -/
def SatCAgDia {n : ℕ} (Λ : Sequent n) : Prop :=
  ∀ w ∈ Λ.labels, ∀ u ∈ Λ.labels, ∀ (i : Fin n) (φ : Formula n),
    (w, .agDia i φ) ∈ Λ.gamma → (i, w, u) ∈ Λ.rel →
      (u, φ) ∈ Λ.gamma ∧ (u, .agDia i φ) ∈ Λ.gamma

theorem satCAgDia_iff {n : ℕ} (Λ : Sequent n) :
    SatCAgDia Λ ↔
      ∀ w ∈ Λ.labels, ∀ u ∈ Λ.labels, ∀ (i : Fin n) (φ : Formula n),
        (w, .agDia i φ) ∈ Λ.gamma → (i, w, u) ∈ Λ.rel →
          (u, φ) ∈ Λ.gamma ∧ (u, .agDia i φ) ∈ Λ.gamma := by
  rfl

/-- `(C_[i])` (literal): unblocked `w : [i]φ` has a relational witness `u : φ`. -/
def SatCAgBox {n : ℕ} (Λ : Sequent n) (T : GenTree) : Prop :=
  ∀ w ∈ Λ.labels, ∀ (i : Fin n) (φ : Formula n),
    (w, .agBox i φ) ∈ Λ.gamma → Unblocked Λ T w →
      ∃ u ∈ Λ.labels, (i, w, u) ∈ Λ.rel ∧ (u, φ) ∈ Λ.gamma

theorem satCAgBox_iff {n : ℕ} (Λ : Sequent n) (T : GenTree) :
    SatCAgBox Λ T ↔
      ∀ w ∈ Λ.labels, ∀ (i : Fin n) (φ : Formula n),
        (w, .agBox i φ) ∈ Λ.gamma → Unblocked Λ T w →
          ∃ u ∈ Λ.labels, (i, w, u) ∈ Λ.rel ∧ (u, φ) ∈ Λ.gamma := by
  rfl

/-- `(C_ref)`: `R_{[i]}` is reflexive on `Lab(Λ)`. -/
def SatCRef {n : ℕ} (Λ : Sequent n) : Prop :=
  ∀ w ∈ Λ.labels, ∀ i : Fin n, (i, w, w) ∈ Λ.rel

theorem satCRef_iff {n : ℕ} (Λ : Sequent n) :
    SatCRef Λ ↔ ∀ w ∈ Λ.labels, ∀ i : Fin n, (i, w, w) ∈ Λ.rel := by
  rfl

/-- `(C_euc)`: `R_{[i]}` is Euclidean on `Lab(Λ)`. -/
def SatCEuc {n : ℕ} (Λ : Sequent n) : Prop :=
  ∀ w ∈ Λ.labels, ∀ u ∈ Λ.labels, ∀ v ∈ Λ.labels, ∀ i : Fin n,
    (i, w, u) ∈ Λ.rel → (i, w, v) ∈ Λ.rel → (i, u, v) ∈ Λ.rel

theorem satCEuc_iff {n : ℕ} (Λ : Sequent n) :
    SatCEuc Λ ↔
      ∀ w ∈ Λ.labels, ∀ u ∈ Λ.labels, ∀ v ∈ Λ.labels, ∀ i : Fin n,
        (i, w, u) ∈ Λ.rel → (i, w, v) ∈ Λ.rel → (i, u, v) ∈ Λ.rel := by
  rfl

/-- `(C_⟐)`: `⟐_i φ` propagates `φ` to every `I_{⊗_i}`-label. -/
def SatCODi {n : ℕ} (Λ : Sequent n) : Prop :=
  ∀ w ∈ Λ.labels, ∀ u ∈ Λ.labels, ∀ (i : Fin n) (φ : Formula n),
    (w, .perm i φ) ∈ Λ.gamma → (i, u) ∈ Λ.ideal → (u, φ) ∈ Λ.gamma

theorem satCODi_iff {n : ℕ} (Λ : Sequent n) :
    SatCODi Λ ↔
      ∀ w ∈ Λ.labels, ∀ u ∈ Λ.labels, ∀ (i : Fin n) (φ : Formula n),
        (w, .perm i φ) ∈ Λ.gamma → (i, u) ∈ Λ.ideal → (u, φ) ∈ Λ.gamma := by
  rfl

/-- `(C_⊗)` (literal): `⊗_i φ` has an unblocked `I_{⊗_i}`-witness `u : φ`. -/
def SatCOi {n : ℕ} (Λ : Sequent n) (T : GenTree) : Prop :=
  ∀ w ∈ Λ.labels, ∀ (i : Fin n) (φ : Formula n),
    (w, .ought i φ) ∈ Λ.gamma →
      ∃ u ∈ Λ.labels, Unblocked Λ T u ∧ (i, u) ∈ Λ.ideal ∧ (u, φ) ∈ Λ.gamma

theorem satCOi_iff {n : ℕ} (Λ : Sequent n) (T : GenTree) :
    SatCOi Λ T ↔
      ∀ w ∈ Λ.labels, ∀ (i : Fin n) (φ : Formula n),
        (w, .ought i φ) ∈ Λ.gamma →
          ∃ u ∈ Λ.labels, Unblocked Λ T u ∧ (i, u) ∈ Λ.ideal ∧ (u, φ) ∈ Λ.gamma := by
  rfl

/-- `(C_D2)` (literal): each agent has an unblocked `I_{⊗_i}`-label. -/
def SatCD2 {n : ℕ} (Λ : Sequent n) (T : GenTree) : Prop :=
  ∀ i : Fin n, ∃ w ∈ Λ.labels, Unblocked Λ T w ∧ (i, w) ∈ Λ.ideal

theorem satCD2_iff {n : ℕ} (Λ : Sequent n) (T : GenTree) :
    SatCD2 Λ T ↔ ∀ i : Fin n, ∃ w ∈ Λ.labels, Unblocked Λ T w ∧ (i, w) ∈ Λ.ideal := by
  rfl

/-- `(C_D3)`: `I_{⊗_i}` is closed along `R_{[i]}`. -/
def SatCD3 {n : ℕ} (Λ : Sequent n) : Prop :=
  ∀ w ∈ Λ.labels, ∀ u ∈ Λ.labels, ∀ i : Fin n,
    (i, w) ∈ Λ.ideal → (i, w, u) ∈ Λ.rel → (i, u) ∈ Λ.ideal

theorem satCD3_iff {n : ℕ} (Λ : Sequent n) :
    SatCD3 Λ ↔
      ∀ w ∈ Λ.labels, ∀ u ∈ Λ.labels, ∀ i : Fin n,
        (i, w) ∈ Λ.ideal → (i, w, u) ∈ Λ.rel → (i, u) ∈ Λ.ideal := by
  rfl

/-- `(C_APC)`: when `0 < k`, any `k + 1` labels contain two distinct `R_{[i]}`-related labels. -/
def SatCAPC {n : ℕ} (k : ℕ) (Λ : Sequent n) : Prop :=
  0 < k → ∀ (i : Fin n) (w : Fin (k + 1) → ℕ), (∀ r, w r ∈ Λ.labels) →
    ∃ m j : Fin (k + 1), m ≠ j ∧ (i, w m, w j) ∈ Λ.rel

theorem satCAPC_iff {n : ℕ} (k : ℕ) (Λ : Sequent n) :
    SatCAPC k Λ ↔
      0 < k → ∀ (i : Fin n) (w : Fin (k + 1) → ℕ), (∀ r, w r ∈ Λ.labels) →
        ∃ m j : Fin (k + 1), m ≠ j ∧ (i, w m, w j) ∈ Λ.rel := by
  rfl

/-- Literal stability (`proofsearch_new.tex:435-470`): all 14 literal saturation conditions
together with `Ioa^T`-satisfiability. -/
structure IsStable {n : ℕ} (k : ℕ) (Λ : Sequent n) (T : GenTree) (ioaLabels : Finset ℕ) : Prop where
  /-- Saturation condition `(C_id)`. -/
  id : SatCId Λ
  /-- Saturation condition `(C_∨)`. -/
  dis : SatCDis Λ
  /-- Saturation condition `(C_∧)`. -/
  con : SatCCon Λ
  /-- Saturation condition `(C_◇)`. -/
  dia : SatCDia Λ
  /-- Saturation condition `(C_□)`. -/
  box : SatCBox Λ T
  /-- Saturation condition `(C_⟨i⟩)`. -/
  agDia : SatCAgDia Λ
  /-- Saturation condition `(C_[i])`. -/
  agBox : SatCAgBox Λ T
  /-- Saturation condition `(C_ref)`. -/
  ref : SatCRef Λ
  /-- Saturation condition `(C_euc)`. -/
  euc : SatCEuc Λ
  /-- Saturation condition `(C_⟐)`. -/
  odi : SatCODi Λ
  /-- Saturation condition `(C_⊗)`. -/
  oi : SatCOi Λ T
  /-- Saturation condition `(C_D2)`. -/
  d2 : SatCD2 Λ T
  /-- Saturation condition `(C_D3)`. -/
  d3 : SatCD3 Λ
  /-- Saturation condition `(C_APC)`. -/
  apc : SatCAPC k Λ
  /-- `Ioa^T`-satisfiability of `Λ`. -/
  ioa : IoaSequentSatisfied Λ ioaLabels

/-- Active unblocked world predicate for the repaired stability construction: a non-`Ioa^T` label
must be unblocked in `T`, while an `Ioa^T`-label is active when all its anchors are unblocked. -/
def IsActiveUnblocked {n : ℕ} (Λ : Sequent n) (T : GenTree) (ioaLabels : Finset ℕ)
    (anchor : ℕ → Fin n → ℕ) (w : ℕ) : Prop :=
  w ∈ Λ.labels ∧
    (if w ∈ ioaLabels then ∀ i : Fin n, Unblocked Λ T (anchor w i) else Unblocked Λ T w)

theorem isActiveUnblocked_iff {n : ℕ} (Λ : Sequent n) (T : GenTree) (ioaLabels : Finset ℕ)
    (anchor : ℕ → Fin n → ℕ) (w : ℕ) :
    IsActiveUnblocked Λ T ioaLabels anchor w ↔
      w ∈ Λ.labels ∧
        (if w ∈ ioaLabels then ∀ i : Fin n, Unblocked Λ T (anchor w i) else Unblocked Λ T w) := by
  rfl

/-- Eligible target for `[i]φ` witnesses in the repaired saturation condition: either an active
unblocked label or a top-level (non-indirectly-blocked) non-`Ioa^T` loop node. -/
def EligibleAgBoxTarget {n : ℕ} (Λ : Sequent n) (T : GenTree) (ioaLabels : Finset ℕ)
    (anchor : ℕ → Fin n → ℕ) (w : ℕ) : Prop :=
  IsActiveUnblocked Λ T ioaLabels anchor w ∨
    (w ∉ ioaLabels ∧ DirectlyBlocked Λ T w ∧ ¬ IndirectlyBlocked Λ T w)

theorem eligibleAgBoxTarget_iff {n : ℕ} (Λ : Sequent n) (T : GenTree) (ioaLabels : Finset ℕ)
    (anchor : ℕ → Fin n → ℕ) (w : ℕ) :
    EligibleAgBoxTarget Λ T ioaLabels anchor w ↔
      IsActiveUnblocked Λ T ioaLabels anchor w ∨
        (w ∉ ioaLabels ∧ DirectlyBlocked Λ T w ∧ ¬ IndirectlyBlocked Λ T w) := by rfl

/-- Repaired `(C_□)`: `□φ` has an active unblocked witness `u : φ ∈ Γ`. -/
def SatCBoxRep {n : ℕ} (Λ : Sequent n) (T : GenTree) (ioaLabels : Finset ℕ)
    (anchor : ℕ → Fin n → ℕ) : Prop :=
  ∀ w ∈ Λ.labels, ∀ φ : Formula n,
    (w, .box φ) ∈ Λ.gamma → ∃ u, IsActiveUnblocked Λ T ioaLabels anchor u ∧ (u, φ) ∈ Λ.gamma

theorem satCBoxRep_iff {n : ℕ} (Λ : Sequent n) (T : GenTree) (ioaLabels : Finset ℕ)
    (anchor : ℕ → Fin n → ℕ) :
    SatCBoxRep Λ T ioaLabels anchor ↔
      ∀ w ∈ Λ.labels, ∀ φ : Formula n,
        (w, .box φ) ∈ Λ.gamma →
          ∃ u, IsActiveUnblocked Λ T ioaLabels anchor u ∧ (u, φ) ∈ Λ.gamma := by
  rfl

/-- Repaired `(C_[i])`: active unblocked `w : [i]φ` has an eligible relational witness `u : φ`. -/
def SatCAgBoxRep {n : ℕ} (Λ : Sequent n) (T : GenTree) (ioaLabels : Finset ℕ)
    (anchor : ℕ → Fin n → ℕ) : Prop :=
  ∀ w, IsActiveUnblocked Λ T ioaLabels anchor w → ∀ (i : Fin n) (φ : Formula n),
    (w, .agBox i φ) ∈ Λ.gamma →
      ∃ u, EligibleAgBoxTarget Λ T ioaLabels anchor u ∧ (i, w, u) ∈ Λ.rel ∧ (u, φ) ∈ Λ.gamma

theorem satCAgBoxRep_iff {n : ℕ} (Λ : Sequent n) (T : GenTree) (ioaLabels : Finset ℕ)
    (anchor : ℕ → Fin n → ℕ) :
    SatCAgBoxRep Λ T ioaLabels anchor ↔
      ∀ w, IsActiveUnblocked Λ T ioaLabels anchor w → ∀ (i : Fin n) (φ : Formula n),
        (w, .agBox i φ) ∈ Λ.gamma →
          ∃ u, EligibleAgBoxTarget Λ T ioaLabels anchor u ∧
            (i, w, u) ∈ Λ.rel ∧ (u, φ) ∈ Λ.gamma := by
  rfl

/-- Repaired `(C_⊗)`: `⊗_i φ` has an active unblocked `I_{⊗_i}`-witness `u : φ`. -/
def SatCOiRep {n : ℕ} (Λ : Sequent n) (T : GenTree) (ioaLabels : Finset ℕ)
    (anchor : ℕ → Fin n → ℕ) : Prop :=
  ∀ w ∈ Λ.labels, ∀ (i : Fin n) (φ : Formula n),
    (w, .ought i φ) ∈ Λ.gamma →
      ∃ u, IsActiveUnblocked Λ T ioaLabels anchor u ∧ (i, u) ∈ Λ.ideal ∧ (u, φ) ∈ Λ.gamma

theorem satCOiRep_iff {n : ℕ} (Λ : Sequent n) (T : GenTree) (ioaLabels : Finset ℕ)
    (anchor : ℕ → Fin n → ℕ) :
    SatCOiRep Λ T ioaLabels anchor ↔
      ∀ w ∈ Λ.labels, ∀ (i : Fin n) (φ : Formula n),
        (w, .ought i φ) ∈ Λ.gamma →
          ∃ u, IsActiveUnblocked Λ T ioaLabels anchor u ∧ (i, u) ∈ Λ.ideal ∧ (u, φ) ∈ Λ.gamma := by
  rfl

/-- Repaired `(C_D2)`: each agent has an active unblocked `I_{⊗_i}`-label. -/
def SatCD2Rep {n : ℕ} (Λ : Sequent n) (T : GenTree) (ioaLabels : Finset ℕ)
    (anchor : ℕ → Fin n → ℕ) : Prop :=
  ∀ i : Fin n, ∃ w, IsActiveUnblocked Λ T ioaLabels anchor w ∧ (i, w) ∈ Λ.ideal

theorem satCD2Rep_iff {n : ℕ} (Λ : Sequent n) (T : GenTree) (ioaLabels : Finset ℕ)
    (anchor : ℕ → Fin n → ℕ) :
    SatCD2Rep Λ T ioaLabels anchor ↔
      ∀ i : Fin n, ∃ w, IsActiveUnblocked Λ T ioaLabels anchor w ∧ (i, w) ∈ Λ.ideal := by
  rfl

/-- Repaired `Ioa^T`-satisfiability: every `n`-tuple of active unblocked labels has an active
unblocked `R^i`-common witness. -/
def RepIoaSatisfied {n : ℕ} (Λ : Sequent n) (T : GenTree) (ioaLabels : Finset ℕ)
    (anchor : ℕ → Fin n → ℕ) : Prop :=
  ∀ w : Fin n → ℕ, (∀ i : Fin n, IsActiveUnblocked Λ T ioaLabels anchor (w i)) →
    ∃ u, IsActiveUnblocked Λ T ioaLabels anchor u ∧ ∀ i : Fin n, RiPath Λ.rel i (w i) u

theorem repIoaSatisfied_iff {n : ℕ} (Λ : Sequent n) (T : GenTree) (ioaLabels : Finset ℕ)
    (anchor : ℕ → Fin n → ℕ) :
    RepIoaSatisfied Λ T ioaLabels anchor ↔
      ∀ w : Fin n → ℕ, (∀ i : Fin n, IsActiveUnblocked Λ T ioaLabels anchor (w i)) →
        ∃ u, IsActiveUnblocked Λ T ioaLabels anchor u ∧ ∀ i : Fin n, RiPath Λ.rel i (w i) u := by
  rfl

/-- Repaired stability predicate closing the indirect-blocking and `Ioa^T`-anchor gaps in
`alg:ProveDSk-logical` and `thm:correctness-prove` (`proofsearch_new.tex:450, 750`). -/
structure IsRepStable {n : ℕ} (k : ℕ) (Λ : Sequent n) (T : GenTree) (ioaLabels : Finset ℕ)
    (anchor : ℕ → Fin n → ℕ) : Prop where
  /-- Saturation condition `(C_id)`. -/
  id : SatCId Λ
  /-- Saturation condition `(C_∨)`. -/
  dis : SatCDis Λ
  /-- Saturation condition `(C_∧)`. -/
  con : SatCCon Λ
  /-- Saturation condition `(C_◇)`. -/
  dia : SatCDia Λ
  /-- Repaired saturation condition `(C_□)`. -/
  box : SatCBoxRep Λ T ioaLabels anchor
  /-- Saturation condition `(C_⟨i⟩)`. -/
  agDia : SatCAgDia Λ
  /-- Repaired saturation condition `(C_[i])`. -/
  agBox : SatCAgBoxRep Λ T ioaLabels anchor
  /-- Saturation condition `(C_ref)`. -/
  ref : SatCRef Λ
  /-- Saturation condition `(C_euc)`. -/
  euc : SatCEuc Λ
  /-- Saturation condition `(C_⟐)`. -/
  odi : SatCODi Λ
  /-- Repaired saturation condition `(C_⊗)`. -/
  oi : SatCOiRep Λ T ioaLabels anchor
  /-- Repaired saturation condition `(C_D2)`. -/
  d2 : SatCD2Rep Λ T ioaLabels anchor
  /-- Saturation condition `(C_D3)`. -/
  d3 : SatCD3 Λ
  /-- Saturation condition `(C_APC)`. -/
  apc : SatCAPC k Λ
  /-- Repaired `Ioa^T`-satisfiability on active unblocked labels. -/
  ioa : RepIoaSatisfied Λ T ioaLabels anchor

end

end Papers.arxiv_2402_03148
