module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Petruschka, "Fault-Equivalent Lowest
   Common Ancestors", arXiv:2411.11049, https://arxiv.org/abs/2411.11049. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# Fault-Equivalent Lowest Common Ancestors: Core Definitions and Covering Properties

Core definitions, lowest common ancestor (LCA) theory, and covering preorder properties for
Asaf Petruschka, *"Fault-Equivalent Lowest Common Ancestors"* (`arXiv:2411.11049`).

## Main definitions

* `Papers.arxiv_2411_11049.Covers`: covering relation `A ≽ B` (Definition 1, `def:cover`).
* `Papers.arxiv_2411_11049.ReachableAvoiding`: reachability in `T - F` via walks avoiding `F`.
* `Papers.arxiv_2411_11049.FaultEquiv`: `f`-fault equivalence `M ~_f N` (Definition 2).
* `Papers.arxiv_2411_11049.IsOptimalFLCA`: minimal-size `f`-fault-equivalent representative
  (Problem 1, `problem`).
* `Papers.arxiv_2411_11049.lca`, `Papers.arxiv_2411_11049.lca₂`: set and pairwise lowest common
  ancestors in a rooted tree `(T, s)`.
* `Papers.arxiv_2411_11049.sectorPart`, `Papers.arxiv_2411_11049.childToward`,
  `Papers.arxiv_2411_11049.activeChildren`: subtree restriction and active-child decomposition
  for Algorithm `A`.

## Main results

* `Papers.arxiv_2411_11049.covers_iff_forall_not_reachableAvoiding`: equivalence between
  covering `F ≽ M` and disconnecting the root `s` from all of `M` in `T - F` (`main.tex:154`).
* `Papers.arxiv_2411_11049.isAncestor_lca_iff`: universal property of `lca`.
* `Papers.arxiv_2411_11049.two_le_card_activeChildren_of_lca_not_mem`: if `LCA(M) ∉ M`, then
  at least `2` children of `LCA(M)` have subtrees intersecting `M`.
* `Papers.arxiv_2411_11049.observation_cover`: all five parts of Observation 2 (`obs:cover`,
  `main.tex:251-260`).
-/

public section

namespace Papers.arxiv_2411_11049

open SimpleGraph

section CoveringAndFaultEquiv

variable {V : Type*} {T : SimpleGraph V}

/-- Definition 1 (`def:cover`, `main.tex:150-152`): `A` *covers* `B` in the rooted tree `(T, s)`
if every vertex `b ∈ B` has an ancestor `a ∈ A`. -/
@[expose] def Covers (hT : T.IsTree) (s : V) (A B : Finset V) : Prop :=
  ∀ b ∈ B, ∃ a ∈ A, hT.IsAncestor s a b

/-- Existence of a walk in `T` from `u` to `v` avoiding every vertex of `F`. -/
@[expose] def ReachableAvoiding (T : SimpleGraph V) (F : Finset V) (u v : V) : Prop :=
  ∃ w : T.Walk u v, ∀ x ∈ w.support, x ∉ F

/-- Avoidance of `F` along walks is equivalent to reachability in the induced subgraph `T - F`
(`T.induce (F : Set V)ᶜ`) whenever endpoints lie outside `F`. -/
theorem reachableAvoiding_iff_induce_reachable {F : Finset V} {u v : V}
    (hu : u ∉ F) (hv : v ∉ F) :
    ReachableAvoiding T F u v ↔
      (T.induce (F : Set V)ᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w.induce (F : Set V)ᶜ fun x hx ↦ hw x hx⟩
  · rintro ⟨w⟩
    refine ⟨w.map (Embedding.induce (F : Set V)ᶜ).toHom, fun x hx ↦ ?_⟩
    have hsupp : ∀ {a b : ↥((F : Set V)ᶜ)} (p : (T.induce (F : Set V)ᶜ).Walk a b),
        ∀ y ∈ (p.map (Embedding.induce (F : Set V)ᶜ).toHom).support, y ∉ F := by
      intro a b p
      induction p with
      | @nil a =>
        intro y hy
        simp only [Walk.map_nil, Walk.support_nil, List.mem_singleton] at hy
        exact hy ▸ a.2
      | @cons a b c h p ih =>
        intro y hy
        simp only [Walk.map_cons, Walk.support_cons, List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact a.2
        · exact ih y hy
    exact hsupp w x hx

/-- Root-disconnection equivalence (`main.tex:154`): failing `F` disconnects the root `s` from all
vertices of `M` in `T - F` if and only if `F` covers `M`. -/
theorem covers_iff_forall_not_reachableAvoiding (hT : T.IsTree) (s : V) (F M : Finset V) :
    Covers hT s F M ↔ ∀ v ∈ M, ¬ ReachableAvoiding T F s v := by
  classical
  constructor
  · rintro hcov v hv ⟨w, hw⟩
    obtain ⟨a, haF, haAnc⟩ := hcov v hv
    have hp : w.toPath.1 = hT.uniquePath s v :=
      hT.uniquePath_eq_of_isPath w.toPath.2
    have haSupp : a ∈ w.support := by
      have haPath : a ∈ w.toPath.1.support := by
        rwa [hp, ← hT.isAncestor_def]
      exact Walk.support_toPath_subset_support w haPath
    exact hw a haSupp haF
  · intro hno v hv
    by_contra hnot
    push Not at hnot
    apply hno v hv
    refine ⟨hT.uniquePath s v, fun x hx hxF ↦ ?_⟩
    exact hnot x hxF ((hT.isAncestor_def s x v).mpr hx)

/-- `Covers` is reflexive (Observation 2(1), `obs:cover`). -/
theorem covers_refl (hT : T.IsTree) (s : V) (A : Finset V) :
    Covers hT s A A :=
  fun b hb ↦ ⟨b, hb, hT.isAncestor_refl s b⟩

/-- `Covers` is transitive (Observation 2(1), `obs:cover`). -/
theorem Covers.trans {hT : T.IsTree} {s : V} {A B C : Finset V}
    (hAB : Covers hT s A B) (hBC : Covers hT s B C) :
    Covers hT s A C := by
  intro c hc
  obtain ⟨b, hbB, hbc⟩ := hBC c hc
  obtain ⟨a, haA, hab⟩ := hAB b hbB
  exact ⟨a, haA, hT.isAncestor_trans hab hbc⟩

/-- Monotonicity of `Covers` in the left argument. -/
theorem Covers.mono_left {hT : T.IsTree} {s : V} {A A' B : Finset V}
    (h : Covers hT s A B) (hAA' : A ⊆ A') :
    Covers hT s A' B := by
  intro b hb
  obtain ⟨a, ha, hab⟩ := h b hb
  exact ⟨a, hAA' ha, hab⟩

/-- Antitonicity of `Covers` in the right argument (Observation 2(3a), `obs:cover`). -/
theorem Covers.mono_right {hT : T.IsTree} {s : V} {A B B' : Finset V}
    (h : Covers hT s A B) (hB'B : B' ⊆ B) :
    Covers hT s A B' :=
  fun b hb ↦ h b (hB'B hb)

/-- A superset always covers any subset. -/
theorem covers_of_subset {hT : T.IsTree} {s : V} {A B : Finset V} (h : B ⊆ A) :
    Covers hT s A B :=
  (covers_refl hT s A).mono_right h

/-- Empty set is covered by anything. -/
@[simp]
theorem covers_empty_right (hT : T.IsTree) (s : V) (A : Finset V) :
    Covers hT s A ∅ :=
  fun _ h ↦ (Finset.notMem_empty _ h).elim

/-- The empty set covers `B` iff `B = ∅`. -/
@[simp]
theorem covers_empty_left_iff (hT : T.IsTree) (s : V) (B : Finset V) :
    Covers hT s ∅ B ↔ B = ∅ := by
  constructor
  · intro h
    refine Finset.eq_empty_iff_forall_notMem.mpr fun b hb ↦ ?_
    obtain ⟨_, ha, -⟩ := h b hb
    exact Finset.notMem_empty _ ha
  · rintro rfl
    exact covers_empty_right hT s ∅

/-- Covering a singleton `{b}` by `{a}` is exact ancestorhood. -/
@[simp]
theorem covers_singleton_iff (hT : T.IsTree) (s : V) (a b : V) :
    Covers hT s {a} {b} ↔ hT.IsAncestor s a b := by
  constructor
  · intro h
    obtain ⟨x, hx, hxb⟩ := h b (Finset.mem_singleton_self b)
    rw [Finset.mem_singleton.mp hx] at hxb
    exact hxb
  · intro h x hx
    rw [Finset.mem_singleton.mp hx]
    exact ⟨a, Finset.mem_singleton_self a, h⟩

/-- Covering a union on the right splits conjunctively. -/
theorem covers_union_right_iff [DecidableEq V] (hT : T.IsTree) (s : V)
    (A B C : Finset V) :
    Covers hT s A (B ∪ C) ↔ Covers hT s A B ∧ Covers hT s A C := by
  constructor
  · intro h
    exact ⟨h.mono_right Finset.subset_union_left, h.mono_right Finset.subset_union_right⟩
  · rintro ⟨hB, hC⟩ x hx
    rcases Finset.mem_union.mp hx with hxB | hxC
    · exact hB x hxB
    · exact hC x hxC

/-- Covering commutes with indexed unions (Observation 2(4), `obs:cover`). -/
theorem covers_biUnion {ι : Type*} [DecidableEq V] (hT : T.IsTree) (s : V)
    (I : Finset ι) (A B : ι → Finset V)
    (h : ∀ i ∈ I, Covers hT s (A i) (B i)) :
    Covers hT s (I.biUnion A) (I.biUnion B) := by
  intro b hb
  obtain ⟨i, hiI, hbi⟩ := Finset.mem_biUnion.mp hb
  obtain ⟨a, haAi, hab⟩ := h i hiI b hbi
  exact ⟨a, Finset.mem_biUnion.mpr ⟨i, hiI, haAi⟩, hab⟩

/-- Covering a union of sets from a common covering set. -/
theorem covers_biUnion_right {ι : Type*} [DecidableEq V] (hT : T.IsTree) (s : V)
    (I : Finset ι) (A : Finset V) (B : ι → Finset V)
    (h : ∀ i ∈ I, Covers hT s A (B i)) :
    Covers hT s A (I.biUnion B) := by
  intro b hb
  obtain ⟨i, hiI, hbi⟩ := Finset.mem_biUnion.mp hb
  exact h i hiI b hbi

/-- Observation 2(2a) (`obs:cover`, `main.tex:255`): `A ≽ B` iff `B ⊆ ⋃_{a ∈ A} V(T_a)`. -/
theorem covers_iff_subset_biUnion_sector (hT : T.IsTree) (s : V) (A B : Finset V) :
    Covers hT s A B ↔ (B : Set V) ⊆ ⋃ a ∈ A, hT.sector s a := by
  constructor
  · intro h b hb
    obtain ⟨a, haA, hab⟩ := h b hb
    exact Set.mem_biUnion haA ((hT.mem_sector_iff (o := s)).mpr hab)
  · intro h b hb
    obtain ⟨a, haA, hab⟩ := Set.mem_iUnion₂.mp (h hb)
    exact ⟨a, haA, (hT.mem_sector_iff (o := s)).mp hab⟩

/-- Observation 2(2b) (`obs:cover`, `main.tex:255`): `A ≽ B` iff for every `b ∈ B`,
`A ∩ T[s, b] ≠ ∅`. -/
theorem covers_iff_forall_inter_path_nonempty (hT : T.IsTree) (s : V) (A B : Finset V) :
    Covers hT s A B ↔
      ∀ b ∈ B, ((A : Set V) ∩ {x : V | x ∈ (hT.uniquePath s b).support}).Nonempty := by
  constructor
  · intro h b hb
    obtain ⟨a, haA, hab⟩ := h b hb
    exact ⟨a, haA, (hT.isAncestor_def s a b).mp hab⟩
  · intro h b hb
    obtain ⟨a, haA, hab⟩ := h b hb
    exact ⟨a, haA, (hT.isAncestor_def s a b).mpr hab⟩

/-- Observation 2(5) (`obs:cover`, `main.tex:258`): if `A ≽ B` and `B ⊆ V(T_v)`, then removing
from `A` vertices outside `V(T_v) ∪ T[s, v]` preserves covering `B`. -/
theorem Covers.subset_of_sector {hT : T.IsTree} {s v : V} {A A' B : Finset V}
    (hAB : Covers hT s A B) (hBv : ∀ b ∈ B, b ∈ hT.sector s v)
    (hA' : ∀ a ∈ A, (a ∈ hT.sector s v ∨ a ∈ (hT.uniquePath s v).support) → a ∈ A') :
    Covers hT s A' B := by
  intro b hb
  obtain ⟨a, haA, hab⟩ := hAB b hb
  have hvb : hT.IsAncestor s v b := (hT.mem_sector_iff (o := s)).mp (hBv b hb)
  have hsplit : (hT.uniquePath s v).append (hT.uniquePath v b) = hT.uniquePath s b :=
    hT.uniquePath_append_of_mem_support ((hT.isAncestor_def s v b).mp hvb)
  have haSupp : a ∈ ((hT.uniquePath s v).append (hT.uniquePath v b)).support := by
    rw [hsplit]
    exact (hT.isAncestor_def s a b).mp hab
  rcases (Walk.mem_support_append_iff _ _).mp haSupp with haTop | haBot
  · exact ⟨a, hA' a haA (Or.inr haTop), hab⟩
  · have hva : hT.IsAncestor s v a := by
      have hdist_vb : T.dist v a + T.dist a b = T.dist v b :=
        hT.dist_add_dist_eq_of_mem_uniquePath_support haBot
      have hdist_svb : T.dist s v + T.dist v b = T.dist s b :=
        hT.isAncestor_iff_dist_add_dist_eq.mp hvb
      have hdist_sab : T.dist s a + T.dist a b = T.dist s b :=
        hT.isAncestor_iff_dist_add_dist_eq.mp hab
      exact hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
    exact ⟨a, hA' a haA (Or.inl ((hT.mem_sector_iff (o := s)).mpr hva)), hab⟩

/-- Definition 2 (`main.tex:158-160`): two vertex sets `M` and `N` are `f`-fault-equivalent
(`M ~_f N`) if every fault set `F` of size at most `f` covers `M` iff it covers `N`. -/
@[expose] def FaultEquiv (hT : T.IsTree) (s : V) (f : ℕ) (M N : Finset V) : Prop :=
  ∀ F : Finset V, F.card ≤ f → (Covers hT s F M ↔ Covers hT s F N)

/-- `FaultEquiv` is reflexive. -/
theorem FaultEquiv.refl (hT : T.IsTree) (s : V) (f : ℕ) (M : Finset V) :
    FaultEquiv hT s f M M :=
  fun _ _ ↦ Iff.rfl

/-- `FaultEquiv` is symmetric. -/
theorem FaultEquiv.symm {hT : T.IsTree} {s : V} {f : ℕ} {M N : Finset V}
    (h : FaultEquiv hT s f M N) : FaultEquiv hT s f N M :=
  fun F hF ↦ (h F hF).symm

/-- `FaultEquiv` is transitive. -/
theorem FaultEquiv.trans {hT : T.IsTree} {s : V} {f : ℕ} {M N K : Finset V}
    (hMN : FaultEquiv hT s f M N) (hNK : FaultEquiv hT s f N K) :
    FaultEquiv hT s f M K :=
  fun F hF ↦ (hMN F hF).trans (hNK F hF)

/-- `f`-fault equivalence implies `f'`-fault equivalence for any `f' ≤ f`. -/
theorem FaultEquiv.anti {hT : T.IsTree} {s : V} {f f' : ℕ} {M N : Finset V}
    (h : FaultEquiv hT s f M N) (hff' : f' ≤ f) :
    FaultEquiv hT s f' M N :=
  fun F hF ↦ h F (hF.trans hff')

/-- `f`-fault equivalence is a congruence with respect to finite unions. -/
theorem FaultEquiv.union_congr [DecidableEq V] {hT : T.IsTree} {s : V} {f : ℕ}
    {M₁ M₂ N₁ N₂ : Finset V}
    (hM : FaultEquiv hT s f M₁ M₂) (hN : FaultEquiv hT s f N₁ N₂) :
    FaultEquiv hT s f (M₁ ∪ N₁) (M₂ ∪ N₂) := by
  intro F hF
  rw [covers_union_right_iff, covers_union_right_iff, hM F hF, hN F hF]

/-- `f`-fault-equivalent sets have the same nonemptiness status. -/
theorem FaultEquiv.nonempty_iff {hT : T.IsTree} {s : V} {f : ℕ} {M N : Finset V}
    (h : FaultEquiv hT s f M N) :
    M.Nonempty ↔ N.Nonempty := by
  have h0 : Covers hT s ∅ M ↔ Covers hT s ∅ N := h ∅ (Nat.zero_le f)
  rw [covers_empty_left_iff, covers_empty_left_iff] at h0
  simp only [Finset.nonempty_iff_ne_empty, not_iff_not]
  exact h0

/-- Problem 1 (`problem`, `main.tex:164-166`): `Mstar` is an optimal `f`-FLCA solution for `M`
if `Mstar ~_f M` and `Mstar` has minimal cardinality among all `f`-fault-equivalent sets. -/
@[expose] def IsOptimalFLCA (hT : T.IsTree) (s : V) (f : ℕ) (M Mstar : Finset V) : Prop :=
  FaultEquiv hT s f Mstar M ∧ ∀ N : Finset V, FaultEquiv hT s f N M → Mstar.card ≤ N.card

/-- Characterization of `IsOptimalFLCA` as a minimum-cardinality `f`-fault-equivalent subset. -/
theorem isOptimalFLCA_iff (hT : T.IsTree) (s : V) (f : ℕ) (M Mstar : Finset V) :
    IsOptimalFLCA hT s f M Mstar ↔
      FaultEquiv hT s f Mstar M ∧ ∀ N : Finset V, FaultEquiv hT s f N M → Mstar.card ≤ N.card :=
  Iff.rfl

end CoveringAndFaultEquiv

section LowestCommonAncestor

variable {V : Type*} {T : SimpleGraph V}

/-- Two ancestors of a common vertex are ordered by their distance from the root. -/
theorem isAncestor_of_isAncestor_of_dist_le (hT : T.IsTree) {s u v w : V}
    (huw : hT.IsAncestor s u w) (hvw : hT.IsAncestor s v w)
    (hd : T.dist s u ≤ T.dist s v) :
    hT.IsAncestor s u v := by
  have hsplit_u : (hT.uniquePath s u).append (hT.uniquePath u w) = hT.uniquePath s w :=
    hT.uniquePath_append_of_mem_support ((hT.isAncestor_def s u w).mp huw)
  have hsplit_v : (hT.uniquePath s v).append (hT.uniquePath v w) = hT.uniquePath s w :=
    hT.uniquePath_append_of_mem_support ((hT.isAncestor_def s v w).mp hvw)
  have hlen_u : (hT.uniquePath s u).length = T.dist s u := hT.uniquePath_length_eq_dist s u
  have hlen_v : (hT.uniquePath s v).length = T.dist s v := hT.uniquePath_length_eq_dist s v
  have hget_u : (hT.uniquePath s w).getVert (T.dist s u) = u := by
    rw [← hsplit_u, Walk.getVert_append]
    simp [hlen_u]
  have hget_v : (hT.uniquePath s w).getVert (T.dist s u) =
      (hT.uniquePath s v).getVert (T.dist s u) := by
    rw [← hsplit_v, Walk.getVert_append]
    split_ifs with hlt
    · rfl
    · have heq : T.dist s u = (hT.uniquePath s v).length := by omega
      rw [heq, Nat.sub_self, Walk.getVert_zero, Walk.getVert_length]
  rw [hT.isAncestor_def, ← hget_u, hget_v]
  exact Walk.getVert_mem_support _ _

/-- Any two ancestors of the same vertex are comparable under `IsAncestor`. -/
theorem isAncestor_total_of_isAncestor (hT : T.IsTree) {s u v w : V}
    (huw : hT.IsAncestor s u w) (hvw : hT.IsAncestor s v w) :
    hT.IsAncestor s u v ∨ hT.IsAncestor s v u := by
  rcases le_total (T.dist s u) (T.dist s v) with h | h
  · exact Or.inl (isAncestor_of_isAncestor_of_dist_le hT huw hvw h)
  · exact Or.inr (isAncestor_of_isAncestor_of_dist_le hT hvw huw h)

/-- The finite set of all common ancestors of a nonempty vertex finset `M`. -/
noncomputable def commonAncestors (hT : T.IsTree) (s : V) (M : Finset V) (hM : M.Nonempty) :
    Finset V := by
  classical
  exact M.inf' hM (fun v ↦ hT.ancestorFinset s v)

/-- Membership in `commonAncestors` characterizes common ancestors of `M`. -/
theorem mem_commonAncestors_iff (hT : T.IsTree) (s : V) {M : Finset V} (hM : M.Nonempty)
    {u : V} :
    u ∈ commonAncestors hT s M hM ↔ ∀ v ∈ M, hT.IsAncestor s u v := by
  classical
  simp [commonAncestors]

/-- The root is always a common ancestor of any nonempty vertex set. -/
theorem root_mem_commonAncestors (hT : T.IsTree) (s : V) {M : Finset V} (hM : M.Nonempty) :
    s ∈ commonAncestors hT s M hM :=
  (mem_commonAncestors_iff hT s hM).mpr fun v _ ↦ hT.isAncestor_root s v

/-- The set of common ancestors of a nonempty set is nonempty. -/
theorem commonAncestors_nonempty (hT : T.IsTree) (s : V) {M : Finset V} (hM : M.Nonempty) :
    (commonAncestors hT s M hM).Nonempty :=
  ⟨s, root_mem_commonAncestors hT s hM⟩

/-- The lowest common ancestor `LCA(M)` of a nonempty finite vertex set `M` in `(T, s)`, defined
as the deepest common ancestor of `M`. -/
noncomputable def lca (hT : T.IsTree) (s : V) (M : Finset V) (hM : M.Nonempty) : V :=
  ((commonAncestors hT s M hM).exists_max_image (T.vertexLength s)
    (commonAncestors_nonempty hT s hM)).choose

/-- `lca hT s M hM` is a common ancestor of every vertex in `M`. -/
theorem lca_isAncestor (hT : T.IsTree) (s : V) {M : Finset V} (hM : M.Nonempty)
    {v : V} (hv : v ∈ M) :
    hT.IsAncestor s (lca hT s M hM) v := by
  have hspec := ((commonAncestors hT s M hM).exists_max_image (T.vertexLength s)
    (commonAncestors_nonempty hT s hM)).choose_spec.1
  exact ((mem_commonAncestors_iff hT s hM).mp hspec) v hv

/-- `{lca M}` covers `M`. -/
theorem covers_singleton_lca (hT : T.IsTree) (s : V) {M : Finset V} (hM : M.Nonempty) :
    Covers hT s {lca hT s M hM} M :=
  fun _ hv ↦ ⟨lca hT s M hM, Finset.mem_singleton_self _, lca_isAncestor hT s hM hv⟩

/-- Every common ancestor of `M` is an ancestor of `lca M`. -/
theorem isAncestor_lca_of_forall (hT : T.IsTree) (s : V) {M : Finset V} (hM : M.Nonempty)
    {u : V} (hu : ∀ v ∈ M, hT.IsAncestor s u v) :
    hT.IsAncestor s u (lca hT s M hM) := by
  have huC : u ∈ commonAncestors hT s M hM := (mem_commonAncestors_iff hT s hM).mpr hu
  have hmax : T.vertexLength s u ≤ T.vertexLength s (lca hT s M hM) :=
    ((commonAncestors hT s M hM).exists_max_image (T.vertexLength s)
      (commonAncestors_nonempty hT s hM)).choose_spec.2 u huC
  have ⟨v, hvM⟩ := hM
  have hd : T.dist s u ≤ T.dist s (lca hT s M hM) := by
    simpa only [SimpleGraph.vertexLength_def] using hmax
  exact isAncestor_of_isAncestor_of_dist_le hT (hu v hvM) (lca_isAncestor hT s hM hvM) hd

/-- Universal property of `lca`: `u` is an ancestor of `lca M` iff `u` is a common ancestor of
all vertices in `M`. -/
theorem isAncestor_lca_iff (hT : T.IsTree) (s : V) {M : Finset V} (hM : M.Nonempty) (u : V) :
    hT.IsAncestor s u (lca hT s M hM) ↔ ∀ v ∈ M, hT.IsAncestor s u v := by
  constructor
  · intro hu v hv
    exact hT.isAncestor_trans hu (lca_isAncestor hT s hM hv)
  · exact isAncestor_lca_of_forall hT s hM

/-- Uniqueness characterization of `lca M`. -/
theorem lca_eq_iff (hT : T.IsTree) (s : V) {M : Finset V} (hM : M.Nonempty) (ℓ : V) :
    lca hT s M hM = ℓ ↔
      (∀ v ∈ M, hT.IsAncestor s ℓ v) ∧
      ∀ u, (∀ v ∈ M, hT.IsAncestor s u v) → hT.IsAncestor s u ℓ := by
  constructor
  · rintro rfl
    exact ⟨fun v hv ↦ lca_isAncestor hT s hM hv, fun u hu ↦ isAncestor_lca_of_forall hT s hM hu⟩
  · rintro ⟨hcomm, hdeep⟩
    exact hT.isAncestor_antisymm
      (hdeep (lca hT s M hM) fun v hv ↦ lca_isAncestor hT s hM hv)
      (isAncestor_lca_of_forall hT s hM hcomm)

/-- The LCA of a singleton `{v}` is `v`. -/
@[simp]
theorem lca_singleton (hT : T.IsTree) (s : V) (v : V) :
    lca hT s {v} (Finset.singleton_nonempty v) = v := by
  rw [lca_eq_iff]
  refine ⟨fun x hx ↦ ?_, fun u hu ↦ hu v (Finset.mem_singleton_self v)⟩
  rw [Finset.mem_singleton.mp hx]
  exact hT.isAncestor_refl s v

/-- Monotonicity of `lca` under subset inclusion: `LCA(M)` is an ancestor of `LCA(M')` when
`∅ ≠ M' ⊆ M`. -/
theorem lca_isAncestor_lca_of_subset (hT : T.IsTree) (s : V) {M M' : Finset V}
    (hM : M.Nonempty) (hM' : M'.Nonempty) (hsub : M' ⊆ M) :
    hT.IsAncestor s (lca hT s M hM) (lca hT s M' hM') :=
  isAncestor_lca_of_forall hT s hM' fun _ hv ↦ lca_isAncestor hT s hM (hsub hv)

/-- Observation 2(3b) (`obs:cover`, `main.tex:256`): if `A ≽ B` and `∅ ≠ B' ⊆ B`, then
`{LCA(A)} ≽ {LCA(B')}`. -/
theorem Covers.lca_covers_lca {hT : T.IsTree} {s : V} {A B B' : Finset V}
    (hAB : Covers hT s A B) (hB'B : B' ⊆ B) (hB' : B'.Nonempty) :
    ∃ hA : A.Nonempty, Covers hT s {lca hT s A hA} {lca hT s B' hB'} := by
  have ⟨b₀, hb₀⟩ := hB'
  obtain ⟨a₀, ha₀, -⟩ := hAB b₀ (hB'B hb₀)
  refine ⟨⟨a₀, ha₀⟩, (covers_singleton_iff hT s _ _).mpr ?_⟩
  refine isAncestor_lca_of_forall hT s hB' fun b hb ↦ ?_
  obtain ⟨a, haA, hab⟩ := hAB b (hB'B hb)
  exact hT.isAncestor_trans (lca_isAncestor hT s ⟨a₀, ha₀⟩ haA) hab

/-- Observation 2 (`obs:cover`, `main.tex:251-260`) bundled in its five-item form. -/
theorem observation_cover (hT : T.IsTree) (s : V) :
    (∀ A, Covers hT s A A) ∧
    (∀ A B C, Covers hT s A B → Covers hT s B C → Covers hT s A C) ∧
    (∀ A B, (Covers hT s A B ↔ (B : Set V) ⊆ ⋃ a ∈ A, hT.sector s a) ∧
      (Covers hT s A B ↔ ∀ b ∈ B,
        ((A : Set V) ∩ {x : V | x ∈ (hT.uniquePath s b).support}).Nonempty)) ∧
    (∀ A B B', Covers hT s A B → B' ⊆ B →
      Covers hT s A B' ∧
      ∀ hB' : B'.Nonempty, ∃ hA : A.Nonempty, Covers hT s {lca hT s A hA} {lca hT s B' hB'}) ∧
    (∀ (I : Finset ℕ) (A B : ℕ → Finset V), [DecidableEq V] →
      (∀ i ∈ I, Covers hT s (A i) (B i)) → Covers hT s (I.biUnion A) (I.biUnion B)) ∧
    (∀ (v : V) (A A' B : Finset V), Covers hT s A B → (∀ b ∈ B, b ∈ hT.sector s v) →
      (∀ a ∈ A, (a ∈ hT.sector s v ∨ a ∈ (hT.uniquePath s v).support) → a ∈ A') →
      Covers hT s A' B) := by
  refine ⟨covers_refl hT s, fun _ _ _ h1 h2 ↦ h1.trans h2,
    fun A B ↦ ⟨covers_iff_subset_biUnion_sector hT s A B,
      covers_iff_forall_inter_path_nonempty hT s A B⟩,
    fun A B B' hAB hB'B ↦ ⟨hAB.mono_right hB'B, fun hB' ↦ hAB.lca_covers_lca hB'B hB'⟩,
    fun I A B _ h ↦ covers_biUnion hT s I A B h,
    fun v A A' B hAB hBv hA' ↦ hAB.subset_of_sector hBv hA'⟩

/-- Pairwise lowest common ancestor `lca(u, v)` of two vertices. -/
noncomputable def lca₂ (hT : T.IsTree) (s : V) (u v : V) : V := by
  classical
  exact lca hT s {u, v} (Finset.insert_nonempty u {v})

/-- Universal property of pairwise `lca₂`. -/
theorem isAncestor_lca₂_iff (hT : T.IsTree) (s : V) (w u v : V) :
    hT.IsAncestor s w (lca₂ hT s u v) ↔ hT.IsAncestor s w u ∧ hT.IsAncestor s w v := by
  classical
  unfold lca₂
  rw [isAncestor_lca_iff]
  simp

/-- `lca₂ u v` is an ancestor of `u`. -/
theorem lca₂_isAncestor_left (hT : T.IsTree) (s : V) (u v : V) :
    hT.IsAncestor s (lca₂ hT s u v) u :=
  ((isAncestor_lca₂_iff hT s (lca₂ hT s u v) u v).mp (hT.isAncestor_refl s _)).1

/-- `lca₂ u v` is an ancestor of `v`. -/
theorem lca₂_isAncestor_right (hT : T.IsTree) (s : V) (u v : V) :
    hT.IsAncestor s (lca₂ hT s u v) v :=
  ((isAncestor_lca₂_iff hT s (lca₂ hT s u v) u v).mp (hT.isAncestor_refl s _)).2

/-- `lca₂` is idempotent. -/
@[simp]
theorem lca₂_self (hT : T.IsTree) (s : V) (u : V) :
    lca₂ hT s u u = u := by
  apply hT.isAncestor_antisymm
  · exact lca₂_isAncestor_left hT s u u
  · exact (isAncestor_lca₂_iff hT s u u u).mpr ⟨hT.isAncestor_refl s u, hT.isAncestor_refl s u⟩

/-- `lca₂` is commutative. -/
theorem lca₂_comm (hT : T.IsTree) (s : V) (u v : V) :
    lca₂ hT s u v = lca₂ hT s v u := by
  apply hT.isAncestor_antisymm
  · exact (isAncestor_lca₂_iff hT s _ v u).mpr
      ⟨lca₂_isAncestor_right hT s u v, lca₂_isAncestor_left hT s u v⟩
  · exact (isAncestor_lca₂_iff hT s _ u v).mpr
      ⟨lca₂_isAncestor_right hT s v u, lca₂_isAncestor_left hT s v u⟩

/-- `lca₂` is associative. -/
theorem lca₂_assoc (hT : T.IsTree) (s : V) (u v w : V) :
    lca₂ hT s (lca₂ hT s u v) w = lca₂ hT s u (lca₂ hT s v w) := by
  apply hT.isAncestor_antisymm
  · have h1 := lca₂_isAncestor_left hT s (lca₂ hT s u v) w
    have h2 := lca₂_isAncestor_right hT s (lca₂ hT s u v) w
    rw [isAncestor_lca₂_iff] at h1 ⊢
    exact ⟨h1.1, (isAncestor_lca₂_iff hT s _ v w).mpr ⟨h1.2, h2⟩⟩
  · have h1 := lca₂_isAncestor_left hT s u (lca₂ hT s v w)
    have h2 := lca₂_isAncestor_right hT s u (lca₂ hT s v w)
    rw [isAncestor_lca₂_iff] at h2 ⊢
    exact ⟨(isAncestor_lca₂_iff hT s _ u v).mpr ⟨h1, h2.1⟩, h2.2⟩

/-- `lca` of an insertion reduces to pairwise `lca₂`. -/
theorem lca_insert [DecidableEq V] (hT : T.IsTree) (s : V) (v : V) {M : Finset V}
    (hM : M.Nonempty) :
    lca hT s (insert v M) (Finset.insert_nonempty v M) = lca₂ hT s v (lca hT s M hM) := by
  apply hT.isAncestor_antisymm
  · rw [isAncestor_lca₂_iff, isAncestor_lca_iff]
    exact ⟨lca_isAncestor hT s _ (Finset.mem_insert_self v M),
      fun w hw ↦ lca_isAncestor hT s _ (Finset.mem_insert_of_mem hw)⟩
  · rw [isAncestor_lca_iff]
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hwM
    · exact lca₂_isAncestor_left hT s w _
    · exact hT.isAncestor_trans (lca₂_isAncestor_right hT s v _) (lca_isAncestor hT s hM hwM)

/-- `lca` of a union equals `lca₂` of the two LCAs. -/
theorem lca_union [DecidableEq V] (hT : T.IsTree) (s : V) {A B : Finset V}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    lca hT s (A ∪ B) (hA.mono Finset.subset_union_left) =
      lca₂ hT s (lca hT s A hA) (lca hT s B hB) := by
  apply hT.isAncestor_antisymm
  · rw [isAncestor_lca₂_iff]
    exact ⟨lca_isAncestor_lca_of_subset hT s _ hA Finset.subset_union_left,
      lca_isAncestor_lca_of_subset hT s _ hB Finset.subset_union_right⟩
  · rw [isAncestor_lca_iff]
    intro w hw
    rcases Finset.mem_union.mp hw with hwA | hwB
    · exact hT.isAncestor_trans (lca₂_isAncestor_left hT s _ _) (lca_isAncestor hT s hA hwA)
    · exact hT.isAncestor_trans (lca₂_isAncestor_right hT s _ _) (lca_isAncestor hT s hB hwB)

/-- Folding pairwise `lca₂` over a nonempty list computes `lca` of its finset. -/
theorem foldl_lca₂_eq_lca [DecidableEq V] (hT : T.IsTree) (s : V) (v : V) (vs : List V) :
    vs.foldl (lca₂ hT s) v =
      lca hT s (v :: vs).toFinset (by simp) := by
  have haux : ∀ (a b : V) (l : List V),
      l.foldl (lca₂ hT s) (lca₂ hT s a b) = lca₂ hT s a (l.foldl (lca₂ hT s) b) := by
    intro a b l
    induction l generalizing a b with
    | nil => rfl
    | cons x xs ihl =>
      simp only [List.foldl_cons]
      rw [lca₂_assoc, ihl]
  induction vs generalizing v with
  | nil => simp
  | cons w ws ih =>
    simp only [List.foldl_cons]
    rw [haux, ih w]
    have hne : (w :: ws).toFinset.Nonempty := by simp
    have hlca := lca_insert hT s v hne
    simpa only [List.toFinset_cons] using hlca.symm

/-- The subset `M ∩ V(T_u)` of vertices in `M` lying in the subtree rooted at `u`. -/
noncomputable def sectorPart (hT : T.IsTree) (s : V) (M : Finset V) (u : V) : Finset V := by
  classical
  exact M.filter (fun v ↦ hT.IsAncestor s u v)

/-- Membership in `sectorPart`. -/
theorem mem_sectorPart_iff (hT : T.IsTree) (s : V) {M : Finset V} {u v : V} :
    v ∈ sectorPart hT s M u ↔ v ∈ M ∧ hT.IsAncestor s u v := by
  classical
  simp [sectorPart]

/-- `sectorPart` is always a subset of `M`. -/
theorem sectorPart_subset (hT : T.IsTree) (s : V) (M : Finset V) (u : V) :
    sectorPart hT s M u ⊆ M := by
  intro v hv
  exact ((mem_sectorPart_iff hT s).mp hv).1

/-- Distinct children of `u` have disjoint `sectorPart`s. -/
theorem disjoint_sectorPart_of_isChild_ne (hT : T.IsTree) {s u c₁ c₂ : V}
    (h₁ : hT.IsChild s u c₁) (h₂ : hT.IsChild s u c₂) (hne : c₁ ≠ c₂) (M : Finset V) :
    Disjoint (sectorPart hT s M c₁) (sectorPart hT s M c₂) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne h₁ h₂ hne)
    ((hT.mem_sector_iff (o := s)).mpr ((mem_sectorPart_iff hT s).mp hv₁).2)
    ((hT.mem_sector_iff (o := s)).mpr ((mem_sectorPart_iff hT s).mp hv₂).2)

/-- The unique child of `u` whose subtree contains a strict descendant `v` of `u` (defaulting
to `u` otherwise). -/
noncomputable def childToward (hT : T.IsTree) (s : V) (u v : V) : V := by
  classical
  exact if h : hT.IsAncestor s u v ∧ v ≠ u then
    ((hT.mem_sector_ne_iff_existsUnique_child (o := s) (u := u) (v := v)).mp
      ⟨(hT.mem_sector_iff (o := s)).mpr h.1, h.2⟩).choose
  else u

/-- `childToward hT s u v` is a child of `u` whose subtree contains `v` when `v` is a strict
descendant of `u`. -/
theorem childToward_spec (hT : T.IsTree) {s u v : V} (hanc : hT.IsAncestor s u v) (hne : v ≠ u) :
    hT.IsChild s u (childToward hT s u v) ∧ hT.IsAncestor s (childToward hT s u v) v := by
  classical
  unfold childToward
  split_ifs with h
  · simpa only [hT.mem_sector_iff] using
      ((hT.mem_sector_ne_iff_existsUnique_child (o := s) (u := u) (v := v)).mp
        ⟨(hT.mem_sector_iff (o := s)).mpr h.1, h.2⟩).choose_spec.1
  · exact absurd ⟨hanc, hne⟩ h

/-- Uniqueness of `childToward`: any child `c` of `u` that is an ancestor of `v` equals
`childToward hT s u v`. -/
theorem childToward_eq_of_isChild (hT : T.IsTree) {s u c v : V}
    (hc : hT.IsChild s u c) (hcv : hT.IsAncestor s c v) :
    childToward hT s u v = c := by
  have hne : v ≠ u := by
    rintro rfl
    exact hT.notMem_sector_of_isChild hc ((hT.mem_sector_iff (o := s)).mpr hcv)
  have hspec := childToward_spec hT (hT.isAncestor_trans hc.isAncestor hcv) hne
  by_contra hcc'
  exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hspec.1 hc hcc')
    ((hT.mem_sector_iff (o := s)).mpr hspec.2) ((hT.mem_sector_iff (o := s)).mpr hcv)

/-- The finite set of children `c` of `u` whose subtree `T_c` intersects `M`. -/
noncomputable def activeChildren (hT : T.IsTree) (s : V) (M : Finset V) (u : V) : Finset V := by
  classical
  exact (M.filter (fun v ↦ hT.IsAncestor s u v ∧ v ≠ u)).image (childToward hT s u)

/-- Membership in `activeChildren`: `c ∈ activeChildren hT s M u` iff `c` is a child of `u`
and `M ∩ V(T_c)` is nonempty. -/
theorem mem_activeChildren_iff (hT : T.IsTree) (s : V) {M : Finset V} {u c : V} :
    c ∈ activeChildren hT s M u ↔ hT.IsChild s u c ∧ (sectorPart hT s M c).Nonempty := by
  classical
  constructor
  · intro hc
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hvM, huv, hvne⟩ := Finset.mem_filter.mp hv
    have hsp := childToward_spec hT huv hvne
    exact ⟨hsp.1, v, (mem_sectorPart_iff hT s).mpr ⟨hvM, hsp.2⟩⟩
  · rintro ⟨huc, v, hv⟩
    obtain ⟨hvM, hcv⟩ := (mem_sectorPart_iff hT s).mp hv
    have huv : hT.IsAncestor s u v := hT.isAncestor_trans huc.isAncestor hcv
    have hvne : v ≠ u := by
      rintro rfl
      exact hT.notMem_sector_of_isChild huc ((hT.mem_sector_iff (o := s)).mpr hcv)
    refine Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hvM, huv, hvne⟩, ?_⟩
    exact childToward_eq_of_isChild hT huc hcv

/-- When `ℓ = LCA(M)` and `ℓ ∉ M`, the sets `M ∩ V(T_{u_i})` for active children `u_i` of `ℓ`
partition `M`. -/
theorem biUnion_sectorPart_activeChildren [DecidableEq V] (hT : T.IsTree) (s : V)
    {M : Finset V} (hM : M.Nonempty) (hnot : lca hT s M hM ∉ M) :
    (activeChildren hT s M (lca hT s M hM)).biUnion (sectorPart hT s M) = M := by
  ext v
  simp only [Finset.mem_biUnion, mem_activeChildren_iff, mem_sectorPart_iff]
  constructor
  · rintro ⟨_, -, hvM, -⟩
    exact hvM
  · intro hvM
    have hanc := lca_isAncestor hT s hM hvM
    have hvne : v ≠ lca hT s M hM := fun h ↦ hnot (h ▸ hvM)
    have hsp := childToward_spec hT hanc hvne
    exact ⟨childToward hT s (lca hT s M hM) v,
      ⟨hsp.1, v, (mem_sectorPart_iff hT s).mpr ⟨hvM, hsp.2⟩⟩, hvM, hsp.2⟩

/-- Algorithm 1 (`line:children-of-l`, `main.tex:235`): when `ℓ = LCA(M) ∉ M`, at least two
children of `ℓ` have subtrees intersecting `M`. -/
theorem two_le_card_activeChildren_of_lca_not_mem (hT : T.IsTree) (s : V)
    {M : Finset V} (hM : M.Nonempty) (hnot : lca hT s M hM ∉ M) :
    2 ≤ (activeChildren hT s M (lca hT s M hM)).card := by
  have ⟨v₀, hv₀⟩ := hM
  have hv₀ne : v₀ ≠ lca hT s M hM := fun h ↦ hnot (h ▸ hv₀)
  have hsp₀ := childToward_spec hT (lca_isAncestor hT s hM hv₀) hv₀ne
  set c₀ := childToward hT s (lca hT s M hM) v₀
  have hc₀_mem : c₀ ∈ activeChildren hT s M (lca hT s M hM) :=
    (mem_activeChildren_iff hT s).mpr ⟨hsp₀.1, v₀, (mem_sectorPart_iff hT s).mpr ⟨hv₀, hsp₀.2⟩⟩
  have hex : ∃ c₁ ∈ activeChildren hT s M (lca hT s M hM), c₁ ≠ c₀ := by
    by_contra hall
    push Not at hall
    have hcomm : ∀ v ∈ M, hT.IsAncestor s c₀ v := by
      intro v hvM
      have hvne : v ≠ lca hT s M hM := fun h ↦ hnot (h ▸ hvM)
      have hsp := childToward_spec hT (lca_isAncestor hT s hM hvM) hvne
      have hc_mem : childToward hT s (lca hT s M hM) v ∈
          activeChildren hT s M (lca hT s M hM) :=
        (mem_activeChildren_iff hT s).mpr
          ⟨hsp.1, v, (mem_sectorPart_iff hT s).mpr ⟨hvM, hsp.2⟩⟩
      rw [← hall _ hc_mem]
      exact hsp.2
    have hc₀_anc : hT.IsAncestor s c₀ (lca hT s M hM) :=
      isAncestor_lca_of_forall hT s hM hcomm
    exact hT.notMem_sector_of_isChild hsp₀.1 ((hT.mem_sector_iff (o := s)).mpr hc₀_anc)
  obtain ⟨c₁, hc₁_mem, hne⟩ := hex
  classical
  have hsub : ({c₀, c₁} : Finset V) ⊆ activeChildren hT s M (lca hT s M hM) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hc₀_mem
    · rw [Finset.mem_singleton.mp hx]; exact hc₁_mem
  calc
    2 = ({c₀, c₁} : Finset V).card := (Finset.card_pair hne.symm).symm
    _ ≤ (activeChildren hT s M (lca hT s M hM)).card := Finset.card_le_card hsub

/-- When `ℓ = LCA(M) ∉ M`, every active child's `sectorPart` has strictly smaller cardinality
than `M`. -/
theorem card_sectorPart_lt_of_mem_activeChildren (hT : T.IsTree) (s : V)
    {M : Finset V} (hM : M.Nonempty) (hnot : lca hT s M hM ∉ M)
    {c : V} (hc : c ∈ activeChildren hT s M (lca hT s M hM)) :
    (sectorPart hT s M c).card < M.card := by
  have h2 := two_le_card_activeChildren_of_lca_not_mem hT s hM hnot
  have h1lt : 1 < (activeChildren hT s M (lca hT s M hM)).card := by omega
  obtain ⟨c', hc', hne⟩ := Finset.exists_mem_ne h1lt c
  obtain ⟨huc, -⟩ := (mem_activeChildren_iff hT s).mp hc
  obtain ⟨huc', v', hv'⟩ := (mem_activeChildren_iff hT s).mp hc'
  have hv'M : v' ∈ M := sectorPart_subset hT s M c' hv'
  have hv'not : v' ∉ sectorPart hT s M c :=
    Finset.disjoint_left.mp (disjoint_sectorPart_of_isChild_ne hT huc' huc hne M) hv'
  exact Finset.card_lt_card
    (Finset.ssubset_iff_of_subset (sectorPart_subset hT s M c) |>.mpr ⟨v', hv'M, hv'not⟩)

/-- When `ℓ = LCA(M) ∉ M`, the set `U = activeChildren hT s M ℓ` covers `M`. -/
theorem activeChildren_covers (hT : T.IsTree) (s : V)
    {M : Finset V} (hM : M.Nonempty) (hnot : lca hT s M hM ∉ M) :
    Covers hT s (activeChildren hT s M (lca hT s M hM)) M := by
  intro v hvM
  have hvne : v ≠ lca hT s M hM := fun h ↦ hnot (h ▸ hvM)
  have hsp := childToward_spec hT (lca_isAncestor hT s hM hvM) hvne
  exact ⟨childToward hT s (lca hT s M hM) v,
    (mem_activeChildren_iff hT s).mpr
      ⟨hsp.1, v, (mem_sectorPart_iff hT s).mpr ⟨hvM, hsp.2⟩⟩, hsp.2⟩

end LowestCommonAncestor

end Papers.arxiv_2411_11049
