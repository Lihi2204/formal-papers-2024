module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshimi Egawa, Michitaka Furuya, "Forbidden
   subgraphs generating a finite set of graphs with minimum degree three and large girth",
   arXiv:2404.10996, https://arxiv.org/abs/2404.10996v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10996.AuxTrees
public import Papers.arxiv_2404_10996.Basic
public import Papers.arxiv_2404_10996.Trees

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Papers.arxiv_2404_10996.MooreAndPaths
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Finite-Tree Diameter and Subtree Squeezes for the Necessity Proof

This module formalizes the finite-tree classification ("squeeze") reductions from the necessity
half of Yoshimi Egawa and Michitaka Furuya, *Forbidden subgraphs generating a finite set of graphs
with minimum degree three and large girth* (`arXiv:2404.10996`), proving on `SimpleGraph` carriers
under standard Lean axioms that any finite non-caterpillar tree $T$ of diameter $7$ or $8$
satisfying the host-family containment and exclusion conditions embeds into $T_8^{(1)}$,
$T_8^{(2)}$, or $T_9$:

- **Diameter-8 squeeze inside $T_9^*$**: non-caterpillar trees of diameter $8$ inside $T_9^*$
  omitting $S_8(0,0,0,1)$ are isomorphic to $T_9$.
- **Diameter-7 squeeze inside $S_8(0,0,0,1)$**: non-caterpillar trees of diameter $7$ inside
  $S_8(0,0,0,1)$ omitting induced $S_8(0,0,0,1)$ are isomorphic to $T_8$, hence embed into
  $S_8^{(1)}$ and $T_8^{(2)}$.
- **Subtree squeeze inside $S_8^{(1)}$**: subtrees of $S_8^{(1)}$ omitting $T_8^*$ embed into
  $S_8(1,1,1,0)$.
- **Diameter-7 squeezes inside $S_8(1,1,1,0)$ and $S_8(1,1,0,0)$**: omitting $S_7(1,0,1)$ forces
  $T \sqsubseteq S_8(1,1,0,0)$ or $S_8(0,1,1,0) \simeq T_8^{(1)}$, and omitting $S_8^{(2)}$ inside
  $S_8(1,1,0,0)$ forces $T \sqsubseteq T_8^{(1)}$ or $T \simeq T_8^{(2)}$.

## Main declarations

- `nonempty_iso_treeT9_of_diam_eq_eight`, `isContained_treeT9_of_diam_eq_eight`.
- `isIndContained_treeTn_eight_treeS81`, `isIndContained_treeTn_eight_treeT82`,
  `nonempty_iso_treeTn_eight_of_diam_eq_seven`, `isContained_treeS81_of_diam_eq_seven`,
  `isContained_treeT82_of_diam_eq_seven`.
- `isContained_treeS8_1110_of_isContained_treeS81`.
- `isContained_treeS8_1100_or_0110_of_diam_eq_seven`,
  `isContained_treeT81_of_isContained_treeS8_0110`.
- `isContained_treeT81_or_iso_treeT82_of_diam_eq_seven`,
  `isContained_treeT81_or_treeT82_of_diam_eq_seven`, `isContained_main_trees_of_squeezes`.

## Source correspondence

- `main.tex` (`arXiv:2404.10996`), Section 2 (`\label{sec-nec}`,
  proof of `\label{thm-nec-1}`, lines 3420–3443): finite-tree classification steps reducing
  $T \sqsubseteq T_9^*$, $S_8(0,0,0,1)$, and $S_8^{(1)}$ under forbidden-subtree exclusions to
  $T \sqsubseteq T_8^{(1)}$, $T_8^{(2)}$, or $T_9$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_10996

open SimpleGraph

/-! ### 1. Induced-Range, Acyclic Path-Convexity, and Spine-Caterpillar Helpers -/

section SubtreeInfrastructure

private noncomputable def induceRangeIso {W α : Type*} {T : SimpleGraph W} {H : SimpleGraph α}
    (f : T ↪g H) : T ≃g H.induce (Set.range f) where
  toEquiv := Equiv.ofInjective f f.injective
  map_rel_iff' := by
    intro x y
    change H.Adj (f x) (f y) ↔ T.Adj x y
    exact f.map_rel_iff

private def mkRelEmbedding {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (f : α → β) (hinj : Function.Injective f)
    (hadj : ∀ x y, H.Adj (f x) (f y) ↔ G.Adj x y) : G ↪g H where
  toFun := f
  inj' := hinj
  map_rel_iff' := @hadj

private def involutiveIso {α : Type*} {G : SimpleGraph α} (f : α → α)
    (hinv : ∀ x, f (f x) = x) (hadj : ∀ x y, G.Adj (f x) (f y) ↔ G.Adj x y) : G ≃g G where
  toFun := f
  invFun := f
  left_inv := hinv
  right_inv := hinv
  map_rel_iff' := @hadj

private lemma nonempty_iso_of_range_eq {W β α : Type*} {T : SimpleGraph W} {K : SimpleGraph β}
    {H : SimpleGraph α} (f : T ↪g H) (g : K ↪g H) (heq : Set.range f = Set.range g) :
    Nonempty (T ≃g K) := by
  let eS : H.induce (Set.range f) ≃g H.induce (Set.range g) :=
    { toFun := fun x ↦ ⟨x.1, heq ▸ x.2⟩
      invFun := fun y ↦ ⟨y.1, heq.symm ▸ y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact ⟨(induceRangeIso g).symm.comp (eS.comp (induceRangeIso f))⟩

private lemma isContained_of_range_subset {W β α : Type*} {T : SimpleGraph W} {K : SimpleGraph β}
    {H : SimpleGraph α} (f : T ↪g H) (g : K ↪g H) (hsub : Set.range f ⊆ Set.range g) :
    T ⊑ K := by
  let emb : H.induce (Set.range f) ↪g H.induce (Set.range g) :=
    mkRelEmbedding (fun x ↦ ⟨x.1, hsub x.2⟩)
      (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : Set.range g → α) h)) (fun _ _ ↦ Iff.rfl)
  exact ⟨((induceRangeIso g).symm.toEmbedding.comp
    (emb.comp (induceRangeIso f).toEmbedding)).toCopy⟩

private lemma isIndContained_of_range_subset {W β α : Type*} {T : SimpleGraph W}
    {K : SimpleGraph β} {H : SimpleGraph α} (f : T ↪g H) (g : K ↪g H)
    (hsub : Set.range g ⊆ Set.range f) :
    K ⊴ T := by
  let emb : H.induce (Set.range g) ↪g H.induce (Set.range f) :=
    mkRelEmbedding (fun x ↦ ⟨x.1, hsub x.2⟩)
      (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : Set.range f → α) h)) (fun _ _ ↦ Iff.rfl)
  exact ⟨(induceRangeIso f).symm.toEmbedding.comp (emb.comp (induceRangeIso g).toEmbedding)⟩

private lemma mem_range_comp_iso_iff {W α : Type*} {T : SimpleGraph W} {H : SimpleGraph α}
    (e : H ≃g H) (f : T ↪g H) (y : α) :
    y ∈ Set.range (e.toEmbedding.comp f) ↔ e.symm y ∈ Set.range f :=
  ⟨fun ⟨u, hu⟩ ↦ ⟨u, (e.symm_apply_apply (f u)).symm.trans (congrArg e.symm hu)⟩,
    fun ⟨u, hu⟩ ↦ ⟨u, (congrArg e hu).trans (e.apply_symm_apply y)⟩⟩

private lemma exists_mem_range_dist_eq_diam {W α : Type*} [Finite W] {T : SimpleGraph W}
    {H : SimpleGraph α} (hT : T.IsTree) (hacyc : H.IsAcyclic) (f : T ↪g H) :
    ∃ x ∈ Set.range f, ∃ y ∈ Set.range f, H.dist x y = T.diam := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  have : Nonempty W := hT.connected.nonempty
  obtain ⟨u, v, huv⟩ := T.exists_dist_eq_diam
  obtain ⟨p, hp, hplen⟩ := hT.connected.exists_path_of_dist u v
  obtain ⟨q, hq, hqlen⟩ := (p.map f.toHom).reachable.exists_path_of_dist
  have heq : p.map f.toHom = q :=
    Subtype.ext_iff.mp ((hacyc.subsingleton_path (f u) (f v)).elim
      ⟨p.map f.toHom, hp.map f.injective⟩ ⟨q, hq⟩)
  refine ⟨f u, ⟨u, rfl⟩, f v, ⟨v, rfl⟩, ?_⟩
  change H.dist (f.toHom u) (f.toHom v) = T.diam
  rw [← hqlen, ← heq, Walk.length_map, hplen, huv]

private lemma mem_range_of_isPath {W α : Type*} {T : SimpleGraph W} {H : SimpleGraph α}
    (hT : T.IsTree) (hacyc : H.IsAcyclic) (f : T ↪g H) {x y : α}
    (hx : x ∈ Set.range f) (hy : y ∈ Set.range f) {q : H.Walk x y} (hq : q.IsPath) :
    ∀ z ∈ q.support, z ∈ Set.range f := by
  obtain ⟨u, rfl⟩ := hx; obtain ⟨v, rfl⟩ := hy
  obtain ⟨p, hp⟩ := (hT.connected u v).exists_isPath
  have heq : q = p.map f.toHom :=
    Subtype.ext_iff.mp ((hacyc.subsingleton_path (f u) (f v)).elim
      ⟨q, hq⟩ ⟨p.map f.toHom, hp.map f.injective⟩)
  intro z hz
  rw [heq, Walk.support_map, List.mem_map] at hz
  obtain ⟨w, _, rfl⟩ := hz
  exact ⟨w, rfl⟩

private lemma exists_pathGraph_prefix_path {n : ℕ} (hn : 1 ≤ n) :
    ∀ (k : ℕ) (hk : k < n),
      ∃ p : (pathGraph n).Walk ⟨0, hn⟩ ⟨k, hk⟩,
        p.IsPath ∧ (∀ i : Fin n, i ∈ p.support ↔ i.1 ≤ k) := by
  intro k
  induction k with
  | zero =>
    intro hk
    refine ⟨.nil, .nil, fun i ↦ ?_⟩
    simp only [Walk.support_nil, List.mem_singleton, Fin.ext_iff]; omega
  | succ k ih =>
    intro hk
    obtain ⟨p, hp, hsupp⟩ := ih (Nat.lt_of_succ_lt hk)
    have hadj : (pathGraph n).Adj ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ :=
      pathGraph_adj.mpr (Or.inl rfl)
    have hnot : (⟨k + 1, hk⟩ : Fin n) ∉ p.support := by rw [hsupp ⟨k + 1, hk⟩]; dsimp; omega
    refine ⟨p.concat hadj, hp.concat hnot hadj, fun i ↦ ?_⟩
    rw [Walk.support_concat, List.mem_append, List.mem_singleton, hsupp, Fin.ext_iff]
    dsimp; omega

private lemma mem_range_spine_of_endpoints {W α : Type*} {T : SimpleGraph W} {H : SimpleGraph α}
    (hT : T.IsTree) (hacyc : H.IsAcyclic) (f : T ↪g H) {n : ℕ} (hn : 1 ≤ n)
    (emb : Fin n → α) (hadj : ∀ {i j : Fin n}, (pathGraph n).Adj i j → H.Adj (emb i) (emb j))
    (hinj : Function.Injective emb)
    (h0 : emb ⟨0, hn⟩ ∈ Set.range f) (hend : emb ⟨n - 1, by omega⟩ ∈ Set.range f)
    (i : Fin n) :
    emb i ∈ Set.range f := by
  let hom : pathGraph n →g H := ⟨emb, @hadj⟩
  obtain ⟨p, hp, hsupp⟩ := exists_pathGraph_prefix_path hn (n - 1) (by omega)
  have hi : i ∈ p.support := (hsupp i).mpr (by omega)
  exact mem_range_of_isPath hT hacyc f h0 hend (q := p.map hom) (hp.map hinj) (hom i)
    (by rw [Walk.support_map]; exact List.mem_map_of_mem hi)

private lemma mem_range_mid_of_two_step {W α : Type*} {T : SimpleGraph W} {H : SimpleGraph α}
    (hT : T.IsTree) (hacyc : H.IsAcyclic) (f : T ↪g H) {r mid tip : α}
    (hr : r ∈ Set.range f) (htip : tip ∈ Set.range f)
    (h1 : H.Adj r mid) (h2 : H.Adj mid tip) (hne : r ≠ tip) :
    mid ∈ Set.range f := by
  let q : H.Walk r tip := .cons h1 (.cons h2 .nil)
  have hq : q.IsPath := (Walk.cons_isPath_iff _ _).mpr ⟨Walk.IsPath.of_adj h2, by simp [h1.ne, hne]⟩
  exact mem_range_of_isPath hT hacyc f hr htip hq mid (by simp [q])

private lemma exists_walk_pathGraph_length {n : ℕ} (i j : Fin n) :
    ∃ w : (pathGraph n).Walk i j, w.length = Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) := by
  have hstep : ∀ (d : ℕ) (a b : Fin n), a.1 + d = b.1 →
      ∃ w : (pathGraph n).Walk a b, w.length = d := by
    intro d
    induction d with
    | zero => intro a b hab; obtain rfl : a = b := Fin.ext (by omega); exact ⟨.nil, rfl⟩
    | succ d ih =>
      intro a b hab
      let a' : Fin n := ⟨a.1 + 1, by omega⟩
      obtain ⟨w, hw⟩ := ih a' b (by dsimp [a']; omega)
      exact ⟨.cons (pathGraph_adj.mpr (Or.inl rfl)) w, by simp [hw]⟩
  rcases le_or_gt i.1 j.1 with hij | hij
  · obtain ⟨w, hw⟩ := hstep (j.1 - i.1) i j (by omega); exact ⟨w, by rw [hw]; omega⟩
  · obtain ⟨w, hw⟩ := hstep (i.1 - j.1) j i (by omega)
    exact ⟨w.reverse, by rw [Walk.length_reverse, hw]; omega⟩

private lemma dist_spine_le {α : Type*} {G : SimpleGraph α} {n : ℕ}
    (emb : Fin n → α) (hadj : ∀ {i j : Fin n}, (pathGraph n).Adj i j → G.Adj (emb i) (emb j))
    (i j : Fin n) :
    G.dist (emb i) (emb j) ≤ Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) := by
  let hom : pathGraph n →g G := ⟨emb, @hadj⟩
  obtain ⟨w, hw⟩ := exists_walk_pathGraph_length i j
  exact (dist_le (w.map hom)).trans_eq (by rw [Walk.length_map, hw])

private lemma dist_le_succ_of_adj {α : Type*} {G : SimpleGraph α} (hconn : G.Connected)
    {c x y : α} {k : ℕ} (hx : G.dist c x ≤ k) (hxy : G.Adj x y) :
    G.dist c y ≤ k + 1 :=
  hconn.dist_triangle.trans (Nat.add_le_add hx (dist_eq_one_iff_adj.mpr hxy).le)

private lemma dist_le_via_hub {α : Type*} {G : SimpleGraph α} (hconn : G.Connected)
    (c x y : α) {a b : ℕ} (hx : G.dist c x ≤ a) (hy : G.dist c y ≤ b) :
    G.dist x y ≤ a + b := by
  have htri : G.dist x y ≤ G.dist x c + G.dist c y := hconn.dist_triangle
  rw [SimpleGraph.dist_comm (G := G) (u := x) (v := c)] at htri
  omega

private lemma isCaterpillar_of_spine_cover {W α : Type*} {T : SimpleGraph W} {H : SimpleGraph α}
    (hT : T.IsTree) (f : T ↪g H) (P : Set α)
    (hleaf : ∀ x ∈ Set.range f, x ∉ P →
      ∀ y₁ ∈ Set.range f, ∀ y₂ ∈ Set.range f, H.Adj x y₁ → H.Adj x y₂ → y₁ = y₂)
    (hdeg2 : ∀ v ∈ P, ∀ u₁ ∈ P, ∀ u₂ ∈ P, ∀ u₃ ∈ P,
      H.Adj v u₁ → H.Adj v u₂ → H.Adj v u₃ → u₁ = u₂ ∨ u₁ = u₃ ∨ u₂ = u₃) :
    T.IsCaterpillar := by
  have hTf : (H.induce (Set.range f)).IsTree := (induceRangeIso f).isTree_iff.mp hT
  refine (induceRangeIso f).isCaterpillar_iff.mpr ⟨hTf, ?_⟩
  rw [isCaterpillarForest_iff]
  refine ⟨hTf.isAcyclic, fun v u₁ u₂ u₃ h1 h2 h3 hn1 hn2 hn3 ↦ ?_⟩
  have hmemP : ∀ z : Set.range f,
      ((H.induce (Set.range f)).neighborSet z).Nontrivial → z.1 ∈ P := by
    intro z ⟨a, ha, b, hb, hab⟩
    by_contra hzP
    exact hab (Subtype.ext (hleaf z.1 z.2 hzP a.1 a.2 b.1 b.2 ha hb))
  by_contra hne; push Not at hne
  rcases hdeg2 v.1 (hmemP v ⟨u₁, h1, u₂, h2, hne.1⟩) u₁.1 (hmemP u₁ hn1) u₂.1 (hmemP u₂ hn2)
      u₃.1 (hmemP u₃ hn3) h1 h2 h3 with h | h | h
  · exact hne.1 (Subtype.ext h)
  · exact hne.2.1 (Subtype.ext h)
  · exact hne.2.2 (Subtype.ext h)

private lemma isCaterpillar_of_path_spine {W α : Type*} {T : SimpleGraph W} {H : SimpleGraph α}
    {n : ℕ} (hT : T.IsTree) (f : T ↪g H)
    (sp : Fin n → α) (hsp : ∀ i j : Fin n, H.Adj (sp i) (sp j) ↔ (pathGraph n).Adj i j)
    (hleaf : ∀ x ∈ Set.range f, (∀ i : Fin n, x ≠ sp i) →
      ∀ y₁ ∈ Set.range f, ∀ y₂ ∈ Set.range f, H.Adj x y₁ → H.Adj x y₂ → y₁ = y₂) :
    T.IsCaterpillar := by
  refine isCaterpillar_of_spine_cover hT f {z | ∃ i : Fin n, z = sp i}
    (fun x hx hxP ↦ hleaf x hx fun i hi ↦ hxP ⟨i, hi⟩) ?_
  rintro _ ⟨i, rfl⟩ _ ⟨j₁, rfl⟩ _ ⟨j₂, rfl⟩ _ ⟨j₃, rfl⟩ h1 h2 h3
  rw [hsp, pathGraph_adj] at h1 h2 h3
  by_cases h12 : j₁ = j₂
  · exact Or.inl (congrArg sp h12)
  · by_cases h13 : j₁ = j₃
    · exact Or.inr (Or.inl (congrArg sp h13))
    · have := Fin.val_ne_of_ne h12; have := Fin.val_ne_of_ne h13
      exact Or.inr (Or.inr (congrArg sp (Fin.ext (by omega))))

end SubtreeInfrastructure

/-! ### 2. Shared $S_8$ Left-Branch Symmetry, Hub Bounds, and Monotonicity -/

section TreeSnHelpers

private def swapLeftTn8Fn : Fin 8 ⊕ Fin 2 → Fin 8 ⊕ Fin 2
  | .inl 0 => .inr 1 | .inl 1 => .inr 0 | .inl i => .inl i
  | .inr 0 => .inl 1 | .inr 1 => .inl 0

private def swapLeftTn8 : treeTn 8 ≃g treeTn 8 :=
  involutiveIso swapLeftTn8Fn (by decide)
    (by rintro (i | a) <;> [fin_cases i; fin_cases a] <;> decide)

private def swapLeftTreeSn8 (p : Fin 8 → Bool) : treeSn 8 p ≃g treeSn 8 p where
  toEquiv := Equiv.sumCongr swapLeftTn8.toEquiv (Equiv.refl _)
  map_rel_iff' := by
    have hfix : ∀ w : TreeSnPendant 8 p, swapLeftTn8.toEquiv (.inl w.1) = .inl w.1 := by
      rintro ⟨k, hk, -⟩; fin_cases k <;> first | rfl | (exfalso; revert hk; decide)
    rintro (x | w) (y | w') <;>
      simp only [Equiv.sumCongr_apply, Equiv.refl_apply, Sum.map_inl, Sum.map_inr,
        treeSn_adj_inl_inl, treeSn_adj_inl_inr, treeSn_adj_inr_inl, treeSn_adj_inr_inr]
    · exact swapLeftTn8.map_rel_iff
    · conv_lhs => rw [← hfix w']
      exact swapLeftTn8.toEquiv.injective.eq_iff
    · conv_lhs => rw [← hfix w]
      exact swapLeftTn8.toEquiv.injective.eq_iff

private lemma isCaterpillar_of_notMem_inr_one_treeSn8 {W : Type*} {T : SimpleGraph W}
    {p : Fin 8 → Bool} (hT : T.IsTree) (f : T ↪g treeSn 8 p)
    (hnot : (.inl (.inr 1) : TreeSnVert 8 p) ∉ Set.range f) :
    T.IsCaterpillar := by
  refine isCaterpillar_of_path_spine hT f (fun i : Fin 8 ↦ .inl (.inl i)) (fun _ _ ↦ Iff.rfl) ?_
  rintro ((i | a) | w) hmem hxP y₁ hy₁ y₂ hy₂ hadj₁ hadj₂
  · exact False.elim (hxP i rfl)
  · fin_cases a
    · have hy : ∀ y ∈ Set.range f, (treeSn 8 p).Adj (.inl (.inr 0)) y → y = .inl (.inl 2) := by
        rintro ((j | b) | w') hy hadj
        · exact congrArg (Sum.inl ∘ Sum.inl) (Fin.ext hadj.2.1)
        · fin_cases b <;> [exact False.elim (hadj rfl); exact False.elim (hnot hy)]
        · simp at hadj
      rw [hy y₁ hy₁ hadj₁, hy y₂ hy₂ hadj₂]
    · exact False.elim (hnot hmem)
  · have hy : ∀ y : TreeSnVert 8 p, (treeSn 8 p).Adj (.inr w) y → y = .inl (.inl w.1) := by
      rintro ((j | b) | w') hadj
      · exact congrArg Sum.inl hadj
      · simp at hadj
      · exact False.elim hadj
    rw [hy y₁ hadj₁, hy y₂ hadj₂]

private lemma left_tips_mem_range_of_not_isCaterpillar_treeSn8 {W : Type*} {T : SimpleGraph W}
    {p : Fin 8 → Bool} (hT : T.IsTree) (hncat : ¬ T.IsCaterpillar) (f : T ↪g treeSn 8 p) :
    (.inl (.inl 0) : TreeSnVert 8 p) ∈ Set.range f ∧
      (.inl (.inr 1) : TreeSnVert 8 p) ∈ Set.range f := by
  have h1 : (.inl (.inr 1) : TreeSnVert 8 p) ∈ Set.range f := by
    by_contra hnot; exact hncat (isCaterpillar_of_notMem_inr_one_treeSn8 hT f hnot)
  refine ⟨?_, h1⟩
  by_contra h0
  refine hncat (isCaterpillar_of_notMem_inr_one_treeSn8 hT ((swapLeftTreeSn8 p).toEmbedding.comp f)
    ?_)
  rw [mem_range_comp_iso_iff]; exact h0

private lemma dist_hub3_le_three_treeSn_eight {p : Fin 8 → Bool} (z : TreeSnVert 8 p)
    (hz7 : z ≠ .inl (.inl 7)) (hzw6 : ∀ w : TreeSnPendant 8 p, z = .inr w → w.1 ≠ 6) :
    (treeSn 8 p).dist (.inl (.inl 3)) z ≤ 3 := by
  have hconn := (isTree_treeSn (by decide : 3 ≤ 8) p).connected
  have hsp_adj : ∀ {i j : Fin 8}, (pathGraph 8).Adj i j →
      (treeSn 8 p).Adj (.inl (.inl i)) (.inl (.inl j)) := fun h ↦ h
  rcases z with (i | a) | w
  · have hi7 : i.1 ≠ 7 := fun h ↦ hz7 (congrArg (Sum.inl ∘ Sum.inl) (Fin.ext h))
    have hle := dist_spine_le (fun k : Fin 8 ↦ (.inl (.inl k) : TreeSnVert 8 p)) hsp_adj 3 i
    have hi_lt : i.1 < 8 := i.2
    omega
  · have h2 : (treeSn 8 p).dist (.inl (.inl 3)) (.inl (.inl 2)) ≤ 1 :=
      dist_spine_le (fun k : Fin 8 ↦ (.inl (.inl k) : TreeSnVert 8 p)) hsp_adj 3 2
    have h_inr0 : (treeSn 8 p).dist (.inl (.inl 3)) (.inl (.inr 0)) ≤ 2 :=
      dist_le_succ_of_adj hconn h2 ⟨by decide, rfl, rfl⟩
    fin_cases a
    · exact h_inr0.trans (by decide)
    · exact dist_le_succ_of_adj hconn h_inr0
        (treeSn_adj_inl_inl.mpr (treeTn_adj_inr_inr.mpr (by decide)))
  · have hw_ne6 : w.1.1 ≠ 6 := fun h ↦ hzw6 w rfl (Fin.ext h)
    have hw_ge3 : 3 ≤ w.1.1 := w.2.1
    have hw_lt7 : w.1.1 + 1 < 8 := w.2.2.1
    have hsp : (treeSn 8 p).dist (.inl (.inl 3)) (.inl (.inl w.1)) ≤ 2 := by
      have hle := dist_spine_le (fun k : Fin 8 ↦ (.inl (.inl k) : TreeSnVert 8 p)) hsp_adj 3 w.1
      omega
    exact dist_le_succ_of_adj hconn hsp rfl

private lemma mem_right_end_of_diam_eq_seven_treeSn_eight {W : Type*} [Finite W]
    {T : SimpleGraph W} {p : Fin 8 → Bool} (hT : T.IsTree) (hdiam : T.diam = 7)
    (f : T ↪g treeSn 8 p) :
    (.inl (.inl 7) : TreeSnVert 8 p) ∈ Set.range f ∨
      ∃ w : TreeSnPendant 8 p, w.1 = 6 ∧ (.inr w : TreeSnVert 8 p) ∈ Set.range f := by
  have hconn := (isTree_treeSn (by decide : 3 ≤ 8) p).connected
  obtain ⟨x, hx, y, hy, hdist⟩ :=
    exists_mem_range_dist_eq_diam hT (isTree_treeSn (by decide) p).isAcyclic f
  rw [hdiam] at hdist
  by_contra hnone; push Not at hnone; obtain ⟨hn7, hnw6⟩ := hnone
  have hx3 := dist_hub3_le_three_treeSn_eight x (fun h ↦ hn7 (h ▸ hx))
    (fun w hxw hw6 ↦ hnw6 w hw6 (hxw ▸ hx))
  have hy3 := dist_hub3_le_three_treeSn_eight y (fun h ↦ hn7 (h ▸ hy))
    (fun w hyw hw6 ↦ hnw6 w hw6 (hyw ▸ hy))
  have hle := dist_le_via_hub hconn (.inl (.inl 3)) x y hx3 hy3
  omega

private lemma mem_range_inl_of_core_treeSn_eight {W : Type*} {T : SimpleGraph W}
    {p : Fin 8 → Bool} (hT : T.IsTree) (f : T ↪g treeSn 8 p)
    (h0 : (.inl (.inl 0) : TreeSnVert 8 p) ∈ Set.range f)
    (h1 : (.inl (.inr 1) : TreeSnVert 8 p) ∈ Set.range f)
    (h7 : (.inl (.inl 7) : TreeSnVert 8 p) ∈ Set.range f)
    (x : Fin 8 ⊕ Fin 2) :
    (.inl x : TreeSnVert 8 p) ∈ Set.range f := by
  have hacyc := (isTree_treeSn (by decide : 3 ≤ 8) p).isAcyclic
  have hspine : ∀ i : Fin 8, (.inl (.inl i) : TreeSnVert 8 p) ∈ Set.range f :=
    mem_range_spine_of_endpoints hT hacyc f (by decide) (fun i ↦ .inl (.inl i))
      (fun h ↦ h) (fun _ _ h ↦ Sum.inl.inj (Sum.inl.inj h)) h0 h7
  rcases x with i | a
  · exact hspine i
  · fin_cases a
    · exact mem_range_mid_of_two_step hT hacyc f (hspine 2) h1 ⟨by decide, rfl, rfl⟩
        (treeSn_adj_inl_inl.mpr (treeTn_adj_inr_inr.mpr (by decide))) (by simp)
    · exact h1

private def treeSnEmbOfImpFn {n : ℕ} {p₁ p₂ : Fin n → Bool}
    (himp : ∀ k : Fin n, p₁ k = true → p₂ k = true) :
    TreeSnVert n p₁ → TreeSnVert n p₂
  | .inl x => .inl x
  | .inr w => .inr ⟨w.1, w.2.1, w.2.2.1, himp w.1 w.2.2.2⟩

private def treeSnEmbOfImp {n : ℕ} {p₁ p₂ : Fin n → Bool}
    (himp : ∀ k : Fin n, p₁ k = true → p₂ k = true) :
    treeSn n p₁ ↪g treeSn n p₂ :=
  mkRelEmbedding (treeSnEmbOfImpFn himp)
    (by
      rintro (x | w) (y | w') h <;> simp only [treeSnEmbOfImpFn] at h
      · exact congrArg Sum.inl (Sum.inl.inj h)
      · cases h
      · cases h
      · injection h with h'
        injection h' with hval
        exact congrArg Sum.inr (Subtype.ext hval))
    (by rintro (x | w) (y | w') <;> rfl)

end TreeSnHelpers

/-! ### 3. Squeeze 1: Diameter $8$ Inside $T_9^*$ Forces $T \simeq T_9$ -/

section Squeeze1

private def swapLeftT9StarFn : (Fin 9 ⊕ Fin 2) ⊕ Fin 2 → (Fin 9 ⊕ Fin 2) ⊕ Fin 2
  | .inl (.inl 0) => .inl (.inr 1) | .inl (.inl 1) => .inl (.inr 0)
  | .inl (.inl i) => .inl (.inl i)
  | .inl (.inr 0) => .inl (.inl 1) | .inl (.inr 1) => .inl (.inl 0)
  | .inr b => .inr b

private def swapLeftT9Star : treeT9Star ≃g treeT9Star :=
  involutiveIso swapLeftT9StarFn (by decide)
    (by
      rintro ((i | a) | b)
      · fin_cases i <;> decide
      · fin_cases a <;> decide
      · fin_cases b <;> decide)

private def revT9StarFn : (Fin 9 ⊕ Fin 2) ⊕ Fin 2 → (Fin 9 ⊕ Fin 2) ⊕ Fin 2
  | .inl (.inl i) => .inl (.inl ⟨8 - i.1, by omega⟩)
  | .inl (.inr a) => .inr a
  | .inr b => .inl (.inr b)

private def revT9Star : treeT9Star ≃g treeT9Star :=
  involutiveIso revT9StarFn (by decide)
    (by
      rintro ((i | a) | b)
      · fin_cases i <;> decide
      · fin_cases a <;> decide
      · fin_cases b <;> decide)

private def swapRightT9Star : treeT9Star ≃g treeT9Star :=
  revT9Star.trans (swapLeftT9Star.trans revT9Star)

private lemma isCaterpillar_of_notMem_inr_tips_treeT9Star {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) (f : T ↪g treeT9Star)
    (hL : (.inl (.inr 1) : (Fin 9 ⊕ Fin 2) ⊕ Fin 2) ∉ Set.range f)
    (hR : (.inr 1 : (Fin 9 ⊕ Fin 2) ⊕ Fin 2) ∉ Set.range f) :
    T.IsCaterpillar := by
  refine isCaterpillar_of_path_spine hT f (fun i : Fin 9 ↦ .inl (.inl i)) (fun _ _ ↦ Iff.rfl) ?_
  rintro ((i | a) | b) hmem hxP y₁ hy₁ y₂ hy₂ hadj₁ hadj₂
  · exact False.elim (hxP i rfl)
  · fin_cases a
    · have hy : ∀ y ∈ Set.range f, treeT9Star.Adj (.inl (.inr 0)) y → y = .inl (.inl 2) := by
        rintro ((j | c) | d) hy hadj
        · exact congrArg (Sum.inl ∘ Sum.inl) (Fin.ext hadj.2.1)
        · fin_cases c <;> [exact False.elim (hadj rfl); exact False.elim (hL hy)]
        · exact False.elim hadj
      rw [hy y₁ hy₁ hadj₁, hy y₂ hy₂ hadj₂]
    · exact False.elim (hL hmem)
  · fin_cases b
    · have hy : ∀ y ∈ Set.range f, treeT9Star.Adj (.inr 0) y → y = .inl (.inl 6) := by
        rintro ((j | c) | d) hy hadj
        · have hj := hadj.2.1; exact congrArg (Sum.inl ∘ Sum.inl) (Fin.ext (by omega))
        · exact False.elim hadj
        · fin_cases d <;> [exact False.elim (hadj rfl); exact False.elim (hR hy)]
      rw [hy y₁ hy₁ hadj₁, hy y₂ hy₂ hadj₂]
    · exact False.elim (hR hmem)

private lemma endpoints_of_dist_eq_eight_treeT9Star {x y : (Fin 9 ⊕ Fin 2) ⊕ Fin 2}
    (hd : treeT9Star.dist x y = 8) :
    ((x = .inl (.inl 0) ∨ x = .inl (.inr 1)) ∧ (y = .inl (.inl 8) ∨ y = .inr 1)) ∨
      ((x = .inl (.inl 8) ∨ x = .inr 1) ∧ (y = .inl (.inl 0) ∨ y = .inl (.inr 1))) := by
  have hconn := isTree_treeT9Star.connected
  have hsp_adj : ∀ {i j : Fin 9}, (pathGraph 9).Adj i j →
      treeT9Star.Adj (.inl (.inl i)) (.inl (.inl j)) := fun h ↦ h
  have h_hub4 : ∀ z : (Fin 9 ⊕ Fin 2) ⊕ Fin 2,
      treeT9Star.dist (.inl (.inl 4)) z ≤ 4 ∧
        (z ≠ .inl (.inl 0) → z ≠ .inl (.inr 1) → z ≠ .inl (.inl 8) → z ≠ .inr 1 →
          treeT9Star.dist (.inl (.inl 4)) z ≤ 3) := by
    rintro ((i | a) | b)
    · have hsp := dist_spine_le (fun k : Fin 9 ↦ (.inl (.inl k) : (Fin 9 ⊕ Fin 2) ⊕ Fin 2))
        hsp_adj 4 i
      have hi_lt : i.1 < 9 := i.2
      refine ⟨by omega, fun h0 _ h8 _ ↦ ?_⟩
      have hi0 : i.1 ≠ 0 := fun h ↦ h0 (congrArg (Sum.inl ∘ Sum.inl) (Fin.ext h))
      have hi8 : i.1 ≠ 8 := fun h ↦ h8 (congrArg (Sum.inl ∘ Sum.inl) (Fin.ext h))
      omega
    · have h2 : treeT9Star.dist (.inl (.inl 4)) (.inl (.inl 2)) ≤ 2 :=
        dist_spine_le (fun k : Fin 9 ↦ (.inl (.inl k) : (Fin 9 ⊕ Fin 2) ⊕ Fin 2)) hsp_adj 4 2
      have h0 : treeT9Star.dist (.inl (.inl 4)) (.inl (.inr 0)) ≤ 3 :=
        dist_le_succ_of_adj hconn h2 (by decide)
      fin_cases a
      · exact ⟨h0.trans (by decide), fun _ _ _ _ ↦ h0⟩
      · exact ⟨dist_le_succ_of_adj hconn h0 (by decide), fun _ hL _ _ ↦ False.elim (hL rfl)⟩
    · have h6 : treeT9Star.dist (.inl (.inl 4)) (.inl (.inl 6)) ≤ 2 :=
        dist_spine_le (fun k : Fin 9 ↦ (.inl (.inl k) : (Fin 9 ⊕ Fin 2) ⊕ Fin 2)) hsp_adj 4 6
      have h0 : treeT9Star.dist (.inl (.inl 4)) (.inr 0) ≤ 3 :=
        dist_le_succ_of_adj hconn h6 (by decide)
      fin_cases b
      · exact ⟨h0.trans (by decide), fun _ _ _ _ ↦ h0⟩
      · exact ⟨dist_le_succ_of_adj hconn h0 (by decide), fun _ _ _ hR ↦ False.elim (hR rfl)⟩
  have h_left2 : ∀ z : (Fin 9 ⊕ Fin 2) ⊕ Fin 2,
      z = .inl (.inl 0) ∨ z = .inl (.inr 1) → treeT9Star.dist (.inl (.inl 2)) z ≤ 2 := by
    rintro _ (rfl | rfl)
    · exact dist_spine_le (fun k : Fin 9 ↦ (.inl (.inl k) : (Fin 9 ⊕ Fin 2) ⊕ Fin 2)) hsp_adj 2 0
    · exact dist_le_succ_of_adj hconn (x := .inl (.inr 0))
        ((dist_eq_one_iff_adj.mpr (by decide)).le) (by decide)
  have h_right6 : ∀ z : (Fin 9 ⊕ Fin 2) ⊕ Fin 2,
      z = .inl (.inl 8) ∨ z = .inr 1 → treeT9Star.dist (.inl (.inl 6)) z ≤ 2 := by
    rintro _ (rfl | rfl)
    · exact dist_spine_le (fun k : Fin 9 ↦ (.inl (.inl k) : (Fin 9 ⊕ Fin 2) ⊕ Fin 2)) hsp_adj 6 8
    · exact dist_le_succ_of_adj hconn (x := .inr 0)
        ((dist_eq_one_iff_adj.mpr (by decide)).le) (by decide)
  have hx4 : (x = .inl (.inl 0) ∨ x = .inl (.inr 1)) ∨ (x = .inl (.inl 8) ∨ x = .inr 1) := by
    by_contra hx_mid; push Not at hx_mid
    have := dist_le_via_hub hconn (.inl (.inl 4)) x y
      ((h_hub4 x).2 hx_mid.1.1 hx_mid.1.2 hx_mid.2.1 hx_mid.2.2) (h_hub4 y).1
    omega
  have hy4 : (y = .inl (.inl 0) ∨ y = .inl (.inr 1)) ∨ (y = .inl (.inl 8) ∨ y = .inr 1) := by
    by_contra hy_mid; push Not at hy_mid
    have := dist_le_via_hub hconn (.inl (.inl 4)) x y
      (h_hub4 x).1 ((h_hub4 y).2 hy_mid.1.1 hy_mid.1.2 hy_mid.2.1 hy_mid.2.2)
    omega
  rcases hx4 with hxL | hxR <;> rcases hy4 with hyL | hyR
  · have := dist_le_via_hub hconn (.inl (.inl 2)) x y (h_left2 x hxL) (h_left2 y hyL); omega
  · exact Or.inl ⟨hxL, hyR⟩
  · exact Or.inr ⟨hxR, hyL⟩
  · have := dist_le_via_hub hconn (.inl (.inl 6)) x y (h_right6 x hxR) (h_right6 y hyR); omega

private def treeT9EmbTreeT9Star : treeT9 ↪g treeT9Star :=
  mkRelEmbedding Sum.inl Sum.inl_injective (fun _ _ ↦ Iff.rfl)

private def treeS8_0001EmbTreeT9StarFn :
    TreeSnVert 8 (fun k ↦ decide (k.1 = 6)) → (Fin 9 ⊕ Fin 2) ⊕ Fin 2
  | .inl (.inl i) => .inl (.inl i.castSucc)
  | .inl (.inr a) => .inl (.inr a)
  | .inr _ => .inr 0

private def treeS8_0001EmbTreeT9Star : treeS8_0001 ↪g treeT9Star :=
  mkRelEmbedding treeS8_0001EmbTreeT9StarFn
    (by
      rintro ((i | a) | w) ((j | b) | w') h <;> simp only [treeS8_0001EmbTreeT9StarFn] at h
      · exact congrArg (Sum.inl ∘ Sum.inl) (Fin.castSucc_injective _ (Sum.inl.inj (Sum.inl.inj h)))
      · cases h
      · cases h
      · cases h
      · exact congrArg (Sum.inl ∘ Sum.inr) (Sum.inr.inj (Sum.inl.inj h))
      · cases h
      · cases h
      · cases h
      · have hw : w.1 = 6 := by
          have hk := w.2.2.2; revert hk; generalize w.1 = k; fin_cases k <;> decide
        have hw' : w'.1 = 6 := by
          have hk := w'.2.2.2; revert hk; generalize w'.1 = k; fin_cases k <;> decide
        exact congrArg Sum.inr (Subtype.ext (hw.trans hw'.symm)))
    (by
      rintro ((i | a) | w) ((j | b) | w') <;>
        simp only [treeS8_0001EmbTreeT9StarFn, treeSn_adj_inl_inl, treeSn_adj_inl_inr,
          treeSn_adj_inr_inl, treeSn_adj_inr_inr, reduceCtorEq]
      · fin_cases i <;> fin_cases j <;> decide
      · fin_cases i <;> fin_cases b <;> decide
      · have hw : w'.1 = 6 := by
          have hk := w'.2.2.2; revert hk; generalize w'.1 = k; fin_cases k <;> decide
        rw [hw]; fin_cases i <;> decide
      · fin_cases a <;> fin_cases j <;> decide
      · rfl
      · fin_cases a <;> decide
      · have hw : w.1 = 6 := by
          have hk := w.2.2.2; revert hk; generalize w.1 = k; fin_cases k <;> decide
        rw [hw]; fin_cases j <;> decide
      · fin_cases b <;> decide
      · decide)

private lemma iso_treeT9_of_canonical_embedding {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) (hno : ¬ (treeS8_0001 ⊴ T)) (f : T ↪g treeT9Star)
    (hL0 : (.inl (.inl 0) : (Fin 9 ⊕ Fin 2) ⊕ Fin 2) ∈ Set.range f)
    (hL1 : (.inl (.inr 1) : (Fin 9 ⊕ Fin 2) ⊕ Fin 2) ∈ Set.range f)
    (hR0 : (.inl (.inl 8) : (Fin 9 ⊕ Fin 2) ⊕ Fin 2) ∈ Set.range f) :
    Nonempty (T ≃g treeT9) := by
  have hacyc := isTree_treeT9Star.isAcyclic
  have hspine : ∀ i : Fin 9, (.inl (.inl i) : (Fin 9 ⊕ Fin 2) ⊕ Fin 2) ∈ Set.range f :=
    mem_range_spine_of_endpoints hT hacyc f (by decide) (fun i ↦ .inl (.inl i))
      (fun h ↦ h) (fun _ _ h ↦ Sum.inl.inj (Sum.inl.inj h)) hL0 hR0
  have hinl : ∀ x : Fin 9 ⊕ Fin 2, (.inl x : (Fin 9 ⊕ Fin 2) ⊕ Fin 2) ∈ Set.range f := by
    rintro (i | a)
    · exact hspine i
    · fin_cases a
      · exact mem_range_mid_of_two_step hT hacyc f (hspine 2) hL1
          (by decide) (by decide) (by decide)
      · exact hL1
  have hnot_inr0 : (.inr 0 : (Fin 9 ⊕ Fin 2) ⊕ Fin 2) ∉ Set.range f := by
    intro hinr0
    refine hno (isIndContained_of_range_subset f treeS8_0001EmbTreeT9Star ?_)
    rintro _ ⟨((i | a) | _), rfl⟩
    · exact hinl (.inl i.castSucc)
    · exact hinl (.inr a)
    · exact hinr0
  have hnot_inr1 : (.inr 1 : (Fin 9 ⊕ Fin 2) ⊕ Fin 2) ∉ Set.range f := fun hinr1 ↦
    hnot_inr0 (mem_range_mid_of_two_step hT hacyc f (hspine 6) hinr1
      (by decide) (by decide) (by decide))
  refine nonempty_iso_of_range_eq f treeT9EmbTreeT9Star ?_
  ext z
  simp only [treeT9EmbTreeT9Star, mkRelEmbedding, Set.mem_range]
  rcases z with x | b
  · exact ⟨fun _ ↦ ⟨x, rfl⟩, fun _ ↦ hinl x⟩
  · fin_cases b <;>
      [exact ⟨fun h ↦ False.elim (hnot_inr0 h), fun ⟨_, h⟩ ↦ by cases h⟩;
       exact ⟨fun h ↦ False.elim (hnot_inr1 h), fun ⟨_, h⟩ ↦ by cases h⟩]

/-- Any finite non-caterpillar tree `T` of diameter `8` satisfying `T ⊑ treeT9Star` and
`¬ (treeS8_0001 ⊴ T)` is isomorphic to `treeT9`. -/
theorem nonempty_iso_treeT9_of_diam_eq_eight {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) (hncat : ¬ T.IsCaterpillar) (hdiam : T.diam = 8)
    (hsub : T ⊑ treeT9Star) (hno : ¬ (treeS8_0001 ⊴ T)) :
    Nonempty (T ≃g treeT9) := by
  obtain ⟨f⟩ := isIndContained_of_isContained_of_isAcyclic hT.connected
    isTree_treeT9Star.isAcyclic hsub
  obtain ⟨x, hx, y, hy, hdist⟩ :=
    exists_mem_range_dist_eq_diam hT isTree_treeT9Star.isAcyclic f
  rw [hdiam] at hdist
  have hends : ((.inl (.inl 0) : (Fin 9 ⊕ Fin 2) ⊕ Fin 2) ∈ Set.range f ∨
        (.inl (.inr 1) : (Fin 9 ⊕ Fin 2) ⊕ Fin 2) ∈ Set.range f) ∧
      ((.inl (.inl 8) : (Fin 9 ⊕ Fin 2) ⊕ Fin 2) ∈ Set.range f ∨
        (.inr 1 : (Fin 9 ⊕ Fin 2) ⊕ Fin 2) ∈ Set.range f) := by
    rcases endpoints_of_dist_eq_eight_treeT9Star hdist with ⟨hxL, hyR⟩ | ⟨hxR, hyL⟩
    · exact ⟨hxL.elim (fun h ↦ Or.inl (h ▸ hx)) (fun h ↦ Or.inr (h ▸ hx)),
        hyR.elim (fun h ↦ Or.inl (h ▸ hy)) (fun h ↦ Or.inr (h ▸ hy))⟩
    · exact ⟨hyL.elim (fun h ↦ Or.inl (h ▸ hy)) (fun h ↦ Or.inr (h ▸ hy)),
        hxR.elim (fun h ↦ Or.inl (h ▸ hx)) (fun h ↦ Or.inr (h ▸ hx))⟩
  have hboth_side :
      ((.inl (.inl 0) : (Fin 9 ⊕ Fin 2) ⊕ Fin 2) ∈ Set.range f ∧
        (.inl (.inr 1) : (Fin 9 ⊕ Fin 2) ⊕ Fin 2) ∈ Set.range f) ∨
      ((.inl (.inl 8) : (Fin 9 ⊕ Fin 2) ⊕ Fin 2) ∈ Set.range f ∧
        (.inr 1 : (Fin 9 ⊕ Fin 2) ⊕ Fin 2) ∈ Set.range f) := by
    by_contra hnot; push Not at hnot; obtain ⟨hLnot, hRnot⟩ := hnot
    have hL_omit : ∃ αL : treeT9Star ≃g treeT9Star,
        αL.symm (.inr 1) = .inr 1 ∧ αL.symm (.inl (.inl 8)) = .inl (.inl 8) ∧
          (.inl (.inr 1) : (Fin 9 ⊕ Fin 2) ⊕ Fin 2) ∉ Set.range (αL.toEmbedding.comp f) := by
      by_cases hL1 : (.inl (.inr 1) : (Fin 9 ⊕ Fin 2) ⊕ Fin 2) ∈ Set.range f
      · exact ⟨swapLeftT9Star, rfl, rfl, fun h ↦
          hLnot ((mem_range_comp_iso_iff _ _ _).mp h) hL1⟩
      · exact ⟨Iso.refl, rfl, rfl, hL1⟩
    obtain ⟨αL, hαL_inr, hαL_8, hL_out⟩ := hL_omit
    let f₁ := αL.toEmbedding.comp f
    by_cases hR1 : (.inr 1 : (Fin 9 ⊕ Fin 2) ⊕ Fin 2) ∈ Set.range f₁
    · have hR1_orig : (.inr 1 : (Fin 9 ⊕ Fin 2) ⊕ Fin 2) ∈ Set.range f := by
        rw [mem_range_comp_iso_iff, hαL_inr] at hR1; exact hR1
      let f₂ := swapRightT9Star.toEmbedding.comp f₁
      have hL_out₂ : (.inl (.inr 1) : (Fin 9 ⊕ Fin 2) ⊕ Fin 2) ∉ Set.range f₂ := by
        rw [mem_range_comp_iso_iff,
          show swapRightT9Star.symm (.inl (.inr 1)) = .inl (.inr 1) by decide]
        exact hL_out
      have hR_out₂ : (.inr 1 : (Fin 9 ⊕ Fin 2) ⊕ Fin 2) ∉ Set.range f₂ := by
        rw [mem_range_comp_iso_iff,
          show swapRightT9Star.symm (.inr 1) = .inl (.inl 8) by decide,
          mem_range_comp_iso_iff, hαL_8]
        exact fun h8 ↦ hRnot h8 hR1_orig
      exact hncat (isCaterpillar_of_notMem_inr_tips_treeT9Star hT f₂ hL_out₂ hR_out₂)
    · exact hncat (isCaterpillar_of_notMem_inr_tips_treeT9Star hT f₁ hL_out hR1)
  have hcanon : ∃ g : T ↪g treeT9Star,
      (.inl (.inl 0) : (Fin 9 ⊕ Fin 2) ⊕ Fin 2) ∈ Set.range g ∧
        (.inl (.inr 1) : (Fin 9 ⊕ Fin 2) ⊕ Fin 2) ∈ Set.range g ∧
        ((.inl (.inl 8) : (Fin 9 ⊕ Fin 2) ⊕ Fin 2) ∈ Set.range g ∨
          (.inr 1 : (Fin 9 ⊕ Fin 2) ⊕ Fin 2) ∈ Set.range g) := by
    rcases hboth_side with ⟨hL0, hL1⟩ | ⟨hR0, hR1⟩
    · exact ⟨f, hL0, hL1, hends.2⟩
    · refine ⟨revT9Star.toEmbedding.comp f, (mem_range_comp_iso_iff _ _ _).mpr hR0,
        (mem_range_comp_iso_iff _ _ _).mpr hR1, ?_⟩
      exact hends.1.imp (mem_range_comp_iso_iff _ _ _).mpr (mem_range_comp_iso_iff _ _ _).mpr
  obtain ⟨g, hgL0, hgL1, hgR0 | hgR1⟩ := hcanon
  · exact iso_treeT9_of_canonical_embedding hT hno g hgL0 hgL1 hgR0
  · refine iso_treeT9_of_canonical_embedding hT hno (swapRightT9Star.toEmbedding.comp g) ?_ ?_ ?_
    · rw [mem_range_comp_iso_iff,
        show swapRightT9Star.symm (.inl (.inl 0)) = .inl (.inl 0) by decide]; exact hgL0
    · rw [mem_range_comp_iso_iff,
        show swapRightT9Star.symm (.inl (.inr 1)) = .inl (.inr 1) by decide]; exact hgL1
    · rw [mem_range_comp_iso_iff,
        show swapRightT9Star.symm (.inl (.inl 8)) = .inr 1 by decide]; exact hgR1

/-- Any finite non-caterpillar tree `T` of diameter `8` satisfying `T ⊑ treeT9Star` and
`¬ (treeS8_0001 ⊴ T)` is contained in `treeT9`. -/
theorem isContained_treeT9_of_diam_eq_eight {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) (hncat : ¬ T.IsCaterpillar) (hdiam : T.diam = 8)
    (hsub : T ⊑ treeT9Star) (hno : ¬ (treeS8_0001 ⊴ T)) :
    T ⊑ treeT9 := by
  obtain ⟨e⟩ := nonempty_iso_treeT9_of_diam_eq_eight hT hncat hdiam hsub hno
  exact e.isIndContained.isContained

end Squeeze1

/-! ### 4. Squeeze 2: Diameter $7$ Inside $S_8(0,0,0,1)$ Forces $T \simeq T_8$ -/

section Squeeze2

private def treeTnEightEmbTreeS8_0001 : treeTn 8 ↪g treeS8_0001 :=
  mkRelEmbedding Sum.inl Sum.inl_injective (fun _ _ ↦ Iff.rfl)

private def treeTnEightEmbTreeS81Fn : Fin 8 ⊕ Fin 2 → Fin 8 ⊕ Fin 6
  | .inl i => .inl i
  | .inr a => .inr ⟨a.1, by omega⟩

private def treeTnEightEmbTreeS81 : treeTn 8 ↪g treeS81 :=
  mkRelEmbedding treeTnEightEmbTreeS81Fn (by decide)
    (by rintro (i | a) <;> [fin_cases i; fin_cases a] <;> decide)

private def treeTnEightEmbTreeT82Fn : Fin 8 ⊕ Fin 2 → Fin 8 ⊕ Fin 3
  | .inl i => .inl i
  | .inr a => .inr ⟨a.1, by omega⟩

private def treeTnEightEmbTreeT82 : treeTn 8 ↪g treeT82 :=
  mkRelEmbedding treeTnEightEmbTreeT82Fn (by decide)
    (by rintro (i | a) <;> [fin_cases i; fin_cases a] <;> decide)

/-- `treeTn 8` ($T_8$) embeds as an induced subgraph into `treeS81` ($S_8^{(1)}$). -/
theorem isIndContained_treeTn_eight_treeS81 : treeTn 8 ⊴ treeS81 :=
  ⟨treeTnEightEmbTreeS81⟩

/-- `treeTn 8` ($T_8$) embeds as an induced subgraph into `treeT82` ($T_8^{(2)}$). -/
theorem isIndContained_treeTn_eight_treeT82 : treeTn 8 ⊴ treeT82 :=
  ⟨treeTnEightEmbTreeT82⟩

private lemma eq_pendant_six_treeS8_0001 (w : TreeSnPendant 8 (fun k ↦ decide (k.1 = 6))) :
    w = ⟨6, by decide⟩ := by
  apply Subtype.ext
  have hk := w.2.2.2; revert hk; generalize w.1 = k; fin_cases k <;> decide

private def swapRightS8_0001Fn :
    TreeSnVert 8 (fun k ↦ decide (k.1 = 6)) → TreeSnVert 8 (fun k ↦ decide (k.1 = 6))
  | .inl (.inl 7) => .inr ⟨6, by decide⟩
  | .inl x => .inl x
  | .inr _ => .inl (.inl 7)

private def swapRightS8_0001 : treeS8_0001 ≃g treeS8_0001 :=
  involutiveIso swapRightS8_0001Fn
    (by
      rintro ((i | _) | w)
      · fin_cases i <;> rfl
      · rfl
      · exact congrArg Sum.inr (eq_pendant_six_treeS8_0001 w).symm)
    (by
      rintro ((i | a) | w) ((j | b) | w')
      · fin_cases i <;> fin_cases j <;> decide
      · fin_cases i <;> fin_cases b <;> decide
      · rw [eq_pendant_six_treeS8_0001 w']; fin_cases i <;> decide
      · fin_cases a <;> fin_cases j <;> decide
      · fin_cases a <;> fin_cases b <;> decide
      · rw [eq_pendant_six_treeS8_0001 w']; fin_cases a <;> decide
      · rw [eq_pendant_six_treeS8_0001 w]; fin_cases j <;> decide
      · rw [eq_pendant_six_treeS8_0001 w]; fin_cases b <;> decide
      · rw [eq_pendant_six_treeS8_0001 w, eq_pendant_six_treeS8_0001 w']; decide)

/-- Any finite non-caterpillar tree `T` of diameter `7` satisfying `T ⊑ treeS8_0001` and
`¬ (treeS8_0001 ⊴ T)` is isomorphic to `treeTn 8`. -/
theorem nonempty_iso_treeTn_eight_of_diam_eq_seven {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) (hncat : ¬ T.IsCaterpillar) (hdiam : T.diam = 7)
    (hsub : T ⊑ treeS8_0001) (hno : ¬ (treeS8_0001 ⊴ T)) :
    Nonempty (T ≃g treeTn 8) := by
  obtain ⟨f⟩ := isIndContained_of_isContained_of_isAcyclic hT.connected
    (isTree_treeSn (by decide) _).isAcyclic hsub
  obtain ⟨h0, h1⟩ := left_tips_mem_range_of_not_isCaterpillar_treeSn8 hT hncat f
  let w₆ : TreeSnPendant 8 (fun k ↦ decide (k.1 = 6)) := ⟨6, by decide⟩
  have hex_f' : ∃ f' : T ↪g treeS8_0001,
      (.inl (.inl 0) : TreeSnVert 8 _) ∈ Set.range f' ∧
        (.inl (.inr 1) : TreeSnVert 8 _) ∈ Set.range f' ∧
        (.inl (.inl 7) : TreeSnVert 8 _) ∈ Set.range f' := by
    rcases mem_right_end_of_diam_eq_seven_treeSn_eight hT hdiam f with h7 | ⟨w, _, hw⟩
    · exact ⟨f, h0, h1, h7⟩
    · rw [eq_pendant_six_treeS8_0001 w] at hw
      exact ⟨swapRightS8_0001.toEmbedding.comp f, (mem_range_comp_iso_iff _ _ _).mpr h0,
        (mem_range_comp_iso_iff _ _ _).mpr h1, (mem_range_comp_iso_iff _ _ _).mpr hw⟩
  obtain ⟨f', hf'0, hf'1, hf'7⟩ := hex_f'
  have hinl := mem_range_inl_of_core_treeSn_eight hT f' hf'0 hf'1 hf'7
  have hnot_w6 : (.inr w₆ : TreeSnVert 8 _) ∉ Set.range f' := fun hw6 ↦
    hno (isIndContained_of_range_subset f' Iso.refl.toEmbedding
      (by rintro (x | w) _ <;> [exact hinl x; (rw [eq_pendant_six_treeS8_0001 w]; exact hw6)]))
  refine nonempty_iso_of_range_eq f' treeTnEightEmbTreeS8_0001 ?_
  ext z; simp only [treeTnEightEmbTreeS8_0001, mkRelEmbedding, Set.mem_range]
  rcases z with x | w
  · exact ⟨fun _ ↦ ⟨x, rfl⟩, fun _ ↦ hinl x⟩
  · rw [eq_pendant_six_treeS8_0001 w]
    exact ⟨fun h ↦ False.elim (hnot_w6 h), fun ⟨_, h⟩ ↦ by cases h⟩

/-- Any finite non-caterpillar tree `T` of diameter `7` satisfying `T ⊑ treeS8_0001` and
`¬ (treeS8_0001 ⊴ T)` is contained in `treeS81`. -/
theorem isContained_treeS81_of_diam_eq_seven {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) (hncat : ¬ T.IsCaterpillar) (hdiam : T.diam = 7)
    (hsub : T ⊑ treeS8_0001) (hno : ¬ (treeS8_0001 ⊴ T)) :
    T ⊑ treeS81 := by
  obtain ⟨e⟩ := nonempty_iso_treeTn_eight_of_diam_eq_seven hT hncat hdiam hsub hno
  exact (e.isIndContained.trans isIndContained_treeTn_eight_treeS81).isContained

/-- Any finite non-caterpillar tree `T` of diameter `7` satisfying `T ⊑ treeS8_0001` and
`¬ (treeS8_0001 ⊴ T)` is contained in `treeT82`. -/
theorem isContained_treeT82_of_diam_eq_seven {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) (hncat : ¬ T.IsCaterpillar) (hdiam : T.diam = 7)
    (hsub : T ⊑ treeS8_0001) (hno : ¬ (treeS8_0001 ⊴ T)) :
    T ⊑ treeT82 := by
  obtain ⟨e⟩ := nonempty_iso_treeTn_eight_of_diam_eq_seven hT hncat hdiam hsub hno
  exact (e.isIndContained.trans isIndContained_treeTn_eight_treeT82).isContained

end Squeeze2

/-! ### 5. Squeeze 3: Subtrees of $S_8^{(1)}$ Omitting $T_8^*$ Embed Into $S_8(1,1,1,0)$ -/

section Squeeze3

private def swapLeftS81Fn : Fin 8 ⊕ Fin 6 → Fin 8 ⊕ Fin 6
  | .inl 0 => .inr 1 | .inl 1 => .inr 0 | .inl i => .inl i
  | .inr 0 => .inl 1 | .inr 1 => .inl 0 | .inr a => .inr a

private def swapLeftS81 : treeS81 ≃g treeS81 :=
  involutiveIso swapLeftS81Fn (by decide)
    (by rintro (i | a) <;> [fin_cases i; fin_cases a] <;> decide)

private def revS81Fn : Fin 8 ⊕ Fin 6 → Fin 8 ⊕ Fin 6
  | .inl i => .inl ⟨7 - i.1, by omega⟩
  | .inr 0 => .inr 4 | .inr 1 => .inr 5
  | .inr 2 => .inr 3 | .inr 3 => .inr 2
  | .inr 4 => .inr 0 | .inr 5 => .inr 1

private def revS81 : treeS81 ≃g treeS81 :=
  involutiveIso revS81Fn (by decide)
    (by rintro (i | a) <;> [fin_cases i; fin_cases a] <;> decide)

private def swapRightS81 : treeS81 ≃g treeS81 :=
  revS81.trans (swapLeftS81.trans revS81)

private def treeT8Star0EmbTreeS81Fn : (Fin 8 ⊕ Fin 2) ⊕ Fin 2 → Fin 8 ⊕ Fin 6
  | .inl (.inl i) => .inl i
  | .inl (.inr a) => if a = 0 then .inr 0 else .inr 1
  | .inr b => if b = 0 then .inr 4 else .inr 5

private def treeT8Star0EmbTreeS81 : treeT8Star0 ↪g treeS81 :=
  mkRelEmbedding treeT8Star0EmbTreeS81Fn (by decide)
    (by
      rintro ((i | a) | b)
      · fin_cases i <;> decide
      · fin_cases a <;> decide
      · fin_cases b <;> decide)

private def treeS8_1110EmbTreeS81Fn :
    TreeSnVert 8 (fun k ↦ decide (k.1 = 3 ∨ k.1 = 4 ∨ k.1 = 5)) → Fin 8 ⊕ Fin 6
  | .inl (.inl i) => .inl i
  | .inl (.inr a) => if a = 0 then .inr 0 else .inr 1
  | .inr w => if w.1 = 3 then .inr 2 else if w.1 = 4 then .inr 3 else .inr 4

private lemma pendant_1110_cases
    (w : TreeSnPendant 8 (fun k ↦ decide (k.1 = 3 ∨ k.1 = 4 ∨ k.1 = 5))) :
    w.1 = 3 ∨ w.1 = 4 ∨ w.1 = 5 := by
  have hk := w.2.2.2; revert hk; generalize w.1 = k; fin_cases k <;> decide

private def treeS8_1110EmbTreeS81 : treeS8_1110 ↪g treeS81 :=
  mkRelEmbedding treeS8_1110EmbTreeS81Fn
    (by
      rintro ((i | a) | w) ((j | b) | w') h <;> simp only [treeS8_1110EmbTreeS81Fn] at h
      · exact congrArg (Sum.inl ∘ Sum.inl) (Sum.inl.inj h)
      · fin_cases b <;> cases h
      · split_ifs at h
      · fin_cases a <;> cases h
      · fin_cases a <;> fin_cases b <;> first | rfl | (revert h; decide)
      · exfalso; fin_cases a <;> split_ifs at h <;> (revert h; decide)
      · split_ifs at h
      · exfalso; fin_cases b <;> split_ifs at h <;> (revert h; decide)
      · refine congrArg Sum.inr (Subtype.ext ?_)
        rcases pendant_1110_cases w with hk | hk | hk <;>
          rcases pendant_1110_cases w' with hk' | hk' | hk' <;> simp_all)
    (by
      rintro ((i | a) | w) ((j | b) | w') <;>
        simp only [treeS8_1110EmbTreeS81Fn, treeSn_adj_inl_inl, treeSn_adj_inl_inr,
          treeSn_adj_inr_inl, treeSn_adj_inr_inr, reduceCtorEq]
      · rfl
      · fin_cases i <;> fin_cases b <;> decide
      · rcases pendant_1110_cases w' with hk | hk | hk <;> rw [hk] <;> (fin_cases i <;> decide)
      · fin_cases a <;> fin_cases j <;> decide
      · fin_cases a <;> fin_cases b <;> decide
      · rcases pendant_1110_cases w' with hk | hk | hk <;> rw [hk] <;> (fin_cases a <;> decide)
      · rcases pendant_1110_cases w with hk | hk | hk <;> rw [hk] <;> (fin_cases j <;> decide)
      · rcases pendant_1110_cases w with hk | hk | hk <;> rw [hk] <;> (fin_cases b <;> decide)
      · rcases pendant_1110_cases w with hk | hk | hk <;>
          rcases pendant_1110_cases w' with hk' | hk' | hk' <;> rw [hk, hk'] <;> decide)

private lemma range_treeS8_1110EmbTreeS81 :
    Set.range treeS8_1110EmbTreeS81 = {z : Fin 8 ⊕ Fin 6 | z ≠ .inr 5} := by
  ext z
  change z ∈ Set.range treeS8_1110EmbTreeS81Fn ↔ z ≠ .inr 5
  simp only [Set.mem_range]
  rcases z with i | a
  · exact ⟨fun _ ↦ by simp, fun _ ↦ ⟨.inl (.inl i), rfl⟩⟩
  · fin_cases a
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨.inl (.inr 0), rfl⟩⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨.inl (.inr 1), rfl⟩⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨.inr ⟨3, by decide⟩, rfl⟩⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨.inr ⟨4, by decide⟩, rfl⟩⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨.inr ⟨5, by decide⟩, rfl⟩⟩
    · refine ⟨?_, fun h ↦ False.elim (h rfl)⟩
      rintro ⟨((i | b) | w), h⟩ <;> dsimp [treeS8_1110EmbTreeS81Fn] at h
      · cases h
      · fin_cases b <;> (revert h; decide)
      · split_ifs at h <;> (revert h; decide)

/-- Any tree `T` satisfying `T ⊑ treeS81` and `¬ (treeT8Star0 ⊴ T)` is contained in
`treeS8_1110`. -/
theorem isContained_treeS8_1110_of_isContained_treeS81 {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) (hsub : T ⊑ treeS81) (hno : ¬ (treeT8Star0 ⊴ T)) :
    T ⊑ treeS8_1110 := by
  obtain ⟨f⟩ := isIndContained_of_isContained_of_isAcyclic hT.connected isTree_treeS81.isAcyclic
    hsub
  have hnot_all4 :
      ¬ ((.inl 0 : Fin 8 ⊕ Fin 6) ∈ Set.range f ∧
          (.inr 1 : Fin 8 ⊕ Fin 6) ∈ Set.range f ∧
          (.inl 7 : Fin 8 ⊕ Fin 6) ∈ Set.range f ∧
          (.inr 5 : Fin 8 ⊕ Fin 6) ∈ Set.range f) := by
    rintro ⟨h0, h1, h7, h5⟩
    have hacyc := isTree_treeS81.isAcyclic
    have hspine : ∀ i : Fin 8, (.inl i : Fin 8 ⊕ Fin 6) ∈ Set.range f :=
      mem_range_spine_of_endpoints hT hacyc f (by decide) Sum.inl (fun h ↦ h) Sum.inl_injective
        h0 h7
    have hinr0 : (.inr 0 : Fin 8 ⊕ Fin 6) ∈ Set.range f :=
      mem_range_mid_of_two_step hT hacyc f (hspine 2) h1 (by decide) (by decide) (by decide)
    have hinr4 : (.inr 4 : Fin 8 ⊕ Fin 6) ∈ Set.range f :=
      mem_range_mid_of_two_step hT hacyc f (hspine 5) h5 (by decide) (by decide) (by decide)
    refine hno (isIndContained_of_range_subset f treeT8Star0EmbTreeS81 ?_)
    rintro _ ⟨((i | a) | b), rfl⟩
    · exact hspine i
    · fin_cases a <;> [exact hinr0; exact h1]
    · fin_cases b <;> [exact hinr4; exact h5]
  have hex_aut : ∃ α : treeS81 ≃g treeS81,
      (.inr 5 : Fin 8 ⊕ Fin 6) ∉ Set.range (α.toEmbedding.comp f) := by
    by_cases h5 : (.inr 5 : Fin 8 ⊕ Fin 6) ∈ Set.range f
    · by_cases h7 : (.inl 7 : Fin 8 ⊕ Fin 6) ∈ Set.range f
      · by_cases h1 : (.inr 1 : Fin 8 ⊕ Fin 6) ∈ Set.range f
        · refine ⟨revS81.comp swapLeftS81, ?_⟩
          rw [mem_range_comp_iso_iff,
            show (revS81.comp swapLeftS81).symm (.inr 5) = .inl 0 by decide]
          exact fun h0 ↦ hnot_all4 ⟨h0, h1, h7, h5⟩
        · refine ⟨revS81, ?_⟩
          rw [mem_range_comp_iso_iff, show revS81.symm (.inr 5) = .inr 1 by decide]
          exact h1
      · refine ⟨swapRightS81, ?_⟩
        rw [mem_range_comp_iso_iff, show swapRightS81.symm (.inr 5) = .inl 7 by decide]
        exact h7
    · exact ⟨Iso.refl, h5⟩
  obtain ⟨α, hα⟩ := hex_aut
  refine isContained_of_range_subset (α.toEmbedding.comp f) treeS8_1110EmbTreeS81 ?_
  rw [range_treeS8_1110EmbTreeS81]
  exact fun _ hz h5 ↦ hα (h5 ▸ hz)

end Squeeze3

/-! ### 6. Squeeze 4: Diameter $7$ Inside $S_8(1,1,1,0)$ Omitting $S_7(1,0,1)$ -/

section Squeeze4

private def treeS7_101EmbTreeS8_1110Fn :
    TreeSnVert 7 (fun k ↦ decide (k.1 = 3 ∨ k.1 = 5)) →
      TreeSnVert 8 (fun k ↦ decide (k.1 = 3 ∨ k.1 = 4 ∨ k.1 = 5))
  | .inl (.inl i) => .inl (.inl i.castSucc)
  | .inl (.inr a) => .inl (.inr a)
  | .inr w => .inr ⟨w.1.castSucc, w.2.1, by have := w.2.2.1; dsimp; omega, by
      have hk := w.2.2.2; revert hk; generalize w.1 = k; fin_cases k <;> decide⟩

private def treeS7_101EmbTreeS8_1110 : treeS7_101 ↪g treeS8_1110 :=
  mkRelEmbedding treeS7_101EmbTreeS8_1110Fn
    (by
      rintro ((i | a) | w) ((j | b) | w') h <;> simp only [treeS7_101EmbTreeS8_1110Fn] at h
      · exact congrArg (Sum.inl ∘ Sum.inl) (Fin.castSucc_injective _ (Sum.inl.inj (Sum.inl.inj h)))
      · cases h
      · cases h
      · cases h
      · exact congrArg (Sum.inl ∘ Sum.inr) (Sum.inr.inj (Sum.inl.inj h))
      · cases h
      · cases h
      · cases h
      · exact congrArg Sum.inr (Subtype.ext (Fin.ext
          (congrArg (fun p : TreeSnPendant 8 _ ↦ p.1.1) (Sum.inr.inj h)))))
    (by
      rintro ((i | a) | w) ((j | b) | w') <;> dsimp [treeS7_101EmbTreeS8_1110Fn]
      · fin_cases i <;> fin_cases j <;> decide
      · fin_cases i <;> fin_cases b <;> decide
      · simp only [treeSn_adj_inl_inr, Sum.inl.injEq, Fin.ext_iff]; rfl
      · fin_cases a <;> fin_cases j <;> decide
      · rfl
      · simp
      · simp only [treeSn_adj_inr_inl, Sum.inl.injEq, Fin.ext_iff]; rfl
      · simp
      · rfl)

/-- Any finite non-caterpillar tree `T` of diameter `7` satisfying `T ⊑ treeS8_1110` and
`¬ (treeS7_101 ⊴ T)` is contained in `treeS8_1100` or `treeS8_0110`. -/
theorem isContained_treeS8_1100_or_0110_of_diam_eq_seven {W : Type*} [Finite W]
    {T : SimpleGraph W} (hT : T.IsTree) (hncat : ¬ T.IsCaterpillar) (hdiam : T.diam = 7)
    (hsub : T ⊑ treeS8_1110) (hno : ¬ (treeS7_101 ⊴ T)) :
    T ⊑ treeS8_1100 ∨ T ⊑ treeS8_0110 := by
  obtain ⟨f⟩ := isIndContained_of_isContained_of_isAcyclic hT.connected
    (isTree_treeSn (by decide) _).isAcyclic hsub
  obtain ⟨h0, h1⟩ := left_tips_mem_range_of_not_isCaterpillar_treeSn8 hT hncat f
  have h7 : (.inl (.inl 7) : TreeSnVert 8 _) ∈ Set.range f := by
    rcases mem_right_end_of_diam_eq_seven_treeSn_eight hT hdiam f with h7 | ⟨w, hw6, -⟩
    · exact h7
    · exfalso; have hk := w.2.2.2; rw [hw6] at hk; revert hk; decide
  have hinl := mem_range_inl_of_core_treeSn_eight hT f h0 h1 h7
  let w₃ : TreeSnPendant 8 (fun k ↦ decide (k.1 = 3 ∨ k.1 = 4 ∨ k.1 = 5)) := ⟨3, by decide⟩
  let w₅ : TreeSnPendant 8 (fun k ↦ decide (k.1 = 3 ∨ k.1 = 4 ∨ k.1 = 5)) := ⟨5, by decide⟩
  by_cases hw₅ : (.inr w₅ : TreeSnVert 8 _) ∈ Set.range f
  · by_cases hw₃ : (.inr w₃ : TreeSnVert 8 _) ∈ Set.range f
    · exfalso
      refine hno (isIndContained_of_range_subset f treeS7_101EmbTreeS8_1110 ?_)
      rintro _ ⟨((i | a) | w), rfl⟩
      · exact hinl (.inl i.castSucc)
      · exact hinl (.inr a)
      · have hw_cases : w.1 = 3 ∨ w.1 = 5 := by
          have hk := w.2.2.2; revert hk; generalize w.1 = k; fin_cases k <;> decide
        rcases hw_cases with hk | hk
        · have heq : treeS7_101EmbTreeS8_1110 (.inr w) = .inr w₃ :=
            congrArg Sum.inr (Subtype.ext (Fin.ext (by dsimp [w₃]; rw [hk]; rfl)))
          exact heq ▸ hw₃
        · have heq : treeS7_101EmbTreeS8_1110 (.inr w) = .inr w₅ :=
            congrArg Sum.inr (Subtype.ext (Fin.ext (by dsimp [w₅]; rw [hk]; rfl)))
          exact heq ▸ hw₅
    · refine Or.inr (isContained_of_range_subset f
        (treeSnEmbOfImp fun k hk ↦ by fin_cases k <;> revert hk <;> decide) ?_)
      rintro ((x) | w) hmem
      · exact ⟨.inl x, rfl⟩
      · rcases pendant_1110_cases w with hk | hk | hk
        · exact False.elim (hw₃ ((show w = w₃ from Subtype.ext hk) ▸ hmem))
        · exact ⟨.inr ⟨4, by decide⟩, congrArg Sum.inr (Subtype.ext hk.symm)⟩
        · exact ⟨.inr ⟨5, by decide⟩, congrArg Sum.inr (Subtype.ext hk.symm)⟩
  · refine Or.inl (isContained_of_range_subset f
      (treeSnEmbOfImp fun k hk ↦ by fin_cases k <;> revert hk <;> decide) ?_)
    rintro ((x) | w) hmem
    · exact ⟨.inl x, rfl⟩
    · rcases pendant_1110_cases w with hk | hk | hk
      · exact ⟨.inr ⟨3, by decide⟩, congrArg Sum.inr (Subtype.ext hk.symm)⟩
      · exact ⟨.inr ⟨4, by decide⟩, congrArg Sum.inr (Subtype.ext hk.symm)⟩
      · exact False.elim (hw₅ ((show w = w₅ from Subtype.ext hk) ▸ hmem))

/-- Subgraph containment in `treeS8_0110` implies subgraph containment in `treeT81` via
`treeS8_0110IsoTreeT81`. -/
theorem isContained_treeT81_of_isContained_treeS8_0110 {W : Type*} {T : SimpleGraph W}
    (h : T ⊑ treeS8_0110) : T ⊑ treeT81 :=
  h.trans treeS8_0110IsoTreeT81.isIndContained.isContained

end Squeeze4

/-! ### 7. Squeeze 5: Diameter $7$ Inside $S_8(1,1,0,0)$ Omitting $S_8^{(2)}$ -/

section Squeeze5

private def treeS82EmbTreeS8_1100Fn :
    Fin 8 ⊕ Fin 2 → TreeSnVert 8 (fun k ↦ decide (k.1 = 3 ∨ k.1 = 4))
  | .inl i => .inl (.inl i)
  | .inr 0 => .inr ⟨3, by decide⟩
  | .inr 1 => .inr ⟨4, by decide⟩

private def treeS82EmbTreeS8_1100 : treeS82 ↪g treeS8_1100 :=
  mkRelEmbedding treeS82EmbTreeS8_1100Fn
    (by
      rintro (i | a) (j | b) h <;> simp only [treeS82EmbTreeS8_1100Fn] at h
      · exact congrArg Sum.inl (Sum.inl.inj (Sum.inl.inj h))
      · fin_cases b <;> cases h
      · fin_cases a <;> cases h
      · fin_cases a <;> fin_cases b <;> first | rfl | (revert h; decide))
    (by
      rintro (i | a) (j | b) <;> dsimp [treeS82EmbTreeS8_1100Fn]
      · rfl
      · fin_cases i <;> fin_cases b <;> decide
      · fin_cases a <;> fin_cases j <;> decide
      · fin_cases a <;> fin_cases b <;> decide)

private lemma pendant_1100_cases (w : TreeSnPendant 8 (fun k ↦ decide (k.1 = 3 ∨ k.1 = 4))) :
    w.1 = 3 ∨ w.1 = 4 := by
  have hk := w.2.2.2; revert hk; generalize w.1 = k; fin_cases k <;> decide

/-- Any finite non-caterpillar tree `T` of diameter `7` satisfying `T ⊑ treeS8_1100` and
`¬ (treeS82 ⊴ T)` satisfies `T ⊑ treeT81` or is isomorphic to `treeT82`. -/
theorem isContained_treeT81_or_iso_treeT82_of_diam_eq_seven {W : Type*} [Finite W]
    {T : SimpleGraph W} (hT : T.IsTree) (hncat : ¬ T.IsCaterpillar) (hdiam : T.diam = 7)
    (hsub : T ⊑ treeS8_1100) (hno : ¬ (treeS82 ⊴ T)) :
    T ⊑ treeT81 ∨ Nonempty (T ≃g treeT82) := by
  obtain ⟨f⟩ := isIndContained_of_isContained_of_isAcyclic hT.connected
    (isTree_treeSn (by decide) _).isAcyclic hsub
  obtain ⟨h0, h1⟩ := left_tips_mem_range_of_not_isCaterpillar_treeSn8 hT hncat f
  have h7 : (.inl (.inl 7) : TreeSnVert 8 _) ∈ Set.range f := by
    rcases mem_right_end_of_diam_eq_seven_treeSn_eight hT hdiam f with h7 | ⟨w, hw6, -⟩
    · exact h7
    · exfalso; have hk := w.2.2.2; rw [hw6] at hk; revert hk; decide
  have hinl := mem_range_inl_of_core_treeSn_eight hT f h0 h1 h7
  let w₃ : TreeSnPendant 8 (fun k ↦ decide (k.1 = 3 ∨ k.1 = 4)) := ⟨3, by decide⟩
  let w₄ : TreeSnPendant 8 (fun k ↦ decide (k.1 = 3 ∨ k.1 = 4)) := ⟨4, by decide⟩
  by_cases hw₃ : (.inr w₃ : TreeSnVert 8 _) ∈ Set.range f
  · by_cases hw₄ : (.inr w₄ : TreeSnVert 8 _) ∈ Set.range f
    · exfalso
      refine hno (isIndContained_of_range_subset f treeS82EmbTreeS8_1100 ?_)
      rintro _ ⟨(i | a), rfl⟩
      · exact hinl (.inl i)
      · fin_cases a <;> [exact hw₃; exact hw₄]
    · have hiso : Nonempty (T ≃g treeS8_1000) := by
        refine nonempty_iso_of_range_eq f
          (treeSnEmbOfImp fun k hk ↦ by fin_cases k <;> revert hk <;> decide) ?_
        ext z
        rcases z with x | w
        · exact ⟨fun _ ↦ ⟨.inl x, rfl⟩, fun _ ↦ hinl x⟩
        · rcases pendant_1100_cases w with hk | hk
          · rw [show w = w₃ from Subtype.ext hk]
            exact ⟨fun _ ↦ ⟨.inr ⟨3, by decide⟩, rfl⟩, fun _ ↦ hw₃⟩
          · rw [show w = w₄ from Subtype.ext hk]
            refine ⟨fun h ↦ False.elim (hw₄ h), ?_⟩
            rintro ⟨(_ | w'), h⟩
            · cases h
            · have hk' : w'.1 = 3 := by
                have hp := w'.2.2.2; revert hp; generalize w'.1 = k; fin_cases k <;> decide
              have hval := congrArg (fun q : TreeSnPendant 8 _ ↦ q.1) (Sum.inr.inj h)
              dsimp [treeSnEmbOfImp, mkRelEmbedding, treeSnEmbOfImpFn, w₄] at hval
              rw [hk'] at hval
              exact absurd hval (by decide)
      obtain ⟨e⟩ := hiso
      exact Or.inr ⟨treeS8_1000IsoTreeT82.comp e⟩
  · have h0100 : T ⊑ treeSn 8 (fun k ↦ decide (k.1 = 4)) := by
      refine isContained_of_range_subset f
        (treeSnEmbOfImp fun k hk ↦ by fin_cases k <;> revert hk <;> decide) ?_
      rintro ((x) | w) hmem
      · exact ⟨.inl x, rfl⟩
      · rcases pendant_1100_cases w with hk | hk
        · exact False.elim (hw₃ ((show w = w₃ from Subtype.ext hk) ▸ hmem))
        · exact ⟨.inr ⟨4, by decide⟩, congrArg Sum.inr (Subtype.ext hk.symm)⟩
    have h0110 : T ⊑ treeS8_0110 :=
      h0100.trans (treeSnEmbOfImp fun k hk ↦ by
        fin_cases k <;> revert hk <;> decide).isIndContained.isContained
    exact Or.inl (isContained_treeT81_of_isContained_treeS8_0110 h0110)

/-- Any finite non-caterpillar tree `T` of diameter `7` satisfying `T ⊑ treeS8_1100` and
`¬ (treeS82 ⊴ T)` is contained in `treeT81` or `treeT82`. -/
theorem isContained_treeT81_or_treeT82_of_diam_eq_seven {W : Type*} [Finite W]
    {T : SimpleGraph W} (hT : T.IsTree) (hncat : ¬ T.IsCaterpillar) (hdiam : T.diam = 7)
    (hsub : T ⊑ treeS8_1100) (hno : ¬ (treeS82 ⊴ T)) :
    T ⊑ treeT81 ∨ T ⊑ treeT82 := by
  rcases isContained_treeT81_or_iso_treeT82_of_diam_eq_seven hT hncat hdiam hsub hno with
    h81 | h82
  · exact Or.inl h81
  · obtain ⟨e⟩ := h82
    exact Or.inr e.isIndContained.isContained

end Squeeze5

/-! ### 8. Master Pure-Tree Classification Squeeze -/

section MasterSqueeze

/-- Combined pure-tree classification squeeze: if `T` is a finite non-caterpillar tree of diameter
`7` or `8` such that diameter `8` implies `T ⊑ treeT9Star`, diameter `7` implies
`T ⊑ treeS8_0001 ∨ T ⊑ treeS81`, and `T` inducingly omits `treeS8_0001`, `treeT8Star0`,
`treeS7_101`, and `treeS82`, then `T` is a subgraph of `treeT81`, `treeT82`, or `treeT9`. -/
theorem isContained_main_trees_of_squeezes {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) (hncat : ¬ T.IsCaterpillar)
    (hdiam7 : 7 ≤ T.diam) (hdiam8 : T.diam ≤ 8)
    (h8 : T.diam = 8 → T ⊑ treeT9Star)
    (h7 : T.diam = 7 → T ⊑ treeS8_0001 ∨ T ⊑ treeS81)
    (hno1 : ¬ (treeS8_0001 ⊴ T)) (hno2 : ¬ (treeT8Star0 ⊴ T))
    (hno3 : ¬ (treeS7_101 ⊴ T)) (hno4 : ¬ (treeS82 ⊴ T)) :
    T ⊑ treeT81 ∨ T ⊑ treeT82 ∨ T ⊑ treeT9 := by
  have hd : T.diam = 7 ∨ T.diam = 8 := by omega
  rcases hd with hd7 | hd8
  · have hS81 : T ⊑ treeS81 := by
      rcases h7 hd7 with h0001 | hS81
      · exact isContained_treeS81_of_diam_eq_seven hT hncat hd7 h0001 hno1
      · exact hS81
    have h1110 : T ⊑ treeS8_1110 :=
      isContained_treeS8_1110_of_isContained_treeS81 hT hS81 hno2
    rcases isContained_treeS8_1100_or_0110_of_diam_eq_seven hT hncat hd7 h1110 hno3 with
      h1100 | h0110
    · rcases isContained_treeT81_or_treeT82_of_diam_eq_seven hT hncat hd7 h1100 hno4 with
        hT81 | hT82
      · exact Or.inl hT81
      · exact Or.inr (Or.inl hT82)
    · exact Or.inl (isContained_treeT81_of_isContained_treeS8_0110 h0110)
  · exact Or.inr (Or.inr (isContained_treeT9_of_diam_eq_eight hT hncat hd8 (h8 hd8) hno1))

end MasterSqueeze

end Papers.arxiv_2404_10996
