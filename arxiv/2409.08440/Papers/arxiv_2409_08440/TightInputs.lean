module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordan Dempsey, Leo van Iersel, Mark Jones,
   Norbert Zeh, "A Simple 4-Approximation Algorithm for Maximum Agreement Forests on Multiple
   Unrooted Binary Trees", arXiv:2409.08440, https://arxiv.org/abs/2409.08440. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08440.Rounding
public import PaperLib.Combinatorics.StructuralDecomposition.ConnectivitySystem.TernaryTree
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Data.Finset.Sort
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tight Integrality-Gap Tree Family (Lemma 5.2 and Theorem 5.3) and Non-Vacuity Witnesses

This module formalizes Section 5 of Dempsey, van Iersel, Jones, and Zeh (`arXiv:2409.08440`):

* `caterpillarPhylo`: binary phylogenetic caterpillar tree on `X` given `ord : X ≃ Fin n` (`2 ≤ n`),
  built directly on `SimpleGraph.IsTernaryTree.caterpillar n`.
* `tightTree₁`, `tightTree₂`, `tightPair`: the `ℓ × ℓ` grid caterpillar pair (`ℓ ≥ 4`, `n = ℓ²`)
  of Figure 1 (`fig:trees`, `main.tex:537-648`).
* **Lemma 5.2** (`exists_tight_tree_pair_family`, `tightPair_agreementForest_card_ge`,
  `lem:integral-solution`, `main.tex:518-523`): every agreement forest of `tightPair ℓ hℓ` has at
  least `ℓ ^ 2 - 2 * ℓ + 2 = n - 2 * √n + 2 = n - o(n)` components.
* **Theorem 5.3** (`integrality_gap_tight`, `integralityGap_tightPair_ge`,
  `tendsto_integralityGap_tightPair`, `thm:integrality-gap`, `main.tex:703-707`): the integrality
  gap of ILP (1) is at least `4 * (1 - 1 / ℓ) ^ 2 → 4` even for `|𝒯| = 2`.
* Unconditional non-degenerate joint-hypothesis witnesses verifying that the main definitions and
  hypotheses are jointly inhabited on concrete non-isomorphic binary phylogenetic trees.
-/

namespace Papers.arxiv_2409_08440

open SimpleGraph Filter Topology

public section

/-! ### 1. Binary Phylogenetic Caterpillar Trees -/

/-- The `k`-th leaf vertex of `SimpleGraph.IsTernaryTree.caterpillar n` (`2 ≤ n`), ordered along
the spine from left (`k = 0`) to right (`k = n - 1`). -/
@[expose] def catLeaf (n : ℕ) (hn : 2 ≤ n) (k : Fin n) : Fin (2 * n - 2) :=
  if h : k.1 = n - 1 then ⟨2 * n - 3, by omega⟩ else ⟨2 * k.1, by omega⟩

/-- `catLeaf n hn` is injective. -/
theorem catLeaf_injective {n : ℕ} (hn : 2 ≤ n) : Function.Injective (catLeaf n hn) := by
  intro a b h
  unfold catLeaf at h
  split_ifs at h with ha hb hb
  · ext; omega
  · have hval : 2 * n - 3 = 2 * b.1 := congrArg Fin.val h
    omega
  · have hval : 2 * a.1 = 2 * n - 3 := congrArg Fin.val h
    omega
  · have hval : 2 * a.1 = 2 * b.1 := congrArg Fin.val h
    ext; omega

private lemma catLeaf_mem_leaves {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    catLeaf n hn k ∈ (IsTernaryTree.caterpillar n).leaves := by
  have hk := k.2
  by_cases hlast : k.1 = n - 1
  · have hv : catLeaf n hn k = ⟨2 * n - 3, by omega⟩ := by
      simp only [catLeaf, hlast, ↓reduceDIte]
    rw [hv, SimpleGraph.mem_leaves_iff, ← SimpleGraph.card_neighborFinset_eq_degree]
    let nbr : Fin (2 * n - 2) := if n = 2 then ⟨0, by omega⟩ else ⟨2 * n - 5, by omega⟩
    refine Finset.card_eq_one.mpr ⟨nbr, ?_⟩
    ext w
    have hw := w.2
    simp only [SimpleGraph.mem_neighborFinset, IsTernaryTree.caterpillar_adj,
      Finset.mem_singleton, Fin.ext_iff]
    dsimp only [nbr]
    split_ifs <;> dsimp only <;> omega
  · have hv : catLeaf n hn k = ⟨2 * k.1, by omega⟩ := by
      simp only [catLeaf, hlast, ↓reduceDIte]
    rw [hv, SimpleGraph.mem_leaves_iff, ← SimpleGraph.card_neighborFinset_eq_degree]
    by_cases h0 : k.1 = 0
    · refine Finset.card_eq_one.mpr ⟨⟨1, by omega⟩, ?_⟩
      ext w
      have hw := w.2
      simp only [SimpleGraph.mem_neighborFinset, IsTernaryTree.caterpillar_adj,
        Finset.mem_singleton, Fin.ext_iff]
      omega
    · refine Finset.card_eq_one.mpr ⟨⟨2 * k.1 - 1, by omega⟩, ?_⟩
      ext w
      have hw := w.2
      simp only [SimpleGraph.mem_neighborFinset, IsTernaryTree.caterpillar_adj,
        Finset.mem_singleton, Fin.ext_iff]
      omega

private lemma leaves_caterpillar_eq_image {n : ℕ} (hn : 2 ≤ n) :
    (IsTernaryTree.caterpillar n).leaves = Finset.univ.image (catLeaf n hn) := by
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro v hv
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hv
    exact catLeaf_mem_leaves hn k
  · rw [IsTernaryTree.card_leaves_caterpillar hn,
      Finset.card_image_of_injective _ (catLeaf_injective hn), Finset.card_univ, Fintype.card_fin]

/-- Binary phylogenetic caterpillar tree on taxon set `X`, with leaves ordered by `ord : X ≃ Fin n`
(`2 ≤ n`), constructed on `SimpleGraph.IsTernaryTree.caterpillar n`. -/
@[expose] def caterpillarPhylo {X : Type} (n : ℕ) (hn : 2 ≤ n) (ord : X ≃ Fin n) :
    BinaryPhyloTree X where
  V := Fin (2 * n - 2)
  graph := IsTernaryTree.caterpillar n
  isTernary := IsTernaryTree.isTernaryTree_caterpillar hn
  leaf := ⟨fun x ↦ catLeaf n hn (ord x), (catLeaf_injective hn).comp ord.injective⟩
  range_leaf := by
    ext v
    change v ∈ Set.range _ ↔ ((IsTernaryTree.caterpillar n).neighborSet v).ncard = 1
    rw [← SimpleGraph.mem_leaves_iff_ncard_eq_one, leaves_caterpillar_eq_image hn]
    simp only [Set.mem_range, Function.Embedding.coeFn_mk, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨ord x, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨ord.symm k, by simp⟩

/-- The `m`-th spine cut edge `s(2 * m - 1, 2 * m + 1)` of `IsTernaryTree.caterpillar n`
(`1 ≤ m`, `m + 1 < n`), separating leaves `k ≤ m` from leaves `k > m`. -/
@[expose] def catCutEdge (n : ℕ) (hn : 2 ≤ n) (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m + 1 < n) :
    Sym2 (Fin (2 * n - 2)) :=
  s(⟨2 * m - 1, by omega⟩, ⟨2 * m + 1, by omega⟩)

private lemma catLeaf_le_iff {n : ℕ} (hn : 2 ≤ n) {m : ℕ} (hm2 : m + 1 < n)
    (k : Fin n) : (catLeaf n hn k).1 ≤ 2 * m ↔ k.1 ≤ m := by
  unfold catLeaf
  have hk := k.2
  split_ifs <;> dsimp only <;> omega

private lemma catCutEdge_unique_crossing {n : ℕ} {m : ℕ} (hm1 : 1 ≤ m)
    {u v : Fin (2 * n - 2)} (hadj : (IsTernaryTree.caterpillar n).Adj u v)
    (hu : u.1 ≤ 2 * m) (hv : 2 * m < v.1) :
    u = ⟨2 * m - 1, by omega⟩ ∧ v = ⟨2 * m + 1, by omega⟩ := by
  rw [IsTernaryTree.caterpillar_adj] at hadj
  have hu2 := u.2; have hv2 := v.2
  constructor <;> (ext; dsimp only; omega)

private lemma catCutEdge_mem_walk_edges {n : ℕ} (hn : 2 ≤ n) {m : ℕ}
    (hm1 : 1 ≤ m) (hm2 : m + 1 < n) {u v : Fin (2 * n - 2)}
    (p : (IsTernaryTree.caterpillar n).Walk u v) (hu : u.1 ≤ 2 * m) (hv : 2 * m < v.1) :
    catCutEdge n hn m hm1 hm2 ∈ p.edges := by
  induction p with
  | nil => omega
  | @cons a b c hab q ih =>
    by_cases hb : b.1 ≤ 2 * m
    · exact List.mem_cons_of_mem _ (ih hb hv)
    · push Not at hb
      obtain ⟨ha_eq, hb_eq⟩ := catCutEdge_unique_crossing hm1 hab hu hb
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons]
      left
      exact congrArg₂ Sym2.mk ha_eq.symm hb_eq.symm

private lemma catCutEdge_mem_subtree_edgeSet {X : Type} {n : ℕ} (hn : 2 ≤ n) (ord : X ≃ Fin n)
    {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m + 1 < n) {Y : Set X} {x y : X}
    (hxY : x ∈ Y) (hyY : y ∈ Y) (hxm : (ord x).1 ≤ m) (hym : m < (ord y).1) :
    catCutEdge n hn m hm1 hm2 ∈ ((caterpillarPhylo n hn ord).subtree Y).edgeSet := by
  let T := caterpillarPhylo n hn ord
  have hu : (T.leaf x).1 ≤ 2 * m := (catLeaf_le_iff hn hm2 (ord x)).mpr hxm
  have hv : 2 * m < (T.leaf y).1 := by
    by_contra hle
    push Not at hle
    have := (catLeaf_le_iff hn hm2 (ord y)).mp hle
    omega
  have hmem_walk : catCutEdge n hn m hm1 hm2 ∈
      (T.isTree.uniquePath (T.leaf x) (T.leaf y)).edges :=
    catCutEdge_mem_walk_edges hn hm1 hm2 (T.isTree.uniquePath (T.leaf x) (T.leaf y)) hu hv
  have hmem_sub : catCutEdge n hn m hm1 hm2 ∈
      (T.isTree.pathSubgraph (T.leaf x) (T.leaf y)).edgeSet := by
    rw [SimpleGraph.IsTree.pathSubgraph_def]
    exact (SimpleGraph.Walk.mem_edges_toSubgraph _).mpr hmem_walk
  have hle : T.isTree.pathSubgraph (T.leaf x) (T.leaf y) ≤ T.subtree Y :=
    T.isTree.pathSubgraph_le_of_isSubtree (T.isSubtree_subtree ⟨x, hxY⟩)
      (T.leaf_mem_subtree_verts hxY) (T.leaf_mem_subtree_verts hyY)
  exact Subgraph.edgeSet_mono hle hmem_sub

private lemma caterpillar_walk_le_exists {n : ℕ} (hn : 2 ≤ n) {m : ℕ}
    (hm1 : 1 ≤ m) (u : Fin (2 * n - 2)) (hu : u.1 ≤ 2 * m) :
    ∃ p : (IsTernaryTree.caterpillar n).Walk u ⟨1, by omega⟩,
      ∀ w ∈ p.support, w.1 ≤ 2 * m := by
  have h0lt : 0 < 2 * n - 2 := by omega
  have h1lt : 1 < 2 * n - 2 := by omega
  suffices h : ∀ k (u : Fin (2 * n - 2)), u.1 = k → k ≤ 2 * m →
      ∃ p : (IsTernaryTree.caterpillar n).Walk u ⟨1, h1lt⟩,
        ∀ w ∈ p.support, w.1 ≤ 2 * m from h u.1 u rfl hu
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u hk hle
    by_cases h0 : k = 0
    · have hu0 : u = ⟨0, h0lt⟩ := Fin.ext (show u.1 = 0 by omega)
      subst hu0
      have hadj : (IsTernaryTree.caterpillar n).Adj ⟨0, h0lt⟩ ⟨1, h1lt⟩ := by
        rw [IsTernaryTree.caterpillar_adj]; left; left; exact ⟨rfl, rfl⟩
      refine ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, ?_⟩
      intro w hw
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> (dsimp only; omega)
    · by_cases h1 : k = 1
      · have hu1 : u = ⟨1, h1lt⟩ := Fin.ext (show u.1 = 1 by omega)
        subst hu1
        exact ⟨SimpleGraph.Walk.nil, fun w hw ↦ by
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
          subst hw; dsimp only; omega⟩
      · by_cases heven : k % 2 = 0
        · let prev : Fin (2 * n - 2) := ⟨k - 1, by omega⟩
          have hadj : (IsTernaryTree.caterpillar n).Adj u prev := by
            rw [IsTernaryTree.caterpillar_adj]; right; right
            exact ⟨by dsimp only [prev]; omega, Or.inl (by dsimp only [prev]; omega)⟩
          obtain ⟨q, hq⟩ := ih (k - 1) (by omega) prev rfl (by omega)
          refine ⟨SimpleGraph.Walk.cons hadj q, ?_⟩
          intro w hw
          rcases List.mem_cons.mp hw with rfl | hw'
          · omega
          · exact hq w hw'
        · let prev : Fin (2 * n - 2) := ⟨k - 2, by omega⟩
          have hadj : (IsTernaryTree.caterpillar n).Adj u prev := by
            rw [IsTernaryTree.caterpillar_adj]; right; right
            exact ⟨by dsimp only [prev]; omega, Or.inr (by dsimp only [prev]; omega)⟩
          obtain ⟨q, hq⟩ := ih (k - 2) (by omega) prev rfl (by omega)
          refine ⟨SimpleGraph.Walk.cons hadj q, ?_⟩
          intro w hw
          rcases List.mem_cons.mp hw with rfl | hw'
          · omega
          · exact hq w hw'

private lemma caterpillar_walk_gt_exists {n : ℕ} {m : ℕ}
    (hm1 : 1 ≤ m) (u : Fin (2 * n - 2)) (hu : 2 * m < u.1) :
    ∃ p : (IsTernaryTree.caterpillar n).Walk u ⟨2 * m + 1, by have := u.2; omega⟩,
      ∀ w ∈ p.support, 2 * m < w.1 := by
  have hmlt : 2 * m + 1 < 2 * n - 2 := by have := u.2; omega
  suffices h : ∀ k (u : Fin (2 * n - 2)), u.1 = k → 2 * m < k →
      ∃ p : (IsTernaryTree.caterpillar n).Walk u ⟨2 * m + 1, hmlt⟩,
        ∀ w ∈ p.support, 2 * m < w.1 from h u.1 u rfl hu
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u hk hgt
    have hu2 := u.2
    by_cases hbase : k = 2 * m + 1
    · have hu1 : u = ⟨2 * m + 1, hmlt⟩ := Fin.ext (show u.1 = 2 * m + 1 by omega)
      subst hu1
      exact ⟨SimpleGraph.Walk.nil, fun w hw ↦ by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
        subst hw; dsimp only; omega⟩
    · by_cases heven : k % 2 = 0
      · let prev : Fin (2 * n - 2) := ⟨k - 1, by omega⟩
        have hadj : (IsTernaryTree.caterpillar n).Adj u prev := by
          rw [IsTernaryTree.caterpillar_adj]; right; right
          exact ⟨by dsimp only [prev]; omega, Or.inl (by dsimp only [prev]; omega)⟩
        obtain ⟨q, hq⟩ := ih (k - 1) (by omega) prev rfl (by omega)
        refine ⟨SimpleGraph.Walk.cons hadj q, ?_⟩
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · omega
        · exact hq w hw'
      · let prev : Fin (2 * n - 2) := ⟨k - 2, by omega⟩
        have hadj : (IsTernaryTree.caterpillar n).Adj u prev := by
          rw [IsTernaryTree.caterpillar_adj]; right; right
          exact ⟨by dsimp only [prev]; omega, Or.inr (by dsimp only [prev]; omega)⟩
        obtain ⟨q, hq⟩ := ih (k - 2) (by omega) prev rfl (by omega)
        refine ⟨SimpleGraph.Walk.cons hadj q, ?_⟩
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · omega
        · exact hq w hw'

/-- If four taxa `a, b, c, d` appear in strictly increasing order `ord a < ord b < ord c < ord d`
along `caterpillarPhylo n hn ord`, then the tree induces the quartet split `ab | cd`. -/
theorem caterpillarPhylo_hasQuartetSplit {X : Type} {n : ℕ} (hn : 2 ≤ n) (ord : X ≃ Fin n)
    {a b c d : X} (hab : (ord a).1 < (ord b).1) (hbc : (ord b).1 < (ord c).1)
    (hcd : (ord c).1 < (ord d).1) :
    (caterpillarPhylo n hn ord).HasQuartetSplit a b c d := by
  let T := caterpillarPhylo n hn ord
  have hne_ab : a ≠ b := fun h ↦ by subst h; omega
  have hne_ac : a ≠ c := fun h ↦ by subst h; omega
  have hne_ad : a ≠ d := fun h ↦ by subst h; omega
  have hne_bc : b ≠ c := fun h ↦ by subst h; omega
  have hne_bd : b ≠ d := fun h ↦ by subst h; omega
  have hne_cd : c ≠ d := fun h ↦ by subst h; omega
  rw [T.hasQuartetSplit_iff_pathsDisjoint hne_ab hne_ac hne_ad hne_bc hne_bd hne_cd,
    pathsDisjoint_iff, Set.disjoint_left]
  set m := (ord b).1
  have hm1 : 1 ≤ m := by omega
  have hm2 : m + 1 < n := by have := (ord d).2; omega
  have ha_le : (T.leaf a).1 ≤ 2 * m := (catLeaf_le_iff hn hm2 (ord a)).mpr (by omega)
  have hb_le : (T.leaf b).1 ≤ 2 * m := (catLeaf_le_iff hn hm2 (ord b)).mpr le_rfl
  have hc_gt : 2 * m < (T.leaf c).1 := by
    by_contra hle; push Not at hle
    have := (catLeaf_le_iff hn hm2 (ord c)).mp hle; omega
  have hd_gt : 2 * m < (T.leaf d).1 := by
    by_contra hle; push Not at hle
    have := (catLeaf_le_iff hn hm2 (ord d)).mp hle; omega
  obtain ⟨pa, hpa⟩ := caterpillar_walk_le_exists hn hm1 (T.leaf a) ha_le
  obtain ⟨pb, hpb⟩ := caterpillar_walk_le_exists hn hm1 (T.leaf b) hb_le
  obtain ⟨pc, hpc⟩ := caterpillar_walk_gt_exists hm1 (T.leaf c) hc_gt
  obtain ⟨pd, hpd⟩ := caterpillar_walk_gt_exists hm1 (T.leaf d) hd_gt
  have huniq_ab : (T.isTree.uniquePath (T.leaf a) (T.leaf b)).support ⊆
      (pa.append pb.reverse).support := by
    let p : (IsTernaryTree.caterpillar n).Walk (T.leaf a) (T.leaf b) := pa.append pb.reverse
    have heq : T.isTree.uniquePath (T.leaf a) (T.leaf b) = p.toPath.1 :=
      (T.isTree.existsUnique_path (T.leaf a) (T.leaf b)).unique
        (T.isTree.uniquePath_isPath _ _) p.toPath.2
    rw [heq]
    exact SimpleGraph.Walk.support_toPath_subset_support p
  have huniq_cd : (T.isTree.uniquePath (T.leaf c) (T.leaf d)).support ⊆
      (pc.append pd.reverse).support := by
    let p : (IsTernaryTree.caterpillar n).Walk (T.leaf c) (T.leaf d) := pc.append pd.reverse
    have heq : T.isTree.uniquePath (T.leaf c) (T.leaf d) = p.toPath.1 :=
      (T.isTree.existsUnique_path (T.leaf c) (T.leaf d)).unique
        (T.isTree.uniquePath_isPath _ _) p.toPath.2
    rw [heq]
    exact SimpleGraph.Walk.support_toPath_subset_support p
  intro w hw_ab hw_cd
  rw [T.isTree.mem_verts_pathSubgraph_iff] at hw_ab hw_cd
  have hle : w.1 ≤ 2 * m := by
    rcases (SimpleGraph.Walk.mem_support_append_iff (p := pa) (p' := pb.reverse)).mp
        (huniq_ab hw_ab) with h | h
    · exact hpa w h
    · exact hpb w (List.mem_reverse.mp (SimpleGraph.Walk.support_reverse pb ▸ h))
  have hgt : 2 * m < w.1 := by
    rcases (SimpleGraph.Walk.mem_support_append_iff (p := pc) (p' := pd.reverse)).mp
        (huniq_cd hw_cd) with h | h
    · exact hpc w h
    · exact hpd w (List.mem_reverse.mp (SimpleGraph.Walk.support_reverse pd ▸ h))
  omega

/-! ### 2. The Tight `ℓ × ℓ` Caterpillar Pair (Lemma 5.2 and Theorem 5.3) -/

/-- Row-major (lexicographic) ordering of `Fin ℓ × Fin ℓ`: `(i, j) ↦ i * ℓ + j`. -/
def tightOrd₁ (ℓ : ℕ) : Fin ℓ × Fin ℓ ≃ Fin (ℓ * ℓ) :=
  finProdFinEquiv

/-- Column-major (reverse-lexicographic) ordering of `Fin ℓ × Fin ℓ`: `(i, j) ↦ j * ℓ + i`. -/
def tightOrd₂ (ℓ : ℕ) : Fin ℓ × Fin ℓ ≃ Fin (ℓ * ℓ) :=
  (Equiv.prodComm (Fin ℓ) (Fin ℓ)).trans finProdFinEquiv

private lemma tightOrd₁_val (ℓ : ℕ) (x : Fin ℓ × Fin ℓ) :
    (tightOrd₁ ℓ x).1 = x.1.1 * ℓ + x.2.1 := by
  simp [tightOrd₁]
  ring

private lemma tightOrd₂_val (ℓ : ℕ) (x : Fin ℓ × Fin ℓ) :
    (tightOrd₂ ℓ x).1 = x.2.1 * ℓ + x.1.1 := by
  simp [tightOrd₂]
  ring

/-- First caterpillar `T₁` of Section 5 on leaf set `Fin ℓ × Fin ℓ` (`ℓ ≥ 4`), ordered
by `(i, j)`. -/
@[expose] def tightTree₁ (ℓ : ℕ) (hℓ : 4 ≤ ℓ) : BinaryPhyloTree (Fin ℓ × Fin ℓ) :=
  caterpillarPhylo (ℓ * ℓ) (by nlinarith) (tightOrd₁ ℓ)

/-- Second caterpillar `T₂` of Section 5 on leaf set `Fin ℓ × Fin ℓ` (`ℓ ≥ 4`), ordered
by `(j, i)`. -/
@[expose] def tightTree₂ (ℓ : ℕ) (hℓ : 4 ≤ ℓ) : BinaryPhyloTree (Fin ℓ × Fin ℓ) :=
  caterpillarPhylo (ℓ * ℓ) (by nlinarith) (tightOrd₂ ℓ)

/-- The two-tree family `(T₁, T₂)` of Section 5 (`fig:trees`, `main.tex:527-648`) on `ℓ²` leaves. -/
@[expose] def tightPair (ℓ : ℕ) (hℓ : 4 ≤ ℓ) : Fin 2 → BinaryPhyloTree (Fin ℓ × Fin ℓ) :=
  ![tightTree₁ ℓ hℓ, tightTree₂ ℓ hℓ]

private def tightSepEdge (ℓ : ℕ) (hℓ : 4 ≤ ℓ) (k : Fin (ℓ - 1)) :
    Sym2 (Fin (2 * (ℓ * ℓ) - 2)) :=
  catCutEdge (ℓ * ℓ) (by nlinarith) ((k.1 + 1) * ℓ - 1)
    (by
      have hmul : 1 * ℓ ≤ (k.1 + 1) * ℓ := Nat.mul_le_mul_right ℓ (by omega)
      omega)
    (by
      have hk : k.1 + 1 ≤ ℓ - 1 := by omega
      have h1 : (k.1 + 1) * ℓ ≤ (ℓ - 1) * ℓ := Nat.mul_le_mul_right ℓ hk
      have h2 : (ℓ - 1) * ℓ + ℓ = ℓ * ℓ := by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (by nlinarith)]
      have hpos : 1 ≤ (k.1 + 1) * ℓ := by nlinarith
      omega)

private lemma tightPair_comp_card_le (ℓ : ℕ) (hℓ : 4 ≤ ℓ)
    (Y : Set (Fin ℓ × Fin ℓ))
    (hisoY : (tightTree₁ ℓ hℓ).RestrictIso (tightTree₂ ℓ hℓ) Y)
    [DecidablePred (· ∈ Y)]
    [DecidablePred fun k : Fin (ℓ - 1) ↦
      tightSepEdge ℓ hℓ k ∈ ((tightTree₁ ℓ hℓ).subtree Y).edgeSet]
    [DecidablePred fun k : Fin (ℓ - 1) ↦
      tightSepEdge ℓ hℓ k ∈ ((tightTree₂ ℓ hℓ).subtree Y).edgeSet] :
    Y.toFinset.card ≤
      (Finset.univ.filter fun k : Fin (ℓ - 1) ↦
        tightSepEdge ℓ hℓ k ∈ ((tightTree₁ ℓ hℓ).subtree Y).edgeSet).card +
      (Finset.univ.filter fun k : Fin (ℓ - 1) ↦
        tightSepEdge ℓ hℓ k ∈ ((tightTree₂ ℓ hℓ).subtree Y).edgeSet).card + 1 := by
  classical
  have hn : 2 ≤ ℓ * ℓ := by nlinarith
  let T₁ := tightTree₁ ℓ hℓ
  let T₂ := tightTree₂ ℓ hℓ
  let S₁ : Finset (Fin (ℓ - 1)) :=
    Finset.univ.filter fun k ↦ tightSepEdge ℓ hℓ k ∈ (T₁.subtree Y).edgeSet
  let S₂ : Finset (Fin (ℓ - 1)) :=
    Finset.univ.filter fun k ↦ tightSepEdge ℓ hℓ k ∈ (T₂.subtree Y).edgeSet
  suffices Y.toFinset.card ≤ S₁.card + S₂.card + 1 by convert this
  let img : Finset (Fin (ℓ * ℓ)) := Y.toFinset.image (tightOrd₁ ℓ)
  have himg_card : img.card = Y.toFinset.card :=
    Finset.card_image_of_injective _ (tightOrd₁ ℓ).injective
  let emb : Fin img.card ↪o Fin (ℓ * ℓ) := img.orderEmbOfFin rfl
  let xOf : Fin img.card → Fin ℓ × Fin ℓ := fun r ↦ (tightOrd₁ ℓ).symm (emb r)
  have hxOf_ord : ∀ r : Fin img.card, (tightOrd₁ ℓ (xOf r)).1 = (emb r).1 := by
    intro r; simp [xOf]
  have hxOf_mem : ∀ r : Fin img.card, xOf r ∈ Y := by
    intro r
    have hmem : emb r ∈ img := Finset.orderEmbOfFin_mem img rfl r
    obtain ⟨y, hy, hyEq⟩ := Finset.mem_image.mp hmem
    have : xOf r = y := by simp [xOf, ← hyEq]
    exact this ▸ Set.mem_toFinset.mp hy
  have hxOf_strict : ∀ r₁ r₂ : Fin img.card, r₁ < r₂ →
      (tightOrd₁ ℓ (xOf r₁)).1 < (tightOrd₁ ℓ (xOf r₂)).1 := by
    intro r₁ r₂ hlt
    rw [hxOf_ord, hxOf_ord]
    exact emb.strictMono hlt
  have hxOf_row_mono : ∀ r₁ r₂ : Fin img.card, r₁ ≤ r₂ →
      (xOf r₁).1.1 ≤ (xOf r₂).1.1 := by
    intro r₁ r₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · have hord := hxOf_strict r₁ r₂ hlt
      rw [tightOrd₁_val, tightOrd₁_val] at hord
      by_contra hgt
      push Not at hgt
      have hmul : ((xOf r₂).1.1 + 1) * ℓ ≤ (xOf r₁).1.1 * ℓ :=
        Nat.mul_le_mul_right ℓ (by omega)
      have hj2 : (xOf r₂).2.1 < ℓ := (xOf r₂).2.2
      linarith
  let φ : Fin (img.card - 1) → Fin (ℓ - 1) ⊕ Fin (ℓ - 1) := fun r ↦
    if hlt : (xOf ⟨r.1, by omega⟩).1.1 < (xOf ⟨r.1 + 1, by omega⟩).1.1 then
      Sum.inl ⟨(xOf ⟨r.1, by omega⟩).1.1, by have := (xOf ⟨r.1 + 1, by omega⟩).1.2; omega⟩
    else
      Sum.inr ⟨(xOf ⟨r.1, by omega⟩).2.1, by
        have hord := hxOf_strict ⟨r.1, by omega⟩ ⟨r.1 + 1, by omega⟩
          (Fin.mk_lt_mk.mpr (by omega))
        rw [tightOrd₁_val, tightOrd₁_val] at hord
        have hrow := hxOf_row_mono ⟨r.1, by omega⟩ ⟨r.1 + 1, by omega⟩
          (Fin.mk_le_mk.mpr (by omega))
        have hreq : (xOf ⟨r.1, by omega⟩).1.1 = (xOf ⟨r.1 + 1, by omega⟩).1.1 := by omega
        have hjlt : (xOf ⟨r.1, by omega⟩).2.1 < (xOf ⟨r.1 + 1, by omega⟩).2.1 := by nlinarith
        have := (xOf ⟨r.1 + 1, by omega⟩).2.2
        omega⟩
  have hφ_mem : ∀ r : Fin (img.card - 1),
      φ r ∈ S₁.image Sum.inl ∪ S₂.image Sum.inr := by
    intro r
    have hxrY : xOf ⟨r.1, by omega⟩ ∈ Y := hxOf_mem ⟨r.1, by omega⟩
    have hxr1Y : xOf ⟨r.1 + 1, by omega⟩ ∈ Y := hxOf_mem ⟨r.1 + 1, by omega⟩
    dsimp only [φ]
    split_ifs with hlt
    · refine Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨⟨(xOf ⟨r.1, by omega⟩).1.1, by
          have := (xOf ⟨r.1 + 1, by omega⟩).1.2; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩)
      apply catCutEdge_mem_subtree_edgeSet hn (tightOrd₁ ℓ) _ _ hxrY hxr1Y
      · rw [tightOrd₁_val]
        dsimp only
        have h1 : (xOf ⟨r.1, by omega⟩).1.1 * ℓ + ℓ =
            ((xOf ⟨r.1, by omega⟩).1.1 + 1) * ℓ := by ring
        have hj : (xOf ⟨r.1, by omega⟩).2.1 < ℓ := (xOf ⟨r.1, by omega⟩).2.2
        omega
      · rw [tightOrd₁_val]
        dsimp only
        have h1 : ((xOf ⟨r.1, by omega⟩).1.1 + 1) * ℓ ≤
            (xOf ⟨r.1 + 1, by omega⟩).1.1 * ℓ := Nat.mul_le_mul_right ℓ (by omega)
        have hpos : 1 ≤ ((xOf ⟨r.1, by omega⟩).1.1 + 1) * ℓ := by nlinarith
        omega
    · have hord := hxOf_strict ⟨r.1, by omega⟩ ⟨r.1 + 1, by omega⟩
        (Fin.mk_lt_mk.mpr (by omega))
      rw [tightOrd₁_val, tightOrd₁_val] at hord
      have hrow := hxOf_row_mono ⟨r.1, by omega⟩ ⟨r.1 + 1, by omega⟩
        (Fin.mk_le_mk.mpr (by omega))
      have hreq : (xOf ⟨r.1, by omega⟩).1.1 = (xOf ⟨r.1 + 1, by omega⟩).1.1 := by omega
      have hjlt : (xOf ⟨r.1, by omega⟩).2.1 < (xOf ⟨r.1 + 1, by omega⟩).2.1 := by nlinarith
      refine Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨⟨(xOf ⟨r.1, by omega⟩).2.1, by
          have := (xOf ⟨r.1 + 1, by omega⟩).2.2; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩)
      apply catCutEdge_mem_subtree_edgeSet hn (tightOrd₂ ℓ) _ _ hxrY hxr1Y
      · rw [tightOrd₂_val]
        dsimp only
        have h1 : (xOf ⟨r.1, by omega⟩).2.1 * ℓ + ℓ =
            ((xOf ⟨r.1, by omega⟩).2.1 + 1) * ℓ := by ring
        have hi : (xOf ⟨r.1, by omega⟩).1.1 < ℓ := (xOf ⟨r.1, by omega⟩).1.2
        omega
      · rw [tightOrd₂_val]
        dsimp only
        have h1 : ((xOf ⟨r.1, by omega⟩).2.1 + 1) * ℓ ≤
            (xOf ⟨r.1 + 1, by omega⟩).2.1 * ℓ := Nat.mul_le_mul_right ℓ (by omega)
        have hpos : 1 ≤ ((xOf ⟨r.1, by omega⟩).2.1 + 1) * ℓ := by nlinarith
        omega
  have hφ_ne_of_lt : ∀ r₁ r₂ : Fin (img.card - 1), r₁.1 < r₂.1 → φ r₁ ≠ φ r₂ := by
    intro r₁ r₂ hlt heq
    dsimp only [φ] at heq
    by_cases h1 : (xOf ⟨r₁.1, by omega⟩).1.1 < (xOf ⟨r₁.1 + 1, by omega⟩).1.1
    · by_cases h2 : (xOf ⟨r₂.1, by omega⟩).1.1 < (xOf ⟨r₂.1 + 1, by omega⟩).1.1
      · simp only [h1, h2, ↓reduceDIte] at heq
        have ha_eq_c := congrArg Fin.val (Sum.inl.inj heq)
        dsimp only at ha_eq_c
        have hbc := hxOf_row_mono ⟨r₁.1 + 1, by omega⟩ ⟨r₂.1, by omega⟩
          (Fin.mk_le_mk.mpr (by omega))
        omega
      · simp only [h1, h2, ↓reduceDIte] at heq
        exact Sum.inl_ne_inr heq
    · by_cases h2 : (xOf ⟨r₂.1, by omega⟩).1.1 < (xOf ⟨r₂.1 + 1, by omega⟩).1.1
      · simp only [h1, h2, ↓reduceDIte] at heq
        exact Sum.inr_ne_inl heq
      · simp only [h1, h2, ↓reduceDIte] at heq
        have haj_eq := congrArg Fin.val (Sum.inr.inj heq)
        dsimp only at haj_eq
        let r1a : Fin img.card := ⟨r₁.1, by omega⟩
        let r1b : Fin img.card := ⟨r₁.1 + 1, by omega⟩
        let r2a : Fin img.card := ⟨r₂.1, by omega⟩
        let r2b : Fin img.card := ⟨r₂.1 + 1, by omega⟩
        let a := xOf r1a
        let b := xOf r1b
        let c := xOf r2a
        let d := xOf r2b
        have h1' : ¬ a.1.1 < b.1.1 := h1
        have h2' : ¬ c.1.1 < d.1.1 := h2
        have haj_eq' : a.2.1 = c.2.1 := haj_eq
        have hab_ord : (tightOrd₁ ℓ a).1 < (tightOrd₁ ℓ b).1 :=
          hxOf_strict r1a r1b (Fin.mk_lt_mk.mpr (by omega))
        have hcd_ord : (tightOrd₁ ℓ c).1 < (tightOrd₁ ℓ d).1 :=
          hxOf_strict r2a r2b (Fin.mk_lt_mk.mpr (by omega))
        have hac_ord : (tightOrd₁ ℓ a).1 < (tightOrd₁ ℓ c).1 :=
          hxOf_strict r1a r2a (Fin.mk_lt_mk.mpr hlt)
        have hab_row : a.1.1 ≤ b.1.1 :=
          hxOf_row_mono r1a r1b (Fin.mk_le_mk.mpr (by omega))
        have hcd_row : c.1.1 ≤ d.1.1 :=
          hxOf_row_mono r2a r2b (Fin.mk_le_mk.mpr (by omega))
        have ha_row_eq : a.1.1 = b.1.1 := by omega
        have hc_row_eq : c.1.1 = d.1.1 := by omega
        rw [tightOrd₁_val, tightOrd₁_val] at hab_ord hcd_ord hac_ord
        have hab_col : a.2.1 < b.2.1 := by nlinarith
        have hcd_col : c.2.1 < d.2.1 := by nlinarith
        have hac_row : a.1.1 < c.1.1 := by
          have hle : a.1.1 ≤ c.1.1 := hxOf_row_mono r1a r2a (Fin.mk_le_mk.mpr (by omega))
          by_contra hnot
          have heq_ac : a.1.1 = c.1.1 := by omega
          rw [heq_ac, haj_eq'] at hac_ord
          omega
        have hbc_ord : (tightOrd₁ ℓ b).1 < (tightOrd₁ ℓ c).1 := by
          rw [tightOrd₁_val, tightOrd₁_val]
          have hmul : (b.1.1 + 1) * ℓ ≤ c.1.1 * ℓ := Nat.mul_le_mul_right ℓ (by omega)
          have hbj : b.2.1 < ℓ := b.2.2
          linarith
        have hq₁ : T₁.HasQuartetSplit a b c d :=
          caterpillarPhylo_hasQuartetSplit hn (tightOrd₁ ℓ)
            (by rw [tightOrd₁_val, tightOrd₁_val]; exact hab_ord) hbc_ord
            (by rw [tightOrd₁_val, tightOrd₁_val]; exact hcd_ord)
        have hac₂ : (tightOrd₂ ℓ a).1 < (tightOrd₂ ℓ c).1 := by
          rw [tightOrd₂_val, tightOrd₂_val, haj_eq']; omega
        have hcb₂ : (tightOrd₂ ℓ c).1 < (tightOrd₂ ℓ b).1 := by
          rw [tightOrd₂_val, tightOrd₂_val]
          have hmul : (c.2.1 + 1) * ℓ ≤ b.2.1 * ℓ := Nat.mul_le_mul_right ℓ (by omega)
          have hci : c.1.1 < ℓ := c.1.2
          linarith
        have hcd₂ : (tightOrd₂ ℓ c).1 < (tightOrd₂ ℓ d).1 := by
          rw [tightOrd₂_val, tightOrd₂_val]
          have hmul : (c.2.1 + 1) * ℓ ≤ d.2.1 * ℓ := Nat.mul_le_mul_right ℓ (by omega)
          have hci : c.1.1 < ℓ := c.1.2
          linarith
        have hbd_ne : b ≠ d := fun h ↦ by
          have : b.1.1 = d.1.1 := congrArg (fun z : Fin ℓ × Fin ℓ ↦ z.1.1) h
          omega
        have hq₂ : T₂.HasQuartetSplit a c b d := by
          rcases lt_or_gt_of_ne (fun hv ↦ hbd_ne ((tightOrd₂ ℓ).injective (Fin.ext hv))) with
            hbd₂ | hdb₂
          · exact caterpillarPhylo_hasQuartetSplit hn (tightOrd₂ ℓ) hac₂ hcb₂ hbd₂
          · exact (caterpillarPhylo_hasQuartetSplit hn (tightOrd₂ ℓ) hac₂ hcd₂ hdb₂).symm_right
        have haY : a ∈ Y := hxOf_mem r1a
        have hbY : b ∈ Y := hxOf_mem r1b
        have hcY : c ∈ Y := hxOf_mem r2a
        have hdY : d ∈ Y := hxOf_mem r2b
        have hno_incomp : ∀ Q ⊆ Y, ¬ IsIncompatibleQuartet T₁ T₂ Q :=
          (restrictIso_iff_no_incompatible_quartets T₁ T₂ ⟨a, haY⟩).mp hisoY
        have hsubY : ({a, b, c, d} : Set (Fin ℓ × Fin ℓ)) ⊆ Y := by
          intro x hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
        obtain ⟨hab', hac', had', hbc', hbd', hcd', -⟩ := (T₁.hasQuartetSplit_iff).mp hq₁
        have hcard4 : ({a, b, c, d} : Set (Fin ℓ × Fin ℓ)).ncard = 4 :=
          ncard_eq_four_iff.mpr ⟨a, b, c, d, hab', hac', had', hbc', hbd', hcd', rfl⟩
        have hisoQ : T₁.RestrictIso T₂ {a, b, c, d} := by
          by_contra hnot
          exact hno_incomp {a, b, c, d} hsubY (isIncompatibleQuartet_iff.mpr ⟨hcard4, hnot⟩)
        have hq₂' : T₂.HasQuartetSplit a b c d :=
          ((T₁.restrictIso_quartet_iff T₂ hab' hac' had' hbc' hbd' hcd').mp hisoQ).1.mp hq₁
        exact (T₂.not_hasQuartetSplit_swap hq₂').1 hq₂
  have hφ_inj : Function.Injective φ := by
    intro r₁ r₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hφ_ne_of_lt r₁ r₂ hlt heq
    · exact hφ_ne_of_lt r₂ r₁ hgt heq.symm
  have hcard_le : (Finset.univ : Finset (Fin (img.card - 1))).card ≤
      (S₁.image Sum.inl ∪ S₂.image Sum.inr).card :=
    Finset.card_le_card_of_injOn φ (fun r _ ↦ hφ_mem r) (fun r₁ _ r₂ _ h ↦ hφ_inj h)
  have hunion_le : (S₁.image Sum.inl ∪ S₂.image Sum.inr).card ≤ S₁.card + S₂.card := by
    calc
      (S₁.image Sum.inl ∪ S₂.image Sum.inr).card
        ≤ (S₁.image Sum.inl).card + (S₂.image Sum.inr).card := Finset.card_union_le _ _
      _ = S₁.card + S₂.card := by
          rw [Finset.card_image_of_injective _ Sum.inl_injective,
            Finset.card_image_of_injective _ Sum.inr_injective]
  simp only [Finset.card_univ, Fintype.card_fin] at hcard_le
  omega

/-- Quantitative lower bound of **Lemma 5.2** (`lem:integral-solution`, `main.tex:518-697`):
for every `ℓ ≥ 4`, any agreement forest `F` of `tightPair ℓ hℓ` has at least `ℓ ^ 2 - 2 * ℓ + 2`
components. -/
theorem tightPair_agreementForest_card_ge (ℓ : ℕ) (hℓ : 4 ≤ ℓ)
    (F : Finpartition (Set.univ : Set (Fin ℓ × Fin ℓ)))
    (hF : IsAgreementForest (tightPair ℓ hℓ) F) :
    ℓ ^ 2 - 2 * ℓ + 2 ≤ F.parts.card := by
  classical
  let T₁ := tightTree₁ ℓ hℓ
  let T₂ := tightTree₂ ℓ hℓ
  let S₁ : Set (Fin ℓ × Fin ℓ) → Finset (Fin (ℓ - 1)) := fun Y ↦
    Finset.univ.filter fun k ↦ tightSepEdge ℓ hℓ k ∈ (T₁.subtree Y).edgeSet
  let S₂ : Set (Fin ℓ × Fin ℓ) → Finset (Fin (ℓ - 1)) := fun Y ↦
    Finset.univ.filter fun k ↦ tightSepEdge ℓ hℓ k ∈ (T₂.subtree Y).edgeSet
  have hsep_hi : ∀ k : Fin (ℓ - 1), ((k.1 + 1) * ℓ - 1) + 1 < ℓ * ℓ := by
    intro k
    have hk : k.1 + 1 ≤ ℓ - 1 := by omega
    have h1 : (k.1 + 1) * ℓ ≤ (ℓ - 1) * ℓ := Nat.mul_le_mul_right ℓ hk
    have h2 : (ℓ - 1) * ℓ + ℓ = ℓ * ℓ := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (by nlinarith)]
    have hpos : 1 ≤ (k.1 + 1) * ℓ := by nlinarith
    omega
  have hdisj₁ : (F.parts : Set (Set (Fin ℓ × Fin ℓ))).PairwiseDisjoint S₁ := by
    intro Y hY Y' hY' hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have he1 : tightSepEdge ℓ hℓ k ∈ (T₁.subtree Y).edgeSet := (Finset.mem_filter.mp hk1).2
    have he2 : tightSepEdge ℓ hℓ k ∈ (T₁.subtree Y').edgeSet := (Finset.mem_filter.mp hk2).2
    have hdisj_verts : Disjoint (T₁.subtree Y).verts (T₁.subtree Y').verts :=
      (isAgreementForest_iff.mp hF).2 0 Y hY Y' hY' hne
    have hvert1 : (⟨2 * ((k.1 + 1) * ℓ - 1) - 1, by
        have := hsep_hi k; omega⟩ : Fin (2 * (ℓ * ℓ) - 2)) ∈ (T₁.subtree Y).verts :=
      (T₁.subtree Y).edge_vert he1
    have hvert2 : (⟨2 * ((k.1 + 1) * ℓ - 1) - 1, by
        have := hsep_hi k; omega⟩ : Fin (2 * (ℓ * ℓ) - 2)) ∈ (T₁.subtree Y').verts :=
      (T₁.subtree Y').edge_vert he2
    exact Set.disjoint_left.mp hdisj_verts hvert1 hvert2
  have hdisj₂ : (F.parts : Set (Set (Fin ℓ × Fin ℓ))).PairwiseDisjoint S₂ := by
    intro Y hY Y' hY' hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have he1 : tightSepEdge ℓ hℓ k ∈ (T₂.subtree Y).edgeSet := (Finset.mem_filter.mp hk1).2
    have he2 : tightSepEdge ℓ hℓ k ∈ (T₂.subtree Y').edgeSet := (Finset.mem_filter.mp hk2).2
    have hdisj_verts : Disjoint (T₂.subtree Y).verts (T₂.subtree Y').verts :=
      (isAgreementForest_iff.mp hF).2 1 Y hY Y' hY' hne
    have hvert1 : (⟨2 * ((k.1 + 1) * ℓ - 1) - 1, by
        have := hsep_hi k; omega⟩ : Fin (2 * (ℓ * ℓ) - 2)) ∈ (T₂.subtree Y).verts :=
      (T₂.subtree Y).edge_vert he1
    have hvert2 : (⟨2 * ((k.1 + 1) * ℓ - 1) - 1, by
        have := hsep_hi k; omega⟩ : Fin (2 * (ℓ * ℓ) - 2)) ∈ (T₂.subtree Y').verts :=
      (T₂.subtree Y').edge_vert he2
    exact Set.disjoint_left.mp hdisj_verts hvert1 hvert2
  have hsumS₁ : ∑ Y ∈ F.parts, (S₁ Y).card ≤ ℓ - 1 := by
    rw [← Finset.card_biUnion hdisj₁]
    exact (Finset.card_le_univ _).trans (by simp)
  have hsumS₂ : ∑ Y ∈ F.parts, (S₂ Y).card ≤ ℓ - 1 := by
    rw [← Finset.card_biUnion hdisj₂]
    exact (Finset.card_le_univ _).trans (by simp)
  have hcomp_bound : ∀ Y ∈ F.parts, Y.toFinset.card ≤ (S₁ Y).card + (S₂ Y).card + 1 := by
    intro Y hY
    have hisoY : T₁.RestrictIso T₂ Y := (isAgreementForest_iff.mp hF).1 0 1 Y hY
    convert tightPair_comp_card_le ℓ hℓ Y hisoY
  have hsum_parts : ∑ Y ∈ F.parts, Y.toFinset.card = ℓ * ℓ := by
    have hdisj_sets :
        (F.parts : Set (Set (Fin ℓ × Fin ℓ))).PairwiseDisjoint (fun Y ↦ Y.toFinset) := by
      intro Y hY Y' hY' hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact Set.disjoint_left.mp (F.supIndep.pairwiseDisjoint hY hY' hne)
        (Set.mem_toFinset.mp hx1) (Set.mem_toFinset.mp hx2)
    rw [← Finset.card_biUnion hdisj_sets]
    have huniv_eq : F.parts.biUnion (fun Y ↦ Y.toFinset) = Finset.univ := by
      ext x
      simp only [Finset.mem_biUnion, Set.mem_toFinset, Finset.mem_univ, iff_true]
      exact finpartition_exists_mem F x
    rw [huniv_eq, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have htotal : ℓ * ℓ ≤ (∑ Y ∈ F.parts, (S₁ Y).card) + (∑ Y ∈ F.parts, (S₂ Y).card) +
      F.parts.card := by
    calc
      ℓ * ℓ = ∑ Y ∈ F.parts, Y.toFinset.card := hsum_parts.symm
      _ ≤ ∑ Y ∈ F.parts, ((S₁ Y).card + (S₂ Y).card + 1) := Finset.sum_le_sum hcomp_bound
      _ = (∑ Y ∈ F.parts, (S₁ Y).card) + (∑ Y ∈ F.parts, (S₂ Y).card) + F.parts.card := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have hsq : ℓ ^ 2 = ℓ * ℓ := sq ℓ
  have h2l : 2 * ℓ ≤ ℓ ^ 2 := by nlinarith
  omega

/-- **Lemma 5.2** (`lem:integral-solution`, `main.tex:518-523`):
there exists an infinite family of pairs of binary phylogenetic trees (indexed by `ℓ ≥ 4`, with
`n = ℓ²` leaves) such that every agreement forest `F` of the `ℓ`-th pair has at least
`n - 2 * ℓ + 2 = n - o(n)` components (equivalently, `(n - |F|) / n → 0`). -/
theorem exists_tight_tree_pair_family :
    ∀ ℓ : ℕ, (hℓ : 4 ≤ ℓ) →
      (Nat.card (Fin ℓ × Fin ℓ) = ℓ ^ 2) ∧
      (∀ F : Finpartition (Set.univ : Set (Fin ℓ × Fin ℓ)),
        IsAgreementForest (tightPair ℓ hℓ) F → ℓ ^ 2 - 2 * ℓ + 2 ≤ F.parts.card) ∧
      (∀ ε : ℝ, 0 < ε → ∃ (L : ℕ) (_ : 4 ≤ L), ∀ m : ℕ, (hm : L ≤ m) →
        ∀ F : Finpartition (Set.univ : Set (Fin m × Fin m)),
          IsAgreementForest (tightPair m (by omega)) F →
          (1 - ε) * (m ^ 2 : ℝ) ≤ (F.parts.card : ℝ)) := by
  intro ℓ hℓ
  refine ⟨by rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, sq],
    fun F hF ↦ tightPair_agreementForest_card_ge ℓ hℓ F hF, ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  refine ⟨max 4 N, le_max_left 4 N, fun m hm F hF ↦ ?_⟩
  have hm4 : 4 ≤ m := (le_max_left 4 N).trans hm
  have hmN : N ≤ m := (le_max_right 4 N).trans hm
  have hcard := tightPair_agreementForest_card_ge m hm4 F hF
  have hcard_r : (m : ℝ) ^ 2 - 2 * (m : ℝ) + 2 ≤ (F.parts.card : ℝ) := by
    have hsub : 2 * m ≤ m ^ 2 := by nlinarith
    have hcast : ((m ^ 2 - 2 * m + 2 : ℕ) : ℝ) ≤ (F.parts.card : ℝ) := by exact_mod_cast hcard
    rw [Nat.cast_add, Nat.cast_sub hsub] at hcast
    push_cast at hcast
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have h2m : 2 * (m : ℝ) ≤ ε * (m : ℝ) ^ 2 := by
    have hlt : 2 / ε < (m : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hmN)
    have h1 : 2 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hlt
    nlinarith
  nlinarith

/-- Quantitative integrality-gap lower bound for `tightPair ℓ hℓ`:
`4 * (1 - 1 / ℓ) ^ 2 ≤ integralityGap (tightPair ℓ hℓ) 0`. -/
theorem integralityGap_tightPair_ge (ℓ : ℕ) (hℓ : 4 ≤ ℓ) :
    4 * (1 - 1 / (ℓ : ℝ)) ^ 2 ≤ integralityGap (tightPair ℓ hℓ) 0 := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  obtain ⟨EOpt, hEOpt⟩ := exists_ilpOptimal (tightPair ℓ hℓ) 0
  have hEOpt_sub : EOpt ⊆ (tightPair ℓ hℓ 0).edges :=
    (isILPFeasible_iff.mp (isILPOptimal_iff.mp hEOpt).1).1
  have ⟨hFmaf, hEcard⟩ := (ilp_optimal_iff_maf (tightPair ℓ hℓ) 0 hEOpt_sub).mp hEOpt
  have hFaf : IsAgreementForest (tightPair ℓ hℓ)
      ((tightPair ℓ hℓ 0).partitionOfEdges EOpt) :=
    (isMaxAgreementForest_iff.mp hFmaf).1
  have hFge := tightPair_agreementForest_card_ge ℓ hℓ _ hFaf
  have hilp_ge : ((ℓ : ℝ) - 1) ^ 2 ≤ ilpOptVal (tightPair ℓ hℓ) 0 := by
    rw [ilpOptVal_eq_of_isILPOptimal (tightPair ℓ hℓ) 0 hEOpt]
    have hE_ge_nat : ℓ ^ 2 - 2 * ℓ + 1 ≤ EOpt.card := by omega
    have hsub : 2 * ℓ ≤ ℓ ^ 2 := by nlinarith
    have hcast : ((ℓ ^ 2 - 2 * ℓ + 1 : ℕ) : ℝ) ≤ (EOpt.card : ℝ) := by exact_mod_cast hE_ge_nat
    rw [Nat.cast_add, Nat.cast_sub hsub] at hcast
    push_cast at hcast
    nlinarith
  have hlp_le : lpOptVal (tightPair ℓ hℓ) 0 ≤ (ℓ : ℝ) ^ 2 / 4 := by
    have h := lpOptVal_le_card_div_four (tightPair ℓ hℓ) 0
    have hcard : Nat.card (Fin ℓ × Fin ℓ) = ℓ ^ 2 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, sq]
    rw [hcard] at h
    exact_mod_cast h
  have hlp_pos : 0 < lpOptVal (tightPair ℓ hℓ) 0 := by
    have h4 := ilpOptVal_le_four_mul_lpOptVal (tightPair ℓ hℓ) 0
    have hpos_ilp : (0 : ℝ) < ((ℓ : ℝ) - 1) ^ 2 := by
      have : (4 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
      nlinarith
    linarith
  rw [integralityGap_eq_div, le_div_iff₀ hlp_pos]
  have hfrac : 4 * (1 - 1 / (ℓ : ℝ)) ^ 2 * ((ℓ : ℝ) ^ 2 / 4) = ((ℓ : ℝ) - 1) ^ 2 := by
    field_simp
  have hnn : 0 ≤ 4 * (1 - 1 / (ℓ : ℝ)) ^ 2 := by positivity
  calc
    4 * (1 - 1 / (ℓ : ℝ)) ^ 2 * lpOptVal (tightPair ℓ hℓ) 0
      ≤ 4 * (1 - 1 / (ℓ : ℝ)) ^ 2 * ((ℓ : ℝ) ^ 2 / 4) :=
        mul_le_mul_of_nonneg_left hlp_le hnn
    _ = ((ℓ : ℝ) - 1) ^ 2 := hfrac
    _ ≤ ilpOptVal (tightPair ℓ hℓ) 0 := hilp_ge

/-- The integrality gap of `tightPair (ℓ + 4)` converges to `4` as `ℓ → ∞`. -/
theorem tendsto_integralityGap_tightPair :
    Tendsto (fun ℓ : ℕ ↦ integralityGap (tightPair (ℓ + 4) (by omega)) 0) atTop (𝓝 4) := by
  have hlow : Tendsto (fun ℓ : ℕ ↦ 4 * (1 - 1 / ((ℓ + 4 : ℕ) : ℝ)) ^ 2) atTop (𝓝 4) := by
    have hnat : Tendsto (fun ℓ : ℕ ↦ ((ℓ + 4 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 4)
    have hinv : Tendsto (fun ℓ : ℕ ↦ 1 / ((ℓ + 4 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hnat
    have hsub : Tendsto (fun ℓ : ℕ ↦ 1 - 1 / ((ℓ + 4 : ℕ) : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hinv
    have hsq : Tendsto (fun ℓ : ℕ ↦ (1 - 1 / ((ℓ + 4 : ℕ) : ℝ)) ^ 2) atTop (𝓝 ((1 - 0) ^ 2)) :=
      hsub.pow 2
    have hmul : Tendsto (fun ℓ : ℕ ↦ 4 * (1 - 1 / ((ℓ + 4 : ℕ) : ℝ)) ^ 2)
        atTop (𝓝 (4 * (1 - 0) ^ 2)) :=
      tendsto_const_nhds.mul hsq
    simpa only [sub_zero, one_pow, mul_one] using hmul
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds ?_ ?_
  · intro ℓ
    exact integralityGap_tightPair_ge (ℓ + 4) (by omega)
  · intro ℓ
    dsimp only
    have hlp_pos : 0 < lpOptVal (tightPair (ℓ + 4) (by omega)) 0 := by
      have hge := integralityGap_tightPair_ge (ℓ + 4) (by omega)
      by_contra hle
      push Not at hle
      have hnn := lpOptVal_nonneg (tightPair (ℓ + 4) (by omega)) 0
      have hzero : lpOptVal (tightPair (ℓ + 4) (by omega)) 0 = 0 := le_antisymm hle hnn
      rw [integralityGap_eq_div, hzero, div_zero] at hge
      have hpos : (0 : ℝ) < 4 * (1 - 1 / ((ℓ + 4 : ℕ) : ℝ)) ^ 2 := by
        have h1 : (4 : ℝ) ≤ ((ℓ + 4 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ ℓ + 4 by omega)
        have h2 : 1 / ((ℓ + 4 : ℕ) : ℝ) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        nlinarith
      linarith
    rw [integralityGap_eq_div, div_le_iff₀ hlp_pos]
    exact ilpOptVal_le_four_mul_lpOptVal (tightPair (ℓ + 4) (by omega)) 0

/-- **Theorem 5.3** (`thm:integrality-gap`, `main.tex:703-707`):
the integrality gap of ILP (1) is at least `4 - o(1)` even when `|𝒯| = 2`: for every `ε > 0`,
there exists a two-tree instance (`ℓ ≥ 4`) whose integrality gap exceeds `4 - ε`. -/
theorem integrality_gap_tight :
    ∀ ε : ℝ, 0 < ε →
      ∃ (ℓ : ℕ) (hℓ : 4 ≤ ℓ), 4 - ε < integralityGap (tightPair ℓ hℓ) 0 := by
  intro ε hε
  have hev := (tendsto_order.mp tendsto_integralityGap_tightPair).1 (4 - ε) (by linarith)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  exact ⟨N + 4, by omega, hN N le_rfl⟩

/-! ### 3. Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Non-degenerate witness on 4 leaves (`Fin 4`) showing two non-isomorphic binary phylogenetic
trees with a genuine incompatible quartet, a nontrivial optimal ILP solution, and a strictly
positive fractional LP optimum. -/
theorem nonvacuity_four_leaf_pair :
    ∃ (T : Fin 2 → BinaryPhyloTree (Fin 4)),
      ¬ (T 0).IsIso (T 1) ∧
      (Set.univ : Set (Fin 4)) ∈ incompatibleQuartets T 0 ∧
      ∃ EOpt : Finset (Sym2 (T 0).V), IsILPOptimal T 0 EOpt ∧ 1 ≤ EOpt.card ∧
      ∃ xOpt : Sym2 (T 0).V → ℝ, IsLPOptimal T 0 xOpt ∧ 0 < lpObj (T 0) xOpt := by
  let T₀ : BinaryPhyloTree (Fin 4) := caterpillarPhylo 4 (by omega) (Equiv.refl (Fin 4))
  let T₁ : BinaryPhyloTree (Fin 4) := caterpillarPhylo 4 (by omega) (Equiv.swap (1 : Fin 4) 2)
  let T : Fin 2 → BinaryPhyloTree (Fin 4) := ![T₀, T₁]
  have hq0 : T₀.HasQuartetSplit 0 1 2 3 :=
    caterpillarPhylo_hasQuartetSplit (by omega) (Equiv.refl (Fin 4))
      (by decide) (by decide) (by decide)
  have hq1 : T₁.HasQuartetSplit 0 2 1 3 :=
    caterpillarPhylo_hasQuartetSplit (by omega) (Equiv.swap (1 : Fin 4) 2)
      (by decide) (by decide) (by decide)
  have huniv_eq : (Set.univ : Set (Fin 4)) = {0, 1, 2, 3} := by
    ext x; fin_cases x <;> simp
  have hnot_iso : ¬ T₀.IsIso T₁ := by
    intro hiso
    have hrest : T₀.RestrictIso T₁ {0, 1, 2, 3} := by
      rw [← huniv_eq]
      exact (T₀.restrictIso_univ_iff T₁).mpr hiso
    have hq1' : T₁.HasQuartetSplit 0 1 2 3 :=
      ((T₀.restrictIso_quartet_iff T₁ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).mp hrest).1.mp hq0
    exact (T₁.not_hasQuartetSplit_swap hq1').1 hq1
  have hincomp : (Set.univ : Set (Fin 4)) ∈ incompatibleQuartets T 0 := by
    rw [mem_incompatibleQuartets_iff]
    refine ⟨1, isIncompatibleQuartet_iff.mpr ⟨?_, ?_⟩⟩
    · rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    · intro hrest
      exact hnot_iso ((T₀.restrictIso_univ_iff T₁).mp hrest)
  obtain ⟨EOpt, hEOpt⟩ := exists_ilpOptimal T 0
  have hEcard : 1 ≤ EOpt.card := by
    obtain ⟨e, heE, -⟩ := (isILPFeasible_iff.mp (isILPOptimal_iff.mp hEOpt).1).2 _ hincomp
    exact Finset.card_pos.mpr ⟨e, heE⟩
  obtain ⟨xOpt, hxOpt⟩ := exists_lpOptimal T 0
  have hxpos : 0 < lpObj (T 0) xOpt := by
    have h4 := ilpOptVal_le_four_mul_lpOptVal T 0
    rw [ilpOptVal_eq_of_isILPOptimal T 0 hEOpt, lpOptVal_eq_of_isLPOptimal T 0 hxOpt] at h4
    have h1 : (1 : ℝ) ≤ (EOpt.card : ℝ) := by exact_mod_cast hEcard
    linarith
  exact ⟨T, hnot_iso, hincomp, EOpt, hEOpt, hEcard, xOpt, hxOpt, hxpos⟩

end

end Papers.arxiv_2409_08440
