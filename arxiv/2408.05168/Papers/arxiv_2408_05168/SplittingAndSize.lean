module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Eslava, Sergio I. López, Marco L.
   Ortiz, "A degree-biased cutting process for random recursive trees", arXiv:2408.05168,
   https://arxiv.org/abs/2408.05168. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2408_05168.Defs

import PaperLib.Combinatorics.LabeledTree.ChildDegree
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Splitting Property and Cut-Size Distribution

Exact combinatorial and probabilistic identities for a single degree-biased cut on random
recursive trees from Laura Eslava, Sergio I. López, and Marco L. Ortiz, *A degree-biased cutting
process for random recursive trees*, `arXiv:2408.05168v2` (`arXiv:2408.05168`), Sections 1.1
and 3:

1. Pointed increasing-tree decomposition equivalence `pointedIncreasingTreeEquiv` between pointed
   pairs `(t, v₁)` on `[n]` with non-root `v₁` of sector size `m` and triples `(L, t', t'')` with
   `L ⊆ [n]` of size `m + 1`, `t' ∈ I_m`, and `t'' ∈ I_{n - m}`, together with exact lower-endpoint
   fiber counts in `OneCutSpace n`.
2. Joint distribution of the canonically relabeled excised and remaining subtrees
   $(\Phi(T_n^{(v_1)}), \Phi(T_n^{\mathrm{root}}))$ under `oneCutMeasure n`.
3. Expected root child degree $\mathbf{E}[\deg_{T_k}(1)] = H_{k - 1}$, the splitting property of
   $\Phi(T_n^{\mathrm{root}})$ given $|T_n^{\mathrm{root}}| = \ell$, and the cut-size law of
   $|T_n^{(v_1)}|$.

## Main declarations

- Pointed increasing-tree bijection: `cutSubtreeFinsetOfVertex`, `vertexSubtreeRelabeled`,
  `vertexComplRelabeled`, `pointedIncreasingTreeEquiv`, `ncard_oneCutSpace_pointedTriple`.
- Single-cut joint law: `oneCutSubtreeSize`, `oneCutRootSize`, `oneCutSubtreeRelabeledOpt`,
  `oneCutRootRelabeledOpt`, `oneCutMeasure_relabeled_cut_and_root`,
  `oneCutMeasure_relabeled_cut_full`.
- Splitting and cut size: `expected_root_childDeg_eq_harmonic`, `oneCutMeasure_relabeled_root_eq`,
  `oneCutMeasure_rootSize_pos`, `oneCutRootRelabeledMap`,
  `cond_oneCutMeasure_relabeled_root_eq`, `map_cond_oneCutMeasure_root_eq_rrtMeasure`,
  `oneCutMeasure_cutSubtreeSize_eq`, `sum_oneCutMeasure_cutSubtreeSize_Icc`.

## Source correspondence

- `\label{lem: joint}`, `\label{eq: joint}`, `\label{eq: Ts=0}` in
  `Arxive2.tex`: `pointedIncreasingTreeEquiv`,
  `oneCutMeasure_relabeled_cut_and_root`, `oneCutMeasure_relabeled_cut_full`.
- `\label{eq: Hk}` in `Arxive2.tex`:
  `expected_root_childDeg_eq_harmonic`.
- `\label{prop: split}` in `Arxive2.tex`:
  `oneCutMeasure_relabeled_root_eq`, `oneCutMeasure_rootSize_pos`,
  `cond_oneCutMeasure_relabeled_root_eq`, `map_cond_oneCutMeasure_root_eq_rrtMeasure`.
- `\label{prop: size}`, `\label{eq: size}` in `Arxive2.tex`:
  `oneCutMeasure_cutSubtreeSize_eq`, `sum_oneCutMeasure_cutSubtreeSize_Icc`.
-/

public section

namespace Papers.arxiv_2408_05168

open Asymptotics Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal Nat Topology

/-! ### 1. Pointed Increasing-Tree Glueing Bijection -/

/-- Finite descendant sector $V(t^{(v)})$ of a vertex `v` in an increasing tree `t`. -/
noncomputable def cutSubtreeFinsetOfVertex {V : Type*} [Fintype V] [LinearOrder V]
    (t : SimpleGraph.IncreasingTree V) (v : V) : Finset V := by
  classical
  let _inst : Nonempty V := t.2.nonempty
  exact (t.2.isTree.sector (SimpleGraph.minVertex V) v).toFinset

@[simp] lemma mem_cutSubtreeFinsetOfVertex {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    (t : SimpleGraph.IncreasingTree V) (v x : V) :
    x ∈ cutSubtreeFinsetOfVertex t v ↔ x ∈ t.2.isTree.sector (SimpleGraph.minVertex V) v := by
  classical simp [cutSubtreeFinsetOfVertex]

@[simp] lemma coe_cutSubtreeFinsetOfVertex {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    (t : SimpleGraph.IncreasingTree V) (v : V) :
    (cutSubtreeFinsetOfVertex t v : Set V) = t.2.isTree.sector (SimpleGraph.minVertex V) v := by
  ext x; simp

lemma cutSubtreeFinset_eq_ofVertex {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    (t : SimpleGraph.IncreasingTree V) (e : Sym2 V) :
    cutSubtreeFinset t e = cutSubtreeFinsetOfVertex t (cutLowerVertex e) := by
  ext x; simp [cutSubtreeSet_def]

@[simp] lemma card_cutSubtreeFinsetOfVertex_cutLowerVertex {V : Type*} [Fintype V] [LinearOrder V]
    [Nonempty V] (t : SimpleGraph.IncreasingTree V) (e : Sym2 V) :
    (cutSubtreeFinsetOfVertex t (cutLowerVertex e)).card = cutSubtreeSize t e := by
  rw [← cutSubtreeFinset_eq_ofVertex, card_cutSubtreeFinset]

private lemma treeParent_eq_rootParent {V : Type*} {G : SimpleGraph V} (hT : G.IsTree) {o v : V}
    (hv : v ≠ o) : hT.treeParent o v = hT.rootParent o v := by
  have hdist : G.dist o v = G.dist o (hT.rootParent o v) + 1 := by
    rw [dist_comm (u := o) (v := v), dist_comm (u := o) (v := hT.rootParent o v),
      hT.dist_rootParent_add_one hv]
  exact (hT.treeParent_eq_iff hv).mpr
    (hT.isChild_iff_adj_and_dist_eq.mpr ⟨(hT.adj_rootParent_of_ne hv).symm, hdist⟩)

private lemma mem_sector_iff_eq_or_rootParent {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {o u v : V} (hv : v ≠ o) :
    v ∈ hT.sector o u ↔ u = v ∨ hT.rootParent o v ∈ hT.sector o u := by
  rw [hT.mem_sector_iff, hT.isAncestor_iff_eq_or_isAncestor_treeParent hv,
    treeParent_eq_rootParent hT hv, hT.mem_sector_iff]

/-- Canonically relabeled descendant subtree $\Phi(t^{(v)}) \in I_m$ when
`(cutSubtreeFinsetOfVertex t v).card = m`. -/
noncomputable def vertexSubtreeRelabeled {n m : ℕ} (t : RecursiveTree n) (v : Set.Icc 1 n)
    (hm : (cutSubtreeFinsetOfVertex t v).card = m) : RecursiveTree m := by
  let _inst : Nonempty (Set.Icc 1 n) := t.2.nonempty
  let S := t.2.isTree.sector (SimpleGraph.minVertex (Set.Icc 1 n)) v
  let _instS : Fintype S := Fintype.ofFinite S
  have hcard : Fintype.card S = m :=
    ((Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦
      (mem_cutSubtreeFinsetOfVertex t v _).symm)).trans
      (Fintype.card_coe (cutSubtreeFinsetOfVertex t v))).trans hm
  exact relabelToIccOfCardEq hcard (t.induceSector v)

/-- Canonically relabeled complement subtree $\Phi(t \setminus t^{(v)}) \in I_{n - m}$ for non-root
`v` when `(cutSubtreeFinsetOfVertex t v).card = m`. -/
noncomputable def vertexComplRelabeled {n m : ℕ} (hn : 1 ≤ n) (t : RecursiveTree n)
    (v : Set.Icc 1 n) (hv : v ≠ rootVertex n hn)
    (hm : (cutSubtreeFinsetOfVertex t v).card = m) : RecursiveTree (n - m) := by
  let _inst : Nonempty (Set.Icc 1 n) := nonempty_vertexSet hn
  have hv' : v ≠ SimpleGraph.minVertex (Set.Icc 1 n) := by rwa [minVertex_vertexSet_eq_rootVertex]
  let Sc := (t.2.isTree.sector (SimpleGraph.minVertex (Set.Icc 1 n)) v)ᶜ
  let _instSc : Fintype Sc := Fintype.ofFinite Sc
  let W : Finset (Set.Icc 1 n) := Finset.univ \ cutSubtreeFinsetOfVertex t v
  have hW : ∀ x, x ∈ W ↔ x ∈ Sc := fun x ↦ by simp [W, Sc]
  have hcard : Fintype.card Sc = n - m := by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight hW).symm, Fintype.card_coe,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, card_vertexSet, hm]
  exact relabelToIccOfCardEq hcard (t.induceComplSector hv')

/-- Child degree of `v` in `t` equals the root child degree of `vertexSubtreeRelabeled t v hm`. -/
theorem childDeg_root_vertexSubtreeRelabeled {n m : ℕ} (hm1 : 1 ≤ m) (t : RecursiveTree n)
    (v : Set.Icc 1 n) (hm : (cutSubtreeFinsetOfVertex t v).card = m) :
    SimpleGraph.childDeg (vertexSubtreeRelabeled t v hm).1 (rootVertex m hm1) =
      SimpleGraph.childDeg t.1 v := by
  let _inst : Nonempty (Set.Icc 1 n) := t.2.nonempty
  let S := t.2.isTree.sector (SimpleGraph.minVertex (Set.Icc 1 n)) v
  let _instS : Fintype S := Fintype.ofFinite S
  let _instNeS : Nonempty S := t.2.isTree.nonempty_sector _ v
  have hminS : SimpleGraph.minVertex S = ⟨v, t.2.isTree.self_mem_sector _ v⟩ :=
    (SimpleGraph.eq_minVertex_of_forall_le fun w : S ↦ t.le_of_mem_sector w.2).symm
  rw [vertexSubtreeRelabeled, childDeg_root_relabelToIccOfCardEq, hminS,
    SimpleGraph.childDeg_def, SimpleGraph.childDeg_def]
  have himg : {w : Set.Icc 1 n | t.1.Adj v w ∧ v < w} =
      Subtype.val '' {u : S | (t.induceSector v).1.Adj ⟨v, t.2.isTree.self_mem_sector _ v⟩ u ∧
        (⟨v, t.2.isTree.self_mem_sector _ v⟩ : S) < u} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_image, SimpleGraph.IncreasingTree.induceSector_val,
      SimpleGraph.induce_adj]
    constructor
    · rintro ⟨hadj, hlt⟩
      have hwS : w ∈ S := ((t.2.isChild_iff_adj_and_lt t.2.isTree SimpleGraph.minVertex_le v w).mpr
        ⟨hadj, hlt⟩).isAncestor
      exact ⟨⟨w, hwS⟩, ⟨hadj, hlt⟩, rfl⟩
    · rintro ⟨⟨u, huS⟩, ⟨hadj, hlt⟩, rfl⟩
      exact ⟨hadj, hlt⟩
  rw [himg, Set.ncard_image_of_injective _ Subtype.val_injective]

section GlueHelpers

private noncomputable def lposOf {n m : ℕ} (hm : 1 ≤ m)
    (L : {S : Finset (Set.Icc 1 n) // S.card = m + 1}) : Finset (Set.Icc 1 n) :=
  L.1.erase (L.1.min' (Finset.card_pos.mp (by rw [L.2]; omega)))

private lemma card_lposOf {n m : ℕ} (hm : 1 ≤ m)
    (L : {S : Finset (Set.Icc 1 n) // S.card = m + 1}) : (lposOf hm L).card = m := by
  have hne : L.1.Nonempty := Finset.card_pos.mp (by rw [L.2]; omega)
  rw [lposOf, Finset.card_erase_of_mem (Finset.min'_mem L.1 hne), L.2]; omega

private noncomputable def v0Of {n m : ℕ} (hm : 1 ≤ m)
    (L : {S : Finset (Set.Icc 1 n) // S.card = m + 1}) : Set.Icc 1 n :=
  L.1.min' (Finset.card_pos.mp (by rw [L.2]; omega))

private noncomputable def v1Of {n m : ℕ} (hm : 1 ≤ m)
    (L : {S : Finset (Set.Icc 1 n) // S.card = m + 1}) : Set.Icc 1 n :=
  (lposOf hm L).min' (Finset.card_pos.mp (by rw [card_lposOf hm L]; omega))

private lemma v1Of_mem_lposOf {n m : ℕ} (hm : 1 ≤ m)
    (L : {S : Finset (Set.Icc 1 n) // S.card = m + 1}) : v1Of hm L ∈ lposOf hm L :=
  Finset.min'_mem _ (Finset.card_pos.mp (by rw [card_lposOf hm L]; omega))

private lemma v0Of_lt_v1Of {n m : ℕ} (hm : 1 ≤ m)
    (L : {S : Finset (Set.Icc 1 n) // S.card = m + 1}) : v0Of hm L < v1Of hm L := by
  have hmem := v1Of_mem_lposOf hm L
  exact lt_of_le_of_ne (Finset.min'_le L.1 _ (Finset.mem_of_mem_erase hmem))
    (fun heq ↦ (Finset.mem_erase.mp hmem).1 heq.symm)

private lemma minVertex_notMem_lposOf {n m : ℕ} [Nonempty (Set.Icc 1 n)] (hm : 1 ≤ m)
    (L : {S : Finset (Set.Icc 1 n) // S.card = m + 1}) :
    SimpleGraph.minVertex (Set.Icc 1 n) ∉ lposOf hm L := by
  intro hrL
  have hle : v1Of hm L ≤ SimpleGraph.minVertex (Set.Icc 1 n) := Finset.min'_le _ _ hrL
  exact not_lt_of_ge (SimpleGraph.minVertex_le (v0Of hm L))
    (lt_of_lt_of_le (v0Of_lt_v1Of hm L) hle)

private noncomputable def glueParentVal {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (L : {S : Finset (Set.Icc 1 n) // S.card = m + 1})
    (t' : RecursiveTree m) (t'' : RecursiveTree (n - m)) (w : Set.Icc 1 n) : Set.Icc 1 n :=
  let _instL : Nonempty (lposOf hm L) :=
    (Finset.card_pos.mp (by rw [card_lposOf hm L]; omega)).to_subtype
  let W : Finset (Set.Icc 1 n) := Finset.univ \ lposOf hm L
  have hW_card : W.card = n - m := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, card_vertexSet,
      card_lposOf hm L]
  let _instW : Nonempty W := (Finset.card_pos.mp (by rw [hW_card]; omega)).to_subtype
  let T₁ := SimpleGraph.IncreasingTree.congrOrderIso
    (orderIsoIccOfCardEq ((Fintype.card_coe (lposOf hm L)).trans (card_lposOf hm L))) t'
  let T₂ := SimpleGraph.IncreasingTree.congrOrderIso
    (orderIsoIccOfCardEq ((Fintype.card_coe W).trans hW_card)) t''
  if hwL : w ∈ lposOf hm L then
    if w = v1Of hm L then v0Of hm L
    else (T₁.2.isTree.rootParent (SimpleGraph.minVertex (lposOf hm L)) ⟨w, hwL⟩).1
  else
    (T₂.2.isTree.rootParent (SimpleGraph.minVertex W)
      ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwL⟩⟩).1

private lemma glueParentVal_lt {n m : ℕ} [Nonempty (Set.Icc 1 n)] (hm : 1 ≤ m) (hmn : m < n)
    (L : {S : Finset (Set.Icc 1 n) // S.card = m + 1})
    (t' : RecursiveTree m) (t'' : RecursiveTree (n - m))
    {w : Set.Icc 1 n} (hw : w ≠ SimpleGraph.minVertex (Set.Icc 1 n)) :
    glueParentVal hm hmn L t' t'' w < w := by
  let _instL : Nonempty (lposOf hm L) :=
    (Finset.card_pos.mp (by rw [card_lposOf hm L]; omega)).to_subtype
  have hminL : SimpleGraph.minVertex (lposOf hm L) = ⟨v1Of hm L, v1Of_mem_lposOf hm L⟩ :=
    (SimpleGraph.eq_minVertex_of_forall_le fun u : lposOf hm L ↦ Finset.min'_le _ u.1 u.2).symm
  let W : Finset (Set.Icc 1 n) := Finset.univ \ lposOf hm L
  have hW_card : W.card = n - m := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, card_vertexSet,
      card_lposOf hm L]
  let _instW : Nonempty W := (Finset.card_pos.mp (by rw [hW_card]; omega)).to_subtype
  dsimp only [glueParentVal]
  split_ifs with hwL hw1
  · rw [hw1]; exact v0Of_lt_v1Of hm L
  · have hw_ne : (⟨w, hwL⟩ : lposOf hm L) ≠ SimpleGraph.minVertex (lposOf hm L) := by
      rw [hminL]; exact fun h ↦ hw1 (congrArg Subtype.val h)
    exact (SimpleGraph.IncreasingTree.congrOrderIso _ t').2.rootParent_lt_of_ne
      (SimpleGraph.IncreasingTree.congrOrderIso _ t').2.isTree SimpleGraph.minVertex_le hw_ne
  · have hrW : SimpleGraph.minVertex (Set.Icc 1 n) ∈ W :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, minVertex_notMem_lposOf hm L⟩
    have hminW : SimpleGraph.minVertex W = ⟨SimpleGraph.minVertex (Set.Icc 1 n), hrW⟩ :=
      (SimpleGraph.eq_minVertex_of_forall_le fun u : W ↦ SimpleGraph.minVertex_le u.1).symm
    have hw_ne : (⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwL⟩⟩ : W) ≠
        SimpleGraph.minVertex W := by
      rw [hminW]; exact fun h ↦ hw (congrArg Subtype.val h)
    exact (SimpleGraph.IncreasingTree.congrOrderIso _ t'').2.rootParent_lt_of_ne
      (SimpleGraph.IncreasingTree.congrOrderIso _ t'').2.isTree SimpleGraph.minVertex_le hw_ne

private noncomputable def glueIncreasingTree {n m : ℕ} [Nonempty (Set.Icc 1 n)] (hm : 1 ≤ m)
    (hmn : m < n) (L : {S : Finset (Set.Icc 1 n) // S.card = m + 1})
    (t' : RecursiveTree m) (t'' : RecursiveTree (n - m)) : RecursiveTree n :=
  (SimpleGraph.increasingTreeEquivParentMap (V := Set.Icc 1 n)).symm fun w ↦
    ⟨glueParentVal hm hmn L t' t'' w.1, glueParentVal_lt hm hmn L t' t'' w.2⟩

private lemma rootParent_glueIncreasingTree {n m : ℕ} [Nonempty (Set.Icc 1 n)] (hm : 1 ≤ m)
    (hmn : m < n) (L : {S : Finset (Set.Icc 1 n) // S.card = m + 1})
    (t' : RecursiveTree m) (t'' : RecursiveTree (n - m))
    (w : Set.Icc 1 n) (hw : w ≠ SimpleGraph.minVertex (Set.Icc 1 n)) :
    (glueIncreasingTree hm hmn L t' t'').2.isTree.rootParent
      (SimpleGraph.minVertex (Set.Icc 1 n)) w = glueParentVal hm hmn L t' t'' w :=
  SimpleGraph.increasingTreeEquivParentMap_symm_apply_rootParent _ ⟨w, hw⟩

private lemma sector_glueIncreasingTree {n m : ℕ} [Nonempty (Set.Icc 1 n)] (hm : 1 ≤ m)
    (hmn : m < n) (L : {S : Finset (Set.Icc 1 n) // S.card = m + 1})
    (t' : RecursiveTree m) (t'' : RecursiveTree (n - m)) (w : Set.Icc 1 n) :
    w ∈ (glueIncreasingTree hm hmn L t' t'').2.isTree.sector
      (SimpleGraph.minVertex (Set.Icc 1 n)) (v1Of hm L) ↔ w ∈ lposOf hm L := by
  let t := glueIncreasingTree hm hmn L t' t''
  have hv₁_min : v1Of hm L ≠ SimpleGraph.minVertex (Set.Icc 1 n) :=
    ne_of_gt (lt_of_le_of_lt (SimpleGraph.minVertex_le (v0Of hm L)) (v0Of_lt_v1Of hm L))
  induction w using WellFoundedLT.induction with
  | ind w ih =>
    by_cases hwr : w = SimpleGraph.minVertex (Set.Icc 1 n)
    · subst hwr
      exact ⟨fun hmem ↦ (t.2.isTree.root_mem_compl_sector hv₁_min hmem).elim,
        fun hrL ↦ (minVertex_notMem_lposOf hm L hrL).elim⟩
    · by_cases hwv₁ : w = v1Of hm L
      · subst hwv₁
        exact ⟨fun _ ↦ v1Of_mem_lposOf hm L, fun _ ↦ t.2.isTree.self_mem_sector _ _⟩
      · have hih := ih (t.2.isTree.rootParent (SimpleGraph.minVertex (Set.Icc 1 n)) w)
          (t.2.rootParent_lt_of_ne t.2.isTree SimpleGraph.minVertex_le hwr)
        rw [mem_sector_iff_eq_or_rootParent t.2.isTree hwr, or_iff_right (Ne.symm hwv₁)]
        refine hih.trans ?_
        rw [rootParent_glueIncreasingTree hm hmn L t' t'' w hwr]
        dsimp only [glueParentVal]
        by_cases hwL : w ∈ lposOf hm L
        · simp only [hwL, hwv₁, ↓reduceDIte, ↓reduceIte, iff_true]
          exact Subtype.coe_prop _
        · simp only [hwL, ↓reduceDIte, iff_false]
          exact fun hmL ↦
            (Finset.mem_sdiff.mp (Subtype.coe_prop (_ : ↥(Finset.univ \ lposOf hm L)))).2 hmL

private lemma cutSubtreeFinsetOfVertex_glueIncreasingTree {n m : ℕ} [Nonempty (Set.Icc 1 n)]
    (hm : 1 ≤ m) (hmn : m < n) (L : {S : Finset (Set.Icc 1 n) // S.card = m + 1})
    (t' : RecursiveTree m) (t'' : RecursiveTree (n - m)) :
    cutSubtreeFinsetOfVertex (glueIncreasingTree hm hmn L t' t'') (v1Of hm L) = lposOf hm L := by
  ext w; rw [mem_cutSubtreeFinsetOfVertex, sector_glueIncreasingTree]

private lemma congrOrderIso_relabelToIccOfCardEq {V₁ V₂ : Type*} [Fintype V₁] [LinearOrder V₁]
    [Fintype V₂] [LinearOrder V₂] {m : ℕ} (h₁ : Fintype.card V₁ = m) (h₂ : Fintype.card V₂ = m)
    (iso : V₁ ≃o V₂) (T : SimpleGraph.IncreasingTree V₁) :
    SimpleGraph.IncreasingTree.congrOrderIso (orderIsoIccOfCardEq h₂)
      (relabelToIccOfCardEq h₁ T) = SimpleGraph.IncreasingTree.congrOrderIso iso T := by
  ext a b
  simp only [SimpleGraph.IncreasingTree.congrOrderIso_apply, relabelToIccOfCardEq_apply_val,
    SimpleGraph.comap_adj]
  change T.1.Adj (((orderIsoIccOfCardEq h₂).symm.trans (orderIsoIccOfCardEq h₁)) a)
    (((orderIsoIccOfCardEq h₂).symm.trans (orderIsoIccOfCardEq h₁)) b) ↔
    T.1.Adj (iso.symm a) (iso.symm b)
  rw [orderIso_unique ((orderIsoIccOfCardEq h₂).symm.trans (orderIsoIccOfCardEq h₁)) iso.symm]

private lemma relabelToIccOfCardEq_comp {V : Type*} [Fintype V] [LinearOrder V] {m₁ m₂ : ℕ}
    (hm₁ : Fintype.card V = m₁) (hm₂ : Fintype.card (Set.Icc 1 m₁) = m₂)
    (T : SimpleGraph.IncreasingTree V) :
    relabelToIccOfCardEq hm₂ (relabelToIccOfCardEq hm₁ T) =
      relabelToIccOfCardEq (hm₁.trans ((card_vertexSet m₁).symm.trans hm₂)) T := by
  have heq : (orderIsoIccOfCardEq hm₂).trans (orderIsoIccOfCardEq hm₁) =
      orderIsoIccOfCardEq (hm₁.trans ((card_vertexSet m₁).symm.trans hm₂)) := orderIso_unique _ _
  ext u v
  rw [relabelToIccOfCardEq_apply_val, SimpleGraph.comap_adj, relabelToIccOfCardEq_apply_val,
    SimpleGraph.comap_adj, relabelToIccOfCardEq_apply_val, SimpleGraph.comap_adj,
    ← OrderIso.trans_apply, ← OrderIso.trans_apply, heq]

end GlueHelpers

/-- Explicit pointed increasing-tree decomposition equivalence (`1 ≤ m`, `m < n`): pointed pairs
`(t, v₁)` on `Set.Icc 1 n` with `v₁ ≠ rootVertex n` and descendant sector size `m` biject with
triples `(L, t', t'')` consisting of an `(m + 1)`-subset `L ⊆ Set.Icc 1 n` (encoding
`insert v₀ V(t^{(v₁)})` with parent `v₀ = min L` and `v₁ = min (L \ {v₀})`), a relabeled sector
tree `t' : RecursiveTree m`, and a relabeled root-complement tree `t'' : RecursiveTree (n - m)`. -/
noncomputable def pointedIncreasingTreeEquiv {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    {p : RecursiveTree n × Set.Icc 1 n //
      p.2 ≠ rootVertex n (by omega) ∧ (cutSubtreeFinsetOfVertex p.1 p.2).card = m} ≃
    {S : Finset (Set.Icc 1 n) // S.card = m + 1} × RecursiveTree m × RecursiveTree (n - m) where
  toFun p :=
    let v₀ := p.1.1.2.isTree.rootParent (rootVertex n (by omega)) p.1.2
    have hv₀_not_mem : v₀ ∉ cutSubtreeFinsetOfVertex p.1.1 p.1.2 := by
      let _inst : Nonempty (Set.Icc 1 n) := nonempty_vertexSet (by omega)
      rw [mem_cutSubtreeFinsetOfVertex, minVertex_vertexSet_eq_rootVertex]
      exact p.1.1.2.isTree.rootParent_mem_compl_sector p.2.1
    (⟨insert v₀ (cutSubtreeFinsetOfVertex p.1.1 p.1.2), by
        rw [Finset.card_insert_of_notMem hv₀_not_mem, p.2.2]⟩,
      vertexSubtreeRelabeled p.1.1 p.1.2 p.2.2,
      vertexComplRelabeled (by omega) p.1.1 p.1.2 p.2.1 p.2.2)
  invFun q :=
    let _inst : Nonempty (Set.Icc 1 n) := nonempty_vertexSet (by omega)
    ⟨(glueIncreasingTree hm hmn q.1 q.2.1 q.2.2, v1Of hm q.1),
      ne_of_gt (lt_of_le_of_lt (by
        rw [← minVertex_vertexSet_eq_rootVertex]; exact SimpleGraph.minVertex_le _)
        (v0Of_lt_v1Of hm q.1)),
      by rw [cutSubtreeFinsetOfVertex_glueIncreasingTree, card_lposOf]⟩
  left_inv p := by
    let _inst : Nonempty (Set.Icc 1 n) := nonempty_vertexSet (by omega)
    rcases p with ⟨⟨t, v₁⟩, hv₁, hcard_sec⟩
    let r := rootVertex n (by omega)
    have hr_eq : SimpleGraph.minVertex (Set.Icc 1 n) = r := minVertex_vertexSet_eq_rootVertex n _
    have hv₁_min : v₁ ≠ SimpleGraph.minVertex (Set.Icc 1 n) := by rwa [hr_eq]
    let v₀ := t.2.isTree.rootParent r v₁
    have hv₀_lt_v₁ : v₀ < v₁ := by
      change t.2.isTree.rootParent r v₁ < v₁; rw [← hr_eq]
      exact t.2.rootParent_lt_of_ne t.2.isTree SimpleGraph.minVertex_le hv₁_min
    let Sset := cutSubtreeFinsetOfVertex t v₁
    have hv₀_not_S : v₀ ∉ Sset := by
      rw [mem_cutSubtreeFinsetOfVertex, hr_eq]; exact t.2.isTree.rootParent_mem_compl_sector hv₁
    let L : {S : Finset (Set.Icc 1 n) // S.card = m + 1} :=
      ⟨insert v₀ Sset, by rw [Finset.card_insert_of_notMem hv₀_not_S, hcard_sec]⟩
    have hv₀_eq : v0Of hm L = v₀ := by
      refine le_antisymm (Finset.min'_le L.1 v₀ (Finset.mem_insert_self _ _))
        (Finset.le_min' L.1 _ _ fun x hx ↦ ?_)
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact le_rfl
      · exact hv₀_lt_v₁.le.trans (t.le_of_mem_sector ((mem_cutSubtreeFinsetOfVertex t v₁ x).mp hxS))
    have hlpos_eq : lposOf hm L = Sset := by
      change L.1.erase (v0Of hm L) = Sset; rw [hv₀_eq, Finset.erase_insert hv₀_not_S]
    have hv₁_mem_S : v₁ ∈ Sset :=
      (mem_cutSubtreeFinsetOfVertex t v₁ v₁).mpr (t.2.isTree.self_mem_sector _ v₁)
    have hv₁_eq : v1Of hm L = v₁ := by
      refine le_antisymm (Finset.min'_le (lposOf hm L) v₁ (by rwa [hlpos_eq]))
        (Finset.le_min' (lposOf hm L) _ _ fun x hx ↦ ?_)
      rw [hlpos_eq] at hx
      exact t.le_of_mem_sector ((mem_cutSubtreeFinsetOfVertex t v₁ x).mp hx)
    refine Subtype.ext (Prod.ext ?_ hv₁_eq)
    apply SimpleGraph.increasingTreeEquivParentMap.injective
    funext ⟨w, hw⟩; apply Subtype.ext
    rw [SimpleGraph.increasingTreeEquivParentMap_apply,
      SimpleGraph.increasingTreeEquivParentMap_apply]
    dsimp only
    rw [rootParent_glueIncreasingTree hm hmn L _ _ w hw]
    dsimp only [glueParentVal]
    let _instL : Nonempty (lposOf hm L) :=
      (Finset.card_pos.mp (by rw [card_lposOf hm L]; omega)).to_subtype
    have hminLpos :
        SimpleGraph.minVertex (lposOf hm L) = ⟨v₁, by rw [hlpos_eq]; exact hv₁_mem_S⟩ :=
      (SimpleGraph.eq_minVertex_of_forall_le fun u : lposOf hm L ↦ by
        have hu : u.1 ∈ Sset := by rw [← hlpos_eq]; exact u.2
        exact t.le_of_mem_sector ((mem_cutSubtreeFinsetOfVertex t v₁ u.1).mp hu)).symm
    by_cases hwL : w ∈ lposOf hm L
    · rw [dite_eq_left hwL]
      by_cases hw1 : w = v1Of hm L
      · rw [ite_eq_left hw1, hv₀_eq, hw1, hv₁_eq, hr_eq]
      · rw [ite_eq_right hw1]
        let _instF_S : Fintype ↥(t.2.isTree.sector (SimpleGraph.minVertex (Set.Icc 1 n)) v₁) :=
          Fintype.ofFinite _
        let isoS : ↥(t.2.isTree.sector (SimpleGraph.minVertex (Set.Icc 1 n)) v₁) ≃o lposOf hm L :=
          ⟨⟨fun x ↦ ⟨x.1, by rw [hlpos_eq]; exact (mem_cutSubtreeFinsetOfVertex t v₁ x.1).mpr x.2⟩,
            fun y ↦ ⟨y.1, by
              have hy : y.1 ∈ Sset := by rw [← hlpos_eq]; exact y.2
              exact (mem_cutSubtreeFinsetOfVertex t v₁ y.1).mp hy⟩,
            fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
        let T₁ := SimpleGraph.IncreasingTree.congrOrderIso
          (orderIsoIccOfCardEq ((Fintype.card_coe (lposOf hm L)).trans (card_lposOf hm L)))
          (vertexSubtreeRelabeled t v₁ hcard_sec)
        have hT₁_eq : T₁ = SimpleGraph.IncreasingTree.congrOrderIso isoS (t.induceSector v₁) :=
          congrOrderIso_relabelToIccOfCardEq _ _ isoS (t.induceSector v₁)
        have hw_ne_min : (⟨w, hwL⟩ : lposOf hm L) ≠ SimpleGraph.minVertex (lposOf hm L) := by
          rw [hminLpos]; exact fun h ↦ hw1 ((congrArg Subtype.val h).trans hv₁_eq.symm)
        let u := T₁.2.isTree.rootParent (SimpleGraph.minVertex (lposOf hm L)) ⟨w, hwL⟩
        have hu_lt : u.1 < w :=
          T₁.2.rootParent_lt_of_ne T₁.2.isTree SimpleGraph.minVertex_le hw_ne_min
        have hadj : T₁.1.Adj u ⟨w, hwL⟩ := (T₁.2.isTree.adj_rootParent_of_ne hw_ne_min).symm
        rw [hT₁_eq, SimpleGraph.IncreasingTree.congrOrderIso_apply, SimpleGraph.comap_adj,
          SimpleGraph.IncreasingTree.induceSector_val, SimpleGraph.induce_adj] at hadj
        exact (t.2.rootParent_eq_of_adj_of_lt t.2.isTree SimpleGraph.minVertex_le hu_lt hadj).symm
    · rw [dite_eq_right hwL]
      let W := Finset.univ \ lposOf hm L
      have hW_card : W.card = n - m := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, card_vertexSet,
          card_lposOf hm L]
      let _instW : Nonempty W := (Finset.card_pos.mp (by rw [hW_card]; omega)).to_subtype
      let _instF_Sc : Fintype ↥(t.2.isTree.sector (SimpleGraph.minVertex (Set.Icc 1 n)) v₁)ᶜ :=
        Fintype.ofFinite _
      let isoW : ↥(t.2.isTree.sector (SimpleGraph.minVertex (Set.Icc 1 n)) v₁)ᶜ ≃o W :=
        ⟨⟨fun x ↦ ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmL ↦ by
            rw [hlpos_eq] at hmL; exact x.2 ((mem_cutSubtreeFinsetOfVertex t v₁ x.1).mp hmL)⟩⟩,
          fun y ↦ ⟨y.1, fun hxS ↦ (Finset.mem_sdiff.mp y.2).2 (by
            rw [hlpos_eq]; exact (mem_cutSubtreeFinsetOfVertex t v₁ y.1).mpr hxS)⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
      let T₂ := SimpleGraph.IncreasingTree.congrOrderIso
        (orderIsoIccOfCardEq ((Fintype.card_coe W).trans hW_card))
        (vertexComplRelabeled (by omega) t v₁ hv₁ hcard_sec)
      have hT₂_eq :
          T₂ = SimpleGraph.IncreasingTree.congrOrderIso isoW (t.induceComplSector hv₁_min) :=
        congrOrderIso_relabelToIccOfCardEq _ _ isoW (t.induceComplSector hv₁_min)
      have hwW : w ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwL⟩
      have hrW : SimpleGraph.minVertex (Set.Icc 1 n) ∈ W :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, minVertex_notMem_lposOf hm L⟩
      have hminW : SimpleGraph.minVertex W = ⟨SimpleGraph.minVertex (Set.Icc 1 n), hrW⟩ :=
        (SimpleGraph.eq_minVertex_of_forall_le fun u : W ↦ SimpleGraph.minVertex_le u.1).symm
      have hw_ne : (⟨w, hwW⟩ : W) ≠ SimpleGraph.minVertex W := by
        rw [hminW]; exact fun h ↦ hw (congrArg Subtype.val h)
      let u := T₂.2.isTree.rootParent (SimpleGraph.minVertex W) ⟨w, hwW⟩
      have hu_lt : u.1 < w := T₂.2.rootParent_lt_of_ne T₂.2.isTree SimpleGraph.minVertex_le hw_ne
      have hadj : T₂.1.Adj u ⟨w, hwW⟩ := (T₂.2.isTree.adj_rootParent_of_ne hw_ne).symm
      rw [hT₂_eq, SimpleGraph.IncreasingTree.congrOrderIso_apply, SimpleGraph.comap_adj,
        SimpleGraph.IncreasingTree.induceComplSector_val, SimpleGraph.induce_adj] at hadj
      exact (t.2.rootParent_eq_of_adj_of_lt t.2.isTree SimpleGraph.minVertex_le hu_lt hadj).symm
  right_inv q := by
    let _inst : Nonempty (Set.Icc 1 n) := nonempty_vertexSet (by omega)
    rcases q with ⟨L, t', t''⟩
    let Lpos := lposOf hm L
    have hLpos_card : Lpos.card = m := card_lposOf hm L
    let _instL : Nonempty Lpos := (Finset.card_pos.mp (by rw [hLpos_card]; omega)).to_subtype
    let v₀ := v0Of hm L
    let v₁ := v1Of hm L
    have hv₁_min : v₁ ≠ SimpleGraph.minVertex (Set.Icc 1 n) :=
      ne_of_gt (lt_of_le_of_lt (SimpleGraph.minVertex_le v₀) (v0Of_lt_v1Of hm L))
    let t := glueIncreasingTree hm hmn L t' t''
    let W := Finset.univ \ Lpos
    have hW_card : W.card = n - m := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, card_vertexSet,
        hLpos_card]
    let _instW : Nonempty W := (Finset.card_pos.mp (by rw [hW_card]; omega)).to_subtype
    let T₁ := SimpleGraph.IncreasingTree.congrOrderIso
      (orderIsoIccOfCardEq ((Fintype.card_coe Lpos).trans hLpos_card)) t'
    let T₂ := SimpleGraph.IncreasingTree.congrOrderIso
      (orderIsoIccOfCardEq ((Fintype.card_coe W).trans hW_card)) t''
    have hpar_v₁ : t.2.isTree.rootParent (SimpleGraph.minVertex (Set.Icc 1 n)) v₁ = v₀ := by
      rw [rootParent_glueIncreasingTree hm hmn L t' t'' v₁ hv₁_min]
      dsimp only [glueParentVal]
      rw [dite_eq_left (v1Of_mem_lposOf hm L), ite_eq_left rfl]
    have hL_rec : insert (t.2.isTree.rootParent (rootVertex n (by omega)) v₁)
        (cutSubtreeFinsetOfVertex t v₁) = L.1 := by
      rw [← minVertex_vertexSet_eq_rootVertex n (by omega), hpar_v₁,
        cutSubtreeFinsetOfVertex_glueIncreasingTree]
      exact Finset.insert_erase (Finset.min'_mem L.1 (Finset.card_pos.mp (by rw [L.2]; omega)))
    refine Prod.ext (Subtype.ext hL_rec) (Prod.ext ?_ ?_)
    · let S := t.2.isTree.sector (SimpleGraph.minVertex (Set.Icc 1 n)) v₁
      let _instF_S : Fintype S := Fintype.ofFinite S
      let _instNe_S : Nonempty S := t.2.isTree.nonempty_sector _ v₁
      let isoS : Lpos ≃o S :=
        ⟨⟨fun x ↦ ⟨x.1, (sector_glueIncreasingTree hm hmn L t' t'' x.1).mpr x.2⟩,
          fun y ↦ ⟨y.1, (sector_glueIncreasingTree hm hmn L t' t'' y.1).mp y.2⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
      have hminS : SimpleGraph.minVertex S = ⟨v₁, t.2.isTree.self_mem_sector _ v₁⟩ :=
        (SimpleGraph.eq_minVertex_of_forall_le fun w : S ↦ t.le_of_mem_sector w.2).symm
      have hind₁ : t.induceSector v₁ = SimpleGraph.IncreasingTree.congrOrderIso isoS T₁ := by
        apply SimpleGraph.increasingTreeEquivParentMap.injective
        funext ⟨x, hx⟩; apply Subtype.ext
        rw [SimpleGraph.increasingTreeEquivParentMap_apply,
          SimpleGraph.increasingTreeEquivParentMap_apply]
        dsimp only
        let u := (SimpleGraph.IncreasingTree.congrOrderIso isoS T₁).2.isTree.rootParent
          (SimpleGraph.minVertex S) x
        have hu_lt : u < x :=
          (SimpleGraph.IncreasingTree.congrOrderIso isoS T₁).2.rootParent_lt_of_ne
            (SimpleGraph.IncreasingTree.congrOrderIso isoS T₁).2.isTree SimpleGraph.minVertex_le hx
        have hadj₁ : T₁.1.Adj (isoS.symm u) (isoS.symm x) := by
          simpa [u] using
            ((SimpleGraph.IncreasingTree.congrOrderIso isoS T₁).2.isTree.adj_rootParent_of_ne
              hx).symm
        have hpar₁ : T₁.2.isTree.rootParent (SimpleGraph.minVertex Lpos) (isoS.symm x) =
            isoS.symm u :=
          T₁.2.rootParent_eq_of_adj_of_lt T₁.2.isTree SimpleGraph.minVertex_le hu_lt hadj₁
        have hxv₁ : x.1 ≠ v1Of hm L := by
          intro heq; apply hx; rw [hminS]; exact Subtype.ext heq
        have hxr : x.1 ≠ SimpleGraph.minVertex (Set.Icc 1 n) := fun h ↦ by
          have hx2 := x.2; rw [h] at hx2; exact t.2.isTree.root_mem_compl_sector hv₁_min hx2
        have hpar_t : t.2.isTree.rootParent (SimpleGraph.minVertex (Set.Icc 1 n)) x.1 = u.1 := by
          rw [rootParent_glueIncreasingTree hm hmn L t' t'' x.1 hxr]
          dsimp only [glueParentVal]
          have hxL : x.1 ∈ lposOf hm L := (isoS.symm x).2
          rw [dite_eq_left hxL, ite_eq_right hxv₁]
          exact congrArg Subtype.val hpar₁
        have hadj_S : (t.induceSector v₁).1.Adj u x := by
          rw [SimpleGraph.IncreasingTree.induceSector_val, SimpleGraph.induce_adj, ← hpar_t]
          exact (t.2.isTree.adj_rootParent_of_ne hxr).symm
        exact (t.induceSector v₁).2.rootParent_eq_of_adj_of_lt (t.induceSector v₁).2.isTree
          SimpleGraph.minVertex_le hu_lt hadj_S
      dsimp only [vertexSubtreeRelabeled]
      rw [hind₁, relabelToIccOfCardEq_congrOrderIso, relabelToIccOfCardEq_congrOrderIso,
        relabelToIccOfCardEq_self]
    · let Sc := (t.2.isTree.sector (SimpleGraph.minVertex (Set.Icc 1 n)) v₁)ᶜ
      let _instF_Sc : Fintype Sc := Fintype.ofFinite Sc
      let _instNe_Sc : Nonempty Sc :=
        ⟨⟨SimpleGraph.minVertex (Set.Icc 1 n), t.2.isTree.root_mem_compl_sector hv₁_min⟩⟩
      let isoW : W ≃o Sc :=
        ⟨⟨fun x ↦ ⟨x.1, fun hxS ↦ (Finset.mem_sdiff.mp x.2).2
            ((sector_glueIncreasingTree hm hmn L t' t'' x.1).mp hxS)⟩,
          fun y ↦ ⟨y.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
            fun hyL ↦ y.2 ((sector_glueIncreasingTree hm hmn L t' t'' y.1).mpr hyL)⟩⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
      have hminSc : SimpleGraph.minVertex Sc =
          ⟨SimpleGraph.minVertex (Set.Icc 1 n), t.2.isTree.root_mem_compl_sector hv₁_min⟩ :=
        (SimpleGraph.eq_minVertex_of_forall_le fun w : Sc ↦ SimpleGraph.minVertex_le w.1).symm
      have hind₂ : t.induceComplSector hv₁_min =
          SimpleGraph.IncreasingTree.congrOrderIso isoW T₂ := by
        apply SimpleGraph.increasingTreeEquivParentMap.injective
        funext ⟨x, hx⟩; apply Subtype.ext
        rw [SimpleGraph.increasingTreeEquivParentMap_apply,
          SimpleGraph.increasingTreeEquivParentMap_apply]
        dsimp only
        let u := (SimpleGraph.IncreasingTree.congrOrderIso isoW T₂).2.isTree.rootParent
          (SimpleGraph.minVertex Sc) x
        have hu_lt : u < x :=
          (SimpleGraph.IncreasingTree.congrOrderIso isoW T₂).2.rootParent_lt_of_ne
            (SimpleGraph.IncreasingTree.congrOrderIso isoW T₂).2.isTree SimpleGraph.minVertex_le hx
        have hadj₂ : T₂.1.Adj (isoW.symm u) (isoW.symm x) := by
          simpa [u] using
            ((SimpleGraph.IncreasingTree.congrOrderIso isoW T₂).2.isTree.adj_rootParent_of_ne
              hx).symm
        have hpar₂ : T₂.2.isTree.rootParent (SimpleGraph.minVertex W) (isoW.symm x) =
            isoW.symm u :=
          T₂.2.rootParent_eq_of_adj_of_lt T₂.2.isTree SimpleGraph.minVertex_le hu_lt hadj₂
        have hxr : x.1 ≠ SimpleGraph.minVertex (Set.Icc 1 n) := by
          intro heq; apply hx; rw [hminSc]; exact Subtype.ext heq
        have hpar_t : t.2.isTree.rootParent (SimpleGraph.minVertex (Set.Icc 1 n)) x.1 = u.1 := by
          rw [rootParent_glueIncreasingTree hm hmn L t' t'' x.1 hxr]
          dsimp only [glueParentVal]
          have hxL : x.1 ∉ lposOf hm L := (Finset.mem_sdiff.mp (isoW.symm x).2).2
          rw [dite_eq_right hxL]
          exact congrArg Subtype.val hpar₂
        have hadj_Sc : (t.induceComplSector hv₁_min).1.Adj u x := by
          rw [SimpleGraph.IncreasingTree.induceComplSector_val, SimpleGraph.induce_adj, ← hpar_t]
          exact (t.2.isTree.adj_rootParent_of_ne hxr).symm
        exact (t.induceComplSector hv₁_min).2.rootParent_eq_of_adj_of_lt
          (t.induceComplSector hv₁_min).2.isTree SimpleGraph.minVertex_le hu_lt hadj_Sc
      dsimp only [vertexComplRelabeled]
      rw [show t.induceComplSector _ = SimpleGraph.IncreasingTree.congrOrderIso isoW T₂ from hind₂,
        relabelToIccOfCardEq_congrOrderIso, relabelToIccOfCardEq_congrOrderIso,
        relabelToIccOfCardEq_self]

/-- Forward first-projection formula for `pointedIncreasingTreeEquiv`. -/
theorem pointedIncreasingTreeEquiv_fst_val {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (p : {p : RecursiveTree n × Set.Icc 1 n //
      p.2 ≠ rootVertex n (by omega) ∧ (cutSubtreeFinsetOfVertex p.1 p.2).card = m}) :
    ((pointedIncreasingTreeEquiv hm hmn p).1).1 =
      insert (p.1.1.2.isTree.rootParent (rootVertex n (by omega)) p.1.2)
        (cutSubtreeFinsetOfVertex p.1.1 p.1.2) := by
  simp [pointedIncreasingTreeEquiv]

/-- Forward second-projection formula for `pointedIncreasingTreeEquiv`. -/
theorem pointedIncreasingTreeEquiv_snd {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (p : {p : RecursiveTree n × Set.Icc 1 n //
      p.2 ≠ rootVertex n (by omega) ∧ (cutSubtreeFinsetOfVertex p.1 p.2).card = m}) :
    (pointedIncreasingTreeEquiv hm hmn p).2 =
      (vertexSubtreeRelabeled p.1.1 p.1.2 p.2.2,
        vertexComplRelabeled (by omega) p.1.1 p.1.2 p.2.1 p.2.2) := by
  simp [pointedIncreasingTreeEquiv]

/-- On any inverse triple `(L, t', t'')`, inserting the parent of the distinguished vertex into its
descendant sector recovers `L.1`. -/
theorem pointedIncreasingTreeEquiv_symm_insert_sector {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (L : {S : Finset (Set.Icc 1 n) // S.card = m + 1})
    (t' : RecursiveTree m) (t'' : RecursiveTree (n - m)) :
    let q := (pointedIncreasingTreeEquiv hm hmn).symm (L, t', t'')
    insert (q.1.1.2.isTree.rootParent (rootVertex n (by omega)) q.1.2)
      (cutSubtreeFinsetOfVertex q.1.1 q.1.2) = L.1 := by
  intro q
  have h := congrArg (fun x ↦ x.1.1)
    ((pointedIncreasingTreeEquiv hm hmn).apply_symm_apply (L, t', t''))
  change ((pointedIncreasingTreeEquiv hm hmn q).1).1 = L.1 at h
  rwa [pointedIncreasingTreeEquiv_fst_val] at h

/-- On any inverse triple `(L, t', t'')`, the distinguished vertex in the glued tree has child
degree equal to the root child degree of `t'`. -/
theorem childDeg_pointedIncreasingTreeEquiv_symm {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (L : {S : Finset (Set.Icc 1 n) // S.card = m + 1})
    (t' : RecursiveTree m) (t'' : RecursiveTree (n - m)) :
    let q := (pointedIncreasingTreeEquiv hm hmn).symm (L, t', t'')
    SimpleGraph.childDeg q.1.1.1 q.1.2 = SimpleGraph.childDeg t'.1 (rootVertex m hm) := by
  intro q
  have hsnd := congrArg (fun x ↦ x.2.1)
    ((pointedIncreasingTreeEquiv hm hmn).apply_symm_apply (L, t', t''))
  change (pointedIncreasingTreeEquiv hm hmn q).2.1 = t' at hsnd
  rw [pointedIncreasingTreeEquiv_snd] at hsnd
  dsimp only at hsnd
  rw [← hsnd, childDeg_root_vertexSubtreeRelabeled hm q.1.1 q.1.2 q.2.2]

private lemma ncard_oneCutSpace_eq_and_cutLowerVertex {n : ℕ} (t : RecursiveTree n)
    (v : Set.Icc 1 n) :
    Set.ncard {ω : OneCutSpace n | ω.1.1 = t ∧ cutLowerVertex ω.1.2 = v} =
      SimpleGraph.childDeg t.1 v := by
  classical
  have hfin : {ω : OneCutSpace n | ω.1.1 = t ∧ cutLowerVertex ω.1.2 = v} =
      ((Finset.univ.filter fun ω : OneCutSpace n ↦
        ω.1.1 = t ∧ cutLowerVertex ω.1.2 = v) : Set (OneCutSpace n)) := by ext ω; simp
  rw [hfin, Set.ncard_coe_finset, ← card_filter_cutLowerVertex_eq_childDeg t v]
  refine Finset.card_bij (fun ω _ ↦ ω.1.2) ?_ ?_ ?_
  · intro ω hω
    rcases (Finset.mem_filter.mp hω).2 with ⟨ht, hv⟩
    simp only [Finset.mem_filter]; exact ⟨ht ▸ ω.2, hv⟩
  · intro ω₁ hω₁ ω₂ hω₂ he
    exact Subtype.ext (Prod.ext
      ((Finset.mem_filter.mp hω₁).2.1.trans (Finset.mem_filter.mp hω₂).2.1.symm) he)
  · intro e he
    simp only [Finset.mem_filter] at he
    exact ⟨⟨(t, e), he.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨rfl, he.2⟩⟩, rfl⟩

/-- Exact fiber count in `OneCutSpace n` over any pointed triple `(L, t', t'')` (`1 ≤ m`, `m < n`):
the number of tree-edge pairs `(t, e)` whose lower endpoint realizes the pointed pair associated to
`(L, t', t'')` equals `SimpleGraph.childDeg t'.1 (rootVertex m hm)`. -/
theorem ncard_oneCutSpace_pointedTriple {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (L : {S : Finset (Set.Icc 1 n) // S.card = m + 1})
    (t' : RecursiveTree m) (t'' : RecursiveTree (n - m)) :
    Set.ncard {ω : OneCutSpace n |
      (ω.1.1, cutLowerVertex ω.1.2) =
        ((pointedIncreasingTreeEquiv hm hmn).symm (L, t', t'')).1} =
      SimpleGraph.childDeg t'.1 (rootVertex m hm) := by
  let q := (pointedIncreasingTreeEquiv hm hmn).symm (L, t', t'')
  have heq : {ω : OneCutSpace n | (ω.1.1, cutLowerVertex ω.1.2) = q.1} =
      {ω : OneCutSpace n | ω.1.1 = q.1.1 ∧ cutLowerVertex ω.1.2 = q.1.2} := by
    ext ω; simp [Prod.ext_iff]
  rw [heq, ncard_oneCutSpace_eq_and_cutLowerVertex, childDeg_pointedIncreasingTreeEquiv_symm]

/-! ### 2. Single-Cut Observables and Joint Subtree Law -/

/-- Size $|T_n^{(v_1)}|$ of the subtree removed by `ω : OneCutSpace n`. -/
noncomputable def oneCutSubtreeSize {n : ℕ} (ω : OneCutSpace n) : ℕ :=
  (cutSubtreeFinsetOfVertex ω.1.1 (cutLowerVertex ω.1.2)).card

@[simp] lemma oneCutSubtreeSize_eq {n : ℕ} [Nonempty (Set.Icc 1 n)] (ω : OneCutSpace n) :
    oneCutSubtreeSize ω = cutSubtreeSize ω.1.1 ω.1.2 :=
  card_cutSubtreeFinsetOfVertex_cutLowerVertex ω.1.1 ω.1.2

/-- Size $|T_n^{\mathrm{root}}| = n - |T_n^{(v_1)}|$ of the remaining subtree on `OneCutSpace n`. -/
noncomputable def oneCutRootSize {n : ℕ} (ω : OneCutSpace n) : ℕ :=
  n - oneCutSubtreeSize ω

@[simp] lemma oneCutRootSize_eq {n : ℕ} [Nonempty (Set.Icc 1 n)] (ω : OneCutSpace n) :
    oneCutRootSize ω = (cutRootFinset ω.1.1 ω.1.2).card := by
  rw [oneCutRootSize, oneCutSubtreeSize_eq, card_cutRootFinset, card_vertexSet]

lemma two_le_oneCutSubtreeSize {n : ℕ} (ω : OneCutSpace n) : 2 ≤ oneCutSubtreeSize ω := by
  let _inst : Nonempty (Set.Icc 1 n) := ω.1.1.2.nonempty
  rw [oneCutSubtreeSize_eq]
  exact two_le_cutSubtreeSize ((mem_treeEdgeFinset ω.1.1).mp ω.2)

lemma oneCutSubtreeSize_le {n : ℕ} (ω : OneCutSpace n) : oneCutSubtreeSize ω ≤ n := by
  simpa [oneCutSubtreeSize, card_vertexSet] using
    Finset.card_le_univ (cutSubtreeFinsetOfVertex ω.1.1 (cutLowerVertex ω.1.2))

lemma oneCutSubtreeSize_eq_self_iff {n : ℕ} (hn : 1 ≤ n) (ω : OneCutSpace n) :
    oneCutSubtreeSize ω = n ↔ cutLowerVertex ω.1.2 = rootVertex n hn := by
  let _inst : Nonempty (Set.Icc 1 n) := nonempty_vertexSet hn
  rw [oneCutSubtreeSize_eq, ← minVertex_vertexSet_eq_rootVertex n hn, ← cutSubtreeSize_eq_card_iff,
    card_vertexSet]

lemma oneCutSubtreeSize_def {n : ℕ} (ω : OneCutSpace n) :
    oneCutSubtreeSize ω = (cutSubtreeFinsetOfVertex ω.1.1 (cutLowerVertex ω.1.2)).card := by rfl

lemma oneCutRootSize_def {n : ℕ} (ω : OneCutSpace n) :
    oneCutRootSize ω = n - oneCutSubtreeSize ω := by rfl

/-- Partial projection returning `some Φ(T_n^{(v_1)})` in `RecursiveTree k` when
`oneCutSubtreeSize ω = k`, and `none` otherwise. -/
noncomputable def oneCutSubtreeRelabeledOpt {n : ℕ} (k : ℕ) (ω : OneCutSpace n) :
    Option (RecursiveTree k) :=
  if hk : oneCutSubtreeSize ω = k then
    some (vertexSubtreeRelabeled ω.1.1 (cutLowerVertex ω.1.2)
      ((oneCutSubtreeSize_def ω).symm.trans hk))
  else none

/-- Partial projection returning `some Φ(T_n^{\mathrm{root}})` in `RecursiveTree ℓ` when
`1 ≤ ℓ` and `oneCutRootSize ω = ℓ`, and `none` otherwise. -/
noncomputable def oneCutRootRelabeledOpt {n : ℕ} (ℓ : ℕ) (ω : OneCutSpace n) :
    Option (RecursiveTree ℓ) :=
  if h : 1 ≤ ℓ ∧ oneCutRootSize ω = ℓ then
    have hn1 : 1 ≤ n := by rw [oneCutRootSize_def] at h; omega
    have hlt : oneCutSubtreeSize ω < n := by rw [oneCutRootSize_def] at h; omega
    have hv : cutLowerVertex ω.1.2 ≠ rootVertex n hn1 :=
      mt (oneCutSubtreeSize_eq_self_iff hn1 ω).mpr hlt.ne
    some (relabelToIccOfCardEq ((card_vertexSet _).trans ((oneCutRootSize_def ω).symm.trans h.2))
      (vertexComplRelabeled hn1 ω.1.1 (cutLowerVertex ω.1.2) hv (oneCutSubtreeSize_def ω).symm))
  else none

private lemma relabelToIccOfCardEq_irrel {V : Type*} [LinearOrder V] {inst₁ inst₂ : Fintype V}
    {m : ℕ} (h₁ : @Fintype.card V inst₁ = m) (h₂ : @Fintype.card V inst₂ = m)
    (T : SimpleGraph.IncreasingTree V) :
    @relabelToIccOfCardEq V inst₁ _ m h₁ T = @relabelToIccOfCardEq V inst₂ _ m h₂ T := by
  have hiso : @orderIsoIccOfCardEq V inst₁ _ m h₁ = @orderIsoIccOfCardEq V inst₂ _ m h₂ :=
    orderIso_unique _ _
  ext u v
  rw [@relabelToIccOfCardEq_apply_val V inst₁, @relabelToIccOfCardEq_apply_val V inst₂, hiso]

/-- Equivalence between `oneCutSubtreeRelabeledOpt` and `cutSubtreeRelabeled`. -/
theorem oneCutSubtreeRelabeledOpt_eq_some_iff {n k : ℕ} [Nonempty (Set.Icc 1 n)]
    (ω : OneCutSpace n) (t' : RecursiveTree k) :
    oneCutSubtreeRelabeledOpt k ω = some t' ↔
      ∃ hk : cutSubtreeSize ω.1.1 ω.1.2 = k,
        relabelToIccOfCardEq ((card_vertexSet _).trans hk)
          (cutSubtreeRelabeled ω.1.1 ω.1.2) = t' := by
  unfold oneCutSubtreeRelabeledOpt
  split_ifs with hk
  · rw [Option.some.injEq]
    have hk' : cutSubtreeSize ω.1.1 ω.1.2 = k := (oneCutSubtreeSize_eq ω).symm.trans hk
    subst hk'
    have heq : vertexSubtreeRelabeled ω.1.1 (cutLowerVertex ω.1.2)
        ((oneCutSubtreeSize_def ω).symm.trans hk) = cutSubtreeRelabeled ω.1.1 ω.1.2 := by
      let instS : Fintype (cutSubtreeSet ω.1.1 ω.1.2) := Fintype.ofFinite _
      have hcardS : Fintype.card (cutSubtreeSet ω.1.1 ω.1.2) = cutSubtreeSize ω.1.1 ω.1.2 :=
        ((Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦
          (mem_cutSubtreeFinset ω.1.1 ω.1.2).symm)).trans
          (Fintype.card_coe (cutSubtreeFinset ω.1.1 ω.1.2))).trans
          (card_cutSubtreeFinset ω.1.1 ω.1.2)
      rw [cutSubtreeRelabeled_eq_relabelToIccOfCardEq ω.1.1 ω.1.2 hcardS]
      dsimp only [vertexSubtreeRelabeled, cutSubtreeSet_def]
      rw [← cutSubtree_def]
      exact relabelToIccOfCardEq_irrel _ _ _
    exact ⟨fun h ↦ ⟨rfl, (relabelToIccOfCardEq_self _ (cutSubtreeRelabeled ω.1.1 ω.1.2)).trans
      (heq.symm.trans h)⟩,
      fun ⟨_, h⟩ ↦ heq.trans
        ((relabelToIccOfCardEq_self _ (cutSubtreeRelabeled ω.1.1 ω.1.2)).symm.trans h)⟩
  · have hk' : cutSubtreeSize ω.1.1 ω.1.2 ≠ k := fun h ↦ hk ((oneCutSubtreeSize_eq ω).trans h)
    simp [hk']

/-- Equivalence between `oneCutRootRelabeledOpt` and `cutRootRelabeled` when `1 ≤ ℓ`. -/
theorem oneCutRootRelabeledOpt_eq_some_iff {n ℓ : ℕ} [Nonempty (Set.Icc 1 n)] (hℓ : 1 ≤ ℓ)
    (ω : OneCutSpace n) (t'' : RecursiveTree ℓ) :
    oneCutRootRelabeledOpt ℓ ω = some t'' ↔
      ∃ (hv : cutLowerVertex ω.1.2 ≠ SimpleGraph.minVertex (Set.Icc 1 n))
        (hc : Fintype.card (Set.Icc 1 (Fintype.card (Set.Icc 1 n) - cutSubtreeSize ω.1.1 ω.1.2)) =
          ℓ),
        relabelToIccOfCardEq hc (cutRootRelabeled ω.1.1 ω.1.2 hv) = t'' := by
  unfold oneCutRootRelabeledOpt
  split_ifs with h
  · rw [Option.some.injEq]
    have hn1 : 1 ≤ n := one_le_of_nonempty_vertexSet
    have hlt : oneCutSubtreeSize ω < n := by rw [oneCutRootSize_def] at h; omega
    have hv_root : cutLowerVertex ω.1.2 ≠ rootVertex n hn1 :=
      mt (oneCutSubtreeSize_eq_self_iff hn1 ω).mpr hlt.ne
    have hv_min : cutLowerVertex ω.1.2 ≠ SimpleGraph.minVertex (Set.Icc 1 n) := by
      rwa [minVertex_vertexSet_eq_rootVertex n hn1]
    have hsz : Fintype.card (Set.Icc 1 n) - cutSubtreeSize ω.1.1 ω.1.2 = oneCutRootSize ω := by
      rw [card_vertexSet, oneCutRootSize_def, oneCutSubtreeSize_eq]
    let instSc : Fintype ↥(cutSubtreeSet ω.1.1 ω.1.2)ᶜ := Fintype.ofFinite _
    have hcardSc : Fintype.card ↥(cutSubtreeSet ω.1.1 ω.1.2)ᶜ =
        Fintype.card (Set.Icc 1 n) - cutSubtreeSize ω.1.1 ω.1.2 :=
      ((Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦
        (mem_cutRootFinset ω.1.1 ω.1.2).symm)).trans
        (Fintype.card_coe (cutRootFinset ω.1.1 ω.1.2))).trans (card_cutRootFinset ω.1.1 ω.1.2)
    have hcomp : ∀ hc : Fintype.card
        (Set.Icc 1 (Fintype.card (Set.Icc 1 n) - cutSubtreeSize ω.1.1 ω.1.2)) = ℓ,
        relabelToIccOfCardEq hc (cutRootRelabeled ω.1.1 ω.1.2 hv_min) =
          relabelToIccOfCardEq ((card_vertexSet _).trans ((oneCutRootSize_def ω).symm.trans h.2))
            (vertexComplRelabeled hn1 ω.1.1 (cutLowerVertex ω.1.2) hv_root
              (oneCutSubtreeSize_def ω).symm) := fun hc ↦ by
      rw [cutRootRelabeled_eq_relabelToIccOfCardEq ω.1.1 ω.1.2 hv_min hcardSc,
        relabelToIccOfCardEq_comp]
      dsimp only [vertexComplRelabeled]
      let _instSec : Fintype ↥(ω.1.1.2.isTree.sector (SimpleGraph.minVertex (Set.Icc 1 n))
        (cutLowerVertex ω.1.2))ᶜ := Fintype.ofFinite _
      rw [relabelToIccOfCardEq_comp, cutRoot_def]
      exact relabelToIccOfCardEq_irrel _ _ _
    exact ⟨fun ht ↦ ⟨hv_min, (card_vertexSet _).trans (hsz.trans h.2),
      (hcomp _).trans ht⟩, fun ⟨_, hc, ht⟩ ↦ (hcomp hc).symm.trans ht⟩
  · simp only [false_iff, not_exists]
    intro hv hc _
    have hsz : oneCutRootSize ω = ℓ := by
      have hc' := (card_vertexSet _).symm.trans hc
      rwa [card_vertexSet, ← oneCutSubtreeSize_eq, ← oneCutRootSize_def] at hc'
    exact h ⟨hℓ, hsz⟩

private lemma oneCutMeasure_real_eq_ncard_div {n : ℕ} (hn : 2 ≤ n) (A : Set (OneCutSpace n)) :
    (oneCutMeasure n).real A = (A.ncard : ℝ) / (((n - 1)! * (n - 1) : ℕ) : ℝ) := by
  classical
  let _instD : DiscreteMeasurableSpace (OneCutSpace n) := ⟨measurableSet_oneCutSpace⟩
  have hfin : A = ((Finset.univ.filter (· ∈ A)) : Set (OneCutSpace n)) := by ext ω; simp
  rw [Measure.real, oneCutMeasure_def, ProbabilityTheory.uniformOn_univ, hfin,
    Measure.count_apply_finset, Set.ncard_coe_finset, card_oneCutSpace (by omega),
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

private lemma vertexSubtreeRelabeled_congr {n m : ℕ} {t₁ t₂ : RecursiveTree n}
    {v₁ v₂ : Set.Icc 1 n} (ht : t₁ = t₂) (hv : v₁ = v₂)
    (hm₁ : (cutSubtreeFinsetOfVertex t₁ v₁).card = m)
    (hm₂ : (cutSubtreeFinsetOfVertex t₂ v₂).card = m) :
    vertexSubtreeRelabeled t₁ v₁ hm₁ = vertexSubtreeRelabeled t₂ v₂ hm₂ := by
  subst ht; subst hv; rfl

private lemma vertexComplRelabeled_congr {n m₁ m₂ : ℕ} (hn₁ hn₂ : 1 ≤ n)
    {t₁ t₂ : RecursiveTree n} {v₁ v₂ : Set.Icc 1 n} (ht : t₁ = t₂) (hv : v₁ = v₂)
    (hv₁ : v₁ ≠ rootVertex n hn₁) (hv₂ : v₂ ≠ rootVertex n hn₂)
    (hm₁ : (cutSubtreeFinsetOfVertex t₁ v₁).card = m₁)
    (hm₂ : (cutSubtreeFinsetOfVertex t₂ v₂).card = m₂)
    (hc : Fintype.card (Set.Icc 1 (n - m₁)) = n - m₂) :
    relabelToIccOfCardEq hc (vertexComplRelabeled hn₁ t₁ v₁ hv₁ hm₁) =
      vertexComplRelabeled hn₂ t₂ v₂ hv₂ hm₂ := by
  subst ht; subst hv
  have hm_eq : m₁ = m₂ := hm₁.symm.trans hm₂
  subst hm_eq; simp

private lemma joint_event_iff_pointedTriple {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (t' : RecursiveTree k) (t'' : RecursiveTree (n - k)) (ω : OneCutSpace n) :
    (oneCutSubtreeRelabeledOpt k ω = some t' ∧ oneCutRootRelabeledOpt (n - k) ω = some t'') ↔
      ∃ L : {S : Finset (Set.Icc 1 n) // S.card = k + 1},
        (ω.1.1, cutLowerVertex ω.1.2) =
          ((pointedIncreasingTreeEquiv hk1 hkn).symm (L, t', t'')).1 := by
  let _inst : Nonempty (Set.Icc 1 n) := nonempty_vertexSet (by omega)
  constructor
  · rintro ⟨h1, h2⟩
    unfold oneCutSubtreeRelabeledOpt at h1
    unfold oneCutRootRelabeledOpt at h2
    by_cases hk : oneCutSubtreeSize ω = k
    · rw [dite_eq_left hk, Option.some.injEq] at h1
      have hh : 1 ≤ n - k ∧ oneCutRootSize ω = n - k := ⟨by omega, by rw [oneCutRootSize_def, hk]⟩
      rw [dite_eq_left hh, Option.some.injEq] at h2
      have hlt : oneCutSubtreeSize ω < n := by omega
      have hv : cutLowerVertex ω.1.2 ≠ rootVertex n (by omega) :=
        mt (oneCutSubtreeSize_eq_self_iff (by omega) ω).mpr hlt.ne
      let p : {p : RecursiveTree n × Set.Icc 1 n //
          p.2 ≠ rootVertex n (by omega) ∧ (cutSubtreeFinsetOfVertex p.1 p.2).card = k} :=
        ⟨(ω.1.1, cutLowerVertex ω.1.2), hv, (oneCutSubtreeSize_def ω).symm.trans hk⟩
      refine ⟨(pointedIncreasingTreeEquiv hk1 hkn p).1, ?_⟩
      have hp_snd : (pointedIncreasingTreeEquiv hk1 hkn p).2 = (t', t'') := by
        rw [pointedIncreasingTreeEquiv_snd]
        refine Prod.ext h1 ?_
        rw [← h2]
        exact (vertexComplRelabeled_congr _ _ rfl rfl _ hv _ p.2.2 _).symm
      have heq : pointedIncreasingTreeEquiv hk1 hkn p =
          ((pointedIncreasingTreeEquiv hk1 hkn p).1, t', t'') := Prod.ext rfl hp_snd
      exact congrArg Subtype.val
        (((pointedIncreasingTreeEquiv hk1 hkn).symm_apply_apply p).symm.trans
          (congrArg (pointedIncreasingTreeEquiv hk1 hkn).symm heq))
    · rw [dite_eq_right hk] at h1; simp at h1
  · rintro ⟨L, hL⟩
    set q := (pointedIncreasingTreeEquiv hk1 hkn).symm (L, t', t'')
    have ht : ω.1.1 = q.1.1 := congrArg Prod.fst hL
    have hv_eq : cutLowerVertex ω.1.2 = q.1.2 := congrArg Prod.snd hL
    have hk : oneCutSubtreeSize ω = k := by rw [oneCutSubtreeSize_def, ht, hv_eq]; exact q.2.2
    have h_app := (pointedIncreasingTreeEquiv hk1 hkn).apply_symm_apply (L, t', t'')
    have hsnd1 : vertexSubtreeRelabeled q.1.1 q.1.2 q.2.2 = t' := by
      have h := congrArg (fun x ↦ x.2.1) h_app
      rwa [pointedIncreasingTreeEquiv_snd] at h
    have hsnd2 : vertexComplRelabeled (by omega) q.1.1 q.1.2 q.2.1 q.2.2 = t'' := by
      have h := congrArg (fun x ↦ x.2.2) h_app
      rwa [pointedIncreasingTreeEquiv_snd] at h
    refine ⟨?_, ?_⟩
    · unfold oneCutSubtreeRelabeledOpt
      rw [dite_eq_left hk, Option.some.injEq, ← hsnd1]
      exact vertexSubtreeRelabeled_congr ht hv_eq _ q.2.2
    · unfold oneCutRootRelabeledOpt
      have hh : 1 ≤ n - k ∧ oneCutRootSize ω = n - k := ⟨by omega, by rw [oneCutRootSize_def, hk]⟩
      rw [dite_eq_left hh, Option.some.injEq, ← hsnd2]
      exact vertexComplRelabeled_congr _ _ ht hv_eq _ q.2.1 _ q.2.2 _

/-- Joint distribution of the relabeled excised and remaining subtrees
$(\Phi(T_n^{(v_1)}), \Phi(T_n^{\mathrm{root}}))$ for $2 \le k < n$:
$\mathbf{P}(\Phi(T_n^{(v_1)}) = t',\, \Phi(T_n^{\mathrm{root}}) = t'') =
\frac{n \deg_{t'}(1)}{(n - 1) (k + 1)! (n - k - 1)!}$. -/
theorem oneCutMeasure_relabeled_cut_and_root {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n)
    (t' : RecursiveTree k) (t'' : RecursiveTree (n - k)) :
    (oneCutMeasure n).real {ω : OneCutSpace n |
      oneCutSubtreeRelabeledOpt k ω = some t' ∧
        oneCutRootRelabeledOpt (n - k) ω = some t''} =
      (n : ℝ) * (SimpleGraph.childDeg t'.1 (rootVertex k (by omega)) : ℝ) /
        (((n : ℝ) - 1) * ((k + 1)! : ℝ) * ((n - k - 1)! : ℝ)) := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hn2 : 2 ≤ n := by omega
  let _instP : IsProbabilityMeasure (oneCutMeasure n) := isProbabilityMeasure_oneCutMeasure hn2
  have hpart : {ω : OneCutSpace n |
      oneCutSubtreeRelabeledOpt k ω = some t' ∧ oneCutRootRelabeledOpt (n - k) ω = some t''} =
      ⋃ L ∈ (Finset.univ : Finset {S : Finset (Set.Icc 1 n) // S.card = k + 1}),
        {ω : OneCutSpace n | (ω.1.1, cutLowerVertex ω.1.2) =
          ((pointedIncreasingTreeEquiv hk1 hkn).symm (L, t', t'')).1} := by
    ext ω; simp [joint_event_iff_pointedTriple hk1 hkn t' t'' ω]
  have hdisj : Set.PairwiseDisjoint
      (Finset.univ : Finset {S : Finset (Set.Icc 1 n) // S.card = k + 1})
      (fun L ↦ {ω : OneCutSpace n | (ω.1.1, cutLowerVertex ω.1.2) =
        ((pointedIncreasingTreeEquiv hk1 hkn).symm (L, t', t'')).1}) := by
    intro L₁ _ L₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    have hq : (pointedIncreasingTreeEquiv hk1 hkn).symm (L₁, t', t'') =
        (pointedIncreasingTreeEquiv hk1 hkn).symm (L₂, t', t'') :=
      Subtype.ext (h1.symm.trans h2)
    exact hne (congrArg Prod.fst ((pointedIncreasingTreeEquiv hk1 hkn).symm.injective hq))
  rw [hpart, measureReal_biUnion_finset hdisj (fun _ _ ↦ measurableSet_oneCutSpace _)]
  simp_rw [oneCutMeasure_real_eq_ncard_div hn2, ncard_oneCutSpace_pointedTriple hk1 hkn _ t' t'']
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpow : Fintype.card {S : Finset (Set.Icc 1 n) // S.card = k + 1} = n.choose (k + 1) := by
    have heqv : {S : Finset (Set.Icc 1 n) // S.card = k + 1} ≃
        Finset.powersetCard (k + 1) (Finset.univ : Finset (Set.Icc 1 n)) :=
      Equiv.subtypeEquivRight fun S ↦ by simp [Finset.mem_powersetCard]
    rw [Fintype.card_congr heqv, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      card_vertexSet]
  rw [hpow]
  have hchoose : (n.choose (k + 1) : ℝ) * ((k + 1)! : ℝ) * ((n - k - 1)! : ℝ) =
      (n : ℝ) * ((n - 1)! : ℝ) := by
    have hnat : n.choose (k + 1) * (k + 1)! * (n - (k + 1))! = n ! :=
      Nat.choose_mul_factorial_mul_factorial (by omega)
    rw [show n - (k + 1) = n - k - 1 by omega,
      (Nat.mul_factorial_pred (n := n) (by omega)).symm] at hnat
    exact_mod_cast hnat
  have hn1_ne : ((n : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have hfac1 : ((n - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac2 : ((k + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac3 : ((n - k - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, mul_div_assoc',
    div_eq_div_iff (mul_ne_zero hfac1 hn1_ne) (mul_ne_zero (mul_ne_zero hn1_ne hfac2) hfac3)]
  linear_combination (SimpleGraph.childDeg t'.1 (rootVertex k hk1) : ℝ) * ((n : ℝ) - 1) * hchoose

/-- Instant-erasure distribution ($k = n$, $2 \le n$) for $t' \in I_n$:
$\mathbf{P}(\Phi(T_n^{(v_1)}) = t') = \frac{\deg_{t'}(1)}{(n - 1)(n - 1)!}$. -/
theorem oneCutMeasure_relabeled_cut_full {n : ℕ} (hn : 2 ≤ n) (t' : RecursiveTree n) :
    (oneCutMeasure n).real {ω : OneCutSpace n | oneCutSubtreeRelabeledOpt n ω = some t'} =
      (SimpleGraph.childDeg t'.1 (rootVertex n (by omega)) : ℝ) /
        (((n : ℝ) - 1) * ((n - 1)! : ℝ)) := by
  let _inst : Nonempty (Set.Icc 1 n) := nonempty_vertexSet (by omega)
  rw [oneCutMeasure_real_eq_ncard_div hn]
  have hevent : {ω : OneCutSpace n | oneCutSubtreeRelabeledOpt n ω = some t'} =
      {ω : OneCutSpace n | ω.1.1 = t' ∧ cutLowerVertex ω.1.2 = rootVertex n (by omega)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, oneCutSubtreeRelabeledOpt]
    have hself : ∀ hv : cutLowerVertex ω.1.2 = rootVertex n (by omega),
        vertexSubtreeRelabeled ω.1.1 (cutLowerVertex ω.1.2)
          ((oneCutSubtreeSize_def ω).symm.trans
            ((oneCutSubtreeSize_eq_self_iff (by omega) ω).mpr hv)) = ω.1.1 := fun hv ↦ by
      dsimp only [vertexSubtreeRelabeled]
      have hsec : ω.1.1.2.isTree.sector (SimpleGraph.minVertex (Set.Icc 1 n))
          (cutLowerVertex ω.1.2) = Set.univ := by
        rw [hv, ← minVertex_vertexSet_eq_rootVertex n (by omega), ω.1.1.2.isTree.sector_root]
      let _instS : Fintype ↥(ω.1.1.2.isTree.sector (SimpleGraph.minVertex (Set.Icc 1 n))
        (cutLowerVertex ω.1.2)) := Fintype.ofFinite _
      let isoU : Set.Icc 1 n ≃o ↥(ω.1.1.2.isTree.sector (SimpleGraph.minVertex (Set.Icc 1 n))
          (cutLowerVertex ω.1.2)) :=
        ⟨⟨fun x ↦ ⟨x, hsec.symm ▸ Set.mem_univ x⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩,
          Iff.rfl⟩
      ext a b
      rw [relabelToIccOfCardEq_apply_val, SimpleGraph.comap_adj]
      change (ω.1.1.induceSector (cutLowerVertex ω.1.2)).1.Adj (orderIsoIccOfCardEq _ a)
        (orderIsoIccOfCardEq _ b) ↔ ω.1.1.1.Adj a b
      rw [orderIso_unique (orderIsoIccOfCardEq _) isoU,
        SimpleGraph.IncreasingTree.induceSector_val, SimpleGraph.induce_adj]
      rfl
    constructor
    · intro h
      by_cases hk : oneCutSubtreeSize ω = n
      · rw [dite_eq_left hk, Option.some.injEq] at h
        have hv := (oneCutSubtreeSize_eq_self_iff (by omega) ω).mp hk
        exact ⟨(hself hv).symm.trans h, hv⟩
      · rw [dite_eq_right hk] at h; simp at h
    · rintro ⟨rfl, hv⟩
      rw [dite_eq_left ((oneCutSubtreeSize_eq_self_iff (by omega) ω).mpr hv), Option.some.injEq]
      exact hself hv
  rw [hevent, ncard_oneCutSpace_eq_and_cutLowerVertex, Nat.cast_mul,
    Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, mul_comm ((n - 1)! : ℝ) ((n : ℝ) - 1)]

/-! ### 3. Expected Root Degree, Splitting Property, and Cut-Size Distribution -/

private lemma sum_root_childDeg_eq_factorial_mul_harmonic {k : ℕ} (hk : 1 ≤ k) :
    ∑ t : RecursiveTree k, (SimpleGraph.childDeg t.1 (rootVertex k hk) : ℝ) =
      ((k - 1)! : ℝ) * (harmonic (k - 1) : ℝ) := by
  have hroot : rootVertex k hk = ⟨1, Set.left_mem_Icc.mpr hk⟩ := Subtype.ext (by simp)
  simp_rw [hroot]
  exact SimpleGraph.sum_childDeg_one_Icc_eq_factorial_mul_harmonic k hk

/-- Expected root child degree of a random recursive tree (`1 ≤ k`):
$\mathbf{E}[\deg_{T_k}(1)] = H_{k - 1}$. -/
theorem expected_root_childDeg_eq_harmonic {k : ℕ} (hk : 1 ≤ k) :
    ∫ t : RecursiveTree k, (SimpleGraph.childDeg t.1 (rootVertex k hk) : ℝ) ∂rrtMeasure k =
      (harmonic (k - 1) : ℝ) := by
  rw [integral_rrtMeasure hk, sum_root_childDeg_eq_factorial_mul_harmonic hk,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]

/-- Marginal distribution of the relabeled remaining subtree $\Phi(T_n^{\mathrm{root}})$ for
$2 \le k < n$ and $t'' \in I_{n - k}$:
$\mathbf{P}(\Phi(T_n^{\mathrm{root}}) = t'') = \frac{n H_{k - 1}}{(n - 1)(k + 1)k(n - k - 1)!}$. -/
theorem oneCutMeasure_relabeled_root_eq {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n)
    (t'' : RecursiveTree (n - k)) :
    (oneCutMeasure n).real {ω : OneCutSpace n |
      oneCutRootRelabeledOpt (n - k) ω = some t''} =
      (n : ℝ) * (harmonic (k - 1) : ℝ) /
        (((n : ℝ) - 1) * ((k : ℝ) + 1) * (k : ℝ) * ((n - k - 1)! : ℝ)) := by
  classical
  have hn2 : 2 ≤ n := by omega
  let _instP : IsProbabilityMeasure (oneCutMeasure n) := isProbabilityMeasure_oneCutMeasure hn2
  have hpart : {ω : OneCutSpace n | oneCutRootRelabeledOpt (n - k) ω = some t''} =
      ⋃ t' ∈ (Finset.univ : Finset (RecursiveTree k)),
        {ω : OneCutSpace n | oneCutSubtreeRelabeledOpt k ω = some t' ∧
          oneCutRootRelabeledOpt (n - k) ω = some t''} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and]
    refine ⟨fun h2 ↦ ?_, fun ⟨_, _, h2⟩ ↦ h2⟩
    have hsz : oneCutSubtreeSize ω = k := by
      unfold oneCutRootRelabeledOpt at h2
      by_cases hh : 1 ≤ n - k ∧ oneCutRootSize ω = n - k
      · have hle := oneCutSubtreeSize_le ω; rw [oneCutRootSize_def] at hh; omega
      · rw [dite_eq_right hh] at h2; simp at h2
    refine ⟨vertexSubtreeRelabeled ω.1.1 (cutLowerVertex ω.1.2)
      ((oneCutSubtreeSize_def ω).symm.trans hsz), ?_, h2⟩
    unfold oneCutSubtreeRelabeledOpt; rw [dite_eq_left hsz]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (RecursiveTree k))
      (fun t' ↦ {ω : OneCutSpace n | oneCutSubtreeRelabeledOpt k ω = some t' ∧
        oneCutRootRelabeledOpt (n - k) ω = some t''}) := by
    intro t₁ _ t₂ _ hne; rw [Function.onFun, Set.disjoint_left]
    exact fun ω ⟨h1, _⟩ ⟨h2, _⟩ ↦ hne (Option.some.inj (h1.symm.trans h2))
  rw [hpart, measureReal_biUnion_finset hdisj (fun _ _ ↦ measurableSet_oneCutSpace _)]
  simp_rw [oneCutMeasure_relabeled_cut_and_root hk2 hkn _ t'']
  rw [← Finset.sum_div, ← Finset.mul_sum, sum_root_childDeg_eq_factorial_mul_harmonic (by omega)]
  have hkfac : ((k + 1)! : ℝ) = ((k : ℝ) + 1) * (k : ℝ) * ((k - 1)! : ℝ) := by
    have hnat : (k + 1)! = (k + 1) * (k * (k - 1)!) := by
      rw [Nat.factorial_succ, ← Nat.mul_factorial_pred (by omega : k ≠ 0)]
    rw [hnat]; push_cast; ring
  have hkm1 : ((k - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hkfac]
  calc
    (n : ℝ) * (((k - 1)! : ℝ) * (harmonic (k - 1) : ℝ)) /
        (((n : ℝ) - 1) * (((k : ℝ) + 1) * (k : ℝ) * ((k - 1)! : ℝ)) * ((n - k - 1)! : ℝ))
      = (((k - 1)! : ℝ) * ((n : ℝ) * (harmonic (k - 1) : ℝ))) /
          (((k - 1)! : ℝ) * (((n : ℝ) - 1) * ((k : ℝ) + 1) * (k : ℝ) * ((n - k - 1)! : ℝ))) := by
        ring_nf
    _ = (n : ℝ) * (harmonic (k - 1) : ℝ) /
          (((n : ℝ) - 1) * ((k : ℝ) + 1) * (k : ℝ) * ((n - k - 1)! : ℝ)) :=
        mul_div_mul_left _ _ hkm1

/-- Distribution of the excised subtree size $|T_n^{(v_1)}|$ (`2 ≤ n`, Proposition 1.3):
$\mathbf{P}(|T_n^{(v_1)}| = k) = \frac{n H_{k - 1}}{(n - 1)(k + 1)k}\mathbf{1}_{2 \le k < n}
+ \frac{H_{n - 1}}{n - 1}\mathbf{1}_{k = n}$. -/
theorem oneCutMeasure_cutSubtreeSize_eq {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (oneCutMeasure n).real {ω : OneCutSpace n | oneCutSubtreeSize ω = k} =
      if 2 ≤ k ∧ k < n then
        (n : ℝ) * (harmonic (k - 1) : ℝ) / (((n : ℝ) - 1) * ((k : ℝ) + 1) * (k : ℝ))
      else if k = n then
        (harmonic (n - 1) : ℝ) / ((n : ℝ) - 1)
      else 0 := by
  classical
  let _instP : IsProbabilityMeasure (oneCutMeasure n) := isProbabilityMeasure_oneCutMeasure hn
  split_ifs with hkn hkeq
  · rcases hkn with ⟨hk2, hlt⟩
    have hpart : {ω : OneCutSpace n | oneCutSubtreeSize ω = k} =
        ⋃ t'' ∈ (Finset.univ : Finset (RecursiveTree (n - k))),
          {ω : OneCutSpace n | oneCutRootRelabeledOpt (n - k) ω = some t''} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and]
      constructor
      · intro hk
        have hh : 1 ≤ n - k ∧ oneCutRootSize ω = n - k := ⟨by omega, by rw [oneCutRootSize_def, hk]⟩
        have hlt' : oneCutSubtreeSize ω < n := by omega
        have hv : cutLowerVertex ω.1.2 ≠ rootVertex n (by omega) :=
          mt (oneCutSubtreeSize_eq_self_iff (by omega) ω).mpr hlt'.ne
        refine ⟨relabelToIccOfCardEq ((card_vertexSet _).trans ((oneCutRootSize_def ω).symm.trans
          hh.2)) (vertexComplRelabeled (by omega) ω.1.1 (cutLowerVertex ω.1.2) hv
            (oneCutSubtreeSize_def ω).symm), ?_⟩
        unfold oneCutRootRelabeledOpt; rw [dite_eq_left hh]
      · intro ⟨t'', ht''⟩
        unfold oneCutRootRelabeledOpt at ht''
        by_cases hh : 1 ≤ n - k ∧ oneCutRootSize ω = n - k
        · have hle := oneCutSubtreeSize_le ω; rw [oneCutRootSize_def] at hh; omega
        · rw [dite_eq_right hh] at ht''; simp at ht''
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (RecursiveTree (n - k)))
        (fun t'' ↦ {ω : OneCutSpace n | oneCutRootRelabeledOpt (n - k) ω = some t''}) := by
      intro t₁ _ t₂ _ hne; rw [Function.onFun, Set.disjoint_left]
      exact fun ω h1 h2 ↦ hne (Option.some.inj (h1.symm.trans h2))
    rw [hpart, measureReal_biUnion_finset hdisj (fun _ _ ↦ measurableSet_oneCutSpace _)]
    simp_rw [oneCutMeasure_relabeled_root_eq hk2 hlt]
    rw [Finset.sum_const, Finset.card_univ, SimpleGraph.fintypeCard_increasingTree_Icc (n - k)
      (by omega), nsmul_eq_mul]
    have hfac : ((n - k - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    calc
      ((n - k - 1)! : ℝ) * ((n : ℝ) * (harmonic (k - 1) : ℝ) /
          (((n : ℝ) - 1) * ((k : ℝ) + 1) * (k : ℝ) * ((n - k - 1)! : ℝ)))
        = (((n - k - 1)! : ℝ) * ((n : ℝ) * (harmonic (k - 1) : ℝ))) /
            (((n - k - 1)! : ℝ) * (((n : ℝ) - 1) * ((k : ℝ) + 1) * (k : ℝ))) := by ring_nf
      _ = (n : ℝ) * (harmonic (k - 1) : ℝ) / (((n : ℝ) - 1) * ((k : ℝ) + 1) * (k : ℝ)) :=
          mul_div_mul_left _ _ hfac
  · subst k
    have hpart : {ω : OneCutSpace n | oneCutSubtreeSize ω = n} =
        ⋃ t' ∈ (Finset.univ : Finset (RecursiveTree n)),
          {ω : OneCutSpace n | oneCutSubtreeRelabeledOpt n ω = some t'} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and]
      constructor
      · intro hk
        refine ⟨vertexSubtreeRelabeled ω.1.1 (cutLowerVertex ω.1.2)
          ((oneCutSubtreeSize_def ω).symm.trans hk), ?_⟩
        unfold oneCutSubtreeRelabeledOpt; rw [dite_eq_left hk]
      · intro ⟨t', ht'⟩
        unfold oneCutSubtreeRelabeledOpt at ht'
        by_cases hk : oneCutSubtreeSize ω = n
        · exact hk
        · rw [dite_eq_right hk] at ht'; simp at ht'
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (RecursiveTree n))
        (fun t' ↦ {ω : OneCutSpace n | oneCutSubtreeRelabeledOpt n ω = some t'}) := by
      intro t₁ _ t₂ _ hne; rw [Function.onFun, Set.disjoint_left]
      exact fun ω h1 h2 ↦ hne (Option.some.inj (h1.symm.trans h2))
    rw [hpart, measureReal_biUnion_finset hdisj (fun _ _ ↦ measurableSet_oneCutSpace _)]
    simp_rw [oneCutMeasure_relabeled_cut_full hn]
    rw [← Finset.sum_div, sum_root_childDeg_eq_factorial_mul_harmonic (by omega)]
    have hfac : ((n - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    calc
      ((n - 1)! : ℝ) * (harmonic (n - 1) : ℝ) / (((n : ℝ) - 1) * ((n - 1)! : ℝ))
        = ((n - 1)! : ℝ) * (harmonic (n - 1) : ℝ) / (((n - 1)! : ℝ) * ((n : ℝ) - 1)) := by ring_nf
      _ = (harmonic (n - 1) : ℝ) / ((n : ℝ) - 1) := mul_div_mul_left _ _ hfac
  · have hemp : {ω : OneCutSpace n | oneCutSubtreeSize ω = k} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hk
      have h2 := two_le_oneCutSubtreeSize ω
      have hle := oneCutSubtreeSize_le ω
      omega
    rw [hemp, measureReal_empty]

/-- Cut-size probabilities on `OneCutSpace n` (`2 ≤ n`) sum over `k ∈ Finset.Icc 2 n` to `1`. -/
theorem sum_oneCutMeasure_cutSubtreeSize_Icc {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Icc 2 n, (oneCutMeasure n).real {ω : OneCutSpace n | oneCutSubtreeSize ω = k} =
      1 := by
  let _instP : IsProbabilityMeasure (oneCutMeasure n) := isProbabilityMeasure_oneCutMeasure hn
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 2 n : Set ℕ)
      (fun k ↦ {ω : OneCutSpace n | oneCutSubtreeSize ω = k}) := by
    intro k₁ _ k₂ _ hne; rw [Function.onFun, Set.disjoint_left]
    exact fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  rw [← measureReal_biUnion_finset hdisj (fun _ _ ↦ measurableSet_oneCutSpace _)]
  have huniv :
      (⋃ k ∈ Finset.Icc 2 n, {ω : OneCutSpace n | oneCutSubtreeSize ω = k}) =
        Set.univ := by
    ext ω; simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨oneCutSubtreeSize ω, ⟨two_le_oneCutSubtreeSize ω, oneCutSubtreeSize_le ω⟩, rfl⟩
  rw [huniv, probReal_univ]

/-- For `2 ≤ n` and `1 ≤ ℓ ≤ n - 2`, `{oneCutRootSize = ℓ}` has strictly positive probability. -/
theorem oneCutMeasure_rootSize_pos {n ℓ : ℕ} (hn : 2 ≤ n) (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ n - 2) :
    0 < (oneCutMeasure n).real {ω : OneCutSpace n | oneCutRootSize ω = ℓ} := by
  have heq : {ω : OneCutSpace n | oneCutRootSize ω = ℓ} =
      {ω : OneCutSpace n | oneCutSubtreeSize ω = n - ℓ} := by
    ext ω; simp only [Set.mem_ofPred_eq, oneCutRootSize_def]
    have hle := oneCutSubtreeSize_le ω; omega
  have hk : 2 ≤ n - ℓ ∧ n - ℓ < n := ⟨by omega, by omega⟩
  rw [heq, oneCutMeasure_cutSubtreeSize_eq hn (n - ℓ), ite_eq_left hk]
  have hharm : (0 : ℝ) < (harmonic (n - ℓ - 1) : ℝ) :=
    lt_of_lt_of_le (Real.log_pos (by exact_mod_cast (by omega : 1 < n - ℓ - 1 + 1)))
      (log_add_one_le_harmonic (n - ℓ - 1))
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hnl0 : (0 : ℝ) < ((n - ℓ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  positivity

/-- Totalized canonical relabeling $\Phi(T_n^{\mathrm{root}}) \in I_\ell$ (`1 ≤ ℓ`) on
`OneCutSpace n`, agreeing with `oneCutRootRelabeledOpt ℓ ω` whenever `oneCutRootSize ω = ℓ`. -/
noncomputable def oneCutRootRelabeledMap {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (ω : OneCutSpace n) :
    RecursiveTree ℓ :=
  (oneCutRootRelabeledOpt ℓ ω).getD (Classical.choice (nonempty_recursiveTree hℓ))

/-- When `oneCutRootSize ω = ℓ` (`1 ≤ ℓ`), `oneCutRootRelabeledOpt ℓ ω` equals
`some (oneCutRootRelabeledMap hℓ ω)`. -/
theorem oneCutRootRelabeledOpt_eq_some_map {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) {ω : OneCutSpace n}
    (hsz : oneCutRootSize ω = ℓ) :
    oneCutRootRelabeledOpt ℓ ω = some (oneCutRootRelabeledMap hℓ ω) := by
  unfold oneCutRootRelabeledMap oneCutRootRelabeledOpt
  rw [dite_eq_left ⟨hℓ, hsz⟩]; rfl

/-- If `oneCutRootRelabeledOpt ℓ ω = some t''`, then `oneCutRootSize ω = ℓ` and
`oneCutRootRelabeledMap hℓ ω = t''`. -/
theorem oneCutRootSize_and_map_of_opt {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) {ω : OneCutSpace n}
    {t'' : RecursiveTree ℓ} (hopt : oneCutRootRelabeledOpt ℓ ω = some t'') :
    oneCutRootSize ω = ℓ ∧ oneCutRootRelabeledMap hℓ ω = t'' := by
  have hsz : oneCutRootSize ω = ℓ := by
    unfold oneCutRootRelabeledOpt at hopt
    by_cases hh : 1 ≤ ℓ ∧ oneCutRootSize ω = ℓ
    · exact hh.2
    · rw [dite_eq_right hh] at hopt; simp at hopt
  exact ⟨hsz, by unfold oneCutRootRelabeledMap; rw [hopt]; rfl⟩

private lemma oneCutMeasure_relabeled_root_eq_of_add {n k ℓ : ℕ} (hk2 : 2 ≤ k) (hℓ1 : 1 ≤ ℓ)
    (hkℓ : k + ℓ = n) (t'' : RecursiveTree ℓ) :
    (oneCutMeasure n).real {ω : OneCutSpace n | oneCutRootRelabeledOpt ℓ ω = some t''} =
      (n : ℝ) * (harmonic (k - 1) : ℝ) /
        (((n : ℝ) - 1) * ((k : ℝ) + 1) * (k : ℝ) * ((ℓ - 1)! : ℝ)) := by
  obtain rfl : ℓ = n - k := by omega
  exact oneCutMeasure_relabeled_root_eq hk2 (by omega) t''

/-- Splitting property (pointwise conditional form, Proposition 1.2): for `2 ≤ n`, `1 ≤ ℓ ≤ n - 2`,
and any `t'' : RecursiveTree ℓ`, conditionally on `oneCutRootSize = ℓ` the event
`oneCutRootRelabeledOpt ℓ = some t''` has uniform mass
`((ℓ - 1)! : ℝ)⁻¹ = (rrtMeasure ℓ).real {t''}`. -/
theorem cond_oneCutMeasure_relabeled_root_eq {n ℓ : ℕ} (hn : 2 ≤ n) (hℓ1 : 1 ≤ ℓ)
    (hℓn : ℓ ≤ n - 2) (t'' : RecursiveTree ℓ) :
    (ProbabilityTheory.cond (oneCutMeasure n)
      {ω : OneCutSpace n | oneCutRootSize ω = ℓ}).real
        {ω : OneCutSpace n | oneCutRootRelabeledOpt ℓ ω = some t''} =
      (rrtMeasure ℓ).real {t''} := by
  have hsub : {ω : OneCutSpace n | oneCutRootRelabeledOpt ℓ ω = some t''} ⊆
      {ω : OneCutSpace n | oneCutRootSize ω = ℓ} := fun ω hω ↦ by
    change oneCutRootRelabeledOpt ℓ ω = some t'' at hω
    unfold oneCutRootRelabeledOpt at hω
    by_cases hh : 1 ≤ ℓ ∧ oneCutRootSize ω = ℓ
    · exact hh.2
    · rw [dite_eq_right hh] at hω; simp at hω
  rw [ProbabilityTheory.cond_real_of_subset (measurableSet_oneCutSpace _) hsub]
  have heq_root : {ω : OneCutSpace n | oneCutRootSize ω = ℓ} =
      {ω : OneCutSpace n | oneCutSubtreeSize ω = n - ℓ} := by
    ext ω; simp only [Set.mem_ofPred_eq, oneCutRootSize_def]
    have hle := oneCutSubtreeSize_le ω; omega
  have hk : 2 ≤ n - ℓ ∧ n - ℓ < n := ⟨by omega, by omega⟩
  rw [heq_root, oneCutMeasure_cutSubtreeSize_eq hn (n - ℓ), ite_eq_left hk,
    oneCutMeasure_relabeled_root_eq_of_add (k := n - ℓ) (by omega) hℓ1 (by omega) t'',
    rrtMeasure_singleton hℓ1 t'']
  have hden_ne : (n : ℝ) * (harmonic (n - ℓ - 1) : ℝ) /
      (((n : ℝ) - 1) * ((n - ℓ : ℕ) + 1 : ℝ) * (n - ℓ : ℕ)) ≠ 0 := by
    have hpos := oneCutMeasure_rootSize_pos hn hℓ1 hℓn
    rw [heq_root, oneCutMeasure_cutSubtreeSize_eq hn (n - ℓ), ite_eq_left hk] at hpos
    exact hpos.ne'
  have hfac : ((ℓ - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  set A := (n : ℝ) * (harmonic (n - ℓ - 1) : ℝ)
  set B := ((n : ℝ) - 1) * ((n - ℓ : ℕ) + 1 : ℝ) * (n - ℓ : ℕ)
  have hB : B ≠ 0 := fun h0 ↦ hden_ne (by rw [h0, div_zero])
  have hA : A ≠ 0 := fun h0 ↦ hden_ne (by rw [h0, zero_div])
  field_simp

/-- Splitting property (measure pushforward form, Proposition 1.2): for `2 ≤ n` and
`1 ≤ ℓ ≤ n - 2`, conditionally on `{oneCutRootSize = ℓ}`, the pushforward of `oneCutMeasure n`
under `oneCutRootRelabeledMap hℓ1` equals `rrtMeasure ℓ`. -/
theorem map_cond_oneCutMeasure_root_eq_rrtMeasure {n ℓ : ℕ} (hn : 2 ≤ n) (hℓ1 : 1 ≤ ℓ)
    (hℓn : ℓ ≤ n - 2) :
    (ProbabilityTheory.cond (oneCutMeasure n)
      {ω : OneCutSpace n | oneCutRootSize ω = ℓ}).map (oneCutRootRelabeledMap hℓ1) =
      rrtMeasure ℓ := by
  let μc := ProbabilityTheory.cond (oneCutMeasure n) {ω : OneCutSpace n | oneCutRootSize ω = ℓ}
  let _instP1 : IsProbabilityMeasure (oneCutMeasure n) := isProbabilityMeasure_oneCutMeasure hn
  have hpos := oneCutMeasure_rootSize_pos hn hℓ1 hℓn
  have hne0 : (oneCutMeasure n) {ω : OneCutSpace n | oneCutRootSize ω = ℓ} ≠ 0 :=
    fun h0 ↦ hpos.ne' (by simp [Measure.real, h0])
  let _instPc : IsProbabilityMeasure μc := ProbabilityTheory.cond_isProbabilityMeasure hne0
  let _instPr : IsProbabilityMeasure (rrtMeasure ℓ) := isProbabilityMeasure_rrtMeasure hℓ1
  have hmeas : Measurable (oneCutRootRelabeledMap (n := n) hℓ1) :=
    fun _ _ ↦ measurableSet_oneCutSpace _
  refine Measure.ext_of_singleton fun t'' ↦ ?_
  have hfin1 : (μc.map (oneCutRootRelabeledMap hℓ1)) {t''} ≠ ⊤ := measure_ne_top _ _
  have hfin2 : (rrtMeasure ℓ) {t''} ≠ ⊤ := measure_ne_top _ _
  rw [← ENNReal.toReal_eq_toReal_iff' hfin1 hfin2,
    Measure.map_apply hmeas (measurableSet_singleton t'')]
  have hinter : {ω : OneCutSpace n | oneCutRootSize ω = ℓ} ∩
      oneCutRootRelabeledMap hℓ1 ⁻¹' {t''} =
      {ω : OneCutSpace n | oneCutRootSize ω = ℓ} ∩
        {ω : OneCutSpace n | oneCutRootRelabeledOpt ℓ ω = some t''} := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
      oneCutRootRelabeledMap]
    refine ⟨fun ⟨hsz, hget⟩ ↦ ⟨hsz, ?_⟩, fun ⟨hsz, hopt⟩ ↦ ⟨hsz, by simp [hopt]⟩⟩
    unfold oneCutRootRelabeledOpt at hget ⊢
    rw [dite_eq_left ⟨hℓ1, hsz⟩] at hget ⊢
    simpa using hget
  have hcond_eq : μc (oneCutRootRelabeledMap hℓ1 ⁻¹' {t''}) =
      μc {ω : OneCutSpace n | oneCutRootRelabeledOpt ℓ ω = some t''} := by
    rw [ProbabilityTheory.cond_apply (measurableSet_oneCutSpace _),
      ProbabilityTheory.cond_apply (measurableSet_oneCutSpace _), hinter]
  rw [hcond_eq, ← Measure.real_def, ← Measure.real_def]
  exact cond_oneCutMeasure_relabeled_root_eq hn hℓ1 hℓn t''


end Papers.arxiv_2408_05168
