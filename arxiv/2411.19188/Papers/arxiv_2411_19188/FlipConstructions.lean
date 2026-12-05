module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex S. A. Alochukwu, Audace A. V.
   Dossou-Olory, Fadekemi J. Osaye, Valisoa R. M. Rakotonarivo, Shashank Ravichandran, Sarah J.
   Selkirk, Hua Wang, Hays Whitlatch, "Characterization of Trees with Maximum Security",
   arXiv:2411.19188, https://arxiv.org/abs/2411.19188, DOI:
   https://doi.org/10.46298/dmtcs.14872. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19188.AlmostCompleteTree
public import Papers.arxiv_2411_19188.SwitchingLemmas

/-!
# Flip Constructions (`prop:flips`) and Concrete Tree Examples

Formalization of Proposition 11 (`prop:flips`), Remark 12, and figure checks (`fig:rank-examples`,
`fig:maxbin`) for Alochukwu et al., *Characterization of Trees with Maximum Security*
(`arXiv:2411.19188`, DMTCS vol. 28:2, 2026), under standard Lean axioms.

## Main declarations
- `children_binaryPowerTree_spineVertex`, `children_binaryPowerTree_block`,
  `disjoint_sector_binaryPowerTree_blockRoot`,
  `disjoint_sector_binaryPowerTree_spineVertex_blockRoot`
- `isProperBinaryTree_binaryPowerTree_flipSubtrees`, `numRootedLeaves_binaryPowerTree_flipSubtrees`,
  `security_binaryPowerTree_flipSubtrees`, `isProperBinaryTree_binaryPowerTree_flipSpine`,
  `numRootedLeaves_binaryPowerTree_flipSpine`, `security_binaryPowerTree_flipSpine`
- `propFlips_seven_witness`, `nonIso_propFlips_seven`, `numProtected_graftRoot`,
  `numProtected_perfectBinaryTree`, `figRankExamplesTree_invariants`, `figMaxbin_seven_trees`,
  `nonIso_figMaxbin_seven_trees`

## Source correspondence & errata
Section 1 (`fig:rank-examples`, L180–218, L247); Section 2 (`fig:maxbin`, L256–323; `prop:flips`,
L1142–1149; Remark 12, L1401–1403). Errata: None.
-/

public section
namespace Papers.arxiv_2411_19188
open SimpleGraph

/-! ### 1. Distances, Children, and Sector Disjointness on `binaryPowerTree L` -/
section BinaryPowerTreeChildren
open PerfectBinaryTreeVertex (treeDist_triangle treeDist_eq_one_iff_adj treeDist_root_left
  depth_root adj_parent_of_ne_root depth_parent_of_ne_root depth_pos_of_ne_root)

private def bptDistRoot (L : List ℕ) : BinaryPowerTreeVertex L → ℕ
  | .block j u => (L.length - 1) - j.val + (if j.val = 0 then 0 else 1) + u.depth
  | .spine j _ => (L.length - 1) - j.val

private theorem dist_eq_of_unitStep {V : Type*} {G : SimpleGraph V} {r : V}
    (hconn : G.Connected) (d : V → ℕ) (hr : d r = 0) (hlip : ∀ u v, G.Adj u v → d v ≤ d u + 1)
    (hpred : ∀ v, v ≠ r → ∃ u, G.Adj u v ∧ d v = d u + 1) (v : V) : G.dist r v = d v := by
  classical
  have hwalk : ∀ n v, d v = n → ∃ w : G.Walk r v, w.length = n := fun n ↦ by
    induction n with
    | zero => exact fun v hv ↦ if hvr : v = r then hvr ▸ ⟨.nil, rfl⟩ else
      let ⟨_, _, hu⟩ := hpred v hvr; by omega
    | succ n ih => exact fun v hv ↦ if hvr : v = r then by subst hvr; omega else
      let ⟨u, huv, hu⟩ := hpred v hvr; let ⟨w, hw⟩ := ih u (by omega)
      ⟨w.concat huv, by simp [hw]⟩
  have hwl : ∀ {a b} (q : G.Walk a b), d b ≤ d a + q.length := fun q ↦ by
    induction q with | nil => simp | cons h _ ih => have := hlip _ _ h; simp; omega
  obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist r v
  have := hwl w; rw [hr, zero_add, hw] at this
  exact le_antisymm (let ⟨w', hw'⟩ := hwalk (d v) v rfl; hw' ▸ dist_le w') this

private theorem dist_binaryPowerTree_root_eq {L : List ℕ} (hL : L ≠ [])
    (x : BinaryPowerTreeVertex L) :
    (binaryPowerTree L).dist (binaryPowerTreeRoot L hL) x = bptDistRoot L x := by
  have hLpos := List.length_pos_of_ne_nil hL
  refine dist_eq_of_unitStep (isProperBinaryTree_binaryPowerTree hL).isTree.connected
    (bptDistRoot L) ?_ ?_ ?_ x
  · rw [binaryPowerTreeRoot_def, spineVertex_def]; split_ifs with h0
    exacts [by simp [bptDistRoot],
      by dsimp at h0; simp [bptDistRoot, show L.length - 1 = 0 by omega]]
  · intro a b hab; rcases a with ⟨i, u⟩ | ⟨i, hi⟩ <;> rcases b with ⟨j, v⟩ | ⟨j, hj⟩
    · obtain ⟨rfl, huv⟩ := binaryPowerTree_adj_block_block.mp hab
      have h1 := treeDist_triangle .root u v; rw [treeDist_eq_one_iff_adj.mpr huv] at h1
      simp only [bptDistRoot, treeDist_root_left] at h1 ⊢; omega
    · have hiL := i.isLt; have hjL := j.isLt
      rcases binaryPowerTree_adj_block_spine.mp hab with ⟨rfl, rfl | ⟨hj1, hi0⟩⟩ <;>
        simp [bptDistRoot] <;> split_ifs <;> omega
    · have hiL := i.isLt; have hjL := j.isLt
      rcases binaryPowerTree_adj_spine_block.mp hab with ⟨rfl, rfl | ⟨hi1, hj0⟩⟩ <;>
        simp [bptDistRoot] <;> split_ifs <;> omega
    · rw [binaryPowerTree_adj_spine_spine] at hab; have := i.isLt; have := j.isLt
      simp only [bptDistRoot]; omega
  · intro v hv; rcases v with ⟨j, u⟩ | ⟨j, hj⟩
    · by_cases hu : u = .root
      · subst hu; by_cases hj0 : j.val = 0
        · have hlen : 1 < L.length := by
            by_contra hle; apply hv; rw [binaryPowerTreeRoot_def,
              spineVertex_of_val_eq_zero (by dsimp; omega), blockRoot_def]
            exact congrArg (BinaryPowerTreeVertex.block · .root) (Fin.ext (by dsimp; omega))
          exact ⟨.spine ⟨1, hlen⟩ Nat.one_pos, binaryPowerTree_adj_spine_block.mpr ⟨rfl,
            Or.inr ⟨rfl, hj0⟩⟩, by simp [bptDistRoot, hj0]; omega⟩
        · exact ⟨.spine j (Nat.pos_of_ne_zero hj0), binaryPowerTree_adj_spine_block.mpr
            ⟨rfl, Or.inl rfl⟩, by simp [bptDistRoot, hj0]⟩
      · have := depth_parent_of_ne_root hu; have := depth_pos_of_ne_root hu
        exact ⟨.block j u.parent, binaryPowerTree_adj_block_block.mpr
          ⟨rfl, (adj_parent_of_ne_root hu).symm⟩, by simp [bptDistRoot]; omega⟩
    · have hjlt : j.val < L.length - 1 := by
        by_contra hge; apply hv; rw [binaryPowerTreeRoot_def,
          spineVertex_of_pos (by dsimp; omega)]
        congr 1; exact Fin.ext (by have := j.isLt; dsimp; omega)
      exact ⟨.spine ⟨j.val + 1, by omega⟩ (Nat.succ_pos _),
        binaryPowerTree_adj_spine_spine.mpr (Or.inr rfl), by simp [bptDistRoot]; omega⟩

/-- Distance from `binaryPowerTreeRoot L hL` to `spineVertex L j` in `binaryPowerTree L`. -/
theorem dist_binaryPowerTree_root_spineVertex {L : List ℕ} (hL : L ≠ []) (j : Fin L.length) :
    (binaryPowerTree L).dist (binaryPowerTreeRoot L hL) (spineVertex L j) =
      (L.length - 1) - j.val := by
  rw [dist_binaryPowerTree_root_eq hL, spineVertex_def]; split_ifs
  exacts [rfl, by simp [bptDistRoot, show j.val = 0 by omega]]

/-- Distance from `binaryPowerTreeRoot L hL` to `.block j u` in `binaryPowerTree L`. -/
theorem dist_binaryPowerTree_root_block {L : List ℕ} (hL : L ≠ []) (j : Fin L.length)
    (u : PerfectBinaryTreeVertex (L.get j)) :
    (binaryPowerTree L).dist (binaryPowerTreeRoot L hL) (.block j u) =
      (L.length - 1) - j.val + (if j.val = 0 then 0 else 1) + u.depth :=
  dist_binaryPowerTree_root_eq hL (.block j u)

/-- Distance from `binaryPowerTreeRoot L hL` to `blockRoot L j` in `binaryPowerTree L`. -/
theorem dist_binaryPowerTree_root_blockRoot {L : List ℕ} (hL : L ≠ []) (j : Fin L.length) :
    (binaryPowerTree L).dist (binaryPowerTreeRoot L hL) (blockRoot L j) =
      (L.length - 1) - j.val + (if j.val = 0 then 0 else 1) := by
  rw [blockRoot_def, dist_binaryPowerTree_root_block]; simp

/-- Children of `spineVertex L i` (`0 < i.val`) in `binaryPowerTree L`. -/
theorem children_binaryPowerTree_spineVertex {L : List ℕ} (hL : L ≠ []) {i : Fin L.length}
    (hi : 0 < i.val) :
    (isProperBinaryTree_binaryPowerTree hL).isTree.children (binaryPowerTreeRoot L hL)
        (spineVertex L i) =
      {spineVertex L ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩,
        blockRoot L i} := by
  ext y; rw [IsTree.mem_children_iff,
    (isProperBinaryTree_binaryPowerTree hL).isTree.isChild_iff_adj_and_dist_eq]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; have hiLt := i.isLt; constructor
  · rw [spineVertex_of_pos hi]; simp_rw [dist_binaryPowerTree_root_eq hL]
    rcases y with ⟨j, v⟩ | ⟨j, hj⟩
    · rw [binaryPowerTree_adj_spine_block]; rintro ⟨⟨rfl, hij | ⟨hi1, hj0⟩⟩, _⟩
      · subst hij; right; rw [blockRoot_def]
      · left; rw [spineVertex_of_val_eq_zero (by simp [hi1]), blockRoot_def]
        exact congrArg (BinaryPowerTreeVertex.block · .root) (Fin.ext (by simp [hi1, hj0]))
    · rw [binaryPowerTree_adj_spine_spine]; simp only [bptDistRoot]; rintro ⟨hij | hji, _⟩
      · omega
      · left; rw [spineVertex_of_pos (by dsimp; omega)]
        congr 1; exact Fin.ext (by dsimp; omega)
  · rintro (rfl | rfl)
    · rw [binaryPowerTree_adj_spineVertex_spineVertex, dist_binaryPowerTree_root_spineVertex,
        dist_binaryPowerTree_root_spineVertex]; exact ⟨Or.inr (by dsimp; omega), by dsimp; omega⟩
    · rw [binaryPowerTree_adj_spineVertex_blockRoot, dist_binaryPowerTree_root_spineVertex,
        dist_binaryPowerTree_root_blockRoot]; exact ⟨Or.inl ⟨hi, rfl⟩, by simp [Nat.ne_of_gt hi]⟩

/-- Children of `.block i u` in `binaryPowerTree L`. -/
theorem children_binaryPowerTree_block {L : List ℕ} (hL : L ≠ []) (i : Fin L.length)
    (u : PerfectBinaryTreeVertex (L.get i)) :
    (isProperBinaryTree_binaryPowerTree hL).isTree.children (binaryPowerTreeRoot L hL)
        (.block i u) = (.block i) '' (isTree_perfectBinaryTree (L.get i)).children .root u := by
  ext y; rw [IsTree.mem_children_iff,
    (isProperBinaryTree_binaryPowerTree hL).isTree.isChild_iff_adj_and_dist_eq]
  simp_rw [dist_binaryPowerTree_root_eq hL]; rcases y with ⟨j, v⟩ | ⟨j, hj⟩
  · rw [binaryPowerTree_adj_block_block]; simp only [Set.mem_image, IsTree.mem_children_iff,
      (isTree_perfectBinaryTree (L.get i)).isChild_iff_adj_and_dist_eq,
      dist_perfectBinaryTree_root, bptDistRoot]
    exact ⟨by rintro ⟨⟨rfl, huv⟩, _⟩; exact ⟨v, ⟨huv, by omega⟩, rfl⟩,
      by rintro ⟨w, ⟨huw, _⟩, hEq⟩; cases hEq; exact ⟨⟨rfl, huw⟩, by omega⟩⟩
  · rw [binaryPowerTree_adj_block_spine]; simp only [Set.mem_image, IsTree.mem_children_iff,
      bptDistRoot, reduceCtorEq, and_false, exists_false, iff_false, not_and]
    rintro ⟨rfl, hij | ⟨hj1, hi0⟩⟩; · subst hij; have := j.isLt; simp [Nat.ne_of_gt hj]; omega
    · have := j.isLt; simp [hi0, hj1]

private theorem bpt_spineVertex_ne_blockRoot {L : List ℕ} {i j : Fin L.length} (hi : 0 < i.val) :
    spineVertex L i ≠ blockRoot L j := fun h ↦ by
  rw [spineVertex_of_pos hi, blockRoot_def] at h; nomatch h
private theorem bpt_sector_ind {L : List ℕ} (hL : L ≠ []) (v : BinaryPowerTreeVertex L)
    {P : BinaryPowerTreeVertex L → Prop} (hbase : P v)
    (hstep : ∀ p z, (isProperBinaryTree_binaryPowerTree hL).isTree.IsChild
      (binaryPowerTreeRoot L hL) p z → P p → P z) {z : BinaryPowerTreeVertex L}
    (hz : z ∈ (isProperBinaryTree_binaryPowerTree hL).isTree.sector
      (binaryPowerTreeRoot L hL) v) : P z := by
  let ht := (isProperBinaryTree_binaryPowerTree hL).isTree; let r := binaryPowerTreeRoot L hL
  suffices h : ∀ d z, (binaryPowerTree L).dist r z = d → z ∈ ht.sector r v → P z from h _ z rfl hz
  intro d; induction d using Nat.strong_induction_on with | ind d ih =>
  intro z hdz hzs; if hzv : z = v then exact hzv ▸ hbase else
    have hzr : z ≠ r := fun h ↦ hzv ((ht.isAncestor_root_iff.mp (h ▸ hzs)).symm)
    have hpar := ht.isChild_treeParent hzr; have := hpar.vertexLength_eq
    rw [vertexLength_def, vertexLength_def] at this; exact hstep _ _ hpar (ih _ (by omega) _ rfl
      (((ht.isAncestor_iff_eq_or_isAncestor_treeParent hzr).mp hzs).resolve_left (Ne.symm hzv)))
private theorem mem_sector_blockRoot_imp {L : List ℕ} (hL : L ≠ []) (i : Fin L.length)
    {z : BinaryPowerTreeVertex L} (hz : z ∈ (isProperBinaryTree_binaryPowerTree hL).isTree.sector
      (binaryPowerTreeRoot L hL) (blockRoot L i)) :
    ∃ u : PerfectBinaryTreeVertex (L.get i), z = .block i u :=
  bpt_sector_ind hL (blockRoot L i) (P := fun w ↦ ∃ u, w = .block i u)
    ⟨.root, blockRoot_def L i⟩ (fun _ _ hc ⟨u, hu⟩ ↦ by
      rw [← IsTree.mem_children_iff, hu, children_binaryPowerTree_block] at hc
      obtain ⟨v, _, rfl⟩ := hc; exact ⟨v, rfl⟩) hz
private def bptIdx {L : List ℕ} : BinaryPowerTreeVertex L → ℕ | .block j _ | .spine j _ => j.val

/-- Sectors at distinct `blockRoot`s in `binaryPowerTree L` are disjoint. -/
theorem disjoint_sector_binaryPowerTree_blockRoot {L : List ℕ} (hL : L ≠ [])
    {i j : Fin L.length} (hij : i ≠ j) :
    Disjoint ((isProperBinaryTree_binaryPowerTree hL).isTree.sector
        (binaryPowerTreeRoot L hL) (blockRoot L i))
      ((isProperBinaryTree_binaryPowerTree hL).isTree.sector
        (binaryPowerTreeRoot L hL) (blockRoot L j)) :=
  Set.disjoint_left.mpr fun _ hxi hxj ↦ by
    obtain ⟨_, rfl⟩ := mem_sector_blockRoot_imp hL i hxi
    obtain ⟨_, hv⟩ := mem_sector_blockRoot_imp hL j hxj; cases hv; exact hij rfl

/-- Sectors at `spineVertex L i` and `blockRoot L j` are disjoint whenever `i.val < j.val`. -/
theorem disjoint_sector_binaryPowerTree_spineVertex_blockRoot {L : List ℕ} (hL : L ≠ [])
    {i j : Fin L.length} (hij : i.val < j.val) :
    Disjoint ((isProperBinaryTree_binaryPowerTree hL).isTree.sector
        (binaryPowerTreeRoot L hL) (spineVertex L i))
      ((isProperBinaryTree_binaryPowerTree hL).isTree.sector
        (binaryPowerTreeRoot L hL) (blockRoot L j)) :=
  Set.disjoint_left.mpr fun z hzi hzj ↦ by
    have hidx (k : Fin L.length) : bptIdx (spineVertex L k) = k.val := by
      rw [spineVertex_def]; split_ifs <;> rfl
    have hle : bptIdx z ≤ i.val := bpt_sector_ind hL (spineVertex L i)
      (P := fun w ↦ bptIdx w ≤ i.val) (by rw [hidx]) (fun p w hc hp ↦ by
        rcases p with ⟨k, u⟩ | ⟨k, hk⟩
        · rw [← IsTree.mem_children_iff, children_binaryPowerTree_block] at hc
          obtain ⟨_, _, rfl⟩ := hc; exact hp
        · rw [← IsTree.mem_children_iff, ← spineVertex_of_pos hk,
            children_binaryPowerTree_spineVertex hL hk] at hc
          rcases hc with rfl | rfl; exacts [(hidx _).symm ▸ le_trans (Nat.sub_le _ _) hp,
            by simpa [bptIdx, blockRoot_def] using hp]) hzi
    obtain ⟨_, rfl⟩ := mem_sector_blockRoot_imp hL j hzj; simp only [bptIdx] at hle; omega

end BinaryPowerTreeChildren

/-! ### 2. Proposition 11 (`prop:flips`) and Remark 12 -/
section PropositionFlips

private theorem isChild_spineVertex_imp {L : List ℕ} (hL : L ≠ []) {j : Fin L.length}
    (hj : 0 < j.val) {x : BinaryPowerTreeVertex L}
    (hx : (isProperBinaryTree_binaryPowerTree hL).isTree.IsChild
      (binaryPowerTreeRoot L hL) x (spineVertex L j)) :
    ∃ hlt : j.val + 1 < L.length, x = spineVertex L ⟨j.val + 1, hlt⟩ := by
  rw [(isProperBinaryTree_binaryPowerTree hL).isTree.isChild_iff_adj_and_dist_eq,
    spineVertex_of_pos hj] at hx; simp_rw [dist_binaryPowerTree_root_eq hL] at hx
  rcases x with ⟨k, u⟩ | ⟨k, hk⟩
  · have := j.isLt; rcases binaryPowerTree_adj_block_spine.mp hx.1 with ⟨rfl, rfl | ⟨_, hk0⟩⟩ <;>
      [simp [bptDistRoot, Nat.ne_of_gt hj] at hx; simp [bptDistRoot, hk0] at hx] <;> omega
  · rw [binaryPowerTree_adj_spine_spine] at hx; simp only [bptDistRoot] at hx
    have hkj : k.val = j.val + 1 := by have := j.isLt; have := k.isLt; omega
    exact ⟨hkj ▸ k.isLt, by
      rw [spineVertex_of_pos (Nat.succ_pos j.val)]; congr 1; exact Fin.ext hkj⟩
private theorem flip_pa_ne_pb {L : List ℕ} (idx : Fin L.length) (hlt : idx.val + 1 < L.length) :
    spineVertex L idx ≠ spineVertex L ⟨idx.val + 1, hlt⟩ := fun h ↦ by
  have := Fin.ext_iff.mp (spineVertex_inj.mp h); dsimp at this; omega
private noncomputable def flipShiftedRank {L : List ℕ} (hL : L ≠ []) (idx : Fin L.length)
    (hlt : idx.val + 1 < L.length) (x : BinaryPowerTreeVertex L) : ℕ :=
  if x = spineVertex L idx then L.get idx
  else if x = spineVertex L ⟨idx.val + 1, hlt⟩ then L.get idx + 1
  else protectionNumber (isProperBinaryTree_binaryPowerTree hL).isTree (binaryPowerTreeRoot L hL) x
private theorem flipShiftedRank_left {L : List ℕ} (hL : L ≠ []) (idx : Fin L.length)
    (hlt : idx.val + 1 < L.length) : flipShiftedRank hL idx hlt (spineVertex L idx) = L.get idx :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h
private theorem flipShiftedRank_right {L : List ℕ} (hL : L ≠ []) (idx : Fin L.length)
    (hlt : idx.val + 1 < L.length) :
    flipShiftedRank hL idx hlt (spineVertex L ⟨idx.val + 1, hlt⟩) = L.get idx + 1 :=
  (ite_eq_right_iff.mpr fun h ↦ absurd h (flip_pa_ne_pb idx hlt).symm).trans
    (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
private theorem flipShiftedRank_of_ne {L : List ℕ} (hL : L ≠ []) (idx : Fin L.length)
    (hlt : idx.val + 1 < L.length) {x : BinaryPowerTreeVertex L} (hx1 : x ≠ spineVertex L idx)
    (hx2 : x ≠ spineVertex L ⟨idx.val + 1, hlt⟩) : flipShiftedRank hL idx hlt x =
    protectionNumber (isProperBinaryTree_binaryPowerTree hL).isTree (binaryPowerTreeRoot L hL) x :=
  (ite_eq_right_iff.mpr fun h ↦ absurd h hx1).trans (ite_eq_right_iff.mpr fun h ↦ absurd h hx2)
private theorem flipShiftedRank_blockRoot {L : List ℕ} (hL : L ≠ []) (hdec : L.Pairwise (· > ·))
    (idx : Fin L.length) (h1 : 1 ≤ idx.val) (hlt : idx.val + 1 < L.length) (j : Fin L.length) :
    flipShiftedRank hL idx hlt (blockRoot L j) = L.get j :=
  (flipShiftedRank_of_ne hL idx hlt (bpt_spineVertex_ne_blockRoot h1).symm
    (bpt_spineVertex_ne_blockRoot (by dsimp; omega)).symm).trans
    (protectionNumber_binaryPowerTree_blockRoot hL hdec j)
private theorem le_flipShiftedRank_spineVertex_pred {L : List ℕ} (hL : L ≠ [])
    (hdec : L.Pairwise (· > ·)) (idx : Fin L.length) (h1 : 1 ≤ idx.val)
    (hlt : idx.val + 1 < L.length) : L.get idx + 1 ≤ flipShiftedRank hL idx hlt
      (spineVertex L ⟨idx.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) idx.isLt⟩) := by
  let im1 : Fin L.length := ⟨idx.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) idx.isLt⟩
  rw [flipShiftedRank_of_ne hL idx hlt
      (mt spineVertex_inj.mp (Fin.ne_of_val_ne (by dsimp [im1]; omega)))
      (mt spineVertex_inj.mp (Fin.ne_of_val_ne (by dsimp [im1]; omega))),
    protectionNumber_binaryPowerTree_spineVertex hL hdec im1]
  have : L.get idx < L.get im1 := by
    rw [List.get_eq_getElem, List.get_eq_getElem]
    exact List.pairwise_iff_getElem.mp hdec _ _ im1.isLt idx.isLt (by dsimp [im1]; omega)
  split_ifs <;> omega
private theorem flip_ch_right {L : List ℕ} (hL : L ≠ []) (idx : Fin L.length)
    (hlt : idx.val + 1 < L.length) :
    (isProperBinaryTree_binaryPowerTree hL).isTree.children (binaryPowerTreeRoot L hL)
        (spineVertex L ⟨idx.val + 1, hlt⟩) =
      {blockRoot L ⟨idx.val + 1, hlt⟩, spineVertex L idx} := by
  rw [children_binaryPowerTree_spineVertex hL (by simp), Set.pair_comm]; rfl
private theorem flipSubtrees_ch_left {L : List ℕ} (hL : L ≠ []) (idx : Fin L.length)
    (h1 : 1 ≤ idx.val) :
    (isProperBinaryTree_binaryPowerTree hL).isTree.children (binaryPowerTreeRoot L hL)
        (spineVertex L idx) =
      {blockRoot L idx,
        spineVertex L ⟨idx.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) idx.isLt⟩} := by
  rw [children_binaryPowerTree_spineVertex hL h1, Set.pair_comm]

private theorem protectionNumber_bpt_swap_right {L : List ℕ} (hL : L ≠ [])
    (hdec : L.Pairwise (· > ·)) (idx : Fin L.length) (h1 : 1 ≤ idx.val)
    (hlt : idx.val + 1 < L.length) (heq : L.get idx = L.get ⟨idx.val + 1, hlt⟩ + 1)
    {a a₁ : BinaryPowerTreeVertex L} (ha : (isProperBinaryTree_binaryPowerTree hL).isTree.children
      (binaryPowerTreeRoot L hL) (spineVertex L idx) = {a, a₁})
    (hdisj : Disjoint ((isProperBinaryTree_binaryPowerTree hL).isTree.sector
        (binaryPowerTreeRoot L hL) a) ((isProperBinaryTree_binaryPowerTree hL).isTree.sector
        (binaryPowerTreeRoot L hL) (blockRoot L ⟨idx.val + 1, hlt⟩)))
    (ha_ge : L.get idx ≤ flipShiftedRank hL idx hlt a)
    (ha₁_ge : L.get idx ≤ flipShiftedRank hL idx hlt a₁) :
    ∀ x, protectionNumber (isProperBinaryTree_swapSubtrees (isProperBinaryTree_binaryPowerTree hL)
        ha (flip_ch_right hL idx hlt) (flip_pa_ne_pb idx hlt) hdisj).isTree
        (binaryPowerTreeRoot L hL) x = flipShiftedRank hL idx hlt x := by
  let hT := isProperBinaryTree_binaryPowerTree hL; let r := binaryPowerTreeRoot L hL
  let ht := hT.isTree; let vi := spineVertex L idx; let vi1 := spineVertex L ⟨idx.val + 1, hlt⟩
  let hb := flip_ch_right hL idx hlt; let hp := flip_pa_ne_pb idx hlt
  have hL_ch := children_swapSubtrees_left hT ha hb hp hdisj
  have hR_ch := children_swapSubtrees_right hT ha hb hp hdisj
  have hleaves := rootedLeaves_swapSubtrees hT ha hb hp hdisj
  have hci1 := flipShiftedRank_blockRoot hL hdec idx h1 hlt ⟨idx.val + 1, hlt⟩
  have hpar_vi : ht.IsChild r vi1 (spineVertex L idx) := by
    rw [← IsTree.mem_children_iff, hb]; right; rfl
  have hne_vi {x y} (hx2 : x ≠ vi1) (hy : ht.IsChild r x y) : y ≠ spineVertex L idx :=
    fun h ↦ hx2 (hpar_vi.unique_parent (h ▸ hy)).symm
  have hrk_vi1 : protectionNumber ht r vi1 = L.get idx := by
    dsimp only [vi1]; rw [protectionNumber_binaryPowerTree_spineVertex hL hdec,
      ite_eq_right_iff.mpr fun h ↦ by dsimp at h; omega]; exact heq.symm
  refine protectionNumber_eq_of_step_eq (isProperBinaryTree_swapSubtrees hT ha hb hp hdisj).isTree
    r (flipShiftedRank hL idx hlt)
    (fun x hx ↦ by
      have hxl : IsRootedLeaf ht r x := by
        rwa [← mem_rootedLeaves_iff, ← hleaves, mem_rootedLeaves_iff]
      have hc : blockRoot L idx ∈ ht.children r (spineVertex L idx) := by
        rw [children_binaryPowerTree_spineVertex hL (by omega)]; simp
      rw [flipShiftedRank_of_ne hL idx hlt (fun h ↦ (isRootedLeaf_iff ht).mp (h ▸ hxl) _ hc)
        (fun h ↦ by subst h; exact (isRootedLeaf_iff ht).mp hxl _ hpar_vi)]
      exact (protectionNumber_eq_zero_iff ht).mpr hxl)
    (fun x _ c hc ↦ by
      by_cases hx1 : x = vi
      · subst hx1; rw [flipShiftedRank_left]; rw [hL_ch] at hc
        rcases hc with rfl | rfl; exacts [by rw [hci1]; omega, ha₁_ge.trans (Nat.le_add_left _ _)]
      · by_cases hx2 : x = vi1
        · subst hx2; rw [flipShiftedRank_right]; rw [hR_ch] at hc
          rcases hc with rfl | rfl <;> [skip; rw [flipShiftedRank_left]] <;> omega
        · rw [children_swapSubtrees_of_ne hT ha hb hp hdisj hx1 hx2] at hc
          have hcm := ht.mem_childrenFinset_iff.mpr hc
          have hstep : protectionNumber ht r x ≤ 1 + protectionNumber ht r c :=
            (protectionNumber_eq_one_add_inf'_children ht ⟨c, hcm⟩).symm ▸
              Nat.add_le_add_left (Finset.inf'_le (fun w ↦ protectionNumber ht r w) hcm) 1
          rw [flipShiftedRank_of_ne hL idx hlt hx1 hx2]; by_cases hc2 : c = vi1
          · rw [hc2, flipShiftedRank_right]; rw [hc2, hrk_vi1] at hstep
            exact hstep.trans (by omega)
          · rw [flipShiftedRank_of_ne hL idx hlt (hne_vi hx2 hc) hc2]; exact hstep)
    (fun x hx ↦ by
      by_cases hx1 : x = vi
      · exact ⟨blockRoot L ⟨idx.val + 1, hlt⟩, by rw [hx1, hL_ch]; left; rfl,
          by rw [hx1, flipShiftedRank_left, hci1]; omega⟩
      · by_cases hx2 : x = vi1
        · exact ⟨vi, by rw [hx2, hR_ch]; right; rfl,
            by rw [hx2, flipShiftedRank_right, flipShiftedRank_left]; omega⟩
        · have hnl : ¬IsRootedLeaf ht r x := fun h ↦ hx
            (by rwa [← mem_rootedLeaves_iff, hleaves, mem_rootedLeaves_iff])
          obtain ⟨c₀, hc₀⟩ :=
            Set.nonempty_iff_ne_empty.mpr (mt (isRootedLeaf_def ht r x).mpr hnl)
          have hne : (ht.childrenFinset r x).Nonempty := ⟨c₀, ht.mem_childrenFinset_iff.mpr hc₀⟩
          obtain ⟨c, hcm, hceq⟩ :=
            Finset.exists_mem_eq_inf' hne (fun w ↦ protectionNumber ht r w)
          have hcc := ht.mem_childrenFinset_iff.mp hcm
          have hcx : protectionNumber ht r x = 1 + protectionNumber ht r c :=
            (protectionNumber_eq_one_add_inf'_children ht hne).trans (congrArg (1 + ·) hceq)
          have hc2 : c ≠ vi1 := fun h ↦ by
            obtain ⟨hlt2, hx_eq⟩ := isChild_spineVertex_imp hL (by dsimp; omega) (h ▸ hcc)
            have hrk_x : protectionNumber ht r x = L.get ⟨idx.val + 1 + 1, hlt2⟩ + 1 := by
              rw [hx_eq, protectionNumber_binaryPowerTree_spineVertex hL hdec]; simp
            have hgt : L.get ⟨idx.val + 1, hlt⟩ > L.get ⟨idx.val + 1 + 1, hlt2⟩ := by
              rw [List.get_eq_getElem, List.get_eq_getElem]
              exact List.pairwise_iff_getElem.mp hdec _ _ hlt hlt2 (by dsimp; omega)
            rw [h, hrk_vi1, hrk_x] at hcx; omega
          refine ⟨c, by rw [children_swapSubtrees_of_ne hT ha hb hp hdisj hx1 hx2]; exact hcc, ?_⟩
          rw [flipShiftedRank_of_ne hL idx hlt hx1 hx2,
            flipShiftedRank_of_ne hL idx hlt (hne_vi hx2 hcc) hc2]
          dsimp only [ht, r] at hcx; omega)
private theorem security_eq_of_eq_flipShiftedRank {L : List ℕ} (hL : L ≠ [])
    (hdec : L.Pairwise (· > ·)) (idx : Fin L.length) (h1 : 1 ≤ idx.val)
    (hlt : idx.val + 1 < L.length) (heq : L.get idx = L.get ⟨idx.val + 1, hlt⟩ + 1)
    {T' : SimpleGraph (BinaryPowerTreeVertex L)}
    (hT' : IsProperBinaryTree T' (binaryPowerTreeRoot L hL))
    (hrk : ∀ x, protectionNumber hT'.isTree (binaryPowerTreeRoot L hL) x =
      flipShiftedRank hL idx hlt x) :
    security hT'.isTree (binaryPowerTreeRoot L hL) =
      security (isProperBinaryTree_binaryPowerTree hL).isTree (binaryPowerTreeRoot L hL) := by
  let vi := spineVertex L idx; let vi1 := spineVertex L ⟨idx.val + 1, hlt⟩
  let rest : Finset (BinaryPowerTreeVertex L) := (Finset.univ.erase vi).erase vi1
  have hsplit (f : BinaryPowerTreeVertex L → ℕ) : ∑ v, f v = f vi + f vi1 + ∑ v ∈ rest, f v := by
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ vi), ← Finset.add_sum_erase _ f
      (Finset.mem_erase.mpr ⟨(flip_pa_ne_pb idx hlt).symm, Finset.mem_univ _⟩), add_assoc]
  have hrk_vi := protectionNumber_binaryPowerTree_spineVertex hL hdec idx
  have hrk_vi1 := protectionNumber_binaryPowerTree_spineVertex hL hdec ⟨idx.val + 1, hlt⟩
  rw [ite_eq_right_iff.mpr fun h ↦ by omega] at hrk_vi
  rw [ite_eq_right_iff.mpr fun h ↦ by dsimp at h; omega, ← heq] at hrk_vi1
  rw [security_def, security_def]; simp_rw [hrk]
  rw [hsplit (flipShiftedRank hL idx hlt), hsplit _, Finset.sum_congr (s₁ := rest) (s₂ := rest) rfl
    fun v hv ↦ flipShiftedRank_of_ne hL idx hlt (Finset.mem_erase.mp
      (Finset.mem_of_mem_erase hv)).1 (Finset.mem_erase.mp hv).1,
    flipShiftedRank_left, flipShiftedRank_right, hrk_vi, hrk_vi1]; omega

/-- Flipping blocks `c_i` and `c_{i+1}` (`1 ≤ idx.val` and `idx.val + 1 < L.length`) preserves
`IsProperBinaryTree`. -/
theorem isProperBinaryTree_binaryPowerTree_flipSubtrees {L : List ℕ} (hL : L ≠ [])
    (idx : Fin L.length) (h1 : 1 ≤ idx.val) (hlt : idx.val + 1 < L.length) :
    IsProperBinaryTree (swapSubtrees (binaryPowerTree L) (blockRoot L idx) (spineVertex L idx)
      (blockRoot L ⟨idx.val + 1, hlt⟩) (spineVertex L ⟨idx.val + 1, hlt⟩))
      (binaryPowerTreeRoot L hL) :=
  isProperBinaryTree_swapSubtrees (isProperBinaryTree_binaryPowerTree hL)
    (flipSubtrees_ch_left hL idx h1) (flip_ch_right hL idx hlt) (flip_pa_ne_pb idx hlt)
    (disjoint_sector_binaryPowerTree_blockRoot hL (Fin.ne_of_val_ne (by dsimp; omega)))

/-- Flipping blocks `c_i` and `c_{i+1}` preserves the number of rooted leaves. -/
theorem numRootedLeaves_binaryPowerTree_flipSubtrees {L : List ℕ} (hL : L ≠ [])
    (idx : Fin L.length) (h1 : 1 ≤ idx.val) (hlt : idx.val + 1 < L.length) :
    numRootedLeaves (isProperBinaryTree_binaryPowerTree_flipSubtrees hL idx h1 hlt).isTree
        (binaryPowerTreeRoot L hL) = (L.map (2 ^ ·)).sum :=
  (numRootedLeaves_swapSubtrees (isProperBinaryTree_binaryPowerTree hL)
    (flipSubtrees_ch_left hL idx h1) (flip_ch_right hL idx hlt) (flip_pa_ne_pb idx hlt)
    (disjoint_sector_binaryPowerTree_blockRoot hL (Fin.ne_of_val_ne (by dsimp; omega)))).trans
    (numRootedLeaves_binaryPowerTree hL)

private theorem ranks_flipSubtrees {L : List ℕ} (hL : L ≠ []) (hdec : L.Pairwise (· > ·))
    (idx : Fin L.length) (h1 : 1 ≤ idx.val) (hlt : idx.val + 1 < L.length)
    (heq : L.get idx = L.get ⟨idx.val + 1, hlt⟩ + 1) :
    ∀ x, protectionNumber (isProperBinaryTree_binaryPowerTree_flipSubtrees hL idx h1 hlt).isTree
        (binaryPowerTreeRoot L hL) x = flipShiftedRank hL idx hlt x :=
  protectionNumber_bpt_swap_right hL hdec idx h1 hlt heq (flipSubtrees_ch_left hL idx h1)
    (disjoint_sector_binaryPowerTree_blockRoot hL (Fin.ne_of_val_ne (by dsimp; omega)))
    (by rw [flipShiftedRank_blockRoot hL hdec idx h1 hlt idx])
    (le_trans (by omega) (le_flipShiftedRank_spineVertex_pred hL hdec idx h1 hlt))

/-- Flipping blocks `c_i` and `c_{i+1}` when `L.get idx = L.get ⟨idx.val + 1, hlt⟩ + 1` preserves
`security`. -/
theorem security_binaryPowerTree_flipSubtrees {L : List ℕ} (hL : L ≠ [])
    (hdec : L.Pairwise (· > ·)) (idx : Fin L.length) (h1 : 1 ≤ idx.val)
    (hlt : idx.val + 1 < L.length) (heq : L.get idx = L.get ⟨idx.val + 1, hlt⟩ + 1) :
    security (isProperBinaryTree_binaryPowerTree_flipSubtrees hL idx h1 hlt).isTree
        (binaryPowerTreeRoot L hL) =
      security (isProperBinaryTree_binaryPowerTree hL).isTree (binaryPowerTreeRoot L hL) :=
  security_eq_of_eq_flipShiftedRank hL hdec idx h1 hlt heq
    (isProperBinaryTree_binaryPowerTree_flipSubtrees hL idx h1 hlt)
    (ranks_flipSubtrees hL hdec idx h1 hlt heq)

/-- Flipping `v_{i-1}` and `c_{i+1}` (`1 ≤ idx.val` and `idx.val + 1 < L.length`) preserves
`IsProperBinaryTree`. -/
theorem isProperBinaryTree_binaryPowerTree_flipSpine {L : List ℕ} (hL : L ≠ [])
    (idx : Fin L.length) (h1 : 1 ≤ idx.val) (hlt : idx.val + 1 < L.length) :
    IsProperBinaryTree (swapSubtrees (binaryPowerTree L)
        (spineVertex L ⟨idx.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) idx.isLt⟩)
        (spineVertex L idx) (blockRoot L ⟨idx.val + 1, hlt⟩) (spineVertex L ⟨idx.val + 1, hlt⟩))
      (binaryPowerTreeRoot L hL) :=
  isProperBinaryTree_swapSubtrees (isProperBinaryTree_binaryPowerTree hL)
    (children_binaryPowerTree_spineVertex hL h1) (flip_ch_right hL idx hlt) (flip_pa_ne_pb idx hlt)
    (disjoint_sector_binaryPowerTree_spineVertex_blockRoot hL (by dsimp; omega))

/-- Flipping `v_{i-1}` and `c_{i+1}` preserves the number of rooted leaves. -/
theorem numRootedLeaves_binaryPowerTree_flipSpine {L : List ℕ} (hL : L ≠ [])
    (idx : Fin L.length) (h1 : 1 ≤ idx.val) (hlt : idx.val + 1 < L.length) :
    numRootedLeaves (isProperBinaryTree_binaryPowerTree_flipSpine hL idx h1 hlt).isTree
        (binaryPowerTreeRoot L hL) = (L.map (2 ^ ·)).sum :=
  (numRootedLeaves_swapSubtrees (isProperBinaryTree_binaryPowerTree hL)
    (children_binaryPowerTree_spineVertex hL h1) (flip_ch_right hL idx hlt) (flip_pa_ne_pb idx hlt)
    (disjoint_sector_binaryPowerTree_spineVertex_blockRoot hL (by dsimp; omega))).trans
    (numRootedLeaves_binaryPowerTree hL)

private theorem ranks_flipSpine {L : List ℕ} (hL : L ≠ []) (hdec : L.Pairwise (· > ·))
    (idx : Fin L.length) (h1 : 1 ≤ idx.val) (hlt : idx.val + 1 < L.length)
    (heq : L.get idx = L.get ⟨idx.val + 1, hlt⟩ + 1) :
    ∀ x, protectionNumber (isProperBinaryTree_binaryPowerTree_flipSpine hL idx h1 hlt).isTree
        (binaryPowerTreeRoot L hL) x = flipShiftedRank hL idx hlt x :=
  protectionNumber_bpt_swap_right hL hdec idx h1 hlt heq
    (children_binaryPowerTree_spineVertex hL h1)
    (disjoint_sector_binaryPowerTree_spineVertex_blockRoot hL (by dsimp; omega))
    (le_trans (by omega) (le_flipShiftedRank_spineVertex_pred hL hdec idx h1 hlt))
    (by rw [flipShiftedRank_blockRoot hL hdec idx h1 hlt idx])

/-- Flipping `v_{i-1}` and `c_{i+1}` when `L.get idx = L.get ⟨idx.val + 1, hlt⟩ + 1` preserves
`security`. -/
theorem security_binaryPowerTree_flipSpine {L : List ℕ} (hL : L ≠ [])
    (hdec : L.Pairwise (· > ·)) (idx : Fin L.length) (h1 : 1 ≤ idx.val)
    (hlt : idx.val + 1 < L.length) (heq : L.get idx = L.get ⟨idx.val + 1, hlt⟩ + 1) :
    security (isProperBinaryTree_binaryPowerTree_flipSpine hL idx h1 hlt).isTree
        (binaryPowerTreeRoot L hL) =
      security (isProperBinaryTree_binaryPowerTree hL).isTree (binaryPowerTreeRoot L hL) :=
  security_eq_of_eq_flipShiftedRank hL hdec idx h1 hlt heq
    (isProperBinaryTree_binaryPowerTree_flipSpine hL idx h1 hlt)
    (ranks_flipSpine hL hdec idx h1 hlt heq)

/-- Subtree-flip security equals the closed-form maximum when `IsBinaryPowerRep L ℓ`. -/
theorem security_binaryPowerTree_flipSubtrees_of_isBinaryPowerRep {L : List ℕ} {ℓ : ℕ}
    (hL : L ≠ []) (hrep : IsBinaryPowerRep L ℓ) (idx : Fin L.length) (h1 : 1 ≤ idx.val)
    (hlt : idx.val + 1 < L.length) (heq : L.get idx = L.get ⟨idx.val + 1, hlt⟩ + 1) :
    security (isProperBinaryTree_binaryPowerTree_flipSubtrees hL idx h1 hlt).isTree
        (binaryPowerTreeRoot L hL) = 2 * (ℓ - Nat.log 2 ℓ - 1) + numBinaryZeros ℓ := by
  obtain rfl := eq_binaryPowerRep_of_isBinaryPowerRep hrep
  exact (security_binaryPowerTree_flipSubtrees hL (isBinaryPowerRep_iff.mp hrep).1 idx h1 hlt
    heq).trans (security_binaryPowerTree_binaryPowerRep (binaryPowerRep_ne_nil_iff.mp hL))

/-- Spine-flip security equals the closed-form maximum when `IsBinaryPowerRep L ℓ`. -/
theorem security_binaryPowerTree_flipSpine_of_isBinaryPowerRep {L : List ℕ} {ℓ : ℕ}
    (hL : L ≠ []) (hrep : IsBinaryPowerRep L ℓ) (idx : Fin L.length) (h1 : 1 ≤ idx.val)
    (hlt : idx.val + 1 < L.length) (heq : L.get idx = L.get ⟨idx.val + 1, hlt⟩ + 1) :
    security (isProperBinaryTree_binaryPowerTree_flipSpine hL idx h1 hlt).isTree
        (binaryPowerTreeRoot L hL) = 2 * (ℓ - Nat.log 2 ℓ - 1) + numBinaryZeros ℓ := by
  obtain rfl := eq_binaryPowerRep_of_isBinaryPowerRep hrep
  exact (security_binaryPowerTree_flipSpine hL (isBinaryPowerRep_iff.mp hrep).1 idx h1 hlt
    heq).trans (security_binaryPowerTree_binaryPowerRep (binaryPowerRep_ne_nil_iff.mp hL))

end PropositionFlips

/-! ### 3. Non-Isomorphic `ℓ = 7` Witnesses and Concrete Figure Checks -/
section WitnessAndFigures

private theorem numProtected_eq_sum {W : Type*} {T : SimpleGraph W} [Fintype W]
    (hT : T.IsTree) (r : W) (l : ℕ) :
    numProtected hT r l = ∑ v : W, if l ≤ protectionNumber hT r v then 1 else 0 := by
  classical
  rw [numProtected_def, show (Set.toFinite {v | IsProtected hT r l v}).toFinset =
    Finset.univ.filter fun v ↦ l ≤ protectionNumber hT r v from by ext; simp, Finset.card_filter]

/-- Number of `l`-protected vertices in `graftRoot G₁ G₂ r₁ r₂`. -/
theorem numProtected_graftRoot {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : G₁.IsTree) (h₂ : G₂.IsTree) [Fintype V₁] [Fintype V₂] (r₁ : V₁) (r₂ : V₂) (l : ℕ) :
    numProtected (isTree_graftRoot h₁ h₂ r₁ r₂) none l =
      (if l ≤ 1 + min (protectionNumber h₁ r₁ r₁) (protectionNumber h₂ r₂ r₂) then 1 else 0) +
        numProtected h₁ r₁ l + numProtected h₂ r₂ l := by
  rw [numProtected_eq_sum (isTree_graftRoot h₁ h₂ r₁ r₂), Fintype.sum_option, Fintype.sum_sum_type,
    protectionNumber_graftRoot_none h₁ h₂, numProtected_eq_sum h₁, numProtected_eq_sum h₂]
  simp_rw [protectionNumber_graftRoot_inl h₁ h₂, protectionNumber_graftRoot_inr h₁ h₂]; omega

private def pbtSuccIso (n : ℕ) :
    graftRoot (perfectBinaryTree n) (perfectBinaryTree n) .root .root ≃g
      perfectBinaryTree (n + 1) where
  toFun | none => .root | some (.inl u) => .left u | some (.inr v) => .right v
  invFun | .root => none | .left u => some (.inl u) | .right v => some (.inr v)
  left_inv | none | some (.inl _) | some (.inr _) => rfl
  right_inv | .root | .left _ | .right _ => rfl
  map_rel_iff' {a b} := by rcases a with _ | u | u <;> rcases b with _ | v | v <;>
    simp [graftRoot_def, perfectBinaryTree_adj_root_iff]

/-- Number of `l`-protected vertices in `perfectBinaryTree h`. -/
theorem numProtected_perfectBinaryTree (h l : ℕ) :
    numProtected (isTree_perfectBinaryTree h) .root l =
      if l ≤ h then 2 ^ (h + 1 - l) - 1 else 0 := by
  induction h with
  | zero =>
    rw [numProtected_eq_sum, Fintype.sum_subsingleton _ .root,
      protectionNumber_perfectBinaryTree, PerfectBinaryTreeVertex.depth_root]
    split_ifs <;> simp_all
  | succ h ih =>
    rw [← iso_numProtected_eq (pbtSuccIso h).symm (isTree_perfectBinaryTree (h + 1)) .root l,
      show (pbtSuccIso h).symm .root = none from rfl, numProtected_graftRoot
        (isTree_perfectBinaryTree h) (isTree_perfectBinaryTree h) .root .root l, ih,
      protectionNumber_perfectBinaryTree, PerfectBinaryTreeVertex.depth_root, Nat.sub_zero,
      min_self]
    by_cases h1 : l ≤ h
    · have := Nat.one_le_two_pow (n := h + 1 - l)
      simp only [h1, show l ≤ h + 1 by omega, show l ≤ 1 + h by omega, ↓reduceIte,
        show h + 1 + 1 - l = (h + 1 - l) + 1 by omega, pow_succ']; omega
    · by_cases h2 : l ≤ h + 1
      · simp [h1, h2, Nat.add_comm 1 h, show h + 1 + 1 - l = 1 by omega]
      · simp [h1, h2, Nat.add_comm 1 h]

private theorem iso_root_eq_of_isProperBinaryTree {V W : Type*} {T₁ : SimpleGraph V}
    {T₂ : SimpleGraph W} [Finite V] [Finite W] {r₁ : V} {r₂ : W}
    (h₁ : IsProperBinaryTree T₁ r₁) (h₂ : IsProperBinaryTree T₂ r₂)
    (hne : ¬IsRootedLeaf h₁.isTree r₁ r₁) (e : T₁ ≃g T₂) : e r₁ = r₂ := by
  classical
  have := Fintype.ofFinite V; have := Fintype.ofFinite W; by_contra hne_r
  obtain ⟨c₁, c₂, h12, hch₁⟩ := exists_children_pair_of_not_isRootedLeaf h₁ hne
  have hdeg₁ : T₁.degree r₁ = 2 := by
    rw [degree_root_eq_card_childrenFinset h₁.isTree r₁, show h₁.isTree.childrenFinset r₁ r₁ =
      {c₁, c₂} from by ext; simp [IsTree.mem_childrenFinset_iff, ← IsTree.mem_children_iff,
        hch₁], Finset.card_pair h12]
  have hdeg₂' := degree_eq_one_add_card_childrenFinset h₂.isTree hne_r
  rw [(e.degree_eq r₁).trans hdeg₁] at hdeg₂'
  rcases h₂.isRootedFullKaryTree.2 (e r₁) with hem | ⟨hfin, hnc⟩
  · simp [show h₂.isTree.childrenFinset r₂ (e r₁) = ∅ from by
      ext; simp [IsTree.mem_childrenFinset_iff, ← IsTree.mem_children_iff, hem]] at hdeg₂'
  · rw [show (h₂.isTree.childrenFinset r₂ (e r₁)).card = 2 from by
      rw [← hnc, Set.ncard_eq_toFinset_card _ hfin]; congr 1] at hdeg₂'; omega
private theorem nonIso_of_root_child_rank {V W : Type*} {T₁ : SimpleGraph V}
    {T₂ : SimpleGraph W} [Fintype V] [Fintype W] {r₁ : V} {r₂ : W}
    (h₁ : IsProperBinaryTree T₁ r₁) (h₂ : IsProperBinaryTree T₂ r₂) {c : V}
    (hcr : c ∈ h₁.isTree.children r₁ r₁) {d₁ d₂ : W} (hd : h₂.isTree.children r₂ r₂ = {d₁, d₂})
    (hm₁ : protectionNumber h₂.isTree r₂ d₁ ≠ protectionNumber h₁.isTree r₁ c)
    (hm₂ : protectionNumber h₂.isTree r₂ d₂ ≠ protectionNumber h₁.isTree r₁ c) :
    IsEmpty (T₁ ≃g T₂) := ⟨fun e ↦ by
  have her := iso_root_eq_of_isProperBinaryTree h₁ h₂
    (fun hl ↦ (isRootedLeaf_iff h₁.isTree).mp hl c hcr) e
  have hec : e c ∈ (e.isTree_iff.mp h₁.isTree).children (e r₁) (e r₁) := by
    rw [e.children_image h₁.isTree r₁ r₁]; exact ⟨c, hcr, rfl⟩
  rw [her, hd] at hec; have hrk := iso_protectionNumber_eq e h₁.isTree r₁ c; rw [her] at hrk
  rcases hec with h | h <;> rw [h] at hrk <;> [exact hm₁ hrk; exact hm₂ hrk]⟩

/-- Explicit 7-leaf witness (`L = [2, 1, 0]`, `i = 1`) for the subtree-flip and spine-flip
constructions: both flip trees have `7` leaves and `security = 8`. -/
theorem propFlips_seven_witness :
    let hL : ([2, 1, 0] : List ℕ) ≠ [] := (by decide)
    let idx : Fin ([2, 1, 0] : List ℕ).length := ⟨1, by decide⟩
    let h1 : 1 ≤ idx.val := (by decide)
    let hlt : idx.val + 1 < ([2, 1, 0] : List ℕ).length := (by decide)
    numRootedLeaves (isProperBinaryTree_binaryPowerTree_flipSubtrees hL idx h1 hlt).isTree
        (binaryPowerTreeRoot [2, 1, 0] hL) = 7 ∧
      security (isProperBinaryTree_binaryPowerTree_flipSubtrees hL idx h1 hlt).isTree
        (binaryPowerTreeRoot [2, 1, 0] hL) = 8 ∧
      numRootedLeaves (isProperBinaryTree_binaryPowerTree_flipSpine hL idx h1 hlt).isTree
        (binaryPowerTreeRoot [2, 1, 0] hL) = 7 ∧
      security (isProperBinaryTree_binaryPowerTree_flipSpine hL idx h1 hlt).isTree
        (binaryPowerTreeRoot [2, 1, 0] hL) = 8 := by
  intro hL idx h1 hlt
  have hrep : IsBinaryPowerRep [2, 1, 0] 7 := by simp [isBinaryPowerRep_iff]
  have hsec : 2 * (7 - Nat.log 2 7 - 1) + numBinaryZeros 7 = 8 := by rw [numBinaryZeros_def]; decide
  exact ⟨by simpa using numRootedLeaves_binaryPowerTree_flipSubtrees hL idx h1 hlt,
    (security_binaryPowerTree_flipSubtrees_of_isBinaryPowerRep hL hrep idx h1 hlt rfl).trans hsec,
    by simpa using numRootedLeaves_binaryPowerTree_flipSpine hL idx h1 hlt,
    (security_binaryPowerTree_flipSpine_of_isBinaryPowerRep hL hrep idx h1 hlt rfl).trans hsec⟩

/-- At `L = [2, 1, 0]`, `binaryPowerTree L` and its subtree-flip and spine-flip variants are
pairwise non-isomorphic. -/
theorem nonIso_propFlips_seven :
    let L : List ℕ := [2, 1, 0]
    let T₀ := binaryPowerTree L
    let T₁ := swapSubtrees T₀ (blockRoot L ⟨1, by decide⟩) (spineVertex L ⟨1, by decide⟩)
      (blockRoot L ⟨2, by decide⟩) (spineVertex L ⟨2, by decide⟩)
    let T₂ := swapSubtrees T₀ (spineVertex L ⟨0, by decide⟩) (spineVertex L ⟨1, by decide⟩)
      (blockRoot L ⟨2, by decide⟩) (spineVertex L ⟨2, by decide⟩)
    IsEmpty (T₀ ≃g T₁) ∧ IsEmpty (T₀ ≃g T₂) ∧ IsEmpty (T₁ ≃g T₂) := by
  intro L T₀ T₁ T₂; have hL : L ≠ [] := (by decide); let idx : Fin L.length := ⟨1, by decide⟩
  have h1 : 1 ≤ idx.val := (by decide); have hlt : idx.val + 1 < L.length := (by decide)
  have hT := isProperBinaryTree_binaryPowerTree hL
  have hT₁ := isProperBinaryTree_binaryPowerTree_flipSubtrees hL idx h1 hlt
  have hT₂ := isProperBinaryTree_binaryPowerTree_flipSpine hL idx h1 hlt
  have hrk₁ := ranks_flipSubtrees hL (by decide) idx h1 hlt rfl
  have hrk₂ := ranks_flipSpine hL (by decide) idx h1 hlt rfl
  have br := flipShiftedRank_blockRoot hL (by decide) idx h1 hlt
  have pbr := protectionNumber_binaryPowerTree_blockRoot hL (by decide)
  have hr : binaryPowerTreeRoot L hL = spineVertex L ⟨idx.val + 1, hlt⟩ := by
    rw [binaryPowerTreeRoot_def]; congr 1
  have hc0 : blockRoot L ⟨2, by decide⟩ ∈
      hT.isTree.children (binaryPowerTreeRoot L hL) (binaryPowerTreeRoot L hL) := by
    rw [congrArg (hT.isTree.children _) hr, flip_ch_right hL idx hlt]; left; rfl
  have hch₁' := (congrArg (hT₁.isTree.children _) hr).trans (children_swapSubtrees_right hT
    (flipSubtrees_ch_left hL idx h1) (flip_ch_right hL idx hlt) (flip_pa_ne_pb idx hlt)
    (disjoint_sector_binaryPowerTree_blockRoot hL (Fin.ne_of_val_ne (by dsimp; omega))))
  have hch₂' := (congrArg (hT₂.isTree.children _) hr).trans (children_swapSubtrees_right hT
    (children_binaryPowerTree_spineVertex hL h1) (flip_ch_right hL idx hlt)
    (flip_pa_ne_pb idx hlt)
    (disjoint_sector_binaryPowerTree_spineVertex_blockRoot hL (by dsimp; omega)))
  refine ⟨nonIso_of_root_child_rank hT hT₁ hc0 hch₁' (by rw [hrk₁, br idx, pbr]; decide)
      (by rw [hrk₁, flipShiftedRank_left, pbr]; decide),
    nonIso_of_root_child_rank hT hT₂ hc0 hch₂'
      (by rw [hrk₂, spineVertex_of_val_eq_zero rfl, br _, pbr]; decide)
      (by rw [hrk₂, flipShiftedRank_left, pbr]; decide),
    ⟨fun e ↦ (nonIso_of_root_child_rank hT₂ hT₁ (c := spineVertex L ⟨0, by decide⟩)
      (by rw [hch₂']; left; rfl) hch₁'
      (by rw [hrk₁, hrk₂, spineVertex_of_val_eq_zero rfl, br idx, br _]; decide)
      (by rw [hrk₁, hrk₂, flipShiftedRank_left, spineVertex_of_val_eq_zero rfl, br _]
          decide)).false e.symm⟩⟩

private def eqIso {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ = G₂) : G₁ ≃g G₂ :=
  ⟨Equiv.refl _, fun {_ _} ↦ by simp [h]⟩
private theorem eqIso_apply {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ = G₂) (x : V) :
    eqIso h x = x := rfl

/-- The 15-vertex, 8-leaf proper binary tree example (`fig:rank-examples`). -/
def figRankExamplesTree :=
  graftRoot (graftRoot (perfectBinaryTree 0) (perfectBinaryTree 1) .root .root)
    (graftRoot (perfectBinaryTree 0) (perfectBinaryTree 2) .root .root) none none

/-- Defining equation for `figRankExamplesTree`. -/
theorem figRankExamplesTree_def : figRankExamplesTree =
    graftRoot (graftRoot (perfectBinaryTree 0) (perfectBinaryTree 1) .root .root)
      (graftRoot (perfectBinaryTree 0) (perfectBinaryTree 2) .root .root) none none := by rfl

/-- `figRankExamplesTree` is a proper binary tree rooted at `none`. -/
theorem isProperBinaryTree_figRankExamplesTree : IsProperBinaryTree figRankExamplesTree none :=
  isProperBinaryTree_graftRoot (isProperBinaryTree_graftRoot
    (isProperBinaryTree_perfectBinaryTree 0) (isProperBinaryTree_perfectBinaryTree 1))
    (isProperBinaryTree_graftRoot (isProperBinaryTree_perfectBinaryTree 0)
      (isProperBinaryTree_perfectBinaryTree 2))

/-- Invariants of `figRankExamplesTree` (`fig:rank-examples`): `|V| = 15`, `8` leaves, root rank
`2`, `security = 9`, and `numProtected` at levels `0, 1, 2, 3` equal to `15, 7, 2, 0`. -/
theorem figRankExamplesTree_invariants :
    Fintype.card (Option (Option (PerfectBinaryTreeVertex 0 ⊕ PerfectBinaryTreeVertex 1) ⊕
        Option (PerfectBinaryTreeVertex 0 ⊕ PerfectBinaryTreeVertex 2))) = 15 ∧
      numRootedLeaves isProperBinaryTree_figRankExamplesTree.isTree none = 8 ∧
      protectionNumber isProperBinaryTree_figRankExamplesTree.isTree none none = 2 ∧
      security isProperBinaryTree_figRankExamplesTree.isTree none = 9 ∧
      numProtected isProperBinaryTree_figRankExamplesTree.isTree none 0 = 15 ∧
      numProtected isProperBinaryTree_figRankExamplesTree.isTree none 1 = 7 ∧
      numProtected isProperBinaryTree_figRankExamplesTree.isTree none 2 = 2 ∧
      numProtected isProperBinaryTree_figRankExamplesTree.isTree none 3 = 0 := by
  let t0 := isTree_perfectBinaryTree 0; let t1 := isTree_perfectBinaryTree 1
  let t2 := isTree_perfectBinaryTree 2; let hL := isTree_graftRoot t0 t1 .root .root
  let hR := isTree_graftRoot t0 t2 .root .root; let e := eqIso figRankExamplesTree_def
  have hl : numRootedLeaves isProperBinaryTree_figRankExamplesTree.isTree none = 8 := by
    rw [iso_numRootedLeaves_eq e _ none, eqIso_apply, numRootedLeaves_graftRoot hL hR,
      numRootedLeaves_graftRoot t0 t1, numRootedLeaves_graftRoot t0 t2]
    simp only [numRootedLeaves_perfectBinaryTree]; decide
  have hc := card_eq_two_mul_numRootedLeaves_sub_one isProperBinaryTree_figRankExamplesTree
  refine ⟨by omega, hl, ?_, ?_, ?_⟩
  · rw [← iso_protectionNumber_eq e _ none none, eqIso_apply, protectionNumber_graftRoot_none hL hR,
      protectionNumber_graftRoot_none t0 t1, protectionNumber_graftRoot_none t0 t2]
    simp only [protectionNumber_perfectBinaryTree, PerfectBinaryTreeVertex.depth_root]; decide
  · rw [← iso_security_eq e _ none, eqIso_apply, security_graftRoot hL hR,
      security_graftRoot t0 t1, security_graftRoot t0 t2, protectionNumber_graftRoot_none t0 t1,
      protectionNumber_graftRoot_none t0 t2]
    simp only [protectionNumber_perfectBinaryTree, PerfectBinaryTreeVertex.depth_root,
      security_perfectBinaryTree]; decide
  · rw [← iso_numProtected_eq e _, ← iso_numProtected_eq e _, ← iso_numProtected_eq e _,
      ← iso_numProtected_eq e _, eqIso_apply]
    simp only [numProtected_graftRoot hL hR, numProtected_graftRoot t0 t1,
      numProtected_graftRoot t0 t2, protectionNumber_graftRoot_none t0 t1,
      protectionNumber_graftRoot_none t0 t2, protectionNumber_perfectBinaryTree,
      PerfectBinaryTreeVertex.depth_root, numProtected_perfectBinaryTree]; decide

/-- Second 7-leaf maximum-security tree from the 7-leaf extremal family (`fig:maxbin`). -/
def figMaxbinTree2 :=
  graftRoot (graftRoot (perfectBinaryTree 2) (perfectBinaryTree 0) .root .root)
    (perfectBinaryTree 1) none .root

/-- Defining equation for `figMaxbinTree2`. -/
theorem figMaxbinTree2_def : figMaxbinTree2 =
    graftRoot (graftRoot (perfectBinaryTree 2) (perfectBinaryTree 0) .root .root)
      (perfectBinaryTree 1) none .root := by rfl

/-- `figMaxbinTree2` is a proper binary tree rooted at `none`. -/
theorem isProperBinaryTree_figMaxbinTree2 : IsProperBinaryTree figMaxbinTree2 none :=
  isProperBinaryTree_graftRoot (isProperBinaryTree_graftRoot
    (isProperBinaryTree_perfectBinaryTree 2) (isProperBinaryTree_perfectBinaryTree 0))
    (isProperBinaryTree_perfectBinaryTree 1)

/-- Fourth 7-leaf maximum-security tree from the 7-leaf extremal family (`fig:maxbin`). -/
def figMaxbinTree4 :=
  graftRoot (graftRoot (graftRoot (perfectBinaryTree 1) (perfectBinaryTree 0) .root .root)
    (perfectBinaryTree 1) none .root) (perfectBinaryTree 1) none .root

/-- Defining equation for `figMaxbinTree4`. -/
theorem figMaxbinTree4_def : figMaxbinTree4 =
    graftRoot (graftRoot (graftRoot (perfectBinaryTree 1) (perfectBinaryTree 0) .root .root)
      (perfectBinaryTree 1) none .root) (perfectBinaryTree 1) none .root := by rfl

/-- `figMaxbinTree4` is a proper binary tree rooted at `none`. -/
theorem isProperBinaryTree_figMaxbinTree4 : IsProperBinaryTree figMaxbinTree4 none :=
  isProperBinaryTree_graftRoot (isProperBinaryTree_graftRoot (isProperBinaryTree_graftRoot
    (isProperBinaryTree_perfectBinaryTree 1) (isProperBinaryTree_perfectBinaryTree 0))
    (isProperBinaryTree_perfectBinaryTree 1)) (isProperBinaryTree_perfectBinaryTree 1)

/-- All four 7-leaf extremal trees (`almostCompleteBinaryTree 7`, `figMaxbinTree2`,
`binaryPowerTree [2, 1, 0]`, `figMaxbinTree4` in `fig:maxbin`) have `7` leaves and `8`
security. -/
theorem figMaxbin_seven_trees :
    (numRootedLeaves (isProperBinaryTree_almostCompleteBinaryTree (ℓ := 7) (by decide)).isTree
        (almostCompleteRoot 7) = 7 ∧
      security (isProperBinaryTree_almostCompleteBinaryTree (ℓ := 7) (by decide)).isTree
        (almostCompleteRoot 7) = 8) ∧
    (numRootedLeaves isProperBinaryTree_figMaxbinTree2.isTree none = 7 ∧
      security isProperBinaryTree_figMaxbinTree2.isTree none = 8) ∧
    (numRootedLeaves (isProperBinaryTree_binaryPowerTree (L := [2, 1, 0]) (by decide)).isTree
        (binaryPowerTreeRoot [2, 1, 0] (by decide)) = 7 ∧
      security (isProperBinaryTree_binaryPowerTree (L := [2, 1, 0]) (by decide)).isTree
        (binaryPowerTreeRoot [2, 1, 0] (by decide)) = 8) ∧
    (numRootedLeaves isProperBinaryTree_figMaxbinTree4.isTree none = 7 ∧
      security isProperBinaryTree_figMaxbinTree4.isTree none = 8) := by
  let t0 := isTree_perfectBinaryTree 0; let t1 := isTree_perfectBinaryTree 1
  let t2 := isTree_perfectBinaryTree 2; let hL2 := isTree_graftRoot t2 t0 .root .root
  let hL4a := isTree_graftRoot t1 t0 .root .root; let hL4b := isTree_graftRoot hL4a t1 none .root
  refine ⟨⟨numRootedLeaves_almostCompleteBinaryTree (by omega),
      (security_almostCompleteBinaryTree (by omega)).trans (by rw [numBinaryZeros_def]; decide)⟩,
    ⟨by rw [iso_numRootedLeaves_eq (eqIso figMaxbinTree2_def) _ none, eqIso_apply,
          numRootedLeaves_graftRoot hL2 t1, numRootedLeaves_graftRoot t2 t0]
        simp only [numRootedLeaves_perfectBinaryTree]; decide,
     by rw [← iso_security_eq (eqIso figMaxbinTree2_def) _ none, eqIso_apply,
          security_graftRoot hL2 t1, security_graftRoot t2 t0,
          protectionNumber_graftRoot_none t2 t0]
        simp only [protectionNumber_perfectBinaryTree, PerfectBinaryTreeVertex.depth_root,
          security_perfectBinaryTree]; decide⟩,
    ⟨by simp [numRootedLeaves_binaryPowerTree],
     (security_binaryPowerTree (L := [2, 1, 0]) (by decide) (by decide)).trans (by decide)⟩,
    ⟨by rw [iso_numRootedLeaves_eq (eqIso figMaxbinTree4_def) _ none, eqIso_apply,
          numRootedLeaves_graftRoot hL4b t1, numRootedLeaves_graftRoot hL4a t1,
          numRootedLeaves_graftRoot t1 t0]
        simp only [numRootedLeaves_perfectBinaryTree]; decide,
     by rw [← iso_security_eq (eqIso figMaxbinTree4_def) _ none, eqIso_apply,
          security_graftRoot hL4b t1, security_graftRoot hL4a t1, security_graftRoot t1 t0,
          protectionNumber_graftRoot_none hL4a t1, protectionNumber_graftRoot_none t1 t0]
        simp only [protectionNumber_perfectBinaryTree, PerfectBinaryTreeVertex.depth_root,
          security_perfectBinaryTree]; decide⟩⟩

/-- All four 7-leaf maximum-security trees (`almostCompleteBinaryTree 7`, `figMaxbinTree2`,
`binaryPowerTree [2, 1, 0]`, `figMaxbinTree4` in `fig:maxbin`) are pairwise non-isomorphic. -/
theorem nonIso_figMaxbin_seven_trees :
    let T₁ := almostCompleteBinaryTree 7
    let T₂ := figMaxbinTree2
    let T₃ := binaryPowerTree [2, 1, 0]
    let T₄ := figMaxbinTree4
    IsEmpty (T₁ ≃g T₂) ∧ IsEmpty (T₁ ≃g T₃) ∧ IsEmpty (T₁ ≃g T₄) ∧
      IsEmpty (T₂ ≃g T₃) ∧ IsEmpty (T₂ ≃g T₄) ∧ IsEmpty (T₃ ≃g T₄) := by
  intro T₁ T₂ T₃ T₄
  have hL : ([2, 1, 0] : List ℕ) ≠ [] := (by decide)
  have hT₁ := isProperBinaryTree_almostCompleteBinaryTree (ℓ := 7) (by decide)
  have hT₂ := isProperBinaryTree_figMaxbinTree2
  have hT₃ := isProperBinaryTree_binaryPowerTree hL
  have hT₄ := isProperBinaryTree_figMaxbinTree4
  let t0 := isTree_perfectBinaryTree 0; let t1 := isTree_perfectBinaryTree 1
  let t2 := isTree_perfectBinaryTree 2
  let hA3 := isProperBinaryTree_almostCompleteBinaryTree (ℓ := 3) (by decide)
  let hL2 := isTree_graftRoot t2 t0 .root .root
  let hL4a := isTree_graftRoot t1 t0 .root .root; let hL4b := isTree_graftRoot hL4a t1 none .root
  let GA := graftRoot (perfectBinaryTree 2) (almostCompleteBinaryTree 3) .root
    (almostCompleteRoot 3)
  let GB := graftRoot (graftRoot (perfectBinaryTree 2) (perfectBinaryTree 0) .root .root)
    (perfectBinaryTree 1) none .root
  let GD := graftRoot (graftRoot (graftRoot (perfectBinaryTree 1) (perfectBinaryTree 0) .root .root)
    (perfectBinaryTree 1) none .root) (perfectBinaryTree 1) none .root
  let eA : almostCompleteBinaryTree 7 ≃g GA :=
    almostCompleteGraftRightIso (ℓ := 7) (h := 1) (m := 3) rfl (by decide) (by decide)
  let eB : figMaxbinTree2 ≃g GB := eqIso figMaxbinTree2_def
  let eD : figMaxbinTree4 ≃g GD := eqIso figMaxbinTree4_def
  let hGA : IsProperBinaryTree GA none :=
    isProperBinaryTree_graftRoot (isProperBinaryTree_perfectBinaryTree 2) hA3
  let hGB : IsProperBinaryTree GB none := isProperBinaryTree_graftRoot
    (isProperBinaryTree_graftRoot (isProperBinaryTree_perfectBinaryTree 2)
      (isProperBinaryTree_perfectBinaryTree 0)) (isProperBinaryTree_perfectBinaryTree 1)
  let hGD : IsProperBinaryTree GD none := isProperBinaryTree_graftRoot
    (isProperBinaryTree_graftRoot (isProperBinaryTree_graftRoot
      (isProperBinaryTree_perfectBinaryTree 1) (isProperBinaryTree_perfectBinaryTree 0))
      (isProperBinaryTree_perfectBinaryTree 1)) (isProperBinaryTree_perfectBinaryTree 1)
  have hchA := children_graftRoot_none t2 hA3.isTree .root (almostCompleteRoot 3)
  have hchB := children_graftRoot_none hL2 t1 none .root
  have hchD := children_graftRoot_none hL4b t1 none .root
  have hcA : some (.inl .root) ∈ hGA.isTree.children none none := by rw [hchA]; left; rfl
  have hch3 := children_binaryPowerTree_spineVertex hL (i := ⟨2, by decide⟩) (by decide)
  have hr3 : binaryPowerTreeRoot [2, 1, 0] hL = spineVertex [2, 1, 0] ⟨2, by decide⟩ := by
    rw [binaryPowerTreeRoot_def]; congr 1
  have hc3 : blockRoot [2, 1, 0] ⟨2, by decide⟩ ∈ hT₃.isTree.children
      (binaryPowerTreeRoot [2, 1, 0] hL) (binaryPowerTreeRoot [2, 1, 0] hL) := by
    rw [congrArg (hT₃.isTree.children _) hr3, hch3]; right; rfl
  have hcD : some (.inl none) ∈ hGD.isTree.children none none := by rw [hchD]; left; rfl
  have hrkGA_l : protectionNumber hGA.isTree none (some (.inl .root)) = 2 := by
    rw [protectionNumber_graftRoot_inl t2 hA3.isTree, protectionNumber_perfectBinaryTree,
      PerfectBinaryTreeVertex.depth_root]
  have hrkGA_r : protectionNumber hGA.isTree none (some (.inr (almostCompleteRoot 3))) = 1 := by
    rw [protectionNumber_graftRoot_inr t2 hA3.isTree,
      protectionNumber_almostCompleteBinaryTree_root (by decide)]; decide
  have hrkGB_l : protectionNumber hGB.isTree none (some (.inl none)) = 1 := by
    rw [protectionNumber_graftRoot_inl hL2 t1, protectionNumber_graftRoot_none t2 t0]
    simp only [protectionNumber_perfectBinaryTree, PerfectBinaryTreeVertex.depth_root]; decide
  have hrkGB_r : protectionNumber hGB.isTree none (some (.inr .root)) = 1 := by
    rw [protectionNumber_graftRoot_inr hL2 t1, protectionNumber_perfectBinaryTree,
      PerfectBinaryTreeVertex.depth_root]
  have hrkGD_l : protectionNumber hGD.isTree none (some (.inl none)) = 2 := by
    rw [protectionNumber_graftRoot_inl hL4b t1, protectionNumber_graftRoot_none hL4a t1,
      protectionNumber_graftRoot_none t1 t0]
    simp only [protectionNumber_perfectBinaryTree, PerfectBinaryTreeVertex.depth_root]; decide
  have hrkGD_r : protectionNumber hGD.isTree none (some (.inr .root)) = 1 := by
    rw [protectionNumber_graftRoot_inr hL4b t1, protectionNumber_perfectBinaryTree,
      PerfectBinaryTreeVertex.depth_root]
  have hrk3_b : protectionNumber hT₃.isTree (binaryPowerTreeRoot [2, 1, 0] hL)
      (blockRoot [2, 1, 0] ⟨2, by decide⟩) = 0 :=
    protectionNumber_binaryPowerTree_blockRoot hL (by decide) ⟨2, by decide⟩
  have h12 : IsEmpty (T₁ ≃g T₂) := ⟨fun e ↦
    (nonIso_of_root_child_rank hGA hGB hcA hchB (by omega) (by omega)).false
      ((eA.symm.trans e).trans eB)⟩
  have h13 : IsEmpty (T₁ ≃g T₃) := ⟨fun e ↦
    (nonIso_of_root_child_rank hT₃ hGA hc3 hchA (by omega) (by omega)).false
      ((e.symm).trans eA)⟩
  have h23 : IsEmpty (T₂ ≃g T₃) := ⟨fun e ↦
    (nonIso_of_root_child_rank hT₃ hGB hc3 hchB (by omega) (by omega)).false
      ((e.symm).trans eB)⟩
  have h24 : IsEmpty (T₂ ≃g T₄) := ⟨fun e ↦
    (nonIso_of_root_child_rank hGD hGB hcD hchB (by omega) (by omega)).false
      ((eD.symm.trans e.symm).trans eB)⟩
  have h34 : IsEmpty (T₃ ≃g T₄) := ⟨fun e ↦
    (nonIso_of_root_child_rank hT₃ hGD hc3 hchD (by omega) (by omega)).false (e.trans eD)⟩
  have h14 : IsEmpty (T₁ ≃g T₄) := ⟨fun e ↦ by
    let e' : GA ≃g GD := (eA.symm.trans e).trans eD
    have her : e' none = none := iso_root_eq_of_isProperBinaryTree hGA hGD
      (fun hl ↦ (isRootedLeaf_iff hGA.isTree).mp hl _ hcA) e'
    have hec : e' (some (.inr (almostCompleteRoot 3))) ∈ hGD.isTree.children none none := by
      have h' : e' (some (.inr (almostCompleteRoot 3))) ∈
          (SimpleGraph.Iso.isTree_iff e' |>.mp hGA.isTree).children (e' none) (e' none) := by
        rw [SimpleGraph.Iso.children_image e' hGA.isTree none none]
        exact Set.mem_image_of_mem e' (by rw [hchA]; right; rfl)
      rwa [her] at h'
    have heq_r : e' (some (.inr (almostCompleteRoot 3))) = some (.inr .root) := by
      rw [hchD] at hec; rcases hec with h | h
      · have hrk := iso_protectionNumber_eq e' hGA.isTree none (some (.inr (almostCompleteRoot 3)))
        rw [her, h, hrkGD_l, hrkGA_r] at hrk; omega
      · exact h
    let hA1 := isProperBinaryTree_almostCompleteBinaryTree (ℓ := 1) (by decide)
    let GA3 := graftRoot (perfectBinaryTree 1) (almostCompleteBinaryTree 1) .root
      (almostCompleteRoot 1)
    let e₃ : almostCompleteBinaryTree 3 ≃g GA3 :=
      almostCompleteGraftRightIso (ℓ := 3) (h := 0) (m := 1) rfl (by decide) (by decide)
    have hch3_root : (isTree_graftRoot t1 hA1.isTree .root (almostCompleteRoot 1)).children none
        none = {some (.inl .root), some (.inr (almostCompleteRoot 1))} :=
      children_graftRoot_none t1 hA1.isTree .root (almostCompleteRoot 1)
    let w : AlmostCompleteVertex 3 := e₃.symm (some (.inl .root))
    have hw_ch : w ∈ hA3.isTree.children (almostCompleteRoot 3) (almostCompleteRoot 3) := by
      have h0 : some (.inl .root) ∈ (SimpleGraph.Iso.isTree_iff e₃ |>.mp hA3.isTree).children
          (e₃ (almostCompleteRoot 3)) (e₃ (almostCompleteRoot 3)) := by
        rw [almostCompleteGraftRightIso_root, hch3_root]; left; rfl
      rw [SimpleGraph.Iso.children_image e₃ hA3.isTree] at h0; obtain ⟨y, hy, hyw⟩ := h0
      have : y = w := e₃.injective (by simp [w, hyw]); exact this ▸ hy
    have hw_rk : protectionNumber hA3.isTree (almostCompleteRoot 3) w = 1 := by
      rw [← iso_protectionNumber_eq e₃ hA3.isTree (almostCompleteRoot 3) w,
        almostCompleteGraftRightIso_root, show e₃ w = some (.inl .root) by simp [w],
        protectionNumber_graftRoot_inl t1 hA1.isTree, protectionNumber_perfectBinaryTree,
        PerfectBinaryTreeVertex.depth_root]
    have hgw_ch : some (.inr w) ∈
        hGA.isTree.children none (some (.inr (almostCompleteRoot 3))) := by
      rw [children_graftRoot_inr t2 hA3.isTree]; exact ⟨w, hw_ch, rfl⟩
    have hew_ch : e' (some (.inr w)) ∈ hGD.isTree.children none (some (.inr .root)) := by
      have h' : e' (some (.inr w)) ∈ (SimpleGraph.Iso.isTree_iff e' |>.mp hGA.isTree).children
          (e' none) (e' (some (.inr (almostCompleteRoot 3)))) := by
        rw [SimpleGraph.Iso.children_image e' hGA.isTree]; exact Set.mem_image_of_mem e' hgw_ch
      rwa [her, heq_r] at h'
    rw [children_graftRoot_inr hL4b t1] at hew_ch; obtain ⟨z, hz, hze⟩ := hew_ch
    have hzr : protectionNumber (isTree_perfectBinaryTree 1) .root z = 0 := by
      have hd := (t1.isChild_iff_adj_and_dist_eq.mp hz).2
      have hdz := dist_perfectBinaryTree_root_right z
      rw [SimpleGraph.dist_self] at hd; rw [SimpleGraph.dist_comm] at hdz
      rw [protectionNumber_perfectBinaryTree]; omega
    have hrk := iso_protectionNumber_eq e' hGA.isTree none (some (.inr w))
    rw [her, ← hze, protectionNumber_graftRoot_inr hL4b t1, hzr,
      protectionNumber_graftRoot_inr t2 hA3.isTree, hw_rk] at hrk; omega⟩
  exact ⟨h12, h13, h14, h23, h24, h34⟩

end WitnessAndFigures
end Papers.arxiv_2411_19188
