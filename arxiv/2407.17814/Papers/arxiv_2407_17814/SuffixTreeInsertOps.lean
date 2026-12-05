module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masaru Kikuchi, Shunsuke Inenaga,
   "All-Pairs Suffix-Prefix on Fully Dynamic Set of Strings", arXiv:2407.17814,
   https://arxiv.org/abs/2407.17814. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17814.SuffixTree
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log

/-!
# Atomic Suffix-Tree Insertion Primitives for `ConcreteSTree` (Sections 3.4 & 6.1)

Self-contained worst-case `O(log σ + 1)` single-occurrence suffix-tree mutations preserving
`ConcreteSTree.CoreValidRep` and `ConcreteSTree.ComTrieValid S` (using Observation 2,
`obs_suffix_tree_induced`, on every edge split, `main.tex:880–888`):

* `ConcreteSTree.loadString`: installs a fresh string `(i, s)` into `strArr`/`activeStrIds`.
* `ConcreteSTree.setSlink`: resolves a pending suffix link in `O(1)`.
* `ConcreteSTree.markSufAt`: records a suffix occurrence `(i, q)` at an existing explicit node.
* `ConcreteSTree.attachLeafAt`: attaches a new suffix leaf `z` under an existing explicit node.
* `ConcreteSTree.splitEdgeMark`: splits edge `(u, c)` at a new non-branching Weiner suffix node.
* `ConcreteSTree.splitEdgeAttach`: splits edge `(u, c)` at a new branching node `w` and attaches
  a new suffix leaf `z` under `w`.

## Main results

* `ConcreteSTree.loadString_spec`, `setSlink_spec`, `markSufAt_spec`, `attachLeafAt_spec`,
  `splitEdgeMark_spec`, `splitEdgeAttach_spec`: exact structural preservation and `O(log σ + 1)`
  comparison cost bounds for each primitive.
-/

public section

namespace Papers.arxiv_2407_17814

open Cslib.Algorithms.Lean.AhoCorasick
open Cslib.DataStructure

section InsertOps

variable {α : Type} [LinearOrder α]

/-! ## Helper Lemmas for Edge-Split `ComTrie` Invariance and Prefix-Unique Splits -/

/-- No active node other than `u` has an edge `(x, y)` strictly straddling a string `p` that lies
strictly inside edge `(u, c)`. -/
theorem edge_straddle_eq_of_split
    {occ pending st label sufList lN lL lC lLO lR}
    (hC : ConcreteSTree.CoreValidRep (α := α) occ pending st label sufList lN lL lC lLO lR)
    {u c x y : ℕ} {a b : α} {p : List α}
    (hu : u ∈ st.activeNodes) (hlk : BTree.lookup a (st.edges u) = some c)
    (hup : label u <+: p) (hpc : p <+: label c) (hpu : p ≠ label u) (hp_ne_c : p ≠ label c)
    (hx : x ∈ st.activeNodes) (hlk_xy : BTree.lookup b (st.edges x) = some y)
    (hxp : label x <+: p) (hpy : p <+: label y) :
    x = u ∧ y = c ∧ b = a := by
  obtain ⟨hc, huc, hmid_uc⟩ := (hC.edges_spec u hu a c).mp hlk
  obtain ⟨hy, hxy, hmid_xy⟩ := (hC.edges_spec x hx b y).mp hlk_xy
  have hlen_u : (label u).length < p.length :=
    lt_of_le_of_ne hup.length_le fun h => hpu (hup.eq_of_length h).symm
  have hlen_c : p.length < (label c).length :=
    lt_of_le_of_ne hpc.length_le fun h => hp_ne_c (hpc.eq_of_length h)
  have hx_eq_u : x = u := by
    by_cases hle : (label x).length ≤ (label u).length
    · have hxu : label x <+: label u := List.prefix_of_prefix_length_le hxp hup hle
      have huy : label u <+: label y := hup.trans hpy
      rcases hmid_xy (label u) (hC.label_mem u hu) hxu huy with h1 | h2
      · exact hC.label_inj x hx u hu h1.symm
      · exfalso; have := hpy.length_le; rw [← h2] at this; omega
    · have hux : label u <+: label x := List.prefix_of_prefix_length_le hup hxp (by omega)
      have hxc : label x <+: label c := hxp.trans hpc
      rcases hmid_uc (label x) (hC.label_mem x hx) hux hxc with h1 | h2
      · exact hC.label_inj x hx u hu h1
      · exfalso; have := hxp.length_le; rw [h2] at this; omega
  subst x
  have hba : b = a := by
    obtain ⟨r₁, hr₁⟩ := huc
    obtain ⟨r₂, hr₂⟩ := hxy
    obtain ⟨t₁, ht₁⟩ := hpc
    obtain ⟨t₂, ht₂⟩ := hpy
    have h1 : (label u ++ [a] ++ r₁)[(label u).length]? = p[(label u).length]? := by
      rw [hr₁, ← ht₁, List.getElem?_append_left hlen_u]
    have h2 : (label u ++ [b] ++ r₂)[(label u).length]? = p[(label u).length]? := by
      rw [hr₂, ← ht₂, List.getElem?_append_left hlen_u]
    have h3 := h2.trans h1.symm
    simpa [List.append_assoc] using h3
  subst hba
  exact ⟨rfl, Option.some.inj (hlk_xy.symm.trans hlk), rfl⟩

/-- When `activeOcc S ⊆ occ`, a string `p` strictly inside edge `(u, c)` satisfies
`IsActiveTrieNode S p ↔ IsActiveTrieNode S (label c)` and (when in `Trie(S)`)
`activeDes S p = activeDes S (label c)` (`main.tex:880–888`, Observation 2). -/
theorem split_inTrie_and_des
    {S : ActiveSet α} {occ pending st label sufList lN lL lC lLO lR}
    (hC : ConcreteSTree.CoreValidRep (α := α) occ pending st label sufList lN lL lC lLO lR)
    (hstr : ∀ j ∈ S.ids, (st.strArr j).toList = S.strOf j)
    (hsub : activeOcc S ⊆ occ)
    {u c : ℕ} {a : α} {p : List α}
    (hu : u ∈ st.activeNodes) (hlk : BTree.lookup a (st.edges u) = some c)
    (hup : label u <+: p) (hpc : p <+: label c) (hpu : p ≠ label u) (hp_ne_c : p ≠ label c) :
    (IsActiveTrieNode S p ↔ IsActiveTrieNode S (label c)) ∧
    (¬ IsActiveComTrieNode S p) ∧
    (IsActiveTrieNode S (label c) → activeDes S p = activeDes S (label c)) := by
  obtain ⟨hc, huc, hmid_uc⟩ := (hC.edges_spec u hu a c).mp hlk
  have hp_not_occ : ¬ IsOccNode st.strArr occ p := fun h => by
    rcases hmid_uc p h hup hpc with h1 | h2
    · exact hpu h1
    · exact hp_ne_c h2
  have hlen_u : (label u).length < p.length :=
    lt_of_le_of_ne hup.length_le fun h => hpu (hup.eq_of_length h).symm
  have hnot_com : ¬ IsActiveComTrieNode S p := fun hcom => by
    have hst : IsSTreeNode S p :=
      (mem_streeInducedTrieNodes_iff.mp
        ((obs_suffix_tree_induced S).1 (mem_activeComTrieNodes_iff.mpr hcom))).1
    exact hp_not_occ (((isOccNode_activeOcc_iff hstr).mpr hst).mono hsub)
  have hin : IsActiveTrieNode S p ↔ IsActiveTrieNode S (label c) := by
    constructor
    · intro hp
      rcases hp with hnil | ⟨j, hj, hpj⟩
      · exfalso; rw [hnil] at hlen_u; simp at hlen_u
      · have hsj_occ : IsOccNode st.strArr occ (S.strOf j) :=
          ((isOccNode_activeOcc_iff hstr).mpr (Or.inr (Or.inl ⟨j, hj, List.suffix_rfl⟩))).mono hsub
        obtain ⟨vj, hvj_act, hvj_eq⟩ := hC.label_surj (S.strOf j) hsj_occ
        have huvj : label u <+: label vj := hvj_eq.symm ▸ hup.trans hpj
        have hne_uj : u ≠ vj := fun h => by
          have := (h ▸ (hvj_eq.symm ▸ hpj)).length_le; omega
        obtain ⟨a', c', hlk', _, hc'vj⟩ := hC.exists_child_prefix hu hvj_act huvj hne_uj
        have ha' : a' = a := by
          obtain ⟨r₁, hr₁⟩ := ((hC.edges_spec u hu a' c').mp hlk').2.1.trans hc'vj
          obtain ⟨r₂, hr₂⟩ := huc
          obtain ⟨t₁, ht₁⟩ := hpj
          obtain ⟨t₂, ht₂⟩ := hpc
          have h1 : (label u ++ [a'] ++ r₁)[(label u).length]? = p[(label u).length]? := by
            rw [hr₁, hvj_eq, ← ht₁, List.getElem?_append_left hlen_u]
          have h2 : (label u ++ [a] ++ r₂)[(label u).length]? = p[(label u).length]? := by
            rw [hr₂, ← ht₂, List.getElem?_append_left hlen_u]
          have h3 := h1.trans h2.symm
          simpa [List.append_assoc] using h3
        subst ha'
        have hc'c : c' = c := Option.some.inj (hlk'.symm.trans hlk)
        subst hc'c
        exact Or.inr ⟨j, hj, hvj_eq ▸ hc'vj⟩
    · intro hc_t; exact hc_t.of_prefix hpc
  refine ⟨hin, hnot_com, fun hc_t => ?_⟩
  have hu_t : IsActiveTrieNode S (label u) := hc_t.of_prefix (hup.trans hpc)
  have hp_t : IsActiveTrieNode S p := hin.mpr hc_t
  refine (obs_suffix_tree_induced S).2.2 (label u) p (label c) hu_t hp_t hc_t hup hpc
    (fun z hz huz hzc => ?_) hpu
  have hz_occ : IsOccNode st.strArr occ z :=
    ((isOccNode_activeOcc_iff hstr).mpr
      (mem_streeInducedTrieNodes_iff.mp
        ((obs_suffix_tree_induced S).1 (mem_activeComTrieNodes_iff.mpr hz))).1).mono hsub
  exact hmid_uc z hz_occ huz hzc

/-- For an edge `(u, c)` and non-root `u`, `2 * u` has `≥ 2` children in `LeafOrderTree`. -/
theorem lot_parent_ok_of_edge
    {occ pending st label sufList lN lL lC lLO lR}
    (hC : ConcreteSTree.CoreValidRep (α := α) occ pending st label sufList lN lL lC lLO lR)
    {u c : ℕ} {a : α} (hu : u ∈ st.activeNodes) (hlk : BTree.lookup a (st.edges u) = some c) :
    2 * u = 0 ∨ (lC (2 * u)).length ≥ 2 := by
  by_cases hu0 : u = 0
  · exact Or.inl (by omega)
  · right
    have h2u : 2 * u ∈ lN := hC.lotNodes_eq ▸ Finset.mem_image.mpr ⟨u, hu, rfl⟩
    rcases hC.lot_valid.nonroot_children (2 * u) h2u (by omega) with h2 | ⟨ℓ, hℓ, h1⟩
    · exact h2
    · exfalso
      have h2c : 2 * c ∈ lC (2 * u) :=
        (hC.lotChildren_mem u hu (2 * c)).mpr (Or.inl ⟨a, c, hlk, rfl⟩)
      rw [h1, List.mem_singleton] at h2c
      have hodd := hC.lot_valid.leaves_odd ℓ hℓ
      omega

/-! ## Op F: `loadString` -/

/-- Install a fresh non-empty string `(i, s)` into `st.strArr`, `st.activeStrIds`, and
`st.totalStrLen` before running McCreight's insertion loop (`O(|s|)`). -/
@[expose, simps] def ConcreteSTree.loadString (st : ConcreteSTree α) (i : ℕ) (s : List α) :
    ConcreteSTree α :=
  { st with
    strArr := fun j => if j = i then s.toArray else st.strArr j
    activeStrIds := Insert.insert i st.activeStrIds
    totalStrLen := st.totalStrLen + s.length }

theorem ConcreteSTree.loadString_spec {S : ActiveSet α} {st : ConcreteSTree α}
    {label sufList lN lL lC lLO lR}
    (hstr : ∀ j, (st.strArr j).toList = S.strOf j)
    (hC : st.CoreValidRep (activeOcc S) ∅ label sufList lN lL lC lLO lR)
    (hT : st.ComTrieValid S label) {i : ℕ} {s : List α} (hcan : S.CanInsert i s) :
    let st' := st.loadString i s
    st'.CoreValidRep (activeOcc S) ∅ label sufList lN lL lC lLO lR ∧
    st'.ComTrieValid S label ∧
    (∀ j, (st'.strArr j).toList = (S.insert i s hcan).strOf j) := by
  intro st'
  have hstr_old : ∀ p ∈ activeOcc S, st'.strArr p.1 = st.strArr p.1 := by
    intro p hp
    have hne : p.1 ≠ i := fun h => hcan.2.1 (h ▸ (mem_activeOcc_iff.mp hp).1)
    simp [st', ConcreteSTree.loadString, hne]
  have hocc_sub : ∀ w, OccSubstr st'.strArr (activeOcc S) w ↔ OccSubstr st.strArr (activeOcc S) w :=
    fun w => by
      simp only [occSubstr_iff]
      exact or_congr_right (exists_congr fun p => and_congr_right fun hp => by rw [hstr_old p hp])
  have hocc_suf : ∀ w, OccSuffix st'.strArr (activeOcc S) w ↔ OccSuffix st.strArr (activeOcc S) w :=
    fun w => exists_congr fun p => and_congr_right fun hp => by rw [hstr_old p hp]
  have hocc_node : ∀ w, IsOccNode st'.strArr (activeOcc S) w ↔
    IsOccNode st.strArr (activeOcc S) w :=
    fun w => by simp [isOccNode_iff, occBranching_iff, hocc_suf, hocc_sub]
  refine ⟨{
    occ_bounds := fun p hp => by rw [hstr_old p hp]; exact hC.occ_bounds p hp
    root_mem := hC.root_mem
    numActive_eq := hC.numActive_eq
    lt_next := hC.lt_next
    label_root := hC.label_root
    depth_eq := hC.depth_eq
    label_mem := fun v hv => (hocc_node _).mpr (hC.label_mem v hv)
    label_inj := hC.label_inj
    label_surj := fun w hw => hC.label_surj w ((hocc_node w).mp hw)
    edges_wf := hC.edges_wf
    edges_spec := fun u hu c v => by
      have hed : st'.edges = st.edges := rfl
      have hact : st'.activeNodes = st.activeNodes := rfl
      rw [hed, hact, hC.edges_spec u hu c v]
      simp only [hocc_node]
    parent_root := hC.parent_root
    parent_spec := hC.parent_spec
    slink_root := hC.slink_root
    slink_spec := hC.slink_spec
    sufDLL := hC.sufDLL
    sufCount_eq := hC.sufCount_eq
    sufList_mem := fun v hv p => by
      rw [hC.sufList_mem v hv p]
      exact and_congr_right fun hp => by rw [hstr_old p hp]
    totalSuf_eq := hC.totalSuf_eq
    lot_valid := hC.lot_valid
    lotNodes_eq := hC.lotNodes_eq
    lotLeaves_eq := hC.lotLeaves_eq
    lotChildren_mem := hC.lotChildren_mem
    numEdges_eq := hC.numEdges_eq
  }, {
    strNode_spec := hT.strNode_spec
    strId_spec := hT.strId_spec
    inTrie_spec := hT.inTrie_spec
    desPtr_spec := hT.desPtr_spec
    comEdges_wf := hT.comEdges_wf
    comEdges_spec := hT.comEdges_spec
    comParent_root := hT.comParent_root
    comParent_spec := hT.comParent_spec
    comEdges_nonCom := hT.comEdges_nonCom
    numComEdges_eq := hT.numComEdges_eq
  }, fun j => by
    by_cases hji : j = i
    · subst hji; simp [st', ConcreteSTree.loadString]
    · simp [st', ConcreteSTree.loadString, hji, hstr j]⟩

/-! ## Op E: `setSlink` -/

/-- Resolve a pending suffix link `slink v := some sv` in `O(1)`. -/
@[expose] def ConcreteSTree.setSlink (st : ConcreteSTree α) (v sv : ℕ) : ConcreteSTree α :=
  { st with slink := fun x => if x = v then some sv else st.slink x }

theorem ConcreteSTree.setSlink_spec {occ pending st label sufList lN lL lC lLO lR}
    (hC : ConcreteSTree.CoreValidRep (α := α) occ pending st label sufList lN lL lC lLO lR)
    {v sv : ℕ} (hv0 : v ≠ 0) (hsv : sv ∈ st.activeNodes) (hlab : label sv = (label v).tail) :
    (st.setSlink v sv).CoreValidRep occ (pending.erase v) label sufList lN lL lC lLO lR where
  occ_bounds := hC.occ_bounds
  root_mem := hC.root_mem
  numActive_eq := hC.numActive_eq
  lt_next := hC.lt_next
  label_root := hC.label_root
  depth_eq := hC.depth_eq
  label_mem := hC.label_mem
  label_inj := hC.label_inj
  label_surj := hC.label_surj
  edges_wf := hC.edges_wf
  edges_spec := hC.edges_spec
  parent_root := hC.parent_root
  parent_spec := hC.parent_spec
  slink_root := by simp [ConcreteSTree.setSlink, hv0.symm, hC.slink_root]
  slink_spec x hx hx0 hxp := by
    by_cases hxv : x = v
    · subst hxv; exact ⟨sv, hsv, by simp [ConcreteSTree.setSlink], hlab⟩
    · have hnot : x ∉ pending := fun hm => hxp (Finset.mem_erase.mpr ⟨hxv, hm⟩)
      obtain ⟨sx, hsx, hsl, hxl⟩ := hC.slink_spec x hx hx0 hnot
      exact ⟨sx, hsx, by simp [ConcreteSTree.setSlink, hxv, hsl], hxl⟩
  sufDLL := hC.sufDLL
  sufCount_eq := hC.sufCount_eq
  sufList_mem := hC.sufList_mem
  totalSuf_eq := hC.totalSuf_eq
  lot_valid := hC.lot_valid
  lotNodes_eq := hC.lotNodes_eq
  lotLeaves_eq := hC.lotLeaves_eq
  lotChildren_mem := hC.lotChildren_mem
  numEdges_eq := hC.numEdges_eq

/-! ## Op A: `markSufAt` -/

/-- Record a fresh suffix occurrence `p = (i, q)` at an existing non-root node `u` (`O(1)`):
pushes `p` onto `u`'s intrusive suffix list, and if `sufCount u = 0`, adds leaf `2 * u + 1` to
`LeafOrderTree`. -/
@[expose] def ConcreteSTree.markSufAt (st : ConcreteSTree α) (u : ℕ) (p : ℕ × ℕ) :
    ConcreteSTree α :=
  let st1 := st.sufListPush u p
  if st.sufCount u = 0 then
    { st1 with lot := st1.lot.addLeafToNode (2 * u) (2 * u + 1) }
  else st1

omit [LinearOrder α] in
theorem ConcreteSTree.markSufAt_fields (st : ConcreteSTree α) (u : ℕ) (p : ℕ × ℕ) :
    let st' := st.markSufAt u p
    st'.activeNodes = st.activeNodes ∧ st'.depth = st.depth ∧ st'.strArr = st.strArr ∧
    st'.activeStrIds = st.activeStrIds ∧ st'.totalStrLen = st.totalStrLen := by
  dsimp only [ConcreteSTree.markSufAt]
  split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem ConcreteSTree.markSufAt_spec {S : ActiveSet α}
    {occ pending st label sufList lN lL lC lLO lR}
    (hC : ConcreteSTree.CoreValidRep (α := α) occ pending st label sufList lN lL lC lLO lR)
    (hT : st.ComTrieValid S label)
    {u : ℕ} {p : ℕ × ℕ} (hu : u ∈ st.activeNodes) (hp_not : p ∉ occ)
    (hp_bd : p.2 < (st.strArr p.1).size) (hp_eq : (st.strArr p.1).toList.drop p.2 = label u) :
    let st' := st.markSufAt u p
    ∃ lL' lC' lLO' lR',
      st'.CoreValidRep (Insert.insert p occ) pending label
        (fun x => if x = u then p :: sufList u else sufList x) lN lL' lC' lLO' lR' ∧
      st'.ComTrieValid S label := by
  intro st'
  set occ' := Insert.insert p occ
  have hp_sub : OccSubstr st.strArr occ (label u) := (hC.label_mem u hu).occSubstr
  have hsub_iff : ∀ w, OccSubstr st.strArr occ' w ↔ OccSubstr st.strArr occ w := fun w => by
    constructor
    · rintro (rfl | ⟨r, hr, hwr⟩)
      · exact Or.inl rfl
      · rcases Finset.mem_insert.mp hr with rfl | hro
        · exact hp_sub.of_prefix (hp_eq ▸ hwr)
        · exact Or.inr ⟨r, hro, hwr⟩
    · exact OccSubstr.mono (Finset.subset_insert p occ)
  have hnode_iff : ∀ w, IsOccNode st.strArr occ' w ↔ IsOccNode st.strArr occ w := fun w => by
    constructor
    · rintro (rfl | ⟨r, hr, hwr⟩ | ⟨c₁, c₂, hne, h1, h2⟩)
      · exact Or.inl rfl
      · rcases Finset.mem_insert.mp hr with rfl | hro
        · rw [← hwr, hp_eq]; exact hC.label_mem u hu
        · exact Or.inr (Or.inl ⟨r, hro, hwr⟩)
      · exact Or.inr (Or.inr ⟨c₁, c₂, hne, (hsub_iff _).mp h1, (hsub_iff _).mp h2⟩)
    · exact IsOccNode.mono (Finset.subset_insert p occ)
  have hp_not_mem : ∀ x ∈ st.activeNodes, p ∉ sufList x := fun x hx hm =>
    hp_not ((hC.sufList_mem x hx p).mp hm).1
  have hDLL_all : ∀ x ∈ st.activeNodes,
      IsSufDLL (st'.sufHead x) st'.sufPrev st'.sufNext
        (if x = u then p :: sufList u else sufList x) := by
    intro x hx
    have hhead_eq : st'.sufHead x = (st.sufListPush u p).sufHead x := by
      unfold st' ConcreteSTree.markSufAt; split_ifs <;> rfl
    have hprev_eq : st'.sufPrev = (st.sufListPush u p).sufPrev := by
      unfold st' ConcreteSTree.markSufAt; split_ifs <;> rfl
    have hnext_eq : st'.sufNext = (st.sufListPush u p).sufNext := by
      unfold st' ConcreteSTree.markSufAt; split_ifs <;> rfl
    rw [hhead_eq, hprev_eq, hnext_eq]
    by_cases hxu : x = u
    · subst x
      simpa using (hC.sufDLL u hu).push (hp_not_mem u hu)
    · simp only [hxu, ↓reduceIte]
      refine (hC.sufDLL x hx).congr (by simp [hxu])
        (fun y hy => ?_) (fun y hy => ?_)
      · have hyp : y ≠ p := fun h => hp_not_mem x hx (h ▸ hy)
        have hy_not_hd : st.sufHead u ≠ some y := by
          intro hhd
          have hne_u : sufList u ≠ [] := by
            intro hnil; rw [(hC.sufDLL u hu).head_eq, hnil] at hhd; simp at hhd
          obtain ⟨q, hqu, hhq⟩ := (hC.sufDLL u hu).head_mem hne_u
          have hqy : q = y := Option.some.inj (hhq.symm.trans hhd)
          subst hqy
          have h1 := ((hC.sufList_mem u hu q).mp hqu).2
          have h2 := ((hC.sufList_mem x hx q).mp hy).2
          exact hxu (hC.label_inj x hx u hu (h2.symm.trans h1))
        simp [hyp, hy_not_hd]
      · have hyp : y ≠ p := fun h => hp_not_mem x hx (h ▸ hy)
        simp [hyp]
  have hT' : st'.ComTrieValid S label := by
    have heq : st'.activeNodes = st.activeNodes ∧ st'.strNode = st.strNode ∧
        st'.strId = st.strId ∧ st'.inTrie = st.inTrie ∧ st'.desPtr = st.desPtr ∧
        st'.comEdges = st.comEdges ∧ st'.comParent = st.comParent ∧
        st'.numComEdges = st.numComEdges := by
      unfold st' ConcreteSTree.markSufAt
      split_ifs <;> simp
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := heq
    exact {
      strNode_spec := h1 ▸ h2 ▸ hT.strNode_spec
      strId_spec := h1 ▸ h3 ▸ hT.strId_spec
      inTrie_spec := h1 ▸ h4 ▸ hT.inTrie_spec
      desPtr_spec := h1 ▸ h4 ▸ h5 ▸ hT.desPtr_spec
      comEdges_wf := h1 ▸ h6 ▸ hT.comEdges_wf
      comEdges_spec := h1 ▸ h6 ▸ hT.comEdges_spec
      comParent_root := h7 ▸ hT.comParent_root
      comParent_spec := h1 ▸ h6 ▸ h7 ▸ hT.comParent_spec
      comEdges_nonCom := h1 ▸ h6 ▸ hT.comEdges_nonCom
      numComEdges_eq := h1 ▸ h6 ▸ h8 ▸ hT.numComEdges_eq
    }
  have hcore_fields : ∀ (lL' : Finset ℕ) (lC' lLO' : ℕ → List ℕ) (lR' : ℕ → ℕ),
      st'.lot.Valid lN lL' lC' lLO' lR' →
      lL' = (st'.activeNodes.filter fun v => 0 < st'.sufCount v).image (fun v => 2 * v + 1) →
      (∀ x ∈ st'.activeNodes, ∀ z, z ∈ lC' (2 * x) ↔
        (∃ c v, BTree.lookup c (st'.edges x) = some v ∧ z = 2 * v) ∨
        (0 < st'.sufCount x ∧ z = 2 * x + 1)) →
      st'.CoreValidRep occ' pending label
        (fun x => if x = u then p :: sufList u else sufList x) lN lL' lC' lLO' lR' := by
    intro lL' lC' lLO' lR' hlot hL_eq hC_mem
    have hact : st'.activeNodes = st.activeNodes := by
      unfold st' ConcreteSTree.markSufAt; split_ifs <;> simp
    have hstr_eq : st'.strArr = st.strArr := by
      unfold st' ConcreteSTree.markSufAt; split_ifs <;> simp
    have hed_eq : st'.edges = st.edges := by
      unfold st' ConcreteSTree.markSufAt; split_ifs <;> simp
    have hsc_eq : ∀ x, st'.sufCount x = if x = u then st.sufCount u + 1 else st.sufCount x := by
      intro x; unfold st' ConcreteSTree.markSufAt; by_cases h0 : st.sufCount u = 0 <;> simp [h0]
    have htot_eq : st'.totalSufEntries = st.totalSufEntries + 1 := by
      unfold st' ConcreteSTree.markSufAt; split_ifs <;> simp
    exact {
      occ_bounds := fun r hr => by
        rw [hstr_eq]
        rcases Finset.mem_insert.mp hr with rfl | hro
        · exact hp_bd
        · exact hC.occ_bounds r hro
      root_mem := hact ▸ hC.root_mem
      numActive_eq := by
        unfold st' ConcreteSTree.markSufAt
        split_ifs <;> simpa using hC.numActive_eq
      lt_next := by
        unfold st' ConcreteSTree.markSufAt
        split_ifs <;> simpa using hC.lt_next
      label_root := hC.label_root
      depth_eq := by
        unfold st' ConcreteSTree.markSufAt
        split_ifs <;> simpa using hC.depth_eq
      label_mem := fun v hv => by rw [hstr_eq, hnode_iff]; exact hC.label_mem v (hact ▸ hv)
      label_inj := hact ▸ hC.label_inj
      label_surj := fun w hw => hact ▸ hC.label_surj w ((hnode_iff w).mp (hstr_eq ▸ hw))
      edges_wf := hact ▸ hed_eq ▸ hC.edges_wf
      edges_spec := fun x hx c v => by
        rw [hed_eq, hstr_eq, hC.edges_spec x (hact ▸ hx) c v, hact]
        simp only [hnode_iff]
      parent_root := by
        unfold st' ConcreteSTree.markSufAt
        split_ifs <;> simpa using hC.parent_root
      parent_spec := by
        unfold st' ConcreteSTree.markSufAt
        split_ifs <;> simpa using hC.parent_spec
      slink_root := by
        unfold st' ConcreteSTree.markSufAt
        split_ifs <;> simpa using hC.slink_root
      slink_spec := by
        unfold st' ConcreteSTree.markSufAt
        split_ifs <;> simpa using hC.slink_spec
      sufDLL := fun x hx => hDLL_all x (hact ▸ hx)
      sufCount_eq := fun x hx => by
        rw [hsc_eq x]
        by_cases hxu : x = u
        · subst x; simp [hC.sufCount_eq u hu]
        · simp [hxu, hC.sufCount_eq x (hact ▸ hx)]
      sufList_mem := fun x hx r => by
        rw [hstr_eq]
        by_cases hxu : x = u
        · subst x
          simp only [↓reduceIte, List.mem_cons, hC.sufList_mem u hu, occ', Finset.mem_insert]
          exact ⟨fun h => h.elim (fun hrp => ⟨Or.inl hrp, hrp ▸ hp_eq⟩)
              (fun ⟨hro, hstr⟩ => ⟨Or.inr hro, hstr⟩),
            fun ⟨hr, hstr⟩ => hr.elim Or.inl (fun hro => Or.inr ⟨hro, hstr⟩)⟩
        · simp only [hxu, ↓reduceIte, hC.sufList_mem x (hact ▸ hx), occ', Finset.mem_insert]
          exact ⟨fun ⟨hro, hstr⟩ => ⟨Or.inr hro, hstr⟩,
            fun ⟨hr, hstr⟩ => hr.elim (fun hrp => absurd (hC.label_inj x (hact ▸ hx) u hu
              (hstr.symm.trans (hrp ▸ hp_eq))) hxu) (fun hro => ⟨hro, hstr⟩)⟩
      totalSuf_eq := by rw [htot_eq, hC.totalSuf_eq, Finset.card_insert_of_notMem hp_not]
      lot_valid := hlot
      lotNodes_eq := hact ▸ hC.lotNodes_eq
      lotLeaves_eq := hL_eq
      lotChildren_mem := hC_mem
      numEdges_eq := by
        unfold st' ConcreteSTree.markSufAt
        split_ifs <;> simpa using hC.numEdges_eq
    }
  by_cases hsc0 : st.sufCount u = 0
  · have h2u : 2 * u ∈ lN := hC.lotNodes_eq ▸ Finset.mem_image.mpr ⟨u, hu, rfl⟩
    have h2u1_not_L : 2 * u + 1 ∉ lL := by
      rw [hC.lotLeaves_eq, Finset.mem_image]
      rintro ⟨v, hv, hEq⟩
      have hvu : v = u := by omega
      subst hvu; have := (Finset.mem_filter.mp hv).2; omega
    have h2u1_not_N : 2 * u + 1 ∉ lN := by
      intro hm; have := hC.lot_valid.nodes_even _ hm; omega
    obtain ⟨lC', lLO', lR', hlot', hlC_other, hlC_u, _⟩ :=
      LeafOrderTree.addLeafToNode_valid hC.lot_valid h2u h2u1_not_L h2u1_not_N (by omega)
    have hlot_st' : st'.lot = st.lot.addLeafToNode (2 * u) (2 * u + 1) := by
      simp [st', ConcreteSTree.markSufAt, hsc0]
    refine ⟨Insert.insert (2 * u + 1) lL, lC', lLO', lR', hcore_fields _ _ _ _
      (hlot_st' ▸ hlot') ?_ ?_, hT'⟩
    · ext z
      simp only [Finset.mem_insert, hC.lotLeaves_eq, Finset.mem_image, Finset.mem_filter,
        st', ConcreteSTree.markSufAt, ConcreteSTree.sufListPush_activeNodes,
        ConcreteSTree.sufListPush_sufCount, hsc0, ↓reduceIte]
      constructor
      · rintro (rfl | ⟨v, ⟨hv, hpos⟩, rfl⟩)
        · exact ⟨u, ⟨hu, by simp⟩, rfl⟩
        · refine ⟨v, ⟨hv, ?_⟩, rfl⟩
          split_ifs <;> omega
      · rintro ⟨v, ⟨hv, hpos⟩, rfl⟩
        by_cases hvu : v = u
        · subst hvu; exact Or.inl rfl
        · simp only [hvu, ↓reduceIte] at hpos
          exact Or.inr ⟨v, ⟨hv, hpos⟩, rfl⟩
    · intro x hx z
      have hx' : x ∈ st.activeNodes := by
        simpa [st', ConcreteSTree.markSufAt, hsc0] using hx
      have hed_x : st'.edges x = st.edges x := by
        simp [st', ConcreteSTree.markSufAt, hsc0]
      have hsc_x : st'.sufCount x = if x = u then st.sufCount u + 1 else st.sufCount x := by
        simp [st', ConcreteSTree.markSufAt, hsc0]
      rw [hed_x, hsc_x]
      by_cases hxu : x = u
      · subst x
        rw [hlC_u z, hC.lotChildren_mem u hu z]
        simp [hsc0, or_comm]
      · have h2x : 2 * x ∈ lN := hC.lotNodes_eq ▸ Finset.mem_image.mpr ⟨x, hx', rfl⟩
        rw [hlC_other (2 * x) h2x (by omega), hC.lotChildren_mem x hx' z]
        simp [hxu]
  · have hlot_st' : st'.lot = st.lot := by
      simp [st', ConcreteSTree.markSufAt, hsc0]
    refine ⟨lL, lC, lLO, lR, hcore_fields _ _ _ _ (hlot_st' ▸ hC.lot_valid) ?_ ?_, hT'⟩
    · ext z
      simp only [hC.lotLeaves_eq, Finset.mem_image, Finset.mem_filter,
        st', ConcreteSTree.markSufAt, ConcreteSTree.sufListPush_activeNodes,
        ConcreteSTree.sufListPush_sufCount, hsc0, ↓reduceIte]
      refine exists_congr fun v => and_congr_left fun _ => and_congr_right fun _ => ?_
      split_ifs with hvu
      · subst hvu; omega
      · rfl
    · intro x hx z
      have hx' : x ∈ st.activeNodes := by
        simpa [st', ConcreteSTree.markSufAt, hsc0] using hx
      have hed_x : st'.edges x = st.edges x := by
        simp [st', ConcreteSTree.markSufAt, hsc0]
      have hsc_x : st'.sufCount x = if x = u then st.sufCount u + 1 else st.sufCount x := by
        simp [st', ConcreteSTree.markSufAt, hsc0]
      rw [hed_x, hsc_x, hC.lotChildren_mem x hx' z]
      split_ifs with hxu
      · subst hxu; simp [show 0 < st.sufCount x by omega]
      · rfl

/-! ## Op B: `attachLeafAt` -/

/-- Attach a new suffix leaf `z = st.nextNodeId` of depth `d` under existing node `u` along new
first character `a`, pushing occurrence `p = (i, q)` and updating `LeafOrderTree` via
`addLeafToNode` + `wrapLeaf` (`O(log σ + 1)`). -/
@[expose] def ConcreteSTree.attachLeafAt (st : ConcreteSTree α) (u : ℕ) (a : α) (d : ℕ)
    (p : ℕ × ℕ) : ConcreteSTree α × ℕ × ℕ :=
  let z := st.nextNodeId
  let insCost := (BTree.insertQ 2 a z (st.edges u)).countQueries BTree.orderOracle
  let lot1 := st.lot.addLeafToNode (2 * u) (2 * z + 1)
  let lot2 := lot1.wrapLeaf (2 * u) (2 * z + 1) (2 * z)
  let st1 : ConcreteSTree α := {
    st with
    activeNodes := Insert.insert z st.activeNodes
    numActiveNodes := st.numActiveNodes + 1
    nextNodeId := z + 1
    depth := fun x => if x = z then d else st.depth x
    parent := fun x => if x = z then some u else st.parent x
    edges := fun x =>
      if x = z then .leaf
      else if x = u then BTree.insert 2 a z (st.edges u)
      else st.edges x
    slink := fun x => if x = z then none else st.slink x
    sufCount := fun x => if x = z then 0 else st.sufCount x
    sufHead := fun x => if x = z then none else st.sufHead x
    lot := lot2
    strId := fun x => if x = z then none else st.strId x
    inTrie := fun x => if x = z then false else st.inTrie x
    desPtr := fun x => if x = z then 0 else st.desPtr x
    comParent := fun x => if x = z then none else st.comParent x
    comEdges := fun x => if x = z then .leaf else st.comEdges x
    numEdges := st.numEdges + 1
  }
  (st1.sufListPush z p, z, insCost + 4)

theorem ConcreteSTree.attachLeafAt_fields (st : ConcreteSTree α) (u : ℕ) (a : α) (d : ℕ)
    (p : ℕ × ℕ) :
    let (st1, z, _) := st.attachLeafAt u a d p
    st1.activeStrIds = st.activeStrIds ∧ st1.strArr = st.strArr ∧
    st1.totalStrLen = st.totalStrLen ∧ st1.activeNodes = Insert.insert z st.activeNodes :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem ConcreteSTree.attachLeafAt_spec [Fintype α] {S : ActiveSet α}
    {occ pending st label sufList lN lL lC lLO lR}
    (hC : ConcreteSTree.CoreValidRep (α := α) occ pending st label sufList lN lL lC lLO lR)
    (hT : st.ComTrieValid S label)
    (hstr : ∀ j ∈ S.ids, (st.strArr j).toList = S.strOf j)
    (hsub : activeOcc S ⊆ occ)
    {u : ℕ} {a : α} {p : ℕ × ℕ}
    (hu : u ∈ st.activeNodes) (hlk_none : BTree.lookup a (st.edges u) = none)
    (hp_not : p ∉ occ) (hp_bd : p.2 < (st.strArr p.1).size)
    (hpref : label u ++ [a] <+: (st.strArr p.1).toList.drop p.2) :
    let w := (st.strArr p.1).toList.drop p.2
    let (st', z, cost) := st.attachLeafAt u a w.length p
    z = st.nextNodeId ∧ z ∉ st.activeNodes ∧
    cost ≤ 4 * (Nat.log 2 (Fintype.card α) + 1) + 4 ∧
    ∃ lN' lL' lC' lLO' lR',
      st'.CoreValidRep (Insert.insert p occ) (Insert.insert z pending)
        (fun x => if x = z then w else label x)
        (fun x => if x = z then [p] else sufList x) lN' lL' lC' lLO' lR' ∧
      st'.ComTrieValid S (fun x => if x = z then w else label x) := by
  dsimp only [ConcreteSTree.attachLeafAt]
  set w := (st.strArr p.1).toList.drop p.2
  set z := st.nextNodeId
  set occ' := Insert.insert p occ
  set label' : ℕ → List α := fun x => if x = z then w else label x
  set sufList' : ℕ → List (ℕ × ℕ) := fun x => if x = z then [p] else sufList x
  have hz_not : z ∉ st.activeNodes := fun hm => Nat.lt_irrefl z (hC.lt_next z hm)
  have hz0 : z ≠ 0 := fun h => hz_not (h ▸ hC.root_mem)
  have hzu : z ≠ u := fun h => hz_not (h ▸ hu)
  have hua_not_sub : ¬ OccSubstr st.strArr occ (label u ++ [a]) := by
    rintro (hnil | ⟨r, hr, hru⟩)
    · simp at hnil
    · have hsr_occ : IsOccNode st.strArr occ ((st.strArr r.1).toList.drop r.2) :=
        Or.inr (Or.inl ⟨r, hr, rfl⟩)
      obtain ⟨vr, hvr_act, hvr_eq⟩ := hC.label_surj _ hsr_occ
      have huvr : label u <+: label vr := hvr_eq.symm ▸ (List.prefix_append _ _).trans hru
      have hne_uv : u ≠ vr := fun h => by
        have := (h ▸ (hvr_eq.symm ▸ hru)).length_le; simp at this
      obtain ⟨a', v', hlk', _, hv'r⟩ := hC.exists_child_prefix hu hvr_act huvr hne_uv
      have ha' : a' = a := by
        obtain ⟨r₁, hr₁⟩ := ((hC.edges_spec u hu a' v').mp hlk').2.1.trans hv'r
        obtain ⟨r₂, hr₂⟩ := hvr_eq.symm ▸ hru
        have hget : (label u ++ [a'] ++ r₁)[(label u).length]? =
            (label u ++ [a] ++ r₂)[(label u).length]? := by rw [hr₁, hr₂]
        simpa [List.append_assoc] using hget
      rw [ha', hlk_none] at hlk'; simp at hlk'
  have hw_not_sub : ¬ OccSubstr st.strArr occ w := fun hw => hua_not_sub (hw.of_prefix hpref)
  have hw_not_trie : ¬ IsActiveTrieNode S w := fun ht =>
    hw_not_sub (((occSubstr_activeOcc_iff hstr).mpr ht.isActiveSubstr).mono hsub)
  have hsub_iff : ∀ x, OccSubstr st.strArr occ' x ↔ OccSubstr st.strArr occ x ∨ x <+: w :=
    fun x => by
      simp only [occSubstr_iff, occ', Finset.mem_insert]
      constructor
      · rintro (rfl | ⟨r, rfl | hro, hxr⟩)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr hxr
        · exact Or.inl (Or.inr ⟨r, hro, hxr⟩)
      · rintro ((rfl | ⟨r, hro, hxr⟩) | hxw)
        · exact Or.inl rfl
        · exact Or.inr ⟨r, Or.inr hro, hxr⟩
        · exact Or.inr ⟨p, Or.inl rfl, hxw⟩
  have hnode_iff : ∀ x, IsOccNode st.strArr occ' x ↔ IsOccNode st.strArr occ x ∨ x = w :=
    fun x => by
    constructor
    · rintro (rfl | ⟨r, hr, hxr⟩ | ⟨c₁, c₂, hne, h1, h2⟩)
      · exact Or.inl (Or.inl rfl)
      · rcases Finset.mem_insert.mp hr with rfl | hro
        · exact Or.inr hxr.symm
        · exact Or.inl (Or.inr (Or.inl ⟨r, hro, hxr⟩))
      · rcases (hsub_iff _).mp h1 with h1o | h1w <;> rcases (hsub_iff _).mp h2 with h2o | h2w
        · exact Or.inl (Or.inr (Or.inr ⟨c₁, c₂, hne, h1o, h2o⟩))
        · left
          by_cases hxu : x.length ≤ (label u).length
          · by_cases hxeq : x = label u
            · exact hxeq ▸ hC.label_mem u hu
            · have hxu_p : x <+: label u :=
                List.prefix_of_prefix_length_le ((List.prefix_append _ _).trans h2w)
                  ((List.prefix_append _ _).trans hpref) hxu
              have hlt : x.length < (label u).length :=
                lt_of_le_of_ne hxu fun h => hxeq (hxu_p.eq_of_length h)
              have h2u : x ++ [c₂] <+: label u :=
                List.prefix_of_prefix_length_le h2w ((List.prefix_append _ _).trans hpref)
                  (by simp; omega)
              exact Or.inr (Or.inr ⟨c₁, c₂, hne, h1o, (hC.label_mem u hu).occSubstr.of_prefix h2u⟩)
          · exfalso
            have hux : label u ++ [a] <+: x :=
              List.prefix_of_prefix_length_le hpref ((List.prefix_append _ _).trans h2w)
                (by simp; omega)
            exact hua_not_sub (h1o.of_prefix (hux.trans (List.prefix_append x [c₁])))
        · left
          by_cases hxu : x.length ≤ (label u).length
          · by_cases hxeq : x = label u
            · exact hxeq ▸ hC.label_mem u hu
            · have hxu_p : x <+: label u :=
                List.prefix_of_prefix_length_le ((List.prefix_append _ _).trans h1w)
                  ((List.prefix_append _ _).trans hpref) hxu
              have hlt : x.length < (label u).length :=
                lt_of_le_of_ne hxu fun h => hxeq (hxu_p.eq_of_length h)
              have h1u : x ++ [c₁] <+: label u :=
                List.prefix_of_prefix_length_le h1w ((List.prefix_append _ _).trans hpref)
                  (by simp; omega)
              exact Or.inr (Or.inr ⟨c₁, c₂, hne, (hC.label_mem u hu).occSubstr.of_prefix h1u, h2o⟩)
          · exfalso
            have hux : label u ++ [a] <+: x :=
              List.prefix_of_prefix_length_le hpref ((List.prefix_append _ _).trans h1w)
                (by simp; omega)
            exact hua_not_sub (h2o.of_prefix (hux.trans (List.prefix_append x [c₂])))
        · exfalso
          obtain ⟨r₁, hr₁⟩ := h1w; obtain ⟨r₂, hr₂⟩ := h2w
          have hget : (x ++ [c₁] ++ r₁)[x.length]? = (x ++ [c₂] ++ r₂)[x.length]? := by
            rw [hr₁, hr₂]
          exact hne (by simpa [List.append_assoc] using hget)
    · rintro (ho | rfl)
      · exact ho.mono (Finset.subset_insert p occ)
      · exact Or.inr (Or.inl ⟨p, Finset.mem_insert_self _ _, rfl⟩)
  -- `LeafOrderTree`: `addLeafToNode (2 * u) (2 * z + 1)` then `wrapLeaf (2 * u) (2 * z + 1) (2 *
  -- z)`.
  have h2u : 2 * u ∈ lN := hC.lotNodes_eq ▸ Finset.mem_image.mpr ⟨u, hu, rfl⟩
  have h2z_not_N : 2 * z ∉ lN := by
    rw [hC.lotNodes_eq, Finset.mem_image]; rintro ⟨v, hv, hEq⟩; exact hz_not ((by omega : v =
      z) ▸ hv)
  have h2z_not_L : 2 * z ∉ lL := fun hm => by have := hC.lot_valid.leaves_odd _ hm; omega
  have h2z1_not_N : 2 * z + 1 ∉ lN := fun hm => by have := hC.lot_valid.nodes_even _ hm; omega
  have h2z1_not_L : 2 * z + 1 ∉ lL := by
    rw [hC.lotLeaves_eq, Finset.mem_image]
    rintro ⟨v, hv, hEq⟩; exact hz_not ((by omega : v = z) ▸ (Finset.mem_filter.mp hv).1)
  obtain ⟨lC1, lLO1, lR1, hlot1, hlC1_other, hlC1_u, _⟩ :=
    LeafOrderTree.addLeafToNode_valid hC.lot_valid h2u h2z1_not_L h2z1_not_N (by omega)
  have hu_ok1 : 2 * u = 0 ∨ (lC1 (2 * u)).length ≥ 2 := by
    by_cases hu0 : u = 0
    · exact Or.inl (by omega)
    · right
      have hne_old : lC (2 * u) ≠ [] := by
        rcases hC.lot_valid.nonroot_children (2 * u) h2u (by omega) with h2 | ⟨ℓ, _, h1⟩
        · intro h; rw [h] at h2; simp at h2
        · rw [h1]; simp
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hne_old
      have hy_ne : y ≠ 2 * z + 1 := fun h =>
        (hC.lot_valid.child_mem (2 * u) h2u y hy).elim (fun hn => h2z1_not_N (h ▸ hn))
          (fun hl => h2z1_not_L (h ▸ hl))
      have hnd1 := (hlot1.sib (2 * u) h2u).nodup
      have h1lt : 1 < (lC1 (2 * u)).toFinset.card := Finset.one_lt_card_iff.mpr
        ⟨2 * z + 1, y, List.mem_toFinset.mpr ((hlC1_u _).mpr (Or.inl rfl)),
          List.mem_toFinset.mpr ((hlC1_u _).mpr (Or.inr hy)), hy_ne.symm⟩
      rw [List.toFinset_card_of_nodup hnd1] at h1lt; omega
  have hlot2 := LeafOrderTree.wrapLeaf_valid hlot1 h2u ((hlC1_u _).mpr (Or.inl rfl))
    (Finset.mem_insert_self _ _) h2z_not_N
    (by simp [h2z_not_L] : 2 * z ∉ Insert.insert (2 * z + 1) lL) (by omega) hu_ok1
  have hwf_u : BTree.IsWF 2 (st.edges u) := hC.edges_wf u hu
  have hcost_le : (BTree.insertQ 2 a z (st.edges u)).countQueries BTree.orderOracle ≤
      4 * (Nat.log 2 (Fintype.card α) + 1) := btree_insertQ_cost_le hwf_u a z
  have hsz_ins : (BTree.insert 2 a z (st.edges u)).size = (st.edges u).size + 1 := by
    rw [BTree.size_insert hwf_u a z, hlk_none]; rfl
  refine ⟨rfl, hz_not, by omega, Insert.insert (2 * z) lN, Insert.insert (2 * z + 1) lL,
    (fun x => if x = 2 * z then [2 * z + 1]
      else if x = 2 * u then LeafOrderTree.listReplace (lC1 (2 * u)) (2 * z + 1) (2 * z)
      else lC1 x),
    (fun x => if x = 2 * z then lLO1 (2 * z + 1) else lLO1 x),
    (fun x => if x = 2 * z then 2 * lR1 (2 * u) + 1 else 2 * lR1 x), ?_, ?_⟩
  · exact {
      occ_bounds := fun r hr => by
        rcases Finset.mem_insert.mp hr with rfl | hro
        · exact hp_bd
        · exact hC.occ_bounds r hro
      root_mem := Finset.mem_insert_of_mem hC.root_mem
      numActive_eq := by
        simp [Finset.card_insert_of_notMem hz_not, hC.numActive_eq]
      lt_next := fun v hv => by
        simp only [ConcreteSTree.sufListPush_activeNodes, ConcreteSTree.sufListPush_nextNodeId,
          Finset.mem_insert] at hv ⊢
        rcases hv with rfl | hvo
        · omega
        · have := hC.lt_next v hvo; omega
      label_root := by simp [label', hz0.symm, hC.label_root]
      depth_eq := fun v hv => by
        simp only [ConcreteSTree.sufListPush_activeNodes, ConcreteSTree.sufListPush_depth,
          Finset.mem_insert] at hv ⊢
        rcases hv with rfl | hvo
        · simp [label']
        · have hvz : v ≠ z := fun h => hz_not (h ▸ hvo)
          simp [label', hvz, hC.depth_eq v hvo]
      label_mem := fun v hv => by
        simp only [ConcreteSTree.sufListPush_activeNodes, ConcreteSTree.sufListPush_strArr,
          Finset.mem_insert] at hv ⊢
        rw [hnode_iff]
        rcases hv with rfl | hvo
        · exact Or.inr (by simp [label'])
        · have hvz : v ≠ z := fun h => hz_not (h ▸ hvo)
          simp only [label', hvz, ↓reduceIte]; exact Or.inl (hC.label_mem v hvo)
      label_inj := fun x hx y hy heq => by
        simp only [ConcreteSTree.sufListPush_activeNodes, Finset.mem_insert] at hx hy
        rcases hx with rfl | hxo <;> rcases hy with rfl | hyo
        · rfl
        · exfalso
          have hyz : y ≠ z := fun h => hz_not (h ▸ hyo)
          simp only [label', ↓reduceIte, hyz] at heq
          exact hw_not_sub (heq ▸ (hC.label_mem y hyo).occSubstr)
        · exfalso
          have hxz : x ≠ z := fun h => hz_not (h ▸ hxo)
          simp only [label', ↓reduceIte, hxz] at heq
          exact hw_not_sub (heq.symm ▸ (hC.label_mem x hxo).occSubstr)
        · have hxz : x ≠ z := fun h => hz_not (h ▸ hxo)
          have hyz : y ≠ z := fun h => hz_not (h ▸ hyo)
          simp only [label', hxz, hyz, ↓reduceIte] at heq
          exact hC.label_inj x hxo y hyo heq
      label_surj := fun x hx => by
        rcases (hnode_iff x).mp hx with hxo | rfl
        · obtain ⟨v, hvo, hveq⟩ := hC.label_surj x hxo
          have hvz : v ≠ z := fun h => hz_not (h ▸ hvo)
          exact ⟨v, Finset.mem_insert_of_mem hvo, by simp [label', hvz, hveq]⟩
        · exact ⟨z, Finset.mem_insert_self _ _, by simp [label']⟩
      edges_wf := fun v hv => by
        simp only [ConcreteSTree.sufListPush_activeNodes, ConcreteSTree.sufListPush_edges,
          Finset.mem_insert] at hv ⊢
        rcases hv with rfl | hvo
        · simp [btree_isWF_leaf]
        · have hvz : v ≠ z := fun h => hz_not (h ▸ hvo)
          simp only [hvz, ↓reduceIte]
          split_ifs with hvu
          · subst hvu; exact hwf_u.insert a z
          · exact hC.edges_wf v hvo
      edges_spec := fun x hx c v => by
        simp only [ConcreteSTree.sufListPush_activeNodes, ConcreteSTree.sufListPush_edges,
          ConcreteSTree.sufListPush_strArr, Finset.mem_insert] at hx ⊢
        rcases hx with rfl | hxo
        · simp only [↓reduceIte, BTree.lookup_leaf, reduceCtorEq, false_iff, not_and]
          rintro (rfl | hvo) hpre
          · have := hpre.length_le; simp [label'] at this
          · exfalso
            have hvz : v ≠ z := fun h => hz_not (h ▸ hvo)
            simp only [label', ↓reduceIte, hvz] at hpre
            exact hw_not_sub
              ((hC.label_mem v hvo).occSubstr.of_prefix ((List.prefix_append _ _).trans hpre))
        · have hxz : x ≠ z := fun h => hz_not (h ▸ hxo)
          simp only [hxz, ↓reduceIte]
          by_cases hxu : x = u
          · subst x
            simp only [↓reduceIte, BTree.lookup_insert hwf_u]
            by_cases hca : c = a
            · subst c
              simp only [↓reduceIte, Option.some.injEq]
              constructor
              · rintro rfl
                refine ⟨Or.inl rfl, by simp [label', hzu.symm, hpref], fun y hy huy hyw => ?_⟩
                simp only [label', ↓reduceIte, hzu.symm] at huy hyw ⊢
                rcases (hnode_iff y).mp hy with hyo | rfl
                · left
                  by_contra hne
                  have hlt : (label u).length < y.length :=
                    lt_of_le_of_ne huy.length_le fun h => hne (huy.eq_of_length h).symm
                  have hua_y : label u ++ [a] <+: y :=
                    List.prefix_of_prefix_length_le hpref hyw (by simp; omega)
                  exact hua_not_sub (hyo.occSubstr.of_prefix hua_y)
                · exact Or.inr rfl
              · rintro ⟨rfl | hvo, hpre, _⟩
                · rfl
                · exfalso
                  have hvz : v ≠ z := fun h => hz_not (h ▸ hvo)
                  simp only [label', hzu.symm, hvz, ↓reduceIte] at hpre
                  exact hua_not_sub ((hC.label_mem v hvo).occSubstr.of_prefix hpre)
            · simp only [hca, ↓reduceIte, hC.edges_spec u hu c v]
              constructor
              · rintro ⟨hvo, hpre, hmid⟩
                have hvz : v ≠ z := fun h => hz_not (h ▸ hvo)
                refine ⟨Or.inr hvo, by simp [label', hzu.symm, hvz, hpre], fun y hy huy hyw => ?_⟩
                simp only [label', hzu.symm, hvz, ↓reduceIte] at huy hyw ⊢
                rcases (hnode_iff y).mp hy with hyo | rfl
                · exact hmid y hyo huy hyw
                · exact absurd ((hC.label_mem v hvo).occSubstr.of_prefix hyw) hw_not_sub
              · rintro ⟨rfl | hvo, hpre, hmid⟩
                · exfalso
                  simp only [label', hzu.symm, ↓reduceIte] at hpre
                  obtain ⟨r₁, hr₁⟩ := hpre; obtain ⟨r₂, hr₂⟩ := hpref
                  have hget : (label u ++ [c] ++ r₁)[(label u).length]? =
                      (label u ++ [a] ++ r₂)[(label u).length]? := by rw [hr₁, hr₂]
                  exact hca (by simpa [List.append_assoc] using hget)
                · have hvz : v ≠ z := fun h => hz_not (h ▸ hvo)
                  simp only [label', hzu.symm, hvz, ↓reduceIte] at hpre hmid
                  exact ⟨hvo, hpre,
                    fun y hy huy hyw => hmid y ((hnode_iff y).mpr (Or.inl hy)) huy hyw⟩
          · simp only [hxu, ↓reduceIte, hC.edges_spec x hxo c v]
            constructor
            · rintro ⟨hvo, hpre, hmid⟩
              have hvz : v ≠ z := fun h => hz_not (h ▸ hvo)
              refine ⟨Or.inr hvo, by simp [label', hxz, hvz, hpre], fun y hy hxy hyv => ?_⟩
              simp only [label', hxz, hvz, ↓reduceIte] at hxy hyv ⊢
              rcases (hnode_iff y).mp hy with hyo | rfl
              · exact hmid y hyo hxy hyv
              · exact absurd ((hC.label_mem v hvo).occSubstr.of_prefix hyv) hw_not_sub
            · rintro ⟨rfl | hvo, hpre, hmid⟩
              · exfalso
                simp only [label', hxz, ↓reduceIte] at hpre
                have hxw : label x <+: w := (List.prefix_append _ _).trans hpre
                have hxu_le : (label x).length ≤ (label u).length := by
                  by_contra hgt
                  have hux : label u ++ [a] <+: label x :=
                    List.prefix_of_prefix_length_le hpref hxw (by simp; omega)
                  exact hua_not_sub ((hC.label_mem x hxo).occSubstr.of_prefix hux)
                have hxu_p : label x <+: label u :=
                  List.prefix_of_prefix_length_le hxw ((List.prefix_append _ _).trans hpref) hxu_le
                have hlt : (label x).length < (label u).length :=
                  lt_of_le_of_ne hxu_le fun h =>
                    hxu (hC.label_inj x hxo u hu (hxu_p.eq_of_length h))
                have hxc_u : label x ++ [c] <+: label u :=
                  List.prefix_of_prefix_length_le hpre ((List.prefix_append _ _).trans hpref)
                    (by simp; omega)
                rcases hmid (label u) ((hnode_iff _).mpr (Or.inl (hC.label_mem u hu)))
                    (by simp [label', hxz, hxu_p]) (by simp [label',
                      (List.prefix_append _ _).trans hpref]) with
                    h1 | h2
                · simp only [label', hxz,
                  ↓reduceIte] at h1; exact hxu (hC.label_inj x hxo u hu h1.symm)
                · simp only [label',
                  ↓reduceIte] at h2; exact hw_not_sub (h2 ▸ (hC.label_mem u hu).occSubstr)
              · have hvz : v ≠ z := fun h => hz_not (h ▸ hvo)
                simp only [label', hxz, hvz, ↓reduceIte] at hpre hmid
                exact ⟨hvo, hpre,
                  fun y hy hxy hyv => hmid y ((hnode_iff y).mpr (Or.inl hy)) hxy hyv⟩
      parent_root := by simp [hz0.symm, hC.parent_root]
      parent_spec := fun v hv hv0 => by
        simp only [ConcreteSTree.sufListPush_activeNodes, ConcreteSTree.sufListPush_parent,
          ConcreteSTree.sufListPush_edges, Finset.mem_insert] at hv ⊢
        rcases hv with rfl | hvo
        · exact ⟨u, Or.inr hu, a, by simp, by simp [hzu.symm, BTree.lookup_insert hwf_u]⟩
        · have hvz : v ≠ z := fun h => hz_not (h ▸ hvo)
          obtain ⟨q, hqo, c, hpar, hlk⟩ := hC.parent_spec v hvo hv0
          have hqz : q ≠ z := fun h => hz_not (h ▸ hqo)
          refine ⟨q, Or.inr hqo, c, by simp [hvz, hpar], ?_⟩
          simp only [hqz, ↓reduceIte]
          by_cases hqu : q = u
          · subst hqu
            have hca : c ≠ a := fun h => by rw [h, hlk_none] at hlk; simp at hlk
            simp [BTree.lookup_insert hwf_u, hca, hlk]
          · simp [hqu, hlk]
      slink_root := by simp [hz0.symm, hC.slink_root]
      slink_spec := fun v hv hv0 hvp => by
        simp only [ConcreteSTree.sufListPush_activeNodes, ConcreteSTree.sufListPush_slink,
          Finset.mem_insert] at hv ⊢
        have hvz : v ≠ z := fun h => hvp (h ▸ Finset.mem_insert_self _ _)
        have hvo : v ∈ st.activeNodes := hv.resolve_left hvz
        have hnot : v ∉ pending := fun hm => hvp (Finset.mem_insert_of_mem hm)
        obtain ⟨sv, hsv, hsl, hlab⟩ := hC.slink_spec v hvo hv0 hnot
        have hsvz : sv ≠ z := fun h => hz_not (h ▸ hsv)
        exact ⟨sv, Or.inr hsv, by simp [hvz, hsl], by simp [label', hvz, hsvz, hlab]⟩
      sufDLL := fun v hv => by
        simp only [ConcreteSTree.sufListPush_activeNodes, ConcreteSTree.sufListPush_sufHead,
          ConcreteSTree.sufListPush_sufPrev, ConcreteSTree.sufListPush_sufNext,
          Finset.mem_insert] at hv ⊢
        rcases hv with rfl | hvo
        · simpa [sufList'] using (IsSufDLL.nil st.sufPrev st.sufNext).push (List.not_mem_nil (a :=
          p))
        · have hvz : v ≠ z := fun h => hz_not (h ▸ hvo)
          simp only [sufList', hvz, ↓reduceIte]
          refine (hC.sufDLL v hvo).congr rfl (fun y hy => ?_) (fun y hy => ?_)
          · have hyp : y ≠ p := fun h => hp_not ((hC.sufList_mem v hvo p).mp (h ▸ hy)).1
            simp [hyp]
          · have hyp : y ≠ p := fun h => hp_not ((hC.sufList_mem v hvo p).mp (h ▸ hy)).1
            simp [hyp]
      sufCount_eq := fun v hv => by
        simp only [ConcreteSTree.sufListPush_activeNodes, ConcreteSTree.sufListPush_sufCount,
          Finset.mem_insert] at hv ⊢
        rcases hv with rfl | hvo
        · simp [sufList']
        · have hvz : v ≠ z := fun h => hz_not (h ▸ hvo)
          simp [sufList', hvz, hC.sufCount_eq v hvo]
      sufList_mem := fun v hv r => by
        simp only [ConcreteSTree.sufListPush_activeNodes, ConcreteSTree.sufListPush_strArr,
          Finset.mem_insert] at hv ⊢
        rcases hv with rfl | hvo
        · simp only [sufList', label', ↓reduceIte, List.mem_singleton, occ', Finset.mem_insert]
          exact ⟨fun h => ⟨Or.inl h, by rw [h]⟩,
            fun ⟨hr, hstr⟩ => hr.elim id fun hro => absurd (Or.inr ⟨r, hro,
              hstr ▸ List.prefix_rfl⟩) hw_not_sub⟩
        · have hvz : v ≠ z := fun h => hz_not (h ▸ hvo)
          simp only [sufList', label', hvz, ↓reduceIte, hC.sufList_mem v hvo r, occ',
            Finset.mem_insert]
          exact ⟨fun ⟨hro, hstr⟩ => ⟨Or.inr hro, hstr⟩,
            fun ⟨hr, hstr⟩ => hr.elim (fun hrp => by
              rw [hrp] at hstr
              have hweq : w = label v := hstr
              exact absurd (hweq ▸ (hC.label_mem v hvo).occSubstr) hw_not_sub)
              (fun hro => ⟨hro, hstr⟩)⟩
      totalSuf_eq := by
        simp only [ConcreteSTree.sufListPush_totalSufEntries, hC.totalSuf_eq, occ',
          Finset.card_insert_of_notMem hp_not]
      lot_valid := hlot2
      lotNodes_eq := by simp [Finset.image_insert, hC.lotNodes_eq]
      lotLeaves_eq := by
        ext y
        simp only [ConcreteSTree.sufListPush_activeNodes, ConcreteSTree.sufListPush_sufCount,
          Finset.mem_insert, hC.lotLeaves_eq, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro (rfl | ⟨v, ⟨hvo, hpos⟩, rfl⟩)
          · exact ⟨z, ⟨Or.inl rfl, by simp⟩, rfl⟩
          · have hvz : v ≠ z := fun h => hz_not (h ▸ hvo)
            exact ⟨v, ⟨Or.inr hvo, by simp [hvz, hpos]⟩, rfl⟩
        · rintro ⟨v, ⟨rfl | hvo, hpos⟩, rfl⟩
          · exact Or.inl rfl
          · have hvz : v ≠ z := fun h => hz_not (h ▸ hvo)
            simp only [hvz, ↓reduceIte] at hpos
            exact Or.inr ⟨v, ⟨hvo, hpos⟩, rfl⟩
      lotChildren_mem := fun x hx y => by
        simp only [ConcreteSTree.sufListPush_activeNodes, ConcreteSTree.sufListPush_edges,
          ConcreteSTree.sufListPush_sufCount, Finset.mem_insert] at hx ⊢
        rcases hx with rfl | hxo
        · simp [BTree.lookup_leaf]
        · have hxz : x ≠ z := fun h => hz_not (h ▸ hxo)
          simp only [show 2 * x ≠ 2 * z by omega, ↓reduceIte, hxz]
          by_cases hxu : x = u
          · subst x
            simp only [↓reduceIte]
            have hnd1 := (hlot1.sib (2 * u) h2u).nodup
            rw [LeafOrderTree.mem_listReplace_iff hnd1 ((hlC1_u _).mpr (Or.inl rfl)), hlC1_u]
            simp only [hC.lotChildren_mem u hu, BTree.lookup_insert hwf_u]
            constructor
            · rintro (rfl | ⟨h1 | h2, hne⟩)
              · exact Or.inl ⟨a, z, by simp, rfl⟩
              · exact absurd h1 hne
              · rcases h2 with ⟨c, v, hlk, rfl⟩ | ⟨hpos, rfl⟩
                · have hca : c ≠ a := fun h => by rw [h, hlk_none] at hlk; simp at hlk
                  exact Or.inl ⟨c, v, by simp [hca, hlk], rfl⟩
                · exact Or.inr ⟨hpos, rfl⟩
            · rintro (⟨c, v, hlk, rfl⟩ | ⟨hpos, rfl⟩)
              · by_cases hca : c = a
                · subst hca; simp only [↓reduceIte, Option.some.injEq] at hlk
                  subst hlk; exact Or.inl rfl
                · simp only [hca, ↓reduceIte] at hlk
                  refine Or.inr ⟨Or.inr (Or.inl ⟨c, v, hlk, rfl⟩), by omega⟩
              · refine Or.inr ⟨Or.inr (Or.inr ⟨hpos, rfl⟩), by omega⟩
          · simp only [show 2 * x ≠ 2 * u by omega, ↓reduceIte, hxu]
            have h2x : 2 * x ∈ lN := hC.lotNodes_eq ▸ Finset.mem_image.mpr ⟨x, hxo, rfl⟩
            rw [hlC1_other (2 * x) h2x (by omega), hC.lotChildren_mem x hxo y]
      numEdges_eq := by
        simp only [ConcreteSTree.sufListPush_numEdges, ConcreteSTree.sufListPush_activeNodes,
          ConcreteSTree.sufListPush_edges, Finset.sum_insert hz_not, ↓reduceIte, BTree.size_leaf,
          Nat.zero_add]
        have hsum : ∑ v ∈ st.activeNodes, (if v = z then (BTree.leaf : BTree α ℕ)
            else if v = u then BTree.insert 2 a z (st.edges u) else st.edges v).size =
            (∑ v ∈ st.activeNodes, (st.edges v).size) + 1 := by
          rw [← Finset.add_sum_erase _ _ hu,
            ← Finset.add_sum_erase _ (fun v => (st.edges v).size) hu]
          have h1 : (if u = z then (BTree.leaf : BTree α ℕ)
              else if u = u then BTree.insert 2 a z (st.edges u) else st.edges u).size =
              (st.edges u).size + 1 := by simp [hzu.symm, hsz_ins]
          rw [h1]
          have h2 : ∑ v ∈ st.activeNodes.erase u, (if v = z then (BTree.leaf : BTree α ℕ)
              else if v = u then BTree.insert 2 a z (st.edges u) else st.edges v).size =
              ∑ v ∈ st.activeNodes.erase u, (st.edges v).size := by
            refine Finset.sum_congr rfl fun v hv => ?_
            have hvz : v ≠ z := fun h => hz_not (h ▸ (Finset.mem_erase.mp hv).2)
            simp [hvz, (Finset.mem_erase.mp hv).1]
          rw [h2]; omega
        rw [hsum, hC.numEdges_eq]
    }
  · have hw_not_com : ¬ IsActiveComTrieNode S w := fun hc =>
      hw_not_trie (mem_activeTrieNodes_iff.mp ((obs_suffix_tree_induced S).2.1
        ((obs_suffix_tree_induced S).1 (mem_activeComTrieNodes_iff.mpr hc))))
    exact {
      strNode_spec := fun j hj => by
        obtain ⟨hn, hl⟩ := hT.strNode_spec j hj
        have hnz : st.strNode j ≠ z := fun h => hz_not (h ▸ hn)
        exact ⟨Finset.mem_insert_of_mem hn, by simp [label', hnz, hl]⟩
      strId_spec := fun v hv j => by
        simp only [ConcreteSTree.sufListPush_activeNodes, ConcreteSTree.sufListPush_strId,
          Finset.mem_insert] at hv ⊢
        rcases hv with rfl | hvo
        · simp only [↓reduceIte, reduceCtorEq, false_iff, label', not_and]
          intro hj hEq; exact hw_not_trie (Or.inr ⟨j, hj, hEq ▸ List.prefix_rfl⟩)
        · have hvz : v ≠ z := fun h => hz_not (h ▸ hvo)
          simp [hvz, label', hT.strId_spec v hvo j]
      inTrie_spec := fun v hv => by
        simp only [ConcreteSTree.sufListPush_activeNodes, ConcreteSTree.sufListPush_inTrie,
          Finset.mem_insert] at hv ⊢
        rcases hv with rfl | hvo
        · simp [label', hw_not_trie]
        · have hvz : v ≠ z := fun h => hz_not (h ▸ hvo)
          simp [hvz, label', hT.inTrie_spec v hvo]
      desPtr_spec := fun v hv hin => by
        simp only [ConcreteSTree.sufListPush_activeNodes, ConcreteSTree.sufListPush_inTrie,
          ConcreteSTree.sufListPush_desPtr, Finset.mem_insert] at hv hin ⊢
        rcases hv with rfl | hvo
        · simp at hin
        · have hvz : v ≠ z := fun h => hz_not (h ▸ hvo)
          simp only [hvz, ↓reduceIte] at hin ⊢
          obtain ⟨hd, hdl⟩ := hT.desPtr_spec v hvo hin
          have hdz : st.desPtr v ≠ z := fun h => hz_not (h ▸ hd)
          exact ⟨Or.inr hd, by simp [label', hvz, hdz, hdl]⟩
      comEdges_wf := fun v hv => by
        simp only [ConcreteSTree.sufListPush_activeNodes, ConcreteSTree.sufListPush_comEdges,
          Finset.mem_insert] at hv ⊢
        rcases hv with rfl | hvo
        · simp [btree_isWF_leaf]
        · have hvz : v ≠ z := fun h => hz_not (h ▸ hvo)
          simp [hvz, hT.comEdges_wf v hvo]
      comEdges_spec := fun x hx c v => by
        simp only [ConcreteSTree.sufListPush_activeNodes, ConcreteSTree.sufListPush_comEdges,
          Finset.mem_insert] at hx ⊢
        rcases hx with rfl | hxo
        · simp [BTree.lookup_leaf, label', hw_not_com]
        · have hxz : x ≠ z := fun h => hz_not (h ▸ hxo)
          simp only [hxz, ↓reduceIte, label', hT.comEdges_spec x hxo c v]
          constructor
          · rintro ⟨hxc, hvo, hvc, hpre, hmid⟩
            have hvz : v ≠ z := fun h => hz_not (h ▸ hvo)
            exact ⟨hxc, Or.inr hvo, by simp [hvz, hvc], by simp [hvz, hpre],
              by simpa [hvz] using hmid⟩
          · rintro ⟨hxc, rfl | hvo, hvc, hpre, hmid⟩
            · simp only [↓reduceIte] at hvc; exact absurd hvc hw_not_com
            · have hvz : v ≠ z := fun h => hz_not (h ▸ hvo)
              simp only [hvz, ↓reduceIte] at hvc hpre hmid
              exact ⟨hxc, hvo, hvc, hpre, hmid⟩
      comParent_root := by simp [hz0.symm, hT.comParent_root]
      comParent_spec := fun v hv hv0 hvc => by
        simp only [ConcreteSTree.sufListPush_activeNodes, ConcreteSTree.sufListPush_comParent,
          ConcreteSTree.sufListPush_comEdges, Finset.mem_insert] at hv ⊢
        rcases hv with rfl | hvo
        · simp only [label', ↓reduceIte] at hvc; exact absurd hvc hw_not_com
        · have hvz : v ≠ z := fun h => hz_not (h ▸ hvo)
          simp only [label', hvz, ↓reduceIte] at hvc ⊢
          obtain ⟨q, hqo, c, hcp, hlk⟩ := hT.comParent_spec v hvo hv0 hvc
          have hqz : q ≠ z := fun h => hz_not (h ▸ hqo)
          exact ⟨q, Or.inr hqo, c, hcp, by simp [hqz, hlk]⟩
      comEdges_nonCom := fun x hx hnc => by
        simp only [ConcreteSTree.sufListPush_activeNodes, ConcreteSTree.sufListPush_comEdges,
          Finset.mem_insert] at hx ⊢
        rcases hx with rfl | hxo
        · simp
        · have hxz : x ≠ z := fun h => hz_not (h ▸ hxo)
          simp only [hxz, ↓reduceIte, label'] at hnc ⊢
          exact hT.comEdges_nonCom x hxo hnc
      numComEdges_eq := by
        simp only [ConcreteSTree.sufListPush_numComEdges, ConcreteSTree.sufListPush_activeNodes,
          ConcreteSTree.sufListPush_comEdges, Finset.sum_insert hz_not, ↓reduceIte, BTree.size_leaf,
          Nat.zero_add]
        rw [hT.numComEdges_eq]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hvz : v ≠ z := fun h => hz_not (h ▸ hv)
        simp [hvz]
    }

end InsertOps

end Papers.arxiv_2407_17814
