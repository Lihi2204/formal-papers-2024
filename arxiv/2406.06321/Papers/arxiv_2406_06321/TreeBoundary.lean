module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Baruch Schieber, "Optimal
   Preprocessing for Answering On-Line Product Queries", arXiv:2406.06321,
   https://arxiv.org/abs/2406.06321. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06321.TreeBasics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 2-Boundary-Vertex Tree Decomposition (`main.tex`, Section 3.1)

This module formalizes the 2-boundary-vertex tree decomposition used for the 3-step
`O(n log log n)` general Tree Product algorithm (`main.tex`, lines 978–980) on arbitrary finite
trees (without binarization).

## Main definitions & results

* `Papers.arxiv_2406_06321.lcaClosure`, `lca_mem_lcaClosure`, and `card_lcaClosure_le`:
  LCA closure of any root-containing subset `S` has cardinality at most `2 * |S| - 1`.
* `Papers.arxiv_2406_06321.exists_peeled_marks`: greedy subtree peeling with threshold `s ≥ 1`.
* `Papers.arxiv_2406_06321.TreeBoundaryDecomp` and `buildBoundaryDecomp`: partition of any
  rooted tree `(T, r)` into a boundary set `bnd` of size `≤ 2 * (|V| / (s + 1)) + 1` and
  `ParentClosed` components of size `≤ s`, each having at most 2 portal vertices.
* `Papers.arxiv_2406_06321.TreeBoundaryDecomp.treeProd_boundary_step` and
  `TreeBoundaryDecomp.treeProd_query_split`: exact `O(|bnd|^2)` boundary-table step and 3-step
  general query factorization.
-/

public section

namespace Papers.arxiv_2406_06321

private theorem isChild_or_isChild_of_adj {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) {a b : V} (hab : T.Adj a b) :
    hT.IsChild r a b ∨ hT.IsChild r b a := by
  by_cases hmem : b ∈ (hT.uniquePath r a).support
  · right
    exact (hT.isChild_def r b a).mpr ⟨hab.symm, hmem⟩
  · left
    have hcat : ((hT.uniquePath r a).concat hab).IsPath := by
      rw [SimpleGraph.Walk.isPath_concat]
      exact ⟨hT.uniquePath_isPath r a, hmem⟩
    have huniq : (hT.uniquePath r a).concat hab = hT.uniquePath r b :=
      hT.uniquePath_eq_of_isPath hcat
    refine (hT.isChild_def r a b).mpr ⟨hab, ?_⟩
    rw [hT.isAncestor_def, ← huniq, SimpleGraph.Walk.support_concat, List.mem_append]
    exact Or.inl (SimpleGraph.Walk.end_mem_support _)

/-- Pairwise LCA closure of a finite vertex set `S` in a rooted tree `(T, r)`. -/
noncomputable def lcaClosure {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) (S : Finset V) : Finset V :=
  S.biUnion fun a ↦ S.image fun b ↦ lca hT r a b

/-- `S ⊆ lcaClosure hT r S`. -/
theorem subset_lcaClosure {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) (S : Finset V) : S ⊆ lcaClosure hT r S := by
  intro a ha
  refine Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨a, ha, ?_⟩⟩
  apply hT.isAncestor_antisymm
  · exact lca_isAncestor_left hT r a a
  · exact (isAncestor_lca_iff hT r a a a).mpr ⟨hT.isAncestor_refl r a, hT.isAncestor_refl r a⟩

/-- `lcaClosure hT r S` is closed under `lca`. -/
theorem lca_mem_lcaClosure {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) (S : Finset V) {x y : V}
    (hx : x ∈ lcaClosure hT r S) (hy : y ∈ lcaClosure hT r S) :
    lca hT r x y ∈ lcaClosure hT r S := by
  rcases Finset.mem_biUnion.mp hx with ⟨a, ha, hxa⟩
  rcases Finset.mem_image.mp hxa with ⟨b, hb, rfl⟩
  rcases Finset.mem_biUnion.mp hy with ⟨c, hc, hyc⟩
  rcases Finset.mem_image.mp hyc with ⟨d, hd, rfl⟩
  have h_all : ∀ z : V, hT.IsAncestor r z (lca hT r (lca hT r a b) (lca hT r c d)) ↔
      hT.IsAncestor r z a ∧ hT.IsAncestor r z b ∧ hT.IsAncestor r z c ∧ hT.IsAncestor r z d := by
    intro z
    rw [isAncestor_lca_iff, isAncestor_lca_iff, isAncestor_lca_iff]
    tauto
  let t₁ := lca hT r a b
  let t₂ := lca hT r a c
  let t₃ := lca hT r a d
  have ht₁ : hT.IsAncestor r t₁ a := lca_isAncestor_left hT r a b
  have ht₂ : hT.IsAncestor r t₂ a := lca_isAncestor_left hT r a c
  have ht₃ : hT.IsAncestor r t₃ a := lca_isAncestor_left hT r a d
  have hmem_t₁ : t₁ ∈ lcaClosure hT r S :=
    Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩
  have hmem_t₂ : t₂ ∈ lcaClosure hT r S :=
    Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨c, hc, rfl⟩⟩
  have hmem_t₃ : t₃ ∈ lcaClosure hT r S :=
    Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨d, hd, rfl⟩⟩
  have hmin : ∃ z ∈ ({t₁, t₂, t₃} : Finset V),
      hT.IsAncestor r z t₁ ∧ hT.IsAncestor r z t₂ ∧ hT.IsAncestor r z t₃ := by
    rcases isAncestor_or_isAncestor_of_isAncestor hT ht₁ ht₂ with h12 | h21
    · rcases isAncestor_or_isAncestor_of_isAncestor hT ht₁ ht₃ with h13 | h31
      · exact ⟨t₁, by simp, hT.isAncestor_refl r _, h12, h13⟩
      · exact ⟨t₃, by simp, h31, hT.isAncestor_trans h31 h12, hT.isAncestor_refl r _⟩
    · rcases isAncestor_or_isAncestor_of_isAncestor hT ht₂ ht₃ with h23 | h32
      · exact ⟨t₂, by simp, h21, hT.isAncestor_refl r _, h23⟩
      · exact ⟨t₃, by simp, hT.isAncestor_trans h32 h21, h32, hT.isAncestor_refl r _⟩
  rcases hmin with ⟨z, hz_mem, hz₁, hz₂, hz₃⟩
  have hzeq : lca hT r (lca hT r a b) (lca hT r c d) = z := by
    apply hT.isAncestor_antisymm
    · have hl := (h_all (lca hT r (lca hT r a b) (lca hT r c d))).mp (hT.isAncestor_refl r _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mem
      rcases hz_mem with rfl | rfl | rfl
      · exact (isAncestor_lca_iff hT r a b _).mpr ⟨hl.1, hl.2.1⟩
      · exact (isAncestor_lca_iff hT r a c _).mpr ⟨hl.1, hl.2.2.1⟩
      · exact (isAncestor_lca_iff hT r a d _).mpr ⟨hl.1, hl.2.2.2⟩
    · exact (h_all z).mpr
        ⟨hT.isAncestor_trans hz₁ ht₁,
          hT.isAncestor_trans hz₁ (lca_isAncestor_right hT r a b),
          hT.isAncestor_trans hz₂ (lca_isAncestor_right hT r a c),
          hT.isAncestor_trans hz₃ (lca_isAncestor_right hT r a d)⟩
  rw [hzeq]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mem
  rcases hz_mem with rfl | rfl | rfl <;> assumption

/-- Cardinality bound for `lcaClosure`: when `r ∈ S`, `|lcaClosure S| ≤ 2 * |S| - 1`. -/
theorem card_lcaClosure_le {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) (S : Finset V) (hr : r ∈ S) :
    (lcaClosure hT r S).card ≤ 2 * S.card - 1 := by
  classical
  set B := lcaClosure hT r S
  have hSB : S ⊆ B := subset_lcaClosure hT r S
  have hrB : r ∈ B := hSB hr
  let bAnc (x : {v // v ∈ B}) : Finset V :=
    B.filter fun a ↦ hT.IsAncestor r a x.1 ∧ a ≠ x.1
  have hbAnc_ne : ∀ x : {v // v ∈ B}, x.1 ≠ r → (bAnc x).Nonempty := fun x hxr ↦
    ⟨r, Finset.mem_filter.mpr ⟨hrB, hT.isAncestor_root r x.1, hxr.symm⟩⟩
  let bPar (x : {v // v ∈ B}) : {v // v ∈ B} :=
    if h : x.1 = r then ⟨r, hrB⟩
    else
      let m := (Finset.exists_max_image (bAnc x) (T.vertexLength r) (hbAnc_ne x h)).choose
      ⟨m, (Finset.mem_filter.mp
        (Finset.exists_max_image (bAnc x) (T.vertexLength r) (hbAnc_ne x h)).choose_spec.1).1⟩
  have hbPar_root : bPar ⟨r, hrB⟩ = ⟨r, hrB⟩ := by simp [bPar]
  have hbPar_lt : ∀ x : {v // v ∈ B}, x ≠ ⟨r, hrB⟩ →
      T.vertexLength r (bPar x).1 < T.vertexLength r x.1 := by
    intro x hx
    have hxr : x.1 ≠ r := fun h ↦ hx (Subtype.ext h)
    simp only [bPar, hxr, ↓reduceDIte]
    have hspec := (Finset.mem_filter.mp
      (Finset.exists_max_image (bAnc x) (T.vertexLength r) (hbAnc_ne x hxr)).choose_spec.1).2
    exact hT.vertexLength_lt_of_isAncestor_ne hspec.1 hspec.2
  have hBTree : (parentGraph bPar).IsTree :=
    isTree_parentGraph ⟨r, hrB⟩ bPar (fun x ↦ T.vertexLength r x.1) hbPar_root hbPar_lt
  have hge2 : ∀ x : {v // v ∈ B}, x.1 ∉ S →
      2 ≤ (childrenFin hBTree ⟨r, hrB⟩ x).card := by
    intro x hxS
    rcases Finset.mem_biUnion.mp x.2 with ⟨a, ha, hxa⟩
    rcases Finset.mem_image.mp hxa with ⟨b, hb, hlab⟩
    have ha_ne : a ≠ x.1 := fun h ↦ hxS (h ▸ ha)
    have hb_ne : b ≠ x.1 := fun h ↦ hxS (h ▸ hb)
    have hxa_anc : hT.IsAncestor r x.1 a := hlab ▸ lca_isAncestor_left hT r a b
    have hxb_anc : hT.IsAncestor r x.1 b := hlab ▸ lca_isAncestor_right hT r a b
    obtain ⟨wa, ⟨hwa_ch, hwa_anc⟩, _⟩ :=
      (hT.mem_sector_ne_iff_existsUnique_child).mp ⟨hxa_anc, ha_ne⟩
    obtain ⟨wb, ⟨hwb_ch, hwb_anc⟩, _⟩ :=
      (hT.mem_sector_ne_iff_existsUnique_child).mp ⟨hxb_anc, hb_ne⟩
    have hwa_ne_wb : wa ≠ wb := by
      intro heq; subst heq
      have h1 : hT.IsAncestor r wa x.1 :=
        hlab ▸ (isAncestor_lca_iff hT r a b wa).mpr ⟨hwa_anc, hwb_anc⟩
      exact hwa_ch.ne (hT.isAncestor_antisymm hwa_ch.isAncestor h1)
    have hpick : ∀ (w t : V), hT.IsChild r x.1 w → hT.IsAncestor r w t → t ∈ B →
        ∃ c : {v // v ∈ B}, hT.IsAncestor r w c.1 ∧ hBTree.IsChild ⟨r, hrB⟩ x c := by
      intro w t hw_ch hw_anc htB
      let cand : Finset V := B.filter fun y ↦ hT.IsAncestor r w y
      have hcand_ne : cand.Nonempty := ⟨t, Finset.mem_filter.mpr ⟨htB, hw_anc⟩⟩
      obtain ⟨c, hc_mem, hc_min⟩ := Finset.exists_min_image cand (T.vertexLength r) hcand_ne
      have hcB : c ∈ B := (Finset.mem_filter.mp hc_mem).1
      have hwc : hT.IsAncestor r w c := (Finset.mem_filter.mp hc_mem).2
      have hcx_ne : c ≠ x.1 := fun heq ↦ hT.notMem_sector_of_isChild hw_ch (heq ▸ hwc)
      have hcr : c ≠ r := by
        intro hr
        have hxc := hT.isAncestor_trans hw_ch.isAncestor hwc
        rw [hr] at hxc
        exact hcx_ne (hr.trans ((hT.isAncestor_root_iff).mp hxc).symm)
      refine ⟨⟨c, hcB⟩, hwc, ?_⟩
      change (isTree_parentGraph ⟨r, hrB⟩ bPar (fun z ↦ T.vertexLength r z.1)
        hbPar_root hbPar_lt).IsChild ⟨r, hrB⟩ x ⟨c, hcB⟩
      rw [isChild_parentGraph_iff ⟨r, hrB⟩ bPar (fun z ↦ T.vertexLength r z.1)
        hbPar_root hbPar_lt]
      refine ⟨fun heq ↦ hcr (congrArg Subtype.val heq), ?_⟩
      apply Subtype.ext
      simp only [bPar, hcr, ↓reduceDIte]
      set m := (Finset.exists_max_image (bAnc ⟨c, hcB⟩) (T.vertexLength r)
        (hbAnc_ne ⟨c, hcB⟩ hcr)).choose
      have hm_spec := (Finset.exists_max_image (bAnc ⟨c, hcB⟩) (T.vertexLength r)
        (hbAnc_ne ⟨c, hcB⟩ hcr)).choose_spec
      have hmB : m ∈ B := (Finset.mem_filter.mp hm_spec.1).1
      have hmc : hT.IsAncestor r m c := (Finset.mem_filter.mp hm_spec.1).2.1
      have hm_ne_c : m ≠ c := (Finset.mem_filter.mp hm_spec.1).2.2
      have hx_mem_anc : x.1 ∈ bAnc ⟨c, hcB⟩ := Finset.mem_filter.mpr
        ⟨x.2, hT.isAncestor_trans hw_ch.isAncestor hwc, hcx_ne.symm⟩
      have hxm_len : T.vertexLength r x.1 ≤ T.vertexLength r m := hm_spec.2 x.1 hx_mem_anc
      rcases isAncestor_or_isAncestor_of_isAncestor hT
          (hT.isAncestor_trans hw_ch.isAncestor hwc) hmc with hxm | hmx
      · by_cases heq : x.1 = m
        · exact heq.symm
        · exfalso
          obtain ⟨w', ⟨hw'_ch, hw'_anc⟩, _⟩ :=
            (hT.mem_sector_ne_iff_existsUnique_child).mp ⟨hxm, Ne.symm heq⟩
          have hw'_eq : w' = w := by
            by_contra hne
            exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hw'_ch hw_ch hne)
              (hT.isAncestor_trans hw'_anc hmc) hwc
          have hwm : hT.IsAncestor r w m := hw'_eq ▸ hw'_anc
          have hcm_le : T.vertexLength r c ≤ T.vertexLength r m :=
            hc_min m (Finset.mem_filter.mpr ⟨hmB, hwm⟩)
          have hmc_lt : T.vertexLength r m < T.vertexLength r c :=
            hT.vertexLength_lt_of_isAncestor_ne hmc hm_ne_c
          omega
      · by_cases heq : m = x.1
        · exact heq
        · have hlt := hT.vertexLength_lt_of_isAncestor_ne hmx heq
          omega
    obtain ⟨ca, hwa_ca, hca_ch⟩ := hpick wa a hwa_ch hwa_anc (hSB ha)
    obtain ⟨cb, hwb_cb, hcb_ch⟩ := hpick wb b hwb_ch hwb_anc (hSB hb)
    have hca_ne_cb : ca ≠ cb := fun heq ↦
      Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hwa_ch hwb_ch hwa_ne_wb)
        hwa_ca (congrArg Subtype.val heq ▸ hwb_cb)
    have hsub : ({ca, cb} : Finset {v // v ∈ B}) ⊆ childrenFin hBTree ⟨r, hrB⟩ x := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rw [mem_childrenFin_iff]
      rcases hy with rfl | rfl <;> assumption
    have h2 := Finset.card_le_card hsub
    rwa [Finset.card_pair hca_ne_cb] at h2
  have hsum_all := sum_card_childrenFin hBTree ⟨r, hrB⟩
  rw [Fintype.card_coe] at hsum_all
  let nonS : Finset {v // v ∈ B} := Finset.univ.filter fun x ↦ x.1 ∉ S
  have hsum_ge : 2 * nonS.card ≤ ∑ x : {v // v ∈ B}, (childrenFin hBTree ⟨r, hrB⟩ x).card := by
    calc 2 * nonS.card = ∑ _x ∈ nonS, 2 := by simp [mul_comm]
      _ ≤ ∑ x ∈ nonS, (childrenFin hBTree ⟨r, hrB⟩ x).card :=
          Finset.sum_le_sum fun x hx ↦ hge2 x (Finset.mem_filter.mp hx).2
      _ ≤ ∑ x : {v // v ∈ B}, (childrenFin hBTree ⟨r, hrB⟩ x).card :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hnonS_card : nonS.card = B.card - S.card := by
    have hbij : nonS.card = (B \ S).card := by
      refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_sdiff.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro y hy
        exact ⟨⟨y, (Finset.mem_sdiff.mp hy).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hy).2⟩, rfl⟩
    rw [hbij, Finset.card_sdiff, Finset.inter_eq_left.mpr hSB]
  have hS_pos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨r, hr⟩
  have hSB_le : S.card ≤ B.card := Finset.card_le_card hSB
  omega

/-- Unblocked descendants of `w` relative to a marked set `M`: descendants `u` of `w` having no
vertex of `M` on the path from `w` to `u`. -/
noncomputable def unblockedDesc {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) (M : Finset V) (w : V) : Finset V := by
  classical
  exact Finset.univ.filter fun u ↦ hT.IsAncestor r w u ∧
    ∀ m ∈ M, hT.IsAncestor r w m → ¬ hT.IsAncestor r m u

@[simp]
theorem mem_unblockedDesc_iff {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {r : V} {M : Finset V} {w u : V} :
    u ∈ unblockedDesc hT r M w ↔
      hT.IsAncestor r w u ∧ ∀ m ∈ M, hT.IsAncestor r w m → ¬ hT.IsAncestor r m u := by
  classical
  simp [unblockedDesc]

/-- Greedy subtree peeling of an arbitrary rooted tree `(T, r)` with threshold `s ≥ 1`: produces
`M ⊆ V` with `|M| * (s + 1) ≤ |V|` such that `(unblockedDesc hT r M w).card ≤ s` for every
`w ∉ M`. -/
theorem exists_peeled_marks {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) {s : ℕ} (hs : 1 ≤ s) :
    ∃ M : Finset V,
      M.card * (s + 1) ≤ Fintype.card V ∧
      ∀ w : V, w ∉ M → (unblockedDesc hT r M w).card ≤ s := by
  classical
  have hloop : ∀ (k : ℕ) (A : Finset V), A.card = k →
      (∀ u ∈ A, ∀ x : V, hT.IsAncestor r x u → x ∈ A) →
      ∃ M : Finset V, M ⊆ A ∧
        M.card * (s + 1) ≤ A.card ∧
        ∀ w ∈ A, w ∉ M →
          (A.filter fun u ↦ hT.IsAncestor r w u ∧
            ∀ m ∈ M, hT.IsAncestor r w m → ¬ hT.IsAncestor r m u).card ≤ s := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro A hcard hclosed
      let big : Finset V := A.filter fun x ↦ s < (A.filter (hT.IsAncestor r x)).card
      by_cases hbig : big.Nonempty
      · obtain ⟨x, hx_mem, hx_min⟩ :=
          Finset.exists_min_image big (fun y ↦ (A.filter (hT.IsAncestor r y)).card) hbig
        have hxA : x ∈ A := (Finset.mem_filter.mp hx_mem).1
        let rem := A.filter (hT.IsAncestor r x)
        have hx_gt : s < rem.card := (Finset.mem_filter.mp hx_mem).2
        let A' := A \ rem
        have hrem_sub : rem ⊆ A := Finset.filter_subset _ _
        have hA'_card : A'.card = A.card - rem.card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hrem_sub]
        have hrem_le : rem.card ≤ A.card := Finset.card_le_card hrem_sub
        have hlt : A'.card < k := by omega
        have hclosed' : ∀ u ∈ A', ∀ y : V, hT.IsAncestor r y u → y ∈ A' := by
          intro u hu y hyu
          rw [Finset.mem_sdiff] at hu ⊢
          refine ⟨hclosed u hu.1 y hyu, fun hyrem ↦ hu.2 ?_⟩
          exact Finset.mem_filter.mpr
            ⟨hu.1, hT.isAncestor_trans (Finset.mem_filter.mp hyrem).2 hyu⟩
        obtain ⟨M', hM'sub, hM'card, hM'bound⟩ := ih A'.card hlt A' rfl hclosed'
        have hx_not_M' : x ∉ M' := fun hxM' ↦ by
          have := hM'sub hxM'
          rw [Finset.mem_sdiff] at this
          exact this.2 (Finset.mem_filter.mpr ⟨hxA, hT.isAncestor_refl r x⟩)
        refine ⟨insert x M', ?_, ?_, ?_⟩
        · intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hyM'
          · exact hxA
          · exact (Finset.mem_sdiff.mp (hM'sub hyM')).1
        · rw [Finset.card_insert_of_notMem hx_not_M', Nat.add_mul, one_mul]
          omega
        · intro w hwA hw_not
          have hwx : w ≠ x := fun h ↦ hw_not (Finset.mem_insert.mpr (Or.inl h))
          have hw_not_M' : w ∉ M' := fun h ↦ hw_not (Finset.mem_insert.mpr (Or.inr h))
          by_cases hw_rem : w ∈ rem
          · have hxw : hT.IsAncestor r x w := (Finset.mem_filter.mp hw_rem).2
            have hsub : (A.filter fun u ↦ hT.IsAncestor r w u ∧
                ∀ m ∈ insert x M', hT.IsAncestor r w m → ¬ hT.IsAncestor r m u) ⊆
                A.filter (hT.IsAncestor r w) := by
              intro u hu
              exact Finset.mem_filter.mpr
                ⟨(Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2.1⟩
            have hw_not_big : w ∉ big := by
              intro hwbig
              have hle : rem.card ≤ (A.filter (hT.IsAncestor r w)).card := hx_min w hwbig
              have hstrict : (A.filter (hT.IsAncestor r w)).card < rem.card := by
                apply Finset.card_lt_card
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨fun u hu ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1,
                  hT.isAncestor_trans hxw (Finset.mem_filter.mp hu).2⟩, fun heq ↦ ?_⟩
                have hx_in : x ∈ A.filter (hT.IsAncestor r w) := by
                  rw [heq]; exact Finset.mem_filter.mpr ⟨hxA, hT.isAncestor_refl r x⟩
                exact hwx (hT.isAncestor_antisymm (Finset.mem_filter.mp hx_in).2 hxw)
              omega
            have hw_le : (A.filter (hT.IsAncestor r w)).card ≤ s := by
              by_contra hgt; push Not at hgt
              exact hw_not_big (Finset.mem_filter.mpr ⟨hwA, hgt⟩)
            exact (Finset.card_le_card hsub).trans hw_le
          · have hwA' : w ∈ A' := Finset.mem_sdiff.mpr ⟨hwA, hw_rem⟩
            have hsub : (A.filter fun u ↦ hT.IsAncestor r w u ∧
                ∀ m ∈ insert x M', hT.IsAncestor r w m → ¬ hT.IsAncestor r m u) ⊆
                (A'.filter fun u ↦ hT.IsAncestor r w u ∧
                  ∀ m ∈ M', hT.IsAncestor r w m → ¬ hT.IsAncestor r m u) := by
              intro u hu
              rcases Finset.mem_filter.mp hu with ⟨huA, hwu, hall⟩
              have hu_not_rem : u ∉ rem := by
                intro hurem
                have hxu : hT.IsAncestor r x u := (Finset.mem_filter.mp hurem).2
                rcases isAncestor_or_isAncestor_of_isAncestor hT hwu hxu with hwx' | hxw'
                · exact hall x (Finset.mem_insert_self x M') hwx' hxu
                · exact hw_rem (Finset.mem_filter.mpr ⟨hwA, hxw'⟩)
              exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨huA, hu_not_rem⟩, hwu,
                fun m hm hwm ↦ hall m (Finset.mem_insert_of_mem hm) hwm⟩
            exact (Finset.card_le_card hsub).trans (hM'bound w hwA' hw_not_M')
      · refine ⟨∅, Finset.empty_subset A, by simp, ?_⟩
        intro w hwA _
        have hw_le : (A.filter (hT.IsAncestor r w)).card ≤ s := by
          by_contra hgt; push Not at hgt
          exact hbig ⟨w, Finset.mem_filter.mpr ⟨hwA, hgt⟩⟩
        exact (Finset.card_le_card fun u hu ↦
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2.1⟩).trans
          hw_le
  obtain ⟨M, _, hcard, hbound⟩ :=
    hloop (Fintype.card V) Finset.univ Finset.card_univ (fun _ _ _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_univ] at hcard
  refine ⟨M, hcard, fun w hw ↦ ?_⟩
  have heq : unblockedDesc hT r M w = Finset.univ.filter (fun u ↦ hT.IsAncestor r w u ∧
      ∀ m ∈ M, hT.IsAncestor r w m → ¬ hT.IsAncestor r m u) := by
    ext u; simp [mem_unblockedDesc_iff]
  rw [heq]
  exact hbound w (Finset.mem_univ w) hw

/-- A 2-boundary-vertex tree decomposition of an arbitrary rooted tree `(T, r)` with component
size cap `s ≥ 1` (`main.tex`, lines 978–980). -/
structure TreeBoundaryDecomp {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) (s : ℕ) where
  /-- Boundary vertex set `Bnd ⊆ V`. -/
  bnd : Finset V
  /-- The tree root belongs to `bnd`. -/
  root_mem_bnd : r ∈ bnd
  /-- `bnd` is closed under lowest common ancestors. -/
  lca_closed : ∀ a ∈ bnd, ∀ b ∈ bnd, lca hT r a b ∈ bnd
  /-- Sharp boundary size bound: `|bnd| ≤ 2 * (|V| / (s + 1)) + 1`. -/
  bnd_card_le : bnd.card ≤ 2 * (Fintype.card V / (s + 1)) + 1
  /-- Component size bound: every unblocked component rooted at `w ∉ bnd` has size `≤ s`. -/
  comp_size_le : ∀ w : V, w ∉ bnd → (unblockedDesc hT r bnd w).card ≤ s

/-- Construct a `TreeBoundaryDecomp hT r s` for any finite rooted tree `(T, r)` and `s ≥ 1`. -/
noncomputable def buildBoundaryDecomp {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) {s : ℕ} (hs : 1 ≤ s) :
    TreeBoundaryDecomp hT r s := by
  classical
  let hpeel := exists_peeled_marks hT r hs
  let M := hpeel.choose
  have hM_card : M.card * (s + 1) ≤ Fintype.card V := hpeel.choose_spec.1
  have hM_bound := hpeel.choose_spec.2
  let S := insert r M
  have hrS : r ∈ S := Finset.mem_insert_self r M
  refine
    { bnd := lcaClosure hT r S
      root_mem_bnd := subset_lcaClosure hT r S hrS
      lca_closed := fun a ha b hb ↦ lca_mem_lcaClosure hT r S ha hb
      bnd_card_le := by
        have h1 := card_lcaClosure_le hT r S hrS
        have h2 : S.card ≤ M.card + 1 := Finset.card_insert_le r M
        have h3 : M.card ≤ Fintype.card V / (s + 1) :=
          Nat.le_div_iff_mul_le (by omega) |>.mpr hM_card
        omega
      comp_size_le := fun w hw ↦ by
        have hwM : w ∉ M := fun h ↦ hw (subset_lcaClosure hT r S (Finset.mem_insert_of_mem h))
        refine (Finset.card_le_card ?_).trans (hM_bound w hwM)
        intro u hu
        rcases (mem_unblockedDesc_iff hT).mp hu with ⟨hwu, hall⟩
        exact (mem_unblockedDesc_iff hT).mpr ⟨hwu, fun m hm hwm ↦
          hall m (subset_lcaClosure hT r S (Finset.mem_insert_of_mem hm)) hwm⟩ }

/-- For `v ∉ D.bnd`, `D.compRoot v` is the unique root `w ∉ D.bnd` of `v`'s component in `V \ bnd`
(with `hT.treeParent r w ∈ D.bnd`). For `v ∈ D.bnd`, returns `v`. -/
noncomputable def TreeBoundaryDecomp.compRoot {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {hT : T.IsTree} {r : V} {s : ℕ}
    (D : TreeBoundaryDecomp hT r s) (v : V) : V :=
  WellFounded.fix (C := fun m ↦ ∀ w : V, T.vertexLength r w = m → V) Nat.lt_wfRel.wf
    (fun m rec w hm ↦
      if h : w ∉ D.bnd ∧ hT.treeParent r w ∉ D.bnd then
        rec (T.vertexLength r (hT.treeParent r w))
          (show T.vertexLength r (hT.treeParent r w) < m by
            have hwr : w ≠ r := fun hr ↦ h.1 (hr ▸ D.root_mem_bnd)
            have := hT.vertexLength_treeParent_add_one hwr; omega)
          (hT.treeParent r w) rfl
      else w)
    (T.vertexLength r v) v rfl

/-- Unfolding equation for `D.compRoot`. -/
theorem TreeBoundaryDecomp.compRoot_eq {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {hT : T.IsTree} {r : V} {s : ℕ}
    (D : TreeBoundaryDecomp hT r s) (v : V) :
    D.compRoot v =
      if v ∉ D.bnd ∧ hT.treeParent r v ∉ D.bnd then D.compRoot (hT.treeParent r v) else v := by
  unfold TreeBoundaryDecomp.compRoot
  rw [WellFounded.fix_eq]
  split_ifs <;> rfl

/-- The vertex set of the connected component of `V \ D.bnd` rooted at `w`. -/
noncomputable def TreeBoundaryDecomp.compFinset {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {hT : T.IsTree} {r : V} {s : ℕ}
    (D : TreeBoundaryDecomp hT r s) (w : V) : Finset V :=
  Finset.univ.filter fun u ↦ u ∉ D.bnd ∧ D.compRoot u = w

/-- Membership characterization of `D.compFinset w`. -/
theorem TreeBoundaryDecomp.mem_compFinset_eq_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {hT : T.IsTree} {r : V} {s : ℕ}
    (D : TreeBoundaryDecomp hT r s) {w u : V} :
    u ∈ D.compFinset w ↔ u ∉ D.bnd ∧ D.compRoot u = w := by
  simp [compFinset]

/-- Properties of `D.compRoot v` for any `v ∉ D.bnd`. -/
theorem TreeBoundaryDecomp.compRoot_spec {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {hT : T.IsTree} {r : V} {s : ℕ}
    (D : TreeBoundaryDecomp hT r s) {v : V} (hv : v ∉ D.bnd) :
    D.compRoot v ∉ D.bnd ∧
    hT.treeParent r (D.compRoot v) ∈ D.bnd ∧
    hT.IsAncestor r (D.compRoot v) v ∧
    (∀ b ∈ D.bnd, hT.IsAncestor r (D.compRoot v) b → ¬ hT.IsAncestor r b v) := by
  obtain ⟨m, hm⟩ : ∃ m, T.vertexLength r v = m := ⟨T.vertexLength r v, rfl⟩
  induction m using Nat.strongRecOn generalizing v with
  | ind m ih =>
    have hvr : v ≠ r := fun hr ↦ hv (hr ▸ D.root_mem_bnd)
    by_cases hp : hT.treeParent r v ∈ D.bnd
    · have hcr : D.compRoot v = v := by
        rw [D.compRoot_eq]; simp [hp]
      rw [hcr]
      refine ⟨hv, hp, hT.isAncestor_refl r v, fun b hb hvb hbv ↦ ?_⟩
      exact hv ((hT.isAncestor_antisymm hvb hbv) ▸ hb)
    · have hcr : D.compRoot v = D.compRoot (hT.treeParent r v) := by
        rw [D.compRoot_eq]; simp [hv, hp]
      have hlt : T.vertexLength r (hT.treeParent r v) < m := by
        have := hT.vertexLength_treeParent_add_one hvr; omega
      obtain ⟨h1, h2, h3, h4⟩ := ih _ hlt hp rfl
      rw [hcr]
      refine ⟨h1, h2, hT.isAncestor_trans h3 (hT.treeParent_isAncestor hvr), fun b hb hcb hbv ↦ ?_⟩
      have hbv_ne : b ≠ v := fun heq ↦ hv (heq ▸ hb)
      have hbp : hT.IsAncestor r b (hT.treeParent r v) :=
        ((hT.isAncestor_iff_eq_or_isAncestor_treeParent hvr).mp hbv).resolve_left hbv_ne
      exact h4 b hb hcb hbp

/-- Characterization of `compFinset w` for a component root `w ∉ D.bnd` with
`treeParent r w ∈ D.bnd`. -/
theorem TreeBoundaryDecomp.mem_compFinset_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {hT : T.IsTree} {r : V} {s : ℕ}
    (D : TreeBoundaryDecomp hT r s) {w u : V} (hw : w ∉ D.bnd) (hwp : hT.treeParent r w ∈ D.bnd) :
    u ∈ D.compFinset w ↔ u ∈ unblockedDesc hT r D.bnd w := by
  rw [mem_unblockedDesc_iff]
  constructor
  · intro hu
    rcases Finset.mem_filter.mp hu with ⟨_, hu_not, hcr⟩
    have hsp := D.compRoot_spec hu_not
    rw [hcr] at hsp
    exact ⟨hsp.2.2.1, hsp.2.2.2⟩
  · rintro ⟨hwu, hall⟩
    have hu_not : u ∉ D.bnd := fun huB ↦ hall u huB hwu (hT.isAncestor_refl r u)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_not, ?_⟩
    obtain ⟨m, hm⟩ : ∃ m, T.vertexLength r u = m := ⟨T.vertexLength r u, rfl⟩
    induction m using Nat.strongRecOn generalizing u with
    | ind m ih =>
      by_cases huw : u = w
      · subst huw; rw [D.compRoot_eq]; simp [hwp]
      · have hur : u ≠ r := fun hr ↦ hu_not (hr ▸ D.root_mem_bnd)
        have hwp_anc : hT.IsAncestor r w (hT.treeParent r u) :=
          ((hT.isAncestor_iff_eq_or_isAncestor_treeParent hur).mp hwu).resolve_left (Ne.symm huw)
        have hp_not : hT.treeParent r u ∉ D.bnd := fun hpB ↦
          hall (hT.treeParent r u) hpB hwp_anc (hT.treeParent_isAncestor hur)
        rw [D.compRoot_eq, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hu_not, hp_not⟩ h]
        have hlt : T.vertexLength r (hT.treeParent r u) < m := by
          have := hT.vertexLength_treeParent_add_one hur; omega
        exact ih _ hlt hwp_anc
          (fun b hb hwb hbp ↦ hall b hb hwb
            (hT.isAncestor_trans hbp (hT.treeParent_isAncestor hur)))
          hp_not rfl

/-- Each component `D.compFinset w` is `ParentClosed` above `w` and has cardinality `≤ s`. -/
theorem TreeBoundaryDecomp.compFinset_parentClosed_and_card {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {hT : T.IsTree} {r : V} {s : ℕ}
    (D : TreeBoundaryDecomp hT r s) {w : V} (hw : w ∉ D.bnd) (hwp : hT.treeParent r w ∈ D.bnd) :
    ParentClosed hT r (D.compFinset w) w ∧ (D.compFinset w).card ≤ s := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [D.mem_compFinset_iff hw hwp, mem_unblockedDesc_iff]
    exact ⟨hT.isAncestor_refl r w, fun b hb hwb hbw ↦ hw (hT.isAncestor_antisymm hwb hbw ▸ hb)⟩
  · intro u hu
    exact ((mem_unblockedDesc_iff hT).mp ((D.mem_compFinset_iff hw hwp).mp hu)).1
  · intro u hu huw
    rcases (mem_unblockedDesc_iff hT).mp ((D.mem_compFinset_iff hw hwp).mp hu) with ⟨hwu, hall⟩
    have hur : u ≠ r := fun hr ↦ (Finset.mem_filter.mp hu).2.1 (hr ▸ D.root_mem_bnd)
    rw [D.mem_compFinset_iff hw hwp, mem_unblockedDesc_iff]
    exact ⟨((hT.isAncestor_iff_eq_or_isAncestor_treeParent hur).mp hwu).resolve_left (Ne.symm huw),
      fun b hb hwb hbp ↦ hall b hb hwb (hT.isAncestor_trans hbp (hT.treeParent_isAncestor hur))⟩
  · have heq : D.compFinset w = unblockedDesc hT r D.bnd w := by
      ext u; exact D.mem_compFinset_iff hw hwp
    rw [heq]
    exact D.comp_size_le w hw

/-- Every component `compFinset w` has at most ONE boundary vertex whose parent lies inside
`compFinset w` (because `D.bnd` is LCA-closed). -/
theorem TreeBoundaryDecomp.unique_exit_bnd {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {hT : T.IsTree} {r : V} {s : ℕ}
    (D : TreeBoundaryDecomp hT r s) {w b₁ b₂ : V}
    (hw : w ∉ D.bnd) (hwp : hT.treeParent r w ∈ D.bnd)
    (hb₁ : b₁ ∈ D.bnd) (hp₁ : hT.treeParent r b₁ ∈ D.compFinset w)
    (hb₂ : b₂ ∈ D.bnd) (hp₂ : hT.treeParent r b₂ ∈ D.compFinset w) : b₁ = b₂ := by
  by_contra hne
  have hb₁_r : b₁ ≠ r := by
    intro hr; subst hr
    have := (Finset.mem_filter.mp hp₁).2.1
    rw [hT.treeParent_root] at this
    exact this D.root_mem_bnd
  have hb₂_r : b₂ ≠ r := by
    intro hr; subst hr
    have := (Finset.mem_filter.mp hp₂).2.1
    rw [hT.treeParent_root] at this
    exact this D.root_mem_bnd
  have h1 := (mem_unblockedDesc_iff hT).mp ((D.mem_compFinset_iff hw hwp).mp hp₁)
  have h2 := (mem_unblockedDesc_iff hT).mp ((D.mem_compFinset_iff hw hwp).mp hp₂)
  have hl_bnd : lca hT r b₁ b₂ ∈ D.bnd := D.lca_closed b₁ hb₁ b₂ hb₂
  have hwb₁ : hT.IsAncestor r w b₁ := hT.isAncestor_trans h1.1 (hT.treeParent_isAncestor hb₁_r)
  have hwb₂ : hT.IsAncestor r w b₂ := hT.isAncestor_trans h2.1 (hT.treeParent_isAncestor hb₂_r)
  have hwl : hT.IsAncestor r w (lca hT r b₁ b₂) :=
    (isAncestor_lca_iff hT r b₁ b₂ w).mpr ⟨hwb₁, hwb₂⟩
  have hl_ne_b₁ : lca hT r b₁ b₂ ≠ b₁ := by
    intro heq
    have hb₁b₂ : hT.IsAncestor r b₁ b₂ := heq ▸ lca_isAncestor_right hT r b₁ b₂
    have hb₁_p₂ : hT.IsAncestor r b₁ (hT.treeParent r b₂) :=
      ((hT.isAncestor_iff_eq_or_isAncestor_treeParent hb₂_r).mp hb₁b₂).resolve_left hne
    exact h2.2 b₁ hb₁ hwb₁ hb₁_p₂
  have hl_p₁ : hT.IsAncestor r (lca hT r b₁ b₂) (hT.treeParent r b₁) :=
    ((hT.isAncestor_iff_eq_or_isAncestor_treeParent hb₁_r).mp
      (lca_isAncestor_left hT r b₁ b₂)).resolve_left hl_ne_b₁
  exact h1.2 (lca hT r b₁ b₂) hl_bnd hwl hl_p₁

/-- The unique lower portal inside `compFinset w` (namely `treeParent r b` if some `b ∈ D.bnd`
has its parent in `compFinset w`, otherwise `w`). Thus every component has `≤ 2` portals:
`w` and `D.lowerPortal w`. -/
noncomputable def TreeBoundaryDecomp.lowerPortal {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {hT : T.IsTree} {r : V} {s : ℕ}
    (D : TreeBoundaryDecomp hT r s) (w : V) : V := by
  classical
  exact if h : ∃ b ∈ D.bnd, hT.treeParent r b ∈ D.compFinset w then
    hT.treeParent r h.choose
  else w

/-- `D.lowerPortal w` belongs to `D.compFinset w`. -/
theorem TreeBoundaryDecomp.lowerPortal_mem {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {hT : T.IsTree} {r : V} {s : ℕ}
    (D : TreeBoundaryDecomp hT r s) {w : V} (hw : w ∉ D.bnd) (hwp : hT.treeParent r w ∈ D.bnd) :
    D.lowerPortal w ∈ D.compFinset w := by
  classical
  unfold TreeBoundaryDecomp.lowerPortal
  split_ifs with h
  · exact h.choose_spec.2
  · exact (D.compFinset_parentClosed_and_card hw hwp).1.root_mem

/-- Every edge `(x, b)` from `x ∈ compFinset w` to `b ∈ D.bnd` has `x = w` or
`x = D.lowerPortal w`. -/
theorem TreeBoundaryDecomp.portal_of_adj_bnd {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {hT : T.IsTree} {r : V} {s : ℕ}
    (D : TreeBoundaryDecomp hT r s) {w x b : V}
    (hw : w ∉ D.bnd) (hwp : hT.treeParent r w ∈ D.bnd)
    (hx : x ∈ D.compFinset w) (hb : b ∈ D.bnd) (hadj : T.Adj x b) :
    x = w ∨ x = D.lowerPortal w := by
  classical
  rcases isChild_or_isChild_of_adj hT r hadj with hxb | hbx
  · right
    have hpar_eq : hT.treeParent r b = x := hT.isAncestor_treeParent_of_isChild hxb
    have hex : ∃ b' ∈ D.bnd, hT.treeParent r b' ∈ D.compFinset w := ⟨b, hb, hpar_eq.symm ▸ hx⟩
    unfold TreeBoundaryDecomp.lowerPortal
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    have hb_eq : b = hex.choose :=
      D.unique_exit_bnd hw hwp hb (hpar_eq.symm ▸ hx) hex.choose_spec.1 hex.choose_spec.2
    rw [← hb_eq, hpar_eq]
  · left
    have hpar_eq : hT.treeParent r x = b := hT.isAncestor_treeParent_of_isChild hbx
    by_contra hxw
    have hp_mem : hT.treeParent r x ∈ D.compFinset w :=
      (D.compFinset_parentClosed_and_card hw hwp).1.parent_mem x hx hxw
    rw [hpar_eq] at hp_mem
    exact (Finset.mem_filter.mp hp_mem).2.1 hb

private theorem walk_first_mem_bnd {V : Type*} {T : SimpleGraph V}
    {S : Finset V} {u v : V} (p : T.Walk u v) (hu : u ∉ S) (hex : ∃ z ∈ p.support, z ∈ S) :
    ∃ (x b : V) (p₁ : T.Walk u x) (hadj : T.Adj x b) (p₂ : T.Walk b v),
      p = p₁.append (SimpleGraph.Walk.cons hadj p₂) ∧
      b ∈ S ∧ ∀ z ∈ p₁.support, z ∉ S := by
  classical
  induction p with
  | nil =>
    rcases hex with ⟨z, hz, hzS⟩
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    exact absurd (hz ▸ hzS) hu
  | @cons a c v hadj tail ih =>
    by_cases hc : c ∈ S
    · exact ⟨a, c, .nil, hadj, tail, rfl, hc, fun z hz ↦ by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hu⟩
    · have hex' : ∃ z ∈ tail.support, z ∈ S := by
        rcases hex with ⟨z, hz, hzS⟩
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hzt
        · exact absurd hzS hu
        · exact ⟨z, hzt, hzS⟩
      obtain ⟨x, b, p₁, hxb, p₂, heq, hbS, hnot⟩ := ih hc hex'
      refine ⟨x, b, .cons hadj p₁, hxb, p₂, by rw [heq]; rfl, hbS, fun z hz ↦ ?_⟩
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hzp₁
      · exact hu
      · exact hnot z hzp₁

private theorem compRoot_eq_of_walk_disjoint_bnd {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {hT : T.IsTree} {r : V} {s : ℕ}
    (D : TreeBoundaryDecomp hT r s) {u v : V} (p : T.Walk u v)
    (hnot : ∀ z ∈ p.support, z ∉ D.bnd) : D.compRoot u = D.compRoot v := by
  induction p with
  | nil => rfl
  | @cons a c v hadj tail ih =>
    have ha : a ∉ D.bnd := hnot a (by simp)
    have hc : c ∉ D.bnd := hnot c (by simp)
    have hstep : D.compRoot a = D.compRoot c := by
      rcases isChild_or_isChild_of_adj hT r hadj with hac | hca
      · have htp := hT.isAncestor_treeParent_of_isChild hac
        rw [D.compRoot_eq c]; simp [hc, htp, ha]
      · have htp := hT.isAncestor_treeParent_of_isChild hca
        rw [D.compRoot_eq a]; simp [ha, htp, hc]
    exact hstep.trans (ih fun z hz ↦ hnot z (List.mem_cons_of_mem _ hz))

private theorem reverse_append_cons {V : Type*} {T : SimpleGraph V} {u x b v : V}
    (p₁ : T.Walk u x) (hadj : T.Adj x b) (p₂ : T.Walk b v) :
    (p₁.append (SimpleGraph.Walk.cons hadj p₂)).reverse =
      p₂.reverse.append (SimpleGraph.Walk.cons hadj.symm p₁.reverse) := by
  rw [SimpleGraph.Walk.reverse_append, SimpleGraph.Walk.reverse_cons,
    ← SimpleGraph.Walk.append_assoc]
  rfl

/-- Step lemma for building the all-pairs `D.bnd × D.bnd` table in `≤ 2 * |D.bnd|^2` operations:
for any distinct `b₁, b₂ ∈ D.bnd`, there exists `b' ∈ D.bnd` strictly closer to `b₁` than `b₂`
such that either `treeProd b₁ b₂ = treeProd b₁ b' * val b₂` or there exist portals `y, x` of a
single component `compFinset w` with `treeProd b₁ b₂ = treeProd b₁ b' * treeProd y x * val b₂`
(in `FreeSemigroup V`, hence universal for all semigroups). -/
theorem TreeBoundaryDecomp.treeProd_boundary_step {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {hT : T.IsTree} {r : V} {s : ℕ}
    (D : TreeBoundaryDecomp hT r s) {b₁ b₂ : V}
    (hb₁ : b₁ ∈ D.bnd) (hb₂ : b₂ ∈ D.bnd) (hne : b₁ ≠ b₂) :
    ∃ b' ∈ D.bnd, (hT.uniquePath b₁ b').length < (hT.uniquePath b₁ b₂).length ∧
      (treeProd hT FreeSemigroup.of b₁ b₂ =
          treeProd hT FreeSemigroup.of b₁ b' * FreeSemigroup.of b₂ ∨
       ∃ w y x : V, w ∉ D.bnd ∧ hT.treeParent r w ∈ D.bnd ∧
          y ∈ D.compFinset w ∧ x ∈ D.compFinset w ∧
          (y = w ∨ y = D.lowerPortal w) ∧ (x = w ∨ x = D.lowerPortal w) ∧
          treeProd hT FreeSemigroup.of b₁ b₂ =
            treeProd hT FreeSemigroup.of b₁ b' * treeProd hT FreeSemigroup.of y x *
              FreeSemigroup.of b₂) := by
  have hp_eq : (hT.uniquePath b₁ b₂).reverse = hT.uniquePath b₂ b₁ := hT.uniquePath_reverse b₁ b₂
  have hp_isP : (hT.uniquePath b₂ b₁).IsPath := hT.uniquePath_isPath b₂ b₁
  have hp_rev : (hT.uniquePath b₂ b₁).reverse = hT.uniquePath b₁ b₂ := hT.uniquePath_reverse b₂ b₁
  have hp_len : (hT.uniquePath b₂ b₁).length = (hT.uniquePath b₁ b₂).length := by
    rw [← hp_eq, SimpleGraph.Walk.length_reverse]
  generalize hpdef : hT.uniquePath b₂ b₁ = p at hp_isP hp_rev hp_len
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ x _ hadj_bx tail =>
    have hlen_tail : tail.length + 1 = (hT.uniquePath b₁ b₂).length := hp_len
    by_cases hxB : x ∈ D.bnd
    · refine ⟨x, hxB, ?_, Or.inl ?_⟩
      · have htail_eq : tail.reverse = hT.uniquePath b₁ x :=
          hT.uniquePath_eq_of_isPath hp_isP.of_cons.reverse
        rw [← htail_eq, SimpleGraph.Walk.length_reverse]; omega
      · have htail_eq : tail.reverse = hT.uniquePath b₁ x :=
          hT.uniquePath_eq_of_isPath hp_isP.of_cons.reverse
        have hfull : hT.uniquePath b₁ b₂ = (hT.uniquePath b₁ x).append
            (SimpleGraph.Walk.cons hadj_bx.symm (hT.uniquePath b₂ b₂)) := by
          rw [← hp_rev, SimpleGraph.Walk.reverse_cons, htail_eq, hT.uniquePath_self]
        rw [treeProd_split_edge hT FreeSemigroup.of hadj_bx.symm hfull, treeProd_self]
    · have hex : ∃ z ∈ tail.support, z ∈ D.bnd :=
        ⟨b₁, SimpleGraph.Walk.end_mem_support tail, hb₁⟩
      obtain ⟨y, b', p₁, hadj_yb', p₂, htail_decomp, hb'B, hp₁_not⟩ :=
        walk_first_mem_bnd tail hxB hex
      set w := D.compRoot x
      have hw_spec := D.compRoot_spec hxB
      have hcr_xy : w = D.compRoot y := compRoot_eq_of_walk_disjoint_bnd D p₁ hp₁_not
      have hy_not : y ∉ D.bnd := hp₁_not y (SimpleGraph.Walk.end_mem_support p₁)
      have hx_comp : x ∈ D.compFinset w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxB, rfl⟩
      have hy_comp : y ∈ D.compFinset w :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_not, hcr_xy.symm⟩
      have hx_portal : x = w ∨ x = D.lowerPortal w :=
        D.portal_of_adj_bnd hw_spec.1 hw_spec.2.1 hx_comp hb₂ hadj_bx.symm
      have hy_portal : y = w ∨ y = D.lowerPortal w :=
        D.portal_of_adj_bnd hw_spec.1 hw_spec.2.1 hy_comp hb'B hadj_yb'
      have htail_path : tail.IsPath := hp_isP.of_cons
      rw [htail_decomp] at htail_path
      have hp₂_eq : p₂.reverse = hT.uniquePath b₁ b' :=
        hT.uniquePath_eq_of_isPath htail_path.of_append_right.of_cons.reverse
      have hp₁_eq : p₁.reverse = hT.uniquePath y x :=
        hT.uniquePath_eq_of_isPath htail_path.of_append_left.reverse
      refine ⟨b', hb'B, ?_, Or.inr ⟨w, y, x, hw_spec.1, hw_spec.2.1, hy_comp, hx_comp,
        hy_portal, hx_portal, ?_⟩⟩
      · have hlen_p₂ : p₂.length < tail.length := by
          rw [htail_decomp, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons]
          omega
        rw [← hp₂_eq, SimpleGraph.Walk.length_reverse]; omega
      · have hp_rev_full : hT.uniquePath b₁ b₂ =
            (p₂.reverse.append (SimpleGraph.Walk.cons hadj_yb'.symm p₁.reverse)).append
              (SimpleGraph.Walk.cons hadj_bx.symm .nil) := by
          rw [← hp_rev, SimpleGraph.Walk.reverse_cons, htail_decomp, reverse_append_cons]
        have hmid_path :
            (p₂.reverse.append (SimpleGraph.Walk.cons hadj_yb'.symm p₁.reverse)).IsPath := by
          have hfull_isP :
              ((p₂.reverse.append (SimpleGraph.Walk.cons hadj_yb'.symm p₁.reverse)).append
                (SimpleGraph.Walk.cons hadj_bx.symm .nil)).IsPath :=
            hp_rev_full ▸ hT.uniquePath_isPath b₁ b₂
          exact hfull_isP.of_append_left
        have hmid_eq : hT.uniquePath b₁ x =
            p₂.reverse.append (SimpleGraph.Walk.cons hadj_yb'.symm p₁.reverse) :=
          (hT.uniquePath_eq_of_isPath hmid_path).symm
        have hstep1 : treeProd hT FreeSemigroup.of b₁ b₂ =
            treeProd hT FreeSemigroup.of b₁ x * FreeSemigroup.of b₂ := by
          rw [← treeProd_self hT FreeSemigroup.of b₂]
          apply treeProd_split_edge hT FreeSemigroup.of hadj_bx.symm
          rw [hmid_eq, hT.uniquePath_self]
          exact hp_rev_full
        have hstep2 : treeProd hT FreeSemigroup.of b₁ x =
            treeProd hT FreeSemigroup.of b₁ b' * treeProd hT FreeSemigroup.of y x := by
          apply treeProd_split_edge hT FreeSemigroup.of hadj_yb'.symm
          rw [← hp₂_eq, ← hp₁_eq]
          exact hmid_eq
        rw [hstep1, hstep2]

/-- General 3-step query factorization across `TreeBoundaryDecomp`: for any pair `(u, v)` NOT
strictly inside the same component of `V \ D.bnd`, `treeProd hT FreeSemigroup.of u v` factors into
at most 3 precomputed pieces (at most 1 intra-component portal product from `u`, 1 boundary-to-
boundary product in `D.bnd × D.bnd`, and 1 intra-component portal product to `v`). -/
theorem TreeBoundaryDecomp.treeProd_query_split {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {hT : T.IsTree} {r : V} {s : ℕ}
    (D : TreeBoundaryDecomp hT r s) (u v : V)
    (hdiff : u ∈ D.bnd ∨ v ∈ D.bnd ∨ D.compRoot u ≠ D.compRoot v) :
    (u ∈ D.bnd ∧ v ∈ D.bnd) ∨
    (u ∉ D.bnd ∧ v ∈ D.bnd ∧ ∃ x b : V, x ∈ D.compFinset (D.compRoot u) ∧
      (x = D.compRoot u ∨ x = D.lowerPortal (D.compRoot u)) ∧ b ∈ D.bnd ∧
      treeProd hT FreeSemigroup.of u v =
        treeProd hT FreeSemigroup.of u x * treeProd hT FreeSemigroup.of b v) ∨
    (u ∈ D.bnd ∧ v ∉ D.bnd ∧ ∃ b y : V, b ∈ D.bnd ∧ y ∈ D.compFinset (D.compRoot v) ∧
      (y = D.compRoot v ∨ y = D.lowerPortal (D.compRoot v)) ∧
      treeProd hT FreeSemigroup.of u v =
        treeProd hT FreeSemigroup.of u b * treeProd hT FreeSemigroup.of y v) ∨
    (u ∉ D.bnd ∧ v ∉ D.bnd ∧ ∃ x b₁ b₂ y : V,
      x ∈ D.compFinset (D.compRoot u) ∧
      (x = D.compRoot u ∨ x = D.lowerPortal (D.compRoot u)) ∧
      b₁ ∈ D.bnd ∧ b₂ ∈ D.bnd ∧
      y ∈ D.compFinset (D.compRoot v) ∧
      (y = D.compRoot v ∨ y = D.lowerPortal (D.compRoot v)) ∧
      treeProd hT FreeSemigroup.of u v =
        treeProd hT FreeSemigroup.of u x * treeProd hT FreeSemigroup.of b₁ b₂ *
          treeProd hT FreeSemigroup.of y v) := by
  by_cases huB : u ∈ D.bnd
  · by_cases hvB : v ∈ D.bnd
    · exact Or.inl ⟨huB, hvB⟩
    · right; right; left
      have hex : ∃ z ∈ (hT.uniquePath v u).support, z ∈ D.bnd :=
        ⟨u, SimpleGraph.Walk.end_mem_support _, huB⟩
      obtain ⟨y, b, p₁, hadj, p₂, hdecomp, hbB, hp₁_not⟩ :=
        walk_first_mem_bnd (hT.uniquePath v u) hvB hex
      have hvw := D.compRoot_spec hvB
      have hcr_vy : D.compRoot v = D.compRoot y := compRoot_eq_of_walk_disjoint_bnd D p₁ hp₁_not
      have hy_not : y ∉ D.bnd := hp₁_not y (SimpleGraph.Walk.end_mem_support p₁)
      have hy_comp : y ∈ D.compFinset (D.compRoot v) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_not, hcr_vy.symm⟩
      have hy_port : y = D.compRoot v ∨ y = D.lowerPortal (D.compRoot v) :=
        D.portal_of_adj_bnd hvw.1 hvw.2.1 hy_comp hbB hadj
      refine ⟨huB, hvB, b, y, hbB, hy_comp, hy_port, ?_⟩
      have hp_isP : (hT.uniquePath v u).IsPath := hT.uniquePath_isPath v u
      rw [hdecomp] at hp_isP
      have hp₂_eq : p₂.reverse = hT.uniquePath u b :=
        hT.uniquePath_eq_of_isPath hp_isP.of_append_right.of_cons.reverse
      have hp₁_eq : p₁.reverse = hT.uniquePath y v :=
        hT.uniquePath_eq_of_isPath hp_isP.of_append_left.reverse
      apply treeProd_split_edge hT FreeSemigroup.of hadj.symm
      rw [← hp₂_eq, ← hp₁_eq]
      have hrev : (hT.uniquePath v u).reverse = hT.uniquePath u v := hT.uniquePath_reverse v u
      rw [← hrev, hdecomp, reverse_append_cons]
  · by_cases hvB : v ∈ D.bnd
    · right; left
      have hex : ∃ z ∈ (hT.uniquePath u v).support, z ∈ D.bnd :=
        ⟨v, SimpleGraph.Walk.end_mem_support _, hvB⟩
      obtain ⟨x, b, p₁, hadj, p₂, hdecomp, hbB, hp₁_not⟩ :=
        walk_first_mem_bnd (hT.uniquePath u v) huB hex
      have huw := D.compRoot_spec huB
      have hcr_ux : D.compRoot u = D.compRoot x := compRoot_eq_of_walk_disjoint_bnd D p₁ hp₁_not
      have hx_not : x ∉ D.bnd := hp₁_not x (SimpleGraph.Walk.end_mem_support p₁)
      have hx_comp : x ∈ D.compFinset (D.compRoot u) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_not, hcr_ux.symm⟩
      have hx_port : x = D.compRoot u ∨ x = D.lowerPortal (D.compRoot u) :=
        D.portal_of_adj_bnd huw.1 huw.2.1 hx_comp hbB hadj
      refine ⟨huB, hvB, x, b, hx_comp, hx_port, hbB, ?_⟩
      have hp_isP : (hT.uniquePath u v).IsPath := hT.uniquePath_isPath u v
      rw [hdecomp] at hp_isP
      have hp₁_eq : p₁ = hT.uniquePath u x := hT.uniquePath_eq_of_isPath hp_isP.of_append_left
      have hp₂_eq : p₂ = hT.uniquePath b v :=
        hT.uniquePath_eq_of_isPath hp_isP.of_append_right.of_cons
      apply treeProd_split_edge hT FreeSemigroup.of hadj
      rw [← hp₁_eq, ← hp₂_eq, ← hdecomp]
    · right; right; right
      have hne_cr : D.compRoot u ≠ D.compRoot v := by tauto
      have hex : ∃ z ∈ (hT.uniquePath u v).support, z ∈ D.bnd := by
        by_contra hnone
        push Not at hnone
        exact hne_cr (compRoot_eq_of_walk_disjoint_bnd D (hT.uniquePath u v) hnone)
      obtain ⟨x, b₁, p₁, hadj₁, p₂, hdecomp₁, hb₁B, hp₁_not⟩ :=
        walk_first_mem_bnd (hT.uniquePath u v) huB hex
      have huw := D.compRoot_spec huB
      have hcr_ux : D.compRoot u = D.compRoot x := compRoot_eq_of_walk_disjoint_bnd D p₁ hp₁_not
      have hx_not : x ∉ D.bnd := hp₁_not x (SimpleGraph.Walk.end_mem_support p₁)
      have hx_comp : x ∈ D.compFinset (D.compRoot u) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_not, hcr_ux.symm⟩
      have hx_port : x = D.compRoot u ∨ x = D.lowerPortal (D.compRoot u) :=
        D.portal_of_adj_bnd huw.1 huw.2.1 hx_comp hb₁B hadj₁
      have hp_isP : (hT.uniquePath u v).IsPath := hT.uniquePath_isPath u v
      rw [hdecomp₁] at hp_isP
      have hp₁_eq : p₁ = hT.uniquePath u x := hT.uniquePath_eq_of_isPath hp_isP.of_append_left
      have hp₂_eq : p₂ = hT.uniquePath b₁ v :=
        hT.uniquePath_eq_of_isPath hp_isP.of_append_right.of_cons
      have hex₂ : ∃ z ∈ (hT.uniquePath v b₁).support, z ∈ D.bnd :=
        ⟨b₁, SimpleGraph.Walk.end_mem_support _, hb₁B⟩
      obtain ⟨y, b₂, q₁, hadj₂, q₂, hdecomp₂, hb₂B, hq₁_not⟩ :=
        walk_first_mem_bnd (hT.uniquePath v b₁) hvB hex₂
      have hvw := D.compRoot_spec hvB
      have hcr_vy : D.compRoot v = D.compRoot y := compRoot_eq_of_walk_disjoint_bnd D q₁ hq₁_not
      have hy_not : y ∉ D.bnd := hq₁_not y (SimpleGraph.Walk.end_mem_support q₁)
      have hy_comp : y ∈ D.compFinset (D.compRoot v) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_not, hcr_vy.symm⟩
      have hy_port : y = D.compRoot v ∨ y = D.lowerPortal (D.compRoot v) :=
        D.portal_of_adj_bnd hvw.1 hvw.2.1 hy_comp hb₂B hadj₂
      refine ⟨huB, hvB, x, b₁, b₂, y, hx_comp, hx_port, hb₁B, hb₂B, hy_comp, hy_port, ?_⟩
      have h1 : treeProd hT FreeSemigroup.of u v =
          treeProd hT FreeSemigroup.of u x * treeProd hT FreeSemigroup.of b₁ v := by
        apply treeProd_split_edge hT FreeSemigroup.of hadj₁
        rw [← hp₁_eq, ← hp₂_eq, ← hdecomp₁]
      have h2 : treeProd hT FreeSemigroup.of b₁ v =
          treeProd hT FreeSemigroup.of b₁ b₂ * treeProd hT FreeSemigroup.of y v := by
        have hq_isP : (hT.uniquePath v b₁).IsPath := hT.uniquePath_isPath v b₁
        rw [hdecomp₂] at hq_isP
        have hq₂_eq : q₂.reverse = hT.uniquePath b₁ b₂ :=
          hT.uniquePath_eq_of_isPath hq_isP.of_append_right.of_cons.reverse
        have hq₁_eq : q₁.reverse = hT.uniquePath y v :=
          hT.uniquePath_eq_of_isPath hq_isP.of_append_left.reverse
        apply treeProd_split_edge hT FreeSemigroup.of hadj₂.symm
        rw [← hq₂_eq, ← hq₁_eq]
        have hrev : (hT.uniquePath v b₁).reverse = hT.uniquePath b₁ v := hT.uniquePath_reverse v b₁
        rw [← hrev, hdecomp₂, reverse_append_cons]
      rw [h1, h2, mul_assoc]

end Papers.arxiv_2406_06321
