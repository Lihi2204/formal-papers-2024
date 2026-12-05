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
# Maximum Security of Proper Binary Trees (`T_L`, `F(ℓ)`, and Closed-Form Formula)

Characterization of proper binary trees maximizing security, closed-form maximum security
formula, and optimality of almost-complete proper binary trees `F(ℓ)` for Alochukwu et al.,
*Characterization of Trees with Maximum Security* (`arXiv:2411.19188`, DMTCS vol. 28:2, 2026),
formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_19188.exists_partitionVector_eq_binaryPowerRep`,
  `Papers.arxiv_2411_19188.moveMinSaturatedToRoot`,
  `Papers.arxiv_2411_19188.security_le_security_binaryPowerTree_of_partition`
- `Papers.arxiv_2411_19188.security_le_security_binaryPowerTree`,
  `Papers.arxiv_2411_19188.security_le_security_binaryPowerTree_binaryPowerRep`,
  `Papers.arxiv_2411_19188.security_le_security_almostCompleteBinaryTree`
- `Papers.arxiv_2411_19188.security_le_two_mul_sub_log_add_numBinaryZeros`,
  `Papers.arxiv_2411_19188.isGreatest_security_properBinaryTree`,
  `Papers.arxiv_2411_19188.sSup_security_properBinaryTree_eq`

Source correspondence: Sec. 2 (`sec:binary-power`, `theo:tl`, `theo:count`), Sec. 3. Errata: None.
-/

public section

namespace Papers.arxiv_2411_19188

open SimpleGraph

local notation "rk" => protectionNumber
local notation "satV" => saturatedVertices
local notation "ldesc" => leafDescendants
local notation "sec" => IsTree.sector
local notation "ch" => IsTree.children
local notation "par" => IsTree.treeParent
local notation "sat_iff" => isSaturatedVertex_iff
local notation "msat_iff" => mem_saturatedVertices_iff
local notation "mld_iff" => mem_leafDescendants_iff
local notation "comp_iff" => isCompleteBinarySubtree_iff_card_leafDescendants_eq
local notation "par_of" => IsTree.isAncestor_treeParent_of_isChild
local notation "dsum" => IsTree.isAncestor_iff_dist_add_dist_eq
local notation "atrans" => IsTree.isAncestor_trans

/-! ### 1. Stage 1: Switching Termination to the Binary Power Representation -/

/-- Repeated switching transforms any finite proper binary tree `(T, r)` into `(T', r')` on `V`
with the same rooted leaf count, weakly larger security, and canonical partition vector
`binaryPowerRep (numRootedLeaves hT.isTree r)`. -/
theorem exists_partitionVector_eq_binaryPowerRep {V : Type*} [Fintype V]
    {T : SimpleGraph V} {r : V} (hT : IsProperBinaryTree T r) :
    ∃ (T' : SimpleGraph V) (r' : V) (hT' : IsProperBinaryTree T' r'),
      numRootedLeaves hT'.isTree r' = numRootedLeaves hT.isTree r ∧
      security hT.isTree r ≤ security hT'.isTree r' ∧
      partitionVector hT' = binaryPowerRep (numRootedLeaves hT.isTree r) := by
  have hmain : ∀ k d : ℕ, ∀ (T : SimpleGraph V) (r : V) (hT : IsProperBinaryTree T r),
      (satV hT).card = k → (∃ u ∈ satV hT, ∃ w ∈ satV hT, u ≠ w ∧
        rk hT.isTree r u = rk hT.isTree r w ∧ T.dist u w ≤ d) →
      ∃ (T' : SimpleGraph V) (r' : V) (hT' : IsProperBinaryTree T' r'),
        numRootedLeaves hT'.isTree r' = numRootedLeaves hT.isTree r ∧
        security hT.isTree r ≤ security hT'.isTree r' ∧
        partitionVector hT' = binaryPowerRep (numRootedLeaves hT.isTree r) := by
    intro k; induction k using Nat.strong_induction_on with | ind k ih_k =>
    intro d; induction d using Nat.strong_induction_on with | ind d ih_d =>
    intro T r hT hk ⟨u, hu, w, hw, hne, hrank, hle⟩
    obtain ⟨T₁, r₁, hT₁, hl₁, hs₁, hstep⟩ := exists_switching_step_of_saturated_eq_rank hT
      ((msat_iff hT).mp hu) ((msat_iff hT).mp hw) hne hrank
    rcases hstep with hcard_lt | ⟨hsat_eq, hrk_eq, hdist_lt⟩
    · rcases eq_or_ne (partitionVector hT₁) (binaryPowerRep (numRootedLeaves hT₁.isTree r₁))
        with hdone₁ | hne₁
      · exact ⟨T₁, r₁, hT₁, hl₁, hs₁, hl₁ ▸ hdone₁⟩
      · obtain ⟨u', hu', w', hw', hne', hrank'⟩ :=
          exists_ne_saturated_eq_protectionNumber hT₁ hne₁
        obtain ⟨T', r', hT', hl', hs', hp'⟩ := ih_k _ (hk ▸ hcard_lt) (T₁.dist u' w')
          T₁ r₁ hT₁ rfl ⟨u', hu', w', hw', hne', hrank', le_rfl⟩
        exact ⟨T', r', hT', hl'.trans hl₁, hs₁.trans hs', hp'.trans (congrArg _ hl₁)⟩
    · obtain ⟨T', r', hT', hl', hs', hp'⟩ := ih_d (T₁.dist u w) (lt_of_lt_of_le hdist_lt hle)
        T₁ r₁ hT₁ (hsat_eq ▸ hk) ⟨u, hsat_eq ▸ hu, w, hsat_eq ▸ hw, hne,
          (hrk_eq u hu).trans (hrank.trans (hrk_eq w hw).symm), le_rfl⟩
      exact ⟨T', r', hT', hl'.trans hl₁, hs₁.trans hs', hp'.trans (congrArg _ hl₁)⟩
  rcases eq_or_ne (partitionVector hT) (binaryPowerRep (numRootedLeaves hT.isTree r)) with h | h
  · exact ⟨T, r, hT, rfl, le_rfl, h⟩
  · obtain ⟨u, hu, w, hw, hne', hrank⟩ := exists_ne_saturated_eq_protectionNumber hT h
    exact hmain _ (T.dist u w) T r hT rfl ⟨u, hu, w, hw, hne', hrank, le_rfl⟩

/-! ### 2. Stage 2: Spine-Insertion Reordering and Optimality of `T_L` -/

private lemma mem2 {V : Type*} {a b x : V} : x ∈ ({a, b} : Set V) ↔ x = a ∨ x = b :=
  Set.mem_insert_iff.trans (or_congr_right Set.mem_singleton_iff)

private lemma cdist_eq {V : Type*} {T : SimpleGraph V} {hT : T.IsTree} {r p c : V}
    (hc : hT.IsChild r p c) : T.dist r c = T.dist r p + 1 := by
  have := hc.vertexLength_eq; rwa [vertexLength_def, vertexLength_def] at this

private lemma rk_child_le {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {r v c : V} (hc : c ∈ ch hT r v) : rk hT r v ≤ 1 + rk hT r c := by
  classical
  have hm := hT.mem_childrenFinset_iff.mpr hc
  rw [protectionNumber_eq_one_add_inf'_children hT ⟨c, hm⟩]
  exact Nat.add_le_add_left (Finset.inf'_le (fun x ↦ rk hT r x) hm) 1

private lemma rk_injOn_sat {V : Type*} [Fintype V] {T : SimpleGraph V} {r : V}
    (hT : IsProperBinaryTree T r) (hnd : (partitionVector hT).Nodup) :
    Set.InjOn (rk hT.isTree r) (satV hT) := fun a ha b hb hab ↦ by_contra fun hne ↦ by
  classical
  have hms : ((satV hT).val.map (rk hT.isTree r)).Nodup := by
    rw [← Multiset.sort_eq ((satV hT).val.map (rk hT.isTree r)) (· ≥ ·),
      ← partitionVector_def hT, Multiset.coe_nodup]; exact hnd
  rw [show (satV hT).val = a ::ₘ ((satV hT).erase a).val by
    rw [Finset.erase_val, Multiset.cons_erase (Finset.mem_coe.mpr ha)],
    Multiset.map_cons, Multiset.nodup_cons] at hms
  exact hms.1 (Multiset.mem_map.mpr ⟨b, Finset.mem_coe.mpr (Finset.mem_erase.mpr
    ⟨Ne.symm hne, hb⟩), hab.symm⟩)

private theorem sector_eq_of_children_eq {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    {r₁ r₂ : V} (hT : IsProperBinaryTree G₁ r₁) (h₂ : G₂.IsTree) {v : V}
    (hch : ∀ x ∈ sec hT.isTree r₁ v, ch h₂ r₂ x = ch hT.isTree r₁ x) :
    rk h₂ r₂ v = rk hT.isTree r₁ v ∧ ldesc h₂ r₂ v = ldesc hT.isTree r₁ v := by
  let h₁ := hT.isTree
  have hbound : ∀ w : V, G₁.dist r₁ w < Fintype.card V := fun w ↦ by
    have := (h₁.uniquePath_isPath r₁ w).support_nodup.length_le_card
    rw [Walk.length_support, h₁.uniquePath_length_eq_dist] at this; omega
  induction hk : Fintype.card V - G₁.dist r₁ v using Nat.strong_induction_on
    generalizing v with | ind k ih =>
  have hl_iff : IsRootedLeaf h₂ r₂ v ↔ IsRootedLeaf h₁ r₁ v := by
    rw [isRootedLeaf_def, isRootedLeaf_def, hch v (h₁.self_mem_sector r₁ v)]
  by_cases hl : IsRootedLeaf h₁ r₁ v
  · simp [(protectionNumber_eq_zero_iff h₂).mpr (hl_iff.mpr hl),
      (protectionNumber_eq_zero_iff h₁).mpr hl,
      leafDescendants_eq_singleton_of_isRootedLeaf h₂ (hl_iff.mpr hl),
      leafDescendants_eq_singleton_of_isRootedLeaf h₁ hl]
  · obtain ⟨c₁, c₂, _, hpair⟩ := exists_children_pair_of_not_isRootedLeaf hT hl
    have hc_ih : ∀ c ∈ ch h₁ r₁ v, rk h₂ r₂ c = rk h₁ r₁ c ∧ ldesc h₂ r₂ c = ldesc h₁ r₁ c :=
      fun c hc ↦ by
        have := cdist_eq (h₁.mem_children_iff.mp hc); have := hbound c
        exact ih _ (by omega)
          (fun x hx ↦ hch x (atrans h₁ (h₁.mem_children_iff.mp hc).isAncestor hx)) rfl
    refine ⟨by rw [protectionNumber_eq_one_add_min h₂ ((hch v (h₁.self_mem_sector r₁ v)).trans
        hpair), protectionNumber_eq_one_add_min h₁ hpair, (hc_ih c₁ (by rw [hpair]; simp)).1,
        (hc_ih c₂ (by rw [hpair]; simp)).1], Finset.ext fun u ↦ ?_⟩
    rw [mem_leafDescendants_of_not_isRootedLeaf h₂ (mt hl_iff.mp hl),
      mem_leafDescendants_of_not_isRootedLeaf h₁ hl, hch v (h₁.self_mem_sector r₁ v)]
    exact exists_congr fun c ↦ and_congr_right fun hc ↦ by rw [(hc_ih c hc).2]

private theorem lt_protectionNumber_sibling_of_min_sat {V : Type*} [Fintype V]
    {T : SimpleGraph V} {r u u₀ u₁ : V} (hT : IsProperBinaryTree T r)
    (hu : IsSaturatedVertex hT u) (hch : ch hT.isTree r u₀ = {u, u₁})
    (hmin : ∀ z ∈ satV hT, z ≠ u → rk hT.isTree r u < rk hT.isTree r z) :
    rk hT.isTree r u < rk hT.isTree r u₁ := by
  let ht := hT.isTree
  have huc : ht.IsChild r u₀ u := by rw [← IsTree.mem_children_iff, hch]; simp
  have hu₁c : ht.IsChild r u₀ u₁ := by rw [← IsTree.mem_children_iff, hch]; simp
  obtain ⟨x, hx_mem, hxd⟩ := exists_leaf_dist_eq_protectionNumber ht r u₁
  obtain ⟨hx_sec, hx_leaf⟩ := (mld_iff ht).mp hx_mem
  obtain ⟨z, ⟨hz_sat, hz_anc⟩, -⟩ := existsUnique_saturated_ancestor_of_isRootedLeaf hT hx_leaf
  have hu₁z : ht.IsAncestor r u₁ z :=
    (isAncestor_or_isAncestor_of_isAncestor ht hx_sec hz_anc).elim id fun hzu₁ ↦ by_contra
      fun hnot ↦ by
        have hsub := (ht.isAncestor_iff_eq_or_isAncestor_treeParent hu₁c.ne_root).mp hzu₁
        rw [par_of ht hu₁c] at hsub
        have hzu₀ := hsub.resolve_left fun h ↦ hnot (h ▸ ht.isAncestor_refl r z)
        exact ((sat_iff hT).mp hu).2 z (atrans ht hzu₀ huc.isAncestor)
          (fun h ↦ ht.notMem_sector_of_isChild huc (h ▸ hzu₀)) ((sat_iff hT).mp hz_sat).1
  have hne_zu : z ≠ u := fun h ↦ Set.disjoint_left.mp (ht.disjoint_sector_of_isChild_ne huc hu₁c
    (ne_of_children_eq_pair hT hch)) (ht.self_mem_sector r u) (h ▸ hu₁z)
  have hz_lt := hmin z ((msat_iff hT).mpr hz_sat) hne_zu
  have hxz_le := protectionNumber_le_dist ht ((mld_iff ht).mpr ⟨hz_anc, hx_leaf⟩)
  have := (dsum ht).mp hx_sec; have := (dsum ht).mp hu₁z; have := (dsum ht).mp hz_anc
  rw [T.dist_comm (u := x) (v := z)] at hxz_le; rw [T.dist_comm (u := x) (v := u₁)] at hxd; omega

private theorem lt_protectionNumber_root_of_min_sat {V : Type*} [Fintype V]
    {T : SimpleGraph V} {r u u₀ : V} (hT : IsProperBinaryTree T r) (hu₀_ne : u₀ ≠ r)
    (huc : hT.isTree.IsChild r u₀ u)
    (hmin : ∀ z ∈ satV hT, z ≠ u → rk hT.isTree r u < rk hT.isTree r z) :
    rk hT.isTree r u < rk hT.isTree r r := by
  let ht := hT.isTree
  obtain ⟨x, hx_mem, hxd⟩ := exists_leaf_dist_eq_protectionNumber ht r r
  obtain ⟨-, hx_leaf⟩ := (mld_iff ht).mp hx_mem
  obtain ⟨z, ⟨hz_sat, hz_anc⟩, -⟩ := existsUnique_saturated_ancestor_of_isRootedLeaf hT hx_leaf
  have hxz := protectionNumber_le_dist ht ((mld_iff ht).mpr ⟨hz_anc, hx_leaf⟩)
  have := (dsum ht).mp hz_anc; rw [T.dist_comm] at hxz hxd
  by_cases hzu : z = u
  · subst hzu; have := cdist_eq (ht.isChild_treeParent hu₀_ne); have := cdist_eq huc; omega
  · have := hmin z ((msat_iff hT).mpr hz_sat) hzu; omega

private theorem insertAboveRoot_tree_and_children {V : Type*} [Finite V] [DecidableEq V]
    {T : SimpleGraph V} {r u₀ u₁ : V} (hT : T.IsTree) (hu₀_ne : u₀ ≠ r)
    (hu₁c : hT.IsChild r u₀ u₁) :
    let u_p := par hT r u₀
    let T' := rewireEdges T {s(u₀, u₁), s(u_p, u₀)} {s(u_p, u₁), s(u₀, r)}
    let f : V → V := fun x ↦ if x = r then u₀ else if x = u₁ then u_p else par hT r x
    ∃ hT' : T'.IsTree, ∀ y : V, ch hT' u₀ y = {x : V | x ≠ u₀ ∧ f x = y} := by
  classical
  have := Fintype.ofFinite V; have : Nonempty V := ⟨u₀⟩
  let u_p := par hT r u₀; let del : Set (Sym2 V) := {s(u₀, u₁), s(u_p, u₀)}
  let add : Set (Sym2 V) := {s(u_p, u₁), s(u₀, r)}; let T' := rewireEdges T del add
  let f : V → V := fun x ↦ if x = r then u₀ else if x = u₁ then u_p else par hT r x
  have hup_c : hT.IsChild r u_p u₀ := hT.isChild_treeParent hu₀_ne
  have hd_u₀ := cdist_eq hup_c; have hd_u₁ := cdist_eq hu₁c
  have hup_ne_u₁ : u_p ≠ u₁ := fun h ↦ by rw [h] at hd_u₀; omega
  have hu₁_ne_u₀ := hu₁c.ne.symm; have hu₁_ne_r := hu₁c.ne_root
  have hanc_r : ∀ z : V, hT.IsAncestor r z u_p → ∃ k, f^[k] z = r := fun z hzp ↦ by
    induction hn : T.dist r z generalizing z with
    | zero => exact ⟨0, (hT.connected.dist_eq_zero_iff.mp hn).symm⟩
    | succ n ih =>
      have hzr : z ≠ r := fun h ↦ by rw [h, dist_self] at hn; omega
      have := (dsum hT).mp hzp; have hzu₁ : z ≠ u₁ := fun h ↦ by subst h; omega
      have := cdist_eq (hT.isChild_treeParent hzr)
      obtain ⟨k, hk⟩ := ih (par hT r z)
        (atrans hT (hT.isChild_treeParent hzr).isAncestor hzp) (by omega)
      exact ⟨k + 1, by simp [Function.iterate_succ_apply, f, hzr, hzu₁, hk]⟩
  have hreach : ∀ v : V, ∃ k, f^[k] v = u₀ := fun v ↦ by
    induction hn : T.dist r v generalizing v with
    | zero => exact ⟨1, by rw [← hT.connected.dist_eq_zero_iff.mp hn]; simp [f]⟩
    | succ n ih =>
      by_cases hvu₀ : v = u₀; · exact ⟨0, hvu₀ ▸ rfl⟩
      by_cases hvu₁ : v = u₁
      · obtain ⟨k, hk⟩ := hanc_r u_p (hT.isAncestor_refl r u_p)
        exact ⟨k + 2, by rw [Function.iterate_succ_apply', Function.iterate_succ_apply,
          show f v = u_p by simp [f, hvu₁, hu₁_ne_r], hk]; simp [f]⟩
      · have hvr : v ≠ r := fun h ↦ by rw [h, dist_self] at hn; omega
        have := cdist_eq (hT.isChild_treeParent hvr)
        obtain ⟨k, hk⟩ := ih (par hT r v) (by omega)
        exact ⟨k + 1, by simp [Function.iterate_succ_apply, f, hvr, hvu₁, hk]⟩
  let d (v : V) : ℕ := Nat.find (hreach v)
  have hdu₀ : d u₀ = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' (hreach u₀) rfl)
  have hds : ∀ v, v ≠ u₀ → d v = d (f v) + 1 := fun v hv ↦ by
    have hk : f^[d v] v = u₀ := Nat.find_spec (hreach v); rcases hd : d v with _ | m
    · rw [hd, Function.iterate_zero_apply] at hk; exact (hv hk).elim
    · rw [hd, Function.iterate_succ_apply] at hk
      have : d (f v) ≤ m := Nat.find_min' (hreach (f v)) hk
      have : d v ≤ d (f v) + 1 := Nat.find_min' (hreach v)
        (by rw [Function.iterate_succ_apply, Nat.find_spec (hreach (f v))]); omega
  have haf : ∀ v, v ≠ u₀ → T'.Adj (f v) v := fun v hv ↦ (rewireEdges_adj T del add).mpr (by
    by_cases hvr : v = r; · rw [hvr, show f r = u₀ by simp [f]]; exact Or.inr ⟨Or.inr rfl, hu₀_ne⟩
    by_cases hvu₁ : v = u₁
    · rw [hvu₁, show f u₁ = u_p by simp [f, hu₁_ne_r]]; exact Or.inr ⟨Or.inl rfl, hup_ne_u₁⟩
    rw [show f v = par hT r v by simp [f, hvr, hvu₁]]
    refine Or.inl ⟨hT.adj_treeParent hvr, fun hdel ↦ ?_⟩
    have hcd := cdist_eq (hT.isChild_treeParent hvr)
    simp only [del, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at hdel
    rcases hdel with (⟨_, h2⟩ | ⟨h1, h2⟩) | (⟨_, h2⟩ | ⟨h1, h2⟩)
    exacts [hvu₁ h2, by rw [h1, h2] at hcd; omega, hv h2, by rw [h1, h2] at hcd; omega])
  have hadj : ∀ a b : V, T'.Adj a b → (b ≠ u₀ ∧ f b = a) ∨ (a ≠ u₀ ∧ f a = b) := fun a b hab ↦ by
    have hside : ∀ {x y}, hT.IsChild r x y → s(x, y) ∉ del → y ≠ u₀ ∧ f y = x :=
      fun {x y} hc hnd ↦ by
        have hp := par_of hT hc
        have hy₁ : y ≠ u₁ := fun h ↦ hnd (mem2.mpr (Or.inl (by rw [← hp, h, par_of hT hu₁c])))
        exact ⟨fun h ↦ hnd (mem2.mpr (Or.inr (by rw [← hp, h]))),
          by simp [f, hc.ne_root, hy₁, hp]⟩
    rcases (rewireEdges_adj T del add).mp hab with ⟨habT, hndel⟩ | ⟨hadd, _⟩
    · exact ((hT.adj_iff_isChild_or_isChild (o := r)).mp habT).elim
        (fun hc ↦ Or.inl (hside hc hndel)) fun hc ↦ Or.inr (hside hc (Sym2.eq_swap ▸ hndel))
    · simp only [add, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at hadd
      rcases hadd with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [Or.inl ⟨hu₁_ne_u₀, by simp [f, hu₁_ne_r]⟩,
        Or.inr ⟨hu₁_ne_u₀, by simp [f, hu₁_ne_r]⟩,
        Or.inl ⟨hu₀_ne.symm, by simp [f]⟩, Or.inr ⟨hu₀_ne.symm, by simp [f]⟩]
  have hwlk : ∀ (n : ℕ) (v : V), d v = n → ∃ w : T'.Walk u₀ v, w.length = n := fun n ↦ by
    induction n with
    | zero => exact fun v hv ↦ (eq_or_ne v u₀).elim (fun h ↦ h ▸ ⟨.nil, rfl⟩) fun h ↦
        absurd hv (by have := hds v h; omega)
    | succ n ih =>
      intro v hv; have hne : v ≠ u₀ := fun h ↦ by rw [h, hdu₀] at hv; omega
      obtain ⟨w, hw⟩ := ih (f v) (by have := hds v hne; omega)
      exact ⟨w.concat (haf v hne), by simp [hw]⟩
  have hT' : T'.IsTree := by
    rw [isTree_iff_connected_and_card]; refine ⟨⟨fun a b ↦ let ⟨w₁, _⟩ := hwlk _ a rfl
      let ⟨w₂, _⟩ := hwlk _ b rfl; ⟨w₁.reverse.append w₂⟩⟩, ?_⟩
    let eOf (v : {x : V // x ≠ u₀}) : T'.edgeSet := ⟨s(f v.1, v.1), haf v.1 v.2⟩
    have hbij : Function.Bijective eOf := ⟨fun v₁ v₂ heq ↦
      (Sym2.eq_iff.mp (congrArg Subtype.val heq)).elim (fun ⟨_, hv⟩ ↦ Subtype.ext hv)
        fun ⟨h1, h2⟩ ↦ by have := hds v₁.1 v₁.2; have := hds v₂.1 v₂.2; rw [h1, ← h2] at *; omega,
      fun ⟨e, he⟩ ↦ Sym2.ind (fun a b he ↦ (hadj a b he).elim (fun ⟨hb, hpa⟩ ↦ ⟨⟨b, hb⟩,
        Subtype.ext (hpa ▸ rfl)⟩) fun ⟨ha, hpb⟩ ↦ ⟨⟨a, ha⟩, Subtype.ext (hpb ▸ Sym2.eq_swap)⟩)
        e he⟩
    have hc : Fintype.card {x : V // x ≠ u₀} = (Finset.univ.erase u₀).card :=
      Fintype.card_coe _ ▸ Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp [and_comm])
    rw [(Nat.card_congr (Equiv.ofBijective eOf hbij)).symm, Nat.card_eq_fintype_card, hc,
      Nat.card_eq_fintype_card, Finset.card_erase_of_mem (Finset.mem_univ u₀), Finset.card_univ]
    exact @Fintype.card_pos V _ ⟨u₀⟩ |> fun _ ↦ by omega
  have hdeq : ∀ v : V, T'.dist u₀ v = d v := fun v ↦ le_antisymm
    (let ⟨w, hw⟩ := hwlk _ v rfl; hw ▸ dist_le w) (by
      obtain ⟨w, hw⟩ := hT'.connected.exists_walk_length_eq_dist u₀ v
      have hdw : ∀ {a b} (q : T'.Walk a b), d b ≤ d a + q.length := fun q ↦ by
        induction q with | nil => simp | cons hab _ ih =>
          rcases hadj _ _ hab with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> have := hds _ h1 <;> simp <;> omega
      have := hdw w; rw [hdu₀, zero_add, hw] at this; exact this)
  refine ⟨hT', fun y ↦ Set.ext fun x ↦ ?_⟩
  rw [IsTree.mem_children_iff, hT'.isChild_iff_adj_and_dist_eq, hdeq, hdeq, Set.mem_ofPred_eq]
  exact ⟨fun ⟨h, _⟩ ↦ (hadj y x h).resolve_right fun ⟨hy, hfy⟩ ↦ by
    have := hds y hy; rw [hfy] at this; omega, fun ⟨hx, hfx⟩ ↦ hfx ▸ ⟨haf x hx, hds x hx⟩⟩

private theorem satVertices_eq_of_pres_and_nodup {V : Type*} [Fintype V]
    {T T' : SimpleGraph V} {r r' : V} (hT : IsProperBinaryTree T r)
    (hT' : IsProperBinaryTree T' r') (hnd : (partitionVector hT).Nodup)
    (hleaves : rootedLeaves hT'.isTree r' = rootedLeaves hT.isTree r)
    (hpres : ∀ z ∈ satV hT, IsCompleteBinarySubtree hT' z ∧
      rk hT'.isTree r' z = rk hT.isTree r z ∧ ldesc hT'.isTree r' z = ldesc hT.isTree r z) :
    satV hT' = satV hT := by
  classical
  have hsub : satV hT' ⊆ satV hT := fun s hs_mem ↦ by_contra fun hs_not ↦ by
    have hs := (sat_iff hT').mp ((msat_iff hT').mp hs_mem)
    let A : Finset V := (satV hT).filter (· ∈ sec hT'.isTree r' s)
    have hcov : ldesc hT'.isTree r' s = A.biUnion (ldesc hT'.isTree r') := by
      ext x; simp only [Finset.mem_biUnion, A, Finset.mem_filter]
      refine ⟨fun hx ↦ ?_, fun ⟨z, ⟨_, hz⟩, hx⟩ ↦ (mld_iff hT'.isTree).mpr
        ⟨atrans hT'.isTree hz ((mld_iff hT'.isTree).mp hx).1, ((mld_iff hT'.isTree).mp hx).2⟩⟩
      obtain ⟨hx_sec, _⟩ := (mld_iff hT'.isTree).mp hx
      have hx₁ : IsRootedLeaf hT.isTree r x := by
        rwa [← mem_rootedLeaves_iff, ← hleaves, mem_rootedLeaves_iff]
      obtain ⟨z, ⟨hz_sat, hz_anc⟩, -⟩ := existsUnique_saturated_ancestor_of_isRootedLeaf hT hx₁
      have hz_mem := (msat_iff hT).mpr hz_sat
      have hxz' : x ∈ ldesc hT'.isTree r' z := by
        rw [(hpres z hz_mem).2.2, mld_iff]; exact ⟨hz_anc, hx₁⟩
      exact ⟨z, ⟨hz_mem, (isAncestor_or_isAncestor_of_isAncestor hT'.isTree hx_sec
          ((mld_iff hT'.isTree).mp hxz').1).elim id fun hzs ↦ by_contra fun hnot ↦ hs.2 z hzs
            (fun h ↦ hnot (h ▸ hT'.isTree.isAncestor_refl r' z)) (hpres z hz_mem).1⟩, hxz'⟩
    have hsum : 2 ^ rk hT'.isTree r' s = ∑ z ∈ A, 2 ^ rk hT.isTree r z := by
      have hdisj : (A : Set V).PairwiseDisjoint (ldesc hT'.isTree r') := fun z₁ h₁ z₂ h₂ hne ↦
        Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
          have hm₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).1
          have hm₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).1
          rw [(hpres z₁ hm₁).2.2, mld_iff] at hx₁; rw [(hpres z₂ hm₂).2.2, mld_iff] at hx₂
          exact Set.disjoint_left.mp (disjoint_sector_of_isSaturatedVertex_ne hT
            ((msat_iff hT).mp hm₁) ((msat_iff hT).mp hm₂) hne) hx₁.1 hx₂.1
      rw [← (comp_iff hT').mp hs.1, hcov, Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun z hz ↦ ?_; have hm := (Finset.mem_filter.mp hz).1
      rw [(hpres z hm).2.2, (comp_iff hT).mp ((sat_iff hT).mp ((msat_iff hT).mp hm)).1]
    have hlt : ∀ z ∈ A, rk hT.isTree r z < rk hT'.isTree r' s := fun z hz ↦ by
      have hz_mem := Finset.mem_filter.mp hz
      obtain ⟨x, hx⟩ := leafDescendants_nonempty hT'.isTree r' z
      obtain ⟨hxz, hx_leaf⟩ := (mld_iff hT'.isTree).mp hx
      have := (dsum hT'.isTree).mp hz_mem.2; have := (dsum hT'.isTree).mp hxz
      have := (dsum hT'.isTree).mp (atrans hT'.isTree hz_mem.2 hxz)
      have hxs := (isCompleteBinarySubtree_iff hT').mp hs.1 x
        ((mld_iff hT'.isTree).mpr ⟨atrans hT'.isTree hz_mem.2 hxz, hx_leaf⟩)
      have hxz_ge := protectionNumber_le_dist hT'.isTree hx
      have := hT'.isTree.connected.pos_dist_of_ne (fun h ↦ hs_not (h ▸ hz_mem.1) : s ≠ z)
      rw [T'.dist_comm (u := x) (v := s)] at hxs; rw [T'.dist_comm (u := x) (v := z)] at hxz_ge
      have := (hpres z hz_mem.1).2.1; omega
    have hle_sum :
        ∑ z ∈ A, 2 ^ rk hT.isTree r z ≤ ∑ k ∈ Finset.range (rk hT'.isTree r' s), 2 ^ k := by
      rw [← Finset.sum_image (f := fun k ↦ 2 ^ k) fun a ha b hb hab ↦
        rk_injOn_sat hT hnd (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab]
      exact Finset.sum_le_sum_of_subset fun k hk ↦ by
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hk; exact Finset.mem_range.mpr (hlt z hz)
    have hgeom : ∀ m : ℕ, ∑ k ∈ Finset.range m, 2 ^ k < 2 ^ m := fun m ↦ by induction m with
      | zero => simp | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega
    have := hgeom (rk hT'.isTree r' s); omega
  have hsum_eq : ∑ z ∈ satV hT', 2 ^ rk hT.isTree r z = ∑ z ∈ satV hT, 2 ^ rk hT.isTree r z := by
    rw [← Finset.sum_congr rfl fun z hz ↦ congrArg (2 ^ ·) (hpres z (hsub hz)).2.1,
      sum_pow_protectionNumber_saturatedVertices hT',
      sum_pow_protectionNumber_saturatedVertices hT, numRootedLeaves_def,
      numRootedLeaves_def, hleaves]
  have hsdiff : ∑ z ∈ satV hT \ satV hT', 2 ^ rk hT.isTree r z = 0 := by
    have := Finset.sum_sdiff hsub (f := fun z ↦ 2 ^ rk hT.isTree r z); omega
  refine Finset.Subset.antisymm hsub fun z hz ↦ by_contra fun hnot ↦ ?_
  have := (Finset.sum_eq_zero_iff.mp hsdiff) z (Finset.mem_sdiff.mpr ⟨hz, hnot⟩)
  exact absurd (Nat.two_pow_pos (rk hT.isTree r z)) (by omega)

private theorem insertAboveRoot_step {V : Type*} [Fintype V] {T : SimpleGraph V} {r u u₀ u₁ : V}
    (hT : IsProperBinaryTree T r) (hu : IsSaturatedVertex hT u) (hu₀_ne : u₀ ≠ r)
    (hu₀_ch : ch hT.isTree r u₀ = {u, u₁}) (hnd : (partitionVector hT).Nodup)
    (hmin : ∀ z ∈ satV hT, z ≠ u → rk hT.isTree r u < rk hT.isTree r z) :
    let u_p := par hT.isTree r u₀
    let T' := rewireEdges T {s(u₀, u₁), s(u_p, u₀)} {s(u_p, u₁), s(u₀, r)}
    ∃ hT' : IsProperBinaryTree T' u₀,
      numRootedLeaves hT'.isTree u₀ = numRootedLeaves hT.isTree r ∧
      security hT.isTree r ≤ security hT'.isTree u₀ ∧ partitionVector hT' = partitionVector hT ∧
      u ≠ r ∧ ch hT'.isTree u₀ u₀ = {r, u} ∧ u ∈ satV hT' ∧
      rk hT'.isTree u₀ u = rk hT.isTree r u ∧
      (∀ z ∈ satV hT', z ≠ u → rk hT'.isTree u₀ u < rk hT'.isTree u₀ z) := by
  classical
  let ht := hT.isTree; let u_p := par ht r u₀
  have huc : ht.IsChild r u₀ u := by rw [← IsTree.mem_children_iff, hu₀_ch]; simp
  have hu₁c : ht.IsChild r u₀ u₁ := by rw [← IsTree.mem_children_iff, hu₀_ch]; simp
  have hu_ne_u₁ := ne_of_children_eq_pair hT hu₀_ch
  have hup_c : ht.IsChild r u_p u₀ := ht.isChild_treeParent hu₀_ne
  obtain ⟨u_p', hu₀_ne_p', hup_ch⟩ : ∃ u_p' : V, u₀ ≠ u_p' ∧ ch ht r u_p = {u₀, u_p'} := by
    obtain ⟨c₁, c₂, hne, hch⟩ := exists_children_pair_of_not_isRootedLeaf hT
      fun hl ↦ (isRootedLeaf_iff ht).mp hl u₀ hup_c
    have hm : u₀ ∈ ch ht r u_p := hup_c; rw [hch] at hm
    exact (mem2.mp hm).elim (fun h ↦ ⟨c₂, h ▸ hne, h ▸ hch⟩)
      fun h ↦ ⟨c₁, h ▸ hne.symm, h ▸ Set.pair_comm c₁ c₂ ▸ hch⟩
  have hup'_c : ht.IsChild r u_p u_p' := by rw [← IsTree.mem_children_iff, hup_ch]; simp
  obtain ⟨hT', hch_f⟩ := insertAboveRoot_tree_and_children ht hu₀_ne hu₁c
  have hch_u₀ : ch hT' u₀ u₀ = {r, u} := Set.ext fun x ↦ by
    rw [hch_f u₀]; simp only [Set.mem_ofPred_eq, mem2]
    refine ⟨fun ⟨_, hfx⟩ ↦ ?_, ?_⟩
    · split_ifs at hfx with hxr hxu₁
      · exact Or.inl hxr
      · have := cdist_eq hup_c; change u_p = u₀ at hfx; rw [hfx] at this; omega
      · exact Or.inr ((mem2.mp (hu₀_ch ▸ (ht.treeParent_eq_iff hxr).mp hfx)).resolve_right hxu₁)
    · rintro (rfl | rfl)
      · exact ⟨hu₀_ne.symm, by simp⟩
      · exact ⟨huc.ne.symm, by simp [huc.ne_root, hu_ne_u₁, par_of ht huc]⟩
  have hch_up : ch hT' u₀ u_p = {u₁, u_p'} := Set.ext fun x ↦ by
    rw [hch_f u_p]; simp only [Set.mem_ofPred_eq, mem2]
    refine ⟨fun ⟨hx, hfx⟩ ↦ ?_, ?_⟩
    · split_ifs at hfx with hxr hxu₁
      · exact (hup_c.ne hfx.symm).elim
      · exact Or.inl hxu₁
      · exact Or.inr ((mem2.mp (hup_ch ▸ (ht.treeParent_eq_iff hxr).mp hfx)).resolve_left hx)
    · rintro (rfl | hxp')
      · exact ⟨hu₁c.ne.symm, by simp [hu₁c.ne_root]; rfl⟩
      · rw [hxp']; have h1 : u_p' ≠ u₁ := fun h ↦ hup_c.ne ((h ▸ hup'_c).unique_parent hu₁c)
        exact ⟨hu₀_ne_p'.symm, by simp [hup'_c.ne_root, h1, par_of ht hup'_c]⟩
  have hch_other : ∀ y : V, y ≠ u₀ → y ≠ u_p → ch hT' u₀ y = ch ht r y := fun y hy₀ hyp ↦
    Set.ext fun x ↦ by
      rw [hch_f y, Set.mem_ofPred_eq, IsTree.mem_children_iff]
      refine ⟨fun ⟨_, hfx⟩ ↦ ?_, fun hxy ↦ ?_⟩
      · dsimp only at hfx; split_ifs at hfx with hxr hxu₁
        exacts [(hy₀ hfx.symm).elim, (hyp hfx.symm).elim, (ht.treeParent_eq_iff hxr).mp hfx]
      · refine ⟨fun h ↦ hyp ((par_of ht (h ▸ hxy)).symm.trans (par_of ht hup_c)), ?_⟩
        have hxu₁ : x ≠ u₁ := fun h ↦ hy₀ ((par_of ht (h ▸ hxy)).symm.trans (par_of ht hu₁c))
        simp [hxy.ne_root, hxu₁, par_of ht hxy]
  have hP' : IsProperBinaryTree _ u₀ := isProperBinaryTree_iff.mpr ⟨hT', fun y ↦ by
    rcases eq_or_ne y u₀ with rfl | hy₀
    · rw [hch_u₀]; exact Or.inr ⟨Set.toFinite _, Set.ncard_pair huc.ne_root.symm⟩
    · rcases eq_or_ne y u_p with rfl | hyp
      · rw [hch_up]; exact Or.inr ⟨Set.toFinite _,
          Set.ncard_pair fun h ↦ hup_c.ne (hu₁c.unique_parent (h ▸ hup'_c)).symm⟩
      · rw [hch_other y hy₀ hyp]; exact hT.isRootedFullKaryTree.2 y⟩
  have hleaves : rootedLeaves hP'.isTree u₀ = rootedLeaves ht r := Finset.ext fun y ↦ by
    simp only [mem_rootedLeaves_iff, isRootedLeaf_iff]
    rcases eq_or_ne y u₀ with rfl | hy₀
    · exact ⟨fun h ↦ (h r (hT'.mem_children_iff.mp (hch_u₀ ▸ Set.mem_insert r {u}))).elim,
        fun h ↦ (h u huc).elim⟩
    · rcases eq_or_ne y u_p with rfl | hyp
      · exact ⟨fun h ↦ (h u₁ (hT'.mem_children_iff.mp (hch_up ▸ Set.mem_insert u₁ {u_p'}))).elim,
          fun h ↦ (h u₀ hup_c).elim⟩
      · simp only [← isRootedLeaf_iff, isRootedLeaf_def, hch_other y hy₀ hyp]
  have hm_u₁ := lt_protectionNumber_sibling_of_min_sat hT hu hu₀_ch hmin
  have hm_r := lt_protectionNumber_root_of_min_sat hT hu₀_ne huc hmin
  have hrk_u₀ : rk ht r u₀ = 1 + rk ht r u := by
    rw [protectionNumber_eq_one_add_min ht hu₀_ch]; omega
  have hrk_le : ∀ v : V, rk ht r v ≤ rk hP'.isTree u₀ v :=
    le_protectionNumber_of_step_le hP'.isTree u₀ (rk ht r) (fun x hx ↦ by
        rwa [protectionNumber_eq_zero_iff, ← mem_rootedLeaves_iff, ← hleaves,
          mem_rootedLeaves_iff])
      fun x _ c hc ↦ by
        change c ∈ ch hT' u₀ x at hc
        rcases eq_or_ne x u₀ with rfl | hx₀
        · rw [hch_u₀] at hc; rcases mem2.mp hc with rfl | rfl
          exacts [by omega, rk_child_le ht huc]
        · rcases eq_or_ne x u_p with rfl | hxp
          · rw [hch_up] at hc; rcases mem2.mp hc with rfl | rfl
            exacts [by have := rk_child_le ht hup_c; omega, rk_child_le ht hup'_c]
          · rw [hch_other x hx₀ hxp] at hc; exact rk_child_le ht hc
  have hu_sat := (sat_iff hT).mp hu
  have hpres : ∀ z ∈ satV hT, IsCompleteBinarySubtree hP' z ∧
      rk hP'.isTree u₀ z = rk ht r z ∧ ldesc hP'.isTree u₀ z = ldesc ht r z := fun z hz ↦ by
    have hzs := (sat_iff hT).mp ((msat_iff hT).mp hz)
    obtain ⟨hrk_z, hld_z⟩ := sector_eq_of_children_eq hT hP'.isTree fun x hx ↦ hch_other x
      (fun h ↦ hu_sat.2 z (atrans ht (h ▸ hx) huc.isAncestor)
        (fun hzu ↦ ht.notMem_sector_of_isChild huc (hzu ▸ h ▸ hx)) hzs.1)
      (fun h ↦ hu_sat.2 z (atrans ht (h ▸ hx) (atrans ht hup_c.isAncestor huc.isAncestor))
        (fun hzu ↦ ht.notMem_sector_of_isChild huc
          (atrans ht (hzu ▸ h ▸ hx) hup_c.isAncestor)) hzs.1)
    exact ⟨(comp_iff hP').mpr (hrk_z ▸ hld_z ▸ (comp_iff hT).mp hzs.1), hrk_z, hld_z⟩
  have hsat_eq := satVertices_eq_of_pres_and_nodup hT hP' hnd hleaves hpres
  have hu_mem := (msat_iff hT).mpr hu
  have hpart_eq : partitionVector hP' = partitionVector hT := by
    rw [partitionVector_def, partitionVector_def, hsat_eq]
    exact congrArg _ (Multiset.map_congr rfl fun z hz ↦ (hpres z (Finset.mem_coe.mp hz)).2.1)
  refine ⟨hP', by rw [numRootedLeaves_def, numRootedLeaves_def, hleaves],
    by rw [security_def, security_def]; exact Finset.sum_le_sum fun v _ ↦ hrk_le v, hpart_eq,
    huc.ne_root, hch_u₀, hsat_eq ▸ hu_mem, (hpres u hu_mem).2.1, fun z hz hzu ↦ ?_⟩
  rw [hsat_eq] at hz; rw [(hpres u hu_mem).2.1, (hpres z hz).2.1]; exact hmin z hz hzu

/-- When `partitionVector hT = M ++ [m]` (`M ≠ []`, strictly decreasing), a switching-free
above-root rewiring produces `(T', r')` on `V` with the same rooted leaf count, weakly larger
security, the same partition vector, and the minimum-rank saturated vertex `u` as a child of
root `r'`. -/
theorem moveMinSaturatedToRoot {V : Type*} [Fintype V] {T : SimpleGraph V} {r : V}
    (hT : IsProperBinaryTree T r) {M : List ℕ} (hM : M ≠ []) {m : ℕ}
    (hdec : (M ++ [m]).Pairwise (· > ·)) (hpart : partitionVector hT = M ++ [m]) :
    ∃ (T' : SimpleGraph V) (r' u u₁ : V) (hT' : IsProperBinaryTree T' r'),
      numRootedLeaves hT'.isTree r' = numRootedLeaves hT.isTree r ∧
      security hT.isTree r ≤ security hT'.isTree r' ∧
      partitionVector hT' = M ++ [m] ∧
      u ≠ u₁ ∧ hT'.isTree.children r' r' = {u₁, u} ∧
      u ∈ saturatedVertices hT' ∧ protectionNumber hT'.isTree r' u = m ∧
      (∀ z ∈ saturatedVertices hT', z ≠ u → m < protectionNumber hT'.isTree r' z) := by
  classical
  have hnd : (partitionVector hT).Nodup := hpart ▸ (hdec.imp ne_of_gt)
  have hm_mem : m ∈ partitionVector hT := by rw [hpart]; simp
  rw [partitionVector_def, Multiset.mem_sort, Multiset.mem_map] at hm_mem
  obtain ⟨u, hu_mem_val, hu_rk⟩ := hm_mem
  have hu_mem : u ∈ satV hT := Finset.mem_coe.mp hu_mem_val
  have hu_sat := (msat_iff hT).mp hu_mem
  have hmin : ∀ z ∈ satV hT, z ≠ u → rk hT.isTree r u < rk hT.isTree r z := fun z hz hzu ↦ by
    have hz_mem : rk hT.isTree r z ∈ partitionVector hT := by
      rw [partitionVector_def, Multiset.mem_sort]
      exact Multiset.mem_map.mpr ⟨z, Finset.mem_coe.mpr hz, rfl⟩
    rw [hpart, List.mem_append, List.mem_singleton] at hz_mem
    rcases hz_mem with hzM | hzm
    · exact hu_rk ▸ (List.pairwise_append.mp hdec).2.2 _ hzM m (by simp)
    · exact absurd (rk_injOn_sat hT hnd hz hu_mem (hzm.trans hu_rk.symm)) hzu
  have hcard : 1 < (satV hT).card := by
    have := List.length_pos_of_ne_nil hM; rw [← length_partitionVector hT, hpart]; simp; omega
  obtain ⟨w, hw_mem, hwu⟩ := Finset.exists_mem_ne hcard u
  obtain ⟨u₀, u₁, hu_ne_u₁, hu₀_ch⟩ := exists_parent_and_sibling_of_ne_root hT
    (ne_root_of_isSaturatedVertex_ne hT hu_sat ((msat_iff hT).mp hw_mem) hwu.symm)
  by_cases hu₀_r : u₀ = r
  · exact ⟨T, r, u, u₁, hT, rfl, le_rfl, hpart, hu_ne_u₁, Set.pair_comm u u₁ ▸ hu₀_r ▸ hu₀_ch,
      hu_mem, hu_rk, fun z hz hzu ↦ hu_rk ▸ hmin z hz hzu⟩
  · obtain ⟨hT', hl', hs', hp', hu_ne_r', hch', hu', hrk', hmin'⟩ :=
      insertAboveRoot_step hT hu_sat hu₀_r hu₀_ch hnd hmin
    exact ⟨_, u₀, u, r, hT', hl', hs', hpart ▸ hp', hu_ne_r', hch', hu', hrk'.trans hu_rk,
      fun z hz hzu ↦ by have := hmin' z hz hzu; omega⟩

private theorem partitionVector_induce_sibling {V : Type*} [Fintype V]
    {T : SimpleGraph V} {r u u₁ : V} (hT : IsProperBinaryTree T r)
    [Fintype (sec hT.isTree r u₁)] {M : List ℕ} {m : ℕ}
    (hdec : (M ++ [m]).Pairwise (· > ·)) (hpart : partitionVector hT = M ++ [m])
    (hne : u ≠ u₁) (hch : ch hT.isTree r r = {u₁, u})
    (hu_mem : u ∈ satV hT) (hu_rk : rk hT.isTree r u = m) :
    partitionVector (isProperBinaryTree_induce_sector hT u₁) = M := by
  classical
  let ht := hT.isTree; let S₁ := sec ht r u₁
  let hT' := isProperBinaryTree_induce_sector hT u₁; let u₁' : S₁ := ⟨u₁, ht.self_mem_sector r u₁⟩
  have hu₁c : ht.IsChild r r u₁ := by rw [← IsTree.mem_children_iff, hch]; simp
  have huc : ht.IsChild r r u := by rw [← IsTree.mem_children_iff, hch]; simp
  have hu_sat := (sat_iff hT).mp ((msat_iff hT).mp hu_mem)
  have hcomp_iff : ∀ x : S₁, IsCompleteBinarySubtree hT' x ↔ IsCompleteBinarySubtree hT x.1 :=
    fun x ↦ by
      rw [isCompleteBinarySubtree_iff, isCompleteBinarySubtree_iff]
      refine ⟨fun hx y hy ↦ ?_, fun hx y hy ↦ ?_⟩
      · obtain ⟨hy_sec, hy_leaf⟩ := (mld_iff ht).mp hy
        have hres := hx ⟨y, atrans ht x.2 hy_sec⟩ (by rw [mld_iff, IsTree.mem_sector_iff,
          isAncestor_induce_sector_iff, isRootedLeaf_induce_sector_iff]; exact ⟨hy_sec, hy_leaf⟩)
        rwa [dist_induce_sector, protectionNumber_induce_sector] at hres
      · rw [mld_iff, IsTree.mem_sector_iff, isAncestor_induce_sector_iff,
          isRootedLeaf_induce_sector_iff] at hy
        rw [dist_induce_sector, protectionNumber_induce_sector]
        exact hx y.1 ((mld_iff ht).mpr hy)
  have hsat_iff : ∀ x : S₁, x ∈ satV hT' ↔ x.1 ∈ satV hT := fun x ↦ by
    rw [msat_iff, msat_iff, sat_iff, sat_iff, hcomp_iff x]
    refine and_congr_right fun _ ↦ ⟨fun h w hwx hwne hcomp ↦ ?_, fun h y hyx hyne hcomp ↦ ?_⟩
    · rcases isAncestor_or_isAncestor_of_isAncestor ht x.2 hwx with hu₁w | hwu₁
      · exact h ⟨w, hu₁w⟩ ((isAncestor_induce_sector_iff ht).mpr hwx)
          (fun heq ↦ hwne (congrArg Subtype.val heq)) ((hcomp_iff ⟨w, hu₁w⟩).mpr hcomp)
      · have hne_wu₁ : w ≠ u₁ := fun heq ↦ h ⟨u₁, ht.self_mem_sector r u₁⟩
          ((isAncestor_induce_sector_iff ht).mpr (heq ▸ hwx))
          (fun h' ↦ hwne (heq.trans (congrArg Subtype.val h')))
          ((hcomp_iff ⟨u₁, ht.self_mem_sector r u₁⟩).mpr (heq ▸ hcomp))
        have hwr : w = r := by
          have := (ht.isAncestor_iff_eq_or_isAncestor_treeParent hu₁c.ne_root).mp hwu₁
          rw [par_of ht hu₁c] at this; exact ht.isAncestor_root_iff.mp (this.resolve_left hne_wu₁)
        exact hu_sat.2 r (ht.isAncestor_root r u) huc.ne_root.symm (hwr ▸ hcomp)
    · exact h y.1 ((isAncestor_induce_sector_iff ht).mp hyx) (fun h ↦ hyne (Subtype.ext h))
        ((hcomp_iff y).mp hcomp)
  have hmem_S₁ : ∀ z ∈ satV hT, z ∈ S₁ ↔ z ≠ u := fun z hz ↦ by
    have hzs := (sat_iff hT).mp ((msat_iff hT).mp hz)
    refine ⟨fun hzS hzu ↦ Set.disjoint_left.mp
        (ht.disjoint_sector_of_isChild_ne hu₁c huc hne.symm) hzS (hzu ▸ ht.self_mem_sector r u),
      fun hzu ↦ ?_⟩
    have hzr : z ≠ r := fun h ↦ hu_sat.2 r (ht.isAncestor_root r u) huc.ne_root.symm (h ▸ hzs.1)
    obtain ⟨c, ⟨hrc, hcz⟩, -⟩ := (ht.mem_sector_ne_iff_existsUnique_child (o := r) (u := r)
      (v := z)).mp ⟨ht.isAncestor_root r z, hzr⟩
    rcases mem2.mp (hch ▸ hrc : c ∈ ({u₁, u} : Set V)) with hcu₁ | hcu
    · rw [hcu₁] at hcz; exact hcz
    · exact (hzs.2 u (hcu ▸ hcz) hzu.symm hu_sat.1).elim
  have hfin : (satV hT').map ⟨Subtype.val, Subtype.val_injective⟩ = (satV hT).erase u := by
    ext z
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_erase, Subtype.exists]
    refine ⟨fun ⟨w, hw, hs, heq⟩ ↦ heq ▸ ⟨(hmem_S₁ w ((hsat_iff ⟨w, hw⟩).mp hs)).mp hw,
        (hsat_iff ⟨w, hw⟩).mp hs⟩, fun ⟨hzu, hzs⟩ ↦ ⟨z, (hmem_S₁ z hzs).mpr hzu,
        (hsat_iff ⟨z, (hmem_S₁ z hzs).mpr hzu⟩).mpr hzs, rfl⟩⟩
  have hcoe_eq : (↑(partitionVector hT') : Multiset ℕ) = (↑M : Multiset ℕ) := by
    have hms_eq : (satV hT').val.map (rk hT'.isTree u₁') =
        ((satV hT).erase u).val.map (rk ht r) := by
      rw [Multiset.map_congr rfl fun x _ ↦ protectionNumber_induce_sector ht r u₁ x,
        ← hfin, Finset.map_val, Multiset.map_map]; rfl
    have h1 : (↑(M ++ [m]) : Multiset ℕ) = m ::ₘ (↑(partitionVector hT') : Multiset ℕ) := by
      rw [← hpart, partitionVector_def, Multiset.sort_eq, show (satV hT).val =
          u ::ₘ ((satV hT).erase u).val by
        rw [Finset.erase_val, Multiset.cons_erase (Finset.mem_coe.mpr hu_mem)],
        Multiset.map_cons, hu_rk, ← hms_eq, partitionVector_def, Multiset.sort_eq]
    exact (Multiset.cons_inj_right m).mp
      (h1.symm.trans (Multiset.coe_eq_coe.mpr (List.perm_append_singleton m M)))
  exact (Multiset.coe_eq_coe.mp hcoe_eq).eq_of_pairwise' (partitionVector_pairwise_ge hT')
    (((List.pairwise_append.mp hdec).1).imp fun h ↦ le_of_lt h)

/-- Any finite proper binary tree whose partition vector is a strictly decreasing list `L ≠ []`
has security at most `security (binaryPowerTree L)`. -/
theorem security_le_security_binaryPowerTree_of_partition {V : Type*} [Fintype V]
    {T : SimpleGraph V} {r : V} (hT : IsProperBinaryTree T r)
    {L : List ℕ} (hL : L ≠ []) (hdec : L.Pairwise (· > ·))
    (hpart : partitionVector hT = L) :
    security hT.isTree r ≤
      security (isProperBinaryTree_binaryPowerTree hL).isTree (binaryPowerTreeRoot L hL) := by
  classical
  revert hL hdec hpart
  induction L using List.reverseRecOn generalizing V T r with
  | nil => intro hL; exact (hL rfl).elim
  | append_singleton M m ih =>
    intro hL' hdec' hpart'
    rcases eq_or_ne M [] with rfl | hM
    · simp only [List.nil_append] at hpart' ⊢
      obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp
        (by rw [← length_partitionVector hT, hpart']; rfl)
      have hvr : v = r := by_contra fun hne ↦ by
        have hnr : ¬IsRootedLeaf hT.isTree r r := fun hl ↦ hne (Finset.mem_singleton.mp
          (hv_eq ▸ (msat_iff hT).mpr ((sat_iff hT).mpr
            ⟨isCompleteBinarySubtree_of_isRootedLeaf hT hl,
              fun w hwr hwn ↦ (hwn (hT.isTree.isAncestor_root_iff.mp hwr)).elim⟩))).symm
        obtain ⟨c₁, c₂, hcne, hch⟩ := exists_children_pair_of_not_isRootedLeaf hT hnr
        have hc₁ : hT.isTree.IsChild r r c₁ := by rw [← IsTree.mem_children_iff, hch]; simp
        have hc₂ : hT.isTree.IsChild r r c₂ := by rw [← IsTree.mem_children_iff, hch]; simp
        have hin : ∀ {c}, hT.isTree.IsChild r r c → v ∈ sec hT.isTree r c := fun {c} hc ↦ by
          obtain ⟨l, hl_sec, hl_leaf⟩ := exists_isRootedLeaf_descendant hT.isTree r c
          obtain ⟨s, ⟨hs_sat, hs_anc⟩, -⟩ :=
            existsUnique_saturated_ancestor_of_isRootedLeaf hT hl_leaf
          have hsv : s = v := Finset.mem_singleton.mp (hv_eq ▸ (msat_iff hT).mpr hs_sat)
          refine (isAncestor_or_isAncestor_of_isAncestor hT.isTree hl_sec (hsv ▸ hs_anc)).elim
            id fun hvc ↦ ?_
          have := (hT.isTree.isAncestor_iff_eq_or_isAncestor_treeParent hc.ne_root).mp hvc
          rw [par_of hT.isTree hc] at this
          exact this.elim (· ▸ hT.isTree.self_mem_sector r v)
            fun hvr ↦ (hne (hT.isTree.isAncestor_root_iff.mp hvr)).elim
        exact Set.disjoint_left.mp (hT.isTree.disjoint_sector_of_isChild_ne hc₁ hc₂ hcne)
          (hin hc₁) (hin hc₂)
      have hr_mem : r ∈ satV hT := by rw [hv_eq, Finset.mem_singleton]; exact hvr.symm
      have hr_rk : rk hT.isTree r r = m := by
        have hsum := sum_pow_protectionNumber_saturatedVertices hT
        rw [hv_eq, Finset.sum_singleton, hvr, ← sum_two_pow_partitionVector hT, hpart'] at hsum
        exact Nat.pow_right_injective Nat.one_lt_two (by simpa using hsum)
      obtain ⟨e, he⟩ := (isCompleteBinarySubtree_iff_exists_iso hT).mp
        ((sat_iff hT).mp ((msat_iff hT).mp hr_mem)).1
      let eUniv : T ≃g T.induce (sec hT.isTree r r) := ⟨⟨fun x ↦ ⟨x,
        hT.isTree.isAncestor_root r x⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
      have h1 : security (isTree_perfectBinaryTree (rk hT.isTree r r)) .root =
          security hT.isTree r := he ▸ iso_security_eq (eUniv.trans e) hT.isTree r
      rw [hr_rk] at h1
      rw [← h1, ← iso_security_eq (binaryPowerTreeSingletonIso m),
        binaryPowerTreeSingletonIso_root]
    · obtain ⟨T₁, r₁, u, u₁, hT₁, _, hsec₁, hpart₁, hne_uu₁, hch₁, hu₁_mem, hu₁_rk, hmin₁⟩ :=
        moveMinSaturatedToRoot hT hM hdec' hpart'
      have hM_dec : M.Pairwise (· > ·) := (List.pairwise_append.mp hdec').1
      have hlt_u₁ : m < rk hT₁.isTree r₁ u₁ := hu₁_rk ▸
        lt_protectionNumber_sibling_of_min_sat hT₁ ((msat_iff hT₁).mp hu₁_mem)
          (Set.pair_comm u₁ u ▸ hch₁) (fun z hz hzu ↦ hu₁_rk ▸ hmin₁ z hz hzu)
      have hnr₁ : ¬IsRootedLeaf hT₁.isTree r₁ r₁ := fun hl ↦ by
        simpa using Set.ext_iff.mp (hch₁.symm.trans ((isRootedLeaf_def _ _ _).mp hl)) u
      obtain ⟨c₁, c₂, hcne, hc_ch, e₀, he₀⟩ := exists_iso_graftRoot hT₁ hnr₁
      let S₁ := sec hT₁.isTree r₁ u₁; let S₂ := sec hT₁.isTree r₁ u
      let u₁' : S₁ := ⟨u₁, hT₁.isTree.self_mem_sector r₁ u₁⟩
      let u' : S₂ := ⟨u, hT₁.isTree.self_mem_sector r₁ u⟩
      obtain ⟨e₁, he₁⟩ : ∃ e : T₁ ≃g graftRoot (T₁.induce S₁) (T₁.induce S₂) u₁' u',
          e r₁ = none := by
        rcases mem2.mp (hch₁ ▸ hc_ch.symm ▸ Set.mem_insert c₁ {c₂}) with rfl | rfl <;>
          rcases mem2.mp (hch₁ ▸ hc_ch.symm ▸ Set.mem_insert_of_mem c₁ rfl) with h2 | h2
        exacts [(hcne h2.symm).elim, by subst h2; exact ⟨e₀, he₀⟩,
          by subst h2; exact ⟨e₀.trans (graftRootSymmIso _ _ _ _), by simp [he₀]⟩,
          (hcne h2.symm).elim]
      let hTS₁ := isProperBinaryTree_induce_sector hT₁ u₁
      let hTS₂ := isProperBinaryTree_induce_sector hT₁ u
      have hih := ih hTS₁ hM hM_dec
        (partitionVector_induce_sibling hT₁ hdec' hpart₁ hne_uu₁ hch₁ hu₁_mem hu₁_rk)
      obtain ⟨eu, heu⟩ := (isCompleteBinarySubtree_iff_exists_iso hT₁).mp
        ((sat_iff hT₁).mp ((msat_iff hT₁).mp hu₁_mem)).1
      have hsec_S₂ : security (isTree_perfectBinaryTree (rk hT₁.isTree r₁ u)) .root =
          security hTS₂.isTree u' := heu ▸ iso_security_eq eu hTS₂.isTree u'
      rw [hu₁_rk] at hsec_S₂
      let hTM := (isProperBinaryTree_binaryPowerTree hM).isTree
      have hrk_TM : m < rk hTM (binaryPowerTreeRoot M hM) (binaryPowerTreeRoot M hM) := by
        let rIdx : Fin M.length :=
          ⟨M.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hM) Nat.one_pos⟩
        have hlt := (List.pairwise_append.mp hdec').2.2
          (M.get rIdx) (List.get_mem _ _) m (by simp)
        have hroot_eq : rk hTM (binaryPowerTreeRoot M hM) (binaryPowerTreeRoot M hM) =
            rk hTM (binaryPowerTreeRoot M hM) (spineVertex M rIdx) :=
          congrArg _ (binaryPowerTreeRoot_def M hM)
        rw [hroot_eq, protectionNumber_binaryPowerTree_spineVertex hM hM_dec]; split_ifs <;> omega
      rw [← iso_security_eq e₁ hT₁.isTree r₁, he₁,
        security_graftRoot hTS₁.isTree hTS₂.isTree u₁' u',
        protectionNumber_induce_sector hT₁.isTree r₁ u₁ u₁',
        protectionNumber_induce_sector hT₁.isTree r₁ u u', hu₁_rk, ← hsec_S₂] at hsec₁
      rw [← iso_security_eq (binaryPowerTreeAppendSingletonIso M hM m),
        binaryPowerTreeAppendSingletonIso_root,
        security_graftRoot hTM (isTree_perfectBinaryTree m),
        protectionNumber_perfectBinaryTree, PerfectBinaryTreeVertex.depth_root]
      have hih' : security hTS₁.isTree u₁' ≤ security hTM (binaryPowerTreeRoot M hM) := hih; omega

/-! ### 3. Theorem 4 (`theo:tl`), `F(ℓ)` Optimality, and Theorem 10 (`theo:count`) -/

/-- Optimality of `binaryPowerTree L` when `IsBinaryPowerRep L ℓ`. -/
theorem security_le_security_binaryPowerTree {V : Type*} [Fintype V]
    {T : SimpleGraph V} {r : V} (hT : IsProperBinaryTree T r)
    {ℓ : ℕ} {L : List ℕ} (hrep : IsBinaryPowerRep L ℓ) (hL : L ≠ [])
    (hleaves : numRootedLeaves hT.isTree r = ℓ) :
    security hT.isTree r ≤
      security (isProperBinaryTree_binaryPowerTree hL).isTree (binaryPowerTreeRoot L hL) := by
  obtain ⟨T₁, r₁, hT₁, hl₁, hs₁, hp₁⟩ := exists_partitionVector_eq_binaryPowerRep hT
  exact hs₁.trans (security_le_security_binaryPowerTree_of_partition hT₁ hL
    (isBinaryPowerRep_iff.mp hrep).1
    (by rw [hp₁, hleaves, eq_binaryPowerRep_of_isBinaryPowerRep hrep]))

/-- Optimality of `binaryPowerTree (binaryPowerRep (numRootedLeaves hT.isTree r))`. -/
theorem security_le_security_binaryPowerTree_binaryPowerRep {V : Type*} [Fintype V]
    {T : SimpleGraph V} {r : V} (hT : IsProperBinaryTree T r) :
    security hT.isTree r ≤
      security (isProperBinaryTree_binaryPowerTree
        (binaryPowerRep_ne_nil_iff.mpr (one_le_numRootedLeaves hT.isTree r))).isTree
        (binaryPowerTreeRoot (binaryPowerRep (numRootedLeaves hT.isTree r))
          (binaryPowerRep_ne_nil_iff.mpr (one_le_numRootedLeaves hT.isTree r))) :=
  security_le_security_binaryPowerTree hT (isBinaryPowerRep_binaryPowerRep _)
    (binaryPowerRep_ne_nil_iff.mpr (one_le_numRootedLeaves hT.isTree r)) rfl

/-- Optimality of the almost-complete proper binary tree `F(ℓ)`. -/
theorem security_le_security_almostCompleteBinaryTree {V : Type*} [Fintype V]
    {T : SimpleGraph V} {r : V} (hT : IsProperBinaryTree T r)
    {ℓ : ℕ} (hleaves : numRootedLeaves hT.isTree r = ℓ) :
    security hT.isTree r ≤
      security (isProperBinaryTree_almostCompleteBinaryTree
        (hleaves ▸ one_le_numRootedLeaves hT.isTree r)).isTree (almostCompleteRoot ℓ) := by
  have hne := binaryPowerRep_ne_nil_iff.mpr (hleaves ▸ one_le_numRootedLeaves hT.isTree r)
  rw [security_almostCompleteBinaryTree_eq_of_isBinaryPowerRep hne
    (isBinaryPowerRep_binaryPowerRep ℓ)]
  exact security_le_security_binaryPowerTree hT (isBinaryPowerRep_binaryPowerRep ℓ) hne hleaves

/-- Upper bound `2 * (ℓ - Nat.log 2 ℓ - 1) + numBinaryZeros ℓ` for `ℓ` rooted leaves. -/
theorem security_le_two_mul_sub_log_add_numBinaryZeros {V : Type*} [Fintype V]
    {T : SimpleGraph V} {r : V} (hT : IsProperBinaryTree T r)
    {ℓ : ℕ} (hleaves : numRootedLeaves hT.isTree r = ℓ) :
    security hT.isTree r ≤ 2 * (ℓ - Nat.log 2 ℓ - 1) + numBinaryZeros ℓ :=
  (security_le_security_almostCompleteBinaryTree hT hleaves).trans_eq
    (security_almostCompleteBinaryTree (hleaves ▸ one_le_numRootedLeaves hT.isTree r))

/-- Maximum security on `Fin (2 * ℓ - 1)` for `1 ≤ ℓ` (hence `3 ≤ ℓ`). -/
theorem isGreatest_security_properBinaryTree {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    IsGreatest { s : ℕ | ∃ (T : SimpleGraph (Fin (2 * ℓ - 1))) (r : Fin (2 * ℓ - 1))
      (hT : IsProperBinaryTree T r), numRootedLeaves hT.isTree r = ℓ ∧ security hT.isTree r = s }
      (2 * (ℓ - Nat.log 2 ℓ - 1) + numBinaryZeros ℓ) := by
  refine ⟨?_, fun s ⟨T, r, hT, hl, hs⟩ ↦
      hs ▸ security_le_two_mul_sub_log_add_numBinaryZeros hT hl⟩
  let hF := isProperBinaryTree_almostCompleteBinaryTree hℓ
  let eqv := Fintype.equivFinOfCardEq (by
    rw [card_eq_two_mul_numRootedLeaves_sub_one hF, numRootedLeaves_almostCompleteBinaryTree hℓ]
    : Fintype.card (AlmostCompleteVertex ℓ) = 2 * ℓ - 1)
  let e := Iso.map eqv (almostCompleteBinaryTree ℓ)
  refine ⟨_, e (almostCompleteRoot ℓ), (iso_isProperBinaryTree_iff e).mp hF,
    by rw [← iso_numRootedLeaves_eq e hF.isTree (almostCompleteRoot ℓ),
      numRootedLeaves_almostCompleteBinaryTree hℓ],
    by rw [iso_security_eq e hF.isTree (almostCompleteRoot ℓ),
      security_almostCompleteBinaryTree hℓ]⟩

/-- Closed-form `sSup` of security on `Fin (2 * ℓ - 1)` for `1 ≤ ℓ` (hence `3 ≤ ℓ`). -/
theorem sSup_security_properBinaryTree_eq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    sSup { s : ℕ | ∃ (T : SimpleGraph (Fin (2 * ℓ - 1))) (r : Fin (2 * ℓ - 1))
      (hT : IsProperBinaryTree T r), numRootedLeaves hT.isTree r = ℓ ∧
        security hT.isTree r = s } = 2 * (ℓ - Nat.log 2 ℓ - 1) + numBinaryZeros ℓ :=
  (isGreatest_security_properBinaryTree hℓ).csSup_eq

end Papers.arxiv_2411_19188
