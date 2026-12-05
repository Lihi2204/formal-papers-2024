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

public import Papers.arxiv_2411_19188.BinaryPowerTree

/-!
# Disjoint Subtree Swaps and Security-Preserving Switching Lemmas

Subtree-swap (`swapSubtrees`, `numRootedLeaves_swapSubtrees`, `switching_incomparable_parents`,
`switching_ancestor_le_sibling`, `switching_ancestor_gt_sibling_parent_le`) and path-insertion
(`switching_ancestor_internal_insert`, `switching_ancestor_above_root_insert`,
`exists_switching_step_of_saturated_eq_rank`) surgeries for Alochukwu et al. (`arXiv:2411.19188`,
Section 2.2 `lem:sw1`–`lem:sw4`), under standard Lean axioms. Errata: None.
-/

public section
namespace Papers.arxiv_2411_19188
open SimpleGraph
local notation "PBT" => IsProperBinaryTree
local notation "rk" => protectionNumber
local notation "sat" => IsSaturatedVertex
local notation "satV" => saturatedVertices
local notation "nLeaves" => numRootedLeaves
local notation "sec" => IsTree.sector
local notation "anc" => IsTree.IsAncestor
local notation "ch" => IsTree.children
local notation "par" => IsTree.treeParent
local notation "comp" => IsCompleteBinarySubtree
local notation "sat_iff" => isSaturatedVertex_iff
local notation "msat_iff" => mem_saturatedVertices_iff
local notation "ldesc" => leafDescendants
local notation "disj_sat" => disjoint_sector_of_isSaturatedVertex_ne
local notation "exU_sat" => existsUnique_saturated_ancestor_of_isRootedLeaf
local notation "mld_iff" => mem_leafDescendants_iff
local notation "mrl_iff" => mem_rootedLeaves_iff
local notation "comp_iff" => isCompleteBinarySubtree_iff_card_leafDescendants_eq
local notation "par_of" => IsTree.isAncestor_treeParent_of_isChild
local notation "atrans" => IsTree.isAncestor_trans
local notation "ssec" => IsTree.self_mem_sector
local notation "nsec" => IsTree.notMem_sector_of_isChild
local notation "ulen" => IsTree.uniquePath_length_eq_dist
local notation "mch_iff" => IsTree.mem_children_iff
local notation "rk_min" => protectionNumber_eq_one_add_min
local notation "dsum" => IsTree.isAncestor_iff_dist_add_dist_eq
local notation "SG" => SimpleGraph
local notation "rew" => rewireEdges
local notation "rl_def" => isRootedLeaf_def
section PrivateToolkit
variable {V : Type*}
private lemma ndist (G : SG V) (r : V) {a b : V} (h : G.dist r a ≠ G.dist r b) : a ≠ b :=
  fun e ↦ h (congrArg (G.dist r) e)
private lemma pne (a b : V) : ({a, b} : Set V) ≠ ∅ := fun h ↦ Set.notMem_empty a (h ▸ by simp)
private lemma cdist {T : SG V} {hT : T.IsTree} {r p c : V} (h : hT.IsChild r p c) :
    T.dist r c = T.dist r p + 1 := by
  have := h.vertexLength_eq; rwa [vertexLength_def, vertexLength_def] at this
private lemma pch {T : SG V} {hT : T.IsTree} {r p c₁ c₂ : V} (h : ch hT r p = {c₁, c₂}) :
    hT.IsChild r p c₁ ∧ hT.IsChild r p c₂ :=
  ⟨by rw [← mch_iff, h]; simp, by rw [← mch_iff, h]; simp⟩
private lemma rstep {f : V → V} (a : V) {b c : V} (hab : f a = b) (hbc : ∃ k, f^[k] b = c) :
    ∃ k, f^[k] a = c := let ⟨k, hk⟩ := hbc; ⟨k + 1, by rw [Function.iterate_succ_apply, hab, hk]⟩
private lemma rtrans {f : V → V} {a b c : V} (h1 : ∃ k, f^[k] a = b) (h2 : ∃ k, f^[k] b = c) :
    ∃ k, f^[k] a = c :=
  let ⟨k₁, h⟩ := h1; let ⟨k₂, j⟩ := h2; ⟨k₂ + k₁, by rw [Function.iterate_add_apply, h, j]⟩
private lemma inj2 {f : V → V} {a b : V} (h : f a ≠ f b) : Set.InjOn f {a, b} := by
  rintro x (rfl | rfl) y (rfl | rfl) e <;> first | rfl | exact (h e).elim | exact (h e.symm).elim
private lemma inj3 {f : V → V} {a b c : V} (h1 : f a ≠ f b) (h2 : f a ≠ f c) (h3 : f b ≠ f c) :
    Set.InjOn f {a, b, c} := by rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) e <;> simp_all
private lemma mem2 {a b x : V} : x ∈ ({a, b} : Set V) ↔ x = a ∨ x = b :=
  Set.mem_insert_iff.trans (or_congr_right Set.mem_singleton_iff)
private lemma mem3 {a b c x : V} : x ∈ ({a, b, c} : Set V) ↔ x = a ∨ x = b ∨ x = c :=
  Set.mem_insert_iff.trans (or_congr_right mem2)
private lemma nmem2 {a b x : V} : x ∉ ({a, b} : Set V) → x ≠ a ∧ x ≠ b :=
  fun h ↦ not_or.mp (mt mem2.mpr h)
private lemma nmem3 {a b c x : V} : x ∉ ({a, b, c} : Set V) → x ≠ a ∧ x ≠ b ∧ x ≠ c :=
  fun h ↦ let ⟨h1, h23⟩ := not_or.mp (mt mem3.mpr h); ⟨h1, not_or.mp h23⟩
private lemma dabs {A B : Set V} (h : Disjoint A B) {x : V} (ha : x ∈ A) (hb : x ∈ B) : False :=
  Set.disjoint_left.mp h ha hb
private lemma icc {a b x : ℕ} : x ∈ Finset.Icc a b ↔ a ≤ x ∧ x ≤ b := Finset.mem_Icc
private lemma mEr [DecidableEq V] {s : Finset V} {a x : V} :
    x ∈ s.erase a ↔ x ≠ a ∧ x ∈ s := Finset.mem_erase
private theorem rk_succ [Fintype V] {T : SG V} (hT : T.IsTree) {r v c : V}
    (hc : c ∈ ch hT r v) : rk hT r v ≤ 1 + rk hT r c := by
  classical
  have hm := hT.mem_childrenFinset_iff.mpr hc; rw [protectionNumber_eq_one_add_inf'_children hT
    ⟨c, hm⟩]; exact Nat.add_le_add_left (Finset.inf'_le (fun x ↦ rk hT r x) hm) 1
private theorem ex_sib {T : SG V} {r p c : V} (hT : PBT T r) (hc : hT.isTree.IsChild r p c) :
    ∃ c' : V, c ≠ c' ∧ ch hT.isTree r p = {c, c'} := by
  obtain ⟨c₁, c₂, hne, hch⟩ := exists_children_pair_of_not_isRootedLeaf hT
    fun hl ↦ (isRootedLeaf_iff hT.isTree).mp hl c hc
  have hm : c ∈ ch hT.isTree r p := hc; rw [hch] at hm; rcases mem2.mp hm with h | h <;> rw [h]
  exacts [⟨c₂, hne, hch⟩, ⟨c₁, hne.symm, by rw [hch, Set.pair_comm]⟩]
private theorem reach_anc {T : SG V} (hT : T.IsTree) {r y x : V} {f : V → V} (hyx : anc hT r y x)
    (heq : ∀ z, anc hT r y z → anc hT r z x → z ≠ y → f z = par hT r z) : ∃ k, f^[k] x = y := by
  induction hn : T.dist y x generalizing x with
  | zero => exact ⟨0, (hT.connected.dist_eq_zero_iff.mp hn).symm⟩
  | succ n ih =>
    have hxy : x ≠ y := fun h ↦ by rw [h, dist_self] at hn; omega
    have hxr : x ≠ r := fun h ↦ hxy (h ▸ (hT.isAncestor_root_iff.mp (h ▸ hyx)).symm)
    have hpx := hT.isChild_treeParent hxr; have hypx :=
      ((hT.isAncestor_iff_eq_or_isAncestor_treeParent hxr).mp hyx).resolve_left hxy.symm
    have := (dsum hT).mp hypx; have := cdist hpx; have := (dsum hT).mp hyx; exact rstep x
      (heq x hyx (hT.isAncestor_refl r x) hxy) (ih hypx (fun z hyz hzpx ↦
        heq z hyz (atrans hT hzpx hpx.isAncestor)) (by omega))
private theorem rewire_ch [Finite V] {T : SG V} (hT : T.IsTree) {r r' : V} {f : V → V}
    {D A : Set V} {del add : Set (Sym2 V)} (hD : ∀ x ∈ D, x ≠ r)
    (hdel : ∀ e, e ∈ del ↔ ∃ x ∈ D, e = s(par hT r x, x)) (hA : ∀ x ∈ A, x ≠ r')
    (hadd : ∀ e, e ∈ add ↔ ∃ x ∈ A, e = s(f x, x))
    (hkeep : ∀ x, (x ≠ r' ∧ x ∉ A) ↔ (x ≠ r ∧ x ∉ D))
    (hf : ∀ x, x ≠ r → x ∉ D → f x = par hT r x) (hr : ∃ k, f^[k] r = r')
    (hAr : ∀ x ∈ A, ∃ k, f^[k] (f x) = r') : ∃ hT' : (rew T del add).IsTree,
      ∀ y, ch hT' r' y = (ch hT r y \ D) ∪ {x ∈ A | f x = y} := by
  classical
  have := Fintype.ofFinite V; have : Nonempty V := ⟨r'⟩; set G' := rew T del add
  have hreach : ∀ v, ∃ k, f^[k] v = r' := fun v ↦ by
    induction hn : T.dist r v generalizing v with
    | zero => exact (hT.connected.dist_eq_zero_iff.mp hn) ▸ hr
    | succ n ih =>
      rcases eq_or_ne v r' with rfl | hvr'; · exact ⟨0, rfl⟩
      by_cases hvA : v ∈ A; · exact rstep v rfl (hAr v hvA)
      obtain ⟨hvr, hvD⟩ := (hkeep v).mp ⟨hvr', hvA⟩; have := cdist (hT.isChild_treeParent hvr)
      exact rstep v (hf v hvr hvD) (ih _ (by omega))
  let d (v : V) : ℕ := Nat.find (hreach v)
  have hdr : d r' = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' (hreach r') rfl)
  have hds : ∀ v, v ≠ r' → d v = d (f v) + 1 := fun v hv ↦ by
    have hk : f^[d v] v = r' := Nat.find_spec (hreach v); rcases hd : d v with _ | m
    · rw [hd, Function.iterate_zero_apply] at hk; exact (hv hk).elim
    rw [hd, Function.iterate_succ_apply] at hk; have : d (f v) ≤ m := Nat.find_min' (hreach _) hk
    have : d v ≤ d (f v) + 1 := Nat.find_min' (hreach v)
      (by rw [Function.iterate_succ_apply, Nat.find_spec (hreach (f v))]); omega
  have haf : ∀ v, v ≠ r' → G'.Adj (f v) v := fun v hv ↦ (rewireEdges_adj T del add).mpr (by
    by_cases hvA : v ∈ A
    · exact Or.inr ⟨(hadd _).mpr ⟨v, hvA, rfl⟩,
        fun h ↦ by have := hds v hv; rw [h] at this; omega⟩
    · obtain ⟨hvr, hvD⟩ := (hkeep v).mp ⟨hv, hvA⟩; rw [hf v hvr hvD]
      refine Or.inl ⟨hT.adj_treeParent hvr, fun hd ↦ ?_⟩; obtain ⟨x, hxD, heq⟩ := (hdel _).mp hd
      rcases Sym2.eq_iff.mp heq with ⟨_, hvx⟩ | ⟨h1, h2⟩; · exact hvD (hvx ▸ hxD)
      have := cdist (hT.isChild_treeParent hvr); have := cdist (hT.isChild_treeParent (hD x hxD))
      rw [h1, ← h2] at *; omega)
  have hadj : ∀ u v, G'.Adj u v → (v ≠ r' ∧ f v = u) ∨ (u ≠ r' ∧ f u = v) := fun u v huv ↦ by
    have hside : ∀ {a b}, hT.IsChild r a b → s(a, b) ∉ del → b ≠ r' ∧ f b = a := fun hc hnd ↦
      let hp := par_of hT hc; let hnb : _ ∉ D := fun h ↦ hnd ((hdel _).mpr ⟨_, h, hp ▸ rfl⟩)
      ⟨((hkeep _).mpr ⟨hc.ne_root, hnb⟩).1, (hf _ hc.ne_root hnb).trans hp⟩
    rcases (rewireEdges_adj T del add).mp huv with ⟨huvT, hndel⟩ | ⟨huvA, _⟩
    · rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp huvT with h | h
      exacts [Or.inl (hside h hndel), Or.inr (hside h (Sym2.eq_swap ▸ hndel))]
    · obtain ⟨x, hxA, heq⟩ := (hadd _).mp huvA; have hxn := hA x hxA; rcases Sym2.eq_iff.mp heq
        with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [Or.inl ⟨hxn, rfl⟩, Or.inr ⟨hxn, rfl⟩]
  have hwlk : ∀ n v, d v = n → ∃ w : G'.Walk r' v, w.length = n := fun n ↦ by
    induction n with
    | zero => exact fun v hv ↦ (eq_or_ne v r').elim (· ▸ ⟨.nil, rfl⟩) fun h ↦
        absurd hv (by have := hds v h; omega)
    | succ n ih =>
      intro v hv; have hne : v ≠ r' := fun h ↦ by rw [h, hdr] at hv; omega
      obtain ⟨w, hw⟩ := ih (f v) (by have := hds v hne; omega)
      exact ⟨w.concat (haf v hne), by simp [hw]⟩
  have hT' : G'.IsTree := by
    rw [isTree_iff_connected_and_card]; refine ⟨⟨fun u v ↦ let ⟨w₁, _⟩ := hwlk _ u rfl
      let ⟨w₂, _⟩ := hwlk _ v rfl; ⟨w₁.reverse.append w₂⟩⟩, ?_⟩
    let eOf (v : {x : V // x ≠ r'}) : G'.edgeSet := ⟨s(f v.1, v.1), haf v.1 v.2⟩
    have hbij : Function.Bijective eOf := ⟨fun v₁ v₂ heq ↦
      (Sym2.eq_iff.mp (congrArg Subtype.val heq)).elim (fun ⟨_, hv⟩ ↦ Subtype.ext hv)
        fun ⟨h1, h2⟩ ↦ by have := hds v₁.1 v₁.2; have := hds v₂.1 v₂.2; rw [h1, ← h2] at *; omega,
      fun ⟨e, he⟩ ↦ Sym2.ind (fun a b he ↦ (hadj a b he).elim (fun ⟨hb, hpa⟩ ↦ ⟨⟨b, hb⟩,
        Subtype.ext (hpa ▸ rfl)⟩) fun ⟨ha, hpb⟩ ↦ ⟨⟨a, ha⟩, Subtype.ext (hpb ▸ Sym2.eq_swap)⟩)
        e he⟩
    have hc : Fintype.card {x : V // x ≠ r'} = (Finset.univ.erase r').card := Fintype.card_coe _ ▸
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp [and_comm])
    rw [(Nat.card_congr (Equiv.ofBijective eOf hbij)).symm, Nat.card_eq_fintype_card, hc,
      Nat.card_eq_fintype_card, Finset.card_erase_of_mem (Finset.mem_univ r'), Finset.card_univ]
    have := @Fintype.card_pos V _ ⟨r'⟩; omega
  have hdw : ∀ {a b} (w : G'.Walk a b), d b ≤ d a + w.length := fun w ↦ by induction w with
    | nil => simp | cons hab _ ih => simp only [Walk.length_cons]; rcases hadj _ _ hab with
      ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> have := hds _ h1 <;> omega
  have hdeq : ∀ v, G'.dist r' v = d v := fun v ↦ le_antisymm
    (let ⟨w, hw⟩ := hwlk _ v rfl; hw ▸ dist_le w)
    (let ⟨w, hw⟩ := hT'.connected.exists_walk_length_eq_dist r' v
    by have := hdw w; rw [hdr, zero_add, hw] at this; exact this)
  refine ⟨hT', fun y ↦ Set.ext fun x ↦ ?_⟩; rw [mch_iff, hT'.isChild_iff_adj_and_dist_eq, hdeq,
    hdeq, show (G'.Adj y x ∧ d x = d y + 1) ↔ x ≠ r' ∧ f x = y from ⟨fun ⟨h, _⟩ ↦
      (hadj y x h).resolve_right fun ⟨hu, hp⟩ ↦ by have := hds y hu; rw [hp] at this; omega,
      fun ⟨hn, hp⟩ ↦ hp ▸ ⟨haf x hn, hds x hn⟩⟩]
  simp only [Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, mch_iff]; by_cases hxA : x ∈ A
  · simp [hxA, hA x hxA, show ¬(hT.IsChild r y x ∧ x ∉ D) from
      fun ⟨hc, hxD⟩ ↦ ((hkeep x).mpr ⟨hc.ne_root, hxD⟩).2 hxA]
  · simp only [hxA, false_and, or_false]; exact ⟨fun ⟨hxr', hp⟩ ↦ by
      obtain ⟨hxr, hxD⟩ := (hkeep x).mp ⟨hxr', hxA⟩; exact ⟨(hT.treeParent_eq_iff hxr).mp
        ((hf x hxr hxD).symm.trans hp), hxD⟩, fun ⟨hc, hxD⟩ ↦ ⟨((hkeep x).mpr ⟨hc.ne_root,
        hxD⟩).1, (hf x hc.ne_root hxD).trans (par_of hT hc)⟩⟩
private lemma rpair {S D A : Set V} {f : V → V} {y d c a : V} (hS : S = {d, c}) (hd : d ∈ D)
    (hc : c ∉ D) (ha : a ∈ A) (hA : Set.InjOn f A) (hpa : f a = y) :
    (S \ D) ∪ {x ∈ A | f x = y} = {a, c} := by
  ext x; simp only [hS, Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, mem2]; exact ⟨by
    rintro (⟨rfl | rfl, hxD⟩ | ⟨hxA, hpy⟩); exacts [(hxD hd).elim, Or.inr rfl, Or.inl (hA hxA ha
      (hpy.trans hpa.symm))], by rintro (rfl | rfl); exacts [Or.inr ⟨ha, hpa⟩, Or.inl ⟨Or.inr rfl,
      hc⟩]⟩
private lemma sdiff_self {T : SG V} (hT : T.IsTree) {r y : V} {D A : Set V} {f : V → V}
    (hD : ∀ x ∈ D, par hT r x ≠ y) (hA : ∀ x ∈ A, f x ≠ y) :
    (ch hT r y \ D) ∪ {x ∈ A | f x = y} = ch hT r y := by
  ext x; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, mch_iff]; exact ⟨by
    rintro (⟨hx, _⟩ | ⟨hxA, hpy⟩); exacts [hx, (hA x hxA hpy).elim],
    fun hx ↦ Or.inl ⟨hx, fun hxD ↦ hD x hxD (par_of hT hx)⟩⟩
private theorem rewire_at [Fintype V] {T G' : SG V} {r r' y d : V} (hT : PBT T r)
    {hT' : G'.IsTree} {D A : Set V} {f : V → V} (hkeep : ∀ x, (x ≠ r' ∧ x ∉ A) ↔ (x ≠ r ∧ x ∉ D))
    (hD_inj : Set.InjOn (par hT.isTree r) D) (hA_inj : Set.InjOn f A)
    (hch_y : ch hT' r' y = (ch hT.isTree r y \ D) ∪ {x ∈ A | f x = y})
    (hd_ch : hT.isTree.IsChild r y d) (a : V) (hdD : d ∈ D) (haA : a ∈ A) (hpa : f a = y)
    (hrk_a : rk hT.isTree r y ≤ 1 + rk hT.isTree r a) : ∃ c₁ c₂, c₁ ≠ c₂ ∧
      ch hT' r' y = {c₁, c₂} ∧ rk hT.isTree r y ≤ 1 + rk hT.isTree r c₁ ∧
      rk hT.isTree r y ≤ 1 + rk hT.isTree r c₂ := by
  let ht := hT.isTree; obtain ⟨c, hdc, hpair⟩ := ex_sib hT hd_ch; have hc_ch := (pch hpair).2
  have hc_nD : c ∉ D := fun hcD ↦ hdc (hD_inj hdD hcD ((par_of ht hd_ch).trans
    (par_of ht hc_ch).symm))
  have hc_nA : c ∉ A := ((hkeep c).mpr ⟨hc_ch.ne_root, hc_nD⟩).2; exact ⟨a, c, fun h ↦ hc_nA
    (h ▸ haA), hch_y.trans (rpair hpair hdD hc_nD haA hA_inj hpa), hrk_a, rk_succ ht hc_ch⟩
private theorem proper_of_ch {G₁ G₂ : SG V} {r₁ r₂ : V} (h₁ : PBT G₁ r₁) (h₂ : G₂.IsTree)
    (S : Set V) (hS : ∀ y ∈ S, ∃ c₁ c₂, c₁ ≠ c₂ ∧ ch h₂ r₂ y = {c₁, c₂})
    (hother : ∀ y, y ∉ S → ch h₂ r₂ y = ch h₁.isTree r₁ y) : PBT G₂ r₂ :=
  isProperBinaryTree_iff.mpr ⟨h₂, fun y ↦ by
    by_cases hy : y ∈ S
    · obtain ⟨c₁, c₂, hne, hch⟩ := hS y hy
      rw [hch]; exact Or.inr ⟨(Set.finite_singleton c₂).insert c₁, Set.ncard_pair hne⟩
    · rw [hother y hy]; exact h₁.isRootedFullKaryTree.2 y⟩
private theorem leaves_eq_ch [Fintype V] {G₁ G₂ : SG V} {r₁ r₂ : V} (h₁ : G₁.IsTree)
    (h₂ : G₂.IsTree) (S : Set V) (hS : ∀ y ∈ S, ¬IsRootedLeaf h₁ r₁ y ∧ ∃ c₁ c₂,
      ch h₂ r₂ y = {c₁, c₂}) (hother : ∀ y, y ∉ S → ch h₂ r₂ y = ch h₁ r₁ y) :
    rootedLeaves h₂ r₂ = rootedLeaves h₁ r₁ := Finset.ext fun y ↦ by
  simp only [mrl_iff]; by_cases hy : y ∈ S
  · obtain ⟨hnl₁, c₁, c₂, hch₂⟩ := hS y hy; exact ⟨fun hl₂ ↦ (pne c₁ c₂ (hch₂ ▸
      (rl_def h₂ r₂ y).mp hl₂)).elim, fun hl₁ ↦ (hnl₁ hl₁).elim⟩
  · rw [rl_def, rl_def, hother y hy]
private theorem sector_eq [Fintype V] {G₁ G₂ : SG V} {r₁ r₂ : V} (hT : PBT G₁ r₁) (h₂ : G₂.IsTree)
    {v : V} (hch : ∀ x ∈ sec hT.isTree r₁ v, ch h₂ r₂ x = ch hT.isTree r₁ x) :
    rk h₂ r₂ v = rk hT.isTree r₁ v ∧ ldesc h₂ r₂ v = ldesc hT.isTree r₁ v := by
  let h₁ := hT.isTree; have hbound : ∀ w : V, G₁.dist r₁ w < Fintype.card V := fun w ↦ by
    have hnd := (h₁.uniquePath_isPath r₁ w).support_nodup.length_le_card
    rw [Walk.length_support, ulen h₁] at hnd; omega
  induction hk : Fintype.card V - G₁.dist r₁ v using Nat.strong_induction_on
    generalizing v with | ind k ih =>
  have hl_iff : IsRootedLeaf h₂ r₂ v ↔ IsRootedLeaf h₁ r₁ v := by
    rw [rl_def, rl_def, hch v (ssec h₁ r₁ v)]
  by_cases hl : IsRootedLeaf h₁ r₁ v
  · rw [(protectionNumber_eq_zero_iff h₂).mpr (hl_iff.mpr hl), (protectionNumber_eq_zero_iff
      h₁).mpr hl, leafDescendants_eq_singleton_of_isRootedLeaf h₂ (hl_iff.mpr hl),
      leafDescendants_eq_singleton_of_isRootedLeaf h₁ hl]; exact ⟨rfl, rfl⟩
  · obtain ⟨c₁, c₂, _, hpair⟩ := exists_children_pair_of_not_isRootedLeaf hT hl
    have hw₂ := (hch v (ssec h₁ r₁ v)).trans hpair; have hc_ih : ∀ c ∈ ch h₁ r₁ v,
        rk h₂ r₂ c = rk h₁ r₁ c ∧ ldesc h₂ r₂ c = ldesc h₁ r₁ c := fun c hc ↦ by
      have := cdist ((mch_iff (hG := h₁)).mp hc); have := hbound c; exact ih _ (by omega)
        (fun x hx ↦ hch x (atrans h₁ ((mch_iff (hG := h₁)).mp hc).isAncestor hx)) rfl
    obtain ⟨hc₁, hc₂⟩ := pch hpair; refine ⟨by rw [rk_min h₂ hw₂, rk_min h₁ hpair, (hc_ih c₁
      hc₁).1, (hc_ih c₂ hc₂).1], Finset.ext fun u ↦ by
        rw [mem_leafDescendants_of_not_isRootedLeaf h₂ (mt hl_iff.mp hl),
          mem_leafDescendants_of_not_isRootedLeaf h₁ hl, hch v (ssec h₁ r₁ v)]
        exact exists_congr fun c ↦ and_congr_right fun hc ↦ by rw [(hc_ih c hc).2]⟩
private theorem comp_pair [Fintype V] {T : SG V} {r v c₁ c₂ : V} (hT : PBT T r) (hne : c₁ ≠ c₂)
    (hch : ch hT.isTree r v = {c₁, c₂}) (hc₁ : comp hT c₁) (hc₂ : comp hT c₂)
    (hrank : rk hT.isTree r c₁ = rk hT.isTree r c₂) : comp hT v := by
  classical
  rw [comp_iff, card_leafDescendants_eq_sum_children hT.isTree (fun hl ↦ pne c₁ c₂ (hch ▸
    (rl_def hT.isTree r v).mp hl)), show hT.isTree.childrenFinset r v = {c₁, c₂} by
    ext x; simp [IsTree.mem_childrenFinset_iff, ← mch_iff, hch], Finset.sum_pair hne,
    (comp_iff hT).mp hc₁, (comp_iff hT).mp hc₂, rk_min hT.isTree hch, ← hrank, min_self,
    pow_add, pow_one]; omega
private theorem pres_sat [Fintype V] {T T' : SG V} {r r' z : V} (hT : PBT T r) (hT' : PBT T' r')
    (hz : sat hT z) (hch : ∀ x ∈ sec hT.isTree r z, ch hT'.isTree r' x = ch hT.isTree r x) :
    comp hT' z ∧ rk hT'.isTree r' z = rk hT.isTree r z ∧
      ldesc hT'.isTree r' z = ldesc hT.isTree r z :=
  let ⟨hrk, hlf⟩ := sector_eq hT hT'.isTree hch
  ⟨(comp_iff hT').mpr (hrk ▸ hlf ▸ (comp_iff hT).mp ((sat_iff hT).mp hz).1), hrk, hlf⟩
private theorem usat_anc [Fintype V] {G : SG V} {r v : V} (hG : PBT G r) (hv : comp hG v) :
    ∃! z : V, sat hG z ∧ anc hG.isTree r z v := by
  let ht := hG.isTree; obtain ⟨u, hu⟩ := leafDescendants_nonempty ht r v; rw [mld_iff] at hu
  obtain ⟨z, ⟨hz_sat, hz_anc⟩, hz_uniq⟩ := exU_sat hG hu.2; refine ⟨z, ⟨hz_sat,
    (isAncestor_or_isAncestor_of_isAncestor ht hz_anc hu.1).elim id fun hvz ↦ by_cases
      (fun h : v = z ↦ h ▸ ht.isAncestor_refl r v) fun h ↦ (((sat_iff hG).mp hz_sat).2 v hvz h
        hv).elim⟩, fun z' ⟨hz'_sat, hz'_anc⟩ ↦ hz_uniq z' ⟨hz'_sat, atrans ht hz'_anc hu.1⟩⟩
private theorem card_sat_le [Fintype V] {G : SG V} {r : V} (hG : PBT G r) (C : Finset V)
    (hcomp : ∀ c ∈ C, comp hG c) (hcover : ∀ u ∈ rootedLeaves hG.isTree r, ∃ c ∈ C,
      u ∈ ldesc hG.isTree r c) :
    (satV hG).card ≤ C.card ∧ ((satV hG).card = C.card → satV hG = C) := by
  classical
  let ht := hG.isTree
  let sOf (c : V) : V := if hc : c ∈ C then (usat_anc hG (hcomp c hc)).choose else r
  have hsOf : ∀ {c}, c ∈ C → sat hG (sOf c) ∧ anc ht r (sOf c) c := fun {c} hc ↦ by
    simp only [sOf, hc, ↓reduceDIte]; exact (usat_anc hG (hcomp c hc)).choose_spec.1
  have hsub : satV hG ⊆ C.image sOf := fun z hz ↦ by
    rw [msat_iff] at hz; obtain ⟨u, hu⟩ := leafDescendants_nonempty ht r z
    obtain ⟨hus, hul⟩ := (mld_iff ht).mp hu; obtain ⟨c, hcC, huc⟩ := hcover u ((mrl_iff ht).mpr
      hul); obtain ⟨hsz, hsc⟩ := hsOf hcC; exact Finset.mem_image.mpr ⟨c, hcC, (exU_sat hG
      hul).unique ⟨hsz, atrans ht hsc ((mld_iff ht).mp huc).1⟩ ⟨hz, hus⟩⟩
  refine ⟨(Finset.card_le_card hsub).trans Finset.card_image_le, fun hceq ↦ ?_⟩
  have hinj : Set.InjOn sOf C := Finset.card_image_iff.mp
    (le_antisymm Finset.card_image_le (hceq ▸ Finset.card_le_card hsub))
  have hid : ∀ c ∈ C, sOf c = c := fun c hc ↦ by_contra fun hne ↦ by
    obtain ⟨hsz, hsc⟩ := hsOf hc; obtain ⟨d₁, ⟨hzd₁, hcd₁⟩, -⟩ :=
      (ht.mem_sector_ne_iff_existsUnique_child (o := r) (u := sOf c) (v := c)).mp ⟨hsc, Ne.symm hne⟩
    obtain ⟨d₂, hdne, hxch⟩ := ex_sib hG hzd₁; have hzd₂ := (pch hxch).2
    obtain ⟨u₂, hu₂⟩ := leafDescendants_nonempty ht r d₂
    obtain ⟨hu₂s, hu₂l⟩ := (mld_iff ht).mp hu₂
    obtain ⟨c₂, hc₂C, huc₂⟩ := hcover u₂ ((mrl_iff ht).mpr hu₂l); have huc₂s := ((mld_iff ht).mp
      huc₂).1; obtain ⟨hsz₂, hsc₂⟩ := hsOf hc₂C; have hcc : c₂ = c := hinj hc₂C hc ((exU_sat hG
      hu₂l).unique ⟨hsz₂, atrans ht hsc₂ huc₂s⟩ ⟨hsz, atrans ht hzd₂.isAncestor hu₂s⟩)
    exact dabs (ht.disjoint_sector_of_isChild_ne hzd₁ hzd₂ hdne)
      (atrans ht hcd₁ (hcc ▸ huc₂s)) hu₂s
  rw [Finset.eq_of_subset_of_card_le hsub (Finset.card_image_le.trans (le_of_eq hceq.symm))]
  ext x; simp only [Finset.mem_image]
  exact ⟨by rintro ⟨c, hc, rfl⟩; rwa [hid c hc], fun hx ↦ ⟨x, hx, hid x hx⟩⟩
private lemma wadj_succ {G : SG V} : ∀ {a b : V} (w : G.Walk a b) {i : ℕ},
    i < w.length → G.Adj (w.getVert i) (w.getVert (i + 1))
  | _, _, .nil, _, hi => absurd hi (Nat.not_lt_zero _)
  | _, _, .cons hadj _, 0, _ => by simpa [Walk.getVert] using hadj
  | _, _, .cons _ w, _ + 1, hi => wadj_succ w (Nat.lt_of_succ_lt_succ hi)
private lemma isPath_dist_end {T : SG V} (hT : T.IsTree) : ∀ {a b : V} (w : T.Walk a b),
    w.IsPath → ∀ {i : ℕ}, i ≤ w.length → T.dist (w.getVert i) b = w.length - i
  | _, _, .nil, _, 0, _ => by simp
  | _, _, .nil, _, _ + 1, hi => absurd hi (Nat.not_succ_le_zero _)
  | a, b, .cons _ _, hw, 0, _ => by
    dsimp only [Walk.getVert, Nat.sub_zero]; rw [← ulen hT a b, ← hT.uniquePath_eq_of_isPath hw]
  | _, _, .cons hadj q, hw, _ + 1, hi => by
    dsimp only [Walk.getVert, Walk.length_cons]; rw [Nat.succ_sub_succ_eq_sub]
    exact isPath_dist_end hT q ((Walk.cons_isPath_iff hadj q).mp hw).1 (Nat.le_of_succ_le_succ hi)
private theorem path_props {T : SG V} (hT : T.IsTree) {r u₀ : V} {p : T.Walk u₀ r}
    (hp : p.IsPath) : p.length = T.dist u₀ r ∧ p.getVert p.length = r ∧ (∀ i ≤ p.length,
      T.dist r (p.getVert i) = p.length - i) ∧ (∀ i < p.length, hT.IsChild r (p.getVert (i + 1))
      (p.getVert i)) ∧ (∀ {i j}, i ≤ j → j ≤ p.length → anc hT r (p.getVert j)
      (p.getVert i)) := by
  have hd : ∀ i ≤ p.length, T.dist r (p.getVert i) = p.length - i :=
    fun i hi ↦ by rw [T.dist_comm, isPath_dist_end hT p hp hi]
  have hc : ∀ i < p.length, hT.IsChild r (p.getVert (i + 1)) (p.getVert i) := fun i hi ↦
    hT.isChild_iff_adj_and_dist_eq.mpr ⟨(wadj_succ p hi).symm,
      by rw [hd i (le_of_lt hi), hd (i + 1) hi]; omega⟩
  refine ⟨(hT.uniquePath_eq_of_isPath hp) ▸ ulen hT u₀ r, p.getVert_length, hd, hc,
    fun {i j} hij hjp ↦ ?_⟩; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij; induction k with
  | zero => exact hT.isAncestor_refl r (p.getVert i)
  | succ k ih => exact atrans hT (hc (i + k) (by omega)).isAncestor (ih (by omega) (by omega))
private theorem walk_lift {G : SG V} {del add : Set (Sym2 V)} : ∀ {a b : V} (q : G.Walk a b),
    (∀ x ∈ q.support, ∀ y ∈ q.support, G.Adj x y → s(x, y) ∉ del) →
      ∃ q' : (rew G del add).Walk a b, q'.length = q.length
  | _, _, .nil, _ => ⟨.nil, rfl⟩
  | _, _, .cons hadj q, hok =>
    let ⟨q', hlen⟩ := walk_lift q fun x hx y hy ↦
      hok x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    ⟨.cons ((rewireEdges_adj G del add).mpr (Or.inl ⟨hadj, hok _ List.mem_cons_self _
      (List.mem_cons_of_mem _ q.start_mem_support) hadj⟩)) q', by simp [hlen]⟩
end PrivateToolkit

/-! ### 1. Sibling Helpers and Disjoint Subtree Swap Surgery (`swapSubtrees`) -/
section SwapSubtrees
variable {V : Type*} {T : SG V}
/-- In a proper binary tree, any two vertices forming `children r v = {c₁, c₂}` are distinct. -/
theorem ne_of_children_eq_pair {r v c₁ c₂ : V} (hT : PBT T r)
    (hch : ch hT.isTree r v = {c₁, c₂}) : c₁ ≠ c₂ := by
  rintro rfl; have hnc := ((hT.isRootedFullKaryTree.2 v).resolve_left (hch ▸ pne c₁ c₁)).2
  rw [hch, Set.pair_eq_singleton, Set.ncard_singleton] at hnc; omega
/-- Non-root vertex `v ≠ r` has parent `v₀` and sibling `v₁` with `children r v₀ = {v, v₁}`. -/
theorem exists_parent_and_sibling_of_ne_root {r v : V} (hT : PBT T r) (hv : v ≠ r) :
    ∃ v₀ v₁ : V, v ≠ v₁ ∧ ch hT.isTree r v₀ = {v, v₁} :=
  let ⟨v₁, hne, hch⟩ := ex_sib hT (hT.isTree.isChild_treeParent hv)
  ⟨par hT.isTree r v, v₁, hne, hch⟩
/-- When `(T, r)` has two distinct saturated vertices `u ≠ w`, neither equals the root `r`. -/
theorem ne_root_of_isSaturatedVertex_ne [Fintype V] {r u w : V} (hT : PBT T r) (hu : sat hT u)
    (hw : sat hT w) (hne : u ≠ w) : u ≠ r := by
  rintro rfl; exact ((sat_iff hT).mp hw).2 u (hT.isTree.isAncestor_root u w) hne
    ((sat_iff hT).mp hu).1
/-- Distinct saturated vertices of equal rank in `(T, r)` have distinct parents. -/
theorem parent_ne_of_isSaturatedVertex_eq_rank [Fintype V] {r u w u₀ w₀ : V} (hT : PBT T r)
    (hu : sat hT u) (hw : sat hT w) (hne : u ≠ w) (hrank : rk hT.isTree r u = rk hT.isTree r w)
    (hu₀ : hT.isTree.IsChild r u₀ u) (hw₀ : hT.isTree.IsChild r w₀ w) : u₀ ≠ w₀ := by
  rintro rfl; obtain ⟨u₁, _, hch⟩ := ex_sib hT hu₀; have hw_m : w ∈ ch hT.isTree r u₀ := hw₀
  rw [hch] at hw_m; have hpair : ch hT.isTree r u₀ = {u, w} := by
    rcases hw_m with rfl | hwu₁; exacts [(hne rfl).elim, (Set.mem_singleton_iff.mp hwu₁) ▸ hch]
  exact ((sat_iff hT).mp hu).2 u₀ hu₀.isAncestor hu₀.ne
    (comp_pair hT hne hpair ((sat_iff hT).mp hu).1 ((sat_iff hT).mp hw).1 hrank)
/-- Swap the disjoint subtrees rooted at `a` (child of `p_a`) and `b` (child of `p_b`) in `G`. -/
def swapSubtrees (G : SG V) (a p_a b p_b : V) : SG V :=
  rewireEdges G {s(a, p_a), s(b, p_b)} {s(a, p_b), s(b, p_a)}
theorem swapSubtrees_def (G : SG V) (a p_a b p_b : V) : swapSubtrees G a p_a b p_b =
    rewireEdges G {s(a, p_a), s(b, p_b)} {s(a, p_b), s(b, p_a)} := by rfl
@[simp, grind =] theorem swapSubtrees_adj (G : SG V) (a p_a b p_b : V) {u v : V} :
    (swapSubtrees G a p_a b p_b).Adj u v ↔
      (G.Adj u v ∧ s(u, v) ∉ ({s(a, p_a), s(b, p_b)} : Set (Sym2 V))) ∨
        (s(u, v) ∈ ({s(a, p_b), s(b, p_a)} : Set (Sym2 V)) ∧ u ≠ v) := by
  rw [swapSubtrees_def, rewireEdges_adj]
private theorem swap_spec [Finite V] {r a a₁ b b₁ p_a p_b : V} (hT : PBT T r)
    (ha : ch hT.isTree r p_a = {a, a₁}) (hb : ch hT.isTree r p_b = {b, b₁}) (hp : p_a ≠ p_b)
    (hdisj : Disjoint (sec hT.isTree r a) (sec hT.isTree r b)) :
    ∃ hT' : PBT (swapSubtrees T a p_a b p_b) r, ch hT'.isTree r p_a = {b, a₁} ∧
      ch hT'.isTree r p_b = {a, b₁} ∧
      ∀ v, v ≠ p_a → v ≠ p_b → ch hT'.isTree r v = ch hT.isTree r v := by
  classical
  let ht := hT.isTree; obtain ⟨ha_c, ha₁_c⟩ := pch ha; obtain ⟨hb_c, hb₁_c⟩ := pch hb
  have hab : a ≠ b := fun h ↦ dabs hdisj (ssec ht r a) (h ▸ ssec ht r b)
  set f : V → V := fun v ↦ if v = a then p_b else if v = b then p_a else par ht r v
  have hr_out : ∀ {x}, x ∉ sec ht r a → x ∉ sec ht r b → ∃ k, f^[k] x = r := fun {x} hna hnb ↦
    reach_anc ht (ht.isAncestor_root r x) fun z _ hzx _ ↦ by
      simp [f, show z ≠ a from fun h ↦ hna (h ▸ hzx), show z ≠ b from fun h ↦ hnb (h ▸ hzx)]
  have hDA : ∀ x ∈ ({a, b} : Set V), x ≠ r := by
    rintro x (rfl | rfl); exacts [ha_c.ne_root, hb_c.ne_root]
  have hta := par_of ht ha_c; have htb := par_of ht hb_c
  obtain ⟨hT', hch⟩ := rewire_ch ht (r' := r) (f := f) (D := {a, b}) (A := {a, b})
    (del := {s(a, p_a), s(b, p_b)}) (add := {s(a, p_b), s(b, p_a)}) hDA (fun e ↦ by
      simp only [mem2, exists_eq_or_imp, exists_eq_left, hta, htb, Sym2.eq_swap (a := a),
        Sym2.eq_swap (a := b)]) hDA (fun e ↦ by
      simp only [mem2, exists_eq_or_imp, exists_eq_left, f, ↓reduceIte, hab.symm,
        Sym2.eq_swap (a := a), Sym2.eq_swap (a := b)]) (fun _ ↦ Iff.rfl)
    (fun x _ hxD ↦ let ⟨hxa, hxb⟩ := nmem2 hxD; by simp [f, hxa, hxb]) ⟨0, rfl⟩ (by
      rintro x (rfl | rfl)
      · simp only [f, ↓reduceIte]; exact hr_out (fun h ↦ dabs hdisj (atrans ht h hb_c.isAncestor)
          (ssec ht r b)) (nsec ht hb_c)
      · simp only [f, hab.symm, ↓reduceIte]; exact hr_out (nsec ht ha_c)
          fun h ↦ dabs hdisj (ssec ht r a) (atrans ht h ha_c.isAncestor))
  have hba₁ : b ≠ a₁ := fun h ↦ hp (ha₁_c.unique_parent (h ▸ hb_c))
  have hab₁ : a ≠ b₁ := fun h ↦ hp (ha_c.unique_parent (h ▸ hb₁_c))
  have hA_inj : Set.InjOn f {a, b} := inj2 (by simp [f, hab.symm, hp.symm])
  have hpa_ch : ch hT' r p_a = {b, a₁} := (hch p_a).trans (rpair ha (Or.inl rfl)
    (by rintro (h | h); exacts [ne_of_children_eq_pair hT ha h.symm, hba₁ h.symm])
    (Or.inr rfl) hA_inj (by simp [f, hab.symm]))
  have hpb_ch : ch hT' r p_b = {a, b₁} := (hch p_b).trans (rpair hb (Or.inr rfl)
    (by rintro (h | h); exacts [hab₁ h.symm, ne_of_children_eq_pair hT hb h.symm])
    (Or.inl rfl) hA_inj (by simp [f]))
  have hother : ∀ v, v ≠ p_a → v ≠ p_b → ch hT' r v = ch ht r v := fun v hva hvb ↦ (hch v).trans
    (sdiff_self ht (by rintro x (rfl | rfl); exacts [hta ▸ hva.symm, htb ▸ hvb.symm])
      (by rintro x (rfl | rfl); exacts [by simp [f, hvb.symm], by simp [f, hab.symm, hva.symm]]))
  refine ⟨proper_of_ch hT hT' {p_a, p_b} (fun y hy ↦ (mem2.mp hy).elim (fun h ↦ by
    subst h; exact ⟨b, a₁, hba₁, hpa_ch⟩) fun h ↦ by subst h; exact ⟨a, b₁, hab₁, hpb_ch⟩)
    (fun y hy ↦ let ⟨h1, h2⟩ := nmem2 hy; hother y h1 h2), hpa_ch, hpb_ch, hother⟩
/-- Swapping disjoint subtrees `a`, `b` with distinct parents preserves `IsProperBinaryTree`. -/
theorem isProperBinaryTree_swapSubtrees [Finite V] {r a a₁ b b₁ p_a p_b : V} (hT : PBT T r)
    (ha : ch hT.isTree r p_a = {a, a₁}) (hb : ch hT.isTree r p_b = {b, b₁}) (hp : p_a ≠ p_b)
    (hdisj : Disjoint (sec hT.isTree r a) (sec hT.isTree r b)) :
    PBT (swapSubtrees T a p_a b p_b) r := (swap_spec hT ha hb hp hdisj).choose
local notation "swapPBT" => isProperBinaryTree_swapSubtrees
section SwapProps
variable {r a a₁ b b₁ p_a p_b : V} (hT : PBT T r) (ha : ch hT.isTree r p_a = {a, a₁})
  (hb : ch hT.isTree r p_b = {b, b₁}) (hp : p_a ≠ p_b)
  (hdisj : Disjoint (sec hT.isTree r a) (sec hT.isTree r b))
/-- Child set of `p_a` in `swapSubtrees T a p_a b p_b` equals `{b, a₁}`. -/
theorem children_swapSubtrees_left [Finite V] : ch (swapPBT hT ha hb hp hdisj).isTree r p_a =
    {b, a₁} := (swap_spec hT ha hb hp hdisj).choose_spec.1
/-- Child set of `p_b` in `swapSubtrees T a p_a b p_b` equals `{a, b₁}`. -/
theorem children_swapSubtrees_right [Finite V] : ch (swapPBT hT ha hb hp hdisj).isTree r p_b =
    {a, b₁} := (swap_spec hT ha hb hp hdisj).choose_spec.2.1
/-- Child set of any vertex `v ∉ {p_a, p_b}` in `swapSubtrees T a p_a b p_b` is unchanged. -/
theorem children_swapSubtrees_of_ne [Finite V] {v : V} (hva : v ≠ p_a) (hvb : v ≠ p_b) :
    ch (swapPBT hT ha hb hp hdisj).isTree r v = ch hT.isTree r v :=
  (swap_spec hT ha hb hp hdisj).choose_spec.2.2 v hva hvb
/-- Disjoint subtree swaps preserve the finset of rooted leaves. -/
theorem rootedLeaves_swapSubtrees [Fintype V] :
    rootedLeaves (swapPBT hT ha hb hp hdisj).isTree r = rootedLeaves hT.isTree r :=
  leaves_eq_ch hT.isTree (swapPBT hT ha hb hp hdisj).isTree {p_a, p_b} (fun y hy ↦ by
    rcases mem2.mp hy with hya | hyb
    · rw [hya]; exact ⟨fun hl ↦ pne a a₁ (ha ▸ (isRootedLeaf_def hT.isTree r p_a).mp hl),
        b, a₁, children_swapSubtrees_left hT ha hb hp hdisj⟩
    · rw [hyb]; exact ⟨fun hl ↦ pne b b₁ (hb ▸ (isRootedLeaf_def hT.isTree r p_b).mp hl),
        a, b₁, children_swapSubtrees_right hT ha hb hp hdisj⟩)
    (fun _ hy ↦ let ⟨h1, h2⟩ := nmem2 hy; children_swapSubtrees_of_ne hT ha hb hp hdisj h1 h2)
/-- Disjoint subtree swaps preserve `numRootedLeaves`. -/
theorem numRootedLeaves_swapSubtrees [Fintype V] :
    nLeaves (swapPBT hT ha hb hp hdisj).isTree r = nLeaves hT.isTree r := by
  rw [numRootedLeaves_def, numRootedLeaves_def, rootedLeaves_swapSubtrees hT ha hb hp hdisj]
/-- Protection numbers are unchanged on every sector disjoint from `{p_a, p_b}`. -/
theorem protectionNumber_swapSubtrees_of_notMem_sector [Fintype V] {v : V}
    (hpa : p_a ∉ sec hT.isTree r v) (hpb : p_b ∉ sec hT.isTree r v) :
    rk (swapPBT hT ha hb hp hdisj).isTree r v = rk hT.isTree r v :=
  (sector_eq hT (swapPBT hT ha hb hp hdisj).isTree fun _ hx ↦ children_swapSubtrees_of_ne
    hT ha hb hp hdisj (fun h ↦ hpa (h ▸ hx)) (fun h ↦ hpb (h ▸ hx))).1
/-- Protection numbers inside `hT.isTree.sector r a` are unchanged under `swapSubtrees`. -/
theorem protectionNumber_swapSubtrees_of_mem_sector_left [Fintype V] {v : V}
    (hv : v ∈ sec hT.isTree r a) : rk (swapPBT hT ha hb hp hdisj).isTree r v = rk hT.isTree r v :=
  protectionNumber_swapSubtrees_of_notMem_sector hT ha hb hp hdisj
    (fun h ↦ nsec hT.isTree (pch ha).1 (atrans hT.isTree hv h)) fun h ↦ dabs hdisj
    (atrans hT.isTree hv (atrans hT.isTree h (pch hb).1.isAncestor)) (ssec hT.isTree r b)
/-- Protection numbers inside `hT.isTree.sector r b` are unchanged under `swapSubtrees`. -/
theorem protectionNumber_swapSubtrees_of_mem_sector_right [Fintype V] {v : V}
    (hv : v ∈ sec hT.isTree r b) : rk (swapPBT hT ha hb hp hdisj).isTree r v = rk hT.isTree r v :=
  protectionNumber_swapSubtrees_of_notMem_sector hT ha hb hp hdisj (fun h ↦ dabs hdisj
    (ssec hT.isTree r a) (atrans hT.isTree hv (atrans hT.isTree h (pch ha).1.isAncestor)))
    (fun h ↦ nsec hT.isTree (pch hb).1 (atrans hT.isTree hv h))
end SwapProps
end SwapSubtrees

/-! ### 2. Subtree-Swap Switching Lemmas -/
section SubtreeSwapSwitching
variable {V : Type*} [Fintype V] {T : SG V}
private theorem anc_disj {r u w u₀ w₀ u₁ w₁ : V} (hT : PBT T r) (hu : sat hT u) (hw : sat hT w)
    (hne : u ≠ w) (hrank : rk hT.isTree r u = rk hT.isTree r w)
    (hu₀ : ch hT.isTree r u₀ = {u, u₁}) (hw₀ : ch hT.isTree r w₀ = {w, w₁})
    (hanc : anc hT.isTree r u₀ w₀) : Disjoint (sec hT.isTree r u) (sec hT.isTree r w₁) := by
  let ht := hT.isTree; obtain ⟨huc, hu₁c⟩ := pch hu₀; obtain ⟨hwc, hw₁c⟩ := pch hw₀
  have hp := parent_ne_of_isSaturatedVertex_eq_rank hT hu hw hne hrank huc hwc
  obtain ⟨c, ⟨huc', hcw₀⟩, -⟩ :=
    (ht.mem_sector_ne_iff_existsUnique_child (o := r) (u := u₀) (v := w₀)).mp ⟨hanc, hp.symm⟩
  have hcm : c ∈ ch ht r u₀ := huc'; rw [hu₀] at hcm
  have hu₁w₀ : anc ht r u₁ w₀ := (mem2.mp hcm).elim (fun hcu ↦ (dabs (disj_sat hT hu hw hne)
    (atrans ht (hcu ▸ hcw₀) hwc.isAncestor) (ssec ht r w)).elim) (· ▸ hcw₀)
  exact (ht.disjoint_sector_of_isChild_ne huc hu₁c (ne_of_children_eq_pair hT hu₀)).mono_right
    fun _ hx ↦ atrans ht hu₁w₀ (atrans ht hw₁c.isAncestor hx)
private theorem swap_master {r u w u₀ w₀ u₁ w₁ : V} (hT : PBT T r) (hu : sat hT u)
    (hw : sat hT w) (hne : u ≠ w) (hrank : rk hT.isTree r u = rk hT.isTree r w)
    (hu₀ : ch hT.isTree r u₀ = {u, u₁}) (hw₀ : ch hT.isTree r w₀ = {w, w₁})
    (hdisj : Disjoint (sec hT.isTree r u) (sec hT.isTree r w₁))
    (hcond : rk hT.isTree r u₀ ≤ 1 + rk hT.isTree r w₁ ∨ (rk hT.isTree r w₁ < rk hT.isTree r u ∧
      (u₀ = r ∨ rk hT.isTree r (par hT.isTree r u₀) ≤ 2 + rk hT.isTree r w₁))) :
    ∃ hT' : PBT (rew T {s(u, u₀), s(w₁, w₀)} {s(u, w₀), s(w₁, u₀)}) r,
      nLeaves hT'.isTree r = nLeaves hT.isTree r ∧ security hT.isTree r ≤ security hT'.isTree r ∧
      (satV hT').card < (satV hT).card := by
  classical
  let ht := hT.isTree; obtain ⟨huc, hu₁c⟩ := pch hu₀; obtain ⟨hwc, hw₁c⟩ := pch hw₀
  have hp := parent_ne_of_isSaturatedVertex_eq_rank hT hu hw hne hrank huc hwc
  have hw₁ : ch ht r w₀ = {w₁, w} := by rw [hw₀, Set.pair_comm]
  set hT' := isProperBinaryTree_swapSubtrees hT hu₀ hw₁ hp hdisj
  have hduw := disj_sat hT hu hw hne; have hL := children_swapSubtrees_left hT hu₀ hw₁ hp hdisj
  have hR := children_swapSubtrees_right hT hu₀ hw₁ hp hdisj
  have hN : ∀ {v : V}, v ≠ u₀ → v ≠ w₀ → ch hT'.isTree r v = ch ht r v := fun hva hvb ↦
    children_swapSubtrees_of_ne hT hu₀ hw₁ hp hdisj hva hvb
  have hleaves := rootedLeaves_swapSubtrees hT hu₀ hw₁ hp hdisj
  have hw₁_nu₀ : w₁ ≠ u₀ := fun h ↦ dabs hdisj (ssec ht r u) (h ▸ huc.isAncestor)
  have hu_nw₀ : u ≠ w₀ := fun h ↦ dabs hduw (h ▸ hwc.isAncestor) (ssec ht r w)
  have hw_nu₀ : w ≠ u₀ := fun h ↦ dabs hduw (ssec ht r u) (h ▸ huc.isAncestor)
  have := rk_succ ht huc; have := rk_succ ht hu₁c; have := rk_succ ht hwc; have := rk_min ht hw₀
  let g (v : V) : ℕ := if v = u₀ then min (1 + rk ht r w₁) (rk ht r u₀) else
    if v = w₀ then 1 + rk ht r u else rk ht r v
  have hg_le : ∀ v : V, g v ≤ rk hT'.isTree r v := le_protectionNumber_of_step_le hT'.isTree r g
    (fun x hx ↦ by
      have hx_l : IsRootedLeaf ht r x := by rw [← mrl_iff, ← hleaves, mrl_iff]; exact hx
      simp only [g, show x ≠ u₀ from fun h ↦ (isRootedLeaf_iff ht).mp (h ▸ hx_l) u huc,
        show x ≠ w₀ from fun h ↦ (isRootedLeaf_iff ht).mp (h ▸ hx_l) w hwc, ↓reduceIte]
      exact (protectionNumber_eq_zero_iff ht).mpr hx_l) (fun x _ c hc ↦ by
      by_cases hxu : x = u₀
      · subst hxu; rw [hL] at hc; rcases mem2.mp hc with hcw₁ | hcu₁
        · rw [hcw₁]; simp only [g, ↓reduceIte, hw₁_nu₀, hw₁c.ne.symm]; omega
        · rw [hcu₁]; by_cases hu₁w₀ : u₁ = w₀
          · subst hu₁w₀; simp only [g, ↓reduceIte, hu₁c.ne.symm]; omega
          · simp only [g, ↓reduceIte, hu₁c.ne.symm, hu₁w₀]; omega
      · by_cases hxw : x = w₀
        · subst hxw; rw [hR] at hc; rcases mem2.mp hc with hcu | hcw
          · rw [hcu]; simp only [g, hxu, ↓reduceIte, huc.ne.symm, hu_nw₀]; omega
          · rw [hcw]; simp only [g, hxu, ↓reduceIte, hw_nu₀, hwc.ne.symm]; omega
        · rw [hN hxu hxw] at hc; have hxc := rk_succ ht hc; by_cases hcu : c = u₀
          · have hcu_c : ht.IsChild r x u₀ := hcu ▸ hc; rw [hcu] at hxc ⊢
            simp only [g, hxu, hxw, ↓reduceIte]; rcases hcond with _ | ⟨_, hpar⟩; · omega
            have hp_b := hpar.resolve_left hcu_c.ne_root; rw [par_of ht hcu_c] at hp_b; omega
          · by_cases hcw₀ : c = w₀
            · rw [hcw₀] at hxc ⊢; simp only [g, hxu, hxw, hp.symm, ↓reduceIte]; omega
            · simp only [g, hxu, hxw, hcu, hcw₀, ↓reduceIte]; omega)
  let rest : Finset V := (Finset.univ.erase u₀).erase w₀
  have hsplit : ∀ f : V → ℕ, ∑ v : V, f v = f u₀ + f w₀ + ∑ v ∈ rest, f v := fun f ↦ by
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ u₀), ← Finset.add_sum_erase _ f
      (mEr.mpr ⟨hp.symm, Finset.mem_univ _⟩), add_assoc]
  have hrest : ∑ v ∈ rest, rk ht r v = ∑ v ∈ rest, g v := Finset.sum_congr rfl fun v hv ↦ by
    simp only [g, (mEr.mp (Finset.mem_of_mem_erase hv)).1, (mEr.mp hv).1, ↓reduceIte]
  have hpres : ∀ {z}, sat hT z → comp hT' z ∧ rk hT'.isTree r z = rk ht r z ∧
      ldesc hT'.isTree r z = ldesc ht r z := fun {z} hz ↦ pres_sat hT hT' hz fun x hx ↦
    hN (fun h ↦ ((sat_iff hT).mp hu).2 z (atrans ht (h ▸ hx) huc.isAncestor)
        (fun hzu ↦ nsec ht huc (hzu ▸ h ▸ hx)) ((sat_iff hT).mp hz).1)
      (fun h ↦ ((sat_iff hT).mp hw).2 z (atrans ht (h ▸ hx) hwc.isAncestor)
        (fun hzw ↦ nsec ht hwc (hzw ▸ h ▸ hx)) ((sat_iff hT).mp hz).1)
  have hw₀_nl' : ¬IsRootedLeaf hT'.isTree r w₀ :=
    fun hl ↦ pne u w (hR ▸ (isRootedLeaf_def hT'.isTree r w₀).mp hl)
  have hw₀_c' := comp_pair hT' hne hR (hpres hu).1 (hpres hw).1
    (by rw [(hpres hu).2.1, (hpres hw).2.1, hrank])
  set C : Finset V := insert w₀ (((satV hT).erase u).erase w)
  have hle_C := (card_sat_le hT' C (fun c hc ↦ (Finset.mem_insert.mp hc).elim (· ▸ hw₀_c')
    fun hc' ↦ (hpres ((msat_iff hT).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
      hc')))).1) fun x hx ↦ by
      rw [hleaves, mrl_iff] at hx; obtain ⟨z, ⟨hz_sat, hz_anc⟩, -⟩ := exU_sat hT hx
      have hxz := (hpres hz_sat).2.2 ▸ (mld_iff ht).mpr ⟨hz_anc, hx⟩
      by_cases hzuw : z = u ∨ z = w
      · exact ⟨w₀, Finset.mem_insert_self _ _, (mem_leafDescendants_of_not_isRootedLeaf
          hT'.isTree hw₀_nl').mpr ⟨z, hR ▸ hzuw, hxz⟩⟩
      · push Not at hzuw; exact ⟨z, Finset.mem_insert_of_mem (mEr.mpr ⟨hzuw.2, mEr.mpr ⟨hzuw.1,
          (msat_iff hT).mpr hz_sat⟩⟩), hxz⟩).1
  have hu_m : u ∈ satV hT := (msat_iff hT).mpr hu
  have hw_m : w ∈ (satV hT).erase u := mEr.mpr ⟨hne.symm, (msat_iff hT).mpr hw⟩
  have := Finset.card_erase_of_mem hw_m; have := Finset.card_erase_of_mem hu_m
  have : C.card ≤ (((satV hT).erase u).erase w).card + 1 := Finset.card_insert_le _ _
  have : 1 ≤ ((satV hT).erase u).card := Finset.card_pos.mpr ⟨w, hw_m⟩
  refine ⟨hT', numRootedLeaves_swapSubtrees hT hu₀ hw₁ hp hdisj, ?_, lt_of_le_of_lt hle_C
    (by omega)⟩; rw [security_def, security_def]; exact (by
    rw [hsplit, hsplit, hrest]; simp only [g, ↓reduceIte, hp.symm]; rcases hcond with _ | ⟨_, _⟩
    <;> omega : ∑ v : V, rk ht r v ≤ ∑ v : V, g v).trans (Finset.sum_le_sum fun v _ ↦ hg_le v)
/-- Switching equal-rank saturated `u, w` with incomparable parents `u₀, w₀` and
`R_T(u₁) ≤ R_T(w₁)` weakly increases security and strictly reduces `|saturatedVertices|`. -/
theorem switching_incomparable_parents {r u w u₀ w₀ u₁ w₁ : V} (hT : PBT T r) (hu : sat hT u)
    (hw : sat hT w) (hne : u ≠ w) (hrank : rk hT.isTree r u = rk hT.isTree r w)
    (hu₀ : ch hT.isTree r u₀ = {u, u₁}) (hw₀ : ch hT.isTree r w₀ = {w, w₁})
    (hnuw : ¬anc hT.isTree r u₀ w₀) (hnwu : ¬anc hT.isTree r w₀ u₀)
    (hsib : rk hT.isTree r u₁ ≤ rk hT.isTree r w₁) :
    ∃ hT' : PBT (rew T {s(u, u₀), s(w₁, w₀)} {s(u, w₀), s(w₁, u₀)}) r,
      nLeaves hT'.isTree r = nLeaves hT.isTree r ∧ security hT.isTree r ≤ security hT'.isTree r ∧
      (satV hT').card < (satV hT).card := by
  obtain ⟨huc, hu₁c⟩ := pch hu₀; have := rk_succ hT.isTree hu₁c
  exact swap_master hT hu hw hne hrank hu₀ hw₀ (Set.disjoint_left.mpr fun _ hxu hxw₁ ↦
    (isAncestor_or_isAncestor_of_isAncestor hT.isTree (atrans hT.isTree huc.isAncestor hxu)
      (atrans hT.isTree (pch hw₀).2.isAncestor hxw₁)).elim hnuw hnwu) (Or.inl (by omega))
/-- Switching equal-rank saturated `u, w` when `IsAncestor r u₀ w₀` and `R_T(u) ≤ R_T(w₁)` weakly
increases security and strictly reduces `|saturatedVertices|`. -/
theorem switching_ancestor_le_sibling {r u w u₀ w₀ u₁ w₁ : V} (hT : PBT T r) (hu : sat hT u)
    (hw : sat hT w) (hne : u ≠ w) (hrank : rk hT.isTree r u = rk hT.isTree r w)
    (hu₀ : ch hT.isTree r u₀ = {u, u₁}) (hw₀ : ch hT.isTree r w₀ = {w, w₁})
    (hanc : anc hT.isTree r u₀ w₀) (hsib : rk hT.isTree r u ≤ rk hT.isTree r w₁) :
    ∃ hT' : PBT (rew T {s(u, u₀), s(w₁, w₀)} {s(u, w₀), s(w₁, u₀)}) r,
      nLeaves hT'.isTree r = nLeaves hT.isTree r ∧ security hT.isTree r ≤ security hT'.isTree r ∧
      (satV hT').card < (satV hT).card :=
  have := rk_succ hT.isTree (pch hu₀).1; swap_master hT hu hw hne hrank hu₀ hw₀
    (anc_disj hT hu hw hne hrank hu₀ hw₀ hanc) (Or.inl (by omega))
/-- Switching equal-rank saturated `u, w` when `IsAncestor r u₀ w₀`, `R_T(w₁) < R_T(u)`, and
`u₀ = r ∨ R_T(treeParent r u₀) ≤ 2 + R_T(w₁)` weakly increases security and strictly reduces
`|saturatedVertices|`. -/
theorem switching_ancestor_gt_sibling_parent_le {r u w u₀ w₀ u₁ w₁ : V} (hT : PBT T r)
    (hu : sat hT u) (hw : sat hT w) (hne : u ≠ w) (hrank : rk hT.isTree r u = rk hT.isTree r w)
    (hu₀ : ch hT.isTree r u₀ = {u, u₁}) (hw₀ : ch hT.isTree r w₀ = {w, w₁})
    (hanc : anc hT.isTree r u₀ w₀) (hsib : rk hT.isTree r w₁ < rk hT.isTree r u)
    (hpar : u₀ = r ∨ rk hT.isTree r (par hT.isTree r u₀) ≤ 2 + rk hT.isTree r w₁) :
    ∃ hT' : PBT (rew T {s(u, u₀), s(w₁, w₀)} {s(u, w₀), s(w₁, u₀)}) r,
      nLeaves hT'.isTree r = nLeaves hT.isTree r ∧ security hT.isTree r ≤ security hT'.isTree r ∧
      (satV hT').card < (satV hT).card := swap_master hT hu hw hne hrank hu₀ hw₀
  (anc_disj hT hu hw hne hrank hu₀ hw₀ hanc) (Or.inr ⟨hsib, hpar⟩)
end SubtreeSwapSwitching

/-! ### 3. Path-Insertion Switching Lemmas and Exhaustive Switching Step -/
section PathInsertionSwitching
variable {V : Type*} [Fintype V] {T : SG V}
/-- Minimal path index `s` (`1 ≤ s < p.length`) where `R_T(p.getVert (s + 1)) ≤ R_T(w₁)` when
`R_T(w₁) < R_T(p.getVert 1)` and `R_T(w₁) < R_T(p.getVert i)` fails on `Icc 1 p.length`. -/
theorem exists_min_internal_insert_index {r u₀ w₁ : V} (hT : PBT T r) {p : T.Walk u₀ r}
    (hv1 : rk hT.isTree r w₁ < rk hT.isTree r (p.getVert 1))
    (hnotall : ¬∀ i ∈ Finset.Icc 1 p.length, rk hT.isTree r w₁ < rk hT.isTree r (p.getVert i)) :
    ∃ s : ℕ, 1 ≤ s ∧ s < p.length ∧ (∀ i ∈ Finset.Icc 1 s,
      rk hT.isTree r w₁ < rk hT.isTree r (p.getVert i)) ∧
      rk hT.isTree r (p.getVert (s + 1)) ≤ rk hT.isTree r w₁ := by
  classical
  have hex : ∃ k, k ∈ Finset.Icc 1 p.length ∧ rk hT.isTree r (p.getVert k) ≤ rk hT.isTree r w₁ :=
    by push Not at hnotall; exact hnotall
  obtain ⟨hk_mem, hk_le⟩ := Nat.find_spec hex; set k := Nat.find hex; rw [icc] at hk_mem
  have : 1 < k := by by_contra h; rw [show k = 1 by omega] at hk_le; omega
  refine ⟨k - 1, by omega, by omega, fun i hi ↦ by_contra fun _ ↦ ?_,
    by rw [Nat.sub_add_cancel (by omega)]; exact hk_le⟩
  rw [icc] at hi; exact Nat.find_min hex (m := i) (by omega) ⟨icc.mpr ⟨hi.1, by omega⟩, by omega⟩
private def InsertPost {r : V} (hT : PBT T r) (T' : SG V) (r' u w : V) : Prop :=
  ∃ hT' : PBT T' r', nLeaves hT'.isTree r' = nLeaves hT.isTree r ∧
    security hT.isTree r ≤ security hT'.isTree r' ∧ ((satV hT').card < (satV hT).card ∨
    (satV hT' = satV hT ∧ (∀ z ∈ satV hT, rk hT'.isTree r' z = rk hT.isTree r z) ∧
    T'.dist u w < T.dist u w))
private lemma anc_wp {r u w u₀ w₀ u₁ w₁ w_p : V} (hT : PBT T r) (hu : sat hT u) (hw : sat hT w)
    (hne : u ≠ w) (hrank : rk hT.isTree r u = rk hT.isTree r w)
    (hu₀ : ch hT.isTree r u₀ = {u, u₁}) (hw₀ : ch hT.isTree r w₀ = {w, w₁})
    (hanc : anc hT.isTree r u₀ w₀) (hw_p : hT.isTree.IsChild r w_p w₀) :
    u₀ ≠ w₀ ∧ anc hT.isTree r u₀ w_p := by
  have hp_ne := parent_ne_of_isSaturatedVertex_eq_rank hT hu hw hne hrank (pch hu₀).1 (pch hw₀).1
  have := (hT.isTree.isAncestor_iff_eq_or_isAncestor_treeParent hw_p.ne_root).mp hanc
  exact ⟨hp_ne, by rwa [par_of hT.isTree hw_p, or_iff_right hp_ne] at this⟩
private theorem insert_finish {r r' u w u₀ w₀ u₁ w₁ w_p : V} {del add : Set (Sym2 V)}
    (hT : PBT T r) (hu : sat hT u) (hw : sat hT w) (hne : u ≠ w)
    (hrank : rk hT.isTree r u = rk hT.isTree r w) (hu₀ : ch hT.isTree r u₀ = {u, u₁})
    (hw₀ : ch hT.isTree r w₀ = {w, w₁}) (hanc : anc hT.isTree r u₀ w₀)
    (hw_p : hT.isTree.IsChild r w_p w₀) (hT' : (rew T del add).IsTree) (S : Set V)
    (hS : ∀ y ∈ S, anc hT.isTree r y w₀ ∧ ∃ c₁ c₂, c₁ ≠ c₂ ∧ ch hT' r' y = {c₁, c₂} ∧
      rk hT.isTree r y ≤ 1 + rk hT.isTree r c₁ ∧ rk hT.isTree r y ≤ 1 + rk hT.isTree r c₂)
    (hother : ∀ y, y ∉ S → ch hT' r' y = ch hT.isTree r y)
    (hdel_avoid : ∀ a b, T.dist r u₀ ≤ T.dist r a → T.dist r u₀ ≤ T.dist r b →
      a ≠ w₀ → b ≠ w₀ → s(a, b) ∉ del) (hadd_wpw : s(w_p, w) ∈ add) :
    InsertPost hT (rew T del add) r' u w := by
  let T' := rew T del add; let ht := hT.isTree; have huc := (pch hu₀).1; have hwc := (pch hw₀).1
  obtain ⟨hp_ne, hu₀_wp⟩ := anc_wp hT hu hw hne hrank hu₀ hw₀ hanc hw_p
  set hP' : PBT T' r' := proper_of_ch hT hT' S
    (fun y hy ↦ let ⟨_, c₁, c₂, h1, h2, _⟩ := hS y hy; ⟨c₁, c₂, h1, h2⟩) hother
  have hleaves : rootedLeaves hP'.isTree r' = rootedLeaves ht r := leaves_eq_ch ht hP'.isTree S
    (fun y hy ↦ by
      obtain ⟨hyw₀, c₁, c₂, _, hch, _⟩ := hS y hy; refine ⟨fun hl ↦ ?_, c₁, c₂, hch⟩
      obtain ⟨d, ⟨hyd, -⟩, -⟩ := (ht.mem_sector_ne_iff_existsUnique_child (o := r) (u := y)
        (v := w)).mp ⟨atrans ht hyw₀ hwc.isAncestor, fun h ↦ nsec ht hwc (h ▸ hyw₀)⟩
      exact (isRootedLeaf_iff ht).mp hl d hyd) hother
  have hsec_le : security ht r ≤ security hP'.isTree r' := by
    rw [security_def, security_def]; refine Finset.sum_le_sum fun v _ ↦
      le_protectionNumber_of_step_le hP'.isTree r' (rk ht r) (fun x hx ↦ by
        rw [protectionNumber_eq_zero_iff, ← mrl_iff, ← hleaves, mrl_iff]; exact hx)
      (fun x _ c hc ↦ by
        change c ∈ ch hT' r' x at hc; by_cases hxS : x ∈ S
        · obtain ⟨_, _, _, _, hxch, hle₁, hle₂⟩ := hS x hxS; rw [hxch] at hc
          exact (mem2.mp hc).elim (· ▸ hle₁) (· ▸ hle₂)
        · rw [hother x hxS] at hc; exact rk_succ ht hc) v
  have hpres : ∀ z ∈ satV hT, comp hP' z ∧ rk hP'.isTree r' z = rk ht r z ∧
      ldesc hP'.isTree r' z = ldesc ht r z := fun z hz ↦ by
    have hzs := (msat_iff hT).mp hz; exact pres_sat hT hP' hzs fun x hx ↦ hother x fun hxS ↦
      ((sat_iff hT).mp hw).2 z (atrans ht (atrans ht hx (hS x hxS).1) hwc.isAncestor)
        (fun hzw ↦ nsec ht hwc (hzw ▸ atrans ht hx (hS x hxS).1)) ((sat_iff hT).mp hzs).1
  obtain ⟨_, heq_c⟩ := card_sat_le hP' (satV hT) (fun z hz ↦ (hpres z hz).1) fun x hx ↦ by
    rw [hleaves, mrl_iff] at hx; obtain ⟨z, ⟨hzs, hza⟩, -⟩ := exU_sat hT hx; have hzm :=
      (msat_iff hT).mpr hzs; exact ⟨z, hzm, (hpres z hzm).2.2 ▸ (mld_iff ht).mpr ⟨hza, hx⟩⟩
  refine ⟨hP', by rw [numRootedLeaves_def, numRootedLeaves_def, hleaves], hsec_le, ?_⟩
  by_cases hlt : (satV hP').card < (satV hT).card; · exact Or.inl hlt
  refine Or.inr ⟨heq_c (by omega), fun z hz ↦ (hpres z hz).2.1, ?_⟩
  have := cdist huc; have := cdist hw_p; have := cdist hwc; have := (dsum ht).mp hu₀_wp
  have hduw : T.dist u w = T.dist u₀ w_p + 3 := by
    have huns : u ∉ (ht.uniquePath u₀ w).support := fun hm ↦ dabs (disj_sat hT hu hw hne)
      (by rw [IsTree.mem_sector_iff, IsTree.isAncestor_def, ← ht.uniquePath_append_of_mem_support
            (atrans ht hanc hwc.isAncestor), Walk.mem_support_append_iff]; exact Or.inr hm)
      (ssec ht r w)
    have hqp := (Walk.cons_isPath_iff huc.adj.symm _).mpr ⟨ht.uniquePath_isPath u₀ w, huns⟩
    have := (dsum ht).mp (atrans ht hanc hwc.isAncestor); rw [← ulen ht u w,
      ← ht.uniquePath_eq_of_isPath hqp]; simp only [Walk.length_cons, ulen ht]; omega
  have hsb : ∀ {x}, x ∈ (ht.uniquePath u₀ w_p).support → T.dist r u₀ ≤ T.dist r x ∧
      T.dist r x ≤ T.dist r w_p := fun {x} hx ↦ by
    have hs : x ∈ (ht.uniquePath r w_p).support := by
      rw [← ht.uniquePath_append_of_mem_support hu₀_wp, Walk.mem_support_append_iff]
      exact Or.inr hx
    have := ht.dist_add_dist_eq_of_mem_uniquePath_support hx
    have := ht.dist_add_dist_eq_of_mem_uniquePath_support hs; omega
  obtain ⟨q_mid, hql⟩ := walk_lift (del := del) (add := add) (ht.uniquePath u₀ w_p)
    fun x hx y hy _ ↦ let ⟨hx1, hx2⟩ := hsb hx; let ⟨hy1, hy2⟩ := hsb hy
      hdel_avoid x y hx1 hy1 (ndist T r (by omega)) (ndist T r (by omega))
  have hunw₀ : u ≠ w₀ := fun h ↦ dabs (disj_sat hT hu hw hne) (h ▸ hwc.isAncestor) (ssec ht r w)
  have huu₀ : T'.Adj u u₀ := (rewireEdges_adj T del add).mpr
    (Or.inl ⟨huc.adj.symm, hdel_avoid u u₀ (by omega) le_rfl hunw₀ hp_ne⟩)
  have hwpw : T'.Adj w_p w :=
    (rewireEdges_adj T del add).mpr (Or.inr ⟨hadd_wpw, ndist T r (by omega)⟩)
  have hld := dist_le ((Walk.cons huu₀ q_mid).concat hwpw)
  simp only [Walk.length_concat, Walk.length_cons, hql, ulen ht] at hld
  exact lt_of_le_of_lt hld (by omega)
/-- Internal path-insertion switching surgery (`1 ≤ s < p.length`): subdividing `v_{s+1} v_s` by
`w₀` and contracting `w_p w₀ w` to `w_p w` weakly increases security and strictly decreases
`(|saturatedVertices|, dist u w)`. -/
theorem switching_ancestor_internal_insert {r u w u₀ w₀ u₁ w₁ w_p : V} (hT : PBT T r)
    (hu : sat hT u) (hw : sat hT w) (hne : u ≠ w) (hrank : rk hT.isTree r u = rk hT.isTree r w)
    (hu₀ : ch hT.isTree r u₀ = {u, u₁}) (hw₀ : ch hT.isTree r w₀ = {w, w₁})
    (hanc : anc hT.isTree r u₀ w₀) (hw_p : hT.isTree.IsChild r w_p w₀)
    (hsib : rk hT.isTree r w₁ < rk hT.isTree r u) {p : T.Walk u₀ r} (hp : p.IsPath) {s : ℕ}
    (hs1 : 1 ≤ s) (hst : s < p.length)
    (hgt : ∀ i ∈ Finset.Icc 1 s, rk hT.isTree r w₁ < rk hT.isTree r (p.getVert i))
    (hle : rk hT.isTree r (p.getVert (s + 1)) ≤ rk hT.isTree r w₁) :
    let vs := p.getVert s; let vs1 := p.getVert (s + 1)
    let T' := rew T {s(w₀, w), s(w_p, w₀), s(vs1, vs)} {s(vs1, w₀), s(vs, w₀), s(w_p, w)}
    ∃ hT' : PBT T' r, nLeaves hT'.isTree r = nLeaves hT.isTree r ∧
      security hT.isTree r ≤ security hT'.isTree r ∧ ((satV hT').card < (satV hT).card ∨
      (satV hT' = satV hT ∧ (∀ z ∈ satV hT, rk hT'.isTree r z = rk hT.isTree r z) ∧
      T'.dist u w < T.dist u w)) := by
  classical
  set vs := p.getVert s; set vs1 := p.getVert (s + 1); let ht := hT.isTree
  obtain ⟨-, -, hpd, hpc, hpa⟩ := path_props ht hp; have hwc := (pch hw₀).1
  obtain ⟨_, hu₀_wp⟩ := anc_wp hT hu hw hne hrank hu₀ hw₀ hanc hw_p
  have hvsc : ht.IsChild r vs1 vs := hpc s hst; have hvswp : anc ht r vs w_p :=
    atrans ht (by simpa using hpa (Nat.zero_le s) hst.le) hu₀_wp
  have hvsw₀ := atrans ht hvswp hw_p.isAncestor
  have hd_vs1 : T.dist r vs1 = p.length - (s + 1) := hpd (s + 1) hst
  have hd_vs : T.dist r vs = p.length - s := hpd s hst.le
  have hd_u₀ : T.dist r u₀ = p.length := by simpa using hpd 0 (Nat.zero_le _)
  have := (dsum ht).mp hu₀_wp; have := cdist hw_p; have := cdist hwc
  have hw₀_rk : rk ht r w₀ = 1 + rk ht r w₁ := by rw [rk_min ht hw₀]; omega
  have hvs_nw₀ : vs ≠ w₀ := ndist T r (by omega); have hw_nw₀ : w ≠ w₀ := ndist T r (by omega)
  have hw_nvs : w ≠ vs := ndist T r (by omega); set f : V → V := fun x ↦
    if x = w₀ then vs1 else if x = vs then w₀ else if x = w then w_p else par ht r x
  have hr_vs1 : ∃ k, f^[k] vs1 = r := reach_anc ht (ht.isAncestor_root r vs1) fun z _ hzv _ ↦ by
    have hns := nsec ht hvsc; simp [f, show z ≠ w₀ from fun h ↦ hns (atrans ht hvsw₀ (h ▸ hzv)),
      show z ≠ vs from fun h ↦ hns (h ▸ hzv), show z ≠ w from fun h ↦ hns (atrans ht hvsw₀
      (atrans ht hwc.isAncestor (h ▸ hzv)))]
  have hr_w₀ := rstep w₀ (by simp only [f, ↓reduceIte]) hr_vs1
  have hr_wp := rtrans (reach_anc ht hvswp fun z _ hzwp hzv ↦ by
    have hnw := nsec ht hw_p; simp [f, show z ≠ w₀ from fun h ↦ hnw (h ▸ hzwp), show z ≠ vs from
      hzv, show z ≠ w from fun h ↦ hnw (atrans ht hwc.isAncestor (h ▸ hzwp))])
    (rstep vs (by simp only [f, hvs_nw₀, ↓reduceIte]) hr_w₀)
  have hDA : ∀ x ∈ ({w, w₀, vs} : Set V), x ≠ r := by
    rintro x (rfl | rfl | rfl); exacts [hwc.ne_root, hw_p.ne_root, hvsc.ne_root]
  have htw := par_of ht hwc; have htw₀ := par_of ht hw_p; have htvs := par_of ht hvsc
  obtain ⟨hT', hch⟩ := rewire_ch ht (r' := r) (f := f) (D := {w, w₀, vs}) (A := {w, w₀, vs})
    (del := {s(w₀, w), s(w_p, w₀), s(vs1, vs)}) (add := {s(vs1, w₀), s(vs, w₀), s(w_p, w)}) hDA
    (fun e ↦ by simp only [mem3, exists_eq_or_imp, exists_eq_left, htw, htw₀, htvs]) hDA
    (fun e ↦ by simp only [mem3, exists_eq_or_imp, exists_eq_left, f, ↓reduceIte, hvs_nw₀,
      hw_nw₀, hw_nvs, Sym2.eq_swap (a := vs)]; tauto) (fun _ ↦ Iff.rfl)
    (fun x _ hxD ↦ let ⟨h1, h2, h3⟩ := nmem3 hxD; by simp [f, h1, h2, h3]) ⟨0, rfl⟩ (by
      rintro x (h1 | h2 | h3); exacts [h1 ▸ by simpa [f, hw_nw₀, hw_nvs] using hr_wp,
        h2 ▸ by simpa [f] using hr_vs1, h3 ▸ by simpa [f, hvs_nw₀] using hr_w₀])
  have h12 : vs1 ≠ w₀ := ndist T r (by omega); have h13 : vs1 ≠ w_p := ndist T r (by omega)
  have h23 : w₀ ≠ w_p := ndist T r (by omega); have hD_inj : Set.InjOn (par ht r) {w, w₀, vs} :=
    inj3 (by rw [htw, htw₀]; exact h23) (by rw [htw, htvs]; exact h12.symm)
      (by rw [htw₀, htvs]; exact h13.symm)
  have hA_inj : Set.InjOn f {w, w₀, vs} := inj3 (by simp [f, hw_nw₀, hw_nvs, h13.symm])
    (by simp [f, hw_nw₀, hw_nvs, hvs_nw₀, h23.symm]) (by simp [f, hvs_nw₀, h12])
  have hvs_gt : rk ht r w₁ < rk ht r vs := hgt s (icc.mpr ⟨hs1, le_rfl⟩); have := rk_succ ht hw_p
  let mkAt (y d a : V) (hd : ht.IsChild r y d) (hdD : d ∈ ({w, w₀, vs} : Set V))
      (haA : a ∈ ({w, w₀, vs} : Set V)) (hpa : f a = y) (hrk : rk ht r y ≤ 1 + rk ht r a) :=
    rewire_at hT (fun _ ↦ Iff.rfl) hD_inj hA_inj (hch y) hd a hdD haA hpa hrk
  refine insert_finish hT hu hw hne hrank hu₀ hw₀ hanc hw_p hT' {vs1, w₀, w_p} (fun y hy ↦ ?_)
    (fun y hy ↦ ?_) (fun a b ha _ haw₀ hbw₀ ↦ ?_) (Or.inr (Or.inr rfl))
  · rcases mem3.mp hy with hy1 | hy2 | hy3
    · rw [hy1]; exact ⟨atrans ht hvsc.isAncestor hvsw₀, mkAt vs1 vs w₀ hvsc (by simp) (by simp)
        (by simp only [f, ↓reduceIte]) (by omega)⟩
    · rw [hy2]; exact ⟨ht.isAncestor_refl r w₀, mkAt w₀ w vs hwc (by simp) (by simp)
        (by simp only [f, hvs_nw₀, ↓reduceIte]) (by omega)⟩
    · rw [hy3]; exact ⟨hw_p.isAncestor, mkAt w_p w₀ w hw_p (by simp) (by simp)
        (by simp only [f, hw_nw₀, hw_nvs, ↓reduceIte]) (by omega)⟩
  · obtain ⟨h1, h2, h3⟩ := nmem3 hy; exact (hch y).trans (sdiff_self ht
      (by rintro x (rfl | rfl | rfl)
          exacts [by simp [htw, h2.symm], by simp [htw₀, h3.symm], by simp [htvs, h1.symm]])
      (by rintro x (rfl | rfl | rfl)
          exacts [by simp [f, hw_nw₀, hw_nvs, h3.symm], by simp [f, h1.symm],
            by simp [f, hvs_nw₀, h2.symm]]))
  · simp only [mem3, Sym2.eq_iff]
    rintro ((⟨h, _⟩ | ⟨_, h⟩) | (⟨_, h⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩))
    exacts [haw₀ h, hbw₀ h, hbw₀ h, haw₀ h, by rw [h] at ha; omega, by rw [h] at ha; omega]
/-- Above-root path-insertion switching surgery (`∀ i ∈ Icc 1 p.length, R_T(w₁) < R_T(v_i)`):
making `w₀` the new root above `r` and contracting `w_p w₀ w` to `w_p w` weakly increases security
and strictly decreases `(|saturatedVertices|, dist u w)`. -/
theorem switching_ancestor_above_root_insert {r u w u₀ w₀ u₁ w₁ w_p : V} (hT : PBT T r)
    (hu : sat hT u) (hw : sat hT w) (hne : u ≠ w) (hrank : rk hT.isTree r u = rk hT.isTree r w)
    (hu₀ : ch hT.isTree r u₀ = {u, u₁}) (hw₀ : ch hT.isTree r w₀ = {w, w₁})
    (hanc : anc hT.isTree r u₀ w₀) (hw_p : hT.isTree.IsChild r w_p w₀)
    (hsib : rk hT.isTree r w₁ < rk hT.isTree r u) (hu₀_ne : u₀ ≠ r) {p : T.Walk u₀ r}
    (hp : p.IsPath)
    (hall : ∀ i ∈ Finset.Icc 1 p.length, rk hT.isTree r w₁ < rk hT.isTree r (p.getVert i)) :
    let T' := rew T {s(w₀, w), s(w_p, w₀)} {s(w₀, r), s(w_p, w)}
    ∃ hT' : PBT T' w₀, nLeaves hT'.isTree w₀ = nLeaves hT.isTree r ∧
      security hT.isTree r ≤ security hT'.isTree w₀ ∧ ((satV hT').card < (satV hT).card ∨
      (satV hT' = satV hT ∧ (∀ z ∈ satV hT, rk hT'.isTree w₀ z = rk hT.isTree r z) ∧
      T'.dist u w < T.dist u w)) := by
  classical
  let ht := hT.isTree; have hwc := (pch hw₀).1
  obtain ⟨hp_len, hp_end, -, -, -⟩ := path_props ht hp
  have hp_pos : 1 ≤ p.length := by have := ht.connected.pos_dist_of_ne hu₀_ne; omega
  have hr_gt : rk ht r w₁ < rk ht r r := by
    simpa [hp_end] using hall p.length (icc.mpr ⟨hp_pos, le_rfl⟩)
  have := cdist hw_p; have := cdist hwc
  have hw₀_rk : rk ht r w₀ = 1 + rk ht r w₁ := by rw [rk_min ht hw₀]; omega
  have hw_nw₀ : w ≠ w₀ := ndist T r (by omega)
  set f : V → V := fun x ↦ if x = r then w₀ else if x = w then w_p else par ht r x
  have hr_r : ∃ k, f^[k] r = w₀ := ⟨1, by simp only [Function.iterate_one, f, ↓reduceIte]⟩
  have hr_wp := rtrans (reach_anc ht (ht.isAncestor_root r w_p) fun z _ hzwp hzr ↦ by
    simp [f, hzr, show z ≠ w from fun h ↦ nsec ht hw_p (atrans ht hwc.isAncestor (h ▸ hzwp))]) hr_r
  have hkeep : ∀ x : V, (x ≠ w₀ ∧ x ∉ ({r, w} : Set V)) ↔ (x ≠ r ∧ x ∉ ({w, w₀} : Set V)) :=
    fun x ↦ by simp only [mem2, not_or]; tauto
  have htw := par_of ht hwc; have htw₀ := par_of ht hw_p
  obtain ⟨hT', hch⟩ := rewire_ch ht (r' := w₀) (f := f) (D := {w, w₀}) (A := {r, w})
    (del := {s(w₀, w), s(w_p, w₀)}) (add := {s(w₀, r), s(w_p, w)})
    (by rintro x (rfl | rfl); exacts [hwc.ne_root, hw_p.ne_root])
    (fun e ↦ by simp only [mem2, exists_eq_or_imp, exists_eq_left, htw, htw₀])
    (by rintro x (rfl | rfl); exacts [hw_p.ne_root.symm, hw_nw₀])
    (fun e ↦ by simp only [mem2, exists_eq_or_imp, exists_eq_left, f, ↓reduceIte, hwc.ne_root])
    hkeep (fun x hxr hxD ↦ by simp [f, hxr, (nmem2 hxD).1]) hr_r
    (by rintro x (rfl | rfl)
        exacts [⟨0, by simp only [Function.iterate_zero_apply, f, ↓reduceIte]⟩,
          by simpa [f, hwc.ne_root] using hr_wp])
  have h12 : w₀ ≠ w_p := ndist T r (by omega)
  have hD_inj : Set.InjOn (par ht r) {w, w₀} := inj2 (by rw [htw, htw₀]; exact h12)
  have hA_inj : Set.InjOn f {r, w} := inj2 (by simp [f, hwc.ne_root, h12])
  have := rk_succ ht hw_p
  let mkAt (y d a : V) (hd : ht.IsChild r y d) (hdD : d ∈ ({w, w₀} : Set V))
      (haA : a ∈ ({r, w} : Set V)) (hpa : f a = y) (hrk : rk ht r y ≤ 1 + rk ht r a) :=
    rewire_at hT hkeep hD_inj hA_inj (hch y) hd a hdD haA hpa hrk
  refine insert_finish hT hu hw hne hrank hu₀ hw₀ hanc hw_p hT' {w₀, w_p} (fun y hy ↦ ?_)
    (fun y hy ↦ ?_) (fun a b _ _ haw₀ hbw₀ ↦ ?_) (Or.inr rfl)
  · rcases mem2.mp hy with hy1 | hy2
    · rw [hy1]; exact ⟨ht.isAncestor_refl r w₀, mkAt w₀ w r hwc (by simp) (by simp)
        (by simp only [f, ↓reduceIte]) (by omega)⟩
    · rw [hy2]; exact ⟨hw_p.isAncestor, mkAt w_p w₀ w hw_p (by simp) (by simp)
        (by simp only [f, hwc.ne_root, ↓reduceIte]) (by omega)⟩
  · obtain ⟨h1, h2⟩ := nmem2 hy; exact (hch y).trans (sdiff_self ht
      (by rintro x (rfl | rfl); exacts [by simp [htw, h1.symm], by simp [htw₀, h2.symm]])
      (by rintro x (rfl | rfl); exacts [by simp [f, h1.symm], by simp [f, hwc.ne_root, h2.symm]]))
  · simp only [mem2, Sym2.eq_iff]
    rintro ((⟨h, _⟩ | ⟨_, h⟩) | (⟨_, h⟩ | ⟨h, _⟩)); exacts [haw₀ h, hbw₀ h, hbw₀ h, haw₀ h]
/-- Exhaustive switching step: for any two distinct equal-rank saturated vertices `u ≠ w` in a
finite proper binary tree `(T, r)`, there exists a proper binary tree `(T', r')` on `V` with the
same `numRootedLeaves`, weakly larger `security`, and strictly smaller lexicographic complexity
`(card (saturatedVertices _), dist u w)`. -/
theorem exists_switching_step_of_saturated_eq_rank {r u w : V} (hT : PBT T r) (hu : sat hT u)
    (hw : sat hT w) (hne : u ≠ w) (hrank : rk hT.isTree r u = rk hT.isTree r w) :
    ∃ (T' : SG V) (r' : V) (hT' : PBT T' r'),
      nLeaves hT'.isTree r' = nLeaves hT.isTree r ∧
      security hT.isTree r ≤ security hT'.isTree r' ∧ ((satV hT').card < (satV hT).card ∨
      (satV hT' = satV hT ∧ (∀ z ∈ satV hT, rk hT'.isTree r' z = rk hT.isTree r z) ∧
      T'.dist u w < T.dist u w)) := by
  let ht := hT.isTree
  let lift {T' : SG V} {u' w' : V} (h : ∃ hT' : PBT T' r, nLeaves hT'.isTree r = nLeaves ht r ∧
      security ht r ≤ security hT'.isTree r ∧ (satV hT').card < (satV hT).card) :
      ∃ T'' r'', InsertPost hT T'' r'' u' w' :=
    let ⟨hT', h1, h2, h3⟩ := h; ⟨T', r, hT', h1, h2, Or.inl h3⟩
  have hanc_step : ∀ {u w u₀ w₀ u₁ w₁ : V}, sat hT u → sat hT w → u ≠ w → rk ht r u = rk ht r w →
      ch ht r u₀ = {u, u₁} → ch ht r w₀ = {w, w₁} → anc ht r u₀ w₀ →
      ∃ T' r', InsertPost hT T' r' u w := fun {u w u₀ w₀ u₁ w₁} hu hw hne hrank hu₀ hw₀ ha ↦
    if hsib : rk ht r u ≤ rk ht r w₁ then
      lift (switching_ancestor_le_sibling hT hu hw hne hrank hu₀ hw₀ ha hsib)
    else by
      have hsib' : rk ht r w₁ < rk ht r u := by omega
      by_cases hpar : u₀ = r ∨ rk ht r (par ht r u₀) ≤ 2 + rk ht r w₁
      · exact lift
          (switching_ancestor_gt_sibling_parent_le hT hu hw hne hrank hu₀ hw₀ ha hsib' hpar)
      · push Not at hpar; obtain ⟨hu₀_ne, _⟩ := hpar
        let p := ht.uniquePath u₀ r; have hp := ht.uniquePath_isPath u₀ r
        obtain ⟨-, -, -, hp_c, -⟩ := path_props ht hp
        have hp_pos := ulen ht u₀ r ▸ ht.connected.pos_dist_of_ne hu₀_ne
        have hv1_eq : p.getVert 1 = par ht r u₀ := (par_of ht (by simpa using hp_c 0 hp_pos)).symm
        have hv1_gt : rk ht r w₁ < rk ht r (p.getVert 1) := by rw [hv1_eq]; omega
        have hp_ne :=
          parent_ne_of_isSaturatedVertex_eq_rank hT hu hw hne hrank (pch hu₀).1 (pch hw₀).1
        have hw_p :=
          ht.isChild_treeParent (fun h : w₀ = r ↦ hp_ne (ht.isAncestor_root_iff.mp (h ▸ ha)))
        by_cases hall : ∀ i ∈ Finset.Icc 1 p.length, rk ht r w₁ < rk ht r (p.getVert i)
        · exact ⟨_, w₀, switching_ancestor_above_root_insert hT hu hw hne hrank hu₀ hw₀ ha hw_p
            hsib' hu₀_ne hp hall⟩
        · obtain ⟨s, hs1, hst, hgt, hle⟩ := exists_min_internal_insert_index hT hv1_gt hall
          exact ⟨_, r, switching_ancestor_internal_insert hT hu hw hne hrank hu₀ hw₀ ha hw_p
            hsib' hp hs1 hst hgt hle⟩
  obtain ⟨u₀, u₁, _, hu₀⟩ :=
    exists_parent_and_sibling_of_ne_root hT (ne_root_of_isSaturatedVertex_ne hT hu hw hne)
  obtain ⟨w₀, w₁, _, hw₀⟩ :=
    exists_parent_and_sibling_of_ne_root hT (ne_root_of_isSaturatedVertex_ne hT hw hu hne.symm)
  by_cases huw : anc ht r u₀ w₀; · exact hanc_step hu hw hne hrank hu₀ hw₀ huw
  by_cases hwu : anc ht r w₀ u₀
  · obtain ⟨T', r', hT', h1, h2, h3⟩ := hanc_step hw hu hne.symm hrank.symm hw₀ hu₀ hwu
    exact ⟨T', r', hT', h1, h2, h3.imp id fun ⟨heq, hpr, hd⟩ ↦
      ⟨heq, hpr, by rwa [T'.dist_comm, T.dist_comm] at hd⟩⟩
  · rcases le_total (rk ht r u₁) (rk ht r w₁) with h | h
    · exact lift (switching_incomparable_parents hT hu hw hne hrank hu₀ hw₀ huw hwu h)
    · exact lift (switching_incomparable_parents hT hw hu hne.symm hrank.symm hw₀ hu₀ hwu huw h)
end PathInsertionSwitching
end Papers.arxiv_2411_19188
