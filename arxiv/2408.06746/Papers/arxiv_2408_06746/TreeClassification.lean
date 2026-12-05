module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dian Kastika Syofyan, Suhadi Wido Saputro, Edy Tri Baskoro, and Ira Apni Purwasih,
"On the locating-chromatic number of corona product of graphs", arXiv:2408.06746 (2024-08-13),
https://arxiv.org/abs/2408.06746. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2408_06746.TreeDichotomy

/-!
# Classification of Small Trees with `χ_L(T) = 3`

Supporting classification module for Section 3 of Dian Kastika Syofyan, Suhadi Wido Saputro,
Edy Tri Baskoro, and Ira Apni Purwasih, *On the locating-chromatic number of corona product of
graphs* (`locating_corona.tex`, `arXiv:2408.06746`):

Classifies every finite tree `T` on `3 ≤ n ≤ 6` vertices with `T.locatingChromaticNumber = 3`
(`tree_classified_iso`) up to isomorphism into `P_3`, `P_4`, `P_5`, `S(1,1,2)`, `P_6`,
`G_3 = S(1,2,2)`, `S(1,1,3)`, or `D(2,2)`.

## Main declarations

- `Papers.arxiv_2408_06746.tree_classified_iso`

## Source correspondence

- Section 3, Theorem (L277–310): supporting tree classification `tree_classified_iso`.

## Formalization Notes

None in this module (see `TreeCorona.lean` and `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2408_06746

open SimpleGraph

/-! ### 1. Classification of Small Trees with `χ_L(T) = 3` -/

section TreeClassification

private lemma isTree_fin_of_reach0 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (hreach : ∀ u : Fin n, G.Reachable ⟨0, hn⟩ u)
    (hcard : G.edgeFinset.card + 1 = n) : G.IsTree := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [isTree_iff_connected_and_card]
  refine ⟨⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩, ?_⟩
  simp_rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  have heq : Fintype.card G.edgeSet = G.edgeFinset.card := by
    rw [← Fintype.card_coe G.edgeFinset]
    exact Fintype.card_congr
      { toFun := fun e ↦ ⟨e.1, G.mem_edgeFinset.mpr e.2⟩
        invFun := fun e ↦ ⟨e.1, G.mem_edgeFinset.mp e.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  simpa [heq] using hcard

private lemma isTree_treeS112 : treeS112.IsTree := by
  refine isTree_fin_of_reach0 treeS112 (by decide) (fun u ↦ ?_) (by decide)
  fin_cases u
  · exact .refl _
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide)
  · exact (Adj.reachable (by decide : treeS112.Adj 0 1)).trans (Adj.reachable (by decide))

private lemma isTree_treeG3 : treeG3.IsTree := by
  refine isTree_fin_of_reach0 treeG3 (by decide) (fun u ↦ ?_) (by decide)
  fin_cases u
  · exact .refl _
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide)
  · exact (Adj.reachable (by decide : treeG3.Adj 0 1)).trans (Adj.reachable (by decide))
  · exact (Adj.reachable (by decide : treeG3.Adj 0 2)).trans (Adj.reachable (by decide))

private lemma isTree_treeS113 : treeS113.IsTree := by
  refine isTree_fin_of_reach0 treeS113 (by decide) (fun u ↦ ?_) (by decide)
  fin_cases u
  · exact .refl _
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide)
  · exact (Adj.reachable (by decide : treeS113.Adj 0 1)).trans (Adj.reachable (by decide))
  · exact (Adj.reachable (by decide : treeS113.Adj 0 1)).trans
      ((Adj.reachable (by decide : treeS113.Adj 1 4)).trans (Adj.reachable (by decide)))

private lemma isTree_treeD22 : treeD22.IsTree := by
  refine isTree_fin_of_reach0 treeD22 (by decide) (fun u ↦ ?_) (by decide)
  fin_cases u
  · exact .refl _
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide)
  · exact (Adj.reachable (by decide : treeD22.Adj 0 3)).trans (Adj.reachable (by decide))
  · exact (Adj.reachable (by decide : treeD22.Adj 0 3)).trans (Adj.reachable (by decide))

private lemma iso_of_isTree_of_inj_hom {n : ℕ} {T H : SimpleGraph (Fin n)}
    (hT : T.IsTree) (hH : H.IsTree) (f : Fin n → Fin n) (hinj : Function.Injective f)
    (hadj : ∀ ⦃a b : Fin n⦄, H.Adj a b → T.Adj (f a) (f b)) : Nonempty (T ≃g H) := by
  classical
  let e : Fin n ≃ Fin n := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  let φ : Sym2 (Fin n) → Sym2 (Fin n) := Sym2.map e
  have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
    induction x using Sym2.ind with | _ a b =>
    induction y using Sym2.ind with | _ c d =>
    change s(e a, e b) = s(e c, e d) at hxy
    rw [Sym2.eq_iff] at hxy
    rcases hxy with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [e.injective ha, e.injective hb]
    · rw [e.injective ha, e.injective hb, Sym2.eq_swap]
  have hsub : H.edgeFinset.image φ ⊆ T.edgeFinset := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    induction y using Sym2.ind with
    | _ a b =>
      rw [mem_edgeFinset] at hy ⊢
      exact hadj hy
  have hcardH : H.edgeFinset.card + 1 = n := by simpa using hH.card_edgeFinset
  have hcardT : T.edgeFinset.card + 1 = n := by simpa using hT.card_edgeFinset
  have himg : H.edgeFinset.image φ = T.edgeFinset :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ hφ_inj]; omega)
  refine ⟨Iso.symm ⟨e, fun {a b} ↦ ⟨fun hT_adj ↦ ?_, fun hH_adj ↦ hadj hH_adj⟩⟩⟩
  have hmem : s(e a, e b) ∈ H.edgeFinset.image φ := himg.symm ▸ T.mem_edgeFinset.mpr hT_adj
  obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp hmem
  induction y using Sym2.ind with
  | _ a' b' =>
    rw [mem_edgeFinset] at hy
    change s(e a', e b') = s(e a, e b) at hy_eq
    rw [Sym2.eq_iff] at hy_eq
    rcases hy_eq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [← e.injective ha, ← e.injective hb]; exact hy
    · rw [← e.injective ha, ← e.injective hb]; exact hy.symm

private lemma exists_max_dist_of_isTree {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (hn3 : 3 ≤ n) :
    ∃ u₀ v₀ : Fin n, 2 ≤ T.dist u₀ v₀ ∧ ∀ u v : Fin n, T.dist u v ≤ T.dist u₀ v₀ := by
  have hne : (Finset.univ : Finset (Fin n × Fin n)).Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
  obtain ⟨⟨u₀, v₀⟩, _, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin n × Fin n)) (fun x ↦ T.dist x.1 x.2) hne
  refine ⟨u₀, v₀, ?_, fun u v ↦ hmax (u, v) (Finset.mem_univ _)⟩
  by_contra! hlt2
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  have hab_ne : a ≠ b := Fin.ne_of_val_ne (by simp [a, b])
  have hbc_ne : b ≠ c := Fin.ne_of_val_ne (by simp [b, c])
  have hca_ne : c ≠ a := Fin.ne_of_val_ne (by simp [c, a])
  have hadj : ∀ x y : Fin n, x ≠ y → T.Adj x y := fun x y hxy ↦ by
    have hpos : 0 < T.dist x y := hT.connected.pos_dist_of_ne hxy
    have hle1 : T.dist x y ≤ 1 :=
      Nat.le_of_lt_succ (lt_of_le_of_lt (hmax (x, y) (Finset.mem_univ _)) hlt2)
    exact dist_eq_one_iff_adj.mp (by omega)
  have hab : T.Adj a b := hadj a b hab_ne
  have hbc : T.Adj b c := hadj b c hbc_ne
  have hca : T.Adj c a := hadj c a hca_ne
  let cyc : T.Walk a a := Walk.cons hab (Walk.cons hbc (Walk.cons hca .nil))
  refine hT.isAcyclic (c := cyc) ?_
  rw [Walk.isCycle_def, Walk.isTrail_def]
  refine ⟨?_, by simp [cyc], ?_⟩
  · simp [cyc, hab_ne, hbc_ne, hca_ne, hab_ne.symm, hca_ne.symm]
  · simp [cyc, hbc_ne, hab_ne.symm, hca_ne]

private lemma dist_sum_eq_of_mem_support {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u₀ v₀ : V} {p : T.Walk u₀ v₀} (hp : p.IsPath) (hlen : p.length = T.dist u₀ v₀)
    {x : V} (hx : x ∈ p.support) :
    T.dist u₀ x + T.dist x v₀ = p.length := by
  obtain ⟨p₁, p₂, _, _, happ⟩ := hp.mem_support_iff_exists_append.mp hx
  have hsum : p₁.length + p₂.length = p.length := by rw [← Walk.length_append, ← happ]
  have htri : p.length ≤ T.dist u₀ x + T.dist x v₀ :=
    hlen ▸ hT.connected.dist_triangle
  have h1 : T.dist u₀ x ≤ p₁.length := T.dist_le p₁
  have h2 : T.dist x v₀ ≤ p₂.length := T.dist_le p₂
  omega

private lemma dist_add_one_of_notMem_support_adj {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u₀ v₀ : V} {p : T.Walk u₀ v₀} (hp : p.IsPath) (hlen : p.length = T.dist u₀ v₀)
    {x y : V} (hx : x ∈ p.support) (hy : y ∉ p.support) (hxy : T.Adj x y) :
    T.dist u₀ y = T.dist u₀ x + 1 ∧ T.dist v₀ y = T.dist v₀ x + 1 := by
  have h1 : T.dist u₀ y = T.dist u₀ x + 1 := by
    rcases hT.dist_eq_dist_add_one_of_adj u₀ hxy with h | h
    · exfalso
      obtain ⟨p₁, p₂, hp₁, _, happ⟩ := hp.mem_support_iff_exists_append.mp hx
      have hsum : p₁.length + p₂.length = p.length := by rw [← Walk.length_append, ← happ]
      have htri : p.length ≤ T.dist u₀ x + T.dist x v₀ := hlen ▸ hT.connected.dist_triangle
      have hdx : T.dist u₀ x = p₁.length := by
        have ha := T.dist_le p₁; have hb := T.dist_le p₂; omega
      obtain ⟨r, _, hr_len⟩ := hT.connected.exists_path_of_dist u₀ y
      have hrcat : (r.concat hxy.symm).length = T.dist u₀ x := by
        rw [Walk.length_concat, hr_len, ← h]
      have hrcat_path : (r.concat hxy.symm).IsPath := Walk.isPath_of_length_eq_dist _ hrcat
      have heq := Subtype.mk.inj <|
        hT.isAcyclic.subsingleton_path u₀ x |>.elim ⟨_, hrcat_path⟩ ⟨p₁, hp₁⟩
      apply hy
      rw [happ, Walk.support_append]
      exact List.mem_append_left _ (by
        rw [← heq]
        exact Walk.support_subset_support_concat _ _ r.end_mem_support)
    · exact h
  have h2 : T.dist v₀ y = T.dist v₀ x + 1 := by
    rcases hT.dist_eq_dist_add_one_of_adj v₀ hxy with h | h
    · exfalso
      obtain ⟨p₁, p₂, _, hp₂, happ⟩ := hp.mem_support_iff_exists_append.mp hx
      have hsum : p₁.length + p₂.length = p.length := by rw [← Walk.length_append, ← happ]
      have htri : p.length ≤ T.dist u₀ x + T.dist x v₀ := hlen ▸ hT.connected.dist_triangle
      have hdx : T.dist x v₀ = p₂.length := by
        have ha := T.dist_le p₁; have hb := T.dist_le p₂; omega
      obtain ⟨r, _, hr_len⟩ := hT.connected.exists_path_of_dist v₀ y
      have hrcat : (r.concat hxy.symm).length = T.dist v₀ x := by
        rw [Walk.length_concat, hr_len, ← h, T.dist_comm]
      have hrcat_path : (r.concat hxy.symm).IsPath := Walk.isPath_of_length_eq_dist _ hrcat
      have heq := Subtype.mk.inj <|
        hT.isAcyclic.subsingleton_path v₀ x |>.elim ⟨_, hrcat_path⟩ ⟨p₂.reverse, hp₂.reverse⟩
      have hy_mem : y ∈ p₂.support := by
        rw [← List.mem_reverse, ← Walk.support_reverse, ← heq]
        exact Walk.support_subset_support_concat _ _ r.end_mem_support
      have hhead : p₂.support.head? = some x := by cases p₂ <;> simp
      cases hsp : p₂.support with
      | nil => simp [hsp] at hhead
      | cons hd tl =>
        rw [hsp] at hhead hy_mem
        injection hhead with hhd
        rcases List.mem_cons.mp hy_mem with rfl | htl
        · exact T.ne_of_adj hxy hhd.symm
        · apply hy
          rw [happ, Walk.support_append, hsp]
          exact List.mem_append_right _ htl
    · exact h
  exact ⟨h1, h2⟩

private lemma off_path_isLeaf_of_le_six {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (hn6 : n ≤ 6) {u₀ v₀ : Fin n} (hmax : ∀ u v : Fin n, T.dist u v ≤ T.dist u₀ v₀)
    {p : T.Walk u₀ v₀} (hp : p.IsPath) (hlen : p.length = T.dist u₀ v₀) :
    ∀ w : Fin n, w ∉ p.support →
      ∃ x ∈ p.support, 1 ≤ T.dist u₀ x ∧ T.dist u₀ x + 1 ≤ p.length ∧ T.Adj x w ∧ T.IsLeaf w := by
  have off_adj_isLeaf : ∀ {x y : Fin n}, x ∈ p.support → y ∉ p.support → T.Adj x y →
      1 ≤ T.dist u₀ x ∧ T.dist u₀ x + 1 ≤ p.length ∧ T.IsLeaf y := by
    intro x y hx hy hxy
    obtain ⟨hdu, hdv⟩ := dist_add_one_of_notMem_support_adj hT hp hlen hx hy hxy
    have hsum := dist_sum_eq_of_mem_support hT hp hlen hx
    have hsum' : T.dist u₀ x + T.dist v₀ x = p.length := by
      rw [T.dist_comm (u := v₀) (v := x)]; exact hsum
    have hmax_u : T.dist u₀ y ≤ p.length := hlen ▸ hmax u₀ y
    have hmax_v : T.dist v₀ y ≤ p.length := hlen ▸ hmax v₀ y
    have hx_lo : 1 ≤ T.dist u₀ x := by omega
    have hx_hi : T.dist u₀ x + 1 ≤ p.length := by omega
    refine ⟨hx_lo, hx_hi, x, hxy.symm, fun z hyz ↦ ?_⟩
    by_contra hzx
    obtain ⟨hzu, hzv⟩ : T.dist u₀ z = T.dist u₀ y + 1 ∧ T.dist v₀ z = T.dist v₀ y + 1 := by
      have h1 : T.dist u₀ z = T.dist u₀ y + 1 := by
        rcases hT.dist_eq_dist_add_one_of_adj u₀ hyz with h | h
        · exfalso
          obtain ⟨r, _, hr_len⟩ := hT.connected.exists_path_of_dist u₀ z
          obtain ⟨rx, _, hrx_len⟩ := hT.connected.exists_path_of_dist u₀ x
          have hrcat : (r.concat hyz.symm).length = T.dist u₀ y := by
            rw [Walk.length_concat, hr_len, ← h]
          have hrxcat : (rx.concat hxy).length = T.dist u₀ y := by
            rw [Walk.length_concat, hrx_len, hdu]
          have heq := Subtype.mk.inj <| hT.isAcyclic.subsingleton_path u₀ y |>.elim
            ⟨_, Walk.isPath_of_length_eq_dist _ hrcat⟩
            ⟨_, Walk.isPath_of_length_eq_dist _ hrxcat⟩
          have hp1 : (r.concat hyz.symm).penultimate = z := Walk.penultimate_concat _ _
          have hp2 : (rx.concat hxy).penultimate = x := Walk.penultimate_concat _ _
          rw [heq, hp2] at hp1
          exact hzx hp1.symm
        · exact h
      have h2 : T.dist v₀ z = T.dist v₀ y + 1 := by
        rcases hT.dist_eq_dist_add_one_of_adj v₀ hyz with h | h
        · exfalso
          obtain ⟨r, _, hr_len⟩ := hT.connected.exists_path_of_dist v₀ z
          obtain ⟨rx, _, hrx_len⟩ := hT.connected.exists_path_of_dist v₀ x
          have hrcat : (r.concat hyz.symm).length = T.dist v₀ y := by
            rw [Walk.length_concat, hr_len, ← h]
          have hrxcat : (rx.concat hxy).length = T.dist v₀ y := by
            rw [Walk.length_concat, hrx_len, hdv]
          have heq := Subtype.mk.inj <| hT.isAcyclic.subsingleton_path v₀ y |>.elim
            ⟨_, Walk.isPath_of_length_eq_dist _ hrcat⟩
            ⟨_, Walk.isPath_of_length_eq_dist _ hrxcat⟩
          have hp1 : (r.concat hyz.symm).penultimate = z := Walk.penultimate_concat _ _
          have hp2 : (rx.concat hxy).penultimate = x := Walk.penultimate_concat _ _
          rw [heq, hp2] at hp1
          exact hzx hp1.symm
        · exact h
      exact ⟨h1, h2⟩
    have hz_not : z ∉ p.support := fun hzp ↦ by
      have hzsum := dist_sum_eq_of_mem_support hT hp hlen hzp
      rw [T.dist_comm (u := z) (v := v₀)] at hzsum
      omega
    have hzmax_u : T.dist u₀ z ≤ p.length := hlen ▸ hmax u₀ z
    have hzmax_v : T.dist v₀ z ≤ p.length := hlen ▸ hmax v₀ z
    have h4le : 4 ≤ p.length := by omega
    have hzy : z ≠ y := (T.ne_of_adj hyz).symm
    let S : Finset (Fin n) := insert z (insert y p.support.toFinset)
    have hy_not_fin : y ∉ p.support.toFinset := by simp [hy]
    have hz_not_fin : z ∉ insert y p.support.toFinset := by simp [hzy, hz_not]
    have hS_card : S.card = p.length + 3 := by
      dsimp only [S]
      rw [Finset.card_insert_of_notMem hz_not_fin, Finset.card_insert_of_notMem hy_not_fin,
        List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support]
    have hle_n : S.card ≤ n := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ S
    omega
  intro w hw
  obtain ⟨q, hq_path, _⟩ := hT.connected.exists_path_of_dist u₀ w
  have hne0 : q.length ≠ 0 := by
    cases q with
    | nil => exact absurd p.start_mem_support hw
    | cons _ _ => simp
  have hex : ∃ k ≤ q.length, q.getVert k ∉ p.support :=
    ⟨q.length, le_rfl, by simpa using hw⟩
  let k : ℕ := Nat.find hex
  have hk_spec : k ≤ q.length ∧ q.getVert k ∉ p.support := Nat.find_spec hex
  have hk_pos : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · exfalso; apply hk_spec.2
      rw [h0, Walk.getVert_zero]
      exact p.start_mem_support
    · exact hpos
  have hk_prev : q.getVert (k - 1) ∈ p.support := by
    by_contra hnot
    have hle : k ≤ k - 1 := Nat.find_min' hex ⟨by omega, hnot⟩
    omega
  have hadj_xy : T.Adj (q.getVert (k - 1)) (q.getVert k) := by
    have hk_lt : k - 1 < q.length := by omega
    simpa [Nat.sub_add_cancel hk_pos] using q.adj_getVert_succ hk_lt
  obtain ⟨hlo, hhi, hleaf⟩ := off_adj_isLeaf hk_prev hk_spec.2 hadj_xy
  have hk_eq : k = q.length := by
    by_contra hne_len
    have hk_lt : k < q.length := by omega
    have hadj_next : T.Adj (q.getVert k) (q.getVert (k + 1)) := q.adj_getVert_succ hk_lt
    have hne_prev : q.getVert (k + 1) ≠ q.getVert (k - 1) := by
      intro heq
      have hinj := hq_path.getVert_injOn (show k + 1 ≤ q.length by omega)
        (show k - 1 ≤ q.length by omega) heq
      omega
    exact hne_prev (hleaf.eq_of_adj hadj_next hadj_xy.symm)
  have hy_eq : q.getVert k = w := by rw [hk_eq, Walk.getVert_length]
  rw [hy_eq] at hadj_xy hleaf
  exact ⟨q.getVert (k - 1), hk_prev, hlo, hhi, hadj_xy, hleaf⟩

private lemma start_end_isLeaf_of_le_six {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (hn6 : n ≤ 6) {u₀ v₀ : Fin n} (hmax : ∀ u v : Fin n, T.dist u v ≤ T.dist u₀ v₀)
    {p : T.Walk u₀ v₀} (hp : p.IsPath) (hlen : p.length = T.dist u₀ v₀) (hd2 : 2 ≤ p.length) :
    T.IsLeaf u₀ ∧ T.IsLeaf v₀ := by
  have h1 : T.IsLeaf u₀ := by
    have hadj1 : T.Adj u₀ (p.getVert 1) := by
      simpa [Walk.getVert_zero] using p.adj_getVert_succ (show 0 < p.length by omega)
    refine ⟨p.getVert 1, hadj1, fun w hw ↦ ?_⟩
    by_cases hwp : w ∈ p.support
    · have hsnd : w = p.snd := hT.isAcyclic.eq_snd_of_adj_start hp hw hwp
      have hsnd_eq : p.snd = p.getVert 1 := by
        cases p with
        | nil => simp at hd2
        | cons _ _ => simp [Walk.snd]
      exact hsnd.trans hsnd_eq
    · obtain ⟨x, hx, hlo, _, hxw, hleaf_w⟩ :=
        off_path_isLeaf_of_le_six hT hn6 hmax hp hlen w hwp
      have hxu : x = u₀ := hleaf_w.eq_of_adj hxw.symm hw.symm
      rw [hxu, T.dist_self] at hlo
      omega
  have h2 : T.IsLeaf v₀ := by
    refine ⟨p.getVert (p.length - 1), ?_, fun w hw ↦ ?_⟩
    · have := p.adj_getVert_succ (show p.length - 1 < p.length by omega)
      rw [Nat.sub_add_cancel (by omega), Walk.getVert_length] at this
      exact this.symm
    · by_cases hwp : w ∈ p.support
      · have hpen : w = p.penultimate := hT.isAcyclic.eq_penultimate_of_adj_end hp hw hwp
        exact hpen
      · obtain ⟨x, hx, _, hhi, hxw, hleaf_w⟩ :=
          off_path_isLeaf_of_le_six hT hn6 hmax hp hlen w hwp
        have hxv : x = v₀ := hleaf_w.eq_of_adj hxw.symm hw.symm
        rw [hxv, ← hlen] at hhi
        omega
  exact ⟨h1, h2⟩

private lemma getVert_dist_eq {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u₀ v₀ : V} {p : T.Walk u₀ v₀} (hp : p.IsPath) (hlen : p.length = T.dist u₀ v₀)
    {i : ℕ} (hi : i ≤ p.length) :
    T.dist u₀ (p.getVert i) = i := by
  classical
  let hsub := p.takeUntil (p.getVert i) (p.getVert_mem_support i)
  let hdrop := p.dropUntil (p.getVert i) (p.getVert_mem_support i)
  have happ : p = hsub.append hdrop := (p.take_spec (p.getVert_mem_support i)).symm
  have hsub_len : hsub.length = i := by
    have hget := p.getVert_length_takeUntil (p.getVert_mem_support i)
    exact hp.getVert_injOn (Walk.length_takeUntil_le_length _ _) hi hget
  have hsum : hsub.length + hdrop.length = p.length := by rw [← Walk.length_append, ← happ]
  have htri : p.length ≤ T.dist u₀ (p.getVert i) + T.dist (p.getVert i) v₀ :=
    hlen ▸ hT.connected.dist_triangle
  have h1 : T.dist u₀ (p.getVert i) ≤ hsub.length := T.dist_le hsub
  have h2 : T.dist (p.getVert i) v₀ ≤ hdrop.length := T.dist_le hdrop
  omega

/-- **Classification of small trees with locating-chromatic number `3`**: every finite tree on
`3 ≤ n ≤ 6` vertices with `χ_L(T) = 3` is isomorphic to one of `P_3`, `P_4`, `P_5`, `S(1,1,2)`,
`P_6`, `G_3 = S(1,2,2)`, `S(1,1,3)`, or `D(2,2)`. -/
theorem tree_classified_iso {n : ℕ} (hn3 : 3 ≤ n) (hn6 : n ≤ 6) {T : SimpleGraph (Fin n)}
    (hT : T.IsTree) (hchi : T.locatingChromaticNumber = 3) :
    (n = 3 ∧ Nonempty (T ≃g pathGraph 3)) ∨
    (n = 4 ∧ Nonempty (T ≃g pathGraph 4)) ∨
    (n = 5 ∧ (Nonempty (T ≃g pathGraph 5) ∨ Nonempty (T ≃g treeS112))) ∨
    (n = 6 ∧ (Nonempty (T ≃g pathGraph 6) ∨ Nonempty (T ≃g treeG3) ∨
      Nonempty (T ≃g treeS113) ∨ Nonempty (T ≃g treeD22))) := by
  have hleaf_bd : ∀ v : Fin n, (T.leafNeighbors v).ncard ≤ 2 := fun v ↦ by
    have hle := hT.connected.ncard_leafNeighbors_add_one_le_locatingChromaticNumber v
    omega
  obtain ⟨u₀, v₀, hd2, hmax⟩ := exists_max_dist_of_isTree hT hn3
  obtain ⟨p, hp, hp_len⟩ := hT.connected.exists_path_of_dist u₀ v₀
  let d := p.length
  have hd_eq : d = T.dist u₀ v₀ := hp_len
  have hgv : ∀ {i j : ℕ}, i ≤ d → j ≤ d → p.getVert i = p.getVert j → i = j :=
    fun hi hj hij ↦ hp.getVert_injOn hi hj hij
  have hvs_inj : Function.Injective (fun i : Fin (d + 1) ↦ p.getVert i.val) := fun i j hij ↦
    Fin.ext (hgv (Nat.lt_succ_iff.mp i.isLt) (Nat.lt_succ_iff.mp j.isLt) hij)
  have hd_le : d + 1 ≤ n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hvs_inj
  have hpath_iso : d + 1 = n → Nonempty (T ≃g pathGraph n) := fun hdn ↦ by
    refine iso_of_isTree_of_inj_hom hT (isTree_pathGraph.mpr (by omega))
      (fun i : Fin n ↦ p.getVert i.val) (fun i j hij ↦ Fin.ext (hgv (by omega) (by omega) hij))
      fun a b hab ↦ ?_
    rw [pathGraph_adj] at hab
    have ha := a.isLt; have hb := b.isLt
    have hd_len : d = p.length := rfl
    rcases hab with hab | hba
    · rw [← hab]
      exact p.adj_getVert_succ (by omega : a.val < p.length)
    · rw [← hba]
      exact (p.adj_getVert_succ (by omega : b.val < p.length)).symm
  have hd_two_contr : d = 2 → 4 ≤ n → False := fun hd2_eq hn4 ↦ by
    let c : Fin n := p.getVert 1
    have hc_u0 : T.Adj c u₀ := by
      simpa [Walk.getVert_zero] using (p.adj_getVert_succ (by omega : 0 < d)).symm
    have hc_v0 : T.Adj c v₀ := by
      have := p.adj_getVert_succ (by omega : 1 < d)
      rw [show (1 + 1 : ℕ) = d by omega, Walk.getVert_length] at this
      exact this
    obtain ⟨hu0_leaf, hv0_leaf⟩ := start_end_isLeaf_of_le_six hT hn6 hmax hp hd_eq (by omega)
    have hall : ∀ w : Fin n, w ≠ c → w ∈ T.leafNeighbors c := fun w hwc ↦ by
      by_cases hwp : w ∈ p.support
      · obtain ⟨k, hk_lt, hwk⟩ := List.mem_iff_getElem.mp hwp
        rw [Walk.support_getElem_eq_getVert] at hwk
        have hk_le : k ≤ 2 := by
          have hlen_supp : p.support.length = d + 1 := Walk.length_support p
          omega
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
        · rw [← hwk, Walk.getVert_zero]; exact ⟨hc_u0, hu0_leaf⟩
        · exfalso; apply hwc; rw [← hwk]
        · rw [← hwk, show (2 : ℕ) = d by omega, Walk.getVert_length]; exact ⟨hc_v0, hv0_leaf⟩
      · obtain ⟨x, hx, hlo, hhi, hxw, hleaf_w⟩ :=
          off_path_isLeaf_of_le_six hT hn6 hmax hp hd_eq w hwp
        have hxc : x = c := by
          obtain ⟨k, hk_lt, hxk⟩ := List.mem_iff_getElem.mp hx
          rw [Walk.support_getElem_eq_getVert] at hxk
          have hk_le : k ≤ p.length := by
            have hlen_supp : p.support.length = d + 1 := Walk.length_support p
            omega
          have hdist := getVert_dist_eq hT hp hd_eq hk_le
          rw [hxk] at hdist
          have hk1 : k = 1 := by omega
          rw [← hxk, hk1]
        exact ⟨hxc ▸ hxw, hleaf_w⟩
    have hsub_eq : T.leafNeighbors c = ({c}ᶜ : Set (Fin n)) := by
      ext w
      refine ⟨fun ⟨hcw, _⟩ ↦ (T.ne_of_adj hcw).symm, fun hwc ↦ hall w hwc⟩
    have hcard_l : (T.leafNeighbors c).ncard = n - 1 := by
      rw [hsub_eq, Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card, Fintype.card_fin]
    have := hleaf_bd c
    omega
  have hfind_off : d + 1 < n →
      ∃ w : Fin n, w ∉ p.support := fun hlt ↦ by
    by_contra! hall
    have hsurj : Function.Surjective (fun i : Fin (d + 1) ↦ p.getVert i.val) := fun w ↦ by
      obtain ⟨k, hk_lt, hwk⟩ := List.mem_iff_getElem.mp (hall w)
      rw [Walk.support_getElem_eq_getVert] at hwk
      have hlen_supp : p.support.length = d + 1 := Walk.length_support p
      exact ⟨⟨k, by omega⟩, hwk⟩
    have hle := Fintype.card_le_of_surjective _ hsurj
    simp only [Fintype.card_fin] at hle
    omega
  rcases (by omega : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6) with rfl | rfl | rfl | rfl
  · left
    have hd_eq2 : d = 2 := by omega
    exact ⟨rfl, hpath_iso (by omega)⟩
  · right; left
    rcases (by omega : d = 2 ∨ d = 3) with hd2' | hd3
    · exact (hd_two_contr hd2' (by omega)).elim
    · exact ⟨rfl, hpath_iso (by omega)⟩
  · right; right; left
    rcases (by omega : d = 2 ∨ d = 3 ∨ d = 4) with hd2' | hd3 | hd4
    · exact (hd_two_contr hd2' (by omega)).elim
    · refine ⟨rfl, Or.inr ?_⟩
      obtain ⟨w, hw⟩ := hfind_off (by omega)
      obtain ⟨x, hx, hlo, hhi, hxw, _⟩ := off_path_isLeaf_of_le_six hT hn6 hmax hp hd_eq w hw
      obtain ⟨k, hk_lt, hxk⟩ := List.mem_iff_getElem.mp hx
      rw [Walk.support_getElem_eq_getVert] at hxk
      have hlen_supp : p.support.length = d + 1 := Walk.length_support p
      have hk_le : k ≤ p.length := by omega
      have hdist := getVert_dist_eq hT hp hd_eq hk_le
      rw [hxk] at hdist
      have hneq_w : ∀ i ≤ 3, p.getVert i ≠ w := fun i hi_le h ↦
        hw (h ▸ p.getVert_mem_support i)
      have he01 : T.Adj (p.getVert 0) (p.getVert 1) := p.adj_getVert_succ (by omega)
      have he12 : T.Adj (p.getVert 1) (p.getVert 2) := p.adj_getVert_succ (by omega)
      have he23 : T.Adj (p.getVert 2) (p.getVert 3) := p.adj_getVert_succ (by omega)
      let g : Fin 5 → Fin 5
        | 0 => p.getVert 0 | 1 => p.getVert 1 | 2 => p.getVert 2
        | 3 => p.getVert 3 | 4 => w
      have hg_inj : Function.Injective g := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> dsimp only [g] at hab <;> first
          | rfl
          | exact absurd hab (hneq_w _ (by omega))
          | exact absurd hab.symm (hneq_w _ (by omega))
          | exact absurd (hgv (by omega) (by omega) hab) (by omega)
      rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
      · let π : Fin 5 → Fin 5 | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 4 | 4 => 3
        refine iso_of_isTree_of_inj_hom hT isTree_treeS112 (g ∘ π)
          (hg_inj.comp (by intro a b h; revert a b h; decide)) fun a b hab ↦ ?_
        fin_cases a <;> fin_cases b <;> try exact absurd hab (by decide)
        · exact he12
        · exact he01.symm
        · dsimp only [Function.comp_apply, π, g]; rw [hxk]; exact hxw
        · exact he12.symm
        · exact he23
        · exact he01
        · dsimp only [Function.comp_apply, π, g]; rw [hxk]; exact hxw.symm
        · exact he23.symm
      · let π : Fin 5 → Fin 5 | 0 => 2 | 1 => 1 | 2 => 3 | 3 => 4 | 4 => 0
        refine iso_of_isTree_of_inj_hom hT isTree_treeS112 (g ∘ π)
          (hg_inj.comp (by intro a b h; revert a b h; decide)) fun a b hab ↦ ?_
        fin_cases a <;> fin_cases b <;> try exact absurd hab (by decide)
        · exact he12.symm
        · exact he23
        · dsimp only [Function.comp_apply, π, g]; rw [hxk]; exact hxw
        · exact he12
        · exact he01.symm
        · exact he23.symm
        · dsimp only [Function.comp_apply, π, g]; rw [hxk]; exact hxw.symm
        · exact he01
    · exact ⟨rfl, Or.inl (hpath_iso (by omega))⟩
  · right; right; right
    rcases (by omega : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5) with hd2' | hd3 | hd4 | hd5
    · exact (hd_two_contr hd2' (by omega)).elim
    · refine ⟨rfl, Or.inr (Or.inr (Or.inr ?_))⟩
      obtain ⟨w₁, hw₁⟩ := hfind_off (by omega)
      have hex₂ : ∃ w₂ : Fin 6, w₂ ∉ p.support ∧ w₂ ≠ w₁ := by
        by_contra! hall
        have hsub : (Finset.univ : Finset (Fin 6)) ⊆ insert w₁ p.support.toFinset := fun z _ ↦ by
          by_cases hz : z ∈ p.support
          · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr hz)
          · exact Finset.mem_insert.mpr (Or.inl (hall z hz))
        have hle := Finset.card_le_card hsub
        have hcard1 : (insert w₁ p.support.toFinset).card ≤ 5 := by
          refine (Finset.card_insert_le _ _).trans ?_
          rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support]
          omega
        simp at hle
        omega
      obtain ⟨w₂, hw₂, hw21⟩ := hex₂
      obtain ⟨x₁, hx₁, hlo₁, hhi₁, hx₁w₁, hleaf_w₁⟩ :=
        off_path_isLeaf_of_le_six hT hn6 hmax hp hd_eq w₁ hw₁
      obtain ⟨x₂, hx₂, hlo₂, hhi₂, hx₂w₂, hleaf_w₂⟩ :=
        off_path_isLeaf_of_le_six hT hn6 hmax hp hd_eq w₂ hw₂
      obtain ⟨k₁, hk₁_lt, hk₁⟩ := List.mem_iff_getElem.mp hx₁
      obtain ⟨k₂, hk₂_lt, hk₂⟩ := List.mem_iff_getElem.mp hx₂
      rw [Walk.support_getElem_eq_getVert] at hk₁ hk₂
      have hlen_supp : p.support.length = d + 1 := Walk.length_support p
      have hd₁ := getVert_dist_eq hT hp hd_eq (by omega : k₁ ≤ d)
      have hd₂ := getVert_dist_eq hT hp hd_eq (by omega : k₂ ≤ d)
      rw [hk₁] at hd₁; rw [hk₂] at hd₂
      obtain ⟨hu0_leaf, hv0_leaf⟩ := start_end_isLeaf_of_le_six hT hn6 hmax hp hd_eq (by omega)
      have he01 : T.Adj (p.getVert 0) (p.getVert 1) := p.adj_getVert_succ (by omega)
      have he12 : T.Adj (p.getVert 1) (p.getVert 2) := p.adj_getVert_succ (by omega)
      have he23 : T.Adj (p.getVert 2) (p.getVert 3) := p.adj_getVert_succ (by omega)
      have hneq_w1 : ∀ i ≤ 3, p.getVert i ≠ w₁ := fun i hi_le h ↦
        hw₁ (h ▸ p.getVert_mem_support i)
      have hneq_w2 : ∀ i ≤ 3, p.getVert i ≠ w₂ := fun i hi_le h ↦
        hw₂ (h ▸ p.getVert_mem_support i)
      have hk12_ne : k₁ ≠ k₂ := by
        intro heq
        rcases (by omega : k₁ = 1 ∨ k₁ = 2) with rfl | rfl
        · have hset : {p.getVert 0, w₁, w₂} ⊆ T.leafNeighbors (p.getVert 1) := by
            intro z hz
            rcases hz with rfl | rfl | rfl
            · exact ⟨he01.symm, by simpa [p.getVert_zero] using hu0_leaf⟩
            · exact ⟨hk₁ ▸ hx₁w₁, hleaf_w₁⟩
            · exact ⟨by rw [← hk₂, ← heq] at hx₂w₂; exact hx₂w₂, hleaf_w₂⟩
          have hcard3 : ({p.getVert 0, w₁, w₂} : Set (Fin 6)).ncard = 3 := by
            rw [Set.ncard_insert_of_notMem, Set.ncard_pair hw21.symm]
            rintro (h | h)
            · exact hneq_w1 0 (by omega) h
            · exact hneq_w2 0 (by omega) h
          have := (Set.ncard_le_ncard hset).trans (hleaf_bd (p.getVert 1))
          omega
        · have hset : {p.getVert 3, w₁, w₂} ⊆ T.leafNeighbors (p.getVert 2) := by
            intro z hz
            rcases hz with rfl | rfl | rfl
            · exact ⟨he23, by
                have hv : p.getVert 3 = v₀ := by
                  rw [show (3 : ℕ) = d by omega, Walk.getVert_length]
                rw [hv]; exact hv0_leaf⟩
            · exact ⟨hk₁ ▸ hx₁w₁, hleaf_w₁⟩
            · exact ⟨by rw [← hk₂, ← heq] at hx₂w₂; exact hx₂w₂, hleaf_w₂⟩
          have hcard3 : ({p.getVert 3, w₁, w₂} : Set (Fin 6)).ncard = 3 := by
            rw [Set.ncard_insert_of_notMem, Set.ncard_pair hw21.symm]
            rintro (h | h)
            · exact hneq_w1 3 (by omega) h
            · exact hneq_w2 3 (by omega) h
          have := (Set.ncard_le_ncard hset).trans (hleaf_bd (p.getVert 2))
          omega
      let g : Fin 6 → Fin 6
        | 0 => p.getVert 0 | 1 => p.getVert 1 | 2 => p.getVert 2
        | 3 => p.getVert 3 | 4 => w₁ | 5 => w₂
      have hg_inj : Function.Injective g := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> dsimp only [g] at hab <;> first
          | rfl
          | exact absurd hab hw21
          | exact absurd hab hw21.symm
          | exact absurd hab (hneq_w1 _ (by omega))
          | exact absurd hab.symm (hneq_w1 _ (by omega))
          | exact absurd hab (hneq_w2 _ (by omega))
          | exact absurd hab.symm (hneq_w2 _ (by omega))
          | exact absurd (hgv (by omega) (by omega) hab) (by omega)
      rcases (by omega : (k₁ = 1 ∧ k₂ = 2) ∨ (k₁ = 2 ∧ k₂ = 1)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · let π : Fin 6 → Fin 6 | 0 => 1 | 1 => 0 | 2 => 4 | 3 => 2 | 4 => 3 | 5 => 5
        refine iso_of_isTree_of_inj_hom hT isTree_treeD22 (g ∘ π)
          (hg_inj.comp (by intro a b h; revert a b h; decide)) fun a b hab ↦ ?_
        fin_cases a <;> fin_cases b <;> try exact absurd hab (by decide)
        · exact he01.symm
        · dsimp only [Function.comp_apply, π, g]; rw [hk₁]; exact hx₁w₁
        · exact he12
        · exact he01
        · dsimp only [Function.comp_apply, π, g]; rw [hk₁]; exact hx₁w₁.symm
        · exact he12.symm
        · exact he23
        · dsimp only [Function.comp_apply, π, g]; rw [hk₂]; exact hx₂w₂
        · exact he23.symm
        · dsimp only [Function.comp_apply, π, g]; rw [hk₂]; exact hx₂w₂.symm
      · let π : Fin 6 → Fin 6 | 0 => 1 | 1 => 0 | 2 => 5 | 3 => 2 | 4 => 3 | 5 => 4
        refine iso_of_isTree_of_inj_hom hT isTree_treeD22 (g ∘ π)
          (hg_inj.comp (by intro a b h; revert a b h; decide)) fun a b hab ↦ ?_
        fin_cases a <;> fin_cases b <;> try exact absurd hab (by decide)
        · exact he01.symm
        · dsimp only [Function.comp_apply, π, g]; rw [hk₂]; exact hx₂w₂
        · exact he12
        · exact he01
        · dsimp only [Function.comp_apply, π, g]; rw [hk₂]; exact hx₂w₂.symm
        · exact he12.symm
        · exact he23
        · dsimp only [Function.comp_apply, π, g]; rw [hk₁]; exact hx₁w₁
        · exact he23.symm
        · dsimp only [Function.comp_apply, π, g]; rw [hk₁]; exact hx₁w₁.symm
    · obtain ⟨w, hw⟩ := hfind_off (by omega)
      obtain ⟨x, hx, hlo, hhi, hxw, _⟩ := off_path_isLeaf_of_le_six hT hn6 hmax hp hd_eq w hw
      obtain ⟨k, hk_lt, hxk⟩ := List.mem_iff_getElem.mp hx
      rw [Walk.support_getElem_eq_getVert] at hxk
      have hlen_supp : p.support.length = d + 1 := Walk.length_support p
      have hk_le : k ≤ p.length := by omega
      have hdist := getVert_dist_eq hT hp hd_eq hk_le
      rw [hxk] at hdist
      have hneq_w : ∀ i ≤ 4, p.getVert i ≠ w := fun i hi_le h ↦
        hw (h ▸ p.getVert_mem_support i)
      have he01 : T.Adj (p.getVert 0) (p.getVert 1) := p.adj_getVert_succ (by omega)
      have he12 : T.Adj (p.getVert 1) (p.getVert 2) := p.adj_getVert_succ (by omega)
      have he23 : T.Adj (p.getVert 2) (p.getVert 3) := p.adj_getVert_succ (by omega)
      have he34 : T.Adj (p.getVert 3) (p.getVert 4) := p.adj_getVert_succ (by omega)
      let g : Fin 6 → Fin 6
        | 0 => p.getVert 0 | 1 => p.getVert 1 | 2 => p.getVert 2
        | 3 => p.getVert 3 | 4 => p.getVert 4 | 5 => w
      have hg_inj : Function.Injective g := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> dsimp only [g] at hab <;> first
          | rfl
          | exact absurd hab (hneq_w _ (by omega))
          | exact absurd hab.symm (hneq_w _ (by omega))
          | exact absurd (hgv (by omega) (by omega) hab) (by omega)
      rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
      · refine ⟨rfl, Or.inr (Or.inr (Or.inl ?_))⟩
        let π : Fin 6 → Fin 6 | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 5 | 4 => 3 | 5 => 4
        refine iso_of_isTree_of_inj_hom hT isTree_treeS113 (g ∘ π)
          (hg_inj.comp (by intro a b h; revert a b h; decide)) fun a b hab ↦ ?_
        fin_cases a <;> fin_cases b <;> try exact absurd hab (by decide)
        · exact he12
        · exact he01.symm
        · dsimp only [Function.comp_apply, π, g]; rw [hxk]; exact hxw
        · exact he12.symm
        · exact he23
        · exact he01
        · dsimp only [Function.comp_apply, π, g]; rw [hxk]; exact hxw.symm
        · exact he23.symm
        · exact he34
        · exact he34.symm
      · refine ⟨rfl, Or.inr (Or.inl ?_)⟩
        let π : Fin 6 → Fin 6 | 0 => 2 | 1 => 1 | 2 => 3 | 3 => 5 | 4 => 0 | 5 => 4
        refine iso_of_isTree_of_inj_hom hT isTree_treeG3 (g ∘ π)
          (hg_inj.comp (by intro a b h; revert a b h; decide)) fun a b hab ↦ ?_
        fin_cases a <;> fin_cases b <;> try exact absurd hab (by decide)
        · exact he12.symm
        · exact he23
        · dsimp only [Function.comp_apply, π, g]; rw [hxk]; exact hxw
        · exact he12
        · exact he01.symm
        · exact he23.symm
        · exact he34
        · dsimp only [Function.comp_apply, π, g]; rw [hxk]; exact hxw.symm
        · exact he01
        · exact he34.symm
      · refine ⟨rfl, Or.inr (Or.inr (Or.inl ?_))⟩
        let π : Fin 6 → Fin 6 | 0 => 3 | 1 => 2 | 2 => 4 | 3 => 5 | 4 => 1 | 5 => 0
        refine iso_of_isTree_of_inj_hom hT isTree_treeS113 (g ∘ π)
          (hg_inj.comp (by intro a b h; revert a b h; decide)) fun a b hab ↦ ?_
        fin_cases a <;> fin_cases b <;> try exact absurd hab (by decide)
        · exact he23.symm
        · exact he34
        · dsimp only [Function.comp_apply, π, g]; rw [hxk]; exact hxw
        · exact he23
        · exact he12.symm
        · exact he34.symm
        · dsimp only [Function.comp_apply, π, g]; rw [hxk]; exact hxw.symm
        · exact he12
        · exact he01.symm
        · exact he01
    · exact ⟨rfl, Or.inl (hpath_iso (by omega))⟩

end TreeClassification

end Papers.arxiv_2408_06746
