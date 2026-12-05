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

public import Papers.arxiv_2407_17814.LeafOrderTreeContract
import Mathlib.Data.List.Nodup

/-!
# Worst-Case `O(1)` Leaf-Insertion Correctness (`LeafOrderTree.addLeafToNode`)

Proves shared ancestor-insertion lemmas (`leavesOfAnc_props`,
`eq_or_rank_le_of_rightSib_getLast_eq`) and exact invariant preservation for `addLeafToNode`:
* `LeafOrderTree.addLeafToNode_valid`: attaching a fresh leaf `ℓ` to any active internal node `u`
  preserves `Valid` in worst-case `O(1)` time.

## Main results

* `LeafOrderTree.leavesOfAnc_props`: shared ancestor leaf-list update lemmas.
* `LeafOrderTree.addLeafToNode_valid`: `O(1)` leaf insertion preserves `Valid`.
-/

public section

namespace Papers.arxiv_2407_17814

namespace LeafOrderTree

/-- **Operation 1 (`O(1)` worst-case)**: attach fresh leaf `ℓ` as a new child of existing node `u`.
-/
@[expose] def addLeafToNode (t : LeafOrderTree) (u ℓ : ℕ) : LeafOrderTree :=
  match t.firstChild u with
  | none =>
    { t with
      headLeaf := some ℓ
      tailLeaf := some ℓ
      prevLeaf := fun x => if x = ℓ then none else t.prevLeaf x
      nextLeaf := fun x => if x = ℓ then none else t.nextLeaf x
      firstChild := fun x => if x = u then some ℓ else t.firstChild x
      prevSib := fun x => if x = ℓ then none else t.prevSib x
      nextSib := fun x => if x = ℓ then none else t.nextSib x
      rightOwner := fun x => if x = ℓ then none else t.rightOwner x }
  | some c₁ =>
    match t.nextSib c₁ with
    | some c₂ =>
      let r := t.sepLeaf c₁
      let t1 := t.dllInsertAfter r ℓ
      { t1 with
        prevSib := fun x =>
          if x = ℓ then some c₁
          else if x = c₂ then some ℓ
          else t1.prevSib x
        nextSib := fun x =>
          if x = c₁ then some ℓ
          else if x = ℓ then some c₂
          else t1.nextSib x
        sepLeaf := fun x => if x = ℓ then ℓ else t1.sepLeaf x
        rightOwner := fun x => if x = ℓ then some ℓ else t1.rightOwner x }
    | none =>
      let r := if u = 0 then t.tailLeaf.getD c₁ else c₁
      let t1 := t.dllInsertAfter r ℓ
      let oldOwner := t.rightOwner r
      { t1 with
        prevSib := fun x => if x = ℓ then some c₁ else t1.prevSib x
        nextSib := fun x =>
          if x = c₁ then some ℓ
          else if x = ℓ then none
          else t1.nextSib x
        sepLeaf := fun x =>
          if x = c₁ then r
          else if oldOwner = some x then ℓ
          else t1.sepLeaf x
        rightOwner := fun x =>
          if x = r then some c₁
          else if x = ℓ then oldOwner
          else t1.rightOwner x }

/-! ## Shared Ancestor-Insertion Lemmas -/

/-- Membership in `L` implies `[a] <:+: L`. -/
theorem singleton_infix_of_mem {a : ℕ} {L : List ℕ} (h : a ∈ L) : [a] <:+: L := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h
  exact ⟨s, t, by simp⟩

/-- Exact length formula for `listInsertAfter cs x y` when `cs.Nodup` and `x ∈ cs`. -/
theorem listInsertAfter_length {cs : List ℕ} {x y : ℕ} (hnd : cs.Nodup) (hx : x ∈ cs) :
    (listInsertAfter cs x y).length = cs.length + 1 := by
  induction cs with
  | nil => simp at hx
  | cons a rest ih =>
    have hnd_r : rest.Nodup := (List.nodup_cons.mp hnd).2
    by_cases hax : a = x
    · subst hax; simp [listInsertAfter_cons]
    · simp only [listInsertAfter_cons, hax, ↓reduceIte, List.length_cons]
      rw [ih hnd_r ((List.mem_cons.mp hx).resolve_left (Ne.symm hax))]

/-- Shared ancestor-update operator: inserts `ℓ` right after `r` in every ancestor of `u`
(characterized by `r ∈ leavesOf x ∧ rank x ≤ rank u`). -/
@[expose] def leavesOfAnc (leavesOf : ℕ → List ℕ) (rank : ℕ → ℕ) (u r ℓ : ℕ) (x : ℕ) : List ℕ :=
  if r ∈ leavesOf x ∧ rank x ≤ rank u then listInsertAfter (leavesOf x) r ℓ else leavesOf x

theorem leavesOfAnc_of_mem_le {leavesOf : ℕ → List ℕ} {rank : ℕ → ℕ} {u r ℓ x : ℕ}
    (hm : r ∈ leavesOf x) (hle : rank x ≤ rank u) :
    leavesOfAnc leavesOf rank u r ℓ x = listInsertAfter (leavesOf x) r ℓ := by
  simp [leavesOfAnc, hm, hle]

theorem leavesOfAnc_of_not_mem {leavesOf : ℕ → List ℕ} {rank : ℕ → ℕ} {u r ℓ x : ℕ}
    (hnm : r ∉ leavesOf x) :
    leavesOfAnc leavesOf rank u r ℓ x = leavesOf x := by
  simp [leavesOfAnc, hnm]

theorem leavesOfAnc_of_gt {leavesOf : ℕ → List ℕ} {rank : ℕ → ℕ} {u r ℓ x : ℕ}
    (hgt : rank u < rank x) :
    leavesOfAnc leavesOf rank u r ℓ x = leavesOf x := by
  simp [leavesOfAnc, Nat.not_le.mpr hgt]

/-- Shared properties of `leavesOfAnc` when `c₁ ∈ children u` and `r = (leavesOf c₁).getLast`. -/
theorem leavesOfAnc_props {t : LeafOrderTree} {nodes leaves : Finset ℕ}
    {children leavesOf : ℕ → List ℕ} {rank : ℕ → ℕ}
    (hV : t.ValidBase nodes leaves children leavesOf rank)
    {u c₁ r ℓ : ℕ} (hu : u ∈ nodes) (hc₁ : c₁ ∈ children u)
    (hne₁ : leavesOf c₁ ≠ []) (hr : (leavesOf c₁).getLast hne₁ = r)
    (_hℓl : ℓ ∉ leaves) :
    let f := leavesOfAnc leavesOf rank u r ℓ
    f 0 = listInsertAfter (leavesOf 0) r ℓ ∧
    (∀ y ∈ leaves, f y = [y]) ∧
    (∀ x ∈ nodes, x ≠ u → f x = (children x).flatMap f) ∧
    (∀ x, x ∈ nodes ∨ x ∈ leaves → f x <:+: listInsertAfter (leavesOf 0) r ℓ) ∧
    (∀ x, (x ∈ nodes ∧ x ≠ 0) ∨ x ∈ leaves → f x ≠ []) ∧
    (∀ x, x ∈ nodes ∨ x ∈ leaves → ∀ hne : leavesOf x ≠ [],
      ∃ hne' : f x ≠ [],
        (f x).getLast hne' =
          if (leavesOf x).getLast hne = r ∧ rank x ≤ rank u then ℓ
          else (leavesOf x).getLast hne) := by
  intro f
  have hr_c₁ : r ∈ leavesOf c₁ := hr ▸ List.getLast_mem hne₁
  have hr_u : r ∈ leavesOf u := hV.mem_leavesOf_of_child hu hc₁ hr_c₁
  have hr_0 : r ∈ leavesOf 0 := (hV.leavesOf_infix u (Or.inl hu)).subset hr_u
  have hf0 : f 0 = listInsertAfter (leavesOf 0) r ℓ := by
    simp [f, leavesOfAnc, hr_0, hV.rank_root]
  have hf_leaf : ∀ y ∈ leaves, f y = [y] := by
    intro y hyl
    have hy_not : ¬ (r ∈ leavesOf y ∧ rank y ≤ rank u) := by
      rintro ⟨hry, hle⟩
      rw [hV.leavesOf_leaf y hyl, List.mem_singleton] at hry
      have hr_in_y : r ∈ leavesOf y := by rw [hV.leavesOf_leaf y hyl, hry]; simp
      rcases hV.eq_or_exists_child_of_mem_leavesOf (rank y + rank u) le_rfl (Or.inr hyl)
          (Or.inl hu) hle hr_in_y hr_u with hEq | ⟨_, hyn, _⟩
      · exact hV.disjoint_nodes_leaves (hEq ▸ hu) hyl
      · exact hV.disjoint_nodes_leaves hyn hyl
    simp only [f, leavesOfAnc, hy_not, ↓reduceIte]
    exact hV.leavesOf_leaf y hyl
  have hf_node_ne : ∀ x ∈ nodes, x ≠ u → f x = (children x).flatMap f := by
    intro x hxn hxu
    by_cases hcond : r ∈ leavesOf x ∧ rank x ≤ rank u
    · have hfx : f x = listInsertAfter (leavesOf x) r ℓ := by simp [f, leavesOfAnc, hcond]
      rw [hfx]
      rcases hV.eq_or_exists_child_of_mem_leavesOf (rank x + rank u) le_rfl (Or.inl hxn)
          (Or.inl hu) hcond.2 hcond.1 hr_u with hEq | ⟨_, _, c, hc, hrc, hrc_le⟩
      · exact absurd hEq hxu
      · rw [hV.leavesOf_node x hxn, flatMap_listInsertAfter_of_nodup
          (hV.leavesOf_node x hxn ▸ hV.leavesOf_nodup (Or.inl hxn))]
        refine List.flatMap_congr fun z hz => ?_
        by_cases hzc : z = c
        · subst z; simp [f, leavesOfAnc, hrc, hrc_le]
        · have hr_not_z : r ∉ leavesOf z :=
            hV.disjoint_leavesOf_children hxn hc hz (Ne.symm hzc) r hrc
          simp [f, leavesOfAnc, hr_not_z, listInsertAfter_of_not_mem hr_not_z]
    · have hfx : f x = leavesOf x := by simp [f, leavesOfAnc, hcond]
      rw [hfx, hV.leavesOf_node x hxn]
      symm
      refine List.flatMap_congr fun z hz => ?_
      have hnot_z : ¬ (r ∈ leavesOf z ∧ rank z ≤ rank u) := by
        rintro ⟨hrz, hle⟩
        have hlt := hV.rank_lt x hxn z hz
        exact hcond ⟨hV.mem_leavesOf_of_child hxn hz hrz, by omega⟩
      simp [f, leavesOfAnc, hnot_z]
  have hf_infix : ∀ x, x ∈ nodes ∨ x ∈ leaves → f x <:+: listInsertAfter (leavesOf 0) r ℓ := by
    intro x hx
    by_cases hcond : r ∈ leavesOf x ∧ rank x ≤ rank u
    · have hfx : f x = listInsertAfter (leavesOf x) r ℓ := by simp [f, leavesOfAnc, hcond]
      rw [hfx]
      exact infix_listInsertAfter_of_mem hV.dll.nodup (hV.leavesOf_infix x hx) hcond.1
    · have hfx : f x = leavesOf x := by simp [f, leavesOfAnc, hcond]
      rw [hfx]
      by_cases hrx : r ∈ leavesOf x
      · have hgt : rank u < rank x := by
          by_contra hle; exact hcond ⟨hrx, by omega⟩
        rcases hV.eq_or_exists_child_of_mem_leavesOf (rank u + rank x) le_rfl (Or.inl hu) hx
            (by omega) hr_u hrx with hEq | ⟨_, _, c, hc, hrc, hrc_le⟩
        · subst hEq; omega
        · have hcc₁ : c = c₁ := by
            by_contra hne
            exact hV.disjoint_leavesOf_children hu hc hc₁ hne r hrc hr_c₁
          rw [hcc₁] at hrc_le
          have hsub := hV.leavesOf_subset_of_mem_of_rank_le (rank x - rank c₁) le_rfl
            (hV.child_mem u hu c₁ hc₁) hx hrc_le hr_c₁ hrx
          have hnex : leavesOf x ≠ [] := fun hnil => by rw [hnil] at hrx; simp at hrx
          have hlastx := getLast_eq_of_mem_of_subset_getLast hV.dll.nodup hsub
            (hV.leavesOf_infix c₁ (hV.child_mem u hu c₁ hc₁)) (hV.leavesOf_infix x hx)
            hne₁ hnex hr hrx
          exact infix_listInsertAfter_of_getLast hV.dll.nodup (hV.leavesOf_infix x hx) hnex hlastx
      · exact infix_listInsertAfter_of_not_mem hV.dll.nodup (hV.leavesOf_infix x hx) hrx
  have hf_nonempty : ∀ x, (x ∈ nodes ∧ x ≠ 0) ∨ x ∈ leaves → f x ≠ [] := by
    intro x hx
    have hne_old := hV.leavesOf_nonempty x hx
    dsimp only [f, leavesOfAnc]
    split_ifs with hcond
    · intro hnil
      have hlen := listInsertAfter_length
        (hV.leavesOf_nodup (hx.elim (fun h => Or.inl h.1) Or.inr)) hcond.1 (y := ℓ)
      rw [hnil] at hlen; simp at hlen
    · exact hne_old
  have hf_getLast : ∀ x, x ∈ nodes ∨ x ∈ leaves → ∀ hne : leavesOf x ≠ [],
      ∃ hne' : f x ≠ [],
        (f x).getLast hne' =
          if (leavesOf x).getLast hne = r ∧ rank x ≤ rank u then ℓ
          else (leavesOf x).getLast hne := by
    intro x hx hne
    by_cases hcond : r ∈ leavesOf x ∧ rank x ≤ rank u
    · have hfx : f x = listInsertAfter (leavesOf x) r ℓ := by simp [f, leavesOfAnc, hcond]
      simp only [hfx]
      have hnd_x := hV.leavesOf_nodup hx
      by_cases hgl : (leavesOf x).getLast hne = r
      · simp only [hgl, hcond.2, and_self, ↓reduceIte]
        have hstep : listInsertAfter (leavesOf x) r ℓ = leavesOf x ++ [ℓ] :=
          hgl ▸ listInsertAfter_eq_append_of_getLast hne hnd_x
        have hne' : listInsertAfter (leavesOf x) r ℓ ≠ [] := by rw [hstep]; simp
        refine ⟨hne', ?_⟩
        have h1 : (listInsertAfter (leavesOf x) r ℓ).getLast hne' =
            (leavesOf x ++ [ℓ]).getLast (by simp) := by simp [hstep]
        rw [h1, List.getLast_append_of_ne_nil (by simp) (List.cons_ne_nil _ _)]
        rfl
      · simp only [hgl, false_and, ↓reduceIte]
        obtain ⟨hne', hgl'⟩ :=
          listInsertAfter_getLast_of_ne hne hnd_x hcond.1 (Ne.symm hgl) (y := ℓ)
        exact ⟨hne', hgl'⟩
    · have hfx : f x = leavesOf x := by simp [f, leavesOfAnc, hcond]
      simp only [hfx]
      have hnot_gl : ¬ ((leavesOf x).getLast hne = r ∧ rank x ≤ rank u) := by
        rintro ⟨hgl, hle⟩
        exact hcond ⟨hgl ▸ List.getLast_mem hne, hle⟩
      exact ⟨hne, by simp [hnot_gl]⟩
  exact ⟨hf0, hf_leaf, hf_node_ne, hf_infix, hf_nonempty, hf_getLast⟩

/-- If `x` has a right sibling and `(leavesOf x).getLast = (leavesOf c₁).getLast` for
`c₁ ∈ children u`, then either `x = c₁` or `rank x ≤ rank u`. -/
theorem ValidBase.eq_or_rank_le_of_rightSib_getLast_eq {t : LeafOrderTree} {nodes leaves : Finset ℕ}
    {children leavesOf : ℕ → List ℕ} {rank : ℕ → ℕ}
    (hV : t.ValidBase nodes leaves children leavesOf rank)
    {u c₁ x ux : ℕ} (hu : u ∈ nodes) (hc₁ : c₁ ∈ children u)
    (hne₁ : leavesOf c₁ ≠ [])
    (hux : ux ∈ nodes) {ix : ℕ} (hix : ix + 1 < (children ux).length)
    (hx_eq : (children ux)[ix]'(by omega) = x)
    (hnex : leavesOf x ≠ [])
    (hgl : (leavesOf x).getLast hnex = (leavesOf c₁).getLast hne₁) :
    x = c₁ ∨ rank x ≤ rank u := by
  by_cases hle : rank x ≤ rank u
  · exact Or.inr hle
  · left
    set r := (leavesOf c₁).getLast hne₁
    have hr_c₁ : r ∈ leavesOf c₁ := List.getLast_mem hne₁
    have hr_u : r ∈ leavesOf u := hV.mem_leavesOf_of_child hu hc₁ hr_c₁
    have hr_x : r ∈ leavesOf x := hgl ▸ List.getLast_mem hnex
    have hx_mem : x ∈ nodes ∨ x ∈ leaves := hV.child_mem ux hux x (hx_eq ▸ List.getElem_mem _)
    rcases hV.eq_or_exists_child_of_mem_leavesOf (rank u + rank x) le_rfl (Or.inl hu) hx_mem
        (by omega) hr_u hr_x with hEq | ⟨_, _, c, hc, hrc, hrc_le⟩
    · subst hEq; omega
    · have hcc₁ : c = c₁ := by
        by_contra hne
        exact hV.disjoint_leavesOf_children hu hc hc₁ hne r hrc hr_c₁
      rw [hcc₁] at hrc_le
      have hr_ux : r ∈ leavesOf ux :=
        hV.mem_leavesOf_of_child hux (hx_eq ▸ List.getElem_mem _) hr_x
      have hc₁_mem : c₁ ∈ nodes ∨ c₁ ∈ leaves := hV.child_mem u hu c₁ hc₁
      by_cases hle_c₁ : rank c₁ ≤ rank ux
      · exfalso
        set x' := (children ux)[ix + 1]'(by omega)
        have hx'_mem : x' ∈ children ux := List.getElem_mem _
        have hx'_ne0 : x' ≠ 0 := fun h0 => hV.root_not_child ux hux (h0 ▸ hx'_mem)
        have hx'_act : (x' ∈ nodes ∧ x' ≠ 0) ∨ x' ∈ leaves :=
          (hV.child_mem ux hux x' hx'_mem).elim (fun h => Or.inl ⟨h, hx'_ne0⟩) Or.inr
        obtain ⟨y, hyx'⟩ :=
          List.exists_mem_of_ne_nil (leavesOf x') (hV.leavesOf_nonempty x' hx'_act)
        have hy_ux : y ∈ leavesOf ux := hV.mem_leavesOf_of_child hux hx'_mem hyx'
        have hy_c₁ : y ∈ leavesOf c₁ :=
          hV.leavesOf_subset_of_mem_of_rank_le (rank ux - rank c₁) le_rfl hc₁_mem (Or.inl hux)
            hle_c₁ hr_c₁ hr_ux y hy_ux
        have hpair_inf : leavesOf x ++ leavesOf x' <:+: leavesOf 0 := by
          have hcs_inf : [x, x'] <:+: children ux := by
            refine ⟨(children ux).take ix, (children ux).drop (ix + 2), ?_⟩
            have h1 := List.take_append_drop ix (children ux)
            have h2 : (children ux).drop ix = x :: (children ux).drop (ix + 1) := by
              rw [← hx_eq]; exact List.drop_eq_getElem_cons (by omega)
            have h3 : (children ux).drop (ix + 1) = x' :: (children ux).drop (ix + 2) :=
              List.drop_eq_getElem_cons (by omega)
            rw [h2, h3] at h1; simpa [List.append_assoc] using h1
          have hfm : leavesOf x ++ leavesOf x' <:+: leavesOf ux := by
            rw [hV.leavesOf_node ux hux]
            obtain ⟨p, q, hpq⟩ := hcs_inf
            refine ⟨p.flatMap leavesOf, q.flatMap leavesOf, ?_⟩
            rw [← hpq]; simp [List.flatMap_append, List.append_assoc]
          exact hfm.trans (hV.leavesOf_infix ux (Or.inl hux))
        exact getLast_ne_of_append_infix_of_nodup hV.dll.nodup hpair_inf
          (hV.leavesOf_infix c₁ hc₁_mem) hr_x hyx' hy_c₁ hne₁ rfl
      · rcases hV.eq_or_exists_child_of_mem_leavesOf (rank ux + rank c₁) le_rfl (Or.inl hux) hc₁_mem
            (by omega) hr_ux hr_c₁ with hEq_ux | ⟨_, _, d, hd, hrd, hrd_le⟩
        · subst hEq_ux; omega
        · have hdx : d = x := by
            by_contra hne
            exact hV.disjoint_leavesOf_children hux hd (hx_eq ▸ List.getElem_mem _) hne r hrd hr_x
          rw [hdx] at hrd_le
          exact hV.eq_of_mem_leavesOf_of_rank_eq hx_mem hc₁_mem hr_x hr_c₁ (by omega)

/-! ## Operation 1: `addLeafToNode` Preservation -/

/-- **Operation 1 (`addLeafToNode`) preserves full `Valid`**. -/
theorem addLeafToNode_valid {t : LeafOrderTree} {nodes leaves : Finset ℕ}
    {children leavesOf : ℕ → List ℕ} {rank : ℕ → ℕ}
    (hV : t.Valid nodes leaves children leavesOf rank)
    {u ℓ : ℕ} (hu : u ∈ nodes) (hℓl : ℓ ∉ leaves) (hℓn : ℓ ∉ nodes) (hℓ_odd : ℓ % 2 = 1) :
    ∃ children' leavesOf' rank',
      (t.addLeafToNode u ℓ).Valid nodes (insert ℓ leaves) children' leavesOf' rank' ∧
      (∀ x ∈ nodes, x ≠ u → children' x = children x) ∧
      (∀ z, z ∈ children' u ↔ z = ℓ ∨ z ∈ children u) ∧
      leavesOf' 0 ≠ [] := by
  have hℓ0 : ℓ ≠ 0 := by omega
  have hℓ_not_child : ∀ x ∈ nodes, ℓ ∉ children x := fun x hx hℓx =>
    (hV.child_mem x hx ℓ hℓx).elim hℓn hℓl
  have hℓ_not_0 : ℓ ∉ leavesOf 0 := fun h => hℓl ((hV.mem_leavesOf_root ℓ).mp h)
  cases hcs : children u with
  | nil =>
    have hu0 : u = 0 := by
      by_contra hne
      rcases hV.nonroot_children u hu hne with h2 | ⟨_, _, h1⟩ <;> rw [hcs] at * <;> simp at *
    subst u
    have hL0 : leavesOf 0 = [] := by rw [hV.leavesOf_node 0 hu, hcs]; rfl
    have hleaves_empty : leaves = ∅ := by
      ext z; simp only [Finset.notMem_empty, iff_false, ← hV.mem_leavesOf_root z, hL0]; simp
    have hnodes_eq : nodes = {0} := by
      ext x; simp only [Finset.mem_singleton]
      refine ⟨fun hx => ?_, fun h => h ▸ hV.root_mem⟩
      by_contra hne0
      obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil (leavesOf x)
        (hV.leavesOf_nonempty x (Or.inl ⟨hx, hne0⟩))
      exact Finset.notMem_empty z
        (hleaves_empty ▸ hV.toValidBase.mem_leaves_of_mem_leavesOf (Or.inl hx) hz)
    have hfc : t.firstChild 0 = none := by rw [(hV.sib 0 hu).first_eq, hcs]; rfl
    let children' : ℕ → List ℕ := fun x => if x = 0 then [ℓ] else []
    let leavesOf' : ℕ → List ℕ := fun x => if x = 0 ∨ x = ℓ then [ℓ] else []
    let rank' : ℕ → ℕ := fun x => if x = ℓ then 1 else 0
    refine ⟨children', leavesOf', rank', ?_, fun x hx hne => ?_, fun z => ?_, by simp [leavesOf']⟩
    · have hact_op : t.addLeafToNode 0 ℓ =
          { t with
            headLeaf := some ℓ, tailLeaf := some ℓ
            prevLeaf := fun x => if x = ℓ then none else t.prevLeaf x
            nextLeaf := fun x => if x = ℓ then none else t.nextLeaf x
            firstChild := fun x => if x = 0 then some ℓ else t.firstChild x
            prevSib := fun x => if x = ℓ then none else t.prevSib x
            nextSib := fun x => if x = ℓ then none else t.nextSib x
            rightOwner := fun x => if x = ℓ then none else t.rightOwner x } := by
        unfold addLeafToNode; rw [hfc]
      rw [hact_op]
      refine ⟨{
        root_mem := hV.root_mem
        rank_root := by simp [rank', hℓ0.symm]
        nodes_even := hV.nodes_even
        leaves_odd := fun y hy => by
          simp only [hleaves_empty, Finset.mem_insert, Finset.notMem_empty, or_false] at hy
          exact hy ▸ hℓ_odd
        rank_lt := fun x hx y hy => by
          rw [hnodes_eq, Finset.mem_singleton] at hx; subst x
          simp only [children', ↓reduceIte, List.mem_singleton] at hy; subst y
          simp [rank', hℓ0.symm]
        child_mem := fun x hx y hy => by
          rw [hnodes_eq, Finset.mem_singleton] at hx; subst x
          simp only [children', ↓reduceIte, List.mem_singleton] at hy; subst y
          exact Or.inr (Finset.mem_insert_self ℓ leaves)
        children_disj := fun x₁ hx₁ x₂ hx₂ hne => by
          rw [hnodes_eq, Finset.mem_singleton] at hx₁ hx₂; exact absurd (hx₁.trans hx₂.symm) hne
        root_not_child := fun x hx h0 => by
          rw [hnodes_eq, Finset.mem_singleton] at hx; subst x
          simp [children', hℓ0.symm] at h0
        has_parent := fun x hx => by
          rcases hx with ⟨hxn, hx0⟩ | hxl
          · rw [hnodes_eq, Finset.mem_singleton] at hxn; exact absurd hxn hx0
          · simp only [hleaves_empty, Finset.mem_insert, Finset.notMem_empty, or_false] at hxl
            subst x; exact ⟨0, hV.root_mem, by simp [children']⟩
        leavesOf_leaf := fun y hy => by
          simp only [hleaves_empty, Finset.mem_insert, Finset.notMem_empty, or_false] at hy
          subst y; simp [leavesOf']
        leavesOf_node := fun x hx => by
          rw [hnodes_eq, Finset.mem_singleton] at hx; subst x; simp [children', leavesOf']
        leavesOf_infix := fun x hx => by
          rcases hx with hxn | hxl
          · rw [hnodes_eq, Finset.mem_singleton] at hxn; subst x; exact List.infix_rfl
          · simp only [hleaves_empty, Finset.mem_insert, Finset.notMem_empty, or_false] at hxl
            subst x; simp [leavesOf']
        leavesOf_nonempty := fun x hx => by
          rcases hx with ⟨hxn, hx0⟩ | hxl
          · rw [hnodes_eq, Finset.mem_singleton] at hxn; exact absurd hxn hx0
          · simp only [hleaves_empty, Finset.mem_insert, Finset.notMem_empty, or_false] at hxl
            subst x; simp [leavesOf']
        dll := ⟨List.nodup_singleton ℓ, by simp [leavesOf'], by simp [leavesOf'],
          fun i hi => by
            have hi0 : i = 0 := by simp [leavesOf'] at hi; omega
            subst i; simp [leavesOf'],
          fun i hi => by
            have hi0 : i = 0 := by simp [leavesOf'] at hi; omega
            subst i; simp [leavesOf']⟩
        mem_leavesOf_root := fun y => by
          simp [leavesOf', hleaves_empty]
        sib := fun x hx => by
          rw [hnodes_eq, Finset.mem_singleton] at hx; subst x
          refine ⟨List.nodup_singleton ℓ, by simp [children'],
            fun i hi => by
              have hi0 : i = 0 := by simp [children'] at hi; omega
              subst i; simp [children'],
            fun i hi => by
              have hi0 : i = 0 := by simp [children'] at hi; omega
              subst i; simp [children']⟩
        sepLeaf_eq := fun x hx i hi => by
          rw [hnodes_eq, Finset.mem_singleton] at hx; subst x; simp [children'] at hi
        rightOwner_iff := fun y hy c => by
          simp only [hleaves_empty, Finset.mem_insert, Finset.notMem_empty, or_false] at hy
          subst y; simp only [↓reduceIte, reduceCtorEq, false_iff]
          rintro ⟨x, hx, i, hi, _⟩
          rw [hnodes_eq, Finset.mem_singleton] at hx; subst x; simp [children'] at hi
      }, fun x hx hx0 => by
        rw [hnodes_eq, Finset.mem_singleton] at hx; exact absurd hx hx0⟩
    · rw [hnodes_eq, Finset.mem_singleton] at hx; exact absurd hx hne
    · simp [children']
  | cons c₁ rest =>
    have hfc : t.firstChild u = some c₁ := by rw [(hV.sib u hu).first_eq, hcs]; rfl
    have hc₁_mem : c₁ ∈ children u := by rw [hcs]; simp
    have hc₁_ne0 : c₁ ≠ 0 := fun h => hV.root_not_child u hu (h ▸ hc₁_mem)
    have hc₁_act : (c₁ ∈ nodes ∧ c₁ ≠ 0) ∨ c₁ ∈ leaves :=
      (hV.child_mem u hu c₁ hc₁_mem).elim (fun h => Or.inl ⟨h, hc₁_ne0⟩) Or.inr
    have hne₁ : leavesOf c₁ ≠ [] := hV.leavesOf_nonempty c₁ hc₁_act
    set r := (leavesOf c₁).getLast hne₁
    have hr_c₁ : r ∈ leavesOf c₁ := List.getLast_mem hne₁
    have hr_u : r ∈ leavesOf u := hV.toValidBase.mem_leavesOf_of_child hu hc₁_mem hr_c₁
    have hr_0 : r ∈ leavesOf 0 := (hV.leavesOf_infix u (Or.inl hu)).subset hr_u
    have hr_leaves : r ∈ leaves := (hV.mem_leavesOf_root r).mp hr_0
    have hr_ne_ℓ : r ≠ ℓ := fun h => hℓl (h ▸ hr_leaves)
    have hnd_u : (children u).Nodup := (hV.sib u hu).nodup
    have hprops := leavesOfAnc_props hV.toValidBase hu hc₁_mem hne₁ rfl hℓl
    let children' : ℕ → List ℕ := fun x => if x = u then c₁ :: ℓ :: rest else children x
    let leavesOf' : ℕ → List ℕ := fun x =>
      if x = ℓ then [ℓ] else leavesOfAnc leavesOf rank u r ℓ x
    let rank' : ℕ → ℕ := fun x => if x = ℓ then rank u + 1 else rank x
    have hcu'_eq : children' u = listInsertAfter (children u) c₁ ℓ := by
      simp [children', hcs, listInsertAfter_cons]
    have hleaves'_old : ∀ x, x ∈ nodes ∨ x ∈ leaves →
        leavesOf' x = leavesOfAnc leavesOf rank u r ℓ x := fun x hx => by
      have hxℓ : x ≠ ℓ := fun h => hx.elim (fun hn => hℓn (h ▸ hn)) (fun hl => hℓl (h ▸ hl))
      simp [leavesOf', hxℓ]
    have hleaves'_0 : leavesOf' 0 = listInsertAfter (leavesOf 0) r ℓ := by
      rw [hleaves'_old 0 (Or.inl hV.root_mem), hprops.1]
    have hfm_u : (children' u).flatMap leavesOf' = leavesOf' u := by
      have hrc₁_le : ¬ rank c₁ ≤ rank u := by have := hV.rank_lt u hu c₁ hc₁_mem; omega
      have hc₁_eq : leavesOf' c₁ = leavesOf c₁ := by
        rw [hleaves'_old c₁ (hV.child_mem u hu c₁ hc₁_mem)]
        simp [leavesOfAnc, hrc₁_le]
      have hrest_eq : rest.flatMap leavesOf' = rest.flatMap leavesOf := by
        refine List.flatMap_congr fun z hz => ?_
        have hzu : z ∈ children u := by rw [hcs]; exact List.mem_cons_of_mem _ hz
        have hzc₁ : z ≠ c₁ := fun h => (List.nodup_cons.mp (hcs ▸ hnd_u)).1 (h ▸ hz)
        have hrz : r ∉ leavesOf z :=
          hV.toValidBase.disjoint_leavesOf_children hu hc₁_mem hzu (Ne.symm hzc₁) r hr_c₁
        rw [hleaves'_old z (hV.child_mem u hu z hzu)]
        simp [leavesOfAnc, hrz]
      have hnd_c₁ : (leavesOf c₁).Nodup :=
        hV.toValidBase.leavesOf_nodup (hV.child_mem u hu c₁ hc₁_mem)
      have hnd_u_l : (leavesOf c₁ ++ rest.flatMap leavesOf).Nodup := by
        have h := hV.toValidBase.leavesOf_nodup (Or.inl hu)
        rw [hV.leavesOf_node u hu, hcs, List.flatMap_cons] at h
        exact h
      rw [hleaves'_old u (Or.inl hu)]
      have h1 : (children' u).flatMap leavesOf' = leavesOf c₁ ++ ℓ :: rest.flatMap leavesOf := by
        simp [children', List.flatMap_cons, hc₁_eq, leavesOf', hrest_eq]
      rw [h1]
      simp only [leavesOfAnc, hr_u, le_rfl, and_self, ↓reduceIte]
      rw [hV.leavesOf_node u hu, hcs, List.flatMap_cons, listInsertAfter_append hnd_u_l]
      simp only [hr_c₁, ↓reduceIte, r, listInsertAfter_eq_append_of_getLast hne₁ hnd_c₁,
        List.append_assoc, List.singleton_append]
    have hcore :
        (∀ x ∈ nodes, ∀ y ∈ children' x, rank' x < rank' y) ∧
        (∀ x ∈ nodes, ∀ y ∈ children' x, y ∈ nodes ∨ y ∈ insert ℓ leaves) ∧
        (∀ x₁ ∈ nodes, ∀ x₂ ∈ nodes, x₁ ≠ x₂ → ∀ y, y ∈ children' x₁ → y ∉ children' x₂) ∧
        (∀ x ∈ nodes, 0 ∉ children' x) ∧
        (∀ x, (x ∈ nodes ∧ x ≠ 0) ∨ x ∈ insert ℓ leaves → ∃ q ∈ nodes, x ∈ children' q) ∧
        (∀ y ∈ insert ℓ leaves, leavesOf' y = [y]) ∧
        (∀ x ∈ nodes, leavesOf' x = (children' x).flatMap leavesOf') ∧
        (∀ x, x ∈ nodes ∨ x ∈ insert ℓ leaves → leavesOf' x <:+: leavesOf' 0) ∧
        (∀ x, (x ∈ nodes ∧ x ≠ 0) ∨ x ∈ insert ℓ leaves → leavesOf' x ≠ []) ∧
        (∀ y, y ∈ leavesOf' 0 ↔ y ∈ insert ℓ leaves) ∧
        (∀ x ∈ nodes, x ≠ 0 →
          (children' x).length ≥ 2 ∨ ∃ y ∈ insert ℓ leaves, children' x = [y]) := by
      refine ⟨fun x hx y hy => ?_, fun x hx y hy => ?_, fun x₁ hx₁ x₂ hx₂ hne y hy₁ hy₂ => ?_,
        fun x hx h0 => ?_, fun x hx => ?_, fun y hy => ?_, fun x hx => ?_, fun x hx => ?_,
        fun x hx => ?_, fun y => ?_, fun x hx hx0 => ?_⟩
      · have hxℓ : x ≠ ℓ := fun h => hℓn (h ▸ hx)
        dsimp only [children'] at hy
        by_cases hxu : x = u
        · subst x; simp only [↓reduceIte, List.mem_cons] at hy
          rcases hy with hy1 | hy2 | hyr
          · subst y
            have h1 : c₁ ≠ ℓ := fun h => hℓ_not_child u hu (h ▸ hc₁_mem)
            simp [rank', hxℓ, h1, hV.rank_lt u hu c₁ hc₁_mem]
          · subst y; simp [rank', hxℓ]
          · have hyu : y ∈ children u := by rw [hcs]; exact List.mem_cons_of_mem _ hyr
            have hyℓ : y ≠ ℓ := fun h => hℓ_not_child u hu (h ▸ hyu)
            simp [rank', hxℓ, hyℓ, hV.rank_lt u hu y hyu]
        · simp only [hxu, ↓reduceIte] at hy
          have hyℓ : y ≠ ℓ := fun h => hℓ_not_child x hx (h ▸ hy)
          simp [rank', hxℓ, hyℓ, hV.rank_lt x hx y hy]
      · dsimp only [children'] at hy
        by_cases hxu : x = u
        · subst x; simp only [↓reduceIte, List.mem_cons] at hy
          rcases hy with hy1 | hy2 | hyr
          · subst y
            exact (hV.child_mem u hu c₁ hc₁_mem).elim Or.inl
              (fun h => Or.inr (Finset.mem_insert_of_mem h))
          · subst y; exact Or.inr (Finset.mem_insert_self ℓ leaves)
          · have hyu : y ∈ children u := by rw [hcs]; exact List.mem_cons_of_mem _ hyr
            exact (hV.child_mem u hu y hyu).elim Or.inl
              (fun h => Or.inr (Finset.mem_insert_of_mem h))
        · simp only [hxu, ↓reduceIte] at hy
          exact (hV.child_mem x hx y hy).elim Or.inl (fun h => Or.inr (Finset.mem_insert_of_mem h))
      · by_cases hyℓ : y = ℓ
        · subst y
          dsimp only [children'] at hy₁ hy₂
          by_cases h1 : x₁ = u
          · subst x₁; have h2 : x₂ ≠ u := Ne.symm hne
            simp only [h2, ↓reduceIte] at hy₂; exact hℓ_not_child x₂ hx₂ hy₂
          · simp only [h1, ↓reduceIte] at hy₁; exact hℓ_not_child x₁ hx₁ hy₁
        · have h1 : y ∈ children x₁ := by
            dsimp only [children'] at hy₁
            split_ifs at hy₁ with h
            · subst x₁; rw [hcs]; rcases List.mem_cons.mp hy₁ with hy1 | h'
              · subst y; exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ ((List.mem_cons.mp h').resolve_left hyℓ)
            · exact hy₁
          have h2 : y ∈ children x₂ := by
            dsimp only [children'] at hy₂
            split_ifs at hy₂ with h
            · subst x₂; rw [hcs]; rcases List.mem_cons.mp hy₂ with hy2 | h'
              · subst y; exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ ((List.mem_cons.mp h').resolve_left hyℓ)
            · exact hy₂
          exact hV.children_disj x₁ hx₁ x₂ hx₂ hne y h1 h2
      · dsimp only [children'] at h0
        by_cases hxu : x = u
        · subst x; simp only [↓reduceIte, List.mem_cons] at h0
          rcases h0 with h | h | h
          · exact hc₁_ne0 h.symm
          · exact hℓ0 h.symm
          · exact hV.root_not_child u hu (by rw [hcs]; exact List.mem_cons_of_mem _ h)
        · simp only [hxu, ↓reduceIte] at h0; exact hV.root_not_child x hx h0
      · by_cases hxℓ : x = ℓ
        · subst x; exact ⟨u, hu, by simp [children']⟩
        · have hx_old : (x ∈ nodes ∧ x ≠ 0) ∨ x ∈ leaves :=
            hx.elim Or.inl (fun h => Or.inr ((Finset.mem_insert.mp h).resolve_left hxℓ))
          obtain ⟨q, hqn, hxq⟩ := hV.has_parent x hx_old
          refine ⟨q, hqn, ?_⟩
          dsimp only [children']
          by_cases hqu : q = u
          · subst q; simp only [↓reduceIte]
            rw [hcs, List.mem_cons] at hxq
            rcases hxq with hx1 | hxr
            · subst x; simp
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hxr)
          · simp only [hqu, ↓reduceIte]; exact hxq
      · rcases Finset.mem_insert.mp hy with hyℓ | hyl
        · subst y; simp [leavesOf']
        · rw [hleaves'_old y (Or.inr hyl)]; exact hprops.2.1 y hyl
      · by_cases hxu : x = u
        · subst x; exact hfm_u.symm
        · rw [hleaves'_old x (Or.inl hx)]
          simp only [children', hxu, ↓reduceIte]
          rw [hprops.2.2.1 x hx hxu]
          exact List.flatMap_congr fun z hz => (hleaves'_old z (hV.child_mem x hx z hz)).symm
      · rw [hleaves'_0]
        by_cases hxℓ : x = ℓ
        · subst x
          simp only [leavesOf', ↓reduceIte]
          exact singleton_infix_of_mem ((mem_listInsertAfter_iff hr_0).mpr (Or.inl rfl))
        · have hx_old : x ∈ nodes ∨ x ∈ leaves :=
            hx.elim Or.inl (fun h => Or.inr ((Finset.mem_insert.mp h).resolve_left hxℓ))
          rw [hleaves'_old x hx_old]; exact hprops.2.2.2.1 x hx_old
      · by_cases hxℓ : x = ℓ
        · subst x; simp [leavesOf']
        · have hx_old : (x ∈ nodes ∧ x ≠ 0) ∨ x ∈ leaves :=
            hx.elim Or.inl (fun h => Or.inr ((Finset.mem_insert.mp h).resolve_left hxℓ))
          rw [hleaves'_old x (hx_old.elim (fun h => Or.inl h.1) Or.inr)]
          exact hprops.2.2.2.2.1 x hx_old
      · rw [hleaves'_0, mem_listInsertAfter_iff hr_0, hV.mem_leavesOf_root y, Finset.mem_insert]
      · dsimp only [children']
        by_cases hxu : x = u
        · subst x; simp only [↓reduceIte, List.length_cons]; omega
        · simp only [hxu, ↓reduceIte]
          rcases hV.nonroot_children x hx hx0 with h2 | ⟨y, hyl, h1⟩
          · exact Or.inl h2
          · exact Or.inr ⟨y, Finset.mem_insert_of_mem hyl, h1⟩
    have hchildren'_ne : ∀ x ∈ nodes, x ≠ u → children' x = children x := fun x _ hne => by
      simp [children', hne]
    have hchildren'_u_mem : ∀ z, z ∈ children' u ↔ z = ℓ ∨ z ∈ children u := fun z => by
      simp only [children', ↓reduceIte, hcs, List.mem_cons]; tauto
    have hL0'_ne : leavesOf' 0 ≠ [] := by
      rw [hleaves'_0]; intro hnil
      have h := (mem_listInsertAfter_iff hr_0 (y := ℓ) (z := ℓ)).mpr (Or.inl rfl)
      rw [hnil] at h; simp at h
    cases rest with
    | cons c₂ rest' =>
      have hnxt_c₁ : t.nextSib c₁ = some c₂ := by
        have h := (hV.sib u hu).next_eq 0 (by rw [hcs]; simp)
        simp only [hcs, List.getElem_cons_zero, List.length_cons, Nat.zero_add,
          List.getElem_cons_succ, show 1 < rest'.length + 1 + 1 by omega, ↓reduceDIte] at h
        exact h
      have hsep_c₁ : t.sepLeaf c₁ = r := by
        obtain ⟨hne1, hsep1⟩ := hV.sepLeaf_eq u hu 0 (by rw [hcs]; simp)
        simp only [hcs, List.getElem_cons_zero] at hne1 hsep1
        exact hsep1
      have hop : t.addLeafToNode u ℓ =
          let t1 := t.dllInsertAfter r ℓ
          { t1 with
            prevSib := fun x =>
              if x = ℓ then some c₁ else if x = c₂ then some ℓ else t1.prevSib x
            nextSib := fun x =>
              if x = c₁ then some ℓ else if x = ℓ then some c₂ else t1.nextSib x
            sepLeaf := fun x => if x = ℓ then ℓ else t1.sepLeaf x
            rightOwner := fun x => if x = ℓ then some ℓ else t1.rightOwner x } := by
        unfold addLeafToNode; rw [hfc]; dsimp only; rw [hnxt_c₁]; dsimp only; rw [hsep_c₁]
      refine ⟨children', leavesOf', rank', ?_, hchildren'_ne,
        fun z => by simpa [hcs] using hchildren'_u_mem z, hL0'_ne⟩
      rw [hop]
      have hne_r_other : ∀ x ∈ nodes, ∀ j (hj : j + 1 < (children x).length),
          let d := (children x)[j]'(by omega)
          d ≠ c₁ → ∀ hne : leavesOf d ≠ [], (leavesOf d).getLast hne ≠ r := by
        intro x hxn j hj d hd_ne hne hgl
        have h0_lt : 0 + 1 < (children u).length := by rw [hcs]; simp
        have hgl_eq : (leavesOf ((children x)[j]'(by omega))).getLast hne =
            (leavesOf ((children u)[0]'(by omega))).getLast (by simpa [hcs] using hne₁) := by
          rw [hgl]; simp [hcs, r]
        have heq := hV.toValidBase.unique_rightOwner hxn hu hj h0_lt hne
          (by simpa [hcs] using hne₁) hgl_eq
        simp only [hcs, List.getElem_cons_zero] at heq
        exact hd_ne heq
      have hdll' : IsDLL (leavesOf' 0) (t.dllInsertAfter r ℓ).headLeaf
          (t.dllInsertAfter r ℓ).tailLeaf (t.dllInsertAfter r ℓ).prevLeaf
          (t.dllInsertAfter r ℓ).nextLeaf := by
        rw [hleaves'_0]; exact hV.dll.insertAfter hr_0 hℓ_not_0
      have hsib' : ∀ x ∈ nodes,
          IsSibList (children' x) ((t.dllInsertAfter r ℓ).firstChild x)
            (fun z => if z = ℓ then some c₁ else if z = c₂ then some ℓ else t.prevSib z)
            (fun z => if z = c₁ then some ℓ else if z = ℓ then some c₂ else t.nextSib z) := by
        intro x hxn
        by_cases hxu : x = u
        · subst x
          rw [hcu'_eq]
          have hS' := (hV.sib u hu).insertAfter hc₁_mem (hℓ_not_child u hu)
          rw [hnxt_c₁] at hS'
          refine hS'.congr rfl (fun z _ => ?_) (fun z _ => rfl)
          by_cases hzℓ : z = ℓ
          · simp [hzℓ]
          · by_cases hzc₂ : z = c₂
            · subst z; simp [hzℓ]
            · simp [hzℓ, hzc₂, Ne.symm hzc₂]
        · simp only [children', hxu, ↓reduceIte]
          refine (hV.sib x hxn).congr rfl (fun z hz => ?_) (fun z hz => ?_)
          · have hzℓ : z ≠ ℓ := fun h => hℓ_not_child x hxn (h ▸ hz)
            have hzc₂ : z ≠ c₂ := fun h =>
              hV.children_disj u hu x hxn (Ne.symm hxu) c₂ (by rw [hcs]; simp) (h ▸ hz)
            simp [hzℓ, hzc₂]
          · have hzℓ : z ≠ ℓ := fun h => hℓ_not_child x hxn (h ▸ hz)
            have hzc₁ : z ≠ c₁ := fun h =>
              hV.children_disj u hu x hxn (Ne.symm hxu) c₁ hc₁_mem (h ▸ hz)
            simp [hzℓ, hzc₁]
      have hsep' : ∀ x ∈ nodes, ∀ i (hi : i + 1 < (children' x).length),
          let d := (children' x)[i]'(by omega)
          ∃ hne : leavesOf' d ≠ [],
            (if d = ℓ then ℓ else t.sepLeaf d) = (leavesOf' d).getLast hne := by
        intro x hxn i hi
        by_cases hxu : x = u
        · subst x
          have hi_u : i + 1 < (c₁ :: ℓ :: c₂ :: rest').length := by simpa [children'] using hi
          have hce : (children' u)[i]'(by omega) = (c₁ :: ℓ :: c₂ :: rest')[i]'(by omega) := by
            simp [children']
          simp only [hce]
          cases i with
          | zero =>
            simp only [List.getElem_cons_zero]
            have hc₁_ne_ℓ : c₁ ≠ ℓ := fun h => hℓ_not_child u hu (h ▸ hc₁_mem)
            have hrc₁_gt : ¬ rank c₁ ≤ rank u := by have := hV.rank_lt u hu c₁ hc₁_mem; omega
            have hlc₁ : leavesOf' c₁ = leavesOf c₁ := by
              rw [hleaves'_old c₁ (hV.child_mem u hu c₁ hc₁_mem)]; simp [leavesOfAnc, hrc₁_gt]
            simp only [hc₁_ne_ℓ, ↓reduceIte, hlc₁]
            exact ⟨hne₁, hsep_c₁⟩
          | succ m =>
            cases m with
            | zero =>
              simp only [List.getElem_cons_succ, List.getElem_cons_zero, ↓reduceIte, leavesOf']
              exact ⟨List.cons_ne_nil _ _, rfl⟩
            | succ m' =>
              have hget_m : (c₁ :: ℓ :: c₂ :: rest')[m' + 2]'(by omega) =
                  (children u)[m' + 1]'(by rw [hcs]; simp at hi_u ⊢; omega) := by
                simp [hcs]
              simp only [hget_m]
              have hd_mem :
                  (children u)[m' + 1]'(by rw [hcs]; simp at hi_u ⊢; omega) ∈ children u :=
                List.getElem_mem _
              have hd_ne_ℓ : (children u)[m' + 1]'(by rw [hcs]; simp at hi_u ⊢; omega) ≠ ℓ :=
                fun h => hℓ_not_child u hu (h ▸ hd_mem)
              have hd_ne_c₁ : (children u)[m' + 1]'(by rw [hcs]; simp at hi_u ⊢; omega) ≠ c₁ := by
                intro h
                have h0 : c₁ = (children u)[0]'(by rw [hcs]; simp) := by simp [hcs]
                have := (List.Nodup.getElem_inj_iff hnd_u).mp (h.trans h0)
                omega
              have hnot_r :
                  r ∉ leavesOf ((children u)[m' + 1]'(by rw [hcs]; simp at hi_u ⊢; omega)) :=
                hV.toValidBase.disjoint_leavesOf_children hu hc₁_mem hd_mem (Ne.symm hd_ne_c₁)
                  r hr_c₁
              have hld : leavesOf' ((children u)[m' + 1]'(by rw [hcs]; simp at hi_u ⊢; omega)) =
                  leavesOf ((children u)[m' + 1]'(by rw [hcs]; simp at hi_u ⊢; omega)) := by
                rw [hleaves'_old _ (hV.child_mem u hu _ hd_mem)]; simp [leavesOfAnc, hnot_r]
              simp only [hd_ne_ℓ, ↓reduceIte, hld]
              exact hV.sepLeaf_eq u hu (m' + 1) (by rw [hcs]; simp at hi_u ⊢; omega)
        · have hi_x : i + 1 < (children x).length := by simpa [children', hxu] using hi
          have hce : (children' x)[i]'(by omega) = (children x)[i]'(by omega) := by
            simp [children', hxu]
          simp only [hce]
          have hd_mem : (children x)[i]'(by omega) ∈ children x := List.getElem_mem _
          have hd_ne_ℓ : (children x)[i]'(by omega) ≠ ℓ := fun h => hℓ_not_child x hxn (h ▸ hd_mem)
          have hd_ne_c₁ : (children x)[i]'(by omega) ≠ c₁ := fun h =>
            hV.children_disj u hu x hxn (Ne.symm hxu) c₁ hc₁_mem (h ▸ hd_mem)
          obtain ⟨hne_d, hsep_d⟩ := hV.sepLeaf_eq x hxn i hi_x
          have hgl_ne_r := hne_r_other x hxn i hi_x hd_ne_c₁ hne_d
          obtain ⟨hne_d', hgl_d'⟩ := hprops.2.2.2.2.2 _ (hV.child_mem x hxn _ hd_mem) hne_d
          simp only [hleaves'_old _ (hV.child_mem x hxn _ hd_mem), hd_ne_ℓ, ↓reduceIte]
          refine ⟨hne_d', ?_⟩
          rw [hgl_d']
          have hneg : ¬ ((leavesOf ((children x)[i]'(by omega))).getLast hne_d =
              (leavesOf c₁).getLast hne₁ ∧ rank ((children x)[i]'(by omega)) ≤ rank u) :=
            fun h => hgl_ne_r h.1
          simp only [hneg, ↓reduceIte]
          exact hsep_d
      have hro' : ∀ y ∈ insert ℓ leaves, ∀ c,
          (if y = ℓ then some ℓ else t.rightOwner y) = some c ↔
            ∃ x ∈ nodes, ∃ i, ∃ hi : i + 1 < (children' x).length,
              (children' x)[i]'(by omega) = c ∧ (if c = ℓ then ℓ else t.sepLeaf c) = y := by
        intro y hy c
        by_cases hyℓ : y = ℓ
        · subst y
          simp only [↓reduceIte, Option.some.injEq]
          constructor
          · rintro rfl
            refine ⟨u, hu, 1, by simp [children'], by simp [children'], by simp⟩
          · rintro ⟨x, hxn, i, hi, hxi, hsep⟩
            by_cases hcℓ : c = ℓ
            · exact hcℓ.symm
            · exfalso
              simp only [hcℓ, ↓reduceIte] at hsep
              have hmem_l : t.sepLeaf c ∈ leaves := by
                by_cases hxu : x = u
                · subst x
                  have hi_u : i + 1 < (c₁ :: ℓ :: c₂ :: rest').length := by
                    simpa [children'] using hi
                  have hxi' : (c₁ :: ℓ :: c₂ :: rest')[i]'(by omega) = c := by
                    simpa [children'] using hxi
                  cases i with
                  | zero =>
                    simp only [List.getElem_cons_zero] at hxi'
                    rw [← hxi', hsep_c₁]; exact hr_leaves
                  | succ m =>
                    cases m with
                    | zero => simp at hxi'; exact absurd hxi'.symm hcℓ
                    | succ m' =>
                      have hget_m : (c₁ :: ℓ :: c₂ :: rest')[m' + 2]'(by omega) =
                          (children u)[m' + 1]'(by rw [hcs]; simp at hi_u ⊢; omega) := by simp [hcs]
                      rw [hget_m] at hxi'
                      obtain ⟨hne_c, hgl_c⟩ :=
                        hV.sepLeaf_eq u hu (m' + 1) (by rw [hcs]; simp at hi_u ⊢; omega)
                      rw [← hxi', hgl_c]
                      exact hV.toValidBase.mem_leaves_of_mem_leavesOf
                        (hV.child_mem u hu _ (List.getElem_mem _)) (List.getLast_mem hne_c)
                · have hi_x : i + 1 < (children x).length := by simpa [children', hxu] using hi
                  have hxi' : (children x)[i]'(by omega) = c := by simpa [children', hxu] using hxi
                  obtain ⟨hne_c, hgl_c⟩ := hV.sepLeaf_eq x hxn i hi_x
                  rw [← hxi', hgl_c]
                  exact hV.toValidBase.mem_leaves_of_mem_leavesOf
                    (hV.child_mem x hxn _ (List.getElem_mem _)) (List.getLast_mem hne_c)
              exact hℓl (hsep ▸ hmem_l)
        · have hyl : y ∈ leaves := (Finset.mem_insert.mp hy).resolve_left hyℓ
          simp only [hyℓ, ↓reduceIte]
          rw [hV.rightOwner_iff y hyl c]
          constructor
          · rintro ⟨x, hxn, j, hj, hxj, hsep_c⟩
            have hcℓ : c ≠ ℓ := fun h => hℓ_not_child x hxn (h ▸ hxj ▸ List.getElem_mem _)
            by_cases hxu : x = u
            · subst x
              cases j with
              | zero =>
                refine ⟨u, hu, 0, by simp [children'], ?_, by simp [hcℓ, hsep_c]⟩
                simpa [children', hcs] using hxj
              | succ m =>
                refine ⟨u, hu, m + 2, by rw [hcs] at hj; simp [children'] at hj ⊢; omega, ?_,
                  by simp [hcℓ, hsep_c]⟩
                have hce :
                    (children' u)[m + 2]'(by rw [hcs] at hj; simp [children'] at hj ⊢; omega) =
                    (children u)[m + 1]'(by omega) := by simp [children', hcs]
                exact hce.trans hxj
            · refine ⟨x, hxn, j, by simpa [children', hxu] using hj,
                by simpa [children', hxu] using hxj, by simp [hcℓ, hsep_c]⟩
          · rintro ⟨x, hxn, i, hi, hxi, hsep_c⟩
            have hcℓ : c ≠ ℓ := fun h => by rw [h] at hsep_c; simp at hsep_c; exact hyℓ hsep_c.symm
            simp only [hcℓ, ↓reduceIte] at hsep_c
            by_cases hxu : x = u
            · subst x
              have hi_u : i + 1 < (c₁ :: ℓ :: c₂ :: rest').length := by simpa [children'] using hi
              have hxi' : (c₁ :: ℓ :: c₂ :: rest')[i]'(by omega) = c := by
                simpa [children'] using hxi
              cases i with
              | zero =>
                refine ⟨u, hu, 0, by rw [hcs]; simp, ?_, hsep_c⟩
                simpa [hcs] using hxi'
              | succ m =>
                cases m with
                | zero => simp at hxi'; exact absurd hxi'.symm hcℓ
                | succ m' =>
                  refine ⟨u, hu, m' + 1, by rw [hcs]; simp at hi_u ⊢; omega, ?_, hsep_c⟩
                  simpa [hcs] using hxi'
            · have hi_x : i + 1 < (children x).length := by simpa [children', hxu] using hi
              have hxi' : (children x)[i]'(by omega) = c := by simpa [children', hxu] using hxi
              exact ⟨x, hxn, i, hi_x, hxi', hsep_c⟩
      exact ⟨{
        root_mem := hV.root_mem
        rank_root := by simp [rank', hℓ0.symm, hV.rank_root]
        nodes_even := hV.nodes_even
        leaves_odd := fun y hy =>
          (Finset.mem_insert.mp hy).elim (fun h => h ▸ hℓ_odd) (hV.leaves_odd y)
        rank_lt := hcore.1
        child_mem := hcore.2.1
        children_disj := hcore.2.2.1
        root_not_child := hcore.2.2.2.1
        has_parent := hcore.2.2.2.2.1
        leavesOf_leaf := hcore.2.2.2.2.2.1
        leavesOf_node := hcore.2.2.2.2.2.2.1
        leavesOf_infix := hcore.2.2.2.2.2.2.2.1
        leavesOf_nonempty := hcore.2.2.2.2.2.2.2.2.1
        dll := hdll'
        mem_leavesOf_root := hcore.2.2.2.2.2.2.2.2.2.1
        sib := hsib'
        sepLeaf_eq := hsep'
        rightOwner_iff := hro'
      }, hcore.2.2.2.2.2.2.2.2.2.2⟩
    | nil =>
      have hnxt_c₁ : t.nextSib c₁ = none := by
        have h := (hV.sib u hu).next_eq 0 (by rw [hcs]; simp)
        simp only [hcs, List.getElem_cons_zero, List.length_singleton, Nat.lt_irrefl,
          ↓reduceDIte] at h
        exact h
      have hr_eq_def : (if u = 0 then t.tailLeaf.getD c₁ else c₁) = r := by
        by_cases hu0 : u = 0
        · subst u
          have hL0 : leavesOf 0 = leavesOf c₁ := by
            rw [hV.leavesOf_node 0 hu, hcs, List.flatMap_singleton]
          have htl : t.tailLeaf = some r := by
            rw [hV.dll.tail_eq, hL0, List.getLast?_eq_some_getLast hne₁]
          simp [htl]
        · simp only [hu0, ↓reduceIte]
          rcases hV.nonroot_children u hu hu0 with h2 | ⟨y, hyl, h1⟩
          · rw [hcs] at h2; simp at h2
          · rw [hcs] at h1
            have hc₁y : c₁ = y := (List.cons.inj h1).1
            subst c₁
            simp [r, hV.leavesOf_leaf y hyl]
      have hop : t.addLeafToNode u ℓ =
          let t1 := t.dllInsertAfter r ℓ
          let oldOwner := t.rightOwner r
          { t1 with
            prevSib := fun x => if x = ℓ then some c₁ else t1.prevSib x
            nextSib := fun x => if x = c₁ then some ℓ else if x = ℓ then none else t1.nextSib x
            sepLeaf := fun x =>
              if x = c₁ then r else if oldOwner = some x then ℓ else t1.sepLeaf x
            rightOwner := fun x =>
              if x = r then some c₁ else if x = ℓ then oldOwner else t1.rightOwner x } := by
        unfold addLeafToNode; rw [hfc]; dsimp only; rw [hnxt_c₁]; dsimp only; rw [hr_eq_def]
      refine ⟨children', leavesOf', rank', ?_, hchildren'_ne,
        fun z => by simpa [hcs] using hchildren'_u_mem z, hL0'_ne⟩
      rw [hop]
      have hdll' : IsDLL (leavesOf' 0) (t.dllInsertAfter r ℓ).headLeaf
          (t.dllInsertAfter r ℓ).tailLeaf (t.dllInsertAfter r ℓ).prevLeaf
          (t.dllInsertAfter r ℓ).nextLeaf := by
        rw [hleaves'_0]; exact hV.dll.insertAfter hr_0 hℓ_not_0
      have hsib' : ∀ x ∈ nodes,
          IsSibList (children' x) ((t.dllInsertAfter r ℓ).firstChild x)
            (fun z => if z = ℓ then some c₁ else t.prevSib z)
            (fun z => if z = c₁ then some ℓ else if z = ℓ then none else t.nextSib z) := by
        intro x hxn
        by_cases hxu : x = u
        · subst x
          rw [hcu'_eq]
          have hS' := (hV.sib u hu).insertAfter hc₁_mem (hℓ_not_child u hu)
          rw [hnxt_c₁] at hS'
          refine hS'.congr rfl (fun z _ => by simp) (fun z _ => rfl)
        · simp only [children', hxu, ↓reduceIte]
          refine (hV.sib x hxn).congr rfl (fun z hz => ?_) (fun z hz => ?_)
          · have hzℓ : z ≠ ℓ := fun h => hℓ_not_child x hxn (h ▸ hz)
            simp [hzℓ]
          · have hzℓ : z ≠ ℓ := fun h => hℓ_not_child x hxn (h ▸ hz)
            have hzc₁ : z ≠ c₁ := fun h =>
              hV.children_disj u hu x hxn (Ne.symm hxu) c₁ hc₁_mem (h ▸ hz)
            simp [hzℓ, hzc₁]
      have hsep' : ∀ x ∈ nodes, ∀ i (hi : i + 1 < (children' x).length),
          let d := (children' x)[i]'(by omega)
          ∃ hne : leavesOf' d ≠ [],
            (if d = c₁ then r else if t.rightOwner r = some d then ℓ else t.sepLeaf d) =
              (leavesOf' d).getLast hne := by
        intro x hxn i hi
        by_cases hxu : x = u
        · subst x
          have hi0 : i = 0 := by simp [children'] at hi; omega
          subst i
          have hce : (children' u)[0]'(by simp [children']) = c₁ := by simp [children']
          simp only [hce, ↓reduceIte]
          have hrc₁_gt : ¬ rank c₁ ≤ rank u := by have := hV.rank_lt u hu c₁ hc₁_mem; omega
          have hlc₁ : leavesOf' c₁ = leavesOf c₁ := by
            rw [hleaves'_old c₁ (hV.child_mem u hu c₁ hc₁_mem)]; simp [leavesOfAnc, hrc₁_gt]
          simp only [hlc₁]; exact ⟨hne₁, rfl⟩
        · have hi_x : i + 1 < (children x).length := by simpa [children', hxu] using hi
          have hce : (children' x)[i]'(by omega) = (children x)[i]'(by omega) := by
            simp [children', hxu]
          simp only [hce]
          have hd_mem : (children x)[i]'(by omega) ∈ children x := List.getElem_mem _
          have hd_ne_c₁ : (children x)[i]'(by omega) ≠ c₁ := fun h =>
            hV.children_disj u hu x hxn (Ne.symm hxu) c₁ hc₁_mem (h ▸ hd_mem)
          obtain ⟨hne_d, hsep_d⟩ := hV.sepLeaf_eq x hxn i hi_x
          obtain ⟨hne_d', hgl_d'⟩ := hprops.2.2.2.2.2 _ (hV.child_mem x hxn _ hd_mem) hne_d
          simp only [hleaves'_old _ (hV.child_mem x hxn _ hd_mem), hd_ne_c₁, ↓reduceIte]
          refine ⟨hne_d', ?_⟩
          rw [hgl_d']
          by_cases hro : t.rightOwner r = some ((children x)[i]'(by omega))
          · simp only [hro, ↓reduceIte]
            obtain ⟨_, _, _, _, _, hsep_r⟩ := (hV.rightOwner_iff r hr_leaves _).mp hro
            have hgl_r : (leavesOf ((children x)[i]'(by omega))).getLast hne_d =
                (leavesOf c₁).getLast hne₁ := hsep_d.symm.trans hsep_r
            have hle_u : rank ((children x)[i]'(by omega)) ≤ rank u :=
              (hV.toValidBase.eq_or_rank_le_of_rightSib_getLast_eq hu hc₁_mem hne₁ hxn hi_x rfl
                hne_d hgl_r).resolve_left hd_ne_c₁
            simp [hgl_r, hle_u]
          · simp only [hro, ↓reduceIte]
            have hne_r : (leavesOf ((children x)[i]'(by omega))).getLast hne_d ≠
                (leavesOf c₁).getLast hne₁ := fun hgl_r =>
              hro ((hV.rightOwner_iff r hr_leaves _).mpr ⟨x, hxn, i, hi_x, rfl, hsep_d.trans hgl_r⟩)
            simp [hne_r, hsep_d]
      have hro' : ∀ y ∈ insert ℓ leaves, ∀ c,
          (if y = r then some c₁ else if y = ℓ then t.rightOwner r else t.rightOwner y) = some c ↔
            ∃ x ∈ nodes, ∃ i, ∃ hi : i + 1 < (children' x).length,
              (children' x)[i]'(by omega) = c ∧
              (if c = c₁ then r else if t.rightOwner r = some c then ℓ else t.sepLeaf c) = y := by
        intro y hy c
        by_cases hyr : y = r
        · subst y
          simp only [↓reduceIte, Option.some.injEq]
          constructor
          · rintro rfl
            exact ⟨u, hu, 0, by simp [children'], by simp [children'], by simp⟩
          · rintro ⟨x, hxn, i, hi, hxi, hsep⟩
            by_cases hcc₁ : c = c₁
            · exact hcc₁.symm
            · exfalso
              simp only [hcc₁, ↓reduceIte] at hsep
              by_cases hro_c : t.rightOwner r = some c
              · simp only [hro_c, ↓reduceIte] at hsep; exact hr_ne_ℓ hsep.symm
              · simp only [hro_c, ↓reduceIte] at hsep
                by_cases hxu : x = u
                · subst x; have hi0 : i = 0 := by simp [children'] at hi; omega
                  subst i; simp [children'] at hxi; exact hcc₁ hxi.symm
                · have hi_x : i + 1 < (children x).length := by simpa [children', hxu] using hi
                  have hxi' : (children x)[i]'(by omega) = c := by simpa [children', hxu] using hxi
                  exact hro_c ((hV.rightOwner_iff r hr_leaves c).mpr ⟨x, hxn, i, hi_x, hxi', hsep⟩)
        · by_cases hyℓ : y = ℓ
          · subst y
            simp only [hr_ne_ℓ.symm, ↓reduceIte]
            conv_lhs => rw [hV.rightOwner_iff r hr_leaves c]
            constructor
            · rintro ⟨x, hxn, j, hj, hxj, hsep_c⟩
              have hxu : x ≠ u := fun h => by subst x; rw [hcs] at hj; simp at hj
              have hcc₁ : c ≠ c₁ := fun h => hV.children_disj u hu x hxn (Ne.symm hxu) c₁ hc₁_mem
                (h ▸ hxj ▸ List.getElem_mem _)
              have hro_c : t.rightOwner r = some c :=
                (hV.rightOwner_iff r hr_leaves c).mpr ⟨x, hxn, j, hj, hxj, hsep_c⟩
              refine ⟨x, hxn, j, by simpa [children', hxu] using hj,
                by simpa [children', hxu] using hxj, ?_⟩
              simp [hcc₁, hro_c]
            · rintro ⟨x, hxn, i, hi, hxi, hsep_c⟩
              by_cases hcc₁ : c = c₁
              · simp only [hcc₁, ↓reduceIte] at hsep_c; exact absurd hsep_c hr_ne_ℓ
              · simp only [hcc₁, ↓reduceIte] at hsep_c
                by_cases hro_c : t.rightOwner r = some c
                · exact (hV.rightOwner_iff r hr_leaves c).mp hro_c
                · exfalso
                  simp only [hro_c, ↓reduceIte] at hsep_c
                  have hxu : x ≠ u := fun h => by
                    subst x; have hi0 : i = 0 := by simp [children'] at hi; omega
                    subst i; simp [children'] at hxi; exact hcc₁ hxi.symm
                  have hi_x : i + 1 < (children x).length := by simpa [children', hxu] using hi
                  have hxi' : (children x)[i]'(by omega) = c := by simpa [children', hxu] using hxi
                  obtain ⟨hne_c, hgl_c⟩ := hV.sepLeaf_eq x hxn i hi_x
                  have hmem : t.sepLeaf c ∈ leaves := by
                    rw [← hxi', hgl_c]
                    exact hV.toValidBase.mem_leaves_of_mem_leavesOf
                      (hV.child_mem x hxn _ (List.getElem_mem _)) (List.getLast_mem hne_c)
                  exact hℓl (hsep_c ▸ hmem)
          · have hyl : y ∈ leaves := (Finset.mem_insert.mp hy).resolve_left hyℓ
            simp only [hyr, hyℓ, ↓reduceIte]
            rw [hV.rightOwner_iff y hyl c]
            constructor
            · rintro ⟨x, hxn, j, hj, hxj, hsep_c⟩
              have hxu : x ≠ u := fun h => by subst x; rw [hcs] at hj; simp at hj
              have hcc₁ : c ≠ c₁ := fun h => hV.children_disj u hu x hxn (Ne.symm hxu) c₁ hc₁_mem
                (h ▸ hxj ▸ List.getElem_mem _)
              have hro_ne : t.rightOwner r ≠ some c := fun h => by
                obtain ⟨_, _, _, _, _, hEq⟩ := (hV.rightOwner_iff r hr_leaves c).mp h
                exact hyr (hsep_c.symm.trans hEq)
              refine ⟨x, hxn, j, by simpa [children', hxu] using hj,
                by simpa [children', hxu] using hxj, ?_⟩
              simp [hcc₁, hro_ne, hsep_c]
            · rintro ⟨x, hxn, i, hi, hxi, hsep_c⟩
              by_cases hcc₁ : c = c₁
              · simp [hcc₁] at hsep_c; exact absurd hsep_c.symm hyr
              · simp only [hcc₁, ↓reduceIte] at hsep_c
                by_cases hro_c : t.rightOwner r = some c
                · simp [hro_c] at hsep_c; exact absurd hsep_c.symm hyℓ
                · simp only [hro_c, ↓reduceIte] at hsep_c
                  have hxu : x ≠ u := fun h => by
                    subst x; have hi0 : i = 0 := by simp [children'] at hi; omega
                    subst i; simp [children'] at hxi; exact hcc₁ hxi.symm
                  have hi_x : i + 1 < (children x).length := by simpa [children', hxu] using hi
                  have hxi' : (children x)[i]'(by omega) = c := by simpa [children', hxu] using hxi
                  exact ⟨x, hxn, i, hi_x, hxi', hsep_c⟩
      exact ⟨{
        root_mem := hV.root_mem
        rank_root := by simp [rank', hℓ0.symm, hV.rank_root]
        nodes_even := hV.nodes_even
        leaves_odd := fun y hy =>
          (Finset.mem_insert.mp hy).elim (fun h => h ▸ hℓ_odd) (hV.leaves_odd y)
        rank_lt := hcore.1
        child_mem := hcore.2.1
        children_disj := hcore.2.2.1
        root_not_child := hcore.2.2.2.1
        has_parent := hcore.2.2.2.2.1
        leavesOf_leaf := hcore.2.2.2.2.2.1
        leavesOf_node := hcore.2.2.2.2.2.2.1
        leavesOf_infix := hcore.2.2.2.2.2.2.2.1
        leavesOf_nonempty := hcore.2.2.2.2.2.2.2.2.1
        dll := hdll'
        mem_leavesOf_root := hcore.2.2.2.2.2.2.2.2.2.1
        sib := hsib'
        sepLeaf_eq := hsep'
        rightOwner_iff := hro'
      }, hcore.2.2.2.2.2.2.2.2.2.2⟩

end LeafOrderTree

end Papers.arxiv_2407_17814
