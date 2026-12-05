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

public import Papers.arxiv_2407_17814.LeafOrderTreeInsert
import Mathlib.Data.List.Nodup

/-!
# Worst-Case `O(1)` Edge-Split Correctness (`LeafOrderTree.splitEdgeAndAddLeaf`)

Proves exact invariant preservation for `LeafOrderTree.splitEdgeAndAddLeaf`: splitting an edge
`(u, c)` at a fresh internal node `w` and attaching a fresh leaf `ℓ` to `w` preserves `Valid` in
worst-case `O(1)` time across all three sibling-position cases.

## Main results

* `LeafOrderTree.splitEdgeAndAddLeaf_valid`: `O(1)` edge split + leaf insertion preserves `Valid`.
-/

public section

namespace Papers.arxiv_2407_17814

namespace LeafOrderTree

/-- **Operation 2 (`O(1)` worst-case)**: split edge `(u, c)` at fresh internal node `w`, attaching
`c` and fresh leaf `ℓ` as the two children of `w`. -/
@[expose] def splitEdgeAndAddLeaf (t : LeafOrderTree) (u c w ℓ : ℕ) : LeafOrderTree :=
  match t.nextSib c with
  | some c₂ =>
    let r := t.sepLeaf c
    let t1 := t.dllInsertAfter r ℓ
    let prv := t.prevSib c
    { t1 with
      firstChild := fun x =>
        if x = w then some c
        else if x = u ∧ t.firstChild u = some c then some w
        else t1.firstChild x
      prevSib := fun x =>
        if x = w then prv
        else if x = c₂ then some w
        else if x = c then none
        else if x = ℓ then some c
        else t1.prevSib x
      nextSib := fun x =>
        if x = w then some c₂
        else if prv = some x then some w
        else if x = c then some ℓ
        else if x = ℓ then none
        else t1.nextSib x
      sepLeaf := fun x =>
        if x = w then ℓ
        else if x = c then r
        else t1.sepLeaf x
      rightOwner := fun x =>
        if x = ℓ then some w
        else if x = r then some c
        else t1.rightOwner x }
  | none =>
    match t.prevSib c with
    | some c₀ =>
      let a := t.sepLeaf c₀
      let t1 := t.dllInsertAfter a ℓ
      { t1 with
        firstChild := fun x => if x = w then some ℓ else t1.firstChild x
        prevSib := fun x =>
          if x = w then some c₀
          else if x = ℓ then none
          else if x = c then some ℓ
          else t1.prevSib x
        nextSib := fun x =>
          if x = c₀ then some w
          else if x = w then none
          else if x = ℓ then some c
          else if x = c then none
          else t1.nextSib x
        sepLeaf := fun x => if x = ℓ then ℓ else t1.sepLeaf x
        rightOwner := fun x => if x = ℓ then some ℓ else t1.rightOwner x }
    | none =>
      let r := if u = 0 then t.tailLeaf.getD c else c
      let t1 := t.dllInsertAfter r ℓ
      let oldOwner := t.rightOwner r
      { t1 with
        firstChild := fun x =>
          if x = u then some w
          else if x = w then some c
          else t1.firstChild x
        prevSib := fun x =>
          if x = w then none
          else if x = c then none
          else if x = ℓ then some c
          else t1.prevSib x
        nextSib := fun x =>
          if x = w then none
          else if x = c then some ℓ
          else if x = ℓ then none
          else t1.nextSib x
        sepLeaf := fun x =>
          if x = c then r
          else if oldOwner = some x then ℓ
          else t1.sepLeaf x
        rightOwner := fun x =>
          if x = r then some c
          else if x = ℓ then oldOwner
          else t1.rightOwner x }

/-- **Operation 2 (`splitEdgeAndAddLeaf`) preserves full `Valid`** whenever
`u = 0 ∨ (children u).length ≥ 2` (which holds automatically whenever `c ∈ nodes`). -/
theorem splitEdgeAndAddLeaf_valid {t : LeafOrderTree} {nodes leaves : Finset ℕ}
    {children leavesOf : ℕ → List ℕ} {rank : ℕ → ℕ}
    (hV : t.Valid nodes leaves children leavesOf rank)
    {u c w ℓ : ℕ} (hu : u ∈ nodes) (hcu : c ∈ children u)
    (hw_n : w ∉ nodes) (hw_l : w ∉ leaves) (hw_even : w % 2 = 0)
    (hℓ_n : ℓ ∉ nodes) (hℓ_l : ℓ ∉ leaves) (hℓ_odd : ℓ % 2 = 1)
    (hu_ok : u = 0 ∨ (children u).length ≥ 2) :
    ∃ children' leavesOf' rank',
      (t.splitEdgeAndAddLeaf u c w ℓ).Valid (insert w nodes) (insert ℓ leaves)
        children' leavesOf' rank' ∧
      (∀ x ∈ nodes, x ≠ u → children' x = children x) ∧
      children' u = listReplace (children u) c w ∧
      (∀ z, z ∈ children' w ↔ z = c ∨ z = ℓ) ∧
      leavesOf' 0 ≠ [] := by
  have hw0 : w ≠ 0 := fun h => hw_n (h ▸ hV.root_mem)
  have hℓ0 : ℓ ≠ 0 := by omega
  have hwℓ : w ≠ ℓ := by omega
  have hwu : w ≠ u := fun h => hw_n (h ▸ hu)
  have hℓu : ℓ ≠ u := fun h => hℓ_n (h ▸ hu)
  have hw_not_child : ∀ x ∈ nodes, w ∉ children x := fun x hx hwx =>
    (hV.child_mem x hx w hwx).elim hw_n hw_l
  have hℓ_not_child : ∀ x ∈ nodes, ℓ ∉ children x := fun x hx hℓx =>
    (hV.child_mem x hx ℓ hℓx).elim hℓ_n hℓ_l
  have hwc : w ≠ c := fun h => hw_not_child u hu (h ▸ hcu)
  have hℓc : ℓ ≠ c := fun h => hℓ_not_child u hu (h ▸ hcu)
  have hc_ne0 : c ≠ 0 := fun h => hV.root_not_child u hu (h ▸ hcu)
  have hc_act : (c ∈ nodes ∧ c ≠ 0) ∨ c ∈ leaves :=
    (hV.child_mem u hu c hcu).elim (fun h => Or.inl ⟨h, hc_ne0⟩) Or.inr
  have hne_c : leavesOf c ≠ [] := hV.leavesOf_nonempty c hc_act
  have hnd_u : (children u).Nodup := (hV.sib u hu).nodup
  have hℓ_not_0 : ℓ ∉ leavesOf 0 := fun h => hℓ_l ((hV.mem_leavesOf_root ℓ).mp h)
  obtain ⟨kc, hkc, hck⟩ := List.mem_iff_getElem.mp hcu
  have hget_u' := listReplace_getElem hnd_u hkc hck (y := w)
  have hlen_u' : (listReplace (children u) c w).length = (children u).length := listReplace_length
  have hnxt_c : t.nextSib c =
      if _ : kc + 1 < (children u).length then some ((children u)[kc + 1]'(by omega)) else none :=
    hck ▸ (hV.sib u hu).next_eq kc hkc
  have hprv_c : t.prevSib c =
      if _ : kc = 0 then none else some ((children u)[kc - 1]'(by omega)) :=
    hck ▸ (hV.sib u hu).prev_eq kc hkc
  let rank' : ℕ → ℕ := fun x =>
    if x = w then 2 * rank u + 1
    else if x = ℓ then 2 * rank u + 2
    else 2 * rank x
  have htree_core : ∀ (cw : List ℕ) (cRef : ℕ) (hcRef : cRef ∈ children u)
      (hneRef : leavesOf cRef ≠ []) (lw : List ℕ),
      (∀ z, z ∈ cw ↔ z = c ∨ z = ℓ) →
      cw.length = 2 →
      lw ≠ [] →
      lw <:+: listInsertAfter (leavesOf 0) ((leavesOf cRef).getLast hneRef) ℓ →
      (let f := fun x => if x = w then lw else if x = ℓ then [ℓ]
                         else leavesOfAnc leavesOf rank u ((leavesOf cRef).getLast hneRef) ℓ x
       cw.flatMap f = lw ∧ (listReplace (children u) c w).flatMap f = f u) →
      let children' := fun x =>
        if x = w then cw else if x = u then listReplace (children u) c w else children x
      let leavesOf' := fun x =>
        if x = w then lw else if x = ℓ then [ℓ]
        else leavesOfAnc leavesOf rank u ((leavesOf cRef).getLast hneRef) ℓ x
      (∀ x ∈ insert w nodes, ∀ y ∈ children' x, rank' x < rank' y) ∧
      (∀ x ∈ insert w nodes, ∀ y ∈ children' x, y ∈ insert w nodes ∨ y ∈ insert ℓ leaves) ∧
      (∀ x₁ ∈ insert w nodes, ∀ x₂ ∈ insert w nodes, x₁ ≠ x₂ →
        ∀ y, y ∈ children' x₁ → y ∉ children' x₂) ∧
      (∀ x ∈ insert w nodes, 0 ∉ children' x) ∧
      (∀ x, (x ∈ insert w nodes ∧ x ≠ 0) ∨ x ∈ insert ℓ leaves →
        ∃ q ∈ insert w nodes, x ∈ children' q) ∧
      (∀ y ∈ insert ℓ leaves, leavesOf' y = [y]) ∧
      (∀ x ∈ insert w nodes, leavesOf' x = (children' x).flatMap leavesOf') ∧
      (∀ x, x ∈ insert w nodes ∨ x ∈ insert ℓ leaves → leavesOf' x <:+: leavesOf' 0) ∧
      (∀ x, (x ∈ insert w nodes ∧ x ≠ 0) ∨ x ∈ insert ℓ leaves → leavesOf' x ≠ []) ∧
      (∀ y, y ∈ leavesOf' 0 ↔ y ∈ insert ℓ leaves) ∧
      (∀ x ∈ insert w nodes, x ≠ 0 →
        (children' x).length ≥ 2 ∨ ∃ y ∈ insert ℓ leaves, children' x = [y]) := by
    intro cw cRef hcRef hneRef lw hcw_mem hcw_len hlw_ne hlw_inf ⟨hfm_w, hfm_u⟩ children' leavesOf'
    set rRef := (leavesOf cRef).getLast hneRef
    have hrRef_0 : rRef ∈ leavesOf 0 :=
      (hV.leavesOf_infix u (Or.inl hu)).subset
        (hV.toValidBase.mem_leavesOf_of_child hu hcRef (List.getLast_mem hneRef))
    have hprops := leavesOfAnc_props hV.toValidBase hu hcRef hneRef rfl hℓ_l
    have hlo_old : ∀ x, x ∈ nodes ∨ x ∈ leaves →
        leavesOf' x = leavesOfAnc leavesOf rank u rRef ℓ x := fun x hx => by
      have hxw : x ≠ w := fun h => hx.elim (fun hn => hw_n (h ▸ hn)) (fun hl => hw_l (h ▸ hl))
      have hxℓ : x ≠ ℓ := fun h => hx.elim (fun hn => hℓ_n (h ▸ hn)) (fun hl => hℓ_l (h ▸ hl))
      simp only [leavesOf', hxw, hxℓ, ↓reduceIte]; rfl
    have hlo0 : leavesOf' 0 = listInsertAfter (leavesOf 0) rRef ℓ := by
      rw [hlo_old 0 (Or.inl hV.root_mem), hprops.1]
    refine ⟨fun x hx y hy => ?_, fun x hx y hy => ?_, fun x₁ hx₁ x₂ hx₂ hne y hy₁ hy₂ => ?_,
      fun x hx h0 => ?_, fun x hx => ?_, fun y hy => ?_, fun x hx => ?_, fun x hx => ?_,
      fun x hx => ?_, fun y => ?_, fun x hx hx0 => ?_⟩
    · rcases Finset.mem_insert.mp hx with hEq | hxn
      · subst x; simp only [children', ↓reduceIte] at hy
        rcases (hcw_mem y).mp hy with hy1 | hy2
        · subst y
          have hlt := hV.rank_lt u hu c hcu
          simp only [rank', ↓reduceIte, hwc.symm, hℓc.symm]; omega
        · subst y; simp only [rank', ↓reduceIte, hwℓ.symm]; omega
      · have hxw : x ≠ w := fun h => hw_n (h ▸ hxn)
        have hxℓ : x ≠ ℓ := fun h => hℓ_n (h ▸ hxn)
        dsimp only [children'] at hy; simp only [hxw, ↓reduceIte] at hy
        by_cases hxu : x = u
        · subst x; simp only [↓reduceIte] at hy
          rcases (mem_listReplace_iff hnd_u hcu).mp hy with hy1 | ⟨hyu, _⟩
          · subst y; simp only [rank', hwu.symm, hℓu.symm, ↓reduceIte]; omega
          · have hyw : y ≠ w := fun h => hw_not_child u hu (h ▸ hyu)
            have hyℓ : y ≠ ℓ := fun h => hℓ_not_child u hu (h ▸ hyu)
            have hlt := hV.rank_lt u hu y hyu
            simp only [rank', hwu.symm, hℓu.symm, hyw, hyℓ, ↓reduceIte]; omega
        · simp only [hxu, ↓reduceIte] at hy
          have hyw : y ≠ w := fun h => hw_not_child x hxn (h ▸ hy)
          have hyℓ : y ≠ ℓ := fun h => hℓ_not_child x hxn (h ▸ hy)
          have hlt := hV.rank_lt x hxn y hy
          simp only [rank', hxw, hxℓ, hyw, hyℓ, ↓reduceIte]; omega
    · rcases Finset.mem_insert.mp hx with hEq | hxn
      · subst x; simp only [children', ↓reduceIte] at hy
        rcases (hcw_mem y).mp hy with hy1 | hy2
        · subst y
          exact (hV.child_mem u hu c hcu).elim
            (fun h => Or.inl (Finset.mem_insert_of_mem h))
            (fun h => Or.inr (Finset.mem_insert_of_mem h))
        · subst y; exact Or.inr (Finset.mem_insert_self ℓ leaves)
      · have hxw : x ≠ w := fun h => hw_n (h ▸ hxn)
        dsimp only [children'] at hy; simp only [hxw, ↓reduceIte] at hy
        by_cases hxu : x = u
        · subst x; simp only [↓reduceIte] at hy
          rcases (mem_listReplace_iff hnd_u hcu).mp hy with hy1 | ⟨hyu, _⟩
          · subst y; exact Or.inl (Finset.mem_insert_self w nodes)
          · exact (hV.child_mem u hu y hyu).elim
              (fun h => Or.inl (Finset.mem_insert_of_mem h))
              (fun h => Or.inr (Finset.mem_insert_of_mem h))
        · simp only [hxu, ↓reduceIte] at hy
          exact (hV.child_mem x hxn y hy).elim
            (fun h => Or.inl (Finset.mem_insert_of_mem h))
            (fun h => Or.inr (Finset.mem_insert_of_mem h))
    · rcases Finset.mem_insert.mp hx₁ with h1 | hx₁n <;>
        rcases Finset.mem_insert.mp hx₂ with h2 | hx₂n
      · exact hne (h1.trans h2.symm)
      · subst x₁; simp only [children', ↓reduceIte] at hy₁
        have hx₂w : x₂ ≠ w := fun h => hw_n (h ▸ hx₂n)
        dsimp only [children'] at hy₂; simp only [hx₂w, ↓reduceIte] at hy₂
        rcases (hcw_mem y).mp hy₁ with hy1 | hy2
        · subst y
          by_cases h2u : x₂ = u
          · subst x₂; simp only [↓reduceIte] at hy₂
            rcases (mem_listReplace_iff hnd_u hcu).mp hy₂ with hEq | ⟨_, hnec⟩
            · exact hwc hEq.symm
            · exact hnec rfl
          · simp only [h2u, ↓reduceIte] at hy₂
            exact hV.children_disj u hu x₂ hx₂n (Ne.symm h2u) c hcu hy₂
        · subst y
          by_cases h2u : x₂ = u
          · subst x₂; simp only [↓reduceIte] at hy₂
            rcases (mem_listReplace_iff hnd_u hcu).mp hy₂ with hEq | ⟨hℓu', _⟩
            · exact hwℓ hEq.symm
            · exact hℓ_not_child u hu hℓu'
          · simp only [h2u, ↓reduceIte] at hy₂
            exact hℓ_not_child x₂ hx₂n hy₂
      · subst x₂; simp only [children', ↓reduceIte] at hy₂
        have hx₁w : x₁ ≠ w := fun h => hw_n (h ▸ hx₁n)
        dsimp only [children'] at hy₁; simp only [hx₁w, ↓reduceIte] at hy₁
        rcases (hcw_mem y).mp hy₂ with hy1 | hy2
        · subst y
          by_cases h1u : x₁ = u
          · subst x₁; simp only [↓reduceIte] at hy₁
            rcases (mem_listReplace_iff hnd_u hcu).mp hy₁ with hEq | ⟨_, hnec⟩
            · exact hwc hEq.symm
            · exact hnec rfl
          · simp only [h1u, ↓reduceIte] at hy₁
            exact hV.children_disj u hu x₁ hx₁n (Ne.symm h1u) c hcu hy₁
        · subst y
          by_cases h1u : x₁ = u
          · subst x₁; simp only [↓reduceIte] at hy₁
            rcases (mem_listReplace_iff hnd_u hcu).mp hy₁ with hEq | ⟨hℓu', _⟩
            · exact hwℓ hEq.symm
            · exact hℓ_not_child u hu hℓu'
          · simp only [h1u, ↓reduceIte] at hy₁
            exact hℓ_not_child x₁ hx₁n hy₁
      · have hx₁w : x₁ ≠ w := fun h => hw_n (h ▸ hx₁n)
        have hx₂w : x₂ ≠ w := fun h => hw_n (h ▸ hx₂n)
        dsimp only [children'] at hy₁ hy₂
        simp only [hx₁w, ↓reduceIte] at hy₁
        simp only [hx₂w, ↓reduceIte] at hy₂
        by_cases h1u : x₁ = u
        · subst x₁; have h2u : x₂ ≠ u := Ne.symm hne
          simp only [↓reduceIte] at hy₁; simp only [h2u, ↓reduceIte] at hy₂
          rcases (mem_listReplace_iff hnd_u hcu).mp hy₁ with hy1 | ⟨hy₁u, _⟩
          · subst y; exact hw_not_child x₂ hx₂n hy₂
          · exact hV.children_disj u hu x₂ hx₂n hne y hy₁u hy₂
        · by_cases h2u : x₂ = u
          · subst x₂; simp only [h1u, ↓reduceIte] at hy₁; simp only [↓reduceIte] at hy₂
            rcases (mem_listReplace_iff hnd_u hcu).mp hy₂ with hy2 | ⟨hy₂u, _⟩
            · subst y; exact hw_not_child x₁ hx₁n hy₁
            · exact hV.children_disj x₁ hx₁n u hu hne y hy₁ hy₂u
          · simp only [h1u, ↓reduceIte] at hy₁; simp only [h2u, ↓reduceIte] at hy₂
            exact hV.children_disj x₁ hx₁n x₂ hx₂n hne y hy₁ hy₂
    · rcases Finset.mem_insert.mp hx with hEq | hxn
      · subst x; simp only [children', ↓reduceIte] at h0
        rcases (hcw_mem 0).mp h0 with h | h
        · exact hc_ne0 h.symm
        · exact hℓ0 h.symm
      · have hxw : x ≠ w := fun h => hw_n (h ▸ hxn)
        dsimp only [children'] at h0; simp only [hxw, ↓reduceIte] at h0
        by_cases hxu : x = u
        · subst x; simp only [↓reduceIte] at h0
          rcases (mem_listReplace_iff hnd_u hcu).mp h0 with h | ⟨h0u, _⟩
          · exact hw0 h.symm
          · exact hV.root_not_child u hu h0u
        · simp only [hxu, ↓reduceIte] at h0; exact hV.root_not_child x hxn h0
    · by_cases hxw : x = w
      · subst x; refine ⟨u, Finset.mem_insert_of_mem hu, ?_⟩
        simp only [children', hwu.symm, ↓reduceIte]
        exact (mem_listReplace_iff hnd_u hcu).mpr (Or.inl rfl)
      · by_cases hxc : x = c
        · subst x; refine ⟨w, Finset.mem_insert_self w nodes, ?_⟩
          simp only [children', ↓reduceIte]; exact (hcw_mem c).mpr (Or.inl rfl)
        · by_cases hxℓ : x = ℓ
          · subst x; refine ⟨w, Finset.mem_insert_self w nodes, ?_⟩
            simp only [children', ↓reduceIte]; exact (hcw_mem ℓ).mpr (Or.inr rfl)
          · have hx_old : (x ∈ nodes ∧ x ≠ 0) ∨ x ∈ leaves :=
              hx.elim (fun ⟨h, h0⟩ => Or.inl ⟨(Finset.mem_insert.mp h).resolve_left hxw, h0⟩)
                (fun h => Or.inr ((Finset.mem_insert.mp h).resolve_left hxℓ))
            obtain ⟨q, hqn, hxq⟩ := hV.has_parent x hx_old
            have hqw : q ≠ w := fun h => hw_n (h ▸ hqn)
            refine ⟨q, Finset.mem_insert_of_mem hqn, ?_⟩
            dsimp only [children']; simp only [hqw, ↓reduceIte]
            by_cases hqu : q = u
            · subst q; simp only [↓reduceIte]
              exact (mem_listReplace_iff hnd_u hcu).mpr (Or.inr ⟨hxq, hxc⟩)
            · simp only [hqu, ↓reduceIte]; exact hxq
    · rcases Finset.mem_insert.mp hy with hyℓ | hyl
      · subst y; simp [leavesOf', hwℓ.symm]
      · rw [hlo_old y (Or.inr hyl)]; exact hprops.2.1 y hyl
    · rcases Finset.mem_insert.mp hx with hEq | hxn
      · subst x; simp only [children', leavesOf', ↓reduceIte]; exact hfm_w.symm
      · have hxw : x ≠ w := fun h => hw_n (h ▸ hxn)
        dsimp only [children']; simp only [hxw, ↓reduceIte]
        by_cases hxu : x = u
        · subst x; simp only [↓reduceIte]; exact hfm_u.symm
        · simp only [hxu, ↓reduceIte]
          rw [hlo_old x (Or.inl hxn), hprops.2.2.1 x hxn hxu]
          exact List.flatMap_congr fun z hz => (hlo_old z (hV.child_mem x hxn z hz)).symm
    · rw [hlo0]
      by_cases hxw : x = w
      · subst x; simp only [leavesOf', ↓reduceIte]; exact hlw_inf
      · by_cases hxℓ : x = ℓ
        · subst x; simp only [leavesOf', hwℓ.symm, ↓reduceIte]
          exact singleton_infix_of_mem ((mem_listInsertAfter_iff hrRef_0).mpr (Or.inl rfl))
        · have hx_old : x ∈ nodes ∨ x ∈ leaves :=
            hx.elim (fun h => Or.inl ((Finset.mem_insert.mp h).resolve_left hxw))
              (fun h => Or.inr ((Finset.mem_insert.mp h).resolve_left hxℓ))
          rw [hlo_old x hx_old]; exact hprops.2.2.2.1 x hx_old
    · by_cases hxw : x = w
      · subst x; simp only [leavesOf', ↓reduceIte]; exact hlw_ne
      · by_cases hxℓ : x = ℓ
        · subst x; simp [leavesOf', hwℓ.symm]
        · have hx_old : (x ∈ nodes ∧ x ≠ 0) ∨ x ∈ leaves :=
            hx.elim (fun ⟨h, h0⟩ => Or.inl ⟨(Finset.mem_insert.mp h).resolve_left hxw, h0⟩)
              (fun h => Or.inr ((Finset.mem_insert.mp h).resolve_left hxℓ))
          rw [hlo_old x (hx_old.elim (fun h => Or.inl h.1) Or.inr)]
          exact hprops.2.2.2.2.1 x hx_old
    · rw [hlo0, mem_listInsertAfter_iff hrRef_0, hV.mem_leavesOf_root y, Finset.mem_insert]
    · rcases Finset.mem_insert.mp hx with hEq | hxn
      · subst x; simp only [children', ↓reduceIte]; exact Or.inl (by omega)
      · have hxw : x ≠ w := fun h => hw_n (h ▸ hxn)
        dsimp only [children']; simp only [hxw, ↓reduceIte]
        by_cases hxu : x = u
        · subst x; simp only [↓reduceIte]
          have hlen := hu_ok.resolve_left hx0
          exact Or.inl (by rw [hlen_u']; exact hlen)
        · simp only [hxu, ↓reduceIte]
          rcases hV.nonroot_children x hxn hx0 with h2 | ⟨y, hyl, h1⟩
          · exact Or.inl h2
          · exact Or.inr ⟨y, Finset.mem_insert_of_mem hyl, h1⟩
  by_cases hlt_c : kc + 1 < (children u).length
  · -- Branch 1: `t.nextSib c = some c₂`, `children' w = [c, ℓ]`.
    set c₂ := (children u)[kc + 1]'hlt_c
    have hnxt_some : t.nextSib c = some c₂ := by rw [hnxt_c]; simp [hlt_c, c₂]
    obtain ⟨hne_c', hsep_c⟩ := hV.sepLeaf_eq u hu kc hlt_c
    simp only [hck] at hne_c' hsep_c
    set r := (leavesOf c).getLast hne_c
    have hsep_c_r : t.sepLeaf c = r := hsep_c
    have hr_c : r ∈ leavesOf c := List.getLast_mem hne_c
    have hr_u : r ∈ leavesOf u := hV.toValidBase.mem_leavesOf_of_child hu hcu hr_c
    have hr_0 : r ∈ leavesOf 0 := (hV.leavesOf_infix u (Or.inl hu)).subset hr_u
    have hr_leaves : r ∈ leaves := (hV.mem_leavesOf_root r).mp hr_0
    have hr_ne_ℓ : r ≠ ℓ := fun h => hℓ_l (h ▸ hr_leaves)
    have hprops := leavesOfAnc_props hV.toValidBase hu hcu hne_c rfl hℓ_l
    let children' : ℕ → List ℕ := fun x =>
      if x = w then [c, ℓ] else if x = u then listReplace (children u) c w else children x
    let leavesOf' : ℕ → List ℕ := fun x =>
      if x = w then leavesOf c ++ [ℓ]
      else if x = ℓ then [ℓ]
      else leavesOfAnc leavesOf rank u r ℓ x
    have hlo_old : ∀ x, x ∈ nodes ∨ x ∈ leaves →
        leavesOf' x = leavesOfAnc leavesOf rank u r ℓ x := fun x hx => by
      have hxw : x ≠ w := fun h => hx.elim (fun hn => hw_n (h ▸ hn)) (fun hl => hw_l (h ▸ hl))
      have hxℓ : x ≠ ℓ := fun h => hx.elim (fun hn => hℓ_n (h ▸ hn)) (fun hl => hℓ_l (h ▸ hl))
      simp only [leavesOf', hxw, hxℓ, ↓reduceIte]
    have hlo0 : leavesOf' 0 = listInsertAfter (leavesOf 0) r ℓ := by
      rw [hlo_old 0 (Or.inl hV.root_mem), hprops.1]
    have hlo_c : leavesOf' c = leavesOf c := by
      rw [hlo_old c (hV.child_mem u hu c hcu), leavesOfAnc_of_gt (hV.rank_lt u hu c hcu)]
    have hfm_w : [c, ℓ].flatMap leavesOf' = leavesOf c ++ [ℓ] := by
      simp [List.flatMap_cons, hlo_c, leavesOf', hwℓ.symm]
    have hfm_u : (listReplace (children u) c w).flatMap leavesOf' = leavesOf' u := by
      rw [hlo_old u (Or.inl hu), leavesOfAnc_of_mem_le hr_u le_rfl]
      rw [hV.leavesOf_node u hu, flatMap_listInsertAfter_of_nodup
        (hV.leavesOf_node u hu ▸ hV.leavesOf_nodup (Or.inl hu))]
      have h1 : ∀ (L : List ℕ), L.Nodup → (∀ z ∈ L, z ∈ children u) →
          (listReplace L c w).flatMap leavesOf' =
            L.flatMap (fun z => listInsertAfter (leavesOf z) r ℓ) := by
        intro L hndL hLsub
        induction L with
        | nil => rfl
        | cons a rest ih =>
          have hnd_r : rest.Nodup := (List.nodup_cons.mp hndL).2
          have ha_u : a ∈ children u := hLsub a List.mem_cons_self
          have hrest_u : ∀ z ∈ rest, z ∈ children u :=
            fun z hz => hLsub z (List.mem_cons_of_mem _ hz)
          by_cases hac : a = c
          · subst a
            have hnd_c : (leavesOf c).Nodup :=
              hV.toValidBase.leavesOf_nodup (hV.child_mem u hu c hcu)
            have hhead : leavesOf' w = listInsertAfter (leavesOf c) r ℓ := by
              simp only [leavesOf', ↓reduceIte, r, listInsertAfter_eq_append_of_getLast hne_c hnd_c]
            simp only [listReplace_cons, ↓reduceIte, List.flatMap_cons, hhead]
            congr 1
            refine List.flatMap_congr fun z hz => ?_
            have hzc : z ≠ c := fun h => (List.nodup_cons.mp hndL).1 (h ▸ hz)
            have hrz : r ∉ leavesOf z :=
              hV.toValidBase.disjoint_leavesOf_children hu hcu (hrest_u z hz) (Ne.symm hzc) r hr_c
            rw [hlo_old z (hV.child_mem u hu z (hrest_u z hz)), leavesOfAnc_of_not_mem hrz,
              listInsertAfter_of_not_mem hrz]
          · simp only [listReplace_cons, hac, ↓reduceIte, List.flatMap_cons]
            have hra : r ∉ leavesOf a :=
              hV.toValidBase.disjoint_leavesOf_children hu hcu ha_u (Ne.symm hac) r hr_c
            rw [hlo_old a (hV.child_mem u hu a ha_u), leavesOfAnc_of_not_mem hra,
              listInsertAfter_of_not_mem hra]
            congr 1; exact ih hnd_r hrest_u
      exact h1 (children u) hnd_u (fun _ h => h)
    have hlw_inf : leavesOf c ++ [ℓ] <:+: listInsertAfter (leavesOf 0) r ℓ := by
      have hnd_c : (leavesOf c).Nodup := hV.toValidBase.leavesOf_nodup (hV.child_mem u hu c hcu)
      have hstep : leavesOf c ++ [ℓ] = listInsertAfter (leavesOf c) r ℓ :=
        (listInsertAfter_eq_append_of_getLast hne_c hnd_c).symm
      rw [hstep]
      exact infix_listInsertAfter_of_mem hV.dll.nodup
        (hV.leavesOf_infix c (hV.child_mem u hu c hcu)) hr_c
    have hcore := htree_core [c, ℓ] c hcu hne_c (leavesOf c ++ [ℓ])
      (fun z => by simp) rfl (by simp) hlw_inf ⟨hfm_w, hfm_u⟩
    have hL0'_ne : leavesOf' 0 ≠ [] := by
      rw [hlo0]; intro hnil
      have h := (mem_listInsertAfter_iff hr_0 (y := ℓ) (z := ℓ)).mpr (Or.inl rfl)
      rw [hnil] at h; simp at h
    refine ⟨children', leavesOf', rank', ?_,
      fun x hx hne => by simp [children', show x ≠ w from fun h => hw_n (h ▸ hx), hne],
      by simp [children', hwu.symm], fun z => by simp [children'], hL0'_ne⟩
    have hop : t.splitEdgeAndAddLeaf u c w ℓ =
        let t1 := t.dllInsertAfter r ℓ
        let prv := t.prevSib c
        { t1 with
          firstChild := fun x =>
            if x = w then some c
            else if x = u ∧ t.firstChild u = some c then some w
            else t1.firstChild x
          prevSib := fun x =>
            if x = w then prv else if x = c₂ then some w
            else if x = c then none else if x = ℓ then some c else t1.prevSib x
          nextSib := fun x =>
            if x = w then some c₂ else if prv = some x then some w
            else if x = c then some ℓ else if x = ℓ then none else t1.nextSib x
          sepLeaf := fun x => if x = w then ℓ else if x = c then r else t1.sepLeaf x
          rightOwner := fun x =>
            if x = ℓ then some w else if x = r then some c else t1.rightOwner x } := by
      unfold splitEdgeAndAddLeaf; rw [hnxt_some]; dsimp only; rw [hsep_c_r]
    rw [hop]
    have hne_r_other : ∀ x ∈ nodes, ∀ j (hj : j + 1 < (children x).length),
        let d := (children x)[j]'(by omega)
        d ≠ c → ∀ hne : leavesOf d ≠ [], (leavesOf d).getLast hne ≠ r := by
      intro x hxn j hj d hd_ne hne hgl
      have hgl_eq : (leavesOf ((children x)[j]'(by omega))).getLast hne =
          (leavesOf ((children u)[kc]'(by omega))).getLast (hck.symm ▸ hne_c) := by
        rw [hgl]; simp [hck, r]
      have heq := hV.toValidBase.unique_rightOwner hxn hu hj hlt_c hne (hck.symm ▸ hne_c) hgl_eq
      exact hd_ne (heq.trans hck)
    have hdll' : IsDLL (leavesOf' 0) (t.dllInsertAfter r ℓ).headLeaf
        (t.dllInsertAfter r ℓ).tailLeaf (t.dllInsertAfter r ℓ).prevLeaf
        (t.dllInsertAfter r ℓ).nextLeaf := by
      rw [hlo0]; exact hV.dll.insertAfter hr_0 hℓ_not_0
    have hc₂_ne_c : c₂ ≠ c := fun h => by
      have := (List.Nodup.getElem_inj_iff hnd_u).mp (h.trans hck.symm); omega
    have hprv_ne_c : t.prevSib c ≠ some c := by
      rw [hprv_c]; split_ifs with h0
      · simp
      · simp only [Option.some.injEq, ne_eq]
        intro hEq; have := (List.Nodup.getElem_inj_iff hnd_u).mp (hEq.trans hck.symm); omega
    have hprv_ne_ℓ : t.prevSib c ≠ some ℓ := by
      rw [hprv_c]; split_ifs with h0
      · simp
      · simp only [Option.some.injEq, ne_eq]
        intro hEq; exact hℓ_not_child u hu (hEq ▸ List.getElem_mem _)
    have hc₂_ne_ℓ : c₂ ≠ ℓ := fun h => hℓ_not_child u hu (h ▸ List.getElem_mem _)
    have hsib' : ∀ x ∈ insert w nodes,
        IsSibList (children' x)
          (if x = w then some c else if x = u ∧ t.firstChild u = some c then some w
            else t.firstChild x)
          (fun z => if z = w then t.prevSib c else if z = c₂ then some w
            else if z = c then none else if z = ℓ then some c else t.prevSib z)
          (fun z => if z = w then some c₂ else if t.prevSib c = some z then some w
            else if z = c then some ℓ else if z = ℓ then none else t.nextSib z) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with hEq | hxn
      · subst x; simp only [children', ↓reduceIte]
        refine ⟨by simp [hℓc.symm], rfl, fun i hi => ?_, fun i hi => ?_⟩
        · cases i with
          | zero => simp [hwc.symm, hc₂_ne_c.symm]
          | succ m =>
            have hm0 : m = 0 := by simp at hi; omega
            subst m; simp [hwℓ.symm, hc₂_ne_ℓ.symm, hℓc]
        · cases i with
          | zero => simp [hwc.symm, hprv_ne_c]
          | succ m =>
            have hm0 : m = 0 := by simp at hi; omega
            subst m; simp [hwℓ.symm, hprv_ne_ℓ, hℓc]
      · have hxw : x ≠ w := fun h => hw_n (h ▸ hxn)
        simp only [children', hxw, ↓reduceIte]
        by_cases hxu : x = u
        · subst x; simp only [↓reduceIte, true_and]
          have hS' := (hV.sib u hu).replace hcu (hw_not_child u hu)
          rw [hnxt_some] at hS'
          refine hS'.congr rfl (fun z hz => ?_) (fun z hz => ?_)
          · have hzc : z ≠ c := fun h => by
              rcases (mem_listReplace_iff hnd_u hcu).mp (h ▸ hz) with hEq | ⟨_, hne⟩
              · exact hwc hEq.symm
              · exact hne rfl
            have hzℓ : z ≠ ℓ := fun h => by
              rcases (mem_listReplace_iff hnd_u hcu).mp (h ▸ hz) with hEq | ⟨hℓu', _⟩
              · exact hwℓ hEq.symm
              · exact hℓ_not_child u hu hℓu'
            by_cases hzw : z = w
            · simp [hzw]
            · by_cases hzc₂ : z = c₂
              · subst z; simp [hzw]
              · simp [hzw, hzc₂, Ne.symm hzc₂, hzc, hzℓ]
          · have hzc : z ≠ c := fun h => by
              rcases (mem_listReplace_iff hnd_u hcu).mp (h ▸ hz) with hEq | ⟨_, hne⟩
              · exact hwc hEq.symm
              · exact hne rfl
            have hzℓ : z ≠ ℓ := fun h => by
              rcases (mem_listReplace_iff hnd_u hcu).mp (h ▸ hz) with hEq | ⟨hℓu', _⟩
              · exact hwℓ hEq.symm
              · exact hℓ_not_child u hu hℓu'
            simp [hzc, hzℓ]
        · simp only [hxu, ↓reduceIte, false_and]
          refine (hV.sib x hxn).congr rfl (fun z hz => ?_) (fun z hz => ?_)
          · have hzw : z ≠ w := fun h => hw_not_child x hxn (h ▸ hz)
            have hzℓ : z ≠ ℓ := fun h => hℓ_not_child x hxn (h ▸ hz)
            have hzc : z ≠ c := fun h => hV.children_disj u hu x hxn (Ne.symm hxu) c hcu (h ▸ hz)
            have hzc₂ : z ≠ c₂ := fun h =>
              hV.children_disj u hu x hxn (Ne.symm hxu) c₂ (List.getElem_mem _) (h ▸ hz)
            simp [hzw, hzc₂, hzc, hzℓ]
          · have hzw : z ≠ w := fun h => hw_not_child x hxn (h ▸ hz)
            have hzℓ : z ≠ ℓ := fun h => hℓ_not_child x hxn (h ▸ hz)
            have hzc : z ≠ c := fun h => hV.children_disj u hu x hxn (Ne.symm hxu) c hcu (h ▸ hz)
            have hzprv : t.prevSib c ≠ some z := by
              rw [hprv_c]; split_ifs with h0
              · simp
              · simp only [Option.some.injEq, ne_eq]
                intro hEq
                exact hV.children_disj u hu x hxn (Ne.symm hxu) z (hEq ▸ List.getElem_mem _) hz
            simp [hzw, hzprv, hzc, hzℓ]
    have hsep' : ∀ x ∈ insert w nodes, ∀ i (hi : i + 1 < (children' x).length),
        let d := (children' x)[i]'(by omega)
        ∃ hne : leavesOf' d ≠ [],
          (if d = w then ℓ else if d = c then r else t.sepLeaf d) = (leavesOf' d).getLast hne := by
      intro x hx i hi
      rcases Finset.mem_insert.mp hx with hEq | hxn
      · subst x
        have hi0 : i = 0 := by simp [children'] at hi; omega
        subst i
        have hce : (children' w)[0]'(by simp [children']) = c := by simp [children']
        simp only [hce, hwc.symm, ↓reduceIte, hlo_c]
        exact ⟨hne_c, rfl⟩
      · have hxw : x ≠ w := fun h => hw_n (h ▸ hxn)
        by_cases hxu : x = u
        · subst x
          have hi_u : i + 1 < (listReplace (children u) c w).length := by
            simpa [children', hwu.symm] using hi
          have hce : (children' u)[i]'(by omega) =
              (listReplace (children u) c w)[i]'(by omega) := by simp [children', hwu.symm]
          simp only [hce, hget_u' i (by omega)]
          by_cases hik : i = kc
          · subst i
            simp only [↓reduceIte, leavesOf']
            refine ⟨by simp, ?_⟩
            rw [List.getLast_append_of_ne_nil (by simp) (List.cons_ne_nil _ _)]; rfl
          · simp only [hik, ↓reduceIte]
            have hd_mem : (children u)[i]'(by omega) ∈ children u := List.getElem_mem _
            have hdw : (children u)[i]'(by omega) ≠ w := fun h => hw_not_child u hu (h ▸ hd_mem)
            have hdc : (children u)[i]'(by omega) ≠ c :=
              fun h => hik ((List.Nodup.getElem_inj_iff hnd_u).mp (h.trans hck.symm))
            have hrd : r ∉ leavesOf ((children u)[i]'(by omega)) :=
              hV.toValidBase.disjoint_leavesOf_children hu hcu hd_mem (Ne.symm hdc) r hr_c
            have hld : leavesOf' ((children u)[i]'(by omega)) =
                leavesOf ((children u)[i]'(by omega)) := by
              rw [hlo_old _ (hV.child_mem u hu _ hd_mem), leavesOfAnc_of_not_mem hrd]
            simp only [hdw, hdc, ↓reduceIte, hld]
            exact hV.sepLeaf_eq u hu i (by omega)
        · have hi_x : i + 1 < (children x).length := by simpa [children', hxw, hxu] using hi
          have hce : (children' x)[i]'(by omega) = (children x)[i]'(by omega) := by
            simp [children', hxw, hxu]
          simp only [hce]
          have hd_mem : (children x)[i]'(by omega) ∈ children x := List.getElem_mem _
          have hdw : (children x)[i]'(by omega) ≠ w := fun h => hw_not_child x hxn (h ▸ hd_mem)
          have hdc : (children x)[i]'(by omega) ≠ c :=
            fun h => hV.children_disj u hu x hxn (Ne.symm hxu) c hcu (h ▸ hd_mem)
          obtain ⟨hne_d, hsep_d⟩ := hV.sepLeaf_eq x hxn i hi_x
          have hgl_ne_r := hne_r_other x hxn i hi_x hdc hne_d
          obtain ⟨hne_d', hgl_d'⟩ := hprops.2.2.2.2.2 _ (hV.child_mem x hxn _ hd_mem) hne_d
          simp only [hlo_old _ (hV.child_mem x hxn _ hd_mem), hdw, hdc, ↓reduceIte]
          refine ⟨hne_d', ?_⟩
          rw [hgl_d']
          have hneg : ¬ ((leavesOf ((children x)[i]'(by omega))).getLast hne_d =
              (leavesOf c).getLast hne_c ∧ rank ((children x)[i]'(by omega)) ≤ rank u) :=
            fun h => hgl_ne_r h.1
          simp only [hneg, ↓reduceIte]
          exact hsep_d
    have hro' : ∀ y ∈ insert ℓ leaves, ∀ z,
        (if y = ℓ then some w else if y = r then some c else t.rightOwner y) = some z ↔
          ∃ x ∈ insert w nodes, ∃ i, ∃ hi : i + 1 < (children' x).length,
            (children' x)[i]'(by omega) = z ∧
            (if z = w then ℓ else if z = c then r else t.sepLeaf z) = y := by
      intro y hy z
      by_cases hyℓ : y = ℓ
      · subst y
        simp only [↓reduceIte, Option.some.injEq]
        constructor
        · rintro rfl
          refine ⟨u, Finset.mem_insert_of_mem hu, kc,
            by simp only [children', hwu.symm, ↓reduceIte, hlen_u']; exact hlt_c, ?_, by simp⟩
          simp only [children', hwu.symm, ↓reduceIte]; rw [hget_u' kc (by omega)]; simp
        · rintro ⟨x, hx, i, hi, hxi, hsep⟩
          by_cases hzw : z = w
          · exact hzw.symm
          · exfalso
            simp only [hzw, ↓reduceIte] at hsep
            by_cases hzc : z = c
            · simp only [hzc, ↓reduceIte] at hsep; exact hr_ne_ℓ hsep
            · simp only [hzc, ↓reduceIte] at hsep
              rcases Finset.mem_insert.mp hx with hEq | hxn
              · subst x; have hi0 : i = 0 := by simp [children'] at hi; omega
                subst i; simp [children'] at hxi; exact hzc hxi.symm
              · have hxw : x ≠ w := fun h => hw_n (h ▸ hxn)
                have hmem_l : t.sepLeaf z ∈ leaves := by
                  by_cases hxu : x = u
                  · subst x
                    have hi_u : i + 1 < (listReplace (children u) c w).length := by
                      simpa [children', hwu.symm] using hi
                    have hxi' : (listReplace (children u) c w)[i]'(by omega) = z := by
                      simpa [children', hwu.symm] using hxi
                    rw [hget_u' i (by omega)] at hxi'
                    by_cases hik : i = kc
                    · simp [hik] at hxi'; exact absurd hxi'.symm hzw
                    · simp only [hik, ↓reduceIte] at hxi'
                      obtain ⟨hne_z, hgl_z⟩ := hV.sepLeaf_eq u hu i (by omega)
                      rw [← hxi', hgl_z]
                      exact hV.toValidBase.mem_leaves_of_mem_leavesOf
                        (hV.child_mem u hu _ (List.getElem_mem _)) (List.getLast_mem hne_z)
                  · have hi_x : i + 1 < (children x).length := by
                      simpa [children', hxw, hxu] using hi
                    have hxi' : (children x)[i]'(by omega) = z := by
                      simpa [children', hxw, hxu] using hxi
                    obtain ⟨hne_z, hgl_z⟩ := hV.sepLeaf_eq x hxn i hi_x
                    rw [← hxi', hgl_z]
                    exact hV.toValidBase.mem_leaves_of_mem_leavesOf
                      (hV.child_mem x hxn _ (List.getElem_mem _)) (List.getLast_mem hne_z)
                exact hℓ_l (hsep ▸ hmem_l)
      · by_cases hyr : y = r
        · subst y
          simp only [hr_ne_ℓ, ↓reduceIte, Option.some.injEq]
          constructor
          · rintro rfl
            exact ⟨w, Finset.mem_insert_self w nodes, 0, by simp [children'], by simp [children'],
              by simp [hwc.symm]⟩
          · rintro ⟨x, hx, i, hi, hxi, hsep⟩
            by_cases hzc : z = c
            · exact hzc.symm
            · exfalso
              by_cases hzw : z = w
              · simp [hzw] at hsep; exact hr_ne_ℓ hsep.symm
              · simp only [hzw, hzc, ↓reduceIte] at hsep
                rcases Finset.mem_insert.mp hx with hEq | hxn
                · subst x; have hi0 : i = 0 := by simp [children'] at hi; omega
                  subst i; simp [children'] at hxi; exact hzc hxi.symm
                · have hxw : x ≠ w := fun h => hw_n (h ▸ hxn)
                  have hxi_old : ∃ hi' : i + 1 < (children x).length,
                      (children x)[i]'(by omega) = z := by
                    by_cases hxu : x = u
                    · subst x
                      have hi_u : i + 1 < (listReplace (children u) c w).length := by
                        simpa [children', hwu.symm] using hi
                      have hxi' : (listReplace (children u) c w)[i]'(by omega) = z := by
                        simpa [children', hwu.symm] using hxi
                      rw [hget_u' i (by omega)] at hxi'
                      by_cases hik : i = kc
                      · simp [hik] at hxi'; exact absurd hxi'.symm hzw
                      · simp only [hik, ↓reduceIte] at hxi'; exact ⟨by omega, hxi'⟩
                    · have hi_x : i + 1 < (children x).length := by
                        simpa [children', hxw, hxu] using hi
                      exact ⟨hi_x, by simpa [children', hxw, hxu] using hxi⟩
                  obtain ⟨hi', hxi'⟩ := hxi_old
                  obtain ⟨hne_z, hgl_z⟩ := hV.sepLeaf_eq x hxn i hi'
                  exact hne_r_other x hxn i hi' (hxi' ▸ hzc) hne_z
                    (hgl_z.symm.trans (by rw [hxi', hsep]))
        · have hyl : y ∈ leaves := (Finset.mem_insert.mp hy).resolve_left hyℓ
          simp only [hyℓ, hyr, ↓reduceIte]
          rw [hV.rightOwner_iff y hyl z]
          constructor
          · rintro ⟨x, hxn, j, hj, hxj, hsep_z⟩
            have hxw : x ≠ w := fun h => hw_n (h ▸ hxn)
            have hzw : z ≠ w := fun h => hw_not_child x hxn (h ▸ hxj ▸ List.getElem_mem _)
            have hzc : z ≠ c := fun h => hyr (hsep_z.symm.trans (h ▸ hsep_c_r))
            refine ⟨x, Finset.mem_insert_of_mem hxn, j, ?_, ?_, by simp [hzw, hzc, hsep_z]⟩
            · dsimp only [children']; simp only [hxw, ↓reduceIte]
              split_ifs with hxu
              · subst x; omega
              · exact hj
            · by_cases hxu : x = u
              · subst x
                have hce : (children' u)[j]'(by simp [children', hwu.symm, hlen_u']; omega) =
                    (listReplace (children u) c w)[j]'(by omega) := by simp [children', hwu.symm]
                rw [hce, hget_u' j (by omega)]
                have hjk : j ≠ kc := fun h => hzc (hxj.symm.trans (by subst h; exact hck))
                simp [hjk, hxj]
              · simpa [children', hxw, hxu] using hxj
          · rintro ⟨x, hx, i, hi, hxi, hsep_z⟩
            by_cases hzw : z = w
            · simp [hzw] at hsep_z; exact absurd hsep_z.symm hyℓ
            · by_cases hzc : z = c
              · simp only [hzc, hwc.symm, ↓reduceIte] at hsep_z; exact absurd hsep_z.symm hyr
              · simp only [hzw, hzc, ↓reduceIte] at hsep_z
                rcases Finset.mem_insert.mp hx with hEq | hxn
                · subst x; have hi0 : i = 0 := by simp [children'] at hi; omega
                  subst i; simp [children'] at hxi; exact absurd hxi.symm hzc
                · have hxw : x ≠ w := fun h => hw_n (h ▸ hxn)
                  by_cases hxu : x = u
                  · subst x
                    have hi_u : i + 1 < (listReplace (children u) c w).length := by
                      simpa [children', hwu.symm] using hi
                    have hxi' : (listReplace (children u) c w)[i]'(by omega) = z := by
                      simpa [children', hwu.symm] using hxi
                    rw [hget_u' i (by omega)] at hxi'
                    by_cases hik : i = kc
                    · simp [hik] at hxi'; exact absurd hxi'.symm hzw
                    · simp only [hik, ↓reduceIte] at hxi'
                      exact ⟨u, hu, i, by omega, hxi', hsep_z⟩
                  · have hi_x : i + 1 < (children x).length := by
                      simpa [children', hxw, hxu] using hi
                    exact ⟨x, hxn, i, hi_x, by simpa [children', hxw, hxu] using hxi, hsep_z⟩
    exact ⟨{
      root_mem := Finset.mem_insert_of_mem hV.root_mem
      rank_root := by simp [rank', hw0.symm, hℓ0.symm, hV.rank_root]
      nodes_even := fun x hx =>
        (Finset.mem_insert.mp hx).elim (fun h => h ▸ hw_even) (hV.nodes_even x)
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
  · have hlast : kc + 1 = (children u).length := by omega
    have hnxt_none : t.nextSib c = none := by rw [hnxt_c]; simp [hlt_c]
    by_cases hk0 : kc = 0
    · -- Branch 3: `children u = [c]`, `u = 0`.
      have hu0 : u = 0 := hu_ok.resolve_right (by omega)
      have hprv_none : t.prevSib c = none := by rw [hprv_c]; simp [hk0]
      have hcs_u : children u = [c] := by
        cases h : children u with
        | nil => rw [h] at hkc; simp at hkc
        | cons a rest =>
          cases rest with
          | nil =>
            have ha : [a][kc]'(by rw [← h]; exact hkc) = c := by simpa [h] using hck
            simp only [hk0, List.getElem_cons_zero] at ha; rw [ha]
          | cons b tl => rw [h] at hlast; simp at hlast; omega
      set r := (leavesOf c).getLast hne_c
      have hr_c : r ∈ leavesOf c := List.getLast_mem hne_c
      have hr_0 : r ∈ leavesOf 0 := by
        rw [hV.leavesOf_node 0 hV.root_mem, ← hu0, hcs_u, List.flatMap_singleton]; exact hr_c
      have hr_leaves : r ∈ leaves := (hV.mem_leavesOf_root r).mp hr_0
      have hr_ne_ℓ : r ≠ ℓ := fun h => hℓ_l (h ▸ hr_leaves)
      have hL0_eq : leavesOf 0 = leavesOf c := by
        rw [hV.leavesOf_node 0 hV.root_mem, ← hu0, hcs_u, List.flatMap_singleton]
      have hr_def : (if u = 0 then t.tailLeaf.getD c else c) = r := by
        have htl : t.tailLeaf = some r := by
          rw [hV.dll.tail_eq, hL0_eq, List.getLast?_eq_some_getLast hne_c]
        simp [hu0, htl]
      have hro_r_none : t.rightOwner r = none := by
        cases hro : t.rightOwner r with
        | none => rfl
        | some d =>
          exfalso
          obtain ⟨x, hxn, j, hj, hxj, hsep_d⟩ := (hV.rightOwner_iff r hr_leaves d).mp hro
          obtain ⟨hne_d, hgl_d⟩ := hV.sepLeaf_eq x hxn j hj
          have hgl_r : (leavesOf d).getLast (hxj ▸ hne_d) = r := by
            simp only [hxj] at hgl_d; exact hgl_d.symm.trans hsep_d
          have hle_0 := (hV.toValidBase.eq_or_rank_le_of_rightSib_getLast_eq hu hcu hne_c hxn hj
            hxj (hxj ▸ hne_d) hgl_r).resolve_left (fun h => by
              have hxu := hV.toValidBase.unique_parent hxn hu (hxj ▸ List.getElem_mem _) (h ▸ hcu)
              subst x; rw [hcs_u] at hj; simp at hj)
          rw [hu0, hV.rank_root] at hle_0
          have hd0 := (hV.toValidBase.rank_eq_zero_iff
            (hV.child_mem x hxn d (hxj ▸ List.getElem_mem _))).mp (by omega)
          exact hV.root_not_child x hxn (hd0 ▸ hxj ▸ List.getElem_mem _)
      have hprops := leavesOfAnc_props hV.toValidBase hu hcu hne_c rfl hℓ_l
      let children' : ℕ → List ℕ := fun x =>
        if x = w then [c, ℓ] else if x = u then listReplace (children u) c w else children x
      let leavesOf' : ℕ → List ℕ := fun x =>
        if x = w then leavesOf c ++ [ℓ]
        else if x = ℓ then [ℓ]
        else leavesOfAnc leavesOf rank u r ℓ x
      have hlo_old : ∀ x, x ∈ nodes ∨ x ∈ leaves →
          leavesOf' x = leavesOfAnc leavesOf rank u r ℓ x := fun x hx => by
        have hxw : x ≠ w := fun h => hx.elim (fun hn => hw_n (h ▸ hn)) (fun hl => hw_l (h ▸ hl))
        have hxℓ : x ≠ ℓ := fun h => hx.elim (fun hn => hℓ_n (h ▸ hn)) (fun hl => hℓ_l (h ▸ hl))
        simp only [leavesOf', hxw, hxℓ, ↓reduceIte]
      have hlo0 : leavesOf' 0 = listInsertAfter (leavesOf 0) r ℓ := by
        rw [hlo_old 0 (Or.inl hV.root_mem), hprops.1]
      have hlo_c : leavesOf' c = leavesOf c := by
        rw [hlo_old c (hV.child_mem u hu c hcu), leavesOfAnc_of_gt (hV.rank_lt u hu c hcu)]
      have hfm_w : [c, ℓ].flatMap leavesOf' = leavesOf c ++ [ℓ] := by
        simp [List.flatMap_cons, hlo_c, leavesOf', hwℓ.symm]
      have hfm_u : (listReplace (children u) c w).flatMap leavesOf' = leavesOf' u := by
        have hnd_c : (leavesOf c).Nodup := hV.toValidBase.leavesOf_nodup (hV.child_mem u hu c hcu)
        rw [hlo_old u (Or.inl hu), leavesOfAnc_of_mem_le (hu0 ▸ hr_0) le_rfl]
        simp only [hcs_u, listReplace_cons, ↓reduceIte, List.flatMap_singleton, leavesOf']
        rw [hu0, hL0_eq, listInsertAfter_eq_append_of_getLast hne_c hnd_c]
      have hlw_inf : leavesOf c ++ [ℓ] <:+: listInsertAfter (leavesOf 0) r ℓ := by
        have hnd_c : (leavesOf c).Nodup := hV.toValidBase.leavesOf_nodup (hV.child_mem u hu c hcu)
        rw [hL0_eq, listInsertAfter_eq_append_of_getLast hne_c hnd_c]
      have hcore := htree_core [c, ℓ] c hcu hne_c (leavesOf c ++ [ℓ])
        (fun z => by simp) rfl (by simp) hlw_inf ⟨hfm_w, hfm_u⟩
      have hL0'_ne : leavesOf' 0 ≠ [] := by
        rw [hlo0]; intro hnil
        have h := (mem_listInsertAfter_iff hr_0 (y := ℓ) (z := ℓ)).mpr (Or.inl rfl)
        rw [hnil] at h; simp at h
      refine ⟨children', leavesOf', rank', ?_,
        fun x hx hne => by simp [children', show x ≠ w from fun h => hw_n (h ▸ hx), hne],
        by simp [children', hwu.symm], fun z => by simp [children'], hL0'_ne⟩
      have hop : t.splitEdgeAndAddLeaf u c w ℓ =
          let t1 := t.dllInsertAfter r ℓ
          { t1 with
            firstChild := fun x =>
              if x = u then some w else if x = w then some c else t1.firstChild x
            prevSib := fun x =>
              if x = w then none else if x = c then none else if x = ℓ then some c else t1.prevSib x
            nextSib := fun x =>
              if x = w then none else if x = c then some ℓ else if x = ℓ then none else t1.nextSib x
            sepLeaf := fun x => if x = c then r else t1.sepLeaf x
            rightOwner := fun x =>
              if x = r then some c else if x = ℓ then none else t1.rightOwner x } := by
        unfold splitEdgeAndAddLeaf
        rw [hnxt_none]; dsimp only; rw [hprv_none]; dsimp only
        rw [hr_def, hro_r_none]; simp
      rw [hop]
      have hdll' : IsDLL (leavesOf' 0) (t.dllInsertAfter r ℓ).headLeaf
          (t.dllInsertAfter r ℓ).tailLeaf (t.dllInsertAfter r ℓ).prevLeaf
          (t.dllInsertAfter r ℓ).nextLeaf := by
        rw [hlo0]; exact hV.dll.insertAfter hr_0 hℓ_not_0
      have hsib' : ∀ x ∈ insert w nodes,
          IsSibList (children' x)
            (if x = u then some w else if x = w then some c else t.firstChild x)
            (fun z => if z = w then none else if z = c then none else if z = ℓ then some c
              else t.prevSib z)
            (fun z => if z = w then none else if z = c then some ℓ else if z = ℓ then none
              else t.nextSib z) := by
        intro x hx
        rcases Finset.mem_insert.mp hx with hEq | hxn
        · subst x; simp only [children', hwu, ↓reduceIte]
          refine ⟨by simp [hℓc.symm], rfl, fun i hi => ?_, fun i hi => ?_⟩
          · cases i with
            | zero => simp [hwc.symm]
            | succ m =>
              have hm0 : m = 0 := by simp at hi; omega
              subst m; simp [hwℓ.symm, hℓc]
          · cases i with
            | zero => simp [hwc.symm]
            | succ m =>
              have hm0 : m = 0 := by simp at hi; omega
              subst m; simp [hwℓ.symm, hℓc]
        · have hxw : x ≠ w := fun h => hw_n (h ▸ hxn)
          simp only [children', hxw, ↓reduceIte]
          by_cases hxu : x = u
          · subst x; simp only [↓reduceIte, hcs_u, listReplace_cons]
            refine ⟨List.nodup_singleton w, rfl, fun i hi => ?_, fun i hi => ?_⟩
            · have hi0 : i = 0 := by simp at hi; omega
              subst i; simp
            · have hi0 : i = 0 := by simp at hi; omega
              subst i; simp
          · simp only [hxu, ↓reduceIte]
            refine (hV.sib x hxn).congr rfl (fun z hz => ?_) (fun z hz => ?_)
            · have hzw : z ≠ w := fun h => hw_not_child x hxn (h ▸ hz)
              have hzℓ : z ≠ ℓ := fun h => hℓ_not_child x hxn (h ▸ hz)
              have hzc : z ≠ c := fun h => hV.children_disj u hu x hxn (Ne.symm hxu) c hcu (h ▸ hz)
              simp [hzw, hzc, hzℓ]
            · have hzw : z ≠ w := fun h => hw_not_child x hxn (h ▸ hz)
              have hzℓ : z ≠ ℓ := fun h => hℓ_not_child x hxn (h ▸ hz)
              have hzc : z ≠ c := fun h => hV.children_disj u hu x hxn (Ne.symm hxu) c hcu (h ▸ hz)
              simp [hzw, hzc, hzℓ]
      have hsep' : ∀ x ∈ insert w nodes, ∀ i (hi : i + 1 < (children' x).length),
          let d := (children' x)[i]'(by omega)
          ∃ hne : leavesOf' d ≠ [],
            (if d = c then r else t.sepLeaf d) = (leavesOf' d).getLast hne := by
        intro x hx i hi
        rcases Finset.mem_insert.mp hx with hEq | hxn
        · subst x; have hi0 : i = 0 := by simp [children'] at hi; omega
          subst i
          have hce : (children' w)[0]'(by simp [children']) = c := by simp [children']
          simp only [hce, ↓reduceIte, hlo_c]; exact ⟨hne_c, rfl⟩
        · have hxw : x ≠ w := fun h => hw_n (h ▸ hxn)
          have hxu : x ≠ u := fun h => by
            subst x; simp [children', hwu.symm, hcs_u, listReplace_cons] at hi
          have hi_x : i + 1 < (children x).length := by simpa [children', hxw, hxu] using hi
          have hce : (children' x)[i]'(by omega) = (children x)[i]'(by omega) := by
            simp [children', hxw, hxu]
          simp only [hce]
          have hd_mem : (children x)[i]'(by omega) ∈ children x := List.getElem_mem _
          have hdc : (children x)[i]'(by omega) ≠ c :=
            fun h => hV.children_disj u hu x hxn (Ne.symm hxu) c hcu (h ▸ hd_mem)
          obtain ⟨hne_d, hsep_d⟩ := hV.sepLeaf_eq x hxn i hi_x
          have hgl_ne_r : (leavesOf ((children x)[i]'(by omega))).getLast hne_d ≠ r := fun hgl => by
            have := (hV.rightOwner_iff r hr_leaves _).mpr ⟨x, hxn, i, hi_x, rfl, hsep_d.trans hgl⟩
            rw [hro_r_none] at this; simp at this
          obtain ⟨hne_d', hgl_d'⟩ := hprops.2.2.2.2.2 _ (hV.child_mem x hxn _ hd_mem) hne_d
          simp only [hlo_old _ (hV.child_mem x hxn _ hd_mem), hdc, ↓reduceIte]
          refine ⟨hne_d', ?_⟩
          rw [hgl_d']
          have hneg : ¬ ((leavesOf ((children x)[i]'(by omega))).getLast hne_d =
              (leavesOf c).getLast hne_c ∧ rank ((children x)[i]'(by omega)) ≤ rank u) :=
            fun h => hgl_ne_r h.1
          simp only [hneg, ↓reduceIte]
          exact hsep_d
      have hro' : ∀ y ∈ insert ℓ leaves, ∀ z,
          (if y = r then some c else if y = ℓ then none else t.rightOwner y) = some z ↔
            ∃ x ∈ insert w nodes, ∃ i, ∃ hi : i + 1 < (children' x).length,
              (children' x)[i]'(by omega) = z ∧
              (if z = c then r else t.sepLeaf z) = y := by
        intro y hy z
        by_cases hyr : y = r
        · subst y
          simp only [↓reduceIte, Option.some.injEq]
          constructor
          · rintro rfl
            exact ⟨w, Finset.mem_insert_self w nodes, 0, by simp [children'], by simp [children'],
              by simp⟩
          · rintro ⟨x, hx, i, hi, hxi, hsep⟩
            by_cases hzc : z = c
            · exact hzc.symm
            · exfalso
              simp only [hzc, ↓reduceIte] at hsep
              rcases Finset.mem_insert.mp hx with hEq | hxn
              · subst x; have hi0 : i = 0 := by simp [children'] at hi; omega
                subst i; simp [children'] at hxi; exact hzc hxi.symm
              · have hxw : x ≠ w := fun h => hw_n (h ▸ hxn)
                have hxu : x ≠ u := fun h => by
                  subst x; simp [children', hwu.symm, hcs_u, listReplace_cons] at hi
                have hi_x : i + 1 < (children x).length := by simpa [children', hxw, hxu] using hi
                have hxi' : (children x)[i]'(by omega) = z := by
                  simpa [children', hxw, hxu] using hxi
                have := (hV.rightOwner_iff r hr_leaves z).mpr ⟨x, hxn, i, hi_x, hxi', hsep⟩
                rw [hro_r_none] at this; simp at this
        · by_cases hyℓ : y = ℓ
          · subst y
            simp only [hr_ne_ℓ.symm, ↓reduceIte, reduceCtorEq, false_iff]
            rintro ⟨x, hx, i, hi, hxi, hsep⟩
            by_cases hzc : z = c
            · simp only [hzc, ↓reduceIte] at hsep; exact hr_ne_ℓ hsep
            · simp only [hzc, ↓reduceIte] at hsep
              rcases Finset.mem_insert.mp hx with hEq | hxn
              · subst x; have hi0 : i = 0 := by simp [children'] at hi; omega
                subst i; simp [children'] at hxi; exact hzc hxi.symm
              · have hxw : x ≠ w := fun h => hw_n (h ▸ hxn)
                have hxu : x ≠ u := fun h => by
                  subst x; simp [children', hwu.symm, hcs_u, listReplace_cons] at hi
                have hi_x : i + 1 < (children x).length := by simpa [children', hxw, hxu] using hi
                have hxi' : (children x)[i]'(by omega) = z := by
                  simpa [children', hxw, hxu] using hxi
                obtain ⟨hne_z, hgl_z⟩ := hV.sepLeaf_eq x hxn i hi_x
                have hmem : t.sepLeaf z ∈ leaves := by
                  rw [← hxi', hgl_z]
                  exact hV.toValidBase.mem_leaves_of_mem_leavesOf
                    (hV.child_mem x hxn _ (List.getElem_mem _)) (List.getLast_mem hne_z)
                exact hℓ_l (hsep ▸ hmem)
          · have hyl : y ∈ leaves := (Finset.mem_insert.mp hy).resolve_left hyℓ
            simp only [hyr, hyℓ, ↓reduceIte]
            rw [hV.rightOwner_iff y hyl z]
            constructor
            · rintro ⟨x, hxn, j, hj, hxj, hsep_z⟩
              have hxw : x ≠ w := fun h => hw_n (h ▸ hxn)
              have hxu : x ≠ u := fun h => by subst x; rw [hcs_u] at hj; simp at hj
              have hzc : z ≠ c := fun h =>
                hV.children_disj u hu x hxn (Ne.symm hxu) c hcu (h ▸ hxj ▸ List.getElem_mem _)
              refine ⟨x, Finset.mem_insert_of_mem hxn, j,
                by simpa [children', hxw, hxu] using hj,
                by simpa [children', hxw, hxu] using hxj, by simp [hzc, hsep_z]⟩
            · rintro ⟨x, hx, i, hi, hxi, hsep_z⟩
              by_cases hzc : z = c
              · simp [hzc] at hsep_z; exact absurd hsep_z.symm hyr
              · simp only [hzc, ↓reduceIte] at hsep_z
                rcases Finset.mem_insert.mp hx with hEq | hxn
                · subst x; have hi0 : i = 0 := by simp [children'] at hi; omega
                  subst i; simp [children'] at hxi; exact absurd hxi.symm hzc
                · have hxw : x ≠ w := fun h => hw_n (h ▸ hxn)
                  have hxu : x ≠ u := fun h => by
                    subst x; simp [children', hwu.symm, hcs_u, listReplace_cons] at hi
                  have hi_x : i + 1 < (children x).length := by simpa [children', hxw, hxu] using hi
                  exact ⟨x, hxn, i, hi_x, by simpa [children', hxw, hxu] using hxi, hsep_z⟩
      exact ⟨{
        root_mem := Finset.mem_insert_of_mem hV.root_mem
        rank_root := by simp [rank', hw0.symm, hℓ0.symm, hV.rank_root]
        nodes_even := fun x hx =>
          (Finset.mem_insert.mp hx).elim (fun h => h ▸ hw_even) (hV.nodes_even x)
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
    · -- Branch 2: `t.nextSib c = none`, `t.prevSib c = some c₀`, `children' w = [ℓ, c]`.
      set c₀ := (children u)[kc - 1]'(by omega)
      have hprv_some : t.prevSib c = some c₀ := by rw [hprv_c]; simp [hk0, c₀]
      have hc₀_mem : c₀ ∈ children u := List.getElem_mem _
      have hc₀_ne_c : c₀ ≠ c := fun h => by
        have := (List.Nodup.getElem_inj_iff hnd_u).mp (h.trans hck.symm); omega
      obtain ⟨hne_c₀, hsep_c₀⟩ := hV.sepLeaf_eq u hu (kc - 1) (by omega)
      set a := (leavesOf c₀).getLast hne_c₀
      have hsep_c₀_a : t.sepLeaf c₀ = a := hsep_c₀
      have ha_c₀ : a ∈ leavesOf c₀ := List.getLast_mem hne_c₀
      have ha_u : a ∈ leavesOf u := hV.toValidBase.mem_leavesOf_of_child hu hc₀_mem ha_c₀
      have ha_0 : a ∈ leavesOf 0 := (hV.leavesOf_infix u (Or.inl hu)).subset ha_u
      have ha_leaves : a ∈ leaves := (hV.mem_leavesOf_root a).mp ha_0
      have ha_ne_ℓ : a ≠ ℓ := fun h => hℓ_l (h ▸ ha_leaves)
      have hprops := leavesOfAnc_props hV.toValidBase hu hc₀_mem hne_c₀ rfl hℓ_l
      let children' : ℕ → List ℕ := fun x =>
        if x = w then [ℓ, c] else if x = u then listReplace (children u) c w else children x
      let leavesOf' : ℕ → List ℕ := fun x =>
        if x = w then ℓ :: leavesOf c
        else if x = ℓ then [ℓ]
        else leavesOfAnc leavesOf rank u a ℓ x
      have hlo_old : ∀ x, x ∈ nodes ∨ x ∈ leaves →
          leavesOf' x = leavesOfAnc leavesOf rank u a ℓ x := fun x hx => by
        have hxw : x ≠ w := fun h => hx.elim (fun hn => hw_n (h ▸ hn)) (fun hl => hw_l (h ▸ hl))
        have hxℓ : x ≠ ℓ := fun h => hx.elim (fun hn => hℓ_n (h ▸ hn)) (fun hl => hℓ_l (h ▸ hl))
        simp only [leavesOf', hxw, hxℓ, ↓reduceIte]
      have hlo0 : leavesOf' 0 = listInsertAfter (leavesOf 0) a ℓ := by
        rw [hlo_old 0 (Or.inl hV.root_mem), hprops.1]
      have ha_not_c : a ∉ leavesOf c :=
        hV.toValidBase.disjoint_leavesOf_children hu hc₀_mem hcu hc₀_ne_c a ha_c₀
      have hlo_c : leavesOf' c = leavesOf c := by
        rw [hlo_old c (hV.child_mem u hu c hcu), leavesOfAnc_of_not_mem ha_not_c]
      have hfm_w : [ℓ, c].flatMap leavesOf' = ℓ :: leavesOf c := by
        simp [List.flatMap_cons, hlo_c, leavesOf', hwℓ.symm]
      have hcs_split : children u = (children u).take (kc - 1) ++ [c₀, c] := by
        have h1 := List.take_append_drop (kc - 1) (children u)
        have h2 : (children u).drop (kc - 1) = c₀ :: (children u).drop kc := by
          have h2' := List.drop_eq_getElem_cons (l := children u) (i := kc - 1) (by omega)
          simpa [c₀, show kc - 1 + 1 = kc by omega] using h2'
        have h3 : (children u).drop kc = c :: (children u).drop (kc + 1) := by
          rw [← hck]; exact List.drop_eq_getElem_cons hkc
        have h4 : (children u).drop (kc + 1) = [] := List.drop_eq_nil_of_le (by omega)
        rw [h2, h3, h4] at h1; exact h1.symm
      have hfm_u : (listReplace (children u) c w).flatMap leavesOf' = leavesOf' u := by
        have hc_not_tk : c ∉ (children u).take (kc - 1) := by
          intro hm
          obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hm
          rw [List.getElem_take] at hjeq
          have hj_lt : j < kc - 1 := by simp only [List.length_take] at hj; omega
          have := (List.Nodup.getElem_inj_iff hnd_u).mp (hjeq.trans hck.symm); omega
        have hrep_eq : listReplace (children u) c w = (children u).take (kc - 1) ++ [c₀, w] := by
          have hrep_app : ∀ (A B : List ℕ), c ∉ A →
              listReplace (A ++ B) c w = A ++ listReplace B c w := by
            intro A B hnot
            induction A with
            | nil => rfl
            | cons x rest ih =>
              simp only [List.mem_cons, not_or] at hnot
              simp [listReplace_cons, Ne.symm hnot.1, ih hnot.2]
          conv_lhs => rw [hcs_split]
          rw [hrep_app _ _ hc_not_tk]
          simp [listReplace_cons, hc₀_ne_c]
        have hpre_eq : ((children u).take (kc - 1)).flatMap leavesOf' =
            ((children u).take (kc - 1)).flatMap leavesOf := by
          refine List.flatMap_congr fun z hz => ?_
          have hzu : z ∈ children u := List.mem_of_mem_take hz
          have hzc₀ : z ≠ c₀ := by
            obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hz
            rw [List.getElem_take] at hjeq
            have hj_lt : j < kc - 1 := by simp only [List.length_take] at hj; omega
            intro hEq
            have := (List.Nodup.getElem_inj_iff hnd_u).mp (hjeq.trans hEq); omega
          have haz : a ∉ leavesOf z :=
            hV.toValidBase.disjoint_leavesOf_children hu hc₀_mem hzu (Ne.symm hzc₀) a ha_c₀
          rw [hlo_old z (hV.child_mem u hu z hzu), leavesOfAnc_of_not_mem haz]
        have hlo_c₀ : leavesOf' c₀ = leavesOf c₀ := by
          rw [hlo_old c₀ (hV.child_mem u hu c₀ hc₀_mem),
            leavesOfAnc_of_gt (hV.rank_lt u hu c₀ hc₀_mem)]
        have hnd_c₀ : (leavesOf c₀).Nodup :=
          hV.toValidBase.leavesOf_nodup (hV.child_mem u hu c₀ hc₀_mem)
        have ha_not_pre : a ∉ ((children u).take (kc - 1)).flatMap leavesOf := by
          intro hm
          obtain ⟨z, hz, haz⟩ := List.mem_flatMap.mp hm
          have hzu : z ∈ children u := List.mem_of_mem_take hz
          have hzc₀ : z ≠ c₀ := by
            obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hz
            rw [List.getElem_take] at hjeq
            have hj_lt : j < kc - 1 := by simp only [List.length_take] at hj; omega
            intro hEq; have := (List.Nodup.getElem_inj_iff hnd_u).mp (hjeq.trans hEq); omega
          exact hV.toValidBase.disjoint_leavesOf_children hu hc₀_mem hzu (Ne.symm hzc₀) a ha_c₀ haz
        have hlhs : (listReplace (children u) c w).flatMap leavesOf' =
            ((children u).take (kc - 1)).flatMap leavesOf ++ (leavesOf c₀ ++ ℓ :: leavesOf c) := by
          rw [hrep_eq, List.flatMap_append, hpre_eq, List.flatMap_cons, List.flatMap_singleton,
            hlo_c₀]
          simp [leavesOf']
        rw [hlhs, hlo_old u (Or.inl hu), leavesOfAnc_of_mem_le ha_u le_rfl]
        have hnd_u_l : (((children u).take (kc - 1)).flatMap leavesOf ++
            (leavesOf c₀ ++ leavesOf c)).Nodup := by
          have h := hV.toValidBase.leavesOf_nodup (Or.inl hu)
          rw [hV.leavesOf_node u hu, hcs_split, List.flatMap_append, List.flatMap_cons,
            List.flatMap_singleton] at h
          exact h
        conv_rhs =>
          rw [hV.leavesOf_node u hu, hcs_split, List.flatMap_append, List.flatMap_cons,
            List.flatMap_singleton]
        rw [listInsertAfter_append hnd_u_l]
        simp only [ha_not_pre, ↓reduceIte]
        rw [listInsertAfter_append (List.nodup_append.mp hnd_u_l).2.1]
        simp only [ha_c₀, ↓reduceIte]
        have hstep_c₀ : listInsertAfter (leavesOf c₀) a ℓ = leavesOf c₀ ++ [ℓ] :=
          listInsertAfter_eq_append_of_getLast hne_c₀ hnd_c₀
        rw [hstep_c₀, List.append_assoc, List.singleton_append]
      have hlw_inf : ℓ :: leavesOf c <:+: listInsertAfter (leavesOf 0) a ℓ := by
        have hpair_inf : leavesOf c₀ ++ leavesOf c <:+: leavesOf 0 := by
          have hfm_p : leavesOf c₀ ++ leavesOf c <:+: leavesOf u := by
            rw [hV.leavesOf_node u hu, hcs_split, List.flatMap_append, List.flatMap_cons,
              List.flatMap_singleton]
            exact ⟨((children u).take (kc - 1)).flatMap leavesOf, [], by simp⟩
          exact hfm_p.trans (hV.leavesOf_infix u (Or.inl hu))
        have h1 := infix_listInsertAfter_of_mem hV.dll.nodup hpair_inf
          (List.mem_append_left _ ha_c₀) (y := ℓ)
        have hnd_pair : (leavesOf c₀ ++ leavesOf c).Nodup := by
          obtain ⟨p, q, hpq⟩ := hpair_inf
          have h := hV.dll.nodup; rw [← hpq] at h
          exact (List.nodup_append.mp (List.nodup_append.mp h).1).2.1
        rw [listInsertAfter_append hnd_pair] at h1
        simp only [ha_c₀, ↓reduceIte] at h1
        have hstep_c₀ : listInsertAfter (leavesOf c₀) a ℓ = leavesOf c₀ ++ [ℓ] :=
          listInsertAfter_eq_append_of_getLast hne_c₀ (List.nodup_append.mp hnd_pair).1
        rw [hstep_c₀, List.append_assoc, List.singleton_append] at h1
        have h2 : ℓ :: leavesOf c <:+: leavesOf c₀ ++ ℓ :: leavesOf c := ⟨leavesOf c₀, [], by simp⟩
        exact h2.trans h1
      have hcore := htree_core [ℓ, c] c₀ hc₀_mem hne_c₀ (ℓ :: leavesOf c)
        (fun z => by simp [or_comm]) rfl (List.cons_ne_nil _ _) hlw_inf ⟨hfm_w, hfm_u⟩
      have hL0'_ne : leavesOf' 0 ≠ [] := by
        rw [hlo0]; intro hnil
        have h := (mem_listInsertAfter_iff ha_0 (y := ℓ) (z := ℓ)).mpr (Or.inl rfl)
        rw [hnil] at h; simp at h
      refine ⟨children', leavesOf', rank', ?_,
        fun x hx hne => by simp [children', show x ≠ w from fun h => hw_n (h ▸ hx), hne],
        by simp [children', hwu.symm], fun z => by simp [children', or_comm], hL0'_ne⟩
      have hop : t.splitEdgeAndAddLeaf u c w ℓ =
          let t1 := t.dllInsertAfter a ℓ
          { t1 with
            firstChild := fun x => if x = w then some ℓ else t1.firstChild x
            prevSib := fun x =>
              if x = w then some c₀ else if x = ℓ then none else if x = c then some ℓ
              else t1.prevSib x
            nextSib := fun x =>
              if x = c₀ then some w else if x = w then none else if x = ℓ then some c
              else if x = c then none else t1.nextSib x
            sepLeaf := fun x => if x = ℓ then ℓ else t1.sepLeaf x
            rightOwner := fun x => if x = ℓ then some ℓ else t1.rightOwner x } := by
        unfold splitEdgeAndAddLeaf
        rw [hnxt_none]; dsimp only; rw [hprv_some]; dsimp only; rw [hsep_c₀_a]
      rw [hop]
      have hne_a_other : ∀ x ∈ nodes, ∀ j (hj : j + 1 < (children x).length),
          let d := (children x)[j]'(by omega)
          d ≠ c₀ → ∀ hne : leavesOf d ≠ [], (leavesOf d).getLast hne ≠ a := by
        intro x hxn j hj d hd_ne hne hgl
        have hgl_eq : (leavesOf ((children x)[j]'(by omega))).getLast hne =
            (leavesOf ((children u)[kc - 1]'(by omega))).getLast hne_c₀ := by
          rw [hgl]
        have heq := hV.toValidBase.unique_rightOwner hxn hu hj (by omega) hne hne_c₀ hgl_eq
        exact hd_ne heq
      have hdll' : IsDLL (leavesOf' 0) (t.dllInsertAfter a ℓ).headLeaf
          (t.dllInsertAfter a ℓ).tailLeaf (t.dllInsertAfter a ℓ).prevLeaf
          (t.dllInsertAfter a ℓ).nextLeaf := by
        rw [hlo0]; exact hV.dll.insertAfter ha_0 hℓ_not_0
      have hfc_u_ne : t.firstChild u ≠ some c := by
        rw [(hV.sib u hu).first_eq]
        cases h : children u with
        | nil => rw [h] at hkc; simp at hkc
        | cons b tl =>
          simp only [List.head?_cons, Option.some.injEq, ne_eq]
          intro hEq
          have h0 : (children u)[0]'(by omega) = (children u)[kc] := by
            have hb : (children u)[0]'(by omega) = b := by simp [h]
            exact hb.trans (hEq.trans hck.symm)
          have := (List.Nodup.getElem_inj_iff hnd_u).mp h0; omega
      have hwc₀ : w ≠ c₀ := fun h => hw_not_child u hu (h ▸ hc₀_mem)
      have hℓc₀ : ℓ ≠ c₀ := fun h => hℓ_not_child u hu (h ▸ hc₀_mem)
      have hsib' : ∀ x ∈ insert w nodes,
          IsSibList (children' x)
            (if x = w then some ℓ else t.firstChild x)
            (fun z => if z = w then some c₀ else if z = ℓ then none else if z = c then some ℓ
              else t.prevSib z)
            (fun z => if z = c₀ then some w else if z = w then none else if z = ℓ then some c
              else if z = c then none else t.nextSib z) := by
        intro x hx
        rcases Finset.mem_insert.mp hx with hEq | hxn
        · subst x; simp only [children', ↓reduceIte]
          refine ⟨by simp [hℓc], rfl, fun i hi => ?_, fun i hi => ?_⟩
          · cases i with
            | zero => simp [hwℓ.symm]
            | succ m =>
              have hm0 : m = 0 := by simp at hi; omega
              subst m; simp [hwc.symm, hℓc.symm]
          · cases i with
            | zero => simp [hℓc₀, hwℓ.symm]
            | succ m =>
              have hm0 : m = 0 := by simp at hi; omega
              subst m; simp [hc₀_ne_c.symm, hwc.symm, hℓc.symm]
        · have hxw : x ≠ w := fun h => hw_n (h ▸ hxn)
          simp only [children', hxw, ↓reduceIte]
          by_cases hxu : x = u
          · subst x; simp only [↓reduceIte]
            have hS' := (hV.sib u hu).replace hcu (hw_not_child u hu)
            rw [hnxt_none, hprv_some] at hS'
            refine hS'.congr (by simp [hfc_u_ne]) (fun z hz => ?_) (fun z hz => ?_)
            · have hzc : z ≠ c := fun h => by
                rcases (mem_listReplace_iff hnd_u hcu).mp (h ▸ hz) with hEq | ⟨_, hne⟩
                · exact hwc hEq.symm
                · exact hne rfl
              have hzℓ : z ≠ ℓ := fun h => by
                rcases (mem_listReplace_iff hnd_u hcu).mp (h ▸ hz) with hEq | ⟨hℓu', _⟩
                · exact hwℓ hEq.symm
                · exact hℓ_not_child u hu hℓu'
              simp [hzℓ, hzc]
            · have hzc : z ≠ c := fun h => by
                rcases (mem_listReplace_iff hnd_u hcu).mp (h ▸ hz) with hEq | ⟨_, hne⟩
                · exact hwc hEq.symm
                · exact hne rfl
              have hzℓ : z ≠ ℓ := fun h => by
                rcases (mem_listReplace_iff hnd_u hcu).mp (h ▸ hz) with hEq | ⟨hℓu', _⟩
                · exact hwℓ hEq.symm
                · exact hℓ_not_child u hu hℓu'
              by_cases hzw : z = w
              · simp [hzw, hwc₀]
              · by_cases hzc₀ : z = c₀
                · subst z; simp [hzw]
                · simp [hzw, hzc₀, Ne.symm hzc₀, hzℓ, hzc]
          · simp only [hxu, ↓reduceIte]
            refine (hV.sib x hxn).congr rfl (fun z hz => ?_) (fun z hz => ?_)
            · have hzw : z ≠ w := fun h => hw_not_child x hxn (h ▸ hz)
              have hzℓ : z ≠ ℓ := fun h => hℓ_not_child x hxn (h ▸ hz)
              have hzc : z ≠ c := fun h => hV.children_disj u hu x hxn (Ne.symm hxu) c hcu (h ▸ hz)
              simp [hzw, hzℓ, hzc]
            · have hzw : z ≠ w := fun h => hw_not_child x hxn (h ▸ hz)
              have hzℓ : z ≠ ℓ := fun h => hℓ_not_child x hxn (h ▸ hz)
              have hzc : z ≠ c := fun h => hV.children_disj u hu x hxn (Ne.symm hxu) c hcu (h ▸ hz)
              have hzc₀ : z ≠ c₀ := fun h =>
                hV.children_disj u hu x hxn (Ne.symm hxu) c₀ hc₀_mem (h ▸ hz)
              simp [hzc₀, hzw, hzℓ, hzc]
      have hsep' : ∀ x ∈ insert w nodes, ∀ i (hi : i + 1 < (children' x).length),
          let d := (children' x)[i]'(by omega)
          ∃ hne : leavesOf' d ≠ [],
            (if d = ℓ then ℓ else t.sepLeaf d) = (leavesOf' d).getLast hne := by
        intro x hx i hi
        rcases Finset.mem_insert.mp hx with hEq | hxn
        · subst x; have hi0 : i = 0 := by simp [children'] at hi; omega
          subst i
          have hce : (children' w)[0]'(by simp [children']) = ℓ := by simp [children']
          simp only [hce, ↓reduceIte, leavesOf', hwℓ.symm]
          exact ⟨List.cons_ne_nil _ _, rfl⟩
        · have hxw : x ≠ w := fun h => hw_n (h ▸ hxn)
          by_cases hxu : x = u
          · subst x
            have hi_u : i + 1 < (listReplace (children u) c w).length := by
              simpa [children', hwu.symm] using hi
            have hik : i ≠ kc := by omega
            have hce : (children' u)[i]'(by omega) = (children u)[i]'(by omega) := by
              have h1 : (children' u)[i]'(by omega) =
                  (listReplace (children u) c w)[i]'(by omega) := by simp [children', hwu.symm]
              rw [h1, hget_u' i (by omega)]; simp [hik]
            simp only [hce]
            have hd_mem : (children u)[i]'(by omega) ∈ children u := List.getElem_mem _
            have hdℓ : (children u)[i]'(by omega) ≠ ℓ := fun h => hℓ_not_child u hu (h ▸ hd_mem)
            have hld : leavesOf' ((children u)[i]'(by omega)) =
                leavesOf ((children u)[i]'(by omega)) := by
              rw [hlo_old _ (hV.child_mem u hu _ hd_mem),
                leavesOfAnc_of_gt (hV.rank_lt u hu _ hd_mem)]
            simp only [hdℓ, ↓reduceIte, hld]
            exact hV.sepLeaf_eq u hu i (by omega)
          · have hi_x : i + 1 < (children x).length := by simpa [children', hxw, hxu] using hi
            have hce : (children' x)[i]'(by omega) = (children x)[i]'(by omega) := by
              simp [children', hxw, hxu]
            simp only [hce]
            have hd_mem : (children x)[i]'(by omega) ∈ children x := List.getElem_mem _
            have hdℓ : (children x)[i]'(by omega) ≠ ℓ := fun h => hℓ_not_child x hxn (h ▸ hd_mem)
            have hdc₀ : (children x)[i]'(by omega) ≠ c₀ := fun h =>
              hV.children_disj u hu x hxn (Ne.symm hxu) c₀ hc₀_mem (h ▸ hd_mem)
            obtain ⟨hne_d, hsep_d⟩ := hV.sepLeaf_eq x hxn i hi_x
            have hgl_ne_a := hne_a_other x hxn i hi_x hdc₀ hne_d
            obtain ⟨hne_d', hgl_d'⟩ := hprops.2.2.2.2.2 _ (hV.child_mem x hxn _ hd_mem) hne_d
            simp only [hlo_old _ (hV.child_mem x hxn _ hd_mem), hdℓ, ↓reduceIte]
            refine ⟨hne_d', ?_⟩
            rw [hgl_d']
            have hneg : ¬ ((leavesOf ((children x)[i]'(by omega))).getLast hne_d =
                (leavesOf c₀).getLast hne_c₀ ∧ rank ((children x)[i]'(by omega)) ≤ rank u) :=
              fun h => hgl_ne_a h.1
            simp only [hneg, ↓reduceIte]
            exact hsep_d
      have hro' : ∀ y ∈ insert ℓ leaves, ∀ z,
          (if y = ℓ then some ℓ else t.rightOwner y) = some z ↔
            ∃ x ∈ insert w nodes, ∃ i, ∃ hi : i + 1 < (children' x).length,
              (children' x)[i]'(by omega) = z ∧
              (if z = ℓ then ℓ else t.sepLeaf z) = y := by
        intro y hy z
        by_cases hyℓ : y = ℓ
        · subst y
          simp only [↓reduceIte, Option.some.injEq]
          constructor
          · rintro rfl
            exact ⟨w, Finset.mem_insert_self w nodes, 0, by simp [children'], by simp [children'],
              by simp⟩
          · rintro ⟨x, hx, i, hi, hxi, hsep⟩
            by_cases hzℓ : z = ℓ
            · exact hzℓ.symm
            · exfalso
              simp only [hzℓ, ↓reduceIte] at hsep
              rcases Finset.mem_insert.mp hx with hEq | hxn
              · subst x; have hi0 : i = 0 := by simp [children'] at hi; omega
                subst i; simp [children'] at hxi; exact hzℓ hxi.symm
              · have hxw : x ≠ w := fun h => hw_n (h ▸ hxn)
                have hmem_l : t.sepLeaf z ∈ leaves := by
                  by_cases hxu : x = u
                  · subst x
                    have hi_u : i + 1 < (listReplace (children u) c w).length := by
                      simpa [children', hwu.symm] using hi
                    have hik : i ≠ kc := by omega
                    have hxi' : (children u)[i]'(by omega) = z := by
                      have h1 : (listReplace (children u) c w)[i]'(by omega) = z := by
                        simpa [children', hwu.symm] using hxi
                      rw [hget_u' i (by omega)] at h1; simpa [hik] using h1
                    obtain ⟨hne_z, hgl_z⟩ := hV.sepLeaf_eq u hu i (by omega)
                    rw [← hxi', hgl_z]
                    exact hV.toValidBase.mem_leaves_of_mem_leavesOf
                      (hV.child_mem u hu _ (List.getElem_mem _)) (List.getLast_mem hne_z)
                  · have hi_x : i + 1 < (children x).length := by
                      simpa [children', hxw, hxu] using hi
                    have hxi' : (children x)[i]'(by omega) = z := by
                      simpa [children', hxw, hxu] using hxi
                    obtain ⟨hne_z, hgl_z⟩ := hV.sepLeaf_eq x hxn i hi_x
                    rw [← hxi', hgl_z]
                    exact hV.toValidBase.mem_leaves_of_mem_leavesOf
                      (hV.child_mem x hxn _ (List.getElem_mem _)) (List.getLast_mem hne_z)
                exact hℓ_l (hsep ▸ hmem_l)
        · have hyl : y ∈ leaves := (Finset.mem_insert.mp hy).resolve_left hyℓ
          simp only [hyℓ, ↓reduceIte]
          rw [hV.rightOwner_iff y hyl z]
          constructor
          · rintro ⟨x, hxn, j, hj, hxj, hsep_z⟩
            have hxw : x ≠ w := fun h => hw_n (h ▸ hxn)
            have hzℓ : z ≠ ℓ := fun h => hℓ_not_child x hxn (h ▸ hxj ▸ List.getElem_mem _)
            refine ⟨x, Finset.mem_insert_of_mem hxn, j, ?_, ?_, by simp [hzℓ, hsep_z]⟩
            · dsimp only [children']; simp only [hxw, ↓reduceIte]
              split_ifs with hxu
              · subst x; omega
              · exact hj
            · by_cases hxu : x = u
              · subst x
                have hjk : j ≠ kc := by omega
                have hce : (children' u)[j]'(by simp [children', hwu.symm, hlen_u']; omega) =
                    (listReplace (children u) c w)[j]'(by omega) := by simp [children', hwu.symm]
                rw [hce, hget_u' j (by omega)]; simp [hjk, hxj]
              · simpa [children', hxw, hxu] using hxj
          · rintro ⟨x, hx, i, hi, hxi, hsep_z⟩
            by_cases hzℓ : z = ℓ
            · simp [hzℓ] at hsep_z; exact absurd hsep_z.symm hyℓ
            · simp only [hzℓ, ↓reduceIte] at hsep_z
              rcases Finset.mem_insert.mp hx with hEq | hxn
              · subst x; have hi0 : i = 0 := by simp [children'] at hi; omega
                subst i; simp [children'] at hxi; exact absurd hxi.symm hzℓ
              · have hxw : x ≠ w := fun h => hw_n (h ▸ hxn)
                by_cases hxu : x = u
                · subst x
                  have hi_u : i + 1 < (listReplace (children u) c w).length := by
                    simpa [children', hwu.symm] using hi
                  have hik : i ≠ kc := by omega
                  have hxi' : (children u)[i]'(by omega) = z := by
                    have h1 : (listReplace (children u) c w)[i]'(by omega) = z := by
                      simpa [children', hwu.symm] using hxi
                    rw [hget_u' i (by omega)] at h1; simpa [hik] using h1
                  exact ⟨u, hu, i, by omega, hxi', hsep_z⟩
                · have hi_x : i + 1 < (children x).length := by simpa [children', hxw, hxu] using hi
                  exact ⟨x, hxn, i, hi_x, by simpa [children', hxw, hxu] using hxi, hsep_z⟩
      exact ⟨{
        root_mem := Finset.mem_insert_of_mem hV.root_mem
        rank_root := by simp [rank', hw0.symm, hℓ0.symm, hV.rank_root]
        nodes_even := fun x hx =>
          (Finset.mem_insert.mp hx).elim (fun h => h ▸ hw_even) (hV.nodes_even x)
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
