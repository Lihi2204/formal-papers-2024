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

public import Papers.arxiv_2407_17814.LeafOrderTree
import Mathlib.Data.List.Nodup

/-!
# Worst-Case `O(1)` Contraction and Leaf-Wrapping Correctness (`LeafOrderTree`)

Proves invariant preservation for the contraction and leaf-wrapping operations of `LeafOrderTree`
(`contractNode`, `wrapLeaf`) together with shared `IsSibList` and `List.erase` helper lemmas.

## Main results

* `LeafOrderTree.IsSibList.replace`, `LeafOrderTree.IsSibList.remove`: sibling-list mutation lemmas.
* `LeafOrderTree.contractNode_validBase`, `LeafOrderTree.contractNode_valid`: contracting a
  1-child internal node preserves `ValidBase` (and `Valid`).
* `LeafOrderTree.wrapLeaf_valid`: wrapping an existing leaf in a fresh 1-child internal node
  preserves `Valid`.
-/

public section

namespace Papers.arxiv_2407_17814

namespace LeafOrderTree

/-- **Operation 4 (`O(1)` worst-case)**: contract 1-child internal node `p` (sole child `c`,
parent `u`), replacing `p` with `c` in `u`'s sibling list. -/
@[expose] def contractNode (t : LeafOrderTree) (u p c : ℕ) : LeafOrderTree :=
  let prv := t.prevSib p
  let nxt := t.nextSib p
  let r := t.sepLeaf p
  { t with
    firstChild := fun x =>
      if x = u ∧ t.firstChild u = some p then some c
      else if x = p then none
      else t.firstChild x
    prevSib := fun x =>
      if x = c then prv
      else if nxt = some x then some c
      else if x = p then none
      else t.prevSib x
    nextSib := fun x =>
      if x = c then nxt
      else if prv = some x then some c
      else if x = p then none
      else t.nextSib x
    sepLeaf := fun x => if x = c ∧ nxt.isSome then r else t.sepLeaf x
    rightOwner := fun x => if nxt.isSome ∧ x = r then some c else t.rightOwner x }

/-- **Operation 5 (`O(1)` worst-case)**: wrap an existing child `c` of `u` inside a fresh 1-child
internal node `p` (exact inverse of `contractNode`). -/
@[expose] def wrapLeaf (t : LeafOrderTree) (u c p : ℕ) : LeafOrderTree :=
  let prv := t.prevSib c
  let nxt := t.nextSib c
  let r := t.sepLeaf c
  { t with
    firstChild := fun x =>
      if x = p then some c
      else if x = u ∧ t.firstChild u = some c then some p
      else t.firstChild x
    prevSib := fun x =>
      if x = p then prv
      else if nxt = some x then some p
      else if x = c then none
      else t.prevSib x
    nextSib := fun x =>
      if x = p then nxt
      else if prv = some x then some p
      else if x = c then none
      else t.nextSib x
    sepLeaf := fun x => if x = p ∧ nxt.isSome then r else t.sepLeaf x
    rightOwner := fun x => if nxt.isSome ∧ x = r then some p else t.rightOwner x }

/-! ## Pure List and `IsSibList` Mutation Lemmas -/

/-- `listReplace cs x y` replaces `cs[k] = x` with `y` at the exact index `k` (for `cs.Nodup`). -/
theorem listReplace_getElem {cs : List ℕ} {x y : ℕ} (hnd : cs.Nodup) {k : ℕ}
    (hk : k < cs.length) (hx : cs[k] = x) :
    ∀ i (hi : i < (listReplace cs x y).length),
      (listReplace cs x y)[i] =
        if i = k then y else cs[i]'(by rw [listReplace_length] at hi; omega) := by
  induction cs generalizing k with
  | nil => simp at hk
  | cons a rest ih =>
    intro i hi
    have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd).2
    have ha_not : a ∉ rest := (List.nodup_cons.mp hnd).1
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero] at hx
      subst hx
      simp only [listReplace_cons, ↓reduceIte]
      cases i with
      | zero => simp
      | succ j => simp
    | succ m =>
      simp only [List.getElem_cons_succ] at hx
      have hne : a ≠ x := fun h => ha_not (h ▸ hx ▸ List.getElem_mem (by simp at hk; omega))
      simp only [listReplace_cons, hne, ↓reduceIte]
      cases i with
      | zero => simp
      | succ j =>
        simp only [List.getElem_cons_succ, Nat.succ.injEq]
        exact ih hnd_rest (by simp at hk; omega) hx j (by
          simp only [listReplace_cons, hne, ↓reduceIte, List.length_cons] at hi; omega)

/-- `IsSibList` preservation when replacing `x = cs[k]` by fresh `y ∉ cs`. -/
theorem IsSibList.replace {cs : List ℕ} {first : Option ℕ} {p n : ℕ → Option ℕ}
    {x y : ℕ} (hS : IsSibList cs first p n) (hx : x ∈ cs) (hy : y ∉ cs) :
    let prv := p x
    let nxt := n x
    let first' := if first = some x then some y else first
    let p' := fun z => if z = y then prv else if nxt = some z then some y else p z
    let n' := fun z => if z = y then nxt else if prv = some z then some y else n z
    IsSibList (listReplace cs x y) first' p' n' := by
  obtain ⟨k, hk, hxk⟩ := List.mem_iff_getElem.mp hx
  have hlen : (listReplace cs x y).length = cs.length := listReplace_length
  have hget := listReplace_getElem hS.nodup hk hxk (y := y)
  have hprv : p x = if _ : k = 0 then none else some (cs[k - 1]'(by omega)) :=
    hxk ▸ hS.prev_eq k hk
  have hnxt : n x = if _ : k + 1 < cs.length then some cs[k + 1] else none :=
    hxk ▸ hS.next_eq k hk
  have hfirst' : (if first = some x then some y else first) = (listReplace cs x y).head? := by
    rw [hS.first_eq]
    cases cs with
    | nil => simp at hk
    | cons a rest =>
      by_cases hax : a = x
      · subst hax; simp [listReplace_cons]
      · simp [listReplace_cons, hax]
  refine ⟨listReplace_nodup hS.nodup hy, hfirst', fun i hi => ?_, fun i hi => ?_⟩
  · rw [hget i hi]
    by_cases hik : i = k
    · subst hik
      simp only [↓reduceIte, hprv]
      split_ifs with h0
      · rfl
      · congr 1; rw [hget (i - 1) (by omega)]; simp [show i - 1 ≠ i by omega]
    · simp only [hik, ↓reduceIte]
      have hne_y : cs[i]'(by omega) ≠ y := fun h => hy (h ▸ List.getElem_mem (by omega))
      simp only [hne_y, ↓reduceIte]
      by_cases hik1 : i = k + 1
      · subst hik1
        simp only [hnxt, show k + 1 < cs.length by omega, ↓reduceDIte, ↓reduceIte,
          show ¬ (k + 1 = 0) by omega, Nat.add_sub_cancel]
        congr 1; rw [hget k (by omega)]; simp
      · have hne_nxt : n x ≠ some (cs[i]'(by omega)) := by
          rw [hnxt]
          split_ifs with hlt
          · simp only [Option.some.injEq, ne_eq]
            intro hEq; have := (List.Nodup.getElem_inj_iff hS.nodup).mp hEq; omega
          · simp
        simp only [hne_nxt, ↓reduceIte, hS.prev_eq i (by omega)]
        split_ifs with h0
        · rfl
        · congr 1; rw [hget (i - 1) (by omega)]; simp [show i - 1 ≠ k by omega]
  · rw [hget i hi]
    by_cases hik : i = k
    · subst hik
      simp only [↓reduceIte, hnxt]
      by_cases hlt : i + 1 < cs.length
      · simp only [hlt, show i + 1 < (listReplace cs x y).length by omega, ↓reduceDIte]
        congr 1; rw [hget (i + 1) (by omega)]; simp
      · simp [hlt, show ¬ (i + 1 < (listReplace cs x y).length) by omega]
    · simp only [hik, ↓reduceIte]
      have hne_y : cs[i]'(by omega) ≠ y := fun h => hy (h ▸ List.getElem_mem (by omega))
      simp only [hne_y, ↓reduceIte]
      by_cases hik1 : i + 1 = k
      · have hk0 : k ≠ 0 := by omega
        simp only [hprv, hk0, ↓reduceDIte, show k - 1 = i by omega, ↓reduceIte,
          show i + 1 < (listReplace cs x y).length by omega]
        congr 1; rw [hget (i + 1) (by omega)]; simp [hik1]
      · have hne_prv : p x ≠ some (cs[i]'(by omega)) := by
          rw [hprv]
          split_ifs with hk0
          · simp
          · simp only [Option.some.injEq, ne_eq]
            intro hEq; have := (List.Nodup.getElem_inj_iff hS.nodup).mp hEq; omega
        simp only [hne_prv, ↓reduceIte, hS.next_eq i (by omega)]
        by_cases hlt : i + 1 < cs.length
        · simp only [hlt, show i + 1 < (listReplace cs x y).length by omega, ↓reduceDIte]
          congr 1; rw [hget (i + 1) (by omega)]; simp [hik1]
        · simp [hlt, show ¬ (i + 1 < (listReplace cs x y).length) by omega]

/-- `IsSibList` preservation when removing `x ∈ cs` (mirrors `IsDLL.remove`). -/
theorem IsSibList.remove {cs : List ℕ} {first : Option ℕ} {p n : ℕ → Option ℕ}
    {x : ℕ} (hS : IsSibList cs first p n) (hx : x ∈ cs) :
    let prv := p x
    let nxt := n x
    let first' := if first = some x then nxt else first
    let p' := fun z => if z = x then none else if nxt = some z then prv else p z
    let n' := fun z => if z = x then none else if prv = some z then nxt else n z
    IsSibList (cs.erase x) first' p' n' := by
  let tFake : LeafOrderTree :=
    { init with headLeaf := first, tailLeaf := cs.getLast?, prevLeaf := p, nextLeaf := n }
  have hD : IsDLL cs tFake.headLeaf tFake.tailLeaf tFake.prevLeaf tFake.nextLeaf :=
    ⟨hS.nodup, hS.first_eq, rfl, hS.prev_eq, hS.next_eq⟩
  have hDr := hD.remove hx
  exact ⟨hDr.nodup, hDr.head_eq, hDr.prev_eq, hDr.next_eq⟩

/-- `IsSibList` preservation when inserting fresh `y ∉ cs` right after `x ∈ cs`. -/
theorem IsSibList.insertAfter {cs : List ℕ} {first : Option ℕ} {p n : ℕ → Option ℕ}
    {x y : ℕ} (hS : IsSibList cs first p n) (hx : x ∈ cs) (hy : y ∉ cs) :
    let nxt := n x
    let p' := fun z => if z = y then some x else if nxt = some z then some y else p z
    let n' := fun z => if z = x then some y else if z = y then nxt else n z
    IsSibList (listInsertAfter cs x y) first p' n' := by
  let tFake : LeafOrderTree :=
    { init with headLeaf := first, tailLeaf := cs.getLast?, prevLeaf := p, nextLeaf := n }
  have hD : IsDLL cs tFake.headLeaf tFake.tailLeaf tFake.prevLeaf tFake.nextLeaf :=
    ⟨hS.nodup, hS.first_eq, rfl, hS.prev_eq, hS.next_eq⟩
  have hDi := hD.insertAfter hx hy
  exact ⟨hDi.nodup, hDi.head_eq, hDi.prev_eq, hDi.next_eq⟩

/-- Erasing `ℓ` from a `Nodup` list preserves infixes `I <:+: L`. -/
theorem erase_infix_of_nodup {L I : List ℕ} {ℓ : ℕ} (hnd : L.Nodup) (hI : I <:+: L) :
    I.erase ℓ <:+: L.erase ℓ := by
  obtain ⟨p, q, hpq⟩ := hI
  rw [← hpq] at hnd ⊢
  have hnd1 : (p ++ (I ++ q)).Nodup := by simpa [List.append_assoc] using hnd
  rw [List.append_assoc, List.erase_append]
  split_ifs with hℓp
  · have hnot_Iq : ℓ ∉ I ++ q := fun h => (List.nodup_append.mp hnd1).2.2 ℓ hℓp ℓ h rfl
    have hnot_I : ℓ ∉ I := fun h => hnot_Iq (List.mem_append_left _ h)
    rw [List.erase_of_not_mem hnot_I]
    exact ⟨p.erase ℓ, q, by simp [List.append_assoc]⟩
  · rw [List.erase_append]
    split_ifs with hℓI
    · exact ⟨p, q, by simp [List.append_assoc]⟩
    · rw [List.erase_of_not_mem hℓI]
      exact ⟨p, q.erase ℓ, by simp [List.append_assoc]⟩

/-- Erasing `ℓ ≠ L.getLast hne` from a `Nodup` list preserves `getLast`. -/
theorem erase_getLast_of_ne {L : List ℕ} {ℓ : ℕ} (hne : L ≠ []) (hnd : L.Nodup)
    (hℓ_ne : ℓ ≠ L.getLast hne) :
    ∃ hne' : L.erase ℓ ≠ [], (L.erase ℓ).getLast hne' = L.getLast hne := by
  induction L with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast_singleton] at hℓ_ne
      refine ⟨by simp [hℓ_ne.symm], ?_⟩
      simp [hℓ_ne.symm]
    | cons b tail =>
      have hne' : b :: tail ≠ [] := List.cons_ne_nil _ _
      simp only [List.getLast_cons hne'] at hℓ_ne ⊢
      have hnd_rest : (b :: tail).Nodup := (List.nodup_cons.mp hnd).2
      by_cases ha : a = ℓ
      · subst ha
        refine ⟨by simp [List.erase_cons_head], ?_⟩
        simp [List.erase_cons_head]
      · obtain ⟨hne1, hgl1⟩ := ih hne' hnd_rest hℓ_ne
        have hbeq : (a == ℓ) = false := beq_false_of_ne ha
        have hstep : (a :: b :: tail).erase ℓ = a :: (b :: tail).erase ℓ := by
          simp [List.erase_cons, hbeq]
        refine ⟨by rw [hstep]; exact List.cons_ne_nil _ _, ?_⟩
        simp only [hstep]
        exact (List.getLast_cons hne1).trans hgl1

/-- If `A ++ [ℓ]` is a suffix of a `Nodup` list `L` with `A ≠ []`, then `(L.erase ℓ).getLast =
A.getLast`. -/
theorem erase_getLast_of_suffix_append_singleton {L A : List ℕ} {ℓ : ℕ}
    (hnd : L.Nodup) (hsuf : A ++ [ℓ] <:+ L) (hneA : A ≠ []) :
    ∃ hne' : L.erase ℓ ≠ [], (L.erase ℓ).getLast hne' = A.getLast hneA := by
  obtain ⟨p, hp⟩ := hsuf
  rw [← hp] at hnd ⊢
  have hnd1 : ((p ++ A) ++ [ℓ]).Nodup := by simpa [List.append_assoc] using hnd
  have hnot_pA : ℓ ∉ p ++ A := fun h =>
    (List.nodup_append.mp hnd1).2.2 ℓ h ℓ (List.mem_singleton_self ℓ) rfl
  rw [← List.append_assoc, List.erase_append_right _ hnot_pA, List.erase_cons_head,
    List.append_nil]
  have hne_pA : p ++ A ≠ [] := by simp [hneA]
  exact ⟨hne_pA, List.getLast_append_of_ne_nil hne_pA hneA⟩

/-! ## Operation 4: `contractNode` Preservation -/

/-- **Operation 4 (`contractNode`) preserves `ValidBase`**. -/
theorem contractNode_validBase {t : LeafOrderTree} {nodes leaves : Finset ℕ}
    {children leavesOf : ℕ → List ℕ} {rank : ℕ → ℕ}
    (hV : t.ValidBase nodes leaves children leavesOf rank)
    {u p c : ℕ} (hu : u ∈ nodes) (hp : p ∈ nodes) (hp0 : p ≠ 0)
    (hpu : p ∈ children u) (hcp : children p = [c]) :
    let children' := fun x => if x = u then listReplace (children u) p c else children x
    (t.contractNode u p c).ValidBase (nodes.erase p) leaves children' leavesOf rank := by
  intro children'
  have hup_ne : u ≠ p := fun h => by
    have := hV.rank_lt u hu p hpu; subst h; omega
  have hc_mem_p : c ∈ children p := by rw [hcp]; simp
  have hrc_lt : rank p < rank c := hV.rank_lt p hp c hc_mem_p
  have hru_lt : rank u < rank p := hV.rank_lt u hu p hpu
  have hc_ne_p : c ≠ p := fun h => by subst h; omega
  have hc_ne_0 : c ≠ 0 := fun h => hV.root_not_child p hp (h ▸ hc_mem_p)
  have hc_not_u : c ∉ children u := hV.children_disj p hp u hu hup_ne.symm c hc_mem_p
  have hc_act : c ∈ nodes ∨ c ∈ leaves := hV.child_mem p hp c hc_mem_p
  have hc_act' : c ∈ nodes.erase p ∨ c ∈ leaves :=
    hc_act.elim (fun h => Or.inl (Finset.mem_erase.mpr ⟨hc_ne_p, h⟩)) Or.inr
  have hleaves_p : leavesOf p = leavesOf c := by
    rw [hV.leavesOf_node p hp, hcp, List.flatMap_singleton]
  have hnd_u : (children u).Nodup := (hV.sib u hu).nodup
  obtain ⟨kp, hkp, hpk⟩ := List.mem_iff_getElem.mp hpu
  have hget_u' := listReplace_getElem hnd_u hkp hpk (y := c)
  have hlen_u' : (listReplace (children u) p c).length = (children u).length := listReplace_length
  have hnxt_p : t.nextSib p =
      if _ : kp + 1 < (children u).length then some ((children u)[kp + 1]'(by omega)) else none :=
    hpk ▸ (hV.sib u hu).next_eq kp hkp
  have hnxt_isSome : (t.nextSib p).isSome = true ↔ kp + 1 < (children u).length := by
    rw [hnxt_p]; split_ifs with h <;> simp [h]
  have hnot_child_p : ∀ x ∈ nodes.erase p, p ∉ children' x := by
    intro x hx hpx
    have hxn : x ∈ nodes := (Finset.mem_erase.mp hx).2
    dsimp only [children'] at hpx
    by_cases hxu : x = u
    · subst x
      simp only [↓reduceIte] at hpx
      rcases (mem_listReplace_iff hnd_u hpu).mp hpx with hEq | ⟨_, hne⟩
      · exact hc_ne_p hEq.symm
      · exact hne rfl
    · simp only [hxu, ↓reduceIte] at hpx
      exact hV.children_disj u hu x hxn (Ne.symm hxu) p hpu hpx
  have hfm_u : (listReplace (children u) p c).flatMap leavesOf =
      (children u).flatMap leavesOf := by
    have h1 : ∀ (L : List ℕ), L.Nodup →
        (listReplace L p c).flatMap leavesOf = L.flatMap leavesOf := by
      intro L hndL
      induction L with
      | nil => rfl
      | cons a rest ih =>
        have hnd_r : rest.Nodup := (List.nodup_cons.mp hndL).2
        by_cases hap : a = p
        · subst hap
          simp [listReplace_cons, List.flatMap_cons, hleaves_p]
        · simp [listReplace_cons, hap, List.flatMap_cons, ih hnd_r]
    exact h1 (children u) hnd_u
  refine {
    root_mem := Finset.mem_erase.mpr ⟨hp0.symm, hV.root_mem⟩
    rank_root := hV.rank_root
    nodes_even := fun x hx => hV.nodes_even x (Finset.mem_erase.mp hx).2
    leaves_odd := hV.leaves_odd
    rank_lt := fun x hx y hy => by
      have hxn := (Finset.mem_erase.mp hx).2
      dsimp only [children'] at hy
      by_cases hxu : x = u
      · subst x; simp only [↓reduceIte] at hy
        rcases (mem_listReplace_iff hnd_u hpu).mp hy with hEq | ⟨hyu, _⟩
        · subst y; omega
        · exact hV.rank_lt u hu y hyu
      · simp only [hxu, ↓reduceIte] at hy
        exact hV.rank_lt x hxn y hy
    child_mem := fun x hx y hy => by
      have hxn := (Finset.mem_erase.mp hx).2
      dsimp only [children'] at hy
      by_cases hxu : x = u
      · subst x; simp only [↓reduceIte] at hy
        rcases (mem_listReplace_iff hnd_u hpu).mp hy with hEq | ⟨hyu, hyp⟩
        · subst y; exact hc_act'
        · exact (hV.child_mem u hu y hyu).elim
            (fun h => Or.inl (Finset.mem_erase.mpr ⟨hyp, h⟩)) Or.inr
      · simp only [hxu, ↓reduceIte] at hy
        have hyp : y ≠ p := fun h => hV.children_disj u hu x hxn (Ne.symm hxu) p hpu (h ▸ hy)
        exact (hV.child_mem x hxn y hy).elim
          (fun h => Or.inl (Finset.mem_erase.mpr ⟨hyp, h⟩)) Or.inr
    children_disj := fun x₁ hx₁ x₂ hx₂ hne y hy₁ hy₂ => by
      have hx₁n := (Finset.mem_erase.mp hx₁).2
      have hx₂n := (Finset.mem_erase.mp hx₂).2
      have hx₁p := (Finset.mem_erase.mp hx₁).1
      have hx₂p := (Finset.mem_erase.mp hx₂).1
      dsimp only [children'] at hy₁ hy₂
      by_cases h1u : x₁ = u
      · subst x₁
        have h2u : x₂ ≠ u := Ne.symm hne
        simp only [↓reduceIte] at hy₁
        simp only [h2u, ↓reduceIte] at hy₂
        rcases (mem_listReplace_iff hnd_u hpu).mp hy₁ with hEq | ⟨hy₁u, _⟩
        · subst y; exact hV.children_disj p hp x₂ hx₂n (Ne.symm hx₂p) c hc_mem_p hy₂
        · exact hV.children_disj u hu x₂ hx₂n hne y hy₁u hy₂
      · by_cases h2u : x₂ = u
        · subst x₂
          simp only [h1u, ↓reduceIte] at hy₁
          simp only [↓reduceIte] at hy₂
          rcases (mem_listReplace_iff hnd_u hpu).mp hy₂ with hEq | ⟨hy₂u, _⟩
          · subst y; exact hV.children_disj p hp x₁ hx₁n (Ne.symm hx₁p) c hc_mem_p hy₁
          · exact hV.children_disj x₁ hx₁n u hu hne y hy₁ hy₂u
        · simp only [h1u, ↓reduceIte] at hy₁
          simp only [h2u, ↓reduceIte] at hy₂
          exact hV.children_disj x₁ hx₁n x₂ hx₂n hne y hy₁ hy₂
    root_not_child := fun x hx h0 => by
      have hxn := (Finset.mem_erase.mp hx).2
      dsimp only [children'] at h0
      by_cases hxu : x = u
      · subst x; simp only [↓reduceIte] at h0
        rcases (mem_listReplace_iff hnd_u hpu).mp h0 with hEq | ⟨h0u, _⟩
        · exact hc_ne_0 hEq.symm
        · exact hV.root_not_child u hu h0u
      · simp only [hxu, ↓reduceIte] at h0
        exact hV.root_not_child x hxn h0
    has_parent := fun x hx => by
      have hxp : x ≠ p := by
        rcases hx with ⟨hxn, _⟩ | hxl
        · exact (Finset.mem_erase.mp hxn).1
        · exact fun h => hV.disjoint_nodes_leaves hp (h ▸ hxl)
      have hx_old : (x ∈ nodes ∧ x ≠ 0) ∨ x ∈ leaves :=
        hx.elim (fun ⟨h, h0⟩ => Or.inl ⟨(Finset.mem_erase.mp h).2, h0⟩) Or.inr
      obtain ⟨q, hqn, hxq⟩ := hV.has_parent x hx_old
      by_cases hqp : q = p
      · subst q
        rw [hcp, List.mem_singleton] at hxq
        subst x
        refine ⟨u, Finset.mem_erase.mpr ⟨hup_ne, hu⟩, ?_⟩
        simp only [children', ↓reduceIte]
        exact (mem_listReplace_iff hnd_u hpu).mpr (Or.inl rfl)
      · refine ⟨q, Finset.mem_erase.mpr ⟨hqp, hqn⟩, ?_⟩
        dsimp only [children']
        by_cases hqu : q = u
        · subst q; simp only [↓reduceIte]
          exact (mem_listReplace_iff hnd_u hpu).mpr (Or.inr ⟨hxq, hxp⟩)
        · simp only [hqu, ↓reduceIte]; exact hxq
    leavesOf_leaf := hV.leavesOf_leaf
    leavesOf_node := fun x hx => by
      have hxn := (Finset.mem_erase.mp hx).2
      dsimp only [children']
      by_cases hxu : x = u
      · subst x; simp only [↓reduceIte, hfm_u]; exact hV.leavesOf_node u hu
      · simp only [hxu, ↓reduceIte]; exact hV.leavesOf_node x hxn
    leavesOf_infix := fun x hx =>
      hV.leavesOf_infix x (hx.elim (fun h => Or.inl (Finset.mem_erase.mp h).2) Or.inr)
    leavesOf_nonempty := fun x hx =>
      hV.leavesOf_nonempty x
        (hx.elim (fun ⟨h, h0⟩ => Or.inl ⟨(Finset.mem_erase.mp h).2, h0⟩) Or.inr)
    dll := hV.dll
    mem_leavesOf_root := hV.mem_leavesOf_root
    sib := fun x hx => by
      have hxn := (Finset.mem_erase.mp hx).2
      have hxp := (Finset.mem_erase.mp hx).1
      dsimp only [children', contractNode]
      by_cases hxu : x = u
      · subst x
        simp only [↓reduceIte, true_and]
        have hS' := (hV.sib u hu).replace hpu hc_not_u
        refine hS'.congr (by split_ifs <;> simp) (fun z hz => ?_) (fun z hz => ?_)
        · have hzp : z ≠ p := fun h => by
            rcases (mem_listReplace_iff hnd_u hpu).mp (h ▸ hz) with hEq | ⟨_, hne⟩
            · exact hc_ne_p hEq.symm
            · exact hne rfl
          simp only [hzp, ↓reduceIte]
        · have hzp : z ≠ p := fun h => by
            rcases (mem_listReplace_iff hnd_u hpu).mp (h ▸ hz) with hEq | ⟨_, hne⟩
            · exact hc_ne_p hEq.symm
            · exact hne rfl
          simp only [hzp, ↓reduceIte]
      · simp only [hxu, ↓reduceIte, false_and, hxp]
        refine (hV.sib x hxn).congr rfl (fun z hz => ?_) (fun z hz => ?_)
        · have hzc : z ≠ c := fun h => hV.children_disj p hp x hxn (Ne.symm hxp) c hc_mem_p (h ▸ hz)
          have hzp : z ≠ p := fun h => hV.children_disj u hu x hxn (Ne.symm hxu) p hpu (h ▸ hz)
          have hznxt : t.nextSib p ≠ some z := by
            rw [hnxt_p]; split_ifs with hlt
            · simp only [Option.some.injEq, ne_eq]
              intro hEq
              exact hV.children_disj u hu x hxn (Ne.symm hxu) z (hEq ▸ List.getElem_mem _) hz
            · simp
          simp [hzc, hzp, hznxt]
        · have hzc : z ≠ c := fun h => hV.children_disj p hp x hxn (Ne.symm hxp) c hc_mem_p (h ▸ hz)
          have hzp : z ≠ p := fun h => hV.children_disj u hu x hxn (Ne.symm hxu) p hpu (h ▸ hz)
          have hzprv : t.prevSib p ≠ some z := by
            have hprv_p := hpk ▸ (hV.sib u hu).prev_eq kp hkp
            rw [hprv_p]; split_ifs with h0
            · simp
            · simp only [Option.some.injEq, ne_eq]
              intro hEq
              exact hV.children_disj u hu x hxn (Ne.symm hxu) z (hEq ▸ List.getElem_mem _) hz
          simp [hzc, hzp, hzprv]
    sepLeaf_eq := fun x hx i hi => by
      have hxn := (Finset.mem_erase.mp hx).2
      have hxp := (Finset.mem_erase.mp hx).1
      dsimp only [contractNode]
      by_cases hxu : x = u
      · subst x
        have hi_u : i + 1 < (listReplace (children u) p c).length := by
          simpa [children'] using hi
        have hce : (children' u)[i]'(by omega) = (listReplace (children u) p c)[i]'(by omega) := by
          simp [children']
        simp only [hce, hget_u' i (by omega)]
        by_cases hik : i = kp
        · subst i
          simp only [↓reduceIte, hnxt_isSome.mpr (by omega), and_true]
          obtain ⟨hne_p, hsep_p⟩ := hV.sepLeaf_eq u hu kp (by omega)
          simp only [hpk] at hne_p hsep_p
          exact ⟨hleaves_p ▸ hne_p, by rw [hsep_p]; simp [hleaves_p]⟩
        · simp only [hik, ↓reduceIte]
          have hne_c : (children u)[i]'(by omega) ≠ c :=
            fun h => hc_not_u (h ▸ List.getElem_mem _)
          simp only [hne_c, false_and, ↓reduceIte]
          exact hV.sepLeaf_eq u hu i (by omega)
      · have hi_x : i + 1 < (children x).length := by simpa [children', hxu] using hi
        have hce : (children' x)[i]'(by omega) = (children x)[i]'(by omega) := by
          simp [children', hxu]
        simp only [hce]
        have hne_c : (children x)[i]'(by omega) ≠ c :=
          fun h => hV.children_disj p hp x hxn (Ne.symm hxp) c hc_mem_p (h ▸ List.getElem_mem _)
        simp only [hne_c, false_and, ↓reduceIte]
        exact hV.sepLeaf_eq x hxn i hi_x
    rightOwner_iff := fun ℓ hℓ z => by
      dsimp only [contractNode]
      by_cases hhit : (t.nextSib p).isSome = true ∧ ℓ = t.sepLeaf p
      · rcases hhit with ⟨hsm, hℓr⟩
        have hlt_p : kp + 1 < (children u).length := hnxt_isSome.mp hsm
        simp only [hsm, hℓr, and_self, ↓reduceIte, Option.some.injEq]
        constructor
        · rintro rfl
          refine ⟨u, Finset.mem_erase.mpr ⟨hup_ne, hu⟩, kp,
            by simp only [children', ↓reduceIte, hlen_u']; exact hlt_p, ?_, ?_⟩
          · simp only [children', ↓reduceIte]; rw [hget_u' kp (by omega)]; simp
          · simp
        · rintro ⟨x, hx, i, hi, hxi, hsep⟩
          have hxn := (Finset.mem_erase.mp hx).2
          by_cases hzc : z = c
          · exact hzc.symm
          · exfalso
            simp only [hzc, false_and, ↓reduceIte] at hsep
            have hz_ne_p : z ≠ p := fun h => hnot_child_p x hx (h ▸ hxi ▸ List.getElem_mem _)
            have hxi_old : ∃ hi' : i + 1 < (children x).length,
                (children x)[i]'(by omega) = z := by
              by_cases hxu : x = u
              · subst x
                have hi_u : i + 1 < (listReplace (children u) p c).length := by
                  simpa [children'] using hi
                have hxi' : (listReplace (children u) p c)[i]'(by omega) = z := by
                  simpa [children'] using hxi
                rw [hget_u' i (by omega)] at hxi'
                by_cases hik : i = kp
                · simp [hik] at hxi'; exact absurd hxi'.symm hzc
                · simp only [hik, ↓reduceIte] at hxi'; exact ⟨by omega, hxi'⟩
              · have hi_x : i + 1 < (children x).length := by simpa [children', hxu] using hi
                have hxi' : (children x)[i]'(by omega) = z := by simpa [children', hxu] using hxi
                exact ⟨hi_x, hxi'⟩
            obtain ⟨hi', hxi'⟩ := hxi_old
            obtain ⟨hnez, hglz⟩ := hV.sepLeaf_eq x hxn i hi'
            obtain ⟨hnep, hglp⟩ := hV.sepLeaf_eq u hu kp hlt_p
            have heq := hV.unique_rightOwner hxn hu hi' hlt_p hnez hnep
              (by rw [← hglz, ← hglp, hxi', hpk, hsep])
            rw [hxi', hpk] at heq
            exact hz_ne_p heq
      · simp only [hhit, ↓reduceIte]
        rw [hV.rightOwner_iff ℓ hℓ z]
        constructor
        · rintro ⟨x, hxn, i, hi, hxi, hsep⟩
          have hxp : x ≠ p := by
            intro h; subst x; rw [hcp] at hi; simp at hi
          have hzp : z ≠ p := by
            intro h; rw [h] at hxi hsep
            have hxu : x = u := hV.unique_parent hxn hu (hxi ▸ List.getElem_mem _) hpu
            subst x
            have hik : i = kp := (List.Nodup.getElem_inj_iff hnd_u).mp (hxi.trans hpk.symm)
            subst i
            exact hhit ⟨hnxt_isSome.mpr hi, hsep.symm⟩
          have hzc : z ≠ c := by
            intro h; rw [h] at hxi
            exact hxp (hV.unique_parent hxn hp (hxi ▸ List.getElem_mem _) hc_mem_p)
          refine ⟨x, Finset.mem_erase.mpr ⟨hxp, hxn⟩, i, ?_, ?_, ?_⟩
          · dsimp only [children']; split_ifs with hxu
            · subst x; omega
            · exact hi
          · by_cases hxu : x = u
            · subst x
              have hce : (children' u)[i]'(by simp [children', hlen_u']; omega) =
                  (listReplace (children u) p c)[i]'(by omega) := by simp [children']
              rw [hce, hget_u' i (by omega)]
              have hik : i ≠ kp := fun h => hzp (by
                have := hxi.symm.trans (by subst h; exact hpk); exact this)
              simp [hik, hxi]
            · simpa [children', hxu] using hxi
          · simp [hzc, hsep]
        · rintro ⟨x, hx, i, hi, hxi, hsep⟩
          have hxn := (Finset.mem_erase.mp hx).2
          have hxp := (Finset.mem_erase.mp hx).1
          have hzc : z ≠ c := by
            intro h; rw [h] at hxi hsep
            by_cases hxu : x = u
            · subst x
              have hi_u : i + 1 < (listReplace (children u) p c).length := by
                simpa [children'] using hi
              have hxi' : (listReplace (children u) p c)[i]'(by omega) = c := by
                simpa [children'] using hxi
              rw [hget_u' i (by omega)] at hxi'
              by_cases hik : i = kp
              · subst i
                have hsm : (t.nextSib p).isSome = true := hnxt_isSome.mpr (by omega)
                simp only [hsm, and_self, ↓reduceIte] at hsep
                exact hhit ⟨hsm, hsep.symm⟩
              · simp only [hik, ↓reduceIte] at hxi'
                exact hc_not_u (hxi' ▸ List.getElem_mem _)
            · have hi_x : i + 1 < (children x).length := by simpa [children', hxu] using hi
              have hxi' : (children x)[i]'(by omega) = c := by simpa [children', hxu] using hxi
              exact hV.children_disj p hp x hxn (Ne.symm hxp) c hc_mem_p (hxi' ▸ List.getElem_mem _)
          simp only [hzc, false_and, ↓reduceIte] at hsep
          by_cases hxu : x = u
          · subst x
            have hi_u : i + 1 < (listReplace (children u) p c).length := by
              simpa [children'] using hi
            have hxi' : (listReplace (children u) p c)[i]'(by omega) = z := by
              simpa [children'] using hxi
            rw [hget_u' i (by omega)] at hxi'
            by_cases hik : i = kp
            · simp [hik] at hxi'; exact absurd hxi'.symm hzc
            · simp only [hik, ↓reduceIte] at hxi'
              exact ⟨u, hu, i, by omega, hxi', hsep⟩
          · have hi_x : i + 1 < (children x).length := by simpa [children', hxu] using hi
            have hxi' : (children x)[i]'(by omega) = z := by simpa [children', hxu] using hxi
            exact ⟨x, hxn, i, hi_x, hxi', hsep⟩
  }

/-- **Operation 4 (`contractNode`) preserves full `Valid`** whenever `nonroot_children` holds on
every non-root node other than `p` (in particular, whenever `t.Valid` holds, or right after
`removeLeaf` on a 2-child node `p`). -/
theorem contractNode_valid {t : LeafOrderTree} {nodes leaves : Finset ℕ}
    {children leavesOf : ℕ → List ℕ} {rank : ℕ → ℕ}
    (hV : t.ValidBase nodes leaves children leavesOf rank)
    {u p c : ℕ}
    (hNR : ∀ x ∈ nodes, x ≠ 0 → x ≠ p →
      (children x).length ≥ 2 ∨ ∃ ℓ ∈ leaves, children x = [ℓ])
    (hu : u ∈ nodes) (hp : p ∈ nodes) (hp0 : p ≠ 0)
    (hpu : p ∈ children u) (hcp : children p = [c]) :
    let children' := fun x => if x = u then listReplace (children u) p c else children x
    (t.contractNode u p c).Valid (nodes.erase p) leaves children' leavesOf rank := by
  refine ⟨contractNode_validBase hV hu hp hp0 hpu hcp, fun x hx hx0 => ?_⟩
  have hxn := (Finset.mem_erase.mp hx).2
  have hxp := (Finset.mem_erase.mp hx).1
  by_cases hxu : x = u
  · subst x
    simp only [↓reduceIte]
    rcases hNR u hu hx0 hxp with hlen | ⟨ℓ, hℓ, h1⟩
    · exact Or.inl (by rw [listReplace_length]; exact hlen)
    · exfalso
      rw [h1, List.mem_singleton] at hpu
      exact hV.disjoint_nodes_leaves hp (hpu ▸ hℓ)
  · simp only [hxu, ↓reduceIte]
    exact hNR x hxn hx0 hxp

/-! ## Operation 5: `wrapLeaf` Preservation -/

/-- **Operation 5 (`wrapLeaf`) preserves full `Valid`**. -/
theorem wrapLeaf_valid {t : LeafOrderTree} {nodes leaves : Finset ℕ}
    {children leavesOf : ℕ → List ℕ} {rank : ℕ → ℕ}
    (hV : t.Valid nodes leaves children leavesOf rank)
    {u c p : ℕ} (hu : u ∈ nodes) (hcu : c ∈ children u) (hcl : c ∈ leaves)
    (hp_n : p ∉ nodes) (hp_l : p ∉ leaves) (hp_even : p % 2 = 0)
    (hu_ok : u = 0 ∨ (children u).length ≥ 2) :
    let children' := fun x =>
      if x = p then [c]
      else if x = u then listReplace (children u) c p
      else children x
    let leavesOf' := fun x => if x = p then leavesOf c else leavesOf x
    let rank' := fun x => if x = p then 2 * rank u + 1 else 2 * rank x
    (t.wrapLeaf u c p).Valid (insert p nodes) leaves children' leavesOf' rank' := by
  intro children' leavesOf' rank'
  have hp0 : p ≠ 0 := fun h => hp_n (h ▸ hV.root_mem)
  have hpu : p ≠ u := fun h => hp_n (h ▸ hu)
  have hpc : p ≠ c := fun h => hp_l (h ▸ hcl)
  have hcu_ne : c ≠ u := fun h => hV.toValidBase.disjoint_nodes_leaves hu (h ▸ hcl)
  have hp_not_child : ∀ x ∈ nodes, p ∉ children x := fun x hx hpx =>
    (hV.child_mem x hx p hpx).elim hp_n hp_l
  have hnd_u : (children u).Nodup := (hV.sib u hu).nodup
  obtain ⟨kc, hkc, hck⟩ := List.mem_iff_getElem.mp hcu
  have hget_u' := listReplace_getElem hnd_u hkc hck (y := p)
  have hlen_u' : (listReplace (children u) c p).length = (children u).length := listReplace_length
  have hnxt_c : t.nextSib c =
      if _ : kc + 1 < (children u).length then some ((children u)[kc + 1]'(by omega)) else none :=
    hck ▸ (hV.sib u hu).next_eq kc hkc
  have hprv_c : t.prevSib c =
      if _ : kc = 0 then none else some ((children u)[kc - 1]'(by omega)) :=
    hck ▸ (hV.sib u hu).prev_eq kc hkc
  have hnxt_ne_c : t.nextSib c ≠ some c := by
    rw [hnxt_c]; split_ifs with hlt
    · simp only [Option.some.injEq, ne_eq]
      intro hEq; have := (List.Nodup.getElem_inj_iff hnd_u).mp (hEq.trans hck.symm); omega
    · simp
  have hprv_ne_c : t.prevSib c ≠ some c := by
    rw [hprv_c]; split_ifs with h0
    · simp
    · simp only [Option.some.injEq, ne_eq]
      intro hEq; have := (List.Nodup.getElem_inj_iff hnd_u).mp (hEq.trans hck.symm); omega
  have hnxt_isSome : (t.nextSib c).isSome = true ↔ kc + 1 < (children u).length := by
    rw [hnxt_c]; split_ifs with h <;> simp [h]
  have hleaves_eq_old : ∀ x, x ∈ nodes ∨ x ∈ leaves → leavesOf' x = leavesOf x := fun x hx => by
    have hxp : x ≠ p := fun h => hx.elim (fun hn => hp_n (h ▸ hn)) (fun hl => hp_l (h ▸ hl))
    simp [leavesOf', hxp]
  have hfm_u : (listReplace (children u) c p).flatMap leavesOf' =
      (children u).flatMap leavesOf := by
    have h1 : ∀ (L : List ℕ), (∀ z ∈ L, z ∈ nodes ∨ z ∈ leaves) → L.Nodup →
        (listReplace L c p).flatMap leavesOf' = L.flatMap leavesOf := by
      intro L hL hndL
      induction L with
      | nil => rfl
      | cons a rest ih =>
        have ha_mem : a ∈ nodes ∨ a ∈ leaves := hL a List.mem_cons_self
        have hnd_r : rest.Nodup := (List.nodup_cons.mp hndL).2
        have hrest_mem : ∀ z ∈ rest, z ∈ nodes ∨ z ∈ leaves :=
          fun z hz => hL z (List.mem_cons_of_mem _ hz)
        by_cases hac : a = c
        · subst hac
          simp only [listReplace_cons, ↓reduceIte, List.flatMap_cons, leavesOf']
          congr 1
          refine List.flatMap_congr fun z hz => hleaves_eq_old z (hrest_mem z hz)
        · simp only [listReplace_cons, hac, ↓reduceIte, List.flatMap_cons,
            hleaves_eq_old a ha_mem, ih hrest_mem hnd_r]
    exact h1 (children u) (fun z hz => hV.child_mem u hu z hz) hnd_u
  have hVbase : (t.wrapLeaf u c p).ValidBase (insert p nodes) leaves children' leavesOf' rank' := {
    root_mem := Finset.mem_insert_of_mem hV.root_mem
    rank_root := by simp [rank', hp0.symm, hV.rank_root]
    nodes_even := fun x hx => by
      rcases Finset.mem_insert.mp hx with hEq | hxn
      · subst x; exact hp_even
      · exact hV.nodes_even x hxn
    leaves_odd := hV.leaves_odd
    rank_lt := fun x hx y hy => by
      rcases Finset.mem_insert.mp hx with hEq | hxn
      · subst x
        simp only [children', ↓reduceIte, List.mem_singleton] at hy
        subst y
        have hlt := hV.rank_lt u hu c hcu
        simp only [rank', ↓reduceIte, hpc.symm]; omega
      · have hxp : x ≠ p := fun h => hp_n (h ▸ hxn)
        dsimp only [children'] at hy
        simp only [hxp, ↓reduceIte] at hy
        by_cases hxu : x = u
        · subst x; simp only [↓reduceIte] at hy
          rcases (mem_listReplace_iff hnd_u hcu).mp hy with hEq | ⟨hyu, _⟩
          · subst y; simp only [rank', hpu.symm, ↓reduceIte]; omega
          · have hyp : y ≠ p := fun h => hp_not_child u hu (h ▸ hyu)
            have hlt := hV.rank_lt u hu y hyu
            simp only [rank', hpu.symm, hyp, ↓reduceIte]; omega
        · simp only [hxu, ↓reduceIte] at hy
          have hyp : y ≠ p := fun h => hp_not_child x hxn (h ▸ hy)
          have hlt := hV.rank_lt x hxn y hy
          simp only [rank', hxp, hyp, ↓reduceIte]; omega
    child_mem := fun x hx y hy => by
      rcases Finset.mem_insert.mp hx with hEq | hxn
      · subst x; simp only [children', ↓reduceIte, List.mem_singleton] at hy
        exact Or.inr (hy ▸ hcl)
      · have hxp : x ≠ p := fun h => hp_n (h ▸ hxn)
        dsimp only [children'] at hy
        simp only [hxp, ↓reduceIte] at hy
        by_cases hxu : x = u
        · subst x; simp only [↓reduceIte] at hy
          rcases (mem_listReplace_iff hnd_u hcu).mp hy with hEq | ⟨hyu, _⟩
          · subst y; exact Or.inl (Finset.mem_insert_self p nodes)
          · exact (hV.child_mem u hu y hyu).elim
              (fun h => Or.inl (Finset.mem_insert_of_mem h)) Or.inr
        · simp only [hxu, ↓reduceIte] at hy
          exact (hV.child_mem x hxn y hy).elim
            (fun h => Or.inl (Finset.mem_insert_of_mem h)) Or.inr
    children_disj := fun x₁ hx₁ x₂ hx₂ hne y hy₁ hy₂ => by
      rcases Finset.mem_insert.mp hx₁ with h1 | hx₁n <;>
        rcases Finset.mem_insert.mp hx₂ with h2 | hx₂n
      · exact hne (h1.trans h2.symm)
      · subst x₁
        simp only [children', ↓reduceIte, List.mem_singleton] at hy₁
        subst y
        have hx₂p : x₂ ≠ p := fun h => hp_n (h ▸ hx₂n)
        dsimp only [children'] at hy₂; simp only [hx₂p, ↓reduceIte] at hy₂
        by_cases h2u : x₂ = u
        · subst x₂; simp only [↓reduceIte] at hy₂
          rcases (mem_listReplace_iff hnd_u hcu).mp hy₂ with hEq | ⟨_, hnec⟩
          · exact hpc hEq.symm
          · exact hnec rfl
        · simp only [h2u, ↓reduceIte] at hy₂
          exact hV.children_disj u hu x₂ hx₂n (Ne.symm h2u) c hcu hy₂
      · subst x₂
        simp only [children', ↓reduceIte, List.mem_singleton] at hy₂
        subst y
        have hx₁p : x₁ ≠ p := fun h => hp_n (h ▸ hx₁n)
        dsimp only [children'] at hy₁; simp only [hx₁p, ↓reduceIte] at hy₁
        by_cases h1u : x₁ = u
        · subst x₁; simp only [↓reduceIte] at hy₁
          rcases (mem_listReplace_iff hnd_u hcu).mp hy₁ with hEq | ⟨_, hnec⟩
          · exact hpc hEq.symm
          · exact hnec rfl
        · simp only [h1u, ↓reduceIte] at hy₁
          exact hV.children_disj u hu x₁ hx₁n (Ne.symm h1u) c hcu hy₁
      · have hx₁p : x₁ ≠ p := fun h => hp_n (h ▸ hx₁n)
        have hx₂p : x₂ ≠ p := fun h => hp_n (h ▸ hx₂n)
        dsimp only [children'] at hy₁ hy₂
        simp only [hx₁p, ↓reduceIte] at hy₁
        simp only [hx₂p, ↓reduceIte] at hy₂
        by_cases h1u : x₁ = u
        · subst x₁
          have h2u : x₂ ≠ u := Ne.symm hne
          simp only [↓reduceIte] at hy₁
          simp only [h2u, ↓reduceIte] at hy₂
          rcases (mem_listReplace_iff hnd_u hcu).mp hy₁ with hEq | ⟨hy₁u, _⟩
          · subst y; exact hp_not_child x₂ hx₂n hy₂
          · exact hV.children_disj u hu x₂ hx₂n hne y hy₁u hy₂
        · by_cases h2u : x₂ = u
          · subst x₂
            simp only [h1u, ↓reduceIte] at hy₁
            simp only [↓reduceIte] at hy₂
            rcases (mem_listReplace_iff hnd_u hcu).mp hy₂ with hEq | ⟨hy₂u, _⟩
            · subst y; exact hp_not_child x₁ hx₁n hy₁
            · exact hV.children_disj x₁ hx₁n u hu hne y hy₁ hy₂u
          · simp only [h1u, ↓reduceIte] at hy₁
            simp only [h2u, ↓reduceIte] at hy₂
            exact hV.children_disj x₁ hx₁n x₂ hx₂n hne y hy₁ hy₂
    root_not_child := fun x hx h0 => by
      rcases Finset.mem_insert.mp hx with hEq | hxn
      · subst x; simp only [children', ↓reduceIte, List.mem_singleton] at h0
        exact hV.root_not_child u hu (h0 ▸ hcu)
      · have hxp : x ≠ p := fun h => hp_n (h ▸ hxn)
        dsimp only [children'] at h0; simp only [hxp, ↓reduceIte] at h0
        by_cases hxu : x = u
        · subst x; simp only [↓reduceIte] at h0
          rcases (mem_listReplace_iff hnd_u hcu).mp h0 with hEq | ⟨h0u, _⟩
          · exact hp0 hEq.symm
          · exact hV.root_not_child u hu h0u
        · simp only [hxu, ↓reduceIte] at h0; exact hV.root_not_child x hxn h0
    has_parent := fun x hx => by
      by_cases hxp : x = p
      · subst x
        refine ⟨u, Finset.mem_insert_of_mem hu, ?_⟩
        simp only [children', hpu.symm, ↓reduceIte]
        exact (mem_listReplace_iff hnd_u hcu).mpr (Or.inl rfl)
      · by_cases hxc : x = c
        · subst x
          refine ⟨p, Finset.mem_insert_self p nodes, ?_⟩
          simp [children']
        · have hx_old : (x ∈ nodes ∧ x ≠ 0) ∨ x ∈ leaves :=
            hx.elim (fun ⟨h, h0⟩ => Or.inl ⟨(Finset.mem_insert.mp h).resolve_left hxp, h0⟩) Or.inr
          obtain ⟨q, hqn, hxq⟩ := hV.has_parent x hx_old
          have hqp : q ≠ p := fun h => hp_n (h ▸ hqn)
          refine ⟨q, Finset.mem_insert_of_mem hqn, ?_⟩
          dsimp only [children']; simp only [hqp, ↓reduceIte]
          by_cases hqu : q = u
          · subst q; simp only [↓reduceIte]
            exact (mem_listReplace_iff hnd_u hcu).mpr (Or.inr ⟨hxq, hxc⟩)
          · simp only [hqu, ↓reduceIte]; exact hxq
    leavesOf_leaf := fun ℓ hℓ => by
      rw [hleaves_eq_old ℓ (Or.inr hℓ)]; exact hV.leavesOf_leaf ℓ hℓ
    leavesOf_node := fun x hx => by
      rcases Finset.mem_insert.mp hx with hEq | hxn
      · subst x; simp only [children', leavesOf', ↓reduceIte, List.flatMap_singleton, hpc.symm]
      · have hxp : x ≠ p := fun h => hp_n (h ▸ hxn)
        rw [hleaves_eq_old x (Or.inl hxn)]
        dsimp only [children']; simp only [hxp, ↓reduceIte]
        by_cases hxu : x = u
        · subst x; simp only [↓reduceIte, hfm_u]; exact hV.leavesOf_node u hu
        · simp only [hxu, ↓reduceIte]
          have hcongr : (children x).flatMap leavesOf' = (children x).flatMap leavesOf :=
            List.flatMap_congr fun z hz => hleaves_eq_old z (hV.child_mem x hxn z hz)
          rw [hcongr]; exact hV.leavesOf_node x hxn
    leavesOf_infix := fun x hx => by
      rw [hleaves_eq_old 0 (Or.inl hV.root_mem)]
      by_cases hxp : x = p
      · subst x; simp only [leavesOf', ↓reduceIte]; exact hV.leavesOf_infix c (Or.inr hcl)
      · have hx_old : x ∈ nodes ∨ x ∈ leaves :=
          hx.elim (fun h => Or.inl ((Finset.mem_insert.mp h).resolve_left hxp)) Or.inr
        rw [hleaves_eq_old x hx_old]; exact hV.leavesOf_infix x hx_old
    leavesOf_nonempty := fun x hx => by
      by_cases hxp : x = p
      · subst x; simp only [leavesOf', ↓reduceIte]; exact hV.leavesOf_nonempty c (Or.inr hcl)
      · have hx_old : (x ∈ nodes ∧ x ≠ 0) ∨ x ∈ leaves :=
          hx.elim (fun ⟨h, h0⟩ => Or.inl ⟨(Finset.mem_insert.mp h).resolve_left hxp, h0⟩) Or.inr
        rw [hleaves_eq_old x (hx_old.elim (fun h => Or.inl h.1) Or.inr)]
        exact hV.leavesOf_nonempty x hx_old
    dll := by rw [hleaves_eq_old 0 (Or.inl hV.root_mem)]; exact hV.dll
    mem_leavesOf_root := fun ℓ => by
      rw [hleaves_eq_old 0 (Or.inl hV.root_mem)]; exact hV.mem_leavesOf_root ℓ
    sib := fun x hx => by
      dsimp only [children', wrapLeaf]
      rcases Finset.mem_insert.mp hx with hEq | hxn
      · subst x; simp only [↓reduceIte]
        refine ⟨List.nodup_singleton c, rfl, fun i hi => ?_, fun i hi => ?_⟩
        · have hi0 : i = 0 := by simp at hi; omega
          subst i; simp [hpc.symm, hnxt_ne_c]
        · have hi0 : i = 0 := by simp at hi; omega
          subst i; simp [hpc.symm, hprv_ne_c]
      · have hxp : x ≠ p := fun h => hp_n (h ▸ hxn)
        simp only [hxp, ↓reduceIte]
        by_cases hxu : x = u
        · subst x
          simp only [↓reduceIte, true_and]
          have hS' := (hV.sib u hu).replace hcu (hp_not_child u hu)
          refine hS'.congr rfl (fun z hz => ?_) (fun z hz => ?_)
          · have hzc : z ≠ c := fun h => by
              rcases (mem_listReplace_iff hnd_u hcu).mp (h ▸ hz) with hEq | ⟨_, hne⟩
              · exact hpc hEq.symm
              · exact hne rfl
            simp [hzc]
          · have hzc : z ≠ c := fun h => by
              rcases (mem_listReplace_iff hnd_u hcu).mp (h ▸ hz) with hEq | ⟨_, hne⟩
              · exact hpc hEq.symm
              · exact hne rfl
            simp [hzc]
        · simp only [hxu, ↓reduceIte, false_and]
          refine (hV.sib x hxn).congr rfl (fun z hz => ?_) (fun z hz => ?_)
          · have hzp : z ≠ p := fun h => hp_not_child x hxn (h ▸ hz)
            have hzc : z ≠ c := fun h => hV.children_disj u hu x hxn (Ne.symm hxu) c hcu (h ▸ hz)
            have hznxt : t.nextSib c ≠ some z := by
              rw [hnxt_c]; split_ifs with hlt
              · simp only [Option.some.injEq, ne_eq]
                intro hEq
                exact hV.children_disj u hu x hxn (Ne.symm hxu) z (hEq ▸ List.getElem_mem _) hz
              · simp
            simp [hzp, hzc, hznxt]
          · have hzp : z ≠ p := fun h => hp_not_child x hxn (h ▸ hz)
            have hzc : z ≠ c := fun h => hV.children_disj u hu x hxn (Ne.symm hxu) c hcu (h ▸ hz)
            have hzprv : t.prevSib c ≠ some z := by
              rw [hprv_c]; split_ifs with h0
              · simp
              · simp only [Option.some.injEq, ne_eq]
                intro hEq
                exact hV.children_disj u hu x hxn (Ne.symm hxu) z (hEq ▸ List.getElem_mem _) hz
            simp [hzp, hzc, hzprv]
    sepLeaf_eq := fun x hx i hi => by
      dsimp only [wrapLeaf]
      rcases Finset.mem_insert.mp hx with hEq | hxn
      · subst x; simp [children'] at hi
      · have hxp : x ≠ p := fun h => hp_n (h ▸ hxn)
        by_cases hxu : x = u
        · subst x
          have hi_u : i + 1 < (listReplace (children u) c p).length := by
            simpa [children', hpu.symm] using hi
          have hce : (children' u)[i]'(by omega) =
              (listReplace (children u) c p)[i]'(by omega) := by
            simp [children', hpu.symm]
          simp only [hce, hget_u' i (by omega)]
          by_cases hik : i = kc
          · subst i
            simp only [↓reduceIte, hnxt_isSome.mpr (by omega), and_true, leavesOf']
            obtain ⟨hne_c, hsep_c⟩ := hV.sepLeaf_eq u hu kc (by omega)
            simp only [hck] at hne_c hsep_c
            exact ⟨hne_c, hsep_c⟩
          · simp only [hik, ↓reduceIte]
            have hne_p : (children u)[i]'(by omega) ≠ p :=
              fun h => hp_not_child u hu (h ▸ List.getElem_mem _)
            simp only [hne_p, false_and, ↓reduceIte, leavesOf']
            exact hV.sepLeaf_eq u hu i (by omega)
        · have hi_x : i + 1 < (children x).length := by simpa [children', hxp, hxu] using hi
          have hce : (children' x)[i]'(by omega) = (children x)[i]'(by omega) := by
            simp [children', hxp, hxu]
          simp only [hce]
          have hne_p : (children x)[i]'(by omega) ≠ p :=
            fun h => hp_not_child x hxn (h ▸ List.getElem_mem _)
          simp only [hne_p, false_and, ↓reduceIte, leavesOf']
          exact hV.sepLeaf_eq x hxn i hi_x
    rightOwner_iff := fun ℓ hℓ z => by
      dsimp only [wrapLeaf]
      by_cases hhit : (t.nextSib c).isSome = true ∧ ℓ = t.sepLeaf c
      · rcases hhit with ⟨hsm, hℓr⟩
        have hlt_c : kc + 1 < (children u).length := hnxt_isSome.mp hsm
        simp only [hsm, hℓr, and_self, ↓reduceIte, Option.some.injEq]
        constructor
        · rintro rfl
          refine ⟨u, Finset.mem_insert_of_mem hu, kc,
            by simp only [children', hpu.symm, ↓reduceIte, hlen_u']; exact hlt_c, ?_, ?_⟩
          · simp only [children', hpu.symm, ↓reduceIte]; rw [hget_u' kc (by omega)]; simp
          · simp
        · rintro ⟨x, hx, i, hi, hxi, hsep⟩
          by_cases hzp : z = p
          · exact hzp.symm
          · exfalso
            simp only [hzp, false_and, ↓reduceIte] at hsep
            rcases Finset.mem_insert.mp hx with hEq | hxn
            · subst x; simp [children'] at hi
            · have hxp : x ≠ p := fun h => hp_n (h ▸ hxn)
              have hz_ne_c : z ≠ c := by
                by_cases hxu : x = u
                · subst x
                  have hi_u : i + 1 < (listReplace (children u) c p).length := by
                    simpa [children', hpu.symm] using hi
                  have hxi' : (listReplace (children u) c p)[i]'(by omega) = z := by
                    simpa [children', hpu.symm] using hxi
                  rw [hget_u' i (by omega)] at hxi'
                  by_cases hik : i = kc
                  · simp [hik] at hxi'; exact absurd hxi'.symm hzp
                  · simp only [hik, ↓reduceIte] at hxi'
                    intro hEq
                    have := (List.Nodup.getElem_inj_iff hnd_u).mp (hxi'.trans (hEq.trans hck.symm))
                    exact hik this
                · have hi_x : i + 1 < (children x).length := by simpa [children', hxp, hxu] using hi
                  have hxi' : (children x)[i]'(by omega) = z := by
                    simpa [children', hxp, hxu] using hxi
                  exact fun hEq => hV.children_disj u hu x hxn (Ne.symm hxu) c hcu
                    (hEq ▸ hxi' ▸ List.getElem_mem _)
              have hxi_old : ∃ hi' : i + 1 < (children x).length,
                  (children x)[i]'(by omega) = z := by
                by_cases hxu : x = u
                · subst x
                  have hi_u : i + 1 < (listReplace (children u) c p).length := by
                    simpa [children', hpu.symm] using hi
                  have hxi' : (listReplace (children u) c p)[i]'(by omega) = z := by
                    simpa [children', hpu.symm] using hxi
                  rw [hget_u' i (by omega)] at hxi'
                  by_cases hik : i = kc
                  · simp [hik] at hxi'; exact absurd hxi'.symm hzp
                  · simp only [hik, ↓reduceIte] at hxi'; exact ⟨by omega, hxi'⟩
                · have hi_x : i + 1 < (children x).length := by simpa [children', hxp, hxu] using hi
                  have hxi' : (children x)[i]'(by omega) = z := by
                    simpa [children', hxp, hxu] using hxi
                  exact ⟨hi_x, hxi'⟩
              obtain ⟨hi', hxi'⟩ := hxi_old
              obtain ⟨hnez, hglz⟩ := hV.sepLeaf_eq x hxn i hi'
              obtain ⟨hnec, hglc⟩ := hV.sepLeaf_eq u hu kc hlt_c
              have heq := hV.toValidBase.unique_rightOwner hxn hu hi' hlt_c hnez hnec
                (by rw [← hglz, ← hglc, hxi', hck, hsep])
              rw [hxi', hck] at heq
              exact hz_ne_c heq
      · simp only [hhit, ↓reduceIte]
        rw [hV.rightOwner_iff ℓ hℓ z]
        constructor
        · rintro ⟨x, hxn, i, hi, hxi, hsep⟩
          have hxp : x ≠ p := fun h => hp_n (h ▸ hxn)
          have hzp : z ≠ p := fun h => hp_not_child x hxn (h ▸ hxi ▸ List.getElem_mem _)
          have hzc : z ≠ c := by
            intro h; rw [h] at hxi hsep
            have hxu : x = u := hV.toValidBase.unique_parent hxn hu (hxi ▸ List.getElem_mem _) hcu
            subst x
            have hik : i = kc := (List.Nodup.getElem_inj_iff hnd_u).mp (hxi.trans hck.symm)
            subst i
            exact hhit ⟨hnxt_isSome.mpr hi, hsep.symm⟩
          refine ⟨x, Finset.mem_insert_of_mem hxn, i, ?_, ?_, ?_⟩
          · dsimp only [children']; simp only [hxp, ↓reduceIte]
            split_ifs with hxu
            · subst x; omega
            · exact hi
          · by_cases hxu : x = u
            · subst x
              have hce : (children' u)[i]'(by simp [children', hpu.symm, hlen_u']; omega) =
                  (listReplace (children u) c p)[i]'(by omega) := by simp [children', hpu.symm]
              rw [hce, hget_u' i (by omega)]
              have hik : i ≠ kc := fun h => hzc (by
                have := hxi.symm.trans (by subst h; exact hck); exact this)
              simp [hik, hxi]
            · simpa [children', hxp, hxu] using hxi
          · simp [hzp, hsep]
        · rintro ⟨x, hx, i, hi, hxi, hsep⟩
          rcases Finset.mem_insert.mp hx with hEq | hxn
          · subst x; simp [children'] at hi
          · have hxp : x ≠ p := fun h => hp_n (h ▸ hxn)
            have hzp : z ≠ p := by
              intro h; rw [h] at hxi hsep
              by_cases hxu : x = u
              · subst x
                have hi_u : i + 1 < (listReplace (children u) c p).length := by
                  simpa [children', hpu.symm] using hi
                have hxi' : (listReplace (children u) c p)[i]'(by omega) = p := by
                  simpa [children', hpu.symm] using hxi
                rw [hget_u' i (by omega)] at hxi'
                by_cases hik : i = kc
                · subst i
                  have hsm : (t.nextSib c).isSome = true := hnxt_isSome.mpr (by omega)
                  simp only [hsm, and_self, ↓reduceIte] at hsep
                  exact hhit ⟨hsm, hsep.symm⟩
                · simp only [hik, ↓reduceIte] at hxi'
                  exact hp_not_child u hu (hxi' ▸ List.getElem_mem _)
              · have hi_x : i + 1 < (children x).length := by simpa [children', hxp, hxu] using hi
                have hxi' : (children x)[i]'(by omega) = p := by
                  simpa [children', hxp, hxu] using hxi
                exact hp_not_child x hxn (hxi' ▸ List.getElem_mem _)
            simp only [hzp, false_and, ↓reduceIte] at hsep
            by_cases hxu : x = u
            · subst x
              have hi_u : i + 1 < (listReplace (children u) c p).length := by
                simpa [children', hpu.symm] using hi
              have hxi' : (listReplace (children u) c p)[i]'(by omega) = z := by
                simpa [children', hpu.symm] using hxi
              rw [hget_u' i (by omega)] at hxi'
              by_cases hik : i = kc
              · simp [hik] at hxi'; exact absurd hxi'.symm hzp
              · simp only [hik, ↓reduceIte] at hxi'
                exact ⟨u, hu, i, by omega, hxi', hsep⟩
            · have hi_x : i + 1 < (children x).length := by simpa [children', hxp, hxu] using hi
              have hxi' : (children x)[i]'(by omega) = z := by
                simpa [children', hxp, hxu] using hxi
              exact ⟨x, hxn, i, hi_x, hxi', hsep⟩
  }
  refine ⟨hVbase, fun x hx hx0 => ?_⟩
  rcases Finset.mem_insert.mp hx with hEq | hxn
  · subst x; exact Or.inr ⟨c, hcl, by simp [children']⟩
  · have hxp : x ≠ p := fun h => hp_n (h ▸ hxn)
    dsimp only [children']; simp only [hxp, ↓reduceIte]
    by_cases hxu : x = u
    · subst x
      simp only [↓reduceIte]
      have hlen : (children u).length ≥ 2 := hu_ok.resolve_left hx0
      exact Or.inl (by rw [hlen_u']; exact hlen)
    · simp only [hxu, ↓reduceIte]
      exact hV.nonroot_children x hxn hx0

end LeafOrderTree

end Papers.arxiv_2407_17814
