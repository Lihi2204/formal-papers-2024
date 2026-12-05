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
# Worst-Case `O(1)` Leaf-Deletion Correctness (`LeafOrderTree.removeLeaf`)

Proves exact invariant preservation for `LeafOrderTree.removeLeaf`:
* `LeafOrderTree.removeLeaf_validBase`: removing an active leaf from a parent `p` with
  `p = 0 ∨ (children p).length ≥ 2` preserves `ValidBase` (the clean intermediate state before
  contracting a newly unary internal node `p`).
* `LeafOrderTree.removeLeaf_valid`: removing an active leaf preserves full `Valid` whenever `p` is
  the root or retains branching / a single leaf child.

## Main results

* `LeafOrderTree.removeLeaf_validBase`, `LeafOrderTree.removeLeaf_valid`: exact preservation of
  `ValidBase` and `Valid` under `O(1)` leaf deletion.
-/

public section

namespace Papers.arxiv_2407_17814

namespace LeafOrderTree

/-- **Operation 3 (`O(1)` worst-case)**: remove existing leaf `ℓ` from parent `p`. -/
@[expose] def removeLeaf (t : LeafOrderTree) (p ℓ : ℕ) : LeafOrderTree :=
  let t1 := t.dllRemove ℓ
  let prvS := t.prevSib ℓ
  let nxtS := t.nextSib ℓ
  let t2 : LeafOrderTree := {
    t1 with
    firstChild := fun x => if x = p ∧ t.firstChild p = some ℓ then nxtS else t1.firstChild x
    prevSib := fun x =>
      if x = ℓ then none
      else if nxtS = some x then prvS
      else t1.prevSib x
    nextSib := fun x =>
      if x = ℓ then none
      else if prvS = some x then nxtS
      else t1.nextSib x
  }
  match prvS, nxtS with
  | some _, some _ =>
    { t2 with rightOwner := fun x => if x = ℓ then none else t2.rightOwner x }
  | none, some _ =>
    { t2 with rightOwner := fun x => if x = ℓ then none else t2.rightOwner x }
  | some c₀, none =>
    let rNew := t.sepLeaf c₀
    let owner := t.rightOwner ℓ
    { t2 with
      sepLeaf := fun x => if owner = some x then rNew else t2.sepLeaf x
      rightOwner := fun x =>
        if x = ℓ then none
        else if x = rNew then owner
        else t2.rightOwner x }
  | none, none =>
    { t2 with rightOwner := fun x => if x = ℓ then none else t2.rightOwner x }

/-- Exact split of `cs.erase x` for a `Nodup` list `cs` with `cs[k] = x`. -/
theorem listErase_eq_take_append_drop {cs : List ℕ} {x : ℕ} (hnd : cs.Nodup) {k : ℕ}
    (hk : k < cs.length) (hx : cs[k] = x) :
    cs.erase x = cs.take k ++ cs.drop (k + 1) := by
  have hL_split : cs = cs.take k ++ [x] ++ cs.drop (k + 1) := by
    have h1 := List.take_append_drop k cs
    have h2 : cs.drop k = x :: cs.drop (k + 1) := by
      rw [← hx]; exact List.drop_eq_getElem_cons hk
    conv_lhs => rw [← h1, h2]
    simp [List.append_assoc]
  have hnot_tk : x ∉ cs.take k := by
    intro hm
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hm
    rw [List.getElem_take] at hjeq
    have hj_lt : j < k := by simp only [List.length_take] at hj; omega
    have := (List.Nodup.getElem_inj_iff hnd).mp (hjeq.trans hx.symm)
    omega
  conv_lhs => rw [hL_split]
  rw [List.append_assoc, List.erase_append_right _ hnot_tk, List.singleton_append,
    List.erase_cons_head]

/-- Length of `cs.erase x` for `x ∈ cs`. -/
theorem listErase_length {cs : List ℕ} {x : ℕ} (hnd : cs.Nodup) {k : ℕ}
    (hk : k < cs.length) (hx : cs[k] = x) :
    (cs.erase x).length = cs.length - 1 := by
  rw [listErase_eq_take_append_drop hnd hk hx]
  simp [List.length_take, List.length_drop]; omega

/-- Index formula for `cs.erase x` for `cs.Nodup` and `cs[k] = x`. -/
theorem listErase_getElem {cs : List ℕ} {x : ℕ} (hnd : cs.Nodup) {k : ℕ}
    (hk : k < cs.length) (hx : cs[k] = x) :
    ∀ i (hi : i < (cs.erase x).length),
      (cs.erase x)[i] =
        if _ : i < k then cs[i]'(by have := listErase_length hnd hk hx; omega)
        else cs[i + 1]'(by have := listErase_length hnd hk hx; omega) := by
  have hEq := listErase_eq_take_append_drop hnd hk hx
  have hlen_tk : (cs.take k).length = k := by simp; omega
  have hlen := listErase_length hnd hk hx
  intro i hi
  have h1 : (cs.erase x)[i] = (cs.take k ++ cs.drop (k + 1))[i]'(by simpa [hEq] using hi) := by
    simp [hEq]
  rw [h1]
  by_cases hik : i < k
  · simp only [hik, ↓reduceDIte]
    rw [List.getElem_append_left (by omega), List.getElem_take]
  · simp only [hik, ↓reduceDIte]
    rw [List.getElem_append_right (by omega), List.getElem_drop]
    congr 1; omega

/-- **Operation 3 (`removeLeaf`) preserves `ValidBase`** for any active leaf `ℓ ∈ children p`
whenever `p = 0 ∨ (children p).length ≥ 2`. -/
theorem removeLeaf_validBase {t : LeafOrderTree} {nodes leaves : Finset ℕ}
    {children leavesOf : ℕ → List ℕ} {rank : ℕ → ℕ}
    (hV : t.ValidBase nodes leaves children leavesOf rank)
    {p ℓ : ℕ} (hp : p ∈ nodes) (hℓl : ℓ ∈ leaves) (hℓp : ℓ ∈ children p)
    (hp_ok : p = 0 ∨ (children p).length ≥ 2) :
    let children' := fun x => if x = p then (children p).erase ℓ else children x
    let leavesOf' := fun x => (leavesOf x).erase ℓ
    (t.removeLeaf p ℓ).ValidBase nodes (leaves.erase ℓ) children' leavesOf' rank := by
  intro children' leavesOf'
  have hℓ_root : ℓ ∈ leavesOf 0 := (hV.mem_leavesOf_root ℓ).mpr hℓl
  have hℓ_not_nodes : ℓ ∉ nodes := fun h => hV.disjoint_nodes_leaves h hℓl
  have hnd_p : (children p).Nodup := (hV.sib p hp).nodup
  obtain ⟨k, hk, hℓk⟩ := List.mem_iff_getElem.mp hℓp
  have hlen_p' := listErase_length hnd_p hk hℓk
  have hget_p' := listErase_getElem hnd_p hk hℓk
  have hprv_ℓ : t.prevSib ℓ = if _ : k = 0 then none else some ((children p)[k - 1]'(by omega)) :=
    hℓk ▸ (hV.sib p hp).prev_eq k hk
  have hnxt_ℓ : t.nextSib ℓ =
      if _ : k + 1 < (children p).length then some ((children p)[k + 1]'(by omega)) else none :=
    hℓk ▸ (hV.sib p hp).next_eq k hk
  have hleaves_ℓ : leavesOf ℓ = [ℓ] := hV.leavesOf_leaf ℓ hℓl
  have hanc_p : ∀ x ∈ nodes, ℓ ∈ leavesOf x →
      rank x ≤ rank p ∧ ∀ z ∈ leavesOf p, z ∈ leavesOf x := by
    intro x hxn hℓx
    have hℓ_in_p : ℓ ∈ leavesOf p :=
      hV.mem_leavesOf_of_child hp hℓp (by rw [hleaves_ℓ]; simp)
    by_cases hle : rank x ≤ rank p
    · exact ⟨hle, hV.leavesOf_subset_of_mem_of_rank_le (rank p - rank x) le_rfl (Or.inl hxn)
        (Or.inl hp) hle hℓx hℓ_in_p⟩
    · exfalso
      rcases hV.eq_or_exists_child_of_mem_leavesOf (rank p + rank x) le_rfl (Or.inl hp)
          (Or.inl hxn) (by omega) hℓ_in_p hℓx with hEq | ⟨_, _, c, hc, hℓc, hrc⟩
      · subst x; omega
      · have hcℓ : c = ℓ := by
          by_contra hne
          exact hV.disjoint_leavesOf_children hp hc hℓp hne ℓ hℓc (by rw [hleaves_ℓ]; simp)
        rw [hcℓ] at hrc
        rcases hV.eq_or_exists_child_of_mem_leavesOf (rank ℓ + rank x) le_rfl (Or.inr hℓl)
            (Or.inl hxn) hrc (by rw [hleaves_ℓ]; simp) hℓx with hEq | ⟨_, hℓn, _⟩
        · exact hℓ_not_nodes (hEq ▸ hxn)
        · exact hℓ_not_nodes hℓn
  have hfm_p : ((children p).erase ℓ).flatMap leavesOf' = (leavesOf p).erase ℓ := by
    rw [hV.leavesOf_node p hp, flatMap_erase_of_nodup (hV.leavesOf_node p hp ▸
      hV.leavesOf_nodup (Or.inl hp))]
    have h1 : ∀ (L : List ℕ), L.Nodup → ℓ ∈ L →
        (L.erase ℓ).flatMap leavesOf' = L.flatMap leavesOf' := by
      intro L hndL hℓL
      induction L with
      | nil => simp at hℓL
      | cons a rest ih =>
        have hnd_r : rest.Nodup := (List.nodup_cons.mp hndL).2
        by_cases ha : a = ℓ
        · subst ha
          simp only [List.erase_cons_head, List.flatMap_cons, leavesOf', hleaves_ℓ,
            List.erase_cons_head, List.nil_append]
        · have hbeq : (a == ℓ) = false := beq_false_of_ne ha
          have hstep : (a :: rest).erase ℓ = a :: rest.erase ℓ := by simp [hbeq]
          rw [hstep, List.flatMap_cons, List.flatMap_cons]
          congr 1
          exact ih hnd_r ((List.mem_cons.mp hℓL).resolve_left (Ne.symm ha))
    exact h1 (children p) hnd_p hℓp
  have hexists_other_p : (children p).length ≥ 2 → ∃ z ∈ leavesOf p, z ≠ ℓ := by
    intro hlen2
    have hidx : ∃ j, j < (children p).length ∧ j ≠ k := by
      by_cases hk0 : k = 0
      · exact ⟨1, by omega, by omega⟩
      · exact ⟨0, by omega, by omega⟩
    obtain ⟨j, hj, hjk⟩ := hidx
    set c := (children p)[j]
    have hcp_mem : c ∈ children p := List.getElem_mem hj
    have hc_ne_ℓ : c ≠ ℓ := fun h => hjk ((List.Nodup.getElem_inj_iff hnd_p).mp (h.trans hℓk.symm))
    have hc_ne_0 : c ≠ 0 := fun h => hV.root_not_child p hp (h ▸ hcp_mem)
    have hc_act : (c ∈ nodes ∧ c ≠ 0) ∨ c ∈ leaves :=
      (hV.child_mem p hp c hcp_mem).elim (fun h => Or.inl ⟨h, hc_ne_0⟩) Or.inr
    obtain ⟨z, hzc⟩ := List.exists_mem_of_ne_nil (leavesOf c) (hV.leavesOf_nonempty c hc_act)
    have hz_ne_ℓ : z ≠ ℓ := fun h =>
      hV.disjoint_leavesOf_children hp hcp_mem hℓp hc_ne_ℓ ℓ (h ▸ hzc) (by rw [hleaves_ℓ]; simp)
    exact ⟨z, hV.mem_leavesOf_of_child hp hcp_mem hzc, hz_ne_ℓ⟩
  have hsib_all : ∀ x ∈ nodes,
      IsSibList (children' x) ((t.removeLeaf p ℓ).firstChild x)
        (t.removeLeaf p ℓ).prevSib (t.removeLeaf p ℓ).nextSib := by
    intro x hxn
    have hfc_eq : (t.removeLeaf p ℓ).firstChild x =
        if x = p ∧ t.firstChild p = some ℓ then t.nextSib ℓ else t.firstChild x := by
      unfold removeLeaf; cases t.prevSib ℓ <;> cases t.nextSib ℓ <;> rfl
    have hps_eq : (t.removeLeaf p ℓ).prevSib =
        fun z => if z = ℓ then none
                 else if t.nextSib ℓ = some z then t.prevSib ℓ
                 else t.prevSib z := by
      unfold removeLeaf; cases t.prevSib ℓ <;> cases t.nextSib ℓ <;> rfl
    have hns_eq : (t.removeLeaf p ℓ).nextSib =
        fun z => if z = ℓ then none
                 else if t.prevSib ℓ = some z then t.nextSib ℓ
                 else t.nextSib z := by
      unfold removeLeaf; cases t.prevSib ℓ <;> cases t.nextSib ℓ <;> rfl
    rw [hfc_eq, hps_eq, hns_eq]
    dsimp only [children']
    by_cases hxp : x = p
    · subst x; simp only [↓reduceIte, true_and]
      exact (hV.sib p hp).remove hℓp
    · simp only [hxp, ↓reduceIte, false_and]
      refine (hV.sib x hxn).congr rfl (fun z hz => ?_) (fun z hz => ?_)
      · have hzℓ : z ≠ ℓ := fun h => hV.children_disj p hp x hxn (Ne.symm hxp) ℓ hℓp (h ▸ hz)
        have hznxt : t.nextSib ℓ ≠ some z := by
          rw [hnxt_ℓ]; split_ifs with hlt
          · simp only [Option.some.injEq, ne_eq]
            intro hEq
            exact hV.children_disj p hp x hxn (Ne.symm hxp) z (hEq ▸ List.getElem_mem _) hz
          · simp
        simp [hzℓ, hznxt]
      · have hzℓ : z ≠ ℓ := fun h => hV.children_disj p hp x hxn (Ne.symm hxp) ℓ hℓp (h ▸ hz)
        have hzprv : t.prevSib ℓ ≠ some z := by
          rw [hprv_ℓ]; split_ifs with h0
          · simp
          · simp only [Option.some.injEq, ne_eq]
            intro hEq
            exact hV.children_disj p hp x hxn (Ne.symm hxp) z (hEq ▸ List.getElem_mem _) hz
        simp [hzℓ, hzprv]
  have hdll_all : IsDLL (leavesOf' 0) (t.removeLeaf p ℓ).headLeaf (t.removeLeaf p ℓ).tailLeaf
      (t.removeLeaf p ℓ).prevLeaf (t.removeLeaf p ℓ).nextLeaf := by
    have hD := hV.dll.remove hℓ_root
    unfold removeLeaf
    cases t.prevSib ℓ <;> cases t.nextSib ℓ <;> exact hD
  have hsep_ro :
      (∀ x ∈ nodes, ∀ i (hi : i + 1 < (children' x).length),
        let c₁ := (children' x)[i]'(by omega)
        ∃ hne : leavesOf' c₁ ≠ [], (t.removeLeaf p ℓ).sepLeaf c₁ = (leavesOf' c₁).getLast hne) ∧
      (∀ y ∈ leaves.erase ℓ, ∀ c,
        (t.removeLeaf p ℓ).rightOwner y = some c ↔
          ∃ x ∈ nodes, ∃ i, ∃ hi : i + 1 < (children' x).length,
            (children' x)[i]'(by omega) = c ∧ (t.removeLeaf p ℓ).sepLeaf c = y) := by
    have hold_pos : ∀ x ∈ nodes, ∀ i (hi : i + 1 < (children' x).length),
        let c₁ := (children' x)[i]'(by omega)
        c₁ ≠ ℓ ∧ ∃ j, ∃ hj : j + 1 < (children x).length, (children x)[j]'(by omega) = c₁ := by
      intro x hxn i hi
      by_cases hxp : x = p
      · subst x
        have hi_p : i + 1 < ((children p).erase ℓ).length := by simpa [children'] using hi
        have hi_lt : i < ((children p).erase ℓ).length := by omega
        have hce : (children' p)[i]'(by omega) = ((children p).erase ℓ)[i]'hi_lt := by
          simp [children']
        simp only [hce]
        rw [hget_p' i hi_lt]
        by_cases hik : i < k
        · simp only [hik, ↓reduceDIte]
          have hi_lt_p : i + 1 < (children p).length := by omega
          have hne_ℓ : (children p)[i]'(by omega) ≠ ℓ := fun h => by
            have := (List.Nodup.getElem_inj_iff hnd_p).mp (h.trans hℓk.symm); omega
          exact ⟨hne_ℓ, i, hi_lt_p, rfl⟩
        · simp only [hik, ↓reduceDIte]
          have hi1_lt_p : i + 1 + 1 < (children p).length := by omega
          have hne_ℓ : (children p)[i + 1]'(by omega) ≠ ℓ := fun h => by
            have := (List.Nodup.getElem_inj_iff hnd_p).mp (h.trans hℓk.symm); omega
          exact ⟨hne_ℓ, i + 1, hi1_lt_p, rfl⟩
      · have hi_x : i + 1 < (children x).length := by simpa [children', hxp] using hi
        have hce : (children' x)[i]'(by omega) = (children x)[i]'(by omega) := by
          simp [children', hxp]
        simp only [hce]
        have hne_ℓ : (children x)[i]'(by omega) ≠ ℓ :=
          fun h => hV.children_disj p hp x hxn (Ne.symm hxp) ℓ hℓp (h ▸ List.getElem_mem _)
        exact ⟨hne_ℓ, i, hi_x, rfl⟩
    by_cases hlast : k + 1 = (children p).length
    · have hnxt_none : t.nextSib ℓ = none := by
        rw [hnxt_ℓ]; simp [show ¬ (k + 1 < (children p).length) by omega]
      by_cases hk0 : k = 0
      · have hp0 : p = 0 := hp_ok.resolve_right (by omega)
        subst p
        have hcs0 : children 0 = [ℓ] := by
          cases h : children 0 with
          | nil => rw [h] at hk; simp at hk
          | cons a rest =>
            cases rest with
            | nil =>
              have haℓ : [a][k]'(by rw [← h]; exact hk) = ℓ := by simpa [h] using hℓk
              simp only [hk0, List.getElem_cons_zero] at haℓ
              rw [haℓ]
            | cons b tl => rw [h] at hlast; simp at hlast; omega
        have hL0 : leavesOf 0 = [ℓ] := by
          rw [hV.leavesOf_node 0 hp, hcs0, List.flatMap_singleton, hleaves_ℓ]
        have hleaves_eq : leaves = {ℓ} := by
          ext z; rw [Finset.mem_singleton, ← hV.mem_leavesOf_root z, hL0, List.mem_singleton]
        constructor
        · intro x hxn i hi
          exfalso
          have hx0 : x = 0 := by
            by_contra hne0
            obtain ⟨z, hz⟩ :=
              List.exists_mem_of_ne_nil (leavesOf x) (hV.leavesOf_nonempty x (Or.inl ⟨hxn, hne0⟩))
            have hzℓ : z = ℓ := Finset.mem_singleton.mp (hleaves_eq ▸
              hV.mem_leaves_of_mem_leavesOf (Or.inl hxn) hz)
            have hle := (hanc_p x hxn (hzℓ ▸ hz)).1
            have := (hV.rank_eq_zero_iff (Or.inl hxn)).mp (by rw [hV.rank_root] at hle; omega)
            exact hne0 this
          subst x; simp [children', hcs0] at hi
        · intro y hy; rw [hleaves_eq] at hy; simp at hy
      · set c₀ := (children p)[k - 1]'(by omega)
        have hprv_some : t.prevSib ℓ = some c₀ := by rw [hprv_ℓ]; simp [hk0, c₀]
        have hsep_fn : (t.removeLeaf p ℓ).sepLeaf =
            fun z => if t.rightOwner ℓ = some z then t.sepLeaf c₀ else t.sepLeaf z := by
          unfold removeLeaf; rw [hprv_some, hnxt_none]; rfl
        have hro_fn : (t.removeLeaf p ℓ).rightOwner =
            fun z => if z = ℓ then none
                     else if z = t.sepLeaf c₀ then t.rightOwner ℓ
                     else t.rightOwner z := by
          unfold removeLeaf; rw [hprv_some, hnxt_none]; rfl
        obtain ⟨hne_c₀, hsep_c₀⟩ := hV.sepLeaf_eq p hp (k - 1) (by omega)
        have hc₀_def : (children p)[k - 1]'(by omega) = c₀ := rfl
        have hrNew_mem_c₀ : t.sepLeaf c₀ ∈ leavesOf c₀ := hsep_c₀ ▸ List.getLast_mem hne_c₀
        have hrNew_ne_ℓ : t.sepLeaf c₀ ≠ ℓ := by
          have hc₀_ne_ℓ : c₀ ≠ ℓ := fun h => by
            have := (List.Nodup.getElem_inj_iff hnd_p).mp (h.trans hℓk.symm); omega
          exact fun h => hV.disjoint_leavesOf_children hp (List.getElem_mem _) hℓp hc₀_ne_ℓ ℓ
            (h ▸ hrNew_mem_c₀) (by rw [hleaves_ℓ]; simp)
        have hsuf_p : leavesOf c₀ ++ [ℓ] <:+ leavesOf p := by
          have hcs_suf : [c₀, ℓ] <:+ children p := by
            refine ⟨(children p).take (k - 1), ?_⟩
            have h1 := List.take_append_drop (k - 1) (children p)
            have h2 : (children p).drop (k - 1) = c₀ :: (children p).drop k := by
              have h2' := List.drop_eq_getElem_cons (l := children p) (i := k - 1) (by omega)
              simpa [c₀, show k - 1 + 1 = k by omega] using h2'
            have h3 : (children p).drop k = ℓ :: (children p).drop (k + 1) := by
              rw [← hℓk]; exact List.drop_eq_getElem_cons hk
            have h4 : (children p).drop (k + 1) = [] := List.drop_eq_nil_of_le (by omega)
            rw [h2, h3, h4] at h1; exact h1
          obtain ⟨pre, hpre⟩ := hcs_suf
          refine ⟨pre.flatMap leavesOf, ?_⟩
          rw [hV.leavesOf_node p hp, ← hpre]
          simp [List.flatMap_append, hleaves_ℓ]
        have hsuf_anc : ∀ c₁ ∈ nodes, ∀ hne : leavesOf c₁ ≠ [], (leavesOf c₁).getLast hne = ℓ →
            leavesOf c₀ ++ [ℓ] <:+ leavesOf c₁ := by
          intro c₁ hc₁ hne hgl
          have hℓ_c₁ : ℓ ∈ leavesOf c₁ := hgl ▸ List.getLast_mem hne
          have hsub := (hanc_p c₁ hc₁ hℓ_c₁).2
          have hp_suf_c₁ : leavesOf p <:+ leavesOf c₁ := by
            obtain ⟨a₁, b₁, h1⟩ := hV.leavesOf_infix p (Or.inl hp)
            obtain ⟨a₂, b₂, h2⟩ := hV.leavesOf_infix c₁ (Or.inl hc₁)
            have hne_p : leavesOf p ≠ [] := by
              intro h; obtain ⟨q, hq⟩ := hsuf_p; rw [h] at hq; simp at hq
            have hpos1 : (leavesOf p).length ≥ 1 := List.length_pos_of_ne_nil hne_p
            have hpos2 : (leavesOf c₁).length ≥ 1 := List.length_pos_of_ne_nil hne
            have hℓ_last_p : (leavesOf p).getLast hne_p = ℓ := by
              obtain ⟨q, hq⟩ := hsuf_p
              have hne_q : q ++ (leavesOf c₀ ++ [ℓ]) ≠ [] := by simp
              have hne_r : leavesOf c₀ ++ [ℓ] ≠ [] := by simp
              have hglq : (leavesOf p).getLast hne_p =
                  (q ++ (leavesOf c₀ ++ [ℓ])).getLast hne_q := by simp [hq]
              rw [hglq, List.getLast_append_of_ne_nil hne_q hne_r,
                List.getLast_append_of_ne_nil hne_r (List.cons_ne_nil _ _)]
              rfl
            have hlen_le : a₂.length + (leavesOf c₁).length = a₁.length + (leavesOf p).length := by
              have hi1 : (leavesOf 0)[a₁.length + ((leavesOf p).length - 1)]'(by
                  rw [← h1]; simp; omega) = ℓ := by
                simp only [← h1, List.append_assoc]
                rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega),
                  ← hℓ_last_p, List.getLast_eq_getElem]
                simp [Nat.add_sub_cancel_left]
              have hi2 : (leavesOf 0)[a₂.length + ((leavesOf c₁).length - 1)]'(by
                  rw [← h2]; simp; omega) = ℓ := by
                simp only [← h2, List.append_assoc]
                rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega),
                  ← hgl, List.getLast_eq_getElem]
                simp [Nat.add_sub_cancel_left]
              have heq := (List.Nodup.getElem_inj_iff hV.dll.nodup).mp (hi1.trans hi2.symm)
              omega
            have ha_le : a₂.length ≤ a₁.length := by
              have hhd_mem : (leavesOf p)[0]'(List.length_pos_of_ne_nil hne_p) ∈ leavesOf c₁ :=
                hsub _ (List.getElem_mem _)
              obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hhd_mem
              have hi1 : (leavesOf 0)[a₁.length]'(by rw [← h1]; simp; omega) =
                  (leavesOf p)[0]'(List.length_pos_of_ne_nil hne_p) := by
                simp only [← h1, List.append_assoc]
                rw [List.getElem_append_right le_rfl, List.getElem_append_left (by omega)]
                simp
              have hi2 : (leavesOf 0)[a₂.length + j]'(by rw [← h2]; simp; omega) =
                  (leavesOf p)[0]'(List.length_pos_of_ne_nil hne_p) := by
                simp only [← h2, List.append_assoc]
                rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
                simpa [Nat.add_sub_cancel_left] using hjeq
              have := (List.Nodup.getElem_inj_iff hV.dll.nodup).mp (hi1.trans hi2.symm)
              omega
            refine ⟨(leavesOf c₁).take (a₁.length - a₂.length), ?_⟩
            apply List.ext_getElem
            · simp; omega
            · intro idx hidx1 hidx2
              have hL1 : (leavesOf 0)[a₂.length + idx]'(by rw [← h2]; simp; omega) =
                  (leavesOf c₁)[idx]'(by omega) := by
                simp only [← h2, List.append_assoc]
                rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
                simp [Nat.add_sub_cancel_left]
              by_cases hlt : idx < a₁.length - a₂.length
              · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
              · rw [List.getElem_append_right (by simp; omega)]
                have hL2 : (leavesOf 0)[a₂.length + idx]'(by rw [← h1]; simp; omega) =
                    (leavesOf p)[idx - (a₁.length - a₂.length)]'(by omega) := by
                  simp only [← h1, List.append_assoc]
                  rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
                  congr 1; omega
                have hsub_len : ((leavesOf c₁).take (a₁.length - a₂.length)).length =
                    a₁.length - a₂.length := by simp; omega
                simpa only [hsub_len] using hL2.symm.trans hL1
          exact hsuf_p.trans hp_suf_c₁
        have hne_c₀_of_sib' : ∀ x ∈ nodes, ∀ i (hi : i + 1 < (children' x).length),
            (children' x)[i]'(by omega) ≠ c₀ := by
          intro x hxn i hi hEq
          by_cases hxp : x = p
          · subst x
            have hi_p : i + 1 < ((children p).erase ℓ).length := by simpa [children'] using hi
            have hi_lt : i < ((children p).erase ℓ).length := Nat.lt_of_succ_lt hi_p
            have hEq' : ((children p).erase ℓ)[i]'hi_lt = c₀ := by simpa [children'] using hEq
            rw [hget_p' i hi_lt] at hEq'
            have h1 : i + 1 < (children p).length - 1 := hlen_p' ▸ hi_p
            have hik : i < k := by
              have := hlast; clear * - h1 this; omega
            simp only [hik, ↓reduceDIte] at hEq'
            have hieq : i = k - 1 := (List.Nodup.getElem_inj_iff hnd_p).mp hEq'
            clear * - h1 hieq hlast hk0; omega
          · have hi_x : i + 1 < (children x).length := by simpa [children', hxp] using hi
            have hEq' : (children x)[i]'(by omega) = c₀ := by
              simpa [children', hxp] using hEq
            exact hV.children_disj p hp x hxn (Ne.symm hxp) c₀ (List.getElem_mem _)
              (hEq' ▸ List.getElem_mem _)
        have hsep_case3 : ∀ x ∈ nodes, ∀ i (hi : i + 1 < (children' x).length),
            let c₁ := (children' x)[i]'(by omega)
            ∃ hne : leavesOf' c₁ ≠ [],
              (t.removeLeaf p ℓ).sepLeaf c₁ = (leavesOf' c₁).getLast hne := by
          intro x hxn i hi
          set c₁ := (children' x)[i]'(by omega)
          obtain ⟨hc₁_ne_ℓ, j, hj, hxj⟩ := hold_pos x hxn i hi
          obtain ⟨hne_old, hsep_old⟩ := hV.sepLeaf_eq x hxn j hj
          have hc₁_in_x : c₁ ∈ children x := by
            dsimp only [c₁]; rw [← hxj]; exact List.getElem_mem _
          simp only [hxj] at hne_old hsep_old
          rw [hsep_fn]
          by_cases hro : t.rightOwner ℓ = some c₁
          · simp only [hro, ↓reduceIte]
            obtain ⟨_, _, _, _, _, hsep_ℓ⟩ := (hV.rightOwner_iff ℓ hℓl c₁).mp hro
            have hgl_ℓ : (leavesOf c₁).getLast hne_old = ℓ := hsep_old.symm.trans hsep_ℓ
            have hc₁_n : c₁ ∈ nodes := by
              rcases hV.child_mem x hxn c₁ hc₁_in_x with h | h
              · exact h
              · exfalso
                simp only [hV.leavesOf_leaf c₁ h, List.getLast_singleton] at hgl_ℓ
                exact hc₁_ne_ℓ hgl_ℓ
            have hsuf := hsuf_anc c₁ hc₁_n hne_old hgl_ℓ
            obtain ⟨hne', hgl'⟩ := erase_getLast_of_suffix_append_singleton
              (hV.leavesOf_nodup (Or.inl hc₁_n)) hsuf hne_c₀
            exact ⟨hne', hsep_c₀.trans hgl'.symm⟩
          · simp only [hro, ↓reduceIte]
            have hne_last : ℓ ≠ (leavesOf c₁).getLast hne_old := by
              intro hEq
              have : t.rightOwner ℓ = some c₁ :=
                (hV.rightOwner_iff ℓ hℓl c₁).mpr ⟨x, hxn, j, hj, hxj, hsep_old.trans hEq.symm⟩
              exact hro this
            obtain ⟨hne', hgl'⟩ := erase_getLast_of_ne hne_old
              (hV.leavesOf_nodup (hV.child_mem x hxn c₁ hc₁_in_x)) hne_last
            exact ⟨hne', hsep_old.trans hgl'.symm⟩
        refine ⟨hsep_case3, fun y hy c => ?_⟩
        have hyl : y ∈ leaves := (Finset.mem_erase.mp hy).2
        have hy_ne_ℓ : y ≠ ℓ := (Finset.mem_erase.mp hy).1
        rw [hro_fn]
        simp only [hy_ne_ℓ, ↓reduceIte]
        by_cases hyr : y = t.sepLeaf c₀
        · subst y
          simp only [↓reduceIte]
          rw [hV.rightOwner_iff ℓ hℓl c]
          constructor
          · rintro ⟨x, hxn, j, hj, hxj, hsep_c⟩
            have hc_ne_ℓ : c ≠ ℓ := by
              intro h; rw [h] at hxj
              have hxp : x = p := hV.unique_parent hxn hp (hxj ▸ List.getElem_mem _) hℓp
              subst x
              have hjk : j = k := (List.Nodup.getElem_inj_iff hnd_p).mp (hxj.trans hℓk.symm)
              omega
            have hc_ne_c₀ : c ≠ c₀ := by
              intro h; rw [h] at hsep_c; exact hrNew_ne_ℓ hsep_c
            have hro_ℓ : t.rightOwner ℓ = some c :=
              (hV.rightOwner_iff ℓ hℓl c).mpr ⟨x, hxn, j, hj, hxj, hsep_c⟩
            have hj_lt_p : x = p → j + 1 < ((children p).erase ℓ).length := by
              intro hxp; subst x
              have hne_k : j ≠ k := fun h => hc_ne_ℓ (hxj.symm.trans (by subst h; exact hℓk))
              have hne_k1 : j ≠ k - 1 :=
                fun h => hc_ne_c₀ (hxj.symm.trans (by subst h; exact hc₀_def))
              rw [hlen_p']; clear * - hj hne_k hne_k1 hlast hk0; omega
            refine ⟨x, hxn, j, ?_, ?_, ?_⟩
            · dsimp only [children']; split_ifs with hxp
              · exact hj_lt_p hxp
              · exact hj
            · by_cases hxp : x = p
              · subst x
                have hj1 : j + 1 < ((children p).erase ℓ).length := hj_lt_p rfl
                have hj0 : j < ((children p).erase ℓ).length := Nat.lt_of_succ_lt hj1
                have hce : (children' p)[j]'(by simpa [children'] using hj0) =
                    ((children p).erase ℓ)[j]'hj0 := by simp [children']
                rw [hce, hget_p' j hj0]
                have hjk : j < k := by rw [hlen_p'] at hj1; omega
                simp [hjk, hxj]
              · simpa [children', hxp] using hxj
            · rw [hsep_fn]; simp [hro_ℓ]
          · rintro ⟨x, hxn, i, hi, hxi, hsep_c⟩
            have hc_ne_c₀ : c ≠ c₀ := hxi ▸ hne_c₀_of_sib' x hxn i hi
            rw [hsep_fn] at hsep_c
            by_cases hro_ℓ : t.rightOwner ℓ = some c
            · exact (hV.rightOwner_iff ℓ hℓl c).mp hro_ℓ
            · exfalso
              simp only [hro_ℓ, ↓reduceIte] at hsep_c
              obtain ⟨_, j, hj, hxj⟩ := hold_pos x hxn i hi
              rw [hxi] at hxj
              obtain ⟨hnec, hglc⟩ := hV.sepLeaf_eq x hxn j hj
              have heq := hV.unique_rightOwner hxn hp hj
                (show k - 1 + 1 < (children p).length by omega)
                hnec hne_c₀ (by rw [← hglc, ← hsep_c₀, hxj, hc₀_def, hsep_c])
              rw [hxj, hc₀_def] at heq
              exact hc_ne_c₀ heq
        · simp only [hyr, ↓reduceIte]
          rw [hV.rightOwner_iff y hyl c]
          constructor
          · rintro ⟨x, hxn, j, hj, hxj, hsep_c⟩
            have hc_ne_ℓ : c ≠ ℓ := by
              intro h; rw [h] at hxj
              have hxp : x = p := hV.unique_parent hxn hp (hxj ▸ List.getElem_mem _) hℓp
              subst x
              have hjk : j = k := (List.Nodup.getElem_inj_iff hnd_p).mp (hxj.trans hℓk.symm)
              omega
            have hc_ne_c₀ : c ≠ c₀ := fun h => hyr (hsep_c.symm.trans (h ▸ rfl))
            have hro_ne : t.rightOwner ℓ ≠ some c := fun h => by
              obtain ⟨_, _, _, _, _, hEq⟩ := (hV.rightOwner_iff ℓ hℓl c).mp h
              exact hy_ne_ℓ (hsep_c.symm.trans hEq)
            have hj_lt_p : x = p → j + 1 < ((children p).erase ℓ).length := by
              intro hxp; subst x
              have hne_k : j ≠ k := fun h => hc_ne_ℓ (hxj.symm.trans (by subst h; exact hℓk))
              have hne_k1 : j ≠ k - 1 :=
                fun h => hc_ne_c₀ (hxj.symm.trans (by subst h; exact hc₀_def))
              rw [hlen_p']; clear * - hj hne_k hne_k1 hlast hk0; omega
            refine ⟨x, hxn, j, ?_, ?_, ?_⟩
            · dsimp only [children']; split_ifs with hxp
              · exact hj_lt_p hxp
              · exact hj
            · by_cases hxp : x = p
              · subst x
                have hj1 : j + 1 < ((children p).erase ℓ).length := hj_lt_p rfl
                have hj0 : j < ((children p).erase ℓ).length := Nat.lt_of_succ_lt hj1
                have hce : (children' p)[j]'(by simpa [children'] using hj0) =
                    ((children p).erase ℓ)[j]'hj0 := by simp [children']
                rw [hce, hget_p' j hj0]
                have hjk : j < k := by rw [hlen_p'] at hj1; omega
                simp [hjk, hxj]
              · simpa [children', hxp] using hxj
            · rw [hsep_fn]; simp [hro_ne, hsep_c]
          · rintro ⟨x, hxn, i, hi, hxi, hsep_c⟩
            rw [hsep_fn] at hsep_c
            by_cases hro_ℓ : t.rightOwner ℓ = some c
            · simp only [hro_ℓ, ↓reduceIte] at hsep_c; exact absurd hsep_c.symm hyr
            · simp only [hro_ℓ, ↓reduceIte] at hsep_c
              obtain ⟨_, j, hj, hxj⟩ := hold_pos x hxn i hi
              rw [hxi] at hxj
              exact ⟨x, hxn, j, hj, hxj, hsep_c⟩
    · have hlt_k : k + 1 < (children p).length := by omega
      have hnxt_some : t.nextSib ℓ = some ((children p)[k + 1]'hlt_k) := by
        rw [hnxt_ℓ]; simp [hlt_k]
      have hsep_fn : (t.removeLeaf p ℓ).sepLeaf = t.sepLeaf := by
        unfold removeLeaf; rw [hnxt_some]; cases t.prevSib ℓ <;> rfl
      have hro_fn : (t.removeLeaf p ℓ).rightOwner =
          fun z => if z = ℓ then none else t.rightOwner z := by
        unfold removeLeaf; rw [hnxt_some]; cases t.prevSib ℓ <;> rfl
      have hne_last_of_old : ∀ x ∈ nodes, ∀ j (hj : j + 1 < (children x).length),
          let c := (children x)[j]'(by omega)
          c ≠ ℓ → ∀ hne : leavesOf c ≠ [], (leavesOf c).getLast hne ≠ ℓ := by
        intro x hxn j hj c hc_ne_ℓ hne hgl
        have hne_ℓ : leavesOf ℓ ≠ [] := by rw [hleaves_ℓ]; simp
        have hgl_eq : (leavesOf ((children x)[j]'(by omega))).getLast hne =
            (leavesOf ((children p)[k]'(by omega))).getLast (hℓk.symm ▸ hne_ℓ) := by
          rw [hgl]; simp [hℓk, hleaves_ℓ]
        have heq := hV.unique_rightOwner hxn hp hj hlt_k hne (hℓk.symm ▸ hne_ℓ) hgl_eq
        exact hc_ne_ℓ (heq.trans hℓk)
      have hsep_case12 : ∀ x ∈ nodes, ∀ i (hi : i + 1 < (children' x).length),
          let c₁ := (children' x)[i]'(by omega)
          ∃ hne : leavesOf' c₁ ≠ [],
            (t.removeLeaf p ℓ).sepLeaf c₁ = (leavesOf' c₁).getLast hne := by
        intro x hxn i hi
        rw [hsep_fn]
        obtain ⟨hc₁_ne_ℓ, j, hj, hxj⟩ := hold_pos x hxn i hi
        obtain ⟨hne_old, hsep_old⟩ := hV.sepLeaf_eq x hxn j hj
        have hne_last := hne_last_of_old x hxn j hj (hxj ▸ hc₁_ne_ℓ) hne_old
        simp only [hxj] at hne_old hsep_old hne_last
        obtain ⟨hne', hgl'⟩ := erase_getLast_of_ne hne_old
          (hV.leavesOf_nodup (hV.child_mem x hxn _ (hxj ▸ List.getElem_mem _))) hne_last.symm
        exact ⟨hne', hsep_old.trans hgl'.symm⟩
      refine ⟨hsep_case12, fun y hy c => ?_⟩
      have hyl : y ∈ leaves := (Finset.mem_erase.mp hy).2
      have hy_ne_ℓ : y ≠ ℓ := (Finset.mem_erase.mp hy).1
      rw [hro_fn, hsep_fn]
      simp only [hy_ne_ℓ, ↓reduceIte]
      rw [hV.rightOwner_iff y hyl c]
      constructor
      · rintro ⟨x, hxn, j, hj, hxj, hsep_c⟩
        have hc_ne_ℓ : c ≠ ℓ := by
          intro h; rw [h] at hxj hsep_c
          obtain ⟨hne_ℓ, hgl_ℓ⟩ := hV.sepLeaf_eq x hxn j hj
          simp only [hxj, hleaves_ℓ, List.getLast_singleton] at hgl_ℓ
          exact hy_ne_ℓ (hsep_c.symm.trans hgl_ℓ)
        by_cases hxp : x = p
        · subst x
          by_cases hjk : j < k
          · have hj1 : j + 1 < ((children p).erase ℓ).length := by
              rw [hlen_p']; clear * - hjk hlt_k; omega
            have hj0 : j < ((children p).erase ℓ).length := Nat.lt_of_succ_lt hj1
            refine ⟨p, hp, j, by simpa [children'] using hj1, ?_, hsep_c⟩
            have hce : (children' p)[j]'(by simpa [children'] using hj0) =
                ((children p).erase ℓ)[j]'hj0 := by simp [children']
            rw [hce, hget_p' j hj0]; simp [hjk, hxj]
          · have hgt : k < j := by
              have hne : j ≠ k := fun h => hc_ne_ℓ (hxj.symm.trans (by subst h; exact hℓk))
              clear * - hjk hne; omega
            have hj1 : j - 1 + 1 < ((children p).erase ℓ).length := by
              rw [hlen_p']; clear * - hj hgt; omega
            have hj0 : j - 1 < ((children p).erase ℓ).length := Nat.lt_of_succ_lt hj1
            refine ⟨p, hp, j - 1, by simpa [children'] using hj1, ?_, hsep_c⟩
            have hce : (children' p)[j - 1]'(by simpa [children'] using hj0) =
                ((children p).erase ℓ)[j - 1]'hj0 := by simp [children']
            rw [hce, hget_p' (j - 1) hj0]
            simp [show ¬ (j - 1 < k) by omega, show j - 1 + 1 = j by omega, hxj]
        · refine ⟨x, hxn, j, by simpa [children', hxp] using hj, ?_, hsep_c⟩
          simpa [children', hxp] using hxj
      · rintro ⟨x, hxn, i, hi, hxi, hsep_c⟩
        obtain ⟨_, j, hj, hxj⟩ := hold_pos x hxn i hi
        rw [hxi] at hxj
        exact ⟨x, hxn, j, hj, hxj, hsep_c⟩
  refine {
    root_mem := hV.root_mem
    rank_root := hV.rank_root
    nodes_even := hV.nodes_even
    leaves_odd := fun y hy => hV.leaves_odd y (Finset.mem_erase.mp hy).2
    rank_lt := fun x hxn y hy => by
      dsimp only [children'] at hy
      by_cases hxp : x = p
      · subst x; simp only [↓reduceIte] at hy
        exact hV.rank_lt p hp y (List.mem_of_mem_erase hy)
      · simp only [hxp, ↓reduceIte] at hy; exact hV.rank_lt x hxn y hy
    child_mem := fun x hxn y hy => by
      dsimp only [children'] at hy
      by_cases hxp : x = p
      · subst x; simp only [↓reduceIte] at hy
        have hy_ne_ℓ : y ≠ ℓ := fun h => (hnd_p.mem_erase_iff.mp (h ▸ hy)).1 rfl
        exact (hV.child_mem p hp y (List.mem_of_mem_erase hy)).elim Or.inl
          (fun h => Or.inr (Finset.mem_erase.mpr ⟨hy_ne_ℓ, h⟩))
      · simp only [hxp, ↓reduceIte] at hy
        have hy_ne_ℓ : y ≠ ℓ := fun h => hV.children_disj p hp x hxn (Ne.symm hxp) ℓ hℓp (h ▸ hy)
        exact (hV.child_mem x hxn y hy).elim Or.inl
          (fun h => Or.inr (Finset.mem_erase.mpr ⟨hy_ne_ℓ, h⟩))
    children_disj := fun x₁ hx₁ x₂ hx₂ hne y hy₁ hy₂ => by
      have h1 : y ∈ children x₁ := by
        dsimp only [children'] at hy₁
        split_ifs at hy₁ with h
        · subst x₁; exact List.mem_of_mem_erase hy₁
        · exact hy₁
      have h2 : y ∈ children x₂ := by
        dsimp only [children'] at hy₂
        split_ifs at hy₂ with h
        · subst x₂; exact List.mem_of_mem_erase hy₂
        · exact hy₂
      exact hV.children_disj x₁ hx₁ x₂ hx₂ hne y h1 h2
    root_not_child := fun x hxn h0 => by
      dsimp only [children'] at h0
      split_ifs at h0 with h
      · exact hV.root_not_child p hp (List.mem_of_mem_erase h0)
      · exact hV.root_not_child x hxn h0
    has_parent := fun x hx => by
      have hx_ne_ℓ : x ≠ ℓ := by
        rcases hx with ⟨hxn, _⟩ | hxl
        · exact fun h => hℓ_not_nodes (h ▸ hxn)
        · exact (Finset.mem_erase.mp hxl).1
      have hx_old : (x ∈ nodes ∧ x ≠ 0) ∨ x ∈ leaves :=
        hx.elim Or.inl (fun h => Or.inr (Finset.mem_erase.mp h).2)
      obtain ⟨q, hqn, hxq⟩ := hV.has_parent x hx_old
      refine ⟨q, hqn, ?_⟩
      dsimp only [children']
      split_ifs with hqp
      · subst q; exact (List.mem_erase_of_ne hx_ne_ℓ).mpr hxq
      · exact hxq
    leavesOf_leaf := fun y hy => by
      have hyl := (Finset.mem_erase.mp hy).2
      have hy_ne := (Finset.mem_erase.mp hy).1
      simp [leavesOf', hV.leavesOf_leaf y hyl, beq_false_of_ne hy_ne]
    leavesOf_node := fun x hxn => by
      dsimp only [children']
      by_cases hxp : x = p
      · subst x; simp only [↓reduceIte]; exact hfm_p.symm
      · simp only [hxp, ↓reduceIte]
        dsimp only [leavesOf']
        rw [hV.leavesOf_node x hxn]
        exact flatMap_erase_of_nodup (hV.leavesOf_node x hxn ▸ hV.leavesOf_nodup (Or.inl hxn))
    leavesOf_infix := fun x hx =>
      erase_infix_of_nodup hV.dll.nodup (hV.leavesOf_infix x
        (hx.elim Or.inl (fun h => Or.inr (Finset.mem_erase.mp h).2)))
    leavesOf_nonempty := fun x hx => by
      rcases hx with ⟨hxn, hx0⟩ | hxl
      · by_cases hℓx : ℓ ∈ leavesOf x
        · have hle_p := (hanc_p x hxn hℓx).1
          have hsub_p := (hanc_p x hxn hℓx).2
          have hp_ne_0 : p ≠ 0 := fun hp0 => by
            rw [hp0, hV.rank_root] at hle_p
            exact hx0 ((hV.rank_eq_zero_iff (Or.inl hxn)).mp (by omega))
          obtain ⟨z, hzp, hz_ne⟩ := hexists_other_p (hp_ok.resolve_left hp_ne_0)
          intro hnil
          dsimp only [leavesOf'] at hnil
          have hz_in : z ∈ (leavesOf x).erase ℓ := (List.mem_erase_of_ne hz_ne).mpr (hsub_p z hzp)
          rw [hnil] at hz_in; simp at hz_in
        · dsimp only [leavesOf']; rw [List.erase_of_not_mem hℓx]
          exact hV.leavesOf_nonempty x (Or.inl ⟨hxn, hx0⟩)
      · have hyl := (Finset.mem_erase.mp hxl).2
        have hy_ne := (Finset.mem_erase.mp hxl).1
        simp [leavesOf', hV.leavesOf_leaf x hyl, beq_false_of_ne hy_ne]
    dll := hdll_all
    mem_leavesOf_root := fun y => by
      dsimp only [leavesOf']
      rw [hV.dll.nodup.mem_erase_iff, hV.mem_leavesOf_root y, Finset.mem_erase]
    sib := hsib_all
    sepLeaf_eq := hsep_ro.1
    rightOwner_iff := hsep_ro.2
  }

/-- **Operation 3 (`removeLeaf`) preserves full `Valid`** whenever `p` is the root or retains either
`≥ 2` children or a single leaf child. -/
theorem removeLeaf_valid {t : LeafOrderTree} {nodes leaves : Finset ℕ}
    {children leavesOf : ℕ → List ℕ} {rank : ℕ → ℕ}
    (hV : t.Valid nodes leaves children leavesOf rank)
    {p ℓ : ℕ} (hp : p ∈ nodes) (hℓl : ℓ ∈ leaves) (hℓp : ℓ ∈ children p)
    (hp_keep : p = 0 ∨ (children p).length ≥ 3 ∨
      ∃ ℓ' ∈ leaves, ℓ' ≠ ℓ ∧ (children p).erase ℓ = [ℓ']) :
    let children' := fun x => if x = p then (children p).erase ℓ else children x
    let leavesOf' := fun x => (leavesOf x).erase ℓ
    (t.removeLeaf p ℓ).Valid nodes (leaves.erase ℓ) children' leavesOf' rank := by
  have hp_ok : p = 0 ∨ (children p).length ≥ 2 := by
    rcases hp_keep with h0 | h3 | ⟨ℓ', _, _, h1⟩
    · exact Or.inl h0
    · exact Or.inr (by omega)
    · have hnd_p := (hV.sib p hp).nodup
      obtain ⟨k, hk, hℓk⟩ := List.mem_iff_getElem.mp hℓp
      have hlen := listErase_length hnd_p hk hℓk
      rw [h1] at hlen; simp at hlen; exact Or.inr (by omega)
  refine ⟨removeLeaf_validBase hV.toValidBase hp hℓl hℓp hp_ok, fun x hxn hx0 => ?_⟩
  by_cases hxp : x = p
  · subst x; simp only [↓reduceIte]
    rcases hp_keep with h0 | h3 | ⟨ℓ', hℓ', hne, h1⟩
    · exact absurd h0 hx0
    · have hnd_p := (hV.sib p hp).nodup
      obtain ⟨k, hk, hℓk⟩ := List.mem_iff_getElem.mp hℓp
      have hlen := listErase_length hnd_p hk hℓk
      exact Or.inl (by omega)
    · exact Or.inr ⟨ℓ', Finset.mem_erase.mpr ⟨hne, hℓ'⟩, h1⟩
  · simp only [hxp, ↓reduceIte]
    rcases hV.nonroot_children x hxn hx0 with h2 | ⟨ℓ', hℓ', h1⟩
    · exact Or.inl h2
    · have hne : ℓ' ≠ ℓ := fun h => hV.children_disj p hp x hxn (Ne.symm hxp) ℓ hℓp
        (by rw [h1, h]; simp)
      exact Or.inr ⟨ℓ', Finset.mem_erase.mpr ⟨hne, hℓ'⟩, h1⟩

end LeafOrderTree

end Papers.arxiv_2407_17814
