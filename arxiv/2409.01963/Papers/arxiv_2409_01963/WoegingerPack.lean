module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannaneh Akrami, Nidhi Rathi, "Achieving
   Maximin Share and EFX/EF1 Guarantees Simultaneously", arXiv:2409.01963,
   https://arxiv.org/abs/2409.01963. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01963.WoegingerDP
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Packing Realization for Woeginger's PTAS

This module realizes the configuration lists produced by `bestDPConfigs` in
`Papers.arxiv_2409_01963.WoegingerDP` into concrete bin assignments (`packForTarget`) by placing
large items via class queues and greedily filling bins with small items, proving feasibility and the
`(1 - 2 / K) T` approximation guarantee.

## Main definitions

* `Papers.arxiv_2409_01963.packForTarget`: threshold-guided packing routine for `n` bins.

## Main results

* `Papers.arxiv_2409_01963.packForTarget_feasible`: `packForTarget` returns a valid assignment.
* `Papers.arxiv_2409_01963.packForTarget_approx`: whenever a feasible packing achieves minimum
  load `≥ T`, `packForTarget K n T w` achieves minimum load `≥ (1 - 2 / K) T`.
-/

public section

namespace Papers.arxiv_2409_01963

section RealizeAndPack

/-- Build per-class queues of bin indices from the chosen configuration list `cs` (length `n`). -/
@[expose] def buildClassQueues (K : ℕ) (cs : List (List ℕ)) : List (List ℕ) :=
  (List.range (classCount K)).map fun c =>
    cs.zipIdx.flatMap fun p => List.replicate (p.1.getD c 0) p.2

/-- Replace element at index `idx` in a list. -/
@[expose] def listSet {α : Type} (l : List α) (idx : ℕ) (val : α) : List α :=
  l.zipIdx.map fun p => if p.2 == idx then val else p.1

/-- Pass 1: assign large items according to `queues`, surplus large items to bin `0`, leaving small
items as `none`. -/
@[expose] def assignLargeStep (K T : ℕ) (st : List (Option ℕ) × List (List ℕ)) (wg : ℕ) :
    List (Option ℕ) × List (List ℕ) :=
  match itemClass K T wg with
  | none => (none :: st.1, st.2)
  | some c =>
    match st.2.getD c [] with
    | [] => (some 0 :: st.1, st.2)
    | j :: rest => (some j :: st.1, listSet st.2 c rest)

/-- Pass 1 full assignment of large items from DP configurations. -/
@[expose] def assignLarge (K T : ℕ) (w : List ℕ) (cs : List (List ℕ)) : List (Option ℕ) :=
  (w.foldl (assignLargeStep K T) ([], buildClassQueues K cs)).1.reverse

/-- Load of bin `j` under a partial assignment `List (Option ℕ)`. -/
@[expose] def binLoadOpt (j : ℕ) (w : List ℕ) (pa : List (Option ℕ)) : ℕ :=
  (((w.zip pa).filter fun p => p.2 == some j).map Prod.fst).sum

/-- Pass 2: greedily assign each small item (`none`) to the first bin `j < n` whose current load
satisfies `K * load < (K - 2) * T` (or bin `0` if every bin already meets the threshold). -/
@[expose] def assignSmallStep (K T : ℕ) (st : List ℕ × List ℕ) (p : ℕ × Option ℕ) :
    List ℕ × List ℕ :=
  match p.2 with
  | some j => (j :: st.1, st.2)
  | none =>
    let j := match st.2.zipIdx.find? fun q => decide (K * q.1 < (K - 2) * T) with
      | some q => q.2
      | none => 0
    (j :: st.1, st.2.zipIdx.map fun q => if q.2 == j then q.1 + p.1 else q.1)

/-- Pack items `w` into `n` bins targeting threshold `T` with rounding parameter `K`. -/
@[expose] def packForTarget (K n T : ℕ) (w : List ℕ) : List ℕ :=
  if T == 0 then List.replicate w.length 0
  else
    match bestDPConfigs K n T w with
    | none => List.replicate w.length 0
    | some (_, cs) =>
      let la := assignLarge K T w cs
      let initLoads := (List.range n).map fun j => binLoadOpt j w la
      ((w.zip la).foldl (assignSmallStep K T) ([], initLoads)).1.reverse

theorem buildClassQueues_nil (K : ℕ) :
    buildClassQueues K [] = List.replicate (classCount K) [] := by
  unfold buildClassQueues; simp

theorem assignLargeStep_none (K T : ℕ) (acc : List (Option ℕ)) (qs : List (List ℕ)) (wg : ℕ)
    (h : itemClass K T wg = none) : assignLargeStep K T (acc, qs) wg = (none :: acc, qs) := by
  simp [assignLargeStep, h]

theorem assignLargeStep_some_nil (K T c : ℕ) (acc : List (Option ℕ)) (qs : List (List ℕ)) (wg : ℕ)
    (h : itemClass K T wg = some c) (hq : qs.getD c [] = []) :
    assignLargeStep K T (acc, qs) wg = (some 0 :: acc, qs) := by
  unfold assignLargeStep; rw [h]; dsimp only; rw [hq]

theorem assignLargeStep_some_cons (K T c j : ℕ) (rest : List ℕ) (acc : List (Option ℕ))
    (qs : List (List ℕ)) (wg : ℕ) (h : itemClass K T wg = some c) (hq : qs.getD c [] = j :: rest) :
    assignLargeStep K T (acc, qs) wg = (some j :: acc, listSet qs c rest) := by
  unfold assignLargeStep; rw [h]; dsimp only; rw [hq]

theorem assignLarge_eq_foldl (K T : ℕ) (w : List ℕ) (cs : List (List ℕ)) :
    assignLarge K T w cs = (w.foldl (assignLargeStep K T) ([], buildClassQueues K cs)).1.reverse :=
  rfl

theorem assignSmallStep_some (K T j : ℕ) (acc ls : List ℕ) (wg : ℕ) :
    assignSmallStep K T (acc, ls) (wg, some j) = (j :: acc, ls) := rfl

theorem assignSmallStep_none (K T : ℕ) (acc ls : List ℕ) (wg : ℕ) :
    assignSmallStep K T (acc, ls) (wg, none) =
      (let j := (ls.zipIdx.find? fun q => decide (K * q.1 < (K - 2) * T)).elim 0 Prod.snd
       (j :: acc, ls.zipIdx.map fun q => if q.2 == j then q.1 + wg else q.1)) := by
  unfold assignSmallStep
  cases ls.zipIdx.find? fun q => decide (K * q.1 < (K - 2) * T) <;> rfl

theorem packForTarget_zero_threshold (K n : ℕ) (w : List ℕ) :
    packForTarget K n 0 w = List.replicate w.length 0 := rfl

theorem packForTarget_none (K n T : ℕ) (w : List ℕ) (h : bestDPConfigs K n T w = none) :
    packForTarget K n T w = List.replicate w.length 0 := by
  unfold packForTarget; split_ifs <;> simp [h]

theorem packForTarget_some (K n T sc : ℕ) (w : List ℕ) (cs : List (List ℕ)) (hT : T ≠ 0)
    (h : bestDPConfigs K n T w = some (sc, cs)) :
    packForTarget K n T w =
      ((w.zip (assignLarge K T w cs)).foldl (assignSmallStep K T)
        ([], (List.range n).map fun j => binLoadOpt j w (assignLarge K T w cs))).1.reverse := by
  unfold packForTarget; simp [beq_false_of_ne hT, h]

private theorem listSet_length {α : Type} (l : List α) (idx : ℕ) (val : α) :
    (listSet l idx val).length = l.length := by
  simp [listSet]

private theorem listSet_getD {α : Type} (l : List α) (idx i : ℕ) (val d : α) (hi : i < l.length) :
    (listSet l idx val).getD i d = if i = idx then val else l.getD i d := by
  have hi' : i < (listSet l idx val).length := by rwa [listSet_length]
  rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hi]
  simp only [listSet, List.getElem_map, List.getElem_zipIdx, Nat.zero_add, beq_iff_eq]

private theorem assignLargeStep_prefix (K T : ℕ) (l : List ℕ)
    (a : List (Option ℕ)) (q : List (List ℕ)) :
    a.reverse <+: (l.foldl (assignLargeStep K T) (a, q)).1.reverse := by
  induction l generalizing a q with
  | nil => exact List.prefix_rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hcons : ∃ o q', assignLargeStep K T (a, q) x = (o :: a, q') := by
      unfold assignLargeStep
      cases hcls : itemClass K T x with
      | none => exact ⟨none, q, by simp⟩
      | some c =>
        cases hq : q.getD c [] with
        | nil => exact ⟨some 0, q, by dsimp only; rw [hq]⟩
        | cons j rest => exact ⟨some j, listSet q c rest, by dsimp only; rw [hq]⟩
    obtain ⟨o, q', hEq⟩ := hcons
    rw [hEq]
    exact (by simp : a.reverse <+: (o :: a).reverse).trans (ih (o :: a) q')

private theorem assignLargeStep_drop_cons (K T : ℕ) (o : Option ℕ) (ws : List ℕ)
    (acc : List (Option ℕ)) (qs : List (List ℕ)) :
    (ws.foldl (assignLargeStep K T) (o :: acc, qs)).1.reverse.drop acc.length =
      o :: (ws.foldl (assignLargeStep K T) (o :: acc, qs)).1.reverse.drop (acc.length + 1) := by
  obtain ⟨tail, htail⟩ := assignLargeStep_prefix K T ws (o :: acc) qs
  have hrev : (ws.foldl (assignLargeStep K T) (o :: acc, qs)).1.reverse =
      acc.reverse ++ o :: tail := by
    simpa [List.reverse_cons, List.append_assoc] using htail.symm
  have h1 : (acc.reverse ++ o :: tail).drop acc.length = o :: tail := by
    rw [← List.length_reverse (as := acc), List.drop_left]
  have h2 : (acc.reverse ++ o :: tail).drop (acc.length + 1) = tail := by
    have heq : acc.reverse ++ o :: tail = (acc.reverse ++ [o]) ++ tail := by simp
    have hlen : acc.length + 1 = (acc.reverse ++ [o]).length := by simp
    rw [heq, hlen, List.drop_left]
  rw [hrev, h1, h2]

private theorem assignLargeStep_inv {K T n : ℕ} (hn : 0 < n)
    (w : List ℕ) (acc : List (Option ℕ)) (qs : List (List ℕ))
    (hqlen : qs.length = classCount K) (hqbound : ∀ q ∈ qs, ∀ b ∈ q, b < n) :
    let res := w.foldl (assignLargeStep K T) (acc, qs)
    res.1.length = acc.length + w.length ∧
      (∀ o ∈ res.1, ∀ b, o = some b → (∃ o' ∈ acc, o' = some b) ∨ b < n) ∧
      (∀ c < classCount K,
        (res.2.getD c []).length =
          (qs.getD c []).length - (w.countP fun wg => itemClass K T wg == some c) ∧
        (∀ j, ((qs.getD c []).take (w.countP fun wg => itemClass K T wg == some c)).count j ≤
          (w.zip (res.1.reverse.drop acc.length)).countP
            (fun p => itemClass K T p.1 == some c && p.2 == some j))) ∧
      (∀ p ∈ w.zip (res.1.reverse.drop acc.length),
        p.2 = none ↔ itemClass K T p.1 = none) := by
  induction w generalizing acc qs with
  | nil =>
    exact ⟨by simp, fun o ho b hb => Or.inl ⟨o, ho, hb⟩, fun c _ => by simp,
      fun _ h => by cases h⟩
  | cons wg ws ih =>
    simp only [List.foldl_cons]
    cases hcls : itemClass K T wg with
    | none =>
      have hstep : assignLargeStep K T (acc, qs) wg = (none :: acc, qs) := by
        simp [assignLargeStep, hcls]
      rw [hstep]
      obtain ⟨h1, h2, h3, h4⟩ := ih (none :: acc) qs hqlen hqbound
      have hdrop := assignLargeStep_drop_cons K T none ws acc qs
      refine ⟨by simp [List.length_cons] at h1 ⊢; omega, ?_, fun c hc => ?_, fun p hp => ?_⟩
      · intro o ho b hb
        rcases h2 o ho b hb with ⟨o', ho', hb'⟩ | hlt
        · rcases List.mem_cons.1 ho' with rfl | ho''
          · simp at hb'
          · exact Or.inl ⟨o', ho'', hb'⟩
        · exact Or.inr hlt
      · obtain ⟨hlen_c, hcnt_c⟩ := h3 c hc
        have hcnt_eq : ((wg :: ws).countP fun x => itemClass K T x == some c) =
            ws.countP fun x => itemClass K T x == some c := by simp [hcls]
        refine ⟨by rw [hcnt_eq]; exact hlen_c, fun j => ?_⟩
        rw [hdrop, List.zip_cons_cons, hcnt_eq, List.countP_cons]
        have hfalse : (itemClass K T wg == some c && (none : Option ℕ) == some j) = false := by
          simp [hcls]
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact hcnt_c j
      · rw [hdrop, List.zip_cons_cons, List.mem_cons] at hp
        rcases hp with rfl | htail
        · simp [hcls]
        · exact h4 p htail
    | some c₀ =>
      have hc₀_lt : c₀ < classCount K := itemClass_lt hcls
      cases hq0 : qs.getD c₀ [] with
      | nil =>
        have hstep : assignLargeStep K T (acc, qs) wg = (some 0 :: acc, qs) := by
          unfold assignLargeStep; rw [hcls]; dsimp only; rw [hq0]
        rw [hstep]
        obtain ⟨h1, h2, h3, h4⟩ := ih (some 0 :: acc) qs hqlen hqbound
        have hdrop := assignLargeStep_drop_cons K T (some 0) ws acc qs
        refine ⟨by simp [List.length_cons] at h1 ⊢; omega, ?_, fun c hc => ?_, fun p hp => ?_⟩
        · intro o ho b hb
          rcases h2 o ho b hb with ⟨o', ho', hb'⟩ | hlt
          · rcases List.mem_cons.1 ho' with rfl | ho''
            · injection hb' with hb0; subst hb0; exact Or.inr hn
            · exact Or.inl ⟨o', ho'', hb'⟩
          · exact Or.inr hlt
        · obtain ⟨hlen_c, hcnt_c⟩ := h3 c hc
          by_cases hcc : c = c₀
          · subst hcc
            rw [hq0] at hlen_c ⊢
            refine ⟨?_, fun j => by simp⟩
            simpa only [List.length_nil, Nat.zero_sub] using hlen_c
          · have hcnt_eq : ((wg :: ws).countP fun x => itemClass K T x == some c) =
                ws.countP fun x => itemClass K T x == some c := by
              simp [hcls, beq_false_of_ne (Ne.symm hcc)]
            refine ⟨by rw [hcnt_eq]; exact hlen_c, fun j => ?_⟩
            rw [hdrop, List.zip_cons_cons, hcnt_eq, List.countP_cons]
            have hfalse :
                (itemClass K T wg == some c && (some 0 : Option ℕ) == some j) = false := by
              simp [hcls, beq_false_of_ne (Ne.symm hcc)]
            simp only [hfalse, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            exact hcnt_c j
        · rw [hdrop, List.zip_cons_cons, List.mem_cons] at hp
          rcases hp with rfl | htail
          · simp [hcls]
          · exact h4 p htail
      | cons j₀ rest =>
        have hj₀_lt : j₀ < n := by
          have hmem_q : qs.getD c₀ [] ∈ qs := by
            rw [List.getD_eq_getElem _ _ (hqlen.symm ▸ hc₀_lt)]
            exact List.getElem_mem _
          exact hqbound (qs.getD c₀ []) hmem_q j₀ (hq0.symm ▸ List.mem_cons_self ..)
        let qs' := listSet qs c₀ rest
        have hqs'_len : qs'.length = classCount K := (listSet_length qs c₀ rest).trans hqlen
        have hqs'_bound : ∀ q ∈ qs', ∀ b ∈ q, b < n := by
          intro q hq b hb
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
          split_ifs at hb
          · have hmem_q : qs.getD c₀ [] ∈ qs := by
              rw [List.getD_eq_getElem _ _ (hqlen.symm ▸ hc₀_lt)]
              exact List.getElem_mem _
            exact hqbound _ hmem_q b (hq0.symm ▸ List.mem_cons_of_mem _ hb)
          · have hp1 : p.1 ∈ qs := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hp)
            exact hqbound p.1 hp1 b hb
        have hstep : assignLargeStep K T (acc, qs) wg = (some j₀ :: acc, qs') := by
          unfold assignLargeStep; rw [hcls]; dsimp only; rw [hq0]
        rw [hstep]
        obtain ⟨h1, h2, h3, h4⟩ := ih (some j₀ :: acc) qs' hqs'_len hqs'_bound
        have hdrop := assignLargeStep_drop_cons K T (some j₀) ws acc qs'
        refine ⟨by simp [List.length_cons] at h1 ⊢; omega, ?_, fun c hc => ?_, fun p hp => ?_⟩
        · intro o ho b hb
          rcases h2 o ho b hb with ⟨o', ho', hb'⟩ | hlt
          · rcases List.mem_cons.1 ho' with rfl | ho''
            · injection hb' with hbj; subst hbj; exact Or.inr hj₀_lt
            · exact Or.inl ⟨o', ho'', hb'⟩
          · exact Or.inr hlt
        · obtain ⟨hlen_c, hcnt_c⟩ := h3 c hc
          have hq'_get : qs'.getD c [] = if c = c₀ then rest else qs.getD c [] :=
            listSet_getD qs c₀ c rest [] (hqlen.symm ▸ hc)
          by_cases hcc : c = c₀
          · subst hcc
            rw [hq'_get, ite_eq_left rfl] at hlen_c hcnt_c
            have hcnt_eq : ((wg :: ws).countP fun x => itemClass K T x == some c) =
                (ws.countP fun x => itemClass K T x == some c) + 1 := by simp [hcls]
            refine ⟨by rw [hcnt_eq, hq0]; simp at hlen_c ⊢; omega, fun j => ?_⟩
            rw [hdrop, List.zip_cons_cons, hcnt_eq, List.countP_cons, hq0, List.take_succ_cons,
              List.count_cons]
            have hcond : (itemClass K T wg == some c && (some j₀ : Option ℕ) == some j) =
                (j₀ == j) := by simp [hcls]
            rw [hcond]
            have := hcnt_c j
            cases hjj : (j₀ == j) <;> simp_all
          · rw [hq'_get, ite_eq_right hcc] at hlen_c hcnt_c
            have hcnt_eq : ((wg :: ws).countP fun x => itemClass K T x == some c) =
                ws.countP fun x => itemClass K T x == some c := by
              simp [hcls, beq_false_of_ne (Ne.symm hcc)]
            refine ⟨by rw [hcnt_eq]; exact hlen_c, fun j => ?_⟩
            rw [hdrop, List.zip_cons_cons, hcnt_eq, List.countP_cons]
            have hfalse :
                (itemClass K T wg == some c && (some j₀ : Option ℕ) == some j) = false := by
              simp [hcls, beq_false_of_ne (Ne.symm hcc)]
            simp only [hfalse, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            exact hcnt_c j
        · rw [hdrop, List.zip_cons_cons, List.mem_cons] at hp
          rcases hp with rfl | htail
          · simp [hcls]
          · exact h4 p htail

private theorem count_buildClassQueues {K : ℕ} (cs : List (List ℕ)) {c : ℕ} (hc : c < classCount K)
    {j : ℕ} (hj : j < cs.length) :
    ((buildClassQueues K cs).getD c []).count j = (cs.getD j []).getD c 0 := by
  have hlen : (buildClassQueues K cs).length = classCount K := by simp [buildClassQueues]
  rw [List.getD_eq_getElem _ _ (hlen.symm ▸ hc)]
  simp only [buildClassQueues, List.getElem_map, List.getElem_range]
  have hgen : ∀ (l : List (List ℕ × ℕ)), (l.map Prod.snd).Nodup →
      (l.flatMap fun p => List.replicate (p.1.getD c 0) p.2).count j =
        match l.find? fun p => p.2 == j with
        | none => 0
        | some p => p.1.getD c 0 := by
    intro l hnd
    induction l with
    | nil => simp
    | cons p l ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      simp only [List.flatMap_cons, List.count_append, List.count_replicate, List.find?_cons]
      by_cases hpj : p.2 = j
      · subst hpj
        have hnot : (l.find? fun q => q.2 == p.2) = none := by
          rw [List.find?_eq_none]
          intro q hq hEq
          exact hnd.1 (List.mem_map.2 ⟨q, hq, beq_iff_eq.1 hEq⟩)
        rw [ih hnd.2, hnot]
        simp
      · have hne : (p.2 == j) = false := beq_false_of_ne hpj
        rw [hne, ih hnd.2]
        simp
  have hnd : (cs.zipIdx.map Prod.snd).Nodup := by
    have hmap : cs.zipIdx.map Prod.snd = List.range cs.length := by
      apply List.ext_getElem (by simp)
      intro i hi _
      simp
    rw [hmap]; exact List.nodup_range
  rw [hgen cs.zipIdx hnd]
  have hfind : (cs.zipIdx.find? fun p => p.2 == j) = some (cs[j], j) := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simp, j, by simp [hj], by simp, fun k hk => ?_⟩
    have : k ≠ j := by omega
    simp [this]
  rw [hfind, List.getD_eq_getElem _ _ hj]

private theorem length_buildClassQueues_entry {K : ℕ} (cs : List (List ℕ))
    (hclen : ∀ cfg ∈ cs, cfg.length = classCount K) {c : ℕ} (hc : c < classCount K) :
    ((buildClassQueues K cs).getD c []).length = (vecSum (classCount K) cs).getD c 0 := by
  have hlen : (buildClassQueues K cs).length = classCount K := by simp [buildClassQueues]
  rw [List.getD_eq_getElem _ _ (hlen.symm ▸ hc), getD_vecSum (classCount K) cs hclen hc]
  simp only [buildClassQueues, List.getElem_map, List.getElem_range, List.length_flatMap,
    List.length_replicate]
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi _
  simp

private theorem large_load_ge_cfgScore {K n T : ℕ} (hn : 0 < n)
    {w : List ℕ} {cs : List (List ℕ)} (hcs_len : cs.length = n)
    (hcs_mem : ∀ c ∈ cs, c ∈ allConfigs K)
    (hle : ∀ c < classCount K, (vecSum (classCount K) cs).getD c 0 ≤ (targetVec K T w).getD c 0)
    {j : ℕ} (hj : j < n) :
    cfgScore K (cs.getD j []) * T ≤ K * K * binLoadOpt j w (assignLarge K T w cs) := by
  have hclen : ∀ cfg ∈ cs, cfg.length = classCount K := fun cfg hcfg =>
    ((mem_boundedVectors_iff (classCount K) K cfg).1 (hcs_mem cfg hcfg)).1
  have hqlen : (buildClassQueues K cs).length = classCount K := by simp [buildClassQueues]
  have hqbound : ∀ q ∈ buildClassQueues K cs, ∀ b ∈ q, b < n := by
    intro q hq b hb
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 hq
    obtain ⟨p, hp, hrep⟩ := List.mem_flatMap.1 hb
    have hbEq := (List.mem_replicate.1 hrep).2
    have hp2 : p.2 < cs.length :=
      (List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hp)).1
    omega
  obtain ⟨_, _, hclasses, _⟩ := assignLargeStep_inv (K := K) (T := T) hn w []
    (buildClassQueues K cs) hqlen hqbound
  set la := assignLarge K T w cs
  have hla_drop :
      (w.foldl (assignLargeStep K T) ([], buildClassQueues K cs)).1.reverse.drop
        ([] : List (Option ℕ)).length = la := by simp [la, assignLarge]
  have hclass_sum : ∀ l : List (ℕ × Option ℕ),
      ((List.range (classCount K)).map fun c =>
        (l.countP fun p => itemClass K T p.1 == some c && p.2 == some j) * ((K + c) * T)).sum ≤
      K * K * ((l.filter fun p => p.2 == some j).map Prod.fst).sum := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih =>
      simp only [List.countP_cons, List.filter_cons]
      have hadd : ((List.range (classCount K)).map fun c =>
          ((l.countP fun q => itemClass K T q.1 == some c && q.2 == some j) +
            if itemClass K T p.1 == some c && p.2 == some j then 1 else 0) * ((K + c) * T)).sum =
          ((List.range (classCount K)).map fun c =>
            (l.countP fun q => itemClass K T q.1 == some c && q.2 == some j) * ((K + c) * T)).sum +
          ((List.range (classCount K)).map fun c =>
            (if itemClass K T p.1 == some c && p.2 == some j then 1 else 0) *
              ((K + c) * T)).sum := by
        have hgen : ∀ (xs : List ℕ) (f g : ℕ → ℕ),
            (xs.map fun c => f c + g c).sum = (xs.map f).sum + (xs.map g).sum := by
          intro xs f g; induction xs with
          | nil => simp
          | cons x xs ixs => simp [Nat.add_assoc, Nat.add_left_comm, ixs]
        rw [← hgen (List.range (classCount K))]
        congr 1; apply List.map_congr_left; intro c _; exact Nat.add_mul ..
      rw [hadd]
      by_cases hpj : p.2 == some j
      · rw [hpj, ite_eq_left rfl, List.map_cons, List.sum_cons, Nat.mul_add]
        have hhead : ((List.range (classCount K)).map fun c =>
            (if itemClass K T p.1 == some c && (p.2 == some j) then 1 else 0) *
              ((K + c) * T)).sum ≤ K * K * p.1 := by
          cases hcls : itemClass K T p.1 with
          | none => simp
          | some c₀ =>
            have hbd := itemClass_bounds hcls
            have hsum_single : ∀ (xs : List ℕ), xs.Nodup →
                (xs.map fun c => (if (some c₀ : Option ℕ) == some c && true then 1 else 0) *
                  ((K + c) * T)).sum ≤ (K + c₀) * T := by
              intro xs hnd
              induction xs with
              | nil => simp
              | cons x xs ixs =>
                simp only [List.nodup_cons] at hnd
                simp only [List.map_cons, List.sum_cons]
                by_cases hxc : c₀ = x
                · subst hxc
                  have hrest0 : (xs.map fun c =>
                      (if (some c₀ : Option ℕ) == some c && true then 1 else 0) *
                        ((K + c) * T)).sum = 0 := by
                    rw [List.sum_eq_zero_iff]
                    intro y hy
                    obtain ⟨c, hcxs, rfl⟩ := List.mem_map.1 hy
                    have hne : c₀ ≠ c := fun h => hnd.1 (h ▸ hcxs)
                    simp [beq_false_of_ne hne]
                  rw [hrest0]
                  simp
                · have hne : ((some c₀ : Option ℕ) == some x && true) = false := by
                    simp [beq_false_of_ne hxc]
                  rw [hne]
                  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add]
                  exact ixs hnd.2
            have h1 := hsum_single (List.range (classCount K)) List.nodup_range
            have h2 : (K + c₀) * T ≤ K * K * p.1 := by
              have hmin := Nat.min_le_left p.1 T
              nlinarith [hbd.2.1]
            simpa [hpj] using h1.trans h2
        rw [hpj] at hhead
        omega
      · have hpf : (p.2 == some j) = false := Bool.eq_false_iff.2 hpj
        simp only [hpf, Bool.false_eq_true, ↓reduceIte]
        have hzero : ((List.range (classCount K)).map fun c =>
            (if itemClass K T p.1 == some c && false then 1 else 0) * ((K + c) * T)).sum = 0 := by
          simp
        rw [hzero, Nat.add_zero]
        exact ih
  have hraw : cfgRawScore K (cs.getD j []) * T ≤
      ((List.range (classCount K)).map fun c =>
        ((w.zip la).countP fun p => itemClass K T p.1 == some c && p.2 == some j) *
          ((K + c) * T)).sum := by
    have hcfg_j : cs.getD j [] ∈ allConfigs K := by
      rw [List.getD_eq_getElem _ _ (hcs_len.symm ▸ hj)]
      exact hcs_mem _ (List.getElem_mem _)
    have hlen_j : (cs.getD j []).length = classCount K :=
      ((mem_boundedVectors_iff (classCount K) K _).1 hcfg_j).1
    have hraw_eq : cfgRawScore K (cs.getD j []) * T =
        ((List.range (classCount K)).map fun c =>
          (cs.getD j []).getD c 0 * ((K + c) * T)).sum := by
      rw [cfgRawScore_eq_sum_range, hlen_j]
      have hmul_sum : ∀ l : List ℕ, l.sum * T = (l.map (· * T)).sum := by
        intro l; induction l with
        | nil => simp
        | cons a l ihl => simp [Nat.add_mul, ihl]
      rw [hmul_sum, List.map_map]
      congr 1
      apply List.map_congr_left
      intro c _
      exact Nat.mul_assoc _ _ _
    rw [hraw_eq]
    have hsum_le : ∀ (xs : List ℕ) (f g : ℕ → ℕ), (∀ c ∈ xs, f c ≤ g c) →
        (xs.map f).sum ≤ (xs.map g).sum := by
      intro xs f g hfg
      induction xs with
      | nil => simp
      | cons x xs ixs =>
        simp only [List.map_cons, List.sum_cons]
        have := hfg x (List.mem_cons_self ..)
        have := ixs fun y hy => hfg y (List.mem_cons_of_mem _ hy)
        omega
    refine hsum_le (List.range (classCount K)) _ _ fun c hc => ?_
    have hclt : c < classCount K := List.mem_range.1 hc
    have hcnt := (hclasses c hclt).2 j
    rw [hla_drop] at hcnt
    have hq_len_le : ((buildClassQueues K cs).getD c []).length ≤
        w.countP (fun wg => itemClass K T wg == some c) := by
      rw [length_buildClassQueues_entry cs hclen hclt]
      have hle_c := hle c hclt
      have ht_eq := targetVec_getD K T w hclt
      omega
    rw [List.take_of_length_le hq_len_le,
      count_buildClassQueues cs hclt (hcs_len.symm ▸ hj)] at hcnt
    exact Nat.mul_le_mul_right ((K + c) * T) hcnt
  have h1 : cfgScore K (cs.getD j []) * T ≤ cfgRawScore K (cs.getD j []) * T :=
    Nat.mul_le_mul_right T (Nat.min_le_right _ _)
  exact h1.trans (hraw.trans (hclass_sum (w.zip la)))

private theorem assignSmallStep_prefix (K T : ℕ) (l : List (ℕ × Option ℕ))
    (a ls : List ℕ) : a.reverse <+: (l.foldl (assignSmallStep K T) (a, ls)).1.reverse := by
  induction l generalizing a ls with
  | nil => exact List.prefix_rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hcons : ∃ j ls', assignSmallStep K T (a, ls) x = (j :: a, ls') := by
      unfold assignSmallStep
      cases x.2 <;> exact ⟨_, _, rfl⟩
    obtain ⟨j, ls', hEq⟩ := hcons
    rw [hEq]
    exact (by simp : a.reverse <+: (j :: a).reverse).trans (ih (j :: a) ls')

private theorem assignSmallStep_drop_cons (K T j : ℕ) (rest : List (ℕ × Option ℕ))
    (acc ls : List ℕ) :
    (rest.foldl (assignSmallStep K T) (j :: acc, ls)).1.reverse.drop acc.length =
      j :: (rest.foldl (assignSmallStep K T) (j :: acc, ls)).1.reverse.drop (acc.length + 1) := by
  obtain ⟨tail, htail⟩ := assignSmallStep_prefix K T rest (j :: acc) ls
  have hrev : (rest.foldl (assignSmallStep K T) (j :: acc, ls)).1.reverse =
      acc.reverse ++ j :: tail := by
    simpa [List.reverse_cons, List.append_assoc] using htail.symm
  have h1 : (acc.reverse ++ j :: tail).drop acc.length = j :: tail := by
    rw [← List.length_reverse (as := acc), List.drop_left]
  have h2 : (acc.reverse ++ j :: tail).drop (acc.length + 1) = tail := by
    have heq : acc.reverse ++ j :: tail = (acc.reverse ++ [j]) ++ tail := by simp
    have hlen : acc.length + 1 = (acc.reverse ++ [j]).length := by simp
    rw [heq, hlen, List.drop_left]
  rw [hrev, h1, h2]

/-- Updating one entry in a list increases its sum by the added amount. -/
theorem sum_zipIdx_add (l : List ℕ) (j a : ℕ) (hj : j < l.length) :
    (l.zipIdx.map fun q => if q.2 == j then q.1 + a else q.1).sum = l.sum + a := by
  have hgen : ∀ (xs : List ℕ) (k : ℕ), k ≤ j → j < k + xs.length →
      ((xs.zipIdx k).map fun q => if q.2 == j then q.1 + a else q.1).sum = xs.sum + a := by
    intro xs
    induction xs with
    | nil => intro k _ hlt; simp at hlt; omega
    | cons x xs ih =>
      intro k hle hlt
      simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, List.length_cons] at hlt ⊢
      by_cases hkj : k = j
      · subst hkj
        have hrest : ((xs.zipIdx (k + 1)).map fun q => if q.2 == k then q.1 + a else q.1).sum =
            xs.sum := by
          have hmap :
              ((xs.zipIdx (k + 1)).map fun q => if q.2 == k then q.1 + a else q.1) = xs := by
            apply List.ext_getElem (by simp)
            intro i hi _
            simp only [List.length_map, List.length_zipIdx] at hi
            simp only [List.getElem_map, List.getElem_zipIdx]
            have hne : (k + 1 + i == k) = false := beq_false_of_ne (by omega)
            simp [hne]
          rw [hmap]
        rw [hrest]; simp; omega
      · have hne : (k == j) = false := beq_false_of_ne hkj
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        rw [ih (k + 1) (by omega) (by omega)]
        omega
  exact hgen l 0 (Nat.zero_le j) (by simpa using hj)

private theorem assignSmallStep_inv {K T n : ℕ} (hn : 0 < n) (items : List (ℕ × Option ℕ))
    (acc loads : List ℕ) (hllen : loads.length = n) (hbound_acc : ∀ b ∈ acc, b < n)
    (hbound_opt : ∀ p ∈ items, ∀ j, p.2 = some j → j < n)
    (hsmall_le : ∀ p ∈ items, p.2 = none → K * p.1 < T) :
    let res := items.foldl (assignSmallStep K T) (acc, loads)
    res.1.length = acc.length + items.length ∧
      res.2.length = n ∧
      (∀ b ∈ res.1, b < n) ∧
      (∀ j < n, binLoad j (items.map Prod.fst) (res.1.reverse.drop acc.length) + loads.getD j 0 =
        res.2.getD j 0 + ((items.filter fun p => p.2 == some j).map Prod.fst).sum) ∧
      res.2.sum = loads.sum + ((items.filter fun p => p.2 == none).map Prod.fst).sum ∧
      (∀ j < n, loads.getD j 0 ≤ res.2.getD j 0) ∧
      ((∃ j₀ < n, K * res.2.getD j₀ 0 < (K - 2) * T) →
        ∀ j < n, loads.getD j 0 < res.2.getD j 0 → K * res.2.getD j 0 < (K - 1) * T) := by
  induction items generalizing acc loads with
  | nil =>
    exact ⟨by simp, hllen, hbound_acc, fun j _ => by simp [binLoad_nil], by simp,
      fun j _ => le_rfl, fun _ j _ hlt => absurd hlt (lt_irrefl _)⟩
  | cons item rest ih =>
    simp only [List.foldl_cons]
    cases hopt : item.2 with
    | some j₁ =>
      have hj₁ : j₁ < n := hbound_opt item (List.mem_cons_self ..) j₁ hopt
      have hstep : assignSmallStep K T (acc, loads) item = (j₁ :: acc, loads) := by
        simp [assignSmallStep, hopt]
      rw [hstep]
      have hacc' : ∀ b ∈ j₁ :: acc, b < n := fun b hb => by
        rcases List.mem_cons.1 hb with rfl | hm
        · exact hj₁
        · exact hbound_acc b hm
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih (j₁ :: acc) loads hllen hacc'
        (fun p hp => hbound_opt p (List.mem_cons_of_mem _ hp))
        (fun p hp => hsmall_le p (List.mem_cons_of_mem _ hp))
      have hdrop := assignSmallStep_drop_cons K T j₁ rest acc loads
      refine ⟨by simp [List.length_cons] at h1 ⊢; omega, h2, h3, fun j hj => ?_, ?_, h6, h7⟩
      · rw [hdrop, List.map_cons, binLoad_cons, List.filter_cons]
        have h4j := h4 j hj
        by_cases hjj : j₁ = j
        · subst hjj; simp [hopt] at h4j ⊢; omega
        · have hne : (j₁ == j) = false := beq_false_of_ne hjj
          have hne' : (item.2 == some j) = false := by simp [hopt, hne]
          simp [hne, hne'] at h4j ⊢; omega
      · rw [List.filter_cons]
        have hne : (item.2 == none) = false := by simp [hopt]
        simpa [hne] using h5
    | none =>
      have hsm : K * item.1 < T := hsmall_le item (List.mem_cons_self ..) hopt
      let found := loads.zipIdx.find? fun q => decide (K * q.1 < (K - 2) * T)
      let j₁ := match found with | some q => q.2 | none => 0
      let loads' := loads.zipIdx.map fun q => if q.2 == j₁ then q.1 + item.1 else q.1
      have hj₁ : j₁ < n := by
        cases hf : found with
        | none => simpa [j₁, hf] using hn
        | some q =>
          have hqmem := List.mem_of_find?_eq_some hf
          have hqlt : q.2 < loads.length :=
            (List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hqmem)).1
          simpa [j₁, hf, hllen] using hqlt
      have hloads'_len : loads'.length = n := by simp [loads', hllen]
      have hloads'_get : ∀ j < n,
          loads'.getD j 0 = loads.getD j 0 + if j = j₁ then item.1 else 0 := by
        intro j hj
        rw [List.getD_eq_getElem _ _ (hloads'_len.symm ▸ hj),
          List.getD_eq_getElem _ _ (hllen.symm ▸ hj)]
        simp only [loads', List.getElem_map, List.getElem_zipIdx, Nat.zero_add, beq_iff_eq]
        split_ifs <;> omega
      have hloads'_sum : loads'.sum = loads.sum + item.1 :=
        sum_zipIdx_add loads j₁ item.1 (hllen.symm ▸ hj₁)
      have hstep : assignSmallStep K T (acc, loads) item = (j₁ :: acc, loads') := by
        simp [assignSmallStep, hopt, found, j₁, loads']
      rw [hstep]
      have hacc' : ∀ b ∈ j₁ :: acc, b < n := fun b hb => by
        rcases List.mem_cons.1 hb with rfl | hm
        · exact hj₁
        · exact hbound_acc b hm
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih (j₁ :: acc) loads' hloads'_len hacc'
        (fun p hp => hbound_opt p (List.mem_cons_of_mem _ hp))
        (fun p hp => hsmall_le p (List.mem_cons_of_mem _ hp))
      have hdrop := assignSmallStep_drop_cons K T j₁ rest acc loads'
      refine ⟨by simp [List.length_cons] at h1 ⊢; omega, h2, h3, fun j hj => ?_, ?_,
        fun j hj => ?_, fun hex j hj hlt => ?_⟩
      · rw [hdrop, List.map_cons, binLoad_cons, List.filter_cons]
        have h4j := h4 j hj
        rw [hloads'_get j hj] at h4j
        have hne' : (item.2 == some j) = false := by simp [hopt]
        simp only [hne', Bool.false_eq_true, ↓reduceIte]
        by_cases hjj : j = j₁
        · rw [hjj] at h4j ⊢; simp at h4j ⊢; omega
        · have hne : (j₁ == j) = false := beq_false_of_ne (Ne.symm hjj)
          simp [hjj, hne] at h4j ⊢; omega
      · rw [List.filter_cons]
        simp only [hopt, beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
        rw [h5, hloads'_sum]; omega
      · have h6j := h6 j hj; rw [hloads'_get j hj] at h6j; omega
      · by_cases hlt' : loads'.getD j 0 <
            (rest.foldl (assignSmallStep K T) (j₁ :: acc, loads')).2.getD j 0
        · exact h7 hex j hj hlt'
        · have heq_res : (rest.foldl (assignSmallStep K T) (j₁ :: acc, loads')).2.getD j 0 =
              loads'.getD j 0 := le_antisymm (by omega) (h6 j hj)
          have hjj : j = j₁ := by
            by_contra hne
            have := hloads'_get j hj
            rw [ite_eq_right hne, Nat.add_zero] at this
            omega
          obtain ⟨j₀, hj₀lt, hj₀small⟩ := hex
          have hj₀_before : K * loads.getD j₀ 0 < (K - 2) * T := by
            have hle0 : loads.getD j₀ 0 ≤
                (rest.foldl (assignSmallStep K T) (j₁ :: acc, loads')).2.getD j₀ 0 := by
              have h60 := h6 j₀ hj₀lt; rw [hloads'_get j₀ hj₀lt] at h60; omega
            have hmul0 := Nat.mul_le_mul_left K hle0
            omega
          cases hf : found with
          | none =>
            exfalso
            have hnone := List.find?_eq_none.1 hf (loads[j₀]'(hllen.symm ▸ hj₀lt), j₀)
              (List.mem_zipIdx_iff_getElem?.2 (by simp [hllen, hj₀lt]))
            rw [List.getD_eq_getElem _ _ (hllen.symm ▸ hj₀lt)] at hj₀_before
            simp [hj₀_before] at hnone
          | some q =>
            have hqpred := List.find?_some hf
            have hqmem := List.mem_of_find?_eq_some hf
            have hqeq : q.2 = j := by
              have : j₁ = q.2 := by simp [j₁, hf]
              omega
            have hqval : loads.getD j 0 = q.1 := by
              have hqget : loads[q.2]? = some q.1 := List.mem_zipIdx_iff_getElem?.1 hqmem
              have hqlt : q.2 < loads.length := (List.getElem?_eq_some_iff.1 hqget).1
              rw [hqeq] at hqlt hqget
              rw [List.getD_eq_getElem _ _ hqlt]
              rw [List.getElem?_eq_getElem hqlt, Option.some.injEq] at hqget
              exact hqget
            rw [decide_eq_true_eq, ← hqval] at hqpred
            rw [heq_res, hloads'_get j hj, ite_eq_left hjj, Nat.mul_add]
            have hK2 : K - 2 + 1 = K - 1 := by
              by_contra hk2
              have : K - 2 = 0 := by omega
              rw [this, Nat.zero_mul] at hqpred
              omega
            calc
              K * loads.getD j 0 + K * item.1 < (K - 2) * T + T := Nat.add_lt_add hqpred hsm
              _ = (K - 2 + 1) * T := by ring
              _ = (K - 1) * T := by rw [hK2]

/-- Feasibility of `packForTarget`: every item is assigned to a bin `< n`. -/
theorem packForTarget_feasible {K n T : ℕ} (hK : 4 ≤ K) (hn : 0 < n) (w : List ℕ) :
    let s := packForTarget K n T w
    s.length = w.length ∧ ∀ b ∈ s, b < n := by
  unfold packForTarget
  by_cases hT0 : T = 0
  · simp only [hT0, beq_self_eq_true, ↓reduceIte]
    exact ⟨List.length_replicate, fun b hb => by rw [(List.mem_replicate.1 hb).2]; exact hn⟩
  · have hTne : (T == 0) = false := beq_false_of_ne hT0
    simp only [hTne, Bool.false_eq_true, ↓reduceIte]
    cases hbest : bestDPConfigs K n T w with
    | none =>
      exact ⟨List.length_replicate, fun b hb => by rw [(List.mem_replicate.1 hb).2]; exact hn⟩
    | some p =>
      rcases p with ⟨sc, cs⟩
      dsimp only
      obtain ⟨hcs_len, _, _, _⟩ := bestDPConfigs_sound hbest
      have hqlen : (buildClassQueues K cs).length = classCount K := by simp [buildClassQueues]
      have hqbound : ∀ q ∈ buildClassQueues K cs, ∀ b ∈ q, b < n := by
        intro q hq b hb
        obtain ⟨c, _, rfl⟩ := List.mem_map.1 hq
        obtain ⟨r, hr, hrep⟩ := List.mem_flatMap.1 hb
        have hbEq := (List.mem_replicate.1 hrep).2
        have hr2 : r.2 < cs.length :=
          (List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hr)).1
        omega
      obtain ⟨hla_len, hla_bound, _, hla_none⟩ :=
        assignLargeStep_inv (K := K) (T := T) hn w [] (buildClassQueues K cs) hqlen hqbound
      set la := assignLarge K T w cs
      have hla_len' : la.length = w.length := by simpa [la, assignLarge] using hla_len
      have hziplen : (w.zip la).length = w.length := by simp [hla_len']
      have hinit_len : ((List.range n).map fun j => binLoadOpt j w la).length = n := by simp
      obtain ⟨hs_len, _, hs_bound, _, _, _, _⟩ := assignSmallStep_inv (K := K) (T := T) hn
        (w.zip la) [] ((List.range n).map fun j => binLoadOpt j w la) hinit_len
        (fun _ h => by cases h)
        (fun q hq j hqj => by
          have hmem : q.2 ∈ la := (List.of_mem_zip hq).2
          have hmem' : q.2 ∈ (w.foldl (assignLargeStep K T) ([], buildClassQueues K cs)).1 :=
            List.mem_reverse.1 hmem
          rcases hla_bound q.2 hmem' j hqj with ⟨_, hnil, _⟩ | hlt
          · cases hnil
          · exact hlt)
        (fun q hq hqnone => itemClass_none_small (by omega) hK ((hla_none q hq).1 hqnone))
      exact ⟨by simpa [hziplen] using hs_len, fun b hb => hs_bound b (List.mem_reverse.1 hb)⟩

/-- Total weight of all small items (`itemClass K T wg = none`) in `w`. -/
private def smallSum (K T : ℕ) (w : List ℕ) : ℕ :=
  (w.filter fun wg => (itemClass K T wg).isNone).sum

private theorem sum_range_countP_eq {α : Type} (d : ℕ) (f : α → Option ℕ) (l : List α)
    (hbound : ∀ x ∈ l, ∀ c, f x = some c → c < d) :
    ((List.range d).map fun c => l.countP fun x => f x == some c).sum =
      l.countP fun x => (f x).isSome := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hadd : ((List.range d).map fun c =>
        (l.countP fun y => f y == some c) + (if f x == some c then 1 else 0)).sum =
        ((List.range d).map fun c => l.countP fun y => f y == some c).sum +
        ((List.range d).map fun c => if f x == some c then 1 else 0).sum := by
      have hgen : ∀ (xs : List ℕ) (g₁ g₂ : ℕ → ℕ),
          (xs.map fun c => g₁ c + g₂ c).sum = (xs.map g₁).sum + (xs.map g₂).sum := by
        intro xs g₁ g₂; induction xs with
        | nil => simp
        | cons a xs ixs => simp [Nat.add_assoc, Nat.add_left_comm, ixs]
      exact hgen (List.range d) _ _
    simp only [List.countP_cons]
    rw [hadd, ih fun y hy => hbound y (List.mem_cons_of_mem _ hy)]
    cases hfx : f x with
    | none => simp
    | some c₀ =>
      have hc₀ : c₀ < d := hbound x (List.mem_cons_self ..) c₀ hfx
      have h1 : ((List.range d).map fun c => if (some c₀ : Option ℕ) == some c then 1 else 0).sum =
          1 := by
        have hgen : ∀ m : ℕ, c₀ < m →
            ((List.range m).map fun c =>
              if (some c₀ : Option ℕ) == some c then 1 else 0).sum = 1 := by
          intro m
          induction m with
          | zero => omega
          | succ m ihm =>
            intro hlt
            rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
              List.sum_singleton]
            by_cases hcm : c₀ = m
            · subst hcm
              have hz : ((List.range c₀).map fun c =>
                  if (some c₀ : Option ℕ) == some c then 1 else 0).sum = 0 := by
                rw [List.sum_eq_zero_iff]
                intro y hy
                obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
                have := List.mem_range.1 hc
                simp [beq_false_of_ne (by omega : c₀ ≠ c)]
              rw [hz]; simp
            · rw [ihm (by omega)]; simp [beq_false_of_ne hcm]
        exact hgen d hc₀
      rw [h1]; simp

private theorem cfgRawScore_of_counts (K T : ℕ) (l : List (ℕ × ℕ)) :
    cfgRawScore K ((List.range (classCount K)).map fun c =>
      l.countP fun p => itemClass K T p.1 == some c) =
      (l.map fun p => match itemClass K T p.1 with | some c => K + c | none => 0).sum := by
  have hraw : cfgRawScore K ((List.range (classCount K)).map fun c =>
      l.countP fun p => itemClass K T p.1 == some c) =
      ((List.range (classCount K)).map fun c =>
        (l.countP fun p => itemClass K T p.1 == some c) * (K + c)).sum := by
    rw [cfgRawScore_eq_sum_range]
    simp only [List.length_map, List.length_range]
    congr 1
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by simp [hi])]
    simp
  rw [hraw]
  clear hraw
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.countP_cons, List.map_cons, List.sum_cons]
    have hadd : ((List.range (classCount K)).map fun c =>
        ((l.countP fun q => itemClass K T q.1 == some c) +
          if itemClass K T p.1 == some c then 1 else 0) * (K + c)).sum =
        ((List.range (classCount K)).map fun c =>
          (l.countP fun q => itemClass K T q.1 == some c) * (K + c)).sum +
        ((List.range (classCount K)).map fun c =>
          (if itemClass K T p.1 == some c then 1 else 0) * (K + c)).sum := by
      have hgen : ∀ (xs : List ℕ) (g₁ g₂ : ℕ → ℕ),
          (xs.map fun c => g₁ c + g₂ c).sum = (xs.map g₁).sum + (xs.map g₂).sum := by
        intro xs g₁ g₂; induction xs with
        | nil => simp
        | cons a xs ixs => simp [Nat.add_assoc, Nat.add_left_comm, ixs]
      rw [← hgen (List.range (classCount K))]
      congr 1; apply List.map_congr_left; intro c _; exact Nat.add_mul ..
    rw [hadd, ih]
    cases hcls : itemClass K T p.1 with
    | none => simp
    | some c₀ =>
      have hc₀ : c₀ < classCount K := itemClass_lt hcls
      have h1 : ((List.range (classCount K)).map fun c =>
          (if (some c₀ : Option ℕ) == some c then 1 else 0) * (K + c)).sum = K + c₀ := by
        have hgen : ∀ m : ℕ, c₀ < m →
            ((List.range m).map fun c =>
              (if (some c₀ : Option ℕ) == some c then 1 else 0) * (K + c)).sum = K + c₀ := by
          intro m
          induction m with
          | zero => omega
          | succ m ihm =>
            intro hlt
            rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
              List.sum_singleton]
            by_cases hcm : c₀ = m
            · subst hcm
              have hz : ((List.range c₀).map fun c =>
                  (if (some c₀ : Option ℕ) == some c then 1 else 0) * (K + c)).sum = 0 := by
                rw [List.sum_eq_zero_iff]
                intro y hy
                obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
                have := List.mem_range.1 hc
                simp [beq_false_of_ne (by omega : c₀ ≠ c)]
              rw [hz]; simp
            · rw [ihm (by omega)]; simp [beq_false_of_ne hcm]
        exact hgen (classCount K) hc₀
      rw [h1]
      exact Nat.add_comm ..

private theorem sum_sub_cfgScore {K T : ℕ} (cs : List (List ℕ)) :
    (cs.map fun cfg => (K * K - K - cfgScore K cfg) * T).sum =
      (cs.length * (K * K - K) - (cs.map (cfgScore K)).sum) * T := by
  set M := K * K - K
  have hsum_le : ∀ ds : List (List ℕ), (ds.map (cfgScore K)).sum ≤ ds.length * M := by
    intro ds
    induction ds with
    | nil => simp
    | cons c ds ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      have := cfgScore_le K c
      omega
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have hcs_le : (cs.map (cfgScore K)).sum ≤ cs.length * M := hsum_le cs
    have hc_le : cfgScore K c ≤ M := cfgScore_le K c
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [ih, ← Nat.add_mul]
    congr 1
    rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem sum_range_countP_bins {n : ℕ} (l : List (ℕ × ℕ)) (P : ℕ → Bool)
    (hbound : ∀ p ∈ l, p.2 < n) :
    ((List.range n).map fun j => l.countP fun p => p.2 == j && P p.1).sum =
      l.countP fun p => P p.1 := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp : p.2 < n := hbound p (List.mem_cons_self ..)
    have hadd : ((List.range n).map fun j =>
        (l.countP fun q => q.2 == j && P q.1) + (if p.2 == j && P p.1 then 1 else 0)).sum =
        ((List.range n).map fun j => l.countP fun q => q.2 == j && P q.1).sum +
        ((List.range n).map fun j => if p.2 == j && P p.1 then 1 else 0).sum := by
      have hgen : ∀ (xs : List ℕ) (g₁ g₂ : ℕ → ℕ),
          (xs.map fun j => g₁ j + g₂ j).sum = (xs.map g₁).sum + (xs.map g₂).sum := by
        intro xs g₁ g₂; induction xs with
        | nil => simp
        | cons a xs ixs => simp [Nat.add_assoc, Nat.add_left_comm, ixs]
      exact hgen (List.range n) _ _
    simp only [List.countP_cons]
    rw [hadd, ih fun q hq => hbound q (List.mem_cons_of_mem _ hq)]
    cases hP : P p.1 with
    | false => simp
    | true =>
      have h1 : ((List.range n).map fun j => if (p.2 == j && true) then 1 else 0).sum = 1 := by
        have hgen : ∀ m : ℕ, p.2 < m →
            ((List.range m).map fun j => if (p.2 == j && true) then 1 else 0).sum = 1 := by
          intro m; induction m with
          | zero => omega
          | succ m ihm =>
            intro hlt
            rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
              List.sum_singleton]
            by_cases hpm : p.2 = m
            · subst hpm
              have hz : ((List.range p.2).map fun j =>
                  if (p.2 == j && true) then 1 else 0).sum = 0 := by
                rw [List.sum_eq_zero_iff]
                intro y hy
                obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
                have := List.mem_range.1 hj
                simp [beq_false_of_ne (by omega : p.2 ≠ j)]
              rw [hz]; simp
            · rw [ihm (by omega)]; simp [beq_false_of_ne hpm]
        exact hgen n hp
      rw [h1]; simp

private theorem opt_configs_deficit {K n T : ℕ} (hK : 4 ≤ K) (hT : 0 < T)
    (w sOpt : List ℕ) (hsOpt_len : sOpt.length = w.length) (hsOpt_bound : ∀ b ∈ sOpt, b < n)
    (hsOpt_ge : ∀ j < n, T ≤ binLoad j w sOpt) :
    ∃ csOpt : List (List ℕ),
      csOpt.length = n ∧
      (∀ c ∈ csOpt, c ∈ allConfigs K) ∧
      (∀ c < classCount K, (vecSum (classCount K) csOpt).getD c 0 ≤ (targetVec K T w).getD c 0) ∧
      (n * (K * K - K) - (csOpt.map (cfgScore K)).sum) * T ≤ K * K * smallSum K T w := by
  let largeOf (j : ℕ) : List (ℕ × ℕ) :=
    ((w.zip sOpt).filter fun p => p.2 == j && (itemClass K T p.1).isSome).take K
  let cfgOf (j : ℕ) : List ℕ :=
    (List.range (classCount K)).map fun c =>
      (largeOf j).countP fun p => itemClass K T p.1 == some c
  let csOpt : List (List ℕ) := (List.range n).map cfgOf
  have hcsOpt_len : csOpt.length = n := by simp [csOpt]
  have hcsOpt_mem : ∀ c ∈ csOpt, c ∈ allConfigs K := by
    intro c hc
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hc
    rw [mem_allConfigs_iff]
    refine ⟨by simp [cfgOf], ?_⟩
    rw [sum_range_countP_eq (classCount K) (fun p : ℕ × ℕ => itemClass K T p.1) (largeOf j)
      (fun p _ c' hc' => itemClass_lt hc')]
    exact (List.countP_le_length).trans (List.length_take_le K _)
  have hcsOpt_le_target : ∀ c < classCount K,
      (vecSum (classCount K) csOpt).getD c 0 ≤ (targetVec K T w).getD c 0 := by
    intro c hc
    rw [getD_vecSum (classCount K) csOpt
      (fun cfg hcfg => ((mem_boundedVectors_iff (classCount K) K cfg).1 (hcsOpt_mem cfg hcfg)).1)
      hc, targetVec_getD K T w hc]
    have hmap_le : (csOpt.map fun cfg => cfg.getD c 0).sum ≤
        ((List.range n).map fun j =>
          (w.zip sOpt).countP fun p => p.2 == j && (itemClass K T p.1 == some c)).sum := by
      simp only [csOpt, List.map_map, Function.comp_def]
      have hgen : ∀ (xs : List ℕ) (f g : ℕ → ℕ), (∀ j ∈ xs, f j ≤ g j) →
          (xs.map f).sum ≤ (xs.map g).sum := by
        intro xs f g hfg; induction xs with
        | nil => simp
        | cons x xs ixs =>
          simp only [List.map_cons, List.sum_cons]
          have := hfg x (List.mem_cons_self ..)
          have := ixs fun y hy => hfg y (List.mem_cons_of_mem _ hy)
          omega
      refine hgen (List.range n) _ _ fun j _ => ?_
      have hcfg_len : (cfgOf j).length = classCount K := by simp [cfgOf]
      rw [List.getD_eq_getElem _ _ (hcfg_len.symm ▸ hc)]
      simp only [cfgOf, List.getElem_map, List.getElem_range]
      have hsub : List.Sublist (largeOf j) ((w.zip sOpt).filter fun p => p.2 == j) := by
        refine (List.take_sublist K _).trans ?_
        have hfl : ∀ l : List (ℕ × ℕ),
            List.Sublist (l.filter fun p => p.2 == j && (itemClass K T p.1).isSome)
              (l.filter fun p => p.2 == j) := by
          intro l; induction l with
          | nil => exact List.Sublist.slnil
          | cons a l ihl =>
            simp only [List.filter_cons]
            cases h1 : (a.2 == j) <;> cases h2 : (itemClass K T a.1).isSome
            · simp only [Bool.and_self, Bool.false_eq_true, ↓reduceIte]; exact ihl
            · simp only [Bool.and_true, Bool.false_eq_true, ↓reduceIte]; exact ihl
            · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
              exact List.Sublist.cons a ihl
            · simp only [Bool.and_self, ↓reduceIte, List.cons_sublist_cons]; exact ihl
        exact hfl (w.zip sOpt)
      calc
        (largeOf j).countP (fun p => itemClass K T p.1 == some c)
            ≤ ((w.zip sOpt).filter fun p => p.2 == j).countP
                (fun p => itemClass K T p.1 == some c) := hsub.countP_le
        _ = (w.zip sOpt).countP fun p => p.2 == j && (itemClass K T p.1 == some c) := by
            rw [List.countP_eq_length_filter, List.countP_eq_length_filter, List.filter_filter]
            congr 1; apply List.filter_congr; intro p _; exact Bool.and_comm _ _
    have hzip_cnt : ((List.range n).map fun j =>
        (w.zip sOpt).countP fun p => p.2 == j && (itemClass K T p.1 == some c)).sum =
        w.countP fun wg => itemClass K T wg == some c := by
      rw [sum_range_countP_bins (w.zip sOpt) (fun wg => itemClass K T wg == some c)
        (fun p hp => hsOpt_bound p.2 (List.of_mem_zip hp).2)]
      have hfst : (w.zip sOpt).map Prod.fst = w := List.map_fst_zip (by omega)
      conv_rhs => rw [← hfst]
      rw [List.countP_map]; rfl
    omega
  -- Per-bin small-item deficit inequality for `sOpt`.
  have hbin_deficit : ∀ j < n,
      (K * K - K - cfgScore K (cfgOf j)) * T ≤
        K * K * (((w.zip sOpt).filter fun p => p.2 == j && (itemClass K T p.1).isNone).map
          Prod.fst).sum := by
    intro j hj
    let binLarge := (w.zip sOpt).filter fun p => p.2 == j && (itemClass K T p.1).isSome
    let binSmall := (w.zip sOpt).filter fun p => p.2 == j && (itemClass K T p.1).isNone
    have hraw_eq := cfgRawScore_of_counts K T (largeOf j)
    by_cases hlenK : K ≤ binLarge.length
    · have hl_len : (largeOf j).length = K := by simp [largeOf, binLarge, Nat.min_eq_left hlenK]
      have hgeK : ∀ p ∈ largeOf j,
          K ≤ match itemClass K T p.1 with | some c => K + c | none => 0 := by
        intro p hp
        have hmemL : p ∈ binLarge := List.mem_of_mem_take hp
        have hisSome : (itemClass K T p.1).isSome = true := by
          have hmf := (List.mem_filter.1 hmemL).2
          rw [Bool.and_eq_true] at hmf
          exact hmf.2
        cases hcls : itemClass K T p.1 with
        | none => simp [hcls] at hisSome
        | some c => exact Nat.le_add_right K c
      have hraw_ge : K * K ≤ cfgRawScore K (cfgOf j) := by
        rw [hraw_eq]
        have hsum : ∀ (l : List (ℕ × ℕ)) (f : ℕ × ℕ → ℕ), (∀ p ∈ l, K ≤ f p) →
            l.length * K ≤ (l.map f).sum := by
          intro l f hf; induction l with
          | nil => simp
          | cons a l ihl =>
            simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
            have := hf a (List.mem_cons_self ..)
            have := ihl fun b hb => hf b (List.mem_cons_of_mem _ hb)
            omega
        simpa [hl_len] using hsum (largeOf j) _ hgeK
      have hsc_eq : cfgScore K (cfgOf j) = K * K - K := Nat.min_eq_left (by omega)
      rw [hsc_eq, Nat.sub_self, Nat.zero_mul]; exact Nat.zero_le _
    · have hlarge_eq : largeOf j = binLarge := by
        change binLarge.take K = binLarge
        exact List.take_of_length_le (by omega)
      by_cases hbig : ∃ p ∈ binLarge, T ≤ p.1
      · obtain ⟨p₀, hp₀, hp₀ge⟩ := hbig
        have hcls0 : itemClass K T p₀.1 = some (K * K - K) :=
          itemClass_of_ge_threshold hT hK hp₀ge
        have hraw_ge : K * K ≤ cfgRawScore K (cfgOf j) := by
          rw [hraw_eq, hlarge_eq]
          have hmem_map : K + (K * K - K) ∈
              binLarge.map fun p =>
                match itemClass K T p.1 with | some c => K + c | none => 0 :=
            List.mem_map.2 ⟨p₀, hp₀, by rw [hcls0]⟩
          have hle := List.le_sum_of_mem hmem_map
          have hKK : K ≤ K * K := Nat.le_mul_self K
          omega
        have hsc_eq : cfgScore K (cfgOf j) = K * K - K := Nat.min_eq_left (by omega)
        rw [hsc_eq, Nat.sub_self, Nat.zero_mul]; exact Nat.zero_le _
      · push Not at hbig
        have hsplit_bin : binLoad j w sOpt =
            (binLarge.map Prod.fst).sum + (binSmall.map Prod.fst).sum := by
          rw [binLoad_eq_filter_sum]
          have hgen : ∀ l : List (ℕ × ℕ),
              ((l.filter fun p => p.2 == j).map Prod.fst).sum =
                ((l.filter fun p => p.2 == j && (itemClass K T p.1).isSome).map Prod.fst).sum +
                ((l.filter fun p => p.2 == j && (itemClass K T p.1).isNone).map Prod.fst).sum := by
            intro l; induction l with
            | nil => simp
            | cons a l ihl =>
              simp only [List.filter_cons]
              cases h1 : (a.2 == j) <;> cases h2 : itemClass K T a.1 <;> simp [ihl] <;> omega
          exact hgen (w.zip sOpt)
        have hlarge_ub : K * K * (binLarge.map Prod.fst).sum ≤
            (cfgRawScore K (cfgOf j) + binLarge.length) * T := by
          rw [hraw_eq, hlarge_eq]
          have hgen : ∀ l : List (ℕ × ℕ),
              (∀ p ∈ l, p.1 < T ∧ (itemClass K T p.1).isSome = true) →
              K * K * (l.map Prod.fst).sum ≤
                ((l.map fun p => match itemClass K T p.1 with | some c => K + c | none => 0).sum +
                  l.length) * T := by
            intro l hl; induction l with
            | nil => simp
            | cons a l ihl =>
              obtain ⟨halt, hasome⟩ := hl a (List.mem_cons_self ..)
              have ih_bd := ihl fun b hb => hl b (List.mem_cons_of_mem _ hb)
              simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add]
              cases hcls : itemClass K T a.1 with
              | none => simp [hcls] at hasome
              | some c =>
                have hbd := (itemClass_bounds hcls).2.2
                rw [Nat.min_eq_left (Nat.le_of_lt halt)] at hbd
                have ha_le : K * K * a.1 ≤ (K + c + 1) * T := by nlinarith
                set restSum := (l.map fun p =>
                  match itemClass K T p.1 with | some c => K + c | none => 0).sum
                have hstep : ((K + c + restSum) + (l.length + 1)) * T =
                    (K + c + 1) * T + (restSum + l.length) * T := by ring
                rw [hstep]
                exact Nat.add_le_add ha_le ih_bd
          exact hgen binLarge fun p hp => by
            have hmf := (List.mem_filter.1 hp).2
            rw [Bool.and_eq_true] at hmf
            exact ⟨hbig p hp, hmf.2⟩
        have hT_le := hsOpt_ge j hj
        rw [hsplit_bin] at hT_le
        have hKKT : K * K * T ≤
            (cfgRawScore K (cfgOf j) + K) * T + K * K * (binSmall.map Prod.fst).sum := by
          have h1 : K * K * T ≤ K * K * (binLarge.map Prod.fst).sum +
              K * K * (binSmall.map Prod.fst).sum := by
            have := Nat.mul_le_mul_left (K * K) hT_le; linarith
          have h2 : (cfgRawScore K (cfgOf j) + binLarge.length) * T ≤
              (cfgRawScore K (cfgOf j) + K) * T :=
            Nat.mul_le_mul_right T (by omega)
          omega
        by_cases hcap : K * K - K ≤ cfgRawScore K (cfgOf j)
        · have hsc : cfgScore K (cfgOf j) = K * K - K := Nat.min_eq_left hcap
          rw [hsc, Nat.sub_self, Nat.zero_mul]; exact Nat.zero_le _
        · have hsc : cfgScore K (cfgOf j) = cfgRawScore K (cfgOf j) := Nat.min_eq_right (by omega)
          rw [hsc]
          have hKK : K ≤ K * K := Nat.le_mul_self K
          have hdiff : (K * K - K - cfgRawScore K (cfgOf j)) * T +
              (cfgRawScore K (cfgOf j) + K) * T = K * K * T := by
            rw [← Nat.add_mul]
            congr 1; omega
          linarith
  have hsum_small_opt : ((List.range n).map fun j =>
      (((w.zip sOpt).filter fun p => p.2 == j && (itemClass K T p.1).isNone).map
        Prod.fst).sum).sum = smallSum K T w := by
    have hgen : ∀ l : List (ℕ × ℕ), (∀ p ∈ l, p.2 < n) →
        ((List.range n).map fun j =>
          ((l.filter fun p => p.2 == j && (itemClass K T p.1).isNone).map Prod.fst).sum).sum =
          ((l.filter fun p => (itemClass K T p.1).isNone).map Prod.fst).sum := by
      intro l hl; induction l with
      | nil => simp
      | cons p l ihl =>
        have hp : p.2 < n := hl p (List.mem_cons_self ..)
        have hstep : ∀ (xs : List ℕ),
            (xs.map fun j =>
              (((p :: l).filter fun q => q.2 == j && (itemClass K T q.1).isNone).map
                Prod.fst).sum).sum =
            (xs.map fun j =>
              if p.2 == j && (itemClass K T p.1).isNone then p.1 else 0).sum +
            (xs.map fun j =>
              ((l.filter fun q => q.2 == j && (itemClass K T q.1).isNone).map
                Prod.fst).sum).sum := by
          intro xs; induction xs with
          | nil => simp
          | cons j xs ixs =>
            simp only [List.map_cons, List.sum_cons]
            rw [ixs, List.filter_cons]
            cases hcond : (p.2 == j && (itemClass K T p.1).isNone) <;> simp <;> omega
        rw [hstep (List.range n), ihl fun q hq => hl q (List.mem_cons_of_mem _ hq),
          List.filter_cons]
        cases hnone : (itemClass K T p.1).isNone with
        | false => simp
        | true =>
          simp only [Bool.and_true, ↓reduceIte, List.map_cons, List.sum_cons]
          have h1 : ((List.range n).map fun j => if p.2 == j then p.1 else 0).sum = p.1 := by
            have hgen2 : ∀ m : ℕ, p.2 < m →
                ((List.range m).map fun j => if p.2 == j then p.1 else 0).sum = p.1 := by
              intro m; induction m with
              | zero => omega
              | succ m ihm =>
                intro hlt
                rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
                  List.sum_singleton]
                by_cases hpm : p.2 = m
                · subst hpm
                  have hz : ((List.range p.2).map fun j =>
                      if p.2 == j then p.1 else 0).sum = 0 := by
                    rw [List.sum_eq_zero_iff]
                    intro y hy
                    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
                    have := List.mem_range.1 hj
                    simp [beq_false_of_ne (by omega : p.2 ≠ j)]
                  rw [hz]; simp
                · rw [ihm (by omega)]; simp [beq_false_of_ne hpm]
            exact hgen2 n hp
          rw [h1]
    rw [hgen (w.zip sOpt) (fun p hp => hsOpt_bound p.2 (List.of_mem_zip hp).2)]
    unfold smallSum
    have hfst : (w.zip sOpt).map Prod.fst = w := List.map_fst_zip (by omega)
    have hfilt : ((w.zip sOpt).filter fun p => (itemClass K T p.1).isNone).map Prod.fst =
        w.filter fun wg => (itemClass K T wg).isNone := by
      conv_rhs => rw [← hfst]
      rw [List.filter_map]; rfl
    rw [hfilt]
  have hopt_bound : (n * (K * K - K) - (csOpt.map (cfgScore K)).sum) * T ≤
      K * K * smallSum K T w := by
    have hsum_le : ((List.range n).map fun j => (K * K - K - cfgScore K (cfgOf j)) * T).sum ≤
        ((List.range n).map fun j =>
          K * K * (((w.zip sOpt).filter fun p => p.2 == j && (itemClass K T p.1).isNone).map
            Prod.fst).sum).sum := by
      have hgen : ∀ (xs : List ℕ) (f g : ℕ → ℕ), (∀ j ∈ xs, f j ≤ g j) →
          (xs.map f).sum ≤ (xs.map g).sum := by
        intro xs f g hfg; induction xs with
        | nil => simp
        | cons x xs ixs =>
          simp only [List.map_cons, List.sum_cons]
          have := hfg x (List.mem_cons_self ..)
          have := ixs fun y hy => hfg y (List.mem_cons_of_mem _ hy)
          omega
      exact hgen (List.range n) _ _ fun j hj => hbin_deficit j (List.mem_range.1 hj)
    have hmul_pull : ∀ l : List ℕ, (l.map (K * K * ·)).sum = K * K * l.sum := by
      intro l; induction l with
      | nil => simp
      | cons a l ihl => simp [Nat.mul_add, ihl]
    have hlhs : ((List.range n).map fun j => (K * K - K - cfgScore K (cfgOf j)) * T).sum =
        (n * (K * K - K) - (csOpt.map (cfgScore K)).sum) * T := by
      have := sum_sub_cfgScore (K := K) (T := T) csOpt
      simpa [csOpt, List.map_map, Function.comp_def] using this
    rw [← hlhs]
    refine hsum_le.trans_eq ?_
    rw [← hsum_small_opt, ← hmul_pull, List.map_map]
    rfl
  exact ⟨csOpt, hcsOpt_len, hcsOpt_mem, hcsOpt_le_target, hopt_bound⟩

/-- Key packing guarantee: if some feasible `sOpt` achieves `T ≤ minBinLoad n w sOpt` (`T > 0`),
then `packForTarget K n T w` achieves `(K - 2) * T ≤ K * minBinLoad n w (packForTarget K n T w)`. -/
theorem packForTarget_approx {K n T : ℕ} (hK : 4 ≤ K) (hn : 0 < n) (hT : 0 < T)
    (w sOpt : List ℕ) (hsOpt_len : sOpt.length = w.length) (hsOpt_bound : ∀ b ∈ sOpt, b < n)
    (hsOpt_ge : ∀ j < n, T ≤ binLoad j w sOpt) :
    (K - 2) * T ≤ K * minBinLoad n w (packForTarget K n T w) := by
  obtain ⟨csOpt, hcsOpt_len, hcsOpt_mem, hcsOpt_le_target, hopt_bound⟩ :=
    opt_configs_deficit hK hT w sOpt hsOpt_len hsOpt_bound hsOpt_ge
  obtain ⟨sc, cs, hbest, hcs_len, hcs_mem, hcs_le, hsc_ge, hsc_eq⟩ :=
    bestDPConfigs_spec csOpt hcsOpt_len hcsOpt_mem hcsOpt_le_target
  have hdp_bound : (n * (K * K - K) - (cs.map (cfgScore K)).sum) * T ≤
      K * K * smallSum K T w := by
    have hsub : n * (K * K - K) - (cs.map (cfgScore K)).sum ≤
        n * (K * K - K) - (csOpt.map (cfgScore K)).sum := by omega
    exact (Nat.mul_le_mul_right T hsub).trans hopt_bound
  have hTne : (T == 0) = false := beq_false_of_ne (by omega)
  have hpack_eq : packForTarget K n T w =
      let la := assignLarge K T w cs
      let initLoads := (List.range n).map fun j => binLoadOpt j w la
      ((w.zip la).foldl (assignSmallStep K T) ([], initLoads)).1.reverse := by
    unfold packForTarget
    simp only [hTne, Bool.false_eq_true, ↓reduceIte, hbest]
  rw [hpack_eq]
  set la := assignLarge K T w cs
  set initLoads := (List.range n).map fun j => binLoadOpt j w la
  set res := (w.zip la).foldl (assignSmallStep K T) ([], initLoads)
  have hqlen : (buildClassQueues K cs).length = classCount K := by simp [buildClassQueues]
  have hqbound : ∀ q ∈ buildClassQueues K cs, ∀ b ∈ q, b < n := by
    intro q hq b hb
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 hq
    obtain ⟨r, hr, hrep⟩ := List.mem_flatMap.1 hb
    have hbEq := (List.mem_replicate.1 hrep).2
    have hr2 : r.2 < cs.length :=
      (List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hr)).1
    omega
  obtain ⟨hla_len, hla_bound, _, hla_none⟩ :=
    assignLargeStep_inv (K := K) (T := T) hn w [] (buildClassQueues K cs) hqlen hqbound
  have hla_len' : la.length = w.length := by simpa [la, assignLarge] using hla_len
  have hinit_len : initLoads.length = n := by simp [initLoads]
  obtain ⟨_, hres2_len, _, hres_bin, hres_sum, hres_mono, hres_small⟩ :=
    assignSmallStep_inv (K := K) (T := T) hn (w.zip la) [] initLoads hinit_len
      (fun _ h => by cases h)
      (fun q hq j hqj => by
        have hmem : q.2 ∈ la := (List.of_mem_zip hq).2
        have hmem' : q.2 ∈ (w.foldl (assignLargeStep K T) ([], buildClassQueues K cs)).1 :=
          List.mem_reverse.1 hmem
        rcases hla_bound q.2 hmem' j hqj with ⟨_, hnil, _⟩ | hlt
        · cases hnil
        · exact hlt)
      (fun q hq hqnone => itemClass_none_small hT hK ((hla_none q hq).1 hqnone))
  have hbin_eq : ∀ j < n, binLoad j w res.1.reverse = res.2.getD j 0 := by
    intro j hj
    have h1 := hres_bin j hj
    have hfst : (w.zip la).map Prod.fst = w := List.map_fst_zip (by omega)
    have hinit_j : initLoads.getD j 0 = binLoadOpt j w la := by
      rw [List.getD_eq_getElem _ _ (hinit_len.symm ▸ hj)]
      simp [initLoads]
    simp only [List.length_nil, List.drop_zero] at h1
    rw [hfst, hinit_j] at h1
    change binLoad j w res.1.reverse + binLoadOpt j w la = res.2.getD j 0 + binLoadOpt j w la at h1
    omega
  suffices hall : ∀ j < n, (K - 2) * T ≤ K * res.2.getD j 0 by
    have hdiv : ∀ j < n, ((K - 2) * T + K - 1) / K ≤ binLoad j w res.1.reverse := fun j hj => by
      rw [hbin_eq j hj]
      have h1 := hall j hj
      have hdm := Nat.div_add_mod ((K - 2) * T + K - 1) K
      have hKpos : 0 < K := by omega
      have hmod := Nat.mod_lt ((K - 2) * T + K - 1) hKpos
      by_contra hlt
      push Not at hlt
      have hstep : res.2.getD j 0 + 1 ≤ ((K - 2) * T + K - 1) / K := hlt
      have hmul := Nat.mul_le_mul_left K hstep
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
    have hmin_ge := le_minBinLoad hn w res.1.reverse hdiv
    have hmul := Nat.mul_le_mul_left K hmin_ge
    have hdm := Nat.div_add_mod ((K - 2) * T + K - 1) K
    have hmod := Nat.mod_lt ((K - 2) * T + K - 1) (by omega : 0 < K)
    change (K - 2) * T ≤ K * minBinLoad n w res.1.reverse
    omega
  by_contra hnot
  push Not at hnot
  obtain ⟨j₀, hj₀lt, hj₀lt_val⟩ := hnot
  have hsmall_eq :
      (((w.zip la).filter fun p => p.2 == none).map Prod.fst).sum = smallSum K T w := by
    unfold smallSum
    have hcongr : (w.zip la).filter (fun p => p.2 == none) =
        (w.zip la).filter (fun p => (itemClass K T p.1).isNone) := by
      apply List.filter_congr
      intro p hp
      have hiff := hla_none p hp
      cases hp2 : p.2 <;> cases hcls : itemClass K T p.1 <;> simp_all
    rw [hcongr]
    have hfst : (w.zip la).map Prod.fst = w := List.map_fst_zip (by omega)
    conv_rhs => rw [← hfst]
    rw [List.filter_map]; rfl
  have hsum_diff : ((List.range n).map fun j => res.2.getD j 0 - initLoads.getD j 0).sum =
      smallSum K T w := by
    have hsum_add : ((List.range n).map fun j => res.2.getD j 0 - initLoads.getD j 0).sum +
        initLoads.sum = res.2.sum := by
      have hlist_sum : ∀ l : List ℕ, l.length = n →
          ((List.range n).map fun j => l.getD j 0).sum = l.sum := by
        intro l hl
        have hmap : (List.range n).map (fun j => l.getD j 0) = l := by
          apply List.ext_getElem (by simp [hl])
          intro i hi _
          simp only [List.length_map, List.length_range] at hi
          simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ (hl.symm ▸ hi)]
        rw [hmap]
      rw [← hlist_sum initLoads hinit_len, ← hlist_sum res.2 hres2_len]
      have hgen : ∀ (xs : List ℕ) (f g : ℕ → ℕ), (∀ j ∈ xs, f j ≤ g j) →
          (xs.map fun j => g j - f j).sum + (xs.map f).sum = (xs.map g).sum := by
        intro xs f g hfg; induction xs with
        | nil => simp
        | cons x xs ixs =>
          simp only [List.map_cons, List.sum_cons]
          have := hfg x (List.mem_cons_self ..)
          have := ixs fun y hy => hfg y (List.mem_cons_of_mem _ hy)
          omega
      exact hgen (List.range n) (fun j => initLoads.getD j 0) (fun j => res.2.getD j 0)
        fun j hj => hres_mono j (List.mem_range.1 hj)
    rw [hres_sum, hsmall_eq] at hsum_add
    omega
  have hbin_le : ∀ j < n,
      K * K * (res.2.getD j 0 - initLoads.getD j 0) ≤
        (K * K - K - cfgScore K (cs.getD j [])) * T := by
    intro j hj
    have hinit_j : initLoads.getD j 0 = binLoadOpt j w la := by
      rw [List.getD_eq_getElem _ _ (hinit_len.symm ▸ hj)]; simp [initLoads]
    have hL_ge := large_load_ge_cfgScore hn hcs_len hcs_mem hcs_le hj
    rw [← hinit_j] at hL_ge
    by_cases hgt : initLoads.getD j 0 < res.2.getD j 0
    · have hsm_j := hres_small ⟨j₀, hj₀lt, hj₀lt_val⟩ j hj hgt
      have hKmul : K * K * res.2.getD j 0 < (K * K - K) * T := by
        have h1 : K * (K * res.2.getD j 0) < K * ((K - 1) * T) :=
          Nat.mul_lt_mul_of_pos_left hsm_j (by omega)
        have h2 : K * (K - 1) = K * K - K := by rw [Nat.mul_sub, Nat.mul_one]
        calc
          K * K * res.2.getD j 0 = K * (K * res.2.getD j 0) := Nat.mul_assoc ..
          _ < K * ((K - 1) * T) := h1
          _ = K * (K - 1) * T := (Nat.mul_assoc ..).symm
          _ = (K * K - K) * T := by rw [h2]
      have hsplit : K * K * res.2.getD j 0 =
          K * K * initLoads.getD j 0 + K * K * (res.2.getD j 0 - initLoads.getD j 0) := by
        rw [← Nat.mul_add]; congr 1; omega
      have hsc_le := cfgScore_le K (cs.getD j [])
      have hsub_mul : (K * K - K - cfgScore K (cs.getD j [])) * T +
          cfgScore K (cs.getD j []) * T = (K * K - K) * T := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hsc_le]
      omega
    · have heq : res.2.getD j 0 - initLoads.getD j 0 = 0 := by omega
      rw [heq, Nat.mul_zero]; exact Nat.zero_le _
  have hj₀_strict : K * K * (res.2.getD j₀ 0 - initLoads.getD j₀ 0) <
      (K * K - K - cfgScore K (cs.getD j₀ [])) * T := by
    have hinit_j₀ : initLoads.getD j₀ 0 = binLoadOpt j₀ w la := by
      rw [List.getD_eq_getElem _ _ (hinit_len.symm ▸ hj₀lt)]; simp [initLoads]
    have hL_ge := large_load_ge_cfgScore hn hcs_len hcs_mem hcs_le hj₀lt
    rw [← hinit_j₀] at hL_ge
    have hKmul : K * K * res.2.getD j₀ 0 < (K * K - K) * T := by
      have h1 : K * (K * res.2.getD j₀ 0) < K * ((K - 2) * T) :=
        Nat.mul_lt_mul_of_pos_left hj₀lt_val (by omega)
      have h2 : K * (K - 2) ≤ K * K - K := by
        have : K * (K - 2) = K * K - K * 2 := Nat.mul_sub ..
        omega
      calc
        K * K * res.2.getD j₀ 0 = K * (K * res.2.getD j₀ 0) := Nat.mul_assoc ..
        _ < K * ((K - 2) * T) := h1
        _ = K * (K - 2) * T := (Nat.mul_assoc ..).symm
        _ ≤ (K * K - K) * T := Nat.mul_le_mul_right T h2
    have hmono0 : initLoads.getD j₀ 0 ≤ res.2.getD j₀ 0 := hres_mono j₀ hj₀lt
    have hsplit : K * K * res.2.getD j₀ 0 =
        K * K * initLoads.getD j₀ 0 + K * K * (res.2.getD j₀ 0 - initLoads.getD j₀ 0) := by
      rw [← Nat.mul_add]; congr 1; omega
    have hsc_le := cfgScore_le K (cs.getD j₀ [])
    have hsub_mul : (K * K - K - cfgScore K (cs.getD j₀ [])) * T +
        cfgScore K (cs.getD j₀ []) * T = (K * K - K) * T := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hsc_le]
    omega
  -- Sum over `j ∈ List.range n` with strict inequality at `j₀`.
  have hsum_strict : ((List.range n).map fun j =>
      K * K * (res.2.getD j 0 - initLoads.getD j 0)).sum <
      ((List.range n).map fun j => (K * K - K - cfgScore K (cs.getD j [])) * T).sum := by
    have hle_sum : ∀ (xs : List ℕ) (f g : ℕ → ℕ), (∀ j ∈ xs, f j ≤ g j) →
        (xs.map f).sum ≤ (xs.map g).sum := by
      intro xs f g hfg; induction xs with
      | nil => simp
      | cons x xs ixs =>
        simp only [List.map_cons, List.sum_cons]
        have := hfg x (List.mem_cons_self ..)
        have := ixs fun y hy => hfg y (List.mem_cons_of_mem _ hy)
        omega
    have hgen : ∀ (xs : List ℕ) (f g : ℕ → ℕ), (∀ j ∈ xs, f j ≤ g j) →
        (∃ j ∈ xs, f j < g j) → (xs.map f).sum < (xs.map g).sum := by
      intro xs f g hle hex; induction xs with
      | nil => obtain ⟨_, h, _⟩ := hex; cases h
      | cons x xs ixs =>
        simp only [List.map_cons, List.sum_cons]
        obtain ⟨j, hj, hlt⟩ := hex
        rcases List.mem_cons.1 hj with rfl | hjxs
        · have hrest := hle_sum xs f g fun y hy => hle y (List.mem_cons_of_mem _ hy)
          omega
        · have hx := hle x (List.mem_cons_self ..)
          have htail := ixs (fun y hy => hle y (List.mem_cons_of_mem _ hy)) ⟨j, hjxs, hlt⟩
          omega
    exact hgen (List.range n) _ _ (fun j hj => hbin_le j (List.mem_range.1 hj))
      ⟨j₀, List.mem_range.2 hj₀lt, hj₀_strict⟩
  have hlhs_eq : ((List.range n).map fun j =>
      K * K * (res.2.getD j 0 - initLoads.getD j 0)).sum = K * K * smallSum K T w := by
    have hmul_pull : ∀ l : List ℕ, (l.map (K * K * ·)).sum = K * K * l.sum := by
      intro l; induction l with
      | nil => simp
      | cons a l ihl => simp [Nat.mul_add, ihl]
    rw [← hsum_diff, ← hmul_pull, List.map_map]; rfl
  have hrhs_eq : ((List.range n).map fun j => (K * K - K - cfgScore K (cs.getD j [])) * T).sum =
      (n * (K * K - K) - (cs.map (cfgScore K)).sum) * T := by
    have hmap : (List.range n).map (fun j => cs.getD j []) = cs := by
      apply List.ext_getElem (by simp [hcs_len])
      intro i hi _
      simp only [List.length_map, List.length_range] at hi
      simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ (hcs_len.symm ▸ hi)]
    have hss := sum_sub_cfgScore (K := K) (T := T) cs
    rw [hcs_len] at hss
    rw [← hss]
    conv_rhs => rw [← hmap]
    rw [List.map_map]
    rfl
  rw [hlhs_eq, hrhs_eq] at hsum_strict
  omega

end RealizeAndPack


end Papers.arxiv_2409_01963
