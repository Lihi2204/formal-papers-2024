module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kurt Mehlhorn, "Maximizing Nash Social
   Welfare in 2-Value Instances: A Simpler Proof for the Half-Integer Case", arXiv:2411.06924,
   https://arxiv.org/abs/2411.06924. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06924.RawInstance
public import Papers.arxiv_2411_06924.EasyAndLight
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time Restricted Alternating-Path BFS and Path Augmentation

This module implements layer-relaxation BFS (`bfsParent`) and parent-pointer backtracking
(`bfsAugment`) for alternating heavy-good transfer paths confined to any subset `S` of agents,
together with completeness (`bfsParent_isSome_of_reachableIn`), reverse reachability
(`bfsParent_reachable_of_isSome`), soundness (`bfsAugment_spec`), and native multitape Turing
machine `ComputableInPolyTime` certificates.

## Main definitions

* `Papers.arxiv_2411_06924.bfsParent`: `n`-round layer-relaxation BFS parent table.
* `Papers.arxiv_2411_06924.bfsAugment`: `n`-step parent-pointer alternating-path flip.

## Main results

* `Papers.arxiv_2411_06924.bfsParent_isSome_of_reachableIn`: completeness of `bfsParent`.
* `Papers.arxiv_2411_06924.bfsParent_reachable_of_isSome`: every discovered agent is reachable
  from some source along `StepIn S`.
* `Papers.arxiv_2411_06924.bfsAugment_spec`: degree-change and outside-`S` preservation spec.
* `Papers.arxiv_2411_06924.computableInPolyTime_bfsParent` and `computableInPolyTime_bfsAugment`.
-/

namespace Papers.arxiv_2411_06924

public section

open Cslib.GameTheory.FairDivision.Indivisible
open Turing.MultiTapeTM

/-! ### 3. Restricted alternating-path BFS (`bfsParent` and `bfsAugment`) -/

/-- Initial BFS parent array of length `n`: `some m` (sentinel) for source agents, `none`
otherwise. -/
def bfsInit (n m : ℕ) (sources : List Bool) : List (Option ℕ) :=
  (List.range n).map fun v => if sources.getD v false then some m else none

/-- One layer-relaxation step of alternating-path BFS inside `inS`. -/
def bfsStep (raw : RawHalfIntInstance) (assign : List ℕ) (inS : List Bool)
    (parent : List (Option ℕ)) : List (Option ℕ) :=
  let n := raw.numAgents
  let m := raw.heavyTable.length
  (List.range n).map fun v =>
    match parent.getD v none with
    | some p => some p
    | none =>
      if inS.getD v false then
        (List.range m).find? fun g =>
          let u := assign.getD g n
          raw.isHeavyAt v g && decide (u < n) && inS.getD u false &&
            (parent.getD u none).isSome
      else none

/-- Run `n` layer-relaxation steps of alternating-path BFS inside `inS` from `sources`. -/
def bfsParent (raw : RawHalfIntInstance) (assign : List ℕ) (inS sources : List Bool) :
    List (Option ℕ) :=
  (bfsStep raw assign inS)^[raw.numAgents] (bfsInit raw.numAgents raw.heavyTable.length sources)

/-- One backtracking step along `parent`: if `parent[cur] = some g` with `g < m`, transfer good `g`
to `cur` and step to its former owner `assign[g]`. -/
def bfsBacktrackStep (m : ℕ) (parent : List (Option ℕ)) (state : ℕ × List ℕ) : ℕ × List ℕ :=
  match parent.getD state.1 none with
  | none => state
  | some g =>
    if g < m then (state.2.getD g 0, listSetD 0 state.2 g state.1)
    else state

/-- Backtrack `n` steps from `target` along `parent` to flip heavy goods along the BFS path. -/
def bfsAugment (raw : RawHalfIntInstance) (assign : List ℕ) (parent : List (Option ℕ))
    (target : ℕ) : List ℕ :=
  ((bfsBacktrackStep raw.heavyTable.length parent)^[raw.numAgents] (target, assign)).2

theorem bfsInit_length (n m : ℕ) (sources : List Bool) :
    (bfsInit n m sources).length = n := by simp [bfsInit]

theorem bfsStep_length (raw : RawHalfIntInstance) (assign : List ℕ) (inS : List Bool)
    (parent : List (Option ℕ)) :
    (bfsStep raw assign inS parent).length = raw.numAgents := by simp [bfsStep]

theorem bfsStep_iter_length (raw : RawHalfIntInstance) (assign : List ℕ) (inS sources : List Bool)
    (k : ℕ) :
    ((bfsStep raw assign inS)^[k] (bfsInit raw.numAgents raw.heavyTable.length sources)).length =
      raw.numAgents := by
  induction k with
  | zero => exact bfsInit_length _ _ _
  | succ k _ => rw [Function.iterate_succ_apply']; exact bfsStep_length ..

theorem bfsStep_iter_entry_le (raw : RawHalfIntInstance) (assign : List ℕ)
    (inS sources : List Bool) (k : ℕ) :
    ∀ p ∈ (bfsStep raw assign inS)^[k] (bfsInit raw.numAgents raw.heavyTable.length sources),
      match p with | none => True | some g => g ≤ raw.heavyTable.length := by
  induction k with
  | zero =>
    intro p hp
    rcases List.mem_map.1 hp with ⟨v, _, rfl⟩
    split_ifs <;> simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro p hp
    rcases List.mem_map.1 hp with ⟨v, _, rfl⟩
    set prev := (bfsStep raw assign inS)^[k]
      (bfsInit raw.numAgents raw.heavyTable.length sources)
    cases hget : prev.getD v none with
    | some g =>
      have hv_lt : v < prev.length := by
        by_contra hge
        rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hge)] at hget
        exact absurd hget (by simp)
      rw [List.getD_eq_getElem _ _ hv_lt] at hget
      have hmem : some g ∈ prev := hget ▸ List.getElem_mem hv_lt
      exact ih (some g) hmem
    | none =>
      dsimp only
      split_ifs
      · cases hf : (List.range raw.heavyTable.length).find? _ with
        | none => trivial
        | some g =>
          have hmem := List.mem_of_find?_eq_some hf
          exact Nat.le_of_lt (List.mem_range.1 hmem)
      · trivial

theorem bfsStep_mono (raw : RawHalfIntInstance) (assign : List ℕ) (inS : List Bool)
    (parent : List (Option ℕ)) {v p : ℕ} (hv : v < raw.numAgents)
    (hp : parent.getD v none = some p) :
    (bfsStep raw assign inS parent).getD v none = some p := by
  dsimp only [bfsStep]
  rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_map, List.getElem_range, hp]

theorem bfsStep_iter_mono (raw : RawHalfIntInstance) (assign : List ℕ)
    (inS sources : List Bool) {j k v p : ℕ} (hjk : j ≤ k) (hv : v < raw.numAgents)
    (hp : ((bfsStep raw assign inS)^[j]
      (bfsInit raw.numAgents raw.heavyTable.length sources)).getD v none = some p) :
    ((bfsStep raw assign inS)^[k]
      (bfsInit raw.numAgents raw.heavyTable.length sources)).getD v none = some p := by
  induction hjk with
  | refl => exact hp
  | @step m _ ih =>
    rw [Function.iterate_succ_apply']
    exact bfsStep_mono raw assign inS _ hv ih

/-- **Completeness of `bfsParent`**: if `t` is reachable from a source `s` via alternating heavy
edges inside `S` (`inS`), then `(bfsParent raw assign inS sources).getD t none` is `some _`. -/
theorem bfsParent_isSome_of_reachableIn {raw : RawHalfIntInstance} (hq : 1 ≤
    raw.q) {assign : List ℕ}
    (hv : raw.IsValidAssign assign) (inS sources : List Bool)
    (S : Finset (Fin raw.numAgents))
    (hS : ∀ v : Fin raw.numAgents, v ∈ S ↔ inS.getD v.1 false = true)
    {s t : Fin raw.numAgents} (hs_src : sources.getD s.1 false = true)
    (hreach : (raw.toHeavyAlloc hq hv).ReachableIn S s t) :
    ((bfsParent raw assign inS sources).getD t.1 none).isSome = true := by
  -- Extract a simple path (`List.Nodup`) of length `≤ n` via `Relation.ReflTransGen`!
  set H := raw.toHeavyAlloc hq hv
  have hlen_path : ∀ k, ∀ w : Fin raw.numAgents,
      (∃ l : List (Fin raw.numAgents), l.Nodup ∧ l.length ≤ k + 1 ∧
        (∃ hne : l ≠ [], l.head hne = s ∧ l.getLast hne = w) ∧
        ∀ idx (hi : idx + 1 < l.length), H.StepIn S l[idx] l[idx + 1]) →
      (((bfsStep raw assign inS)^[k]
        (bfsInit raw.numAgents raw.heavyTable.length sources)).getD w.1 none).isSome = true := by
    intro k
    induction k with
    | zero =>
      intro w ⟨l, _, hlen, ⟨hne, hhd, hlast⟩, _⟩
      have hlen1 : l.length = 1 := by
        have := List.length_pos_of_ne_nil hne; omega
      have hsw : s = w := by
        rw [← hhd, ← hlast]
        rcases l with _ | ⟨x, r | _⟩
        · exact absurd rfl hne
        · rfl
        · simp at hlen1
      subst hsw
      rw [Function.iterate_zero_apply, bfsInit,
        List.getD_eq_getElem _ _ (by simp [s.2]), List.getElem_map, List.getElem_range]
      simp only [hs_src, ↓reduceIte, Option.isSome_some]
    | succ k ih =>
      intro w ⟨l, hnd, hlen, ⟨hne, hhd, hlast⟩, hsteps⟩
      by_cases hshort : l.length ≤ k + 1
      · have hprev := ih w ⟨l, hnd, hshort, ⟨hne, hhd, hlast⟩, hsteps⟩
        cases hp : ((bfsStep raw assign inS)^[k]
            (bfsInit raw.numAgents raw.heavyTable.length sources)).getD w.1 none with
        | none => rw [hp] at hprev; simp at hprev
        | some p =>
          rw [Function.iterate_succ_apply', bfsStep_mono raw assign inS _ w.2 hp]; rfl
      · have hlen_ge : 2 ≤ l.length := by omega
        set u := l[l.length - 2]'(by omega)
        have hlast_eq : l[l.length - 1]'(by omega) = w := by
          rw [← List.getLast_eq_getElem hne]; exact hlast
        have hstep_uw : H.StepIn S u w := by
          have := hsteps (l.length - 2) (by omega)
          have hidx : l.length - 2 + 1 = l.length - 1 := by omega
          simpa only [hidx, hlast_eq] using this
        have hprev_u : (((bfsStep raw assign inS)^[k]
            (bfsInit raw.numAgents raw.heavyTable.length sources)).getD u.1 none).isSome =
              true := by
          refine ih u ⟨l.take (l.length - 1), hnd.take, by simp; omega, ?_, ?_⟩
          · have hne' : l.take (l.length - 1) ≠ [] := by
              intro h; have := congrArg List.length h; simp at this; omega
            refine ⟨hne', ?_, ?_⟩
            · rw [List.head_eq_getElem_zero, List.getElem_take, ← List.head_eq_getElem_zero hne]
              exact hhd
            · rw [List.getLast_eq_getElem hne', List.getElem_take]
              simp only [List.length_take, Nat.min_eq_left (by omega : l.length - 1 ≤ l.length)]
              rfl
          · intro idx hi
            simp only [List.length_take, Nat.min_eq_left (by omega : l.length - 1 ≤ l.length)] at hi
            simp only [List.getElem_take]
            exact hsteps idx (by omega)
        rw [Function.iterate_succ_apply']
        set prev := (bfsStep raw assign inS)^[k]
          (bfsInit raw.numAgents raw.heavyTable.length sources)
        rw [bfsStep, List.getD_eq_getElem _ _ (by simp [w.2]), List.getElem_map, List.getElem_range]
        cases hpw : prev.getD w.1 none with
        | some p => rfl
        | none =>
          obtain ⟨huS, hwS, g, hown, hhv⟩ := hstep_uw
          have hw_inS : inS.getD w.1 false = true := (hS w).1 hwS
          have hu_inS : inS.getD u.1 false = true := (hS u).1 huS
          simp only [hw_inS, ↓reduceIte]
          have hg_own : assign.getD g.1.1 raw.numAgents = u.1 := congrArg Fin.val hown
          have hhv' : raw.isHeavyAt w.1 g.1.1 = true := hhv
          have hex : ∃ g' ∈ List.range raw.heavyTable.length,
              (let u' := assign.getD g' raw.numAgents
               raw.isHeavyAt w.1 g' && decide (u' < raw.numAgents) && inS.getD u' false &&
                 (prev.getD u' none).isSome) = true :=
            ⟨g.1.1, List.mem_range.2 g.1.2, by
              dsimp only
              rw [hg_own, hhv', decide_eq_true u.2, hu_inS, hprev_u]; rfl⟩
          cases hf : (List.range raw.heavyTable.length).find? _ with
          | some _ => rfl
          | none =>
            obtain ⟨g', hg'm, hg'p⟩ := hex
            have hfn := List.find?_eq_none.1 hf g' hg'm
            rw [hg'p] at hfn; exact absurd rfl hfn
  -- Extract a shortest (`List.Nodup`) path from `hreach` by minimal-length path!
  have hex_path : ∃ l : List (Fin raw.numAgents),
      (∃ hne : l ≠ [], l.head hne = s ∧ l.getLast hne = t) ∧
      ∀ idx (hi : idx + 1 < l.length), H.StepIn S l[idx] l[idx + 1] := by
    induction hreach with
    | refl => exact ⟨[s], ⟨by simp, rfl, rfl⟩, fun idx hi => by simp at hi⟩
    | @tail b c _ hstep ih =>
      obtain ⟨l, ⟨hne, hhd, hlast⟩, hst⟩ := ih
      refine ⟨l ++ [c], ⟨by simp, ?_, by simp⟩, ?_⟩
      · rw [List.head_append_of_ne_nil hne]; exact hhd
      · intro idx hi
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hlt : idx + 1 < l.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
          exact hst idx hlt
        · have hidx : idx = l.length - 1 := by omega
          have h1 : (l ++ [c])[idx]'(by simp; omega) = b := by
            rw [List.getElem_append_left (by omega)]
            simpa only [hidx, ← List.getLast_eq_getElem hne] using hlast
          have h2 : (l ++ [c])[idx + 1]'(by simp; omega) = c := by
            rw [List.getElem_append_right (by omega)]
            have : idx + 1 - l.length = 0 := by omega
            simp [this]
          rw [h1, h2]; exact hstep
  -- Shortcut any repeated vertex to get a `Nodup` path (length `≤ n`).
  have hex_nodup : ∃ l : List (Fin raw.numAgents), l.Nodup ∧
      (∃ hne : l ≠ [], l.head hne = s ∧ l.getLast hne = t) ∧
      ∀ idx (hi : idx + 1 < l.length), H.StepIn S l[idx] l[idx + 1] := by
    classical
    let P (k : ℕ) : Prop := ∃ l : List (Fin raw.numAgents), l.length = k ∧
      (∃ hne : l ≠ [], l.head hne = s ∧ l.getLast hne = t) ∧
      ∀ idx (hi : idx + 1 < l.length), H.StepIn S l[idx] l[idx + 1]
    obtain ⟨l₀, h₀⟩ := hex_path
    have hex_k : ∃ k, P k := ⟨l₀.length, l₀, rfl, h₀⟩
    obtain ⟨k, ⟨l, hlk, ⟨hne, hhd, hlast⟩, hst⟩, hmin⟩ :
        ∃ k, P k ∧ ∀ j < k, ¬ P j := by
      have aux : ∀ m, P m → ∃ k, P k ∧ ∀ j < k, ¬ P j := fun m => by
        induction m using Nat.strong_induction_on with
        | ind m ih =>
          intro hm
          by_cases hex : ∃ j < m, P j
          · obtain ⟨j, hjm, hj⟩ := hex; exact ih j hjm hj
          · push Not at hex; exact ⟨m, hm, hex⟩
      exact aux l₀.length ⟨l₀, rfl, h₀⟩
    refine ⟨l, ?_, ⟨hne, hhd, hlast⟩, hst⟩
    by_contra hdup
    rw [List.nodup_iff_injective_getElem] at hdup
    unfold Function.Injective at hdup
    push Not at hdup
    obtain ⟨⟨p, hp⟩, ⟨q, hq⟩, hpq_eq, hpq_ne⟩ := hdup
    wlog hpq : p < q generalizing p q
    · exact this q hq p hp hpq_eq.symm (Ne.symm hpq_ne)
        (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hpq) (fun h => hpq_ne (Fin.ext h.symm)))
    let l' := l.take (p + 1) ++ l.drop (q + 1)
    have hlen' : l'.length < l.length := by simp [l']; omega
    have hne' : l' ≠ [] := by
      intro h; have := congrArg List.length h
      simp only [l', List.length_append, List.length_take, List.length_drop,
        List.length_nil] at this
      omega
    refine hmin l'.length (hlk ▸ hlen') ⟨l', rfl, ⟨hne', ?_, ?_⟩, ?_⟩
    · rw [List.head_eq_getElem_zero, List.getElem_append_left (by simp; omega),
        List.getElem_take, ← List.head_eq_getElem_zero hne]; exact hhd
    · by_cases hq_last : q + 1 = l.length
      · have hdrop : l.drop (q + 1) = [] := List.drop_eq_nil_of_le (by omega)
        have hlast' : l'.getLast hne' = l[p]'hp := by
          simp only [l', hdrop, List.append_nil, List.getLast_eq_getElem, List.length_take,
            Nat.min_eq_left (by omega : p + 1 ≤ l.length), List.getElem_take, Nat.add_sub_cancel]
        have hpq_eq' : l[p]'hp = l[q]'hq := hpq_eq
        have hq_eq : q = l.length - 1 := by omega
        rw [hlast', hpq_eq', ← hlast, List.getLast_eq_getElem hne]; congr 1
      · have hdrop_ne : l.drop (q + 1) ≠ [] := by
          intro h; have := congrArg List.length h; simp at this; omega
        rw [List.getLast_append_of_ne_nil _ hdrop_ne, List.getLast_drop hdrop_ne]; exact hlast
    · intro idx hi
      have ht_len : (l.take (p + 1)).length = p + 1 := by simp; omega
      by_cases h1 : idx + 1 < p + 1
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
          List.getElem_take, List.getElem_take]
        exact hst idx (by omega)
      · by_cases h2 : idx = p
        · have h_l : l'[idx]'(by omega) = l[p]'hp := by
            rw [List.getElem_append_left (by omega), List.getElem_take]; congr 1
          have h_r : l'[idx + 1]'hi = l[q + 1]'(by simp [l'] at hi; omega) := by
            rw [List.getElem_append_right (by omega), List.getElem_drop]
            congr 1; omega
          rw [h_l, h_r, hpq_eq]
          exact hst q (by simp [l'] at hi; omega)
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
            List.getElem_drop, List.getElem_drop]
          have hstep := hst (q + 1 + (idx - (p + 1))) (by simp [l'] at hi; omega)
          have h1 : q + 1 + (idx - (l.take (p + 1)).length) = q + 1 + (idx - (p + 1)) := by
            rw [ht_len]
          have h2 :
              q + 1 + (idx + 1 - (l.take (p + 1)).length) = q + 1 + (idx - (p + 1)) + 1 := by
            rw [ht_len]; omega
          simpa only [h1, h2] using hstep
  obtain ⟨l, hnd, hends, hsteps⟩ := hex_nodup
  have hlen_le : l.length ≤ raw.numAgents := by
    have := List.Nodup.length_le_card hnd
    simpa using this
  have hn_pos : 0 < raw.numAgents := Fin.pos s
  have hprev := hlen_path (raw.numAgents - 1) t ⟨l, hnd, by omega, hends, hsteps⟩
  cases hp : ((bfsStep raw assign inS)^[raw.numAgents - 1]
      (bfsInit raw.numAgents raw.heavyTable.length sources)).getD t.1 none with
  | none => rw [hp] at hprev; simp at hprev
  | some p =>
    have hmon := bfsStep_iter_mono raw assign inS sources
      (show raw.numAgents - 1 ≤ raw.numAgents by omega) t.2 hp
    rw [bfsParent, hmon]; rfl

/-- **Reverse soundness of `bfsParent`**: any agent `t` discovered by `bfsParent` inside `S` is
reachable via `HeavyAlloc.ReachableIn S` from some source `s` (and if `t` is not a source, then
`s ∈ S`). -/
theorem bfsParent_reachable_of_isSome {raw : RawHalfIntInstance} (hq : 1 ≤ raw.q) {assign : List ℕ}
    (hv : raw.IsValidAssign assign) (inS sources : List Bool)
    (S : Finset (Fin raw.numAgents))
    (hS : ∀ v : Fin raw.numAgents, v ∈ S ↔ inS.getD v.1 false = true)
    {t : Fin raw.numAgents}
    (hreach : ((bfsParent raw assign inS sources).getD t.1 none).isSome = true) :
    ∃ s : Fin raw.numAgents, sources.getD s.1 false = true ∧
      (raw.toHeavyAlloc hq hv).ReachableIn S s t := by
  have hind : ∀ k (w : Fin raw.numAgents),
      (((bfsStep raw assign inS)^[k]
        (bfsInit raw.numAgents raw.heavyTable.length sources)).getD w.1 none).isSome = true →
      ∃ s : Fin raw.numAgents, sources.getD s.1 false = true ∧
        (raw.toHeavyAlloc hq hv).ReachableIn S s w := by
    intro k
    induction k with
    | zero =>
      intro w hw
      rw [Function.iterate_zero_apply, bfsInit,
        List.getD_eq_getElem _ _ (by simp [w.2]), List.getElem_map, List.getElem_range] at hw
      cases hs : sources.getD w.1 false
      · rw [hs] at hw; simp at hw
      · exact ⟨w, hs, Relation.ReflTransGen.refl⟩
    | succ k ih =>
      intro w hw
      rw [Function.iterate_succ_apply'] at hw
      set prev := (bfsStep raw assign inS)^[k]
        (bfsInit raw.numAgents raw.heavyTable.length sources)
      rw [bfsStep, List.getD_eq_getElem _ _ (by simp [w.2]), List.getElem_map,
        List.getElem_range] at hw
      cases hpw : prev.getD w.1 none with
      | some p => exact ih w (by rw [hpw]; rfl)
      | none =>
        rw [hpw] at hw; dsimp only at hw
        cases hin : inS.getD w.1 false
        · rw [hin] at hw; simp at hw
        · rw [hin] at hw; simp only [↓reduceIte] at hw
          cases hf : (List.range raw.heavyTable.length).find? _ with
          | none => rw [hf] at hw; simp at hw
          | some g =>
            have hg_lt : g < raw.heavyTable.length :=
              List.mem_range.1 (List.mem_of_find?_eq_some hf)
            have hpred := List.find?_some hf
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
            let u : Fin raw.numAgents := ⟨assign.getD g raw.numAgents, hpred.1.1.2⟩
            obtain ⟨s, hs_src, hsu⟩ := ih u hpred.2
            have hhg : (raw.toHalfIntInstance hq).IsHeavyGood ⟨g, hg_lt⟩ := ⟨w, hpred.1.1.1⟩
            have hstep : (raw.toHeavyAlloc hq hv).StepIn S u w :=
              ⟨(hS u).2 hpred.1.2, (hS w).2 hin, ⟨⟨g, hg_lt⟩, hhg⟩, rfl, hpred.1.1.1⟩
            exact ⟨s, hs_src, Relation.ReflTransGen.tail hsu hstep⟩
  exact hind raw.numAgents t hreach

/-- **Soundness of `bfsAugment`**: if `t < n` is discovered by `bfsParent` and is not itself a
source, then `bfsAugment` produces a valid assignment `assign'` that preserves all light goods and
all heavy goods owned outside `S`, and shifts heavy degree by `-1` at some source `s ∈ S` (`s ≠ t`)
and `+1` at `t` (leaving all other agents' heavy degrees unchanged). -/
theorem bfsAugment_spec {raw : RawHalfIntInstance} {assign : List ℕ}
    (hv : raw.IsValidAssign assign) (inS sources : List Bool)
    {t : ℕ} (ht : t < raw.numAgents) (ht_not_src : sources.getD t false = false)
    (hreach : ((bfsParent raw assign inS sources).getD t none).isSome = true) :
    let assign' := bfsAugment raw assign (bfsParent raw assign inS sources) t
    raw.IsValidAssign assign' ∧
    (∀ g < raw.heavyTable.length, raw.isHeavyGoodAt g = false →
      assign'.getD g raw.numAgents = assign.getD g raw.numAgents) ∧
    (∀ g < raw.heavyTable.length, inS.getD (assign.getD g raw.numAgents) false = false →
      assign'.getD g raw.numAgents = assign.getD g raw.numAgents) ∧
    (∃ s < raw.numAgents, s ≠ t ∧ sources.getD s false = true ∧ inS.getD s false = true ∧
      raw.hdegAt assign' s + 1 = raw.hdegAt assign s ∧
      raw.hdegAt assign' t = raw.hdegAt assign t + 1 ∧
      ∀ v < raw.numAgents, v ≠ s → v ≠ t → raw.hdegAt assign' v = raw.hdegAt assign v) := by
  set n := raw.numAgents
  set m := raw.heavyTable.length
  set P : ℕ → List (Option ℕ) :=
    fun k => (bfsStep raw assign inS)^[k] (bfsInit n m sources)
  set parent := bfsParent raw assign inS sources
  have hP_n : P n = parent := rfl
  -- Minimal discovery layer for any vertex `v < n` with `(P k).getD v none` being `some _`.
  have hex_first : ∀ k v, v < n → ((P k).getD v none).isSome = true →
      ∃ d ≤ k, ((P d).getD v none).isSome = true ∧
        ∀ j < d, (P j).getD v none = none := by
    intro k v hv hk
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hex : ∃ j < k, ((P j).getD v none).isSome = true
      · obtain ⟨j, hjk, hj⟩ := hex
        obtain ⟨d, hdj, hd, hmin⟩ := ih j hjk hj
        exact ⟨d, le_trans hdj (Nat.le_of_lt hjk), hd, hmin⟩
      · push Not at hex
        exact ⟨k, le_rfl, hk, fun j hjk => Option.not_isSome_iff_eq_none.1 (by
          have := hex j hjk; cases h : (P j).getD v none <;> simp_all)⟩
  -- What a first-discovery layer `d` tells us about `parent.getD v none`:
  have hlayer_prop : ∀ v d, v < n → d ≤ n → ((P d).getD v none).isSome = true →
      (∀ j < d, (P j).getD v none = none) →
      (d = 0 ∧ parent.getD v none = some m ∧ sources.getD v false = true) ∨
      (0 < d ∧ ∃ g < m, parent.getD v none = some g ∧ raw.isHeavyAt v g = true ∧
        inS.getD v false = true ∧ assign.getD g n < n ∧ inS.getD (assign.getD g n) false = true ∧
        ((P (d - 1)).getD (assign.getD g n) none).isSome = true) := by
    intro v d hv hdn hd hmin
    cases d with
    | zero =>
      left
      have h0 : (P 0).getD v none = if sources.getD v false then some m else none := by
        dsimp only [P]
        rw [Function.iterate_zero_apply, bfsInit, List.getD_eq_getElem _ _ (by simp [hv]),
          List.getElem_map, List.getElem_range]
      cases hs : sources.getD v false
      · rw [hs] at h0; simp only [Bool.false_eq_true, ↓reduceIte] at h0
        rw [h0] at hd; simp at hd
      · rw [hs] at h0; simp only [↓reduceIte] at h0
        exact ⟨rfl, bfsStep_iter_mono raw assign inS sources (Nat.zero_le n) hv h0, rfl⟩
    | succ d' =>
      right
      have hprev_none : (P d').getD v none = none := hmin d' (Nat.lt_succ_self d')
      have hstep_eq : (P (d' + 1)).getD v none =
          if inS.getD v false then
            (List.range m).find? fun g =>
              let u := assign.getD g n
              raw.isHeavyAt v g && decide (u < n) && inS.getD u false &&
                ((P d').getD u none).isSome
          else none := by
        dsimp only [P]
        rw [Function.iterate_succ_apply', bfsStep, List.getD_eq_getElem _ _ (by simp [n, hv]),
          List.getElem_map, List.getElem_range]
        dsimp only [P] at hprev_none
        rw [hprev_none]
      cases hin : inS.getD v false
      · rw [hin] at hstep_eq; simp only [Bool.false_eq_true, ↓reduceIte] at hstep_eq
        rw [hstep_eq] at hd; simp at hd
      · rw [hin] at hstep_eq; simp only [↓reduceIte] at hstep_eq
        cases hf : (List.range m).find? _ with
        | none => rw [hf] at hstep_eq; rw [hstep_eq] at hd; simp at hd
        | some g =>
          rw [hf] at hstep_eq
          have hg_lt : g < m := List.mem_range.1 (List.mem_of_find?_eq_some hf)
          have hpred := List.find?_some hf
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
          have hpar_g : parent.getD v none = some g :=
            bfsStep_iter_mono raw assign inS sources hdn hv hstep_eq
          exact ⟨Nat.succ_pos d', g, hg_lt, hpar_g, hpred.1.1.1, rfl, hpred.1.1.2, hpred.1.2,
            hpred.2⟩
  -- Key lemma: updating a single heavy good `g` from `u` to `v` changes `hdegAt` by `-1/+1/0`.
  have hset_hdeg (cur : List ℕ) (hlen : cur.length = m) {g u v : ℕ} (hg : g < m)
      (hhg : raw.isHeavyGoodAt g = true) (hown : cur.getD g n = u) (hu : u < n) (hv_lt : v < n)
      (huv : u ≠ v) (w : ℕ) :
      raw.hdegAt (listSetD 0 cur g v) w =
        if w = v then raw.hdegAt cur v + 1
        else if w = u then raw.hdegAt cur u - 1
        else raw.hdegAt cur w := by
    have hcur_eq (j : ℕ) (hj : j < m) :
        (listSetD 0 cur g v).getD j n = if j = g then v else cur.getD j n := by
      have hj' : j < cur.length := hlen.symm ▸ hj
      rw [List.getD_eq_getElem _ _ (by rw [listSetD_length]; exact hj'),
        List.getD_eq_getElem _ _ hj']
      have := listSetD_getD 0 cur g v hj'
      rw [List.getD_eq_getElem _ _ (by rw [listSetD_length]; exact hj'),
        List.getD_eq_getElem _ _ hj'] at this
      exact this
    have hcount_eq (a : ℕ) :
        raw.hdegAt (listSetD 0 cur g v) a =
          ((Finset.range m).filter fun j =>
            raw.isHeavyGoodAt j = true ∧ (if j = g then v else cur.getD j n) = a).card := by
      simp only [RawHalfIntInstance.hdegAt_eq_countP]
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
      congr 1; ext j
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_filter,
        Finset.mem_range, Bool.and_eq_true, beq_iff_eq]
      exact ⟨fun ⟨hj, hh, hq⟩ => ⟨hj, hh, by rwa [← hcur_eq j hj]⟩,
        fun ⟨hj, hh, hq⟩ => ⟨hj, hh, by rwa [hcur_eq j hj]⟩⟩
    have hcount_cur (a : ℕ) :
        raw.hdegAt cur a =
          ((Finset.range m).filter fun j =>
            raw.isHeavyGoodAt j = true ∧ cur.getD j n = a).card := by
      simp only [RawHalfIntInstance.hdegAt_eq_countP]
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
      congr 1; ext j
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_filter,
        Finset.mem_range, Bool.and_eq_true, beq_iff_eq]
      exact Iff.rfl
    by_cases hwv : w = v
    · subst hwv; simp only [↓reduceIte, hcount_eq, hcount_cur]
      have hset : (Finset.range m).filter (fun j =>
          raw.isHeavyGoodAt j = true ∧ (if j = g then w else cur.getD j n) = w) =
          insert g ((Finset.range m).filter fun j =>
            raw.isHeavyGoodAt j = true ∧ cur.getD j n = w) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
        by_cases hjg : j = g
        · subst hjg; simp [hg, hhg]
        · simp [hjg]
      have hnot : g ∉ (Finset.range m).filter fun j =>
          raw.isHeavyGoodAt j = true ∧ cur.getD j n = w := by
        simp only [Finset.mem_filter, Finset.mem_range]; rintro ⟨_, _,
          h⟩; exact huv (hown.symm.trans h)
      rw [hset, Finset.card_insert_of_notMem hnot]
    · by_cases hwu : w = u
      · subst hwu; simp only [hwv, ↓reduceIte, hcount_eq, hcount_cur]
        have hset : (Finset.range m).filter (fun j =>
            raw.isHeavyGoodAt j = true ∧ (if j = g then v else cur.getD j n) = w) =
            ((Finset.range m).filter fun j =>
              raw.isHeavyGoodAt j = true ∧ cur.getD j n = w).erase g := by
          ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
          by_cases hjg : j = g
          · subst hjg; simp [huv.symm]
          · simp [hjg]
        have hmem : g ∈ (Finset.range m).filter fun j =>
            raw.isHeavyGoodAt j = true ∧ cur.getD j n = w :=
          Finset.mem_filter.2 ⟨Finset.mem_range.2 hg, hhg, hown⟩
        rw [hset, Finset.card_erase_of_mem hmem]
      · simp only [hwv, hwu, ↓reduceIte, hcount_eq, hcount_cur]
        congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_range]
        by_cases hjg : j = g
        · subst hjg; simp only [↓reduceIte]
          exact ⟨fun ⟨_, _, h⟩ => absurd h.symm hwv,
            fun ⟨_, _, h⟩ => absurd (hown.symm.trans h).symm hwu⟩
        · simp [hjg]
  -- Strong induction on discovery layer `d` of `curV`!
  have hbt_ind : ∀ d, ∀ (steps : ℕ) (curV : ℕ) (curA : List ℕ),
      d ≤ steps → d ≤ n → curV < n →
      ((P d).getD curV none).isSome = true →
      (∀ j < d, (P j).getD curV none = none) →
      raw.IsValidAssign curA →
      (∀ g < m, ((P (d - 1)).getD (assign.getD g n) none).isSome = true →
        curA.getD g n = assign.getD g n) →
      let res := (bfsBacktrackStep m parent)^[steps] (curV, curA)
      raw.IsValidAssign res.2 ∧
      (∀ g < m, raw.isHeavyGoodAt g = false → res.2.getD g n = curA.getD g n) ∧
      (∀ g < m, inS.getD (assign.getD g n) false = false → res.2.getD g n = curA.getD g n) ∧
      (d = 0 → res.2 = curA) ∧
      (0 < d → ∃ s < n, s ≠ curV ∧ sources.getD s false = true ∧ inS.getD s false = true ∧
        raw.hdegAt res.2 s + 1 = raw.hdegAt curA s ∧
        raw.hdegAt res.2 curV = raw.hdegAt curA curV + 1 ∧
        ∀ v < n, v ≠ s → v ≠ curV → raw.hdegAt res.2 v = raw.hdegAt curA v) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro steps curV curA hds hdn hcurV hd hmin hvalid hagree
      rcases hlayer_prop curV d hcurV hdn hd hmin with
        ⟨rfl, hpar_m, hsrc⟩ | ⟨hd_pos, g, hg_lt, hpar_g, hhv_g, hin_curV, hu_lt, hu_inS, hu_prev⟩
      · -- `d = 0`: `parent[curV] = some m`, so `bfsBacktrackStep` is a no-op for all `steps`!
        have hfix : ∀ k, (bfsBacktrackStep m parent)^[k] (curV, curA) = (curV, curA) := by
          intro k
          induction k with
          | zero => rfl
          | succ k ihk =>
            rw [Function.iterate_succ_apply', ihk]
            dsimp only [bfsBacktrackStep]; rw [hpar_m]; simp
        rw [hfix steps]
        exact ⟨hvalid, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl,
          fun h => absurd h (by omega)⟩
      · -- `d > 0`: step once from `(curV, curA)` to `(u, curA[g := curV])`, then apply IH!
        set u := assign.getD g n
        have hcurA_g : curA.getD g n = u := hagree g hg_lt hu_prev
        have hcurA_g0 : curA.getD g 0 = u := by
          rw [List.getD_eq_getElem _ _ (hvalid.1.symm ▸ hg_lt)]
          rw [List.getD_eq_getElem _ _ (hvalid.1.symm ▸ hg_lt)] at hcurA_g
          exact hcurA_g
        have hhg_g : raw.isHeavyGoodAt g = true := by
          simp only [RawHalfIntInstance.isHeavyGoodAt_eq, List.any_eq_true, List.mem_range]
          exact ⟨curV, hcurV, hhv_g⟩
        have hne_u : u ≠ curV := by
          intro heq
          have := hmin (d - 1) (by omega)
          rw [heq] at hu_prev; rw [this] at hu_prev; simp at hu_prev
        -- Discover minimal layer `d' ≤ d - 1` of `u`.
        obtain ⟨d', hd'_le, hd'_some, hd'_min⟩ := hex_first (d - 1) u hu_lt hu_prev
        set curA1 := listSetD 0 curA g curV
        have hstep1 : bfsBacktrackStep m parent (curV, curA) = (u, curA1) := by
          dsimp only [bfsBacktrackStep]; rw [hpar_g]; simp only [hg_lt, ↓reduceIte, hcurA_g0, curA1]
        have hsteps_pos : 0 < steps := by omega
        have hiter_eq : (bfsBacktrackStep m parent)^[steps] (curV, curA) =
            (bfsBacktrackStep m parent)^[steps - 1] (u, curA1) := by
          conv_lhs => rw [show steps = (steps - 1) + 1 by omega, Function.iterate_succ_apply]
          rw [hstep1]
        have hcurA1_get (j : ℕ) (hj : j < m) :
            curA1.getD j n = if j = g then curV else curA.getD j n := by
          have hj' : j < curA.length := hvalid.1.symm ▸ hj
          have h1 := listSetD_getD 0 curA g curV hj'
          rw [List.getD_eq_getElem _ _ (by rw [listSetD_length]; exact hj'),
            List.getD_eq_getElem _ _ hj'] at h1
          rw [List.getD_eq_getElem _ _ (by simp only [curA1, listSetD_length]; exact hj'),
            List.getD_eq_getElem _ _ hj']
          exact h1
        have hvalid1 : raw.IsValidAssign curA1 := by
          refine ⟨by rw [listSetD_length, hvalid.1], fun j hj => ?_, fun j hj hhj => ?_⟩
          · rw [hcurA1_get j hj]; split_ifs
            · exact hcurV
            · exact hvalid.2.1 j hj
          · rw [hcurA1_get j hj]; split_ifs with hjg
            · subst hjg; exact hhv_g
            · exact hvalid.2.2 j hj hhj
        -- Actually handle `d' = 0` separately (so `hagree1` isn't tripped by `0 - 1 = 0`!)!
        have h1_hdeg := hset_hdeg curA hvalid.1 hg_lt hhg_g hcurA_g hu_lt hcurV hne_u
        have h1_pos_u : 0 < raw.hdegAt curA u := by
          simp only [RawHalfIntInstance.hdegAt_eq_countP]
          rw [List.countP_pos_iff]
          exact ⟨g, List.mem_range.2 hg_lt, by rw [hhg_g, hcurA_g]; simp⟩
        by_cases hd'0 : d' = 0
        · subst hd'0
          rcases hlayer_prop u 0 hu_lt (Nat.zero_le n) hd'_some hd'_min with
            ⟨_, hpar_um, hu_src⟩ | ⟨h0, _⟩
          · have hfix : ∀ k, (bfsBacktrackStep m parent)^[k] (u, curA1) = (u, curA1) := by
              intro k; induction k with
              | zero => rfl
              | succ k ihk =>
                rw [Function.iterate_succ_apply', ihk]
                dsimp only [bfsBacktrackStep]; rw [hpar_um]; simp
            rw [hiter_eq, hfix (steps - 1)]
            refine ⟨hvalid1, fun j hj hnh => ?_, fun j hj hnotS => ?_, fun h => by omega,
              fun _ => ⟨u, hu_lt, hne_u, hu_src, hu_inS, ?_, ?_, ?_⟩⟩
            · rw [hcurA1_get j hj]; split_ifs with hjg
              · subst hjg; rw [hhg_g] at hnh; exact absurd hnh (by simp)
              · rfl
            · rw [hcurA1_get j hj]; split_ifs with hjg
              · subst hjg; rw [hu_inS] at hnotS; exact absurd hnotS (by simp)
              · rfl
            · have h1 := h1_hdeg u; simp only [hne_u, ↓reduceIte] at h1
              change raw.hdegAt curA1 u + 1 = raw.hdegAt curA u; rw [show curA1 = _ from rfl, h1]
              omega
            · have h1 := h1_hdeg curV; simp only [↓reduceIte] at h1; exact h1
            · intro v _ hvu hvcur
              have h1 := h1_hdeg v; simp only [hvcur, hvu, ↓reduceIte] at h1; exact h1
          · omega
        · -- `0 < d' < d`: apply IH to `(d', steps - 1, u, curA1)`!
          have hagree1' : ∀ j < m, ((P (d' - 1)).getD (assign.getD j n) none).isSome = true →
              curA1.getD j n = assign.getD j n := by
            intro j hj hj_some
            have hj_ne : j ≠ g := by
              intro heq; subst heq
              have hnone := hd'_min (d' - 1) (by omega)
              rw [hnone] at hj_some; simp at hj_some
            rw [hcurA1_get j hj]; simp only [hj_ne, ↓reduceIte]
            have hmon : ((P (d - 1)).getD (assign.getD j n) none).isSome = true := by
              cases hp : (P (d' - 1)).getD (assign.getD j n) none with
              | none => rw [hp] at hj_some; simp at hj_some
              | some p =>
                rw [bfsStep_iter_mono raw assign inS sources (by omega : d' - 1 ≤ d - 1)
                  (hv.2.1 j hj) hp]; rfl
            exact hagree j hj hmon
          have hres := ih d' (by omega) (steps - 1) u curA1 (by omega) (by omega) hu_lt hd'_some
            hd'_min hvalid1 hagree1'
          rw [hiter_eq]
          obtain ⟨hval2, hlight2, hout2, _, hdeg2⟩ := hres
          obtain ⟨s, hs_lt, hsu, hs_src, hs_inS, hs_d, hu_d, hoth_d⟩ := hdeg2 (by omega)
          have hscurV : s ≠ curV := by
            intro heq; subst heq
            have h0 : ((P 0).getD s none).isSome = true := by
              dsimp only [P]
              rw [Function.iterate_zero_apply, bfsInit,
                List.getD_eq_getElem _ _ (by simp [n, hs_lt]), List.getElem_map, List.getElem_range]
              rw [hs_src]; rfl
            have hnone := hmin 0 hd_pos
            rw [hnone] at h0; simp at h0
          refine ⟨hval2, fun j hj hnh => ?_, fun j hj hnotS => ?_, fun h => by omega,
            fun _ => ⟨s, hs_lt, hscurV, hs_src, hs_inS, ?_, ?_, ?_⟩⟩
          · rw [hlight2 j hj hnh, hcurA1_get j hj]
            split_ifs with hjg
            · subst hjg; rw [hhg_g] at hnh; exact absurd hnh (by simp)
            · rfl
          · rw [hout2 j hj hnotS, hcurA1_get j hj]
            split_ifs with hjg
            · subst hjg; rw [hu_inS] at hnotS; exact absurd hnotS (by simp)
            · rfl
          · have h1 := h1_hdeg s; simp only [hscurV, hsu, ↓reduceIte] at h1
            change raw.hdegAt curA1 s = raw.hdegAt curA s at h1; omega
          · have h2 := hoth_d curV hcurV hscurV.symm hne_u.symm
            have h1 := h1_hdeg curV; simp only [↓reduceIte] at h1
            change raw.hdegAt curA1 curV = raw.hdegAt curA curV + 1 at h1; omega
          · intro v hv_lt hvs hvcur
            by_cases hvu : v = u
            · rw [hvu]
              have h1 := h1_hdeg u; simp only [hne_u, ↓reduceIte] at h1
              change raw.hdegAt curA1 u = raw.hdegAt curA u - 1 at h1; omega
            · have h2 := hoth_d v hv_lt hvs hvu
              have h1 := h1_hdeg v; simp only [hvcur, hvu, ↓reduceIte] at h1
              change raw.hdegAt curA1 v = raw.hdegAt curA v at h1; omega
  -- Apply `hbt_ind` to `t`!
  obtain ⟨dt, hdt_le, hdt_some, hdt_min⟩ := hex_first n t ht hreach
  have hdt_pos : 0 < dt := by
    by_contra h0
    have hdt0 : dt = 0 := by omega
    subst hdt0
    have h0' : (P 0).getD t none = none := by
      dsimp only [P]
      rw [Function.iterate_zero_apply, bfsInit,
        List.getD_eq_getElem _ _ (by simp [n, ht]), List.getElem_map, List.getElem_range]
      rw [ht_not_src]; rfl
    rw [h0'] at hdt_some; simp at hdt_some
  obtain ⟨hval, hlight, hout, _, hdeg⟩ :=
    hbt_ind dt n t assign hdt_le hdt_le ht hdt_some hdt_min hv (fun _ _ _ => rfl)
  exact ⟨hval, hlight, hout, hdeg hdt_pos⟩

/-- Size invariant for `bfsAugment`: preserves assignment length and entry upper bound `B`
whenever the target `t ≤ B`. -/
theorem bfsAugment_entries_le (raw : RawHalfIntInstance) (assign : List ℕ)
    (parent : List (Option ℕ)) (t B : ℕ)
    (hlen : assign.length = raw.heavyTable.length) (ht : t ≤ B)
    (hmem : ∀ x ∈ assign, x ≤ B) :
    (bfsAugment raw assign parent t).length = raw.heavyTable.length ∧
    ∀ x ∈ bfsAugment raw assign parent t, x ≤ B := by
  have hind : ∀ k,
      let st := (bfsBacktrackStep raw.heavyTable.length parent)^[k] (t, assign)
      st.2.length = raw.heavyTable.length ∧ st.1 ≤ B ∧ ∀ x ∈ st.2, x ≤ B := by
    intro k; induction k with
    | zero => exact ⟨hlen, ht, hmem⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases hst : (bfsBacktrackStep raw.heavyTable.length parent)^[k] (t, assign) with ⟨curV, curA⟩
      rw [hst] at ih
      obtain ⟨hl, h1, h2⟩ := ih
      dsimp only [bfsBacktrackStep]
      cases parent.getD curV none with
      | none => exact ⟨hl, h1, h2⟩
      | some g =>
        dsimp only; split_ifs
        · refine ⟨by rw [listSetD_length, hl], ?_, ?_⟩
          · by_cases hlt : g < curA.length
            · rw [List.getD_eq_getElem _ _ hlt]; exact h2 _ (List.getElem_mem hlt)
            · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]; exact Nat.zero_le _
          · intro x hx
            rcases mem_listSetD hx with rfl | hx'
            · exact h1
            · exact h2 x hx'
        · exact ⟨hl, h1, h2⟩
  exact ⟨(hind raw.numAgents).1, (hind raw.numAgents).2.2⟩

/-- `bfsStep` is computable in polynomial time. -/
theorem computableInPolyTime_bfsStep :
    ComputableInPolyTime
      (fun p : ((RawHalfIntInstance × List ℕ) × List Bool) × List (Option ℕ) =>
        bfsStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encRawHalfIntInstance (encList encUnary)) (encList encBool))
        (encList (encOption encUnary)))
      (encList (encOption encUnary)) := by
  unfold bfsStep
  let encPar := encPair (encPair encRawHalfIntInstance (encList encUnary)) (encList encBool)
  let encP := encPair encPar (encList (encOption encUnary))
  have hraw : ComputableInPolyTime
      (fun p : ((RawHalfIntInstance × List ℕ) × List Bool) × List (Option ℕ) => p.1.1.1) encP
      encRawHalfIntInstance :=
    (ComputableInPolyTime.fst encRawHalfIntInstance (encList encUnary)).comp
      ((ComputableInPolyTime.fst (encPair encRawHalfIntInstance (encList encUnary))
        (encList encBool)).comp (ComputableInPolyTime.fst encPar (encList (encOption encUnary))))
  have hass : ComputableInPolyTime
      (fun p : ((RawHalfIntInstance × List ℕ) × List Bool) × List (Option ℕ) => p.1.1.2) encP
      (encList encUnary) :=
    (ComputableInPolyTime.snd encRawHalfIntInstance (encList encUnary)).comp
      ((ComputableInPolyTime.fst (encPair encRawHalfIntInstance (encList encUnary))
        (encList encBool)).comp (ComputableInPolyTime.fst encPar (encList (encOption encUnary))))
  have hinS : ComputableInPolyTime
      (fun p : ((RawHalfIntInstance × List ℕ) × List Bool) × List (Option ℕ) => p.1.2) encP
      (encList encBool) :=
    (ComputableInPolyTime.snd (encPair encRawHalfIntInstance (encList encUnary))
      (encList encBool)).comp (ComputableInPolyTime.fst encPar (encList (encOption encUnary)))
  have hparent : ComputableInPolyTime
      (fun p : ((RawHalfIntInstance × List ℕ) × List Bool) × List (Option ℕ) => p.2) encP
      (encList (encOption encUnary)) :=
    ComputableInPolyTime.snd encPar (encList (encOption encUnary))
  apply ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.range.comp (computableInPolyTime_rawNumAgents.comp hraw))
  let encQ := encPair encP encUnary
  have hraw' := hraw.comp (ComputableInPolyTime.fst encP encUnary)
  have hass' := hass.comp (ComputableInPolyTime.fst encP encUnary)
  have hinS' := hinS.comp (ComputableInPolyTime.fst encP encUnary)
  have hpar' := hparent.comp (ComputableInPolyTime.fst encP encUnary)
  have hv : ComputableInPolyTime
      (fun q : (((RawHalfIntInstance × List ℕ) × List Bool) × List (Option ℕ)) × ℕ => q.2)
      encQ encUnary :=
    ComputableInPolyTime.snd encP encUnary
  have hgetP : ComputableInPolyTime
      (fun q : (((RawHalfIntInstance × List ℕ) × List Bool) × List (Option ℕ)) × ℕ =>
        q.1.2.getD q.2 none) encQ (encOption encUnary) :=
    (ComputableInPolyTime.listGetD (encA := encOption encUnary) none).comp (hpar'.prod hv)
  have hfind : ComputableInPolyTime
      (fun q : (((RawHalfIntInstance × List ℕ) × List Bool) × List (Option ℕ)) × ℕ =>
        (List.range q.1.1.1.1.heavyTable.length).find? fun g =>
          let u := q.1.1.1.2.getD g q.1.1.1.1.numAgents
          q.1.1.1.1.isHeavyAt q.2 g && decide (u < q.1.1.1.1.numAgents) &&
            q.1.1.2.getD u false && (q.1.2.getD u none).isSome)
      encQ (encOption encUnary) := by
    apply ComputableInPolyTime.findWithInput
      (ComputableInPolyTime.range.comp (computableInPolyTime_rawNumGoods.comp hraw'))
    let encR := encPair encQ encUnary
    have hraw'' := hraw'.comp (ComputableInPolyTime.fst encQ encUnary)
    have hass'' := hass'.comp (ComputableInPolyTime.fst encQ encUnary)
    have hinS'' := hinS'.comp (ComputableInPolyTime.fst encQ encUnary)
    have hpar'' := hpar'.comp (ComputableInPolyTime.fst encQ encUnary)
    have hv'' := hv.comp (ComputableInPolyTime.fst encQ encUnary)
    have hg : ComputableInPolyTime
        (fun r : ((((RawHalfIntInstance × List ℕ) × List Bool) × List (Option ℕ)) × ℕ) × ℕ => r.2)
        encR encUnary := ComputableInPolyTime.snd encQ encUnary
    have hn'' := computableInPolyTime_rawNumAgents.comp hraw''
    have hu : ComputableInPolyTime
        (fun r : ((((RawHalfIntInstance × List ℕ) × List Bool) × List (Option ℕ)) × ℕ) × ℕ =>
          r.1.1.1.1.2.getD r.2 r.1.1.1.1.1.numAgents) encR encUnary := by
      have hlt := ComputableInPolyTime.unary_lt' hg
        ((ComputableInPolyTime.length encUnary).comp hass'')
      have hget0 := (ComputableInPolyTime.listGetD (encA := encUnary) 0).comp (hass''.prod hg)
      have hite := hlt.ite hget0 hn''
      convert hite using 1
      funext r
      dsimp only [Function.comp_def]
      by_cases h : r.2 < r.1.1.1.1.2.length
      · simp only [decide_eq_true h, ↓reduceIte, List.getD_eq_getElem _ _ h]
      · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte,
          List.getD_eq_default _ _ (Nat.le_of_not_lt h)]
    have hb1 := computableInPolyTime_rawIsHeavyAt.comp ((hraw''.prod hv'').prod hg)
    have hb2 := ComputableInPolyTime.unary_lt' hu hn''
    have hb3 := (ComputableInPolyTime.listGetD (encA := encBool) false).comp (hinS''.prod hu)
    have hb4 := ComputableInPolyTime.optionIsSome
      ((ComputableInPolyTime.listGetD (encA := encOption encUnary) none).comp (hpar''.prod hu))
    have hand : ComputableInPolyTime (fun b : Bool × Bool => b.1 && b.2)
        (encPair encBool encBool) encBool := ComputableInPolyTime.of_finite _
    exact hand.comp ((hand.comp ((hand.comp (hb1.prod hb2)).prod hb3)).prod hb4)
  have hcond := (ComputableInPolyTime.listGetD (encA := encBool) false).comp (hinS'.prod hv)
  have hnone := hcond.ite hfind (ComputableInPolyTime.const none)
  have hsome : ComputableInPolyTime
      (fun r : ((((RawHalfIntInstance × List ℕ) × List Bool) × List (Option ℕ)) × ℕ) × ℕ =>
        some r.2)
      (encPair encQ encUnary) (encOption encUnary) :=
    (ComputableInPolyTime.optionSome encUnary).comp (ComputableInPolyTime.snd encQ encUnary)
  have helim := ComputableInPolyTime.optionElimWithInput
    (body := fun (_ : (((RawHalfIntInstance × List ℕ) × List Bool) × List (Option ℕ)) × ℕ)
      (p : ℕ) => some p)
    hgetP hnone hsome
  convert helim using 1
  funext q
  cases q.1.2.getD q.2 none <;> rfl

/-- `bfsParent` is computable in polynomial time. -/
theorem computableInPolyTime_bfsParent :
    ComputableInPolyTime
      (fun p : ((RawHalfIntInstance × List ℕ) × List Bool) × List Bool =>
        bfsParent p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encRawHalfIntInstance (encList encUnary)) (encList encBool))
        (encList encBool))
      (encList (encOption encUnary)) := by
  unfold bfsParent
  let encPar := encPair (encPair encRawHalfIntInstance (encList encUnary)) (encList encBool)
  let encIn := encPair encPar (encList encBool)
  have hpar : ComputableInPolyTime
      (fun p : ((RawHalfIntInstance × List ℕ) × List Bool) × List Bool => p.1) encIn encPar :=
    ComputableInPolyTime.fst encPar (encList encBool)
  have hraw : ComputableInPolyTime
      (fun p : ((RawHalfIntInstance × List ℕ) × List Bool) × List Bool => p.1.1.1) encIn
      encRawHalfIntInstance :=
    (ComputableInPolyTime.fst encRawHalfIntInstance (encList encUnary)).comp
      ((ComputableInPolyTime.fst (encPair encRawHalfIntInstance (encList encUnary))
        (encList encBool)).comp hpar)
  have hn := computableInPolyTime_rawNumAgents.comp hraw
  have hm := computableInPolyTime_rawNumGoods.comp hraw
  have hsrc : ComputableInPolyTime
      (fun p : ((RawHalfIntInstance × List ℕ) × List Bool) × List Bool => p.2) encIn
      (encList encBool) :=
    ComputableInPolyTime.snd encPar (encList encBool)
  have hinit : ComputableInPolyTime
      (fun p : ((RawHalfIntInstance × List ℕ) × List Bool) × List Bool =>
        bfsInit p.1.1.1.numAgents p.1.1.1.heavyTable.length p.2)
      encIn (encList (encOption encUnary)) := by
    unfold bfsInit
    apply ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hn)
    have hcond := (ComputableInPolyTime.listGetD (encA := encBool) false).comp
      ((hsrc.comp (ComputableInPolyTime.fst encIn encUnary)).prod
        (ComputableInPolyTime.snd encIn encUnary))
    have hsomeM := (ComputableInPolyTime.optionSome encUnary).comp
      (hm.comp (ComputableInPolyTime.fst encIn encUnary))
    exact hcond.ite hsomeM (ComputableInPolyTime.const none)
  have hB : PolyBounded (fun p => (encIn p).length)
      (fun p => p.1.1.1.numAgents * (2 * (p.1.1.1.heavyTable.length + 1) + 1)) := by
    have h1 := hn.polyBounded
    have h2 := hm.polyBounded
    exact h1.mul (((PolyBounded.const 2).mul (h2.add (.const 1))).add (.const 1))
  refine ComputableInPolyTime.iterateWith
    (step := fun (par : (RawHalfIntInstance × List ℕ) × List Bool) (st : List (Option ℕ)) =>
      bfsStep par.1.1 par.1.2 par.2 st)
    hpar hn hinit computableInPolyTime_bfsStep hB ?_
  intro p i _
  have hlen := bfsStep_iter_length p.1.1.1 p.1.1.2 p.1.2 p.2 i
  have hent := bfsStep_iter_entry_le p.1.1.1 p.1.1.2 p.1.2 p.2 i
  refine (length_encList_le (encOption encUnary) _ (b := p.1.1.1.heavyTable.length + 1) ?_).trans
    (by rw [hlen])
  intro o ho
  have := hent o ho
  cases o with
  | none => simp
  | some g => simp only [encOption_some, List.length_cons, encUnary_apply,
    List.length_replicate]; omega

/-- `bfsAugment` is computable in polynomial time (on inputs where `assign` has bounded entries
or in general: we prove it with `assign` entries bounded by the max entry of `assign` and `n`). -/
theorem computableInPolyTime_bfsAugment :
    ComputableInPolyTime
      (fun p : ((RawHalfIntInstance × List ℕ) × List (Option ℕ)) × ℕ =>
        bfsAugment p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encRawHalfIntInstance (encList encUnary))
        (encList (encOption encUnary))) encUnary)
      (encList encUnary) := by
  unfold bfsAugment
  let encA := encPair encRawHalfIntInstance (encList encUnary)
  let encB := encPair encA (encList (encOption encUnary))
  let encIn := encPair encB encUnary
  let encPar := encPair encUnary (encList (encOption encUnary))
  let encState := encPair encUnary (encList encUnary)
  have hraw : ComputableInPolyTime
      (fun p : ((RawHalfIntInstance × List ℕ) × List (Option ℕ)) × ℕ => p.1.1.1) encIn
      encRawHalfIntInstance :=
    (ComputableInPolyTime.fst encRawHalfIntInstance (encList encUnary)).comp
      ((ComputableInPolyTime.fst encA (encList (encOption encUnary))).comp
        (ComputableInPolyTime.fst encB encUnary))
  have hass : ComputableInPolyTime
      (fun p : ((RawHalfIntInstance × List ℕ) × List (Option ℕ)) × ℕ => p.1.1.2) encIn
      (encList encUnary) :=
    (ComputableInPolyTime.snd encRawHalfIntInstance (encList encUnary)).comp
      ((ComputableInPolyTime.fst encA (encList (encOption encUnary))).comp
        (ComputableInPolyTime.fst encB encUnary))
  have hparent : ComputableInPolyTime
      (fun p : ((RawHalfIntInstance × List ℕ) × List (Option ℕ)) × ℕ => p.1.2) encIn
      (encList (encOption encUnary)) :=
    (ComputableInPolyTime.snd encA (encList (encOption encUnary))).comp
      (ComputableInPolyTime.fst encB encUnary)
  have htarget : ComputableInPolyTime
      (fun p : ((RawHalfIntInstance × List ℕ) × List (Option ℕ)) × ℕ => p.2) encIn encUnary :=
    ComputableInPolyTime.snd encB encUnary
  have hn := computableInPolyTime_rawNumAgents.comp hraw
  have hm := computableInPolyTime_rawNumGoods.comp hraw
  have hpar := hm.prod hparent
  have hinit := htarget.prod hass
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × List (Option ℕ)) × (ℕ × List ℕ) =>
        bfsBacktrackStep q.1.1 q.1.2 q.2)
      (encPair encPar encState) encState := by
    let encQ := encPair encPar encState
    have hm' : ComputableInPolyTime
        (fun q : (ℕ × List (Option ℕ)) × (ℕ × List ℕ) => q.1.1) encQ encUnary :=
      (ComputableInPolyTime.fst encUnary (encList (encOption encUnary))).comp
        (ComputableInPolyTime.fst encPar encState)
    have hpar' : ComputableInPolyTime
        (fun q : (ℕ × List (Option ℕ)) × (ℕ × List ℕ) => q.1.2) encQ
        (encList (encOption encUnary)) :=
      (ComputableInPolyTime.snd encUnary (encList (encOption encUnary))).comp
        (ComputableInPolyTime.fst encPar encState)
    have hst : ComputableInPolyTime
        (fun q : (ℕ × List (Option ℕ)) × (ℕ × List ℕ) => q.2) encQ encState :=
      ComputableInPolyTime.snd encPar encState
    have hcur : ComputableInPolyTime
        (fun q : (ℕ × List (Option ℕ)) × (ℕ × List ℕ) => q.2.1) encQ encUnary :=
      (ComputableInPolyTime.fst encUnary (encList encUnary)).comp hst
    have hgetP := (ComputableInPolyTime.listGetD (encA := encOption encUnary) none).comp
      (hpar'.prod hcur)
    have hbody : ComputableInPolyTime
        (fun r : ((ℕ × List (Option ℕ)) × (ℕ × List ℕ)) × ℕ =>
          if r.2 < r.1.1.1 then
            (r.1.2.2.getD r.2 0, listSetD 0 r.1.2.2 r.2 r.1.2.1)
          else r.1.2)
        (encPair encQ encUnary) encState := by
      let encR := encPair encQ encUnary
      have hg : ComputableInPolyTime
          (fun r : ((ℕ × List (Option ℕ)) × (ℕ × List ℕ)) × ℕ => r.2) encR encUnary :=
        ComputableInPolyTime.snd encQ encUnary
      have hm'' := hm'.comp (ComputableInPolyTime.fst encQ encUnary)
      have hst'' := hst.comp (ComputableInPolyTime.fst encQ encUnary)
      have hcur'' := hcur.comp (ComputableInPolyTime.fst encQ encUnary)
      have hass'' : ComputableInPolyTime
          (fun r : ((ℕ × List (Option ℕ)) × (ℕ × List ℕ)) × ℕ => r.1.2.2) encR
          (encList encUnary) :=
        (ComputableInPolyTime.snd encUnary (encList encUnary)).comp hst''
      have hcond := ComputableInPolyTime.unary_lt' hg hm''
      have hnext := (ComputableInPolyTime.listGetD (encA := encUnary) 0).comp (hass''.prod hg)
      have hset := (computableInPolyTime_listSetD (encA := encUnary) 0).comp
        ((hass''.prod hg).prod hcur'')
      simpa only [Function.comp_def, decide_eq_true_eq] using hcond.ite (hnext.prod hset) hst''
    have helim := ComputableInPolyTime.optionElimWithInput
      (body := fun (q : (ℕ × List (Option ℕ)) × (ℕ × List ℕ)) (g : ℕ) =>
        if g < q.1.1 then (q.2.2.getD g 0, listSetD 0 q.2.2 g q.2.1) else q.2)
      hgetP hst hbody
    convert helim using 1
    funext q; unfold bfsBacktrackStep
    dsimp only [Function.comp_def]
    cases h : q.1.2.getD q.2.1 none <;> rfl
  -- Size bound: every value appearing in `state.1` or `state.2` is either `0`, `target`, or an
  -- entry of the initial `assign`, so bounded by `(encIn p).length`!
  have hiter_inv (p : ((RawHalfIntInstance × List ℕ) × List (Option ℕ)) × ℕ) (k : ℕ) :
      let st := (bfsBacktrackStep p.1.1.1.heavyTable.length p.1.2)^[k] (p.2, p.1.1.2)
      st.2.length = p.1.1.2.length ∧
      st.1 ≤ (encIn p).length ∧
      ∀ x ∈ st.2, x ≤ (encIn p).length := by
    have htarget_le : p.2 ≤ (encIn p).length := by
      have h1 : (encUnary p.2).length ≤ (encIn p).length := by
        simp [encIn]
      simpa using h1
    have hass_le : ∀ x ∈ p.1.1.2, x ≤ (encIn p).length := by
      intro x hx
      have h1 := SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary)
        p.1.1.2 x hx
      have h2 : (encList encUnary p.1.1.2).length ≤ (encIn p).length := by
        simp [encIn, encB, encA]; omega
      simp only [encUnary_apply, List.length_replicate] at h1; omega
    induction k with
    | zero => exact ⟨rfl, htarget_le, hass_le⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      set st := (bfsBacktrackStep p.1.1.1.heavyTable.length p.1.2)^[k] (p.2, p.1.1.2)
      obtain ⟨hlen, h1, h2⟩ := ih
      dsimp only [bfsBacktrackStep]
      cases hget : p.1.2.getD st.1 none with
      | none => exact ⟨hlen, h1, h2⟩
      | some g =>
        dsimp only
        split_ifs with hg
        · refine ⟨by rw [listSetD_length, hlen], ?_, ?_⟩
          · by_cases hlt : g < st.2.length
            · rw [List.getD_eq_getElem _ _ hlt]; exact h2 _ (List.getElem_mem hlt)
            · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]; exact Nat.zero_le _
          · intro x hx
            rcases mem_listSetD hx with rfl | hmem
            · exact h1
            · exact h2 x hmem
        · exact ⟨hlen, h1, h2⟩
  have hbound : PolyBounded (fun p => (encIn p).length)
      (fun p => 2 * (encIn p).length + 1 + (encIn p).length * (2 * (encIn p).length + 1)) :=
    (((PolyBounded.const 2).mul .self).add (.const 1)).add
      ((PolyBounded.self).mul (((PolyBounded.const 2).mul .self).add (.const 1)))
  have hloop := ComputableInPolyTime.iterateWith
    (step := fun (par : ℕ × List (Option ℕ)) => bfsBacktrackStep par.1 par.2)
    hpar hn hinit hstep hbound (by
    intro p i _
    obtain ⟨hlen, h1, h2⟩ := hiter_inv p i
    have hlen_le : p.1.1.2.length ≤ (encIn p).length := by
      have hle1 := SizedListEncoding.length_le (encA := encUnary) (encL := encList encUnary) p.1.1.2
      have hle2 : (encList encUnary p.1.1.2).length ≤ (encIn p).length := by
        simp [encIn, encB, encA]; omega
      omega
    simp only [length_encPair, encUnary_apply, List.length_replicate, Function.comp_def]
    have hlist := length_encList_le encUnary
      ((bfsBacktrackStep p.1.1.1.heavyTable.length p.1.2)^[i] (p.2, p.1.1.2)).2
      (b := (encIn p).length) (fun x hx => by
        simp only [encUnary_apply, List.length_replicate]; exact h2 x hx)
    rw [hlen] at hlist
    have hmul := Nat.mul_le_mul_right (2 * (encIn p).length + 1) hlen_le
    omega)
  exact (ComputableInPolyTime.snd encUnary (encList encUnary)).comp hloop


end

end Papers.arxiv_2411_06924
