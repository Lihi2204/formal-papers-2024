module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Archit Chauhan, Samir Datta, Chetan Gupta,
   Vimal Raj Sharma, "The Even-Path Problem in Directed Single-Crossing-Minor-Free Graphs",
   arXiv:2407.00237, https://arxiv.org/abs/2407.00237. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2407_00237.Defs
public import Papers.arxiv_2407_00237.MSOCharacterization

import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Section 3.2 (Part 1a): Separator-Profile Dynamic Program Definitions and API

Executable separator-decomposition dynamic program for `3-DPTP` at fixed treewidth bound `w : ℕ`,
together with its semantic specification (`RealizesPid`), connected-component reachability API,
and base-`valBase w` profile-encoding arithmetic. Unconditional soundness is proved in
`SeparatorProfileSound.lean`, completeness on bounded-treewidth digraphs in
`SeparatorProfileComplete.lean`, and polynomial-time Turing-machine certificates
(`Cslib.Complexity.P`) together with search reconstruction in `BoundedTreewidthDPTP.lean`.

## Main definitions

* `Papers.arxiv_2407_00237.digraphOfBits`, `Papers.arxiv_2407_00237.valBase`,
  `Papers.arxiv_2407_00237.profileCard`, `Papers.arxiv_2407_00237.slotVal`,
  `Papers.arxiv_2407_00237.compMask`, `Papers.arxiv_2407_00237.compFinset`.
* `Papers.arxiv_2407_00237.RealizesPid`.
* `Papers.arxiv_2407_00237.baseMask`, `Papers.arxiv_2407_00237.mergeMasks`,
  `Papers.arxiv_2407_00237.projectMask`, `Papers.arxiv_2407_00237.stepTable`,
  `Papers.arxiv_2407_00237.finalTable`, `Papers.arxiv_2407_00237.decideThreeDPTP`.

## Main results

* `Papers.arxiv_2407_00237.compMask_getD_eq_true_iff`
* `Papers.arxiv_2407_00237.compFinset_subset_of_validChildSep`
* `Papers.arxiv_2407_00237.pSlotVal_packProfile`, `Papers.arxiv_2407_00237.pid_ext`
* `Papers.arxiv_2407_00237.realizesPid_of_isBasePid`
-/

public section

namespace Papers.arxiv_2407_00237

section SeparatorProfileDP

/-! ### 1. Digraph representation on `Fin n` and augmented separator slots -/

/-- Digraph on `Fin n` induced by a flat row-major `n * n` adjacency bitmask `adj : List Bool`. -/
@[expose] def digraphOfBits (n : ℕ) (adj : List Bool) : Digraph (Fin n) where
  Adj u v := adj.getD (u.val * n + v.val) false = true

/-- Base used to encode each slot entry `Option (Fin (w + 5) × Bool)` of a boundary profile. -/
@[expose] def valBase (w : ℕ) : ℕ := 2 * (w + 5) + 1

/-- Total number of encoded boundary profiles for fixed treewidth bound `w`. -/
@[expose] def profileCard (w : ℕ) : ℕ := (valBase w) ^ (w + 5)

/-- Executable undirected adjacency test between vertices `u, x < n` in `adj`. -/
@[expose] def uAdjBits (n : ℕ) (adj : List Bool) (u x : ℕ) : Bool :=
  decide (u ≠ x) && (adj.getD (u * n + x) false || adj.getD (x * n + u) false)

/-- Vertex assigned to slot `i < w + 5` of an augmented separator `code < n ^ (w + 1)`: slots
`0..3` hold the four terminals `(v₁, v₂, v₃, v₄)`, and slots `4..w+4` hold the base-`n` digits of
`code`. -/
@[expose] def slotVal (n v₁ v₂ v₃ v₄ code i : ℕ) : ℕ :=
  if i = 0 then v₁
  else if i = 1 then v₂
  else if i = 2 then v₃
  else if i = 3 then v₄
  else (code / n ^ (i - 4)) % n

/-- Membership test for the augmented separator `sepSet` encoded by `code`. -/
@[expose] def inSep (w n v₁ v₂ v₃ v₄ code u : ℕ) : Bool :=
  (List.range (w + 5)).any fun i ↦ decide (slotVal n v₁ v₂ v₃ v₄ code i = u)

/-- Whether slot `i` is the canonical (smallest-index) representative of its vertex in `code`. -/
@[expose] def isCanonSlot (n v₁ v₂ v₃ v₄ code i : ℕ) : Bool :=
  (List.range i).all fun i' ↦
    decide (slotVal n v₁ v₂ v₃ v₄ code i' ≠ slotVal n v₁ v₂ v₃ v₄ code i)

/-- Canonical (smallest) slot index `< w + 5` holding vertex `u`, or `w + 5` if `u ∉ sepSet`. -/
@[expose] def canonSlot (w n v₁ v₂ v₃ v₄ code u : ℕ) : ℕ :=
  (List.range (w + 5)).foldl
    (fun acc i ↦ if decide (acc = w + 5) && decide (slotVal n v₁ v₂ v₃ v₄ code i = u)
      then i else acc)
    (w + 5)

/-- Semantic separator finset on `Fin n` induced by `code`. -/
@[expose] def sepFinset (w n v₁ v₂ v₃ v₄ code : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun u ↦ inSep w n v₁ v₂ v₃ v₄ code u.val = true

theorem slotVal_lt {n v₁ v₂ v₃ v₄ code i : ℕ} (hn : 0 < n)
    (hv₁ : v₁ < n) (hv₂ : v₂ < n) (hv₃ : v₃ < n) (hv₄ : v₄ < n) :
    slotVal n v₁ v₂ v₃ v₄ code i < n := by
  unfold slotVal
  split_ifs
  · exact hv₁
  · exact hv₂
  · exact hv₃
  · exact hv₄
  · exact Nat.mod_lt _ hn

theorem inSep_eq_true_iff {w n v₁ v₂ v₃ v₄ code u : ℕ} :
    inSep w n v₁ v₂ v₃ v₄ code u = true ↔
      ∃ i < w + 5, slotVal n v₁ v₂ v₃ v₄ code i = u := by
  simp [inSep]

theorem isCanonSlot_eq_true_iff {n v₁ v₂ v₃ v₄ code i : ℕ} :
    isCanonSlot n v₁ v₂ v₃ v₄ code i = true ↔
      ∀ i' < i, slotVal n v₁ v₂ v₃ v₄ code i' ≠ slotVal n v₁ v₂ v₃ v₄ code i := by
  simp [isCanonSlot]

/-- Helper describing the prefix fold defining `canonSlot`. -/
private theorem canonSlot_fold_spec (f : ℕ → ℕ) (K u : ℕ) :
    ∀ m ≤ K,
      let res := (List.range m).foldl
        (fun acc i ↦ if decide (acc = K) && decide (f i = u) then i else acc) K
      (res < m ∧ f res = u ∧ ∀ i' < res, f i' ≠ u) ∨
      (res = K ∧ ∀ i' < m, f i' ≠ u) := by
  intro m
  induction m with
  | zero => intro _; right; exact ⟨rfl, fun _ h ↦ by omega⟩
  | succ m ih =>
    intro hm
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set acc := (List.range m).foldl
      (fun acc i ↦ if decide (acc = K) && decide (f i = u) then i else acc) K
    rcases ih (by omega) with ⟨hlt, hfeq, hmin⟩ | ⟨haccK, hnone⟩
    · have hne : acc ≠ K := by omega
      simp only [decide_eq_false hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      left
      exact ⟨by omega, hfeq, hmin⟩
    · rw [haccK]
      by_cases hfm : f m = u
      · have hif : (if (decide (K = K) && decide (f m = u)) = true then m else K) = m := by
          simp [hfm]
        rw [hif]
        left
        exact ⟨Nat.lt_succ_self m, hfm, hnone⟩
      · have hif : (if (decide (K = K) && decide (f m = u)) = true then m else K) = K := by
          simp [hfm]
        rw [hif]
        right
        refine ⟨rfl, fun i' hi' ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt' | rfl
        · exact hnone i' hlt'
        · exact hfm

theorem canonSlot_spec_of_inSep {w n v₁ v₂ v₃ v₄ code u : ℕ}
    (hu : inSep w n v₁ v₂ v₃ v₄ code u = true) :
    canonSlot w n v₁ v₂ v₃ v₄ code u < w + 5 ∧
    slotVal n v₁ v₂ v₃ v₄ code (canonSlot w n v₁ v₂ v₃ v₄ code u) = u ∧
    isCanonSlot n v₁ v₂ v₃ v₄ code (canonSlot w n v₁ v₂ v₃ v₄ code u) = true := by
  rcases canonSlot_fold_spec (slotVal n v₁ v₂ v₃ v₄ code) (w + 5) u (w + 5) le_rfl with
    ⟨hlt, hfeq, hmin⟩ | ⟨_, hnone⟩
  · refine ⟨hlt, hfeq, isCanonSlot_eq_true_iff.mpr fun i' hi' ↦ ?_⟩
    unfold canonSlot at hi' ⊢
    rw [hfeq]; exact hmin i' hi'
  · obtain ⟨i, hi, heq⟩ := inSep_eq_true_iff.mp hu
    exact absurd heq (hnone i hi)

theorem canonSlot_eq_self_of_isCanon {w n v₁ v₂ v₃ v₄ code i : ℕ}
    (hi : i < w + 5) (hc : isCanonSlot n v₁ v₂ v₃ v₄ code i = true) :
    canonSlot w n v₁ v₂ v₃ v₄ code (slotVal n v₁ v₂ v₃ v₄ code i) = i := by
  have hu : inSep w n v₁ v₂ v₃ v₄ code (slotVal n v₁ v₂ v₃ v₄ code i) = true :=
    inSep_eq_true_iff.mpr ⟨i, hi, rfl⟩
  obtain ⟨hlt, hfeq, hcan⟩ := canonSlot_spec_of_inSep hu
  set j := canonSlot w n v₁ v₂ v₃ v₄ code (slotVal n v₁ v₂ v₃ v₄ code i)
  have h1 := isCanonSlot_eq_true_iff.mp hc
  have h2 := isCanonSlot_eq_true_iff.mp hcan
  rcases Nat.lt_trichotomy j i with hlt' | heq | hgt'
  · exact absurd hfeq (h1 j hlt')
  · exact heq
  · exact absurd hfeq.symm (h2 i hgt')

theorem canonSlot_eq_of_not_inSep {w n v₁ v₂ v₃ v₄ code u : ℕ}
    (hu : inSep w n v₁ v₂ v₃ v₄ code u = false) :
    canonSlot w n v₁ v₂ v₃ v₄ code u = w + 5 := by
  rcases canonSlot_fold_spec (slotVal n v₁ v₂ v₃ v₄ code) (w + 5) u (w + 5) le_rfl with
    ⟨hlt, hfeq, _⟩ | ⟨heq, _⟩
  · have htrue : inSep w n v₁ v₂ v₃ v₄ code u = true := inSep_eq_true_iff.mpr ⟨_, hlt, hfeq⟩
    rw [htrue] at hu; cases hu
  · exact heq

theorem slotVal_inj_of_isCanon {n v₁ v₂ v₃ v₄ code i j : ℕ}
    (hi : isCanonSlot n v₁ v₂ v₃ v₄ code i = true)
    (hj : isCanonSlot n v₁ v₂ v₃ v₄ code j = true)
    (heq : slotVal n v₁ v₂ v₃ v₄ code i = slotVal n v₁ v₂ v₃ v₄ code j) : i = j := by
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact absurd heq (isCanonSlot_eq_true_iff.mp hj i h)
  · exact h
  · exact absurd heq.symm (isCanonSlot_eq_true_iff.mp hi j h)

/-! ### 2. Connected components of `(underlyingGraph G) \ sepSet` -/

/-- One BFS relaxation step for connected-component reachability outside `sepSet`. -/
@[expose] def compStep (w n : ℕ) (adj : List Bool) (v₁ v₂ v₃ v₄ code : ℕ)
    (mask : List Bool) : List Bool :=
  (List.range n).map fun u ↦
    !inSep w n v₁ v₂ v₃ v₄ code u &&
      (mask.getD u false ||
        (List.range n).any fun x ↦ mask.getD x false && uAdjBits n adj x u)

/-- Executable length-`n` bitmask of the connected component of `r` in
`(underlyingGraph (digraphOfBits n adj)) \ sepFinset code` (all `false` if `r ∈ sepFinset`). -/
@[expose] def compMask (w n : ℕ) (adj : List Bool) (v₁ v₂ v₃ v₄ code r : ℕ) : List Bool :=
  (compStep w n adj v₁ v₂ v₃ v₄ code)^[n]
    ((List.range n).map fun u ↦ decide (u = r) && !inSep w n v₁ v₂ v₃ v₄ code u)

/-- Semantic connected component finset of `r` outside `sepFinset`. -/
@[expose] def compFinset (w n : ℕ) (adj : List Bool) (v₁ v₂ v₃ v₄ code r : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun u ↦ (compMask w n adj v₁ v₂ v₃ v₄ code r).getD u.val false = true

/-- Whether `r` is the minimum-index vertex of its connected component outside `sepSet`. -/
@[expose] def isMinCompRep (w n : ℕ) (adj : List Bool) (v₁ v₂ v₃ v₄ code r : ℕ) : Bool :=
  !inSep w n v₁ v₂ v₃ v₄ code r &&
    (List.range r).all fun u ↦ !(compMask w n adj v₁ v₂ v₃ v₄ code r).getD u false

/-- Executable check that `N_G(C) ⊆ sepSet code'` and `C ∩ sepSet code' ≠ ∅`. -/
@[expose] def validChildSep (w n : ℕ) (adj : List Bool) (v₁ v₂ v₃ v₄ code r code' : ℕ) : Bool :=
  let cm := compMask w n adj v₁ v₂ v₃ v₄ code r
  ((List.range n).all fun u ↦
    !inSep w n v₁ v₂ v₃ v₄ code u ||
    !((List.range n).any fun c ↦ cm.getD c false && uAdjBits n adj u c) ||
    inSep w n v₁ v₂ v₃ v₄ code' u) &&
  ((List.range n).any fun c ↦ cm.getD c false && inSep w n v₁ v₂ v₃ v₄ code' c)

theorem uAdjBits_eq_true_iff {n : ℕ} {adj : List Bool} {u x : Fin n} :
    uAdjBits n adj u.val x.val = true ↔ (underlyingGraph (digraphOfBits n adj)).Adj u x := by
  simp [uAdjBits, underlyingGraph_adj, digraphOfBits, Fin.ext_iff]

theorem length_compStep (w n : ℕ) (adj : List Bool) (v₁ v₂ v₃ v₄ code : ℕ) (mask : List Bool) :
    (compStep w n adj v₁ v₂ v₃ v₄ code mask).length = n := by
  simp [compStep]

theorem length_compMask (w n : ℕ) (adj : List Bool) (v₁ v₂ v₃ v₄ code r : ℕ) :
    (compMask w n adj v₁ v₂ v₃ v₄ code r).length = n := by
  unfold compMask
  cases n with
  | zero => simp
  | succ m =>
    rw [Function.iterate_succ_apply']
    exact length_compStep ..

/-- Exact reachability semantics of `compMask`: bit `u` is set iff `r` and `u` are connected in
`(underlyingGraph G) \ sepFinset`. -/
theorem compMask_getD_eq_true_iff {w n : ℕ} {adj : List Bool} {v₁ v₂ v₃ v₄ code : ℕ}
    {r u : Fin n} :
    (compMask w n adj v₁ v₂ v₃ v₄ code r.val).getD u.val false = true ↔
      ∃ p : (underlyingGraph (digraphOfBits n adj)).Walk r u,
        ∀ z ∈ p.support, z ∉ sepFinset w n v₁ v₂ v₃ v₄ code := by
  let H := underlyingGraph (digraphOfBits n adj)
  let S := sepFinset w n v₁ v₂ v₃ v₄ code
  let init := (List.range n).map fun x ↦ decide (x = r.val) && !inSep w n v₁ v₂ v₃ v₄ code x
  let step := compStep w n adj v₁ v₂ v₃ v₄ code
  have hiter : ∀ k (x : Fin n),
      (step^[k] init).getD x.val false = true ↔
        ∃ p : H.Walk r x, p.length ≤ k ∧ ∀ z ∈ p.support, z ∉ S := by
    intro k
    induction k with
    | zero =>
      intro x
      simp only [Function.iterate_zero_apply, init, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range x.isLt, Option.map_some, Option.getD_some,
        Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
      constructor
      · rintro ⟨hxr, hxnot⟩
        have hEq : x = r := Fin.ext hxr
        subst hEq
        refine ⟨SimpleGraph.Walk.nil, le_rfl, fun z hz ↦ ?_⟩
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
        subst hz
        simp [S, sepFinset, hxnot]
      · rintro ⟨p, hlen, hav⟩
        cases p with
        | nil =>
          refine ⟨rfl, ?_⟩
          have hrS : r ∉ S := hav r (by simp)
          simp only [S, sepFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hrS
          exact Bool.eq_false_iff.mpr hrS
        | cons _ _ => simp at hlen
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply']
      simp only [step, compStep, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range x.isLt, Option.map_some, Option.getD_some, Bool.and_eq_true,
        Bool.not_eq_true', Bool.or_eq_true, List.any_eq_true, List.mem_range]
      constructor
      · rintro ⟨hxnot, hprev | ⟨y, hyn, hyprev, hyx⟩⟩
        · obtain ⟨p, hlen, hav⟩ := (ih x).mp (by simpa [List.getD_eq_getElem?_getD] using hprev)
          exact ⟨p, Nat.le_succ_of_le hlen, hav⟩
        · let yF : Fin n := ⟨y, hyn⟩
          obtain ⟨p, hlen, hav⟩ := (ih yF).mp (by simpa [List.getD_eq_getElem?_getD] using hyprev)
          have hadj : H.Adj yF x := uAdjBits_eq_true_iff.mp hyx
          refine ⟨p.concat hadj, by rw [SimpleGraph.Walk.length_concat]; omega, fun z hz ↦ ?_⟩
          rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
          rcases hz with hz1 | rfl
          · exact hav z hz1
          · simp [S, sepFinset, hxnot]
      · rintro ⟨p, hlen, hav⟩
        have hxS : x ∉ S := hav x (SimpleGraph.Walk.end_mem_support p)
        simp only [S, sepFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hxS
        refine ⟨Bool.eq_false_iff.mpr hxS, ?_⟩
        by_cases hle : p.length ≤ k
        · left
          simpa [List.getD_eq_getElem?_getD] using (ih x).mpr ⟨p, hle, hav⟩
        · right
          have hpos : 0 < p.length := by omega
          have hpne : ¬ p.Nil := fun h ↦ by rw [h.length_eq_zero] at hpos; omega
          let y := p.penultimate
          have hpen_eq : p = (p.dropLast).concat (p.adj_penultimate hpne) :=
            (SimpleGraph.Walk.concat_dropLast (p.adj_penultimate hpne)).symm
          have hdl_len : p.dropLast.length ≤ k := by
            have := SimpleGraph.Walk.length_dropLast p
            omega
          have hdl_av : ∀ z ∈ p.dropLast.support, z ∉ S := fun z hz ↦
            hav z (by
              rw [hpen_eq, SimpleGraph.Walk.support_concat]
              exact List.mem_append_left _ hz)
          have hyprev := (ih y).mpr ⟨p.dropLast, hdl_len, hdl_av⟩
          refine ⟨y.val, y.isLt, by simpa [List.getD_eq_getElem?_getD] using hyprev,
            uAdjBits_eq_true_iff.mpr (p.adj_penultimate hpne)⟩
  change (step^[n] init).getD u.val false = true ↔ _
  rw [hiter n u]
  constructor
  · rintro ⟨p, _, hav⟩; exact ⟨p, hav⟩
  · rintro ⟨p, hav⟩
    let q := p.toPath
    have hq_len : q.val.length ≤ n := by
      have hnd : q.val.support.Nodup := q.property.support_nodup
      have hlen : q.val.support.length ≤ Fintype.card (Fin n) := hnd.length_le_card
      rw [SimpleGraph.Walk.length_support, Fintype.card_fin] at hlen
      omega
    exact ⟨q.val, hq_len, fun z hz ↦ hav z (SimpleGraph.Walk.support_toPath_subset_support p hz)⟩

private theorem compMask_getD_eq_false_of_ge {w n : ℕ} {adj : List Bool}
    {v₁ v₂ v₃ v₄ code r : ℕ} (hr : ¬ r < n) (u : Fin n) :
    (compMask w n adj v₁ v₂ v₃ v₄ code r).getD u.val false = false := by
  let init := (List.range n).map fun y ↦ decide (y = r) && !inSep w n v₁ v₂ v₃ v₄ code y
  have hinit : ∀ k (x : Fin n),
      ((compStep w n adj v₁ v₂ v₃ v₄ code)^[k] init).getD x.val false = false := by
    intro k
    induction k with
    | zero =>
      intro x
      simp only [Function.iterate_zero_apply, init, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range x.isLt, Option.map_some, Option.getD_some]
      have hxr : x.val ≠ r := by omega
      simp [hxr]
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply']
      simp only [compStep, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range x.isLt, Option.map_some, Option.getD_some]
      have hx0 : ((compStep w n adj v₁ v₂ v₃ v₄ code)^[k] init)[x.val]?.getD false = false := by
        simpa [List.getD_eq_getElem?_getD] using ih x
      have hany : ((List.range n).any fun y ↦
          ((compStep w n adj v₁ v₂ v₃ v₄ code)^[k] init)[y]?.getD false &&
            uAdjBits n adj y x.val) = false := by
        rw [List.any_eq_false]
        intro y hy
        rw [List.mem_range] at hy
        have hy0 : ((compStep w n adj v₁ v₂ v₃ v₄ code)^[k] init)[y]?.getD false = false := by
          simpa [List.getD_eq_getElem?_getD] using ih ⟨y, hy⟩
        rw [hy0]
        simp
      rw [hx0, hany]
      simp
  exact hinit n u

theorem compFinset_disjoint_sepFinset (w n : ℕ) (adj : List Bool) (v₁ v₂ v₃ v₄ code r : ℕ) :
    Disjoint (compFinset w n adj v₁ v₂ v₃ v₄ code r) (sepFinset w n v₁ v₂ v₃ v₄ code) := by
  rw [Finset.disjoint_left]
  intro u hu huS
  simp only [compFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  by_cases hr : r < n
  · obtain ⟨p, hav⟩ := (compMask_getD_eq_true_iff (r := ⟨r, hr⟩) (u := u)).mp hu
    exact hav u (SimpleGraph.Walk.end_mem_support p) huS
  · rw [compMask_getD_eq_false_of_ge hr u] at hu
    cases hu

theorem mem_compFinset_self {w n : ℕ} {adj : List Bool} {v₁ v₂ v₃ v₄ code : ℕ} {r : Fin n}
    (hr : r ∉ sepFinset w n v₁ v₂ v₃ v₄ code) :
    r ∈ compFinset w n adj v₁ v₂ v₃ v₄ code r.val := by
  simp only [compFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  exact compMask_getD_eq_true_iff.mpr ⟨SimpleGraph.Walk.nil, fun z hz ↦ by
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hr⟩

theorem compFinset_eq_of_mem {w n : ℕ} {adj : List Bool} {v₁ v₂ v₃ v₄ code : ℕ} {r u : Fin n}
    (hu : u ∈ compFinset w n adj v₁ v₂ v₃ v₄ code r.val) :
    compFinset w n adj v₁ v₂ v₃ v₄ code u.val = compFinset w n adj v₁ v₂ v₃ v₄ code r.val := by
  simp only [compFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  obtain ⟨pru, hpru⟩ := compMask_getD_eq_true_iff.mp hu
  ext x
  simp only [compFinset, Finset.mem_filter, Finset.mem_univ, true_and, compMask_getD_eq_true_iff]
  constructor
  · rintro ⟨pux, hpux⟩
    refine ⟨pru.append pux, fun z hz ↦ ?_⟩
    rcases (SimpleGraph.Walk.mem_support_append_iff pru pux).mp hz with h1 | h2
    · exact hpru z h1
    · exact hpux z h2
  · rintro ⟨prx, hprx⟩
    refine ⟨pru.reverse.append prx, fun z hz ↦ ?_⟩
    rcases (SimpleGraph.Walk.mem_support_append_iff pru.reverse prx).mp hz with h1 | h2
    · exact hpru z (by simpa using h1)
    · exact hprx z h2

theorem compFinset_disjoint_of_ne_minRep {w n : ℕ} {adj : List Bool} {v₁ v₂ v₃ v₄ code : ℕ}
    {r₁ r₂ : Fin n} (h1 : isMinCompRep w n adj v₁ v₂ v₃ v₄ code r₁.val = true)
    (h2 : isMinCompRep w n adj v₁ v₂ v₃ v₄ code r₂.val = true) (hne : r₁ ≠ r₂) :
    Disjoint (compFinset w n adj v₁ v₂ v₃ v₄ code r₁.val)
      (compFinset w n adj v₁ v₂ v₃ v₄ code r₂.val) := by
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  have heq : compFinset w n adj v₁ v₂ v₃ v₄ code r₁.val =
      compFinset w n adj v₁ v₂ v₃ v₄ code r₂.val :=
    (compFinset_eq_of_mem hu1).symm.trans (compFinset_eq_of_mem hu2)
  simp only [isMinCompRep, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    List.mem_range] at h1 h2
  have hr1_mem : r₁ ∈ compFinset w n adj v₁ v₂ v₃ v₄ code r₂.val := by
    rw [← heq]; exact mem_compFinset_self (by simp [sepFinset, h1.1])
  have hr2_mem : r₂ ∈ compFinset w n adj v₁ v₂ v₃ v₄ code r₁.val := by
    rw [heq]; exact mem_compFinset_self (by simp [sepFinset, h2.1])
  simp only [compFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hr1_mem hr2_mem
  rcases Nat.lt_trichotomy r₁.val r₂.val with hlt | heqv | hgt
  · have := h2.2 r₁.val hlt; rw [hr1_mem] at this; cases this
  · exact hne (Fin.ext heqv)
  · have := h1.2 r₂.val hgt; rw [hr2_mem] at this; cases this

theorem compFinset_subset_of_validChildSep {w n : ℕ} {adj : List Bool}
    {v₁ v₂ v₃ v₄ code r code' r' : ℕ}
    (hvalid : validChildSep w n adj v₁ v₂ v₃ v₄ code r code' = true)
    (hr' : r' < n)
    (hr'in : (compMask w n adj v₁ v₂ v₃ v₄ code r).getD r' false = true) :
    compFinset w n adj v₁ v₂ v₃ v₄ code' r' ⊆
      compFinset w n adj v₁ v₂ v₃ v₄ code r \ sepFinset w n v₁ v₂ v₃ v₄ code' := by
  intro x hx
  have hx_notS' : x ∉ sepFinset w n v₁ v₂ v₃ v₄ code' :=
    Finset.disjoint_left.mp (compFinset_disjoint_sepFinset w n adj v₁ v₂ v₃ v₄ code' r') hx
  rw [Finset.mem_sdiff]
  refine ⟨?_, hx_notS'⟩
  simp only [compFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  obtain ⟨p, hp_av⟩ := (compMask_getD_eq_true_iff (r := ⟨r', hr'⟩) (u := x)).mp hx
  -- Walk along `p` from `r' ∈ C`: every vertex stays in `C` because `N_G(C) ⊆ S'`.
  simp only [validChildSep, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', List.any_eq_true] at hvalid
  have hwalk_len : ∀ k {y : Fin n} (q : (underlyingGraph (digraphOfBits n adj)).Walk ⟨r', hr'⟩ y),
      q.length = k →
      (∀ z ∈ q.support, z ∉ sepFinset w n v₁ v₂ v₃ v₄ code') →
      (compMask w n adj v₁ v₂ v₃ v₄ code r).getD y.val false = true := by
    intro k
    induction k with
    | zero =>
      intro y q hlen _
      cases q with
      | nil => exact hr'in
      | cons _ _ => simp at hlen
    | succ k ih =>
      intro y q hlen hqav
      have hqne : ¬ q.Nil := fun h ↦ by rw [h.length_eq_zero] at hlen; omega
      have hqeq : q = q.dropLast.concat (q.adj_penultimate hqne) :=
        (SimpleGraph.Walk.concat_dropLast (q.adj_penultimate hqne)).symm
      have hdl_len : q.dropLast.length = k := by
        have := SimpleGraph.Walk.length_dropLast q; omega
      have hdl_av : ∀ z ∈ q.dropLast.support, z ∉ sepFinset w n v₁ v₂ v₃ v₄ code' := fun z hz ↦
        hqav z (by rw [hqeq, SimpleGraph.Walk.support_concat]; exact List.mem_append_left _ hz)
      have hpen_inC := ih q.dropLast hdl_len hdl_av
      have hy_notS : y ∉ sepFinset w n v₁ v₂ v₃ v₄ code := by
        intro hyS
        simp only [sepFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hyS
        have hstep := hvalid.1 y.val y.isLt
        rcases hstep with (hfalse | hno) | hyS'
        · rw [hyS] at hfalse; cases hfalse
        · have hex : ∃ c < n, (compMask w n adj v₁ v₂ v₃ v₄ code r).getD c false = true ∧
              uAdjBits n adj y.val c = true :=
            ⟨q.penultimate.val, q.penultimate.isLt, hpen_inC,
              uAdjBits_eq_true_iff.mpr (q.adj_penultimate hqne).symm⟩
          have ht : ((List.range n).any fun c ↦
              (compMask w n adj v₁ v₂ v₃ v₄ code r).getD c false &&
                uAdjBits n adj y.val c) = true := by
            rw [List.any_eq_true]
            obtain ⟨c, hcn, hc1, hc2⟩ := hex
            exact ⟨c, List.mem_range.mpr hcn, by rw [hc1, hc2]; rfl⟩
          rw [ht] at hno; cases hno
        · exact hqav y (SimpleGraph.Walk.end_mem_support q) (by simp [sepFinset, hyS'])
      by_cases hrn : r < n
      · obtain ⟨prp, hprp⟩ := (compMask_getD_eq_true_iff (r := ⟨r, hrn⟩) (u := q.penultimate)).mp
          hpen_inC
        exact (compMask_getD_eq_true_iff (r := ⟨r, hrn⟩) (u := y)).mpr
          ⟨prp.concat (q.adj_penultimate hqne), fun z hz ↦ by
            rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
            rcases hz with h1 | rfl
            · exact hprp z h1
            · exact hy_notS⟩
      · exfalso
        have hf := compMask_getD_eq_false_of_ge (w := w) (adj := adj) (v₁ := v₁) (v₂ := v₂)
          (v₃ := v₃) (v₄ := v₄) (code := code) hrn ⟨r', hr'⟩
        rw [hf] at hr'in
        cases hr'in
  exact hwalk_len p.length p rfl hp_av

/-! ### 3. Boundary profile encoding and realization semantics -/

/-- Extract the base-`valBase w` digit at slot `i` of an encoded profile `pid`. `0` encodes `none`;
`v > 0` encodes `some (target := (v - 1) / 2, parity := decide ((v - 1) % 2 = 1))`. -/
@[expose] def pSlotVal (w pid i : ℕ) : ℕ :=
  (pid / (valBase w) ^ i) % (valBase w)

/-- Pack a slot-value function `f : ℕ → ℕ` (with `f i < valBase w`) into a profile ID
`< profileCard w`. -/
@[expose] def packProfile (w : ℕ) (f : ℕ → ℕ) : ℕ :=
  (List.range (w + 5)).foldl (fun acc i ↦ acc + f i * (valBase w) ^ i) 0

/-- Whether `pid` is a well-formed boundary profile on canonical slots of `code` (active slots and
targets are canonical, no self-loops, and targets are pairwise distinct). -/
@[expose] def isValidPid (w n v₁ v₂ v₃ v₄ code pid : ℕ) : Bool :=
  decide (pid < profileCard w) &&
  (List.range (w + 5)).all fun i ↦
    let v := pSlotVal w pid i
    decide (v = 0) ||
      (isCanonSlot n v₁ v₂ v₃ v₄ code i &&
       decide ((v - 1) / 2 < w + 5) &&
       isCanonSlot n v₁ v₂ v₃ v₄ code ((v - 1) / 2) &&
       decide (i ≠ (v - 1) / 2) &&
       (List.range (w + 5)).all fun i' ↦
         decide (i' = i) || decide (pSlotVal w pid i' = 0) ||
         decide ((pSlotVal w pid i' - 1) / 2 ≠ (v - 1) / 2))

/-- Direct-arc profile predicate: every active entry `i ↦ (j, q)` has `q = true` (parity 1) and
a direct arc `slot i → slot j` in `adj`. -/
@[expose] def isBasePid (w n : ℕ) (adj : List Bool) (v₁ v₂ v₃ v₄ code pid : ℕ) : Bool :=
  isValidPid w n v₁ v₂ v₃ v₄ code pid &&
  (List.range (w + 5)).all fun i ↦
    let v := pSlotVal w pid i
    decide (v = 0) ||
      (decide ((v - 1) % 2 = 1) &&
       adj.getD (slotVal n v₁ v₂ v₃ v₄ code i * n + slotVal n v₁ v₂ v₃ v₄ code ((v - 1) / 2)) false)

/-- Bitmask of all direct-arc profiles on `code` (length `profileCard w`). -/
@[expose] def baseMask (w n : ℕ) (adj : List Bool) (v₁ v₂ v₃ v₄ code : ℕ) : List Bool :=
  (List.range (profileCard w)).map fun pid ↦ isBasePid w n adj v₁ v₂ v₃ v₄ code pid

/-- Compatibility check for disjoint-region merge of two encoded profiles `pid₁` and `pid₂`. -/
@[expose] def canMergePid (w pid₁ pid₂ : ℕ) : Bool :=
  (List.range (w + 5)).all (fun i ↦
    decide (pSlotVal w pid₁ i = 0) || decide (pSlotVal w pid₂ i = 0)) &&
  (List.range (w + 5)).all (fun i₁ ↦
    decide (pSlotVal w pid₁ i₁ = 0) ||
    (List.range (w + 5)).all fun i₂ ↦
      decide (pSlotVal w pid₂ i₂ = 0) ||
      decide ((pSlotVal w pid₁ i₁ - 1) / 2 ≠ (pSlotVal w pid₂ i₂ - 1) / 2))

/-- Pointwise disjoint union of two compatible encoded profiles `pid₁` and `pid₂`. -/
@[expose] def mergePid (w pid₁ pid₂ : ℕ) : ℕ :=
  packProfile w fun i ↦
    if decide (pSlotVal w pid₁ i = 0) then pSlotVal w pid₂ i else pSlotVal w pid₁ i

/-- Merge two profile bitmasks (length `profileCard w`) over disjoint regions sharing `code`. -/
@[expose] def mergeMasks (w : ℕ) (m₁ m₂ : List Bool) : List Bool :=
  (List.range (profileCard w)).map fun pid ↦
    (List.range (profileCard w)).any fun pid₁ ↦
      m₁.getD pid₁ false &&
      (List.range (profileCard w)).any fun pid₂ ↦
        m₂.getD pid₂ false && canMergePid w pid₁ pid₂ && decide (mergePid w pid₁ pid₂ = pid)

/-- One step of following `pid'` through forgotten vertices `S' ∩ C` until hitting `S = sepSet`.
State tuple: `((curSlotInCode', parity), (done, ok))`. -/
@[expose] def followStep (w n v₁ v₂ v₃ v₄ code' code pid' startSlot : ℕ) (cm : List Bool)
    (st : (ℕ × Bool) × (Bool × Bool)) : (ℕ × Bool) × (Bool × Bool) :=
  if !st.2.2 || st.2.1 then st
  else
    let u := slotVal n v₁ v₂ v₃ v₄ code' st.1.1
    if inSep w n v₁ v₂ v₃ v₄ code u then
      let j := canonSlot w n v₁ v₂ v₃ v₄ code u
      if j = startSlot then ((0, false), (true, false))
      else ((j, st.1.2), (true, true))
    else if cm.getD u false then
      let v := pSlotVal w pid' st.1.1
      if v = 0 then ((0, false), (true, false))
      else (((v - 1) / 2, xor st.1.2 (decide ((v - 1) % 2 = 1))), (false, true))
    else ((0, false), (true, false))

/-- Projected slot digit for canonical slot `i` of `code` when forgetting `S' \ S` inside `cm`.
Returns `0` for `none`, `1 + 2 * j + q.toNat` (`< valBase w`) for valid `some (j, q)`, or
`valBase w` if the chain dead-ends, loops, or exits `S ∪ C`. -/
@[expose] def followSlotVal (w n v₁ v₂ v₃ v₄ code' code pid' i : ℕ) (cm : List Bool) : ℕ :=
  let u := slotVal n v₁ v₂ v₃ v₄ code i
  let i' := canonSlot w n v₁ v₂ v₃ v₄ code' u
  if i' = w + 5 then 0
  else
    let v₀ := pSlotVal w pid' i'
    if v₀ = 0 then 0
    else
      let init := (((v₀ - 1) / 2, decide ((v₀ - 1) % 2 = 1)), (false, true))
      let res := (followStep w n v₁ v₂ v₃ v₄ code' code pid' i cm)^[w + 5] init
      if res.2.2 && res.2.1 then 1 + 2 * res.1.1 + res.1.2.toNat
      else valBase w

/-- Projected profile ID obtained from `pid'` on `code'` when moving up to `code`. -/
@[expose] def projectPidVal (w n v₁ v₂ v₃ v₄ code' code pid' : ℕ) (cm : List Bool) : ℕ :=
  packProfile w fun i ↦
    if isCanonSlot n v₁ v₂ v₃ v₄ code i then
      followSlotVal w n v₁ v₂ v₃ v₄ code' code pid' i cm
    else 0

/-- Whether `pid'` on `code'` projects cleanly (without dead ends, loops, or escapes) to a valid
profile on `code`. -/
@[expose] def projectPidValid (w n v₁ v₂ v₃ v₄ code' code pid' : ℕ) (cm : List Bool) : Bool :=
  isValidPid w n v₁ v₂ v₃ v₄ code' pid' &&
  (List.range (w + 5)).all (fun i ↦
    !isCanonSlot n v₁ v₂ v₃ v₄ code i ||
    decide (followSlotVal w n v₁ v₂ v₃ v₄ code' code pid' i cm < valBase w)) &&
  isValidPid w n v₁ v₂ v₃ v₄ code (projectPidVal w n v₁ v₂ v₃ v₄ code' code pid' cm)

/-- Project a bitmask `m'` of profiles on `code'` up to `code` (length `profileCard w`). -/
@[expose] def projectMask (w n v₁ v₂ v₃ v₄ code' code : ℕ) (cm m' : List Bool) : List Bool :=
  (List.range (profileCard w)).map fun pid ↦
    (List.range (profileCard w)).any fun pid' ↦
      m'.getD pid' false &&
      projectPidValid w n v₁ v₂ v₃ v₄ code' code pid' cm &&
      decide (projectPidVal w n v₁ v₂ v₃ v₄ code' code pid' cm = pid)

/-- Extract the length-`profileCard w` profile row for `(code, r)` from the flat DP table. -/
@[expose] def tableRow (w n : ℕ) (table : List Bool) (code r : ℕ) : List Bool :=
  (List.range (profileCard w)).map fun pid ↦
    table.getD ((code * n + r) * profileCard w + pid) false

/-- Combine `baseMask` of `code'` with the table rows of all child components `C_j ⊆ C \ S'`
(filtered by `cm` and minimum representative `isMinCompRep`). -/
@[expose] def combineChildren (w n : ℕ) (adj : List Bool) (v₁ v₂ v₃ v₄ code r code' : ℕ)
    (table : List Bool) : List Bool :=
  let cm := compMask w n adj v₁ v₂ v₃ v₄ code r
  (List.range n).foldl
    (fun acc r' ↦
      if cm.getD r' false && isMinCompRep w n adj v₁ v₂ v₃ v₄ code' r' then
        mergeMasks w acc (tableRow w n table code' r')
      else acc)
    (baseMask w n adj v₁ v₂ v₃ v₄ code')

/-- Compute the updated length-`profileCard w` profile bitmask for state `(code, r)`. -/
@[expose] def stepRow (w n : ℕ) (adj : List Bool) (v₁ v₂ v₃ v₄ code r : ℕ)
    (table : List Bool) : List Bool :=
  let cm := compMask w n adj v₁ v₂ v₃ v₄ code r
  let bm := baseMask w n adj v₁ v₂ v₃ v₄ code
  let cur := tableRow w n table code r
  (List.range (n ^ (w + 1))).foldl
    (fun acc code' ↦
      if validChildSep w n adj v₁ v₂ v₃ v₄ code r code' then
        let combined := combineChildren w n adj v₁ v₂ v₃ v₄ code r code' table
        let proj := projectMask w n v₁ v₂ v₃ v₄ code' code cm combined
        let merged := mergeMasks w bm proj
        (List.range (profileCard w)).map fun pid ↦ acc.getD pid false || merged.getD pid false
      else acc)
    ((List.range (profileCard w)).map fun pid ↦ cur.getD pid false || bm.getD pid false)

/-- Initial flat DP table (`n ^ (w + 1) * n * profileCard w` bits) storing `baseMask` everywhere. -/
@[expose] def initTable (w n : ℕ) (adj : List Bool) (v₁ v₂ v₃ v₄ : ℕ) : List Bool :=
  let pc := profileCard w
  (List.range (n ^ (w + 1) * n * pc)).map fun idx ↦
    let code := idx / (n * pc)
    let pid := idx % pc
    isBasePid w n adj v₁ v₂ v₃ v₄ code pid

/-- One full synchronous relaxation pass of the DP table across all `(code, r, pid)`. -/
@[expose] def stepTable (w n : ℕ) (adj : List Bool) (v₁ v₂ v₃ v₄ : ℕ)
    (table : List Bool) : List Bool :=
  let pc := profileCard w
  (List.range (n ^ (w + 1) * n * pc)).map fun idx ↦
    let cell := idx / pc
    let code := cell / n
    let r := cell % n
    let pid := idx % pc
    (stepRow w n adj v₁ v₂ v₃ v₄ code r table).getD pid false

/-- Final DP table after `n` synchronous relaxation rounds. -/
@[expose] def finalTable (w n : ℕ) (adj : List Bool) (v₁ v₂ v₃ v₄ : ℕ) : List Bool :=
  (stepTable w n adj v₁ v₂ v₃ v₄)^[n] (initTable w n adj v₁ v₂ v₃ v₄)

/-- One step of checking whether `pid` traces a simple walk `i₁ → ... → i₄` visiting `i₂` strictly
before `i₃` with total parity `p`. State: `(((cur, par), (seen2, seen3)), (reached4, ok))`. -/
@[expose] def acceptStep (w pid i₁ i₂ i₃ i₄ : ℕ)
    (st : ((ℕ × Bool) × (Bool × Bool)) × (Bool × Bool)) :
    ((ℕ × Bool) × (Bool × Bool)) × (Bool × Bool) :=
  if !st.2.2 || st.2.1 then st
  else
    let v := pSlotVal w pid st.1.1.1
    if v = 0 then (((0, false), (false, false)), (true, false))
    else
      let nxt := (v - 1) / 2
      let q := decide ((v - 1) % 2 = 1)
      let par' := xor st.1.1.2 q
      let seen2' := st.1.2.1 || decide (nxt = i₂)
      let seen3' := st.1.2.2 || (st.1.2.1 && decide (nxt = i₃))
      let ok' := st.2.2 && decide (nxt ≠ i₁) && (st.1.2.1 || decide (nxt ≠ i₃))
      let reached4' := decide (nxt = i₄)
      (((nxt, par'), (seen2', seen3')), (reached4', ok'))

/-- Executable root acceptance predicate on a single encoded profile `pid`. -/
@[expose] def acceptsPid (w n v₁ v₂ v₃ v₄ : ℕ) (p : Bool) (code pid : ℕ) : Bool :=
  let i₁ := canonSlot w n v₁ v₂ v₃ v₄ code v₁
  let i₂ := canonSlot w n v₁ v₂ v₃ v₄ code v₂
  let i₃ := canonSlot w n v₁ v₂ v₃ v₄ code v₃
  let i₄ := canonSlot w n v₁ v₂ v₃ v₄ code v₄
  isValidPid w n v₁ v₂ v₃ v₄ code pid &&
  decide (i₂ ≠ i₃) &&
  let init := (((i₁, false), (decide (i₁ = i₂), false)), (false, decide (i₁ ≠ i₃)))
  let res := (acceptStep w pid i₁ i₂ i₃ i₄)^[w + 5] init
  res.2.2 && res.2.1 && res.1.2.1 && res.1.2.2 && decide (res.1.1.2 = p)

/-- Combine `baseMask` of root separator `code` with all connected components of `G \ sepSet`. -/
@[expose] def rootMask (w n : ℕ) (adj : List Bool) (v₁ v₂ v₃ v₄ code : ℕ)
    (table : List Bool) : List Bool :=
  (List.range n).foldl
    (fun acc r' ↦
      if isMinCompRep w n adj v₁ v₂ v₃ v₄ code r' then
        mergeMasks w acc (tableRow w n table code r')
      else acc)
    (baseMask w n adj v₁ v₂ v₃ v₄ code)

/-- Complete executable `3-DPTP` decision procedure for fixed treewidth bound `w : ℕ`. -/
@[expose] def decideThreeDPTP (w n : ℕ) (adj : List Bool) (v₁ v₂ v₃ v₄ : ℕ) (p : Bool) : Bool :=
  decide (v₁ < n) && decide (v₂ < n) && decide (v₃ < n) && decide (v₄ < n) && decide (v₂ ≠ v₃) &&
  let tab := finalTable w n adj v₁ v₂ v₃ v₄
  (List.range (n ^ (w + 1))).any fun code ↦
    let rm := rootMask w n adj v₁ v₂ v₃ v₄ code tab
    (List.range (profileCard w)).any fun pid ↦
      rm.getD pid false && acceptsPid w n v₁ v₂ v₃ v₄ p code pid

/-! ### 4. Base-`valBase w` arithmetic API for `packProfile` and `pSlotVal` -/

theorem valBase_pos (w : ℕ) : 0 < valBase w := by simp [valBase]

theorem pSlotVal_lt (w pid i : ℕ) : pSlotVal w pid i < valBase w :=
  Nat.mod_lt _ (valBase_pos w)

private theorem packProfile_aux (B : ℕ) (hB : 0 < B) (f : ℕ → ℕ) (hf : ∀ i, f i < B) :
    ∀ m,
      let acc := (List.range m).foldl (fun a i ↦ a + f i * B ^ i) 0
      acc < B ^ m ∧ ∀ i < m, (acc / B ^ i) % B = f i := by
  intro m
  induction m with
  | zero => exact ⟨by simp, fun _ h ↦ by omega⟩
  | succ m ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set acc := (List.range m).foldl (fun a i ↦ a + f i * B ^ i) 0
    obtain ⟨hacc_lt, hacc_dig⟩ := ih
    have hfm : f m < B := hf m
    have hlt : acc + f m * B ^ m < B ^ (m + 1) := by
      have h1 : acc + f m * B ^ m < B ^ m + f m * B ^ m := Nat.add_lt_add_right hacc_lt _
      have h2 : B ^ m + f m * B ^ m = (f m + 1) * B ^ m := by ring
      have h3 : (f m + 1) * B ^ m ≤ B * B ^ m := Nat.mul_le_mul_right _ hfm
      have h4 : B * B ^ m = B ^ (m + 1) := by rw [pow_succ']
      omega
    refine ⟨hlt, fun i hi ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt' | rfl
    · have hpow : B ^ m = B ^ i * B ^ (m - i) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
      have hpos : 0 < B ^ i := pow_pos hB i
      have hsub_pos : 0 < m - i := by omega
      have hdiv : (acc + f m * B ^ m) / B ^ i = acc / B ^ i + f m * B ^ (m - i) := by
        rw [hpow, show f m * (B ^ i * B ^ (m - i)) = (f m * B ^ (m - i)) * B ^ i by ring,
          Nat.add_mul_div_right _ _ hpos]
      rw [hdiv]
      have hdvd : B ∣ f m * B ^ (m - i) := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m - i ≠ 0)
        rw [hd, pow_succ]
        exact dvd_mul_of_dvd_right (dvd_mul_left B _) _
      obtain ⟨q, hq⟩ := hdvd
      rw [hq, Nat.add_mul_mod_self_left, hacc_dig i hlt']
    · have hpos : 0 < B ^ i := pow_pos hB i
      rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hacc_lt, Nat.zero_add,
        Nat.mod_eq_of_lt hfm]

theorem packProfile_lt (w : ℕ) {f : ℕ → ℕ} (hf : ∀ i < w + 5, f i < valBase w) :
    packProfile w f < profileCard w := by
  let g : ℕ → ℕ := fun i ↦ if h : i < w + 5 then f i else 0
  have hg : ∀ i, g i < valBase w := fun i ↦ by
    dsimp only [g]; split_ifs with h
    · exact hf i h
    · exact valBase_pos w
  have heq : packProfile w f = packProfile w g := by
    unfold packProfile
    have hcongr : ∀ m ≤ w + 5,
        (List.range m).foldl (fun a i ↦ a + f i * (valBase w) ^ i) 0 =
        (List.range m).foldl (fun a i ↦ a + g i * (valBase w) ^ i) 0 := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          ih (by omega), g, show m < w + 5 by omega, ↓reduceDIte]
    exact hcongr (w + 5) le_rfl
  rw [heq]
  exact (packProfile_aux (valBase w) (valBase_pos w) g hg (w + 5)).1

theorem pSlotVal_packProfile (w : ℕ) {f : ℕ → ℕ} (hf : ∀ i < w + 5, f i < valBase w)
    {i : ℕ} (hi : i < w + 5) :
    pSlotVal w (packProfile w f) i = f i := by
  let g : ℕ → ℕ := fun j ↦ if h : j < w + 5 then f j else 0
  have hg : ∀ j, g j < valBase w := fun j ↦ by
    dsimp only [g]; split_ifs with h
    · exact hf j h
    · exact valBase_pos w
  have heq : packProfile w f = packProfile w g := by
    unfold packProfile
    have hcongr : ∀ m ≤ w + 5,
        (List.range m).foldl (fun a j ↦ a + f j * (valBase w) ^ j) 0 =
        (List.range m).foldl (fun a j ↦ a + g j * (valBase w) ^ j) 0 := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          ih (by omega), g, show m < w + 5 by omega, ↓reduceDIte]
    exact hcongr (w + 5) le_rfl
  rw [heq]
  have hdig := (packProfile_aux (valBase w) (valBase_pos w) g hg (w + 5)).2 i hi
  change ((List.range (w + 5)).foldl (fun a j ↦ a + g j * (valBase w) ^ j) 0 / (valBase w) ^ i) %
      valBase w = f i
  simpa [g, hi] using hdig

theorem pid_ext (w : ℕ) {p₁ p₂ : ℕ} (h1 : p₁ < profileCard w) (h2 : p₂ < profileCard w)
    (heq : ∀ i < w + 5, pSlotVal w p₁ i = pSlotVal w p₂ i) : p₁ = p₂ := by
  have haux : ∀ B : ℕ, 0 < B → ∀ m a b : ℕ, a < B ^ m → b < B ^ m →
      (∀ i < m, (a / B ^ i) % B = (b / B ^ i) % B) → a = b := by
    intro B hB m
    induction m with
    | zero => intro a b ha hb _; simp at ha hb; omega
    | succ m ih =>
      intro a b ha hb hdig
      have h0 : a % B = b % B := by simpa using hdig 0 (Nat.zero_lt_succ m)
      have ha' : a / B < B ^ m := by
        rw [Nat.div_lt_iff_lt_mul hB]; simpa [pow_succ] using ha
      have hb' : b / B < B ^ m := by
        rw [Nat.div_lt_iff_lt_mul hB]; simpa [pow_succ] using hb
      have hq : a / B = b / B := ih (a / B) (b / B) ha' hb' fun i hi ↦ by
        have := hdig (i + 1) (Nat.succ_lt_succ hi)
        rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
        exact this
      have hae : a = B * (a / B) + a % B := (Nat.div_add_mod a B).symm
      have hbe : b = B * (b / B) + b % B := (Nat.div_add_mod b B).symm
      rw [hae, hbe, hq, h0]
  exact haux (valBase w) (valBase_pos w) (w + 5) p₁ p₂ h1 h2 heq

theorem packProfile_pSlotVal (w : ℕ) {pid : ℕ} (hpid : pid < profileCard w) :
    packProfile w (pSlotVal w pid) = pid := by
  refine pid_ext w (packProfile_lt w fun i _ ↦ pSlotVal_lt w pid i) hpid fun i hi ↦ ?_
  exact pSlotVal_packProfile w (fun j _ ↦ pSlotVal_lt w pid j) hi

/-! ### 5. Semantic profile realization (`RealizesPid`) and unconditional soundness -/

/-- Semantic realization of an encoded profile `pid` on separator `code` over vertex region
`C : Finset (Fin n)` (disjoint from `sepFinset code`): `pid` is well-formed, and every active
slot `i ↦ (j, q)` is witnessed by a simple directed path `Q i` in `digraphOfBits n adj` from
`slot i` to `slot j` of parity `q` whose strictly internal vertices all lie in `C` and are
pairwise disjoint across distinct active slots. -/
@[expose] def RealizesPid (w n : ℕ) (adj : List Bool) (v₁ v₂ v₃ v₄ code : ℕ)
    (C : Finset (Fin n)) (pid : ℕ) : Prop :=
  isValidPid w n v₁ v₂ v₃ v₄ code pid = true ∧
  ∃ Q : Fin (w + 5) → List (Fin n),
    (∀ (i : Fin (w + 5)), pSlotVal w pid i.val ≠ 0 →
      ∃ (hi : slotVal n v₁ v₂ v₃ v₄ code i.val < n)
        (hj : slotVal n v₁ v₂ v₃ v₄ code ((pSlotVal w pid i.val - 1) / 2) < n),
        (digraphOfBits n adj).IsDipath ⟨_, hi⟩ ⟨_, hj⟩ (Q i) ∧
        pathParity (Q i) = (if decide ((pSlotVal w pid i.val - 1) % 2 = 1) then 1 else 0) ∧
        ∀ x ∈ Q i, x ≠ ⟨_, hi⟩ → x ≠ ⟨_, hj⟩ → x ∈ C) ∧
    (∀ (i₁ i₂ : Fin (w + 5)), i₁ ≠ i₂ →
      pSlotVal w pid i₁.val ≠ 0 → pSlotVal w pid i₂.val ≠ 0 →
      ∀ x ∈ C, x ∈ Q i₁ → x ∈ Q i₂ → False)

/-- Monotonicity of `RealizesPid` with respect to region inclusion `C₁ ⊆ C₂`. -/
theorem realizesPid_mono {w n : ℕ} {adj : List Bool} {v₁ v₂ v₃ v₄ code : ℕ}
    {C₁ C₂ : Finset (Fin n)} (hsub : C₁ ⊆ C₂) (hdisj : Disjoint C₂ (sepFinset w n v₁ v₂ v₃ v₄ code))
    {pid : ℕ} (h : RealizesPid w n adj v₁ v₂ v₃ v₄ code C₁ pid) :
    RealizesPid w n adj v₁ v₂ v₃ v₄ code C₂ pid := by
  obtain ⟨hval, Q, hQ, hdisjQ⟩ := h
  refine ⟨hval, Q, fun i hi ↦ ?_, fun i₁ i₂ hne h1 h2 x hxC hx1 hx2 ↦ ?_⟩
  · obtain ⟨hs, ht, hdip, hpar, hint⟩ := hQ i hi
    exact ⟨hs, ht, hdip, hpar, fun x hx hxs hxt ↦ hsub (hint x hx hxs hxt)⟩
  · obtain ⟨hs1, ht1, _, _, hint1⟩ := hQ i₁ h1
    have hxs : x ≠ ⟨_, hs1⟩ := fun heq ↦ by
      have hmemS : (⟨_, hs1⟩ : Fin n) ∈ sepFinset w n v₁ v₂ v₃ v₄ code := by
        simp only [sepFinset, Finset.mem_filter, Finset.mem_univ, true_and, inSep_eq_true_iff]
        exact ⟨i₁.val, i₁.isLt, rfl⟩
      exact Finset.disjoint_left.mp hdisj hxC (heq ▸ hmemS)
    have hxt : x ≠ ⟨_, ht1⟩ := fun heq ↦ by
      have hjlt : (pSlotVal w pid i₁.val - 1) / 2 < w + 5 := by
        simp only [isValidPid, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
          decide_eq_true_eq] at hval
        rcases hval.2 i₁.val i₁.isLt with h0 | hrest
        · exact absurd h0 h1
        · exact hrest.1.1.1.2
      have hmemS : (⟨_, ht1⟩ : Fin n) ∈ sepFinset w n v₁ v₂ v₃ v₄ code := by
        simp only [sepFinset, Finset.mem_filter, Finset.mem_univ, true_and, inSep_eq_true_iff]
        exact ⟨_, hjlt, rfl⟩
      exact Finset.disjoint_left.mp hdisj hxC (heq ▸ hmemS)
    exact hdisjQ i₁ i₂ hne h1 h2 x (hint1 x hx1 hxs hxt) hx1 hx2

/-- Direct-arc profiles (`isBasePid = true`) are realized on `∅`. -/
theorem realizesPid_empty_of_isBasePid {w n : ℕ} {adj : List Bool} {v₁ v₂ v₃ v₄ code pid : ℕ}
    (hv₁ : v₁ < n) (hv₂ : v₂ < n) (hv₃ : v₃ < n) (hv₄ : v₄ < n)
    (hbase : isBasePid w n adj v₁ v₂ v₃ v₄ code pid = true) :
    RealizesPid w n adj v₁ v₂ v₃ v₄ code ∅ pid := by
  have hn : 0 < n := by omega
  simp only [isBasePid, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq] at hbase
  obtain ⟨hval, harcs⟩ := hbase
  refine ⟨hval, fun i ↦
    [⟨slotVal n v₁ v₂ v₃ v₄ code i.val, slotVal_lt hn hv₁ hv₂ hv₃ hv₄⟩,
     ⟨slotVal n v₁ v₂ v₃ v₄ code ((pSlotVal w pid i.val - 1) / 2),
      slotVal_lt hn hv₁ hv₂ hv₃ hv₄⟩], ?_, fun _ _ _ _ _ _ hx ↦ by cases hx⟩
  intro i hi
  rcases harcs i.val i.isLt with h0 | ⟨hodd, hadj⟩
  · exact absurd h0 hi
  · have hval' := hval
    simp only [isValidPid, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      decide_eq_true_eq] at hval'
    rcases hval'.2 i.val i.isLt with h0 | ⟨⟨⟨⟨hcanI, _⟩, hcanJ⟩, hij⟩, _⟩
    · exact absurd h0 hi
    · have hne : (⟨slotVal n v₁ v₂ v₃ v₄ code i.val, slotVal_lt hn hv₁ hv₂ hv₃ hv₄⟩ : Fin n) ≠
          ⟨slotVal n v₁ v₂ v₃ v₄ code ((pSlotVal w pid i.val - 1) / 2),
            slotVal_lt hn hv₁ hv₂ hv₃ hv₄⟩ := fun h ↦
        hij (slotVal_inj_of_isCanon hcanI hcanJ (congrArg Fin.val h))
      refine ⟨slotVal_lt hn hv₁ hv₂ hv₃ hv₄, slotVal_lt hn hv₁ hv₂ hv₃ hv₄, ?_, ?_, ?_⟩
      · refine ⟨by simp [hne], rfl, rfl, ?_⟩
        simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        exact hadj
      · simp [pathParity_eq_length, hodd]
      · intro x hx hxs hxt
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact absurd rfl hxs
        · exact absurd rfl hxt

/-- Direct-arc profiles (`isBasePid = true`) are realized on any `C` disjoint from `sepFinset`. -/
theorem realizesPid_of_isBasePid {w n : ℕ} {adj : List Bool} {v₁ v₂ v₃ v₄ code pid : ℕ}
    (hv₁ : v₁ < n) (hv₂ : v₂ < n) (hv₃ : v₃ < n) (hv₄ : v₄ < n)
    {C : Finset (Fin n)} (hdisj : Disjoint C (sepFinset w n v₁ v₂ v₃ v₄ code))
    (hbase : isBasePid w n adj v₁ v₂ v₃ v₄ code pid = true) :
    RealizesPid w n adj v₁ v₂ v₃ v₄ code C pid :=
  realizesPid_mono (Finset.empty_subset C) hdisj
    (realizesPid_empty_of_isBasePid hv₁ hv₂ hv₃ hv₄ hbase)

/-- Helper: extract target injectivity and canonicality from `isValidPid = true`. -/
theorem isValidPid_elim {w n v₁ v₂ v₃ v₄ code pid : ℕ}
    (hval : isValidPid w n v₁ v₂ v₃ v₄ code pid = true) :
    pid < profileCard w ∧
    ∀ i < w + 5, pSlotVal w pid i ≠ 0 →
      isCanonSlot n v₁ v₂ v₃ v₄ code i = true ∧
      (pSlotVal w pid i - 1) / 2 < w + 5 ∧
      isCanonSlot n v₁ v₂ v₃ v₄ code ((pSlotVal w pid i - 1) / 2) = true ∧
      i ≠ (pSlotVal w pid i - 1) / 2 ∧
      ∀ i' < w + 5, pSlotVal w pid i' ≠ 0 →
        (pSlotVal w pid i' - 1) / 2 = (pSlotVal w pid i - 1) / 2 → i' = i := by
  simp only [isValidPid, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq] at hval
  refine ⟨hval.1, fun i hi hne ↦ ?_⟩
  rcases hval.2 i hi with h0 | ⟨⟨⟨⟨hcanI, hjlt⟩, hcanJ⟩, hij⟩, hinj⟩
  · exact absurd h0 hne
  · refine ⟨hcanI, hjlt, hcanJ, hij, fun i' hi' hne' heq ↦ ?_⟩
    rcases hinj i' hi' with (h1 | h2) | h3
    · exact h1
    · exact absurd h2 hne'
    · exact absurd heq h3


/-! ### 6. Semantic API lemmas for cross-module consumers -/

theorem digraphOfBits_adj {n : ℕ} {adj : List Bool} {u v : Fin n} :
    (digraphOfBits n adj).Adj u v ↔ adj.getD (u.val * n + v.val) false = true := Iff.rfl

theorem valBase_eq (w : ℕ) : valBase w = 2 * (w + 5) + 1 := rfl

theorem slotVal_zero (n v₁ v₂ v₃ v₄ code : ℕ) : slotVal n v₁ v₂ v₃ v₄ code 0 = v₁ := rfl

theorem slotVal_one (n v₁ v₂ v₃ v₄ code : ℕ) : slotVal n v₁ v₂ v₃ v₄ code 1 = v₂ := rfl

theorem slotVal_two (n v₁ v₂ v₃ v₄ code : ℕ) : slotVal n v₁ v₂ v₃ v₄ code 2 = v₃ := rfl

theorem slotVal_three (n v₁ v₂ v₃ v₄ code : ℕ) : slotVal n v₁ v₂ v₃ v₄ code 3 = v₄ := rfl

theorem slotVal_add_four (n v₁ v₂ v₃ v₄ code k : ℕ) :
    slotVal n v₁ v₂ v₃ v₄ code (k + 4) = (code / n ^ k) % n := by
  simp [slotVal]

theorem mem_sepFinset_iff {w n v₁ v₂ v₃ v₄ code : ℕ} {u : Fin n} :
    u ∈ sepFinset w n v₁ v₂ v₃ v₄ code ↔ inSep w n v₁ v₂ v₃ v₄ code u.val = true := by
  simp [sepFinset]

theorem mem_compFinset_iff {w n : ℕ} {adj : List Bool} {v₁ v₂ v₃ v₄ code r : ℕ} {u : Fin n} :
    u ∈ compFinset w n adj v₁ v₂ v₃ v₄ code r ↔
      (compMask w n adj v₁ v₂ v₃ v₄ code r).getD u.val false = true := by
  simp [compFinset]

theorem isMinCompRep_eq_true_iff {w n : ℕ} {adj : List Bool} {v₁ v₂ v₃ v₄ code r : ℕ} :
    isMinCompRep w n adj v₁ v₂ v₃ v₄ code r = true ↔
      inSep w n v₁ v₂ v₃ v₄ code r = false ∧
      ∀ u < r, (compMask w n adj v₁ v₂ v₃ v₄ code r).getD u false = false := by
  simp [isMinCompRep]

theorem validChildSep_eq_true_iff {w n : ℕ} {adj : List Bool} {v₁ v₂ v₃ v₄ code r code' : ℕ} :
    validChildSep w n adj v₁ v₂ v₃ v₄ code r code' = true ↔
      (∀ u < n, inSep w n v₁ v₂ v₃ v₄ code u = false ∨
        (∀ c < n, (compMask w n adj v₁ v₂ v₃ v₄ code r).getD c false = true →
          uAdjBits n adj u c = false) ∨
        inSep w n v₁ v₂ v₃ v₄ code' u = true) ∧
      (∃ c < n, (compMask w n adj v₁ v₂ v₃ v₄ code r).getD c false = true ∧
        inSep w n v₁ v₂ v₃ v₄ code' c = true) := by
  simp only [validChildSep, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', List.any_eq_true, List.any_eq_false]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun u hu ↦ ?_, h2⟩
    rcases h1 u hu with (h | h) | h
    · exact Or.inl h
    · right; left; intro c hc hcm
      exact Bool.eq_false_iff.mpr fun ha ↦ h c hc ⟨hcm, ha⟩
    · exact Or.inr (Or.inr h)
  · rintro ⟨h1, h2⟩
    refine ⟨fun u hu ↦ ?_, h2⟩
    rcases h1 u hu with h | h | h
    · exact Or.inl (Or.inl h)
    · left; right; intro c hc
      rintro ⟨hcm, ha⟩
      rw [h c hc hcm] at ha; cases ha
    · exact Or.inr h

theorem isValidPid_eq_true_iff {w n v₁ v₂ v₃ v₄ code pid : ℕ} :
    isValidPid w n v₁ v₂ v₃ v₄ code pid = true ↔
      pid < profileCard w ∧
      ∀ i < w + 5, pSlotVal w pid i = 0 ∨
        (isCanonSlot n v₁ v₂ v₃ v₄ code i = true ∧
         (pSlotVal w pid i - 1) / 2 < w + 5 ∧
         isCanonSlot n v₁ v₂ v₃ v₄ code ((pSlotVal w pid i - 1) / 2) = true ∧
         i ≠ (pSlotVal w pid i - 1) / 2 ∧
         ∀ i' < w + 5, i' = i ∨ pSlotVal w pid i' = 0 ∨
           (pSlotVal w pid i' - 1) / 2 ≠ (pSlotVal w pid i - 1) / 2) := by
  simp only [isValidPid, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq, and_assoc, or_assoc]

theorem isBasePid_eq_true_iff {w n : ℕ} {adj : List Bool} {v₁ v₂ v₃ v₄ code pid : ℕ} :
    isBasePid w n adj v₁ v₂ v₃ v₄ code pid = true ↔
      isValidPid w n v₁ v₂ v₃ v₄ code pid = true ∧
      ∀ i < w + 5, pSlotVal w pid i = 0 ∨
        ((pSlotVal w pid i - 1) % 2 = 1 ∧
         adj.getD (slotVal n v₁ v₂ v₃ v₄ code i * n +
           slotVal n v₁ v₂ v₃ v₄ code ((pSlotVal w pid i - 1) / 2)) false = true) := by
  simp only [isBasePid, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq]

theorem canMergePid_eq_true_iff {w pid₁ pid₂ : ℕ} :
    canMergePid w pid₁ pid₂ = true ↔
      (∀ i < w + 5, pSlotVal w pid₁ i = 0 ∨ pSlotVal w pid₂ i = 0) ∧
      (∀ i₁ < w + 5, pSlotVal w pid₁ i₁ = 0 ∨
        ∀ i₂ < w + 5, pSlotVal w pid₂ i₂ = 0 ∨
          (pSlotVal w pid₁ i₁ - 1) / 2 ≠ (pSlotVal w pid₂ i₂ - 1) / 2) := by
  simp only [canMergePid, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq]

theorem mergePid_eq_packProfile (w pid₁ pid₂ : ℕ) :
    mergePid w pid₁ pid₂ = packProfile w (fun i ↦
      if decide (pSlotVal w pid₁ i = 0) then pSlotVal w pid₂ i else pSlotVal w pid₁ i) := rfl

theorem length_mergeMasks (w : ℕ) (m₁ m₂ : List Bool) :
    (mergeMasks w m₁ m₂).length = profileCard w := by
  simp [mergeMasks]

theorem baseMask_getD_eq_true_iff {w n : ℕ} {adj : List Bool} {v₁ v₂ v₃ v₄ code pid : ℕ} :
    (baseMask w n adj v₁ v₂ v₃ v₄ code).getD pid false = true ↔
      pid < profileCard w ∧ isBasePid w n adj v₁ v₂ v₃ v₄ code pid = true := by
  simp only [baseMask, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hlt : pid < profileCard w
  · simp [hlt]
  · simp [hlt]

theorem mergeMasks_getD_eq_true_iff {w : ℕ} {m₁ m₂ : List Bool} {pid : ℕ} :
    (mergeMasks w m₁ m₂).getD pid false = true ↔
      pid < profileCard w ∧
      ∃ pid₁ < profileCard w, m₁.getD pid₁ false = true ∧
      ∃ pid₂ < profileCard w, m₂.getD pid₂ false = true ∧
        canMergePid w pid₁ pid₂ = true ∧ mergePid w pid₁ pid₂ = pid := by
  simp only [mergeMasks, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hlt : pid < profileCard w
  · simp only [List.getElem?_range hlt, Option.map_some, Option.getD_some, List.any_eq_true,
      List.mem_range, Bool.and_eq_true, decide_eq_true_eq, hlt, true_and]
    constructor
    · rintro ⟨p₁, hp₁, h1, p₂, hp₂, ⟨h2, hcm⟩, hm⟩
      exact ⟨p₁, hp₁, h1, p₂, hp₂, h2, hcm, hm⟩
    · rintro ⟨p₁, hp₁, h1, p₂, hp₂, h2, hcm, hm⟩
      exact ⟨p₁, hp₁, h1, p₂, hp₂, ⟨h2, hcm⟩, hm⟩
  · simp [hlt]

theorem projectPidVal_eq_packProfile (w n v₁ v₂ v₃ v₄ code' code pid' : ℕ) (cm : List Bool) :
    projectPidVal w n v₁ v₂ v₃ v₄ code' code pid' cm = packProfile w (fun i ↦
      if isCanonSlot n v₁ v₂ v₃ v₄ code i then
        followSlotVal w n v₁ v₂ v₃ v₄ code' code pid' i cm
      else 0) := rfl

theorem projectPidValid_eq_true_iff {w n v₁ v₂ v₃ v₄ code' code pid' : ℕ} {cm : List Bool} :
    projectPidValid w n v₁ v₂ v₃ v₄ code' code pid' cm = true ↔
      isValidPid w n v₁ v₂ v₃ v₄ code' pid' = true ∧
      (∀ i < w + 5, isCanonSlot n v₁ v₂ v₃ v₄ code i = false ∨
        followSlotVal w n v₁ v₂ v₃ v₄ code' code pid' i cm < valBase w) ∧
      isValidPid w n v₁ v₂ v₃ v₄ code
        (projectPidVal w n v₁ v₂ v₃ v₄ code' code pid' cm) = true := by
  simp only [projectPidValid, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, and_assoc]

theorem projectMask_getD_eq_true_iff {w n v₁ v₂ v₃ v₄ code' code : ℕ} {cm m' : List Bool}
    {pid : ℕ} :
    (projectMask w n v₁ v₂ v₃ v₄ code' code cm m').getD pid false = true ↔
      pid < profileCard w ∧
      ∃ pid' < profileCard w, m'.getD pid' false = true ∧
        projectPidValid w n v₁ v₂ v₃ v₄ code' code pid' cm = true ∧
        projectPidVal w n v₁ v₂ v₃ v₄ code' code pid' cm = pid := by
  simp only [projectMask, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hlt : pid < profileCard w
  · simp only [List.getElem?_range hlt, Option.map_some, Option.getD_some, List.any_eq_true,
      List.mem_range, Bool.and_eq_true, decide_eq_true_eq, hlt, true_and]
    constructor
    · rintro ⟨p', hp', ⟨hm', hv⟩, heq⟩; exact ⟨p', hp', hm', hv, heq⟩
    · rintro ⟨p', hp', hm', hv, heq⟩; exact ⟨p', hp', ⟨hm', hv⟩, heq⟩
  · simp [hlt]

theorem tableRow_getD_eq_true_iff {w n : ℕ} {table : List Bool} {code r pid : ℕ} :
    (tableRow w n table code r).getD pid false = true ↔
      pid < profileCard w ∧ table.getD ((code * n + r) * profileCard w + pid) false = true := by
  simp only [tableRow, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hlt : pid < profileCard w
  · simp [hlt]
  · simp [hlt]

theorem length_initTable (w n : ℕ) (adj : List Bool) (v₁ v₂ v₃ v₄ : ℕ) :
    (initTable w n adj v₁ v₂ v₃ v₄).length = n ^ (w + 1) * n * profileCard w := by
  simp [initTable]

theorem length_stepTable (w n : ℕ) (adj : List Bool) (v₁ v₂ v₃ v₄ : ℕ) (table : List Bool) :
    (stepTable w n adj v₁ v₂ v₃ v₄ table).length = n ^ (w + 1) * n * profileCard w := by
  simp [stepTable]

theorem initTable_getD_eq_true_iff {w n : ℕ} {adj : List Bool} {v₁ v₂ v₃ v₄ code r pid : ℕ}
    (hc : code < n ^ (w + 1)) (hr : r < n) (hp : pid < profileCard w) :
    (initTable w n adj v₁ v₂ v₃ v₄).getD ((code * n + r) * profileCard w + pid) false = true ↔
      isBasePid w n adj v₁ v₂ v₃ v₄ code pid = true := by
  have hpc : 0 < profileCard w := pow_pos (valBase_pos w) _
  have hcn : code * n + r < n ^ (w + 1) * n := by
    calc code * n + r < code * n + n := Nat.add_lt_add_left hr _
      _ = (code + 1) * n := by ring
      _ ≤ n ^ (w + 1) * n := Nat.mul_le_mul_right n hc
  have hidx : (code * n + r) * profileCard w + pid < n ^ (w + 1) * n * profileCard w := by
    calc (code * n + r) * profileCard w + pid
        < (code * n + r) * profileCard w + profileCard w := Nat.add_lt_add_left hp _
      _ = (code * n + r + 1) * profileCard w := by ring
      _ ≤ n ^ (w + 1) * n * profileCard w := Nat.mul_le_mul_right _ hcn
  have hcode : ((code * n + r) * profileCard w + pid) / (n * profileCard w) = code := by
    have hmul : (code * n + r) * profileCard w + pid =
        (r * profileCard w + pid) + (n * profileCard w) * code := by ring
    have hrem : r * profileCard w + pid < n * profileCard w := by
      calc r * profileCard w + pid < r * profileCard w + profileCard w := Nat.add_lt_add_left hp _
        _ = (r + 1) * profileCard w := by ring
        _ ≤ n * profileCard w := Nat.mul_le_mul_right _ hr
    rw [hmul, Nat.add_mul_div_left _ _ (Nat.mul_pos (by omega) hpc), Nat.div_eq_of_lt hrem,
      Nat.zero_add]
  have hpid : ((code * n + r) * profileCard w + pid) % profileCard w = pid := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp]
  simp only [initTable, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx,
    Option.map_some, Option.getD_some, hcode, hpid]

theorem stepTable_getD_eq_true_iff {w n : ℕ} {adj : List Bool} {v₁ v₂ v₃ v₄ code r pid : ℕ}
    {table : List Bool} (hc : code < n ^ (w + 1)) (hr : r < n) (hp : pid < profileCard w) :
    (stepTable w n adj v₁ v₂ v₃ v₄ table).getD ((code * n + r) * profileCard w + pid) false =
      true ↔ (stepRow w n adj v₁ v₂ v₃ v₄ code r table).getD pid false = true := by
  have hpc : 0 < profileCard w := pow_pos (valBase_pos w) _
  have hn : 0 < n := by omega
  have hcn : code * n + r < n ^ (w + 1) * n := by
    calc code * n + r < code * n + n := Nat.add_lt_add_left hr _
      _ = (code + 1) * n := by ring
      _ ≤ n ^ (w + 1) * n := Nat.mul_le_mul_right n hc
  have hidx : (code * n + r) * profileCard w + pid < n ^ (w + 1) * n * profileCard w := by
    calc (code * n + r) * profileCard w + pid
        < (code * n + r) * profileCard w + profileCard w := Nat.add_lt_add_left hp _
      _ = (code * n + r + 1) * profileCard w := by ring
      _ ≤ n ^ (w + 1) * n * profileCard w := Nat.mul_le_mul_right _ hcn
  have hcell : ((code * n + r) * profileCard w + pid) / profileCard w = code * n + r := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpc, Nat.div_eq_of_lt hp, Nat.zero_add]
  have hcode : (code * n + r) / n = code := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hr, Nat.zero_add]
  have hr' : (code * n + r) % n = r := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  have hpid : ((code * n + r) * profileCard w + pid) % profileCard w = pid := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp]
  simp only [stepTable, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx,
    Option.map_some, Option.getD_some, hcell, hcode, hr', hpid]

theorem finalTable_eq_iterate (w n : ℕ) (adj : List Bool) (v₁ v₂ v₃ v₄ : ℕ) :
    finalTable w n adj v₁ v₂ v₃ v₄ =
      (stepTable w n adj v₁ v₂ v₃ v₄)^[n] (initTable w n adj v₁ v₂ v₃ v₄) := rfl

theorem stepRow_eq_foldl (w n : ℕ) (adj : List Bool) (v₁ v₂ v₃ v₄ code r : ℕ) (table : List Bool) :
    stepRow w n adj v₁ v₂ v₃ v₄ code r table =
      let cm := compMask w n adj v₁ v₂ v₃ v₄ code r
      let bm := baseMask w n adj v₁ v₂ v₃ v₄ code
      let cur := tableRow w n table code r
      (List.range (n ^ (w + 1))).foldl
        (fun acc code' ↦
          if validChildSep w n adj v₁ v₂ v₃ v₄ code r code' then
            let combined := combineChildren w n adj v₁ v₂ v₃ v₄ code r code' table
            let proj := projectMask w n v₁ v₂ v₃ v₄ code' code cm combined
            let merged := mergeMasks w bm proj
            (List.range (profileCard w)).map fun pid ↦ acc.getD pid false || merged.getD pid false
          else acc)
        ((List.range (profileCard w)).map fun pid ↦ cur.getD pid false || bm.getD pid false) := rfl

theorem followStep_of_done_or_not_ok {w n v₁ v₂ v₃ v₄ code' code pid' startSlot : ℕ}
    {cm : List Bool} {st : (ℕ × Bool) × (Bool × Bool)} (h : (!st.2.2 || st.2.1) = true) :
    followStep w n v₁ v₂ v₃ v₄ code' code pid' startSlot cm st = st := by
  simp [followStep, h]

theorem followStep_active (w n v₁ v₂ v₃ v₄ code' code pid' startSlot : ℕ) (cm : List Bool)
    (cur : ℕ) (par : Bool) :
    followStep w n v₁ v₂ v₃ v₄ code' code pid' startSlot cm ((cur, par), (false, true)) =
      let u := slotVal n v₁ v₂ v₃ v₄ code' cur
      if inSep w n v₁ v₂ v₃ v₄ code u then
        let j := canonSlot w n v₁ v₂ v₃ v₄ code u
        if j = startSlot then ((0, false), (true, false)) else ((j, par), (true, true))
      else if cm.getD u false then
        let v := pSlotVal w pid' cur
        if v = 0 then ((0, false), (true, false))
        else (((v - 1) / 2, xor par (decide ((v - 1) % 2 = 1))), (false, true))
      else ((0, false), (true, false)) := rfl

theorem followSlotVal_eq (w n v₁ v₂ v₃ v₄ code' code pid' i : ℕ) (cm : List Bool) :
    followSlotVal w n v₁ v₂ v₃ v₄ code' code pid' i cm =
      let u := slotVal n v₁ v₂ v₃ v₄ code i
      let i' := canonSlot w n v₁ v₂ v₃ v₄ code' u
      if i' = w + 5 then 0
      else
        let v₀ := pSlotVal w pid' i'
        if v₀ = 0 then 0
        else
          let init := (((v₀ - 1) / 2, decide ((v₀ - 1) % 2 = 1)), (false, true))
          let res := (followStep w n v₁ v₂ v₃ v₄ code' code pid' i cm)^[w + 5] init
          if res.2.2 && res.2.1 then 1 + 2 * res.1.1 + res.1.2.toNat else valBase w := rfl

theorem acceptStep_of_done_or_not_ok {w pid i₁ i₂ i₃ i₄ : ℕ}
    {st : ((ℕ × Bool) × (Bool × Bool)) × (Bool × Bool)} (h : (!st.2.2 || st.2.1) = true) :
    acceptStep w pid i₁ i₂ i₃ i₄ st = st := by
  simp [acceptStep, h]

theorem acceptStep_active (w pid i₁ i₂ i₃ i₄ cur : ℕ) (par seen2 seen3 : Bool) :
    acceptStep w pid i₁ i₂ i₃ i₄ (((cur, par), (seen2, seen3)), (false, true)) =
      let v := pSlotVal w pid cur
      if v = 0 then (((0, false), (false, false)), (true, false))
      else
        let nxt := (v - 1) / 2
        let q := decide ((v - 1) % 2 = 1)
        let par' := xor par q
        let seen2' := seen2 || decide (nxt = i₂)
        let seen3' := seen3 || (seen2 && decide (nxt = i₃))
        let ok' := true && decide (nxt ≠ i₁) && (seen2 || decide (nxt ≠ i₃))
        let reached4' := decide (nxt = i₄)
        (((nxt, par'), (seen2', seen3')), (reached4', ok')) := rfl

theorem acceptsPid_eq_true_iff {w n v₁ v₂ v₃ v₄ : ℕ} {p : Bool} {code pid : ℕ} :
    acceptsPid w n v₁ v₂ v₃ v₄ p code pid = true ↔
      let i₁ := canonSlot w n v₁ v₂ v₃ v₄ code v₁
      let i₂ := canonSlot w n v₁ v₂ v₃ v₄ code v₂
      let i₃ := canonSlot w n v₁ v₂ v₃ v₄ code v₃
      let i₄ := canonSlot w n v₁ v₂ v₃ v₄ code v₄
      let init := (((i₁, false), (decide (i₁ = i₂), false)), (false, decide (i₁ ≠ i₃)))
      let res := (acceptStep w pid i₁ i₂ i₃ i₄)^[w + 5] init
      isValidPid w n v₁ v₂ v₃ v₄ code pid = true ∧ i₂ ≠ i₃ ∧
        res.2.2 = true ∧ res.2.1 = true ∧ res.1.2.1 = true ∧ res.1.2.2 = true ∧
        res.1.1.2 = p := by
  simp only [acceptsPid, Bool.and_eq_true, decide_eq_true_eq]
  tauto

theorem decideThreeDPTP_eq_true_iff_exists {w n : ℕ} {adj : List Bool} {v₁ v₂ v₃ v₄ : ℕ}
    {p : Bool} :
    decideThreeDPTP w n adj v₁ v₂ v₃ v₄ p = true ↔
      v₁ < n ∧ v₂ < n ∧ v₃ < n ∧ v₄ < n ∧ v₂ ≠ v₃ ∧
      ∃ code < n ^ (w + 1), ∃ pid < profileCard w,
        (rootMask w n adj v₁ v₂ v₃ v₄ code (finalTable w n adj v₁ v₂ v₃ v₄)).getD pid false =
          true ∧
        acceptsPid w n v₁ v₂ v₃ v₄ p code pid = true := by
  simp only [decideThreeDPTP, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_range]
  tauto

end SeparatorProfileDP

end Papers.arxiv_2407_00237
