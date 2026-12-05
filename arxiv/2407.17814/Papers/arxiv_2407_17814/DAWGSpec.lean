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

public import Papers.arxiv_2407_17814.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

/-!
# Directed Acyclic Word Graph (`DAWG`) Specification & `O(n)` Size Bounds

This module formalizes the mathematical specification and `O(n)` size bounds of `DAWG(𝒮)` from
Section 3.3 of Masaru Kikuchi and Shunsuke Inenaga,
*All-Pairs Suffix-Prefix on Fully Dynamic Set of Strings*
(`arXiv:2407.17814`, `main.tex:466–546`):

## Main definitions

* `IsSubstr`, `substrFinset`: substrings of a string set `S`.
* `endPos`, `endPosLiteral`: repaired 0-indexed `EndPos_𝒮(w)` (`0 ≤ j ≤ |S_i|`) and the literal
  1-indexed definition printed at `main.tex:478`.
* `dawgClass`, `dawgNodes`, `dawgEdges`, `dawgLong`, `dawgShort`, `dawgLongOf`, `dawgShortOf`,
  `IsPrimaryEdge`: canonical equivalence-class DAWG graph structure.

## Main results

* `endPos_literal_collapse_counterexample`: counterexample to the 1-indexed `EndPos` range
  (`main.tex:478`).
* `obs_LPT` (`obs:LPT`, `main.tex:539–543`) and `obs_LPT_primary_edge`: every `s ∈ S` and every
  prefix `p <+: s` satisfies `p = Long([p]_𝒮)`.
* `card_dawgNodes_le` (`|V(DAWG(𝒮))| ≤ 2 ‖𝒮‖ + 1`) and `card_dawgEdges_le`
  (`|E(DAWG(𝒮))| ≤ 3 ‖𝒮‖`).
-/

public section

namespace Papers.arxiv_2407_17814

open Cslib.Algorithms.Lean.AhoCorasick

/-! ## Section 1: Repaired `EndPos`, Substrings, and Equivalence Classes -/

section EndPosTheory

variable {α : Type*} [DecidableEq α]

private theorem list_getD_eq_getElem {γ : Type*} (L : List γ) (i : ℕ) (d : γ) (hi : i < L.length) :
    L.getD i d = L[i] := by
  simp [List.getD, List.getElem?_eq_getElem hi]

/-- Substring membership in a string set `S`: `w` occurs as a contiguous factor of some `s ∈ S`. -/
def IsSubstr (S : List (List α)) (w : List α) : Prop :=
  w = [] ∨ ∃ s ∈ S, w <:+: s

omit [DecidableEq α] in
theorem isSubstr_iff {S : List (List α)} {w : List α} :
    IsSubstr S w ↔ w = [] ∨ ∃ s ∈ S, w <:+: s := by rfl

omit [DecidableEq α] in
theorem isSubstr_nil (S : List (List α)) : IsSubstr S [] := Or.inl rfl

omit [DecidableEq α] in
theorem isSubstr_of_infix {S : List (List α)} {s w : List α} (hs : s ∈ S) (h : w <:+: s) :
    IsSubstr S w := Or.inr ⟨s, hs, h⟩

/-- Exact finite set of all substrings of `S` (always containing `[]`). -/
def substrFinset (S : List (List α)) : Finset (List α) :=
  insert [] (S.toFinset.biUnion fun s =>
    ((List.range (s.length + 1)).toFinset).biUnion fun j =>
      ((List.range (j + 1)).toFinset).image fun i => (s.take j).drop i)

theorem mem_substrFinset_iff {S : List (List α)} {w : List α} :
    w ∈ substrFinset S ↔ IsSubstr S w := by
  unfold substrFinset IsSubstr
  simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset,
    List.mem_range]
  refine or_congr_right ?_
  constructor
  · rintro ⟨s, hs, j, hj, i, hi, rfl⟩
    refine ⟨s, hs, s.take i, s.drop j, ?_⟩
    have h1 : s.take i ++ (s.take j).drop i = s.take j := by
      have : s.take i = (s.take j).take i := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      rw [this, List.take_append_drop]
    rw [h1, List.take_append_drop]
  · rintro ⟨s, hs, p, q, hpq⟩
    refine ⟨s, hs, p.length + w.length, by
      have := congrArg List.length hpq; simp at this; omega, p.length, by omega, ?_⟩
    have htake : s.take (p.length + w.length) = p ++ w := by
      rw [← hpq, List.take_left' (by simp)]
    rw [htake, List.drop_left]

/-- Repaired 0-indexed ending positions `EndPos_𝒮(w)` (`0 ≤ j ≤ |S_i|`; `main.tex:478` repair). -/
def endPos (S : List (List α)) (w : List α) : Finset (ℕ × ℕ) :=
  ((List.range S.length).toFinset).biUnion fun i =>
    (((List.range ((S.getD i []).length + 1)).toFinset).filter fun j =>
      w <:+ (S.getD i []).take j).image fun j => (i, j)

/-- Literal 1-indexed ending positions (`1 ≤ j ≤ |S_i|`) as printed at `main.tex:478`. -/
def endPosLiteral (S : List (List α)) (w : List α) : Finset (ℕ × ℕ) :=
  ((List.range S.length).toFinset).biUnion fun i =>
    (((List.range ((S.getD i []).length + 1)).toFinset).filter fun j =>
      1 ≤ j ∧ w <:+ (S.getD i []).take j).image fun j => (i, j)

theorem mem_endPos_iff {S : List (List α)} {w : List α} {p : ℕ × ℕ} :
    p ∈ endPos S w ↔
      ∃ (hi : p.1 < S.length), p.2 ≤ S[p.1].length ∧ w <:+ S[p.1].take p.2 := by
  rcases p with ⟨i, j⟩
  unfold endPos
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, List.mem_toFinset,
    List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨i', hi', j', ⟨hj', hsuf⟩, rfl, rfl⟩
    rw [list_getD_eq_getElem S i' [] hi'] at hj' hsuf
    exact ⟨hi', by omega, hsuf⟩
  · rintro ⟨hi, hj, hsuf⟩
    refine ⟨i, hi, j, ⟨?_, ?_⟩, rfl, rfl⟩
    · rw [list_getD_eq_getElem S i [] hi]; omega
    · rw [list_getD_eq_getElem S i [] hi]; exact hsuf

/-- **Counterexample (`main.tex:478`)**:
Under the literal range `1 ≤ j ≤ |S_i|` printed at `main.tex:478`, on `S = [[0]]` the empty string
`[]` and `[0]` share the exact same `EndPos` set `{(0, 1)}`, collapsing `[ε] = [[0]]` and creating
a self-loop in `DAWG(S)`. Under the repaired range `0 ≤ j ≤ |S_i|`, `endPos S [] ≠ endPos S [0]`. -/
theorem endPos_literal_collapse_counterexample :
    let S : List (List ℕ) := [[0]]
    endPosLiteral S [] = endPosLiteral S [0] ∧ endPos S [] ≠ endPos S [0] := by
  decide

theorem endPos_nonempty_iff {S : List (List α)} (hS : S ≠ []) {w : List α} :
    (endPos S w).Nonempty ↔ IsSubstr S w := by
  constructor
  · rintro ⟨⟨i, j⟩, hij⟩
    obtain ⟨hi, hj, hsuf⟩ := mem_endPos_iff.mp hij
    dsimp only at hi hj hsuf
    right
    refine ⟨S[i], List.getElem_mem hi, ?_⟩
    rcases hsuf with ⟨p, hp⟩
    refine ⟨p, S[i].drop j, ?_⟩
    rw [hp, List.take_append_drop]
  · rintro (rfl | ⟨s, hs, p, q, hpq⟩)
    · have hpos : 0 < S.length := List.length_pos_of_ne_nil hS
      exact ⟨(0, 0), mem_endPos_iff.mpr ⟨hpos, Nat.zero_le _, List.nil_suffix⟩⟩
    · rcases List.mem_iff_getElem.mp hs with ⟨i, hi, rfl⟩
      refine ⟨(i, p.length + w.length), mem_endPos_iff.mpr ⟨hi, ?_, ?_⟩⟩
      · dsimp only
        have := congrArg List.length hpq; simp at this; omega
      · dsimp only
        refine ⟨p, ?_⟩
        rw [← hpq, List.take_left' (by simp)]

theorem endPos_subset_of_suffix {S : List (List α)} {u v : List α} (h : u <:+ v) :
    endPos S v ⊆ endPos S u := by
  intro p hp
  obtain ⟨hi, hj, hsuf⟩ := mem_endPos_iff.mp hp
  exact mem_endPos_iff.mpr ⟨hi, hj, h.trans hsuf⟩

theorem suffix_or_suffix_of_mem_endPos {S : List (List α)} {u v : List α} {p : ℕ × ℕ}
    (hu : p ∈ endPos S u) (hv : p ∈ endPos S v) : u <:+ v ∨ v <:+ u := by
  obtain ⟨_, _, hsu⟩ := mem_endPos_iff.mp hu
  obtain ⟨_, _, hsv⟩ := mem_endPos_iff.mp hv
  rcases hsu with ⟨pu, hpu⟩
  rcases hsv with ⟨pv, hpv⟩
  have hEq : pu ++ u = pv ++ v := hpu.trans hpv.symm
  have hrev : u.reverse ++ pu.reverse = v.reverse ++ pv.reverse := by
    simpa [List.reverse_append] using congrArg List.reverse hEq
  by_cases hlen : u.length ≤ v.length
  · left
    have htake : (u.reverse ++ pu.reverse).take u.length =
        (v.reverse ++ pv.reverse).take u.length := congrArg (List.take u.length) hrev
    rw [List.take_left' (by simp), List.take_append_of_le_length (by simp; omega)] at htake
    have hpref : u.reverse <+: v.reverse := ⟨v.reverse.drop u.length, by
      rw [htake, List.take_append_drop]⟩
    exact List.reverse_prefix.mp hpref
  · right
    have htake : (v.reverse ++ pv.reverse).take v.length =
        (u.reverse ++ pu.reverse).take v.length := congrArg (List.take v.length) hrev.symm
    rw [List.take_left' (by simp), List.take_append_of_le_length (by simp; omega)] at htake
    have hpref : v.reverse <+: u.reverse := ⟨u.reverse.drop v.length, by
      rw [htake, List.take_append_drop]⟩
    exact List.reverse_prefix.mp hpref

/-- Right-congruence of `endPos`: `endPos S u = endPos S v` implies
`endPos S (u ++ [a]) = endPos S (v ++ [a])`. -/
theorem endPos_append_singleton_eq {S : List (List α)} {u v : List α} (h : endPos S u = endPos S v)
    (a : α) : endPos S (u ++ [a]) = endPos S (v ++ [a]) := by
  have hsuf_app : ∀ (x s : List α) (j : ℕ) (hj : j ≤ s.length),
      (x ++ [a] <:+ s.take j ↔
        ∃ hj1 : 1 ≤ j, x <:+ s.take (j - 1) ∧ s[j - 1]'(by omega) = a) := by
    intro x s j hj
    constructor
    · rintro ⟨p, hp⟩
      have hj1 : 1 ≤ j := by
        have := congrArg List.length hp; simp [Nat.min_eq_left hj] at this; omega
      have htake_j : s.take j = s.take (j - 1) ++ [s[j - 1]'(by omega)] := by
        have h1 := List.take_succ_eq_append_getElem (l := s) (i := j - 1) (by omega)
        rw [show j - 1 + 1 = j by omega] at h1
        exact h1
      rw [htake_j, ← List.append_assoc] at hp
      have hpair := List.append_inj_right' hp rfl
      have hleft := List.append_inj_left' hp rfl
      exact ⟨hj1, ⟨p, hleft⟩, (List.singleton_inj.mp hpair).symm⟩
    · rintro ⟨hj1, ⟨p, hp⟩, hch⟩
      have htake_j : s.take j = s.take (j - 1) ++ [s[j - 1]'(by omega)] := by
        have h1 := List.take_succ_eq_append_getElem (l := s) (i := j - 1) (by omega)
        rw [show j - 1 + 1 = j by omega] at h1
        exact h1
      refine ⟨p, ?_⟩
      rw [htake_j, ← hp, hch, List.append_assoc]
  ext ⟨i, j⟩
  simp only [mem_endPos_iff]
  constructor <;> rintro ⟨hi, hj, hsuf⟩
  · obtain ⟨hj1, hsu, hch⟩ := (hsuf_app u S[i] j hj).mp hsuf
    have hmem_u : (i, j - 1) ∈ endPos S u :=
      mem_endPos_iff.mpr ⟨hi, by dsimp only; omega, hsu⟩
    rw [h] at hmem_u
    obtain ⟨_, _, hsv⟩ := mem_endPos_iff.mp hmem_u
    exact ⟨hi, hj, (hsuf_app v S[i] j hj).mpr ⟨hj1, hsv, hch⟩⟩
  · obtain ⟨hj1, hsv, hch⟩ := (hsuf_app v S[i] j hj).mp hsuf
    have hmem_v : (i, j - 1) ∈ endPos S v :=
      mem_endPos_iff.mpr ⟨hi, by dsimp only; omega, hsv⟩
    rw [← h] at hmem_v
    obtain ⟨_, _, hsu⟩ := mem_endPos_iff.mp hmem_v
    exact ⟨hi, hj, (hsuf_app u S[i] j hj).mpr ⟨hj1, hsu, hch⟩⟩

/-- Right-congruence of `endPos` for arbitrary suffix extensions `z : List α`. -/
theorem endPos_append_eq {S : List (List α)} {u v : List α} (h : endPos S u = endPos S v)
    (z : List α) : endPos S (u ++ z) = endPos S (v ++ z) := by
  induction z generalizing u v with
  | nil => simpa using h
  | cons a rest ih =>
    rw [show u ++ a :: rest = (u ++ [a]) ++ rest by simp,
      show v ++ a :: rest = (v ++ [a]) ++ rest by simp]
    exact ih (endPos_append_singleton_eq h a)

/-- The `EndPos`-equivalence class of `w` as a finite set of substrings of `S`. -/
def dawgClass (S : List (List α)) (w : List α) : Finset (List α) :=
  (substrFinset S).filter fun u => endPos S u = endPos S w

theorem mem_dawgClass_iff {S : List (List α)} {w u : List α} :
    u ∈ dawgClass S w ↔ IsSubstr S u ∧ endPos S u = endPos S w := by
  simp [dawgClass, mem_substrFinset_iff]

/-- Set of vertices `V(DAWG(𝒮))` represented canonically by their `EndPos` sets (`main.tex:494`). -/
def dawgNodes (S : List (List α)) : Finset (Finset (ℕ × ℕ)) :=
  (substrFinset S).image (endPos S)

theorem mem_dawgNodes_iff {S : List (List α)} {v : Finset (ℕ × ℕ)} :
    v ∈ dawgNodes S ↔ ∃ w, IsSubstr S w ∧ endPos S w = v := by
  simp [dawgNodes, mem_substrFinset_iff]

/-- Longest representative `Long(v)` of a substring `w`'s equivalence class (`main.tex:525`). -/
noncomputable def dawgLong (S : List (List α)) (w : List α) : List α :=
  if h : (dawgClass S w).Nonempty then
    Classical.choose ((dawgClass S w).exists_max_image List.length h)
  else []

theorem dawgLong_mem_class {S : List (List α)} {w : List α} (hw : IsSubstr S w) :
    dawgLong S w ∈ dawgClass S w := by
  have hne : (dawgClass S w).Nonempty := ⟨w, mem_dawgClass_iff.mpr ⟨hw, rfl⟩⟩
  unfold dawgLong
  simp only [hne, ↓reduceDIte]
  exact (Classical.choose_spec ((dawgClass S w).exists_max_image List.length hne)).1

theorem length_le_dawgLong {S : List (List α)} {w u : List α} (hu : IsSubstr S u)
    (heq : endPos S u = endPos S w) : u.length ≤ (dawgLong S w).length := by
  have hne : (dawgClass S w).Nonempty := ⟨u, mem_dawgClass_iff.mpr ⟨hu, heq⟩⟩
  unfold dawgLong
  simp only [hne, ↓reduceDIte]
  exact (Classical.choose_spec ((dawgClass S w).exists_max_image List.length hne)).2 u
    (mem_dawgClass_iff.mpr ⟨hu, heq⟩)

theorem eq_dawgLong_of_max {S : List (List α)} (hS : S ≠ []) {w u : List α}
    (hu : IsSubstr S u) (heq : endPos S u = endPos S w)
    (hmax : ∀ x, IsSubstr S x → endPos S x = endPos S w → x.length ≤ u.length) :
    u = dawgLong S w := by
  have hw_sub : IsSubstr S w :=
    (endPos_nonempty_iff hS).mp (heq ▸ (endPos_nonempty_iff hS).mpr hu)
  have hL_mem := mem_dawgClass_iff.mp (dawgLong_mem_class hw_sub)
  have hlen1 : u.length ≤ (dawgLong S w).length := length_le_dawgLong hu heq
  have hlen2 : (dawgLong S w).length ≤ u.length := hmax _ hL_mem.1 hL_mem.2
  obtain ⟨p, hp⟩ := (endPos_nonempty_iff hS).mpr hu
  have hpL : p ∈ endPos S (dawgLong S w) := hL_mem.2.symm ▸ heq.symm ▸ hp
  rcases suffix_or_suffix_of_mem_endPos hp hpL with hs | hs
  · exact hs.eq_of_length (Nat.le_antisymm hlen1 hlen2)
  · exact (hs.eq_of_length (Nat.le_antisymm hlen2 hlen1)).symm

/-- Shortest representative `short(v)` of a substring `w`'s equivalence class. -/
noncomputable def dawgShort (S : List (List α)) (w : List α) : List α :=
  if h : (dawgClass S w).Nonempty then
    Classical.choose ((dawgClass S w).exists_min_image List.length h)
  else []

theorem dawgShort_mem_class {S : List (List α)} {w : List α} (hw : IsSubstr S w) :
    dawgShort S w ∈ dawgClass S w := by
  have hne : (dawgClass S w).Nonempty := ⟨w, mem_dawgClass_iff.mpr ⟨hw, rfl⟩⟩
  unfold dawgShort
  simp only [hne, ↓reduceDIte]
  exact (Classical.choose_spec ((dawgClass S w).exists_min_image List.length hne)).1

theorem dawgShort_length_le {S : List (List α)} {w u : List α} (hu : IsSubstr S u)
    (heq : endPos S u = endPos S w) : (dawgShort S w).length ≤ u.length := by
  have hne : (dawgClass S w).Nonempty := ⟨u, mem_dawgClass_iff.mpr ⟨hu, heq⟩⟩
  unfold dawgShort
  simp only [hne, ↓reduceDIte]
  exact (Classical.choose_spec ((dawgClass S w).exists_min_image List.length hne)).2 u
    (mem_dawgClass_iff.mpr ⟨hu, heq⟩)

theorem dawgLong_congr {S : List (List α)} {u v : List α} (h : endPos S u = endPos S v) :
    dawgLong S u = dawgLong S v := by
  have hc : dawgClass S u = dawgClass S v := by simp [dawgClass, h]
  unfold dawgLong; simp [hc]

theorem dawgShort_congr {S : List (List α)} {u v : List α} (h : endPos S u = endPos S v) :
    dawgShort S u = dawgShort S v := by
  have hc : dawgClass S u = dawgClass S v := by simp [dawgClass, h]
  unfold dawgShort; simp [hc]

/-- If two string sets induce the same `dawgClass`, their `dawgLong` representatives coincide. -/
theorem dawgLong_eq_of_class_eq {S₁ S₂ : List (List α)} {u v : List α}
    (h : dawgClass S₁ u = dawgClass S₂ v) : dawgLong S₁ u = dawgLong S₂ v := by
  unfold dawgLong; simp [h]

/-- If two string sets induce the same `dawgClass`, their `dawgShort` representatives coincide. -/
theorem dawgShort_eq_of_class_eq {S₁ S₂ : List (List α)} {u v : List α}
    (h : dawgClass S₁ u = dawgClass S₂ v) : dawgShort S₁ u = dawgShort S₂ v := by
  unfold dawgShort; simp [h]

/-- On the empty string set `[]`, every `endPos` set is empty. -/
theorem endPos_nil_set (w : List α) : endPos ([] : List (List α)) w = ∅ := by
  ext ⟨i, j⟩
  simp [mem_endPos_iff]

theorem dawgLong_nil {S : List (List α)} (hS : S ≠ []) : dawgLong S [] = [] := by
  symm
  refine eq_dawgLong_of_max hS (Or.inl rfl) rfl fun x _ hxeq => ?_
  have h0 : (0, 0) ∈ endPos S [] :=
    mem_endPos_iff.mpr ⟨List.length_pos_of_ne_nil hS, Nat.zero_le _, List.nil_suffix⟩
  rw [← hxeq] at h0
  obtain ⟨_, _, hsuf⟩ := mem_endPos_iff.mp h0
  simp only [List.take_zero, List.suffix_nil] at hsuf
  simp [hsuf]

/-- **Observation 1 (`obs:LPT`, `main.tex:539–543`)**:
For every string `S_i ∈ S` and every prefix `p <+: S_i`, `p` is the unique longest string in its
DAWG equivalence class (`p = Long([p]_𝒮)`), and consequently every edge along the path spelling
out `S_i` from the source of `DAWG(𝒮)` is a primary edge (lies in `LPT(𝒮)`). -/
theorem obs_LPT {S : List (List α)} (hS : S ≠ []) {s p : List α} (hs : s ∈ S) (hp : p <+: s) :
    p = dawgLong S p := by
  rcases List.mem_iff_getElem.mp hs with ⟨i, hi, rfl⟩
  have hp_sub : IsSubstr S p := Or.inr ⟨S[i], List.getElem_mem hi, hp.isInfix⟩
  have hp_take : S[i].take p.length = p := by rcases hp with ⟨t, ht⟩; rw [← ht, List.take_left]
  refine eq_dawgLong_of_max hS hp_sub rfl fun x _ hxeq => ?_
  have hmem : (i, p.length) ∈ endPos S p :=
    mem_endPos_iff.mpr ⟨hi, hp.length_le, hp_take.symm ▸ List.suffix_rfl⟩
  rw [← hxeq] at hmem
  obtain ⟨_, _, hsuf⟩ := mem_endPos_iff.mp hmem
  rw [hp_take] at hsuf
  exact hsuf.length_le

/-- Primary-edge corollary of Observation 1 (`obs:LPT`): every prefix step `(p, a, p ++ [a])` along
any `s ∈ S` increases `|Long(·)|` by exactly `1`. -/
theorem obs_LPT_primary_edge {S : List (List α)} (hS : S ≠ []) {s p : List α} {a : α}
    (hs : s ∈ S) (hp : p ++ [a] <+: s) :
    (dawgLong S p).length + 1 = (dawgLong S (p ++ [a])).length := by
  have h1 := obs_LPT hS hs ((List.prefix_append p [a]).trans hp)
  have h2 := obs_LPT hS hs hp
  rw [← h1, ← h2]; simp

/-- Canonical longest representative `dawgLongOf S v` for a DAWG vertex `v ∈ dawgNodes S`. -/
noncomputable def dawgLongOf (S : List (List α)) (v : Finset (ℕ × ℕ)) : List α :=
  if h : ∃ w ∈ substrFinset S, endPos S w = v then
    dawgLong S (Classical.choose h)
  else []

theorem dawgLongOf_endPos {S : List (List α)} {w : List α} (hw : IsSubstr S w) :
    dawgLongOf S (endPos S w) = dawgLong S w := by
  have hex : ∃ x ∈ substrFinset S, endPos S x = endPos S w :=
    ⟨w, mem_substrFinset_iff.mpr hw, rfl⟩
  unfold dawgLongOf
  simp only [hex, ↓reduceDIte]
  exact dawgLong_congr (Classical.choose_spec hex).2

/-- Canonical shortest representative `short(v)` for a DAWG vertex `v ∈ dawgNodes S`. -/
noncomputable def dawgShortOf (S : List (List α)) (v : Finset (ℕ × ℕ)) : List α :=
  if h : ∃ w ∈ substrFinset S, endPos S w = v then
    dawgShort S (Classical.choose h)
  else []

theorem dawgShortOf_endPos {S : List (List α)} {w : List α} (hw : IsSubstr S w) :
    dawgShortOf S (endPos S w) = dawgShort S w := by
  have hex : ∃ x ∈ substrFinset S, endPos S x = endPos S w :=
    ⟨w, mem_substrFinset_iff.mpr hw, rfl⟩
  unfold dawgShortOf
  simp only [hex, ↓reduceDIte]
  exact dawgShort_congr (Classical.choose_spec hex).2

end EndPosTheory

/-! ## Section 2: DAWG Edges and `O(n)` Vertex & Edge Count Bounds -/

section DAWGGraph

variable {α : Type*} [DecidableEq α]

/-- Exact finite set of edges `E(DAWG(𝒮)) = {([x]_𝒮, b, [xb]_𝒮) | x, xb ∈ Substr(𝒮)}`
(`main.tex:495`). -/
def dawgEdges (S : List (List α)) : Finset (Finset (ℕ × ℕ) × α × Finset (ℕ × ℕ)) :=
  (substrFinset S).biUnion fun w =>
    match w.reverse with
    | [] => ∅
    | b :: revInit => {(endPos S revInit.reverse, b, endPos S w)}

theorem mem_dawgEdges_iff {S : List (List α)} {u v : Finset (ℕ × ℕ)} {b : α} :
    (u, b, v) ∈ dawgEdges S ↔
      ∃ x, IsSubstr S x ∧ IsSubstr S (x ++ [b]) ∧ endPos S x = u ∧ endPos S (x ++ [b]) = v := by
  unfold dawgEdges
  simp only [Finset.mem_biUnion, mem_substrFinset_iff]
  constructor
  · rintro ⟨w, hw, hmem⟩
    cases hrev : w.reverse with
    | nil => simp [hrev] at hmem
    | cons c revInit =>
      simp only [hrev, Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨hu, rfl, hv⟩
      have hw_eq : w = revInit.reverse ++ [b] := by
        have h1 := congrArg List.reverse hrev
        simp only [List.reverse_reverse, List.reverse_cons] at h1
        exact h1
      have hx_sub : IsSubstr S revInit.reverse := by
        rcases hw with rfl | ⟨s, hs, hinf⟩
        · simp at hw_eq
        · right; exact ⟨s, hs, (List.prefix_append _ _).isInfix.trans (hw_eq ▸ hinf)⟩
      exact ⟨revInit.reverse, hx_sub, hw_eq ▸ hw, hu.symm, hw_eq ▸ hv.symm⟩
  · rintro ⟨x, _, hxb, hu, hv⟩
    refine ⟨x ++ [b], hxb, ?_⟩
    simp [hu, hv]

/-- A DAWG edge `(u, b, v)` is **primary** iff `|Long(u)| + 1 = |Long(v)|` (`main.tex:530–533`). -/
noncomputable def IsPrimaryEdge (S : List (List α))
    (e : Finset (ℕ × ℕ) × α × Finset (ℕ × ℕ)) : Prop :=
  (dawgLongOf S e.1).length + 1 = (dawgLongOf S e.2.2).length

/-- Every DAWG edge `(u, b, v)` satisfies `|Long(u)| + 1 ≤ |Long(v)|`. -/
theorem dawgEdge_length_le {S : List (List α)} {u v : Finset (ℕ × ℕ)} {b : α}
    (he : (u, b, v) ∈ dawgEdges S) :
    (dawgLongOf S u).length + 1 ≤ (dawgLongOf S v).length := by
  obtain ⟨x, hx, hxb, rfl, rfl⟩ := mem_dawgEdges_iff.mp he
  rw [dawgLongOf_endPos hx, dawgLongOf_endPos hxb]
  have hLx := mem_dawgClass_iff.mp (dawgLong_mem_class hx)
  have hLb_ep : endPos S (dawgLong S x ++ [b]) = endPos S (x ++ [b]) :=
    endPos_append_singleton_eq hLx.2 b
  by_cases hS : S = []
  · subst hS
    rcases hxb with h0 | ⟨_, hs, _⟩
    · simp at h0
    · simp at hs
  · have hLb_sub : IsSubstr S (dawgLong S x ++ [b]) :=
      (endPos_nonempty_iff hS).mp (hLb_ep.symm ▸ (endPos_nonempty_iff hS).mpr hxb)
    have hle := length_le_dawgLong hLb_sub hLb_ep
    simpa using hle

omit [DecidableEq α] in
/-- Positive ending-position universe `{(i, j) | i < |S|, 1 ≤ j ≤ |S[i]|}` of size `totalLen S`. -/
private def posUniverseAux : ℕ → List (List α) → Finset (ℕ × ℕ)
  | _, [] => ∅
  | idx, s :: rest =>
    (((List.range s.length).toFinset).image fun j => (idx, j + 1)) ∪ posUniverseAux (idx + 1) rest

omit [DecidableEq α] in
private theorem mem_posUniverseAux_iff {idx : ℕ} {S : List (List α)} {p : ℕ × ℕ} :
    p ∈ posUniverseAux idx S ↔
      ∃ (hi : idx ≤ p.1 ∧ p.1 - idx < S.length),
        1 ≤ p.2 ∧ p.2 ≤ (S[p.1 - idx]'hi.2).length := by
  induction S generalizing idx with
  | nil => simp [posUniverseAux]
  | cons s rest ih =>
    rcases p with ⟨i, j⟩
    simp only [posUniverseAux, Finset.mem_union, Finset.mem_image, List.mem_toFinset,
      List.mem_range, Prod.mk.injEq, ih]
    constructor
    · rintro (⟨k, hk, rfl, rfl⟩ | ⟨⟨hge, hlt⟩, hj1, hj2⟩)
      · refine ⟨⟨le_rfl, by simp⟩, by omega, ?_⟩
        simp only [Nat.sub_self, List.getElem_cons_zero]; omega
      · refine ⟨⟨by omega, by simp; omega⟩, hj1, ?_⟩
        have hsub : i - idx = (i - (idx + 1)) + 1 := by omega
        simpa [hsub] using hj2
    · rintro ⟨⟨hge, hlt⟩, hj1, hj2⟩
      by_cases heq : i = idx
      · subst heq
        left
        simp only [Nat.sub_self, List.getElem_cons_zero] at hj2
        exact ⟨j - 1, by omega, rfl, by omega⟩
      · right
        have hsub : i - idx = (i - (idx + 1)) + 1 := by omega
        have hj2' : j ≤ (rest[i - (idx + 1)]'(by simp at hlt; omega)).length := by
          simpa [hsub] using hj2
        exact ⟨⟨by omega, by simp at hlt; omega⟩, hj1, hj2'⟩

omit [DecidableEq α] in
private theorem card_posUniverseAux (idx : ℕ) (S : List (List α)) :
    (posUniverseAux idx S).card = totalLen S := by
  induction S generalizing idx with
  | nil => simp [posUniverseAux]
  | cons s rest ih =>
    unfold posUniverseAux
    have hdisj : Disjoint (((List.range s.length).toFinset).image fun j => (idx, j + 1))
        (posUniverseAux (idx + 1) rest) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨j, _, rfl⟩
      obtain ⟨⟨hge, _⟩, _, _⟩ := mem_posUniverseAux_iff.mp hp2
      dsimp only at hge
      omega
    rw [Finset.card_union_of_disjoint hdisj, ih (idx + 1), totalLen_cons]
    rw [Finset.card_image_of_injective _ (fun a b h => by have := (Prod.mk.inj h).2; omega)]
    simp [List.toFinset_card_of_nodup List.nodup_range]

/-- **Vertex-count bound `|V(DAWG(𝒮))| ≤ 2 ‖𝒮‖ + 1`** (`main.tex:545`):
proved directly via the laminar family of nonempty `EndPos` subsets inside positive ending
positions `{(i, j) | i < |𝒮|, 1 ≤ j ≤ |S_i|}` of cardinality `‖𝒮‖`. -/
theorem card_dawgNodes_le {S : List (List α)} :
    (dawgNodes S).card ≤ 2 * totalLen S + 1 := by
  by_cases hS : S = []
  · subst hS
    have hsub : substrFinset ([] : List (List α)) = {[]} := by simp [substrFinset]
    simp [dawgNodes, hsub]
  · have hlaminar : ∀ (n : ℕ) (U : Finset (ℕ × ℕ)) (F : Finset (Finset (ℕ × ℕ))),
        U.card = n →
        (∀ A ∈ F, A.Nonempty ∧ A ⊆ U) →
        (∀ A ∈ F, ∀ B ∈ F, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) →
        F.card ≤ 2 * n - 1 := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro U F hU hsub hlam
        by_cases hF : F = ∅
        · subst hF; simp
        · set F' := F.erase U with hF'_def
          by_cases hF' : F' = ∅
          · have hUin : U ∈ F := by
              by_contra hnot
              have heq := Finset.erase_eq_of_notMem hnot
              rw [← hF'_def] at heq
              exact hF (heq.symm.trans hF')
            have hcard : F.card = 1 := by
              have h1 := Finset.card_erase_add_one hUin
              rw [← hF'_def, hF'] at h1
              simpa using h1.symm
            have hn_pos : 0 < n := hU ▸ Finset.card_pos.mpr (hsub U hUin).1
            omega
          · obtain ⟨M, hMF', hMmax⟩ :=
              F'.exists_max_image Finset.card (Finset.nonempty_iff_ne_empty.mpr hF')
            have hMF : M ∈ F := Finset.mem_of_mem_erase hMF'
            have hM_ne : M.Nonempty := (hsub M hMF).1
            have hM_sub : M ⊆ U := (hsub M hMF).2
            have hM_pos : 0 < M.card := Finset.card_pos.mpr hM_ne
            have hM_lt : M.card < n := by
              have hne_MU : M ≠ U := Finset.ne_of_mem_erase hMF'
              rw [← hU]
              exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hM_sub, hne_MU⟩)
            set F1 := F'.filter fun A => A ⊆ M
            set F2 := F'.filter fun A => Disjoint A M
            have hpart : F' ⊆ F1 ∪ F2 := by
              intro A hA
              have hAF : A ∈ F := Finset.mem_of_mem_erase hA
              rcases hlam A hAF M hMF with hdisj | hAM | hMA
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hA, hdisj⟩)
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hA, hAM⟩)
              · have hlen_eq : A.card = M.card :=
                  Nat.le_antisymm (hMmax A hA) (Finset.card_le_card hMA)
                have hAEq : A = M :=
                  (Finset.eq_of_subset_of_card_le hMA (le_of_eq hlen_eq)).symm
                exact Finset.mem_union_left _
                  (Finset.mem_filter.mpr ⟨hA, hAEq ▸ Finset.Subset.rfl⟩)
            have hF1_le : F1.card ≤ 2 * M.card - 1 :=
              ih M.card hM_lt M F1 rfl
                (fun A hA =>
                  ⟨(hsub A (Finset.mem_of_mem_erase (Finset.mem_filter.mp hA).1)).1,
                    (Finset.mem_filter.mp hA).2⟩)
                (fun A hA B hB =>
                  hlam A (Finset.mem_of_mem_erase (Finset.mem_filter.mp hA).1)
                    B (Finset.mem_of_mem_erase (Finset.mem_filter.mp hB).1))
            have hcard_sdiff : (U \ M).card = n - M.card := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hM_sub, hU]
            have hF2_le : F2.card ≤ 2 * (n - M.card) - 1 := by
              have hsdiff_lt : (U \ M).card < n := by omega
              have h := ih (U \ M).card hsdiff_lt (U \ M) F2 rfl
                (fun A hA => by
                  have hAF := Finset.mem_of_mem_erase (Finset.mem_filter.mp hA).1
                  have hdisj := (Finset.mem_filter.mp hA).2
                  exact ⟨(hsub A hAF).1, Finset.subset_sdiff.mpr ⟨(hsub A hAF).2, hdisj⟩⟩)
                (fun A hA B hB =>
                  hlam A (Finset.mem_of_mem_erase (Finset.mem_filter.mp hA).1)
                    B (Finset.mem_of_mem_erase (Finset.mem_filter.mp hB).1))
              rwa [hcard_sdiff] at h
            have hF'_le : F'.card ≤ F1.card + F2.card :=
              (Finset.card_le_card hpart).trans (Finset.card_union_le F1 F2)
            by_cases hUin : U ∈ F
            · have hcard := Finset.card_erase_add_one hUin
              rw [← hF'_def] at hcard
              omega
            · have hcard : F' = F := Finset.erase_eq_of_notMem hUin
              rw [← hcard]
              omega
    set U := posUniverseAux 0 S
    have hU_card : U.card = totalLen S := card_posUniverseAux 0 S
    set F := (dawgNodes S).erase (endPos S []) with hF_def
    have hF_sub : ∀ A ∈ F, A.Nonempty ∧ A ⊆ U := by
      intro A hA
      have hne0 : A ≠ endPos S [] := Finset.ne_of_mem_erase hA
      have hmem : A ∈ dawgNodes S := Finset.mem_of_mem_erase hA
      rcases Finset.mem_image.mp hmem with ⟨w, hw, rfl⟩
      have hw_sub : IsSubstr S w := mem_substrFinset_iff.mp hw
      refine ⟨(endPos_nonempty_iff hS).mpr hw_sub, ?_⟩
      intro ⟨i, j⟩ hij
      obtain ⟨hi, hj, hsuf⟩ := mem_endPos_iff.mp hij
      dsimp only at hi hj hsuf
      have hw_ne : w ≠ [] := fun h0 => hne0 (by simp [h0])
      have hj_pos : 1 ≤ j := by
        have hlen := hsuf.length_le
        rw [List.length_take, Nat.min_eq_left hj] at hlen
        have := List.length_pos_of_ne_nil hw_ne
        omega
      exact mem_posUniverseAux_iff.mpr
        ⟨⟨Nat.zero_le i, by simpa using hi⟩, hj_pos, by simpa using hj⟩
    have hF_lam : ∀ A ∈ F, ∀ B ∈ F, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A := by
      intro A hA B hB
      rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hA) with ⟨u, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hB) with ⟨v, _, rfl⟩
      by_cases hdisj : Disjoint (endPos S u) (endPos S v)
      · exact Or.inl hdisj
      · rw [Finset.not_disjoint_iff] at hdisj
        rcases hdisj with ⟨p, hpu, hpv⟩
        rcases suffix_or_suffix_of_mem_endPos hpu hpv with huv | hvu
        · exact Or.inr (Or.inr (endPos_subset_of_suffix huv))
        · exact Or.inr (Or.inl (endPos_subset_of_suffix hvu))
    have hF_le : F.card ≤ 2 * totalLen S - 1 := hlaminar (totalLen S) U F hU_card hF_sub hF_lam
    have hroot_mem : endPos S [] ∈ dawgNodes S :=
      Finset.mem_image.mpr ⟨[], mem_substrFinset_iff.mpr (Or.inl rfl), rfl⟩
    have hcard_eq := Finset.card_erase_add_one hroot_mem
    rw [← hF_def] at hcard_eq
    omega

/-- **Edge-count bound `|E(DAWG(𝒮))| ≤ 3 ‖𝒮‖`** (`main.tex:545`):
every non-root node has at most 1 primary in-edge (`≤ |V| - 1 ≤ 2 ‖𝒮‖`), and secondary edges
inject into positive positions `{(i, p) | i < |𝒮|, 1 ≤ p ≤ |S_i|}` (`≤ ‖𝒮‖`). -/
theorem card_dawgEdges_le {S : List (List α)} :
    (dawgEdges S).card ≤ 3 * totalLen S := by
  classical
  by_cases hS : S = []
  · subst hS
    have hE : dawgEdges ([] : List (List α)) = ∅ := by
      ext e
      simp only [Finset.notMem_empty, iff_false]
      rcases e with ⟨u, b, v⟩
      rw [mem_dawgEdges_iff]
      rintro ⟨x, _, hxb, _, _⟩
      rcases hxb with h0 | ⟨_, hs, _⟩
      · simp at h0
      · simp at hs
    simp [hE]
  · set P := (dawgEdges S).filter (IsPrimaryEdge S)
    set Q := (dawgEdges S).filter fun e => ¬ IsPrimaryEdge S e
    have hsplit : (dawgEdges S).card = P.card + Q.card :=
      (Finset.card_filter_add_card_filter_not (s := dawgEdges S)
        (p := IsPrimaryEdge S)).symm
    -- Part 1: `P.card ≤ ((dawgNodes S).erase (endPos S [])).card ≤ 2 * totalLen S`.
    have hP_le : P.card ≤ 2 * totalLen S := by
      have hmaps : Set.MapsTo (fun e : Finset (ℕ × ℕ) × α × Finset (ℕ × ℕ) => e.2.2)
          (↑P : Set _) (↑((dawgNodes S).erase (endPos S [])) : Set _) := by
        intro ⟨u, b, v⟩ he
        have heE : (u, b, v) ∈ dawgEdges S := (Finset.mem_filter.mp he).1
        obtain ⟨x, _, hxb, _, rfl⟩ := mem_dawgEdges_iff.mp heE
        refine Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨?_, ?_⟩)
        · intro heq
          dsimp only at heq
          have hlen := dawgEdge_length_le heE
          rw [heq, dawgLongOf_endPos (Or.inl rfl), dawgLong_nil hS] at hlen
          simp at hlen
        · exact Finset.mem_image.mpr ⟨x ++ [b], mem_substrFinset_iff.mpr hxb, rfl⟩
      have hinj : Set.InjOn (fun e : Finset (ℕ × ℕ) × α × Finset (ℕ × ℕ) => e.2.2)
          (↑P : Set _) := by
        intro ⟨u₁, b₁, v₁⟩ h1 ⟨u₂, b₂, v₂⟩ h2 hv
        dsimp only at hv
        subst hv
        have hE1 : (u₁, b₁, v₁) ∈ dawgEdges S := (Finset.mem_filter.mp h1).1
        have hP1 : IsPrimaryEdge S (u₁, b₁, v₁) := (Finset.mem_filter.mp h1).2
        have hE2 : (u₂, b₂, v₁) ∈ dawgEdges S := (Finset.mem_filter.mp h2).1
        have hP2 : IsPrimaryEdge S (u₂, b₂, v₁) := (Finset.mem_filter.mp h2).2
        obtain ⟨x₁, hx₁, hx₁b, rfl, hv₁⟩ := mem_dawgEdges_iff.mp hE1
        obtain ⟨x₂, hx₂, hx₂b, rfl, hv₂⟩ := mem_dawgEdges_iff.mp hE2
        have hstep : ∀ (x : List α) (b : α), IsSubstr S x → IsSubstr S (x ++ [b]) →
            endPos S (x ++ [b]) = v₁ →
            (dawgLongOf S (endPos S x)).length + 1 = (dawgLongOf S v₁).length →
            dawgLong S x ++ [b] = dawgLongOf S v₁ := by
          intro x b hx hxb hveq hplen
          have hLx := mem_dawgClass_iff.mp (dawgLong_mem_class hx)
          have hep : endPos S (dawgLong S x ++ [b]) = v₁ :=
            (endPos_append_singleton_eq hLx.2 b).trans hveq
          have hsub : IsSubstr S (dawgLong S x ++ [b]) :=
            (endPos_nonempty_iff hS).mp (hep.symm ▸ hveq ▸ (endPos_nonempty_iff hS).mpr hxb)
          rw [← hveq, dawgLongOf_endPos hxb] at hplen ⊢
          rw [dawgLongOf_endPos hx] at hplen
          refine eq_dawgLong_of_max hS hsub (hep.trans hveq.symm) fun y hy hyeq => ?_
          have hle := length_le_dawgLong hy hyeq
          simp only [List.length_append, List.length_singleton]
          omega
        have heq1 := hstep x₁ b₁ hx₁ hx₁b hv₁ hP1
        have heq2 := hstep x₂ b₂ hx₂ hx₂b hv₂ hP2
        have hcomb : dawgLong S x₁ ++ [b₁] = dawgLong S x₂ ++ [b₂] := heq1.trans heq2.symm
        have hL_eq : dawgLong S x₁ = dawgLong S x₂ := List.append_inj_left' hcomb rfl
        have hb_eq : b₁ = b₂ := List.singleton_inj.mp (List.append_inj_right' hcomb rfl)
        have hu_eq : endPos S x₁ = endPos S x₂ := by
          have h1c := (mem_dawgClass_iff.mp (dawgLong_mem_class hx₁)).2
          have h2c := (mem_dawgClass_iff.mp (dawgLong_mem_class hx₂)).2
          rw [← h1c, hL_eq, h2c]
        simp [hu_eq, hb_eq]
      have hcard_le := Finset.card_le_card_of_injOn _ hmaps hinj
      have hroot_mem : endPos S [] ∈ dawgNodes S :=
        Finset.mem_image.mpr ⟨[], mem_substrFinset_iff.mpr (Or.inl rfl), rfl⟩
      have hcard_nodes := card_dawgNodes_le (S := S)
      have herase := Finset.card_erase_add_one hroot_mem
      omega
    -- Part 2: Secondary edges `Q` inject into positive positions `U = posUniverseAux 0 S`.
    set U := posUniverseAux 0 S
    have hU_card : U.card = totalLen S := card_posUniverseAux 0 S
    let pickPos : Finset (ℕ × ℕ) → ℕ × ℕ := fun v =>
      if h : v.Nonempty then Classical.choose h else (0, 0)
    have hpick_mem : ∀ {v : Finset (ℕ × ℕ)}, v.Nonempty → pickPos v ∈ v := by
      intro v hv; simp [pickPos, hv, Classical.choose_spec hv]
    let ψ : Finset (ℕ × ℕ) × α × Finset (ℕ × ℕ) → ℕ × ℕ := fun e =>
      let p := pickPos e.2.2
      (p.1, p.2 - ((dawgLongOf S e.1).length + 1))
    have hQ_info : ∀ {u v : Finset (ℕ × ℕ)} {b : α}, (u, b, v) ∈ Q →
        ∃ (hi : (pickPos v).1 < S.length),
          (dawgLongOf S u).length + 1 < (dawgLongOf S v).length ∧
          (dawgLongOf S v).length ≤ (pickPos v).2 ∧
          (pickPos v).2 ≤ S[(pickPos v).1].length ∧
          dawgLongOf S u ++ [b] =
            (S[(pickPos v).1].take (pickPos v).2).drop
              ((pickPos v).2 - ((dawgLongOf S u).length + 1)) ∧
          endPos S (dawgLongOf S u ++ [b]) = v ∧
          endPos S (dawgLongOf S v) = v ∧
          endPos S (dawgLongOf S u) = u ∧
          IsSubstr S (dawgLongOf S u) ∧
          dawgLong S (dawgLongOf S u) = dawgLongOf S u := by
      intro u v b heQ
      have heE : (u, b, v) ∈ dawgEdges S := (Finset.mem_filter.mp heQ).1
      have hnotP : ¬ IsPrimaryEdge S (u, b, v) := (Finset.mem_filter.mp heQ).2
      have hle := dawgEdge_length_le heE
      have hlt : (dawgLongOf S u).length + 1 < (dawgLongOf S v).length := by
        unfold IsPrimaryEdge at hnotP; dsimp only at hnotP; omega
      obtain ⟨x, hx, hxb, rfl, rfl⟩ := mem_dawgEdges_iff.mp heE
      have hv_ne : (endPos S (x ++ [b])).Nonempty := (endPos_nonempty_iff hS).mpr hxb
      have hp_mem : pickPos (endPos S (x ++ [b])) ∈ endPos S (x ++ [b]) := hpick_mem hv_ne
      have hLx := mem_dawgClass_iff.mp (dawgLong_mem_class hx)
      have hLv := mem_dawgClass_iff.mp (dawgLong_mem_class hxb)
      have hLxb_ep : endPos S (dawgLong S x ++ [b]) = endPos S (x ++ [b]) :=
        endPos_append_singleton_eq hLx.2 b
      have hp_Lv : pickPos (endPos S (x ++ [b])) ∈ endPos S (dawgLong S (x ++ [b])) :=
        hLv.2.symm ▸ hp_mem
      have hp_Lxb : pickPos (endPos S (x ++ [b])) ∈ endPos S (dawgLong S x ++ [b]) :=
        hLxb_ep.symm ▸ hp_mem
      obtain ⟨hi, hj, hsuf_Lv⟩ := mem_endPos_iff.mp hp_Lv
      obtain ⟨_, _, hsuf_Lxb⟩ := mem_endPos_iff.mp hp_Lxb
      have hLv_len : (dawgLong S (x ++ [b])).length ≤ (pickPos (endPos S (x ++ [b]))).2 := by
        have h := hsuf_Lv.length_le
        rw [List.length_take, Nat.min_eq_left hj] at h; exact h
      rw [dawgLongOf_endPos hx, dawgLongOf_endPos hxb] at hlt ⊢
      refine ⟨hi, hlt, hLv_len, hj, ?_, hLxb_ep, hLv.2, hLx.2, hLx.1, dawgLong_congr hLx.2⟩
      rcases hsuf_Lxb with ⟨pref, hpref⟩
      have hpref_len : pref.length =
          (pickPos (endPos S (x ++ [b]))).2 - ((dawgLong S x).length + 1) := by
        have h := congrArg List.length hpref
        rw [List.length_append, List.length_append, List.length_singleton,
          List.length_take, Nat.min_eq_left hj] at h
        omega
      rw [← hpref, ← hpref_len, List.drop_left]
    have hQ_maps : Set.MapsTo ψ (↑Q : Set _) (↑U : Set _) := by
      intro ⟨u, b, v⟩ heQ
      obtain ⟨hi, hlt, hLv_le, hj, _, _, _, _, _, _⟩ := hQ_info heQ
      simp only [ψ, Finset.mem_coe]
      refine mem_posUniverseAux_iff.mpr ⟨⟨Nat.zero_le _, by simpa using hi⟩, ?_, ?_⟩
      · dsimp only; omega
      · dsimp only; simp only [Nat.sub_zero]; omega
    have hQ_inj : Set.InjOn ψ (↑Q : Set _) := by
      have hno_lt : ∀ {u₁ v₁ u₂ v₂ : Finset (ℕ × ℕ)} {b₁ b₂ : α},
          (u₁, b₁, v₁) ∈ Q → (u₂, b₂, v₂) ∈ Q →
          ψ (u₁, b₁, v₁) = ψ (u₂, b₂, v₂) →
          (dawgLongOf S u₁).length + 1 < (dawgLongOf S u₂).length + 1 → False := by
        intro u₁ v₁ u₂ v₂ b₁ b₂ h1 h2 hψ hlt12
        obtain ⟨hi1, hlt1, hLv1_le, hj1, hdrop1, hep1, hLv1_ep, _, _, _⟩ := hQ_info h1
        obtain ⟨hi2, hlt2, hLv2_le, hj2, hdrop2, _, _, hLu2_ep, hu2_sub, hLu2_long⟩ := hQ_info h2
        have hfst : (pickPos v₁).1 = (pickPos v₂).1 := (Prod.mk.inj hψ).1
        have hsnd : (pickPos v₁).2 - ((dawgLongOf S u₁).length + 1) =
            (pickPos v₂).2 - ((dawgLongOf S u₂).length + 1) := (Prod.mk.inj hψ).2
        generalize hpi : (pickPos v₁).1 = i at hi1 hj1 hdrop1 hfst
        generalize hpj1 : (pickPos v₁).2 = j₁ at hLv1_le hj1 hdrop1 hsnd
        generalize hpj2 : (pickPos v₂).2 = j₂ at hLv2_le hj2 hdrop2 hsnd
        have hj2_le : j₂ ≤ S[i].length := by subst hfst; exact hj2
        have hdrop2' : dawgLongOf S u₂ ++ [b₂] =
            (S[i].take j₂).drop (j₁ - ((dawgLongOf S u₁).length + 1)) := by
          rw [hsnd]; subst hfst; exact hdrop2
        set s := j₁ - ((dawgLongOf S u₁).length + 1)
        have hj1_lt_j2 : j₁ < j₂ := by omega
        have hLu2_eq : dawgLongOf S u₂ = (S[i].take (j₂ - 1)).drop s := by
          have hdl := congrArg List.dropLast hdrop2'
          rw [List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton,
            List.append_nil] at hdl
          have htake_dl : ((S[i].take j₂).drop s).dropLast = (S[i].take (j₂ - 1)).drop s := by
            rw [List.dropLast_eq_take, List.length_drop, List.length_take,
              Nat.min_eq_left hj2_le, List.take_drop, List.take_take,
              Nat.min_eq_left (by omega)]
            rw [show s + (j₂ - s - 1) = j₂ - 1 by omega]
          exact hdl.trans htake_dl
        set mid := (S[i].take (j₂ - 1)).drop j₁
        have hdecomp : dawgLongOf S u₂ = (dawgLongOf S u₁ ++ [b₁]) ++ mid := by
          rw [hLu2_eq, hdrop1]
          have h1eq : (S[i].take j₁).drop s = ((S[i].take (j₂ - 1)).drop s).take (j₁ - s) := by
            rw [List.take_drop, List.take_take, Nat.min_eq_left (by omega)]
            rw [show s + (j₁ - s) = j₁ by omega]
          have h2eq : mid = ((S[i].take (j₂ - 1)).drop s).drop (j₁ - s) := by
            rw [List.drop_drop, show s + (j₁ - s) = j₁ by omega]
          rw [h1eq, h2eq, List.take_append_drop]
        have hep_mid : endPos S (dawgLongOf S v₁ ++ mid) = u₂ := by
          have h1eq : endPos S (dawgLongOf S v₁) = endPos S (dawgLongOf S u₁ ++ [b₁]) :=
            hLv1_ep.trans hep1.symm
          rw [endPos_append_eq h1eq mid, ← hdecomp, hLu2_ep]
        have hne_u2 : u₂.Nonempty := hLu2_ep ▸ (endPos_nonempty_iff hS).mpr hu2_sub
        have hv1m_sub : IsSubstr S (dawgLongOf S v₁ ++ mid) :=
          (endPos_nonempty_iff hS).mp (hep_mid.symm ▸ hne_u2)
        have hlen_le := length_le_dawgLong hv1m_sub (hep_mid.trans hLu2_ep.symm)
        rw [hLu2_long] at hlen_le
        have hlen_decomp := congrArg List.length hdecomp
        simp only [List.length_append, List.length_singleton] at hlen_le hlen_decomp
        omega
      intro ⟨u₁, b₁, v₁⟩ h1 ⟨u₂, b₂, v₂⟩ h2 hψ
      rcases lt_trichotomy ((dawgLongOf S u₁).length + 1) ((dawgLongOf S u₂).length + 1) with
          hlt | heq | hgt
      · exact False.elim (hno_lt h1 h2 hψ hlt)
      · obtain ⟨_, hlt1, hLv1_le, _, hdrop1, hep1, _, hLu1_ep, _, _⟩ := hQ_info h1
        obtain ⟨_, hlt2, hLv2_le, _, hdrop2, hep2, _, hLu2_ep, _, _⟩ := hQ_info h2
        have hfst : (pickPos v₁).1 = (pickPos v₂).1 := (Prod.mk.inj hψ).1
        have hsnd : (pickPos v₁).2 - ((dawgLongOf S u₁).length + 1) =
            (pickPos v₂).2 - ((dawgLongOf S u₂).length + 1) := (Prod.mk.inj hψ).2
        have hj_eq : (pickPos v₁).2 = (pickPos v₂).2 := by omega
        have hstr_eq : dawgLongOf S u₁ ++ [b₁] = dawgLongOf S u₂ ++ [b₂] := by
          rw [hdrop1, hdrop2, hsnd, hj_eq]
          simp only [hfst]
        have hLu_eq : dawgLongOf S u₁ = dawgLongOf S u₂ := List.append_inj_left' hstr_eq rfl
        have hb_eq : b₁ = b₂ := List.singleton_inj.mp (List.append_inj_right' hstr_eq rfl)
        have hu_eq : u₁ = u₂ := by rw [← hLu1_ep, hLu_eq, hLu2_ep]
        have hv_eq : v₁ = v₂ := by rw [← hep1, hstr_eq, hep2]
        simp [hu_eq, hb_eq, hv_eq]
      · exact False.elim (hno_lt h2 h1 hψ.symm hgt)
    have hQ_le : Q.card ≤ totalLen S := by
      rw [← hU_card]
      exact Finset.card_le_card_of_injOn ψ hQ_maps hQ_inj
    omega

end DAWGGraph

end Papers.arxiv_2407_17814
