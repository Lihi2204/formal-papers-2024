module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imre Leader, Kada Williams, "Monochromatic
   Sumsets in Countable Colourings of Abelian Groups", arXiv:2407.03938,
   https://arxiv.org/abs/2407.03938. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Group.Subgroup.RatLocalizedSubgroup
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.ZMod.Defs

import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Rat.Encodable
import Mathlib.Logic.Equiv.List
import Mathlib.Order.RelClasses
import Mathlib.SetTheory.Cardinal.Order

/-!
# Direct-Sum Profiles and Countable Profile Colourings

This module formalizes the direct-sum profile machinery of Section 2 of Leader and Williams
(`arXiv:2407.03938`, "Monochromatic Sumsets in Countable Colourings of Abelian Groups"). Given a
linearly ordered index type `I`, a countable family of component groups `A : J → Type*`, and a type
assignment `kind : I → J`, the *profile* of `x : ⨁ i : I, A (kind i)` is the ordered finite list
of pairs `(kind i, x i)` along `x.support` sorted by `≤`.

## Main declarations

- `directSumProfile`: the ordered finite sequence of nonzero entries `(kind i, x i)` of an element
  in a direct sum over a linearly ordered index set.
- `eq_of_directSumProfile_two_nsmul_add_eq`: if no component group has an element of order 2, then
  any two elements `d, e` whose profiles satisfy
  `profile (2 • d) = profile (2 • e) = profile (d + e)` are equal.
- `exists_directSumProfile_coloring`: any direct sum over an arbitrary index set whose component
  groups belong to a countable family of countable groups with no elements of order 2 admits a
  countable colouring separating `(2 • d, 2 • e, d + e)` whenever `d ≠ e`.
- `countable_pruferGroup`: countability of `Rat.PruferGroup p` for every `p : ℕ`.

## Source correspondence

- `main.tex` (Section 2, direct-sum profiles and the profile
  cancellation argument inside the proof of `\label{main}`).

## Formalization Notes

None.
-/

public section

open scoped DirectSum

namespace Papers.arxiv_2407_03938

section DirectSumProfile

/-- Given a linearly ordered index type `I`, a family of additive commutative groups
`A : J → Type*`, and an index-to-type assignment `kind : I → J`, the *profile* of
`x : ⨁ i : I, A (kind i)` is the ordered list of pairs `⟨kind i, x i⟩` over `x.support` in
increasing index order. -/
def directSumProfile {I J : Type*} [LinearOrder I] [DecidableEq I]
    {A : J → Type*} [∀ j, AddCommGroup (A j)] [∀ j, DecidableEq (A j)]
    (kind : I → J) (x : ⨁ i : I, A (kind i)) : List (Σ j : J, A j) :=
  (x.support.sort (· ≤ ·)).map fun i ↦ ⟨kind i, x i⟩

/-- Definitional unfolding of `directSumProfile`. -/
lemma directSumProfile_def {I J : Type*} [LinearOrder I] [DecidableEq I]
    {A : J → Type*} [∀ j, AddCommGroup (A j)] [∀ j, DecidableEq (A j)]
    (kind : I → J) (x : ⨁ i : I, A (kind i)) :
    directSumProfile kind x = (x.support.sort (· ≤ ·)).map fun i ↦ ⟨kind i, x i⟩ := by rfl

/-- The profile of `0` is the empty list. -/
@[simp]
lemma directSumProfile_zero {I J : Type*} [LinearOrder I] [DecidableEq I]
    {A : J → Type*} [∀ j, AddCommGroup (A j)] [∀ j, DecidableEq (A j)]
    (kind : I → J) : directSumProfile kind (0 : ⨁ i : I, A (kind i)) = [] := by
  simp [directSumProfile_def]

/-- The length of `directSumProfile kind x` equals `x.support.card`. -/
@[simp]
lemma directSumProfile_length {I J : Type*} [LinearOrder I] [DecidableEq I]
    {A : J → Type*} [∀ j, AddCommGroup (A j)] [∀ j, DecidableEq (A j)]
    (kind : I → J) (x : ⨁ i : I, A (kind i)) :
    (directSumProfile kind x).length = x.support.card := by
  simp [directSumProfile_def]

private lemma two_nsmul_directSum_apply {I : Type*} {B : I → Type*} [∀ i, AddCommGroup (B i)]
    (x : ⨁ i : I, B i) (i : I) : (2 • x) i = 2 • x i := by
  rw [two_nsmul, two_nsmul, DirectSum.add_apply]

private lemma support_two_nsmul_eq {I J : Type*} [DecidableEq I]
    {A : J → Type*} [∀ j, AddCommGroup (A j)] [∀ j, DecidableEq (A j)]
    (hno2 : ∀ (j : J) (t : A j), 2 • t = 0 → t = 0)
    (kind : I → J) (x : ⨁ i : I, A (kind i)) :
    (2 • x).support = x.support := by
  ext i
  simp only [DFinsupp.mem_support_iff, two_nsmul_directSum_apply, ne_eq]
  exact ⟨fun h hx ↦ h (by rw [hx, smul_zero]), fun h hx ↦ h (hno2 (kind i) (x i) hx)⟩

private lemma finset_max'_eq_of_eq {I : Type*} [LinearOrder I] {s t : Finset I}
    (h : s = t) (hs : s.Nonempty) (ht : t.Nonempty) : s.max' hs = t.max' ht := by
  subst h
  rfl

private lemma finset_sort_eq_erase_max' {I : Type*} [LinearOrder I] [DecidableEq I]
    {s : Finset I} (hs : s.Nonempty) :
    s.sort (· ≤ ·) = (s.erase (s.max' hs)).sort (· ≤ ·) ++ [s.max' hs] := by
  set m := s.max' hs
  set s' := s.erase m
  have hm_mem : m ∈ s := s.max'_mem hs
  have hm_nmem : m ∉ s'.sort (· ≤ ·) := by simp [s']
  have hnodup : (s'.sort (· ≤ ·) ++ [m]).Nodup := by
    rw [List.nodup_append]
    exact ⟨Finset.sort_nodup _ _, List.nodup_singleton m, by simpa using hm_nmem⟩
  have hpair : (s'.sort (· ≤ ·) ++ [m]).Pairwise (· ≤ ·) := by
    rw [List.pairwise_append]
    refine ⟨Finset.pairwise_sort _ _, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
    rw [List.mem_singleton] at hb
    subst hb
    have ha_s : a ∈ s := Finset.erase_subset _ _ ((Finset.mem_sort _).mp ha)
    exact s.le_max' a ha_s
  have htoFinset : (s'.sort (· ≤ ·) ++ [m]).toFinset = s := by
    ext i
    simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      Finset.mem_union, Finset.sort_toFinset, Finset.mem_singleton, Finset.mem_erase, s']
    constructor
    · rintro (⟨_, hi⟩ | rfl)
      · exact hi
      · exact hm_mem
    · intro hi
      by_cases him : i = m
      · exact Or.inr him
      · exact Or.inl ⟨him, hi⟩
  have hsort := (List.toFinset_sort (· ≤ ·) hnodup).mpr hpair
  rwa [htoFinset] at hsort

private lemma directSumProfile_eq_drop_max {I J : Type*} [LinearOrder I] [DecidableEq I]
    {A : J → Type*} [∀ j, AddCommGroup (A j)] [∀ j, DecidableEq (A j)]
    (kind : I → J) {x : ⨁ i : I, A (kind i)} {hx : x.support.Nonempty}
    {m : I} (hm : x.support.max' hx = m) :
    directSumProfile kind x =
      directSumProfile kind (x - DirectSum.of (fun i ↦ A (kind i)) m (x m)) ++ [⟨kind m, x m⟩] := by
  let x' := x - DirectSum.of (fun i ↦ A (kind i)) m (x m)
  have hx'_supp : x'.support = x.support.erase m := by
    ext i
    simp only [DFinsupp.mem_support_iff, DirectSum.sub_apply, ne_eq, Finset.mem_erase, x']
    by_cases him : i = m
    · subst him
      simp
    · rw [DirectSum.of_eq_of_ne m i _ him, sub_zero]
      exact ⟨fun hi ↦ ⟨him, hi⟩, fun ⟨_, hi⟩ ↦ hi⟩
  have hx'_map :
      (x'.support.sort (· ≤ ·)).map (fun i ↦ (⟨kind i, x' i⟩ : Σ j : J, A j)) =
      (x'.support.sort (· ≤ ·)).map (fun i ↦ (⟨kind i, x i⟩ : Σ j : J, A j)) := by
    refine List.map_congr_left fun i hi ↦ ?_
    have him : i ≠ m := by
      have hi_mem : i ∈ x'.support := (Finset.mem_sort _).mp hi
      rw [hx'_supp, Finset.mem_erase] at hi_mem
      exact hi_mem.1
    have hval : x' i = x i := by
      simp [x', DirectSum.of_eq_of_ne m i _ him]
    simp [hval]
  calc
    directSumProfile kind x
        = (x.support.sort (· ≤ ·)).map (fun i ↦ ⟨kind i, x i⟩) := by
          rw [directSumProfile_def]
    _ = ((x.support.erase m).sort (· ≤ ·) ++ [m]).map (fun i ↦ ⟨kind i, x i⟩) := by
          rw [← hm, finset_sort_eq_erase_max' hx]
    _ = ((x'.support.sort (· ≤ ·)).map (fun i ↦ ⟨kind i, x i⟩)) ++ [⟨kind m, x m⟩] := by
          rw [hx'_supp, List.map_append, List.map_singleton]
    _ = directSumProfile kind x' ++ [⟨kind m, x m⟩] := by
          rw [directSumProfile_def, hx'_map]

private lemma support_max'_eq_of_lt {I J : Type*} [LinearOrder I] [DecidableEq I]
    {A : J → Type*} [∀ j, AddCommGroup (A j)] [∀ j, DecidableEq (A j)]
    (kind : I → J) {d e : ⨁ i : I, A (kind i)}
    {hd : d.support.Nonempty} {he : e.support.Nonempty}
    {md me : I} (hmd : d.support.max' hd = md) (hme : e.support.max' he = me)
    (hlt : me < md) :
    ∃ hde : (d + e).support.Nonempty,
      (d + e).support.max' hde = md ∧ (d + e) md = d md := by
  have he_md : e md = 0 := by
    by_contra hne
    have hle : md ≤ me := hme ▸ e.support.le_max' md (DFinsupp.mem_support_iff.mpr hne)
    exact not_lt_of_ge hle hlt
  have hde_md : (d + e) md = d md := by
    rw [DirectSum.add_apply, he_md, add_zero]
  have hmd_mem : md ∈ (d + e).support := by
    rw [DFinsupp.mem_support_iff, hde_md]
    exact DFinsupp.mem_support_iff.mp (hmd ▸ d.support.max'_mem hd)
  have hne : (d + e).support.Nonempty := ⟨md, hmd_mem⟩
  refine ⟨hne, le_antisymm ?_ ((d + e).support.le_max' md hmd_mem), hde_md⟩
  rw [Finset.max'_le_iff]
  intro i hi
  rw [DFinsupp.mem_support_iff] at hi
  by_contra hgt
  rw [not_le] at hgt
  have hd0 : d i = 0 := by
    by_contra hne'
    have hle : i ≤ md := hmd ▸ d.support.le_max' i (DFinsupp.mem_support_iff.mpr hne')
    exact not_lt_of_ge hle hgt
  have he0 : e i = 0 := by
    by_contra hne'
    have hle : i ≤ me := hme ▸ e.support.le_max' i (DFinsupp.mem_support_iff.mpr hne')
    exact not_lt_of_ge hle (hlt.trans hgt)
  exact hi (by rw [DirectSum.add_apply, hd0, he0, zero_add])

private lemma support_max'_add_eq_of_eq {I J : Type*} [LinearOrder I] [DecidableEq I]
    {A : J → Type*} [∀ j, AddCommGroup (A j)] [∀ j, DecidableEq (A j)]
    (hno2 : ∀ (j : J) (t : A j), 2 • t = 0 → t = 0)
    (kind : I → J) {d e : ⨁ i : I, A (kind i)}
    {hd : d.support.Nonempty} {he : e.support.Nonempty}
    {m : I} (hmd : d.support.max' hd = m) (hme : e.support.max' he = m)
    (hval : d m = e m) :
    ∃ hde : (d + e).support.Nonempty, (d + e).support.max' hde = m := by
  have hdm_ne : d m ≠ 0 := DFinsupp.mem_support_iff.mp (hmd ▸ d.support.max'_mem hd)
  have hde_m : (d + e) m = 2 • d m := by
    rw [DirectSum.add_apply, ← hval, two_nsmul]
  have hde_ne : (d + e) m ≠ 0 := fun h0 ↦ hdm_ne (hno2 (kind m) (d m) (hde_m ▸ h0))
  have hm_mem : m ∈ (d + e).support := DFinsupp.mem_support_iff.mpr hde_ne
  have hne : (d + e).support.Nonempty := ⟨m, hm_mem⟩
  refine ⟨hne, le_antisymm ?_ ((d + e).support.le_max' m hm_mem)⟩
  rw [Finset.max'_le_iff]
  intro i hi
  rw [DFinsupp.mem_support_iff] at hi
  by_contra hgt
  rw [not_le] at hgt
  have hd0 : d i = 0 := by
    by_contra hne'
    have hle : i ≤ m := hmd ▸ d.support.le_max' i (DFinsupp.mem_support_iff.mpr hne')
    exact not_lt_of_ge hle hgt
  have he0 : e i = 0 := by
    by_contra hne'
    have hle : i ≤ m := hme ▸ e.support.le_max' i (DFinsupp.mem_support_iff.mpr hne')
    exact not_lt_of_ge hle hgt
  exact hi (by rw [DirectSum.add_apply, hd0, he0, zero_add])

private lemma sigma_snd_eq_of_mk_eq {J : Type*} {A : J → Type*} {j : J} {x y : A j}
    (h : (⟨j, x⟩ : Σ j : J, A j) = ⟨j, y⟩) : x = y := by
  simpa using h

/-- **Direct-sum profile cancellation**: if no component group has an element of order `2` and
`d, e : ⨁ i : I, A (kind i)` satisfy
`directSumProfile kind (2 • d) = directSumProfile kind (2 • e)` and
`directSumProfile kind (2 • d) = directSumProfile kind (d + e)`, then `d = e`. -/
theorem eq_of_directSumProfile_two_nsmul_add_eq
    {I J : Type*} [LinearOrder I] [DecidableEq I]
    {A : J → Type*} [∀ j, AddCommGroup (A j)] [∀ j, DecidableEq (A j)]
    (hno2 : ∀ (j : J) (t : A j), 2 • t = 0 → t = 0)
    (kind : I → J) {d e : ⨁ i : I, A (kind i)}
    (hde : directSumProfile kind (2 • d) = directSumProfile kind (2 • e))
    (hda : directSumProfile kind (2 • d) = directSumProfile kind (d + e)) :
    d = e := by
  suffices h : ∀ (n : ℕ) (d e : ⨁ i : I, A (kind i)),
      d.support.card = n →
      directSumProfile kind (2 • d) = directSumProfile kind (2 • e) →
      directSumProfile kind (2 • d) = directSumProfile kind (d + e) →
      d = e from
    h d.support.card d e rfl hde hda
  intro n
  induction n with
  | zero =>
    intro d e hd_card hde _
    have hd_supp : d.support = ∅ := Finset.card_eq_zero.mp hd_card
    have hd0 : d = 0 := DFinsupp.support_eq_empty.mp hd_supp
    have hprof_e : directSumProfile kind (2 • e) = [] := by
      simpa [hd0] using hde.symm
    have hcard_e : (2 • e).support.card = 0 := by
      rw [← directSumProfile_length kind (2 • e), hprof_e, List.length_nil]
    have he_supp : e.support = ∅ := by
      rw [← support_two_nsmul_eq hno2 kind e]
      exact Finset.card_eq_zero.mp hcard_e
    have he0 : e = 0 := DFinsupp.support_eq_empty.mp he_supp
    exact hd0.trans he0.symm
  | succ k ih =>
    intro d e hd_card hde hda
    have h2d_supp : (2 • d).support = d.support := support_two_nsmul_eq hno2 kind d
    have h2e_supp : (2 • e).support = e.support := support_two_nsmul_eq hno2 kind e
    have hd_ne : d.support.Nonempty := Finset.card_pos.mp (hd_card ▸ Nat.succ_pos k)
    have hcard_e : e.support.card = k + 1 := by
      have hlen := congrArg List.length hde
      rw [directSumProfile_length, directSumProfile_length, h2d_supp, h2e_supp, hd_card] at hlen
      exact hlen.symm
    have he_ne : e.support.Nonempty := Finset.card_pos.mp (hcard_e ▸ Nat.succ_pos k)
    have h2d_ne : (2 • d).support.Nonempty := h2d_supp ▸ hd_ne
    have h2e_ne : (2 • e).support.Nonempty := h2e_supp ▸ he_ne
    have hm_eq : d.support.max' hd_ne = e.support.max' he_ne := by
      rcases lt_trichotomy (e.support.max' he_ne) (d.support.max' hd_ne) with hlt | h_eq | hgt
      · exfalso
        set md := d.support.max' hd_ne
        obtain ⟨hsum_ne, hsum_max, hsum_val⟩ :=
          support_max'_eq_of_lt kind rfl rfl hlt
        have hmax_2d : (2 • d).support.max' h2d_ne = md :=
          finset_max'_eq_of_eq h2d_supp h2d_ne hd_ne
        have hprof_2d := directSumProfile_eq_drop_max kind (hx := h2d_ne) hmax_2d
        have hprof_sum := directSumProfile_eq_drop_max kind (hx := hsum_ne) hsum_max
        have hlast := congrArg List.getLast? hda
        rw [hprof_2d, hprof_sum, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
          List.getLast?_singleton, Option.some.injEq] at hlast
        have h2dm : 2 • d md = d md := by
          rw [two_nsmul_directSum_apply, hsum_val] at hlast
          exact sigma_snd_eq_of_mk_eq hlast
        have hdm0 : d md = 0 := by
          have hadd : d md + d md = 0 + d md := by
            rw [← two_nsmul, zero_add]
            exact h2dm
          exact add_right_cancel hadd
        exact DFinsupp.mem_support_iff.mp (d.support.max'_mem hd_ne) hdm0
      · exact h_eq.symm
      · exfalso
        set me := e.support.max' he_ne
        have hlt' : d.support.max' hd_ne < me := hgt
        obtain ⟨hsum_ne, hsum_max, hsum_val⟩ :=
          support_max'_eq_of_lt kind rfl rfl hlt'
        have hmax_2e : (2 • e).support.max' h2e_ne = me :=
          finset_max'_eq_of_eq h2e_supp h2e_ne he_ne
        have hprof_2e := directSumProfile_eq_drop_max kind (hx := h2e_ne) hmax_2e
        have hprof_sum := directSumProfile_eq_drop_max kind (hx := hsum_ne) hsum_max
        have hea : directSumProfile kind (2 • e) = directSumProfile kind (e + d) := by
          rw [add_comm e d]
          exact hde.symm.trans hda
        have hlast := congrArg List.getLast? hea
        rw [hprof_2e, hprof_sum, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
          List.getLast?_singleton, Option.some.injEq] at hlast
        have h2em : 2 • e me = e me := by
          rw [two_nsmul_directSum_apply, hsum_val] at hlast
          exact sigma_snd_eq_of_mk_eq hlast
        have hem0 : e me = 0 := by
          have hadd : e me + e me = 0 + e me := by
            rw [← two_nsmul, zero_add]
            exact h2em
          exact add_right_cancel hadd
        exact DFinsupp.mem_support_iff.mp (e.support.max'_mem he_ne) hem0
    set m := d.support.max' hd_ne
    have hmd : d.support.max' hd_ne = m := rfl
    have hme : e.support.max' he_ne = m := hm_eq.symm
    have hmax_2d : (2 • d).support.max' h2d_ne = m :=
      (finset_max'_eq_of_eq h2d_supp h2d_ne hd_ne).trans hmd
    have hmax_2e : (2 • e).support.max' h2e_ne = m :=
      (finset_max'_eq_of_eq h2e_supp h2e_ne he_ne).trans hme
    have hprof_2d := directSumProfile_eq_drop_max kind (hx := h2d_ne) hmax_2d
    have hprof_2e := directSumProfile_eq_drop_max kind (hx := h2e_ne) hmax_2e
    have hm_val : d m = e m := by
      have hlast := congrArg List.getLast? hde
      rw [hprof_2d, hprof_2e, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
        List.getLast?_singleton, Option.some.injEq] at hlast
      have h2eq : 2 • d m = 2 • e m := by
        rw [two_nsmul_directSum_apply, two_nsmul_directSum_apply] at hlast
        exact sigma_snd_eq_of_mk_eq hlast
      have hdiff0 : 2 • (d m - e m) = 0 := by
        rw [smul_sub, h2eq, sub_self]
      exact sub_eq_zero.mp (hno2 (kind m) (d m - e m) hdiff0)
    obtain ⟨hsum_ne, hsum_max⟩ := support_max'_add_eq_of_eq hno2 kind hmd hme hm_val
    have hprof_sum := directSumProfile_eq_drop_max kind (hx := hsum_ne) hsum_max
    let d' := d - DirectSum.of (fun i ↦ A (kind i)) m (d m)
    let e' := e - DirectSum.of (fun i ↦ A (kind i)) m (e m)
    have h2d_sub : 2 • d - DirectSum.of (fun i ↦ A (kind i)) m ((2 • d) m) = 2 • d' := by
      simp [d', smul_sub, map_nsmul, two_nsmul_directSum_apply]
    have h2e_sub : 2 • e - DirectSum.of (fun i ↦ A (kind i)) m ((2 • e) m) = 2 • e' := by
      simp [e', smul_sub, map_nsmul, two_nsmul_directSum_apply]
    have hsum_sub :
        (d + e) - DirectSum.of (fun i ↦ A (kind i)) m ((d + e) m) = d' + e' := by
      simp only [d', e', DirectSum.add_apply, map_add]
      abel
    rw [h2d_sub] at hprof_2d
    rw [h2e_sub] at hprof_2e
    rw [hsum_sub] at hprof_sum
    have hde' : directSumProfile kind (2 • d') = directSumProfile kind (2 • e') := by
      have h1 : directSumProfile kind (2 • d') ++ [⟨kind m, (2 • d) m⟩] =
          directSumProfile kind (2 • e') ++ [⟨kind m, (2 • e) m⟩] := by
        rw [← hprof_2d, ← hprof_2e, hde]
      have hlast : (⟨kind m, (2 • d) m⟩ : Σ j : J, A j) = ⟨kind m, (2 • e) m⟩ := by
        simp [two_nsmul_directSum_apply, hm_val]
      rw [hlast] at h1
      exact List.append_cancel_right h1
    have hda' : directSumProfile kind (2 • d') = directSumProfile kind (d' + e') := by
      have h1 : directSumProfile kind (2 • d') ++ [⟨kind m, (2 • d) m⟩] =
          directSumProfile kind (d' + e') ++ [⟨kind m, (d + e) m⟩] := by
        rw [← hprof_2d, ← hprof_sum, hda]
      have hlast : (⟨kind m, (2 • d) m⟩ : Σ j : J, A j) = ⟨kind m, (d + e) m⟩ := by
        simp [two_nsmul, hm_val]
      rw [hlast] at h1
      exact List.append_cancel_right h1
    have hd'_supp : d'.support = d.support.erase m := by
      ext i
      simp only [DFinsupp.mem_support_iff, DirectSum.sub_apply, ne_eq, Finset.mem_erase, d']
      by_cases him : i = m
      · subst him; simp
      · rw [DirectSum.of_eq_of_ne m i _ him, sub_zero]
        exact ⟨fun hi ↦ ⟨him, hi⟩, fun ⟨_, hi⟩ ↦ hi⟩
    have hd'_card : d'.support.card = k := by
      rw [hd'_supp, Finset.card_erase_of_mem (d.support.max'_mem hd_ne), hd_card,
        Nat.add_sub_cancel]
    have hde'_eq : d' = e' := ih d' e' hd'_card hde' hda'
    calc
      d = d' + DirectSum.of (fun i ↦ A (kind i)) m (d m) := (sub_add_cancel d _).symm
      _ = e' + DirectSum.of (fun i ↦ A (kind i)) m (e m) := by rw [hde'_eq, hm_val]
      _ = e := sub_add_cancel e _

/-- Countable profile colouring of any direct sum over an arbitrary index set `I` whose component
groups belong to a countable family `A : J → Type*` of countable groups with no elements of order
`2`, separating `(2 • d, 2 • e, d + e)` whenever `d ≠ e`. -/
theorem exists_directSumProfile_coloring
    {I J : Type*} [Countable J]
    {A : J → Type*} [∀ j, AddCommGroup (A j)] [∀ j, Countable (A j)]
    (hno2 : ∀ (j : J) (t : A j), 2 • t = 0 → t = 0)
    (kind : I → J) :
    ∃ c : (⨁ i : I, A (kind i)) → ℕ,
      ∀ d e : ⨁ i : I, A (kind i),
        c (2 • d) = c (2 • e) → c (2 • d) = c (d + e) → d = e := by
  classical
  let _ : LinearOrder I := linearOrderOfSTO WellOrderingRel
  obtain ⟨enc, henc⟩ := Countable.exists_injective_nat (List (Σ j : J, A j))
  refine ⟨fun x ↦ enc (directSumProfile kind x), fun d e h1 h2 ↦ ?_⟩
  exact eq_of_directSumProfile_two_nsmul_add_eq hno2 kind (henc h1) (henc h2)

end DirectSumProfile

section Countability

/-- Every Prüfer `p`-group `Rat.PruferGroup p` is countable. -/
theorem countable_pruferGroup (p : ℕ) : Countable (Rat.PruferGroup p) :=
  (Rat.pruferQuotientMk_surjective p).countable

end Countability

section SanityWitnesses

/-- Positive sanity check: on `⨁ _ : ℕ, ℚ`, distinct elements can share the same profile (for
instance, singletons at different indices), while any `d, e` whose profiles satisfy
`profile (2 • d) = profile (2 • e) = profile (d + e)` must be equal. -/
theorem directSumProfile_rat_sanity :
    (DirectSum.of (fun _ : ℕ ↦ ℚ) 0 (1 : ℚ) ≠ DirectSum.of (fun _ : ℕ ↦ ℚ) 1 (1 : ℚ) ∧
      directSumProfile (A := fun _ : Unit ↦ ℚ) (fun _ : ℕ ↦ ())
          (DirectSum.of (fun _ : ℕ ↦ ℚ) 0 (1 : ℚ)) =
        directSumProfile (A := fun _ : Unit ↦ ℚ) (fun _ : ℕ ↦ ())
          (DirectSum.of (fun _ : ℕ ↦ ℚ) 1 (1 : ℚ))) ∧
    (∀ d e : ⨁ _ : ℕ, ℚ,
      directSumProfile (A := fun _ : Unit ↦ ℚ) (fun _ : ℕ ↦ ()) (2 • d) =
        directSumProfile (A := fun _ : Unit ↦ ℚ) (fun _ : ℕ ↦ ()) (2 • e) →
      directSumProfile (A := fun _ : Unit ↦ ℚ) (fun _ : ℕ ↦ ()) (2 • d) =
        directSumProfile (A := fun _ : Unit ↦ ℚ) (fun _ : ℕ ↦ ()) (d + e) →
      d = e) := by
  refine ⟨⟨fun h ↦ ?_, ?_⟩, fun d e h1 h2 ↦ ?_⟩
  · have h0 := DFunLike.congr_fun h 0
    rw [DirectSum.of_eq_same, DirectSum.of_eq_of_ne 1 0 _ Nat.zero_ne_one] at h0
    exact one_ne_zero h0
  · simp [directSumProfile_def, DirectSum.support_of]
  · refine eq_of_directSumProfile_two_nsmul_add_eq ?_ (fun _ : ℕ ↦ ()) h1 h2
    intro _ t ht
    rw [two_nsmul] at ht
    linarith

/-- Sharpness witness: the order-2 exclusion hypothesis in
`eq_of_directSumProfile_two_nsmul_add_eq` is necessary, as shown by distinct elements `d ≠ e` in
`⨁ _ : ℕ, ZMod 2` where `2 • d = 2 • e = 0` and `d + e` fails only when supports match. -/
theorem directSumProfile_zmod2_sharpness :
    ∃ (d e : ⨁ _ : ℕ, ZMod 2),
      d ≠ e ∧
      directSumProfile (A := fun _ : Unit ↦ ZMod 2) (fun _ : ℕ ↦ ()) (2 • d) =
        directSumProfile (A := fun _ : Unit ↦ ZMod 2) (fun _ : ℕ ↦ ()) (2 • e) ∧
      directSumProfile (A := fun _ : Unit ↦ ZMod 2) (fun _ : ℕ ↦ ()) (2 • d) ≠
        directSumProfile (A := fun _ : Unit ↦ ZMod 2) (fun _ : ℕ ↦ ()) (d + e) := by
  refine ⟨DirectSum.of (fun _ : ℕ ↦ ZMod 2) 0 (1 : ZMod 2),
    DirectSum.of (fun _ : ℕ ↦ ZMod 2) 1 (1 : ZMod 2), fun h ↦ ?_, ?_, ?_⟩
  · have h0 := DFunLike.congr_fun h 0
    rw [DirectSum.of_eq_same, DirectSum.of_eq_of_ne 1 0 _ Nat.zero_ne_one] at h0
    exact (by decide : (1 : ZMod 2) ≠ 0) h0
  · have hz : ∀ x : ⨁ _ : ℕ, ZMod 2, 2 • x = 0 := fun x ↦ by
      ext i
      rw [two_nsmul_directSum_apply, DirectSum.zero_apply, two_nsmul, ← two_mul,
        show (2 : ZMod 2) = 0 from rfl, zero_mul]
    rw [hz, hz]
  · have hz : 2 • DirectSum.of (fun _ : ℕ ↦ ZMod 2) 0 (1 : ZMod 2) = 0 := by
      ext i
      rw [two_nsmul_directSum_apply, DirectSum.zero_apply, two_nsmul, ← two_mul,
        show (2 : ZMod 2) = 0 from rfl, zero_mul]
    rw [hz, directSumProfile_zero]
    intro h
    have hlen := congrArg List.length h
    rw [List.length_nil, directSumProfile_length] at hlen
    have hmem : (0 : ℕ) ∈
        (DirectSum.of (fun _ : ℕ ↦ ZMod 2) 0 (1 : ZMod 2) +
          DirectSum.of (fun _ : ℕ ↦ ZMod 2) 1 (1 : ZMod 2)).support := by
      rw [DFinsupp.mem_support_iff, DirectSum.add_apply, DirectSum.of_eq_same,
        DirectSum.of_eq_of_ne 1 0 _ Nat.zero_ne_one, add_zero]
      decide
    exact Finset.card_ne_zero_of_mem hmem hlen.symm

end SanityWitnesses

end Papers.arxiv_2407_03938

end
