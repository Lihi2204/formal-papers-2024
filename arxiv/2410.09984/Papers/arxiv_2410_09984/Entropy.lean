module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Itzhaki, "Asymptotically Optimal
   Representation of Palindromic Structure", arXiv:2410.09984v3,
   https://arxiv.org/abs/2410.09984v3.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09984.Defs
public import CslibFrontier.Foundations.Data.BitString.List.PrefixFree
public import Mathlib.Data.Fintype.Card
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Entropy and Linear-Bit Compression of the Manacher Array

Formalization of Section 3 (`Entropy of Manacher's Array`, `main.tex:237-355`) of
Michael Itzhaki, *Asymptotically Optimal Representation of Palindromic Structure*
(`arXiv:2410.09984v3`).

## Main definitions

* `Papers.«arxiv-2410.09984».reconstructTernary`: explicit reconstruction of a ternary string
  (over `Fin 3`) from its Manacher array, unique up to permutation of the alphabet.
* `Papers.«arxiv-2410.09984».encodeManacherDiffs`, `decodeManacherDiffs`: linear-time conversion
  between the Manacher array and the compact difference sequence of longest-palindromic-suffix
  centers (Algorithm 1, `alg:man-dec`, `main.tex:297-318`).
* `Papers.«arxiv-2410.09984».encodeManacherBits`, `decodeManacherBits`: `O(n)`-bit Elias-gamma
  bitstring representation of the Manacher array (`≤ 5 * n` bits) using
  `Cslib.BitString.eliasGamma`.
* `Papers.«arxiv-2410.09984».encodeManacherBitsSteps`, `decodeManacherBitsSteps`: end-to-end
  operation counts including both diff-array conversion and Elias-gamma bit-packing/unpacking.

## Main results

* `Papers.«arxiv-2410.09984».ternary_palMatch_exists_perm`: Lemma 3.1 (`main.tex:240-265`):
  any two pal-matching strings over an alphabet of size at most 3 differ by a permutation of the
  alphabet.
* `Papers.«arxiv-2410.09984».reconstructTernary_perm`: the explicit reconstruction algorithm
  recovers any ternary string from its Manacher array up to a permutation of `Fin 3`.
* `Papers.«arxiv-2410.09984».quaternary_palMatch_not_perm`: counterexample for `|Σ| = 4`
  (`main.tex:269`): `[0, 1, 2, 0]` and `[0, 1, 2, 3]` pal-match without being
  permutation-equivalent.
* `Papers.«arxiv-2410.09984».card_manacher_ternary_lower_bound`: information-theoretic counting
  lower bound `3 ^ n ≤ 6 * #{Manacher arrays of length n}` (`main.tex:284`).
* `Papers.«arxiv-2410.09984».decodeManacherBits_encodeManacherBits`,
  `Papers.«arxiv-2410.09984».length_encodeManacherBits_le`,
  `Papers.«arxiv-2410.09984».encodeManacherSteps_le`,
  `Papers.«arxiv-2410.09984».decodeManacherSteps_le`,
  `Papers.«arxiv-2410.09984».encodeManacherBitsSteps_le`,
  `Papers.«arxiv-2410.09984».decodeManacherBitsSteps_le`: Lemma 3.4 (`l:compact-man`,
  `main.tex:286-352`): lossless `O(n)`-bit (`≤ 5 * n` bits) representation with linear-time
  encoding and decoding (including Elias-gamma bit-packing/unpacking).
-/

public section

namespace Papers.arxiv_2410_09984

open Cslib.Algorithms.Lean.Palindrome
open Cslib.BitString

/-! ## Lemma 3.1: Ternary reconstruction up to alphabet permutation -/

private theorem palindrome_extract_of_const {α : Type*} {w : List α} {a b : ℕ} {x : α}
    (hb : b ≤ w.length) (hconst : ∀ i, a ≤ i → i < b → w[i]? = some x) :
    (w.extract a b).Palindrome := by
  rw [List.palindrome_extract_iff hb]
  intro i hi hi'
  rw [hconst i hi hi', hconst (a + b - 1 - i) (by omega) (by omega)]

private theorem exists_append_singleton_of_length_eq_succ {α : Type*} {w : List α} {k : ℕ}
    (h : w.length = k + 1) : ∃ p z, w = p ++ [z] := by
  rcases List.eq_nil_or_concat w with rfl | ⟨p, z, rfl⟩
  · simp only [List.length_nil] at h; omega
  · exact ⟨p, z, by simp only [List.concat_eq_append]⟩

/-- **Lemma 3.1** (`main.tex:240-265`): over an alphabet `α` of cardinality at most 3, two strings
with the same Manacher array (`PalMatch`) are identical up to a permutation of `α`. -/
theorem ternary_palMatch_exists_perm {α : Type*} [Fintype α]
    (hcard : Fintype.card α ≤ 3) {w₁ w₂ : List α} (hpm : PalMatch w₁ w₂) :
    ∃ π : Equiv.Perm α, w₂ = w₁.map π := by
  classical
  induction hn : w₁.length generalizing w₁ w₂ with
  | zero =>
    have h1 : w₁ = [] := List.eq_nil_of_length_eq_zero hn
    have h2 : w₂ = [] := List.eq_nil_of_length_eq_zero (by have := hpm.length_eq; omega)
    exact ⟨Equiv.refl α, by simp only [h1, h2, List.map_nil]⟩
  | succ k ih =>
    have hlen₂ : w₂.length = k + 1 := by have := hpm.length_eq; omega
    obtain ⟨p₁, z₁, rfl⟩ := exists_append_singleton_of_length_eq_succ hn
    obtain ⟨p₂, z₂, rfl⟩ := exists_append_singleton_of_length_eq_succ hlen₂
    have hp₁_len : p₁.length = k := by
      simp only [List.length_append, List.length_singleton] at hn; omega
    have hp₂_len : p₂.length = k := by
      simp only [List.length_append, List.length_singleton] at hlen₂; omega
    have htake₁ : (p₁ ++ [z₁]).take k = p₁ := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have htake₂ : (p₂ ++ [z₂]).take k = p₂ := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hpm_pref : PalMatch p₁ p₂ := by
      simpa only [htake₁, htake₂] using hpm.take k
    obtain ⟨π₁, hπ₁⟩ := ih hpm_pref hp₁_len
    set z₁' : α := π₁ z₁
    have hmap_eq : (p₁ ++ [z₁]).map π₁ = p₂ ++ [z₁'] := by
      simp only [List.map_append, List.map_singleton, hπ₁, z₁']
    have hpm' : PalMatch (p₂ ++ [z₁']) (p₂ ++ [z₂]) :=
      hmap_eq ▸ (palMatch_map_of_injective (p₁ ++ [z₁]) π₁.injective).symm.trans hpm
    suffices ∃ σ : Equiv.Perm α, (∀ a ∈ p₂, σ a = a) ∧ σ z₁' = z₂ by
      obtain ⟨σ, hfix, hsz⟩ := this
      refine ⟨π₁.trans σ, ?_⟩
      have hcomp : (p₁ ++ [z₁]).map ⇑(π₁.trans σ) = ((p₁ ++ [z₁]).map ⇑π₁).map ⇑σ := by
        rw [List.map_map]
        rfl
      rw [hcomp, hmap_eq, List.map_append, List.map_singleton, hsz]
      congr 1
      conv_lhs => rw [← List.map_id p₂]
      exact List.map_congr_left fun a ha ↦ (hfix a ha).symm
    have hlen' : (p₂ ++ [z₁']).length = k + 1 := by
      simp only [List.length_append, List.length_singleton, hp₂_len]
    by_cases hdep : IsPalDependent (p₂ ++ [z₁']) k
    · obtain ⟨i, hik, hpal₁, heq₁⟩ := hdep.exists_earlier_eq (by omega)
      have hpal₂ : ((p₂ ++ [z₂]).extract i (k + 1)).Palindrome :=
        (hpm'.extract_iff (by omega) (by omega)).mp hpal₁
      rw [List.palindrome_extract_iff
        (by simp only [List.length_append, List.length_singleton]; omega)] at hpal₂
      have heq₂ : (p₂ ++ [z₂])[i]? = (p₂ ++ [z₂])[k]? := by
        simpa only [show i + (k + 1) - 1 - i = k by omega] using hpal₂ i le_rfl (by omega)
      have hget_i₁ : (p₂ ++ [z₁'])[i]? = p₂[i]? := List.getElem?_append_left (by omega)
      have hget_i₂ : (p₂ ++ [z₂])[i]? = p₂[i]? := List.getElem?_append_left (by omega)
      have hget_k₁ : (p₂ ++ [z₁'])[k]? = some z₁' := by
        rw [List.getElem?_append_right (by omega), hp₂_len, Nat.sub_self]; rfl
      have hget_k₂ : (p₂ ++ [z₂])[k]? = some z₂ := by
        rw [List.getElem?_append_right (by omega), hp₂_len, Nat.sub_self]; rfl
      have hz : z₁' = z₂ := Option.some.inj (hget_k₁.symm.trans (heq₁.symm.trans
        (hget_i₁.trans (hget_i₂.symm.trans (heq₂.trans hget_k₂)))))
      exact ⟨Equiv.refl α, fun _ _ ↦ rfl, hz⟩
    · have hdep₂ : ¬ IsPalDependent (p₂ ++ [z₂]) k :=
        fun h ↦ hdep ((hpm'.isPalDependent_iff k).mpr h)
      cases k with
      | zero =>
        have hp₂_nil : p₂ = [] := List.eq_nil_of_length_eq_zero hp₂_len
        exact ⟨Equiv.swap z₁' z₂, by simp only [hp₂_nil, List.not_mem_nil, false_implies,
          implies_true], Equiv.swap_apply_left z₁' z₂⟩
      | succ m =>
        have hm_lt : m < p₂.length := by omega
        set x : α := p₂[m]'hm_lt
        have hget_m : p₂[m]? = some x := List.getElem?_eq_getElem hm_lt
        have hne_of_pal : ∀ {z : α}, ¬ IsPalDependent (p₂ ++ [z]) (m + 1) →
            ∀ j < m + 1, (p₂.extract (j + 1) (m + 1)).Palindrome → p₂[j]? ≠ some z := by
          intro z hnd j hj hmid heq_j
          apply hnd
          rw [isPalDependent_iff_exists_pal_suffix
            (by simp only [List.length_append, List.length_singleton]; omega)]
          refine ⟨j, hj, ?_⟩
          have hmid' : ((p₂ ++ [z]).extract (j + 1) (m + 1)).Palindrome := by
            have hext : (p₂ ++ [z]).extract (j + 1) (m + 1) = p₂.extract (j + 1) (m + 1) := by
              simp only [List.extract_eq_take_drop,
                List.drop_append_of_le_length (by omega : j + 1 ≤ p₂.length)]
              rw [List.take_append_of_le_length (by simp only [List.length_drop]; omega)]
            rwa [hext]
          have hstep := (List.palindrome_extract_sub_one_add_one_iff (l := p₂ ++ [z])
            (a := j + 1) (b := m + 1) (by omega) (by omega)
            (by simp only [List.length_append, List.length_singleton]; omega)).mpr
          have hget_jz : (p₂ ++ [z])[j + 1 - 1]? = (p₂ ++ [z])[m + 1]? := by
            rw [Nat.add_sub_cancel, List.getElem?_append_left (by omega),
              List.getElem?_append_right (by omega), hp₂_len, Nat.sub_self]
            exact heq_j
          simpa only [Nat.add_sub_cancel] using hstep ⟨hmid', hget_jz⟩
        have hne_x₁ : z₁' ≠ x := by
          have := hne_of_pal hdep m (by omega) (by
            have : p₂.extract (m + 1) (m + 1) = [] := by
              simp only [List.extract_eq_take_drop, Nat.sub_self, List.take_zero]
            rw [this]; exact List.Palindrome.nil)
          rw [hget_m] at this
          exact fun h ↦ this (congrArg some h.symm)
        have hne_x₂ : z₂ ≠ x := by
          have := hne_of_pal hdep₂ m (by omega) (by
            have : p₂.extract (m + 1) (m + 1) = [] := by
              simp only [List.extract_eq_take_drop, Nat.sub_self, List.take_zero]
            rw [this]; exact List.Palindrome.nil)
          rw [hget_m] at this
          exact fun h ↦ this (congrArg some h.symm)
        by_cases hall : ∀ i < m + 1, p₂[i]? = some x
        · refine ⟨Equiv.swap z₁' z₂, fun a ha ↦ ?_, Equiv.swap_apply_left z₁' z₂⟩
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
          have hax : p₂[i] = x := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans
            (hall i (by omega)))
          rw [hax]
          exact Equiv.swap_apply_of_ne_of_ne hne_x₁.symm hne_x₂.symm
        · push Not at hall
          obtain ⟨i₀, hi₀, hne₀⟩ := hall
          set P : ℕ → Prop := fun j ↦ j < m + 1 ∧ p₂[j]? ≠ some x
          set j := Nat.findGreatest P m
          have hj_spec : P j := Nat.findGreatest_spec (m := i₀) (by omega) ⟨hi₀, hne₀⟩
          have hj_lt : j < p₂.length := by have := hj_spec.1; omega
          set y : α := p₂[j]'hj_lt
          have hget_j : p₂[j]? = some y := List.getElem?_eq_getElem hj_lt
          have hyx : y ≠ x := fun h ↦ hj_spec.2 (hget_j.trans (congrArg some h))
          have hconst : ∀ t, j + 1 ≤ t → t < m + 1 → p₂[t]? = some x := by
            intro t ht₁ ht₂
            by_contra hne_t
            have ht_le : t ≤ m := by omega
            have hle := Nat.le_findGreatest (P := P) ht_le ⟨ht₂, hne_t⟩
            omega
          have hmid_pal : (p₂.extract (j + 1) (m + 1)).Palindrome :=
            palindrome_extract_of_const (by omega) hconst
          have hne_y₁ : z₁' ≠ y := by
            have := hne_of_pal hdep j hj_spec.1 hmid_pal
            rw [hget_j] at this
            exact fun h ↦ this (congrArg some h.symm)
          have hne_y₂ : z₂ ≠ y := by
            have := hne_of_pal hdep₂ j hj_spec.1 hmid_pal
            rw [hget_j] at this
            exact fun h ↦ this (congrArg some h.symm)
          have hcard3 : ({x, y, z₁'} : Finset α).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp only [Finset.mem_singleton]; exact hne_y₁.symm
            · simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
              exact ⟨hyx.symm, hne_x₁.symm⟩
          have hcard_eq : ({x, y, z₁'} : Finset α).card = Fintype.card α := by
            have hle := Finset.card_le_univ ({x, y, z₁'} : Finset α)
            omega
          have huniv : ({x, y, z₁'} : Finset α) = Finset.univ :=
            Finset.eq_univ_of_card _ hcard_eq
          have hmem : z₂ ∈ ({x, y, z₁'} : Finset α) := huniv.symm ▸ Finset.mem_univ z₂
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl
          · exact (hne_x₂ rfl).elim
          · exact (hne_y₂ rfl).elim
          · exact ⟨Equiv.refl α, fun _ _ ↦ rfl, rfl⟩

/-- Explicit left-to-right reconstruction step for a ternary string over `Fin 3` from its Manacher
array (Lemma 3.1, `main.tex:240-265`). -/
def reconstructTernaryStep (rad : Array ℕ) (pref : List (Fin 3)) : Fin 3 :=
  let k := pref.length
  match (List.range k).find?
      (fun i ↦ k + 1 - i ≤ 2 * rad.getD (i + k + 1) 0 + (i + k + 1) % 2) with
  | some i => pref.getD i 0
  | none =>
    match pref.getLast? with
    | none => 0
    | some x =>
      let prev := (List.range k).reverse.find? (fun j ↦ pref.getD j x ≠ x)
      match prev with
      | none => if x = 0 then 1 else 0
      | some j =>
        let y := pref.getD j x
        if 0 ≠ x ∧ 0 ≠ y then 0
        else if 1 ≠ x ∧ 1 ≠ y then 1
        else 2

/-- Reconstruct a ternary string of length `n` from a Manacher array `rad`. -/
def reconstructTernary (rad : Array ℕ) : ℕ → List (Fin 3)
  | 0 => []
  | n + 1 =>
    let pref := reconstructTernary rad n
    pref ++ [reconstructTernaryStep rad pref]

private theorem length_reconstructTernary (rad : Array ℕ) (n : ℕ) :
    (reconstructTernary rad n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [reconstructTernary, List.length_append, List.length_singleton, ih]

/-- **Constructive Lemma 3.1**: for any ternary string `w : List (Fin 3)`,
`reconstructTernary (manacher w.toArray) w.length` recovers `w` up to a permutation of `Fin 3`. -/
theorem reconstructTernary_perm (w : List (Fin 3)) :
    ∃ π : Equiv.Perm (Fin 3), w = (reconstructTernary (manacher w.toArray) w.length).map π := by
  have hpm : PalMatch (reconstructTernary (manacher w.toArray) w.length) w := by
    set rad := manacher w.toArray
    suffices ∀ m ≤ w.length, PalMatch (reconstructTernary rad m) (w.take m) by
      simpa only [List.take_length] using this w.length le_rfl
    intro m hm
    induction m with
    | zero =>
      simp only [reconstructTernary, List.take_zero]
      exact PalMatch.refl []
    | succ k ih =>
      have hk_lt : k < w.length := by omega
      have hih : PalMatch (reconstructTernary rad k) (w.take k) := ih (by omega)
      set pref := reconstructTernary rad k
      set z := reconstructTernaryStep rad pref
      have hpref_len : pref.length = k := length_reconstructTernary rad k
      have htake_succ : w.take (k + 1) = w.take k ++ [w[k]'hk_lt] :=
        List.take_succ_eq_append_getElem hk_lt
      rw [reconstructTernary, htake_succ]
      obtain ⟨π, hπ⟩ := ternary_palMatch_exists_perm (by decide : Fintype.card (Fin 3) ≤ 3) hih
      have hrad_pal : ∀ i < k,
          (k + 1 - i ≤ 2 * rad.getD (i + k + 1) 0 + (i + k + 1) % 2) ↔
            ((w.take k ++ [w[k]'hk_lt]).extract i (k + 1)).Palindrome := by
        intro i hi
        have hget : rad.getD (i + k + 1) 0 = radius w (i + k + 1) := by
          simpa only [rad, List.toList_toArray] using getD_manacher w.toArray (i + k + 1)
        rw [hget, ← htake_succ, take_extract_eq w le_rfl,
          palindrome_extract_iff_le_radius (by omega) (by omega), Nat.add_assoc]
      have hcheck : ∀ i < k,
          ((pref ++ [z]).extract i (k + 1)).Palindrome ↔
            ((w.take k ++ [w[k]'hk_lt]).extract i (k + 1)).Palindrome := by
        intro i hi
        have hsub : ∀ (l : List (Fin 3)) (c : Fin 3), l.length = k →
            (((l ++ [c]).extract i (k + 1)).Palindrome ↔
              (l.extract (i + 1) k).Palindrome ∧ l[i]? = some c) := by
          intro l c hl
          have hstep := List.palindrome_extract_sub_one_add_one_iff (l := l ++ [c])
            (a := i + 1) (b := k) (by omega) (by omega)
            (by simp only [List.length_append, List.length_singleton, hl]; omega)
          rw [Nat.add_sub_cancel] at hstep
          have hext : (l ++ [c]).extract (i + 1) k = l.extract (i + 1) k := by
            simp only [List.extract_eq_take_drop,
              List.drop_append_of_le_length (by omega : i + 1 ≤ l.length)]
            rw [List.take_append_of_le_length (by simp only [List.length_drop]; omega)]
          rw [hext, List.getElem?_append_left (by omega), List.getElem?_append_right (by omega),
            hl, Nat.sub_self] at hstep
          exact hstep
        rw [hsub pref z hpref_len, hsub (w.take k) (w[k]'hk_lt) (List.length_take_of_le (by omega))]
        have hmid_iff : (pref.extract (i + 1) k).Palindrome ↔
            ((w.take k).extract (i + 1) k).Palindrome :=
          hih.extract_iff (by omega) (by omega)
        constructor
        · rintro ⟨hmid, hzi⟩
          have hmid_w := hmid_iff.mp hmid
          refine ⟨hmid_w, ?_⟩
          simp only [z, reconstructTernaryStep, hpref_len] at hzi
          split at hzi
          · rename_i i₀ hi₀
            have hi₀_mem := List.mem_range.mp (List.mem_of_find?_eq_some hi₀)
            have hi₀_pal : ((w.take k ++ [w[k]'hk_lt]).extract i₀ (k + 1)).Palindrome :=
              (hrad_pal i₀ hi₀_mem).mp
                (of_decide_eq_true
                  (List.find?_some (p := fun j ↦
                    decide (k + 1 - j ≤ 2 * rad.getD (j + k + 1) 0 + (j + k + 1) % 2)) hi₀))
            have hsub_i₀ : ((w.take k ++ [w[k]'hk_lt]).extract i₀ (k + 1)).Palindrome ↔
                ((w.take k).extract (i₀ + 1) k).Palindrome ∧
                  (w.take k)[i₀]? = some (w[k]'hk_lt) := by
              have hstep := List.palindrome_extract_sub_one_add_one_iff
                (l := w.take k ++ [w[k]'hk_lt]) (a := i₀ + 1) (b := k) (by omega) (by omega)
                (by simp only [List.length_append, List.length_singleton,
                  List.length_take_of_le (by omega : k ≤ w.length)]; omega)
              rw [Nat.add_sub_cancel] at hstep
              have hext : (w.take k ++ [w[k]'hk_lt]).extract (i₀ + 1) k =
                  (w.take k).extract (i₀ + 1) k := by
                have hwk : (w.take k).length = k := List.length_take_of_le (by omega)
                simp only [List.extract_eq_take_drop]
                rw [List.drop_append_of_le_length (by omega),
                  List.take_append_of_le_length (by simp only [List.length_drop, hwk]; omega)]
              have hwk : (w.take k).length = k := List.length_take_of_le (by omega)
              rw [hext, List.getElem?_append_left (by omega),
                List.getElem?_append_right (by omega), hwk, Nat.sub_self] at hstep
              exact hstep
            rw [hsub_i₀] at hi₀_pal
            have hmid_i₀ : (pref.extract (i₀ + 1) k).Palindrome :=
              (hih.extract_iff (by omega) (by omega)).mpr hi₀_pal.1
            have hget_i₀ : pref.getD i₀ 0 = pref[i₀]'(by omega) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
            rw [hget_i₀] at hzi
            have hpi : pref[i]? = pref[i₀]? := by
              rw [hzi, List.getElem?_eq_getElem (by omega)]
            have hdrop_eq : ∀ {l : List (Fin 3)} {a : ℕ}, l.length = k →
                l.extract (a + 1) k = l.drop (a + 1) := by
              intro l a hl
              simp only [List.extract_eq_take_drop]
              exact List.take_of_length_le (by simp only [List.length_drop, hl]; omega)
            rw [hdrop_eq hpref_len] at hmid hmid_i₀
            rcases lt_trichotomy i i₀ with hlt | rfl | hgt
            · have hres := palMatch_eq_of_pal_suffix hih hlt (by omega) hmid hmid_i₀ hpi
              exact hres.2.2.trans hi₀_pal.2
            · exact hi₀_pal.2
            · have hres := palMatch_eq_of_pal_suffix hih hgt (by omega) hmid_i₀ hmid hpi.symm
              exact hres.2.2.symm.trans hi₀_pal.2
          · rename_i hnone
            exfalso
            have hno_pal : ∀ j < k,
                ¬ ((w.take k ++ [w[k]'hk_lt]).extract j (k + 1)).Palindrome := by
              intro j hj hpalj
              have hdec := decide_eq_true ((hrad_pal j hj).mpr hpalj)
              have hmem : j ∈ List.range k := List.mem_range.mpr hj
              exact absurd hdec
                (by simpa only [Bool.not_eq_true] using List.find?_eq_none.mp hnone j hmem)
            cases hlast : pref.getLast? with
            | none =>
              have : pref = [] := List.getLast?_eq_none_iff.mp hlast
              rw [this] at hpref_len
              simp only [List.length_nil] at hpref_len
              omega
            | some x =>
              have hk_pos : 0 < k := by
                rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hpos
                · simp only [List.eq_nil_of_length_eq_zero hpref_len, List.getLast?_nil] at hlast
                  cases hlast
                · exact hpos
              have hx_eq : pref[k - 1]? = some x := by
                have hgl : pref.getLast? = pref[pref.length - 1]? := List.getLast?_eq_getElem?
                rw [hpref_len] at hgl
                exact hgl.symm.trans hlast
              have hwx : (w.take k)[k - 1]? = some (π x) := by
                rw [hπ, List.getElem?_map, hx_eq]; rfl
              have hwk_ne_x : w[k]'hk_lt ≠ π x := by
                intro heq
                apply hno_pal (k - 1) (by omega)
                have hstep := List.palindrome_extract_sub_one_add_one_iff
                  (l := w.take k ++ [w[k]'hk_lt]) (a := k) (b := k) (by omega) le_rfl
                  (by simp only [List.length_append, List.length_singleton,
                    List.length_take_of_le (by omega : k ≤ w.length)]; omega)
                refine hstep.mpr ⟨?_, ?_⟩
                · have : (w.take k ++ [w[k]'hk_lt]).extract k k = [] := by
                    simp only [List.extract_eq_take_drop, Nat.sub_self, List.take_zero]
                  rw [this]; exact List.Palindrome.nil
                · rw [List.getElem?_append_left (by rw [List.length_take_of_le (by omega)]; omega),
                    List.getElem?_append_right (by rw [List.length_take_of_le (by omega)]),
                    List.length_take_of_le (by omega), Nat.sub_self, hwx, heq]
                  rfl
              rw [hlast] at hzi
              cases hprev : (List.range k).reverse.find? (fun j ↦ pref.getD j x ≠ x) with
              | none =>
                have hall_x : pref[i]? = some x := by
                  have hnot := List.find?_eq_none.mp hprev i
                    (List.mem_reverse.mpr (List.mem_range.mpr hi))
                  simp only [ne_eq, decide_eq_true_eq, not_not] at hnot
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                    Option.getD_some] at hnot
                  rw [List.getElem?_eq_getElem (by omega), hnot]
                simp only [hprev] at hzi
                rw [hall_x] at hzi
                have hzx : x = (if x = 0 then (1 : Fin 3) else 0) := Option.some.inj hzi
                split_ifs at hzx with hx0
                · subst hx0; exact absurd hzx (by decide)
                · exact hx0 hzx
              | some j =>
                have hj_mem : j < k :=
                  List.mem_range.mp (List.mem_reverse.mp (List.mem_of_find?_eq_some hprev))
                have hj_ne : pref.getD j x ≠ x :=
                  of_decide_eq_true
                    (List.find?_some (p := fun j ↦ decide (pref.getD j x ≠ x)) hprev)
                set y := pref.getD j x
                have hy_eq : pref[j]? = some y := by
                  simp only [y, List.getD_eq_getElem?_getD]
                  rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                have hconst_pref : ∀ t, j + 1 ≤ t → t < k → pref[t]? = some x := by
                  intro t ht₁ ht₂
                  have hnot := List.find?_eq_some_iff_append.mp hprev
                  obtain ⟨_, before, _, hrev_eq, hbefore⟩ := hnot
                  have ht_before : t ∈ before := by
                    have hmem_t : t ∈ (List.range k).reverse :=
                      List.mem_reverse.mpr (List.mem_range.mpr ht₂)
                    have hpair : ((List.range k).reverse).Pairwise (· > ·) := by
                      rw [List.pairwise_reverse]
                      exact List.pairwise_lt_range
                    rw [hrev_eq, List.pairwise_append] at hpair
                    rw [hrev_eq] at hmem_t
                    simp only [List.mem_append, List.mem_cons] at hmem_t
                    rcases hmem_t with h1 | rfl | h2
                    · exact h1
                    · omega
                    · have := (List.pairwise_cons.mp hpair.2.1).1 t h2
                      omega
                  have hnt := hbefore t ht_before
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                    Option.getD_some] at hnt
                  simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hnt
                  rw [List.getElem?_eq_getElem (by omega), hnt]
                have hmid_j_pref : (pref.extract (j + 1) k).Palindrome :=
                  palindrome_extract_of_const (by omega) hconst_pref
                have hmid_j_w : ((w.take k).extract (j + 1) k).Palindrome :=
                  (hih.extract_iff (by omega) (by omega)).mp hmid_j_pref
                have hwy : (w.take k)[j]? = some (π y) := by
                  rw [hπ, List.getElem?_map, hy_eq]; rfl
                have hwk_ne_y : w[k]'hk_lt ≠ π y := by
                  intro heq
                  apply hno_pal j hj_mem
                  have hstep := List.palindrome_extract_sub_one_add_one_iff
                    (l := w.take k ++ [w[k]'hk_lt]) (a := j + 1) (b := k) (by omega) (by omega)
                    (by simp only [List.length_append, List.length_singleton,
                      List.length_take_of_le (by omega : k ≤ w.length)]; omega)
                  rw [Nat.add_sub_cancel] at hstep
                  refine hstep.mpr ⟨?_, ?_⟩
                  · have hext : (w.take k ++ [w[k]'hk_lt]).extract (j + 1) k =
                        (w.take k).extract (j + 1) k := by
                      have hwk : (w.take k).length = k := List.length_take_of_le (by omega)
                      simp only [List.extract_eq_take_drop]
                      rw [List.drop_append_of_le_length (by omega),
                        List.take_append_of_le_length (by simp only [List.length_drop, hwk]; omega)]
                    rwa [hext]
                  · have hwk : (w.take k).length = k := List.length_take_of_le (by omega)
                    rw [List.getElem?_append_left (by omega),
                      List.getElem?_append_right (by omega), hwk, Nat.sub_self, hwy, heq]
                    rfl
                simp only [hprev] at hzi
                set zval : Fin 3 :=
                  if 0 ≠ x ∧ 0 ≠ y then 0 else if 1 ≠ x ∧ 1 ≠ y then 1 else 2
                have hthird : ∀ a b : Fin 3,
                    (if 0 ≠ a ∧ 0 ≠ b then (0 : Fin 3)
                      else if 1 ≠ a ∧ 1 ≠ b then 1 else 2) ≠ a ∧
                    (if 0 ≠ a ∧ 0 ≠ b then (0 : Fin 3)
                      else if 1 ≠ a ∧ 1 ≠ b then 1 else 2) ≠ b := by
                  decide
                have hz_ne_x : zval ≠ x := (hthird x y).1
                have hz_ne_y : zval ≠ y := (hthird x y).2
                have hpi_z : w[k]'hk_lt = π zval := by
                  have h1 : w[k]'hk_lt ≠ π x := hwk_ne_x
                  have h2 : w[k]'hk_lt ≠ π y := hwk_ne_y
                  have h3 : π zval ≠ π x := fun h ↦ hz_ne_x (π.injective h)
                  have h4 : π zval ≠ π y := fun h ↦ hz_ne_y (π.injective h)
                  have h5 : π x ≠ π y := fun h ↦ hj_ne (π.injective h.symm)
                  have hfin3 : ∀ a b c d : Fin 3,
                      a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → a = b := by decide
                  exact hfin3 _ _ _ _ h1 h2 h3 h4 h5
                have hwi_eq : (w.take k)[i]? = some (w[k]'hk_lt) := by
                  rw [hπ, List.getElem?_map, hzi, hpi_z]; rfl
                exact hno_pal i hi
                  ((hsub (w.take k) (w[k]'hk_lt) (List.length_take_of_le (by omega))).mpr
                    ⟨hmid_w, hwi_eq⟩)
        · rintro ⟨hmid_w, hwi⟩
          have hmid := hmid_iff.mpr hmid_w
          refine ⟨hmid, ?_⟩
          have hpal_i : ((w.take k ++ [w[k]'hk_lt]).extract i (k + 1)).Palindrome :=
            (hsub (w.take k) (w[k]'hk_lt) (List.length_take_of_le (by omega))).mpr ⟨hmid_w, hwi⟩
          have hdec_i :
              decide (k + 1 - i ≤ 2 * rad.getD (i + k + 1) 0 + (i + k + 1) % 2) = true :=
            decide_eq_true ((hrad_pal i hi).mpr hpal_i)
          have hne_none :
              (List.range k).find?
                (fun j ↦ k + 1 - j ≤ 2 * rad.getD (j + k + 1) 0 + (j + k + 1) % 2) ≠ none := by
            intro hnone
            have hfalse := List.find?_eq_none.mp hnone i (List.mem_range.mpr hi)
            simp only [Bool.not_eq_true] at hfalse
            exact absurd (hdec_i.symm.trans hfalse) (by decide)
          obtain ⟨i₀, hi₀⟩ := Option.ne_none_iff_exists'.mp hne_none
          have hi₀_mem := List.mem_range.mp (List.mem_of_find?_eq_some hi₀)
          have hi₀_pal : ((w.take k ++ [w[k]'hk_lt]).extract i₀ (k + 1)).Palindrome :=
            (hrad_pal i₀ hi₀_mem).mp
              (of_decide_eq_true
                (List.find?_some (p := fun j ↦
                  decide (k + 1 - j ≤ 2 * rad.getD (j + k + 1) 0 + (j + k + 1) % 2)) hi₀))
          have hsub_i₀ : ((w.take k ++ [w[k]'hk_lt]).extract i₀ (k + 1)).Palindrome ↔
              ((w.take k).extract (i₀ + 1) k).Palindrome ∧
                (w.take k)[i₀]? = some (w[k]'hk_lt) := by
            have hstep := List.palindrome_extract_sub_one_add_one_iff
              (l := w.take k ++ [w[k]'hk_lt]) (a := i₀ + 1) (b := k) (by omega) (by omega)
              (by simp only [List.length_append, List.length_singleton,
                List.length_take_of_le (by omega : k ≤ w.length)]; omega)
            rw [Nat.add_sub_cancel] at hstep
            have hext : (w.take k ++ [w[k]'hk_lt]).extract (i₀ + 1) k =
                (w.take k).extract (i₀ + 1) k := by
              have hwk : (w.take k).length = k := List.length_take_of_le (by omega)
              simp only [List.extract_eq_take_drop]
              rw [List.drop_append_of_le_length (by omega),
                List.take_append_of_le_length (by simp only [List.length_drop, hwk]; omega)]
            have hwk : (w.take k).length = k := List.length_take_of_le (by omega)
            rw [hext, List.getElem?_append_left (by omega),
              List.getElem?_append_right (by omega), hwk, Nat.sub_self] at hstep
            exact hstep
          rw [hsub_i₀] at hi₀_pal
          have hz_eq : z = pref[i₀]'(by omega) := by
            simp only [z, reconstructTernaryStep, hpref_len, hi₀]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          rw [hz_eq, ← List.getElem?_eq_getElem (by omega)]
          have hdrop_eq : ∀ {l : List (Fin 3)} {a : ℕ}, l.length = k →
              l.extract (a + 1) k = l.drop (a + 1) := by
            intro l a hl
            simp only [List.extract_eq_take_drop]
            exact List.take_of_length_le (by simp only [List.length_drop, hl]; omega)
          have hwk_len : (w.take k).length = k := List.length_take_of_le (by omega)
          rw [hdrop_eq hwk_len] at hmid_w hi₀_pal
          have hwi_eq_wi₀ : (w.take k)[i]? = (w.take k)[i₀]? := hwi.trans hi₀_pal.2.symm
          rcases lt_trichotomy i i₀ with hlt | rfl | hgt
          · exact (palMatch_eq_of_pal_suffix hih.symm hlt (by omega)
              hmid_w hi₀_pal.1 hwi_eq_wi₀).2.2
          · rfl
          · exact (palMatch_eq_of_pal_suffix hih.symm hgt (by omega)
              hi₀_pal.1 hmid_w hwi_eq_wi₀.symm).2.2.symm
      change PalMatch (pref ++ [z]) (w.take k ++ [w[k]'hk_lt])
      rw [palMatch_iff]
      have hwk_len : (w.take k).length = k := List.length_take_of_le (by omega)
      refine ⟨by simp only [List.length_append, List.length_singleton, hpref_len, hwk_len],
        fun a b hab hb ↦ ?_⟩
      simp only [List.length_append, List.length_singleton, hpref_len] at hb
      rcases eq_or_lt_of_le hb with rfl | hblt
      · rcases eq_or_lt_of_le hab with rfl | hlt_ab
        · simp only [List.extract_eq_take_drop, Nat.sub_self, List.take_zero]
        · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt_ab) with ha_eq | ha_lt
          · have hlen1 : ∀ {l : List (Fin 3)} {c : Fin 3}, l.length = k →
                (l ++ [c]).extract k (k + 1) = [c] := by
              intro l c hl
              simp only [List.extract_eq_take_drop, Nat.add_sub_cancel_left]
              rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega),
                List.nil_append, List.take_one, List.head?_cons, Option.toList_some]
            rw [ha_eq, hlen1 hpref_len, hlen1 hwk_len]
            exact ⟨fun _ ↦ List.Palindrome.singleton _, fun _ ↦ List.Palindrome.singleton _⟩
          · exact hcheck a ha_lt
      · have hext : ∀ {l : List (Fin 3)} {c : Fin 3}, l.length = k →
            (l ++ [c]).extract a b = l.extract a b := by
          intro l c hl
          simp only [List.extract_eq_take_drop]
          rw [List.drop_append_of_le_length (by omega),
            List.take_append_of_le_length (by simp only [List.length_drop, hl]; omega)]
        rw [hext hpref_len, hext hwk_len]
        exact hih.extract_iff hab (by omega)
  exact ternary_palMatch_exists_perm (by decide : Fintype.card (Fin 3) ≤ 3) hpm

/-- Counterexample for alphabet size 4 (`main.tex:269`): `[0, 1, 2, 0]` and `[0, 1, 2, 3]` over
`Fin 4` have identical Manacher arrays (`PalMatch`), yet no permutation of `Fin 4` maps one to
the other. -/
theorem quaternary_palMatch_not_perm :
    PalMatch ([0, 1, 2, 0] : List (Fin 4)) ([0, 1, 2, 3] : List (Fin 4)) ∧
      ¬ ∃ π : Equiv.Perm (Fin 4),
          ([0, 1, 2, 3] : List (Fin 4)) = ([0, 1, 2, 0] : List (Fin 4)).map π := by
  constructor
  · rw [palMatch_iff]
    refine ⟨rfl, fun a b hab hb ↦ ?_⟩
    simp only [List.length_cons, List.length_nil] at hb
    have ha4 : a ≤ 4 := by omega
    interval_cases a <;> interval_cases b <;>
      simp only [List.Palindrome.iff_reverse_eq] <;> decide
  · rintro ⟨π, hπ⟩
    have h0 : some (0 : Fin 4) = some (π 0) := congrArg (fun l ↦ l[0]?) hπ
    have h3 : some (3 : Fin 4) = some (π 0) := congrArg (fun l ↦ l[3]?) hπ
    have h03 : (0 : Fin 4) = 3 := (Option.some.inj h0).trans (Option.some.inj h3).symm
    exact absurd h03 (by decide)

/-! ## Information-theoretic lower bound (Section 3, `main.tex:284`) -/

/-- The Manacher array of a ternary function `f : Fin n → Fin 3`. -/
def ternaryManacher (n : ℕ) (f : Fin n → Fin 3) : Array ℕ :=
  manacher (Array.ofFn f)

/-- **Information-theoretic lower bound** (`main.tex:284`): because every ternary Manacher array
has at most `3! = 6` preimages over `Fin 3`, there are at least `3 ^ n / 6` distinct Manacher
arrays of strings of length `n`. -/
theorem card_manacher_ternary_lower_bound (n : ℕ) :
    3 ^ n ≤ 6 * (Finset.univ.image (ternaryManacher n)).card := by
  have hfiber : ∀ A ∈ Finset.univ.image (ternaryManacher n),
      (Finset.univ.filter (fun f : Fin n → Fin 3 ↦ ternaryManacher n f = A)).card ≤ 6 := by
    intro A hA
    obtain ⟨f₀, _, rfl⟩ := Finset.mem_image.mp hA
    have hsub :
        Finset.univ.filter
            (fun f : Fin n → Fin 3 ↦ ternaryManacher n f = ternaryManacher n f₀) ⊆
          Finset.univ.image (fun π : Equiv.Perm (Fin 3) ↦ fun i : Fin n ↦ π (f₀ i)) := by
      intro f hf
      have hfeq : manacher (Array.ofFn f) = manacher (Array.ofFn f₀) :=
        (Finset.mem_filter.mp hf).2
      have hpm : PalMatch (Array.ofFn f₀).toList (Array.ofFn f).toList :=
        (palMatch_iff_manacher_eq _ _).mpr hfeq.symm
      obtain ⟨π, hπ⟩ := ternary_palMatch_exists_perm (by decide : Fintype.card (Fin 3) ≤ 3) hpm
      refine Finset.mem_image.mpr ⟨π, Finset.mem_univ π, ?_⟩
      funext i
      have hi := congrArg (fun l ↦ l[i.val]?) hπ
      simp only [Array.toList_ofFn, List.getElem?_map, List.getElem?_ofFn, i.isLt,
        ↓reduceDIte] at hi
      exact (Option.some.inj hi).symm
    calc
      (Finset.univ.filter
          (fun f : Fin n → Fin 3 ↦ ternaryManacher n f = ternaryManacher n f₀)).card
        ≤ (Finset.univ.image (fun π : Equiv.Perm (Fin 3) ↦ fun i : Fin n ↦ π (f₀ i))).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin 3))).card := Finset.card_image_le
      _ = 6 := by decide
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := ternaryManacher n) (s := (Finset.univ : Finset (Fin n → Fin 3)))
    (t := Finset.univ.image (ternaryManacher n))
    (fun f _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ f))
  have h3n : (Finset.univ : Finset (Fin n → Fin 3)).card = 3 ^ n := by
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  rw [← h3n, hsum]
  calc ∑ A ∈ Finset.univ.image (ternaryManacher n),
        (Finset.univ.filter (fun f : Fin n → Fin 3 ↦ ternaryManacher n f = A)).card
      ≤ ∑ _A ∈ Finset.univ.image (ternaryManacher n), 6 := Finset.sum_le_sum hfiber
    _ = (Finset.univ.image (ternaryManacher n)).card * 6 := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = 6 * (Finset.univ.image (ternaryManacher n)).card := Nat.mul_comm _ _

/-- Any injective bitstring encoding of all length-`n` ternary Manacher arrays whose codewords all
have length at most `L` must satisfy `3 ^ n ≤ 6 * 2 ^ (L + 1)` (hence `L = Ω(n)` bits). -/
theorem encoding_length_lower_bound (n L : ℕ) (enc : Array ℕ → List Bool)
    (hinj : Set.InjOn enc (Finset.univ.image (ternaryManacher n) : Set (Array ℕ)))
    (hlen : ∀ A ∈ Finset.univ.image (ternaryManacher n), (enc A).length ≤ L) :
    3 ^ n ≤ 6 * 2 ^ (L + 1) := by
  have hbits_card : (Finset.univ.image (ternaryManacher n)).card ≤ 2 ^ (L + 1) := by
    let S := (Finset.univ.image (ternaryManacher n)).image enc
    have hcard_eq : (Finset.univ.image (ternaryManacher n)).card = S.card :=
      (Finset.card_image_of_injOn hinj).symm
    rw [hcard_eq]
    have hsub : S ⊆ (Finset.range (L + 1)).biUnion (fun k ↦
        Finset.univ.image (fun v : Fin k → Bool ↦ List.ofFn v)) := by
      intro b hb
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hb
      refine Finset.mem_biUnion.mpr
        ⟨(enc A).length, Finset.mem_range.mpr (by have := hlen A hA; omega), ?_⟩
      refine Finset.mem_image.mpr ⟨fun i : Fin (enc A).length ↦ (enc A)[i], Finset.mem_univ _, ?_⟩
      exact List.ofFn_getElem (xs := enc A)
    calc S.card
        ≤ ((Finset.range (L + 1)).biUnion (fun k ↦
            Finset.univ.image (fun v : Fin k → Bool ↦ List.ofFn v))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ k ∈ Finset.range (L + 1),
            (Finset.univ.image (fun v : Fin k → Bool ↦ List.ofFn v)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ k ∈ Finset.range (L + 1), (Finset.univ : Finset (Fin k → Bool)).card :=
            Finset.sum_le_sum (fun k _ ↦ Finset.card_image_le)
      _ = ∑ k ∈ Finset.range (L + 1), 2 ^ k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      _ ≤ 2 ^ (L + 1) := by
            clear * -
            induction L with
            | zero => decide
            | succ m ih =>
              rw [Finset.sum_range_succ, Nat.pow_succ]
              omega
  exact (card_manacher_ternary_lower_bound n).trans (Nat.mul_le_mul_left 6 hbits_card)

/-! ## Lemma 3.4 (`l:compact-man`) & Algorithm 1 (`alg:man-dec`): `O(n)`-bit Manacher coding -/

/-- Advance the center pointer `c` until `(c + 1) / 2 + rad.getD c 0 ≥ k` or `c = 2 * k - 1`,
returning `(new_c, steps_taken)`. -/
def advanceCenter (rad : Array ℕ) (k : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, c => (c, 0)
  | fuel + 1, c =>
    if c < 2 * k - 1 ∧ (c + 1) / 2 + rad.getD c 0 < k then
      let res := advanceCenter rad k fuel (c + 1)
      (res.1, res.2 + 1)
    else
      (c, 0)

private theorem advanceCenter_snd_eq (rad : Array ℕ) (k fuel c : ℕ) :
    (advanceCenter rad k fuel c).2 = (advanceCenter rad k fuel c).1 - c ∧
      c ≤ (advanceCenter rad k fuel c).1 := by
  induction fuel generalizing c with
  | zero => simp only [advanceCenter, Nat.sub_self, le_refl, and_self]
  | succ fuel ih =>
    simp only [advanceCenter]
    split_ifs with h
    · have ⟨h1, h2⟩ := ih (c + 1)
      omega
    · simp only [Nat.sub_self, le_refl, and_self]

/-- Helper computing the longest-palindromic-suffix centers `c₁, …, cₙ` and returning
`(diffs, total_steps)` for a Manacher array `rad` of string length `n`. -/
def encodeManacherLoop (rad : Array ℕ) (n : ℕ) : ℕ → ℕ → ℕ → List ℕ → ℕ → List ℕ × ℕ
  | 0, _, _, acc, steps => (acc.reverse, steps)
  | fuel + 1, k, c, acc, steps =>
    if k < n then
      let next := advanceCenter rad (k + 1) (2 * n + 1) c
      let c' := next.1
      encodeManacherLoop rad n fuel (k + 1) c' ((c' - c) :: acc) (steps + next.2 + 1)
    else
      let c' := 2 * n + 1
      (((c' - c) :: acc).reverse, steps + 1)

/-- Encode a Manacher array `rad` (of size `2 * n + 1`) into the compact difference sequence
`B = [c₂ - c₁, …, cₙ - cₙ₋₁, (2n + 1) - cₙ]` of length `n` and sum `2 * n` (Lemma 3.4,
`main.tex:286-352`). -/
def encodeManacherDiffs (rad : Array ℕ) : List ℕ :=
  let n := rad.size / 2
  if n = 0 then []
  else (encodeManacherLoop rad n n 1 1 [] 0).1

/-- Operation count of `encodeManacherDiffs` (`O(n)`). -/
def encodeManacherSteps (rad : Array ℕ) : ℕ :=
  let n := rad.size / 2
  if n = 0 then 1
  else (encodeManacherLoop rad n n 1 1 [] 0).2

/-- Inner mirror-copy loop of Algorithm 1 (`alg:man-dec`, `main.tex:310-312`): given already-filled
array `A` of size `c + 1` (with `A[c] = k - (c + 1)/2`), fill centers `c + 1, …, c + m` by
mirroring across `c` and capping at `k`. -/
def decodeMirrorFill (c k : ℕ) : ℕ → ℕ → Array ℕ → Array ℕ
  | 0, _, A => A
  | rem + 1, x, A =>
    let v := min (A.getD (2 * c - x) 0) (k - (x + 1) / 2)
    decodeMirrorFill c k rem (x + 1) (A.push v)

/-- Outer loop of Algorithm 1 (`alg:man-dec`, `main.tex:297-318`): reconstruct the Manacher array
from the compact difference sequence `diffs`. -/
def decodeManacherLoop : ℕ → ℕ → List ℕ → Array ℕ → ℕ → Array ℕ × ℕ
  | _, _, [], A, steps => (A, steps)
  | k, c, d :: ds, A, steps =>
    if d = 0 then
      decodeManacherLoop (k + 1) c ds A (steps + 1)
    else
      let A₁ := A.push (k - (c + 1) / 2)
      let A₂ := decodeMirrorFill c k (d - 1) (c + 1) A₁
      decodeManacherLoop (k + 1) (c + d) ds A₂ (steps + d + 1)

/-- **Algorithm 1** (`alg:man-dec`, `main.tex:297-318`): decode the compact difference sequence
`diffs` back into the full Manacher array of size `2 * diffs.length + 1`. -/
def decodeManacherDiffs (diffs : List ℕ) : Array ℕ :=
  (decodeManacherLoop 1 1 diffs #[0] 0).1

/-- Operation count of Algorithm 1 (`decodeManacherDiffs`, `O(n)`). -/
def decodeManacherSteps (diffs : List ℕ) : ℕ :=
  (decodeManacherLoop 1 1 diffs #[0] 0).2

/-- Semantic specification of the longest-palindromic-suffix center `c_k` for `1 ≤ k ≤ w.length`. -/
private def lpsCenter {α : Type*} [DecidableEq α] (w : List α) (k : ℕ) : ℕ :=
  if h : 1 ≤ k ∧ k ≤ w.length then
    Nat.find (⟨2 * k - 1, by omega, by
      have : (2 * k - 1 + 1) / 2 = k := by omega
      omega⟩ : ∃ c, 1 ≤ c ∧ k ≤ (c + 1) / 2 + radius w c)
  else 2 * w.length + 1

private theorem lpsCenter_spec {α : Type*} [DecidableEq α] (w : List α) {k : ℕ}
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ w.length) :
    1 ≤ lpsCenter w k ∧ k ≤ (lpsCenter w k + 1) / 2 + radius w (lpsCenter w k) := by
  simp only [lpsCenter, hk₁, hk₂, and_self, ↓reduceDIte]
  exact @Nat.find_spec (fun c ↦ 1 ≤ c ∧ k ≤ (c + 1) / 2 + radius w c) _ _

private theorem lpsCenter_le {α : Type*} [DecidableEq α] (w : List α) {k : ℕ}
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ w.length) : lpsCenter w k ≤ 2 * k - 1 := by
  simp only [lpsCenter, hk₁, hk₂, and_self, ↓reduceDIte]
  exact Nat.find_min' _ ⟨by omega, by omega⟩

private theorem lpsCenter_min {α : Type*} [DecidableEq α] (w : List α) {k c : ℕ}
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ w.length) (hc₁ : 1 ≤ c) (hclt : c < lpsCenter w k) :
    (c + 1) / 2 + radius w c < k := by
  have hex : ∃ c, 1 ≤ c ∧ k ≤ (c + 1) / 2 + radius w c := ⟨2 * k - 1, by omega, by omega⟩
  have hclt' : c < Nat.find hex := by
    simpa only [lpsCenter, hk₁, hk₂, and_self, ↓reduceDIte] using hclt
  have hnot := @Nat.find_min (fun c ↦ 1 ≤ c ∧ k ≤ (c + 1) / 2 + radius w c) _ hex c hclt'
  push Not at hnot
  exact hnot hc₁

private theorem lpsCenter_one {α : Type*} [DecidableEq α] (w : List α) (hw : 1 ≤ w.length) :
    lpsCenter w 1 = 1 := by
  apply le_antisymm
  · exact lpsCenter_le w le_rfl hw
  · exact (lpsCenter_spec w le_rfl hw).1

private theorem lpsCenter_mono {α : Type*} [DecidableEq α] (w : List α) {k : ℕ}
    (hk₁ : 1 ≤ k) (hk₂ : k + 1 ≤ w.length) : lpsCenter w k ≤ lpsCenter w (k + 1) := by
  by_contra hlt
  have hlt' : lpsCenter w (k + 1) < lpsCenter w k := Nat.lt_of_not_ge hlt
  have hsp := lpsCenter_spec w (by omega : 1 ≤ k + 1) hk₂
  have hmin := lpsCenter_min w hk₁ (by omega) hsp.1 hlt'
  omega

private theorem advanceCenter_eq_lpsCenter {α : Type*} [DecidableEq α] (w : Array α)
    {k c fuel : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ w.size) (hc₁ : 1 ≤ c)
    (hc_le : c ≤ lpsCenter w.toList k) (hfuel : 2 * k ≤ c + fuel) :
    (advanceCenter (manacher w) k fuel c).1 = lpsCenter w.toList k := by
  induction fuel generalizing c with
  | zero =>
    have hle := lpsCenter_le w.toList hk₁ (by simp only [Array.length_toList]; exact hk₂)
    omega
  | succ fuel ih =>
    simp only [advanceCenter]
    have hget : (manacher w).getD c 0 = radius w.toList c := getD_manacher w c
    rw [hget]
    rcases eq_or_lt_of_le hc_le with rfl | hclt
    · have hsp := lpsCenter_spec w.toList hk₁ (by simp only [Array.length_toList]; exact hk₂)
      have hnot : ¬ (lpsCenter w.toList k < 2 * k - 1 ∧
          (lpsCenter w.toList k + 1) / 2 + radius w.toList (lpsCenter w.toList k) < k) := by
        omega
      simp only [hnot, ↓reduceIte]
    · have hle := lpsCenter_le w.toList hk₁ (by simp only [Array.length_toList]; exact hk₂)
      have hmin := lpsCenter_min w.toList hk₁ (by simp only [Array.length_toList]; exact hk₂)
        hc₁ hclt
      have hcond : c < 2 * k - 1 ∧ (c + 1) / 2 + radius w.toList c < k := ⟨by omega, hmin⟩
      simp only [hcond, and_self, ↓reduceIte]
      exact ih (by omega) (by omega) (by omega)

/-- Exact semantic formula for the differences produced by `encodeManacherDiffs (manacher w)`. -/
private def specDiffs {α : Type*} [DecidableEq α] (w : List α) : List ℕ :=
  if w.length = 0 then []
  else (List.range w.length).map (fun j ↦
    (if j + 1 < w.length then lpsCenter w (j + 2) else 2 * w.length + 1) - lpsCenter w (j + 1))

private theorem encodeManacherLoop_spec {α : Type*} [DecidableEq α] (w : Array α)
    (fuel k : ℕ) (acc : List ℕ) (steps : ℕ)
    (_hpos : 1 ≤ w.size) (hk₁ : 1 ≤ k) (hk₂ : k ≤ w.size) (hfuel : k + fuel = w.size + 1) :
    let res := encodeManacherLoop (manacher w) w.size fuel k (lpsCenter w.toList k) acc steps
    res.1 = acc.reverse ++
      (List.range fuel).map (fun t ↦
        (if k + t < w.size then lpsCenter w.toList (k + t + 1) else 2 * w.size + 1) -
          lpsCenter w.toList (k + t)) ∧
      res.2 ≤ steps + (2 * w.size + 1 - lpsCenter w.toList k) + fuel := by
  induction fuel generalizing k acc steps with
  | zero => omega
  | succ fuel ih =>
    simp only [encodeManacherLoop]
    by_cases hlt : k < w.size
    · simp only [hlt, ↓reduceIte]
      have hmono := lpsCenter_mono w.toList hk₁ (by simp only [Array.length_toList]; omega)
      have hsp_k := lpsCenter_spec w.toList hk₁ (by simp only [Array.length_toList]; omega)
      have hadv := advanceCenter_eq_lpsCenter w (k := k + 1) (c := lpsCenter w.toList k)
        (fuel := 2 * w.size + 1) (by omega) (by omega) hsp_k.1 hmono (by omega)
      have hadv_s :=
        advanceCenter_snd_eq (manacher w) (k + 1) (2 * w.size + 1) (lpsCenter w.toList k)
      rw [hadv] at hadv_s ⊢
      have hih := ih (k + 1) ((lpsCenter w.toList (k + 1) - lpsCenter w.toList k) :: acc)
        (steps + (advanceCenter (manacher w) (k + 1) (2 * w.size + 1)
          (lpsCenter w.toList k)).2 + 1) (by omega) (by omega) (by omega)
      have hle_next : lpsCenter w.toList (k + 1) ≤ 2 * w.size + 1 := by
        have := lpsCenter_le w.toList (k := k + 1) (by omega)
          (by simp only [Array.length_toList]; omega)
        omega
      refine ⟨?_, ?_⟩
      · rw [hih.1, List.reverse_cons, List.append_assoc, List.singleton_append,
          List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Nat.add_zero, hlt, ↓reduceIte]
        congr 2
        refine List.map_congr_left fun t _ ↦ ?_
        have h1 : k + 1 + t = k + (t + 1) := by omega
        simp only [Function.comp_apply, Nat.succ_eq_add_one, h1]
      · have := hih.2
        omega
    · have hfuel0 : fuel = 0 := by omega
      have hkeq : k = w.size := by omega
      subst hfuel0
      simp only [hlt, ↓reduceIte, List.reverse_cons]
      have hrange1 : List.range (0 + 1) = [0] := rfl
      simp only [hrange1, List.map_singleton, Nat.add_zero, hlt, ↓reduceIte]
      refine ⟨trivial, by omega⟩

private theorem encodeManacherDiffs_eq_spec {α : Type*} [DecidableEq α] (w : Array α) :
    encodeManacherDiffs (manacher w) = specDiffs w.toList := by
  simp only [encodeManacherDiffs, specDiffs, size_manacher, Array.length_toList]
  have hdiv : (2 * w.size + 1) / 2 = w.size := by omega
  rw [hdiv]
  by_cases h0 : w.size = 0
  · simp only [h0, ↓reduceIte]
  · simp only [h0, ↓reduceIte]
    have h1 : lpsCenter w.toList 1 = 1 := lpsCenter_one w.toList
      (by simp only [Array.length_toList]; omega)
    have hloop := encodeManacherLoop_spec w w.size 1 [] 0 (by omega) le_rfl (by omega) (by omega)
    rw [h1] at hloop
    rw [hloop.1, List.reverse_nil, List.nil_append]
    refine List.map_congr_left fun j _ ↦ ?_
    have h1j : 1 + j = j + 1 := by omega
    simp only [h1j]

/-- The compact difference array of a string of length `n` has length `n` and sum `2 * n`
(Space invariant in Lemma 3.4, `main.tex:342-345`). -/
theorem length_and_sum_encodeManacherDiffs {α : Type*} [DecidableEq α] (w : Array α) :
    (encodeManacherDiffs (manacher w)).length = w.size ∧
      (encodeManacherDiffs (manacher w)).sum = 2 * w.size := by
  rw [encodeManacherDiffs_eq_spec]
  simp only [specDiffs, Array.length_toList]
  by_cases h0 : w.size = 0
  · simp only [h0, ↓reduceIte, List.length_nil, List.sum_nil, Nat.mul_zero, and_self]
  · simp only [h0, ↓reduceIte, List.length_map, List.length_range, true_and]
    set f : ℕ → ℕ := fun j ↦ if j < w.size then lpsCenter w.toList (j + 1) else 2 * w.size + 1
    have hmono : ∀ j < w.size, f j ≤ f (j + 1) := by
      intro j hj
      simp only [f, hj, ↓reduceIte]
      split_ifs with hj1
      · exact lpsCenter_mono w.toList (by omega) (by simp only [Array.length_toList]; omega)
      · have := lpsCenter_le w.toList (k := j + 1) (by omega)
          (by simp only [Array.length_toList]; omega)
        omega
    have htele : ∀ m ≤ w.size,
        ((List.range m).map (fun j ↦ f (j + 1) - f j)).sum = f m - f 0 := by
      intro m hm
      induction m with
      | zero => simp only [List.range_zero, List.map_nil, List.sum_nil, Nat.sub_self]
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, ih (by omega)]
        have hstep := hmono m (by omega)
        have h0_le : f 0 ≤ f m := by
          clear ih hstep
          induction m with
          | zero => exact le_rfl
          | succ r ihr => exact (ihr (by omega)).trans (hmono r (by omega))
        omega
    have hsum := htele w.size le_rfl
    have heq_map : (List.range w.size).map (fun j ↦
        (if j + 1 < w.size then lpsCenter w.toList (j + 2) else 2 * w.size + 1) -
          lpsCenter w.toList (j + 1)) =
        (List.range w.size).map (fun j ↦ f (j + 1) - f j) := by
      refine List.map_congr_left fun j hj ↦ ?_
      have hjlt : j < w.size := List.mem_range.mp hj
      simp only [f, hjlt, ↓reduceIte]
    rw [heq_map, hsum]
    have hf0 : f 0 = 1 := by
      simp only [f, show 0 < w.size by omega, ↓reduceIte]
      exact lpsCenter_one w.toList (by simp only [Array.length_toList]; omega)
    have hfn : f w.size = 2 * w.size + 1 := by simp only [f, Nat.lt_irrefl, ↓reduceIte]
    rw [hf0, hfn]
    omega

/-- Linear time bound for encoding the Manacher array (`≤ 3 * n + 1` steps, Lemma 3.4). -/
theorem encodeManacherSteps_le {α : Type*} [DecidableEq α] (w : Array α) :
    encodeManacherSteps (manacher w) ≤ 3 * w.size + 1 := by
  simp only [encodeManacherSteps, size_manacher]
  have hdiv : (2 * w.size + 1) / 2 = w.size := by omega
  rw [hdiv]
  by_cases h0 : w.size = 0
  · simp only [h0, ↓reduceIte]; omega
  · simp only [h0, ↓reduceIte]
    have h1 : lpsCenter w.toList 1 = 1 := lpsCenter_one w.toList
      (by simp only [Array.length_toList]; omega)
    have hloop := encodeManacherLoop_spec w w.size 1 [] 0 (by omega) le_rfl (by omega) (by omega)
    rw [h1] at hloop
    have := hloop.2
    omega

private theorem decodeMirrorFill_spec {α : Type*} [DecidableEq α] (w : List α)
    (c k rem x : ℕ) (A : Array ℕ)
    (hsize : A.size = x) (hcx : c < x) (hxc : x + rem ≤ 2 * w.length + 1)
    (hk_le : k ≤ w.length) (hR : k = (c + 1) / 2 + radius w c)
    (hrad : ∀ i (hi : i < A.size), A[i] = radius w i)
    (hbound : ∀ y, x ≤ y → y < x + rem → (y + 1) / 2 + radius w y ≤ k) :
    (decodeMirrorFill c k rem x A).size = x + rem ∧
      ∀ i (hi : i < (decodeMirrorFill c k rem x A).size),
        (decodeMirrorFill c k rem x A)[i] = radius w i := by
  induction rem generalizing x A with
  | zero =>
    simp only [decodeMirrorFill, Nat.add_zero]
    exact ⟨hsize, hrad⟩
  | succ rem ih =>
    simp only [decodeMirrorFill]
    have hx_bound : (x + 1) / 2 + radius w x ≤ k := hbound x le_rfl (by omega)
    have hmirror := min_radius_mirror (w := w) (C := c) (c := x) (R := k) (by omega) hR hk_le
    have hrad_x : radius w x = min (radius w (2 * c - x)) (k - (x + 1) / 2) := by omega
    have h2cx_lt : 2 * c - x < A.size := by omega
    set v := min (A.getD (2 * c - x) 0) (k - (x + 1) / 2)
    have hget : A.getD (2 * c - x) 0 = radius w (2 * c - x) := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h2cx_lt, Option.getD_some,
        hrad (2 * c - x) h2cx_lt]
    have hval : v = radius w x := by
      simp only [v, hget, hrad_x]
    have hpush_rad : ∀ i (hi : i < (A.push v).size), (A.push v)[i] = radius w i := by
      intro i hi
      rw [Array.getElem_push]
      split_ifs with hilt
      · exact hrad i hilt
      · simp only [Array.size_push] at hi
        rw [show i = x by omega, hval]
    have hih := ih (x + 1) (A.push v)
      (by simp only [Array.size_push, hsize]) (by omega) (by omega) hpush_rad
      (fun y hy₁ hy₂ ↦ hbound y (by omega) (by omega))
    simpa only [show x + 1 + rem = x + (rem + 1) by omega] using hih

private theorem decodeManacherLoop_cons_zero (k c : ℕ) (ds : List ℕ) (A : Array ℕ) (steps : ℕ) :
    decodeManacherLoop k c (0 :: ds) A steps = decodeManacherLoop (k + 1) c ds A (steps + 1) := by
  simp only [decodeManacherLoop, ↓reduceIte]

private theorem decodeManacherLoop_cons_ne_zero (k c d : ℕ) (hd : d ≠ 0) (ds : List ℕ)
    (A : Array ℕ) (steps : ℕ) :
    decodeManacherLoop k c (d :: ds) A steps =
      decodeManacherLoop (k + 1) (c + d) ds
        (decodeMirrorFill c k (d - 1) (c + 1) (A.push (k - (c + 1) / 2))) (steps + d + 1) := by
  simp only [decodeManacherLoop, hd, ↓reduceIte]

private theorem decodeManacherLoop_spec {α : Type*} [DecidableEq α] (w : List α)
    (m k : ℕ) (A : Array ℕ) (steps : ℕ)
    (_hw : 1 ≤ w.length) (hk₁ : 1 ≤ k) (hk₂ : k ≤ w.length) (hkm : k + m = w.length + 1)
    (hsize : A.size = lpsCenter w k)
    (hrad : ∀ i (hi : i < A.size), A[i] = radius w i) :
    let ds := (List.range m).map (fun t ↦
      (if k + t < w.length then lpsCenter w (k + t + 1) else 2 * w.length + 1) -
        lpsCenter w (k + t))
    let res := decodeManacherLoop k (lpsCenter w k) ds A steps
    res.1.size = 2 * w.length + 1 ∧
      (∀ i (hi : i < res.1.size), res.1[i] = radius w i) ∧
      res.2 = steps + (2 * w.length + 1 - lpsCenter w k) + m := by
  induction m generalizing k A steps with
  | zero => omega
  | succ m ih =>
    dsimp only
    set c := lpsCenter w k with hc_def
    set c_next := if k < w.length then lpsCenter w (k + 1) else 2 * w.length + 1 with hcnext_def
    set d := c_next - c with hd_def
    have hc_le_next : c ≤ c_next := by
      rw [hc_def, hcnext_def]
      split_ifs with hlt
      · exact lpsCenter_mono w hk₁ (by omega)
      · have := lpsCenter_le w hk₁ (by omega)
        omega
    have hnext_le : c_next ≤ 2 * w.length + 1 := by
      rw [hcnext_def]
      split_ifs with hlt
      · have := lpsCenter_le w (k := k + 1) (by omega) (by omega)
        omega
      · exact le_rfl
    set tail := (List.range m).map (fun t ↦
      (if k + 1 + t < w.length then lpsCenter w (k + 1 + t + 1) else 2 * w.length + 1) -
        lpsCenter w (k + 1 + t))
    have hds_eq :
        (List.range (m + 1)).map (fun t ↦
          (if k + t < w.length then lpsCenter w (k + t + 1) else 2 * w.length + 1) -
            lpsCenter w (k + t)) = d :: tail := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.add_zero]
      congr 1
      refine List.map_congr_left fun t _ ↦ ?_
      have h1 : k + (t + 1) = k + 1 + t := by omega
      simp only [Function.comp_apply, Nat.succ_eq_add_one, h1]
    have hgoal_eq :
        decodeManacherLoop k (lpsCenter w k)
          ((List.range (m + 1)).map (fun t ↦
            (if k + t < w.length then lpsCenter w (k + t + 1) else 2 * w.length + 1) -
              lpsCenter w (k + t))) A steps =
        decodeManacherLoop k c (d :: tail) A steps := by
      rw [hds_eq]
    suffices h :
        (decodeManacherLoop k c (d :: tail) A steps).1.size = 2 * w.length + 1 ∧
          (∀ i (hi : i < (decodeManacherLoop k c (d :: tail) A steps).1.size),
            (decodeManacherLoop k c (d :: tail) A steps).1[i] = radius w i) ∧
          (decodeManacherLoop k c (d :: tail) A steps).2 =
            steps + (2 * w.length + 1 - c) + (m + 1) by
      refine ⟨by rw [hgoal_eq]; exact h.1, fun i hi ↦ ?_, by rw [hgoal_eq]; exact h.2.2⟩
      have hi' : i < (decodeManacherLoop k c (d :: tail) A steps).1.size := by
        rwa [← hgoal_eq]
      have helem :
          (decodeManacherLoop k (lpsCenter w k)
            ((List.range (m + 1)).map (fun t ↦
              (if k + t < w.length then lpsCenter w (k + t + 1) else 2 * w.length + 1) -
                lpsCenter w (k + t))) A steps).1[i]'hi =
          (decodeManacherLoop k c (d :: tail) A steps).1[i]'hi' := by
        congr 1; exact congrArg Prod.fst hgoal_eq
      exact helem.trans (h.2.1 i hi')
    by_cases hd0 : d = 0
    · have hstep_eq : decodeManacherLoop k c (d :: tail) A steps =
          decodeManacherLoop (k + 1) c tail A (steps + 1) := by
        rw [hd0, decodeManacherLoop_cons_zero]
      have hc_eq : c = c_next := by omega
      have hlt : k < w.length := by
        by_contra hge
        simp only [hcnext_def, hge, ↓reduceIte] at hc_eq
        have := lpsCenter_le w hk₁ (by omega)
        omega
      have hc_next_eq : lpsCenter w (k + 1) = c := by
        simp only [hcnext_def, hlt, ↓reduceIte] at hc_eq
        exact hc_eq.symm
      have hih := ih (k + 1) A (steps + 1) (by omega) (by omega) (by omega)
        (by rw [hc_next_eq]; exact hsize) hrad
      rw [hc_next_eq] at hih
      refine ⟨by rw [hstep_eq]; exact hih.1,
        fun i hi ↦ by
          have hi' : i < (decodeManacherLoop (k + 1) c tail A (steps + 1)).1.size := by
            rwa [← hstep_eq]
          have helem : (decodeManacherLoop k c (d :: tail) A steps).1[i]'hi =
              (decodeManacherLoop (k + 1) c tail A (steps + 1)).1[i]'hi' := by
            congr 1; exact congrArg Prod.fst hstep_eq
          exact helem.trans (hih.2.1 i hi'),
        by rw [hstep_eq, hih.2.2]; omega⟩
    · have hsp_c : 1 ≤ c ∧ k ≤ (c + 1) / 2 + radius w c := lpsCenter_spec w hk₁ (by omega)
      have hc_rad : (c + 1) / 2 + radius w c = k := by
        apply le_antisymm
        · by_cases hlt : k < w.length
          · have hclt : c < lpsCenter w (k + 1) := by
              simp only [hcnext_def, hlt, ↓reduceIte] at hd_def hc_le_next
              omega
            have hmin := lpsCenter_min w (k := k + 1) (by omega) (by omega) hsp_c.1 hclt
            omega
          · have hkeq : k = w.length := by omega
            rw [hkeq]
            exact add_radius_le_length w (by have := lpsCenter_le w hk₁ (by omega); omega)
        · exact hsp_c.2
      have hA1_rad : ∀ i (hi : i < (A.push (k - (c + 1) / 2)).size),
          (A.push (k - (c + 1) / 2))[i] = radius w i := by
        intro i hi
        rw [Array.getElem_push]
        split_ifs with hilt
        · exact hrad i hilt
        · simp only [Array.size_push] at hi
          rw [show i = c by omega]
          omega
      have hbound : ∀ y, c + 1 ≤ y → y < c + 1 + (d - 1) → (y + 1) / 2 + radius w y ≤ k := by
        intro y hy₁ hy₂
        have hy_lt : y < c_next := by omega
        by_cases hlt : k < w.length
        · simp only [hcnext_def, hlt, ↓reduceIte] at hy_lt
          have hmin := lpsCenter_min w (k := k + 1) (by omega) (by omega) (by omega) hy_lt
          omega
        · have hkeq : k = w.length := by omega
          rw [hkeq]
          exact add_radius_le_length w (by omega)
      have hfill := decodeMirrorFill_spec w c k (d - 1) (c + 1) (A.push (k - (c + 1) / 2))
        (by simp only [Array.size_push, hsize]) (by omega) (by omega) (by omega) hc_rad.symm
        hA1_rad hbound
      set A₂ := decodeMirrorFill c k (d - 1) (c + 1) (A.push (k - (c + 1) / 2))
      have hA₂_size : A₂.size = c_next := by have := hfill.1; omega
      have hcd : c + d = c_next := by omega
      have hstep_eq : decodeManacherLoop k c (d :: tail) A steps =
          decodeManacherLoop (k + 1) c_next tail A₂ (steps + d + 1) := by
        rw [decodeManacherLoop_cons_ne_zero k c d hd0, hcd]
      by_cases hlt : k < w.length
      · have hc_next_eq : c_next = lpsCenter w (k + 1) := by simp only [hcnext_def, hlt, ↓reduceIte]
        have hstep_eq' : decodeManacherLoop k c (d :: tail) A steps =
            decodeManacherLoop (k + 1) (lpsCenter w (k + 1)) tail A₂ (steps + d + 1) := by
          rw [hstep_eq, hc_next_eq]
        have hih := ih (k + 1) A₂ (steps + d + 1) (by omega) (by omega) (by omega)
          (hc_next_eq ▸ hA₂_size) hfill.2
        refine ⟨by rw [hstep_eq']; exact hih.1,
          fun i hi ↦ by
            have hi' : i < (decodeManacherLoop (k + 1) (lpsCenter w (k + 1)) tail A₂
                (steps + d + 1)).1.size := by rwa [← hstep_eq']
            have helem : (decodeManacherLoop k c (d :: tail) A steps).1[i]'hi =
                (decodeManacherLoop (k + 1) (lpsCenter w (k + 1)) tail A₂
                  (steps + d + 1)).1[i]'hi' := by
              congr 1; exact congrArg Prod.fst hstep_eq'
            exact helem.trans (hih.2.1 i hi'),
          by rw [hstep_eq', hih.2.2, ← hc_next_eq]; omega⟩
      · have hm0 : m = 0 := by omega
        have hc_end : c_next = 2 * w.length + 1 := by simp only [hcnext_def, hlt, ↓reduceIte]
        have htail_nil : tail = [] := by simp only [tail, hm0, List.range_zero, List.map_nil]
        have hstep_eq' : decodeManacherLoop k c (d :: tail) A steps = (A₂, steps + d + 1) := by
          rw [hstep_eq, htail_nil, decodeManacherLoop]
        refine ⟨by rw [hstep_eq']; exact hc_end ▸ hA₂_size,
          fun i hi ↦ by
            have hi' : i < A₂.size := by rwa [hstep_eq'] at hi
            have helem : (decodeManacherLoop k c (d :: tail) A steps).1[i]'hi = A₂[i]'hi' := by
              congr 1; exact congrArg Prod.fst hstep_eq'
            exact helem.trans (hfill.2 i hi'),
          by rw [hstep_eq']; omega⟩

/-- **Correctness of Algorithm 1** (`alg:man-dec`, `main.tex:320-340`):
decoding the compact difference sequence recovers the exact Manacher array `manacher w`. -/
theorem decodeManacherDiffs_encodeManacherDiffs {α : Type*} [DecidableEq α] (w : Array α) :
    decodeManacherDiffs (encodeManacherDiffs (manacher w)) = manacher w := by
  rw [encodeManacherDiffs_eq_spec]
  simp only [decodeManacherDiffs, specDiffs, Array.length_toList]
  by_cases h0 : w.size = 0
  · simp only [h0, ↓reduceIte, decodeManacherLoop]
    rw [manacher_eq]
    apply Array.ext
    · simp only [Array.size_ofFn, h0]; decide
    · intro i hi₁ _
      have hi0 : i = 0 := by simp only [List.size_toArray, List.length_singleton] at hi₁; omega
      subst hi0
      simp only [Array.getElem_ofFn, List.getElem_toArray, List.getElem_singleton]
      exact (Nat.eq_zero_of_le_zero (radius_le_half w.toList 0)).symm
  · simp only [h0, ↓reduceIte]
    have hw : 1 ≤ w.toList.length := by simp only [Array.length_toList]; omega
    have h1 : lpsCenter w.toList 1 = 1 := lpsCenter_one w.toList hw
    have hinit_rad : ∀ i (hi : i < (#[0] : Array ℕ).size),
        (#[0] : Array ℕ)[i] = radius w.toList i := by
      intro i hi
      have hi0 : i = 0 := by simp only [List.size_toArray, List.length_singleton] at hi; omega
      subst hi0
      exact (Nat.eq_zero_of_le_zero (radius_le_half w.toList 0)).symm
    have hloop := decodeManacherLoop_spec w.toList w.size 1 #[0] 0 hw le_rfl hw
      (by simp only [Array.length_toList]; omega) (by rw [h1]; rfl) hinit_rad
    rw [h1] at hloop
    have heq_ds :
        (List.range w.size).map (fun j ↦
          (if j + 1 < w.size then lpsCenter w.toList (j + 2) else 2 * w.size + 1) -
            lpsCenter w.toList (j + 1)) =
        (List.range w.size).map (fun t ↦
          (if 1 + t < w.toList.length then lpsCenter w.toList (1 + t + 1)
            else 2 * w.toList.length + 1) - lpsCenter w.toList (1 + t)) := by
      refine List.map_congr_left fun j _ ↦ ?_
      have h1j : 1 + j = j + 1 := by omega
      simp only [Array.length_toList, h1j]
    rw [heq_ds]
    apply Array.ext
    · rw [hloop.1, size_manacher, Array.length_toList]
    · intro i hi₁ hi₂
      rw [hloop.2.1 i hi₁, getElem_manacher w hi₂]

/-- Linear time bound for Algorithm 1 (`decodeManacherSteps ≤ 3 * n`, Lemma 3.4,
`main.tex:349-352`). -/
theorem decodeManacherSteps_le {α : Type*} [DecidableEq α] (w : Array α) :
    decodeManacherSteps (encodeManacherDiffs (manacher w)) ≤ 3 * w.size := by
  rw [encodeManacherDiffs_eq_spec]
  simp only [decodeManacherSteps, specDiffs, Array.length_toList]
  by_cases h0 : w.size = 0
  · simp only [h0, ↓reduceIte, decodeManacherLoop, Nat.mul_zero, le_refl]
  · simp only [h0, ↓reduceIte]
    have hw : 1 ≤ w.toList.length := by simp only [Array.length_toList]; omega
    have h1 : lpsCenter w.toList 1 = 1 := lpsCenter_one w.toList hw
    have hinit_rad : ∀ i (hi : i < (#[0] : Array ℕ).size),
        (#[0] : Array ℕ)[i] = radius w.toList i := by
      intro i hi
      have hi0 : i = 0 := by simp only [List.size_toArray, List.length_singleton] at hi; omega
      subst hi0
      exact (Nat.eq_zero_of_le_zero (radius_le_half w.toList 0)).symm
    have hloop := decodeManacherLoop_spec w.toList w.size 1 #[0] 0 hw le_rfl hw
      (by simp only [Array.length_toList]; omega) (by rw [h1]; rfl) hinit_rad
    rw [h1] at hloop
    have heq_ds :
        (List.range w.size).map (fun j ↦
          (if j + 1 < w.size then lpsCenter w.toList (j + 2) else 2 * w.size + 1) -
            lpsCenter w.toList (j + 1)) =
        (List.range w.size).map (fun t ↦
          (if 1 + t < w.toList.length then lpsCenter w.toList (1 + t + 1)
            else 2 * w.toList.length + 1) - lpsCenter w.toList (1 + t)) := by
      refine List.map_congr_left fun j _ ↦ ?_
      have h1j : 1 + j = j + 1 := by omega
      simp only [Array.length_toList, h1j]
    rw [heq_ds, hloop.2.2, Array.length_toList]
    omega

/-! ## Prefix-free Elias-gamma bitstring encoding (`O(n)` bits, `≤ 5 * n`) -/

/-- Encode a list of nonnegative integers by concatenating `Cslib.BitString.eliasGamma (d + 1)`. -/
def encodeGammaList (ds : List ℕ) : List Bool :=
  ds.flatMap (fun d ↦ eliasGamma (d + 1))

private def decodeGammaListFuel : ℕ → List Bool → List ℕ
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, b :: bs =>
    let bits := b :: bs
    let k := (bits.takeWhile (fun x ↦ !x)).length
    let code := bits.take (2 * k + 1)
    let rest := bits.drop (2 * k + 1)
    (decodeEliasGamma code - 1) :: decodeGammaListFuel fuel rest

/-- Decode a concatenated Elias-gamma bitstring back into the list of nonnegative integers. -/
def decodeGammaList (bits : List Bool) : List ℕ :=
  decodeGammaListFuel bits.length bits

private theorem takeWhile_not_replicate_false_cons_true (k : ℕ) (t : List Bool) :
    List.takeWhile (fun x ↦ !x) (List.replicate k false ++ true :: t) = List.replicate k false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, List.takeWhile_cons, Bool.not_false,
      ↓reduceIte, ih]

private theorem takeWhile_not_eliasGamma_append (m : ℕ) (rest : List Bool) :
    ((eliasGamma m ++ rest).takeWhile (fun x ↦ !x)).length = Nat.log 2 m := by
  simp only [eliasGamma, List.append_assoc, List.cons_append,
    takeWhile_not_replicate_false_cons_true, List.length_replicate]

/-- Exact round-trip for `decodeGammaList (encodeGammaList ds) = ds`. -/
theorem decodeGammaList_encodeGammaList (ds : List ℕ) :
    decodeGammaList (encodeGammaList ds) = ds := by
  have haux : ∀ (l : List ℕ) (fuel : ℕ), (encodeGammaList l).length ≤ fuel →
      decodeGammaListFuel fuel (encodeGammaList l) = l := by
    intro l
    induction l with
    | nil =>
      intro fuel _
      cases fuel <;> rfl
    | cons d ds ih =>
      intro fuel hfuel
      simp only [encodeGammaList, List.flatMap_cons] at hfuel ⊢
      have hlen_g : (eliasGamma (d + 1)).length = 2 * Nat.log 2 (d + 1) + 1 :=
        length_eliasGamma (d + 1)
      have hlen_app :
          (eliasGamma (d + 1) ++ ds.flatMap (fun d ↦ eliasGamma (d + 1))).length =
            2 * Nat.log 2 (d + 1) + 1 + (ds.flatMap (fun d ↦ eliasGamma (d + 1))).length := by
        rw [List.length_append, hlen_g]
      have hfuel_pos : fuel ≠ 0 := by omega
      obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hfuel_pos
      cases hcons : eliasGamma (d + 1) ++ ds.flatMap (fun d ↦ eliasGamma (d + 1)) with
      | nil => exact (eliasGamma_ne_nil (d + 1) (List.append_eq_nil_iff.mp hcons).1).elim
      | cons b bs =>
        simp only [decodeGammaListFuel, ← hcons]
        rw [takeWhile_not_eliasGamma_append (d + 1)]
        rw [← hlen_g, List.take_left, List.drop_left,
          decodeEliasGamma_eliasGamma (by omega : 1 ≤ d + 1), Nat.add_sub_cancel]
        congr 1
        exact ih f (by simpa only [encodeGammaList] using
          (show (ds.flatMap (fun d ↦ eliasGamma (d + 1))).length ≤ f by omega))
  exact haux ds (encodeGammaList ds).length le_rfl

private theorem nat_log_two_succ_le (d : ℕ) : Nat.log 2 (d + 1) ≤ d := by
  have hlt : d + 1 < 2 ^ (d + 1) := by
    induction d with
    | zero => decide
    | succ m ih => rw [Nat.pow_succ]; omega
  exact Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow Nat.one_lt_two (by omega)).mpr hlt)

theorem length_encodeGammaList_le (ds : List ℕ) :
    (encodeGammaList ds).length ≤ 2 * ds.sum + ds.length := by
  induction ds with
  | nil => simp only [encodeGammaList, List.flatMap_nil, List.length_nil, List.sum_nil,
      Nat.mul_zero, Nat.add_zero, le_refl]
  | cons d ds ih =>
    simp only [encodeGammaList, List.flatMap_cons, List.length_append, length_eliasGamma,
      List.sum_cons, List.length_cons] at ih ⊢
    have hlog := nat_log_two_succ_le d
    omega

/-- **Compact bitstring encoding** of a Manacher array via Elias-gamma coding of the difference
sequence (Lemma 3.4, `l:compact-man`, `main.tex:286-352`). -/
def encodeManacherBits (rad : Array ℕ) : List Bool :=
  encodeGammaList (encodeManacherDiffs rad)

/-- **Compact bitstring decoder** recovering the Manacher array from `encodeManacherBits`. -/
def decodeManacherBits (bits : List Bool) : Array ℕ :=
  decodeManacherDiffs (decodeGammaList bits)

/-- **Lemma 3.4 (Correctness)**: `decodeManacherBits` losslessly recovers the exact Manacher array
`manacher w` for every string `w`. -/
theorem decodeManacherBits_encodeManacherBits {α : Type*} [DecidableEq α] (w : Array α) :
    decodeManacherBits (encodeManacherBits (manacher w)) = manacher w := by
  simp only [decodeManacherBits, encodeManacherBits, decodeGammaList_encodeGammaList,
    decodeManacherDiffs_encodeManacherDiffs]

/-- **Lemma 3.4 (Linear bit space)**: `encodeManacherBits (manacher w)` uses at most `5 * w.size`
bits (`O(n)` bits). -/
theorem length_encodeManacherBits_le {α : Type*} [DecidableEq α] (w : Array α) :
    (encodeManacherBits (manacher w)).length ≤ 5 * w.size := by
  have ⟨hlen, hsum⟩ := length_and_sum_encodeManacherDiffs w
  have hle := length_encodeGammaList_le (encodeManacherDiffs (manacher w))
  simp only [encodeManacherBits]
  omega

/-- Number of bit-emission steps performed by `encodeGammaList ds`. -/
def encodeGammaListSteps : List ℕ → ℕ
  | [] => 0
  | d :: ds => (eliasGamma (d + 1)).length + encodeGammaListSteps ds

private theorem encodeGammaListSteps_eq_length (ds : List ℕ) :
    encodeGammaListSteps ds = (encodeGammaList ds).length := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [encodeGammaListSteps, encodeGammaList, List.flatMap_cons, List.length_append, ih]

private def decodeGammaListStepsFuel : ℕ → List Bool → ℕ
  | 0, _ => 0
  | _ + 1, [] => 0
  | fuel + 1, b :: bs =>
    let bits := b :: bs
    let k := (bits.takeWhile (fun x ↦ !x)).length
    (2 * k + 1) + decodeGammaListStepsFuel fuel (bits.drop (2 * k + 1))

/-- Number of bit-inspection steps performed by `decodeGammaList bits`. -/
def decodeGammaListSteps (bits : List Bool) : ℕ :=
  decodeGammaListStepsFuel bits.length bits

theorem decodeGammaListSteps_encodeGammaList (ds : List ℕ) :
    decodeGammaListSteps (encodeGammaList ds) = (encodeGammaList ds).length := by
  have haux : ∀ (l : List ℕ) (fuel : ℕ), (encodeGammaList l).length ≤ fuel →
      decodeGammaListStepsFuel fuel (encodeGammaList l) = (encodeGammaList l).length := by
    intro l
    induction l with
    | nil =>
      intro fuel _
      cases fuel <;> rfl
    | cons d ds ih =>
      intro fuel hfuel
      simp only [encodeGammaList, List.flatMap_cons] at hfuel ⊢
      have hlen_g : (eliasGamma (d + 1)).length = 2 * Nat.log 2 (d + 1) + 1 :=
        length_eliasGamma (d + 1)
      have hlen_app :
          (eliasGamma (d + 1) ++ ds.flatMap (fun d ↦ eliasGamma (d + 1))).length =
            2 * Nat.log 2 (d + 1) + 1 + (ds.flatMap (fun d ↦ eliasGamma (d + 1))).length := by
        rw [List.length_append, hlen_g]
      have hfuel_pos : fuel ≠ 0 := by omega
      obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hfuel_pos
      cases hcons : eliasGamma (d + 1) ++ ds.flatMap (fun d ↦ eliasGamma (d + 1)) with
      | nil => exact (eliasGamma_ne_nil (d + 1) (List.append_eq_nil_iff.mp hcons).1).elim
      | cons b bs =>
        simp only [decodeGammaListStepsFuel, ← hcons]
        rw [takeWhile_not_eliasGamma_append (d + 1), ← hlen_g, List.drop_left, List.length_append]
        congr 1
        exact ih f (by simpa only [encodeGammaList] using
          (show (ds.flatMap (fun d ↦ eliasGamma (d + 1))).length ≤ f by omega))
  exact haux ds (encodeGammaList ds).length le_rfl

/-- Total encoding steps for `encodeManacherBits` (diff computation + Elias-gamma bit-packing). -/
def encodeManacherBitsSteps (rad : Array ℕ) : ℕ :=
  encodeManacherSteps rad + encodeGammaListSteps (encodeManacherDiffs rad)

/-- Total decoding steps for `decodeManacherBits` (Elias-gamma bit-unpacking + Algorithm 1). -/
def decodeManacherBitsSteps (bits : List Bool) : ℕ :=
  decodeGammaListSteps bits + decodeManacherSteps (decodeGammaList bits)

/-- **Lemma 3.4 (End-to-end linear encoding time)**: computing `encodeManacherBits (manacher w)`
takes at most `8 * w.size + 1` steps (`O(n)`), including Elias-gamma bit-packing. -/
theorem encodeManacherBitsSteps_le {α : Type*} [DecidableEq α] (w : Array α) :
    encodeManacherBitsSteps (manacher w) ≤ 8 * w.size + 1 := by
  simp only [encodeManacherBitsSteps, encodeGammaListSteps_eq_length]
  have h1 := encodeManacherSteps_le w
  have h2 := length_encodeManacherBits_le w
  simp only [encodeManacherBits] at h2
  omega

/-- **Lemma 3.4 (End-to-end linear decoding time)**: decoding `encodeManacherBits (manacher w)`
takes at most `8 * w.size` steps (`O(n)`), including Elias-gamma bit-unpacking. -/
theorem decodeManacherBitsSteps_le {α : Type*} [DecidableEq α] (w : Array α) :
    decodeManacherBitsSteps (encodeManacherBits (manacher w)) ≤ 8 * w.size := by
  simp only [decodeManacherBitsSteps, encodeManacherBits, decodeGammaListSteps_encodeGammaList,
    decodeGammaList_encodeGammaList]
  have h1 := length_encodeManacherBits_le w
  have h2 := decodeManacherSteps_le w
  simp only [encodeManacherBits] at h1
  omega

end Papers.arxiv_2410_09984
