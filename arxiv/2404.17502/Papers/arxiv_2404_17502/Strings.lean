module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Bathie, Panagiotis
   Charalampopoulos, Tatiana Starikovskaya, "Internal Pattern Matching in Small Space and
   Applications", arXiv:2404.17502, https://arxiv.org/abs/2404.17502, DOI:
   https://doi.org/10.4230/LIPIcs.CPM.2024.26. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.KMP.Search
public import CslibFrontier.Foundations.Data.List.CommonPrefix
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.List.Rotate
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core String Combinatorics, Periodicity, Fine–Wilf, and Occurrences

Core definitions and combinatorial foundations from Section 2 (`Preliminaries`, lines 216–259)
of Gabriel Bathie, Panagiotis Charalampopoulos, and Tatiana Starikovskaya, *Internal Pattern
Matching in Small Space and Applications* (`arXiv:2404.17502`, CPM 2024).

Indexing convention: strings are represented as `List α` with 0-indexed half-open fragments
`slice T l r := (T.drop l).take (r - l)` for `0 ≤ l ≤ r ≤ T.length`, corresponding 1-to-1 to
the paper's 1-indexed closed fragments `T[l + 1 .. r]`.

## Main definitions

* `slice`: half-open substring `T[l .. r)`.
* `OccursAt`: exact occurrence of pattern `P` at position `i` of `T`.
* `IsPeriod`, `minPeriod`, `IsPeriodic`: periods, minimum period `per(T)`, and periodicity.
* `ArithProg`: finite arithmetic progression `start, start + step, ..., start + (count - 1) * step`.
* `lce`, `lceRev`, `lcpTwo`, `lcsufTwo`: longest common extension (prefix and suffix).
* `lcsLen`: length of the longest common contiguous substring of `S` and `T`.
* `IsRotationOcc`: occurrence of a cyclic rotation of `P` in `T`.

## Main results

* `fine_wilf`: Fine–Wilf periodicity lemma.
* `fine_wilf_overlap`: gluing periods across overlapping fragments.
* `occurrences_arithProg_of_lt_two_mul`: when `|T| < 2 |P|`, occurrences form one arithmetic
  progression (with difference `minPeriod P` whenever there are at least 3 occurrences).
* `occurrences_arithProg_cover`: Fact 2.1, occurrences of `P` in `T`
  form `O(|T| / |P|)` arithmetic progressions with difference `minPeriod P`.
-/

public section

namespace Papers.arxiv_2404_17502

open Cslib.Algorithms.Lean.KMP

universe u

section Slice

variable {α : Type u}

/-- Half-open fragment `T[l .. r)` of a string `T`, corresponding to the 1-indexed closed
fragment `T[l + 1 .. r]`. Empty when `r ≤ l` or `T.length ≤ l`. -/
@[expose] def slice (T : List α) (l r : ℕ) : List α :=
  (T.drop l).take (r - l)

@[simp]
theorem slice_self (T : List α) (l : ℕ) : slice T l l = [] := by
  simp [slice]

theorem slice_eq_nil_of_le (T : List α) {l r : ℕ} (h : r ≤ l) : slice T l r = [] := by
  have : r - l = 0 := Nat.sub_eq_zero_of_le h
  simp [slice, this]

@[simp]
theorem slice_zero (T : List α) (r : ℕ) : slice T 0 r = T.take r := by
  simp [slice]

theorem slice_zero_length (T : List α) : slice T 0 T.length = T := by
  simp [slice]

theorem slice_length (T : List α) {l r : ℕ} (hr : r ≤ T.length) :
    (slice T l r).length = r - l := by
  simp only [slice, List.length_take, List.length_drop]
  omega

theorem slice_length_le (T : List α) (l r : ℕ) : (slice T l r).length ≤ r - l := by
  simp only [slice, List.length_take, List.length_drop]
  omega

theorem slice_getElem? (T : List α) (l r k : ℕ) :
    (slice T l r)[k]? = if k < r - l then T[l + k]? else none := by
  simp only [slice, List.getElem?_take, List.getElem?_drop]

theorem slice_getElem (T : List α) {l r k : ℕ} (hk : k < (slice T l r).length) :
    (slice T l r)[k] = T[l + k]'(by
      simp only [slice, List.length_take, List.length_drop] at hk; omega) := by
  simp only [slice, List.getElem_take, List.getElem_drop]

theorem slice_eq_of_getElem? {T₁ T₂ : List α} {l₁ r₁ l₂ r₂ : ℕ}
    (hlen : r₁ - l₁ = r₂ - l₂)
    (h : ∀ k < r₁ - l₁, T₁[l₁ + k]? = T₂[l₂ + k]?) :
    slice T₁ l₁ r₁ = slice T₂ l₂ r₂ := by
  apply List.ext_getElem?
  intro k
  rw [slice_getElem?, slice_getElem?, ← hlen]
  split_ifs with hk
  · exact h k hk
  · rfl

theorem slice_append_slice (T : List α) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    slice T a b ++ slice T b c = slice T a c := by
  apply List.ext_getElem?
  intro k
  by_cases hlen : b ≤ T.length
  · rw [List.getElem?_append, slice_length T hlen]
    by_cases hk : k < b - a
    · rw [ite_eq_left hk, slice_getElem?, slice_getElem?, ite_eq_left hk,
        ite_eq_left (by omega)]
    · rw [ite_eq_right hk, slice_getElem?, slice_getElem?]
      by_cases hk2 : k < c - a
      · rw [ite_eq_left (by omega), ite_eq_left hk2]
        congr 1; omega
      · rw [ite_eq_right (by omega), ite_eq_right hk2]
  · have hdrop : T.drop b = [] := List.drop_eq_nil_of_le (by omega)
    simp only [slice, hdrop, List.take_nil, List.append_nil]
    have h1 : (T.drop a).length ≤ b - a := by simp only [List.length_drop]; omega
    have h2 : (T.drop a).length ≤ c - a := by simp only [List.length_drop]; omega
    rw [List.take_of_length_le h1, List.take_of_length_le h2]

theorem slice_isInfix (T : List α) (l r : ℕ) : slice T l r <:+: T := by
  have h1 : slice T l r <+: T.drop l := List.take_prefix _ _
  have h2 : T.drop l <:+ T := List.drop_suffix l T
  exact h1.isInfix.trans h2.isInfix

theorem slice_slice (T : List α) {l r a b : ℕ} (hb : l + b ≤ r) :
    slice (slice T l r) a b = slice T (l + a) (l + b) := by
  apply List.ext_getElem?
  intro k
  conv_lhs => rw [slice_getElem?]
  conv_rhs => rw [slice_getElem?]
  by_cases hk : k < b - a
  · rw [ite_eq_left hk, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)]
    simp only [Nat.add_assoc]
  · rw [ite_eq_right hk, ite_eq_right (by omega)]

theorem slice_eq_drop (T : List α) (l : ℕ) : slice T l T.length = T.drop l := by
  simp only [slice]
  exact List.take_of_length_le (by simp)

theorem slice_take_eq (T : List α) {l r k : ℕ} (hk : l + k ≤ r) :
    (slice T l r).take k = slice T l (l + k) := by
  simp only [slice, List.take_take]
  congr 1
  omega

theorem slice_drop_eq (T : List α) (l r k : ℕ) :
    (slice T l r).drop k = slice T (l + k) r := by
  simp only [slice, List.drop_take, List.drop_drop]
  congr 1
  omega

theorem slice_zero_eq_take (T : List α) (r : ℕ) : slice T 0 r = T.take r := by
  simp only [slice, Nat.sub_zero, List.drop_zero]

theorem slice_eq_drop_take (T : List α) (l r : ℕ) : slice T l r = (T.drop l).take (r - l) :=
  rfl

theorem slice_append_prefix (u v : List α) : slice (u ++ v) 0 u.length = u := by
  simp only [slice, Nat.sub_zero, List.drop_zero, List.take_left]

theorem slice_append_suffix (u v : List α) :
    slice (u ++ v) u.length (u.length + v.length) = v := by
  simp only [slice, Nat.add_sub_cancel_left, List.drop_left, List.take_length]

end Slice

section Occurrences

variable {α : Type u}

/-- `OccursAt P T i` holds when `P` occurs as a contiguous fragment of `T` starting at
0-based position `i`. -/
@[expose] def OccursAt (P T : List α) (i : ℕ) : Prop :=
  i + P.length ≤ T.length ∧ slice T i (i + P.length) = P

theorem occursAt_iff (P T : List α) (i : ℕ) :
    OccursAt P T i ↔ i + P.length ≤ T.length ∧ slice T i (i + P.length) = P :=
  Iff.rfl

instance [DecidableEq α] (P T : List α) (i : ℕ) : Decidable (OccursAt P T i) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem occursAt_iff_prefix_drop {P T : List α} {i : ℕ} :
    OccursAt P T i ↔ i + P.length ≤ T.length ∧ P <+: T.drop i := by
  constructor
  · rintro ⟨hle, hslice⟩
    refine ⟨hle, ?_⟩
    rw [← hslice]
    exact List.take_prefix _ _
  · rintro ⟨hle, hpref⟩
    refine ⟨hle, ?_⟩
    obtain ⟨t, ht⟩ := hpref
    simp only [slice, Nat.add_sub_cancel_left, ← ht, List.take_left]

theorem occursAt_iff_getElem? {P T : List α} {i : ℕ} :
    OccursAt P T i ↔
      i + P.length ≤ T.length ∧ ∀ k < P.length, T[i + k]? = P[k]? := by
  constructor
  · rintro ⟨hle, hslice⟩
    refine ⟨hle, fun k hk => ?_⟩
    have h := congrArg (fun l => l[k]?) hslice
    rw [slice_getElem?, Nat.add_sub_cancel_left, ite_eq_left hk] at h
    exact h
  · rintro ⟨hle, hget⟩
    refine ⟨hle, ?_⟩
    apply List.ext_getElem?
    intro k
    rw [slice_getElem?, Nat.add_sub_cancel_left]
    split_ifs with hk
    · exact hget k hk
    · exact (List.getElem?_eq_none (by omega)).symm

theorem occursAt_iff_mem_kmpMatchesList [DecidableEq α] {P T : List α} {i : ℕ} :
    OccursAt P T i ↔ i ∈ kmpMatchesList P T := by
  rw [mem_kmpMatchesList_iff, occursAt_iff_prefix_drop]
  constructor
  · rintro ⟨hle, hpref⟩
    exact ⟨by omega, hpref⟩
  · rintro ⟨_, hpref⟩
    have hlen := List.IsPrefix.length_le hpref
    simp only [List.length_drop] at hlen
    exact ⟨by omega, hpref⟩

theorem occursAt_isInfix {P T : List α} {i : ℕ} (h : OccursAt P T i) : P <:+: T := by
  rw [← h.2]
  exact slice_isInfix T i (i + P.length)

theorem isInfix_iff_exists_occursAt {P T : List α} :
    P <:+: T ↔ ∃ i, OccursAt P T i := by
  constructor
  · rintro ⟨s, t, rfl⟩
    refine ⟨s.length, ?_, ?_⟩
    · simp only [List.length_append]; omega
    · simp only [slice, Nat.add_sub_cancel_left, List.append_assoc, List.drop_left,
        List.take_left]
  · rintro ⟨i, hi⟩
    exact occursAt_isInfix hi

theorem occursAt_slice_iff {P S : List α} {t t' j : ℕ}
    (ht : t ≤ t') (ht' : t' ≤ S.length) :
    OccursAt P (slice S t t') j ↔ t + j + P.length ≤ t' ∧ OccursAt P S (t + j) := by
  rw [occursAt_iff_getElem?, occursAt_iff_getElem?, slice_length S ht']
  constructor
  · rintro ⟨hj, hget⟩
    refine ⟨by omega, by omega, fun k hk => ?_⟩
    have := hget k hk
    rw [slice_getElem?, ite_eq_left (by omega)] at this
    simpa [Nat.add_assoc] using this
  · rintro ⟨hj, _, hget⟩
    refine ⟨by omega, fun k hk => ?_⟩
    rw [slice_getElem?, ite_eq_left (by omega)]
    simpa [Nat.add_assoc] using hget k hk

theorem occursAt_self_slice (S : List α) {l r : ℕ} (hl : l ≤ r) (hr : r ≤ S.length) :
    OccursAt (slice S l r) S l := by
  refine ⟨?_, ?_⟩
  · rw [slice_length S hr]; omega
  · rw [slice_length S hr, Nat.add_sub_of_le hl]

end Occurrences

section Periodicity

variable {α : Type u}

/-- A positive integer `p` is a period of `T` if `T[i] = T[i + p]` for all `i + p < |T|`. -/
@[expose] def IsPeriod (T : List α) (p : ℕ) : Prop :=
  0 < p ∧ ∀ i, i + p < T.length → T[i]? = T[i + p]?

instance [DecidableEq α] (T : List α) (p : ℕ) : Decidable (IsPeriod T p) :=
  decidable_of_iff (0 < p ∧ ∀ i ∈ List.range (T.length - p), T[i]? = T[i + p]?) (by
    constructor
    · rintro ⟨hp, h⟩
      exact ⟨hp, fun i hi => h i (List.mem_range.mpr (by omega))⟩
    · rintro ⟨hp, h⟩
      exact ⟨hp, fun i hi => h i (by have := List.mem_range.mp hi; omega)⟩)

theorem isPeriod_of_length_le {T : List α} {p : ℕ} (hp : 0 < p) (hle : T.length ≤ p) :
    IsPeriod T p :=
  ⟨hp, fun i hi => by omega⟩

theorem isPeriod_length {T : List α} (hT : T ≠ []) : IsPeriod T T.length :=
  isPeriod_of_length_le (List.length_pos_iff.mpr hT) le_rfl

theorem isPeriod_iff_take_eq_drop {T : List α} {p : ℕ} (hp : 0 < p) :
    IsPeriod T p ↔ T.take (T.length - p) = T.drop p := by
  constructor
  · intro ⟨_, h⟩
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_take, List.getElem?_drop]
    split_ifs with hi
    · rw [Nat.add_comm]
      exact h i (by omega)
    · exact (List.getElem?_eq_none (by omega)).symm
  · intro h
    refine ⟨hp, fun i hi => ?_⟩
    have h' := congrArg (fun l => l[i]?) h
    rw [List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop, Nat.add_comm] at h'
    exact h'

theorem isPeriod_slice {T : List α} {p l r : ℕ} (hp : IsPeriod T p) (hr : r ≤ T.length) :
    IsPeriod (slice T l r) p := by
  refine ⟨hp.1, fun i hi => ?_⟩
  rw [slice_length T hr] at hi
  rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega),
    ← Nat.add_assoc]
  exact hp.2 (l + i) (by omega)

theorem isPeriod_mul {T : List α} {p k : ℕ} (hp : IsPeriod T p) (hk : 0 < k) :
    IsPeriod T (k * p) := by
  refine ⟨Nat.mul_pos hk hp.1, ?_⟩
  induction k with
  | zero => omega
  | succ k ih =>
    intro i hi
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · simpa using hp.2 i (by simpa using hi)
    · have h1 := hp.2 i (by nlinarith [hp.1])
      have h2 := ih hk' (i + p) (by rw [Nat.succ_mul] at hi; omega)
      rw [h1, h2]
      congr 1
      rw [Nat.succ_mul]
      omega

theorem isPeriod_add {T : List α} {p q : ℕ} (hp : IsPeriod T p) (hq : IsPeriod T q) :
    IsPeriod T (p + q) := by
  refine ⟨by have := hp.1; omega, fun i hi => ?_⟩
  have h1 := hp.2 i (by omega)
  have h2 := hq.2 (i + p) (by omega)
  rw [h1, h2]
  congr 1
  omega

theorem isPeriod_of_dvd {T : List α} {p q : ℕ} (hp : IsPeriod T p) (hq : 0 < q) (hdvd : p ∣ q) :
    IsPeriod T q := by
  obtain ⟨k, rfl⟩ := hdvd
  have hk : 0 < k := by
    by_contra hk0
    have : k = 0 := by omega
    subst this; omega
  simpa [Nat.mul_comm] using isPeriod_mul hp hk

theorem isPeriod_mod_eq {T : List α} {p i j : ℕ} (hp : IsPeriod T p)
    (hi : i < T.length) (hj : j < T.length) (hmod : i % p = j % p) :
    T[i]? = T[j]? := by
  wlog hij : i ≤ j generalizing i j
  · exact (this hj hi hmod.symm (by omega)).symm
  obtain ⟨k, hk⟩ : p ∣ (j - i) := by
    have h1 := Nat.div_add_mod i p
    have h2 := Nat.div_add_mod j p
    refine ⟨j / p - i / p, ?_⟩
    have : i / p ≤ j / p := Nat.div_le_div_right hij
    rw [Nat.mul_sub_left_distrib]
    omega
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have : i = j := by omega
    subst this; rfl
  · have hkp := isPeriod_mul hp hkpos
    have hjeq : j = i + k * p := by rw [Nat.mul_comm] at hk; omega
    rw [hjeq]
    exact hkp.2 i (by omega)

private theorem isPeriod_sub_of_le {T : List α} {p q : ℕ} (hp : IsPeriod T p) (hq : IsPeriod T q)
    (hpq : p < q) :
    IsPeriod (T.drop p) (q - p) := by
  refine ⟨by omega, fun i hi => ?_⟩
  rw [List.length_drop] at hi
  rw [List.getElem?_drop, List.getElem?_drop, Nat.add_comm p i]
  have h1 : T[i + p]? = T[i]? := (hp.2 i (by omega)).symm
  have h2 : T[i]? = T[i + q]? := hq.2 i (by omega)
  rw [h1, h2]
  congr 1
  omega

/-- **Fine–Wilf periodicity lemma**: if `p` and `q` are periods of `T` and
`p + q - gcd p q ≤ |T|`, then `gcd p q` is also a period of `T`. -/
theorem fine_wilf {T : List α} {p q : ℕ} (hp : IsPeriod T p) (hq : IsPeriod T q)
    (hlen : p + q - Nat.gcd p q ≤ T.length) :
    IsPeriod T (Nat.gcd p q) := by
  induction hs : p + q using Nat.strong_induction_on generalizing T p q with
  | ind s ih =>
    rcases lt_trichotomy p q with hpq | rfl | hqp
    · have hg : Nat.gcd p q = Nat.gcd p (q - p) := by
        rw [Nat.gcd_comm p q, Nat.gcd_comm p (q - p)]
        exact (Nat.gcd_sub_self_left (le_of_lt hpq)).symm
      have hdrop_p : IsPeriod (T.drop p) p := by
        refine ⟨hp.1, fun i hi => ?_⟩
        rw [List.length_drop] at hi
        rw [List.getElem?_drop, List.getElem?_drop, ← Nat.add_assoc]
        exact hp.2 (p + i) (by omega)
      have hdrop_sub : IsPeriod (T.drop p) (q - p) := isPeriod_sub_of_le hp hq hpq
      have hdrop_len : p + (q - p) - Nat.gcd p (q - p) ≤ (T.drop p).length := by
        rw [List.length_drop, ← hg]
        have := Nat.gcd_le_left q hp.1
        omega
      have hd_drop : IsPeriod (T.drop p) (Nat.gcd p q) := by
        rw [hg]
        exact ih (p + (q - p)) (by have := hp.1; omega) hdrop_p hdrop_sub hdrop_len rfl
      refine ⟨Nat.gcd_pos_of_pos_left q hp.1, fun i hi => ?_⟩
      by_cases hip : p ≤ i
      · have := hd_drop.2 (i - p) (by rw [List.length_drop]; omega)
        rw [List.getElem?_drop, List.getElem?_drop] at this
        have h1 : p + (i - p) = i := by omega
        have h2 : p + (i - p + Nat.gcd p q) = i + Nat.gcd p q := by omega
        rwa [h1, h2] at this
      · by_cases h2 : i + p + Nat.gcd p q < T.length
        · have e1 : T[i]? = T[i + p]? := hp.2 i (by omega)
          have e2 : T[i + p]? = T[i + p + Nat.gcd p q]? := by
            have := hd_drop.2 i (by rw [List.length_drop]; omega)
            rw [List.getElem?_drop, List.getElem?_drop] at this
            simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using this
          have e3 : T[i + Nat.gcd p q]? = T[i + Nat.gcd p q + p]? :=
            hp.2 (i + Nat.gcd p q) (by omega)
          rw [e1, e2, e3]
          congr 1; omega
        · have hdiv : Nat.gcd p q ∣ (q - p) :=
            Nat.dvd_sub (Nat.gcd_dvd_right p q) (Nat.gcd_dvd_left p q)
          have hle_qp : Nat.gcd p q ≤ q - p := Nat.le_of_dvd (by omega) hdiv
          have hpid : p ≤ i + Nat.gcd p q := by omega
          have hip_lt : i + p < T.length := by omega
          have e1 : T[i]? = T[i + p]? := hp.2 i hip_lt
          have e2 : T[i + Nat.gcd p q]? = T[i + p]? := by
            have hmod : (i + Nat.gcd p q - p) % Nat.gcd p q = i % Nat.gcd p q := by
              obtain ⟨k, hk⟩ := Nat.gcd_dvd_left p q
              rw [Nat.mul_comm] at hk
              have hsub : i + Nat.gcd p q - p + k * Nat.gcd p q = i + 1 * Nat.gcd p q := by
                omega
              have := congrArg (· % Nat.gcd p q) hsub
              simpa [Nat.add_mul_mod_self_right] using this
            have h := isPeriod_mod_eq hd_drop
              (i := i + Nat.gcd p q - p) (j := i)
              (by rw [List.length_drop]; omega)
              (by rw [List.length_drop]; omega) hmod
            rw [List.getElem?_drop, List.getElem?_drop] at h
            have ha : p + (i + Nat.gcd p q - p) = i + Nat.gcd p q := by omega
            have hb : p + i = i + p := by omega
            rwa [ha, hb] at h
          rw [e1, ← e2]
    · simpa [Nat.gcd_self] using hp
    · rw [Nat.gcd_comm]
      have hdrop_sub : IsPeriod (T.drop q) (p - q) := isPeriod_sub_of_le hq hp hqp
      have hg : Nat.gcd q p = Nat.gcd q (p - q) := by
        rw [Nat.gcd_comm q p, Nat.gcd_comm q (p - q)]
        exact (Nat.gcd_sub_self_left (le_of_lt hqp)).symm
      have hdrop_q : IsPeriod (T.drop q) q := by
        refine ⟨hq.1, fun i hi => ?_⟩
        rw [List.length_drop] at hi
        rw [List.getElem?_drop, List.getElem?_drop, ← Nat.add_assoc]
        exact hq.2 (q + i) (by omega)
      have hdrop_len : q + (p - q) - Nat.gcd q (p - q) ≤ (T.drop q).length := by
        rw [List.length_drop, ← hg]
        have := Nat.gcd_le_left p hq.1
        rw [Nat.gcd_comm] at hlen
        omega
      have hd_drop : IsPeriod (T.drop q) (Nat.gcd q p) := by
        rw [hg]
        exact ih (q + (p - q)) (by have := hq.1; omega) hdrop_q hdrop_sub hdrop_len rfl
      refine ⟨Nat.gcd_pos_of_pos_left p hq.1, fun i hi => ?_⟩
      by_cases hiq : q ≤ i
      · have := hd_drop.2 (i - q) (by rw [List.length_drop]; omega)
        rw [List.getElem?_drop, List.getElem?_drop] at this
        have h1 : q + (i - q) = i := by omega
        have h2 : q + (i - q + Nat.gcd q p) = i + Nat.gcd q p := by omega
        rwa [h1, h2] at this
      · by_cases h2 : i + q + Nat.gcd q p < T.length
        · have e1 : T[i]? = T[i + q]? := hq.2 i (by omega)
          have e2 : T[i + q]? = T[i + q + Nat.gcd q p]? := by
            have := hd_drop.2 i (by rw [List.length_drop]; omega)
            rw [List.getElem?_drop, List.getElem?_drop] at this
            simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using this
          have e3 : T[i + Nat.gcd q p]? = T[i + Nat.gcd q p + q]? :=
            hq.2 (i + Nat.gcd q p) (by omega)
          rw [e1, e2, e3]
          congr 1; omega
        · have hdiv : Nat.gcd q p ∣ (p - q) :=
            Nat.dvd_sub (Nat.gcd_dvd_right q p) (Nat.gcd_dvd_left q p)
          have hle_pq : Nat.gcd q p ≤ p - q := Nat.le_of_dvd (by omega) hdiv
          have hqid : q ≤ i + Nat.gcd q p := by rw [Nat.gcd_comm] at hlen; omega
          have hiq_lt : i + q < T.length := by rw [Nat.gcd_comm] at hlen; omega
          have e1 : T[i]? = T[i + q]? := hq.2 i hiq_lt
          have e2 : T[i + Nat.gcd q p]? = T[i + q]? := by
            have hmod : (i + Nat.gcd q p - q) % Nat.gcd q p = i % Nat.gcd q p := by
              obtain ⟨k, hk⟩ := Nat.gcd_dvd_left q p
              rw [Nat.mul_comm] at hk
              have hsub : i + Nat.gcd q p - q + k * Nat.gcd q p = i + 1 * Nat.gcd q p := by
                omega
              have := congrArg (· % Nat.gcd q p) hsub
              simpa [Nat.add_mul_mod_self_right] using this
            have h := isPeriod_mod_eq hd_drop
              (i := i + Nat.gcd q p - q) (j := i)
              (by rw [List.length_drop]; omega)
              (by rw [List.length_drop]; omega) hmod
            rw [List.getElem?_drop, List.getElem?_drop] at h
            have ha : q + (i + Nat.gcd q p - q) = i + Nat.gcd q p := by omega
            have hb : q + i = i + q := by omega
            rwa [ha, hb] at h
          rw [e1, ← e2]

/-- Gluing periods across two overlapping fragments with the same period `p`:
if `slice S l₁ r₁` and `slice S l₂ r₂` both have period `p` and overlap by at least `p`
positions, then `slice S (min l₁ l₂) (max r₁ r₂)` has period `p`. -/
theorem isPeriod_overlap_same {S : List α} {l₁ r₁ l₂ r₂ p : ℕ}
    (hr₁ : r₁ ≤ S.length) (hr₂ : r₂ ≤ S.length)
    (hp₁ : IsPeriod (slice S l₁ r₁) p) (hp₂ : IsPeriod (slice S l₂ r₂) p)
    (hov : p ≤ min r₁ r₂ - max l₁ l₂) :
    IsPeriod (slice S (min l₁ l₂) (max r₁ r₂)) p := by
  wlog hl : l₁ ≤ l₂ generalizing l₁ r₁ l₂ r₂
  · rw [min_comm, max_comm]
    exact this hr₂ hr₁ hp₂ hp₁ (by rw [min_comm, max_comm]; exact hov) (by omega)
  have hp_pos : 0 < p := hp₁.1
  have hmin_r : min r₁ r₂ ≤ r₁ ∧ min r₁ r₂ ≤ r₂ := ⟨min_le_left _ _, min_le_right _ _⟩
  have hmax_l : l₁ ≤ max l₁ l₂ ∧ l₂ ≤ max l₁ l₂ := ⟨le_max_left _ _, le_max_right _ _⟩
  rw [min_eq_left hl]
  by_cases hr : r₂ ≤ r₁
  · rwa [max_eq_left hr]
  · rw [max_eq_right (by omega)]
    refine ⟨hp₁.1, fun i hi => ?_⟩
    rw [slice_length S hr₂] at hi
    rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)]
    by_cases h1 : l₁ + i + p < r₁
    · have := hp₁.2 i (by rw [slice_length S hr₁]; omega)
      rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)] at this
      simpa [Nat.add_assoc] using this
    · have := hp₂.2 (l₁ + i - l₂) (by rw [slice_length S hr₂]; omega)
      rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)] at this
      have ha : l₂ + (l₁ + i - l₂) = l₁ + i := by omega
      have hb : l₂ + (l₁ + i - l₂ + p) = l₁ + (i + p) := by omega
      rwa [ha, hb] at this

private theorem mod_eq_of_add_right_mod_eq {u v a m : ℕ} (hm : 0 < m)
    (h : (u + a) % m = (v + a) % m) : u % m = v % m := by
  have hlt : a % m < m := Nat.mod_lt a hm
  have hstep : ∀ x, x % m = ((x + a) + (m - a % m)) % m := by
    intro x
    have h1 : (x + a + (m - a % m)) % m = (x + (a + (m - a % m))) % m := by
      rw [Nat.add_assoc]
    have h2 : (a + (m - a % m)) % m = 0 := by
      have ha : a = m * (a / m) + a % m := (Nat.div_add_mod a m).symm
      have heq : a + (m - a % m) = m * (a / m + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [heq, Nat.mul_mod_right]
    rw [h1, Nat.add_mod, h2, Nat.add_zero, Nat.mod_mod]
  rw [hstep u, hstep v, Nat.add_mod, h, ← Nat.add_mod]

/-- Fine–Wilf gluing across two overlapping fragments with possibly different periods `p₁, p₂`. -/
theorem fine_wilf_overlap {S : List α} {l₁ r₁ l₂ r₂ p₁ p₂ : ℕ}
    (hr₁ : r₁ ≤ S.length) (hr₂ : r₂ ≤ S.length)
    (hp₁ : IsPeriod (slice S l₁ r₁) p₁) (hp₂ : IsPeriod (slice S l₂ r₂) p₂)
    (hov : p₁ + p₂ - Nat.gcd p₁ p₂ ≤ min r₁ r₂ - max l₁ l₂) :
    IsPeriod (slice S (min l₁ l₂) (max r₁ r₂)) (Nat.gcd p₁ p₂) := by
  let a := max l₁ l₂
  let b := min r₁ r₂
  have ha₁ : l₁ ≤ a := le_max_left _ _
  have ha₂ : l₂ ≤ a := le_max_right _ _
  have hb₁ : b ≤ r₁ := min_le_left _ _
  have hb₂ : b ≤ r₂ := min_le_right _ _
  have hd_pos : 0 < Nat.gcd p₁ p₂ := Nat.gcd_pos_of_pos_left p₂ hp₁.1
  have hd_le₁ : Nat.gcd p₁ p₂ ≤ p₁ := Nat.gcd_le_left p₂ hp₁.1
  have hd_le₂ : Nat.gcd p₁ p₂ ≤ p₂ := Nat.gcd_le_right p₁ hp₂.1
  have hov_ab : p₁ + p₂ - Nat.gcd p₁ p₂ ≤ b - a := hov
  have hab_len : b - a = (slice S a b).length := (slice_length S (by omega)).symm
  have hsub₁ : IsPeriod (slice S a b) p₁ := by
    have heq : slice S a b = slice (slice S l₁ r₁) (a - l₁) (b - l₁) := by
      rw [slice_slice S (by omega)]
      congr 1 <;> omega
    rw [heq]
    exact isPeriod_slice hp₁ (by rw [slice_length S hr₁]; omega)
  have hsub₂ : IsPeriod (slice S a b) p₂ := by
    have heq : slice S a b = slice (slice S l₂ r₂) (a - l₂) (b - l₂) := by
      rw [slice_slice S (by omega)]
      congr 1 <;> omega
    rw [heq]
    exact isPeriod_slice hp₂ (by rw [slice_length S hr₂]; omega)
  have hd_ov : IsPeriod (slice S a b) (Nat.gcd p₁ p₂) :=
    fine_wilf hsub₁ hsub₂ (by rw [← hab_len]; exact hov_ab)
  have extend : ∀ (l r p : ℕ), r ≤ S.length → IsPeriod (slice S l r) p →
      l ≤ a → b ≤ r → p ≤ b - a → Nat.gcd p₁ p₂ ∣ p →
      IsPeriod (slice S l r) (Nat.gcd p₁ p₂) := by
    intro l r p hr hp hla hbr hpba hdvd
    refine ⟨hd_pos, fun i hi => ?_⟩
    rw [slice_length S hr] at hi
    rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)]
    have hshift : ∀ x, l ≤ x → x < r →
        ∃ y, a ≤ y ∧ y < b ∧ y % p = x % p ∧ S[x]? = S[y]? := by
      intro x hlx hxr
      let y := a + (x + p - a % p) % p
      have hy_lo : a ≤ y := Nat.le_add_right a _
      have hy_hi : y < b := by
        have : (x + p - a % p) % p < p := Nat.mod_lt _ hp.1
        omega
      have hy_mod : y % p = x % p := by
        have h2 : a % p < p := Nat.mod_lt a hp.1
        have hy_eq : (a + (x + p - a % p) % p) % p = (a % p + (x + p - a % p)) % p := by
          simp only [Nat.add_mod, Nat.mod_mod]
        rw [hy_eq]
        have h3 : a % p + (x + p - a % p) = x + p := by omega
        rw [h3, Nat.add_mod_right]
      have hsub_mod : (x - l) % p = (y - l) % p := by
        have hx1 : x - l + l = x := by omega
        have hy1 : y - l + l = y := by omega
        exact mod_eq_of_add_right_mod_eq hp.1 (by rw [hx1, hy1, hy_mod])
      have hget := isPeriod_mod_eq hp (i := x - l) (j := y - l)
        (by rw [slice_length S hr]; omega) (by rw [slice_length S hr]; omega) hsub_mod
      rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)] at hget
      have hx' : l + (x - l) = x := by omega
      have hy' : l + (y - l) = y := by omega
      rw [hx', hy'] at hget
      exact ⟨y, hy_lo, hy_hi, hy_mod, hget⟩
    obtain ⟨y₁, hy₁a, hy₁b, hy₁m, heq₁⟩ := hshift (l + i) (by omega) (by omega)
    obtain ⟨y₂, hy₂a, hy₂b, hy₂m, heq₂⟩ := hshift (l + (i + Nat.gcd p₁ p₂)) (by omega) (by omega)
    rw [heq₁, heq₂]
    have hmod_d : (y₁ - a) % Nat.gcd p₁ p₂ = (y₂ - a) % Nat.gcd p₁ p₂ := by
      have hm₁ : y₁ % Nat.gcd p₁ p₂ = (l + i) % Nat.gcd p₁ p₂ := by
        rw [← Nat.mod_mod_of_dvd y₁ hdvd, hy₁m, Nat.mod_mod_of_dvd _ hdvd]
      have hm₂ : y₂ % Nat.gcd p₁ p₂ = (l + i) % Nat.gcd p₁ p₂ := by
        rw [← Nat.mod_mod_of_dvd y₂ hdvd, hy₂m, Nat.mod_mod_of_dvd _ hdvd]
        have : l + (i + Nat.gcd p₁ p₂) = (l + i) + Nat.gcd p₁ p₂ := by omega
        rw [this, Nat.add_mod_right]
      have hy1 : y₁ - a + a = y₁ := by omega
      have hy2 : y₂ - a + a = y₂ := by omega
      exact mod_eq_of_add_right_mod_eq hd_pos (by rw [hy1, hy2, hm₁, hm₂])
    have hget := isPeriod_mod_eq hd_ov (i := y₁ - a) (j := y₂ - a)
      (by rw [slice_length S (by omega)]; omega)
      (by rw [slice_length S (by omega)]; omega) hmod_d
    rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)] at hget
    have ha1 : a + (y₁ - a) = y₁ := by omega
    have ha2 : a + (y₂ - a) = y₂ := by omega
    rwa [ha1, ha2] at hget
  have hd₁ : IsPeriod (slice S l₁ r₁) (Nat.gcd p₁ p₂) :=
    extend l₁ r₁ p₁ hr₁ hp₁ ha₁ hb₁ (by omega) (Nat.gcd_dvd_left p₁ p₂)
  have hd₂ : IsPeriod (slice S l₂ r₂) (Nat.gcd p₁ p₂) :=
    extend l₂ r₂ p₂ hr₂ hp₂ ha₂ hb₂ (by omega) (Nat.gcd_dvd_right p₁ p₂)
  exact isPeriod_overlap_same hr₁ hr₂ hd₁ hd₂ (by omega)

/-- The smallest positive period `per(T)` of a nonempty string `T`, or `0` for the empty string. -/
noncomputable def minPeriod [DecidableEq α] (T : List α) : ℕ :=
  if h : T = [] then 0 else Nat.find (⟨T.length, isPeriod_length h⟩ : ∃ p, IsPeriod T p)

@[simp]
theorem minPeriod_nil [DecidableEq α] : minPeriod ([] : List α) = 0 := by
  simp [minPeriod]

theorem isPeriod_minPeriod [DecidableEq α] {T : List α} (hT : T ≠ []) :
    IsPeriod T (minPeriod T) := by
  rw [minPeriod, dite_eq_right hT]
  exact Nat.find_spec (⟨T.length, isPeriod_length hT⟩ : ∃ p, IsPeriod T p)

theorem minPeriod_pos [DecidableEq α] {T : List α} (hT : T ≠ []) : 0 < minPeriod T :=
  (isPeriod_minPeriod hT).1

theorem minPeriod_le_of_isPeriod [DecidableEq α] {T : List α} {p : ℕ} (hp : IsPeriod T p) :
    minPeriod T ≤ p := by
  by_cases hT : T = []
  · subst hT; simp
  · rw [minPeriod, dite_eq_right hT]
    exact Nat.find_min' _ hp

theorem minPeriod_le_length [DecidableEq α] (T : List α) : minPeriod T ≤ T.length := by
  by_cases hT : T = []
  · subst hT; simp
  · exact minPeriod_le_of_isPeriod (isPeriod_length hT)

theorem minPeriod_slice_le [DecidableEq α] {T : List α} {l r : ℕ}
    (hr : r ≤ T.length) :
    minPeriod (slice T l r) ≤ minPeriod T := by
  by_cases hT : T = []
  · subst hT; simp [slice]
  · exact minPeriod_le_of_isPeriod (isPeriod_slice (isPeriod_minPeriod hT) hr)

/-- A string `T` is periodic if it is nonempty and `per(T) ≤ |T| / 2`. -/
@[expose] def IsPeriodic [DecidableEq α] (T : List α) : Prop :=
  T ≠ [] ∧ 2 * minPeriod T ≤ T.length

/-- If two occurrences of `P` in `T` start at positions `i < j`, then `j - i` is a period of `P`. -/
theorem isPeriod_of_occursAt_lt {P T : List α} {i j : ℕ}
    (hi : OccursAt P T i) (hj : OccursAt P T j) (hlt : i < j) :
    IsPeriod P (j - i) := by
  refine ⟨by omega, fun k hk => ?_⟩
  rw [occursAt_iff_getElem?] at hi hj
  have h1 := hi.2 (k + (j - i)) (by omega)
  have h2 := hj.2 k (by omega)
  rw [← h2, ← h1]
  congr 1
  omega

/-- If `P` occurs at `i` and `j` with `i ≤ j`, `j - i ≤ |P|`, `p` is a period of `P` dividing
both `k - i` and `j - i`, and `i ≤ k ≤ j`, then `P` also occurs at `k`. -/
theorem occursAt_of_isPeriod_between {P T : List α} {i j p : ℕ}
    (hi : OccursAt P T i) (hj : OccursAt P T j) (hp : IsPeriod P p)
    (hij : i ≤ j) (hspan : j - i ≤ P.length) (k : ℕ) (hik : i ≤ k) (hkj : k ≤ j)
    (hdvd_ki : p ∣ (k - i)) (hdvd_ji : p ∣ (j - i)) :
    OccursAt P T k := by
  rw [occursAt_iff_getElem?] at hi hj ⊢
  refine ⟨by omega, fun m hm => ?_⟩
  by_cases h1 : k + m < i + P.length
  · have hget := hi.2 (k - i + m) (by omega)
    have hmod : (k - i + m) % p = m % p := by
      obtain ⟨c, hc⟩ := hdvd_ki
      rw [hc, Nat.add_comm, Nat.add_mul_mod_self_left]
    have hper := isPeriod_mod_eq hp (i := k - i + m) (j := m) (by omega) hm hmod
    rw [← hper, ← hget]
    congr 1; omega
  · have hget := hj.2 (k + m - j) (by omega)
    have hdvd_jk : p ∣ (j - k) := by
      have hsub : j - k = (j - i) - (k - i) := by omega
      rw [hsub]
      exact Nat.dvd_sub hdvd_ji hdvd_ki
    have hmod : (k + m - j) % p = m % p := by
      obtain ⟨c, hc⟩ := hdvd_jk
      have heq : m = (k + m - j) + p * c := by omega
      conv_rhs => rw [heq]
      rw [Nat.add_mul_mod_self_left]
    have hper := isPeriod_mod_eq hp (i := k + m - j) (j := m) (by omega) hm hmod
    rw [← hper, ← hget]
    congr 1; omega

/-- If `minPeriod P + q ≤ |P|` for a period `q` of `P`, then `minPeriod P ∣ q`. -/
theorem minPeriod_dvd_of_isPeriod_of_add_le [DecidableEq α] {P : List α} {q : ℕ}
    (hP : P ≠ []) (hq : IsPeriod P q) (hlen : minPeriod P + q ≤ P.length) :
    minPeriod P ∣ q := by
  have hp := isPeriod_minPeriod hP
  have hg_per : IsPeriod P (Nat.gcd (minPeriod P) q) :=
    fine_wilf hp hq (by have := Nat.gcd_pos_of_pos_left q hp.1; omega)
  have hle : minPeriod P ≤ Nat.gcd (minPeriod P) q := minPeriod_le_of_isPeriod hg_per
  have hge : Nat.gcd (minPeriod P) q ≤ minPeriod P := Nat.gcd_le_left q hp.1
  have heq : Nat.gcd (minPeriod P) q = minPeriod P := le_antisymm hge hle
  rw [← heq]
  exact Nat.gcd_dvd_right (minPeriod P) q

end Periodicity

section ArithProgressions

variable {α : Type u}

/-- A finite arithmetic progression `{start + k * step | k < count}`. -/
@[ext]
structure ArithProg where
  /-- First element of the progression (ignored when `count = 0`). -/
  start : ℕ
  /-- Common difference between consecutive elements. -/
  step : ℕ
  /-- Number of elements in the progression. -/
  count : ℕ
  deriving DecidableEq, Repr

/-- Membership in a finite arithmetic progression. -/
@[expose] def ArithProg.mem (ap : ArithProg) (x : ℕ) : Prop :=
  ∃ k < ap.count, x = ap.start + k * ap.step

theorem ArithProg.mem_iff (ap : ArithProg) (x : ℕ) :
    ap.mem x ↔ ∃ k < ap.count, x = ap.start + k * ap.step :=
  Iff.rfl

instance (ap : ArithProg) (x : ℕ) : Decidable (ap.mem x) :=
  inferInstanceAs (Decidable (∃ k < ap.count, x = ap.start + k * ap.step))

/-- Finset of elements of an arithmetic progression. -/
@[expose] def ArithProg.toFinset (ap : ArithProg) : Finset ℕ :=
  (Finset.range ap.count).image (fun k => ap.start + k * ap.step)

theorem ArithProg.mem_toFinset_iff (ap : ArithProg) (x : ℕ) :
    x ∈ ap.toFinset ↔ ap.mem x := by
  simp only [ArithProg.toFinset, ArithProg.mem, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩

/-- Empty arithmetic progression. -/
@[expose] def ArithProg.empty : ArithProg := ⟨0, 1, 0⟩

@[simp] theorem ArithProg.empty_start : ArithProg.empty.start = 0 := rfl
@[simp] theorem ArithProg.empty_step : ArithProg.empty.step = 1 := rfl
@[simp] theorem ArithProg.empty_count : ArithProg.empty.count = 0 := rfl

/-- Singleton arithmetic progression `{a}` with step `d`. -/
@[expose] def ArithProg.singleton (a d : ℕ) : ArithProg := ⟨a, d, 1⟩

@[simp] theorem ArithProg.singleton_start (a d : ℕ) : (ArithProg.singleton a d).start = a := rfl
@[simp] theorem ArithProg.singleton_step (a d : ℕ) : (ArithProg.singleton a d).step = d := rfl
@[simp] theorem ArithProg.singleton_count (a d : ℕ) : (ArithProg.singleton a d).count = 1 := rfl

@[simp]
theorem ArithProg.mem_empty (x : ℕ) : ¬ ArithProg.empty.mem x := by
  rintro ⟨k, hk, _⟩; exact Nat.not_lt_zero k hk

@[simp]
theorem ArithProg.mem_singleton_iff (a d x : ℕ) :
    (ArithProg.singleton a d).mem x ↔ x = a := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    have h0 : k = 0 := Nat.lt_one_iff.mp hk
    subst h0; simp [ArithProg.singleton]
  · rintro rfl
    exact ⟨0, Nat.zero_lt_one, by simp [ArithProg.singleton]⟩

/-- Occurrences of `P` in `T` restricted to starting positions inside `[lo, hi)`. -/
@[expose] def occsInRange [DecidableEq α] (P T : List α) (lo hi : ℕ) : Finset ℕ :=
  (Finset.Ico lo hi).filter (fun i => OccursAt P T i)

theorem mem_occsInRange_iff [DecidableEq α] {P T : List α} {lo hi i : ℕ} :
    i ∈ occsInRange P T lo hi ↔ lo ≤ i ∧ i < hi ∧ OccursAt P T i := by
  simp only [occsInRange, Finset.mem_filter, Finset.mem_Ico, and_assoc]

/-- Any set of occurrences of `P` in `T` whose starting positions lie in an interval of width
`≤ ⌈|P| / 2⌉` forms a single arithmetic progression with step `minPeriod P`. -/
theorem occsInRange_arithProg_of_short [DecidableEq α] {P T : List α} (hP : P ≠ [])
    {lo hi : ℕ} (hwidth : hi - lo ≤ (P.length + 1) / 2) :
    ∃ ap : ArithProg, ap.step = minPeriod P ∧
      ∀ i, ap.mem i ↔ lo ≤ i ∧ i < hi ∧ OccursAt P T i := by
  let S := occsInRange P T lo hi
  by_cases hne : S.Nonempty
  · let a := S.min' hne
    let b := S.max' hne
    have ha_mem : a ∈ S := Finset.min'_mem S hne
    have hb_mem : b ∈ S := Finset.max'_mem S hne
    have ha_occ : OccursAt P T a := (mem_occsInRange_iff.mp ha_mem).2.2
    have hb_occ : OccursAt P T b := (mem_occsInRange_iff.mp hb_mem).2.2
    have hab : a ≤ b := Finset.min'_le S b hb_mem
    have ha_lo : lo ≤ a := (mem_occsInRange_iff.mp ha_mem).1
    have hb_hi : b < hi := (mem_occsInRange_iff.mp hb_mem).2.1
    have hp_pos : 0 < minPeriod P := minPeriod_pos hP
    have hdvd_all : ∀ x ∈ S, minPeriod P ∣ (x - a) := by
      intro x hx
      have hax : a ≤ x := Finset.min'_le S x hx
      rcases eq_or_lt_of_le hax with rfl | hlt
      · simp
      · have hx_occ : OccursAt P T x := (mem_occsInRange_iff.mp hx).2.2
        have hx_hi : x < hi := (mem_occsInRange_iff.mp hx).2.1
        have hper : IsPeriod P (x - a) := isPeriod_of_occursAt_lt ha_occ hx_occ hlt
        have hp_le : minPeriod P ≤ x - a := minPeriod_le_of_isPeriod hper
        have hsum : minPeriod P + (x - a) ≤ P.length := by omega
        exact minPeriod_dvd_of_isPeriod_of_add_le hP hper hsum
    have hdvd_ba : minPeriod P ∣ (b - a) := hdvd_all b hb_mem
    obtain ⟨q, hq⟩ := hdvd_ba
    have hcount_eq : (b - a) / minPeriod P + 1 = q + 1 := by
      rw [hq, Nat.mul_div_cancel_left _ hp_pos]
    refine ⟨⟨a, minPeriod P, q + 1⟩, rfl, fun i => ?_⟩
    rw [← mem_occsInRange_iff (P := P) (T := T)]
    dsimp only [ArithProg.mem]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hk_le : k ≤ q := Nat.lt_succ_iff.mp hk
      have hmul_le : k * minPeriod P ≤ q * minPeriod P := Nat.mul_le_mul_right _ hk_le
      have hba_eq : b - a = q * minPeriod P := by rw [hq, Nat.mul_comm]
      have hkb : a + k * minPeriod P ≤ b := by omega
      rw [mem_occsInRange_iff]
      refine ⟨by omega, by omega, ?_⟩
      exact occursAt_of_isPeriod_between ha_occ hb_occ (isPeriod_minPeriod hP) hab (by omega)
        (a + k * minPeriod P) (Nat.le_add_right _ _) hkb
        ⟨k, by rw [Nat.add_sub_cancel_left, Nat.mul_comm]⟩ ⟨q, hq⟩
    · intro hiS
      have hai : a ≤ i := Finset.min'_le S i hiS
      have hib : i ≤ b := Finset.le_max' S i hiS
      obtain ⟨k, hk⟩ := hdvd_all i hiS
      have hkmul : minPeriod P * k ≤ minPeriod P * q := by omega
      have hkq : k ≤ q := Nat.le_of_mul_le_mul_left hkmul hp_pos
      refine ⟨k, Nat.lt_succ_of_le hkq, ?_⟩
      rw [Nat.mul_comm] at hk
      omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨⟨0, minPeriod P, 0⟩, rfl, fun i => ?_⟩
    constructor
    · rintro ⟨k, hk, _⟩; exact absurd hk (Nat.not_lt_zero k)
    · intro hi
      have : i ∈ S := mem_occsInRange_iff.mpr hi
      rw [hne] at this
      exact absurd this (Finset.notMem_empty i)

/-- **Single arithmetic progression for `|T| < 2 |P|`** (`main.tex` line 153 & Corollary 1.1 proof):
if `P ≠ []` and `T.length < 2 * P.length`, the starting positions of all occurrences of `P` in `T`
form a single arithmetic progression. Moreover, whenever there are at least 3 occurrences, the
common difference equals `minPeriod P`. -/
theorem occurrences_arithProg_of_lt_two_mul [DecidableEq α] {P T : List α}
    (hP : P ≠ []) (hT : T.length < 2 * P.length) :
    ∃ ap : ArithProg,
      (∀ i, ap.mem i ↔ OccursAt P T i) ∧
      (3 ≤ ap.count → ap.step = minPeriod P) := by
  let S := occsInRange P T 0 (T.length + 1)
  have hmemS : ∀ i, i ∈ S ↔ OccursAt P T i := by
    intro i
    rw [mem_occsInRange_iff]
    constructor
    · rintro ⟨_, _, h⟩; exact h
    · intro h; exact ⟨Nat.zero_le _, by have := h.1; omega, h⟩
  by_cases h0 : S.card = 0
  · rw [Finset.card_eq_zero] at h0
    refine ⟨ArithProg.empty, fun i => ?_, fun hc => by simp [ArithProg.empty] at hc⟩
    rw [← hmemS i, h0]
    simp
  · have hne : S.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
    by_cases h1 : S.card = 1
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
      refine ⟨ArithProg.singleton a (minPeriod P), fun i => ?_,
        fun hc => by simp [ArithProg.singleton] at hc⟩
      rw [ArithProg.mem_singleton_iff, ← hmemS i, ha, Finset.mem_singleton]
    · by_cases h2 : S.card = 2
      · obtain ⟨a, b, hab_ne, hSab⟩ := Finset.card_eq_two.mp h2
        wlog hab : a < b generalizing a b
        · exact this b a hab_ne.symm (by rw [Finset.pair_comm]; exact hSab) (by omega)
        refine ⟨⟨a, b - a, 2⟩, fun i => ?_, fun hc => by simp at hc⟩
        rw [← hmemS i, hSab, Finset.mem_insert, Finset.mem_singleton]
        dsimp only [ArithProg.mem]
        constructor
        · rintro ⟨k, hk, rfl⟩
          have hk' : k = 0 ∨ k = 1 := by omega
          rcases hk' with rfl | rfl
          · left; simp
          · right; simp only [one_mul]; omega
        · rintro (rfl | rfl)
          · exact ⟨0, by omega, by simp⟩
          · exact ⟨1, by omega, by simp only [one_mul]; omega⟩
      · have hcard3 : 3 ≤ S.card := by omega
        let a := S.min' hne
        let b := S.max' hne
        have ha_mem : a ∈ S := Finset.min'_mem S hne
        have hb_mem : b ∈ S := Finset.max'_mem S hne
        have ha_occ : OccursAt P T a := (hmemS a).mp ha_mem
        have hb_occ : OccursAt P T b := (hmemS b).mp hb_mem
        have hab_le : a ≤ b := Finset.min'_le S b hb_mem
        have hab_span : b - a < P.length := by
          have := hb_occ.1
          omega
        have hmid : ∃ c ∈ S, a < c ∧ c < b := by
          have hba_ne : b ≠ a := by
            intro hba
            have hsub1 : S ⊆ {a} := by
              intro x hx
              rw [Finset.mem_singleton]
              have h1' := Finset.min'_le S x hx
              have h2' := Finset.le_max' S x hx
              omega
            have := (Finset.card_le_card hsub1).trans_eq (Finset.card_singleton a)
            omega
          have hsub : ((S.erase a).erase b).Nonempty := by
            apply Finset.card_pos.mp
            have h1' : (S.erase a).card = S.card - 1 := Finset.card_erase_of_mem ha_mem
            have hb_in : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hba_ne, hb_mem⟩
            have h2' : ((S.erase a).erase b).card = (S.erase a).card - 1 :=
              Finset.card_erase_of_mem hb_in
            omega
          obtain ⟨c, hc⟩ := hsub
          have hc1 := Finset.mem_erase.mp hc
          have hc2 := Finset.mem_erase.mp hc1.2
          have hca := Finset.min'_le S c hc2.2
          have hcb := Finset.le_max' S c hc2.2
          exact ⟨c, hc2.2, by omega, by omega⟩
        obtain ⟨c, hc_mem, hac, hcb⟩ := hmid
        have hc_occ : OccursAt P T c := (hmemS c).mp hc_mem
        have hp_pos : 0 < minPeriod P := minPeriod_pos hP
        have hper_ca : IsPeriod P (c - a) := isPeriod_of_occursAt_lt ha_occ hc_occ hac
        have hper_bc : IsPeriod P (b - c) := isPeriod_of_occursAt_lt hc_occ hb_occ hcb
        have hp_le_ca : minPeriod P ≤ c - a := minPeriod_le_of_isPeriod hper_ca
        have hp_le_bc : minPeriod P ≤ b - c := minPeriod_le_of_isPeriod hper_bc
        have hp_dvd_ca : minPeriod P ∣ (c - a) :=
          minPeriod_dvd_of_isPeriod_of_add_le hP hper_ca (by omega)
        have hp_dvd_bc : minPeriod P ∣ (b - c) :=
          minPeriod_dvd_of_isPeriod_of_add_le hP hper_bc (by omega)
        have hp_dvd_ba : minPeriod P ∣ (b - a) := by
          have : b - a = (c - a) + (b - c) := by omega
          rw [this]
          exact Nat.dvd_add hp_dvd_ca hp_dvd_bc
        have hdvd_all : ∀ x ∈ S, minPeriod P ∣ (x - a) := by
          intro x hx
          have hax : a ≤ x := Finset.min'_le S x hx
          have hxb : x ≤ b := Finset.le_max' S x hx
          rcases eq_or_lt_of_le hax with rfl | hlt
          · simp
          · rcases eq_or_lt_of_le hxb with rfl | hlt2
            · exact hp_dvd_ba
            · have hx_occ : OccursAt P T x := (hmemS x).mp hx
              have hper_xa : IsPeriod P (x - a) := isPeriod_of_occursAt_lt ha_occ hx_occ hlt
              have hper_bx : IsPeriod P (b - x) := isPeriod_of_occursAt_lt hx_occ hb_occ hlt2
              have hp_le_bx : minPeriod P ≤ b - x := minPeriod_le_of_isPeriod hper_bx
              exact minPeriod_dvd_of_isPeriod_of_add_le hP hper_xa (by omega)
        obtain ⟨q, hq⟩ := hp_dvd_ba
        refine ⟨⟨a, minPeriod P, q + 1⟩, fun i => ?_, fun _ => rfl⟩
        rw [← hmemS i]
        dsimp only [ArithProg.mem]
        constructor
        · rintro ⟨k, hk, rfl⟩
          have hk_le : k ≤ q := Nat.lt_succ_iff.mp hk
          have hmul_le : k * minPeriod P ≤ q * minPeriod P := Nat.mul_le_mul_right _ hk_le
          have hba_eq : b - a = q * minPeriod P := by rw [hq, Nat.mul_comm]
          have hkb : a + k * minPeriod P ≤ b := by omega
          rw [hmemS]
          exact occursAt_of_isPeriod_between ha_occ hb_occ (isPeriod_minPeriod hP) hab_le
            (by omega) (a + k * minPeriod P) (Nat.le_add_right _ _) hkb
            ⟨k, by rw [Nat.add_sub_cancel_left, Nat.mul_comm]⟩ ⟨q, hq⟩
        · intro hiS
          have hai : a ≤ i := Finset.min'_le S i hiS
          have hib : i ≤ b := Finset.le_max' S i hiS
          obtain ⟨k, hk⟩ := hdvd_all i hiS
          have hkmul : minPeriod P * k ≤ minPeriod P * q := by omega
          have hkq : k ≤ q := Nat.le_of_mul_le_mul_left hkmul hp_pos
          refine ⟨k, Nat.lt_succ_of_le hkq, ?_⟩
          rw [Nat.mul_comm] at hk
          omega

/-- **Fact 2.1 (`\label{cor:progression}`, Corollary of Fine–Wilf)**:
for any nonempty pattern `P` and text `T`, the starting positions of occurrences of `P` in `T`
can be partitioned into at most `2 * |T| / |P| + 1` arithmetic progressions, each with common
difference `minPeriod P`. -/
theorem occurrences_arithProg_cover [DecidableEq α] {P T : List α} (hP : P ≠ []) :
    ∃ aps : List ArithProg,
      aps.length ≤ 2 * T.length / P.length + 1 ∧
      (∀ ap ∈ aps, ap.step = minPeriod P) ∧
      (∀ i, OccursAt P T i ↔ ∃ ap ∈ aps, ap.mem i) := by
  let B := (P.length + 1) / 2
  have hB : 0 < B := by
    have : 0 < P.length := List.length_pos_iff.mpr hP
    omega
  let numBlocks := T.length / B + 1
  have hblocks_bound : numBlocks ≤ 2 * T.length / P.length + 1 := by
    have hPpos : 0 < P.length := List.length_pos_iff.mpr hP
    have h2B : P.length ≤ 2 * B := by omega
    have hmul : T.length / B * P.length ≤ 2 * T.length := by
      calc T.length / B * P.length ≤ T.length / B * (2 * B) := Nat.mul_le_mul_left _ h2B
        _ = 2 * (T.length / B * B) := by ring
        _ ≤ 2 * T.length := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self T.length B)
    have hdiv : T.length / B ≤ 2 * T.length / P.length :=
      (Nat.le_div_iff_mul_le hPpos).mpr hmul
    omega
  have hblock : ∀ k : Fin numBlocks,
      ∃ ap : ArithProg, ap.step = minPeriod P ∧
        ∀ i, ap.mem i ↔ k.1 * B ≤ i ∧ i < (k.1 + 1) * B ∧ OccursAt P T i := fun k =>
    occsInRange_arithProg_of_short hP (lo := k.1 * B) (hi := (k.1 + 1) * B) (by
      have : (k.1 + 1) * B - k.1 * B = B := by rw [Nat.succ_mul, Nat.add_sub_cancel_left]
      omega)
  choose f hf_step hf_mem using hblock
  let aps := List.ofFn f
  refine ⟨aps, ?_, ?_, ?_⟩
  · simp only [aps, List.length_ofFn]; exact hblocks_bound
  · intro ap hap
    simp only [aps, List.mem_ofFn] at hap
    obtain ⟨k, rfl⟩ := hap
    exact hf_step k
  · intro i
    constructor
    · intro hi
      have hilt : i < numBlocks * B := by
        have hlt : i ≤ T.length := by have := hi.1; omega
        have hdm := Nat.lt_div_mul_add (a := T.length) hB
        simp only [numBlocks, Nat.succ_mul]
        omega
      let k : Fin numBlocks := ⟨i / B, (Nat.div_lt_iff_lt_mul hB).mpr hilt⟩
      refine ⟨f k, ?_, ?_⟩
      · simp only [aps, List.mem_ofFn]; exact ⟨k, rfl⟩
      · rw [hf_mem k]
        refine ⟨?_, ?_, hi⟩
        · exact Nat.div_mul_le_self i B
        · have hdm := Nat.lt_div_mul_add (a := i) hB
          simp only [k, Nat.succ_mul]
          omega
    · rintro ⟨ap, hap, hmem⟩
      simp only [aps, List.mem_ofFn] at hap
      obtain ⟨k, rfl⟩ := hap
      exact ((hf_mem k i).mp hmem).2.2

end ArithProgressions

section LCEAndLCS

variable {α : Type u}

/-- Longest common extension (prefix) `LCE_S(i, j)`: length of the longest common prefix of
`S.drop i` and `S.drop j`. -/
@[expose] def lce [DecidableEq α] (S : List α) (i j : ℕ) : ℕ :=
  List.lcpLen (S.drop i) (S.drop j)

/-- Longest common suffix `LCE^R_S(i, j)`: length of the longest common suffix of `S.take i` and
`S.take j`. -/
@[expose] def lceRev [DecidableEq α] (S : List α) (i j : ℕ) : ℕ :=
  List.lcpLen (S.take i).reverse (S.take j).reverse

/-- Longest common prefix of suffixes of two strings `S` and `T`. -/
@[expose] def lcpTwo [DecidableEq α] (S T : List α) (i j : ℕ) : ℕ :=
  List.lcpLen (S.drop i) (T.drop j)

/-- Longest common suffix of prefixes of two strings `S` and `T`. -/
@[expose] def lcsufTwo [DecidableEq α] (S T : List α) (i j : ℕ) : ℕ :=
  List.lcpLen (S.take i).reverse (T.take j).reverse

theorem le_lcpTwo_iff [DecidableEq α] {S T : List α} {i j k : ℕ}
    (hi : i ≤ S.length) (hj : j ≤ T.length) :
    k ≤ lcpTwo S T i j ↔
      i + k ≤ S.length ∧ j + k ≤ T.length ∧ slice S i (i + k) = slice T j (j + k) := by
  simp only [lcpTwo, List.le_lcpLen_iff, List.length_drop, slice, Nat.add_sub_cancel_left]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, by omega, h3⟩

theorem le_lce_iff [DecidableEq α] {S : List α} {i j k : ℕ}
    (hi : i ≤ S.length) (hj : j ≤ S.length) :
    k ≤ lce S i j ↔
      i + k ≤ S.length ∧ j + k ≤ S.length ∧ slice S i (i + k) = slice S j (j + k) :=
  le_lcpTwo_iff hi hj

theorem le_lcsufTwo_iff [DecidableEq α] {S T : List α} {i j k : ℕ}
    (hi : i ≤ S.length) (hj : j ≤ T.length) :
    k ≤ lcsufTwo S T i j ↔
      k ≤ i ∧ k ≤ j ∧ slice S (i - k) i = slice T (j - k) j := by
  simp only [lcsufTwo, List.le_lcpLen_iff, List.length_reverse, List.length_take]
  have hmin1 : min i S.length = i := min_eq_left hi
  have hmin2 : min j T.length = j := min_eq_left hj
  rw [hmin1, hmin2]
  constructor
  · rintro ⟨hki, hkj, htake⟩
    refine ⟨hki, hkj, ?_⟩
    apply slice_eq_of_getElem? (by omega)
    intro m hm
    have hm' : k - 1 - m < k := by omega
    have hget := congrArg (fun l => l[k - 1 - m]?) htake
    rw [List.getElem?_take, List.getElem?_take, ite_eq_left hm', ite_eq_left hm',
      List.getElem?_reverse (by rw [List.length_take, hmin1]; omega),
      List.getElem?_reverse (by rw [List.length_take, hmin2]; omega),
      List.length_take, hmin1, List.length_take, hmin2,
      List.getElem?_take, List.getElem?_take,
      ite_eq_left (by omega), ite_eq_left (by omega)] at hget
    have e1 : i - 1 - (k - 1 - m) = i - k + m := by omega
    have e2 : j - 1 - (k - 1 - m) = j - k + m := by omega
    rwa [e1, e2] at hget
  · rintro ⟨hki, hkj, hslice⟩
    refine ⟨hki, hkj, ?_⟩
    apply List.ext_getElem?
    intro m
    rw [List.getElem?_take, List.getElem?_take]
    split_ifs with hm
    · rw [List.getElem?_reverse (by rw [List.length_take, hmin1]; omega),
        List.getElem?_reverse (by rw [List.length_take, hmin2]; omega),
        List.length_take, hmin1, List.length_take, hmin2,
        List.getElem?_take, List.getElem?_take,
        ite_eq_left (by omega), ite_eq_left (by omega)]
      have hget := congrArg (fun l => l[k - 1 - m]?) hslice
      rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)] at hget
      have e1 : i - 1 - m = i - k + (k - 1 - m) := by omega
      have e2 : j - 1 - m = j - k + (k - 1 - m) := by omega
      rw [e1, e2]
      exact hget
    · rfl

theorem le_lceRev_iff [DecidableEq α] {S : List α} {i j k : ℕ}
    (hi : i ≤ S.length) (hj : j ≤ S.length) :
    k ≤ lceRev S i j ↔
      k ≤ i ∧ k ≤ j ∧ slice S (i - k) i = slice S (j - k) j :=
  le_lcsufTwo_iff hi hj

/-- Predicate stating that `S` and `T` share a common contiguous substring of length `k`. -/
@[expose] def HasCommonSubstring (S T : List α) (k : ℕ) : Prop :=
  ∃ u : List α, u.length = k ∧ u <:+: S ∧ u <:+: T

instance [DecidableEq α] (S T : List α) (k : ℕ) : Decidable (HasCommonSubstring S T k) :=
  decidable_of_iff
    ((List.range (S.length + 1)).any fun i =>
      (List.range (T.length + 1)).any fun j =>
        decide (i + k ≤ S.length ∧ j + k ≤ T.length ∧ slice S i (i + k) = slice T j (j + k)))
    (by
      simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨i, _, j, _, hi, hj, hslice⟩
        refine ⟨slice S i (i + k), ?_, slice_isInfix S i (i + k), ?_⟩
        · rw [slice_length S hi]; omega
        · rw [hslice]; exact slice_isInfix T j (j + k)
      · rintro ⟨u, rfl, hS, hT⟩
        obtain ⟨i, hi⟩ := isInfix_iff_exists_occursAt.mp hS
        obtain ⟨j, hj⟩ := isInfix_iff_exists_occursAt.mp hT
        refine ⟨i, by have := hi.1; omega, j, by have := hj.1; omega, hi.1, hj.1, ?_⟩
        rw [hi.2, hj.2])

/-- Length `LCS(S, T)` of a longest common contiguous substring of `S` and `T`. -/
@[expose] def lcsLen [DecidableEq α] (S T : List α) : ℕ :=
  ((Finset.range (min S.length T.length + 1)).filter (HasCommonSubstring S T)).max'
    (by
      refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), ?_⟩⟩
      exact ⟨[], rfl, ⟨[], S, by simp⟩, ⟨[], T, by simp⟩⟩)

theorem hasCommonSubstring_lcsLen [DecidableEq α] (S T : List α) :
    HasCommonSubstring S T (lcsLen S T) := by
  have hmem := Finset.max'_mem
    ((Finset.range (min S.length T.length + 1)).filter (HasCommonSubstring S T))
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),
      [], rfl, ⟨[], S, by simp⟩, ⟨[], T, by simp⟩⟩⟩
  exact (Finset.mem_filter.mp hmem).2

theorem le_lcsLen_of_hasCommonSubstring [DecidableEq α] {S T : List α} {k : ℕ}
    (h : HasCommonSubstring S T k) : k ≤ lcsLen S T := by
  obtain ⟨u, rfl, hS, hT⟩ := h
  have hleS : u.length ≤ S.length := List.IsInfix.length_le hS
  have hleT : u.length ≤ T.length := List.IsInfix.length_le hT
  have hlt : u.length < min S.length T.length + 1 := by omega
  exact Finset.le_max'
    ((Finset.range (min S.length T.length + 1)).filter (HasCommonSubstring S T))
    u.length
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, u, rfl, hS, hT⟩)

theorem le_lcsLen_iff [DecidableEq α] {S T : List α} {k : ℕ} :
    k ≤ lcsLen S T ↔ HasCommonSubstring S T k := by
  constructor
  · intro hk
    obtain ⟨u, hlen, hS, hT⟩ := hasCommonSubstring_lcsLen S T
    refine ⟨u.take k, by simp [hlen, hk], ?_, ?_⟩
    · exact (List.take_prefix k u).isInfix.trans hS
    · exact (List.take_prefix k u).isInfix.trans hT
  · exact le_lcsLen_of_hasCommonSubstring

theorem lcsLen_le_left [DecidableEq α] (S T : List α) : lcsLen S T ≤ S.length := by
  obtain ⟨u, hlen, hS, _⟩ := hasCommonSubstring_lcsLen S T
  rw [← hlen]
  exact List.IsInfix.length_le hS

theorem lcsLen_le_right [DecidableEq α] (S T : List α) : lcsLen S T ≤ T.length := by
  obtain ⟨u, hlen, _, hT⟩ := hasCommonSubstring_lcsLen S T
  rw [← hlen]
  exact List.IsInfix.length_le hT

theorem lcsLen_comm [DecidableEq α] (S T : List α) : lcsLen S T = lcsLen T S := by
  apply le_antisymm
  · obtain ⟨u, hlen, hS, hT⟩ := hasCommonSubstring_lcsLen S T
    exact le_lcsLen_of_hasCommonSubstring ⟨u, hlen, hT, hS⟩
  · obtain ⟨u, hlen, hT, hS⟩ := hasCommonSubstring_lcsLen T S
    exact le_lcsLen_of_hasCommonSubstring ⟨u, hlen, hS, hT⟩

end LCEAndLCS

section Rotations

variable {α : Type u}

/-- `IsRotationOcc P T i` holds when some cyclic rotation `P.rotate Δ` (`Δ < |P|`, or `Δ = 0`
when `P = []`) occurs in `T` at starting position `i`. -/
@[expose] def IsRotationOcc (P T : List α) (i : ℕ) : Prop :=
  ∃ Δ, Δ ≤ P.length ∧ (P ≠ [] → Δ < P.length) ∧ OccursAt (P.rotate Δ) T i

instance [DecidableEq α] (P T : List α) (i : ℕ) : Decidable (IsRotationOcc P T i) :=
  decidable_of_iff
    ((List.range (P.length + 1)).any fun Δ =>
      decide ((P ≠ [] → Δ < P.length) ∧ OccursAt (P.rotate Δ) T i))
    (by
      simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨Δ, hΔ, h1, h2⟩; exact ⟨Δ, Nat.lt_succ_iff.mp hΔ, h1, h2⟩
      · rintro ⟨Δ, hΔ, h1, h2⟩; exact ⟨Δ, Nat.lt_succ_of_le hΔ, h1, h2⟩)

theorem rotate_eq_slice_append (P : List α) {Δ : ℕ} (hΔ : Δ ≤ P.length) :
    P.rotate Δ = slice (P ++ P) Δ (Δ + P.length) := by
  apply List.ext_getElem?
  intro k
  rw [slice_getElem?, Nat.add_sub_cancel_left]
  by_cases hk : k < P.length
  · rw [ite_eq_left hk]
    have hrot_len : (P.rotate Δ).length = P.length := List.length_rotate P Δ
    rw [List.getElem?_eq_getElem (by omega), List.getElem_rotate]
    by_cases h1 : Δ + k < P.length
    · rw [List.getElem?_append_left h1, List.getElem?_eq_getElem h1]
      congr 1
      have : (k + Δ) % P.length = Δ + k := by
        rw [Nat.add_comm k Δ]
        exact Nat.mod_eq_of_lt h1
      simp [this]
    · have h2 : Δ + k - P.length < P.length := by omega
      rw [List.getElem?_append_right (by omega), List.getElem?_eq_getElem h2]
      congr 1
      have : (k + Δ) % P.length = Δ + k - P.length := by
        have heq : k + Δ = P.length + (Δ + k - P.length) := by omega
        rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt h2]
      simp [this]
  · rw [ite_eq_right hk]
    exact List.getElem?_eq_none (by rw [List.length_rotate]; omega)

theorem isRotationOcc_iff_occursAt_append {P T : List α} (hP : P ≠ []) {i : ℕ} :
    IsRotationOcc P T i ↔
      i + P.length ≤ T.length ∧
      ∃ Δ < P.length, slice T i (i + P.length) = slice (P ++ P) Δ (Δ + P.length) := by
  constructor
  · rintro ⟨Δ, _, hlt, hocc⟩
    have hΔ : Δ < P.length := hlt hP
    rw [OccursAt, List.length_rotate, rotate_eq_slice_append P (le_of_lt hΔ)] at hocc
    exact ⟨hocc.1, Δ, hΔ, hocc.2⟩
  · rintro ⟨hle, Δ, hΔ, hslice⟩
    refine ⟨Δ, le_of_lt hΔ, fun _ => hΔ, ?_⟩
    rw [OccursAt, List.length_rotate, rotate_eq_slice_append P (le_of_lt hΔ)]
    exact ⟨hle, hslice⟩

end Rotations

end Papers.arxiv_2404_17502
