module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Solon P. Pissis, "Optimal prefix-suffix
   queries with applications", arXiv:2411.03784, https://arxiv.org/abs/2411.03784. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.KMP.Basic
public import CslibFrontier.Algorithms.Lean.ZFunction.Basic
public import CslibFrontier.Foundations.Data.List.CommonPrefix

import Mathlib.Data.Nat.GCD.Basic

/-!
# Combinatorics of Prefix-Suffix Occurrences

This module formalizes the string-combinatorial foundations and structural characterization of
prefix-suffix queries from Solon P. Pissis, *Optimal prefix-suffix queries with applications*
(`arXiv:2411.03784`, Sections 1–2, `main.tex:75-177`).

## Main definitions

* `Papers.arxiv_2411_03784.IsOccurrence`: `P` occurs in `T` at starting position `pos`.
* `Papers.arxiv_2411_03784.IsPeriodic`: `P` is nonempty and `2 * minPeriod P ≤ P.length`.
* `Papers.arxiv_2411_03784.prefSufString`: the concatenated string `T[0..i] T[j..n-1]`.
* `Papers.arxiv_2411_03784.CompactAP`: constant-size `(start, step, count)` encoding of an
  arithmetic progression of occurrence positions.
* `Papers.arxiv_2411_03784.lcsLen`: length of the longest common suffix of two lists.
* `Papers.arxiv_2411_03784.prefSufCompact`: closed-form `CompactAP` encoding of all occurrences
  of `T` in `T[0..i] T[j..n-1]`.

## Main results

* `Papers.arxiv_2411_03784.border_of_isPeriod`,
  `Papers.arxiv_2411_03784.maxBorderLen_eq_length_sub_minPeriod` (Fact 2, `fct:per`,
  `main.tex:98-100`).
* `Papers.arxiv_2411_03784.isPeriod_gcd_of_add_le` (Lemma 1, Periodicity Lemma,
  `lem:periodicity`, `main.tex:105-108`).
* `Papers.arxiv_2411_03784.occurrences_isArithmeticProgression_of_length_lt_two_mul` (Fact 1,
  `main.tex:75-77`).
* `Papers.arxiv_2411_03784.overlap_length_eq` (Claim 1, `clm:len`, `main.tex:123-125`).
* `Papers.arxiv_2411_03784.exists_interior_occurrence_iff` (Lemma 2, `lem:main_lemma`,
  `main.tex:112-114`).
* `Papers.arxiv_2411_03784.prefSuf_occurrences_of_periodic` (Corollary 1, `cor:compact`,
  `main.tex:149-151`).
* `Papers.arxiv_2411_03784.prefSuf_prefix_occ_iff_lcp`,
  `Papers.arxiv_2411_03784.prefSuf_suffix_occ_iff_lcs`,
  `Papers.arxiv_2411_03784.prefSuf_prefix_occ_iff_zReverse`,
  `Papers.arxiv_2411_03784.prefSuf_suffix_occ_iff_zFunction` (`main.tex:164-166`).
* `Papers.arxiv_2411_03784.mem_prefSufCompact_iff`: exact `O(1)`-size representation of all
  occurrences of `T` in `T[0..i] T[j..n-1]` for all `i, j < T.length`.
* `Papers.arxiv_2411_03784.remark_aperiodic_prefix_and_suffix` (Remark 1, `main.tex:168-172`).
-/

public section

namespace Papers.arxiv_2411_03784

open Cslib.Algorithms.Lean.KMP
open Cslib.Algorithms.Lean.ZFunction

/-! ## Core definitions -/

/-- `P` occurs as a contiguous substring of `T` starting at position `pos`. -/
def IsOccurrence {α : Type*} (P T : List α) (pos : ℕ) : Prop :=
  pos + P.length ≤ T.length ∧ P <+: T.drop pos

/-- A nonempty string `P` is periodic if its smallest period satisfies `per(P) ≤ |P| / 2`. -/
def IsPeriodic {α : Type*} [DecidableEq α] (P : List α) : Prop :=
  0 < P.length ∧ 2 * minPeriod P ≤ P.length

/-- The query string `T' = T[0..i] T[j..n-1]` for a prefix-suffix query `(i, j)`. -/
def prefSufString {α : Type*} (T : List α) (i j : ℕ) : List α :=
  T.take (i + 1) ++ T.drop j

/-- Constant-size representation of a finite arithmetic progression
`{start + k * step | k < count}`. -/
@[ext]
structure CompactAP where
  /-- First element of the progression (ignored when `count = 0`). -/
  start : ℕ
  /-- Common difference between consecutive elements. -/
  step : ℕ
  /-- Number of elements in the progression. -/
  count : ℕ
  deriving DecidableEq, Repr

/-- Membership in the finite arithmetic progression represented by `ap`. -/
def CompactAP.Mem (ap : CompactAP) (pos : ℕ) : Prop :=
  ∃ k < ap.count, pos = ap.start + k * ap.step

/-- Decoded list of positions represented by `ap`. -/
def CompactAP.toList (ap : CompactAP) : List ℕ :=
  (List.range ap.count).map fun k ↦ ap.start + k * ap.step

/-- Length of the longest common suffix of `u` and `v`. -/
def lcsLen {α : Type*} [DecidableEq α] (u v : List α) : ℕ :=
  List.lcpLen u.reverse v.reverse

/-! ## Basic API for occurrences, `prefSufString`, and `CompactAP` -/

/-- Characterization of `IsOccurrence` as length bound plus prefix of `T.drop pos`. -/
theorem isOccurrence_iff {α : Type*} {P T : List α} {pos : ℕ} :
    IsOccurrence P T pos ↔ pos + P.length ≤ T.length ∧ P <+: T.drop pos := by
  rfl

/-- Elementwise characterization of `IsOccurrence`. -/
theorem isOccurrence_iff_getElem {α : Type*} {P T : List α} {pos : ℕ} :
    IsOccurrence P T pos ↔
      ∃ hlen : pos + P.length ≤ T.length,
        ∀ (k : ℕ) (hk : k < P.length), T[pos + k]'(by omega) = P[k]'hk := by
  unfold IsOccurrence
  constructor
  · rintro ⟨hlen, hpref⟩
    refine ⟨hlen, fun k hk ↦ ?_⟩
    obtain ⟨t, ht⟩ := hpref
    have hdrop : (T.drop pos)[k]'(by simp only [List.length_drop]; omega) = P[k]'hk := by
      have : (P ++ t)[k]'(by simp only [List.length_append]; omega) = P[k]'hk :=
        List.getElem_append_left hk
      simpa only [ht] using this
    simpa only [List.getElem_drop] using hdrop
  · rintro ⟨hlen, hget⟩
    refine ⟨hlen, ?_⟩
    rw [List.prefix_iff_eq_take]
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop]
      omega
    · intro k hk1 hk2
      simp only [List.getElem_take, List.getElem_drop]
      exact (hget k hk1).symm

/-- Definition equation of `prefSufString`. -/
theorem prefSufString_eq {α : Type*} (T : List α) (i j : ℕ) :
    prefSufString T i j = T.take (i + 1) ++ T.drop j := by
  rfl

/-- Exact length of `prefSufString T i j` when `i < T.length` and `j ≤ i`. -/
theorem length_prefSufString {α : Type*} {T : List α} {i j : ℕ}
    (hi : i < T.length) (hij : j ≤ i) :
    (prefSufString T i j).length = T.length + (i - j + 1) := by
  unfold prefSufString
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

/-- Length of `prefSufString T i j` for any `i < T.length` and `j ≤ T.length`. -/
theorem length_prefSufString_of_lt {α : Type*} {T : List α} {i j : ℕ}
    (hi : i < T.length) (hj : j ≤ T.length) :
    (prefSufString T i j).length = i + 1 + (T.length - j) := by
  unfold prefSufString
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

/-- Indexing into `prefSufString T i j` in the prefix half `k ≤ i`. -/
theorem getElem_prefSufString_left {α : Type*} {T : List α} {i j k : ℕ}
    (hi : i < T.length) (hk : k ≤ i) (h : k < (prefSufString T i j).length) :
    (prefSufString T i j)[k]'h = T[k]'(by omega) := by
  dsimp only [prefSufString] at h ⊢
  have hlen : (T.take (i + 1)).length = i + 1 := by simp only [List.length_take]; omega
  rw [List.getElem_append_left (by omega)]
  simp only [List.getElem_take]

/-- Indexing into `prefSufString T i j` in the suffix half `i < k`. -/
theorem getElem_prefSufString_right {α : Type*} {T : List α} {i j k : ℕ}
    (hi : i < T.length) (hk : i < k) (h : k < (prefSufString T i j).length) :
    (prefSufString T i j)[k]'h = T[j + (k - (i + 1))]'(by
      unfold prefSufString at h
      simp only [List.length_append, List.length_take, List.length_drop] at h
      omega) := by
  dsimp only [prefSufString] at h ⊢
  have hlen : (T.take (i + 1)).length = i + 1 := by simp only [List.length_take]; omega
  rw [List.getElem_append_right (by omega)]
  simp only [List.getElem_drop, hlen]

/-- When `j = i + 1`, `prefSufString T i j` equals `T`. -/
theorem prefSufString_eq_self {α : Type*} {T : List α} {i : ℕ} :
    prefSufString T i (i + 1) = T :=
  List.take_append_drop (i + 1) T

/-- Characterization of `CompactAP.Mem`. -/
theorem CompactAP.mem_iff (ap : CompactAP) (pos : ℕ) :
    ap.Mem pos ↔ ∃ k < ap.count, pos = ap.start + k * ap.step := by
  rfl

/-- Membership in `CompactAP.toList` matches `CompactAP.Mem`. -/
theorem CompactAP.mem_toList_iff (ap : CompactAP) (pos : ℕ) :
    pos ∈ ap.toList ↔ ap.Mem pos := by
  unfold CompactAP.toList CompactAP.Mem
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, hk, rfl⟩

/-- Length of `CompactAP.toList`. -/
@[simp]
theorem CompactAP.length_toList (ap : CompactAP) : ap.toList.length = ap.count := by
  simp only [CompactAP.toList, List.length_map, List.length_range]

/-- When `ap.step > 0`, `CompactAP.toList` is strictly increasing. -/
theorem CompactAP.pairwise_lt_toList {ap : CompactAP} (hstep : 0 < ap.step) :
    ap.toList.Pairwise (· < ·) := by
  unfold CompactAP.toList
  rw [List.pairwise_map]
  refine List.pairwise_lt_range.imp fun {a b} hab ↦ ?_
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hab hstep) ap.start

/-- When `ap.step > 0`, `CompactAP.toList` has no duplicates. -/
theorem CompactAP.nodup_toList {ap : CompactAP} (hstep : 0 < ap.step) :
    ap.toList.Nodup :=
  (ap.pairwise_lt_toList hstep).imp ne_of_lt

/-! ## Fact 2 (`fct:per`) and Lemma 1 (`lem:periodicity`, Periodicity Lemma) -/

/-- **Fact 2** (`fct:per`, `main.tex:98-100`, part 1): For every period `p` (`0 < p ≤ |P|`) of a
string `P`, there is a proper border of `P` of length `|P| - p`. -/
theorem border_of_isPeriod {α : Type*} {P : List α} {p : ℕ}
    (hp : 0 < p) (hple : p ≤ P.length) (hper : IsPeriod P p) :
    IsProperBorderLen P (P.length - p) := by
  rw [isProperBorderLen_iff_isPeriod]
  exact ⟨by omega, by rwa [Nat.sub_sub_self hple]⟩

/-- **Fact 2** (`fct:per`, `main.tex:98-100`, part 2): The longest proper border of `P` has length
`|P| - per(P)`. -/
theorem maxBorderLen_eq_length_sub_minPeriod {α : Type*} [DecidableEq α] (P : List α) :
    maxBorderLen P = P.length - minPeriod P := by
  have h := minPeriod_add_maxBorderLen P
  omega

/-- Characters at positions congruent modulo a period `p` agree throughout `w`. -/
theorem getElem_eq_mod_of_isPeriod {α : Type*} {w : List α} {p : ℕ}
    (hp : 0 < p) (hper : IsPeriod w p) {i : ℕ} (hi : i < w.length) :
    w[i]'hi = w[i % p]'(Nat.lt_of_le_of_lt (Nat.mod_le i p) hi) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hlt : i < p
    · simp only [Nat.mod_eq_of_lt hlt]
    · have hge : p ≤ i := Nat.le_of_not_lt hlt
      have h1 : w[i - p]'(by omega) = w[i]'hi := by
        simpa only [Nat.sub_add_cancel hge] using hper (i - p) (by omega)
      have h2 := ih (i - p) (by omega) (by omega)
      rw [← h1, h2]
      congr 1
      exact (Nat.mod_eq_sub_mod hge).symm

/-- Characters at any two indices `i, j < |w|` with `i % p = j % p` agree when `p` is a period
of `w`. -/
theorem getElem_eq_of_isPeriod_of_mod_eq {α : Type*} {w : List α} {p : ℕ}
    (hp : 0 < p) (hper : IsPeriod w p) {i j : ℕ} (hi : i < w.length) (hj : j < w.length)
    (hmod : i % p = j % p) :
    w[i]'hi = w[j]'hj := by
  rw [getElem_eq_mod_of_isPeriod hp hper hi, getElem_eq_mod_of_isPeriod hp hper hj]
  congr 1

/-- **Lemma 1** (`lem:periodicity`, `main.tex:105-108`, Periodicity Lemma):
If `p` and `q` are both periods of a string `P` and `p + q ≤ |P|`, then `gcd(p, q)` is a period
of `P`. -/
theorem isPeriod_gcd_of_add_le {α : Type*} {P : List α} {p q : ℕ}
    (hp : IsPeriod P p) (hq : IsPeriod P q) (hle : p + q ≤ P.length) :
    IsPeriod P (Nat.gcd p q) := by
  suffices ∀ s a b, a + b = s → IsPeriod P a → IsPeriod P b → a + b ≤ P.length →
      IsPeriod P (Nat.gcd a b) from this (p + q) p q rfl hp hq hle
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro a b hs ha hb hle'
    rcases Nat.eq_zero_or_pos a with rfl | ha_pos
    · simpa only [Nat.gcd_zero_left] using hb
    rcases Nat.eq_zero_or_pos b with rfl | hb_pos
    · simpa only [Nat.gcd_zero_right] using ha
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have hsub : IsPeriod P (b - a) := by
        intro i hi
        by_cases hia : a ≤ i
        · have h1 : P[i - a]'(by omega) = P[i]'(by omega) := by
            simpa only [Nat.sub_add_cancel hia] using ha (i - a) (by omega)
          have h2 : P[i - a]'(by omega) = P[i + (b - a)]'hi := by
            simpa only [show i - a + b = i + (b - a) by omega] using hb (i - a) (by omega)
          exact h1.symm.trans h2
        · have h1 : P[i]'(by omega) = P[i + b]'(by omega) := hb i (by omega)
          have h2 : P[i + (b - a)]'hi = P[i + b]'(by omega) := by
            simpa only [show i + (b - a) + a = i + b by omega] using ha (i + (b - a)) (by omega)
          exact h1.trans h2.symm
      have hgcd : Nat.gcd a b = Nat.gcd a (b - a) := by
        rw [Nat.gcd_sub_self_right hlt.le]
      rw [hgcd]
      exact ih (a + (b - a)) (by omega) a (b - a) rfl ha hsub (by omega)
    · simpa only [Nat.gcd_self] using ha
    · have hsub : IsPeriod P (a - b) := by
        intro i hi
        by_cases hib : b ≤ i
        · have h1 : P[i - b]'(by omega) = P[i]'(by omega) := by
            simpa only [Nat.sub_add_cancel hib] using hb (i - b) (by omega)
          have h2 : P[i - b]'(by omega) = P[i + (a - b)]'hi := by
            simpa only [show i - b + a = i + (a - b) by omega] using ha (i - b) (by omega)
          exact h1.symm.trans h2
        · have h1 : P[i]'(by omega) = P[i + a]'(by omega) := ha i (by omega)
          have h2 : P[i + (a - b)]'hi = P[i + a]'(by omega) := by
            simpa only [show i + (a - b) + b = i + a by omega] using hb (i + (a - b)) (by omega)
          exact h1.trans h2.symm
      have hgcd : Nat.gcd a b = Nat.gcd (a - b) b := by
        rw [Nat.gcd_sub_self_left hgt.le]
      rw [hgcd]
      exact ih ((a - b) + b) (by omega) (a - b) b rfl hsub hb (by omega)

/-- Cancellation of addition modulo `g` on canonical residues `< g`. -/
theorem mod_add_cancel_left {g c x y : ℕ} (hx : x < g) (hy : y < g)
    (h : (c + x) % g = (c + y) % g) : x = y := by
  have hg : 0 < g := by omega
  have hc : c % g < g := Nat.mod_lt c hg
  have h1 : (c % g + x) % g = (c % g + y) % g := by
    have hL : (c % g + x) % g = (c + x) % g := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hR : (c % g + y) % g = (c + y) % g := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hL, hR, h]
  have hmod_ge : ∀ u, g ≤ u → u < 2 * g → u % g = u - g := fun u hu1 hu2 ↦ by
    rw [Nat.mod_eq_sub_mod hu1, Nat.mod_eq_of_lt (by omega)]
  by_cases c1 : c % g + x < g <;> by_cases c2 : c % g + y < g
  · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at h1; omega
  · rw [Nat.mod_eq_of_lt c1, hmod_ge (c % g + y) (by omega) (by omega)] at h1; omega
  · rw [hmod_ge (c % g + x) (by omega) (by omega), Nat.mod_eq_of_lt c2] at h1; omega
  · rw [hmod_ge (c % g + x) (by omega) (by omega),
      hmod_ge (c % g + y) (by omega) (by omega)] at h1
    omega

/-- If `w` has period `p` and a contiguous block `[a, b)` of length `≥ p` inside `w` has period
`g` with `g ∣ p` (`0 < g`), then the entire string `w` has period `g`. -/
private theorem isPeriod_of_block_isPeriod {α : Type*} {w : List α} {p g a b : ℕ}
    (hg : 0 < g) (hdvd : g ∣ p) (hp : 0 < p) (hper : IsPeriod w p)
    (hab : a + p ≤ b) (hb : b ≤ w.length)
    (hblock : ∀ (i : ℕ) (h : a + i + g < b),
      w[a + i]'(by omega) = w[a + i + g]'(by omega)) :
    IsPeriod w g := by
  have hg_le_p : g ≤ p := Nat.le_of_dvd hp hdvd
  have hblock_mod : ∀ (r : ℕ) (hr : r < p),
      w[a + r]'(by omega) = w[a + r % g]'(by
        have := Nat.mod_lt r hg
        omega) := by
    intro r hr
    induction r using Nat.strongRecOn with
    | ind r ih =>
      by_cases hrg : r < g
      · simp only [Nat.mod_eq_of_lt hrg]
      · have hge : g ≤ r := Nat.le_of_not_lt hrg
        have hstep : w[a + (r - g)]'(by omega) = w[a + r]'(by omega) := by
          simpa only [show a + (r - g) + g = a + r by omega] using
            hblock (r - g) (by omega)
        have hrec := ih (r - g) (by omega) (by omega)
        rw [← hstep, hrec]
        congr 2
        exact (Nat.mod_eq_sub_mod hge).symm
  have hshift : ∀ (x : ℕ) (hx : x < w.length),
      ∃ (r : ℕ) (hr : r < p), (a + r) % p = x % p ∧ w[x]'hx = w[a + r]'(by omega) := by
    intro x hx
    let r := (x + p - a % p) % p
    have hr : r < p := Nat.mod_lt _ hp
    have hmod : (a + r) % p = x % p := by
      have ha_mod : a % p < p := Nat.mod_lt a hp
      calc (a + r) % p
          = (a % p + r % p) % p := Nat.add_mod a r p
        _ = (a % p + (x + p - a % p) % p) % p := by rw [Nat.mod_eq_of_lt hr]
        _ = (a % p + (x + p - a % p)) % p := by
            rw [Nat.add_mod (a % p) (x + p - a % p) p, Nat.mod_mod]
        _ = (x + p) % p := by congr 1; omega
        _ = x % p := Nat.add_mod_right x p
    exact ⟨r, hr, hmod, getElem_eq_of_isPeriod_of_mod_eq hp hper hx (by omega) hmod.symm⟩
  intro i hi
  obtain ⟨r1, hr1, hmod1, heq1⟩ := hshift i (by omega)
  obtain ⟨r2, hr2, hmod2, heq2⟩ := hshift (i + g) hi
  rw [heq1, heq2, hblock_mod r1 hr1, hblock_mod r2 hr2]
  congr 2
  have hmod1_g : (a + r1) % g = i % g := by
    have := congrArg (· % g) hmod1
    simpa only [Nat.mod_mod_of_dvd _ hdvd] using this
  have hmod2_g : (a + r2) % g = (i + g) % g := by
    have := congrArg (· % g) hmod2
    simpa only [Nat.mod_mod_of_dvd _ hdvd] using this
  have hsame : (a + r1) % g = (a + r2) % g := by
    rw [hmod1_g, hmod2_g, Nat.add_mod_right]
  have hsame' : (a + r1 % g) % g = (a + r2 % g) % g := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod a (r2 % g), Nat.mod_mod,
      ← Nat.add_mod]
    exact hsame
  exact mod_add_cancel_left (Nat.mod_lt r1 hg) (Nat.mod_lt r2 hg) hsame'

/-! ## Fact 1 (Plandowski–Rytter 1998) -/

/-- If `a < b` are occurrences of `X` in `Y` with `|Y| < 2 |X|`, and `g ∣ (b - a)` is a positive
period of `X` with `g < b - a`, then `a + g` is also an occurrence of `X` in `Y`. -/
private theorem occurrence_add_dvd_period {α : Type*} {X Y : List α} {a b g : ℕ}
    (hlen : Y.length < 2 * X.length) (ha : IsOccurrence X Y a) (hb : IsOccurrence X Y b)
    (hab : a < b) (hg_pos : 0 < g) (hg_lt : g < b - a) (hdvd : g ∣ (b - a))
    (hper : IsPeriod X g) :
    IsOccurrence X Y (a + g) := by
  rw [isOccurrence_iff_getElem] at ha hb ⊢
  obtain ⟨halen, haget⟩ := ha
  obtain ⟨hblen, hbget⟩ := hb
  refine ⟨by omega, fun k hk ↦ ?_⟩
  by_cases h1 : g + k < X.length
  · have hmod : (g + k) % g = k % g := by rw [Nat.add_comm, Nat.add_mod_right]
    have hY : Y[a + g + k]'(by omega) = X[g + k]'h1 := by
      simpa only [Nat.add_assoc] using haget (g + k) h1
    rw [hY]
    exact getElem_eq_of_isPeriod_of_mod_eq hg_pos hper h1 hk hmod
  · have hd_lt : b - a < X.length := by omega
    let k' := k - ((b - a) - g)
    have hk'_lt : k' < X.length := by omega
    have hY : Y[a + g + k]'(by omega) = X[k']'hk'_lt := by
      have hidx : a + g + k = b + k' := by omega
      simpa only [hidx] using hbget k' hk'_lt
    rw [hY]
    have hdvd' : g ∣ ((b - a) - g) := Nat.dvd_sub hdvd (dvd_refl g)
    obtain ⟨m, hm⟩ := hdvd'
    have hmod : k' % g = k % g := by
      have hk_eq : k = k' + g * m := by omega
      rw [hk_eq, Nat.add_mul_mod_self_left]
    exact getElem_eq_of_isPeriod_of_mod_eq hg_pos hper hk'_lt hk hmod

/-- A list whose consecutive differences all equal `d` is an arithmetic progression. -/
private theorem eq_map_range_of_const_step :
    ∀ (l : List ℕ) (s d : ℕ),
      (∀ (i : ℕ) (hi : i < l.length),
        l[i]'hi = if i = 0 then s else l[i - 1]'(by omega) + d) →
      l = (List.range l.length).map fun k ↦ s + k * d := by
  intro l s d hstep
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range]
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range]
    induction i with
    | zero =>
      simpa only [↓reduceIte, Nat.zero_mul, Nat.add_zero] using hstep 0 hi1
    | succ i ih =>
      have hcur := hstep (i + 1) hi1
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel] at hcur
      rw [hcur, ih (by omega) (by simp only [List.length_map, List.length_range]; omega),
        Nat.add_mul, Nat.one_mul]
      omega

/-- **Fact 1** (`main.tex:75-77`, Plandowski–Rytter 1998):
Let `X` and `Y` be strings with `|Y| < 2 |X|`. Then the set of occurrences (starting positions)
of `X` in `Y` forms a single arithmetic progression with strictly positive step. -/
theorem occurrences_isArithmeticProgression_of_length_lt_two_mul {α : Type*}
    (X Y : List α) (hlen : Y.length < 2 * X.length) :
    ∃ ap : CompactAP, 0 < ap.step ∧ ∀ pos, IsOccurrence X Y pos ↔ ap.Mem pos := by
  classical
  let occs : List ℕ := (List.range (Y.length + 1)).filter fun pos ↦ decide (IsOccurrence X Y pos)
  have hmem_occs : ∀ pos, pos ∈ occs ↔ IsOccurrence X Y pos := by
    intro pos
    simp only [occs, List.mem_filter, List.mem_range, decide_eq_true_eq, and_iff_right_iff_imp]
    intro hocc
    have := hocc.1
    omega
  have hsorted : occs.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hlt_adj : ∀ (i j : ℕ) (hi : i < occs.length) (hj : j < occs.length),
      i < j → occs[i]'hi < occs[j]'hj := by
    intro i j hi hj hij
    exact List.pairwise_iff_getElem.mp hsorted i j hi hj hij
  have hdiff_per : ∀ a b, IsOccurrence X Y a → IsOccurrence X Y b → a < b →
      IsPeriod X (b - a) := by
    intro a b ha hb hab
    rw [isOccurrence_iff_getElem] at ha hb
    obtain ⟨halen, haget⟩ := ha
    obtain ⟨hblen, hbget⟩ := hb
    intro i hi
    have h1 := haget (i + (b - a)) hi
    have h2 := hbget i (by omega)
    rw [← h2, ← h1]
    congr 1
    omega
  have hno_between : ∀ (i : ℕ) (hi : i + 1 < occs.length) (pos : ℕ),
      occs[i]'(by omega) < pos → pos < occs[i + 1]'hi → ¬ IsOccurrence X Y pos := by
    intro i hi pos hgt hlt hocc
    have hmem : pos ∈ occs := (hmem_occs pos).mpr hocc
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hmem
    by_cases hki : k ≤ i
    · have : occs[k]'hk ≤ occs[i]'(by omega) := by
        rcases Nat.eq_or_lt_of_le hki with rfl | hlt'
        · exact le_rfl
        · exact le_of_lt (hlt_adj k i hk (by omega) hlt')
      omega
    · have : occs[i + 1]'hi ≤ occs[k]'hk := by
        rcases Nat.eq_or_lt_of_le (show i + 1 ≤ k by omega) with rfl | hlt'
        · exact le_rfl
        · exact le_of_lt (hlt_adj (i + 1) k hi hk hlt')
      omega
  rcases Nat.lt_or_ge occs.length 2 with hsmall | hge2
  · rcases Nat.eq_zero_or_pos occs.length with hoccs0 | hoccs1
    · refine ⟨⟨0, 1, 0⟩, Nat.zero_lt_one, fun pos ↦ ?_⟩
      rw [← hmem_occs, List.eq_nil_iff_length_eq_zero.mpr hoccs0]
      simp [CompactAP.Mem]
    · have hoccs_eq1 : occs.length = 1 := by omega
      let s := occs[0]'hoccs1
      refine ⟨⟨s, 1, 1⟩, Nat.zero_lt_one, fun pos ↦ ?_⟩
      rw [← hmem_occs]
      constructor
      · intro hmem
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hmem
        have hk0 : k = 0 := by omega
        subst hk0
        exact ⟨0, by simp, by simp [s]⟩
      · rintro ⟨k, hk, rfl⟩
        simp only at hk
        have hk0 : k = 0 := by omega
        subst hk0
        simpa only [Nat.zero_mul, Nat.add_zero] using List.getElem_mem hoccs1
  · let s := occs[0]'(by omega)
    let d := occs[1]'(by omega) - occs[0]'(by omega)
    have hd_pos : 0 < d := by
      have := hlt_adj 0 1 (by omega) (by omega) (by omega)
      omega
    have hgap_eq : ∀ (i : ℕ) (hi : i + 2 < occs.length),
        occs[i + 1]'(by omega) - occs[i]'(by omega) =
          occs[i + 2]'hi - occs[i + 1]'(by omega) := by
      intro i hi
      let a := occs[i]'(by omega)
      let b := occs[i + 1]'(by omega)
      let c := occs[i + 2]'hi
      have ha : IsOccurrence X Y a := (hmem_occs a).mp (List.getElem_mem _)
      have hb : IsOccurrence X Y b := (hmem_occs b).mp (List.getElem_mem _)
      have hc : IsOccurrence X Y c := (hmem_occs c).mp (List.getElem_mem _)
      have hab : a < b := hlt_adj i (i + 1) (by omega) (by omega) (by omega)
      have hbc : b < c := hlt_adj (i + 1) (i + 2) (by omega) hi (by omega)
      have hper1 : IsPeriod X (b - a) := hdiff_per a b ha hb hab
      have hper2 : IsPeriod X (c - b) := hdiff_per b c hb hc hbc
      have hsum : (b - a) + (c - b) ≤ X.length := by
        have := hc.1
        omega
      let g := Nat.gcd (b - a) (c - b)
      have hg_per : IsPeriod X g := isPeriod_gcd_of_add_le hper1 hper2 hsum
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
      have hg_le1 : g ≤ b - a := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
      have hg_le2 : g ≤ c - b := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)
      have hg_eq1 : g = b - a := by
        by_contra hne
        have hlt1 : g < b - a := by omega
        have hmid := occurrence_add_dvd_period hlen ha hb hab hg_pos hlt1
          (Nat.gcd_dvd_left _ _) hg_per
        exact hno_between i (by omega) (a + g) (by omega) (by omega) hmid
      have hg_eq2 : g = c - b := by
        by_contra hne
        have hlt2 : g < c - b := by omega
        have hmid := occurrence_add_dvd_period hlen hb hc hbc hg_pos hlt2
          (Nat.gcd_dvd_right _ _) hg_per
        have hc_eq : occs[i + 1 + 1]'(by omega) = c := rfl
        exact hno_between (i + 1) hi (b + g) (by omega) (by rw [hc_eq]; omega) hmid
      omega
    have hstep : ∀ (i : ℕ) (hi : i < occs.length),
        occs[i]'hi = if i = 0 then s else occs[i - 1]'(by omega) + d := by
      intro i hi
      induction i with
      | zero => simp [s]
      | succ i ih =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        cases i with
        | zero =>
          have h01 := hlt_adj 0 1 (by omega) (by omega) (by omega)
          have h1eq : occs[0 + 1]'hi = occs[1]'(by omega) := rfl
          rw [h1eq]
          omega
        | succ j =>
          have hprev := ih (by omega)
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel] at hprev
          have hgap := hgap_eq j hi
          have hlt1 := hlt_adj j (j + 1) (by omega) (by omega) (by omega)
          have hlt2 := hlt_adj (j + 1) (j + 2) (by omega) hi (by omega)
          have h2eq : occs[j + 1 + 1]'hi = occs[j + 2]'hi := rfl
          rw [h2eq]
          omega
    have hoccs_form := eq_map_range_of_const_step occs s d hstep
    refine ⟨⟨s, d, occs.length⟩, hd_pos, fun pos ↦ ?_⟩
    rw [← hmem_occs]
    have hmem_map : pos ∈ occs ↔ pos ∈ (CompactAP.mk s d occs.length).toList := by
      conv_lhs => rw [hoccs_form]
      rfl
    rw [hmem_map]
    exact CompactAP.mem_toList_iff ⟨s, d, occs.length⟩ pos

/-! ## Claim 1 (`clm:len`), Lemma 2 (`lem:main_lemma`), and Corollary 1 (`cor:compact`) -/

/-- **Claim 1** (`clm:len`, `main.tex:123-125`):
For `T' = T[0..i] T[j..n-1]` with `i < |T|` and `j ≤ i`, and an occurrence `T'[j'..i'] = T`
(so `j' + |T| = i' + 1` and `i' < |T'|`), the overlap length `|F| = i - j + 1` satisfies
`|F| = j' + (|T'| - i' - 1)`. -/
theorem overlap_length_eq {α : Type*} (T : List α) {i j j' i' : ℕ}
    (hi : i < T.length) (hij : j ≤ i)
    (hlen : j' + T.length = i' + 1) (hi' : i' < (prefSufString T i j).length) :
    i - j + 1 = j' + ((prefSufString T i j).length - i' - 1) := by
  have hT' := length_prefSufString hi hij
  omega

/-- Forward implication of **Lemma 2** (`lem:main_lemma`, `main.tex:118-135`). -/
private theorem main_lemma_mp {α : Type*} [DecidableEq α] (T : List α) {i j pos : ℕ}
    (hi : i < T.length) (hij : j ≤ i)
    (hocc : IsOccurrence T (prefSufString T i j) pos)
    (hnot_pref : 0 < pos)
    (hnot_suf : pos + T.length < (prefSufString T i j).length) :
    IsPeriodic T ∧ minPeriod T < i - j + 1 ∧ (i - j + 1) % minPeriod T = 0 := by
  have hT'len : (prefSufString T i j).length = T.length + (i - j + 1) :=
    length_prefSufString hi hij
  set L := i - j + 1
  have hTpos : 0 < T.length := by omega
  have hpos_lt_L : pos < L := by omega
  set q := L - pos
  have hq_pos : 0 < q := by omega
  have hL_eq : pos + q = L := by omega
  obtain ⟨_, hocc_get⟩ := isOccurrence_iff_getElem.mp hocc
  -- Step 1: `T'[0 .. i + pos]` has period `pos`.
  have hper_left : ∀ (x : ℕ) (hx : x + pos ≤ i + pos),
      (prefSufString T i j)[x]'(by omega) = (prefSufString T i j)[x + pos]'(by omega) := by
    intro x hx
    have hx_le : x ≤ i := by omega
    rw [getElem_prefSufString_left hi hx_le (by omega)]
    have h1 := hocc_get x (by omega)
    have h1' : (prefSufString T i j)[x + pos]'(by omega) = T[x]'(by omega) := by
      simpa only [Nat.add_comm] using h1
    exact h1'.symm
  -- Step 2: `T'[j + pos .. T'.length - 1]` has period `q = L - pos`.
  have hper_right : ∀ (x : ℕ) (hx1 : j + pos ≤ x) (hx2 : x + q < (prefSufString T i j).length),
      (prefSufString T i j)[x]'(by omega) = (prefSufString T i j)[x + q]'hx2 := by
    intro x hx1 hx2
    have hgt : i < x + q := by omega
    rw [getElem_prefSufString_right hi hgt hx2]
    have hk_lt : x - pos < T.length := by omega
    have h1 := hocc_get (x - pos) hk_lt
    have h1' : (prefSufString T i j)[x]'(by omega) = T[x - pos]'hk_lt := by
      simpa only [show pos + (x - pos) = x by omega] using h1
    rw [h1']
    congr 1
    omega
  -- Step 3: `F = T[j..i]` (length `L`) has both periods `pos` and `q`.
  set F := (T.drop j).take L
  have hFlen : F.length = L := by
    simp only [F, List.length_take, List.length_drop]
    omega
  have hF_get : ∀ (k : ℕ) (hk : k < L), F[k]'(by omega) = T[j + k]'(by omega) := by
    intro k hk
    simp only [F, List.getElem_take, List.getElem_drop]
  have hF_left : ∀ (k : ℕ) (hk : k < L),
      F[k]'(by omega) = (prefSufString T i j)[j + k]'(by omega) := by
    intro k hk
    rw [hF_get k hk, getElem_prefSufString_left hi (by omega) (by omega)]
  have hF_right : ∀ (k : ℕ) (hk : k < L),
      F[k]'(by omega) = (prefSufString T i j)[i + 1 + k]'(by omega) := by
    intro k hk
    rw [hF_get k hk, getElem_prefSufString_right hi (by omega) (by omega)]
    congr 1
    omega
  have hF_per_pos : IsPeriod F pos := by
    intro k hk
    rw [hF_left k (by omega), hF_left (k + pos) (by omega)]
    simpa only [Nat.add_assoc] using hper_left (j + k) (by omega)
  have hF_per_q : IsPeriod F q := by
    intro k hk
    rw [hF_right k (by omega), hF_right (k + q) (by omega)]
    simpa only [Nat.add_assoc] using hper_right (i + 1 + k) (by omega) (by omega)
  -- Step 4: By Periodicity Lemma, `g = gcd(pos, q)` is a period of `F`.
  set g := Nat.gcd pos q
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left q hnot_pref
  have hg_dvd_pos : g ∣ pos := Nat.gcd_dvd_left pos q
  have hg_dvd_q : g ∣ q := Nat.gcd_dvd_right pos q
  have hg_dvd_L : g ∣ L := by
    rw [← hL_eq]
    exact Nat.dvd_add hg_dvd_pos hg_dvd_q
  have hF_per_g : IsPeriod F g :=
    isPeriod_gcd_of_add_le hF_per_pos hF_per_q (by omega)
  -- Step 5: `g` extends to `T'[0 .. i + pos]` and `T'[j + pos .. T'.length - 1]`.
  set S1 := (prefSufString T i j).take (i + pos + 1)
  have hS1_len : S1.length = i + pos + 1 := by
    simp only [S1, List.length_take]
    omega
  have hS1_per_pos : IsPeriod S1 pos := by
    intro x hx
    simp only [S1, List.getElem_take]
    exact hper_left x (by omega)
  have hS1_per_g : IsPeriod S1 g := by
    refine isPeriod_of_block_isPeriod hg_pos hg_dvd_pos hnot_pref hS1_per_pos
      (a := j) (b := i + 1) (by omega) (by omega) fun k hk ↦ ?_
    simp only [S1, List.getElem_take]
    have h1 := hF_left k (by omega)
    have h2 : F[k + g]'(by omega) = (prefSufString T i j)[j + k + g]'(by omega) := by
      simpa only [Nat.add_assoc] using hF_left (k + g) (by omega)
    rw [← h1, ← h2]
    exact hF_per_g k (by omega)
  set S2 := (prefSufString T i j).drop (j + pos)
  have hS2_len : S2.length = (prefSufString T i j).length - (j + pos) := by
    simp only [S2, List.length_drop]
  have hS2_per_q : IsPeriod S2 q := by
    intro x hx
    simp only [S2, List.getElem_drop]
    simpa only [Nat.add_assoc] using hper_right (j + pos + x) (by omega) (by omega)
  have hS2_per_g : IsPeriod S2 g := by
    refine isPeriod_of_block_isPeriod hg_pos hg_dvd_q hq_pos hS2_per_q
      (a := i + 1 - (j + pos)) (b := i + 1 - (j + pos) + L) (by omega) (by omega) fun k hk ↦ ?_
    simp only [S2, List.getElem_drop]
    have h1 : F[k]'(by omega) =
        (prefSufString T i j)[j + pos + (i + 1 - (j + pos) + k)]'(by omega) := by
      simpa only [show j + pos + (i + 1 - (j + pos) + k) = i + 1 + k by omega] using
        hF_right k (by omega)
    have h2 : F[k + g]'(by omega) =
        (prefSufString T i j)[j + pos + (i + 1 - (j + pos) + k + g)]'(by omega) := by
      simpa only [show j + pos + (i + 1 - (j + pos) + k + g) = i + 1 + (k + g) by omega] using
        hF_right (k + g) (by omega)
    rw [← h1, ← h2]
    exact hF_per_g k (by omega)
  -- Step 6: Since `S1` and `S2` overlap on length `L ≥ 2g ≥ g`, all of `T'` has period `g`.
  have hg_le_pos : g ≤ pos := Nat.le_of_dvd hnot_pref hg_dvd_pos
  have hg_le_q : g ≤ q := Nat.le_of_dvd hq_pos hg_dvd_q
  have h2g_le_L : 2 * g ≤ L := by omega
  have hT'_per_g : IsPeriod (prefSufString T i j) g := by
    intro x hx
    by_cases h1 : x + g ≤ i + pos
    · have := hS1_per_g x (by omega)
      simpa only [S1, List.getElem_take] using this
    · have := hS2_per_g (x - (j + pos)) (by omega)
      simp only [S2, List.getElem_drop] at this
      have hidx1 : j + pos + (x - (j + pos)) = x := by omega
      have hidx2 : j + pos + (x - (j + pos) + g) = x + g := by omega
      simpa only [hidx1, hidx2] using this
  -- Step 7: Therefore `T = T'[pos .. pos + n - 1]` has period `g`.
  have hT_per_g : IsPeriod T g := by
    intro k hk
    rw [← hocc_get k (by omega), ← hocc_get (k + g) hk]
    simpa only [Nat.add_assoc] using hT'_per_g (pos + k) (by omega)
  -- Step 8: Deduce `minPeriod T ∣ g`, hence `minPeriod T ∣ L` and `2 * minPeriod T ≤ n`.
  set p := minPeriod T
  have hp_pos : 0 < p := minPeriod_pos hTpos
  have hp_per : IsPeriod T p := isPeriod_minPeriod hTpos
  have hp_le_g : p ≤ g := minPeriod_le_of_isPeriod hg_pos hT_per_g
  have hpg_le_T : p + g ≤ T.length := by omega
  have hgcd_per : IsPeriod T (Nat.gcd p g) := isPeriod_gcd_of_add_le hp_per hT_per_g hpg_le_T
  have hgcd_pos : 0 < Nat.gcd p g := Nat.gcd_pos_of_pos_left g hp_pos
  have hgcd_ge : p ≤ Nat.gcd p g := minPeriod_le_of_isPeriod hgcd_pos hgcd_per
  have hgcd_le : Nat.gcd p g ≤ p := Nat.le_of_dvd hp_pos (Nat.gcd_dvd_left p g)
  have hgcd_eq : Nat.gcd p g = p := Nat.le_antisymm hgcd_le hgcd_ge
  have hp_dvd_g : p ∣ g := hgcd_eq ▸ Nat.gcd_dvd_right p g
  have hp_dvd_L : p ∣ L := dvd_trans hp_dvd_g hg_dvd_L
  refine ⟨⟨hTpos, by omega⟩, by omega, Nat.mod_eq_zero_of_dvd hp_dvd_L⟩

/-- Under `p = minPeriod T` dividing `L = i - j + 1`, every position `x < |T'|` satisfies
`T'[x] = T[x % p]`. -/
private theorem getElem_prefSufString_eq_mod {α : Type*} [DecidableEq α] (T : List α) {i j : ℕ}
    (hi : i < T.length) (hij : j ≤ i) (hdiv : (i - j + 1) % minPeriod T = 0)
    {x : ℕ} (hx : x < (prefSufString T i j).length) :
    (prefSufString T i j)[x]'hx =
      T[x % minPeriod T]'(Nat.lt_of_lt_of_le
        (Nat.mod_lt x (minPeriod_pos (by omega)))
        (by have := minPeriod_add_maxBorderLen T; omega)) := by
  have hTpos : 0 < T.length := by omega
  have hp_pos : 0 < minPeriod T := minPeriod_pos hTpos
  have hp_per : IsPeriod T (minPeriod T) := isPeriod_minPeriod hTpos
  by_cases hxi : x ≤ i
  · rw [getElem_prefSufString_left hi hxi hx]
    exact getElem_eq_mod_of_isPeriod hp_pos hp_per (by omega)
  · rw [getElem_prefSufString_right hi (by omega) hx]
    have hT'len := length_prefSufString hi hij
    rw [getElem_eq_mod_of_isPeriod hp_pos hp_per (by omega)]
    congr 1
    have hdvd : minPeriod T ∣ (i - j + 1) := Nat.dvd_of_mod_eq_zero hdiv
    obtain ⟨m, hm⟩ := hdvd
    have hx_eq : x = j + (x - (i + 1)) + minPeriod T * m := by omega
    conv_rhs => rw [hx_eq, Nat.add_mul_mod_self_left]

/-- **Corollary 1** (`cor:compact`, `main.tex:149-151`, generalized to any `j ≤ i < |T|` with
`per(T) ∣ (i - j + 1)`):
If `(i - j + 1) % per(T) = 0` with `j ≤ i < |T|`, then the occurrences of `T` in
`T' = T[0..i] T[j..n-1]` are precisely the arithmetic progression
`{k * per(T) | k ≤ (i - j + 1) / per(T)}` with common difference `per(T)`. -/
theorem prefSuf_occurrences_of_periodic {α : Type*} [DecidableEq α] (T : List α) {i j : ℕ}
    (hi : i < T.length) (hij : j ≤ i)
    (hdiv : (i - j + 1) % minPeriod T = 0) (pos : ℕ) :
    IsOccurrence T (prefSufString T i j) pos ↔
      ∃ k ≤ (i - j + 1) / minPeriod T, pos = k * minPeriod T := by
  set p := minPeriod T
  set L := i - j + 1
  have hTpos : 0 < T.length := by omega
  have hp_pos : 0 < p := minPeriod_pos hTpos
  have hp_per : IsPeriod T p := isPeriod_minPeriod hTpos
  have hT'len : (prefSufString T i j).length = T.length + L := length_prefSufString hi hij
  have hdiv_mul : (L / p) * p = L := by
    have := Nat.div_add_mod L p
    rw [hdiv, Nat.add_zero, Nat.mul_comm] at this
    exact this
  constructor
  · intro hocc
    obtain ⟨hlen, hget⟩ := isOccurrence_iff_getElem.mp hocc
    have hpos_le : pos ≤ L := by omega
    have hmod_zero : pos % p = 0 := by
      by_contra hne
      set r := pos % p
      have hr_pos : 0 < r := Nat.pos_of_ne_zero hne
      have hr_lt : r < p := Nat.mod_lt pos hp_pos
      have hr_per : IsPeriod T r := by
        intro t ht
        have h1 : T[t + r]'ht = T[(t + r) % p]'(Nat.lt_of_le_of_lt (Nat.mod_le _ _) ht) :=
          getElem_eq_mod_of_isPeriod hp_pos hp_per ht
        have h2 : T[t]'(by omega) = (prefSufString T i j)[pos + t]'(by omega) :=
          (hget t (by omega)).symm
        have h3 := getElem_prefSufString_eq_mod T hi hij hdiv (x := pos + t) (by omega)
        rw [h1, h2, h3]
        congr 1
        dsimp only [r, p]
        rw [Nat.add_comm t (pos % minPeriod T), Nat.add_mod (pos % minPeriod T), Nat.mod_mod,
          ← Nat.add_mod]
      have hle := minPeriod_le_of_isPeriod hr_pos hr_per
      omega
    refine ⟨pos / p, Nat.div_le_div_right hpos_le, ?_⟩
    have := Nat.div_add_mod pos p
    rw [hmod_zero, Nat.add_zero, Nat.mul_comm] at this
    exact this.symm
  · rintro ⟨k, hk, rfl⟩
    rw [isOccurrence_iff_getElem]
    have hkp_le : k * p ≤ L := by
      calc k * p ≤ (L / p) * p := Nat.mul_le_mul_right p hk
        _ = L := hdiv_mul
    refine ⟨by omega, fun t ht ↦ ?_⟩
    rw [getElem_prefSufString_eq_mod T hi hij hdiv (x := k * p + t) (by omega)]
    rw [getElem_eq_mod_of_isPeriod hp_pos hp_per ht]
    congr 1
    rw [Nat.mul_comm k p, Nat.mul_add_mod]

/-- **Lemma 2** (`lem:main_lemma`, `main.tex:112-114`):
For any string `T` of length `n` and any `i, j ∈ [0, n)` with `i ≥ j`, `T[0..i] T[j..n-1]` has an
occurrence of `T` that is neither a prefix nor a suffix if and only if `T` is periodic with
`p = per(T) < i - j + 1` and `(i - j + 1) % p = 0`. -/
theorem exists_interior_occurrence_iff {α : Type*} [DecidableEq α]
    (T : List α) {i j : ℕ} (hi : i < T.length) (hij : j ≤ i) :
    (∃ pos, IsOccurrence T (prefSufString T i j) pos ∧
        0 < pos ∧ pos + T.length < (prefSufString T i j).length) ↔
      IsPeriodic T ∧ minPeriod T < i - j + 1 ∧ (i - j + 1) % minPeriod T = 0 := by
  constructor
  · rintro ⟨pos, hocc, hpos, hsuf⟩
    exact main_lemma_mp T hi hij hocc hpos hsuf
  · rintro ⟨hper, hlt, hdiv⟩
    have hp_pos : 0 < minPeriod T := minPeriod_pos hper.1
    have hT'len := length_prefSufString hi hij
    have hquot_ge : 1 ≤ (i - j + 1) / minPeriod T :=
      Nat.div_pos (le_of_lt hlt) hp_pos
    refine ⟨minPeriod T, ?_, hp_pos, by omega⟩
    rw [prefSuf_occurrences_of_periodic T hi hij hdiv]
    exact ⟨1, hquot_ge, (Nat.one_mul _).symm⟩

/-! ## LCE (`LCP`/`LCS`) and Z-function characterizations (`main.tex:164-166`) -/

/-- Prefix occurrence characterization via `LCP` (`main.tex:164`):
for `j ≤ i < |T|`, `T` occurs as a prefix of `T[0..i] T[j..n-1]` iff
`LCP(T[i+1..n), T[j..n)) = n - i - 1`. -/
theorem prefSuf_prefix_occ_iff_lcp {α : Type*} [DecidableEq α]
    (T : List α) {i j : ℕ} (hi : i < T.length) (hij : j ≤ i) :
    IsOccurrence T (prefSufString T i j) 0 ↔
      List.lcpLen (T.drop (i + 1)) (T.drop j) = T.length - i - 1 := by
  have hT'len := length_prefSufString hi hij
  have hle_left : List.lcpLen (T.drop (i + 1)) (T.drop j) ≤ T.length - i - 1 := by
    have := List.lcpLen_le_length_left (T.drop (i + 1)) (T.drop j)
    simp only [List.length_drop] at this
    omega
  rw [Nat.eq_iff_le_and_ge, and_iff_right hle_left, List.le_lcpLen_iff]
  simp only [List.length_drop, isOccurrence_iff_getElem, Nat.zero_add]
  constructor
  · rintro ⟨_, hget⟩
    refine ⟨by omega, by omega, ?_⟩
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop]; omega
    · intro k hk1 hk2
      simp only [List.length_take, List.length_drop] at hk1
      simp only [List.getElem_take, List.getElem_drop]
      have h1 := hget (i + 1 + k) (by omega)
      rw [getElem_prefSufString_right hi (by omega) (by omega)] at h1
      have hidx : j + (i + 1 + k - (i + 1)) = j + k := by omega
      simpa only [hidx] using h1.symm
  · rintro ⟨_, _, htake⟩
    refine ⟨by omega, fun k hk ↦ ?_⟩
    by_cases hki : k ≤ i
    · exact getElem_prefSufString_left hi hki (by omega)
    · rw [getElem_prefSufString_right hi (by omega) (by omega)]
      have hm : k - (i + 1) < ((T.drop (i + 1)).take (T.length - i - 1)).length := by
        simp only [List.length_take, List.length_drop]; omega
      have hget := congrArg (fun l : List α ↦ l[k - (i + 1)]?) htake
      rw [List.getElem?_eq_getElem hm, List.getElem?_eq_getElem (htake ▸ hm)] at hget
      have hval := Option.some.inj hget
      simp only [List.getElem_take, List.getElem_drop] at hval
      simpa only [show i + 1 + (k - (i + 1)) = k by omega] using hval.symm

/-- Suffix occurrence characterization via `LCS` (`main.tex:165`):
for `j ≤ i < |T|`, `T` occurs as a suffix of `T[0..i] T[j..n-1]` (at position `i - j + 1`) iff
`LCS(T[0..j-1], T[0..i]) = j`. -/
theorem prefSuf_suffix_occ_iff_lcs {α : Type*} [DecidableEq α]
    (T : List α) {i j : ℕ} (hi : i < T.length) (hij : j ≤ i) :
    IsOccurrence T (prefSufString T i j) (i - j + 1) ↔
      lcsLen (T.take j) (T.take (i + 1)) = j := by
  have hT'len := length_prefSufString hi hij
  have hle_left : lcsLen (T.take j) (T.take (i + 1)) ≤ j := by
    unfold lcsLen
    have := List.lcpLen_le_length_left (T.take j).reverse (T.take (i + 1)).reverse
    simp only [List.length_reverse, List.length_take] at this
    omega
  rw [Nat.eq_iff_le_and_ge, and_iff_right hle_left]
  unfold lcsLen
  rw [List.le_lcpLen_iff]
  simp only [List.length_reverse, List.length_take, isOccurrence_iff_getElem]
  constructor
  · rintro ⟨_, hget⟩
    refine ⟨by omega, by omega, ?_⟩
    apply List.ext_getElem
    · simp only [List.length_take, List.length_reverse, List.length_take]; omega
    · intro k hk1 hk2
      simp only [List.length_take, List.length_reverse] at hk1
      simp only [List.getElem_take, List.getElem_reverse, List.length_take]
      have hlen1 : min j T.length = j := by omega
      have hlen2 : min (i + 1) T.length = i + 1 := by omega
      have h1 := hget (j - 1 - k) (by omega)
      rw [getElem_prefSufString_left hi (by omega) (by omega)] at h1
      have hidx2 : i - j + 1 + (j - 1 - k) = i - k := by omega
      simpa only [hlen1, hlen2, show i + 1 - 1 - k = i - k by omega, hidx2] using h1.symm
  · rintro ⟨_, _, htake⟩
    refine ⟨by omega, fun k hk ↦ ?_⟩
    by_cases hkj : k < j
    · rw [getElem_prefSufString_left hi (by omega) (by omega)]
      have hm : j - 1 - k < ((T.take j).reverse.take j).length := by
        simp only [List.length_take, List.length_reverse]; omega
      have hget := congrArg (fun l : List α ↦ l[j - 1 - k]?) htake
      rw [List.getElem?_eq_getElem hm, List.getElem?_eq_getElem (htake ▸ hm)] at hget
      have hval := Option.some.inj hget
      simp only [List.getElem_take, List.getElem_reverse, List.length_take] at hval
      have hlen1 : min j T.length = j := by omega
      have hlen2 : min (i + 1) T.length = i + 1 := by omega
      simp only [hlen1, hlen2] at hval
      have h1 : j - 1 - (j - 1 - k) = k := by omega
      have h2 : i + 1 - 1 - (j - 1 - k) = i - j + 1 + k := by omega
      simpa only [h1, h2] using hval.symm
    · rw [getElem_prefSufString_right hi (by omega) (by omega)]
      congr 1
      omega

/-- Prefix occurrence characterization via the Z-function of `T.reverse`:
for `j ≤ i < |T|`, `T` occurs as a prefix of `T[0..i] T[j..n-1]` iff
`i + 1 = |T|` or `Z(T^R)[i - j + 1] ≥ |T| - i - 1`. -/
theorem prefSuf_prefix_occ_iff_zReverse {α : Type*} [DecidableEq α]
    (T : List α) {i j : ℕ} (hi : i < T.length) (hij : j ≤ i) :
    IsOccurrence T (prefSufString T i j) 0 ↔
      i + 1 = T.length ∨
        T.length - i - 1 ≤ List.lcpLen T.reverse (T.reverse.drop (i - j + 1)) := by
  have hT'len := length_prefSufString hi hij
  rw [isOccurrence_iff_getElem, List.le_lcpLen_iff]
  simp only [Nat.zero_add, List.length_reverse, List.length_drop]
  constructor
  · rintro ⟨_, hget⟩
    by_cases heq : i + 1 = T.length
    · exact Or.inl heq
    · refine Or.inr ⟨by omega, by omega, ?_⟩
      apply List.ext_getElem
      · simp only [List.length_take, List.length_reverse, List.length_drop]; omega
      · intro t ht1 ht2
        simp only [List.length_take, List.length_reverse] at ht1
        simp only [List.getElem_take, List.getElem_drop, List.getElem_reverse]
        have hk : T.length - 1 - t < T.length := by omega
        have h1 := hget (T.length - 1 - t) hk
        rw [getElem_prefSufString_right hi (by omega) (by omega)] at h1
        have hidx : j + (T.length - 1 - t - (i + 1)) = T.length - 1 - (i - j + 1 + t) := by omega
        simpa only [hidx] using h1.symm
  · rintro (heq | ⟨_, _, htake⟩)
    · refine ⟨by omega, fun k hk ↦ getElem_prefSufString_left hi (by omega) (by omega)⟩
    · refine ⟨by omega, fun k hk ↦ ?_⟩
      by_cases hki : k ≤ i
      · exact getElem_prefSufString_left hi hki (by omega)
      · rw [getElem_prefSufString_right hi (by omega) (by omega)]
        set t := T.length - 1 - k
        have ht : t < (T.reverse.take (T.length - i - 1)).length := by
          simp only [List.length_take, List.length_reverse]; omega
        have hget := congrArg (fun l : List α ↦ l[t]?) htake
        rw [List.getElem?_eq_getElem ht, List.getElem?_eq_getElem (htake ▸ ht)] at hget
        have hval := Option.some.inj hget
        simp only [List.getElem_take, List.getElem_drop, List.getElem_reverse] at hval
        have h1 : T.length - 1 - t = k := by omega
        have h2 : T.length - 1 - (i - j + 1 + t) = j + (k - (i + 1)) := by omega
        simpa only [h1, h2] using hval.symm

/-- Suffix occurrence characterization via the Z-function of `T`:
for `j ≤ i < |T|`, `T` occurs as a suffix of `T[0..i] T[j..n-1]` (at position `i - j + 1`) iff
`j = 0` or `Z(T)[i - j + 1] ≥ j`. -/
theorem prefSuf_suffix_occ_iff_zFunction {α : Type*} [DecidableEq α]
    (T : List α) {i j : ℕ} (hi : i < T.length) (hij : j ≤ i) :
    IsOccurrence T (prefSufString T i j) (i - j + 1) ↔
      j = 0 ∨ j ≤ List.lcpLen T (T.drop (i - j + 1)) := by
  have hT'len := length_prefSufString hi hij
  rw [isOccurrence_iff_getElem, List.le_lcpLen_iff]
  simp only [List.length_drop]
  constructor
  · rintro ⟨_, hget⟩
    by_cases hj0 : j = 0
    · exact Or.inl hj0
    · refine Or.inr ⟨by omega, by omega, ?_⟩
      apply List.ext_getElem
      · simp only [List.length_take, List.length_drop]; omega
      · intro k hk1 hk2
        simp only [List.length_take] at hk1
        simp only [List.getElem_take, List.getElem_drop]
        have h1 := hget k (by omega)
        rw [getElem_prefSufString_left hi (by omega) (by omega)] at h1
        exact h1.symm
  · rintro (rfl | ⟨_, _, htake⟩)
    · refine ⟨by omega, fun k hk ↦ ?_⟩
      rw [getElem_prefSufString_right hi (by omega) (by omega)]
      congr 1
      omega
    · refine ⟨by omega, fun k hk ↦ ?_⟩
      by_cases hkj : k < j
      · rw [getElem_prefSufString_left hi (by omega) (by omega)]
        have hk' : k < (T.take j).length := by simp only [List.length_take]; omega
        have hget := congrArg (fun l : List α ↦ l[k]?) htake
        rw [List.getElem?_eq_getElem hk', List.getElem?_eq_getElem (htake ▸ hk')] at hget
        have hval := Option.some.inj hget
        simp only [List.getElem_take, List.getElem_drop] at hval
        exact hval.symm
      · rw [getElem_prefSufString_right hi (by omega) (by omega)]
        congr 1
        omega

/-! ## Complete `O(1)`-size compact encoding of `PrefSuf(i, j)` -/

/-- Closed-form `O(1)`-size compact arithmetic progression encoding all occurrences of `T` in
`T[0..i] T[j..n-1]`, computed from `per(T)`, `Z(T)`, and `Z(T^R)`. -/
@[expose] def prefSufCompactFromValues (n p zFwd zRev i j : ℕ) : CompactAP :=
  if i + 1 < j then
    ⟨0, 1, 0⟩
  else if j = i + 1 then
    ⟨0, 1, 1⟩
  else
    let L := i - j + 1
    if 0 < p ∧ 2 * p ≤ n ∧ p < L ∧ L % p = 0 then
      ⟨0, p, L / p + 1⟩
    else
      let isPref := i + 1 = n ∨ n - i - 1 ≤ zRev
      let isSuf := j = 0 ∨ j ≤ zFwd
      if isPref ∧ isSuf then
        ⟨0, L, 2⟩
      else if isPref then
        ⟨0, 1, 1⟩
      else if isSuf then
        ⟨L, 1, 1⟩
      else
        ⟨0, 1, 0⟩

/-- Compact representation of all occurrences of `T` in `T[0..i] T[j..n-1]`. -/
@[expose] def prefSufCompact {α : Type*} [DecidableEq α] (T : List α) (i j : ℕ) : CompactAP :=
  let L := i - j + 1
  prefSufCompactFromValues T.length (minPeriod T)
    (List.lcpLen T (T.drop L)) (List.lcpLen T.reverse (T.reverse.drop L)) i j

/-- Replacing `p` with `0` whenever `2 * p > n` leaves `prefSufCompactFromValues` unchanged. -/
theorem prefSufCompactFromValues_truncPeriod (n p zFwd zRev i j : ℕ) :
    prefSufCompactFromValues n (if 2 * p ≤ n then p else 0) zFwd zRev i j =
      prefSufCompactFromValues n p zFwd zRev i j := by
  by_cases hp : 2 * p ≤ n
  · simp only [hp, ↓reduceIte]
  · simp only [hp, ↓reduceIte, prefSufCompactFromValues, Nat.not_lt_zero, false_and, and_false]

/-- Replacing `p` with `n` whenever `2 * p > n` (`1 ≤ n`) leaves `prefSufCompactFromValues`
unchanged. -/
theorem prefSufCompactFromValues_truncPeriod_len (n p zFwd zRev i j : ℕ) (hn : 1 ≤ n) :
    prefSufCompactFromValues n (if 2 * p ≤ n then p else n) zFwd zRev i j =
      prefSufCompactFromValues n p zFwd zRev i j := by
  by_cases hp : 2 * p ≤ n
  · simp only [hp, ↓reduceIte]
  · have h2n : ¬ (2 * n ≤ n) := by omega
    simp only [hp, h2n, ↓reduceIte, prefSufCompactFromValues, false_and, and_false]

/-- Short-string case (`i + 1 < j`) of `prefSufCompactFromValues`. -/
theorem prefSufCompactFromValues_of_lt (n p zFwd zRev i j : ℕ) (hlt : i + 1 < j) :
    prefSufCompactFromValues n p zFwd zRev i j = ⟨0, 1, 0⟩ := by
  simp only [prefSufCompactFromValues, hlt, ↓reduceIte]

/-- Exact-split case (`j = i + 1`) of `prefSufCompactFromValues`. -/
theorem prefSufCompactFromValues_of_eq (n p zFwd zRev i j : ℕ) (heq : j = i + 1) :
    prefSufCompactFromValues n p zFwd zRev i j = ⟨0, 1, 1⟩ := by
  simp only [prefSufCompactFromValues, heq, Nat.lt_irrefl, ↓reduceIte]

/-- Periodic interior-occurrence case of `prefSufCompactFromValues`. -/
theorem prefSufCompactFromValues_of_periodic (n p zFwd zRev i j : ℕ) (hji : j ≤ i)
    (hper : 0 < p ∧ 2 * p ≤ n ∧ p < i - j + 1 ∧ (i - j + 1) % p = 0) :
    prefSufCompactFromValues n p zFwd zRev i j = ⟨0, p, (i - j + 1) / p + 1⟩ := by
  have hlt : ¬ (i + 1 < j) := by omega
  have heq : j ≠ i + 1 := by omega
  simp only [prefSufCompactFromValues, hlt, heq, hper.1, hper.2.1, hper.2.2.1, hper.2.2.2,
    and_self, ↓reduceIte]

/-- Non-periodic boundary case of `prefSufCompactFromValues`. -/
theorem prefSufCompactFromValues_of_not_periodic (n p zFwd zRev i j : ℕ) (hji : j ≤ i)
    (hnper : ¬ (0 < p ∧ 2 * p ≤ n ∧ p < i - j + 1 ∧ (i - j + 1) % p = 0)) :
    let L := i - j + 1
    let isPref := i + 1 = n ∨ n - i - 1 ≤ zRev
    let isSuf := j = 0 ∨ j ≤ zFwd
    prefSufCompactFromValues n p zFwd zRev i j =
      if isPref ∧ isSuf then ⟨0, L, 2⟩
      else if isPref then ⟨0, 1, 1⟩
      else if isSuf then ⟨L, 1, 1⟩
      else ⟨0, 1, 0⟩ := by
  have hlt : ¬ (i + 1 < j) := by omega
  have heq : j ≠ i + 1 := by omega
  simp only [prefSufCompactFromValues, hlt, heq, hnper, ↓reduceIte]

/-- Guarded Z-query evaluation of `prefSufCompact`: when `i, j < |T|`, zeroing out the Z-values
outside `j ≤ i ∧ i - j + 1 < |T|` yields `prefSufCompact T i j`. -/
theorem prefSufCompact_eq_fromValues_guarded {α : Type*} [DecidableEq α]
    (T : List α) {i j : ℕ} (hi : i < T.length) (hj : j < T.length) :
    prefSufCompactFromValues T.length (minPeriod T)
      (if j ≤ i ∧ i - j + 1 < T.length then List.lcpLen T (T.drop (i - j + 1)) else 0)
      (if j ≤ i ∧ i - j + 1 < T.length then
        List.lcpLen T.reverse (T.reverse.drop (i - j + 1)) else 0)
      i j = prefSufCompact T i j := by
  unfold prefSufCompact prefSufCompactFromValues
  by_cases hlt1 : i + 1 < j
  · simp only [hlt1, ↓reduceIte]
  · by_cases heq1 : j = i + 1
    · simp only [heq1, ↓reduceIte]
    · have hji : j ≤ i := by omega
      by_cases hLn : i - j + 1 < T.length
      · simp only [hji, hLn, and_self, ↓reduceIte]
      · have hi_eq : i + 1 = T.length := by omega
        have hj_eq : j = 0 := by omega
        simp only [hi_eq, hj_eq, true_or, and_self, ↓reduceIte]

/-- `prefSufCompactFromValues` always produces a strictly positive step size. -/
theorem prefSufCompactFromValues_step_pos (n p zFwd zRev i j : ℕ) :
    0 < (prefSufCompactFromValues n p zFwd zRev i j).step := by
  unfold prefSufCompactFromValues
  dsimp only
  split_ifs <;> dsimp only <;> omega

/-- `prefSufCompact` always produces a strictly positive step size. -/
theorem prefSufCompact_step_pos {α : Type*} [DecidableEq α] (T : List α) (i j : ℕ) :
    0 < (prefSufCompact T i j).step :=
  prefSufCompactFromValues_step_pos ..

/-- `prefSufCompact T i j` always has `start ≤ i + 1`. -/
theorem prefSufCompact_start_le {α : Type*} [DecidableEq α] (T : List α) (i j : ℕ) :
    (prefSufCompact T i j).start ≤ i + 1 := by
  unfold prefSufCompact prefSufCompactFromValues
  dsimp only
  split_ifs <;> dsimp only <;> omega

/-- Exact soundness of `prefSufCompact` for all `i, j ∈ [0, |T|)`: the `O(1)`-size progression
encodes precisely the set of all starting positions of `T` in `T[0..i] T[j..n-1]`. -/
theorem mem_prefSufCompact_iff {α : Type*} [DecidableEq α]
    (T : List α) {i j : ℕ} (hi : i < T.length) (hj : j < T.length) (pos : ℕ) :
    IsOccurrence T (prefSufString T i j) pos ↔ (prefSufCompact T i j).Mem pos := by
  unfold prefSufCompact prefSufCompactFromValues
  by_cases hlt : i + 1 < j
  · simp only [hlt, ↓reduceIte, CompactAP.Mem, Nat.not_lt_zero, false_and, exists_false, iff_false]
    intro hocc
    have hlen := length_prefSufString_of_lt hi (le_of_lt hj)
    have := hocc.1
    omega
  · by_cases heq : j = i + 1
    · subst heq
      simp only [Nat.lt_irrefl, ↓reduceIte, prefSufString_eq_self, CompactAP.Mem]
      constructor
      · intro hocc
        have := hocc.1
        exact ⟨0, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩
        have hk0 : k = 0 := by omega
        subst hk0
        exact ⟨by omega, by simp⟩
    · have hij : j ≤ i := by omega
      have hTpos : 0 < T.length := by omega
      have hp_pos : 0 < minPeriod T := minPeriod_pos hTpos
      have hT'len := length_prefSufString hi hij
      simp only [hlt, heq, ↓reduceIte]
      by_cases hcond : 0 < minPeriod T ∧ 2 * minPeriod T ≤ T.length ∧
          minPeriod T < i - j + 1 ∧ (i - j + 1) % minPeriod T = 0
      · simp only [hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2, and_self, ↓reduceIte,
          CompactAP.Mem, Nat.zero_add]
        rw [prefSuf_occurrences_of_periodic T hi hij hcond.2.2.2]
        constructor
        · rintro ⟨k, hk, rfl⟩; exact ⟨k, by omega, rfl⟩
        · rintro ⟨k, hk, rfl⟩; exact ⟨k, by omega, rfl⟩
      · simp only [hcond, ↓reduceIte]
        have hno_int : ¬ ∃ pos', IsOccurrence T (prefSufString T i j) pos' ∧
            0 < pos' ∧ pos' + T.length < (prefSufString T i j).length := by
          rw [exists_interior_occurrence_iff T hi hij]
          rintro ⟨⟨_, h2⟩, h3, h4⟩
          exact hcond ⟨hp_pos, h2, h3, h4⟩
        have hpref_iff := prefSuf_prefix_occ_iff_zReverse T hi hij
        have hsuf_iff := prefSuf_suffix_occ_iff_zFunction T hi hij
        have hboundary : ∀ pos', IsOccurrence T (prefSufString T i j) pos' →
            pos' = 0 ∨ pos' = i - j + 1 := by
          intro pos' hocc'
          have hle := hocc'.1
          by_contra hne
          push Not at hne
          exact hno_int ⟨pos', hocc', by omega, by omega⟩
        by_cases hP : i + 1 = T.length ∨
            T.length - i - 1 ≤ List.lcpLen T.reverse (T.reverse.drop (i - j + 1))
        · by_cases hS : j = 0 ∨ j ≤ List.lcpLen T (T.drop (i - j + 1))
          · simp only [hP, hS, and_self, ↓reduceIte, CompactAP.Mem]
            constructor
            · intro hocc
              rcases hboundary pos hocc with rfl | rfl
              · exact ⟨0, by omega, by omega⟩
              · exact ⟨1, by omega, by omega⟩
            · rintro ⟨k, hk, rfl⟩
              have hk01 : k = 0 ∨ k = 1 := by omega
              rcases hk01 with rfl | rfl
              · simpa only [Nat.zero_mul, Nat.add_zero] using hpref_iff.mpr hP
              · simpa only [Nat.one_mul, Nat.zero_add] using hsuf_iff.mpr hS
          · simp only [hP, hS, and_false, ↓reduceIte, CompactAP.Mem]
            constructor
            · intro hocc
              rcases hboundary pos hocc with rfl | rfl
              · exact ⟨0, by omega, by omega⟩
              · exact absurd (hsuf_iff.mp hocc) hS
            · rintro ⟨k, hk, rfl⟩
              have hk0 : k = 0 := by omega
              subst hk0
              simpa only [Nat.zero_mul, Nat.add_zero] using hpref_iff.mpr hP
        · by_cases hS : j = 0 ∨ j ≤ List.lcpLen T (T.drop (i - j + 1))
          · simp only [hP, hS, false_and, ↓reduceIte, CompactAP.Mem]
            constructor
            · intro hocc
              rcases hboundary pos hocc with rfl | rfl
              · exact absurd (hpref_iff.mp hocc) hP
              · exact ⟨0, by omega, by omega⟩
            · rintro ⟨k, hk, rfl⟩
              have hk0 : k = 0 := by omega
              subst hk0
              simpa only [Nat.zero_mul, Nat.add_zero] using hsuf_iff.mpr hS
          · simp only [hP, hS, false_and, ↓reduceIte, CompactAP.Mem, Nat.not_lt_zero,
              exists_false, iff_false]
            intro hocc
            rcases hboundary pos hocc with rfl | rfl
            · exact hP (hpref_iff.mp hocc)
            · exact hS (hsuf_iff.mp hocc)

/-! ## Concrete Examples & Non-Vacuity Witnesses (Remark 1 & Figure 1) -/

/-- **Remark 1** (`main.tex:168-172`): For `T = aababaab` (`[0,0,1,0,1,0,0,1]`), `i = 5`, `j = 1`,
`T` is aperiodic (`per(T) = 5 > 4`), yet `T` occurs as both a prefix (at `0`) and a suffix (at `5`)
of `T' = aababaababaab`, and nowhere else. -/
theorem remark_aperiodic_prefix_and_suffix :
    let T : List ℕ := [0, 0, 1, 0, 1, 0, 0, 1]
    ¬ IsPeriodic T ∧
    minPeriod T = 5 ∧
    IsOccurrence T (prefSufString T 5 1) 0 ∧
    IsOccurrence T (prefSufString T 5 1) 5 ∧
    prefSufCompact T 5 1 = ⟨0, 5, 2⟩ := by
  intro T
  have hmp : minPeriod T = 5 := by decide
  have hlcp1 : List.lcpLen T (T.drop 5) = 3 := by
    simp only [T, List.drop_succ_cons, List.drop_zero, List.lcpLen_cons_cons,
      List.lcpLen_nil_right]
    decide
  have hlcp2 : List.lcpLen T.reverse (T.reverse.drop 5) = 3 := by
    simp only [T, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.drop_succ_cons, List.drop_zero, List.lcpLen_cons_cons, List.lcpLen_nil_right]
    decide
  refine ⟨?_, hmp, ?_, ?_, ?_⟩
  · unfold IsPeriodic
    rw [hmp]
    decide
  · unfold IsOccurrence prefSufString
    decide
  · unfold IsOccurrence prefSufString
    decide
  · unfold prefSufCompact prefSufCompactFromValues
    dsimp only
    rw [hmp, show 5 - 1 + 1 = 5 by omega, hlcp1, hlcp2, show T.length = 8 by rfl]
    decide

/-- **Figure 1 example** (`main.tex:143`): For `T = aabaabaabaaba` (length `13`), `i = 9`, `j = 4`,
`T` is periodic with `per(T) = 3 < 6 = i - j + 1`, `6 % 3 = 0`, and `T` occurs at `{0, 3, 6}`,
including the interior occurrence at position `3`. -/
theorem fig1_periodic_example :
    let T : List ℕ := [0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0]
    IsPeriodic T ∧
    minPeriod T = 3 ∧
    IsOccurrence T (prefSufString T 9 4) 3 ∧
    prefSufCompact T 9 4 = ⟨0, 3, 3⟩ := by
  intro T
  have hmp : minPeriod T = 3 := by decide
  refine ⟨?_, hmp, ?_, ?_⟩
  · unfold IsPeriodic
    rw [hmp]
    decide
  · unfold IsOccurrence prefSufString
    decide
  · unfold prefSufCompact prefSufCompactFromValues
    rw [hmp]
    simp only [show T.length = 13 by rfl]
    decide

end Papers.arxiv_2411_03784
