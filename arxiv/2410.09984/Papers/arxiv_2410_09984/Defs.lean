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

public import CslibFrontier.Algorithms.Lean.Palindrome.Basic
public import CslibFrontier.Algorithms.Lean.Palindrome.Manacher
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith

/-!
# Preliminaries for Palindromic Structure Representation

Core definitions and foundational combinatorial lemmas from Section 2 (`Preliminaries`) and
Sections 4–5 of Michael Itzhaki, *Asymptotically Optimal Representation of Palindromic Structure*
(`arXiv:2410.09984v3`).

Built directly over Mathlib's `List.Palindrome` and `CslibFrontier`'s all-centers Manacher
infrastructure (`Cslib.Algorithms.Lean.Palindrome.radius`, `maxPalindrome`, `manacher`).

## Main definitions

* `Papers.«arxiv-2410.09984».PalMatch`: equivalence of two strings having identical palindromic
  substrings (equivalently, identical Manacher arrays).
* `Papers.«arxiv-2410.09984».IsPeriod`, `IsPeriodic`, `minPeriod`: string periods, periodicity
  (at least two repetitions, `2 * d ≤ w.length`), and the minimal positive period.
* `Papers.«arxiv-2410.09984».IsPalDependent`: palindromically dependent indices (Definition 2.2,
  `main.tex:218-220`).
* `Papers.«arxiv-2410.09984».IsPalZiminWord`: palindromic Zimin words $Z^P_k$ (Definition 2.3,
  `main.tex:228-230`).
* `Papers.«arxiv-2410.09984».repeatWord`: $k$-fold concatenation $w^k$ of a list.

## Main results

* `Papers.«arxiv-2410.09984».fineWilf_isPeriod`: Fine–Wilf periodicity lemma (`main.tex:208`).
* `Papers.«arxiv-2410.09984».palindrome_suffix_iff_isPeriod`: Lemma 2.1 (`p:pal-per`,
  `main.tex:214-216`): a suffix `p` of a palindrome `P` is a palindrome iff `P.length - p.length`
  is a period of `P`.
* `Papers.«arxiv-2410.09984».isPalDependent_iff_exists_pal_suffix`: characterization of
  palindromic dependence via non-trivial palindromic suffixes.
* `Papers.«arxiv-2410.09984».IsPalZiminWord.palindrome`, `IsPalZiminWord.length_ge`: every $Z^P_k$
  is a palindrome of length at least `2 ^ k - 1`.
* `Papers.«arxiv-2410.09984».periodic_palindrome_decomp`: Observation 4.4 (`o:per-pal-struc`,
  `main.tex:399-401`): every periodic palindrome has the form `(q₀ ++ q₁)^i ++ q₀` with palindromes
  `q₀, q₁` and `2 ≤ i`.
* `Papers.«arxiv-2410.09984».palMatch_eq_of_pal_suffix`: Lemma 4.6 (`l:tomo-pal`,
  `main.tex:436-438`): equality propagation across pal-matching strings for two palindromic
  suffixes.
-/

public section

namespace Papers.arxiv_2410_09984

open Cslib.Algorithms.Lean.Palindrome

variable {α β : Type*}

/-! ## Palindromic equivalence (pal-matching) and Manacher arrays -/

/-- Two strings *pal-match* if they have the same length and the exact same set of palindromic
substrings (equivalently, the same Manacher array of maximal palindromic radii). -/
def PalMatch (w : List α) (u : List β) : Prop :=
  w.length = u.length ∧
    ∀ a b, a ≤ b → b ≤ w.length → ((w.extract a b).Palindrome ↔ (u.extract a b).Palindrome)

theorem palMatch_iff (w : List α) (u : List β) :
    PalMatch w u ↔
      w.length = u.length ∧
        ∀ a b, a ≤ b → b ≤ w.length → ((w.extract a b).Palindrome ↔ (u.extract a b).Palindrome) :=
  Iff.rfl

theorem PalMatch.length_eq {w : List α} {u : List β} (h : PalMatch w u) :
    w.length = u.length :=
  h.1

theorem PalMatch.extract_iff {w : List α} {u : List β} (h : PalMatch w u) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ w.length) :
    (w.extract a b).Palindrome ↔ (u.extract a b).Palindrome :=
  h.2 a b hab hb

theorem PalMatch.refl (w : List α) : PalMatch w w :=
  ⟨rfl, fun _ _ _ _ ↦ Iff.rfl⟩

theorem PalMatch.symm {w : List α} {u : List β} (h : PalMatch w u) : PalMatch u w :=
  ⟨h.1.symm, fun a b hab hb ↦ (h.2 a b hab (h.1 ▸ hb)).symm⟩

theorem PalMatch.trans {γ : Type*} {w : List α} {u : List β} {v : List γ}
    (h₁ : PalMatch w u) (h₂ : PalMatch u v) : PalMatch w v :=
  ⟨h₁.1.trans h₂.1, fun a b hab hb ↦ (h₁.2 a b hab hb).trans (h₂.2 a b hab (h₁.1 ▸ hb))⟩

/-- Extracting `[a, b)` from `l.take k` agrees with `l.extract a b` whenever `b ≤ k`. -/
theorem take_extract_eq (l : List α) {k a b : ℕ} (hb : b ≤ k) :
    (l.take k).extract a b = l.extract a b := by
  simp only [List.extract_eq_take_drop, List.drop_take, List.take_take]
  congr 1
  omega

/-- Extracting `[i, l.length)` from `l` equals `l.drop i`. -/
theorem extract_length_eq_drop (l : List α) (i : ℕ) :
    l.extract i l.length = l.drop i := by
  simp only [List.extract_eq_take_drop]
  exact List.take_of_length_le (by simp only [List.length_drop]; omega)

/-- Pal-matching is preserved by taking any common prefix. -/
theorem PalMatch.take {w : List α} {u : List β} (h : PalMatch w u) (k : ℕ) :
    PalMatch (w.take k) (u.take k) := by
  refine ⟨by simp only [List.length_take, h.1], fun a b hab hb ↦ ?_⟩
  simp only [List.length_take] at hb
  have hb_le_k : b ≤ k := le_trans hb (Nat.min_le_left _ _)
  have hb_le_w : b ≤ w.length := le_trans hb (Nat.min_le_right _ _)
  rw [take_extract_eq w hb_le_k, take_extract_eq u hb_le_k]
  exact h.2 a b hab hb_le_w

/-- Mapping a string by an injective function preserves its palindromic structure. -/
theorem palMatch_map_of_injective (w : List α) {f : α → β} (hf : Function.Injective f) :
    PalMatch w (w.map f) := by
  refine ⟨by simp only [List.length_map], fun a b _ hb ↦ ?_⟩
  have hbu : b ≤ (w.map f).length := by simp only [List.length_map]; exact hb
  rw [List.palindrome_extract_iff hb, List.palindrome_extract_iff hbu]
  constructor
  · intro h i hi hi'
    rw [List.getElem?_map, List.getElem?_map, h i hi hi']
  · intro h i hi hi'
    have := h i hi hi'
    rw [List.getElem?_map, List.getElem?_map] at this
    exact Option.map_injective hf this

/-- Two strings pal-match if and only if they have the same length and identical Manacher radii
at every center `c ≤ 2 * w.length`. -/
theorem palMatch_iff_radius_eq [DecidableEq α] [DecidableEq β] (w : List α) (u : List β) :
    PalMatch w u ↔ w.length = u.length ∧ ∀ c ≤ 2 * w.length, radius w c = radius u c := by
  constructor
  · rintro ⟨hlen, hpal⟩
    refine ⟨hlen, fun c hc ↦ ?_⟩
    apply le_antisymm
    · rw [← isPalRadius_iff_le_radius (by omega : c ≤ 2 * u.length)]
      have hw := (isPalRadius_iff_le_radius hc).mpr (le_refl (radius w c))
      have hw2 := hw.2.1
      refine ⟨hw.1, by omega, (hpal _ _ (by omega) hw2).mp hw.2.2⟩
    · rw [← isPalRadius_iff_le_radius hc]
      have hu := (isPalRadius_iff_le_radius (by omega : c ≤ 2 * u.length)).mpr
        (le_refl (radius u c))
      have hu2 := hu.2.1
      refine ⟨hu.1, by omega, (hpal _ _ (by omega) (by omega)).mpr hu.2.2⟩
  · rintro ⟨hlen, hrad⟩
    refine ⟨hlen, fun a b hab hb ↦ ?_⟩
    rw [palindrome_extract_iff_le_radius hab hb,
      palindrome_extract_iff_le_radius hab (by omega : b ≤ u.length),
      hrad (a + b) (by omega)]

/-- Two arrays pal-match if and only if their Manacher arrays (from `CslibFrontier`) are equal. -/
theorem palMatch_iff_manacher_eq [DecidableEq α] [DecidableEq β] (w : Array α) (u : Array β) :
    PalMatch w.toList u.toList ↔ manacher w = manacher u := by
  rw [palMatch_iff_radius_eq]
  constructor
  · rintro ⟨hlen, hrad⟩
    have hsize : w.size = u.size := by simpa only [Array.length_toList] using hlen
    apply Array.ext
    · rw [size_manacher, size_manacher, hsize]
    · intro i hi₁ hi₂
      rw [getElem_manacher, getElem_manacher]
      exact hrad i (by rw [size_manacher] at hi₁; simp only [Array.length_toList]; omega)
  · intro heq
    have hsize : (manacher w).size = (manacher u).size := congrArg Array.size heq
    rw [size_manacher, size_manacher] at hsize
    have hlen : w.toList.length = u.toList.length := by
      simp only [Array.length_toList]; omega
    refine ⟨hlen, fun c hc ↦ ?_⟩
    have := congrArg (fun a ↦ a.getD c 0) heq
    simpa only [getD_manacher] using this

/-- The maximal palindrome length at center `c` of `w` (`2 * radius w c + c % 2` for valid
centers `c ≤ 2 * w.length`). -/
def maxPalLen [DecidableEq α] (w : List α) (c : ℕ) : ℕ :=
  (maxPalindrome w c).length

theorem maxPalLen_eq [DecidableEq α] (w : List α) {c : ℕ} (hc : c ≤ 2 * w.length) :
    maxPalLen w c = 2 * radius w c + c % 2 :=
  length_maxPalindrome w hc

/-- Palindromic match for a suffix `w.drop i`. -/
theorem PalMatch.drop_palindrome_iff {w : List α} {u : List β} (h : PalMatch w u) {i : ℕ}
    (hi : i ≤ w.length) : (w.drop i).Palindrome ↔ (u.drop i).Palindrome := by
  have h1 := h.2 i w.length hi le_rfl
  rw [extract_length_eq_drop w i, h.1, extract_length_eq_drop u i] at h1
  exact h1

/-! ## Periods, periodicity, and the Fine–Wilf lemma -/

/-- `d` is a period of the list `w` if `w[i]? = w[i + d]?` whenever `i + d < w.length`. -/
def IsPeriod (w : List α) (d : ℕ) : Prop :=
  ∀ i, i + d < w.length → w[i]? = w[i + d]?

theorem isPeriod_iff (w : List α) (d : ℕ) :
    IsPeriod w d ↔ ∀ i, i + d < w.length → w[i]? = w[i + d]? :=
  Iff.rfl

theorem isPeriod_zero (w : List α) : IsPeriod w 0 := fun _ _ ↦ rfl

theorem isPeriod_of_length_le (w : List α) {d : ℕ} (hd : w.length ≤ d) : IsPeriod w d :=
  fun _ hi ↦ (Nat.not_lt.mpr (Nat.le_add_left d _) (hi.trans_le hd)).elim

theorem IsPeriod.mul {w : List α} {d : ℕ} (hper : IsPeriod w d) (k : ℕ) :
    IsPeriod w (k * d) := by
  induction k with
  | zero => simpa only [Nat.zero_mul] using isPeriod_zero w
  | succ k ih =>
    intro i hi
    rw [Nat.succ_mul] at hi ⊢
    rw [ih i (by omega), ← Nat.add_assoc, hper (i + k * d) (by omega)]

theorem IsPeriod.mod_eq {w : List α} {d : ℕ} (hper : IsPeriod w d) {i : ℕ}
    (hi : i < w.length) : w[i]? = w[i % d]? := by
  have hdiv : i % d + (i / d) * d = i := by
    rw [Nat.mul_comm, Nat.mod_add_div]
  have := (hper.mul (i / d)) (i % d) (by omega)
  rw [hdiv] at this
  exact this.symm

theorem IsPeriod.eq_of_mod_eq {w : List α} {d : ℕ} (hper : IsPeriod w d)
    {i j : ℕ} (hi : i < w.length) (hj : j < w.length) (hmod : i % d = j % d) :
    w[i]? = w[j]? := by
  rw [hper.mod_eq hi, hper.mod_eq hj, hmod]

theorem IsPeriod.extract {w : List α} {d : ℕ} (hper : IsPeriod w d) {a b : ℕ}
    (hb : b ≤ w.length) : IsPeriod (w.extract a b) d := by
  intro i hi
  simp only [List.extract_eq_take_drop, List.length_take, List.length_drop] at hi
  have hi1 : i < b - a := by omega
  have hi2 : i + d < b - a := by omega
  simp only [List.extract_eq_take_drop, List.getElem?_take, List.getElem?_drop, hi1, hi2,
    ↓reduceIte, ← Nat.add_assoc]
  exact hper (a + i) (by omega)

theorem IsPeriod.drop {w : List α} {d : ℕ} (hper : IsPeriod w d) (k : ℕ) :
    IsPeriod (w.drop k) d := by
  intro i hi
  rw [List.length_drop] at hi
  rw [List.getElem?_drop, List.getElem?_drop, ← Nat.add_assoc]
  exact hper (k + i) (by omega)

theorem IsPeriod.take {w : List α} {d : ℕ} (hper : IsPeriod w d) (k : ℕ) :
    IsPeriod (w.take k) d := by
  intro i hi
  rw [List.length_take] at hi
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)]
  exact hper i (by omega)

/-- A string `w` is *periodic* if it has a positive period `d` with at least two full repetitions
(`2 * d ≤ w.length`), matching Section 2 (`main.tex:208`). -/
def IsPeriodic (w : List α) : Prop :=
  ∃ d, 0 < d ∧ 2 * d ≤ w.length ∧ IsPeriod w d

theorem isPeriodic_iff (w : List α) :
    IsPeriodic w ↔ ∃ d, 0 < d ∧ 2 * d ≤ w.length ∧ IsPeriod w d :=
  Iff.rfl

instance instDecidableIsPeriod [DecidableEq α] (w : List α) (d : ℕ) : Decidable (IsPeriod w d) :=
  decidable_of_iff (∀ i : Fin w.length, i.val + d < w.length → w[i.val]? = w[i.val + d]?)
    (by
      rw [isPeriod_iff]
      exact ⟨fun h i hi ↦ h ⟨i, by omega⟩ hi, fun h i hi ↦ h i.val hi⟩)

instance instDecidableIsPeriodic [DecidableEq α] (w : List α) : Decidable (IsPeriodic w) :=
  decidable_of_iff
    (∃ d : Fin (w.length + 1), 0 < d.val ∧ 2 * d.val ≤ w.length ∧ IsPeriod w d.val)
    (by
      rw [isPeriodic_iff]
      exact ⟨fun ⟨d, h1, h2, h3⟩ ↦ ⟨d.val, h1, h2, h3⟩,
        fun ⟨d, h1, h2, h3⟩ ↦ ⟨⟨d, by omega⟩, h1, h2, h3⟩⟩)

/-- The minimal positive period of a non-empty list `w` (and `0` for the empty list). -/
def minPeriod [DecidableEq α] (w : List α) : ℕ :=
  if h : 0 < w.length then
    Nat.find (⟨w.length, h, isPeriod_of_length_le w le_rfl⟩ : ∃ d, 0 < d ∧ IsPeriod w d)
  else 0

theorem minPeriod_pos [DecidableEq α] {w : List α} (hw : 0 < w.length) : 0 < minPeriod w := by
  simp only [minPeriod, hw, ↓reduceDIte]
  exact (Nat.find_spec (⟨w.length, hw, isPeriod_of_length_le w le_rfl⟩ :
    ∃ d, 0 < d ∧ IsPeriod w d)).1

theorem isPeriod_minPeriod [DecidableEq α] (w : List α) : IsPeriod w (minPeriod w) := by
  by_cases hw : 0 < w.length
  · simp only [minPeriod, hw, ↓reduceDIte]
    exact (Nat.find_spec (⟨w.length, hw, isPeriod_of_length_le w le_rfl⟩ :
      ∃ d, 0 < d ∧ IsPeriod w d)).2
  · simp only [minPeriod, hw, ↓reduceDIte]
    exact isPeriod_zero w

theorem minPeriod_le_of_isPeriod [DecidableEq α] {w : List α} {d : ℕ} (hd : 0 < d)
    (hper : IsPeriod w d) : minPeriod w ≤ d := by
  by_cases hw : 0 < w.length
  · simp only [minPeriod, hw, ↓reduceDIte]
    exact Nat.find_min' _ ⟨hd, hper⟩
  · simp only [minPeriod, hw, ↓reduceDIte]
    exact Nat.zero_le d

theorem minPeriod_le_length [DecidableEq α] (w : List α) : minPeriod w ≤ w.length := by
  by_cases hw : 0 < w.length
  · exact minPeriod_le_of_isPeriod hw (isPeriod_of_length_le w le_rfl)
  · simp only [minPeriod, hw, ↓reduceDIte]
    exact Nat.zero_le _

theorem isPeriodic_iff_minPeriod [DecidableEq α] (w : List α) :
    IsPeriodic w ↔ 0 < w.length ∧ 2 * minPeriod w ≤ w.length := by
  constructor
  · rintro ⟨d, hd, h2d, hper⟩
    have hw : 0 < w.length := by omega
    exact ⟨hw, by have := minPeriod_le_of_isPeriod hd hper; omega⟩
  · rintro ⟨hw, h2d⟩
    exact ⟨minPeriod w, minPeriod_pos hw, h2d, isPeriod_minPeriod w⟩

/-- **Fine–Wilf Periodicity Lemma** (Fine & Wilf 1965, cited in Section 2, `main.tex:208`):
if a string `w` has two positive periods `p` and `q` and satisfies
`p + q - Nat.gcd p q ≤ w.length`, then `Nat.gcd p q` is also a period of `w`. -/
theorem fineWilf_isPeriod {w : List α} {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hper_p : IsPeriod w p) (hper_q : IsPeriod w q)
    (hlen : p + q - Nat.gcd p q ≤ w.length) : IsPeriod w (Nat.gcd p q) := by
  induction hs : p + q using Nat.strong_induction_on generalizing p q w with
  | ind s ih =>
    have hlt_case : ∀ {a b : ℕ} {v : List α}, 0 < a → 0 < b → a < b → a + b = s →
        IsPeriod v a → IsPeriod v b → a + b - Nat.gcd a b ≤ v.length →
        IsPeriod v (Nat.gcd a b) := by
      intro a b v ha hb hab hsum hpa hpb hvlen
      have hgcd : Nat.gcd a (b - a) = Nat.gcd a b := by
        rw [Nat.gcd_comm a (b - a), Nat.gcd_sub_self_left hab.le, Nat.gcd_comm]
      have hdrop_a : IsPeriod (v.drop a) a := hpa.drop a
      have hdrop_ba : IsPeriod (v.drop a) (b - a) := by
        intro i hi
        rw [List.length_drop] at hi
        rw [List.getElem?_drop, List.getElem?_drop]
        have h1 : v[a + i]? = v[i]? := by
          rw [Nat.add_comm]; exact (hpa i (by omega)).symm
        have h2 : v[i]? = v[i + b]? := hpb i (by omega)
        have h3 : a + (i + (b - a)) = i + b := by omega
        rw [h3]
        exact h1.trans h2
      have hlen_drop : a + (b - a) - Nat.gcd a (b - a) ≤ (v.drop a).length := by
        rw [List.length_drop, hgcd]; omega
      have hgcd_drop : IsPeriod (v.drop a) (Nat.gcd a b) := by
        rw [← hgcd]
        exact ih (a + (b - a)) (by omega) ha (by omega) hdrop_a hdrop_ba hlen_drop rfl
      set g := Nat.gcd a b
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b ha
      have hg_le_a : g ≤ a := Nat.gcd_le_left b ha
      have hg_le_b : g ≤ b := Nat.gcd_le_right a hb
      intro i hi
      by_cases hi_ge : a ≤ i
      · have hstep := hgcd_drop (i - a) (by rw [List.length_drop]; omega)
        rw [List.getElem?_drop, List.getElem?_drop,
          show a + (i - a) = i by omega, show a + (i - a + g) = i + g by omega] at hstep
        exact hstep
      · have hi_lt : i < a := Nat.lt_of_not_ge hi_ge
        by_cases h1 : i + g + a < v.length
        · have hstep := hgcd_drop i (by rw [List.length_drop]; omega)
          rw [List.getElem?_drop, List.getElem?_drop] at hstep
          rw [hpa i (by omega), hpa (i + g) (by omega), Nat.add_comm i a,
            show i + g + a = a + (i + g) by omega]
          exact hstep
        · have hdiv_a : g ∣ a := Nat.gcd_dvd_left a b
          have hdiv_b : g ∣ b := Nat.gcd_dvd_right a b
          have hdiv_ba : g ∣ (b - a) := Nat.dvd_sub hdiv_b hdiv_a
          have hg_le_ba : g ≤ b - a := Nat.le_of_dvd (by omega) hdiv_ba
          have hi_ge_ag : a ≤ i + g := by
            by_contra hlt2
            obtain ⟨k, hk⟩ := hdiv_ba
            have hk1 : 1 ≤ k := by rcases k with _ | k <;> omega
            rcases eq_or_lt_of_le hk1 with rfl | hk2
            · omega
            · have : 2 * g ≤ b - a := by nlinarith
              omega
          have hia_lt : i + a < v.length := by omega
          have hdiv_ag : g ∣ (a - g) := Nat.dvd_sub hdiv_a (dvd_refl g)
          obtain ⟨m, hm⟩ := hdiv_ag
          have hper_ag : IsPeriod (v.drop a) (a - g) := by
            rw [hm, Nat.mul_comm]
            exact hgcd_drop.mul m
          have hstep := hper_ag (i + g - a) (by rw [List.length_drop]; omega)
          rw [List.getElem?_drop, List.getElem?_drop,
            show a + (i + g - a) = i + g by omega,
            show a + (i + g - a + (a - g)) = i + a by omega] at hstep
          exact (hpa i hia_lt).trans hstep.symm
    rcases lt_trichotomy p q with hlt | rfl | hgt
    · exact hlt_case hp hq hlt hs hper_p hper_q hlen
    · simpa only [Nat.gcd_self] using hper_p
    · rw [Nat.gcd_comm]
      exact hlt_case hq hp hgt (by omega) hper_q hper_p (by rw [Nat.gcd_comm]; omega)

/-- For a periodic string with two periods `p, q` each at most half its length,
`Nat.gcd p q` is also a period (Section 2, `main.tex:208`). -/
theorem fineWilf_of_two_mul_le {w : List α} {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hper_p : IsPeriod w p) (hper_q : IsPeriod w q)
    (h2p : 2 * p ≤ w.length) (h2q : 2 * q ≤ w.length) : IsPeriod w (Nat.gcd p q) :=
  fineWilf_isPeriod hp hq hper_p hper_q (by omega)

/-- If `d` is any positive period of a word `w` with `2 * d ≤ w.length`, then `minPeriod w ∣ d`. -/
theorem minPeriod_dvd_of_two_mul_le [DecidableEq α] {w : List α} {d : ℕ} (hd : 0 < d)
    (hper : IsPeriod w d) (h2d : 2 * d ≤ w.length) : minPeriod w ∣ d := by
  have hw : 0 < w.length := by omega
  have hmp_pos : 0 < minPeriod w := minPeriod_pos hw
  have hmp_le : minPeriod w ≤ d := minPeriod_le_of_isPeriod hd hper
  have hgcd_per : IsPeriod w (Nat.gcd (minPeriod w) d) :=
    fineWilf_isPeriod hmp_pos hd (isPeriod_minPeriod w) hper (by omega)
  have hmp_le_gcd : minPeriod w ≤ Nat.gcd (minPeriod w) d :=
    minPeriod_le_of_isPeriod (Nat.gcd_pos_of_pos_left d hmp_pos) hgcd_per
  have hgcd_eq : Nat.gcd (minPeriod w) d = minPeriod w :=
    le_antisymm (Nat.gcd_le_left d hmp_pos) hmp_le_gcd
  rw [← hgcd_eq]
  exact Nat.gcd_dvd_right (minPeriod w) d

/-! ## Lemma 2.1 (`p:pal-per`): Palindromic suffixes and periods -/

/-- **Lemma 2.1** (`p:pal-per`, `main.tex:214-216`, I et al. CPM 2014):
for a palindrome `P` and a suffix `p` of `P`, `p` is a palindrome if and only if
`P.length - p.length` is a period of `P`. -/
theorem palindrome_suffix_iff_isPeriod {P p : List α} (hP : P.Palindrome) (hp : p <:+ P) :
    p.Palindrome ↔ IsPeriod P (P.length - p.length) := by
  obtain ⟨u, rfl⟩ := hp
  have hlen : (u ++ p).length - p.length = u.length := by
    simp only [List.length_append]; omega
  rw [hlen, List.Palindrome.iff_getElem?, isPeriod_iff]
  rw [List.Palindrome.iff_getElem?] at hP
  constructor
  · intro hp_pal i hi
    rw [List.length_append] at hi
    have hi_lt : i < p.length := by omega
    have h1 : (u ++ p)[u.length + i]? = p[i]? := by
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    have h2 : (u ++ p)[(u ++ p).length - 1 - i]? = p[p.length - 1 - i]? := by
      have hidx : (u ++ p).length - 1 - i = u.length + (p.length - 1 - i) := by
        simp only [List.length_append]; omega
      rw [hidx, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    have hP_i := hP i (by rw [List.length_append]; omega)
    rw [hP_i, h2, ← hp_pal i hi_lt, ← h1, Nat.add_comm i u.length]
  · intro hper i hi
    have h1 : p[i]? = (u ++ p)[u.length + i]? := by
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    have h2 : p[p.length - 1 - i]? = (u ++ p)[(u ++ p).length - 1 - i]? := by
      have hidx : (u ++ p).length - 1 - i = u.length + (p.length - 1 - i) := by
        simp only [List.length_append]; omega
      rw [hidx, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    rw [h1, h2, ← hP i (by rw [List.length_append]; omega), Nat.add_comm u.length i]
    exact (hper i (by rw [List.length_append]; omega)).symm

/-- Specialized form of Lemma 2.1 for `P.drop d`. -/
theorem palindrome_drop_iff_isPeriod {P : List α} (hP : P.Palindrome) {d : ℕ} (hd : d ≤ P.length) :
    (P.drop d).Palindrome ↔ IsPeriod P d := by
  have h := palindrome_suffix_iff_isPeriod hP (List.drop_suffix d P)
  have hlen : P.length - (P.drop d).length = d := by
    rw [List.length_drop]; omega
  rwa [hlen] at h

/-- Dual form of Lemma 2.1 for prefixes: for a palindrome `P`, `P.take (P.length - d)` is a
palindrome iff `d` is a period of `P`. -/
theorem palindrome_take_sub_iff_isPeriod {P : List α} (hP : P.Palindrome) {d : ℕ}
    (hd : d ≤ P.length) : (P.take (P.length - d)).Palindrome ↔ IsPeriod P d := by
  rw [← palindrome_drop_iff_isPeriod hP hd]
  have hrev : (P.take (P.length - d)).reverse = P.drop d := by
    conv_rhs => rw [← List.Palindrome.iff_reverse_eq.mp hP]
    rw [List.drop_reverse]
  rw [List.Palindrome.iff_reverse_eq, List.Palindrome.iff_reverse_eq]
  constructor
  · intro h
    rw [← hrev, List.reverse_reverse, h]
  · intro h
    have h1 := congrArg List.reverse h
    rw [List.reverse_reverse, ← hrev, List.reverse_reverse] at h1
    exact h1

/-! ## Definition 2.2: Palindromically dependent indices -/

/-- **Definition 2.2** (`main.tex:218-220`): an index `m < w.length` is *palindromically dependent*
in `w` iff there exists a palindromic substring `w.extract a b` (representing closed substring
`S[a..b-1]` with center `(a + b - 1) / 2`) such that `c_p < m ≤ b - 1`, i.e.,
`a + b ≤ 2 * m` and `m < b`. -/
def IsPalDependent (w : List α) (m : ℕ) : Prop :=
  ∃ a b, a < b ∧ b ≤ w.length ∧ (w.extract a b).Palindrome ∧ a + b ≤ 2 * m ∧ m < b

theorem isPalDependent_iff (w : List α) (m : ℕ) :
    IsPalDependent w m ↔
      ∃ a b, a < b ∧ b ≤ w.length ∧ (w.extract a b).Palindrome ∧ a + b ≤ 2 * m ∧ m < b :=
  Iff.rfl

/-- Equivalent suffix characterization of palindromic dependence: an index `m < w.length` is
palindromically dependent iff there exists `i < m` such that `w.extract i (m + 1)` is a
non-trivial palindromic suffix of `w.take (m + 1)`. -/
theorem isPalDependent_iff_exists_pal_suffix {w : List α} {m : ℕ} (hm : m < w.length) :
    IsPalDependent w m ↔ ∃ i < m, (w.extract i (m + 1)).Palindrome := by
  constructor
  · rintro ⟨a, b, hab, hb, hpal, hcen, hmb⟩
    refine ⟨a + b - (m + 1), by omega, ?_⟩
    exact hpal.extract_of_le hb (by omega) (by omega) (by omega)
  · rintro ⟨i, him, hpal⟩
    exact ⟨i, m + 1, by omega, by omega, hpal, by omega, by omega⟩

/-- Palindromic dependence is invariant under pal-matching. -/
theorem PalMatch.isPalDependent_iff {w : List α} {u : List β} (h : PalMatch w u) (m : ℕ) :
    IsPalDependent w m ↔ IsPalDependent u m := by
  simp only [IsPalDependent, ← h.1]
  constructor
  · rintro ⟨a, b, hab, hb, hpal, hcen, hmb⟩
    exact ⟨a, b, hab, hb, (h.2 a b hab.le hb).mp hpal, hcen, hmb⟩
  · rintro ⟨a, b, hab, hb, hpal, hcen, hmb⟩
    exact ⟨a, b, hab, hb, (h.2 a b hab.le hb).mpr hpal, hcen, hmb⟩

/-- A palindromically dependent index `m` must equal some earlier character `w[i]?` (`i < m`)
via a palindromic substring `w.extract i (m + 1)`. -/
theorem IsPalDependent.exists_earlier_eq {w : List α} {m : ℕ} (hm : m < w.length)
    (hdep : IsPalDependent w m) :
    ∃ i < m, (w.extract i (m + 1)).Palindrome ∧ w[i]? = w[m]? := by
  obtain ⟨i, him, hpal⟩ := (isPalDependent_iff_exists_pal_suffix hm).mp hdep
  refine ⟨i, him, hpal, ?_⟩
  rw [List.palindrome_extract_iff (by omega)] at hpal
  simpa only [show i + (m + 1) - 1 - i = m by omega] using hpal i le_rfl (by omega)

/-! ## Definition 2.3: Palindromic Zimin words -/

/-- **Definition 2.3** (`main.tex:228-230`): palindromic Zimin words $Z^P_k$ for `k ≥ 1`.
`IsPalZiminWord 1 w` holds iff `w` is a non-empty palindrome; `IsPalZiminWord (k + 1) w`
(for `k ≥ 1`) holds iff `w = z ++ p ++ z` for a palindromic Zimin word `z` of order `k` and a
non-empty palindrome `p`. (Non-emptiness follows the standard Zimin-word definition at
`main.tex:222-226`, guaranteeing `|Z^P_k| ≥ 2^k - 1`.) -/
inductive IsPalZiminWord : ℕ → List α → Prop
  | base {w : List α} (hpal : w.Palindrome) (hne : 0 < w.length) : IsPalZiminWord 1 w
  | step {k : ℕ} {z p : List α} (hk : 1 ≤ k) (hz : IsPalZiminWord k z)
      (hp : p.Palindrome) (hp_ne : 0 < p.length) :
      IsPalZiminWord (k + 1) (z ++ p ++ z)

theorem IsPalZiminWord.palindrome {k : ℕ} {w : List α} (h : IsPalZiminWord k w) : w.Palindrome := by
  induction h with
  | base hpal _ => exact hpal
  | step _ _ hp _ ih =>
    rw [List.Palindrome.iff_reverse_eq] at ih hp ⊢
    simp only [List.reverse_append, List.append_assoc, ih, hp]

theorem IsPalZiminWord.length_ge {k : ℕ} {w : List α} (h : IsPalZiminWord k w) :
    2 ^ k - 1 ≤ w.length := by
  induction h with
  | base _ hne => omega
  | @step m z p _ _ _ hp_ne ih =>
    simp only [List.length_append]
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [Nat.pow_succ]
    omega

theorem IsPalZiminWord.pos_order {k : ℕ} {w : List α} (h : IsPalZiminWord k w) : 1 ≤ k := by
  cases h with
  | base _ _ => exact le_rfl
  | step hk _ _ _ => omega

/-! ## Word powers and Observation 4.4 (`o:per-pal-struc`) -/

/-- `repeatWord w k` is the `k`-fold concatenation $w^k$ (`main.tex:208`). -/
def repeatWord (w : List α) : ℕ → List α
  | 0 => []
  | k + 1 => repeatWord w k ++ w

@[simp]
theorem repeatWord_zero (w : List α) : repeatWord w 0 = [] := by
  rw [repeatWord]

@[simp]
theorem repeatWord_succ (w : List α) (k : ℕ) :
    repeatWord w (k + 1) = repeatWord w k ++ w := by
  rw [repeatWord]

@[simp]
theorem length_repeatWord (w : List α) (k : ℕ) : (repeatWord w k).length = k * w.length := by
  induction k with
  | zero => simp only [repeatWord_zero, List.length_nil, Nat.zero_mul]
  | succ k ih =>
    simp only [repeatWord_succ, List.length_append, ih, Nat.succ_mul]

theorem repeatWord_append_comm (w : List α) (k : ℕ) :
    w ++ repeatWord w k = repeatWord w k ++ w := by
  induction k with
  | zero => simp only [repeatWord_zero, List.append_nil, List.nil_append]
  | succ k ih =>
    rw [repeatWord_succ, ← List.append_assoc, ih, List.append_assoc]

theorem reverse_repeatWord (w : List α) (k : ℕ) :
    (repeatWord w k).reverse = repeatWord w.reverse k := by
  induction k with
  | zero => simp only [repeatWord_zero, List.reverse_nil]
  | succ k ih =>
    rw [repeatWord_succ, List.reverse_append, ih, repeatWord_succ, repeatWord_append_comm]

theorem getElem?_repeatWord_append (p q : List α) (k i : ℕ) (hp : 0 < p.length)
    (hi : i < k * p.length + q.length) (hq : q <+: p) :
    (repeatWord p k ++ q)[i]? = p[i % p.length]? := by
  induction k generalizing i with
  | zero =>
    simp only [repeatWord_zero, List.nil_append, Nat.zero_mul, Nat.zero_add] at hi ⊢
    obtain ⟨t, rfl⟩ := hq
    have hi_lt : i < q.length := hi
    have hlt_p : i < (q ++ t).length := by simp only [List.length_append]; omega
    rw [Nat.mod_eq_of_lt hlt_p, List.getElem?_append_left hi_lt]
  | succ k ih =>
    rw [repeatWord_succ, ← repeatWord_append_comm, List.append_assoc]
    by_cases hilt : i < p.length
    · rw [List.getElem?_append_left hilt, Nat.mod_eq_of_lt hilt]
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hilt)]
      have hhi : i - p.length < k * p.length + q.length := by
        rw [Nat.succ_mul] at hi; omega
      rw [ih (i - p.length) hhi]
      congr 1
      have hge : p.length ≤ i := Nat.le_of_not_lt hilt
      rw [← Nat.add_sub_cancel' hge, Nat.add_mod_left]
      simp only [Nat.add_sub_cancel_left]

/-- **Observation 4.4** (`o:per-pal-struc`, `main.tex:399-401`):
every periodic palindrome `P` can be written as `(q₀ ++ q₁)^i ++ q₀`, where `q₀` and `q₁` are
palindromes, `i ≥ 2`, and `q₀.length + q₁.length` is a positive period of `P`. -/
theorem periodic_palindrome_decomp {P : List α} (hP : P.Palindrome) (hper : IsPeriodic P) :
    ∃ q₀ q₁ : List α, ∃ i : ℕ,
      q₀.Palindrome ∧ q₁.Palindrome ∧ 2 ≤ i ∧ 0 < q₀.length + q₁.length ∧
        IsPeriod P (q₀.length + q₁.length) ∧ P = repeatWord (q₀ ++ q₁) i ++ q₀ := by
  obtain ⟨d, hd, h2d, hPd⟩ := hper
  set k := P.length / d
  set r := P.length % d
  have hk : 2 ≤ k := (Nat.le_div_iff_mul_le hd).mpr h2d
  have hr : r < d := Nat.mod_lt P.length hd
  have hlen : k * d + r = P.length := by rw [Nat.mul_comm, Nat.div_add_mod]
  set q₀ := P.take r
  set q₁ := P.extract r d
  have hq₀_len : q₀.length = r := List.length_take_of_le (by omega)
  have hq₁_len : q₁.length = d - r := by
    simp only [q₁, List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
  have hq₀q₁ : q₀ ++ q₁ = P.take d := by
    apply List.ext_getElem?
    intro j
    by_cases hj : j < r
    · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hj,
        List.getElem?_take_of_lt (by omega)]
    · by_cases hj2 : j < d
      · rw [List.getElem?_append_right (by omega), hq₀_len, List.getElem?_take_of_lt hj2]
        simp only [q₁, List.extract_eq_take_drop, List.getElem?_take, List.getElem?_drop]
        have hlt : j - r < d - r := by omega
        simp only [hlt, ↓reduceIte, Nat.add_sub_cancel' (Nat.le_of_not_lt hj)]
      · rw [List.getElem?_eq_none (by rw [List.length_append]; omega),
          List.getElem?_eq_none (by rw [List.length_take]; omega)]
  have hq₀q₁_len : (q₀ ++ q₁).length = d := by
    rw [hq₀q₁, List.length_take_of_le (by omega)]
  have hP_eq : P = repeatWord (q₀ ++ q₁) k ++ q₀ := by
    apply List.ext_getElem?
    intro j
    by_cases hj : j < P.length
    · rw [getElem?_repeatWord_append (q₀ ++ q₁) q₀ k j (by omega)
        (by rw [hq₀q₁_len, hq₀_len]; omega) (List.prefix_append q₀ q₁)]
      rw [hq₀q₁_len, hq₀q₁, List.getElem?_take_of_lt (Nat.mod_lt j hd)]
      exact hPd.mod_eq hj
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt hj),
        List.getElem?_eq_none (by
          rw [List.length_append, length_repeatWord, hq₀q₁_len, hq₀_len]; omega)]
  have hq₀_pal : q₀.Palindrome := by
    have hper_kd : IsPeriod P (k * d) := hPd.mul k
    have htake := (palindrome_take_sub_iff_isPeriod hP (d := k * d) (by omega)).mpr hper_kd
    have hsub : P.length - k * d = r := by omega
    rwa [hsub] at htake
  have hq₁_pal : q₁.Palindrome := by
    rw [List.Palindrome.iff_reverse_eq]
    have hrevP : P.reverse = P := List.Palindrome.iff_reverse_eq.mp hP
    have hrev_q₀ : q₀.reverse = q₀ := List.Palindrome.iff_reverse_eq.mp hq₀_pal
    have hrev_eq : P.reverse = repeatWord (q₀ ++ q₁.reverse) k ++ q₀ := by
      conv_lhs => rw [hP_eq]
      rw [List.reverse_append, hrev_q₀, reverse_repeatWord, List.reverse_append, hrev_q₀]
      clear hrevP hP_eq
      induction k with
      | zero => simp only [repeatWord_zero, List.append_nil, List.nil_append]
      | succ m ih =>
        rw [repeatWord_succ, ← List.append_assoc, ih, repeatWord_succ]
        simp only [List.append_assoc]
    have heq_both : repeatWord (q₀ ++ q₁.reverse) k ++ q₀ = repeatWord (q₀ ++ q₁) k ++ q₀ :=
      hrev_eq.symm.trans (hrevP.trans hP_eq)
    have hrep_eq : repeatWord (q₀ ++ q₁.reverse) k = repeatWord (q₀ ++ q₁) k :=
      List.append_cancel_right heq_both
    cases hk_eq : k with
    | zero => omega
    | succ m =>
      rw [hk_eq, repeatWord_succ, repeatWord_succ] at hrep_eq
      have hlen_m :
          (repeatWord (q₀ ++ q₁.reverse) m).length = (repeatWord (q₀ ++ q₁) m).length := by
        simp only [length_repeatWord, List.length_append, List.length_reverse]
      have hright := (List.append_inj hrep_eq hlen_m).2
      exact List.append_cancel_left hright
  refine ⟨q₀, q₁, k, hq₀_pal, hq₁_pal, hk, by omega, ?_, hP_eq⟩
  have : q₀.length + q₁.length = d := by omega
  rwa [this]

/-! ## Lemma 4.6 (`l:tomo-pal`): Equality propagation across pal-matching strings -/

/-- **Lemma 4.6** (`l:tomo-pal`, `main.tex:436-438`, Nagashita & I CPM 2023):
if `w` and `u` pal-match, `0 ≤ i < j < w.length`, `w.drop (i + 1)` and `w.drop (j + 1)` are
palindromes, and `w[i]? = w[j]?`, then `u.drop (i + 1)` and `u.drop (j + 1)` are palindromes and
`u[i]? = u[j]?`. -/
theorem palMatch_eq_of_pal_suffix {w : List α} {u : List β} (hpm : PalMatch w u)
    {i j : ℕ} (hij : i < j) (hj : j < w.length)
    (hi_pal : (w.drop (i + 1)).Palindrome) (hj_pal : (w.drop (j + 1)).Palindrome)
    (heq : w[i]? = w[j]?) :
    (u.drop (i + 1)).Palindrome ∧ (u.drop (j + 1)).Palindrome ∧ u[i]? = u[j]? := by
  have hlen_wu : w.length = u.length := hpm.1
  have hu_i : (u.drop (i + 1)).Palindrome := (hpm.drop_palindrome_iff (by omega)).mp hi_pal
  have hu_j : (u.drop (j + 1)).Palindrome := (hpm.drop_palindrome_iff (by omega)).mp hj_pal
  refine ⟨hu_i, hu_j, ?_⟩
  set n := w.length
  set k := i + n - j
  have hk_gt : i < k := by omega
  have hk_lt : k < n := by omega
  have hpal_ext_i : (w.extract (i + 1) n).Palindrome := by
    rwa [extract_length_eq_drop w (i + 1)]
  have hpal_ext_j : (w.extract (j + 1) n).Palindrome := by
    rwa [extract_length_eq_drop w (j + 1)]
  have hpal_ext_ui : (u.extract (i + 1) n).Palindrome := by
    have : u.extract (i + 1) n = u.drop (i + 1) := by
      rw [show n = u.length from hlen_wu, extract_length_eq_drop u (i + 1)]
    rwa [this]
  have hinner_w : (w.extract (i + 1) k).Palindrome := by
    have hrefl := hpal_ext_i.extract_reflect hpal_ext_j le_rfl (by omega) (by omega) le_rfl
    have he1 : i + 1 + n - n = i + 1 := by omega
    have he2 : i + 1 + n - (j + 1) = k := by omega
    rwa [he1, he2] at hrefl
  have hwk_eq_wj : w[k]? = w[j]? := by
    rw [List.palindrome_extract_iff le_rfl] at hpal_ext_i
    have := hpal_ext_i j (by omega) hj
    rw [show i + 1 + n - 1 - j = k by omega] at this
    exact this.symm
  have houter_w : (w.extract i (k + 1)).Palindrome := by
    have hstep := (List.palindrome_extract_sub_one_add_one_iff (l := w) (a := i + 1) (b := k)
      (by omega) (by omega) hk_lt).mpr
      ⟨hinner_w, by simpa only [Nat.add_sub_cancel] using heq.trans hwk_eq_wj.symm⟩
    simpa only [Nat.add_sub_cancel] using hstep
  have houter_u : (u.extract i (k + 1)).Palindrome :=
    (hpm.2 i (k + 1) (by omega) (by omega)).mp houter_w
  have hui_eq_uk : u[i]? = u[k]? := by
    rw [List.palindrome_extract_iff (by omega : k + 1 ≤ u.length)] at houter_u
    simpa only [show i + (k + 1) - 1 - i = k by omega] using houter_u i le_rfl (by omega)
  have huk_eq_uj : u[k]? = u[j]? := by
    rw [List.palindrome_extract_iff (by omega : n ≤ u.length)] at hpal_ext_ui
    have := hpal_ext_ui j (by omega) hj
    rw [show i + 1 + n - 1 - j = k by omega] at this
    exact this.symm
  exact hui_eq_uk.trans huk_eq_uj

end Papers.arxiv_2410_09984
