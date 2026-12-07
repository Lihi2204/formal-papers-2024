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

public import Papers.arxiv_2410_09984.CFArray
public import Papers.arxiv_2410_09984.Defs
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Periodic Palindromes, Centricity, and Maximal Periodic Runs

This module formalizes the combinatorial foundations of Section 5 of Michael Itzhaki,
*"Asymptotically Optimal Representation of Palindromic Structure"* (`arXiv:2410.09984v3`,
`main.tex:535-628`):

1. **Reflection-Composition Periodicity (`close_palindromes_isPeriod`)**: for any two centers
   `c₁ < c₂ ≤ 2 * w.length`, their separation `δ = c₂ - c₁` is a period of whichever maximal
   palindrome ends further left (`b₁ ≤ b₂ → IsPeriod (maxPalindrome w c₁) δ`, else
   `IsPeriod (maxPalindrome w c₂) δ`).
2. **Lemma 5.1 (Non-periodic case, `main.tex:536-541`)**: if `w` has no periodic maximal
   palindromes, `maxPalLen w` satisfies `CFSeparated 2` (hence `CFSeparated 8`) and can be stored
   directly in a single `CFArray` (`nonPeriodic_manacher_cfSeparated`,
   `nonPeriodic_manacher_cfArray`).
3. **Centric Palindromes (Def. 5.2), Lemma 5.3 & Corollary 5.4 (`main.tex:546-560`)**: any
   non-centric sub-palindrome fully contained in a periodic palindrome `P = (q₀ q₁)^k q₀` of
   minimal period `d = |q₀| + |q₁|` has length `< d` (`nonCentric_subpalindrome_length_lt`), so
   any contained sub-palindrome of length `≥ 2 * d` is centric (`centric_of_two_mul_period_le`).
   We also prove `corollary_centric_not_contained_counterexample` showing that the containment
   hypothesis cannot be dropped.
4. **Maximal Periodic Runs (`maximalRunLeft`, `maximalRunRight`) & Counterexample Witnesses**:
   we record explicit counterexamples to the literal endpoint/midpoint PPD formulas of Algorithm 4
   (`alg_find_ppd_counterexample_endpoint`, `alg_find_ppd_counterexample_midpoint`), to storing
   all PPDs in a single start-indexed CF-Array (`ppd_single_cf_counterexample` on `Fib[8]`), and
   to the fixed-`P` non-centric separation claim (`nonCentric_single_P_counterexample`). We then
   prove the exact repaired maximal-run theory:
   - `periodic_maxPalindrome_length_eq`: for every center `c` whose maximal palindrome `M_c` has
     period `d` with `2 * d ≤ |M_c|`, `maxPalLen w c = min (c - 2 * L) (2 * R - c)` unconditionally
     for the maximal `d`-run `[L, R)` containing `M_c`.
   - `distinct_maximalRuns_overlap_lt`: two distinct maximal runs of minimal periods `d₁, d₂`
     overlap in strictly fewer than `d₁ + d₂` positions.
   - `shortOrNonPeriodic_cfSeparated` (`CFSeparated 16` for centers with `|M_c| < 16 * d_c`) and
     `periodArray_cfSeparated` (`CFSeparated 1` for the minimal-period array `periodicMinPeriod w`
     on long periodic centers `|M_c| ≥ 16 * d_c`).

## Main definitions

* `Papers.arxiv_2410_09984.IsCentric`: centric palindrome center predicate (Def. 5.2,
  `main.tex:546-548`).
* `Papers.arxiv_2410_09984.IsMaximalRun`, `Papers.arxiv_2410_09984.maximalRunLeft`,
  `Papers.arxiv_2410_09984.maximalRunRight`: maximal periodic runs of period `d`.
* `Papers.arxiv_2410_09984.directLen`, `Papers.arxiv_2410_09984.periodicMinPeriod`: global
  classification of centers into short/non-periodic (`|M_c| < 16 * d_c`) and long periodic
  (`|M_c| ≥ 16 * d_c`).

## Main results

* `Papers.arxiv_2410_09984.close_palindromes_isPeriod`: reflection-composition period lemma.
* `Papers.arxiv_2410_09984.nonPeriodic_manacher_cfSeparated`,
  `Papers.arxiv_2410_09984.nonPeriodic_manacher_cfArray`: Lemma 5.1 (`main.tex:536-541`).
* `Papers.arxiv_2410_09984.nonCentric_subpalindrome_length_lt`: Lemma 5.3 (`main.tex:550-556`).
* `Papers.arxiv_2410_09984.centric_of_two_mul_period_le`: Corollary 5.4 (`main.tex:558-560`).
* `Papers.arxiv_2410_09984.periodic_maxPalindrome_length_eq`: exact `O(1)` formula for
  maximal palindromes inside maximal runs (repaired Lemma 5.7 / Algorithm 4).
* `Papers.arxiv_2410_09984.distinct_maximalRuns_overlap_lt`: Fine–Wilf overlap bound `< d₁ + d₂`.
* `Papers.arxiv_2410_09984.shortOrNonPeriodic_cfSeparated`,
  `Papers.arxiv_2410_09984.periodArray_cfSeparated`: global CF-Array separation bounds (repaired
  Lemma 5.8).
* `Papers.arxiv_2410_09984.corollary_centric_not_contained_counterexample`,
  `Papers.arxiv_2410_09984.alg_find_ppd_counterexample_endpoint`,
  `Papers.arxiv_2410_09984.alg_find_ppd_counterexample_midpoint`,
  `Papers.arxiv_2410_09984.ppd_single_cf_counterexample`,
  `Papers.arxiv_2410_09984.nonCentric_single_P_counterexample`: counterexample witnesses for
  local edge cases in the Section 5 formulations.
-/

public section

namespace Papers.arxiv_2410_09984

open Cslib.Algorithms.Lean.Palindrome

variable {α : Type*}

/-! ## Helpers for `maxPalindrome` endpoints and reflection composition -/

/-- Left endpoint of `maxPalindrome w c`. -/
def maxPalLeft [DecidableEq α] (w : List α) (c : ℕ) : ℕ :=
  c / 2 - radius w c

/-- Right endpoint (exclusive) of `maxPalindrome w c`. -/
def maxPalRight [DecidableEq α] (w : List α) (c : ℕ) : ℕ :=
  (c + 1) / 2 + radius w c

theorem maxPalindrome_eq_extract [DecidableEq α] (w : List α) (c : ℕ) :
    maxPalindrome w c = w.extract (maxPalLeft w c) (maxPalRight w c) := by
  unfold maxPalindrome maxPalLeft maxPalRight
  rfl

theorem maxPalLeft_add_right [DecidableEq α] (w : List α) (c : ℕ) :
    maxPalLeft w c + maxPalRight w c = c := by
  have hle := radius_le_half w c
  simp only [maxPalLeft, maxPalRight]
  omega

theorem maxPalRight_sub_left [DecidableEq α] (w : List α) {c : ℕ} (hc : c ≤ 2 * w.length) :
    maxPalRight w c - maxPalLeft w c = maxPalLen w c := by
  have hle := radius_le_half w c
  rw [maxPalLen_eq w hc]
  simp only [maxPalLeft, maxPalRight]
  omega

theorem maxPalRight_le_length [DecidableEq α] (w : List α) {c : ℕ} (hc : c ≤ 2 * w.length) :
    maxPalRight w c ≤ w.length :=
  add_radius_le_length w hc

theorem length_maxPalindrome_eq [DecidableEq α] (w : List α) {c : ℕ} (hc : c ≤ 2 * w.length) :
    (maxPalindrome w c).length = maxPalLen w c :=
  (length_maxPalindrome w hc).trans (maxPalLen_eq w hc).symm

private theorem getElem?_extract_of_lt {l : List α} {a b i : ℕ} (hi : i < b - a) :
    (l.extract a b)[i]? = l[a + i]? := by
  simp only [List.extract_eq_take_drop, List.getElem?_take, hi, ↓reduceIte, List.getElem?_drop]

/-- **Reflection-Composition Periodicity Lemma**: for any two centers `c₁ < c₂ ≤ 2 * w.length`
with separation `δ = c₂ - c₁`, `δ` is a period of `maxPalindrome w c₁` if `b₁ ≤ b₂`, and a period
of `maxPalindrome w c₂` if `b₂ < b₁`. -/
theorem close_palindromes_isPeriod [DecidableEq α] (w : List α) {c₁ c₂ : ℕ}
    (h12 : c₁ < c₂) (hc₂ : c₂ ≤ 2 * w.length) :
    (maxPalRight w c₁ ≤ maxPalRight w c₂ → IsPeriod (maxPalindrome w c₁) (c₂ - c₁)) ∧
    (maxPalRight w c₂ < maxPalRight w c₁ → IsPeriod (maxPalindrome w c₂) (c₂ - c₁)) := by
  have hc₁ : c₁ ≤ 2 * w.length := by omega
  set a₁ := maxPalLeft w c₁
  set b₁ := maxPalRight w c₁
  set a₂ := maxPalLeft w c₂
  set b₂ := maxPalRight w c₂
  set δ := c₂ - c₁
  have hab₁ : a₁ + b₁ = c₁ := maxPalLeft_add_right w c₁
  have hab₂ : a₂ + b₂ = c₂ := maxPalLeft_add_right w c₂
  have hb₁_le : b₁ ≤ w.length := maxPalRight_le_length w hc₁
  have hb₂_le : b₂ ≤ w.length := maxPalRight_le_length w hc₂
  have hpal₁ : (w.extract a₁ b₁).Palindrome :=
    maxPalindrome_eq_extract w c₁ ▸ palindrome_maxPalindrome w c₁
  have hpal₂ : (w.extract a₂ b₂).Palindrome :=
    maxPalindrome_eq_extract w c₂ ▸ palindrome_maxPalindrome w c₂
  have hlen₁ : (maxPalindrome w c₁).length = b₁ - a₁ := by
    rw [length_maxPalindrome_eq w hc₁, maxPalRight_sub_left w hc₁]
  have hlen₂ : (maxPalindrome w c₂).length = b₂ - a₂ := by
    rw [length_maxPalindrome_eq w hc₂, maxPalRight_sub_left w hc₂]
  have hrefl₁ : ∀ x, a₁ ≤ x → x < b₁ → w[x]? = w[c₁ - 1 - x]? := by
    intro x hx1 hx2
    have h := (List.palindrome_extract_iff hb₁_le).mp hpal₁ x hx1 hx2
    rwa [hab₁] at h
  have hrefl₂ : ∀ y, a₂ ≤ y → y < b₂ → w[y]? = w[c₂ - 1 - y]? := by
    intro y hy1 hy2
    have h := (List.palindrome_extract_iff hb₂_le).mp hpal₂ y hy1 hy2
    rwa [hab₂] at h
  constructor
  · intro hb_le
    rw [isPeriod_iff]
    intro i hi
    rw [hlen₁] at hi
    rw [maxPalindrome_eq_extract, getElem?_extract_of_lt (by omega),
      getElem?_extract_of_lt (by omega)]
    set x := a₁ + i
    set y := c₁ - 1 - x
    have hxy : w[x]? = w[y]? := hrefl₁ x (by omega) (by omega)
    have hyz : w[y]? = w[c₂ - 1 - y]? := hrefl₂ y (by omega) (by omega)
    have hidx : c₂ - 1 - y = a₁ + (i + δ) := by omega
    rw [hxy, hyz, hidx]
  · intro hb_lt
    rw [isPeriod_iff]
    intro i hi
    rw [hlen₂] at hi
    rw [maxPalindrome_eq_extract, getElem?_extract_of_lt (by omega),
      getElem?_extract_of_lt (by omega)]
    set x := a₂ + i
    set x' := x + δ
    set y' := c₂ - 1 - x'
    have h1 : w[x']? = w[y']? := hrefl₂ x' (by omega) (by omega)
    have h2 : w[y']? = w[c₁ - 1 - y']? := hrefl₁ y' (by omega) (by omega)
    have hidx : c₁ - 1 - y' = x := by omega
    rw [show a₂ + (i + δ) = x' by omega, h1, h2, hidx]

/-! ## Lemma 5.1: Non-periodic case (`main.tex:536-541`) -/

private theorem cfSeparated_of_lt {C n : ℕ} {A : ℕ → ℕ}
    (h : ∀ c₁ c₂, c₁ < c₂ → c₂ < n → C * (c₂ - c₁) < min (A c₁) (A c₂) → False) :
    CFSeparated C n A := by
  rw [cfSeparated_iff]
  intro c₁ c₂ hc₁ hc₂ hne
  wlog hlt : c₁ < c₂ generalizing c₁ c₂
  · have hgt : c₂ < c₁ := lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne.symm
    rw [min_comm, Nat.dist_comm]
    exact this c₂ c₁ hc₂ hc₁ hne.symm hgt
  by_contra hbig
  have hdist : Nat.dist c₁ c₂ = c₂ - c₁ := by rw [Nat.dist_eq_max_sub_min]; omega
  rw [hdist] at hbig
  exact h c₁ c₂ hlt hc₂ (Nat.lt_of_not_ge hbig)

/-- **Lemma 5.1** (`main.tex:536-541`): if a string `w` contains no periodic maximal palindromes,
then its maximal palindrome length array `maxPalLen w` satisfies `CFSeparated 2` (and hence
`CFSeparated 8`). -/
theorem nonPeriodic_manacher_cfSeparated [DecidableEq α] (w : List α)
    (hnp : ∀ c ≤ 2 * w.length, ¬ IsPeriodic (maxPalindrome w c)) :
    CFSeparated 2 (2 * w.length + 1) (maxPalLen w) := by
  refine cfSeparated_of_lt fun c₁ c₂ hlt hc₂ hbig ↦ ?_
  set δ := c₂ - c₁
  have hδ_pos : 0 < δ := by omega
  have hlen₁ : 2 * δ ≤ (maxPalindrome w c₁).length := by
    rw [length_maxPalindrome_eq w (by omega)]; omega
  have hlen₂ : 2 * δ ≤ (maxPalindrome w c₂).length := by
    rw [length_maxPalindrome_eq w (by omega)]; omega
  have hclose := close_palindromes_isPeriod w hlt (by omega)
  rcases le_or_gt (maxPalRight w c₁) (maxPalRight w c₂) with hle | hgt
  · exact hnp c₁ (by omega) ((isPeriodic_iff _).mpr ⟨δ, hδ_pos, hlen₁, hclose.1 hle⟩)
  · exact hnp c₂ (by omega) ((isPeriodic_iff _).mpr ⟨δ, hδ_pos, hlen₂, hclose.2 hgt⟩)

/-- **Lemma 5.1 (CF-Array realization)**: when `w` has no periodic maximal palindromes,
`CFArray.build (2 * w.length + 1) 1 w.length (maxPalLen w)` retrieves every `maxPalLen w c`
in `≤ Nat.logStar (maxPalLen w c) + 1` steps and `≤ 48 * (2 * w.length + 1) + 21` bits. -/
theorem nonPeriodic_manacher_cfArray [DecidableEq α] (w : List α)
    (hnp : ∀ c ≤ 2 * w.length, ¬ IsPeriodic (maxPalindrome w c)) :
    let cf := CFArray.build (2 * w.length + 1) 1 w.length (maxPalLen w)
    (∀ c ≤ 2 * w.length, cf.find c = maxPalLen w c) ∧
    (∀ c ≤ 2 * w.length, cf.findSteps c ≤ Nat.logStar (maxPalLen w c) + 1) ∧
    cf.bitSize ≤ 48 * (2 * w.length + 1) + 21 := by
  have hsep : CFSeparated (2 ^ 1) (2 * w.length + 1) (maxPalLen w) :=
    nonPeriodic_manacher_cfSeparated w hnp
  have hbound : ∀ c < 2 * w.length + 1, maxPalLen w c ≤ w.length := fun c hc ↦ by
    have h1 := maxPalRight_le_length w (by omega : c ≤ 2 * w.length)
    have h2 := maxPalRight_sub_left w (by omega : c ≤ 2 * w.length)
    omega
  refine ⟨fun c hc ↦ CFArray.find_eq hsep hbound (by omega),
    fun c hc ↦ CFArray.findSteps_le hsep hbound (by omega), ?_⟩
  have hlin := CFArray.bitSize_linear_le hsep hbound (by omega : w.length ≤ 2 * (2 * w.length + 1))
  omega

/-! ## Centric Palindromes (Def. 5.2), Lemma 5.3, and Corollary 5.4 (`main.tex:546-560`) -/

/-- **Centric Palindrome** (Definition 5.2, `main.tex:546-548`): relative to a periodic palindrome
`P = (q₀ ++ q₁)^k ++ q₀` with palindromic blocks `q₀, q₁`, an internal center `c` (`0 ≤ c ≤ 2*|P|`)
is *centric* if it coincides with the center of a `q₀` block (`2 * j * d + |q₀|`) or a `q₁` block
(`(2 * j + 1) * d + |q₀|`), i.e., `∃ t, c = t * (|q₀| + |q₁|) + |q₀|`. -/
def IsCentric (q₀ q₁ : List α) (c : ℕ) : Prop :=
  ∃ t : ℕ, c = t * (q₀.length + q₁.length) + q₀.length

theorem isCentric_iff (q₀ q₁ : List α) (c : ℕ) :
    IsCentric q₀ q₁ c ↔ ∃ t : ℕ, c = t * (q₀.length + q₁.length) + q₀.length :=
  Iff.rfl

/-- **Lemma 5.3** (`main.tex:550-556`): let `P = (q₀ ++ q₁)^k ++ q₀` be a palindrome with
minimal period `d = q₀.length + q₁.length = minPeriod P` (in particular any periodic palindrome
from `periodic_palindrome_decomp`). Then every non-centric sub-palindrome `P.extract a b` fully
contained in `P` has length `< d`. -/
theorem nonCentric_subpalindrome_length_lt [DecidableEq α] {P q₀ q₁ : List α} {k : ℕ}
    (hP : P.Palindrome) (hP_eq : P = repeatWord (q₀ ++ q₁) k ++ q₀)
    (hd_pos : 0 < q₀.length + q₁.length)
    (hmin : minPeriod P = q₀.length + q₁.length)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ P.length)
    (hpal : (P.extract a b).Palindrome)
    (hnc : ¬ IsCentric q₀ q₁ (a + b)) :
    b - a < q₀.length + q₁.length := by
  by_contra hge
  set d := q₀.length + q₁.length
  have hd_le : d ≤ b - a := Nat.le_of_not_lt hge
  have hP_len : P.length = k * d + q₀.length := by
    rw [hP_eq, List.length_append, length_repeatWord, List.length_append]
  have hP_per : IsPeriod P d := by
    rw [isPeriod_iff]
    intro i hi
    have hP_len' : P.length = k * (q₀ ++ q₁).length + q₀.length := by
      simp only [List.length_append]; exact hP_len
    rw [hP_eq,
      getElem?_repeatWord_append (q₀ ++ q₁) q₀ k i (by simp only [List.length_append]; omega)
        (by omega) (List.prefix_append q₀ q₁),
      getElem?_repeatWord_append (q₀ ++ q₁) q₀ k (i + d) (by simp only [List.length_append]; omega)
        (by omega) (List.prefix_append q₀ q₁)]
    congr 1
    simp only [List.length_append, d, Nat.add_mod_right]
  have hmod_eq : ∀ i j, i < P.length → j < P.length → i % d = j % d → P[i]? = P[j]? := by
    intro i j hi hj hmod
    rw [hP_per.mod_eq hi, hP_per.mod_eq hj, hmod]
  have hq₀_le : q₀.length ≤ a + b := by omega
  set δ := (a + b - q₀.length) % d
  have hδ_pos : 0 < δ := by
    by_contra h0
    have hmod0 : (a + b - q₀.length) % d = 0 := by omega
    have hdiv := Nat.div_add_mod (a + b - q₀.length) d
    rw [hmod0, Nat.add_zero, Nat.mul_comm] at hdiv
    exact hnc ⟨(a + b - q₀.length) / d, by
      change a + b = (a + b - q₀.length) / d * d + q₀.length
      omega⟩
  have hδ_lt : δ < d := Nat.mod_lt _ hd_pos
  set δ' := d - δ
  have hδ'_pos : 0 < δ' := by omega
  have hδ'_lt : δ' < d := by omega
  have hper_δ' : IsPeriod P δ' := by
    rw [isPeriod_iff]
    intro i hi
    -- Pick `x ∈ [a, a + d)` with `x % d = i % d`
    set r := (i + d - a % d) % d
    have hr_lt : r < d := Nat.mod_lt _ hd_pos
    set x := a + r
    have hx_lt_b : x < b := by omega
    have hx_lt_P : x < P.length := by omega
    have hx_mod : x % d = i % d := by
      have ha_mod : a % d < d := Nat.mod_lt a hd_pos
      have h1 : (a + (i + d - a % d)) % d = i % d := by
        have hdiv := Nat.div_add_mod a d
        have hsum : a + (i + d - a % d) = i + (a / d + 1) * d := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (a / d) d]
          omega
        rw [hsum, Nat.add_mul_mod_self_right]
      calc
        (a + r) % d = (a % d + r % d) % d := Nat.add_mod a r d
        _ = (a % d + (i + d - a % d) % d) % d := by rw [Nat.mod_mod]
        _ = (a + (i + d - a % d)) % d := (Nat.add_mod _ _ _).symm
        _ = i % d := h1
    set y := a + b - 1 - x
    have hy_ge : a ≤ y := by omega
    have hy_lt : y < b := by omega
    have hy_lt_P : y < P.length := by omega
    have hxy : P[x]? = P[y]? := (List.palindrome_extract_iff hb).mp hpal x (by omega) hx_lt_b
    set z := P.length - 1 - y
    have hz_lt_P : z < P.length := by omega
    have hyz : P[y]? = P[z]? := by
      have hPext : (P.extract 0 P.length).Palindrome := by
        rwa [extract_length_eq_drop, List.drop_zero]
      have hP' := (List.palindrome_extract_iff le_rfl).mp hPext y (Nat.zero_le _) hy_lt_P
      simpa only [Nat.zero_add] using hP'
    have hz_mod : z % d = (i + δ') % d := by
      have hsum_z : z + (a + b) = P.length + x := by omega
      have hsum_d : (a + b - q₀.length) + δ' = ((a + b - q₀.length) / d + 1) * d := by
        have hdiv := Nat.div_add_mod (a + b - q₀.length) d
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ d]
        omega
      have hbig_eq : z + ((a + b - q₀.length) / d + 1) * d = (x + δ') + k * d := by
        omega
      have h1 : z % d = (x + δ') % d := by
        have hL := congrArg (· % d) hbig_eq
        rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at hL
        exact hL
      rw [h1, Nat.add_mod, hx_mod, ← Nat.add_mod]
    calc
      P[i]? = P[x]? := hmod_eq i x (by omega) hx_lt_P hx_mod.symm
      _ = P[y]? := hxy
      _ = P[z]? := hyz
      _ = P[i + δ']? := hmod_eq z (i + δ') hz_lt_P hi hz_mod
  have hle_min : minPeriod P ≤ δ' := minPeriod_le_of_isPeriod hδ'_pos hper_δ'
  omega

/-- **Corollary 5.4** (`main.tex:558-560`, with Lemma 5.3's containment scope):
any sub-palindrome `P.extract a b` of length `≥ 2 * (|q₀| + |q₁|)` fully contained in a palindrome
`P = (q₀ ++ q₁)^k ++ q₀` of minimal period `|q₀| + |q₁|` must be centric. -/
theorem centric_of_two_mul_period_le [DecidableEq α] {P q₀ q₁ : List α} {k : ℕ}
    (hP : P.Palindrome) (hP_eq : P = repeatWord (q₀ ++ q₁) k ++ q₀)
    (hd_pos : 0 < q₀.length + q₁.length)
    (hmin : minPeriod P = q₀.length + q₁.length)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ P.length)
    (hpal : (P.extract a b).Palindrome)
    (hlen : 2 * (q₀.length + q₁.length) ≤ b - a) :
    IsCentric q₀ q₁ (a + b) := by
  by_contra hnc
  have hlt := nonCentric_subpalindrome_length_lt hP hP_eq hd_pos hmin hab hb hpal hnc
  omega

/-- A maximal periodic run `[L, R)` of minimal period `d` in `w`: `0 < d`, `2 * d ≤ R - L`,
`R ≤ w.length`, `IsPeriod (w.extract L R) d`, `d = minPeriod (w.extract L R)`, and neither
endpoint can extend by 1 while preserving period `d`. -/
def IsMaximalRun [DecidableEq α] (w : List α) (L R d : ℕ) : Prop :=
  0 < d ∧ L + 2 * d ≤ R ∧ R ≤ w.length ∧
  IsPeriod (w.extract L R) d ∧
  minPeriod (w.extract L R) = d ∧
  (0 < L → w[L - 1]? ≠ w[L - 1 + d]?) ∧
  (R < w.length → w[R - d]? ≠ w[R]?)

theorem isMaximalRun_iff [DecidableEq α] (w : List α) (L R d : ℕ) :
    IsMaximalRun w L R d ↔
      0 < d ∧ L + 2 * d ≤ R ∧ R ≤ w.length ∧
      IsPeriod (w.extract L R) d ∧
      minPeriod (w.extract L R) = d ∧
      (0 < L → w[L - 1]? ≠ w[L - 1 + d]?) ∧
      (R < w.length → w[R - d]? ≠ w[R]?) :=
  Iff.rfl

/-- **Counterexample to Corollary 5.4 without containment** (`main.tex:558-560`):
in `w = cabacab · abac abac aba · z` (length 19), `P = w.extract 7 18` is a maximal periodic
palindrome (`IsMaximalRun w 7 18 4`, `maxPalindrome w 25 = P`) of minimal period `4`
(`q₀ = aba`, `q₁ = c`), yet the maximal palindrome `Q = w.extract 0 15` centered strictly inside
`P` at `c = 15` (relative center `1`) has length `15 ≥ 2 * 4` and is NOT centric in `P`. -/
theorem corollary_centric_not_contained_counterexample :
    ∃ (w : List (Fin 4)) (i j : ℕ) (q₀ q₁ : List (Fin 4)),
      i ≤ j ∧ j ≤ w.length ∧
      let P := w.extract i j
      P.Palindrome ∧ P = repeatWord (q₀ ++ q₁) 2 ++ q₀ ∧
      q₀.Palindrome ∧ q₁.Palindrome ∧
      minPeriod P = q₀.length + q₁.length ∧
      IsMaximalRun w i j (q₀.length + q₁.length) ∧
      maxPalindrome w (i + j) = P ∧
      ∃ c : ℕ, 2 * i < c ∧ c < 2 * j ∧
        2 * (q₀.length + q₁.length) ≤ maxPalLen w c ∧
        ¬ IsCentric q₀ q₁ (c - 2 * i) := by
  let w : List (Fin 4) := [2, 0, 1, 0, 2, 0, 1, 0, 1, 0, 2, 0, 1, 0, 2, 0, 1, 0, 3]
  have hmin4 : minPeriod (w.extract 7 18) = 4 := by
    have hP_eq : w.extract 7 18 = [0, 1, 0, 2, 0, 1, 0, 2, 0, 1, 0] := rfl
    rw [hP_eq]
    apply le_antisymm
    · exact minPeriod_le_of_isPeriod (by decide) (by decide)
    · by_contra hlt
      have hpos : 0 < minPeriod ([0, 1, 0, 2, 0, 1, 0, 2, 0, 1, 0] : List (Fin 4)) :=
        minPeriod_pos (by decide)
      have hper := isPeriod_minPeriod ([0, 1, 0, 2, 0, 1, 0, 2, 0, 1, 0] : List (Fin 4))
      rw [isPeriod_iff] at hper
      set d := minPeriod ([0, 1, 0, 2, 0, 1, 0, 2, 0, 1, 0] : List (Fin 4))
      have hd_cases : d = 1 ∨ d = 2 ∨ d = 3 := by omega
      rcases hd_cases with h1 | h2 | h3
      · have := hper 0 (by rw [h1]; decide); rw [h1] at this; exact absurd this (by decide)
      · have := hper 1 (by rw [h2]; decide); rw [h2] at this; exact absurd this (by decide)
      · have := hper 0 (by rw [h3]; decide); rw [h3] at this; exact absurd this (by decide)
  have hmax : IsMaximalRun w 7 18 ([0, 1, 0].length + [2].length) :=
    ⟨by decide, by decide, by decide, by decide, hmin4, by decide, by decide⟩
  have hrad25 : radius w 25 = 5 := by
    apply le_antisymm
    · by_contra hgt
      have h6 : IsPalRadius w 25 6 := (isPalRadius_iff_le_radius (by decide)).mpr (by omega)
      exact absurd h6.2.2 (by decide)
    · exact (isPalRadius_iff_le_radius (by decide)).mp ⟨by decide, by decide, by decide⟩
  refine ⟨w, 7, 18, [0, 1, 0], [2], by decide, by decide, by decide,
    by simp only [repeatWord_succ, repeatWord_zero, List.nil_append]; decide,
    by decide, by decide, hmin4, hmax, ?_, 15, by decide, by decide, ?_, ?_⟩
  · rw [maxPalindrome_eq_extract w 25]
    simp only [maxPalLeft, maxPalRight, hrad25]
  · have hpal : (w.extract 0 15).Palindrome := by decide
    have hrad := (palindrome_extract_iff_le_radius (w := w) (a := 0) (b := 15)
      (by decide) (by decide)).mp hpal
    rw [maxPalLen_eq w (by decide)]
    simp only [Nat.zero_add, List.length_cons, List.length_nil] at hrad ⊢
    omega
  · rintro ⟨t, ht⟩
    simp only [List.length_cons, List.length_nil] at ht
    omega

/-! ## Algorithm 4, PPD (Def. 5.5 / Lemma 5.7), and Lemma 5.8 counterexamples
(`main.tex:562-624`) -/

/-- **Counterexample to Algorithm 4 endpoint extension `e_l`** (`main.tex:568, 608-610`):
in `w = bac · acabacabaca · z` (`P = w.extract 3 14`, `q₀ = aca`, `q₁ = b`, `d = 4`, maximal run
`[3, 14)` and maximal palindrome at `i + j = 17`), the maximal palindrome at `i = 3` (center `7`)
has radius `e_l = 3` (`w.extract 0 7 = bacacab`), yet the centric palindrome at character `4`
(`c_pos - i = 1 < 9 = (j - 1) - c_pos`, center `9`, relative center `3`) has actual length `3`,
not `2 * (1 + e_l) = 8` (nor `2 * (1 + e_l) + 1 = 9`). -/
theorem alg_find_ppd_counterexample_endpoint :
    ∃ (w : List (Fin 4)) (i j c_pos : ℕ) (q₀ q₁ : List (Fin 4)),
      i < c_pos ∧ c_pos < j ∧ j ≤ w.length ∧
      c_pos - i < (j - 1) - c_pos ∧
      (w.extract i j).Palindrome ∧
      IsMaximalRun w i j 4 ∧
      maxPalindrome w (i + j) = w.extract i j ∧
      q₀.Palindrome ∧ q₁.Palindrome ∧ q₀.length + q₁.length = 4 ∧
      w.extract i j = repeatWord (q₀ ++ q₁) 2 ++ q₀ ∧
      IsCentric q₀ q₁ (2 * c_pos + 1 - 2 * i) ∧
      radius w (2 * i + 1) = 3 ∧
      maxPalLen w (2 * c_pos + 1) = 3 ∧
      maxPalLen w (2 * c_pos + 1) ≠ 2 * (c_pos - i + radius w (2 * i + 1)) := by
  let w : List (Fin 4) := [1, 0, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 0, 3]
  have hmin4 : minPeriod (w.extract 3 14) = 4 := by
    have hP_eq : w.extract 3 14 = [0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 0] := rfl
    rw [hP_eq]
    apply le_antisymm
    · exact minPeriod_le_of_isPeriod (by decide) (by decide)
    · by_contra hlt
      have hpos : 0 < minPeriod ([0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 0] : List (Fin 4)) :=
        minPeriod_pos (by decide)
      have hper := isPeriod_minPeriod ([0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 0] : List (Fin 4))
      rw [isPeriod_iff] at hper
      set d := minPeriod ([0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 0] : List (Fin 4))
      have hd_cases : d = 1 ∨ d = 2 ∨ d = 3 := by omega
      rcases hd_cases with h1 | h2 | h3
      · have := hper 0 (by rw [h1]; decide); rw [h1] at this; exact absurd this (by decide)
      · have := hper 1 (by rw [h2]; decide); rw [h2] at this; exact absurd this (by decide)
      · have := hper 0 (by rw [h3]; decide); rw [h3] at this; exact absurd this (by decide)
  have hmax : IsMaximalRun w 3 14 4 :=
    ⟨by decide, by decide, by decide, by decide, hmin4, by decide, by decide⟩
  have hrad17 : radius w 17 = 5 := by
    apply le_antisymm
    · by_contra hgt
      have h6 : IsPalRadius w 17 6 := (isPalRadius_iff_le_radius (by decide)).mpr (by omega)
      exact absurd h6.2.2 (by decide)
    · exact (isPalRadius_iff_le_radius (by decide)).mp ⟨by decide, by decide, by decide⟩
  have hrad7 : radius w 7 = 3 := by
    apply le_antisymm
    · exact radius_le_half w 7
    · exact (isPalRadius_iff_le_radius (by decide)).mp ⟨by decide, by decide, by decide⟩
  have hrad9 : radius w 9 = 1 := by
    apply le_antisymm
    · by_contra hgt
      have h2 : IsPalRadius w 9 2 := (isPalRadius_iff_le_radius (by decide)).mpr (by omega)
      exact absurd h2.2.2 (by decide)
    · exact (isPalRadius_iff_le_radius (by decide)).mp ⟨by decide, by decide, by decide⟩
  refine ⟨w, 3, 14, 4, [0, 2, 0], [1], by decide, by decide, by decide, by decide, by decide,
    hmax, ?_, by decide, by decide, by decide,
    by simp only [repeatWord_succ, repeatWord_zero, List.nil_append]; decide, ⟨0, by decide⟩,
    hrad7, ?_, ?_⟩
  · rw [maxPalindrome_eq_extract w 17]
    simp only [maxPalLeft, maxPalRight, hrad17]
  · rw [maxPalLen_eq w (by decide), hrad9]
  · rw [maxPalLen_eq w (by decide), hrad7, hrad9]
    decide

/-- **Counterexample to Algorithm 4 midpoint formula** (`main.tex:611-614`):
in `w = z · ababa · z` (`P = w.extract 1 6`, maximal run `[1, 6)` of minimal period `2`),
`e_l = radius w 3 = 0` and `e_r = radius w 11 = 0` (and even at gap endpoints
`radius w 2 = radius w 12 = 0`), yet at the midpoint `c = 7`,
`maxPalLen w 7 = 7 ≠ 5 = P.length + 2 * min e_l e_r`. -/
theorem alg_find_ppd_counterexample_midpoint :
    ∃ (w : List (Fin 3)) (i j : ℕ),
      i < j ∧ j ≤ w.length ∧ 2 * 2 ≤ j - i ∧
      (w.extract i j).Palindrome ∧ IsMaximalRun w i j 2 ∧
      radius w (2 * i) = 0 ∧ radius w (2 * i + 1) = 0 ∧
      radius w (2 * j - 1) = 0 ∧ radius w (2 * j) = 0 ∧
      maxPalLen w (i + j) = 7 ∧
      maxPalLen w (i + j) ≠ (j - i) + 2 * min (radius w (2 * i + 1)) (radius w (2 * j - 1)) := by
  let w : List (Fin 3) := [2, 0, 1, 0, 1, 0, 2]
  have hmin2 : minPeriod (w.extract 1 6) = 2 := by
    have hP_eq : w.extract 1 6 = [0, 1, 0, 1, 0] := rfl
    rw [hP_eq]
    apply le_antisymm
    · exact minPeriod_le_of_isPeriod (by decide) (by decide)
    · by_contra hlt
      have hpos : 0 < minPeriod ([0, 1, 0, 1, 0] : List (Fin 3)) := minPeriod_pos (by decide)
      have h1 : minPeriod ([0, 1, 0, 1, 0] : List (Fin 3)) = 1 := by omega
      have hper := isPeriod_minPeriod ([0, 1, 0, 1, 0] : List (Fin 3))
      rw [isPeriod_iff, h1] at hper
      exact absurd (hper 0 (by decide)) (by decide)
  have hmax : IsMaximalRun w 1 6 2 :=
    ⟨by decide, by decide, by decide, by decide, hmin2, by decide, by decide⟩
  have hr0 : ∀ c ∈ ([2, 3, 11, 12] : List ℕ), radius w c = 0 := by
    intro c hc
    apply Nat.eq_zero_of_le_zero
    by_contra hgt
    have hc_le : c ≤ 2 * w.length := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> decide
    have h1 : IsPalRadius w c 1 := (isPalRadius_iff_le_radius hc_le).mpr (by omega)
    have hpal := h1.2.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> exact absurd hpal (by decide)
  have hr7 : radius w 7 = 3 := by
    apply le_antisymm
    · exact radius_le_half w 7
    · exact (isPalRadius_iff_le_radius (by decide)).mp ⟨by decide, by decide, by decide⟩
  refine ⟨w, 1, 6, by decide, by decide, by decide, by decide, hmax,
    hr0 2 (by decide), hr0 3 (by decide), hr0 11 (by decide), hr0 12 (by decide),
    by rw [maxPalLen_eq w (by decide), hr7],
    by rw [maxPalLen_eq w (by decide), hr7, hr0 3 (by decide), hr0 11 (by decide)]; decide⟩

/-- Standard binary Fibonacci words: `fibWord 0 = [0]`, `fibWord 1 = [0, 1]`,
`fibWord (n + 2) = fibWord (n + 1) ++ fibWord n`. -/
def fibWord : ℕ → List (Fin 2)
  | 0 => [0]
  | 1 => [0, 1]
  | n + 2 => fibWord (n + 1) ++ fibWord n

/-- **Counterexample to storing all PPDs in a single start-indexed CF-Array** (`main.tex:586-595`):
in `fibWord 8` (length 55), both `P₁ = w.extract 0 32` (period 13, maximal run `[0, 32)`) and
`P₂ = w.extract 0 53` (period 21, maximal run `[0, 53)`) are distinct maximal periodic palindromes
starting at the **same index `0`** whose lengths fall in the **same dyadic bucket `[32, 64)`**
(`Nat.log 2 32 = 5 = Nat.log 2 53`). -/
theorem ppd_single_cf_counterexample :
    let w := fibWord 8
    (w.extract 0 32).Palindrome ∧ IsPeriod (w.extract 0 32) 13 ∧ 2 * 13 ≤ 32 ∧
      w[32 - 13]? ≠ w[32]? ∧
    (w.extract 0 53).Palindrome ∧ IsPeriod (w.extract 0 53) 21 ∧ 2 * 21 ≤ 53 ∧
      w[53 - 21]? ≠ w[53]? ∧
    Nat.log 2 32 = Nat.log 2 53 := by
  refine ⟨by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩

/-- **Counterexample to the fixed-`P` wording of Lemma 5.8** (`main.tex:618-623`):
for every separation constant `C`, in `P = 0^(2C+4) ++ 1 ++ 0^(2C+4) ++ 1 ++ 0^(2C+4)`
(minimal period `2C + 5`, `q₀ = 0^(2C+4)`, `q₁ = [1]`), the two adjacent centers
`c₁ = 2C + 2` and `c₂ = 2C + 3` are both non-centric in `P`, lie at distance `1`, and satisfy
`min (maxPalLen P c₁) (maxPalLen P c₂) > C * Nat.dist c₁ c₂`. -/
theorem nonCentric_single_P_counterexample (C : ℕ) :
    let q₀ : List (Fin 2) := List.replicate (2 * C + 4) 0
    let q₁ : List (Fin 2) := [1]
    let P := repeatWord (q₀ ++ q₁) 2 ++ q₀
    P.Palindrome ∧
    ∃ c₁ c₂, c₁ < c₂ ∧ c₂ ≤ 2 * P.length ∧
      ¬ IsCentric q₀ q₁ c₁ ∧ ¬ IsCentric q₀ q₁ c₂ ∧
      C * Nat.dist c₁ c₂ < min (maxPalLen P c₁) (maxPalLen P c₂) := by
  dsimp only
  set m := 2 * C + 4
  set q₀ : List (Fin 2) := List.replicate m 0
  set q₁ : List (Fin 2) := [1]
  set P := repeatWord (q₀ ++ q₁) 2 ++ q₀
  have hP_len : P.length = 3 * m + 2 := by
    simp only [P, q₀, q₁, List.length_append, length_repeatWord, List.length_replicate,
      List.length_singleton]
    omega
  have hP_pal : P.Palindrome := by
    rw [List.Palindrome.iff_reverse_eq]
    simp only [P, repeatWord_succ, repeatWord_zero, List.nil_append, List.reverse_append,
      q₀, q₁, List.reverse_replicate, List.reverse_singleton, List.append_assoc]
  have hpref0 : ∀ k ≤ m, P.extract 0 k = List.replicate k 0 := by
    intro k hk
    have hP_unfold : P = q₀ ++ (q₁ ++ q₀ ++ q₁ ++ q₀) := by
      simp only [P, repeatWord_succ, repeatWord_zero, List.nil_append, List.append_assoc]
    rw [hP_unfold]
    simp only [List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
    rw [List.take_append_of_le_length (by simp only [q₀, List.length_replicate]; exact hk)]
    simp only [q₀, List.take_replicate, Nat.min_eq_left hk]
  refine ⟨hP_pal, m - 2, m - 1, by omega, by omega, ?_, ?_, ?_⟩
  · rintro ⟨t, ht⟩
    simp only [q₀, q₁, List.length_replicate, List.length_singleton] at ht
    omega
  · rintro ⟨t, ht⟩
    simp only [q₀, q₁, List.length_replicate, List.length_singleton] at ht
    omega
  · have hlen1 : m - 2 ≤ maxPalLen P (m - 2) := by
      have hpal1 : (P.extract 0 (m - 2)).Palindrome := by
        rw [hpref0 (m - 2) (by omega)]
        exact List.Palindrome.iff_reverse_eq.mpr (List.reverse_replicate)
      have h1 := (palindrome_extract_iff_le_radius (w := P) (a := 0) (b := m - 2)
        (Nat.zero_le _) (by omega)).mp hpal1
      rw [Nat.zero_add, Nat.sub_zero, ← maxPalLen_eq P (by omega)] at h1
      exact h1
    have hlen2 : m - 1 ≤ maxPalLen P (m - 1) := by
      have hpal2 : (P.extract 0 (m - 1)).Palindrome := by
        rw [hpref0 (m - 1) (by omega)]
        exact List.Palindrome.iff_reverse_eq.mpr (List.reverse_replicate)
      have h2 := (palindrome_extract_iff_le_radius (w := P) (a := 0) (b := m - 1)
        (Nat.zero_le _) (by omega)).mp hpal2
      rw [Nat.zero_add, Nat.sub_zero, ← maxPalLen_eq P (by omega)] at h2
      exact h2
    have hdist : Nat.dist (m - 2) (m - 1) = 1 := by
      rw [Nat.dist_eq_max_sub_min]; omega
    rw [hdist, Nat.mul_one]
    omega

/-! ## Maximal Periodic Runs and Exact `O(1)` Palindrome Formula -/

private theorem isPeriod_extract_iff {w : List α} {L R d : ℕ} (hLR : L ≤ R) (hR : R ≤ w.length) :
    IsPeriod (w.extract L R) d ↔ ∀ i, L ≤ i → i + d < R → w[i]? = w[i + d]? := by
  rw [isPeriod_iff]
  have hlen : (w.extract L R).length = R - L := by
    simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
  rw [hlen]
  constructor
  · intro h i hi1 hi2
    have h' := h (i - L) (by omega)
    rw [getElem?_extract_of_lt (by omega), getElem?_extract_of_lt (by omega),
      show L + (i - L) = i by omega, show L + (i - L + d) = i + d by omega] at h'
    exact h'
  · intro h i hi
    rw [getElem?_extract_of_lt (by omega), getElem?_extract_of_lt (by omega),
      show L + (i + d) = (L + i) + d by omega]
    exact h (L + i) (by omega) (by omega)

private def isRunLeftPred (w : List α) (d a b L : ℕ) : Prop :=
  L ≤ a ∧ ∀ i < a, L ≤ i → i + d < b → w[i]? = w[i + d]?

private instance instDecidableIsRunLeftPred [DecidableEq α] (w : List α) (d a b L : ℕ) :
    Decidable (isRunLeftPred w d a b L) :=
  inferInstanceAs (Decidable (L ≤ a ∧ ∀ i < a, L ≤ i → i + d < b → w[i]? = w[i + d]?))

private def isRunRightPred (w : List α) (d a b R : ℕ) : Prop :=
  b ≤ R ∧ R ≤ w.length ∧ ∀ i < R, a ≤ i → i + d < R → w[i]? = w[i + d]?

private instance instDecidableIsRunRightPred [DecidableEq α] (w : List α) (d a b R : ℕ) :
    Decidable (isRunRightPred w d a b R) :=
  inferInstanceAs (Decidable (b ≤ R ∧ R ≤ w.length ∧
    ∀ i < R, a ≤ i → i + d < R → w[i]? = w[i + d]?))

/-- Extend an existing `d`-periodic substring `w.extract a b` (`a + d ≤ b ≤ w.length`) maximally
to the left while preserving period `d`. -/
def maximalRunLeft [DecidableEq α] (w : List α) (d a b : ℕ) : ℕ :=
  Nat.find (⟨a, le_rfl, fun _ hi1 hi2 _ ↦ by omega⟩ : ∃ L, isRunLeftPred w d a b L)

/-- Extend an existing `d`-periodic substring `w.extract a b` (`a + d ≤ b ≤ w.length`) maximally
to the right while preserving period `d`. -/
def maximalRunRight [DecidableEq α] (w : List α) (d a b : ℕ) : ℕ :=
  Nat.findGreatest (isRunRightPred w d a b) w.length

private theorem isPeriod_extract_sub {w : List α} {L R a b d : ℕ}
    (hLa : L ≤ a) (hab : a ≤ b) (hbR : b ≤ R) (hR : R ≤ w.length)
    (hper : IsPeriod (w.extract L R) d) :
    IsPeriod (w.extract a b) d := by
  rw [isPeriod_extract_iff hab (by omega)]
  have h := (isPeriod_extract_iff (by omega) hR).mp hper
  exact fun i hi1 hi2 ↦ h i (by omega) (by omega)

private theorem isPeriod_extract_mod_eq {w : List α} {L R d : ℕ}
    (hLR : L ≤ R) (hR : R ≤ w.length) (hd : 0 < d) (hper : IsPeriod (w.extract L R) d)
    {i j : ℕ} (hi1 : L ≤ i) (hi2 : i < R) (hj1 : L ≤ j) (hj2 : j < R)
    (hmod : i % d = j % d) : w[i]? = w[j]? := by
  have hlen : (w.extract L R).length = R - L := by
    simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
  have h1 := hper.mod_eq (i := i - L) (by omega)
  have h2 := hper.mod_eq (i := j - L) (by omega)
  have hsub_mod : (i - L) % d = (j - L) % d := by
    have hi_eq : (i - L) + L = i := Nat.sub_add_cancel hi1
    have hj_eq : (j - L) + L = j := Nat.sub_add_cancel hj1
    have hmod1 : ((i - L) % d + L % d) % d = ((j - L) % d + L % d) % d := by
      rw [← Nat.add_mod, hi_eq, ← Nat.add_mod, hj_eq, hmod]
    have hlt1 := Nat.mod_lt (i - L) hd
    have hlt2 := Nat.mod_lt (j - L) hd
    have hltL := Nat.mod_lt L hd
    have hdiv1 := Nat.div_add_mod ((i - L) % d + L % d) d
    have hdiv2 := Nat.div_add_mod ((j - L) % d + L % d) d
    have hd1 : ((i - L) % d + L % d) / d ≤ 1 := by
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hd).mpr (by omega))
    have hd2 : ((j - L) % d + L % d) / d ≤ 1 := by
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hd).mpr (by omega))
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd1 with hq1 | hq1 <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd2 with hq2 | hq2 <;>
      · rw [hq1] at hdiv1; rw [hq2] at hdiv2; omega
  have hmod_le_i := Nat.mod_le (i - L) d
  have hmod_le_j := Nat.mod_le (j - L) d
  rw [getElem?_extract_of_lt (by omega), getElem?_extract_of_lt (by omega),
    Nat.add_sub_cancel' hi1] at h1
  rw [getElem?_extract_of_lt (by omega), getElem?_extract_of_lt (by omega),
    Nat.add_sub_cancel' hj1] at h2
  rw [h1, h2, hsub_mod]

private theorem isPeriod_extend_of_window {w : List α} {L R a b d g : ℕ}
    (hL : L ≤ a) (ha : a + d + g ≤ b) (hb : b ≤ R) (hR : R ≤ w.length)
    (hd : 0 < d) (hper_d : IsPeriod (w.extract L R) d)
    (hper_g : IsPeriod (w.extract a b) g) :
    IsPeriod (w.extract L R) g := by
  have hab_iff := (isPeriod_extract_iff (by omega) (by omega)).mp hper_g
  rw [isPeriod_extract_iff (by omega) hR]
  intro i hi1 hi2
  set r := (i + d - a % d) % d
  have hr_lt : r < d := Nat.mod_lt _ hd
  set x := a + r
  have hx_mod : x % d = i % d := by
    have ha_mod : a % d < d := Nat.mod_lt a hd
    have h1 : (a + (i + d - a % d)) % d = i % d := by
      have hdiv := Nat.div_add_mod a d
      have hsum : a + (i + d - a % d) = i + (a / d + 1) * d := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (a / d) d]
        omega
      rw [hsum, Nat.add_mul_mod_self_right]
    calc
      (a + r) % d = (a % d + r % d) % d := Nat.add_mod a r d
      _ = (a % d + (i + d - a % d) % d) % d := by rw [Nat.mod_mod]
      _ = (a + (i + d - a % d)) % d := (Nat.add_mod _ _ _).symm
      _ = i % d := h1
  have h1 : w[i]? = w[x]? :=
    isPeriod_extract_mod_eq (by omega) hR hd hper_d hi1 (by omega) (by omega) (by omega) hx_mod.symm
  have h2 : w[x]? = w[x + g]? := hab_iff x (by omega) (by omega)
  have h3 : w[x + g]? = w[i + g]? :=
    isPeriod_extract_mod_eq (by omega) hR hd hper_d (by omega) (by omega) (by omega) hi2
      (by rw [Nat.add_mod, hx_mod, ← Nat.add_mod])
  exact h1.trans (h2.trans h3)

/-- Extending a `d`-periodic substring `w.extract a b` (`2 * d ≤ b - a`, `minPeriod = d`) via
`maximalRunLeft` and `maximalRunRight` produces a maximal run `[L, R)` containing `[a, b)`. -/
theorem isMaximalRun_maximalRunLeft_right [DecidableEq α] (w : List α) {a b d : ℕ}
    (hd : 0 < d) (hab : a + 2 * d ≤ b) (hb : b ≤ w.length)
    (hper : IsPeriod (w.extract a b) d) (hmin : minPeriod (w.extract a b) = d) :
    let L := maximalRunLeft w d a b
    let R := maximalRunRight w d a b
    L ≤ a ∧ b ≤ R ∧ IsMaximalRun w L R d := by
  set L := maximalRunLeft w d a b
  set R := maximalRunRight w d a b
  have hexL : ∃ L', isRunLeftPred w d a b L' :=
    ⟨a, le_rfl, fun _ h1 h2 _ ↦ by omega⟩
  have hL_eq : L = Nat.find hexL := rfl
  have hL_spec : isRunLeftPred w d a b L := Nat.find_spec hexL
  have hLa : L ≤ a := hL_spec.1
  have hab_iff := (isPeriod_extract_iff (by omega) hb).mp hper
  have hR_base : isRunRightPred w d a b b :=
    ⟨le_rfl, hb, fun i _ hi1 hi2 ↦ hab_iff i hi1 hi2⟩
  have hR_eq : R = Nat.findGreatest (isRunRightPred w d a b) w.length := rfl
  have hR_spec : isRunRightPred w d a b R :=
    Nat.findGreatest_spec (P := isRunRightPred w d a b) hb hR_base
  have hbR : b ≤ R := hR_spec.1
  have hRw : R ≤ w.length := hR_spec.2.1
  have hper_LR : IsPeriod (w.extract L R) d := by
    rw [isPeriod_extract_iff (by omega) hRw]
    intro i hi1 hi2
    by_cases hia : i < a
    · exact hL_spec.2 i hia hi1 (by omega)
    · exact hR_spec.2.2 i (by omega) (Nat.le_of_not_lt hia) hi2
  have hmin_LR : minPeriod (w.extract L R) = d := by
    apply le_antisymm
    · exact minPeriod_le_of_isPeriod hd hper_LR
    · have hlen_LR : 0 < (w.extract L R).length := by
        simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
      have hm_pos := minPeriod_pos hlen_LR
      have hm_per := isPeriod_minPeriod (w.extract L R)
      have hsub_per := isPeriod_extract_sub hLa (by omega) hbR hRw hm_per
      rw [← hmin]
      exact minPeriod_le_of_isPeriod hm_pos hsub_per
  have hL_max : 0 < L → w[L - 1]? ≠ w[L - 1 + d]? := by
    intro hLpos heq
    have hminL := Nat.find_min hexL (m := L - 1) (by omega)
    apply hminL
    refine ⟨by omega, fun i hi1 hi2 hi3 ↦ ?_⟩
    rcases eq_or_lt_of_le hi2 with rfl | hlt
    · exact heq
    · exact hL_spec.2 i hi1 (by omega) hi3
  have hR_max : R < w.length → w[R - d]? ≠ w[R]? := by
    intro hRlt heq
    have hR1 : isRunRightPred w d a b (R + 1) := by
      refine ⟨by omega, by omega, fun i _ hi1 hi2 ↦ ?_⟩
      by_cases hilt : i + d < R
      · exact hR_spec.2.2 i (by omega) hi1 hilt
      · have hieq : i = R - d := by omega
        rw [hieq, Nat.sub_add_cancel (by omega)]
        exact heq
    have hle := Nat.le_findGreatest (P := isRunRightPred w d a b) (by omega : R + 1 ≤ w.length) hR1
    omega
  exact ⟨hLa, hbR, hd, by omega, hRw, hper_LR, hmin_LR, hL_max, hR_max⟩

/-- **Exact `O(1)` formula for maximal palindromes inside a `d`-periodic run** (repaired
Algorithm 4 / Lemma 5.7, `main.tex:579-616`):
whenever `M_c = maxPalindrome w c` has period `d ≥ 1` with `2 * d ≤ maxPalLen w c`, and `[L, R)`
is any `d`-periodic interval containing `[maxPalLeft w c, maxPalRight w c)` (in particular the
maximal run `[L, R)`), we have unconditionally:
`maxPalLen w c = min (c - 2 * L) (2 * R - c)`. -/
theorem periodic_maxPalindrome_length_eq [DecidableEq α] (w : List α) {c L R d : ℕ}
    (hc : c ≤ 2 * w.length) (hd : 0 < d) (h2d : 2 * d ≤ maxPalLen w c)
    (hL : L ≤ maxPalLeft w c) (hR : maxPalRight w c ≤ R) (hRw : R ≤ w.length)
    (hper : IsPeriod (w.extract L R) d) :
    maxPalLen w c = min (c - 2 * L) (2 * R - c) := by
  set a := maxPalLeft w c
  set b := maxPalRight w c
  have hab : a + b = c := maxPalLeft_add_right w c
  have hlen : b - a = maxPalLen w c := maxPalRight_sub_left w hc
  apply le_antisymm
  · omega
  · set a' := max L (c - R)
    set b' := min R (c - L)
    have ha'b' : a' + b' = c := by omega
    have hdiff : b' - a' = min (c - 2 * L) (2 * R - c) := by omega
    have hpal_ab : (w.extract a b).Palindrome :=
      maxPalindrome_eq_extract w c ▸ palindrome_maxPalindrome w c
    have hpal_ext : (w.extract a' b').Palindrome := by
      rw [List.palindrome_extract_iff (by omega : b' ≤ w.length)]
      intro x hx1 hx2
      set y := a' + b' - 1 - x
      -- Find `x₀ ∈ [a, a + d)` with `x₀ % d = x % d`
      set r := (x + d - a % d) % d
      have hr_lt : r < d := Nat.mod_lt _ hd
      set x₀ := a + r
      have hx₀_mod : x₀ % d = x % d := by
        have ha_mod : a % d < d := Nat.mod_lt a hd
        have h1 : (a + (x + d - a % d)) % d = x % d := by
          have hdiv := Nat.div_add_mod a d
          have hsum : a + (x + d - a % d) = x + (a / d + 1) * d := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (a / d) d]
            omega
          rw [hsum, Nat.add_mul_mod_self_right]
        calc
          (a + r) % d = (a % d + r % d) % d := Nat.add_mod a r d
          _ = (a % d + (x + d - a % d) % d) % d := by rw [Nat.mod_mod]
          _ = (a + (x + d - a % d)) % d := (Nat.add_mod _ _ _).symm
          _ = x % d := h1
      set y₀ := a + b - 1 - x₀
      have hy₀_mod : y₀ % d = y % d := by
        have hsum_eq : x₀ + y₀ = x + y := by omega
        have hmod1 : (x₀ % d + y₀ % d) % d = (x % d + y % d) % d := by
          rw [← Nat.add_mod, hsum_eq, Nat.add_mod]
        rw [hx₀_mod] at hmod1
        have hlt_x := Nat.mod_lt x hd
        have hlt_y0 := Nat.mod_lt y₀ hd
        have hlt_y := Nat.mod_lt y hd
        have hdiv1 := Nat.div_add_mod (x % d + y₀ % d) d
        have hdiv2 := Nat.div_add_mod (x % d + y % d) d
        have hd1 : (x % d + y₀ % d) / d ≤ 1 :=
          Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hd).mpr (by omega))
        have hd2 : (x % d + y % d) / d ≤ 1 :=
          Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hd).mpr (by omega))
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd1 with hq1 | hq1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd2 with hq2 | hq2 <;>
          · rw [hq1] at hdiv1; rw [hq2] at hdiv2; omega
      have h1 : w[x]? = w[x₀]? :=
        isPeriod_extract_mod_eq (by omega) hRw hd hper (by omega) (by omega) (by omega) (by omega)
          hx₀_mod.symm
      have h2 : w[x₀]? = w[y₀]? :=
        (List.palindrome_extract_iff (maxPalRight_le_length w hc)).mp hpal_ab x₀ (by omega)
          (by omega)
      have h3 : w[y₀]? = w[y]? :=
        isPeriod_extract_mod_eq (by omega) hRw hd hper (by omega) (by omega) (by omega) (by omega)
          hy₀_mod
      exact h1.trans (h2.trans h3)
    have hrad := (palindrome_extract_iff_le_radius (by omega : a' ≤ b') (by omega)).mp hpal_ext
    rw [ha'b', hdiff, ← maxPalLen_eq w hc] at hrad
    exact hrad

/-- **Fine–Wilf Overlap Bound for Distinct Maximal Runs**:
if two maximal runs `(L₁, R₁, d₁)` and `(L₂, R₂, d₂)` overlap in at least `d₁ + d₂` positions,
then they are identical (`d₁ = d₂ ∧ L₁ = L₂ ∧ R₁ = R₂`). -/
theorem distinct_maximalRuns_overlap_lt [DecidableEq α] {w : List α} {L₁ R₁ d₁ L₂ R₂ d₂ : ℕ}
    (h1 : IsMaximalRun w L₁ R₁ d₁) (h2 : IsMaximalRun w L₂ R₂ d₂)
    (hov : d₁ + d₂ ≤ min R₁ R₂ - max L₁ L₂) :
    d₁ = d₂ ∧ L₁ = L₂ ∧ R₁ = R₂ := by
  have hd1_pos := h1.1
  have hd2_pos := h2.1
  have hlen1 := h1.2.1
  have hlen2 := h2.2.1
  set a := max L₁ L₂
  set b := min R₁ R₂
  have hab : a + d₁ + d₂ ≤ b := by omega
  have hb_le : b ≤ w.length := by have := h1.2.2.1; omega
  have hper1_ab : IsPeriod (w.extract a b) d₁ :=
    isPeriod_extract_sub (le_max_left _ _) (by omega) (min_le_left _ _) h1.2.2.1 h1.2.2.2.1
  have hper2_ab : IsPeriod (w.extract a b) d₂ :=
    isPeriod_extract_sub (le_max_right _ _) (by omega) (min_le_right _ _) h2.2.2.1 h2.2.2.2.1
  set g := Nat.gcd d₁ d₂
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d₂ h1.1
  have hg_le1 : g ≤ d₁ := Nat.gcd_le_left d₂ h1.1
  have hg_le2 : g ≤ d₂ := Nat.gcd_le_right d₁ h2.1
  have hper_g_ab : IsPeriod (w.extract a b) g :=
    fineWilf_isPeriod h1.1 h2.1 hper1_ab hper2_ab
      (by simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]; omega)
  have hper_g_1 : IsPeriod (w.extract L₁ R₁) g :=
    isPeriod_extend_of_window (le_max_left _ _) (by omega) (min_le_left _ _) h1.2.2.1
      h1.1 h1.2.2.2.1 hper_g_ab
  have hper_g_2 : IsPeriod (w.extract L₂ R₂) g :=
    isPeriod_extend_of_window (le_max_right _ _) (by omega) (min_le_right _ _) h2.2.2.1
      h2.1 h2.2.2.2.1 hper_g_ab
  have hd1_le_g : d₁ ≤ g := by
    rw [← h1.2.2.2.2.1]
    exact minPeriod_le_of_isPeriod hg_pos hper_g_1
  have hd2_le_g : d₂ ≤ g := by
    rw [← h2.2.2.2.2.1]
    exact minPeriod_le_of_isPeriod hg_pos hper_g_2
  have hd_eq : d₁ = d₂ := by omega
  subst hd_eq
  have hiff1 := (isPeriod_extract_iff (by omega) h1.2.2.1).mp h1.2.2.2.1
  have hiff2 := (isPeriod_extract_iff (by omega) h2.2.2.1).mp h2.2.2.2.1
  have hR1_le : R₁ ≤ w.length := h1.2.2.1
  have hR2_le : R₂ ≤ w.length := h2.2.2.1
  have hL1_le : L₁ ≤ a := le_max_left _ _
  have hL2_le : L₂ ≤ a := le_max_right _ _
  have hb_R1 : b ≤ R₁ := min_le_left _ _
  have hb_R2 : b ≤ R₂ := min_le_right _ _
  have hL_eq : L₁ = L₂ := by
    rcases lt_trichotomy L₁ L₂ with hlt | heq | hgt
    · exfalso
      exact h2.2.2.2.2.2.1 (by omega) (hiff1 (L₂ - 1) (by omega) (by omega))
    · exact heq
    · exfalso
      exact h1.2.2.2.2.2.1 (by omega) (hiff2 (L₁ - 1) (by omega) (by omega))
  have hR_eq : R₁ = R₂ := by
    rcases lt_trichotomy R₁ R₂ with hlt | heq | hgt
    · exfalso
      have h := hiff2 (R₁ - d₁) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at h
      exact h1.2.2.2.2.2.2 (by omega) h
    · exact heq
    · exfalso
      have h := hiff1 (R₂ - d₁) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at h
      exact h2.2.2.2.2.2.2 (by omega) h
  exact ⟨rfl, hL_eq, hR_eq⟩

/-! ## Global Classification and CF-Array Separation (`main.tex:618-637`) -/

/-- Minimal period of `maxPalindrome w c` if `maxPalLen w c ≥ 16 * minPeriod`, else `0`. -/
def periodicMinPeriod [DecidableEq α] (w : List α) (c : ℕ) : ℕ :=
  let M := maxPalindrome w c
  let d := minPeriod M
  if 1 ≤ d ∧ 16 * d ≤ maxPalLen w c then d else 0

/-- Direct-stored maximal palindrome length for short/non-periodic centers
(`maxPalLen w c < 16 * minPeriod (maxPalindrome w c)`), and `0` for long periodic centers. -/
def directLen [DecidableEq α] (w : List α) (c : ℕ) : ℕ :=
  if periodicMinPeriod w c = 0 then maxPalLen w c else 0

/-- **Global repaired Lemma 5.8**: all centers whose maximal palindrome is short or non-periodic
(`|M_c| < 16 * d_c`) satisfy `CFSeparated 16` (`shift = 4`). -/
theorem shortOrNonPeriodic_cfSeparated [DecidableEq α] (w : List α) :
    CFSeparated 16 (2 * w.length + 1) (directLen w) := by
  refine cfSeparated_of_lt fun c₁ c₂ hlt hc₂ hbig ↦ ?_
  set δ := c₂ - c₁
  have hδ_pos : 0 < δ := by omega
  have h1_pos : 16 * δ < directLen w c₁ := by omega
  have h2_pos : 16 * δ < directLen w c₂ := by omega
  have hp1_zero : periodicMinPeriod w c₁ = 0 := by
    by_contra hne0
    simp only [directLen, hne0, ↓reduceIte] at h1_pos
    omega
  have hp2_zero : periodicMinPeriod w c₂ = 0 := by
    by_contra hne0
    simp only [directLen, hne0, ↓reduceIte] at h2_pos
    omega
  simp only [directLen, hp1_zero, ↓reduceIte] at h1_pos
  simp only [directLen, hp2_zero, ↓reduceIte] at h2_pos
  have hclose := close_palindromes_isPeriod w hlt (by omega)
  rcases le_or_gt (maxPalRight w c₁) (maxPalRight w c₂) with hle | hgt
  · have hper := hclose.1 hle
    have hlen : (maxPalindrome w c₁).length = maxPalLen w c₁ :=
      length_maxPalindrome_eq w (by omega)
    have hd_pos : 1 ≤ minPeriod (maxPalindrome w c₁) := minPeriod_pos (by omega)
    have hd_le : minPeriod (maxPalindrome w c₁) ≤ δ := minPeriod_le_of_isPeriod hδ_pos hper
    simp only [periodicMinPeriod] at hp1_zero
    split_ifs at hp1_zero with hcond
    · omega
    · exact hcond ⟨hd_pos, by omega⟩
  · have hper := hclose.2 hgt
    have hlen : (maxPalindrome w c₂).length = maxPalLen w c₂ :=
      length_maxPalindrome_eq w (by omega)
    have hd_pos : 1 ≤ minPeriod (maxPalindrome w c₂) := minPeriod_pos (by omega)
    have hd_le : minPeriod (maxPalindrome w c₂) ≤ δ := minPeriod_le_of_isPeriod hδ_pos hper
    simp only [periodicMinPeriod] at hp2_zero
    split_ifs at hp2_zero with hcond
    · omega
    · exact hcond ⟨hd_pos, by omega⟩

/-- **Period CF-Array separation** (`main.tex:631`): the array `periodicMinPeriod w` storing the
minimal period `d_c` at every long periodic center (`|M_c| ≥ 16 * d_c`) satisfies
`CFSeparated 1` (`shift = 0`). -/
theorem periodArray_cfSeparated [DecidableEq α] (w : List α) :
    CFSeparated 1 (2 * w.length + 1) (periodicMinPeriod w) := by
  refine cfSeparated_of_lt fun c₁ c₂ hlt hc₂ hbig ↦ ?_
  rw [Nat.one_mul] at hbig
  set δ := c₂ - c₁
  have hδ_pos : 0 < δ := by omega
  have h1_gt : δ < periodicMinPeriod w c₁ := by omega
  have h2_gt : δ < periodicMinPeriod w c₂ := by omega
  have hcond1 : 1 ≤ minPeriod (maxPalindrome w c₁) ∧
      16 * minPeriod (maxPalindrome w c₁) ≤ maxPalLen w c₁ ∧
      periodicMinPeriod w c₁ = minPeriod (maxPalindrome w c₁) := by
    simp only [periodicMinPeriod] at h1_gt ⊢
    split_ifs at h1_gt ⊢ with h
    · exact ⟨h.1, h.2, rfl⟩
    · omega
  have hcond2 : 1 ≤ minPeriod (maxPalindrome w c₂) ∧
      16 * minPeriod (maxPalindrome w c₂) ≤ maxPalLen w c₂ ∧
      periodicMinPeriod w c₂ = minPeriod (maxPalindrome w c₂) := by
    simp only [periodicMinPeriod] at h2_gt ⊢
    split_ifs at h2_gt ⊢ with h
    · exact ⟨h.1, h.2, rfl⟩
    · omega
  have hclose := close_palindromes_isPeriod w hlt (by omega)
  rcases le_or_gt (maxPalRight w c₁) (maxPalRight w c₂) with hle | hgt
  · have hper := hclose.1 hle
    have hlen : (maxPalindrome w c₁).length = maxPalLen w c₁ :=
      length_maxPalindrome_eq w (by omega)
    have hd_le : minPeriod (maxPalindrome w c₁) ≤ δ := minPeriod_le_of_isPeriod hδ_pos hper
    omega
  · have hper := hclose.2 hgt
    have hlen : (maxPalindrome w c₂).length = maxPalLen w c₂ :=
      length_maxPalindrome_eq w (by omega)
    have hd_le : minPeriod (maxPalindrome w c₂) ≤ δ := minPeriod_le_of_isPeriod hδ_pos hper
    omega

/-! ## Semantic API lemmas for `IsMaximalRun`, `periodicMinPeriod`, and `directLen` -/

theorem IsMaximalRun.period_pos [DecidableEq α] {w : List α} {L R d : ℕ}
    (h : IsMaximalRun w L R d) : 0 < d := h.1

theorem IsMaximalRun.two_mul_le [DecidableEq α] {w : List α} {L R d : ℕ}
    (h : IsMaximalRun w L R d) : L + 2 * d ≤ R := h.2.1

theorem IsMaximalRun.right_le [DecidableEq α] {w : List α} {L R d : ℕ}
    (h : IsMaximalRun w L R d) : R ≤ w.length := h.2.2.1

theorem IsMaximalRun.isPeriod [DecidableEq α] {w : List α} {L R d : ℕ}
    (h : IsMaximalRun w L R d) : IsPeriod (w.extract L R) d := h.2.2.2.1

theorem IsMaximalRun.minPeriod_eq [DecidableEq α] {w : List α} {L R d : ℕ}
    (h : IsMaximalRun w L R d) : minPeriod (w.extract L R) = d := h.2.2.2.2.1

theorem maxPalLen_le_length [DecidableEq α] (w : List α) {c : ℕ} (hc : c ≤ 2 * w.length) :
    maxPalLen w c ≤ w.length := by
  have h1 := maxPalRight_le_length w hc
  have h2 := maxPalRight_sub_left w hc
  omega

theorem periodicMinPeriod_eq_of_pos [DecidableEq α] {w : List α} {c : ℕ}
    (hpos : 0 < periodicMinPeriod w c) :
    periodicMinPeriod w c = minPeriod (maxPalindrome w c) ∧
      16 * periodicMinPeriod w c ≤ maxPalLen w c := by
  simp only [periodicMinPeriod] at hpos ⊢
  split_ifs at hpos ⊢ with h
  · exact ⟨rfl, h.2⟩
  · omega

theorem periodicMinPeriod_eq_of_ge [DecidableEq α] {w : List α} {c : ℕ}
    (h1 : 1 ≤ minPeriod (maxPalindrome w c))
    (h16 : 16 * minPeriod (maxPalindrome w c) ≤ maxPalLen w c) :
    periodicMinPeriod w c = minPeriod (maxPalindrome w c) := by
  simp only [periodicMinPeriod, h1, h16, and_self, ↓reduceIte]

theorem periodicMinPeriod_le_maxPalLen [DecidableEq α] (w : List α) (c : ℕ) :
    periodicMinPeriod w c ≤ maxPalLen w c := by
  simp only [periodicMinPeriod]
  split_ifs with h <;> omega

theorem directLen_eq_of_periodicMinPeriod_eq_zero [DecidableEq α] {w : List α} {c : ℕ}
    (h0 : periodicMinPeriod w c = 0) : directLen w c = maxPalLen w c := by
  simp only [directLen, h0, ↓reduceIte]

theorem directLen_le_maxPalLen [DecidableEq α] (w : List α) (c : ℕ) :
    directLen w c ≤ maxPalLen w c := by
  simp only [directLen]
  split_ifs <;> omega

end Papers.arxiv_2410_09984

