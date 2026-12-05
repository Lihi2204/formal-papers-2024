module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quy Thuong Lê, Hoang Long Nguyen, "The
   Igusa local zeta function of certain Thom-Sebastiani type functions", arXiv:2412.08354v1,
   https://arxiv.org/abs/2412.08354. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.GCD.Basic

/-!
# Hosokawa Periodicity Technical Lemma

This module formalizes Section 3.2 ("A technical lemma") of Quy Thuong Lê and Hoang Long Nguyen,
*The Igusa local zeta function of certain Thom-Sebastiani type functions* (`arXiv:2412.08354`),
under standard Lean axioms.

Given positive integers `c, d`, the Hosokawa map `φ_{c,d}` on `ℕ × ℕ` sends `(s, t)` to `(c, d)`
if `s = t`, `(s - t, d)` if `t < s`, and `(c, t - s)` if `s < t`. Iterating `φ_{c,d}` from
`(c, d)` defines a `1`-indexed sequence `(c_k, d_k)_{k ≥ 1}`. We show that this sequence is
periodic of period `p = c / gcd(c, d) + d / gcd(c, d) - 1`, that the step minima
`μ_k = min(c_k, d_k)` sum to `lcm(c, d)` over a period, and that the weighted indicators `ν_k`
sum to `(c / gcd(c, d)) * d̃ + (d / gcd(c, d)) * c̃` over a period.

## Proof method

Rather than performing a quotient-remainder case split, we track the strictly increasing sequence
`u_k` of cumulative step minima starting at `u_0 = 0`. At every step, `(c_{k+1}, d_{k+1})` equals
the pair of distances `(c - u_k % c, d - u_k % d)` to the next positive multiples of `c` and `d`.
Thus `u_1 < u_2 < ⋯ < u_p` enumerates the `p` positive multiples of `c` or `d` up to `lcm(c, d)`,
giving `u_p = lcm(c, d)`, periodicity, the `μ_k` sum, and the `ν_k` sum simultaneously.

## Main declarations

* `Papers.arxiv_2412_08354.hosokawaStep`, `hosokawaSeq`, `hosokawaPeriod`, `hosokawaMu`,
  `hosokawaNuNat`, `hosokawaNu`
* `Papers.arxiv_2412_08354.hosokawaSeq_periodic`
* `Papers.arxiv_2412_08354.sum_hosokawaMu_eq_lcm`, `sum_hosokawaMu_Icc_one_eq_lcm`
* `Papers.arxiv_2412_08354.sum_hosokawaNu_eq`, `sum_hosokawaNu_Icc_one_eq`
* `Papers.arxiv_2412_08354.sum_hosokawaNuNat_eq`, `sum_hosokawaNuNat_Icc_one_eq`

## Source correspondence

* `main.tex` (`arXiv:2412.08354`):
  - Section 3.2 (L373--437): `hosokawaStep` (`φ_{c,d}`), `hosokawaSeq` (`(c_k, d_k)_{k ≥ 1}`),
    `hosokawaPeriod` (`p`), `hosokawaMu` (`μ_k`), `hosokawaNu` (`ν_k`), and the technical lemma
    (`hosokawaSeq_periodic`, `sum_hosokawaMu_eq_lcm`, `sum_hosokawaNu_eq`).
-/

public section

namespace Papers.arxiv_2412_08354

/-! ### Core Definitions and Basic API -/

/-- The Hosokawa step map `φ_{c,d} : ℕ × ℕ → ℕ × ℕ`, sending `(s, t)` to `(c, d)` if `s = t`,
`(s - t, d)` if `t < s`, and `(c, t - s)` if `s < t`. -/
def hosokawaStep (c d : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 = p.2 then (c, d)
  else if p.2 < p.1 then (p.1 - p.2, d)
  else (c, p.2 - p.1)

/-- Defining formula for `hosokawaStep`. -/
theorem hosokawaStep_def (c d : ℕ) (p : ℕ × ℕ) :
    hosokawaStep c d p =
      if p.1 = p.2 then (c, d)
      else if p.2 < p.1 then (p.1 - p.2, d)
      else (c, p.2 - p.1) := by
  rfl

/-- Evaluation of `hosokawaStep` on equal coordinates. -/
theorem hosokawaStep_eq {c d s t : ℕ} (h : s = t) :
    hosokawaStep c d (s, t) = (c, d) := by
  rw [hosokawaStep_def]
  simp [h]

/-- Evaluation of `hosokawaStep` when the first coordinate exceeds the second. -/
theorem hosokawaStep_gt {c d s t : ℕ} (h : t < s) :
    hosokawaStep c d (s, t) = (s - t, d) := by
  rw [hosokawaStep_def]
  have hne : s ≠ t := Nat.ne_of_gt h
  simp [hne, h]

/-- Evaluation of `hosokawaStep` when the first coordinate is strictly less than the second. -/
theorem hosokawaStep_lt {c d s t : ℕ} (h : s < t) :
    hosokawaStep c d (s, t) = (c, t - s) := by
  rw [hosokawaStep_def]
  have hne : s ≠ t := Nat.ne_of_lt h
  have hnot : ¬ t < s := Nat.not_lt_of_gt h
  simp [hne, hnot]

/-- For positive `c` and `d`, `hosokawaStep c d` maps any pair into `ℕ_{>0} × ℕ_{>0}`. -/
theorem hosokawaStep_pos {c d : ℕ} {p : ℕ × ℕ} (hc : 0 < c) (hd : 0 < d) :
    0 < (hosokawaStep c d p).1 ∧ 0 < (hosokawaStep c d p).2 := by
  rw [hosokawaStep_def]
  split_ifs with h1 h2
  · exact ⟨hc, hd⟩
  · exact ⟨Nat.sub_pos_of_lt h2, hd⟩
  · have hlt : p.1 < p.2 := by omega
    exact ⟨hc, Nat.sub_pos_of_lt hlt⟩

/-- The `1`-indexed Hosokawa sequence `(c_k, d_k)_{k ≥ 1}` starting at `(c_1, d_1) = (c, d)` with
`(c_{k+1}, d_{k+1}) = φ_{c,d}(c_k, d_k)`. -/
def hosokawaSeq (c d : ℕ) (k : ℕ) : ℕ × ℕ :=
  (hosokawaStep c d)^[k - 1] (c, d)

/-- Defining formula for `hosokawaSeq`. -/
theorem hosokawaSeq_def (c d k : ℕ) :
    hosokawaSeq c d k = (hosokawaStep c d)^[k - 1] (c, d) := by
  rfl

/-- Initial value `(c_1, d_1) = (c, d)` of the Hosokawa sequence. -/
@[simp]
theorem hosokawaSeq_one (c d : ℕ) : hosokawaSeq c d 1 = (c, d) := by
  rw [hosokawaSeq_def]
  rfl

/-- Recurrence `(c_{k+1}, d_{k+1}) = φ_{c,d}(c_k, d_k)` for `k ≥ 1`. -/
theorem hosokawaSeq_succ {c d k : ℕ} (hk : 1 ≤ k) :
    hosokawaSeq c d (k + 1) = hosokawaStep c d (hosokawaSeq c d k) := by
  rw [hosokawaSeq_def, hosokawaSeq_def]
  have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
  rw [hsub, Function.iterate_succ_apply']

/-- Positivity of all terms of the Hosokawa sequence for positive `c, d`. -/
theorem hosokawaSeq_pos {c d : ℕ} (hc : 0 < c) (hd : 0 < d) (k : ℕ) :
    0 < (hosokawaSeq c d k).1 ∧ 0 < (hosokawaSeq c d k).2 := by
  cases k with
  | zero =>
    rw [hosokawaSeq_def]
    exact ⟨hc, hd⟩
  | succ m =>
    cases m with
    | zero =>
      rw [hosokawaSeq_one]
      exact ⟨hc, hd⟩
    | succ n =>
      rw [hosokawaSeq_succ (by omega)]
      exact hosokawaStep_pos hc hd

/-- The period `p = c / gcd(c, d) + d / gcd(c, d) - 1` of the Hosokawa sequence. -/
def hosokawaPeriod (c d : ℕ) : ℕ :=
  c / Nat.gcd c d + d / Nat.gcd c d - 1

/-- Defining formula for `hosokawaPeriod`. -/
theorem hosokawaPeriod_def (c d : ℕ) :
    hosokawaPeriod c d = c / Nat.gcd c d + d / Nat.gcd c d - 1 := by
  rfl

/-- Symmetry of `hosokawaPeriod` in `c` and `d`. -/
theorem hosokawaPeriod_comm (c d : ℕ) : hosokawaPeriod c d = hosokawaPeriod d c := by
  rw [hosokawaPeriod_def, hosokawaPeriod_def, Nat.gcd_comm, Nat.add_comm]

/-- For positive `c` and `d`, the Hosokawa period is positive. -/
theorem hosokawaPeriod_pos {c d : ℕ} (hc : 0 < c) (hd : 0 < d) :
    0 < hosokawaPeriod c d := by
  rw [hosokawaPeriod_def]
  have hgc : Nat.gcd c d ≤ c := Nat.gcd_le_left d hc
  have hgd : Nat.gcd c d ≤ d := Nat.gcd_le_right c hd
  have hg : 0 < Nat.gcd c d := Nat.gcd_pos_of_pos_left d hc
  have he1 : 1 ≤ c / Nat.gcd c d := Nat.div_pos hgc hg
  have he2 : 1 ≤ d / Nat.gcd c d := Nat.div_pos hgd hg
  omega

/-- The step minimum `μ_k = min(c_k, d_k)` along the Hosokawa sequence. -/
def hosokawaMu (c d : ℕ) (k : ℕ) : ℕ :=
  min (hosokawaSeq c d k).1 (hosokawaSeq c d k).2

/-- Defining formula for `hosokawaMu`. -/
theorem hosokawaMu_def (c d k : ℕ) :
    hosokawaMu c d k = min (hosokawaSeq c d k).1 (hosokawaSeq c d k).2 := by
  rfl

/-- Positivity of `μ_k` for positive `c, d`. -/
theorem hosokawaMu_pos {c d : ℕ} (hc : 0 < c) (hd : 0 < d) (k : ℕ) :
    0 < hosokawaMu c d k := by
  rw [hosokawaMu_def]
  have h := hosokawaSeq_pos hc hd k
  exact lt_min h.1 h.2

/-- Natural-number weighted indicator `ν_k` along the Hosokawa sequence: `c̃ + d̃` when
`c_k = d_k`, `d̃` when `c_k > d_k`, and `c̃` when `c_k < d_k`. -/
def hosokawaNuNat (c d cTilde dTilde : ℕ) (k : ℕ) : ℕ :=
  let (ck, dk) := hosokawaSeq c d k
  if ck = dk then cTilde + dTilde
  else if dk < ck then dTilde
  else cTilde

/-- Defining formula for `hosokawaNuNat`. -/
theorem hosokawaNuNat_def (c d cTilde dTilde k : ℕ) :
    hosokawaNuNat c d cTilde dTilde k =
      let (ck, dk) := hosokawaSeq c d k
      if ck = dk then cTilde + dTilde
      else if dk < ck then dTilde
      else cTilde := by
  rfl

/-- Value of `hosokawaNuNat` when `c_k = d_k`. -/
theorem hosokawaNuNat_eq {c d cTilde dTilde k : ℕ}
    (h : (hosokawaSeq c d k).1 = (hosokawaSeq c d k).2) :
    hosokawaNuNat c d cTilde dTilde k = cTilde + dTilde := by
  rw [hosokawaNuNat_def]
  simp [h]

/-- Value of `hosokawaNuNat` when `d_k < c_k`. -/
theorem hosokawaNuNat_gt {c d cTilde dTilde k : ℕ}
    (h : (hosokawaSeq c d k).2 < (hosokawaSeq c d k).1) :
    hosokawaNuNat c d cTilde dTilde k = dTilde := by
  rw [hosokawaNuNat_def]
  have hne : (hosokawaSeq c d k).1 ≠ (hosokawaSeq c d k).2 := Nat.ne_of_gt h
  simp [hne, h]

/-- Value of `hosokawaNuNat` when `c_k < d_k`. -/
theorem hosokawaNuNat_lt {c d cTilde dTilde k : ℕ}
    (h : (hosokawaSeq c d k).1 < (hosokawaSeq c d k).2) :
    hosokawaNuNat c d cTilde dTilde k = cTilde := by
  rw [hosokawaNuNat_def]
  have hne : (hosokawaSeq c d k).1 ≠ (hosokawaSeq c d k).2 := Nat.ne_of_lt h
  have hnot : ¬ (hosokawaSeq c d k).2 < (hosokawaSeq c d k).1 := Nat.not_lt_of_gt h
  simp [hne, hnot]

/-- Integer weighted indicator `ν_k` along the Hosokawa sequence: `c̃ + d̃` when `c_k = d_k`,
`d̃` when `c_k > d_k`, and `c̃` when `c_k < d_k`. -/
def hosokawaNu (c d : ℕ) (cTilde dTilde : ℤ) (k : ℕ) : ℤ :=
  let (ck, dk) := hosokawaSeq c d k
  if ck = dk then cTilde + dTilde
  else if dk < ck then dTilde
  else cTilde

/-- Defining formula for `hosokawaNu`. -/
theorem hosokawaNu_def (c d : ℕ) (cTilde dTilde : ℤ) (k : ℕ) :
    hosokawaNu c d cTilde dTilde k =
      let (ck, dk) := hosokawaSeq c d k
      if ck = dk then cTilde + dTilde
      else if dk < ck then dTilde
      else cTilde := by
  rfl

/-- Value of `hosokawaNu` when `c_k = d_k`. -/
theorem hosokawaNu_eq {c d k : ℕ} {cTilde dTilde : ℤ}
    (h : (hosokawaSeq c d k).1 = (hosokawaSeq c d k).2) :
    hosokawaNu c d cTilde dTilde k = cTilde + dTilde := by
  rw [hosokawaNu_def]
  simp [h]

/-- Value of `hosokawaNu` when `d_k < c_k`. -/
theorem hosokawaNu_gt {c d k : ℕ} {cTilde dTilde : ℤ}
    (h : (hosokawaSeq c d k).2 < (hosokawaSeq c d k).1) :
    hosokawaNu c d cTilde dTilde k = dTilde := by
  rw [hosokawaNu_def]
  have hne : (hosokawaSeq c d k).1 ≠ (hosokawaSeq c d k).2 := Nat.ne_of_gt h
  simp [hne, h]

/-- Value of `hosokawaNu` when `c_k < d_k`. -/
theorem hosokawaNu_lt {c d k : ℕ} {cTilde dTilde : ℤ}
    (h : (hosokawaSeq c d k).1 < (hosokawaSeq c d k).2) :
    hosokawaNu c d cTilde dTilde k = cTilde := by
  rw [hosokawaNu_def]
  have hne : (hosokawaSeq c d k).1 ≠ (hosokawaSeq c d k).2 := Nat.ne_of_lt h
  have hnot : ¬ (hosokawaSeq c d k).2 < (hosokawaSeq c d k).1 := Nat.not_lt_of_gt h
  simp [hne, hnot]

/-- Compatibility between `hosokawaNu` on natural-number casts and `hosokawaNuNat`. -/
@[simp]
theorem hosokawaNu_natCast (c d a b k : ℕ) :
    hosokawaNu c d (a : ℤ) (b : ℤ) k = (hosokawaNuNat c d a b k : ℤ) := by
  rw [hosokawaNu_def, hosokawaNuNat_def]
  dsimp only
  split_ifs <;> simp

/-! ### Cumulative Multiples and Distance-to-Next-Multiple Model -/

/-- Distance from `u` to the next multiple of `m` strictly greater than `u`. -/
private def nextDist (m u : ℕ) : ℕ :=
  m - u % m

private theorem nextDist_of_dvd {m u : ℕ} (h : m ∣ u) : nextDist m u = m := by
  simp [nextDist, Nat.mod_eq_zero_of_dvd h]

private theorem nextDist_zero (m : ℕ) : nextDist m 0 = m :=
  nextDist_of_dvd (dvd_zero m)

private theorem nextDist_pos {m : ℕ} (hm : 0 < m) (u : ℕ) : 0 < nextDist m u := by
  have hlt : u % m < m := Nat.mod_lt u hm
  dsimp [nextDist]
  omega

private theorem dvd_add_nextDist {m : ℕ} (hm : 0 < m) (u : ℕ) : m ∣ u + nextDist m u := by
  refine ⟨u / m + 1, ?_⟩
  have hmod : u % m < m := Nat.mod_lt u hm
  have hdiv : m * (u / m) + u % m = u := Nat.div_add_mod u m
  rw [Nat.mul_add, Nat.mul_one]
  dsimp [nextDist]
  omega

private theorem not_dvd_add_of_lt_nextDist {m u δ : ℕ} (hm : 0 < m)
    (hδ0 : 0 < δ) (hδ : δ < nextDist m u) : ¬ m ∣ u + δ := by
  intro hdvd
  have hmod_lt : u % m + δ < m := by
    have hlt : u % m < m := Nat.mod_lt u hm
    dsimp [nextDist] at hδ
    omega
  have hmod_eq : (u + δ) % m = u % m + δ := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : δ < m), Nat.mod_eq_of_lt hmod_lt]
  have hzero : (u + δ) % m = 0 := Nat.mod_eq_zero_of_dvd hdvd
  omega

private theorem nextDist_add_eq {m : ℕ} (hm : 0 < m) (u : ℕ) :
    nextDist m (u + nextDist m u) = m :=
  nextDist_of_dvd (dvd_add_nextDist hm u)

private theorem nextDist_add_lt {m u δ : ℕ} (hm : 0 < m) (hδ : δ < nextDist m u) :
    nextDist m (u + δ) = nextDist m u - δ := by
  have hlt : u % m < m := Nat.mod_lt u hm
  have hmod_lt : u % m + δ < m := by
    dsimp [nextDist] at hδ
    omega
  have hmod_eq : (u + δ) % m = u % m + δ := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : δ < m), Nat.mod_eq_of_lt hmod_lt]
  dsimp [nextDist]
  rw [hmod_eq]
  omega

/-- Cumulative sum of step minima: `u_0 = 0` and
`u_{k+1} = u_k + min(nextDist c u_k, nextDist d u_k)`. -/
private def cumSum (c d : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cumSum c d k + min (nextDist c (cumSum c d k)) (nextDist d (cumSum c d k))

private theorem hosokawaSeq_succ_eq_nextDist {c d : ℕ} (hc : 0 < c) (hd : 0 < d) :
    ∀ k : ℕ, hosokawaSeq c d (k + 1) = (nextDist c (cumSum c d k), nextDist d (cumSum c d k))
  | 0 => by
    simp [hosokawaSeq_one, cumSum, nextDist_zero]
  | k + 1 => by
    have ih := hosokawaSeq_succ_eq_nextDist hc hd k
    rw [hosokawaSeq_succ (by omega : 1 ≤ k + 1), ih]
    set a := nextDist c (cumSum c d k)
    set b := nextDist d (cumSum c d k)
    change hosokawaStep c d (a, b) =
      (nextDist c (cumSum c d k + min a b), nextDist d (cumSum c d k + min a b))
    rcases lt_trichotomy a b with hab | hab | hba
    · rw [hosokawaStep_lt hab, min_eq_left (le_of_lt hab), nextDist_add_eq hc,
        nextDist_add_lt hd hab]
    · rw [hosokawaStep_eq hab, min_eq_left (le_of_eq hab)]
      have h1 : nextDist c (cumSum c d k + a) = c := nextDist_add_eq hc (cumSum c d k)
      have h2 : nextDist d (cumSum c d k + a) = d := by
        rw [hab]
        exact nextDist_add_eq hd (cumSum c d k)
      rw [h1, h2]
    · rw [hosokawaStep_gt hba, min_eq_right (le_of_lt hba), nextDist_add_lt hc hba,
        nextDist_add_eq hd]

private theorem cumSum_succ_eq_add_mu {c d : ℕ} (hc : 0 < c) (hd : 0 < d) (k : ℕ) :
    cumSum c d (k + 1) = cumSum c d k + hosokawaMu c d (k + 1) := by
  rw [hosokawaMu_def, hosokawaSeq_succ_eq_nextDist hc hd k]
  rfl

private theorem cumSum_lt_succ {c d : ℕ} (hc : 0 < c) (hd : 0 < d) (k : ℕ) :
    cumSum c d k < cumSum c d (k + 1) := by
  rw [cumSum_succ_eq_add_mu hc hd k]
  exact Nat.lt_add_of_pos_right (hosokawaMu_pos hc hd (k + 1))

private theorem cumSum_strictMono {c d : ℕ} (hc : 0 < c) (hd : 0 < d) :
    StrictMono (cumSum c d) :=
  strictMono_nat_of_lt_succ (cumSum_lt_succ hc hd)

private theorem sum_hosokawaMu_eq_cumSum {c d : ℕ} (hc : 0 < c) (hd : 0 < d) :
    ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 m, hosokawaMu c d k = cumSum c d m
  | 0 => by simp [cumSum]
  | m + 1 => by
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnot, sum_hosokawaMu_eq_cumSum hc hd m,
      cumSum_succ_eq_add_mu hc hd m, Nat.add_comm]

/-- Positive multiples of `c` or `d` up to `n`. -/
private def multUpTo (c d n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun x ↦ c ∣ x ∨ d ∣ x)

private theorem cumSum_succ_dvd_or {c d : ℕ} (hc : 0 < c) (hd : 0 < d) (k : ℕ) :
    c ∣ cumSum c d (k + 1) ∨ d ∣ cumSum c d (k + 1) := by
  dsimp [cumSum]
  by_cases h : nextDist c (cumSum c d k) ≤ nextDist d (cumSum c d k)
  · left
    rw [min_eq_left h]
    exact dvd_add_nextDist hc (cumSum c d k)
  · right
    rw [min_eq_right (le_of_not_ge h)]
    exact dvd_add_nextDist hd (cumSum c d k)

private theorem multUpTo_cumSum_succ {c d : ℕ} (hc : 0 < c) (hd : 0 < d) (k : ℕ) :
    multUpTo c d (cumSum c d (k + 1)) =
      insert (cumSum c d (k + 1)) (multUpTo c d (cumSum c d k)) := by
  have hlt : cumSum c d k < cumSum c d (k + 1) := cumSum_lt_succ hc hd k
  ext x
  simp only [multUpTo, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
  constructor
  · rintro ⟨⟨hx1, hxle⟩, hdiv⟩
    by_cases hxk : x ≤ cumSum c d k
    · right
      exact ⟨⟨hx1, hxk⟩, hdiv⟩
    · left
      by_contra hne
      have hgt : cumSum c d k < x := Nat.lt_of_not_ge hxk
      have hxlt : x < cumSum c d (k + 1) := lt_of_le_of_ne hxle hne
      set δ := x - cumSum c d k
      have hx_eq : x = cumSum c d k + δ := by omega
      have hδ0 : 0 < δ := by omega
      have hδ_lt_min : δ < min (nextDist c (cumSum c d k)) (nextDist d (cumSum c d k)) := by
        dsimp [cumSum] at hxlt
        omega
      have hδc : δ < nextDist c (cumSum c d k) := lt_of_lt_of_le hδ_lt_min (min_le_left _ _)
      have hδd : δ < nextDist d (cumSum c d k) := lt_of_lt_of_le hδ_lt_min (min_le_right _ _)
      rw [hx_eq] at hdiv
      rcases hdiv with hdivc | hdivd
      · exact not_dvd_add_of_lt_nextDist hc hδ0 hδc hdivc
      · exact not_dvd_add_of_lt_nextDist hd hδ0 hδd hdivd
  · rintro (rfl | ⟨⟨hx1, hxk⟩, hdiv⟩)
    · exact ⟨⟨by omega, le_rfl⟩, cumSum_succ_dvd_or hc hd k⟩
    · exact ⟨⟨hx1, le_trans hxk (le_of_lt hlt)⟩, hdiv⟩

private theorem image_cumSum_eq_multUpTo {c d : ℕ} (hc : 0 < c) (hd : 0 < d) :
    ∀ m : ℕ, (Finset.Icc 1 m).image (cumSum c d) = multUpTo c d (cumSum c d m)
  | 0 => by
    simp [cumSum, multUpTo]
  | m + 1 => by
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.image_insert, image_cumSum_eq_multUpTo hc hd m,
      multUpTo_cumSum_succ hc hd m]

private theorem card_multUpTo_cumSum {c d : ℕ} (hc : 0 < c) (hd : 0 < d) (m : ℕ) :
    (multUpTo c d (cumSum c d m)).card = m := by
  rw [← image_cumSum_eq_multUpTo hc hd m,
    Finset.card_image_of_injective _ (cumSum_strictMono hc hd).injective, Nat.card_Icc,
    Nat.add_sub_cancel]

private theorem lcm_eq_div_gcd_mul_left {c d : ℕ} (hc : 0 < c) :
    Nat.lcm c d = (d / Nat.gcd c d) * c := by
  have hg : 0 < Nat.gcd c d := Nat.gcd_pos_of_pos_left d hc
  have h1 : Nat.gcd c d * Nat.lcm c d = c * d := Nat.gcd_mul_lcm c d
  have h2 : Nat.gcd c d * ((d / Nat.gcd c d) * c) = c * d := by
    rw [← Nat.mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right c d), Nat.mul_comm]
  exact Nat.eq_of_mul_eq_mul_left hg (h1.trans h2.symm)

private theorem filter_dvd_Icc_lcm_left {c d : ℕ} (hc : 0 < c) :
    (Finset.Icc 1 (Nat.lcm c d)).filter (c ∣ ·) =
      (Finset.Icc 1 (d / Nat.gcd c d)).image (· * c) := by
  have hlcm : Nat.lcm c d = (d / Nat.gcd c d) * c := lcm_eq_div_gcd_mul_left hc
  ext x
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro ⟨⟨hx1, hxle⟩, ⟨j, rfl⟩⟩
    refine ⟨j, ⟨?_, ?_⟩, Nat.mul_comm j c⟩
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0
      omega
    · rw [hlcm] at hxle
      rw [Nat.mul_comm] at hxle
      exact Nat.le_of_mul_le_mul_right hxle hc
  · rintro ⟨j, ⟨hj1, hjle⟩, rfl⟩
    refine ⟨⟨?_, ?_⟩, dvd_mul_left c j⟩
    · exact Nat.mul_pos hj1 hc
    · rw [hlcm]
      exact Nat.mul_le_mul_right c hjle

private theorem card_filter_dvd_Icc_lcm_left {c d : ℕ} (hc : 0 < c) :
    ((Finset.Icc 1 (Nat.lcm c d)).filter (c ∣ ·)).card = d / Nat.gcd c d := by
  rw [filter_dvd_Icc_lcm_left hc,
    Finset.card_image_of_injective _ (fun a b h ↦ Nat.eq_of_mul_eq_mul_right hc h),
    Nat.card_Icc, Nat.add_sub_cancel]

private theorem card_filter_dvd_Icc_lcm_right {c d : ℕ} (hd : 0 < d) :
    ((Finset.Icc 1 (Nat.lcm c d)).filter (d ∣ ·)).card = c / Nat.gcd c d := by
  rw [Nat.lcm_comm, Nat.gcd_comm]
  exact card_filter_dvd_Icc_lcm_left hd

private theorem card_multUpTo_lcm {c d : ℕ} (hc : 0 < c) (hd : 0 < d) :
    (multUpTo c d (Nat.lcm c d)).card = hosokawaPeriod c d := by
  set L := Nat.lcm c d
  set A := (Finset.Icc 1 L).filter (c ∣ ·)
  set B := (Finset.Icc 1 L).filter (d ∣ ·)
  have hM : multUpTo c d L = A ∪ B := by
    ext x
    simp only [multUpTo, A, B, Finset.mem_filter, Finset.mem_union]
    tauto
  have hAB : A ∩ B = {L} := by
    ext x
    simp only [A, B, Finset.mem_inter, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨⟨hx1, hxle⟩, hcx⟩, ⟨_, hdx⟩⟩
      have hLx : L ∣ x := Nat.lcm_dvd hcx hdx
      have hLle : L ≤ x := Nat.le_of_dvd (by omega) hLx
      omega
    · rintro rfl
      have hLpos : 0 < L := Nat.lcm_pos hc hd
      exact ⟨⟨⟨hLpos, le_rfl⟩, Nat.dvd_lcm_left c d⟩, ⟨⟨hLpos, le_rfl⟩, Nat.dvd_lcm_right c d⟩⟩
  have hcard := Finset.card_union_add_card_inter A B
  rw [← hM, hAB, Finset.card_singleton, card_filter_dvd_Icc_lcm_left hc,
    card_filter_dvd_Icc_lcm_right hd] at hcard
  rw [hosokawaPeriod_def]
  omega

private theorem cumSum_period_eq_lcm {c d : ℕ} (hc : 0 < c) (hd : 0 < d) :
    cumSum c d (hosokawaPeriod c d) = Nat.lcm c d := by
  set p := hosokawaPeriod c d
  set L := Nat.lcm c d
  have hp : 0 < p := hosokawaPeriod_pos hc hd
  have hLpos : 0 < L := Nat.lcm_pos hc hd
  have hcard_u : (multUpTo c d (cumSum c d p)).card = p := card_multUpTo_cumSum hc hd p
  have hcard_L : (multUpTo c d L).card = p := card_multUpTo_lcm hc hd
  rcases lt_trichotomy (cumSum c d p) L with hlt | heq | hgt
  · exfalso
    have hsub : multUpTo c d (cumSum c d p) ⊂ multUpTo c d L := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro x hx
        simp only [multUpTo, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
        exact ⟨⟨hx.1.1, le_trans hx.1.2 (le_of_lt hlt)⟩, hx.2⟩
      · intro hEq
        have hLmem : L ∈ multUpTo c d L := by
          simp only [multUpTo, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨hLpos, le_rfl⟩, Or.inl (Nat.dvd_lcm_left c d)⟩
        rw [← hEq] at hLmem
        simp only [multUpTo, Finset.mem_filter, Finset.mem_Icc] at hLmem
        omega
    have hlt_card := Finset.card_lt_card hsub
    omega
  · exact heq
  · exfalso
    have hsub : multUpTo c d L ⊂ multUpTo c d (cumSum c d p) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro x hx
        simp only [multUpTo, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
        exact ⟨⟨hx.1.1, le_trans hx.1.2 (le_of_lt hgt)⟩, hx.2⟩
      · intro hEq
        have hpmem : cumSum c d p ∈ multUpTo c d (cumSum c d p) := by
          have hp_eq : p = (p - 1) + 1 := by omega
          rw [hp_eq, multUpTo_cumSum_succ hc hd (p - 1)]
          exact Finset.mem_insert_self _ _
        rw [← hEq] at hpmem
        simp only [multUpTo, Finset.mem_filter, Finset.mem_Icc] at hpmem
        omega
    have hlt_card := Finset.card_lt_card hsub
    omega

private theorem hosokawaNu_succ_eq_indicator {c d : ℕ} (hc : 0 < c) (hd : 0 < d)
    (cTilde dTilde : ℤ) (k : ℕ) :
    hosokawaNu c d cTilde dTilde (k + 1) =
      (if c ∣ cumSum c d (k + 1) then cTilde else 0) +
        (if d ∣ cumSum c d (k + 1) then dTilde else 0) := by
  have hseq := hosokawaSeq_succ_eq_nextDist hc hd k
  set a := nextDist c (cumSum c d k)
  set b := nextDist d (cumSum c d k)
  have ha0 : 0 < a := nextDist_pos hc (cumSum c d k)
  have hb0 : 0 < b := nextDist_pos hd (cumSum c d k)
  have hstep : cumSum c d (k + 1) = cumSum c d k + min a b := rfl
  rcases lt_trichotomy a b with hab | hab | hba
  · have hlt : (hosokawaSeq c d (k + 1)).1 < (hosokawaSeq c d (k + 1)).2 := by
      rw [hseq]
      exact hab
    rw [hosokawaNu_lt hlt, hstep, min_eq_left (le_of_lt hab)]
    have hc_dvd : c ∣ cumSum c d k + a := dvd_add_nextDist hc (cumSum c d k)
    have hd_ndvd : ¬ d ∣ cumSum c d k + a := not_dvd_add_of_lt_nextDist hd ha0 hab
    simp [hc_dvd, hd_ndvd]
  · have heq : (hosokawaSeq c d (k + 1)).1 = (hosokawaSeq c d (k + 1)).2 := by
      rw [hseq]
      exact hab
    rw [hosokawaNu_eq heq, hstep, min_eq_left (le_of_eq hab)]
    have hc_dvd : c ∣ cumSum c d k + a := dvd_add_nextDist hc (cumSum c d k)
    have hd_dvd : d ∣ cumSum c d k + a := by
      rw [hab]
      exact dvd_add_nextDist hd (cumSum c d k)
    simp [hc_dvd, hd_dvd]
  · have hgt : (hosokawaSeq c d (k + 1)).2 < (hosokawaSeq c d (k + 1)).1 := by
      rw [hseq]
      exact hba
    rw [hosokawaNu_gt hgt, hstep, min_eq_right (le_of_lt hba)]
    have hc_ndvd : ¬ c ∣ cumSum c d k + b := not_dvd_add_of_lt_nextDist hc hb0 hba
    have hd_dvd : d ∣ cumSum c d k + b := dvd_add_nextDist hd (cumSum c d k)
    simp [hc_ndvd, hd_dvd]

private theorem sum_Icc_two_succ_eq_Icc_one {M : Type*} [AddCommMonoid M]
    {p : ℕ} (hp : 1 ≤ p) {f : ℕ → M} (hf : f (p + 1) = f 1) :
    ∑ k ∈ Finset.Icc 2 (p + 1), f k = ∑ k ∈ Finset.Icc 1 p, f k := by
  have h1 : Finset.Icc 1 p = insert 1 (Finset.Icc 2 p) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h2 : Finset.Icc 2 (p + 1) = insert (p + 1) (Finset.Icc 2 p) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot1 : 1 ∉ Finset.Icc 2 p := by
    simp only [Finset.mem_Icc]
    omega
  have hnot2 : p + 1 ∉ Finset.Icc 2 p := by
    simp only [Finset.mem_Icc]
    omega
  rw [h2, Finset.sum_insert hnot2, h1, Finset.sum_insert hnot1, hf]

/-! ### Main Theorems (Section 3.2 Technical Lemma) -/

/-- Periodicity of the Hosokawa sequence `(c_k, d_k)_{k ≥ 1}` with period
`p = c / gcd(c, d) + d / gcd(c, d) - 1`. -/
theorem hosokawaSeq_periodic {c d : ℕ} (hc : 0 < c) (hd : 0 < d) (k : ℕ) (hk : 1 ≤ k) :
    hosokawaSeq c d (k + hosokawaPeriod c d) = hosokawaSeq c d k := by
  have hbase : (hosokawaStep c d)^[hosokawaPeriod c d] (c, d) = (c, d) := by
    have h1 := hosokawaSeq_succ_eq_nextDist hc hd (hosokawaPeriod c d)
    rw [cumSum_period_eq_lcm hc hd, nextDist_of_dvd (Nat.dvd_lcm_left c d),
      nextDist_of_dvd (Nat.dvd_lcm_right c d)] at h1
    rw [hosokawaSeq_def] at h1
    simpa only [Nat.add_sub_cancel] using h1
  rw [hosokawaSeq_def, hosokawaSeq_def]
  have hsub : k + hosokawaPeriod c d - 1 = (k - 1) + hosokawaPeriod c d := by omega
  rw [hsub, Function.iterate_add_apply, hbase]

/-- Periodicity of `hosokawaMu` with period `hosokawaPeriod c d`. -/
theorem hosokawaMu_periodic {c d : ℕ} (hc : 0 < c) (hd : 0 < d) (k : ℕ) (hk : 1 ≤ k) :
    hosokawaMu c d (k + hosokawaPeriod c d) = hosokawaMu c d k := by
  rw [hosokawaMu_def, hosokawaMu_def, hosokawaSeq_periodic hc hd k hk]

/-- Periodicity of `hosokawaNu` with period `hosokawaPeriod c d`. -/
theorem hosokawaNu_periodic {c d : ℕ} (hc : 0 < c) (hd : 0 < d) (cTilde dTilde : ℤ)
    (k : ℕ) (hk : 1 ≤ k) :
    hosokawaNu c d cTilde dTilde (k + hosokawaPeriod c d) = hosokawaNu c d cTilde dTilde k := by
  rw [hosokawaNu_def, hosokawaNu_def, hosokawaSeq_periodic hc hd k hk]

/-- Periodicity of `hosokawaNuNat` with period `hosokawaPeriod c d`. -/
theorem hosokawaNuNat_periodic {c d cTilde dTilde : ℕ} (hc : 0 < c) (hd : 0 < d)
    (k : ℕ) (hk : 1 ≤ k) :
    hosokawaNuNat c d cTilde dTilde (k + hosokawaPeriod c d) =
      hosokawaNuNat c d cTilde dTilde k := by
  rw [hosokawaNuNat_def, hosokawaNuNat_def, hosokawaSeq_periodic hc hd k hk]

/-- Sum of `μ_k = min(c_k, d_k)` over `1 ≤ k ≤ p` equals `lcm(c, d)`. -/
theorem sum_hosokawaMu_Icc_one_eq_lcm {c d : ℕ} (hc : 0 < c) (hd : 0 < d) :
    ∑ k ∈ Finset.Icc 1 (hosokawaPeriod c d), hosokawaMu c d k = Nat.lcm c d := by
  rw [sum_hosokawaMu_eq_cumSum hc hd (hosokawaPeriod c d), cumSum_period_eq_lcm hc hd]

/-- Sum of `μ_k = min(c_k, d_k)` over `2 ≤ k ≤ p + 1` equals `lcm(c, d)`. -/
theorem sum_hosokawaMu_eq_lcm {c d : ℕ} (hc : 0 < c) (hd : 0 < d) :
    ∑ k ∈ Finset.Icc 2 (hosokawaPeriod c d + 1), hosokawaMu c d k = Nat.lcm c d := by
  have hp : 1 ≤ hosokawaPeriod c d := hosokawaPeriod_pos hc hd
  have hper : hosokawaMu c d (hosokawaPeriod c d + 1) = hosokawaMu c d 1 := by
    rw [Nat.add_comm]
    exact hosokawaMu_periodic hc hd 1 le_rfl
  rw [sum_Icc_two_succ_eq_Icc_one hp hper, sum_hosokawaMu_Icc_one_eq_lcm hc hd]

/-- Sum of `ν_k` over `1 ≤ k ≤ p` equals `(c / gcd(c, d)) * d̃ + (d / gcd(c, d)) * c̃`. -/
theorem sum_hosokawaNu_Icc_one_eq {c d : ℕ} (hc : 0 < c) (hd : 0 < d) (cTilde dTilde : ℤ) :
    ∑ k ∈ Finset.Icc 1 (hosokawaPeriod c d), hosokawaNu c d cTilde dTilde k =
      (c / Nat.gcd c d : ℤ) * dTilde + (d / Nat.gcd c d : ℤ) * cTilde := by
  set p := hosokawaPeriod c d
  set L := Nat.lcm c d
  have hcongr : ∀ k ∈ Finset.Icc 1 p,
      hosokawaNu c d cTilde dTilde k =
        (if c ∣ cumSum c d k then cTilde else 0) + (if d ∣ cumSum c d k then dTilde else 0) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkeq : k = (k - 1) + 1 := by omega
    rw [hkeq]
    exact hosokawaNu_succ_eq_indicator hc hd cTilde dTilde (k - 1)
  rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib]
  have himg : (Finset.Icc 1 p).image (cumSum c d) = multUpTo c d L := by
    rw [image_cumSum_eq_multUpTo hc hd p, cumSum_period_eq_lcm hc hd]
  have hinj : Set.InjOn (cumSum c d) (Finset.Icc 1 p : Set ℕ) :=
    (cumSum_strictMono hc hd).injective.injOn
  have hsum_c : (∑ k ∈ Finset.Icc 1 p, if c ∣ cumSum c d k then cTilde else 0) =
      (d / Nat.gcd c d : ℤ) * cTilde := by
    rw [← Finset.sum_image (f := fun x ↦ if c ∣ x then cTilde else 0) hinj, himg]
    have hfilt : (multUpTo c d L).filter (c ∣ ·) = (Finset.Icc 1 L).filter (c ∣ ·) := by
      ext x
      simp only [multUpTo, Finset.mem_filter]
      tauto
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, hfilt,
      card_filter_dvd_Icc_lcm_left hc, nsmul_eq_mul, Int.natCast_ediv]
  have hsum_d : (∑ k ∈ Finset.Icc 1 p, if d ∣ cumSum c d k then dTilde else 0) =
      (c / Nat.gcd c d : ℤ) * dTilde := by
    rw [← Finset.sum_image (f := fun x ↦ if d ∣ x then dTilde else 0) hinj, himg]
    have hfilt : (multUpTo c d L).filter (d ∣ ·) = (Finset.Icc 1 L).filter (d ∣ ·) := by
      ext x
      simp only [multUpTo, Finset.mem_filter]
      tauto
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, hfilt,
      card_filter_dvd_Icc_lcm_right hd, nsmul_eq_mul, Int.natCast_ediv]
  rw [hsum_c, hsum_d, add_comm]

/-- Sum of `ν_k` over `2 ≤ k ≤ p + 1` equals `(c / gcd(c, d)) * d̃ + (d / gcd(c, d)) * c̃`. -/
theorem sum_hosokawaNu_eq {c d : ℕ} (hc : 0 < c) (hd : 0 < d) (cTilde dTilde : ℤ) :
    ∑ k ∈ Finset.Icc 2 (hosokawaPeriod c d + 1), hosokawaNu c d cTilde dTilde k =
      (c / Nat.gcd c d : ℤ) * dTilde + (d / Nat.gcd c d : ℤ) * cTilde := by
  have hp : 1 ≤ hosokawaPeriod c d := hosokawaPeriod_pos hc hd
  have hper : hosokawaNu c d cTilde dTilde (hosokawaPeriod c d + 1) =
      hosokawaNu c d cTilde dTilde 1 := by
    rw [Nat.add_comm]
    exact hosokawaNu_periodic hc hd cTilde dTilde 1 le_rfl
  rw [sum_Icc_two_succ_eq_Icc_one hp hper, sum_hosokawaNu_Icc_one_eq hc hd cTilde dTilde]

/-- Natural-number version of the `ν_k` period sum over `1 ≤ k ≤ p`. -/
theorem sum_hosokawaNuNat_Icc_one_eq {c d cTilde dTilde : ℕ} (hc : 0 < c) (hd : 0 < d) :
    ∑ k ∈ Finset.Icc 1 (hosokawaPeriod c d), hosokawaNuNat c d cTilde dTilde k =
      (c / Nat.gcd c d) * dTilde + (d / Nat.gcd c d) * cTilde := by
  have h := sum_hosokawaNu_Icc_one_eq hc hd (cTilde : ℤ) (dTilde : ℤ)
  have hcast : ∑ k ∈ Finset.Icc 1 (hosokawaPeriod c d),
      hosokawaNu c d (cTilde : ℤ) (dTilde : ℤ) k =
      ((∑ k ∈ Finset.Icc 1 (hosokawaPeriod c d), hosokawaNuNat c d cTilde dTilde k : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ hosokawaNu_natCast c d cTilde dTilde k
  rw [hcast] at h
  exact_mod_cast h

/-- Natural-number version of the `ν_k` period sum over `2 ≤ k ≤ p + 1`. -/
theorem sum_hosokawaNuNat_eq {c d cTilde dTilde : ℕ} (hc : 0 < c) (hd : 0 < d) :
    ∑ k ∈ Finset.Icc 2 (hosokawaPeriod c d + 1), hosokawaNuNat c d cTilde dTilde k =
      (c / Nat.gcd c d) * dTilde + (d / Nat.gcd c d) * cTilde := by
  have hp : 1 ≤ hosokawaPeriod c d := hosokawaPeriod_pos hc hd
  have hper : hosokawaNuNat c d cTilde dTilde (hosokawaPeriod c d + 1) =
      hosokawaNuNat c d cTilde dTilde 1 := by
    rw [Nat.add_comm]
    exact hosokawaNuNat_periodic hc hd 1 le_rfl
  rw [sum_Icc_two_succ_eq_Icc_one hp hper, sum_hosokawaNuNat_Icc_one_eq hc hd]

end Papers.arxiv_2412_08354
