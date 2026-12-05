module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zejun Huang and Zhenhua Lyu, "Extremal
   digraphs containing at most $t$ paths of length 2 with the same endpoints", arXiv:2406.16101
   (v1), https://arxiv.org/abs/2406.16101v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv-2406.16101/README.md.
-/

public import PaperLib.Combinatorics.Digraph.Extremal

import PaperLib.Combinatorics.Digraph.RobustCriteria

/-!
# Extremal Parameters and Local Invariants for Parallel Two-Path-Free Digraphs

This module formalizes the arithmetic extremal functions, threshold condition, open even-parity
conjecture, local vertex/cut invariants, and foundational $P_{t+1, 2}$-free counting lemmas from
Sections 1 and 2 of Zejun Huang and Zhenhua Lyu, *Extremal digraphs containing at most $t$ paths of
length 2 with the same endpoints* (`arXiv:2406.16101v1`), over canonical strict directed graphs
(`Digraph V` with `Digraph.IsLoopless` and forbidden pattern `Digraph.multiTwoPath (t + 1)`):

1. **Extremal size functions $g(n, t)$, $\phi(n, t)$, order threshold, and conjecture**:
   `Papers.arxiv_2406_16101.turanBoundG`, `Papers.arxiv_2406_16101.phiBound`, quadratic lower bound
   `Papers.arxiv_2406_16101.phiBound_ineq` (together with `ℤ`, `ℚ`, and `ℝ` forms), order threshold
   `mainThreshold` (`ℚ` and `ℝ` `max` equivalences), and the concluding remark
   equivalence `Papers.arxiv_2406_16101.evenParityTwoPathTuranConjecture_iff_turanBoundG` for
   `Digraph.EvenParityTwoPathTuranConjecture`.
2. **Local digraph neighborhoods and degree/cut invariants**:
   finite out- and in-neighborhoods `Papers.arxiv_2406_16101.outNeighborFinset` ($V_1(u) = N^+(u)$)
   and `Papers.arxiv_2406_16101.inNeighborFinset` ($N^-(u)$), non-out-neighborhood complement
   properties ($V_2(u) = V \setminus N^+(u)$), bidirected reciprocity count
   `Papers.arxiv_2406_16101.reciprocityCount` ($\tau(u) = |N^+(u) \cap N^-(u)| = e(N^+(u), \{u\})$),
   complement out-maximum `Papers.arxiv_2406_16101.complementOutMax`
   ($\alpha(u) = \max_{w \in V} e(\{w\}, V \setminus N^+(u))$), and maximum semidegree
   `Papers.arxiv_2406_16101.maxTotalDegree` ($\Delta(D) = \max\{\Delta^+(D), \Delta^-(D)\}$).
3. **Cut-arc decompositions and foundational $P_{t+1, 2}$-free bounds**:
   singleton/partition/degree cut-count identities for `Digraph.arcCountBetween` and
   `Digraph.arcCount`, the cut-arc upper bound
   `Papers.arxiv_2406_16101.arcCountBetween_le_mul_of_not_mem` ($e(W, S) \le t|S|$ for $u \notin S$
   and $W \subseteq N^+(u)$), and the local common-successor bound
   `Papers.arxiv_2406_16101.arcCountBetween_outNeighborFinset_le_of_mem_compl`
   ($e(\{u\}, V_1(v)) \le d^+(v) - \tau(v) + t$ for $u \in V_2(v) \setminus \{v\}$).

## Main declarations

- `Papers.arxiv_2406_16101.turanBoundG`, `Papers.arxiv_2406_16101.turanBoundG_eq_ceil_mul_floor`,
  `Papers.arxiv_2406_16101.turanBoundG_eq_natCeil_mul_natFloor`, `Papers.arxiv_2406_16101.phiBound`,
  `Papers.arxiv_2406_16101.phiBound_ineq`, `Papers.arxiv_2406_16101.phiBound_ineq_int`,
  `Papers.arxiv_2406_16101.phiBound_ineq_rat`, `Papers.arxiv_2406_16101.phiBound_ineq_real`
- `Papers.arxiv_2406_16101.mainThreshold`, `Papers.arxiv_2406_16101.mainThreshold_iff_rat`,
  `Papers.arxiv_2406_16101.mainThreshold_iff_real`,
  `Papers.arxiv_2406_16101.evenParityTwoPathTuranConjecture_iff_turanBoundG`
- `Papers.arxiv_2406_16101.outNeighborFinset`, `Papers.arxiv_2406_16101.inNeighborFinset`,
  `Papers.arxiv_2406_16101.reciprocityCount`, `Papers.arxiv_2406_16101.complementOutMax`,
  `Papers.arxiv_2406_16101.maxTotalDegree`
- `Papers.arxiv_2406_16101.arcCountBetween_singleton_left_eq_ncard`,
  `Papers.arxiv_2406_16101.arcCountBetween_singleton_right_eq_ncard`,
  `Papers.arxiv_2406_16101.arcCountBetween_singleton_singleton_le_one`,
  `Papers.arxiv_2406_16101.arcCountBetween_sdiff_add_left`,
  `Papers.arxiv_2406_16101.arcCountBetween_sdiff_add_right`,
  `Papers.arxiv_2406_16101.arcCountBetween_singleton_univ`,
  `Papers.arxiv_2406_16101.arcCountBetween_univ_singleton`,
  `Papers.arxiv_2406_16101.arcCountBetween_univ_univ`,
  `Papers.arxiv_2406_16101.arcCountBetween_univ_right_le_card_mul_maxOutDegree`,
  `Papers.arxiv_2406_16101.arcCountBetween_univ_left_le_card_mul_maxInDegree`
- `Papers.arxiv_2406_16101.arcCountBetween_le_mul_of_not_mem`,
  `Papers.arxiv_2406_16101.arcCountBetween_outNeighborFinset_univ_le`,
  `Papers.arxiv_2406_16101.arcCountBetween_outNeighborFinset_le_of_ne`,
  `Papers.arxiv_2406_16101.arcCountBetween_outNeighborFinset_le_of_mem_compl`

## Source correspondence

- `pk20240623.tex` (`arXiv:2406.16101v1`):
  - Section 1, unnumbered display `g(n, t)` (lines 114–117) and Theorem 2 (`\label{th1}`) threshold
    (line 121): `Papers.arxiv_2406_16101.turanBoundG`,
    `turanBoundG_eq_ceil_mul_floor`, `mainThreshold`,
    `mainThreshold_iff_rat`, `mainThreshold_iff_real`.
  - Section 2, local digraph notation $N^+(u), N^-(u), V_1(u), V_2(u), \Delta(D), \tau(u),
    \alpha(u)$ (lines 142–171): `Papers.arxiv_2406_16101.outNeighborFinset`,
    `Papers.arxiv_2406_16101.inNeighborFinset`, `Papers.arxiv_2406_16101.maxTotalDegree`,
    `Papers.arxiv_2406_16101.reciprocityCount`, `Papers.arxiv_2406_16101.complementOutMax`.
  - Section 2, unnumbered display `\phi(n, t)` (lines 174–180) and Eq. (2.1) (`\label{equ1}`, lines
    182–184): `Papers.arxiv_2406_16101.phiBound`, `Papers.arxiv_2406_16101.phiBound_ineq`,
    `Papers.arxiv_2406_16101.phiBound_ineq_int`, `Papers.arxiv_2406_16101.phiBound_ineq_rat`,
    `Papers.arxiv_2406_16101.phiBound_ineq_real`.
  - Section 2, Lemma 4 (`\label{le7}`, Eq. (2.3) `\label{equ2}`, lines 253–262) and Eqs.
    `\label{equ:3.1}`, `\label{eq2.07}`, `\label{eq621}`:
    `Papers.arxiv_2406_16101.arcCountBetween_le_mul_of_not_mem`,
    `Papers.arxiv_2406_16101.arcCountBetween_outNeighborFinset_self_le`,
    `Papers.arxiv_2406_16101.arcCountBetween_outNeighborFinset_univ_le`,
    `Papers.arxiv_2406_16101.arcCount_eq_arcCountBetween_outNeighborFinset_add_compl`.
  - Section 2, Lemma 5 (`\label{le9}`, lines 265–270):
    `Papers.arxiv_2406_16101.arcCountBetween_outNeighborFinset_le_of_ne`,
    `Papers.arxiv_2406_16101.arcCountBetween_outNeighborFinset_le_of_mem_compl`.
  - Section 2, concluding Remark (line 591): `Digraph.EvenParityTwoPathTuranConjecture`,
    `Papers.arxiv_2406_16101.evenParityTwoPathTuranConjecture_iff_turanBoundG`.
-/

@[expose] public section

open Digraph Finset

namespace Papers.arxiv_2406_16101

/-! ### Section 1: Extremal Size Functions, Order Threshold, and Even-Parity Conjecture -/

section ArithmeticBounds

/-- The extremal upper-bound function
`g(n, t) = ⌈(n + t) / 2⌉ * ⌊(n - t) / 2⌋ + t * n + 1` for $P_{t+1, 2}$-free digraphs of order `n`,
expressed on natural numbers as `((n + t + 1) / 2) * ((n - t) / 2) + t * n + 1`. -/
def turanBoundG (n t : ℕ) : ℕ := ((n + t + 1) / 2) * ((n - t) / 2) + t * n + 1

/-- Definitional unfolding of `Digraph.TwoPathTuran.turanBoundG`. -/
lemma turanBoundG_def (n t : ℕ) :
    turanBoundG n t = ((n + t + 1) / 2) * ((n - t) / 2) + t * n + 1 := rfl

/-- `turanBoundG n t` is always at least `1`. -/
theorem turanBoundG_pos (n t : ℕ) : 1 ≤ turanBoundG n t := by
  rw [turanBoundG_def]; omega

private lemma natCeil_add_div_two (n t : ℕ) :
    ⌈((n : ℚ) + t) / 2⌉₊ = (n + t + 1) / 2 := by
  rcases Nat.eq_zero_or_pos (n + t) with h0 | hpos
  · obtain ⟨rfl, rfl⟩ : n = 0 ∧ t = 0 := by omega
    simp
  · let q := (n + t + 1) / 2
    have hq_pos : 0 < q := by omega
    have hlo : 2 * (q : ℤ) - 2 < (n : ℤ) + t := by omega
    have hhi : (n : ℤ) + t ≤ 2 * (q : ℤ) := by omega
    have hloQ : ((q - 1 : ℕ) : ℚ) < ((n : ℚ) + t) / 2 := by
      have hq1 : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := by
        exact_mod_cast Int.ofNat_sub hq_pos
      have hlo' : (2 : ℚ) * q - 2 < (n : ℚ) + t := by exact_mod_cast hlo
      linarith
    have hhiQ : ((n : ℚ) + t) / 2 ≤ (q : ℚ) := by
      have hhi' : (n : ℚ) + t ≤ (2 : ℚ) * q := by exact_mod_cast hhi
      linarith
    exact (Nat.ceil_eq_iff (by omega)).mpr ⟨hloQ, hhiQ⟩

private lemma intCeil_add_div_two (n t : ℕ) :
    ⌈((n : ℚ) + t) / 2⌉ = (((n + t + 1) / 2 : ℕ) : ℤ) := by
  have hlo : 2 * (((n + t + 1) / 2 : ℕ) : ℤ) - 2 < (n : ℤ) + t := by omega
  have hhi : (n : ℤ) + t ≤ 2 * (((n + t + 1) / 2 : ℕ) : ℤ) := by omega
  refine Int.ceil_eq_iff.mpr ⟨?_, ?_⟩
  · have hlo' : (2 : ℚ) * ((n + t + 1) / 2 : ℕ) - 2 < (n : ℚ) + t := by exact_mod_cast hlo
    rw [Int.cast_natCast]; linarith
  · have hhi' : (n : ℚ) + t ≤ (2 : ℚ) * ((n + t + 1) / 2 : ℕ) := by exact_mod_cast hhi
    rw [Int.cast_natCast]; linarith

private lemma natFloor_sub_div_two (n t : ℕ) :
    ⌊((n : ℚ) - t) / 2⌋₊ = (n - t) / 2 := by
  rcases lt_or_ge n t with hlt | hle
  · have hnp : ((n : ℚ) - t) / 2 ≤ 0 := by
      have : (n : ℚ) ≤ t := by exact_mod_cast hlt.le
      linarith
    rw [Nat.floor_of_nonpos hnp, Nat.sub_eq_zero_of_le hlt.le, Nat.zero_div]
  · have hlo : 2 * (((n - t) / 2 : ℕ) : ℤ) ≤ (n : ℤ) - t := by omega
    have hhi : (n : ℤ) - t < 2 * (((n - t) / 2 : ℕ) : ℤ) + 2 := by omega
    have hnn : 0 ≤ ((n : ℚ) - t) / 2 := by
      have : (t : ℚ) ≤ n := by exact_mod_cast hle
      linarith
    refine (Nat.floor_eq_iff hnn).mpr ⟨?_, ?_⟩
    · have hlo' : (2 : ℚ) * ((n - t) / 2 : ℕ) ≤ (n : ℚ) - t := by exact_mod_cast hlo
      linarith
    · have hhi' : (n : ℚ) - t < (2 : ℚ) * ((n - t) / 2 : ℕ) + 2 := by exact_mod_cast hhi
      linarith

private lemma intFloor_sub_div_two {n t : ℕ} (htn : t ≤ n) :
    ⌊((n : ℚ) - t) / 2⌋ = (((n - t) / 2 : ℕ) : ℤ) := by
  have hlo : 2 * (((n - t) / 2 : ℕ) : ℤ) ≤ (n : ℤ) - t := by omega
  have hhi : (n : ℤ) - t < 2 * (((n - t) / 2 : ℕ) : ℤ) + 2 := by omega
  refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
  · have hlo' : (2 : ℚ) * ((n - t) / 2 : ℕ) ≤ (n : ℚ) - t := by exact_mod_cast hlo
    rw [Int.cast_natCast]; linarith
  · have hhi' : (n : ℚ) - t < (2 : ℚ) * ((n - t) / 2 : ℕ) + 2 := by exact_mod_cast hhi
    rw [Int.cast_natCast]; linarith

/-- Expresses `turanBoundG n t` via `Nat.ceil` and `Nat.floor` of rational quotients. -/
theorem turanBoundG_eq_natCeil_mul_natFloor (n t : ℕ) :
    turanBoundG n t =
      ⌈((n : ℚ) + t) / 2⌉₊ * ⌊((n : ℚ) - t) / 2⌋₊ + t * n + 1 := by
  rw [turanBoundG_def, natCeil_add_div_two, natFloor_sub_div_two]

/-- For `t ≤ n`, `(turanBoundG n t : ℤ)` equals
`⌈((n : ℚ) + t) / 2⌉ * ⌊((n : ℚ) - t) / 2⌋ + t * n + 1`. -/
theorem turanBoundG_eq_ceil_mul_floor {n t : ℕ} (htn : t ≤ n) :
    (turanBoundG n t : ℤ) =
      ⌈((n : ℚ) + t) / 2⌉ * ⌊((n : ℚ) - t) / 2⌋ + (t : ℤ) * n + 1 := by
  rw [turanBoundG_def, intCeil_add_div_two, intFloor_sub_div_two htn]
  push_cast; ring

/-- For `t ≤ n`, `turanBoundG n t` equals `Δ * (n - Δ) + t * n + 1` where
`Δ = (n + t + 1) / 2`. -/
theorem turanBoundG_eq_of_le {n t : ℕ} (htn : t ≤ n) :
    turanBoundG n t =
      ((n + t + 1) / 2) * (n - (n + t + 1) / 2) + t * n + 1 := by
  rw [turanBoundG_def]
  have hsub : n - (n + t + 1) / 2 = (n - t) / 2 := by omega
  rw [hsub]

/-- The parity-adjusted lower-bound function `φ(n, t)` for $P_{t+1, 2}$-free digraphs of order `n`:
equal to `turanBoundG n t - 1` when `⌊(n - t) / 2⌋` is even and `turanBoundG n t` when
`⌊(n - t) / 2⌋` is odd. -/
def phiBound (n t : ℕ) : ℕ :=
  if ((n - t) / 2) % 2 = 0 then turanBoundG n t - 1 else turanBoundG n t

/-- Definitional unfolding of `Digraph.TwoPathTuran.phiBound`. -/
lemma phiBound_def (n t : ℕ) :
    phiBound n t =
      if ((n - t) / 2) % 2 = 0 then turanBoundG n t - 1 else turanBoundG n t := rfl

/-- When `(n - t) / 2` is even, `phiBound n t = turanBoundG n t - 1`. -/
theorem phiBound_of_even {n t : ℕ} (h : Even ((n - t) / 2)) :
    phiBound n t = turanBoundG n t - 1 := by
  simp [phiBound_def, Nat.even_iff.mp h]

/-- When `(n - t) / 2` is odd, `phiBound n t = turanBoundG n t`. -/
theorem phiBound_of_odd {n t : ℕ} (h : Odd ((n - t) / 2)) :
    phiBound n t = turanBoundG n t := by
  simp [phiBound_def, Nat.odd_iff.mp h]

/-- When `((n - t) / 2) % 2 = 0`, `phiBound n t = turanBoundG n t - 1`. -/
theorem phiBound_of_mod_eq_zero {n t : ℕ} (h : ((n - t) / 2) % 2 = 0) :
    phiBound n t = turanBoundG n t - 1 := by
  simp [phiBound_def, h]

/-- When `((n - t) / 2) % 2 = 1`, `phiBound n t = turanBoundG n t`. -/
theorem phiBound_of_mod_eq_one {n t : ℕ} (h : ((n - t) / 2) % 2 = 1) :
    phiBound n t = turanBoundG n t := by
  simp [phiBound_def, h]

/-- `phiBound n t` never exceeds `turanBoundG n t`. -/
theorem phiBound_le_turanBoundG (n t : ℕ) : phiBound n t ≤ turanBoundG n t := by
  rw [phiBound_def]; split_ifs <;> omega

/-- `turanBoundG n t - 1` is always a lower bound for `phiBound n t`. -/
theorem turanBoundG_sub_one_le_phiBound (n t : ℕ) :
    turanBoundG n t - 1 ≤ phiBound n t := by
  rw [phiBound_def]; split_ifs <;> omega

/-- `((n + t + 1) / 2) * ((n - t) / 2) + t * n` never exceeds `phiBound n t`. -/
theorem ceil_mul_floor_add_mul_le_phiBound (n t : ℕ) :
    ((n + t + 1) / 2) * ((n - t) / 2) + t * n ≤ phiBound n t := by
  have h := turanBoundG_sub_one_le_phiBound n t
  rw [turanBoundG_def] at h; omega

/-- `phiBound n t` always equals either `turanBoundG n t - 1` or `turanBoundG n t`. -/
theorem phiBound_mem_pair (n t : ℕ) :
    phiBound n t = turanBoundG n t - 1 ∨ phiBound n t = turanBoundG n t := by
  rw [phiBound_def]; split_ifs with h
  · exact .inl rfl
  · exact .inr rfl

/-- Integer form of the quadratic lower bound on `phiBound n t`: for `1 ≤ t` and `t ≤ n`,
`(n ^ 2 - t ^ 2) + 4 * t * n - 4 * t ≤ 4 * phiBound n t`. -/
theorem phiBound_ineq_int {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) :
    ((n : ℤ) ^ 2 - (t : ℤ) ^ 2) + 4 * (t : ℤ) * n - 4 * t ≤ 4 * (phiBound n t : ℤ) := by
  let d := n - t
  let q := d / 2
  let r := d % 2
  have hn_eq : n = t + 2 * q + r := by omega
  have hfloor : (n - t) / 2 = q := rfl
  have hceil : (n + t + 1) / 2 = t + q + r := by omega
  have hphi_ge : (t + q + r) * q + t * n ≤ phiBound n t := by
    have h := ceil_mul_floor_add_mul_le_phiBound n t
    rwa [hceil, hfloor] at h
  have hphiZ : (4 : ℤ) * (((t : ℤ) + q + r) * q + (t : ℤ) * n) ≤ 4 * (phiBound n t : ℤ) := by
    exact_mod_cast Nat.mul_le_mul_left 4 hphi_ge
  have hnZ : (n : ℤ) = (t : ℤ) + 2 * q + r := by exact_mod_cast hn_eq
  have hid : (4 : ℤ) * (((t : ℤ) + q + r) * q + (t : ℤ) * n) -
      (((n : ℤ) ^ 2 - (t : ℤ) ^ 2) + 4 * (t : ℤ) * n - 4 * t) =
      4 * (t : ℤ) - 2 * (t : ℤ) * r - (r : ℤ) ^ 2 := by
    rw [hnZ]; ring
  have htZ : (1 : ℤ) ≤ t := by exact_mod_cast ht
  rcases Nat.mod_two_eq_zero_or_one d with hr0 | hr1
  · have hrZ : (r : ℤ) = 0 := by exact_mod_cast hr0
    rw [hrZ] at hid hphiZ; linarith
  · have hrZ : (r : ℤ) = 1 := by exact_mod_cast hr1
    rw [hrZ] at hid hphiZ; linarith

/-- Natural-number form of the quadratic lower bound on `phiBound n t`: for `1 ≤ t` and `t ≤ n`,
`(n ^ 2 - t ^ 2) + 4 * t * n - 4 * t ≤ 4 * phiBound n t`. -/
theorem phiBound_ineq {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) :
    (n ^ 2 - t ^ 2) + 4 * t * n - 4 * t ≤ 4 * phiBound n t := by
  have hsq : t ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left htn 2
  have h4t : 4 * t ≤ 4 * t * n := by
    have hn1 : 1 ≤ n := le_trans ht htn
    calc
      4 * t = 4 * t * 1 := (mul_one _).symm
      _ ≤ 4 * t * n := Nat.mul_le_mul_left _ hn1
  have hZ := phiBound_ineq_int ht htn
  zify [hsq, le_trans h4t (Nat.le_add_left _ _)]
  linarith

/-- Rational form of the quadratic lower bound on `phiBound n t`: for `1 ≤ t` and `t ≤ n`,
`((n : ℚ) ^ 2 - t ^ 2) / 4 + t * n - t ≤ phiBound n t`. -/
theorem phiBound_ineq_rat {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) :
    ((n : ℚ) ^ 2 - (t : ℚ) ^ 2) / 4 + (t : ℚ) * n - t ≤ (phiBound n t : ℚ) := by
  have hQ : ((n : ℚ) ^ 2 - (t : ℚ) ^ 2) + 4 * (t : ℚ) * n - 4 * t ≤ 4 * (phiBound n t : ℚ) := by
    exact_mod_cast phiBound_ineq_int ht htn
  linarith

/-- Real form of the quadratic lower bound on `phiBound n t`: for `1 ≤ t` and `t ≤ n`,
`((n : ℝ) ^ 2 - t ^ 2) / 4 + t * n - t ≤ phiBound n t`. -/
theorem phiBound_ineq_real {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) :
    ((n : ℝ) ^ 2 - (t : ℝ) ^ 2) / 4 + (t : ℝ) * n - t ≤ (phiBound n t : ℝ) := by
  have hR : ((n : ℝ) ^ 2 - (t : ℝ) ^ 2) + 4 * (t : ℝ) * n - 4 * t ≤ 4 * (phiBound n t : ℝ) := by
    exact_mod_cast phiBound_ineq_int ht htn
  linarith

/-- The large-order threshold `n ≥ max {t^3 + 4 t^2 + 3 t + 4, 17 t^2 / 2 + 30 t + 27}` for the
exact/two-valued $P_{t+1, 2}$ Turán theorem, cleared of denominators over `ℕ`. -/
def mainThreshold (n t : ℕ) : Prop :=
  t ^ 3 + 4 * t ^ 2 + 3 * t + 4 ≤ n ∧ 17 * t ^ 2 + 60 * t + 54 ≤ 2 * n

/-- Definitional unfolding of `Digraph.TwoPathTuran.mainThreshold`. -/
lemma mainThreshold_def (n t : ℕ) :
    mainThreshold n t =
      (t ^ 3 + 4 * t ^ 2 + 3 * t + 4 ≤ n ∧ 17 * t ^ 2 + 60 * t + 54 ≤ 2 * n) := rfl

/-- Conjunction characterization of `Digraph.TwoPathTuran.mainThreshold`. -/
@[simp, grind =] theorem mainThreshold_iff {n t : ℕ} :
    mainThreshold n t ↔
      t ^ 3 + 4 * t ^ 2 + 3 * t + 4 ≤ n ∧ 17 * t ^ 2 + 60 * t + 54 ≤ 2 * n := .rfl

/-- Equivalence between `mainThreshold n t` and the rational `max` bound
`max (t^3 + 4 t^2 + 3 t + 4) (17 t^2 / 2 + 30 t + 27) ≤ n`. -/
theorem mainThreshold_iff_rat {n t : ℕ} :
    mainThreshold n t ↔
      max ((t : ℚ) ^ 3 + 4 * (t : ℚ) ^ 2 + 3 * (t : ℚ) + 4)
        (17 * (t : ℚ) ^ 2 / 2 + 30 * (t : ℚ) + 27) ≤ (n : ℚ) := by
  rw [mainThreshold_iff, max_le_iff]
  refine and_congr ?_ ?_
  · exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩
  · constructor
    · intro h
      have hQ : (17 : ℚ) * (t : ℚ) ^ 2 + 60 * (t : ℚ) + 54 ≤ 2 * (n : ℚ) := by exact_mod_cast h
      linarith
    · intro h
      have hQ : (17 : ℚ) * (t : ℚ) ^ 2 + 60 * (t : ℚ) + 54 ≤ 2 * (n : ℚ) := by linarith
      exact_mod_cast hQ

/-- Equivalence between `mainThreshold n t` and the real `max` bound
`max (t^3 + 4 t^2 + 3 t + 4) (17 t^2 / 2 + 30 t + 27) ≤ n`. -/
theorem mainThreshold_iff_real {n t : ℕ} :
    mainThreshold n t ↔
      max ((t : ℝ) ^ 3 + 4 * (t : ℝ) ^ 2 + 3 * (t : ℝ) + 4)
        (17 * (t : ℝ) ^ 2 / 2 + 30 * (t : ℝ) + 27) ≤ (n : ℝ) := by
  rw [mainThreshold_iff, max_le_iff]
  refine and_congr ?_ ?_
  · exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩
  · constructor
    · intro h
      have hR : (17 : ℝ) * (t : ℝ) ^ 2 + 60 * (t : ℝ) + 54 ≤ 2 * (n : ℝ) := by exact_mod_cast h
      linarith
    · intro h
      have hR : (17 : ℝ) * (t : ℝ) ^ 2 + 60 * (t : ℝ) + 54 ≤ 2 * (n : ℝ) := by linarith
      exact_mod_cast hR

/-- The cubic order bound extracted from `mainThreshold n t`. -/
theorem cubic_le_of_mainThreshold {n t : ℕ} (h : mainThreshold n t) :
    t ^ 3 + 4 * t ^ 2 + 3 * t + 4 ≤ n := h.1

/-- The cleared quadratic order bound extracted from `mainThreshold n t`. -/
theorem quad_le_of_mainThreshold {n t : ℕ} (h : mainThreshold n t) :
    17 * t ^ 2 + 60 * t + 54 ≤ 2 * n := h.2

/-- Every pair `(n, t)` satisfying `mainThreshold n t` obeys `t + 6 ≤ n`. -/
theorem add_six_le_of_mainThreshold {n t : ℕ} (h : mainThreshold n t) :
    t + 6 ≤ n := by
  have h2 := h.2
  nlinarith

/-- Equivalence between `Digraph.EvenParityTwoPathTuranConjecture` and equality with
`turanBoundG n t - 1` across `mainThreshold n t` in the even-parity regime. -/
theorem evenParityTwoPathTuranConjecture_iff_turanBoundG :
    EvenParityTwoPathTuranConjecture ↔
      ∀ n t : ℕ, 2 ≤ t → mainThreshold n t → Even ((n - t) / 2) →
        extremalNumber n (multiTwoPath (t + 1)) = turanBoundG n t - 1 := by
  rw [evenParityTwoPathTuranConjecture_iff]
  refine forall_congr' fun n ↦ forall_congr' fun t ↦ imp_congr_right fun _ ↦ ?_
  simp only [mainThreshold_iff, and_imp, evenParityTwoPathTuranConjectureAt_iff,
    turanBoundG_def, Nat.add_sub_cancel]

end ArithmeticBounds

/-! ### Section 2: Local Digraph Neighborhoods and Degree/Cut Invariants -/

section LocalInvariants

variable {V : Type*} [Fintype V]

/-- The finite out-neighborhood `N^+(u)` ($V_1(u)$) of a vertex `u` in a finite digraph `D`. -/
noncomputable def outNeighborFinset (D : Digraph V) (u : V) : Finset V :=
  @Finset.filter V (fun w ↦ D.Adj u w) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `Digraph.TwoPathTuran.outNeighborFinset`. -/
lemma outNeighborFinset_def (D : Digraph V) (u : V) :
    outNeighborFinset D u =
      @Finset.filter V (fun w ↦ D.Adj u w) (Classical.decPred _) Finset.univ := rfl

/-- On a decidable adjacency relation, `outNeighborFinset D u` equals
`Finset.univ.filter (fun w ↦ D.Adj u w)`. -/
theorem outNeighborFinset_eq_filter (D : Digraph V) [DecidableRel D.Adj] (u : V) :
    outNeighborFinset D u = Finset.univ.filter fun w ↦ D.Adj u w := by
  ext w; simp [outNeighborFinset_def]

@[simp, grind =] theorem mem_outNeighborFinset_iff {D : Digraph V} {u w : V} :
    w ∈ outNeighborFinset D u ↔ D.Adj u w := by
  simp [outNeighborFinset_def]

@[simp] theorem coe_outNeighborFinset (D : Digraph V) (u : V) :
    (outNeighborFinset D u : Set V) = D.outNeighborSet u := by
  ext w; simp

/-- The cardinality of `outNeighborFinset D u` equals `D.outDegree u`. -/
@[simp, grind =] theorem card_outNeighborFinset (D : Digraph V) (u : V) :
    #(outNeighborFinset D u) = D.outDegree u := by
  rw [D.outDegree_eq_ncard u, ← coe_outNeighborFinset, Set.ncard_coe_finset]

/-- In a loopless digraph `D`, a vertex `u` never lies in `outNeighborFinset D u`. -/
theorem notMem_outNeighborFinset_of_isLoopless {D : Digraph V} (hD : D.IsLoopless) (u : V) :
    u ∉ outNeighborFinset D u := by
  rw [mem_outNeighborFinset_iff]; exact hD.not_adj_self u

@[simp] theorem outNeighborFinset_bot (u : V) :
    outNeighborFinset (⊥ : Digraph V) u = ∅ := by
  ext w; simp

/-- The finite in-neighborhood `N^-(u)` of a vertex `u` in a finite digraph `D`. -/
noncomputable def inNeighborFinset (D : Digraph V) (u : V) : Finset V :=
  @Finset.filter V (fun w ↦ D.Adj w u) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `Digraph.TwoPathTuran.inNeighborFinset`. -/
lemma inNeighborFinset_def (D : Digraph V) (u : V) :
    inNeighborFinset D u =
      @Finset.filter V (fun w ↦ D.Adj w u) (Classical.decPred _) Finset.univ := rfl

/-- On a decidable adjacency relation, `inNeighborFinset D u` equals
`Finset.univ.filter (fun w ↦ D.Adj w u)`. -/
theorem inNeighborFinset_eq_filter (D : Digraph V) [DecidableRel D.Adj] (u : V) :
    inNeighborFinset D u = Finset.univ.filter fun w ↦ D.Adj w u := by
  ext w; simp [inNeighborFinset_def]

@[simp, grind =] theorem mem_inNeighborFinset_iff {D : Digraph V} {u w : V} :
    w ∈ inNeighborFinset D u ↔ D.Adj w u := by
  simp [inNeighborFinset_def]

@[simp] theorem coe_inNeighborFinset (D : Digraph V) (u : V) :
    (inNeighborFinset D u : Set V) = D.inNeighborSet u := by
  ext w; simp

/-- The cardinality of `inNeighborFinset D u` equals `D.inDegree u`. -/
@[simp, grind =] theorem card_inNeighborFinset (D : Digraph V) (u : V) :
    #(inNeighborFinset D u) = D.inDegree u := by
  rw [D.inDegree_eq_ncard u, ← coe_inNeighborFinset, Set.ncard_coe_finset]

/-- In a loopless digraph `D`, a vertex `u` never lies in `inNeighborFinset D u`. -/
theorem notMem_inNeighborFinset_of_isLoopless {D : Digraph V} (hD : D.IsLoopless) (u : V) :
    u ∉ inNeighborFinset D u := by
  rw [mem_inNeighborFinset_iff]; exact hD.not_adj_self u

@[simp] theorem outNeighborFinset_reverse (D : Digraph V) (u : V) :
    outNeighborFinset D.reverse u = inNeighborFinset D u := by
  ext w; simp

@[simp] theorem inNeighborFinset_reverse (D : Digraph V) (u : V) :
    inNeighborFinset D.reverse u = outNeighborFinset D u := by
  ext w; simp

@[simp] theorem inNeighborFinset_bot (u : V) :
    inNeighborFinset (⊥ : Digraph V) u = ∅ := by
  ext w; simp

/-- The `Finset` complement `(outNeighborFinset D u)ᶜ` coincides with
`Finset.univ \ outNeighborFinset D u` ($V_2(u)$). -/
theorem outNeighborFinset_compl [DecidableEq V] (D : Digraph V) (u : V) :
    (outNeighborFinset D u)ᶜ = Finset.univ \ outNeighborFinset D u :=
  Finset.compl_eq_univ_sdiff _

/-- Membership characterization for `Finset.univ \ outNeighborFinset D u` ($V_2(u)$). -/
theorem mem_compl_outNeighborFinset_iff [DecidableEq V] {D : Digraph V} {u w : V} :
    w ∈ Finset.univ \ outNeighborFinset D u ↔ ¬ D.Adj u w := by
  simp

/-- Set coercion of `Finset.univ \ outNeighborFinset D u` equals `(D.outNeighborSet u)ᶜ`. -/
theorem coe_outNeighborFinset_compl [DecidableEq V] (D : Digraph V) (u : V) :
    ((Finset.univ \ outNeighborFinset D u : Finset V) : Set V) = (D.outNeighborSet u)ᶜ := by
  ext w; simp

/-- The cardinality of `Finset.univ \ outNeighborFinset D u` ($V_2(u)$) equals
`Fintype.card V - D.outDegree u`. -/
@[simp, grind =] theorem card_outNeighborFinset_compl [DecidableEq V] (D : Digraph V) (u : V) :
    #(Finset.univ \ outNeighborFinset D u) = Fintype.card V - D.outDegree u := by
  rw [← outNeighborFinset_compl, Finset.card_compl, card_outNeighborFinset]

/-- In a loopless digraph `D`, every vertex `u` belongs to `Finset.univ \ outNeighborFinset D u`. -/
theorem mem_compl_outNeighborFinset_of_isLoopless [DecidableEq V] {D : Digraph V}
    (hD : D.IsLoopless) (u : V) :
    u ∈ Finset.univ \ outNeighborFinset D u := by
  rw [Finset.mem_sdiff]
  exact ⟨Finset.mem_univ u, notMem_outNeighborFinset_of_isLoopless hD u⟩

/-- `outNeighborFinset D u` and `Finset.univ \ outNeighborFinset D u` are disjoint. -/
theorem disjoint_outNeighborFinset_compl [DecidableEq V] (D : Digraph V) (u : V) :
    Disjoint (outNeighborFinset D u) (Finset.univ \ outNeighborFinset D u) :=
  disjoint_sdiff_self_right

/-- `outNeighborFinset D u` and `Finset.univ \ outNeighborFinset D u` partition `Finset.univ`. -/
theorem outNeighborFinset_union_compl [DecidableEq V] (D : Digraph V) (u : V) :
    outNeighborFinset D u ∪ (Finset.univ \ outNeighborFinset D u) = Finset.univ :=
  Finset.union_sdiff_of_subset (Finset.subset_univ _)

/-- The reciprocity count `τ(u) = |N^+(u) ∩ N^-(u)| = e(N^+(u), {u})` of a vertex `u` in a finite
digraph `D`, counting vertices that are simultaneously out-neighbors and in-neighbors of `u`. -/
noncomputable def reciprocityCount (D : Digraph V) (u : V) : ℕ := by
  classical exact #(outNeighborFinset D u ∩ inNeighborFinset D u)

/-- Under decidable equality on `V`, `reciprocityCount D u` equals
`#(outNeighborFinset D u ∩ inNeighborFinset D u)`. -/
lemma reciprocityCount_def [DecidableEq V] (D : Digraph V) (u : V) :
    reciprocityCount D u = #(outNeighborFinset D u ∩ inNeighborFinset D u) := by
  rw [reciprocityCount]
  congr 1; ext w; simp

/-- `reciprocityCount D u` equals `(D.outNeighborSet u ∩ D.inNeighborSet u).ncard`. -/
theorem reciprocityCount_eq_ncard (D : Digraph V) (u : V) :
    reciprocityCount D u = (D.outNeighborSet u ∩ D.inNeighborSet u).ncard := by
  classical
  rw [reciprocityCount_def, ← Set.ncard_coe_finset, Finset.coe_inter, coe_outNeighborFinset,
    coe_inNeighborFinset]

/-- `reciprocityCount D u` equals `D.arcCountBetween (outNeighborFinset D u) {u}`
($e(N^+(u), \{u\})$). -/
theorem reciprocityCount_eq_arcCountBetween (D : Digraph V) (u : V) :
    reciprocityCount D u = D.arcCountBetween (outNeighborFinset D u) {u} := by
  rw [reciprocityCount_eq_ncard, D.arcCountBetween_eq_sum_inNeighbor, Finset.sum_singleton,
    coe_outNeighborFinset, Set.inter_comm]

/-- `reciprocityCount D u` also equals `D.arcCountBetween {u} (inNeighborFinset D u)`. -/
theorem reciprocityCount_eq_arcCountBetween_inNeighborFinset (D : Digraph V) (u : V) :
    reciprocityCount D u = D.arcCountBetween {u} (inNeighborFinset D u) := by
  rw [reciprocityCount_eq_ncard, D.arcCountBetween_eq_sum_outNeighbor, Finset.sum_singleton,
    coe_inNeighborFinset]

/-- `reciprocityCount D u` never exceeds `D.outDegree u`. -/
theorem reciprocityCount_le_outDegree (D : Digraph V) (u : V) :
    reciprocityCount D u ≤ D.outDegree u := by
  rw [reciprocityCount_eq_ncard]
  exact D.ncard_outNeighborSet_inter_inNeighborSet_le_outDegree u

/-- `reciprocityCount D u` never exceeds `D.inDegree u`. -/
theorem reciprocityCount_le_inDegree (D : Digraph V) (u : V) :
    reciprocityCount D u ≤ D.inDegree u := by
  rw [reciprocityCount_eq_ncard, D.inDegree_eq_ncard]
  exact Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)

@[simp] theorem reciprocityCount_reverse (D : Digraph V) (u : V) :
    reciprocityCount D.reverse u = reciprocityCount D u := by
  rw [reciprocityCount_eq_ncard, reciprocityCount_eq_ncard, outNeighborSet_reverse,
    inNeighborSet_reverse, Set.inter_comm]

@[simp] theorem reciprocityCount_bot (u : V) :
    reciprocityCount (⊥ : Digraph V) u = 0 := by
  simp [reciprocityCount_eq_ncard]

/-- The complement out-maximum `α(u) = max_{w ∈ V} e({w}, V \ N^+(u))` of a vertex `u` in a finite
digraph `D`, giving the maximum number of out-neighbors any vertex `w ∈ V` has outside `N^+(u)`. -/
noncomputable def complementOutMax (D : Digraph V) (u : V) : ℕ := by
  classical
  exact Finset.univ.sup fun w : V ↦ D.arcCountBetween {w} (Finset.univ \ outNeighborFinset D u)

/-- Under decidable equality on `V`, `complementOutMax D u` equals
`Finset.univ.sup (fun w ↦ D.arcCountBetween {w} (Finset.univ \ outNeighborFinset D u))`. -/
lemma complementOutMax_def [DecidableEq V] (D : Digraph V) (u : V) :
    complementOutMax D u =
      Finset.univ.sup fun w : V ↦ D.arcCountBetween {w} (Finset.univ \ outNeighborFinset D u) := by
  rw [complementOutMax]
  refine Finset.sup_congr rfl fun w _ ↦ ?_
  congr 1; ext x; simp

/-- Every vertex `w` sends at most `complementOutMax D u` arcs into
`Finset.univ \ outNeighborFinset D u`. -/
theorem arcCountBetween_compl_le_complementOutMax [DecidableEq V] (D : Digraph V) (u w : V) :
    D.arcCountBetween {w} (Finset.univ \ outNeighborFinset D u) ≤ complementOutMax D u := by
  rw [complementOutMax_def]
  exact Finset.le_sup (f := fun z ↦ D.arcCountBetween {z} (Finset.univ \ outNeighborFinset D u))
    (Finset.mem_univ w)

/-- `complementOutMax D u ≤ k` holds if and only if every vertex `w : V` sends at most `k` arcs
into `Finset.univ \ outNeighborFinset D u`. -/
@[grind =] theorem complementOutMax_le_iff [DecidableEq V] {D : Digraph V} {u : V} {k : ℕ} :
    complementOutMax D u ≤ k ↔
      ∀ w : V, D.arcCountBetween {w} (Finset.univ \ outNeighborFinset D u) ≤ k := by
  simp [complementOutMax_def]

/-- On a nonempty finite vertex type `V`, some vertex `w : V` attains `complementOutMax D u`. -/
theorem exists_arcCountBetween_compl_eq_complementOutMax [DecidableEq V] [Nonempty V]
    (D : Digraph V) (u : V) :
    ∃ w : V,
      D.arcCountBetween {w} (Finset.univ \ outNeighborFinset D u) = complementOutMax D u := by
  rw [complementOutMax_def]
  obtain ⟨w, -, hw⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun z : V ↦ D.arcCountBetween {z} (Finset.univ \ outNeighborFinset D u))
  exact ⟨w, hw.symm⟩

/-- `complementOutMax D u` never exceeds `D.maxOutDegree`. -/
theorem complementOutMax_le_maxOutDegree (D : Digraph V) (u : V) :
    complementOutMax D u ≤ D.maxOutDegree := by
  classical
  rw [complementOutMax_le_iff]
  intro w
  calc
    D.arcCountBetween {w} (Finset.univ \ outNeighborFinset D u)
        ≤ D.arcCountBetween {w} Finset.univ :=
      D.arcCountBetween_mono_right {w} (Finset.subset_univ _)
    _ = D.outDegree w := by rw [D.arcCountBetween_univ_right, Finset.sum_singleton]
    _ ≤ D.maxOutDegree := D.outDegree_le_maxOutDegree w

/-- `complementOutMax D u` never exceeds `#(Finset.univ \ outNeighborFinset D u)`. -/
theorem complementOutMax_le_card_compl [DecidableEq V] (D : Digraph V) (u : V) :
    complementOutMax D u ≤ #(Finset.univ \ outNeighborFinset D u) := by
  rw [complementOutMax_le_iff]
  intro w
  simpa using D.arcCountBetween_le_mul {w} (Finset.univ \ outNeighborFinset D u)

/-- `complementOutMax D u` never exceeds `Fintype.card V - D.outDegree u`. -/
theorem complementOutMax_le_card_sub_outDegree (D : Digraph V) (u : V) :
    complementOutMax D u ≤ Fintype.card V - D.outDegree u := by
  classical
  simpa [card_outNeighborFinset_compl] using complementOutMax_le_card_compl D u

/-- Splitting `complementOutMax D u` across `V_1(u) = outNeighborFinset D u` and
`V_2(u) = Finset.univ \ outNeighborFinset D u`: `α(u) = max {α_1(u), α_2(u)}`. -/
theorem complementOutMax_eq_max_parts [DecidableEq V] (D : Digraph V) (u : V) :
    complementOutMax D u =
      max
        ((outNeighborFinset D u).sup
          fun w ↦ D.arcCountBetween {w} (Finset.univ \ outNeighborFinset D u))
        ((Finset.univ \ outNeighborFinset D u).sup
          fun w ↦ D.arcCountBetween {w} (Finset.univ \ outNeighborFinset D u)) := by
  rw [complementOutMax_def]
  nth_rw 1 [← outNeighborFinset_union_compl D u]
  rw [Finset.sup_union]

@[simp] theorem complementOutMax_bot (u : V) :
    complementOutMax (⊥ : Digraph V) u = 0 := by
  classical simp [complementOutMax_def]

/-- The maximum degree `Δ(D) = max {Δ^+(D), Δ^-(D)}` of a finite digraph `D`. -/
noncomputable def maxTotalDegree (D : Digraph V) : ℕ := max D.maxOutDegree D.maxInDegree

/-- Definitional unfolding of `Digraph.TwoPathTuran.maxTotalDegree`. -/
lemma maxTotalDegree_def (D : Digraph V) :
    maxTotalDegree D = max D.maxOutDegree D.maxInDegree := rfl

/-- `D.maxOutDegree` is bounded above by `maxTotalDegree D`. -/
theorem maxOutDegree_le_maxTotalDegree (D : Digraph V) :
    D.maxOutDegree ≤ maxTotalDegree D := le_max_left _ _

/-- `D.maxInDegree` is bounded above by `maxTotalDegree D`. -/
theorem maxInDegree_le_maxTotalDegree (D : Digraph V) :
    D.maxInDegree ≤ maxTotalDegree D := le_max_right _ _

/-- Every vertex outdegree is bounded above by `maxTotalDegree D`. -/
theorem outDegree_le_maxTotalDegree (D : Digraph V) (v : V) :
    D.outDegree v ≤ maxTotalDegree D :=
  (D.outDegree_le_maxOutDegree v).trans (maxOutDegree_le_maxTotalDegree D)

/-- Every vertex indegree is bounded above by `maxTotalDegree D`. -/
theorem inDegree_le_maxTotalDegree (D : Digraph V) (v : V) :
    D.inDegree v ≤ maxTotalDegree D :=
  (D.inDegree_le_maxInDegree v).trans (maxInDegree_le_maxTotalDegree D)

/-- Every vertex reciprocity count `reciprocityCount D v` is at most `maxTotalDegree D`. -/
theorem reciprocityCount_le_maxTotalDegree (D : Digraph V) (v : V) :
    reciprocityCount D v ≤ maxTotalDegree D :=
  (reciprocityCount_le_outDegree D v).trans (outDegree_le_maxTotalDegree D v)

/-- `complementOutMax D v` is at most `maxTotalDegree D`. -/
theorem complementOutMax_le_maxTotalDegree (D : Digraph V) (v : V) :
    complementOutMax D v ≤ maxTotalDegree D :=
  (complementOutMax_le_maxOutDegree D v).trans (maxOutDegree_le_maxTotalDegree D)

/-- When `D.maxInDegree ≤ D.maxOutDegree`, `maxTotalDegree D` equals `D.maxOutDegree`. -/
theorem maxTotalDegree_eq_maxOutDegree_of_ge {D : Digraph V}
    (h : D.maxInDegree ≤ D.maxOutDegree) :
    maxTotalDegree D = D.maxOutDegree := max_eq_left h

/-- Reversing all arcs preserves `maxTotalDegree`. -/
@[simp, grind =] theorem maxTotalDegree_reverse (D : Digraph V) :
    maxTotalDegree D.reverse = maxTotalDegree D := by
  rw [maxTotalDegree_def, maxTotalDegree_def, maxOutDegree_reverse, maxInDegree_reverse, max_comm]

@[simp] theorem maxTotalDegree_bot : maxTotalDegree (⊥ : Digraph V) = 0 := by
  simp [maxTotalDegree_def]

/-- In a finite loopless digraph `D`, `maxTotalDegree D ≤ Fintype.card V - 1`. -/
theorem maxTotalDegree_le_card_sub_one_of_isLoopless {D : Digraph V} (hD : D.IsLoopless) :
    maxTotalDegree D ≤ Fintype.card V - 1 := by
  rw [maxTotalDegree_def, max_le_iff]
  exact ⟨maxOutDegree_le_iff.mpr (outDegree_le_card_sub_one_of_isLoopless hD),
    maxInDegree_le_iff.mpr (inDegree_le_card_sub_one_of_isLoopless hD)⟩

/-- On a finite nonempty vertex type, when `D.maxInDegree ≤ D.maxOutDegree`, there exists a vertex
`v` attaining `D.outDegree v = maxTotalDegree D` that simultaneously minimizes
`reciprocityCount D` among all vertices of outdegree `maxTotalDegree D`. -/
theorem exists_outDegree_eq_maxTotalDegree_and_reciprocityCount_le [Nonempty V] {D : Digraph V}
    (h : D.maxInDegree ≤ D.maxOutDegree) :
    ∃ v : V, D.outDegree v = maxTotalDegree D ∧
      ∀ u : V, D.outDegree u = maxTotalDegree D →
        reciprocityCount D v ≤ reciprocityCount D u := by
  classical
  have hmax := maxTotalDegree_eq_maxOutDegree_of_ge h
  obtain ⟨v₀, hv₀⟩ := D.exists_outDegree_eq_maxOutDegree
  let M : Finset V := Finset.univ.filter fun u : V ↦ D.outDegree u = maxTotalDegree D
  have hMne : M.Nonempty :=
    ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀.trans hmax.symm⟩⟩
  obtain ⟨v, hvM, hvmin⟩ := M.exists_min_image (reciprocityCount D) hMne
  exact ⟨v, (Finset.mem_filter.mp hvM).2,
    fun u hu ↦ hvmin u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)⟩

end LocalInvariants

/-! ### Section 3: Cut-Counting Identities and Foundational $P_{t+1, 2}$-Free Lemmas -/

section CutCountingHelpers

variable {V : Type*}

/-- `D.arcCountBetween {u} S` equals `(D.outNeighborSet u ∩ (S : Set V)).ncard`. -/
theorem arcCountBetween_singleton_left_eq_ncard (D : Digraph V) (u : V) (S : Finset V) :
    D.arcCountBetween {u} S = (D.outNeighborSet u ∩ (S : Set V)).ncard := by
  rw [D.arcCountBetween_eq_sum_outNeighbor, Finset.sum_singleton]

/-- `D.arcCountBetween S {v}` equals `(D.inNeighborSet v ∩ (S : Set V)).ncard`. -/
theorem arcCountBetween_singleton_right_eq_ncard (D : Digraph V) (S : Finset V) (v : V) :
    D.arcCountBetween S {v} = (D.inNeighborSet v ∩ (S : Set V)).ncard := by
  rw [D.arcCountBetween_eq_sum_inNeighbor, Finset.sum_singleton]

/-- On a decidable adjacency relation, `D.arcCountBetween {u} S` equals
`#(S.filter (fun w ↦ D.Adj u w))`. -/
theorem arcCountBetween_singleton_left_eq_filter (D : Digraph V) [DecidableRel D.Adj] (u : V)
    (S : Finset V) :
    D.arcCountBetween {u} S = #(S.filter fun w ↦ D.Adj u w) := by
  rw [arcCountBetween_singleton_left_eq_ncard, ← Set.ncard_coe_finset]
  congr 1; ext w; simp [and_comm]

/-- On a decidable adjacency relation, `D.arcCountBetween S {v}` equals
`#(S.filter (fun u ↦ D.Adj u v))`. -/
theorem arcCountBetween_singleton_right_eq_filter (D : Digraph V) [DecidableRel D.Adj]
    (S : Finset V) (v : V) :
    D.arcCountBetween S {v} = #(S.filter fun u ↦ D.Adj u v) := by
  rw [arcCountBetween_singleton_right_eq_ncard, ← Set.ncard_coe_finset]
  congr 1; ext u; simp [and_comm]

/-- On a finite vertex type with decidable equality, `D.arcCountBetween {u} S` equals
`#(S ∩ outNeighborFinset D u)`. -/
theorem arcCountBetween_singleton_left_eq_card_inter [Fintype V] [DecidableEq V] (D : Digraph V)
    (u : V) (S : Finset V) :
    D.arcCountBetween {u} S = #(S ∩ outNeighborFinset D u) := by
  rw [arcCountBetween_singleton_left_eq_ncard, ← Set.ncard_coe_finset, Finset.coe_inter,
    coe_outNeighborFinset, Set.inter_comm]

/-- On a finite vertex type with decidable equality, `D.arcCountBetween S {v}` equals
`#(S ∩ inNeighborFinset D v)`. -/
theorem arcCountBetween_singleton_right_eq_card_inter [Fintype V] [DecidableEq V] (D : Digraph V)
    (S : Finset V) (v : V) :
    D.arcCountBetween S {v} = #(S ∩ inNeighborFinset D v) := by
  rw [arcCountBetween_singleton_right_eq_ncard, ← Set.ncard_coe_finset, Finset.coe_inter,
    coe_inNeighborFinset, Set.inter_comm]

/-- At most one directed arc joins `{u}` to `{v}`. -/
theorem arcCountBetween_singleton_singleton_le_one (D : Digraph V) (u v : V) :
    D.arcCountBetween {u} {v} ≤ 1 := by
  simpa using D.arcCountBetween_le_mul {u} {v}

/-- `D.arcCountBetween A B` decomposes as `∑ u ∈ A, D.arcCountBetween {u} B`. -/
theorem arcCountBetween_eq_sum_singleton_left (D : Digraph V) (A B : Finset V) :
    D.arcCountBetween A B = ∑ u ∈ A, D.arcCountBetween {u} B := by
  rw [D.arcCountBetween_eq_sum_outNeighbor]
  exact Finset.sum_congr rfl fun u _ ↦ (arcCountBetween_singleton_left_eq_ncard D u B).symm

/-- `D.arcCountBetween A B` decomposes as `∑ v ∈ B, D.arcCountBetween A {v}`. -/
theorem arcCountBetween_eq_sum_singleton_right (D : Digraph V) (A B : Finset V) :
    D.arcCountBetween A B = ∑ v ∈ B, D.arcCountBetween A {v} := by
  rw [D.arcCountBetween_eq_sum_inNeighbor]
  exact Finset.sum_congr rfl fun v _ ↦ (arcCountBetween_singleton_right_eq_ncard D A v).symm

/-- Set-difference splitting in the left argument of `Digraph.arcCountBetween`. -/
theorem arcCountBetween_sdiff_add_left [DecidableEq V] (D : Digraph V) {A₁ A₂ : Finset V}
    (h : A₂ ⊆ A₁) (B : Finset V) :
    D.arcCountBetween (A₁ \ A₂) B + D.arcCountBetween A₂ B = D.arcCountBetween A₁ B := by
  rw [← D.arcCountBetween_union_left disjoint_sdiff_self_left B, Finset.sdiff_union_of_subset h]

/-- Set-difference splitting in the right argument of `Digraph.arcCountBetween`. -/
theorem arcCountBetween_sdiff_add_right [DecidableEq V] (D : Digraph V) (A : Finset V)
    {B₁ B₂ : Finset V} (h : B₂ ⊆ B₁) :
    D.arcCountBetween A (B₁ \ B₂) + D.arcCountBetween A B₂ = D.arcCountBetween A B₁ := by
  rw [← D.arcCountBetween_union_right A disjoint_sdiff_self_left, Finset.sdiff_union_of_subset h]

/-- Pointwise out-cut bound implies `D.arcCountBetween A B ≤ #A * k`. -/
theorem arcCountBetween_le_card_mul_of_forall_le (D : Digraph V) {A B : Finset V} {k : ℕ}
    (h : ∀ u ∈ A, D.arcCountBetween {u} B ≤ k) :
    D.arcCountBetween A B ≤ #A * k := by
  rw [arcCountBetween_eq_sum_singleton_left]
  exact (Finset.sum_le_sum h).trans_eq (by simp)

/-- Pointwise in-cut bound implies `D.arcCountBetween A B ≤ #B * k`. -/
theorem arcCountBetween_le_card_mul_of_forall_right_le (D : Digraph V) {A B : Finset V} {k : ℕ}
    (h : ∀ v ∈ B, D.arcCountBetween A {v} ≤ k) :
    D.arcCountBetween A B ≤ #B * k := by
  rw [arcCountBetween_eq_sum_singleton_right]
  exact (Finset.sum_le_sum h).trans_eq (by simp)

section FiniteCutHelpers

variable [Fintype V]

/-- Outgoing arcs from `{u}` to `Finset.univ` equal `D.outDegree u`. -/
@[simp] theorem arcCountBetween_singleton_univ (D : Digraph V) (u : V) :
    D.arcCountBetween {u} Finset.univ = D.outDegree u := by
  rw [D.arcCountBetween_univ_right, Finset.sum_singleton]

/-- Incoming arcs from `Finset.univ` to `{u}` equal `D.inDegree u`. -/
@[simp] theorem arcCountBetween_univ_singleton (D : Digraph V) (u : V) :
    D.arcCountBetween Finset.univ {u} = D.inDegree u := by
  rw [D.arcCountBetween_univ_left, Finset.sum_singleton]

/-- Total arcs from `Finset.univ` to `Finset.univ` equal `D.arcCount`. -/
@[simp] theorem arcCountBetween_univ_univ (D : Digraph V) :
    D.arcCountBetween Finset.univ Finset.univ = D.arcCount := by
  rw [D.arcCountBetween_univ_right, D.sum_outDegree_eq_arcCount]

/-- Partitioning `Finset.univ` into disjoint `A` and `B` splits `D.arcCount` by tail sets. -/
theorem arcCount_eq_add_of_partition [DecidableEq V] (D : Digraph V) {A B : Finset V}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ) :
    D.arcCount = D.arcCountBetween A Finset.univ + D.arcCountBetween B Finset.univ := by
  rw [← arcCountBetween_univ_univ D]
  nth_rw 1 [← huniv]
  exact D.arcCountBetween_union_left hdisj Finset.univ

/-- Partitioning `Finset.univ` into disjoint `A` and `B` splits `D.arcCount` by head sets. -/
theorem arcCount_eq_add_of_partition_right [DecidableEq V] (D : Digraph V) {A B : Finset V}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ) :
    D.arcCount = D.arcCountBetween Finset.univ A + D.arcCountBetween Finset.univ B := by
  rw [← arcCountBetween_univ_univ D]
  nth_rw 2 [← huniv]
  exact D.arcCountBetween_union_right Finset.univ hdisj

/-- Decomposing `D.arcCount` across `V_1(v) = outNeighborFinset D v` and
`V_2(v) = Finset.univ \ outNeighborFinset D v`. -/
theorem arcCount_eq_arcCountBetween_outNeighborFinset_add_compl [DecidableEq V] (D : Digraph V)
    (v : V) :
    D.arcCount =
      D.arcCountBetween (outNeighborFinset D v) Finset.univ +
        D.arcCountBetween (Finset.univ \ outNeighborFinset D v) Finset.univ :=
  arcCount_eq_add_of_partition D (disjoint_outNeighborFinset_compl D v)
    (outNeighborFinset_union_compl D v)

/-- Decomposing `D.outDegree u` across `outNeighborFinset D v` and its complement. -/
theorem outDegree_eq_arcCountBetween_outNeighborFinset_add_compl [DecidableEq V] (D : Digraph V)
    (u v : V) :
    D.outDegree u =
      D.arcCountBetween {u} (outNeighborFinset D v) +
        D.arcCountBetween {u} (Finset.univ \ outNeighborFinset D v) := by
  conv_lhs =>
    rw [← arcCountBetween_singleton_univ D u, ← outNeighborFinset_union_compl D v,
      D.arcCountBetween_union_right {u} (disjoint_outNeighborFinset_compl D v)]

/-- `D.arcCountBetween A Finset.univ` is at most `#A * D.maxOutDegree`. -/
theorem arcCountBetween_univ_right_le_card_mul_maxOutDegree (D : Digraph V) (A : Finset V) :
    D.arcCountBetween A Finset.univ ≤ #A * D.maxOutDegree := by
  rw [D.arcCountBetween_univ_right]
  exact (Finset.sum_le_sum fun u _ ↦ D.outDegree_le_maxOutDegree u).trans_eq (by simp)

/-- `D.arcCountBetween A Finset.univ` is at most `#A * maxTotalDegree D`. -/
theorem arcCountBetween_univ_right_le_card_mul_maxTotalDegree (D : Digraph V) (A : Finset V) :
    D.arcCountBetween A Finset.univ ≤ #A * maxTotalDegree D :=
  (arcCountBetween_univ_right_le_card_mul_maxOutDegree D A).trans
    (Nat.mul_le_mul_left #A (maxOutDegree_le_maxTotalDegree D))

/-- `D.arcCountBetween Finset.univ B` is at most `#B * D.maxInDegree`. -/
theorem arcCountBetween_univ_left_le_card_mul_maxInDegree (D : Digraph V) (B : Finset V) :
    D.arcCountBetween Finset.univ B ≤ #B * D.maxInDegree := by
  rw [D.arcCountBetween_univ_left]
  exact (Finset.sum_le_sum fun v _ ↦ D.inDegree_le_maxInDegree v).trans_eq (by simp)

/-- `D.arcCountBetween Finset.univ B` is at most `#B * maxTotalDegree D`. -/
theorem arcCountBetween_univ_left_le_card_mul_maxTotalDegree (D : Digraph V) (B : Finset V) :
    D.arcCountBetween Finset.univ B ≤ #B * maxTotalDegree D :=
  (arcCountBetween_univ_left_le_card_mul_maxInDegree D B).trans
    (Nat.mul_le_mul_left #B (maxInDegree_le_maxTotalDegree D))

end FiniteCutHelpers

end CutCountingHelpers

section SectionTwoLemmas

variable {V : Type*} [Fintype V]

/-- In a finite loopless `multiTwoPath (t + 1)`-free digraph `D`, for any vertex `u ∉ S` and
subset `W ⊆ outNeighborFinset D u`, the number of directed arcs from `W` to `S` is at most
`t * #S`. -/
theorem arcCountBetween_le_mul_of_not_mem {D : Digraph V} (hD : D.IsLoopless) {t : ℕ}
    (hfree : (multiTwoPath (t + 1)).IsFree D) {u : V} {S W : Finset V}
    (hu : u ∉ S) (hW : W ⊆ outNeighborFinset D u) :
    D.arcCountBetween W S ≤ t * #S := by
  refine D.arcCountBetween_le_mul_of_isFree_multiTwoPath hD hfree hu ?_
  rw [← coe_outNeighborFinset]
  exact Finset.coe_subset.mpr hW

/-- Specialization of `arcCountBetween_le_mul_of_not_mem` to `W = outNeighborFinset D u`: if
`u ∉ S` in a finite loopless `multiTwoPath (t + 1)`-free digraph `D`, then
`D.arcCountBetween (outNeighborFinset D u) S ≤ t * #S`. -/
theorem arcCountBetween_outNeighborFinset_le_mul_of_not_mem {D : Digraph V} (hD : D.IsLoopless)
    {t : ℕ} (hfree : (multiTwoPath (t + 1)).IsFree D) {u : V} {S : Finset V} (hu : u ∉ S) :
    D.arcCountBetween (outNeighborFinset D u) S ≤ t * #S :=
  arcCountBetween_le_mul_of_not_mem hD hfree hu Subset.rfl

/-- Internal arc bound on `outNeighborFinset D u`: in a finite loopless
`multiTwoPath (t + 1)`-free digraph `D`, `e(N^+(u), N^+(u)) ≤ t * d^+(u)`. -/
theorem arcCountBetween_outNeighborFinset_self_le {D : Digraph V} (hD : D.IsLoopless) {t : ℕ}
    (hfree : (multiTwoPath (t + 1)).IsFree D) (u : V) :
    D.arcCountBetween (outNeighborFinset D u) (outNeighborFinset D u) ≤ t * D.outDegree u := by
  simpa only [card_outNeighborFinset] using
    arcCountBetween_outNeighborFinset_le_mul_of_not_mem hD hfree
      (notMem_outNeighborFinset_of_isLoopless hD u)

/-- Total outgoing arc bound from `outNeighborFinset D v`: in a finite loopless
`multiTwoPath (t + 1)`-free digraph `D`,
`e(N^+(v), V) ≤ t * (|V| - 1) + τ(v)`. -/
theorem arcCountBetween_outNeighborFinset_univ_le {D : Digraph V} (hD : D.IsLoopless) {t : ℕ}
    (hfree : (multiTwoPath (t + 1)).IsFree D) (v : V) :
    D.arcCountBetween (outNeighborFinset D v) Finset.univ ≤
      t * (Fintype.card V - 1) + reciprocityCount D v := by
  classical
  have hsplit := arcCountBetween_sdiff_add_right D (outNeighborFinset D v)
    (Finset.subset_univ ({v} : Finset V))
  rw [← hsplit, ← reciprocityCount_eq_arcCountBetween D v]
  have hv_notMem : v ∉ Finset.univ \ ({v} : Finset V) := by simp
  have hle := arcCountBetween_outNeighborFinset_le_mul_of_not_mem hD hfree hv_notMem
  have hcard : #(Finset.univ \ ({v} : Finset V)) = Fintype.card V - 1 := by
    rw [← Finset.compl_eq_univ_sdiff, Finset.card_compl, Finset.card_singleton]
  rw [hcard] at hle
  exact Nat.add_le_add_right hle _

/-- In a finite loopless `multiTwoPath (t + 1)`-free digraph `D`, any vertex `u ≠ v` sends at most
`D.outDegree v - reciprocityCount D v + t` arcs into `outNeighborFinset D v`. -/
theorem arcCountBetween_outNeighborFinset_le_of_ne {D : Digraph V} (hD : D.IsLoopless) {t : ℕ}
    (hfree : (multiTwoPath (t + 1)).IsFree D) {u v : V} (hne : u ≠ v) :
    D.arcCountBetween {u} (outNeighborFinset D v) ≤
      D.outDegree v - reciprocityCount D v + t := by
  rw [arcCountBetween_singleton_left_eq_ncard, coe_outNeighborFinset, reciprocityCount_eq_ncard]
  exact D.ncard_inter_outNeighborSet_le_of_isFree_multiTwoPath hD hfree hne

/-- In a finite loopless `multiTwoPath (t + 1)`-free digraph `D`, every vertex
`u ∈ (Finset.univ \ outNeighborFinset D v) \ {v}` ($V_2(v) \setminus \{v\}$) has at most
`D.outDegree v - reciprocityCount D v + t` out-neighbors in `outNeighborFinset D v` ($V_1(v)$). -/
theorem arcCountBetween_outNeighborFinset_le_of_mem_compl [DecidableEq V] {D : Digraph V}
    (hD : D.IsLoopless) {t : ℕ} (hfree : (multiTwoPath (t + 1)).IsFree D) {u v : V}
    (hu : u ∈ (Finset.univ \ outNeighborFinset D v) \ {v}) :
    D.arcCountBetween {u} (outNeighborFinset D v) ≤
      D.outDegree v - reciprocityCount D v + t :=
  arcCountBetween_outNeighborFinset_le_of_ne hD hfree
    (Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hu).2)

end SectionTwoLemmas

end Papers.arxiv_2406_16101
