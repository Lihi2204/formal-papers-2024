module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Matthias Beck, Mitsuki Hanada, Max Hlavacek,
John Lentfer, Andrés R. Vindas-Meléndez, and Katie Waddle, "Polyhedral geometry of refined
q,t-Catalan numbers", arXiv:2407.21226 (v1), https://arxiv.org/abs/2407.21226 (Journal of
Combinatorics 17 (2026), no. 2, 179-221). Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2407.21226/README.md.
-/

public import PaperLib.Combinatorics.QtCatalan.KDyckPath
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Set.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# East-Run Parameterization and 12-Branch Bounce Formula for `(k, k + m, k + m, k + m)`-Dyck Paths

This module formalizes the polyhedral east-run parameterization, area formula, and 12-branch
piecewise bounce formula for four-part hook-shifted $\vec{k}$-Dyck paths with step vector
$\vec{k} = (k, k + m, k + m, k + m)$ (`k, m : ℕ`), proved under standard Lean axioms:

* **Polyhedral cone domain and east-run bijection**: `hookFourValidSet` cuts out the admissible
  cone in $\mathbb{Z}^5$ with coordinates $(k, m, a, b, c) = (p_0, p_1, p_2, p_3, p_4)$
  satisfying $0 \le k$, $0 \le m$, $0 \le a \le k$, $0 \le b \le 2k + m - a$, and
  $0 \le c \le 3k + 2m - a - b$. Identifying the red ranks $(0, r_1, r_2, r_3)$ via
  $r_1 = k - a$, $r_2 = 2k + m - a - b$, and $r_3 = 3k + 2m - a - b - c$ matches $(a, b, c)$
  directly with the first three east runs `(D.eastRun 0, D.eastRun 1, D.eastRun 2)`, yielding the
  explicit equivalences `kDyckPathHookFourEquiv` and `hookFourValidSetEquiv` together with the
  linear area identity `kDyckPath_area_hookFour_eq`.
* **Piecewise 12-branch bounce formula**: `bounceHookFour` encodes the 12-case integer ceiling
  formula for Xin and Zhang's rank-tableau bounce statistic across Parts 1–5.
  `kDyckPath_hookFour_rankTableauTop_two_eq` determines column `2` of the rank tableau,
  `kDyckPath_bounce_hookFour_eq` proves `(D.bounce : ℤ) =
  bounceHookFour k m (D.eastRun 0) (D.eastRun 1) (D.eastRun 2)` for every
  `(k, k + m, k + m, k + m)`-Dyck path `D`, and `bounceHookFour_part1_case1` through
  `bounceHookFour_part5_case2` provide direct per-cone evaluations on `hookFourValidSet`.

## Main declarations

* `Papers.«arxiv-2407.21226».hookFourValidSet`,
  `Papers.«arxiv-2407.21226».mem_hookFourValidSet_iff`,
  `Papers.«arxiv-2407.21226».mem_hookFourValidSet_of_kDyckPath`: admissible integer cone in
  `Fin 5 → ℤ` for `(k, k + m, k + m, k + m)`-Dyck paths.
* `Papers.«arxiv-2407.21226».kDyckPathHookFourEquiv`,
  `Papers.«arxiv-2407.21226».hookFourValidSetEquiv`: explicit bijections between
  `KDyckPath ![k, k + m, k + m, k + m]` and bounded east-run triples `(a, b, c)` (for fixed
  `k, m : ℕ` and bundled over all `k, m : ℕ`).
* `Papers.«arxiv-2407.21226».kDyckPath_hookFour_redRank_one`,
  `Papers.«arxiv-2407.21226».kDyckPath_hookFour_redRank_two`,
  `Papers.«arxiv-2407.21226».kDyckPath_hookFour_redRank_three`,
  `Papers.«arxiv-2407.21226».kDyckPath_area_hookFour_eq`: red-rank and area formulas in terms of
  `(k, m, a, b, c)`.
* `Papers.«arxiv-2407.21226».bounceHookFour`,
  `Papers.«arxiv-2407.21226».kDyckPath_hookFour_rankTableauTop_two_eq`,
  `Papers.«arxiv-2407.21226».kDyckPath_bounce_hookFour_eq`,
  `Papers.«arxiv-2407.21226».bounceHookFour_nonneg`: 12-branch piecewise bounce function and exact
  agreement with `KDyckPath.bounce`.
* `Papers.«arxiv-2407.21226».bounceHookFour_part1_case1` through
  `Papers.«arxiv-2407.21226».bounceHookFour_part5_case2`: per-branch evaluation lemmas across
  Parts 1–5.

## Source correspondence

Corresponds to Section 5 (`\label{sec:kaaa}`, `arXiv:2407.21226v1`, lines 1728–1946 of
`paper_v1.tex`):

* Red-rank and east-run parameterization, area formula, and inequalities
  `\label{ineq: km all satisfy 1}`–`\label{ineq: km all satisfy 4}` — `hookFourValidSet`,
  `kDyckPathHookFourEquiv`, `hookFourValidSetEquiv`, `kDyckPath_hookFour_redRank_one`,
  `kDyckPath_hookFour_redRank_two`, `kDyckPath_hookFour_redRank_three`,
  `kDyckPath_area_hookFour_eq`.
* Piecewise 12-branch bounce formula across `\label{ineq: part 1}`–`\label{ineq: part 5}`,
  `\label{ineq: km p1 c1}`–`\label{ineq: km p1 c3}`,
  `\label{ineq: part 3 case 1}`–`\label{ineq: part 3 case 3}`,
  `\label{ineq: part 4 case 1}`–`\label{ineq: part 4 case 3}`, and
  `\label{ineq: km p5 c1}`–`\label{ineq: km p5 c2}` — `bounceHookFour`,
  `kDyckPath_bounce_hookFour_eq`, and `bounceHookFour_part1_case1`–`bounceHookFour_part5_case2`.
-/

public section

namespace Papers.arxiv_2407_21226

open Combinatorics

/-! ### 1. Admissible `(k, m, a, b, c)` cone, east-run bijection, red ranks, and area -/

section Parameterization

/-- Admissible integer cone in `ℤ^5` parameterizing `(k, k + m, k + m, k + m)`-Dyck paths in
coordinates `(k, m, a, b, c) = (p 0, p 1, p 2, p 3, p 4)`, cut out by `0 ≤ k`, `0 ≤ m`,
`0 ≤ a ≤ k`, `0 ≤ b ≤ 2k + m - a`, and `0 ≤ c ≤ 3k + 2m - a - b`. -/
def hookFourValidSet : Set (Fin 5 → ℤ) :=
  {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ p 0 ∧ 0 ≤ p 3 ∧ p 3 ≤ 2 * p 0 + p 1 - p 2 ∧
    0 ≤ p 4 ∧ p 4 ≤ 3 * p 0 + 2 * p 1 - p 2 - p 3}

/-- Definitional unfolding of `hookFourValidSet`. -/
theorem hookFourValidSet_def :
    hookFourValidSet =
      {p : Fin 5 → ℤ | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ p 0 ∧ 0 ≤ p 3 ∧
        p 3 ≤ 2 * p 0 + p 1 - p 2 ∧ 0 ≤ p 4 ∧ p 4 ≤ 3 * p 0 + 2 * p 1 - p 2 - p 3} := by rfl

@[simp, grind =]
theorem mem_hookFourValidSet_iff {p : Fin 5 → ℤ} :
    p ∈ hookFourValidSet ↔
      0 ≤ p 0 ∧ 0 ≤ p 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ p 0 ∧ 0 ≤ p 3 ∧ p 3 ≤ 2 * p 0 + p 1 - p 2 ∧
        0 ≤ p 4 ∧ p 4 ≤ 3 * p 0 + 2 * p 1 - p 2 - p 3 := Iff.rfl

private lemma filter_lt_fin4_zero : Finset.univ.filter (· < (0 : Fin 4)) = ∅ := by
  ext x; fin_cases x <;> decide

private lemma filter_lt_fin4_one : Finset.univ.filter (· < (1 : Fin 4)) = {0} := by
  ext x; fin_cases x <;> decide

private lemma filter_lt_fin4_two : Finset.univ.filter (· < (2 : Fin 4)) = {0, 1} := by
  ext x; fin_cases x <;> decide

private lemma filter_lt_fin4_three : Finset.univ.filter (· < (3 : Fin 4)) = {0, 1, 2} := by
  ext x; fin_cases x <;> decide

private lemma sum_filter_lt_fin4_two {M : Type*} [AddCommMonoid M] (f : Fin 4 → M) :
    (∑ u ∈ Finset.univ.filter (· < (2 : Fin 4)), f u) = f 0 + f 1 := by
  rw [filter_lt_fin4_two, Finset.sum_pair (by decide)]

private lemma sum_filter_lt_fin4_three {M : Type*} [AddCommMonoid M] (f : Fin 4 → M) :
    (∑ u ∈ Finset.univ.filter (· < (3 : Fin 4)), f u) = f 0 + f 1 + f 2 := by
  rw [filter_lt_fin4_three, Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc]

private lemma startX_hookFour_one {k m : ℕ} (D : KDyckPath ![k, k + m, k + m, k + m]) :
    D.startX 1 = D.eastRun 0 := by
  rw [D.startX_def, filter_lt_fin4_one, Finset.sum_singleton]

private lemma startX_hookFour_two {k m : ℕ} (D : KDyckPath ![k, k + m, k + m, k + m]) :
    D.startX 2 = D.eastRun 0 + D.eastRun 1 := by
  rw [D.startX_def, sum_filter_lt_fin4_two]

private lemma startX_hookFour_three {k m : ℕ} (D : KDyckPath ![k, k + m, k + m, k + m]) :
    D.startX 3 = D.eastRun 0 + D.eastRun 1 + D.eastRun 2 := by
  rw [D.startX_def, sum_filter_lt_fin4_three]

private lemma startY_hookFour_one (k m : ℕ) :
    KDyckPath.startY ![k, k + m, k + m, k + m] 1 = k := by
  rw [KDyckPath.startY_def, filter_lt_fin4_one, Finset.sum_singleton]; rfl

private lemma startY_hookFour_two (k m : ℕ) :
    KDyckPath.startY ![k, k + m, k + m, k + m] 2 = 2 * k + m := by
  rw [KDyckPath.startY_def, sum_filter_lt_fin4_two]
  change k + (k + m) = 2 * k + m
  omega

private lemma startY_hookFour_three (k m : ℕ) :
    KDyckPath.startY ![k, k + m, k + m, k + m] 3 = 3 * k + 2 * m := by
  rw [KDyckPath.startY_def, sum_filter_lt_fin4_three]
  change k + (k + m) + (k + m) = 3 * k + 2 * m
  omega

/-- For any `(k, k + m, k + m, k + m)`-Dyck path `D`, the initial east run satisfies
`D.eastRun 0 ≤ k`. -/
theorem kDyckPath_hookFour_eastRun_zero_le (k m : ℕ)
    (D : KDyckPath ![k, k + m, k + m, k + m]) :
    D.eastRun 0 ≤ k := by
  have h := D.startX_le_startY 1
  rwa [startX_hookFour_one, startY_hookFour_one] at h

/-- For any `(k, k + m, k + m, k + m)`-Dyck path `D`, the second east run satisfies
`D.eastRun 1 ≤ 2 * k + m - D.eastRun 0`. -/
theorem kDyckPath_hookFour_eastRun_one_le (k m : ℕ)
    (D : KDyckPath ![k, k + m, k + m, k + m]) :
    D.eastRun 1 ≤ 2 * k + m - D.eastRun 0 := by
  have h := D.startX_le_startY 2
  rw [startX_hookFour_two, startY_hookFour_two] at h
  omega

/-- For any `(k, k + m, k + m, k + m)`-Dyck path `D`, the third east run satisfies
`D.eastRun 2 ≤ 3 * k + 2 * m - D.eastRun 0 - D.eastRun 1`. -/
theorem kDyckPath_hookFour_eastRun_two_le (k m : ℕ)
    (D : KDyckPath ![k, k + m, k + m, k + m]) :
    D.eastRun 2 ≤ 3 * k + 2 * m - D.eastRun 0 - D.eastRun 1 := by
  have h := D.startX_le_startY 3
  rw [startX_hookFour_three, startY_hookFour_three] at h
  omega

/-- The final east run `D.eastRun 3` of a `(k, k + m, k + m, k + m)`-Dyck path is uniquely
determined as `4 * k + 3 * m - D.eastRun 0 - D.eastRun 1 - D.eastRun 2`. -/
theorem kDyckPath_hookFour_eastRun_three (k m : ℕ)
    (D : KDyckPath ![k, k + m, k + m, k + m]) :
    D.eastRun 3 = 4 * k + 3 * m - D.eastRun 0 - D.eastRun 1 - D.eastRun 2 := by
  have hsum := D.sum_eastRun
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at hsum
  change D.eastRun 0 + D.eastRun 1 + D.eastRun 2 + D.eastRun 3 =
    k + (k + m) + (k + m) + (k + m) at hsum
  omega

/-- Red rank `r_1 = k - a` at north step `1` of a `(k, k + m, k + m, k + m)`-Dyck path. -/
@[simp, grind =]
theorem kDyckPath_hookFour_redRank_one (k m : ℕ)
    (D : KDyckPath ![k, k + m, k + m, k + m]) :
    D.redRank 1 = k - D.eastRun 0 := by
  rw [D.redRank_def, startY_hookFour_one, startX_hookFour_one]

/-- Red rank `r_2 = 2 * k + m - a - b` at north step `2` of a `(k, k + m, k + m, k + m)`-Dyck
path. -/
@[simp, grind =]
theorem kDyckPath_hookFour_redRank_two (k m : ℕ)
    (D : KDyckPath ![k, k + m, k + m, k + m]) :
    D.redRank 2 = 2 * k + m - D.eastRun 0 - D.eastRun 1 := by
  rw [D.redRank_def, startY_hookFour_two, startX_hookFour_two]
  omega

/-- Red rank `r_3 = 3 * k + 2 * m - a - b - c` at north step `3` of a
`(k, k + m, k + m, k + m)`-Dyck path. -/
@[simp, grind =]
theorem kDyckPath_hookFour_redRank_three (k m : ℕ)
    (D : KDyckPath ![k, k + m, k + m, k + m]) :
    D.redRank 3 = 3 * k + 2 * m - D.eastRun 0 - D.eastRun 1 - D.eastRun 2 := by
  rw [D.redRank_def, startY_hookFour_three, startX_hookFour_three]
  omega

/-- Area formula `area(D) = 6k + 3m - 3a - 2b - c` in `ℤ` for a
`(k, k + m, k + m, k + m)`-Dyck path `D` with first three east runs `(a, b, c)`. -/
theorem kDyckPath_area_hookFour_eq (k m : ℕ)
    (D : KDyckPath ![k, k + m, k + m, k + m]) :
    (D.area : ℤ) =
      6 * (k : ℤ) + 3 * (m : ℤ) - 3 * (D.eastRun 0 : ℤ) - 2 * (D.eastRun 1 : ℤ) -
        (D.eastRun 2 : ℤ) := by
  have ha := kDyckPath_hookFour_eastRun_zero_le k m D
  have hb := kDyckPath_hookFour_eastRun_one_le k m D
  have hc := kDyckPath_hookFour_eastRun_two_le k m D
  have hr0 : D.redRank 0 = 0 := D.redRank_zero (by decide)
  rw [D.area_def, Fin.sum_univ_four, hr0, kDyckPath_hookFour_redRank_one,
    kDyckPath_hookFour_redRank_two, kDyckPath_hookFour_redRank_three]
  omega

/-- Every `(k, k + m, k + m, k + m)`-Dyck path maps into `hookFourValidSet` via
`![k, m, D.eastRun 0, D.eastRun 1, D.eastRun 2]`. -/
theorem mem_hookFourValidSet_of_kDyckPath (k m : ℕ)
    (D : KDyckPath ![k, k + m, k + m, k + m]) :
    ![(k : ℤ), (m : ℤ), (D.eastRun 0 : ℤ), (D.eastRun 1 : ℤ), (D.eastRun 2 : ℤ)] ∈
      hookFourValidSet := by
  have ha := kDyckPath_hookFour_eastRun_zero_le k m D
  have hb := kDyckPath_hookFour_eastRun_one_le k m D
  have hc := kDyckPath_hookFour_eastRun_two_le k m D
  rw [mem_hookFourValidSet_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  omega

/-- Explicit equivalence between `(k, k + m, k + m, k + m)`-Dyck paths and bounded east-run
triples `(a, b, c)` satisfying `a ≤ k`, `b ≤ 2 * k + m - a`, and `c ≤ 3 * k + 2 * m - a - b`. -/
def kDyckPathHookFourEquiv (k m : ℕ) :
    KDyckPath ![k, k + m, k + m, k + m] ≃
      {abc : Fin 3 → ℕ //
        abc 0 ≤ k ∧ abc 1 ≤ 2 * k + m - abc 0 ∧ abc 2 ≤ 3 * k + 2 * m - abc 0 - abc 1} where
  toFun D :=
    ⟨![D.eastRun 0, D.eastRun 1, D.eastRun 2],
      kDyckPath_hookFour_eastRun_zero_le k m D,
      kDyckPath_hookFour_eastRun_one_le k m D,
      kDyckPath_hookFour_eastRun_two_le k m D⟩
  invFun abc :=
    { eastRun := ![abc.1 0, abc.1 1, abc.1 2, 4 * k + 3 * m - abc.1 0 - abc.1 1 - abc.1 2]
      sum_eastRun := by
        obtain ⟨ha, hb, hc⟩ := abc.2
        rw [Fin.sum_univ_four, Fin.sum_univ_four]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        omega
      prefix_east_le_north := fun j ↦ by
        obtain ⟨ha, hb, hc⟩ := abc.2
        fin_cases j <;> dsimp only
        · rw [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl, filter_lt_fin4_zero]; simp
        · rw [show (⟨1, by decide⟩ : Fin 4) = 1 from rfl, filter_lt_fin4_one]; simpa using ha
        · rw [show (⟨2, by decide⟩ : Fin 4) = 2 from rfl, sum_filter_lt_fin4_two,
            sum_filter_lt_fin4_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          omega
        · rw [show (⟨3, by decide⟩ : Fin 4) = 3 from rfl, sum_filter_lt_fin4_three,
            sum_filter_lt_fin4_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          omega }
  left_inv D := by
    ext j
    fin_cases j <;> dsimp only <;> simp [kDyckPath_hookFour_eastRun_three k m D]
  right_inv abc := by
    ext i
    fin_cases i <;> rfl

@[simp, grind =]
theorem coe_kDyckPathHookFourEquiv_apply (k m : ℕ)
    (D : KDyckPath ![k, k + m, k + m, k + m]) :
    (kDyckPathHookFourEquiv k m D : Fin 3 → ℕ) = ![D.eastRun 0, D.eastRun 1, D.eastRun 2] := by rfl

@[simp, grind =]
theorem eastRun_kDyckPathHookFourEquiv_symm_zero (k m : ℕ)
    (abc : {abc : Fin 3 → ℕ //
      abc 0 ≤ k ∧ abc 1 ≤ 2 * k + m - abc 0 ∧ abc 2 ≤ 3 * k + 2 * m - abc 0 - abc 1}) :
    ((kDyckPathHookFourEquiv k m).symm abc).eastRun 0 = abc.1 0 := by rfl

@[simp, grind =]
theorem eastRun_kDyckPathHookFourEquiv_symm_one (k m : ℕ)
    (abc : {abc : Fin 3 → ℕ //
      abc 0 ≤ k ∧ abc 1 ≤ 2 * k + m - abc 0 ∧ abc 2 ≤ 3 * k + 2 * m - abc 0 - abc 1}) :
    ((kDyckPathHookFourEquiv k m).symm abc).eastRun 1 = abc.1 1 := by rfl

@[simp, grind =]
theorem eastRun_kDyckPathHookFourEquiv_symm_two (k m : ℕ)
    (abc : {abc : Fin 3 → ℕ //
      abc 0 ≤ k ∧ abc 1 ≤ 2 * k + m - abc 0 ∧ abc 2 ≤ 3 * k + 2 * m - abc 0 - abc 1}) :
    ((kDyckPathHookFourEquiv k m).symm abc).eastRun 2 = abc.1 2 := by rfl

@[simp, grind =]
theorem eastRun_kDyckPathHookFourEquiv_symm_three (k m : ℕ)
    (abc : {abc : Fin 3 → ℕ //
      abc 0 ≤ k ∧ abc 1 ≤ 2 * k + m - abc 0 ∧ abc 2 ≤ 3 * k + 2 * m - abc 0 - abc 1}) :
    ((kDyckPathHookFourEquiv k m).symm abc).eastRun 3 =
      4 * k + 3 * m - abc.1 0 - abc.1 1 - abc.1 2 := by rfl

/-- Bundled equivalence identifying all triples `(k, m, D)` (`D` a `(k, k + m, k + m, k + m)`-Dyck
path) with integer lattice points `p ∈ hookFourValidSet` via
`p = ![k, m, D.eastRun 0, D.eastRun 1, D.eastRun 2]`. -/
def hookFourValidSetEquiv :
    (Σ k : ℕ, Σ m : ℕ, KDyckPath ![k, k + m, k + m, k + m]) ≃ hookFourValidSet where
  toFun s :=
    ⟨![(s.1 : ℤ), (s.2.1 : ℤ), (s.2.2.eastRun 0 : ℤ), (s.2.2.eastRun 1 : ℤ),
      (s.2.2.eastRun 2 : ℤ)], mem_hookFourValidSet_of_kDyckPath s.1 s.2.1 s.2.2⟩
  invFun p :=
    ⟨(p.1 0).toNat, (p.1 1).toNat,
      (kDyckPathHookFourEquiv (p.1 0).toNat (p.1 1).toNat).symm
        ⟨![(p.1 2).toNat, (p.1 3).toNat, (p.1 4).toNat], by
          have hp := p.2
          rw [mem_hookFourValidSet_iff] at hp
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          omega⟩⟩
  left_inv := fun ⟨k, m, D⟩ ↦
    Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq
      ((kDyckPathHookFourEquiv k m).symm_apply_apply D))))
  right_inv := fun ⟨p, hp⟩ ↦ by
    rw [mem_hookFourValidSet_iff] at hp
    ext i
    fin_cases i <;> simp <;> omega

@[simp, grind =]
theorem coe_hookFourValidSetEquiv_apply (k m : ℕ)
    (D : KDyckPath ![k, k + m, k + m, k + m]) :
    (hookFourValidSetEquiv ⟨k, m, D⟩ : Fin 5 → ℤ) =
      ![(k : ℤ), (m : ℤ), (D.eastRun 0 : ℤ), (D.eastRun 1 : ℤ), (D.eastRun 2 : ℤ)] := by rfl

end Parameterization

/-! ### 2. Piecewise 12-branch bounce formula and rank-tableau verification -/

section BounceFormula

/-- Piecewise 12-branch integer formula for the Xin–Zhang bounce statistic of a
`(k, k + m, k + m, k + m)`-Dyck path with first three east runs `(a, b, c)`. -/
def bounceHookFour (k m a b c : ℤ) : ℤ :=
  let hb : ℤ := ⌈(b : ℚ) / 2⌉
  if b ≤ 0 then
    if c ≤ 0 then 3 * a
    else if c ≤ 3 * (k - a) then 3 * a + ⌈(c : ℚ) / 3⌉
    else 2 * a + k + ⌈((c - 3 * (k - a) : ℤ) : ℚ) / 2⌉
  else if b ≤ 2 * (k - a) then
    if c ≤ 0 then 3 * a + 2 * hb
    else if Even b then
      if c ≤ 3 * (k - a - hb) then 3 * a + 2 * hb + ⌈(c : ℚ) / 3⌉
      else if c ≤ 3 * (k - hb) - a + 2 * m then
        2 * a + hb + k + ⌈((c - 3 * (k - a - hb) : ℤ) : ℚ) / 2⌉
      else c - 2 * k + 4 * a + 4 * hb - m
    else
      if c - 1 ≤ 3 * (k - a - hb) then 3 * a + 2 * hb + ⌈((c - 1 : ℤ) : ℚ) / 3⌉
      else if c - 1 ≤ 3 * (k - hb) - a + 2 * m then
        2 * a + hb + k + ⌈((c - 1 - 3 * (k - a - hb) : ℤ) : ℚ) / 2⌉
      else c - 1 - 2 * k + 4 * a + 4 * hb - m
  else
    if c ≤ 2 * (2 * k - a + m - b) then 5 * a + 2 * b - 2 * k + ⌈(c : ℚ) / 2⌉
    else 6 * a + 3 * b - 4 * k + c - m

/-- Definitional unfolding of `bounceHookFour`. -/
theorem bounceHookFour_def (k m a b c : ℤ) :
    bounceHookFour k m a b c =
      let hb : ℤ := ⌈(b : ℚ) / 2⌉
      if b ≤ 0 then
        if c ≤ 0 then 3 * a
        else if c ≤ 3 * (k - a) then 3 * a + ⌈(c : ℚ) / 3⌉
        else 2 * a + k + ⌈((c - 3 * (k - a) : ℤ) : ℚ) / 2⌉
      else if b ≤ 2 * (k - a) then
        if c ≤ 0 then 3 * a + 2 * hb
        else if Even b then
          if c ≤ 3 * (k - a - hb) then 3 * a + 2 * hb + ⌈(c : ℚ) / 3⌉
          else if c ≤ 3 * (k - hb) - a + 2 * m then
            2 * a + hb + k + ⌈((c - 3 * (k - a - hb) : ℤ) : ℚ) / 2⌉
          else c - 2 * k + 4 * a + 4 * hb - m
        else
          if c - 1 ≤ 3 * (k - a - hb) then 3 * a + 2 * hb + ⌈((c - 1 : ℤ) : ℚ) / 3⌉
          else if c - 1 ≤ 3 * (k - hb) - a + 2 * m then
            2 * a + hb + k + ⌈((c - 1 - 3 * (k - a - hb) : ℤ) : ℚ) / 2⌉
          else c - 1 - 2 * k + 4 * a + 4 * hb - m
      else
        if c ≤ 2 * (2 * k - a + m - b) then 5 * a + 2 * b - 2 * k + ⌈(c : ℚ) / 2⌉
        else 6 * a + 3 * b - 4 * k + c - m := by rfl

private lemma ceil_div_two_eq (n : ℤ) : ⌈(n : ℚ) / 2⌉ = (n + 1) / 2 := by
  have h := Rat.ceil_intCast_div_natCast n 2
  norm_num at h
  omega

private lemma ceil_div_three_eq (n : ℤ) : ⌈(n : ℚ) / 3⌉ = (n + 2) / 3 := by
  have h := Rat.ceil_intCast_div_natCast n 3
  norm_num at h
  omega

/-- Column `2` of Xin and Zhang's rank tableau for a `(k, k + m, k + m, k + m)`-Dyck path `D`
equals `a + ⌈b / 2⌉` when `b ≤ 2 * (k - a)` and `2 * a + b - k` when `b > 2 * (k - a)`,
independently of `c = D.eastRun 2`. -/
theorem kDyckPath_hookFour_rankTableauTop_two_eq (k m : ℕ)
    (D : KDyckPath ![k, k + m, k + m, k + m]) :
    (D.rankTableauTop 2 : ℤ) =
      if (D.eastRun 1 : ℤ) ≤ 2 * ((k : ℤ) - (D.eastRun 0 : ℤ)) then
        (D.eastRun 0 : ℤ) + ⌈((D.eastRun 1 : ℤ) : ℚ) / 2⌉
      else
        2 * (D.eastRun 0 : ℤ) + (D.eastRun 1 : ℤ) - (k : ℤ) := by
  have ha := kDyckPath_hookFour_eastRun_zero_le k m D
  have hb := kDyckPath_hookFour_eastRun_one_le k m D
  have ht0 : D.rankTableauTop 0 = 0 := D.rankTableauTop_zero (by decide)
  have ht1 : D.rankTableauTop 1 = D.eastRun 0 := D.rankTableauTop_one (by decide)
  have hchar : ∀ t : ℕ, D.rankTableauTop 2 = t ↔
      D.eastRun 0 ≤ t ∧
        D.eastRun 0 + D.eastRun 1 ≤ min t k + min (t - D.eastRun 0) (k + m) ∧
        (D.eastRun 0 < t →
          min (t - 1) k + min (t - 1 - D.eastRun 0) (k + m) < D.eastRun 0 + D.eastRun 1) := by
    intro t
    have hiff := D.rankTableauTop_succ_eq_iff (c := 1) (by decide) t
    change D.rankTableauTop 2 = t ↔
      D.rankTableauTop 1 ≤ t ∧
        D.startX 2 ≤ (∑ u ∈ Finset.univ.filter (· < (2 : Fin 4)),
          min (t - D.rankTableauTop u) (![k, k + m, k + m, k + m] u)) ∧
        (D.rankTableauTop 1 < t →
          (∑ u ∈ Finset.univ.filter (· < (2 : Fin 4)),
            min (t - 1 - D.rankTableauTop u) (![k, k + m, k + m, k + m] u)) < D.startX 2) at hiff
    rw [ht1, startX_hookFour_two, sum_filter_lt_fin4_two, sum_filter_lt_fin4_two, ht0, ht1] at hiff
    simpa using hiff
  rw [ceil_div_two_eq]
  split_ifs with hle
  · set T : ℤ := (D.eastRun 0 : ℤ) + ((D.eastRun 1 : ℤ) + 1) / 2
    have hT : 0 ≤ T := by omega
    have heq : D.rankTableauTop 2 = T.toNat := (hchar T.toNat).mpr ⟨by omega, by omega, by omega⟩
    rw [heq]; omega
  · set T : ℤ := 2 * (D.eastRun 0 : ℤ) + (D.eastRun 1 : ℤ) - (k : ℤ)
    have hT : 0 ≤ T := by omega
    have heq : D.rankTableauTop 2 = T.toNat := (hchar T.toNat).mpr ⟨by omega, by omega, by omega⟩
    rw [heq]; omega

private lemma bounce_hookFour_eq_of_int {k m : ℕ}
    (D : KDyckPath ![k, k + m, k + m, k + m]) (B : ℤ)
    (h :
      let t : ℤ := B - (D.eastRun 0 : ℤ) - (D.rankTableauTop 2 : ℤ)
      (D.rankTableauTop 2 : ℤ) ≤ t ∧
        (D.eastRun 0 : ℤ) + (D.eastRun 1 : ℤ) + (D.eastRun 2 : ℤ) ≤
          min t k + min (t - D.eastRun 0) (k + m) + min (t - D.rankTableauTop 2) (k + m) ∧
        ((D.rankTableauTop 2 : ℤ) < t →
          min (t - 1) k + min (t - 1 - D.eastRun 0) (k + m) +
            min (t - 1 - D.rankTableauTop 2) (k + m) <
          (D.eastRun 0 : ℤ) + (D.eastRun 1 : ℤ) + (D.eastRun 2 : ℤ))) :
    (D.bounce : ℤ) = B := by
  dsimp only at h
  set t : ℤ := B - (D.eastRun 0 : ℤ) - (D.rankTableauTop 2 : ℤ)
  have ht0 : D.rankTableauTop 0 = 0 := D.rankTableauTop_zero (by decide)
  have ht1 : D.rankTableauTop 1 = D.eastRun 0 := D.rankTableauTop_one (by decide)
  have hmono12 : D.eastRun 0 ≤ D.rankTableauTop 2 :=
    ht1 ▸ D.rankTableauTop_mono (show (1 : Fin 4) ≤ 2 by decide)
  have hiff := D.rankTableauTop_succ_eq_iff (c := 2) (by decide) t.toNat
  change D.rankTableauTop 3 = t.toNat ↔
    D.rankTableauTop 2 ≤ t.toNat ∧
      D.startX 3 ≤ (∑ u ∈ Finset.univ.filter (· < (3 : Fin 4)),
        min (t.toNat - D.rankTableauTop u) (![k, k + m, k + m, k + m] u)) ∧
      (D.rankTableauTop 2 < t.toNat →
        (∑ u ∈ Finset.univ.filter (· < (3 : Fin 4)),
          min (t.toNat - 1 - D.rankTableauTop u) (![k, k + m, k + m, k + m] u)) <
        D.startX 3) at hiff
  rw [startX_hookFour_three, sum_filter_lt_fin4_three, sum_filter_lt_fin4_three, ht0, ht1] at hiff
  simp only [Nat.sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hiff
  have ht3 : D.rankTableauTop 3 = t.toNat := hiff.mpr ⟨by omega, by omega, by omega⟩
  rw [D.bounce_eq_sum_rankTableauTop, Fin.sum_univ_four, ht0, ht1, ht3]
  omega

/-- For every `k, m : ℕ` and every `(k, k + m, k + m, k + m)`-Dyck path `D`, Xin and Zhang's
bounce statistic `D.bounce` agrees with `bounceHookFour` evaluated at
`(k, m, D.eastRun 0, D.eastRun 1, D.eastRun 2)`. -/
theorem kDyckPath_bounce_hookFour_eq (k m : ℕ)
    (D : KDyckPath ![k, k + m, k + m, k + m]) :
    (D.bounce : ℤ) =
      bounceHookFour (k : ℤ) (m : ℤ) (D.eastRun 0 : ℤ) (D.eastRun 1 : ℤ) (D.eastRun 2 : ℤ) := by
  have ha := kDyckPath_hookFour_eastRun_zero_le k m D
  have hb := kDyckPath_hookFour_eastRun_one_le k m D
  have hc := kDyckPath_hookFour_eastRun_two_le k m D
  have htop2 := kDyckPath_hookFour_rankTableauTop_two_eq k m D
  rw [ceil_div_two_eq] at htop2
  rw [bounceHookFour_def]
  dsimp only
  simp only [ceil_div_two_eq, ceil_div_three_eq]
  by_cases hb0 : (D.eastRun 1 : ℤ) ≤ 0
  · rw [ite_eq_left hb0]
    have htop2' : (D.rankTableauTop 2 : ℤ) = (D.eastRun 0 : ℤ) := by
      rw [htop2, ite_eq_left (by omega)]; omega
    split_ifs with hc0 hc1
    · exact bounce_hookFour_eq_of_int D _ (by omega)
    · exact bounce_hookFour_eq_of_int D _ (by omega)
    · exact bounce_hookFour_eq_of_int D _ (by omega)
  · rw [ite_eq_right hb0]
    by_cases hble : (D.eastRun 1 : ℤ) ≤ 2 * ((k : ℤ) - (D.eastRun 0 : ℤ))
    · rw [ite_eq_left hble]
      rw [ite_eq_left hble] at htop2
      by_cases hc0 : (D.eastRun 2 : ℤ) ≤ 0
      · rw [ite_eq_left hc0]
        exact bounce_hookFour_eq_of_int D _ (by omega)
      · rw [ite_eq_right hc0]
        by_cases hbeven : Even (D.eastRun 1 : ℤ)
        · rw [ite_eq_left hbeven]
          obtain ⟨r, hr⟩ := hbeven
          split_ifs with hc1 hc2
          · exact bounce_hookFour_eq_of_int D _ (by omega)
          · exact bounce_hookFour_eq_of_int D _ (by omega)
          · exact bounce_hookFour_eq_of_int D _ (by omega)
        · rw [ite_eq_right hbeven]
          obtain ⟨r, hr⟩ := Int.not_even_iff_odd.mp hbeven
          split_ifs with hc1 hc2
          · exact bounce_hookFour_eq_of_int D _ (by omega)
          · exact bounce_hookFour_eq_of_int D _ (by omega)
          · exact bounce_hookFour_eq_of_int D _ (by omega)
    · rw [ite_eq_right hble]
      rw [ite_eq_right hble] at htop2
      split_ifs with hc1
      · exact bounce_hookFour_eq_of_int D _ (by omega)
      · exact bounce_hookFour_eq_of_int D _ (by omega)

/-- On `hookFourValidSet`, `bounceHookFour` is nonnegative because it realizes the `ℕ`-valued
bounce statistic of the corresponding `(k, k + m, k + m, k + m)`-Dyck path. -/
theorem bounceHookFour_nonneg {p : Fin 5 → ℤ} (hp : p ∈ hookFourValidSet) :
    0 ≤ bounceHookFour (p 0) (p 1) (p 2) (p 3) (p 4) := by
  set s := hookFourValidSetEquiv.symm ⟨p, hp⟩
  have hs : (hookFourValidSetEquiv s : Fin 5 → ℤ) = p :=
    congrArg Subtype.val (hookFourValidSetEquiv.apply_symm_apply ⟨p, hp⟩)
  rcases s with ⟨k, m, D⟩
  rw [coe_hookFourValidSetEquiv_apply] at hs
  rw [← hs]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    ← kDyckPath_bounce_hookFour_eq k m D]
  exact Int.natCast_nonneg D.bounce

/-! ### 3. Per-branch evaluation lemmas on `hookFourValidSet` -/

/-- Evaluation of `bounceHookFour` on Part 1, Case 1 (`b = 0` and `c = 0`). -/
theorem bounceHookFour_part1_case1 {p : Fin 5 → ℤ} (hb : p 3 = 0) (hc : p 4 = 0) :
    bounceHookFour (p 0) (p 1) (p 2) (p 3) (p 4) = 3 * p 2 := by
  rw [bounceHookFour_def]; dsimp only
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]

/-- Evaluation of `bounceHookFour` on Part 1, Case 2 (`b = 0` and `0 < c ≤ 3 * (k - a)`). -/
theorem bounceHookFour_part1_case2 {p : Fin 5 → ℤ} (hb : p 3 = 0) (hc₀ : 0 < p 4)
    (hc₁ : p 4 ≤ 3 * (p 0 - p 2)) :
    bounceHookFour (p 0) (p 1) (p 2) (p 3) (p 4) = 3 * p 2 + ⌈(p 4 : ℚ) / 3⌉ := by
  rw [bounceHookFour_def]; dsimp only
  rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left hc₁]

/-- Evaluation of `bounceHookFour` on Part 1, Case 3 (`p ∈ hookFourValidSet`, `b = 0`, and
`3 * (k - a) < c`). -/
theorem bounceHookFour_part1_case3 {p : Fin 5 → ℤ} (hp : p ∈ hookFourValidSet) (hb : p 3 = 0)
    (hc : 3 * (p 0 - p 2) < p 4) :
    bounceHookFour (p 0) (p 1) (p 2) (p 3) (p 4) =
      2 * p 2 + p 0 + ⌈((p 4 - 3 * (p 0 - p 2) : ℤ) : ℚ) / 2⌉ := by
  rw [mem_hookFourValidSet_iff] at hp
  rw [bounceHookFour_def]; dsimp only
  rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Evaluation of `bounceHookFour` on Part 2 (`0 < b ≤ 2 * (k - a)` and `c = 0`). -/
theorem bounceHookFour_part2 {p : Fin 5 → ℤ} (hb₀ : 0 < p 3) (hb₁ : p 3 ≤ 2 * (p 0 - p 2))
    (hc : p 4 = 0) :
    bounceHookFour (p 0) (p 1) (p 2) (p 3) (p 4) = 3 * p 2 + 2 * ⌈(p 3 : ℚ) / 2⌉ := by
  rw [bounceHookFour_def]; dsimp only
  rw [ite_eq_right (by omega), ite_eq_left hb₁, ite_eq_left (by omega)]

/-- Evaluation of `bounceHookFour` on Part 3, Case 1 (`0 < b ≤ 2 * (k - a)`, `Even b`, and
`0 < c ≤ 3 * (k - a - ⌈b / 2⌉)`). -/
theorem bounceHookFour_part3_case1 {p : Fin 5 → ℤ} (hb₀ : 0 < p 3)
    (hb₁ : p 3 ≤ 2 * (p 0 - p 2)) (hbeven : Even (p 3)) (hc₀ : 0 < p 4)
    (hc₁ : p 4 ≤ 3 * (p 0 - p 2 - ⌈(p 3 : ℚ) / 2⌉)) :
    bounceHookFour (p 0) (p 1) (p 2) (p 3) (p 4) =
      3 * p 2 + 2 * ⌈(p 3 : ℚ) / 2⌉ + ⌈(p 4 : ℚ) / 3⌉ := by
  rw [bounceHookFour_def]; dsimp only
  rw [ite_eq_right (by omega), ite_eq_left hb₁, ite_eq_right (by omega), ite_eq_left hbeven,
    ite_eq_left hc₁]

/-- Evaluation of `bounceHookFour` on Part 3, Case 2 (`0 < b ≤ 2 * (k - a)`, `Even b`, and
`3 * (k - a - ⌈b / 2⌉) < c ≤ 3 * (k - ⌈b / 2⌉) - a + 2 * m`). -/
theorem bounceHookFour_part3_case2 {p : Fin 5 → ℤ} (hb₀ : 0 < p 3)
    (hb₁ : p 3 ≤ 2 * (p 0 - p 2)) (hbeven : Even (p 3))
    (hc₀ : 3 * (p 0 - p 2 - ⌈(p 3 : ℚ) / 2⌉) < p 4)
    (hc₁ : p 4 ≤ 3 * (p 0 - ⌈(p 3 : ℚ) / 2⌉) - p 2 + 2 * p 1) :
    bounceHookFour (p 0) (p 1) (p 2) (p 3) (p 4) =
      2 * p 2 + ⌈(p 3 : ℚ) / 2⌉ + p 0 +
        ⌈((p 4 - 3 * (p 0 - p 2 - ⌈(p 3 : ℚ) / 2⌉) : ℤ) : ℚ) / 2⌉ := by
  have hbceil := ceil_div_two_eq (p 3)
  rw [bounceHookFour_def]; dsimp only
  rw [ite_eq_right (by omega), ite_eq_left hb₁, ite_eq_right (by omega), ite_eq_left hbeven,
    ite_eq_right (by omega), ite_eq_left hc₁]

/-- Evaluation of `bounceHookFour` on Part 3, Case 3 (`p ∈ hookFourValidSet`,
`0 < b ≤ 2 * (k - a)`, `Even b`, and `3 * (k - ⌈b / 2⌉) - a + 2 * m < c`). -/
theorem bounceHookFour_part3_case3 {p : Fin 5 → ℤ} (hp : p ∈ hookFourValidSet) (hb₀ : 0 < p 3)
    (hb₁ : p 3 ≤ 2 * (p 0 - p 2)) (hbeven : Even (p 3))
    (hc : 3 * (p 0 - ⌈(p 3 : ℚ) / 2⌉) - p 2 + 2 * p 1 < p 4) :
    bounceHookFour (p 0) (p 1) (p 2) (p 3) (p 4) =
      p 4 - 2 * p 0 + 4 * p 2 + 4 * ⌈(p 3 : ℚ) / 2⌉ - p 1 := by
  rw [mem_hookFourValidSet_iff] at hp
  have hbceil := ceil_div_two_eq (p 3)
  rw [bounceHookFour_def]; dsimp only
  rw [ite_eq_right (by omega), ite_eq_left hb₁, ite_eq_right (by omega), ite_eq_left hbeven,
    ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Evaluation of `bounceHookFour` on Part 4, Case 1 (`0 < b ≤ 2 * (k - a)`, `Odd b`, and
`0 ≤ c - 1 ≤ 3 * (k - a - ⌈b / 2⌉)`). -/
theorem bounceHookFour_part4_case1 {p : Fin 5 → ℤ} (hb₀ : 0 < p 3)
    (hb₁ : p 3 ≤ 2 * (p 0 - p 2)) (hbodd : Odd (p 3)) (hc₀ : 0 ≤ p 4 - 1)
    (hc₁ : p 4 - 1 ≤ 3 * (p 0 - p 2 - ⌈(p 3 : ℚ) / 2⌉)) :
    bounceHookFour (p 0) (p 1) (p 2) (p 3) (p 4) =
      3 * p 2 + 2 * ⌈(p 3 : ℚ) / 2⌉ + ⌈((p 4 - 1 : ℤ) : ℚ) / 3⌉ := by
  rw [bounceHookFour_def]; dsimp only
  rw [ite_eq_right (by omega), ite_eq_left hb₁, ite_eq_right (by omega),
    ite_eq_right (Int.not_even_iff_odd.mpr hbodd), ite_eq_left hc₁]

/-- Evaluation of `bounceHookFour` on Part 4, Case 2 (`0 < b ≤ 2 * (k - a)`, `Odd b`, and
`3 * (k - a - ⌈b / 2⌉) < c - 1 ≤ 3 * (k - ⌈b / 2⌉) - a + 2 * m`). -/
theorem bounceHookFour_part4_case2 {p : Fin 5 → ℤ} (hb₀ : 0 < p 3)
    (hb₁ : p 3 ≤ 2 * (p 0 - p 2)) (hbodd : Odd (p 3))
    (hc₀ : 3 * (p 0 - p 2 - ⌈(p 3 : ℚ) / 2⌉) < p 4 - 1)
    (hc₁ : p 4 - 1 ≤ 3 * (p 0 - ⌈(p 3 : ℚ) / 2⌉) - p 2 + 2 * p 1) :
    bounceHookFour (p 0) (p 1) (p 2) (p 3) (p 4) =
      2 * p 2 + ⌈(p 3 : ℚ) / 2⌉ + p 0 +
        ⌈((p 4 - 1 - 3 * (p 0 - p 2 - ⌈(p 3 : ℚ) / 2⌉) : ℤ) : ℚ) / 2⌉ := by
  have hbceil := ceil_div_two_eq (p 3)
  rw [bounceHookFour_def]; dsimp only
  rw [ite_eq_right (by omega), ite_eq_left hb₁, ite_eq_right (by omega),
    ite_eq_right (Int.not_even_iff_odd.mpr hbodd), ite_eq_right (by omega), ite_eq_left hc₁]

/-- Evaluation of `bounceHookFour` on Part 4, Case 3 (`p ∈ hookFourValidSet`,
`0 < b ≤ 2 * (k - a)`, `Odd b`, and `3 * (k - ⌈b / 2⌉) - a + 2 * m < c - 1`). -/
theorem bounceHookFour_part4_case3 {p : Fin 5 → ℤ} (hp : p ∈ hookFourValidSet) (hb₀ : 0 < p 3)
    (hb₁ : p 3 ≤ 2 * (p 0 - p 2)) (hbodd : Odd (p 3))
    (hc : 3 * (p 0 - ⌈(p 3 : ℚ) / 2⌉) - p 2 + 2 * p 1 < p 4 - 1) :
    bounceHookFour (p 0) (p 1) (p 2) (p 3) (p 4) =
      p 4 - 1 - 2 * p 0 + 4 * p 2 + 4 * ⌈(p 3 : ℚ) / 2⌉ - p 1 := by
  rw [mem_hookFourValidSet_iff] at hp
  have hbceil := ceil_div_two_eq (p 3)
  rw [bounceHookFour_def]; dsimp only
  rw [ite_eq_right (by omega), ite_eq_left hb₁, ite_eq_right (by omega),
    ite_eq_right (Int.not_even_iff_odd.mpr hbodd), ite_eq_right (by omega),
    ite_eq_right (by omega)]

/-- Evaluation of `bounceHookFour` on Part 5, Case 1 (`p ∈ hookFourValidSet`, `2 * (k - a) < b`,
and `c ≤ 2 * (2 * k - a + m - b)`). -/
theorem bounceHookFour_part5_case1 {p : Fin 5 → ℤ} (hp : p ∈ hookFourValidSet)
    (hb : 2 * (p 0 - p 2) < p 3) (hc : p 4 ≤ 2 * (2 * p 0 - p 2 + p 1 - p 3)) :
    bounceHookFour (p 0) (p 1) (p 2) (p 3) (p 4) =
      5 * p 2 + 2 * p 3 - 2 * p 0 + ⌈(p 4 : ℚ) / 2⌉ := by
  rw [mem_hookFourValidSet_iff] at hp
  rw [bounceHookFour_def]; dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hc]

/-- Evaluation of `bounceHookFour` on Part 5, Case 2 (`p ∈ hookFourValidSet`, `2 * (k - a) < b`,
and `2 * (2 * k - a + m - b) < c`). -/
theorem bounceHookFour_part5_case2 {p : Fin 5 → ℤ} (hp : p ∈ hookFourValidSet)
    (hb : 2 * (p 0 - p 2) < p 3) (hc : 2 * (2 * p 0 - p 2 + p 1 - p 3) < p 4) :
    bounceHookFour (p 0) (p 1) (p 2) (p 3) (p 4) =
      6 * p 2 + 3 * p 3 - 4 * p 0 + p 4 - p 1 := by
  rw [mem_hookFourValidSet_iff] at hp
  rw [bounceHookFour_def]; dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

end BounceFormula

end Papers.arxiv_2407_21226
