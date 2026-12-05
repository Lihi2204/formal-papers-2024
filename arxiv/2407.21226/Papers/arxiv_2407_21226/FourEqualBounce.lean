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
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Rat.Floor

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# $(k, k, k, k)$-Dyck Path Parameterization and Eight-Branch Bounce Formula

This module formalizes the $(k, a, b, c)$ coordinate parameterization, red-rank and area formulas,
and Niu's eight-branch piecewise linear-quasi-polynomial bounce formula for $(k, k, k, k)$-Dyck
paths from Section 4 of Beck, Hanada, Hlavacek, Lentfer, Vindas-Meléndez, and Waddle
(`arXiv:2407.21226v1`), proved unconditionally under standard Lean axioms from Xin and Zhang's
rank-tableau bounce algorithm (`Combinatorics.KDyckPath.bounce`):

* **$(k, a, b, c)$ parameterization, red ranks, and area**: `fourEqualValidSet` defines the
  integer cone domain
  $\{(k, a, b, c) \in \mathbb{Z}^4 \mid 0 \le a \le k,\; 0 \le b \le 2k - a,\;
  0 \le c \le 3k - a - b\}$. `ofFourEqual`, `kDyckPathFourEqualEquiv`, and `fourEqualSigmaEquiv`
  establish explicit bijections identifying $(a, b, c)$ with the first three east-step runs
  $(e_0, e_1, e_2)$ of a $(k, k, k, k)$-Dyck path $D$, with red ranks
  $(0, k - a, 2k - a - b, 3k - a - b - c)$ and area $\mathrm{area}(D) = 6k - 3a - 2b - c$.
* **Niu's eight-branch bounce formula**: `bounceFourEqual` expresses the bounce statistic on
  $(k, a, b, c) \in \mathbb{Z}^4$ across the two cases of Part 1 ($b \ge 2k - 2a$), three cases of
  Part 2 ($b < 2k - 2a$ with $b$ even), and three cases of Part 3 ($b < 2k - 2a$ with $b$ odd),
  accompanied by eight per-branch evaluation lemmas (`bounceFourEqual_part1_case1` through
  `bounceFourEqual_part3_case3`). `kDyckPath_bounce_fourEqual_eq` proves that
  `(D.bounce : ℤ) = bounceFourEqual k (D.eastRun 0) (D.eastRun 1) (D.eastRun 2)` for every
  `k : ℕ` and `D : KDyckPath ![k, k, k, k]`.
* **Source display discrepancy witnesses**: `erratum_sec4_bound_omits_a_witness`,
  `erratum_sec4_case23_missing_ceil_witness`, and `erratum_sec4_case32_missing_ceil_witness`
  exhibit explicit positive $(k, k, k, k)$-Dyck paths ($k > 0$) witnessing the typographical
  omissions in the Section 4 piecewise bounce display.

## Main declarations

* `Papers.«arxiv-2407.21226».fourEqualValidSet`,
  `Papers.«arxiv-2407.21226».mem_fourEqualValidSet_iff`: valid integer parameter cone for
  $(k, a, b, c) \in \mathbb{Z}^4$.
* `Papers.«arxiv-2407.21226».ofFourEqual`, `Papers.«arxiv-2407.21226».kDyckPathFourEqualEquiv`,
  `Papers.«arxiv-2407.21226».fourEqualSigmaEquiv`: explicit equivalences between
  $(k, k, k, k)$-Dyck paths and admissible $(a, b, c)$ / $(k, a, b, c)$ parameter tuples.
* `Papers.«arxiv-2407.21226».redRank_one_fourEqual`,
  `Papers.«arxiv-2407.21226».redRank_two_fourEqual`,
  `Papers.«arxiv-2407.21226».redRank_three_fourEqual`,
  `Papers.«arxiv-2407.21226».kDyckPath_area_fourEqual_eq`,
  `Papers.«arxiv-2407.21226».kDyckPath_coe_area_fourEqual_eq`: red-rank and area formulas in terms
  of $(k, a, b, c)$.
* `Papers.«arxiv-2407.21226».bounceFourEqual`,
  `Papers.«arxiv-2407.21226».bounceFourEqual_part1_case1` through
  `Papers.«arxiv-2407.21226».bounceFourEqual_part3_case3`: eight-branch bounce formula and
  per-branch API.
* `Papers.«arxiv-2407.21226».rankTableauTop_two_fourEqual`,
  `Papers.«arxiv-2407.21226».kDyckPath_bounce_fourEqual_eq`: rank-tableau characterization and
  agreement of `KDyckPath.bounce` with `bounceFourEqual` on all $(k, k, k, k)$-Dyck paths.
* `Papers.«arxiv-2407.21226».erratum_sec4_bound_omits_a_witness`,
  `Papers.«arxiv-2407.21226».erratum_sec4_case23_missing_ceil_witness`,
  `Papers.«arxiv-2407.21226».erratum_sec4_case32_missing_ceil_witness`: positive
  $(k, k, k, k)$-Dyck path witnesses for the Section 4 display discrepancies.

## Source correspondence

Corresponds to `paper_v1.tex` (`arXiv:2407.21226v1`, Section 4):

* `\label{sec:k^4}` (lines 995–1020) — `redRank_one_fourEqual`, `redRank_two_fourEqual`,
  `redRank_three_fourEqual`, `kDyckPath_area_fourEqual_eq`, `kDyckPath_coe_area_fourEqual_eq`,
  `bounceFourEqual`, `kDyckPath_bounce_fourEqual_eq`.
* `\label{ineq:k^4 1}`, `\label{ineq:k^4 2}`, `\label{ineq:k^4 3}` (lines 1024–1029) —
  `fourEqualValidSet`, `mem_fourEqualValidSet_iff`, `ofFourEqual`, `kDyckPathFourEqualEquiv`,
  `fourEqualSigmaEquiv`.
* `\label{ineq:k^4 part 1.1}`–`\label{ineq:k^4 part 3.3}` (lines 1091–1104, 1289–1303) —
  `bounceFourEqual_part1_case1` through `bounceFourEqual_part3_case3`.
-/

public section

namespace Papers.arxiv_2407_21226

open Combinatorics

/-! ### 1. $(k, a, b, c)$ parameterization, red ranks, and area of $(k, k, k, k)$-Dyck paths -/

section Parameterization

/-- Valid integer parameter cone $\{(k, a, b, c) \in \mathbb{Z}^4 \mid 0 \le a \le k,\;
0 \le b \le 2k - a,\; 0 \le c \le 3k - a - b\}$ parametrizing $(k, k, k, k)$-Dyck paths with
coordinates $(p_0, p_1, p_2, p_3) = (k, a, b, c)$. -/
def fourEqualValidSet : Set (Fin 4 → ℤ) :=
  {p | 0 ≤ p 1 ∧ p 1 ≤ p 0 ∧ 0 ≤ p 2 ∧ p 2 ≤ 2 * p 0 - p 1 ∧
    0 ≤ p 3 ∧ p 3 ≤ 3 * p 0 - p 1 - p 2}

/-- Definitional unfolding of `fourEqualValidSet`. -/
theorem fourEqualValidSet_def :
    fourEqualValidSet =
      {p : Fin 4 → ℤ | 0 ≤ p 1 ∧ p 1 ≤ p 0 ∧ 0 ≤ p 2 ∧ p 2 ≤ 2 * p 0 - p 1 ∧
        0 ≤ p 3 ∧ p 3 ≤ 3 * p 0 - p 1 - p 2} := by rfl

@[simp, grind =]
theorem mem_fourEqualValidSet_iff {p : Fin 4 → ℤ} :
    p ∈ fourEqualValidSet ↔
      0 ≤ p 1 ∧ p 1 ≤ p 0 ∧ 0 ≤ p 2 ∧ p 2 ≤ 2 * p 0 - p 1 ∧
        0 ≤ p 3 ∧ p 3 ≤ 3 * p 0 - p 1 - p 2 := Iff.rfl

private lemma startX_fourEqual (k : ℕ) (D : KDyckPath ![k, k, k, k]) :
    D.startX 0 = 0 ∧
      D.startX 1 = D.eastRun 0 ∧
      D.startX 2 = D.eastRun 0 + D.eastRun 1 ∧
      D.startX 3 = D.eastRun 0 + D.eastRun 1 + D.eastRun 2 := by
  have hx0 : D.startX 0 = 0 := D.startX_zero (by decide)
  have hx1 := D.startX_succ (j := 0) (by decide)
  have hx2 := D.startX_succ (j := 1) (by decide)
  have hx3 := D.startX_succ (j := 2) (by decide)
  change D.startX 1 = D.startX 0 + D.eastRun 0 at hx1
  change D.startX 2 = D.startX 1 + D.eastRun 1 at hx2
  change D.startX 3 = D.startX 2 + D.eastRun 2 at hx3
  exact ⟨hx0, by omega, by omega, by omega⟩

private lemma startY_fourEqual (k : ℕ) :
    KDyckPath.startY ![k, k, k, k] 0 = 0 ∧
      KDyckPath.startY ![k, k, k, k] 1 = k ∧
      KDyckPath.startY ![k, k, k, k] 2 = 2 * k ∧
      KDyckPath.startY ![k, k, k, k] 3 = 3 * k := by
  have hy0 : KDyckPath.startY ![k, k, k, k] 0 = 0 :=
    KDyckPath.startY_zero ![k, k, k, k] (by decide)
  have hy1 := KDyckPath.startY_succ ![k, k, k, k] (j := 0) (by decide)
  have hy2 := KDyckPath.startY_succ ![k, k, k, k] (j := 1) (by decide)
  have hy3 := KDyckPath.startY_succ ![k, k, k, k] (j := 2) (by decide)
  change KDyckPath.startY ![k, k, k, k] 1 = KDyckPath.startY ![k, k, k, k] 0 + k at hy1
  change KDyckPath.startY ![k, k, k, k] 2 = KDyckPath.startY ![k, k, k, k] 1 + k at hy2
  change KDyckPath.startY ![k, k, k, k] 3 = KDyckPath.startY ![k, k, k, k] 2 + k at hy3
  exact ⟨hy0, by omega, by omega, by omega⟩

/-- On a $(k, k, k, k)$-Dyck path `D`, the initial east run $a = e_0$ satisfies $a \le k$. -/
theorem eastRun_zero_le_fourEqual (k : ℕ) (D : KDyckPath ![k, k, k, k]) :
    D.eastRun 0 ≤ k := by
  have hle := D.startX_le_startY 1
  have hx := (startX_fourEqual k D).2.1
  have hy := (startY_fourEqual k).2.1
  omega

/-- On a $(k, k, k, k)$-Dyck path `D`, the second east run $b = e_1$ satisfies $b \le 2k - a$. -/
theorem eastRun_one_le_fourEqual (k : ℕ) (D : KDyckPath ![k, k, k, k]) :
    D.eastRun 1 ≤ 2 * k - D.eastRun 0 := by
  have hle := D.startX_le_startY 2
  have hx := (startX_fourEqual k D).2.2.1
  have hy := (startY_fourEqual k).2.2.1
  omega

/-- On a $(k, k, k, k)$-Dyck path `D`, the third east run $c = e_2$ satisfies
$c \le 3k - a - b$. -/
theorem eastRun_two_le_fourEqual (k : ℕ) (D : KDyckPath ![k, k, k, k]) :
    D.eastRun 2 ≤ 3 * k - D.eastRun 0 - D.eastRun 1 := by
  have hle := D.startX_le_startY 3
  have hx := (startX_fourEqual k D).2.2.2
  have hy := (startY_fourEqual k).2.2.2
  omega

/-- On a $(k, k, k, k)$-Dyck path `D`, the final east run $e_3$ equals $4k - a - b - c$. -/
theorem eastRun_three_fourEqual (k : ℕ) (D : KDyckPath ![k, k, k, k]) :
    D.eastRun 3 = 4 * k - D.eastRun 0 - D.eastRun 1 - D.eastRun 2 := by
  have hsum := D.sum_eastRun
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at hsum
  change D.eastRun 0 + D.eastRun 1 + D.eastRun 2 + D.eastRun 3 = k + k + k + k at hsum
  omega

/-- The integer parameter vector $(k, e_0, e_1, e_2)$ of any $(k, k, k, k)$-Dyck path belongs to
`fourEqualValidSet`. -/
theorem vec_mem_fourEqualValidSet (k : ℕ) (D : KDyckPath ![k, k, k, k]) :
    ![(k : ℤ), (D.eastRun 0 : ℤ), (D.eastRun 1 : ℤ), (D.eastRun 2 : ℤ)] ∈
      fourEqualValidSet := by
  have h0 := eastRun_zero_le_fourEqual k D
  have h1 := eastRun_one_le_fourEqual k D
  have h2 := eastRun_two_le_fourEqual k D
  rw [mem_fourEqualValidSet_iff]
  change 0 ≤ (D.eastRun 0 : ℤ) ∧ (D.eastRun 0 : ℤ) ≤ (k : ℤ) ∧
    0 ≤ (D.eastRun 1 : ℤ) ∧ (D.eastRun 1 : ℤ) ≤ 2 * (k : ℤ) - (D.eastRun 0 : ℤ) ∧
    0 ≤ (D.eastRun 2 : ℤ) ∧
    (D.eastRun 2 : ℤ) ≤ 3 * (k : ℤ) - (D.eastRun 0 : ℤ) - (D.eastRun 1 : ℤ)
  omega

/-- Constructs a $(k, k, k, k)$-Dyck path from admissible east-run parameters $(a, b, c)$ satisfying
$a \le k$, $b \le 2k - a$, and $c \le 3k - a - b$. -/
def ofFourEqual (k a b c : ℕ) (ha : a ≤ k) (hb : b ≤ 2 * k - a) (hc : c ≤ 3 * k - a - b) :
    KDyckPath ![k, k, k, k] where
  eastRun := ![a, b, c, 4 * k - a - b - c]
  sum_eastRun := by
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    change a + b + c + (4 * k - a - b - c) = k + k + k + k
    omega
  prefix_east_le_north := by
    rintro ⟨j, hj⟩
    match j, hj with
    | 0, _ =>
      have h0 : Finset.univ.filter (· < (0 : Fin 4)) = ∅ := by decide
      change (∑ u ∈ Finset.univ.filter (· < (0 : Fin 4)), ![a, b, c, 4 * k - a - b - c] u) ≤
        ∑ u ∈ Finset.univ.filter (· < (0 : Fin 4)), (![k, k, k, k] : Fin 4 → ℕ) u
      rw [h0]; simp
    | 1, _ =>
      have h1 : Finset.univ.filter (· < (1 : Fin 4)) = {0} := by decide
      change (∑ u ∈ Finset.univ.filter (· < (1 : Fin 4)), ![a, b, c, 4 * k - a - b - c] u) ≤
        ∑ u ∈ Finset.univ.filter (· < (1 : Fin 4)), (![k, k, k, k] : Fin 4 → ℕ) u
      rw [h1, Finset.sum_singleton, Finset.sum_singleton]; exact ha
    | 2, _ =>
      have h2 : Finset.univ.filter (· < (2 : Fin 4)) = {0, 1} := by decide
      change (∑ u ∈ Finset.univ.filter (· < (2 : Fin 4)), ![a, b, c, 4 * k - a - b - c] u) ≤
        ∑ u ∈ Finset.univ.filter (· < (2 : Fin 4)), (![k, k, k, k] : Fin 4 → ℕ) u
      rw [h2, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
      change a + b ≤ k + k; omega
    | 3, _ =>
      have h3 : Finset.univ.filter (· < (3 : Fin 4)) = {0, 1, 2} := by decide
      change (∑ u ∈ Finset.univ.filter (· < (3 : Fin 4)), ![a, b, c, 4 * k - a - b - c] u) ≤
        ∑ u ∈ Finset.univ.filter (· < (3 : Fin 4)), (![k, k, k, k] : Fin 4 → ℕ) u
      rw [h3, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
        Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      change a + (b + c) ≤ k + (k + k); omega
    | n + 4, hn => omega

@[simp, grind =]
theorem ofFourEqual_eastRun_zero (k a b c : ℕ) (ha : a ≤ k) (hb : b ≤ 2 * k - a)
    (hc : c ≤ 3 * k - a - b) :
    (ofFourEqual k a b c ha hb hc).eastRun 0 = a := by rfl

@[simp, grind =]
theorem ofFourEqual_eastRun_one (k a b c : ℕ) (ha : a ≤ k) (hb : b ≤ 2 * k - a)
    (hc : c ≤ 3 * k - a - b) :
    (ofFourEqual k a b c ha hb hc).eastRun 1 = b := by rfl

@[simp, grind =]
theorem ofFourEqual_eastRun_two (k a b c : ℕ) (ha : a ≤ k) (hb : b ≤ 2 * k - a)
    (hc : c ≤ 3 * k - a - b) :
    (ofFourEqual k a b c ha hb hc).eastRun 2 = c := by rfl

@[simp, grind =]
theorem ofFourEqual_eastRun_three (k a b c : ℕ) (ha : a ≤ k) (hb : b ≤ 2 * k - a)
    (hc : c ≤ 3 * k - a - b) :
    (ofFourEqual k a b c ha hb hc).eastRun 3 = 4 * k - a - b - c := by rfl

/-- Red rank $r_2 = k - a$ at north step `1` of a $(k, k, k, k)$-Dyck path `D`. -/
@[simp, grind =]
theorem redRank_one_fourEqual (k : ℕ) (D : KDyckPath ![k, k, k, k]) :
    D.redRank 1 = k - D.eastRun 0 := by
  rw [D.redRank_def 1, (startY_fourEqual k).2.1, (startX_fourEqual k D).2.1]

/-- Red rank $r_3 = 2k - a - b$ at north step `2` of a $(k, k, k, k)$-Dyck path `D`. -/
@[simp, grind =]
theorem redRank_two_fourEqual (k : ℕ) (D : KDyckPath ![k, k, k, k]) :
    D.redRank 2 = 2 * k - D.eastRun 0 - D.eastRun 1 := by
  rw [D.redRank_def 2, (startY_fourEqual k).2.2.1, (startX_fourEqual k D).2.2.1]
  omega

/-- Red rank $r_4 = 3k - a - b - c$ at north step `3` of a $(k, k, k, k)$-Dyck path `D`. -/
@[simp, grind =]
theorem redRank_three_fourEqual (k : ℕ) (D : KDyckPath ![k, k, k, k]) :
    D.redRank 3 = 3 * k - D.eastRun 0 - D.eastRun 1 - D.eastRun 2 := by
  rw [D.redRank_def 3, (startY_fourEqual k).2.2.2, (startX_fourEqual k D).2.2.2]
  omega

/-- Explicit bijection between $(k, k, k, k)$-Dyck paths and admissible parameter triples
$(a, b, c) \in \mathbb{N}^3$ satisfying $a \le k$, $b \le 2k - a$, and $c \le 3k - a - b$, sending
$D$ to $(e_0, e_1, e_2)$. -/
def kDyckPathFourEqualEquiv (k : ℕ) :
    KDyckPath ![k, k, k, k] ≃
      {abc : Fin 3 → ℕ //
        abc 0 ≤ k ∧ abc 1 ≤ 2 * k - abc 0 ∧ abc 2 ≤ 3 * k - abc 0 - abc 1} where
  toFun D :=
    ⟨![D.eastRun 0, D.eastRun 1, D.eastRun 2],
      ⟨eastRun_zero_le_fourEqual k D,
        eastRun_one_le_fourEqual k D,
        eastRun_two_le_fourEqual k D⟩⟩
  invFun abc :=
    ofFourEqual k (abc.1 0) (abc.1 1) (abc.1 2) abc.2.1 abc.2.2.1 abc.2.2.2
  left_inv D := by
    ext ⟨j, hj⟩
    match j, hj with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => exact (eastRun_three_fourEqual k D).symm
    | n + 4, hn => omega
  right_inv abc := by
    ext ⟨i, hi⟩
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | n + 3, hn => omega

/-- Definitional characterization of `kDyckPathFourEqualEquiv` on coordinates. -/
theorem kDyckPathFourEqualEquiv_def (k : ℕ) (D : KDyckPath ![k, k, k, k]) :
    (kDyckPathFourEqualEquiv k D : Fin 3 → ℕ) = ![D.eastRun 0, D.eastRun 1, D.eastRun 2] := by rfl

@[simp, grind =]
theorem fourEqualEquiv_apply_zero (k : ℕ) (D : KDyckPath ![k, k, k, k]) :
    (kDyckPathFourEqualEquiv k D : Fin 3 → ℕ) 0 = D.eastRun 0 := by rfl

@[simp, grind =]
theorem fourEqualEquiv_apply_one (k : ℕ) (D : KDyckPath ![k, k, k, k]) :
    (kDyckPathFourEqualEquiv k D : Fin 3 → ℕ) 1 = D.eastRun 1 := by rfl

@[simp, grind =]
theorem fourEqualEquiv_apply_two (k : ℕ) (D : KDyckPath ![k, k, k, k]) :
    (kDyckPathFourEqualEquiv k D : Fin 3 → ℕ) 2 = D.eastRun 2 := by rfl

@[simp, grind =]
theorem eastRun_fourEqualEquiv_symm_zero (k : ℕ)
    (abc : {abc : Fin 3 → ℕ //
      abc 0 ≤ k ∧ abc 1 ≤ 2 * k - abc 0 ∧ abc 2 ≤ 3 * k - abc 0 - abc 1}) :
    ((kDyckPathFourEqualEquiv k).symm abc).eastRun 0 = abc.1 0 := by rfl

@[simp, grind =]
theorem eastRun_fourEqualEquiv_symm_one (k : ℕ)
    (abc : {abc : Fin 3 → ℕ //
      abc 0 ≤ k ∧ abc 1 ≤ 2 * k - abc 0 ∧ abc 2 ≤ 3 * k - abc 0 - abc 1}) :
    ((kDyckPathFourEqualEquiv k).symm abc).eastRun 1 = abc.1 1 := by rfl

@[simp, grind =]
theorem eastRun_fourEqualEquiv_symm_two (k : ℕ)
    (abc : {abc : Fin 3 → ℕ //
      abc 0 ≤ k ∧ abc 1 ≤ 2 * k - abc 0 ∧ abc 2 ≤ 3 * k - abc 0 - abc 1}) :
    ((kDyckPathFourEqualEquiv k).symm abc).eastRun 2 = abc.1 2 := by rfl

@[simp, grind =]
theorem eastRun_fourEqualEquiv_symm_three (k : ℕ)
    (abc : {abc : Fin 3 → ℕ //
      abc 0 ≤ k ∧ abc 1 ≤ 2 * k - abc 0 ∧ abc 2 ≤ 3 * k - abc 0 - abc 1}) :
    ((kDyckPathFourEqualEquiv k).symm abc).eastRun 3 =
      4 * k - abc.1 0 - abc.1 1 - abc.1 2 := by rfl

private lemma sigma_kDyckPath_eq {k₁ k₂ : ℕ} {D₁ : KDyckPath ![k₁, k₁, k₁, k₁]}
    {D₂ : KDyckPath ![k₂, k₂, k₂, k₂]} (hk : k₁ = k₂)
    (he : ∀ j : Fin 4, D₁.eastRun j = D₂.eastRun j) :
    (⟨k₁, D₁⟩ : Σ k : ℕ, KDyckPath ![k, k, k, k]) = ⟨k₂, D₂⟩ := by
  subst hk; congr 1; ext j; exact he j

/-- Canonical equivalence between the dependent family
$\Sigma_{k \in \mathbb{N}} \mathcal{D}_{(k, k, k, k)}$ and the integer cone domain
`fourEqualValidSet` via $(k, D) \mapsto (k, e_0, e_1, e_2)$. -/
def fourEqualSigmaEquiv :
    (Σ k : ℕ, KDyckPath ![k, k, k, k]) ≃ fourEqualValidSet where
  toFun s :=
    ⟨![(s.1 : ℤ), (s.2.eastRun 0 : ℤ), (s.2.eastRun 1 : ℤ), (s.2.eastRun 2 : ℤ)],
      vec_mem_fourEqualValidSet s.1 s.2⟩
  invFun p :=
    ⟨(p.1 0).toNat,
      ofFourEqual (p.1 0).toNat (p.1 1).toNat (p.1 2).toNat (p.1 3).toNat
        (by have hp := p.2; rw [mem_fourEqualValidSet_iff] at hp; omega)
        (by have hp := p.2; rw [mem_fourEqualValidSet_iff] at hp; omega)
        (by have hp := p.2; rw [mem_fourEqualValidSet_iff] at hp; omega)⟩
  left_inv := by
    rintro ⟨k, D⟩
    have hk : ((k : ℤ).toNat) = k := Int.toNat_natCast k
    refine sigma_kDyckPath_eq hk ?_
    rintro ⟨j, hj⟩
    match j, hj with
    | 0, _ => exact Int.toNat_natCast (D.eastRun 0)
    | 1, _ => exact Int.toNat_natCast (D.eastRun 1)
    | 2, _ => exact Int.toNat_natCast (D.eastRun 2)
    | 3, _ =>
      change 4 * (k : ℤ).toNat - (D.eastRun 0 : ℤ).toNat - (D.eastRun 1 : ℤ).toNat -
        (D.eastRun 2 : ℤ).toNat = D.eastRun 3
      rw [hk, Int.toNat_natCast, Int.toNat_natCast, Int.toNat_natCast, eastRun_three_fourEqual k D]
    | n + 4, hn => omega
  right_inv := by
    rintro ⟨p, hp⟩
    rw [mem_fourEqualValidSet_iff] at hp
    ext ⟨i, hi⟩
    match i, hi with
    | 0, _ => change ((p 0).toNat : ℤ) = p 0; omega
    | 1, _ => change ((p 1).toNat : ℤ) = p 1; omega
    | 2, _ => change ((p 2).toNat : ℤ) = p 2; omega
    | 3, _ => change ((p 3).toNat : ℤ) = p 3; omega
    | n + 4, hn => omega

@[simp, grind =]
theorem fourEqualSigmaEquiv_apply_zero (s : Σ k : ℕ, KDyckPath ![k, k, k, k]) :
    (fourEqualSigmaEquiv s : Fin 4 → ℤ) 0 = (s.1 : ℤ) := by rfl

@[simp, grind =]
theorem fourEqualSigmaEquiv_apply_one (s : Σ k : ℕ, KDyckPath ![k, k, k, k]) :
    (fourEqualSigmaEquiv s : Fin 4 → ℤ) 1 = (s.2.eastRun 0 : ℤ) := by rfl

@[simp, grind =]
theorem fourEqualSigmaEquiv_apply_two (s : Σ k : ℕ, KDyckPath ![k, k, k, k]) :
    (fourEqualSigmaEquiv s : Fin 4 → ℤ) 2 = (s.2.eastRun 1 : ℤ) := by rfl

@[simp, grind =]
theorem fourEqualSigmaEquiv_apply_three (s : Σ k : ℕ, KDyckPath ![k, k, k, k]) :
    (fourEqualSigmaEquiv s : Fin 4 → ℤ) 3 = (s.2.eastRun 2 : ℤ) := by rfl

/-- Natural-number area formula $\mathrm{area}(D) = 6k - 3a - 2b - c$ for any $(k, k, k, k)$-Dyck
path `D` with $(a, b, c) = (e_0, e_1, e_2)$. -/
theorem kDyckPath_area_fourEqual_eq (k : ℕ) (D : KDyckPath ![k, k, k, k]) :
    D.area = 6 * k - 3 * D.eastRun 0 - 2 * D.eastRun 1 - D.eastRun 2 := by
  have hr0 : D.redRank 0 = 0 := D.redRank_zero (by decide)
  have h0 := eastRun_zero_le_fourEqual k D
  have h1 := eastRun_one_le_fourEqual k D
  have h2 := eastRun_two_le_fourEqual k D
  rw [D.area_def, Fin.sum_univ_four, hr0, redRank_one_fourEqual k D,
    redRank_two_fourEqual k D, redRank_three_fourEqual k D]
  omega

/-- Integer area formula $(\mathrm{area}(D) : \mathbb{Z}) = 6k - 3a - 2b - c$ for any
$(k, k, k, k)$-Dyck path `D` with $(a, b, c) = (e_0, e_1, e_2)$. -/
theorem kDyckPath_coe_area_fourEqual_eq (k : ℕ) (D : KDyckPath ![k, k, k, k]) :
    (D.area : ℤ) =
      6 * (k : ℤ) - 3 * (D.eastRun 0 : ℤ) - 2 * (D.eastRun 1 : ℤ) - (D.eastRun 2 : ℤ) := by
  have h0 := eastRun_zero_le_fourEqual k D
  have h1 := eastRun_one_le_fourEqual k D
  have h2 := eastRun_two_le_fourEqual k D
  rw [kDyckPath_area_fourEqual_eq k D]
  omega

end Parameterization

/-! ### 2. Niu's eight-branch bounce formula and rank-tableau proof -/

section BounceFormula

/-- Niu's eight-branch piecewise bounce formula on $(k, a, b, c) \in \mathbb{Z}^4$, matching the
two cases of Part 1 ($b \ge 2k - 2a$), three cases of Part 2 ($b < 2k - 2a$, $b$ even), and three
cases of Part 3 ($b < 2k - 2a$, $b$ odd). -/
def bounceFourEqual (k a b c : ℤ) : ℤ :=
  if 2 * k - 2 * a ≤ b then
    if 4 * k - 2 * a - 2 * b ≤ c then
      6 * a + 3 * b + c - 4 * k
    else
      5 * a + 2 * b + ⌈(c : ℚ) / 2⌉ - 2 * k
  else if Even b then
    if 6 * k - 2 * a - 3 * b ≤ 2 * c then
      4 * a + 2 * b + c - 2 * k
    else if 6 * k - 6 * a - 3 * b ≤ 2 * c then
      2 * a + b / 2 + k + ⌈((3 * a + 3 * (b / 2) + c - 3 * k : ℤ) : ℚ) / 2⌉
    else
      3 * a + b + ⌈(c : ℚ) / 3⌉
  else
    if 6 * k - 2 * a - 3 * (b + 1) + 2 ≤ 2 * c then
      4 * a + 2 * b + c - 2 * k + 1
    else if 6 * k - 6 * a - 3 * (b + 1) + 2 ≤ 2 * c then
      2 * a + (b + 1) / 2 + k +
        ⌈((3 * a + 3 * ((b + 1) / 2) + c - 3 * k - 1 : ℤ) : ℚ) / 2⌉
    else
      3 * a + b + 1 + ⌈((c - 1 : ℤ) : ℚ) / 3⌉

/-- Definitional unfolding of `bounceFourEqual`. -/
theorem bounceFourEqual_def (k a b c : ℤ) :
    bounceFourEqual k a b c =
      if 2 * k - 2 * a ≤ b then
        if 4 * k - 2 * a - 2 * b ≤ c then
          6 * a + 3 * b + c - 4 * k
        else
          5 * a + 2 * b + ⌈(c : ℚ) / 2⌉ - 2 * k
      else if Even b then
        if 6 * k - 2 * a - 3 * b ≤ 2 * c then
          4 * a + 2 * b + c - 2 * k
        else if 6 * k - 6 * a - 3 * b ≤ 2 * c then
          2 * a + b / 2 + k + ⌈((3 * a + 3 * (b / 2) + c - 3 * k : ℤ) : ℚ) / 2⌉
        else
          3 * a + b + ⌈(c : ℚ) / 3⌉
      else
        if 6 * k - 2 * a - 3 * (b + 1) + 2 ≤ 2 * c then
          4 * a + 2 * b + c - 2 * k + 1
        else if 6 * k - 6 * a - 3 * (b + 1) + 2 ≤ 2 * c then
          2 * a + (b + 1) / 2 + k +
            ⌈((3 * a + 3 * ((b + 1) / 2) + c - 3 * k - 1 : ℤ) : ℚ) / 2⌉
        else
          3 * a + b + 1 + ⌈((c - 1 : ℤ) : ℚ) / 3⌉ := by rfl

/-- Evaluation of `bounceFourEqual` in Part 1, Case 1 ($b \ge 2k - 2a$ and $c \ge 4k - 2a - 2b$). -/
theorem bounceFourEqual_part1_case1 {k a b c : ℤ} (hb : 2 * k - 2 * a ≤ b)
    (hc : 4 * k - 2 * a - 2 * b ≤ c) :
    bounceFourEqual k a b c = 6 * a + 3 * b + c - 4 * k := by
  simp only [bounceFourEqual_def, hb, hc, ↓reduceIte]

/-- Evaluation of `bounceFourEqual` in Part 1, Case 2 ($b \ge 2k - 2a$ and $c < 4k - 2a - 2b$). -/
theorem bounceFourEqual_part1_case2 {k a b c : ℤ} (hb : 2 * k - 2 * a ≤ b)
    (hc : c < 4 * k - 2 * a - 2 * b) :
    bounceFourEqual k a b c = 5 * a + 2 * b + ⌈(c : ℚ) / 2⌉ - 2 * k := by
  simp only [bounceFourEqual_def, hb, not_le_of_gt hc, ↓reduceIte]

/-- Evaluation of `bounceFourEqual` in Part 2, Case 1 ($b < 2k - 2a$, $b$ even, and
$2c \ge 6k - 2a - 3b$). -/
theorem bounceFourEqual_part2_case1 {k a b c : ℤ} (hb : b < 2 * k - 2 * a) (hpar : Even b)
    (hc : 6 * k - 2 * a - 3 * b ≤ 2 * c) :
    bounceFourEqual k a b c = 4 * a + 2 * b + c - 2 * k := by
  simp only [bounceFourEqual_def, not_le_of_gt hb, hpar, hc, ↓reduceIte]

/-- Evaluation of `bounceFourEqual` in Part 2, Case 2 ($b < 2k - 2a$, $b$ even, and
$6k - 6a - 3b \le 2c < 6k - 2a - 3b$). -/
theorem bounceFourEqual_part2_case2 {k a b c : ℤ} (hb : b < 2 * k - 2 * a) (hpar : Even b)
    (hc₁ : 6 * k - 6 * a - 3 * b ≤ 2 * c) (hc₂ : 2 * c < 6 * k - 2 * a - 3 * b) :
    bounceFourEqual k a b c =
      2 * a + b / 2 + k + ⌈((3 * a + 3 * (b / 2) + c - 3 * k : ℤ) : ℚ) / 2⌉ := by
  simp only [bounceFourEqual_def, not_le_of_gt hb, hpar, not_le_of_gt hc₂, hc₁, ↓reduceIte]

/-- Evaluation of `bounceFourEqual` in Part 2, Case 3 ($0 \le a$, $b < 2k - 2a$, $b$ even, and
$2c < 6k - 6a - 3b$). -/
theorem bounceFourEqual_part2_case3 {k a b c : ℤ} (ha : 0 ≤ a) (hb : b < 2 * k - 2 * a)
    (hpar : Even b) (hc : 2 * c < 6 * k - 6 * a - 3 * b) :
    bounceFourEqual k a b c = 3 * a + b + ⌈(c : ℚ) / 3⌉ := by
  have hc₁' : ¬ (6 * k - 2 * a - 3 * b ≤ 2 * c) := by omega
  simp only [bounceFourEqual_def, not_le_of_gt hb, hpar, hc₁', not_le_of_gt hc, ↓reduceIte]

/-- Evaluation of `bounceFourEqual` in Part 3, Case 1 ($b < 2k - 2a$, $b$ odd, and
$2c \ge 6k - 2a - 3(b + 1) + 2$). -/
theorem bounceFourEqual_part3_case1 {k a b c : ℤ} (hb : b < 2 * k - 2 * a) (hpar : Odd b)
    (hc : 6 * k - 2 * a - 3 * (b + 1) + 2 ≤ 2 * c) :
    bounceFourEqual k a b c = 4 * a + 2 * b + c - 2 * k + 1 := by
  simp only [bounceFourEqual_def, not_le_of_gt hb, Int.not_even_iff_odd.mpr hpar, hc, ↓reduceIte]

/-- Evaluation of `bounceFourEqual` in Part 3, Case 2 ($b < 2k - 2a$, $b$ odd, and
$6k - 6a - 3(b + 1) + 2 \le 2c < 6k - 2a - 3(b + 1) + 2$). -/
theorem bounceFourEqual_part3_case2 {k a b c : ℤ} (hb : b < 2 * k - 2 * a) (hpar : Odd b)
    (hc₁ : 6 * k - 6 * a - 3 * (b + 1) + 2 ≤ 2 * c)
    (hc₂ : 2 * c < 6 * k - 2 * a - 3 * (b + 1) + 2) :
    bounceFourEqual k a b c =
      2 * a + (b + 1) / 2 + k +
        ⌈((3 * a + 3 * ((b + 1) / 2) + c - 3 * k - 1 : ℤ) : ℚ) / 2⌉ := by
  simp only [bounceFourEqual_def, not_le_of_gt hb, Int.not_even_iff_odd.mpr hpar,
    not_le_of_gt hc₂, hc₁, ↓reduceIte]

/-- Evaluation of `bounceFourEqual` in Part 3, Case 3 ($0 \le a$, $b < 2k - 2a$, $b$ odd, and
$2c < 6k - 6a - 3(b + 1) + 2$). -/
theorem bounceFourEqual_part3_case3 {k a b c : ℤ} (ha : 0 ≤ a) (hb : b < 2 * k - 2 * a)
    (hpar : Odd b) (hc : 2 * c < 6 * k - 6 * a - 3 * (b + 1) + 2) :
    bounceFourEqual k a b c = 3 * a + b + 1 + ⌈((c - 1 : ℤ) : ℚ) / 3⌉ := by
  have hc₁' : ¬ (6 * k - 2 * a - 3 * (b + 1) + 2 ≤ 2 * c) := by omega
  simp only [bounceFourEqual_def, not_le_of_gt hb, Int.not_even_iff_odd.mpr hpar, hc₁',
    not_le_of_gt hc, ↓reduceIte]

private lemma rankTableauTop_two_eq_iff (k : ℕ) (D : KDyckPath ![k, k, k, k]) (t : ℕ) :
    D.rankTableauTop 2 = t ↔
      D.eastRun 0 ≤ t ∧
        D.eastRun 0 + D.eastRun 1 ≤ min t k + min (t - D.eastRun 0) k ∧
        (D.eastRun 0 < t →
          min (t - 1) k + min (t - 1 - D.eastRun 0) k < D.eastRun 0 + D.eastRun 1) := by
  have hiff := D.rankTableauTop_succ_eq_iff (c := 1) (by decide) t
  have hfilt : Finset.univ.filter (· < (2 : Fin 4)) = {0, 1} := by decide
  have ht0 : D.rankTableauTop 0 = 0 := D.rankTableauTop_zero (by decide)
  have ht1 : D.rankTableauTop 1 = D.eastRun 0 := D.rankTableauTop_one (by decide)
  have hx2 : D.startX 2 = D.eastRun 0 + D.eastRun 1 := (startX_fourEqual k D).2.2.1
  change D.rankTableauTop 2 = t ↔
    D.rankTableauTop 1 ≤ t ∧
      D.startX 2 ≤
        (∑ u ∈ Finset.univ.filter (· < (2 : Fin 4)),
          min (t - D.rankTableauTop u) (![k, k, k, k] u)) ∧
      (D.rankTableauTop 1 < t →
        (∑ u ∈ Finset.univ.filter (· < (2 : Fin 4)),
          min (t - 1 - D.rankTableauTop u) (![k, k, k, k] u)) < D.startX 2) at hiff
  rw [hfilt, hx2, ht1, Finset.sum_pair (by decide), Finset.sum_pair (by decide), ht0, ht1,
    Nat.sub_zero] at hiff
  exact hiff

private lemma rankTableauTop_three_eq_iff (k : ℕ) (D : KDyckPath ![k, k, k, k]) (t : ℕ) :
    D.rankTableauTop 3 = t ↔
      D.rankTableauTop 2 ≤ t ∧
        D.eastRun 0 + D.eastRun 1 + D.eastRun 2 ≤
          min t k + min (t - D.eastRun 0) k + min (t - D.rankTableauTop 2) k ∧
        (D.rankTableauTop 2 < t →
          min (t - 1) k + min (t - 1 - D.eastRun 0) k + min (t - 1 - D.rankTableauTop 2) k <
            D.eastRun 0 + D.eastRun 1 + D.eastRun 2) := by
  have hiff := D.rankTableauTop_succ_eq_iff (c := 2) (by decide) t
  have hfilt : Finset.univ.filter (· < (3 : Fin 4)) = {0, 1, 2} := by decide
  have ht0 : D.rankTableauTop 0 = 0 := D.rankTableauTop_zero (by decide)
  have ht1 : D.rankTableauTop 1 = D.eastRun 0 := D.rankTableauTop_one (by decide)
  have hx3 : D.startX 3 = D.eastRun 0 + D.eastRun 1 + D.eastRun 2 := (startX_fourEqual k D).2.2.2
  change D.rankTableauTop 3 = t ↔
    D.rankTableauTop 2 ≤ t ∧
      D.startX 3 ≤
        (∑ u ∈ Finset.univ.filter (· < (3 : Fin 4)),
          min (t - D.rankTableauTop u) (![k, k, k, k] u)) ∧
      (D.rankTableauTop 2 < t →
        (∑ u ∈ Finset.univ.filter (· < (3 : Fin 4)),
          min (t - 1 - D.rankTableauTop u) (![k, k, k, k] u)) < D.startX 3) at hiff
  rw [hfilt, hx3, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), ht0, ht1, Nat.sub_zero] at hiff
  change D.rankTableauTop 3 = t ↔
    D.rankTableauTop 2 ≤ t ∧
      D.eastRun 0 + D.eastRun 1 + D.eastRun 2 ≤
        min t k + (min (t - D.eastRun 0) k + min (t - D.rankTableauTop 2) k) ∧
      (D.rankTableauTop 2 < t →
        min (t - 1) k + (min (t - 1 - D.eastRun 0) k + min (t - 1 - D.rankTableauTop 2) k) <
          D.eastRun 0 + D.eastRun 1 + D.eastRun 2) at hiff
  rw [← Nat.add_assoc, ← Nat.add_assoc] at hiff
  exact hiff

/-- Column `2` of the rank tableau of a $(k, k, k, k)$-Dyck path `D` equals $2a + b - k$ when
$2(k - a) \le b$ and $a + \lfloor (b + 1) / 2 \rfloor$ otherwise. -/
theorem rankTableauTop_two_fourEqual (k : ℕ) (D : KDyckPath ![k, k, k, k]) :
    D.rankTableauTop 2 =
      if 2 * (k - D.eastRun 0) ≤ D.eastRun 1 then
        2 * D.eastRun 0 + D.eastRun 1 - k
      else
        D.eastRun 0 + (D.eastRun 1 + 1) / 2 := by
  have hCheck : ∀ a b : ℕ, a ≤ k → b ≤ 2 * k - a →
      let t := if 2 * (k - a) ≤ b then 2 * a + b - k else a + (b + 1) / 2
      a ≤ t ∧ a + b ≤ min t k + min (t - a) k ∧
        (a < t → min (t - 1) k + min (t - 1 - a) k < a + b) := by
    intro a b ha hb; dsimp only; split_ifs <;> exact ⟨by omega, by omega, fun _ ↦ by omega⟩
  rw [rankTableauTop_two_eq_iff k D]
  exact hCheck (D.eastRun 0) (D.eastRun 1)
    (eastRun_zero_le_fourEqual k D) (eastRun_one_le_fourEqual k D)

private lemma ceil_div_two_eq_ediv (x : ℤ) : ⌈(x : ℚ) / 2⌉ = -((-x) / 2) :=
  Rat.ceil_intCast_div_natCast x 2

private lemma ceil_div_three_eq_ediv (x : ℤ) : ⌈(x : ℚ) / 3⌉ = -((-x) / 3) :=
  Rat.ceil_intCast_div_natCast x 3

private lemma bounce_fourEqual_arith (k a b c : ℕ) (ha : a ≤ k) (hb : b ≤ 2 * k - a)
    (hc : c ≤ 3 * k - a - b) :
    let t₂ := if 2 * (k - a) ≤ b then 2 * a + b - k else a + (b + 1) / 2
    ∃ t₃ : ℕ,
      t₂ ≤ t₃ ∧
      a + b + c ≤ min t₃ k + min (t₃ - a) k + min (t₃ - t₂) k ∧
      (t₂ < t₃ → min (t₃ - 1) k + min (t₃ - 1 - a) k + min (t₃ - 1 - t₂) k < a + b + c) ∧
      ((a + t₂ + t₃ : ℕ) : ℤ) = bounceFourEqual (k : ℤ) (a : ℤ) (b : ℤ) (c : ℤ) := by
  dsimp only
  by_cases hb_part : 2 * (k : ℤ) - 2 * (a : ℤ) ≤ (b : ℤ)
  · have hb_nat : 2 * (k - a) ≤ b := by omega
    simp only [hb_nat, ↓reduceIte]
    by_cases hc_case : 4 * (k : ℤ) - 2 * (a : ℤ) - 2 * (b : ℤ) ≤ (c : ℤ)
    · refine ⟨3 * a + 2 * b + c - 3 * k, by omega, by omega, fun _ ↦ by omega, ?_⟩
      rw [bounceFourEqual_part1_case1 hb_part hc_case]; omega
    · have hc_lt : (c : ℤ) < 4 * (k : ℤ) - 2 * (a : ℤ) - 2 * (b : ℤ) := not_le.mp hc_case
      refine ⟨2 * a + b - k + (c + 1) / 2, by omega, by omega, fun _ ↦ by omega, ?_⟩
      rw [bounceFourEqual_part1_case2 hb_part hc_lt, ceil_div_two_eq_ediv]; omega
  · have hb_lt : (b : ℤ) < 2 * (k : ℤ) - 2 * (a : ℤ) := not_le.mp hb_part
    have hb_nat : ¬ (2 * (k - a) ≤ b) := by omega
    simp only [hb_nat, ↓reduceIte]
    by_cases hpar : Even (b : ℤ)
    · obtain ⟨m, hm⟩ := hpar
      have hb_even : b = 2 * m.toNat := by omega
      by_cases hc1 : 6 * (k : ℤ) - 2 * (a : ℤ) - 3 * (b : ℤ) ≤ 2 * (c : ℤ)
      · refine ⟨2 * a + 3 * (b / 2) + c - 2 * k, by omega, by omega, fun _ ↦ by omega, ?_⟩
        rw [bounceFourEqual_part2_case1 hb_lt ⟨m, hm⟩ hc1]; omega
      · have hc1_lt : 2 * (c : ℤ) < 6 * (k : ℤ) - 2 * (a : ℤ) - 3 * (b : ℤ) := not_le.mp hc1
        by_cases hc2 : 6 * (k : ℤ) - 6 * (a : ℤ) - 3 * (b : ℤ) ≤ 2 * (c : ℤ)
        · refine ⟨k + (3 * a + 3 * (b / 2) + c - 3 * k + 1) / 2,
            by omega, by omega, fun _ ↦ by omega, ?_⟩
          rw [bounceFourEqual_part2_case2 hb_lt ⟨m, hm⟩ hc2 hc1_lt, ceil_div_two_eq_ediv]; omega
        · have hc2_lt : 2 * (c : ℤ) < 6 * (k : ℤ) - 6 * (a : ℤ) - 3 * (b : ℤ) := not_le.mp hc2
          refine ⟨a + b / 2 + (c + 2) / 3, by omega, by omega, fun _ ↦ by omega, ?_⟩
          rw [bounceFourEqual_part2_case3 (Int.natCast_nonneg a) hb_lt ⟨m, hm⟩ hc2_lt,
            ceil_div_three_eq_ediv]; omega
    · have hodd : Odd (b : ℤ) := Int.not_even_iff_odd.mp hpar
      obtain ⟨m, hm⟩ := hodd
      have hb_odd : b = 2 * m.toNat + 1 := by omega
      by_cases hc1 : 6 * (k : ℤ) - 2 * (a : ℤ) - 3 * ((b : ℤ) + 1) + 2 ≤ 2 * (c : ℤ)
      · refine ⟨2 * a + 3 * ((b + 1) / 2) + c - 2 * k - 1,
          by omega, by omega, fun _ ↦ by omega, ?_⟩
        rw [bounceFourEqual_part3_case1 hb_lt ⟨m, hm⟩ hc1]; omega
      · have hc1_lt : 2 * (c : ℤ) < 6 * (k : ℤ) - 2 * (a : ℤ) - 3 * ((b : ℤ) + 1) + 2 :=
          not_le.mp hc1
        by_cases hc2 : 6 * (k : ℤ) - 6 * (a : ℤ) - 3 * ((b : ℤ) + 1) + 2 ≤ 2 * (c : ℤ)
        · refine ⟨k + (3 * a + 3 * ((b + 1) / 2) + c - 3 * k) / 2,
            by omega, by omega, fun _ ↦ by omega, ?_⟩
          rw [bounceFourEqual_part3_case2 hb_lt ⟨m, hm⟩ hc2 hc1_lt, ceil_div_two_eq_ediv]; omega
        · have hc2_lt : 2 * (c : ℤ) < 6 * (k : ℤ) - 6 * (a : ℤ) - 3 * ((b : ℤ) + 1) + 2 :=
            not_le.mp hc2
          refine ⟨a + (b + 1) / 2 + (c + 1) / 3, by omega, by omega, fun _ ↦ by omega, ?_⟩
          rw [bounceFourEqual_part3_case3 (Int.natCast_nonneg a) hb_lt ⟨m, hm⟩ hc2_lt,
            ceil_div_three_eq_ediv]; omega

/-- Xin and Zhang's rank-tableau bounce statistic on every $(k, k, k, k)$-Dyck path `D` agrees
with Niu's eight-branch formula `bounceFourEqual k (D.eastRun 0) (D.eastRun 1) (D.eastRun 2)`. -/
theorem kDyckPath_bounce_fourEqual_eq (k : ℕ) (D : KDyckPath ![k, k, k, k]) :
    (D.bounce : ℤ) =
      bounceFourEqual (k : ℤ) (D.eastRun 0 : ℤ) (D.eastRun 1 : ℤ) (D.eastRun 2 : ℤ) := by
  obtain ⟨t₃, ht₂_le, hreach, hprev, hsum⟩ :=
    bounce_fourEqual_arith k (D.eastRun 0) (D.eastRun 1) (D.eastRun 2)
      (eastRun_zero_le_fourEqual k D) (eastRun_one_le_fourEqual k D)
      (eastRun_two_le_fourEqual k D)
  have ht₀ : D.rankTableauTop 0 = 0 := D.rankTableauTop_zero (by decide)
  have ht₁ : D.rankTableauTop 1 = D.eastRun 0 := D.rankTableauTop_one (by decide)
  have ht₂ := rankTableauTop_two_fourEqual k D
  have ht₃ : D.rankTableauTop 3 = t₃ := by
    rw [rankTableauTop_three_eq_iff k D, ht₂]
    exact ⟨ht₂_le, hreach, hprev⟩
  have hbounce :
      D.bounce =
        D.eastRun 0 +
          (if 2 * (k - D.eastRun 0) ≤ D.eastRun 1 then
            2 * D.eastRun 0 + D.eastRun 1 - k
          else
            D.eastRun 0 + (D.eastRun 1 + 1) / 2) +
          t₃ := by
    rw [D.bounce_eq_sum_rankTableauTop, Fin.sum_univ_four, ht₀, ht₁, ht₂, ht₃, Nat.zero_add]
  rw [hbounce]
  exact hsum

end BounceFormula

/-! ### 3. Positive $(k, k, k, k)$-Dyck path witnesses for Section 4 display discrepancies -/

section ErrataWitnesses

/-- Witness on a positive $(2, 2, 2, 2)$-Dyck path ($k = 2 > 0$, $(a, b, c) = (0, 2, 0)$) that
the Part 2 / Part 3 domain inequality $b < 2k - 2a$ holds whereas the displayed condition
$b < 2k - 2$ fails. -/
theorem erratum_sec4_bound_omits_a_witness :
    ∃ D : KDyckPath ![2, 2, 2, 2],
      D.eastRun 0 = 0 ∧ D.eastRun 1 = 2 ∧ D.eastRun 2 = 0 ∧
        (D.eastRun 1 : ℤ) < 2 * (2 : ℤ) - 2 * (D.eastRun 0 : ℤ) ∧
        ¬ ((D.eastRun 1 : ℤ) < 2 * (2 : ℤ) - 2) :=
  ⟨ofFourEqual 2 0 2 0 (by decide) (by decide) (by decide), rfl, rfl, rfl, by decide, by decide⟩

/-- Witness on a positive $(1, 1, 1, 1)$-Dyck path ($k = 1 > 0$, $(a, b, c) = (0, 0, 1)$, lying in
Part 2, Case 3) that `(D.bounce : ℚ) = 1`, whereas the unceiled rational expression
$3a + b + c / 3 = 1 / 3$ does not equal `(D.bounce : ℚ)`. -/
theorem erratum_sec4_case23_missing_ceil_witness :
    ∃ D : KDyckPath ![1, 1, 1, 1],
      D.eastRun 0 = 0 ∧ D.eastRun 1 = 0 ∧ D.eastRun 2 = 1 ∧
        (D.eastRun 1 : ℤ) < 2 * (1 : ℤ) - 2 * (D.eastRun 0 : ℤ) ∧
        Even (D.eastRun 1 : ℤ) ∧
        2 * (D.eastRun 2 : ℤ) <
          6 * (1 : ℤ) - 6 * (D.eastRun 0 : ℤ) - 3 * (D.eastRun 1 : ℤ) ∧
        (D.bounce : ℚ) = 1 ∧
        3 * (D.eastRun 0 : ℚ) + (D.eastRun 1 : ℚ) + (D.eastRun 2 : ℚ) / 3 ≠ (D.bounce : ℚ) := by
  let D := ofFourEqual 1 0 0 1 (by decide) (by decide) (by decide)
  have hev : Even (0 : ℤ) := ⟨0, by decide⟩
  have hbz : (D.bounce : ℤ) = 1 := by
    rw [kDyckPath_bounce_fourEqual_eq 1 D]
    change bounceFourEqual 1 0 0 1 = 1
    rw [bounceFourEqual_part2_case3 (by decide) (by decide) hev (by decide)]; norm_num
  have hbq : (D.bounce : ℚ) = 1 := by exact_mod_cast hbz
  refine ⟨D, rfl, rfl, rfl, by decide, hev, by decide, hbq, ?_⟩
  rw [hbq]; change (3 * (0 : ℚ) + 0 + 1 / 3) ≠ 1; norm_num

/-- Witness on a positive $(2, 2, 2, 2)$-Dyck path ($k = 2 > 0$, $(a, b, c) = (1, 1, 2)$, lying in
Part 3, Case 2) that `(D.bounce : ℚ) = 6`, whereas the unceiled rational expression
$2a + (b + 1) / 2 + k + (3a + 3(b + 1) / 2 + c - 3k - 1) / 2 = 11 / 2$ does not equal
`(D.bounce : ℚ)`. -/
theorem erratum_sec4_case32_missing_ceil_witness :
    ∃ D : KDyckPath ![2, 2, 2, 2],
      D.eastRun 0 = 1 ∧ D.eastRun 1 = 1 ∧ D.eastRun 2 = 2 ∧
        (D.eastRun 1 : ℤ) < 2 * (2 : ℤ) - 2 * (D.eastRun 0 : ℤ) ∧
        Odd (D.eastRun 1 : ℤ) ∧
        6 * (2 : ℤ) - 6 * (D.eastRun 0 : ℤ) - 3 * ((D.eastRun 1 : ℤ) + 1) + 2 ≤
          2 * (D.eastRun 2 : ℤ) ∧
        2 * (D.eastRun 2 : ℤ) <
          6 * (2 : ℤ) - 2 * (D.eastRun 0 : ℤ) - 3 * ((D.eastRun 1 : ℤ) + 1) + 2 ∧
        (D.bounce : ℚ) = 6 ∧
        2 * (D.eastRun 0 : ℚ) + ((D.eastRun 1 : ℚ) + 1) / 2 + (2 : ℚ) +
          (3 * (D.eastRun 0 : ℚ) + 3 * ((D.eastRun 1 : ℚ) + 1) / 2 +
            (D.eastRun 2 : ℚ) - 3 * (2 : ℚ) - 1) / 2 ≠ (D.bounce : ℚ) := by
  let D := ofFourEqual 2 1 1 2 (by decide) (by decide) (by decide)
  have hodd : Odd (1 : ℤ) := ⟨0, by decide⟩
  have hbz : (D.bounce : ℤ) = 6 := by
    rw [kDyckPath_bounce_fourEqual_eq 2 D]
    change bounceFourEqual 2 1 1 2 = 6
    rw [bounceFourEqual_part3_case2 (by decide) hodd (by decide) (by decide)]; norm_num
  have hbq : (D.bounce : ℚ) = 6 := by exact_mod_cast hbz
  refine ⟨D, rfl, rfl, rfl, by decide, hodd, by decide, by decide, hbq, ?_⟩
  rw [hbq]
  change (2 * (1 : ℚ) + ((1 : ℚ) + 1) / 2 + 2 +
    (3 * (1 : ℚ) + 3 * ((1 : ℚ) + 1) / 2 + 2 - 3 * 2 - 1) / 2) ≠ 6
  norm_num

end ErrataWitnesses

end Papers.arxiv_2407_21226
