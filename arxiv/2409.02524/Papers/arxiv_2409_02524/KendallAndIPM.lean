module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Cipolla, Fabio Durastante, Beatrice
   Meini, "Enforcing Katz and PageRank Centrality Measures in Complex Networks",
   arXiv:2409.02524 (v2), https://arxiv.org/abs/2409.02524. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_02524/README.md.
-/

public import Papers.arxiv_2409_02524.Defs
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Real.Sign

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases

/-!
# Kendall's Rank Correlation and PS-IPM Regularized Schur Complements

Formalization of Sections 5.2 (`eq:kendall-tau`) and 5.4 (`eq:schur_IPM`) of
Cipolla–Durastante–Meini (`arXiv:2409.02524v2`) under standard Lean axioms.

Section 5.2 measures rank agreement between target and perturbed centrality scores via Kendall's
$\tau$ coefficient (`Papers.arxiv_2409_02524.kendallTauB`). Section 5.4 establishes symmetry,
positive definiteness, invertibility, quadratic bounds, and uniform eigenvalue/conditioning bounds
independent of active-set diagonal entries $\Theta^{-1} \ge 0$ for the primal-dual regularized
PS-IPM Schur complement $S_{\rho,\delta} = L(Q + \Theta^{-1} + \rho I)^{-1}L^T + \delta I$.

## Main declarations

* `Papers.arxiv_2409_02524.kendallConcordanceDiff`,
  `Papers.arxiv_2409_02524.kendallPairNonTies`,
  `Papers.arxiv_2409_02524.kendallTauB`,
  `Papers.arxiv_2409_02524.kendallTauB_mem_Icc_of_scores`,
  `Papers.arxiv_2409_02524.kendallPairNonTies_eq_of_pairwise_ne`,
  `Papers.arxiv_2409_02524.kendallTauB_eq_div_choose_of_strict`,
  `Papers.arxiv_2409_02524.kendallTauB_eq_half_diff_div_choose_of_strict`,
  `Papers.arxiv_2409_02524.kendallTauB_self`,
  `Papers.arxiv_2409_02524.kendallTauB_eq_one_iff_same_order`,
  `Papers.arxiv_2409_02524.kendallTauB_eq_one_of_centralities_eq`,
  `Papers.arxiv_2409_02524.kendallTauB_katzCentrality_eq_one`,
  `Papers.arxiv_2409_02524.kendallTauB_pageRankVector_eq_one`.
* `Papers.arxiv_2409_02524.schurIPM`,
  `Papers.arxiv_2409_02524.schurIPM_def`,
  `Papers.arxiv_2409_02524.schurIPM_apply`,
  `Papers.arxiv_2409_02524.schurIPM_mulVec`,
  `Papers.arxiv_2409_02524.posDef_innerIPM`,
  `Papers.arxiv_2409_02524.isSymm_innerIPM`,
  `Papers.arxiv_2409_02524.isUnit_innerIPM`,
  `Papers.arxiv_2409_02524.schurIPM_isSymm`,
  `Papers.arxiv_2409_02524.schurIPM_posDef`,
  `Papers.arxiv_2409_02524.isUnit_schurIPM`,
  `Papers.arxiv_2409_02524.schurIPM_eigenvalues_pos`,
  `Papers.arxiv_2409_02524.schurIPM_quadratic_lower`,
  `Papers.arxiv_2409_02524.innerIPM_inv_quadratic_upper`,
  `Papers.arxiv_2409_02524.schurIPM_quadratic_upper`,
  `Papers.arxiv_2409_02524.schurIPM_eigenvalues_mem_Icc`,
  `Papers.arxiv_2409_02524.schurIPM_eigenvalue_ratio_le`.

## Source correspondence

Corresponds to `enforcingcentralities.tex` (`arXiv:2409.02524v2`):
* Section 5.2 (Terms of comparison, `eq:kendall-tau`).
* Section 5.4 (Solution of the QPs, `\label{sec:ipm-solve}`, `eq:schur_IPM`).
-/

public section

namespace Papers.arxiv_2409_02524

open scoped BigOperators Matrix

section KendallTauCorrelation

/-- Ordered concordance-minus-discordance sum `∑ i, ∑ j, sign(x i - x j) * sign(y i - y j)` for
two score vectors `x, y : ι → ℝ`, equal to `2 * (C - D)`. -/
noncomputable def kendallConcordanceDiff {ι : Type*} [Fintype ι] (x y : ι → ℝ) : ℝ :=
  ∑ i : ι, ∑ j : ι, Real.sign (x i - x j) * Real.sign (y i - y j)

/-- Definitional expansion of `kendallConcordanceDiff`. -/
theorem kendallConcordanceDiff_def {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    kendallConcordanceDiff x y =
      ∑ i : ι, ∑ j : ι, Real.sign (x i - x j) * Real.sign (y i - y j) := by rfl

/-- Ordered non-tie pair count `∑ i, ∑ j, (sign(x i - x j)) ^ 2` for a score vector `x : ι → ℝ`.
-/
noncomputable def kendallPairNonTies {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  ∑ i : ι, ∑ j : ι, (Real.sign (x i - x j)) ^ 2

/-- Definitional expansion of `kendallPairNonTies`. -/
theorem kendallPairNonTies_def {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    kendallPairNonTies x = ∑ i : ι, ∑ j : ι, (Real.sign (x i - x j)) ^ 2 := by rfl

/-- Nonnegativity of `kendallPairNonTies`. -/
theorem kendallPairNonTies_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    0 ≤ kendallPairNonTies x := by
  rw [kendallPairNonTies_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Kendall's `τ_B` rank-correlation coefficient (`eq:kendall-tau`) with tie adjustment:
`kendallConcordanceDiff x y / √(kendallPairNonTies x * kendallPairNonTies y)`. -/
noncomputable def kendallTauB {ι : Type*} [Fintype ι] (x y : ι → ℝ) : ℝ :=
  kendallConcordanceDiff x y / Real.sqrt (kendallPairNonTies x * kendallPairNonTies y)

/-- Definitional expansion of `kendallTauB`. -/
theorem kendallTauB_def {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    kendallTauB x y =
      kendallConcordanceDiff x y / Real.sqrt (kendallPairNonTies x * kendallPairNonTies y) := by
  rfl

private lemma sign_sub_sq_eq_one_of_ne {a b : ℝ} (hab : a ≠ b) :
    (Real.sign (a - b)) ^ 2 = 1 := by
  rcases lt_or_gt_of_ne (sub_ne_zero.mpr hab) with hlt | hgt
  · simp [Real.sign_of_neg hlt]
  · simp [Real.sign_of_pos hgt]

private lemma sign_le_zero_iff (t : ℝ) : Real.sign t ≤ 0 ↔ t ≤ 0 := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · rw [Real.sign_of_neg h]
    constructor <;> intro _ <;> linarith
  · simp
  · rw [Real.sign_of_pos h]
    constructor <;> intro _ <;> linarith

/-- For every `n : ℕ`, `2 * Nat.choose n 2 = n * (n - 1)` in `ℝ`. -/
theorem two_mul_choose_two_eq (n : ℕ) :
    (2 : ℝ) * (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  have hnat : ∀ k : ℕ, 2 * Nat.choose k 2 = k * (k - 1) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
      cases k with
      | zero => simp
      | succ m =>
        simp only [Nat.add_one_sub_one]
        ring
  have hcast := congrArg (Nat.cast (R := ℝ)) (hnat n)
  cases n with
  | zero => simp at hcast ⊢
  | succ k =>
    push_cast at hcast ⊢
    simpa [add_sub_cancel_right] using hcast

/-- Unconditional unit interval containment `kendallTauB μ μHat ∈ [-1, 1]` (`eq:kendall-tau`). -/
theorem kendallTauB_mem_Icc_of_scores {ι : Type*} [Fintype ι] (μ μHat : ι → ℝ) :
    kendallTauB μ μHat ∈ Set.Icc (-1 : ℝ) 1 := by
  set num := kendallConcordanceDiff μ μHat
  set nx := kendallPairNonTies μ
  set ny := kendallPairNonTies μHat
  set d := Real.sqrt (nx * ny)
  have hnx : 0 ≤ nx := kendallPairNonTies_nonneg μ
  have hny : 0 ≤ ny := kendallPairNonTies_nonneg μHat
  have hd_nn : 0 ≤ d := Real.sqrt_nonneg _
  rw [kendallTauB_def]
  change num / d ∈ Set.Icc (-1 : ℝ) 1
  by_cases hd0 : d = 0
  · rw [hd0, div_zero]
    exact ⟨by norm_num, by norm_num⟩
  · have hd_pos : 0 < d := lt_of_le_of_ne hd_nn (Ne.symm hd0)
    have hd_sq : d ^ 2 = nx * ny := Real.sq_sqrt (mul_nonneg hnx hny)
    have hcs : num ^ 2 ≤ d ^ 2 := by
      rw [hd_sq]
      have hnum : num = ∑ p : ι × ι,
          Real.sign (μ p.1 - μ p.2) * Real.sign (μHat p.1 - μHat p.2) := by
        rw [Fintype.sum_prod_type]
        rfl
      have hnx' : nx = ∑ p : ι × ι, (Real.sign (μ p.1 - μ p.2)) ^ 2 := by
        rw [Fintype.sum_prod_type]
        rfl
      have hny' : ny = ∑ p : ι × ι, (Real.sign (μHat p.1 - μHat p.2)) ^ 2 := by
        rw [Fintype.sum_prod_type]
        rfl
      rw [hnum, hnx', hny']
      exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι))
        (fun p ↦ Real.sign (μ p.1 - μ p.2)) (fun p ↦ Real.sign (μHat p.1 - μHat p.2))
    have hlo : -d ≤ num := by
      by_contra h
      push Not at h
      nlinarith
    have hhi : num ≤ d := by
      by_contra h
      push Not at h
      nlinarith
    exact ⟨(le_div_iff₀ hd_pos).mpr (by linarith), (div_le_iff₀ hd_pos).mpr (by linarith)⟩

/-- When all entries of `x` are pairwise distinct, the ordered non-tie count equals
`n * (n - 1)` where `n = Fintype.card ι`. -/
theorem kendallPairNonTies_eq_of_pairwise_ne {ι : Type*} [Fintype ι] {x : ι → ℝ}
    (hx : ∀ i j : ι, i ≠ j → x i ≠ x j) :
    kendallPairNonTies x =
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) := by
  classical
  rw [kendallPairNonTies_def]
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · simp
  · have hrow : ∀ i : ι,
        ∑ j : ι, (Real.sign (x i - x j)) ^ 2 = (Fintype.card ι : ℝ) - 1 := by
      intro i
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (Real.sign (x i - x j)) ^ 2)
        (Finset.mem_univ i)]
      have hdiag : (Real.sign (x i - x i)) ^ 2 = 0 := by simp
      have hoff :
          ∑ j ∈ Finset.univ.erase i, (Real.sign (x i - x j)) ^ 2 =
            ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        exact sign_sub_sq_eq_one_of_ne (hx i j (Finset.ne_of_mem_erase hj).symm)
      rw [hdiag, zero_add, hoff, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, nsmul_eq_mul, mul_one,
        Nat.cast_sub (Fintype.card_pos_iff.mpr hNe), Nat.cast_one]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- In the tie-free case (`1 < n`), `kendallTauB x y` equals `kendallConcordanceDiff x y` divided
by `n * (n - 1) = 2 * choose n 2` (`eq:kendall-tau`). -/
theorem kendallTauB_eq_div_choose_of_strict {ι : Type*} [Fintype ι] {x y : ι → ℝ}
    (hcard : 1 < Fintype.card ι) (hx : ∀ i j : ι, i ≠ j → x i ≠ x j)
    (hy : ∀ i j : ι, i ≠ j → y i ≠ y j) :
    kendallTauB x y =
      kendallConcordanceDiff x y /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) := by
  have hnx := kendallPairNonTies_eq_of_pairwise_ne hx
  have hny := kendallPairNonTies_eq_of_pairwise_ne hy
  have hcard_gt : (1 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  have hden_nn : 0 ≤ (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hcard_gt.le)
  rw [kendallTauB_def, hnx, hny, Real.sqrt_mul_self hden_nn]

/-- Equivalent `(C - D) / choose n 2` form of `eq:kendall-tau` in the tie-free case (`1 < n`),
since `kendallConcordanceDiff x y = 2 * (C - D)`. -/
theorem kendallTauB_eq_half_diff_div_choose_of_strict {ι : Type*} [Fintype ι] {x y : ι → ℝ}
    (hcard : 1 < Fintype.card ι) (hx : ∀ i j : ι, i ≠ j → x i ≠ x j)
    (hy : ∀ i j : ι, i ≠ j → y i ≠ y j) :
    kendallTauB x y =
      (kendallConcordanceDiff x y / 2) /
        (Nat.choose (Fintype.card ι) 2 : ℝ) := by
  rw [kendallTauB_eq_div_choose_of_strict hcard hx hy, ← two_mul_choose_two_eq]
  ring

/-- Self-correlation equals `1` for any non-constant score vector `x`. -/
theorem kendallTauB_self {ι : Type*} [Fintype ι] {x : ι → ℝ}
    (hx : 0 < kendallPairNonTies x) : kendallTauB x x = 1 := by
  rw [kendallTauB_def, Real.sqrt_mul_self hx.le]
  have hnum : kendallConcordanceDiff x x = kendallPairNonTies x := by
    rw [kendallConcordanceDiff_def, kendallPairNonTies_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hnum, div_self hx.ne']

/-- For non-constant rankings `x, y`, `kendallTauB x y = 1` holds iff `x` and `y` induce the
exact same weak order (`x i ≤ x j ↔ y i ≤ y j` for all `i, j`). -/
theorem kendallTauB_eq_one_iff_same_order {ι : Type*} [Fintype ι] {x y : ι → ℝ}
    (hx : 0 < kendallPairNonTies x)
    (hy : 0 < kendallPairNonTies y) :
    kendallTauB x y = 1 ↔ ∀ i j : ι, x i ≤ x j ↔ y i ≤ y j := by
  constructor
  · intro htau
    set nx := kendallPairNonTies x
    set ny := kendallPairNonTies y
    set a := Real.sqrt nx
    set b := Real.sqrt ny
    have ha : 0 < a := Real.sqrt_pos.mpr hx
    have hb : 0 < b := Real.sqrt_pos.mpr hy
    have ha2 : a ^ 2 = nx := Real.sq_sqrt hx.le
    have hb2 : b ^ 2 = ny := Real.sq_sqrt hy.le
    have hden : Real.sqrt (nx * ny) = a * b := Real.sqrt_mul hx.le ny
    have hab : 0 < a * b := mul_pos ha hb
    have hdiff : kendallConcordanceDiff x y = a * b := by
      rw [kendallTauB_def, hden, div_eq_one_iff_eq hab.ne'] at htau
      exact htau
    have hsum0 :
        ∑ i : ι, ∑ j : ι,
            (b * Real.sign (x i - x j) - a * Real.sign (y i - y j)) ^ 2 = 0 := by
      have hexp :
          ∑ i : ι, ∑ j : ι,
              (b * Real.sign (x i - x j) - a * Real.sign (y i - y j)) ^ 2 =
            b ^ 2 * nx - 2 * (a * b) * kendallConcordanceDiff x y + a ^ 2 * ny := by
        simp only [nx, ny, kendallPairNonTies_def, kendallConcordanceDiff_def, Finset.mul_sum,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hexp, hdiff, ← ha2, ← hb2]
      ring
    have hrow0 : ∀ i ∈ (Finset.univ : Finset ι),
        ∑ j : ι, (b * Real.sign (x i - x j) - a * Real.sign (y i - y j)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ sq_nonneg _).mp hsum0
    intro i j
    have hij0 : (b * Real.sign (x i - x j) - a * Real.sign (y i - y j)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp
        (hrow0 i (Finset.mem_univ i)) j (Finset.mem_univ j)
    have heq : b * Real.sign (x i - x j) = a * Real.sign (y i - y j) :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp hij0)
    have hx_iff : x i ≤ x j ↔ Real.sign (x i - x j) ≤ 0 := by
      rw [← sub_nonpos, sign_le_zero_iff]
    have hy_iff : y i ≤ y j ↔ Real.sign (y i - y j) ≤ 0 := by
      rw [← sub_nonpos, sign_le_zero_iff]
    rw [hx_iff, hy_iff]
    constructor
    · intro hle
      have h1 : b * Real.sign (x i - x j) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb.le hle
      rw [heq] at h1
      nlinarith
    · intro hle
      have h1 : a * Real.sign (y i - y j) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le hle
      rw [← heq] at h1
      nlinarith
  · intro hord
    have hsign : ∀ i j : ι, Real.sign (x i - x j) = Real.sign (y i - y j) := by
      intro i j
      rcases lt_trichotomy (x i) (x j) with hlt | heq | hgt
      · have hy_lt : y i < y j :=
          not_le.mp fun h ↦ not_le.mpr hlt ((hord j i).mpr h)
        rw [Real.sign_of_neg (sub_neg.mpr hlt), Real.sign_of_neg (sub_neg.mpr hy_lt)]
      · have hy_eq : y i = y j :=
          le_antisymm ((hord i j).mp heq.le) ((hord j i).mp heq.ge)
        rw [heq, hy_eq, sub_self, sub_self]
      · have hy_gt : y j < y i :=
          not_le.mp fun h ↦ not_le.mpr hgt ((hord i j).mpr h)
        rw [Real.sign_of_pos (sub_pos.mpr hgt), Real.sign_of_pos (sub_pos.mpr hy_gt)]
    have hdiff : kendallConcordanceDiff x y = kendallPairNonTies x := by
      rw [kendallConcordanceDiff_def, kendallPairNonTies_def]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hsign i j, sq]
    have hny : kendallPairNonTies y = kendallPairNonTies x := by
      rw [kendallPairNonTies_def, kendallPairNonTies_def]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsign i j]
    rw [kendallTauB_def, hdiff, hny, Real.sqrt_mul_self hx.le, div_self hx.ne']

/-- Exact centrality matching `x = μHat` on a non-constant target yields `kendallTauB x μHat = 1`.
-/
theorem kendallTauB_eq_one_of_centralities_eq {ι : Type*} [Fintype ι] {x μHat : ι → ℝ}
    (hx : x = μHat) (hnt : 0 < kendallPairNonTies μHat) :
    kendallTauB x μHat = 1 := by
  rw [hx]
  exact kendallTauB_self hnt

/-- Enforcing Katz centrality `katzCentrality α (A + Δ) = μHat` yields `kendallTauB = 1`. -/
theorem kendallTauB_katzCentrality_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ℝ} {A Δ : Matrix ι ι ℝ} {μHat : ι → ℝ}
    (hkatz : katzCentrality α (A + Δ) = μHat)
    (hnt : 0 < kendallPairNonTies μHat) :
    kendallTauB (katzCentrality α (A + Δ)) μHat = 1 :=
  kendallTauB_eq_one_of_centralities_eq hkatz hnt

/-- Enforcing PageRank centrality `pageRankVector α (A + Δ) v = πHat` yields `kendallTauB = 1`. -/
theorem kendallTauB_pageRankVector_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ℝ} {A Δ : Matrix ι ι ℝ} {v πHat : ι → ℝ}
    (hpr : pageRankVector α (A + Δ) v = πHat)
    (hnt : 0 < kendallPairNonTies πHat) :
    kendallTauB (pageRankVector α (A + Δ) v) πHat = 1 :=
  kendallTauB_eq_one_of_centralities_eq hpr hnt

/-- Concrete witness on `Fin 3` verifying `kendallTauB_eq_half_diff_div_choose_of_strict` for a
rank reversal (`kendallTauB = -1/3 ∈ [-1, 1]`). -/
theorem kendall_reversal_fin3_witness :
    kendallTauB (![1, 2, 3] : Fin 3 → ℝ) (![3, 1, 2] : Fin 3 → ℝ) = -1 / 3 ∧
      kendallTauB (![1, 2, 3] : Fin 3 → ℝ) (![3, 1, 2] : Fin 3 → ℝ) ∈
        Set.Icc (-1 : ℝ) 1 := by
  have hx : ∀ i j : Fin 3, i ≠ j → (![1, 2, 3] : Fin 3 → ℝ) i ≠ ![1, 2, 3] j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hy : ∀ i j : Fin 3, i ≠ j → (![3, 1, 2] : Fin 3 → ℝ) i ≠ ![3, 1, 2] j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hval :
      kendallTauB (![1, 2, 3] : Fin 3 → ℝ) (![3, 1, 2] : Fin 3 → ℝ) =
        -1 / 3 := by
    rw [kendallTauB_eq_half_diff_div_choose_of_strict (by norm_num) hx hy,
      kendallConcordanceDiff_def]
    simp [Fin.sum_univ_three, Real.sign_of_neg, Real.sign_of_pos]
    ring
  exact ⟨hval, kendallTauB_mem_Icc_of_scores _ _⟩

end KendallTauCorrelation

section SchurComplementIPM

/-- Primal-dual regularized PS-IPM Schur complement matrix
`S_{ρ,δ} = L (Q + diag(θInv) + ρ I)⁻¹ Lᵀ + δ I` (`eq:schur_IPM`). -/
noncomputable def schurIPM {m n : Type*} [Fintype n] [DecidableEq n] [DecidableEq m]
    (L : Matrix m n ℝ) (Q : Matrix n n ℝ) (θInv : n → ℝ) (ρ δ : ℝ) : Matrix m m ℝ :=
  L * (Q + Matrix.diagonal θInv + ρ • (1 : Matrix n n ℝ))⁻¹ * Lᵀ + δ • (1 : Matrix m m ℝ)

/-- Definitional expansion of `schurIPM`. -/
theorem schurIPM_def {m n : Type*} [Fintype n] [DecidableEq n] [DecidableEq m]
    (L : Matrix m n ℝ) (Q : Matrix n n ℝ) (θInv : n → ℝ) (ρ δ : ℝ) :
    schurIPM L Q θInv ρ δ =
      L * (Q + Matrix.diagonal θInv + ρ • (1 : Matrix n n ℝ))⁻¹ * Lᵀ +
        δ • (1 : Matrix m m ℝ) := by rfl

/-- Entrywise evaluation of `schurIPM`. -/
@[simp]
theorem schurIPM_apply {m n : Type*} [Fintype n] [DecidableEq n] [DecidableEq m]
    (L : Matrix m n ℝ) (Q : Matrix n n ℝ) (θInv : n → ℝ) (ρ δ : ℝ) (i j : m) :
    schurIPM L Q θInv ρ δ i j =
      (L * (Q + Matrix.diagonal θInv + ρ • (1 : Matrix n n ℝ))⁻¹ * Lᵀ) i j +
        if i = j then δ else 0 := by
  simp [schurIPM_def, Matrix.one_apply]

/-- Action of `schurIPM` on a vector `y : m → ℝ`. -/
theorem schurIPM_mulVec {m n : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (L : Matrix m n ℝ) (Q : Matrix n n ℝ) (θInv : n → ℝ) (ρ δ : ℝ) (y : m → ℝ) :
    schurIPM L Q θInv ρ δ *ᵥ y =
      L *ᵥ ((Q + Matrix.diagonal θInv + ρ • (1 : Matrix n n ℝ))⁻¹ *ᵥ (Lᵀ *ᵥ y)) + δ • y := by
  rw [schurIPM_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Symmetry of the regularized inner matrix `Q + diag(θInv) + ρ I` whenever `Q` is symmetric. -/
theorem isSymm_innerIPM {n : Type*} [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (θInv : n → ℝ) (ρ : ℝ) :
    (Q + Matrix.diagonal θInv + ρ • (1 : Matrix n n ℝ)).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_add, hQ.eq,
    Matrix.diagonal_transpose, Matrix.transpose_smul, Matrix.transpose_one]

/-- The regularized inner matrix `Q + diag(θInv) + ρ I` is strictly positive definite whenever
`Q` is positive semidefinite, `θInv ≥ 0`, and `ρ > 0`. -/
theorem posDef_innerIPM {n : Type*} [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) {θInv : n → ℝ} (hθ : ∀ i, 0 ≤ θInv i)
    {ρ : ℝ} (hρ : 0 < ρ) :
    (Q + Matrix.diagonal θInv + ρ • (1 : Matrix n n ℝ)).PosDef := by
  exact Matrix.PosDef.posSemidef_add (hQ.add (Matrix.PosSemidef.diagonal hθ))
    (Matrix.PosDef.one.smul hρ)

/-- Invertibility (`IsUnit`) of the regularized inner matrix `Q + diag(θInv) + ρ I`. -/
theorem isUnit_innerIPM {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) {θInv : n → ℝ} (hθ : ∀ i, 0 ≤ θInv i)
    {ρ : ℝ} (hρ : 0 < ρ) :
    IsUnit (Q + Matrix.diagonal θInv + ρ • (1 : Matrix n n ℝ)) :=
  (posDef_innerIPM hQ hθ hρ).isUnit

/-- Symmetry of `schurIPM` whenever `Q` is symmetric. -/
theorem schurIPM_isSymm {m n : Type*} [Fintype n] [DecidableEq n] [DecidableEq m]
    (L : Matrix m n ℝ) {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (θInv : n → ℝ) (ρ δ : ℝ) :
    (schurIPM L Q θInv ρ δ).IsSymm := by
  have hinner := isSymm_innerIPM hQ θInv ρ
  rw [Matrix.IsSymm, schurIPM_def, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv,
    hinner.eq, Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_assoc]

/-- The PS-IPM Schur complement `schurIPM L Q θInv ρ δ` is unconditionally positive definite for
any `L : Matrix m n ℝ` whenever `Q.PosSemidef`, `∀ i, 0 ≤ θInv i`, `0 < ρ`, and `0 < δ`. -/
theorem schurIPM_posDef {m n : Type*} [Fintype n] [DecidableEq n] [Finite m] [DecidableEq m]
    (L : Matrix m n ℝ) {Q : Matrix n n ℝ} (hQ : Q.PosSemidef)
    {θInv : n → ℝ} (hθ : ∀ i, 0 ≤ θInv i) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    (schurIPM L Q θInv ρ δ).PosDef := by
  have hM : (Q + Matrix.diagonal θInv + ρ • (1 : Matrix n n ℝ)).PosDef :=
    posDef_innerIPM hQ hθ hρ
  have hcong :
      (L * (Q + Matrix.diagonal θInv + ρ • (1 : Matrix n n ℝ))⁻¹ * Lᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hM.inv.posSemidef.mul_mul_conjTranspose_same L
  rw [schurIPM_def]
  exact Matrix.PosDef.posSemidef_add hcong (Matrix.PosDef.one.smul hδ)

/-- Invertibility (`IsUnit`) of `schurIPM L Q θInv ρ δ` when `Q.PosSemidef`, `θInv ≥ 0`, `ρ > 0`,
and `δ > 0`. -/
theorem isUnit_schurIPM {m n : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (L : Matrix m n ℝ) {Q : Matrix n n ℝ} (hQ : Q.PosSemidef)
    {θInv : n → ℝ} (hθ : ∀ i, 0 ≤ θInv i) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    IsUnit (schurIPM L Q θInv ρ δ) :=
  (schurIPM_posDef L hQ hθ hρ hδ).isUnit

/-- All eigenvalues of `schurIPM L Q θInv ρ δ` are strictly positive. -/
theorem schurIPM_eigenvalues_pos {m n : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (L : Matrix m n ℝ) {Q : Matrix n n ℝ} (hQ : Q.PosSemidef)
    {θInv : n → ℝ} (hθ : ∀ i, 0 ≤ θInv i) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (i : m) :
    0 < (schurIPM_posDef L hQ hθ hρ hδ).isHermitian.eigenvalues i :=
  (schurIPM_posDef L hQ hθ hρ hδ).isHermitian.posDef_iff_eigenvalues_pos.mp
    (schurIPM_posDef L hQ hθ hρ hδ) i

/-- Quadratic lower bound `δ * (y ⬝ᵥ y) ≤ y ⬝ᵥ (schurIPM L Q θInv ρ δ *ᵥ y)`. -/
theorem schurIPM_quadratic_lower {m n : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (L : Matrix m n ℝ) {Q : Matrix n n ℝ} (hQ : Q.PosSemidef)
    {θInv : n → ℝ} (hθ : ∀ i, 0 ≤ θInv i) {ρ : ℝ} (hρ : 0 < ρ) (δ : ℝ) (y : m → ℝ) :
    δ * (y ⬝ᵥ y) ≤ y ⬝ᵥ (schurIPM L Q θInv ρ δ *ᵥ y) := by
  have hMinv : (Q + Matrix.diagonal θInv + ρ • (1 : Matrix n n ℝ))⁻¹.PosSemidef :=
    (posDef_innerIPM hQ hθ hρ).inv.posSemidef
  have hquad :
      0 ≤ (Lᵀ *ᵥ y) ⬝ᵥ ((Q + Matrix.diagonal θInv + ρ • (1 : Matrix n n ℝ))⁻¹ *ᵥ (Lᵀ *ᵥ y)) := by
    simpa only [star_trivial] using hMinv.dotProduct_mulVec_nonneg (Lᵀ *ᵥ y)
  have hdot :
      y ⬝ᵥ (L *ᵥ ((Q + Matrix.diagonal θInv + ρ • (1 : Matrix n n ℝ))⁻¹ *ᵥ (Lᵀ *ᵥ y))) =
        (Lᵀ *ᵥ y) ⬝ᵥ ((Q + Matrix.diagonal θInv + ρ • (1 : Matrix n n ℝ))⁻¹ *ᵥ (Lᵀ *ᵥ y)) := by
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  rw [schurIPM_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, hdot]
  exact le_add_of_nonneg_left hquad

/-- Uniform quadratic upper bound for the inverse inner matrix:
`v ⬝ᵥ ((Q + diag(θInv) + ρ I)⁻¹ *ᵥ v) ≤ ρ⁻¹ * (v ⬝ᵥ v)` independent of `θInv ≥ 0`. -/
theorem innerIPM_inv_quadratic_upper {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) {θInv : n → ℝ} (hθ : ∀ i, 0 ≤ θInv i)
    {ρ : ℝ} (hρ : 0 < ρ) (v : n → ℝ) :
    v ⬝ᵥ ((Q + Matrix.diagonal θInv + ρ • (1 : Matrix n n ℝ))⁻¹ *ᵥ v) ≤
      ρ⁻¹ * (v ⬝ᵥ v) := by
  set M := Q + Matrix.diagonal θInv + ρ • (1 : Matrix n n ℝ)
  set u := M⁻¹ *ᵥ v
  have hM : M.PosDef := posDef_innerIPM hQ hθ hρ
  have hMu : M *ᵥ u = v := by
    have hmul : M * M⁻¹ = 1 :=
      Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)
    rw [show u = M⁻¹ *ᵥ v from rfl, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  have hlow : ρ * (u ⬝ᵥ u) ≤ u ⬝ᵥ v := by
    have hQnn : 0 ≤ u ⬝ᵥ (Q *ᵥ u) := by
      simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg u
    have hDnn : 0 ≤ u ⬝ᵥ (Matrix.diagonal θInv *ᵥ u) := by
      simpa only [star_trivial] using (Matrix.PosSemidef.diagonal hθ).dotProduct_mulVec_nonneg u
    have hexp :
        u ⬝ᵥ (M *ᵥ u) =
          u ⬝ᵥ (Q *ᵥ u) + u ⬝ᵥ (Matrix.diagonal θInv *ᵥ u) + ρ * (u ⬝ᵥ u) := by
      simp only [M, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
    rw [← hMu, hexp]
    linarith
  have hv_nn : 0 ≤ v ⬝ᵥ v := by
    simpa only [dotProduct, ← sq] using Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i)
  rw [dotProduct_comm v u]
  rcases le_or_gt (u ⬝ᵥ v) 0 with huv_le | huv_pos
  · exact huv_le.trans (mul_nonneg (inv_nonneg.mpr hρ.le) hv_nn)
  · have hcs : (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
      simpa only [dotProduct, ← sq] using
        Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n) u v
    have hmul_le : ρ * ((u ⬝ᵥ v) * (u ⬝ᵥ v)) ≤ (u ⬝ᵥ v) * (v ⬝ᵥ v) := by
      calc ρ * ((u ⬝ᵥ v) * (u ⬝ᵥ v))
          = ρ * (u ⬝ᵥ v) ^ 2 := by ring
        _ ≤ ρ * ((u ⬝ᵥ u) * (v ⬝ᵥ v)) := mul_le_mul_of_nonneg_left hcs hρ.le
        _ = (ρ * (u ⬝ᵥ u)) * (v ⬝ᵥ v) := by ring
        _ ≤ (u ⬝ᵥ v) * (v ⬝ᵥ v) := mul_le_mul_of_nonneg_right hlow hv_nn
    have hρuv : ρ * (u ⬝ᵥ v) ≤ v ⬝ᵥ v := by
      have h1 : (ρ * (u ⬝ᵥ v)) * (u ⬝ᵥ v) ≤ (v ⬝ᵥ v) * (u ⬝ᵥ v) := by linarith
      exact le_of_mul_le_mul_right h1 huv_pos
    exact (le_inv_mul_iff₀ hρ).mpr hρuv

private lemma frobeniusNorm_transpose {m n : Type*} [Fintype m] [Fintype n] (L : Matrix m n ℝ) :
    frobeniusNorm Lᵀ = frobeniusNorm L := by
  rw [frobeniusNorm_def, frobeniusNorm_def]
  refine congrArg Real.sqrt ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp

private lemma vecL2Norm_sq_eq_dotProduct {k : Type*} [Fintype k] (w : k → ℝ) :
    Matrix.vecL2Norm w ^ 2 = w ⬝ᵥ w := by
  rw [vecL2Norm_sq_eq_sum_sq]
  simp [dotProduct, sq]

/-- Quadratic upper bound `y ⬝ᵥ (schurIPM L Q θInv ρ δ *ᵥ y) ≤ (ρ⁻¹ * ‖L‖_F^2 + δ) * (y ⬝ᵥ y)`
independent of `θInv ≥ 0`. -/
theorem schurIPM_quadratic_upper {m n : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (L : Matrix m n ℝ) {Q : Matrix n n ℝ} (hQ : Q.PosSemidef)
    {θInv : n → ℝ} (hθ : ∀ i, 0 ≤ θInv i) {ρ : ℝ} (hρ : 0 < ρ) (δ : ℝ) (y : m → ℝ) :
    y ⬝ᵥ (schurIPM L Q θInv ρ δ *ᵥ y) ≤
      (ρ⁻¹ * frobeniusNorm L ^ 2 + δ) * (y ⬝ᵥ y) := by
  have hdot :
      y ⬝ᵥ (L *ᵥ ((Q + Matrix.diagonal θInv + ρ • (1 : Matrix n n ℝ))⁻¹ *ᵥ (Lᵀ *ᵥ y))) =
        (Lᵀ *ᵥ y) ⬝ᵥ ((Q + Matrix.diagonal θInv + ρ • (1 : Matrix n n ℝ))⁻¹ *ᵥ (Lᵀ *ᵥ y)) := by
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  have hinv :
      (Lᵀ *ᵥ y) ⬝ᵥ ((Q + Matrix.diagonal θInv + ρ • (1 : Matrix n n ℝ))⁻¹ *ᵥ (Lᵀ *ᵥ y)) ≤
        ρ⁻¹ * ((Lᵀ *ᵥ y) ⬝ᵥ (Lᵀ *ᵥ y)) :=
    innerIPM_inv_quadratic_upper hQ hθ hρ (Lᵀ *ᵥ y)
  have hL : (Lᵀ *ᵥ y) ⬝ᵥ (Lᵀ *ᵥ y) ≤ frobeniusNorm L ^ 2 * (y ⬝ᵥ y) := by
    have hnorm := vecL2Norm_mulVec_le_frobeniusNorm Lᵀ y
    rw [frobeniusNorm_transpose] at hnorm
    have hsq : Matrix.vecL2Norm (Lᵀ *ᵥ y) ^ 2 ≤ (frobeniusNorm L * Matrix.vecL2Norm y) ^ 2 :=
      pow_le_pow_left₀ (Matrix.vecL2Norm_nonneg _) hnorm 2
    rw [mul_pow, vecL2Norm_sq_eq_dotProduct, vecL2Norm_sq_eq_dotProduct] at hsq
    exact hsq
  have hbound :
      ρ⁻¹ * ((Lᵀ *ᵥ y) ⬝ᵥ (Lᵀ *ᵥ y)) ≤ ρ⁻¹ * (frobeniusNorm L ^ 2 * (y ⬝ᵥ y)) :=
    mul_le_mul_of_nonneg_left hL (inv_nonneg.mpr hρ.le)
  rw [schurIPM_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, hdot]
  calc (Lᵀ *ᵥ y) ⬝ᵥ ((Q + Matrix.diagonal θInv + ρ • (1 : Matrix n n ℝ))⁻¹ *ᵥ (Lᵀ *ᵥ y)) +
        δ * (y ⬝ᵥ y)
      ≤ ρ⁻¹ * (frobeniusNorm L ^ 2 * (y ⬝ᵥ y)) + δ * (y ⬝ᵥ y) :=
        add_le_add (hinv.trans hbound) le_rfl
    _ = (ρ⁻¹ * frobeniusNorm L ^ 2 + δ) * (y ⬝ᵥ y) := by ring

/-- Uniform spectral enclosure for `schurIPM`: every eigenvalue lies in `[δ, ρ⁻¹ ‖L‖_F^2 + δ]`,
independent of the active-set diagonal entries `θInv ≥ 0` (`eq:schur_IPM`). -/
theorem schurIPM_eigenvalues_mem_Icc {m n : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (L : Matrix m n ℝ) {Q : Matrix n n ℝ} (hQ : Q.PosSemidef)
    {θInv : n → ℝ} (hθ : ∀ i, 0 ≤ θInv i) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (i : m) :
    (schurIPM_posDef L hQ hθ hρ hδ).isHermitian.eigenvalues i ∈
      Set.Icc δ (ρ⁻¹ * frobeniusNorm L ^ 2 + δ) := by
  set hS := (schurIPM_posDef L hQ hθ hρ hδ).isHermitian
  set y : m → ℝ := ⇑(hS.eigenvectorBasis i)
  have hy_norm : y ⬝ᵥ y = 1 := by
    have h1 : star y ⬝ᵥ y = inner ℝ (hS.eigenvectorBasis i) (hS.eigenvectorBasis i) :=
      (EuclideanSpace.inner_eq_star_dotProduct (hS.eigenvectorBasis i)
        (hS.eigenvectorBasis i)).symm
    rw [star_trivial] at h1
    rw [h1, real_inner_self_eq_norm_sq, hS.eigenvectorBasis.orthonormal.1 i, one_pow]
  have heig : hS.eigenvalues i = y ⬝ᵥ (schurIPM L Q θInv ρ δ *ᵥ y) := by
    simpa [y, star_trivial, RCLike.re_to_real] using hS.eigenvalues_eq i
  refine ⟨?_, ?_⟩
  · have hlow := schurIPM_quadratic_lower L hQ hθ hρ δ y
    rwa [hy_norm, mul_one, ← heig] at hlow
  · have hup := schurIPM_quadratic_upper L hQ hθ hρ δ y
    rwa [hy_norm, mul_one, ← heig] at hup

/-- Uniform condition-number bound for `schurIPM`: for `ρ > 0` and `δ > 0`, every eigenvalue ratio
satisfies `λ_i / λ_j ≤ 1 + ‖L‖_F^2 / (ρ δ)` independently of `θInv ≥ 0` (`eq:schur_IPM`). -/
theorem schurIPM_eigenvalue_ratio_le {m n : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (L : Matrix m n ℝ) {Q : Matrix n n ℝ} (hQ : Q.PosSemidef)
    {θInv : n → ℝ} (hθ : ∀ i, 0 ≤ θInv i) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (i j : m) :
    (schurIPM_posDef L hQ hθ hρ hδ).isHermitian.eigenvalues i /
        (schurIPM_posDef L hQ hθ hρ hδ).isHermitian.eigenvalues j ≤
      1 + frobeniusNorm L ^ 2 / (ρ * δ) := by
  have hi := schurIPM_eigenvalues_mem_Icc L hQ hθ hρ hδ i
  have hj := schurIPM_eigenvalues_mem_Icc L hQ hθ hρ hδ j
  have hdiv :
      (schurIPM_posDef L hQ hθ hρ hδ).isHermitian.eigenvalues i /
          (schurIPM_posDef L hQ hθ hρ hδ).isHermitian.eigenvalues j ≤
        (ρ⁻¹ * frobeniusNorm L ^ 2 + δ) / δ :=
    div_le_div₀ (by positivity) hi.2 hδ hj.1
  have hEq : (ρ⁻¹ * frobeniusNorm L ^ 2 + δ) / δ = 1 + frobeniusNorm L ^ 2 / (ρ * δ) := by
    field_simp [hρ.ne', hδ.ne']
    ring
  exact hdiv.trans_eq hEq

/-- Non-vacuity witness on `Fin 2` with degenerate active-set diagonal `θInv = ![0, 10^10]`
and `Q = 0`: `schurIPM` stays positive definite with uniform spectral enclosure
`[δ, ρ⁻¹ ‖I‖_F^2 + δ]`. -/
theorem schurIPM_degenerate_theta_witness :
    let L : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 0
    let θInv : Fin 2 → ℝ := ![0, (10 : ℝ) ^ 10]
    (schurIPM L Q θInv 1 1).PosDef ∧
      ∃ hS : (schurIPM L Q θInv 1 1).IsHermitian,
        ∀ i : Fin 2, hS.eigenvalues i ∈ Set.Icc (1 : ℝ) (1⁻¹ * frobeniusNorm L ^ 2 + 1) := by
  have hθ : ∀ k : Fin 2, 0 ≤ (![0, (10 : ℝ) ^ 10] : Fin 2 → ℝ) k := by
    intro k
    fin_cases k <;> norm_num
  have hpd := schurIPM_posDef (1 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.PosSemidef.zero hθ
    one_pos one_pos
  exact ⟨hpd, hpd.isHermitian, fun i ↦
    schurIPM_eigenvalues_mem_Icc (1 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.PosSemidef.zero hθ
      one_pos one_pos i⟩

end SchurComplementIPM

end Papers.arxiv_2409_02524
