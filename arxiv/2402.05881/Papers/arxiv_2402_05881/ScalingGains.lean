module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Golsa Ghiaasi, Bruno
   Clerckx, "Localized and Distributed Beyond Diagonal Reconfigurable Intelligent Surfaces with
   Lossy Interconnections: Modeling and Optimization", arXiv:2402.05881 (v1),
   https://arxiv.org/abs/2402.05881v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2402_05881.RayleighScaling

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Generalized Mean Bounds and BD-RIS Scaling Gain Analysis

This module formalizes Section III Proposition 1 and Subsections III-A
through III-D (`main.tex` lines 305–546) of Nerini, Ghiaasi, and
Clerckx (`arXiv:2402.05881v1`) under standard Lean axioms, bridged directly to the measure-theoretic
Rayleigh expected received power integrals in `Papers.arxiv_2402_05881.RayleighScaling`.

## Main declarations

- `Papers.arxiv_2402_05881.generalizedMean`, `Papers.arxiv_2402_05881.hadamardProd`,
  `Papers.arxiv_2402_05881.vecMin`: generalized power mean $M_p(\boldsymbol{\xi})$, Hadamard
  product, and vector minimum.
- `Papers.arxiv_2402_05881.generalizedMean_neg_bounds_of_distinct`,
  `Papers.arxiv_2402_05881.prop1_counterexample_neg_p`: sharp repaired bounds
  $\min(\boldsymbol{\xi}) < M_{-p}(\boldsymbol{\xi}) < N^{1/p}\min(\boldsymbol{\xi})$ for
  $N \ge 2$ and $p > 0$, alongside a counterexample at $p < 0$.
- `Papers.arxiv_2402_05881.expected_locSC_power_eq_scalingLocSCPower`,
  `Papers.arxiv_2402_05881.expected_locFC_power_eq_scalingLocFCPower`,
  `Papers.arxiv_2402_05881.expected_disSC_power_eq_scalingDisSCPower`,
  `Papers.arxiv_2402_05881.expected_disFC_power_eq_scalingDisFCPower`,
  `Papers.arxiv_2402_05881.gainLoc_eq_expected_power_ratio`,
  `Papers.arxiv_2402_05881.gainDis_eq_expected_power_ratio`,
  `Papers.arxiv_2402_05881.gainSC_eq_expected_power_ratio`,
  `Papers.arxiv_2402_05881.gainFC_eq_expected_power_ratio`: exact bridges between the Bochner
  Rayleigh expectations and `gainLoc`, `gainDis`, `gainSC`, `gainFC`.
- `Papers.arxiv_2402_05881.gainLoc`, `Papers.arxiv_2402_05881.one_le_gainLoc`,
  `Papers.arxiv_2402_05881.gainLoc_lt_sixteen_div_pi_sq`,
  `Papers.arxiv_2402_05881.sixteen_div_pi_sq_lt`: localized gain
  $1 \le \mathcal{G}^{\mathrm{Loc}} < \frac{16}{\pi^2} < 1.622$.
- `Papers.arxiv_2402_05881.gainDis`, `Papers.arxiv_2402_05881.gainDis_gt_generalizedMean`,
  `Papers.arxiv_2402_05881.one_le_gainDis`, `Papers.arxiv_2402_05881.gainDis_gt_min_bound`:
  distributed BD-RIS gain bounds.
- `Papers.arxiv_2402_05881.gainSC`, `Papers.arxiv_2402_05881.gainSCApprox`,
  `Papers.arxiv_2402_05881.gainSC_gt_lb`, `Papers.arxiv_2402_05881.gainSC_lt_ub`,
  `Papers.arxiv_2402_05881.gainSCApprox_gt_lb`, `Papers.arxiv_2402_05881.gainSCApprox_le_ub`,
  `Papers.arxiv_2402_05881.gainSCApprox_lt_ub_of_exists_ne`,
  `Papers.arxiv_2402_05881.gainSCApprox_gt_one_of_sufficient`,
  `Papers.arxiv_2402_05881.vecMin_hadamardProd_lt_of_one_lt_gainSCApprox`:
  distributed-over-localized single-connected gain bounds and sufficient/necessary conditions.
- `Papers.arxiv_2402_05881.gainFC`, `Papers.arxiv_2402_05881.gainFC_eq`,
  `Papers.arxiv_2402_05881.gainSCApprox_le_gainFC`,
  `Papers.arxiv_2402_05881.gainSC_lt_sixteen_div_pi_sq_mul_gainFC`,
  `Papers.arxiv_2402_05881.gainFC_lt_gainSC_counterexample`,
  `Papers.arxiv_2402_05881.gainFC_gt_lb`, `Papers.arxiv_2402_05881.gainFC_le_ub`,
  `Papers.arxiv_2402_05881.gainFC_lt_ub_of_exists_ne`,
  `Papers.arxiv_2402_05881.gainFC_gt_one_of_sufficient`,
  `Papers.arxiv_2402_05881.vecMin_mul_vecMin_lt_of_one_lt_gainFC`: distributed-over-localized
  fully-connected gain, repaired comparison against $\tilde{\mathcal{G}}^{\mathrm{SC}}$ and
  $\mathcal{G}^{\mathrm{SC}}$, counterexample to $\mathcal{G}^{\mathrm{FC}} \ge
  \mathcal{G}^{\mathrm{SC}}$, and relaxed sufficient/necessary conditions.

## Source correspondence

- `main.tex` (`arXiv:2402.05881v1`):
  - Section III Proposition 1 (`\label{pro:bounds}`, lines 309–323):
    `generalizedMean`, `vecMin`, `generalizedMean_neg_bounds_of_distinct`,
    `prop1_counterexample_neg_p`.
  - Section III-A (`\label{sec:G-Loc}`, lines 325–337):
    `gainLoc`, `gainLoc_eq_power_ratio`, `gainLoc_eq_expected_power_ratio`, `one_le_gainLoc`,
    `gainLoc_lt_sixteen_div_pi_sq`, `sixteen_div_pi_sq_lt`.
  - Section III-B (`\eqref{eq:P-Dis-SC-UB}`, `\eqref{eq:G-Dis-LB}`, lines 338–366):
    `gainDis`, `gainDis_eq_expected_power_ratio`, `scalingDisSCPower_lt_sq`,
    `gainDis_gt_generalizedMean`, `one_le_gainDis`, `gainDis_gt_min_bound`.
  - Section III-C (`\eqref{eq:G-SC-LB}`–`\eqref{eq:G-SC-approx}`, lines 441–501):
    `gainSC`, `gainSC_eq_expected_power_ratio`, `gainSCApprox`, `gainSC_gt_lb`, `gainSC_lt_ub`,
    `gainSCApprox_gt_lb`, `gainSCApprox_le_ub`, `gainSCApprox_lt_ub_of_exists_ne`,
    `gainSCApprox_gt_one_of_sufficient`, `vecMin_hadamardProd_lt_of_one_lt_gainSCApprox`.
  - Section III-D (lines 512–536):
    `gainFC`, `gainFC_eq_expected_power_ratio`, `gainFC_eq`, `gainSCApprox_le_gainFC`,
    `gainSC_lt_sixteen_div_pi_sq_mul_gainFC`, `gainFC_lt_gainSC_counterexample`,
    `gainFC_gt_lb`, `gainFC_le_ub`, `gainFC_lt_ub_of_exists_ne`,
    `gainFC_gt_one_of_sufficient`, `vecMin_mul_vecMin_lt_of_one_lt_gainFC`,
    `sufficient_gainSCApprox_implies_sufficient_gainFC`,
    `necessary_gainSCApprox_implies_necessary_gainFC`.

## Formalization Notes

1. Proposition 1 (lines 309–313) states $\min(\boldsymbol{\xi}) < M_{-p}(\boldsymbol{\xi}) <
   N^{1/p}\min(\boldsymbol{\xi})$ for $p \in \mathbb{R}_*$ and $N$ distinct positive entries,
   allowing $p < 0$ where the upper bound fails (`prop1_counterexample_neg_p`; repaired under
   $p > 0$ and the standing BD-RIS array assumption $N \ge 2$ in
   `generalizedMean_neg_bounds_of_distinct`).
2. Section III-D (line 523) writes $\mathcal{G}^{\mathrm{FC}} \ge \mathcal{G}^{\mathrm{SC}}$ by
   Cauchy–Schwarz; Cauchy–Schwarz applies to the generalized-mean approximation
   $\tilde{\mathcal{G}}^{\mathrm{SC}} \le \mathcal{G}^{\mathrm{FC}}$ (`gainSCApprox_le_gainFC`),
   whereas for the exact gain $\mathcal{G}^{\mathrm{SC}}$ one can have
   $\mathcal{G}^{\mathrm{FC}} < \mathcal{G}^{\mathrm{SC}}$ (`gainFC_lt_gainSC_counterexample`),
   with global upper bound $\mathcal{G}^{\mathrm{SC}} < \frac{16}{\pi^2}\mathcal{G}^{\mathrm{FC}}$
   (`gainSC_lt_sixteen_div_pi_sq_mul_gainFC`).
-/

public section
noncomputable section
namespace Papers.arxiv_2402_05881

/-! ### Generalized Mean, Hadamard Product, Vector Minimum, and Proposition 1 -/

/-- Generalized power mean $M_p(\boldsymbol{\xi}) =
\left(\frac{1}{N} \sum_{n=1}^N [\boldsymbol{\xi}]_n^p\right)^{1/p}$. -/
@[expose] def generalizedMean {N : ℕ} (p : ℝ) (ξ : Fin N → ℝ) : ℝ :=
  ((∑ n : Fin N, ξ n ^ p) / (N : ℝ)) ^ (1 / p)
theorem generalizedMean_def {N : ℕ} (p : ℝ) (ξ : Fin N → ℝ) :
    generalizedMean p ξ = ((∑ n : Fin N, ξ n ^ p) / (N : ℝ)) ^ (1 / p) := rfl

/-- Elementwise Hadamard product $\mathbf{a} \odot \mathbf{b}$. -/
@[expose] def hadamardProd {N : ℕ} (a b : Fin N → ℝ) : Fin N → ℝ := fun n ↦ a n * b n
theorem hadamardProd_def {N : ℕ} (a b : Fin N → ℝ) : hadamardProd a b = fun n ↦ a n * b n := rfl
@[simp] theorem hadamardProd_apply {N : ℕ} (a b : Fin N → ℝ) (n : Fin N) :
    hadamardProd a b n = a n * b n := rfl

/-- Minimum entry $\min(\boldsymbol{\xi})$ of a nonempty vector. -/
@[expose] def vecMin {N : ℕ} [NeZero N] (ξ : Fin N → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty ξ
theorem vecMin_def {N : ℕ} [NeZero N] (ξ : Fin N → ℝ) :
    vecMin ξ = Finset.univ.inf' Finset.univ_nonempty ξ := rfl

/-- Every coordinate of `ξ` is bounded below by `vecMin ξ`. -/
theorem vecMin_le {N : ℕ} [NeZero N] (ξ : Fin N → ℝ) (n : Fin N) : vecMin ξ ≤ ξ n :=
  Finset.inf'_le ξ (Finset.mem_univ n)
@[simp] theorem le_vecMin_iff {N : ℕ} [NeZero N] (ξ : Fin N → ℝ) (c : ℝ) :
    c ≤ vecMin ξ ↔ ∀ n : Fin N, c ≤ ξ n := by rw [vecMin_def, Finset.le_inf'_iff]; simp

/-- Attainment of `vecMin ξ` at some index `n : Fin N`. -/
theorem exists_eq_vecMin {N : ℕ} [NeZero N] (ξ : Fin N → ℝ) : ∃ n : Fin N, ξ n = vecMin ξ :=
  let ⟨n, _, hn⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty ξ; ⟨n, hn.symm⟩

/-- Positivity of `vecMin ξ` for positive vectors. -/
theorem vecMin_pos {N : ℕ} [NeZero N] {ξ : Fin N → ℝ} (hξ : ∀ n, 0 < ξ n) : 0 < vecMin ξ :=
  let ⟨n, hn⟩ := exists_eq_vecMin ξ; hn ▸ hξ n

/-- Supermultiplicativity $\min(\mathbf{a})\min(\mathbf{b}) \le \min(\mathbf{a} \odot \mathbf{b})$
for nonnegative vectors. -/
theorem vecMin_mul_vecMin_le_vecMin_hadamardProd {N : ℕ} [NeZero N] {a b : Fin N → ℝ}
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) : vecMin a * vecMin b ≤ vecMin (hadamardProd a b) :=
  (le_vecMin_iff _ _).mpr fun n ↦
    mul_le_mul (vecMin_le a n) (vecMin_le b n) ((le_vecMin_iff b 0).mpr hb) (ha n)

private lemma had_pos {N : ℕ} {a b : Fin N → ℝ} (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n) :
    ∀ n, 0 < hadamardProd a b n := fun n ↦ mul_pos (ha n) (hb n)
private lemma sum_rpow_pos {N : ℕ} [NeZero N] (p : ℝ) {ξ : Fin N → ℝ} (hξ : ∀ n, 0 < ξ n) :
    0 < ∑ n : Fin N, ξ n ^ p :=
  Finset.sum_pos (fun n _ ↦ Real.rpow_pos_of_pos (hξ n) p) Finset.univ_nonempty
private lemma sum_inv_rpow_pos {N : ℕ} [NeZero N] (p : ℝ) {ξ : Fin N → ℝ} (hξ : ∀ n, 0 < ξ n) :
    0 < ∑ n : Fin N, (ξ n ^ p)⁻¹ :=
  Finset.sum_pos (fun n _ ↦ inv_pos.mpr (Real.rpow_pos_of_pos (hξ n) p)) Finset.univ_nonempty

/-- Reciprocal-sum form $M_{-p}(\boldsymbol{\xi}) =
\left(\frac{N}{\sum_{n=1}^N [\boldsymbol{\xi}]_n^{-p}}\right)^{1/p}$ for positive entries. -/
theorem generalizedMean_neg {N : ℕ} [NeZero N] (p : ℝ) {ξ : Fin N → ℝ} (hξ : ∀ n, 0 < ξ n) :
    generalizedMean (-p) ξ = ((N : ℝ) / ∑ n : Fin N, (ξ n ^ p)⁻¹) ^ (1 / p) := by
  have hsum := sum_inv_rpow_pos p hξ; have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [generalizedMean_def, Finset.sum_congr rfl fun n _ ↦ Real.rpow_neg (hξ n).le p, div_neg,
    Real.rpow_neg (div_nonneg hsum.le hN.le), ← Real.inv_rpow (div_nonneg hsum.le hN.le), inv_div]

/-- Positivity of `generalizedMean p ξ` for positive vectors. -/
theorem generalizedMean_pos {N : ℕ} [NeZero N] (p : ℝ) {ξ : Fin N → ℝ} (hξ : ∀ n, 0 < ξ n) :
    0 < generalizedMean p ξ :=
  Real.rpow_pos_of_pos (div_pos (sum_rpow_pos p hξ) (Nat.cast_pos.mpr (NeZero.pos N))) _

/-- Idempotence $M_p(c, \ldots, c) = c$ for $p \neq 0$ and $c > 0$. -/
theorem generalizedMean_const {N : ℕ} [NeZero N] {p c : ℝ} (hp : p ≠ 0) (hc : 0 < c) :
    generalizedMean p (fun _ : Fin N ↦ c) = c := by
  rw [generalizedMean_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne N)), ← Real.rpow_mul hc.le,
    mul_one_div_cancel hp, Real.rpow_one]

/-- Non-strict lower bound $\min(\boldsymbol{\xi}) \le M_{-p}(\boldsymbol{\xi})$. -/
theorem vecMin_le_generalizedMean_neg {N : ℕ} [NeZero N] {p : ℝ} (hp : 0 < p)
    {ξ : Fin N → ℝ} (hξ : ∀ n, 0 < ξ n) : vecMin ξ ≤ generalizedMean (-p) ξ := by
  have hm := vecMin_pos hξ; have hm_pow : 0 < vecMin ξ ^ p := Real.rpow_pos_of_pos hm p
  have hsum_le : ∑ n : Fin N, (ξ n ^ p)⁻¹ ≤ (N : ℝ) * (vecMin ξ ^ p)⁻¹ :=
    (Finset.sum_le_sum fun n _ ↦ (inv_le_inv₀ (Real.rpow_pos_of_pos (hξ n) p) hm_pow).mpr
      (Real.rpow_le_rpow hm.le (vecMin_le ξ n) hp.le)).trans_eq (by simp [nsmul_eq_mul])
  rw [generalizedMean_neg p hξ, ← Real.rpow_rpow_inv hm.le hp.ne', one_div]
  exact Real.rpow_le_rpow hm_pow.le ((le_div_iff₀ (sum_inv_rpow_pos p hξ)).mpr
    ((mul_le_mul_of_nonneg_left hsum_le hm_pow.le).trans_eq (by field_simp [hm_pow.ne'])))
    (inv_pos.mpr hp).le

/-- Strict upper bound $M_{-p}(\boldsymbol{\xi}) < N^{1/p}\min(\boldsymbol{\xi})$ for
$N \ge 2$ and $p > 0$. -/
theorem generalizedMean_neg_lt_mul_vecMin {N : ℕ} [NeZero N] (hN : 2 ≤ N) {p : ℝ} (hp : 0 < p)
    {ξ : Fin N → ℝ} (hξ : ∀ n, 0 < ξ n) :
    generalizedMean (-p) ξ < (N : ℝ) ^ (1 / p) * vecMin ξ := by
  have hm := vecMin_pos hξ; have hm_pow : 0 < vecMin ξ ^ p := Real.rpow_pos_of_pos hm p
  obtain ⟨n₀, hn₀⟩ := exists_eq_vecMin ξ
  obtain ⟨n₁, hn₁⟩ : (Finset.univ.erase n₀).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ n₀), Finset.card_univ, Fintype.card_fin]; omega)
  have hstrict : (vecMin ξ ^ p)⁻¹ < ∑ n : Fin N, (ξ n ^ p)⁻¹ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n₀), hn₀]
    linarith [inv_pos.mpr (Real.rpow_pos_of_pos (hξ n₁) p), Finset.single_le_sum
      (f := fun n : Fin N ↦ (ξ n ^ p)⁻¹)
      (fun n _ ↦ (inv_pos.mpr (Real.rpow_pos_of_pos (hξ n) p)).le) hn₁]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hdiv := (div_lt_iff₀ (sum_inv_rpow_pos p hξ)).mpr (lt_of_eq_of_lt
    (by field_simp [hm_pow.ne']) (mul_lt_mul_of_pos_left hstrict (mul_pos hN_pos hm_pow)))
  rw [generalizedMean_neg p hξ]
  exact (Real.rpow_lt_rpow (div_nonneg hN_pos.le (sum_inv_rpow_pos p hξ).le) hdiv
    (one_div_pos.mpr hp)).trans_eq (by rw [Real.mul_rpow hN_pos.le hm_pow.le,
      ← Real.rpow_mul hm.le, mul_one_div_cancel hp.ne', Real.rpow_one])

/-- Non-strict upper bound $M_{-p}(\boldsymbol{\xi}) \le N^{1/p}\min(\boldsymbol{\xi})$. -/
theorem generalizedMean_neg_le_mul_vecMin {N : ℕ} [NeZero N] {p : ℝ} (hp : 0 < p)
    {ξ : Fin N → ℝ} (hξ : ∀ n, 0 < ξ n) :
    generalizedMean (-p) ξ ≤ (N : ℝ) ^ (1 / p) * vecMin ξ := by
  by_cases hN2 : 2 ≤ N
  · exact (generalizedMean_neg_lt_mul_vecMin hN2 hp hξ).le
  · have hN1 : N = 1 := by have := NeZero.pos N; omega
    subst hN1; have hm : vecMin ξ = ξ 0 :=
      le_antisymm (vecMin_le ξ 0) ((le_vecMin_iff ξ (ξ 0)).mpr fun i ↦ by fin_cases i; rfl)
    simp [generalizedMean_neg p hξ, hm, ← Real.rpow_neg (hξ 0).le, ← Real.rpow_mul (hξ 0).le,
      hp.ne']

/-- Equality $M_{-p}(\boldsymbol{\xi}) = \min(\boldsymbol{\xi})$ holds for $p > 0$ iff all
entries are equal. -/
theorem generalizedMean_neg_eq_vecMin_iff {N : ℕ} [NeZero N] {p : ℝ} (hp : 0 < p)
    {ξ : Fin N → ℝ} (hξ : ∀ n, 0 < ξ n) :
    generalizedMean (-p) ξ = vecMin ξ ↔ ∀ n m : Fin N, ξ n = ξ m := by
  have hm := vecMin_pos hξ; have hm_pow : 0 < vecMin ξ ^ p := Real.rpow_pos_of_pos hm p
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  constructor
  · intro heq; have hsum := sum_inv_rpow_pos p hξ; rw [generalizedMean_neg p hξ] at heq
    have hpow := congrArg (· ^ p) heq
    rw [← Real.rpow_mul (div_nonneg hN.le hsum.le), one_div_mul_cancel hp.ne', Real.rpow_one,
      div_eq_iff hsum.ne', mul_comm, eq_comm, ← eq_div_iff hm_pow.ne', div_eq_mul_inv] at hpow
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun n _ ↦ sub_nonneg.mpr
      ((inv_le_inv₀ (Real.rpow_pos_of_pos (hξ n) p) hm_pow).mpr
        (Real.rpow_le_rpow hm.le (vecMin_le ξ n) hp.le))).mp (by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hpow, sub_self])
    have he : ∀ n : Fin N, ξ n = vecMin ξ := fun n ↦ by
      simpa [← Real.rpow_mul (hξ n).le, ← Real.rpow_mul hm.le, hp.ne'] using
        congrArg (· ^ (1 / p)) (inv_injective (sub_eq_zero.mp (hz n (Finset.mem_univ n))).symm)
    exact fun n k ↦ (he n).trans (he k).symm
  · intro hall; obtain ⟨n₀, hn₀⟩ := exists_eq_vecMin ξ
    rw [show ξ = fun _ ↦ vecMin ξ from funext fun n ↦ (hall n n₀).trans hn₀,
      show vecMin (fun _ : Fin N ↦ vecMin ξ) = vecMin ξ from
        le_antisymm (vecMin_le _ 0) ((le_vecMin_iff _ _).mpr fun _ ↦ le_rfl)]
    exact generalizedMean_const (neg_ne_zero.mpr hp.ne') hm

/-- Repaired generalized mean inequality: for $N \ge 2$, $p > 0$, and distinct positive entries,
$\min(\boldsymbol{\xi}) < M_{-p}(\boldsymbol{\xi}) < N^{1/p}\min(\boldsymbol{\xi})$. -/
theorem generalizedMean_neg_bounds_of_distinct {N : ℕ} [NeZero N] (hN : 2 ≤ N) {p : ℝ}
    (hp : 0 < p) {ξ : Fin N → ℝ} (hξ_pos : ∀ n, 0 < ξ n) (hξ_inj : Function.Injective ξ) :
    vecMin ξ < generalizedMean (-p) ξ ∧ generalizedMean (-p) ξ < (N : ℝ) ^ (1 / p) * vecMin ξ :=
  ⟨lt_of_le_of_ne (vecMin_le_generalizedMean_neg hp hξ_pos) fun h ↦ by
      have h01 := ((generalizedMean_neg_eq_vecMin_iff hp hξ_pos).mp h.symm)
        ⟨0, by omega⟩ ⟨1, by omega⟩
      simpa using hξ_inj h01,
    generalizedMean_neg_lt_mul_vecMin hN hp hξ_pos⟩

/-- Counterexample showing the upper bound fails for $p < 0$: $N = 2$, $\boldsymbol{\xi} =
(1, 2)$, $p = -1$. -/
theorem prop1_counterexample_neg_p :
    let ξ : Fin 2 → ℝ := ![1, 2]; let p : ℝ := -1
    (∀ n, 0 < ξ n) ∧ Function.Injective ξ ∧ p ≠ 0 ∧ vecMin ξ = 1 ∧
      generalizedMean (-p) ξ = 3 / 2 ∧ (2 : ℝ) ^ (1 / p) * vecMin ξ = 1 / 2 ∧
      ¬ (generalizedMean (-p) ξ < (2 : ℝ) ^ (1 / p) * vecMin ξ) := by
  intro ξ p
  have hm : vecMin ξ = 1 := le_antisymm ((vecMin_le ξ 0).trans_eq (by simp [ξ]))
    ((le_vecMin_iff ξ 1).mpr fun n ↦ by fin_cases n <;> norm_num [ξ])
  have hg : generalizedMean (-p) ξ = 3 / 2 := by
    simp [p, generalizedMean_def, Fin.sum_univ_two, ξ]; norm_num
  have hr : (2 : ℝ) ^ (1 / p) * vecMin ξ = 1 / 2 := by
    rw [hm, mul_one]; simp [p, Real.rpow_neg_one]
  refine ⟨fun n ↦ by fin_cases n <;> norm_num [ξ], fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [ξ], by norm_num [p], hm, hg, hr, ?_⟩
  rw [hg, hr]; norm_num

/-! ### Expected Power Scaling Laws and Localized Gain (Subsection III-A) -/

/-- Expected localized single-connected received power scaling law. -/
@[expose] def scalingLocSCPower (N : ℕ) (C₀ a d_R d_T : ℝ) : ℝ :=
  ((N : ℝ) + Real.pi ^ 2 / 16 * (N : ℝ) * ((N : ℝ) - 1)) * C₀ ^ 2 * d_R ^ (-a) * d_T ^ (-a)

/-- Expected localized fully-connected received power scaling law. -/
@[expose] def scalingLocFCPower (N : ℕ) (C₀ a d_R d_T : ℝ) : ℝ :=
  (N : ℝ) ^ 2 * C₀ ^ 2 * d_R ^ (-a) * d_T ^ (-a)

/-- Expected distributed single-connected received power scaling law. -/
@[expose] def scalingDisSCPower {N : ℕ} (C₀ a : ℝ) (d_R d_T : Fin N → ℝ) : ℝ :=
  C₀ ^ 2 * (∑ n : Fin N, (d_R n * d_T n) ^ (-a) + Real.pi ^ 2 / 16 *
    ∑ n : Fin N, ∑ m ∈ Finset.univ.erase n, (d_R n * d_T n * (d_R m * d_T m)) ^ (-a / 2))

/-- Expected distributed fully-connected received power scaling law. -/
@[expose] def scalingDisFCPower {N : ℕ} (C₀ a : ℝ) (d_R d_T : Fin N → ℝ) : ℝ :=
  C₀ ^ 2 * (∑ n : Fin N, d_R n ^ (-a)) * (∑ n : Fin N, d_T n ^ (-a))

/-- Exact bridge between the localized single-connected Rayleigh expectation and
`scalingLocSCPower`. -/
theorem expected_locSC_power_eq_scalingLocSCPower {N : ℕ} {C₀ d_R d_T a : ℝ}
    (hC₀ : 0 ≤ C₀) (hdR : 0 ≤ d_R) (hdT : 0 ≤ d_T) :
    ∫ p : (Fin N → ℂ) × (Fin N → ℂ), (∑ n : Fin N, ‖p.1 n‖ * ‖p.2 n‖) ^ 2
        ∂((rayleighChannelMeasure fun _ : Fin N ↦ C₀ * d_R ^ (-a)).prod
          (rayleighChannelMeasure fun _ : Fin N ↦ C₀ * d_T ^ (-a))) =
      scalingLocSCPower N C₀ a d_R d_T :=
  expected_locSC_power hC₀ hdR hdT

/-- Exact bridge between the localized single-connected `sisoReceivedPower` expectation and
`scalingLocSCPower`. -/
theorem expected_locSC_sisoReceivedPower_eq_scalingLocSCPower {N : ℕ} {C₀ d_R d_T a : ℝ}
    (hC₀ : 0 ≤ C₀) (hdR : 0 ≤ d_R) (hdT : 0 ≤ d_T) :
    ∫ p : (Fin N → ℂ) × (Fin N → ℂ),
        sisoReceivedPower p.1 (singleConnectedMatrix (singleConnectedOptimalPhase p.1 p.2)) p.2
        ∂((rayleighChannelMeasure fun _ : Fin N ↦ C₀ * d_R ^ (-a)).prod
          (rayleighChannelMeasure fun _ : Fin N ↦ C₀ * d_T ^ (-a))) =
      scalingLocSCPower N C₀ a d_R d_T :=
  expected_locSC_sisoReceivedPower hC₀ hdR hdT

/-- Exact bridge between the localized fully-connected Rayleigh expectation and
`scalingLocFCPower`. -/
theorem expected_locFC_power_eq_scalingLocFCPower {N : ℕ} {C₀ d_R d_T a : ℝ}
    (hC₀ : 0 ≤ C₀) (hdR : 0 ≤ d_R) (hdT : 0 ≤ d_T) :
    ∫ p : (Fin N → ℂ) × (Fin N → ℂ),
        (∑ n : Fin N, ‖p.1 n‖ ^ 2) * (∑ n : Fin N, ‖p.2 n‖ ^ 2)
        ∂((rayleighChannelMeasure fun _ : Fin N ↦ C₀ * d_R ^ (-a)).prod
          (rayleighChannelMeasure fun _ : Fin N ↦ C₀ * d_T ^ (-a))) =
      scalingLocFCPower N C₀ a d_R d_T :=
  expected_locFC_power hC₀ hdR hdT

/-- Exact bridge between the distributed single-connected Rayleigh expectation and
`scalingDisSCPower`. -/
theorem expected_disSC_power_eq_scalingDisSCPower {N : ℕ} {C₀ a : ℝ} (hC₀ : 0 ≤ C₀)
    {d_R d_T : Fin N → ℝ} (hdR : ∀ n, 0 ≤ d_R n) (hdT : ∀ n, 0 ≤ d_T n) :
    ∫ p : (Fin N → ℂ) × (Fin N → ℂ), (∑ n : Fin N, ‖p.1 n‖ * ‖p.2 n‖) ^ 2
        ∂((rayleighChannelMeasure fun n ↦ C₀ * d_R n ^ (-a)).prod
          (rayleighChannelMeasure fun n ↦ C₀ * d_T n ^ (-a))) =
      scalingDisSCPower C₀ a d_R d_T := by
  rw [expected_disSC_power hC₀ hdR hdT, scalingDisSCPower]
  congr 2; congr 1
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mul_assoc (d_R n * d_T n)]

/-- Exact bridge between the distributed single-connected `sisoReceivedPower` expectation and
`scalingDisSCPower`. -/
theorem expected_disSC_sisoReceivedPower_eq_scalingDisSCPower {N : ℕ} {C₀ a : ℝ}
    (hC₀ : 0 ≤ C₀) {d_R d_T : Fin N → ℝ} (hdR : ∀ n, 0 ≤ d_R n) (hdT : ∀ n, 0 ≤ d_T n) :
    ∫ p : (Fin N → ℂ) × (Fin N → ℂ),
        sisoReceivedPower p.1 (singleConnectedMatrix (singleConnectedOptimalPhase p.1 p.2)) p.2
        ∂((rayleighChannelMeasure fun n ↦ C₀ * d_R n ^ (-a)).prod
          (rayleighChannelMeasure fun n ↦ C₀ * d_T n ^ (-a))) =
      scalingDisSCPower C₀ a d_R d_T := by
  simp_rw [sisoReceivedPower_singleConnectedOptimalPhase]
  exact expected_disSC_power_eq_scalingDisSCPower hC₀ hdR hdT

/-- Exact bridge between the distributed fully-connected Rayleigh expectation and
`scalingDisFCPower`. -/
theorem expected_disFC_power_eq_scalingDisFCPower {N : ℕ} {C₀ a : ℝ} (hC₀ : 0 ≤ C₀)
    {d_R d_T : Fin N → ℝ} (hdR : ∀ n, 0 ≤ d_R n) (hdT : ∀ n, 0 ≤ d_T n) :
    ∫ p : (Fin N → ℂ) × (Fin N → ℂ),
        (∑ n : Fin N, ‖p.1 n‖ ^ 2) * (∑ n : Fin N, ‖p.2 n‖ ^ 2)
        ∂((rayleighChannelMeasure fun n ↦ C₀ * d_R n ^ (-a)).prod
          (rayleighChannelMeasure fun n ↦ C₀ * d_T n ^ (-a))) =
      scalingDisFCPower C₀ a d_R d_T :=
  expected_disFC_power hC₀ hdR hdT

/-- Gain of fully- over single-connected localized RIS:
$\mathcal{G}^{\mathrm{Loc}} = \frac{N}{1 + \frac{\pi^2}{16}(N - 1)}$. -/
@[expose] def gainLoc (N : ℕ) : ℝ := (N : ℝ) / (1 + Real.pi ^ 2 / 16 * ((N : ℝ) - 1))

private lemma pi_sq_div_sixteen_lt_one : Real.pi ^ 2 / 16 < 1 := by
  nlinarith [Real.pi_gt_three, Real.pi_lt_four]
private lemma locDenom_pos {N : ℕ} (hN : 1 ≤ N) : 0 < 1 + Real.pi ^ 2 / 16 * ((N : ℝ) - 1) := by
  nlinarith [Real.pi_pos, sub_nonneg.mpr (show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN)]
private lemma scalingLocSCPower_pos {N : ℕ} (hN : 1 ≤ N) {C₀ a d_R d_T : ℝ}
    (hC₀ : 0 < C₀) (hdR : 0 < d_R) (hdT : 0 < d_T) : 0 < scalingLocSCPower N C₀ a d_R d_T := by
  rw [scalingLocSCPower, show (N : ℝ) + Real.pi ^ 2 / 16 * (N : ℝ) * ((N : ℝ) - 1) =
    (N : ℝ) * (1 + Real.pi ^ 2 / 16 * ((N : ℝ) - 1)) by ring]
  exact mul_pos (mul_pos (mul_pos (mul_pos (Nat.cast_pos.mpr hN) (locDenom_pos hN))
    (sq_pos_of_pos hC₀)) (Real.rpow_pos_of_pos hdR _)) (Real.rpow_pos_of_pos hdT _)

/-- Ratio identity $\mathrm{E}[P_R^{\mathrm{Loc-FC}}] / \mathrm{E}[P_R^{\mathrm{Loc-SC}}] =
\mathcal{G}^{\mathrm{Loc}}$. -/
theorem gainLoc_eq_power_ratio {N : ℕ} (hN : 1 ≤ N) {C₀ a d_R d_T : ℝ}
    (hC₀ : 0 < C₀) (hdR : 0 < d_R) (hdT : 0 < d_T) :
    scalingLocFCPower N C₀ a d_R d_T / scalingLocSCPower N C₀ a d_R d_T = gainLoc N := by
  rw [scalingLocFCPower, scalingLocSCPower, gainLoc,
    show (N : ℝ) + Real.pi ^ 2 / 16 * (N : ℝ) * ((N : ℝ) - 1) =
      (N : ℝ) * (1 + Real.pi ^ 2 / 16 * ((N : ℝ) - 1)) by ring]
  field_simp [(Nat.cast_pos.mpr hN).ne', (sq_pos_of_pos hC₀).ne',
    (Real.rpow_pos_of_pos hdR _).ne', (Real.rpow_pos_of_pos hdT _).ne', (locDenom_pos hN).ne']

/-- Direct ratio of Bochner Rayleigh expectations for localized BD-RIS equals `gainLoc`. -/
theorem gainLoc_eq_expected_power_ratio {N : ℕ} (hN : 1 ≤ N) {C₀ a d_R d_T : ℝ}
    (hC₀ : 0 < C₀) (hdR : 0 < d_R) (hdT : 0 < d_T) :
    (∫ p : (Fin N → ℂ) × (Fin N → ℂ),
        (∑ n : Fin N, ‖p.1 n‖ ^ 2) * (∑ n : Fin N, ‖p.2 n‖ ^ 2)
        ∂((rayleighChannelMeasure fun _ : Fin N ↦ C₀ * d_R ^ (-a)).prod
          (rayleighChannelMeasure fun _ : Fin N ↦ C₀ * d_T ^ (-a)))) /
      (∫ p : (Fin N → ℂ) × (Fin N → ℂ), (∑ n : Fin N, ‖p.1 n‖ * ‖p.2 n‖) ^ 2
        ∂((rayleighChannelMeasure fun _ : Fin N ↦ C₀ * d_R ^ (-a)).prod
          (rayleighChannelMeasure fun _ : Fin N ↦ C₀ * d_T ^ (-a)))) = gainLoc N := by
  rw [expected_locFC_power_eq_scalingLocFCPower hC₀.le hdR.le hdT.le,
    expected_locSC_power_eq_scalingLocSCPower hC₀.le hdR.le hdT.le,
    gainLoc_eq_power_ratio hN hC₀ hdR hdT]

/-- Lower bound $1 \le \mathcal{G}^{\mathrm{Loc}}$ for $N \ge 1$. -/
theorem one_le_gainLoc {N : ℕ} (hN : 1 ≤ N) : 1 ≤ gainLoc N := by
  rw [gainLoc, one_le_div (locDenom_pos hN)]
  nlinarith [pi_sq_div_sixteen_lt_one, sub_nonneg.mpr (show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN)]

/-- Asymptotic upper bound $\mathcal{G}^{\mathrm{Loc}} < \frac{16}{\pi^2}$ for $N \ge 1$. -/
theorem gainLoc_lt_sixteen_div_pi_sq {N : ℕ} (hN : 1 ≤ N) : gainLoc N < 16 / Real.pi ^ 2 := by
  rw [gainLoc, div_lt_div_iff₀ (locDenom_pos hN) (sq_pos_of_pos Real.pi_pos)]
  nlinarith [Real.pi_gt_three, Real.pi_lt_four]

/-- Numerical upper bound $\frac{16}{\pi^2} < 1.622$. -/
theorem sixteen_div_pi_sq_lt : 16 / Real.pi ^ 2 < 1.622 := by
  rw [div_lt_iff₀ (sq_pos_of_pos Real.pi_pos)]; nlinarith [Real.pi_gt_d4]

/-! ### Distributed BD-RIS Gain Bounds (Subsection III-B) -/

/-- Gain of fully- over single-connected distributed RIS:
$\mathcal{G}^{\mathrm{Dis}} = \mathrm{E}[P_R^{\mathrm{Dis-FC}}] /
\mathrm{E}[P_R^{\mathrm{Dis-SC}}]$. -/
@[expose] def gainDis {N : ℕ} (C₀ a : ℝ) (d_R d_T : Fin N → ℝ) : ℝ :=
  scalingDisFCPower C₀ a d_R d_T / scalingDisSCPower C₀ a d_R d_T

/-- Direct ratio of Bochner Rayleigh expectations for distributed BD-RIS equals `gainDis`. -/
theorem gainDis_eq_expected_power_ratio {N : ℕ} {C₀ a : ℝ} (hC₀ : 0 ≤ C₀)
    {d_R d_T : Fin N → ℝ} (hdR : ∀ n, 0 ≤ d_R n) (hdT : ∀ n, 0 ≤ d_T n) :
    (∫ p : (Fin N → ℂ) × (Fin N → ℂ),
        (∑ n : Fin N, ‖p.1 n‖ ^ 2) * (∑ n : Fin N, ‖p.2 n‖ ^ 2)
        ∂((rayleighChannelMeasure fun n ↦ C₀ * d_R n ^ (-a)).prod
          (rayleighChannelMeasure fun n ↦ C₀ * d_T n ^ (-a)))) /
      (∫ p : (Fin N → ℂ) × (Fin N → ℂ), (∑ n : Fin N, ‖p.1 n‖ * ‖p.2 n‖) ^ 2
        ∂((rayleighChannelMeasure fun n ↦ C₀ * d_R n ^ (-a)).prod
          (rayleighChannelMeasure fun n ↦ C₀ * d_T n ^ (-a)))) =
      gainDis C₀ a d_R d_T := by
  rw [expected_disFC_power_eq_scalingDisFCPower hC₀ hdR hdT,
    expected_disSC_power_eq_scalingDisSCPower hC₀ hdR hdT, gainDis]

private lemma rpow_neg_half_sq {x a : ℝ} (hx : 0 ≤ x) : x ^ (-a / 2) * x ^ (-a / 2) = x ^ (-a) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · by_cases ha : a = 0 <;> simp [ha]
  · rw [← Real.rpow_add hx_pos]; ring_nf

private lemma sq_sum_rpow_split {N : ℕ} (a : ℝ) {d_R d_T : Fin N → ℝ}
    (hdR : ∀ n, 0 < d_R n) (hdT : ∀ n, 0 < d_T n) :
    (∑ n : Fin N, (d_R n * d_T n) ^ (-a / 2)) ^ 2 = ∑ n : Fin N, (d_R n * d_T n) ^ (-a) +
      ∑ n : Fin N, ∑ m ∈ Finset.univ.erase n, (d_R n * d_T n * (d_R m * d_T m)) ^ (-a / 2) := by
  let u : Fin N → ℝ := fun n ↦ (d_R n * d_T n) ^ (-a / 2)
  have h1 : (∑ n : Fin N, u n) ^ 2 =
      ∑ n : Fin N, (u n * u n + ∑ m ∈ Finset.univ.erase n, u n * u m) := by
    rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun n _ ↦ by
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ n)]
  rw [h1, Finset.sum_add_distrib]; congr 1
  · exact Finset.sum_congr rfl fun n _ ↦ rpow_neg_half_sq (mul_pos (hdR n) (hdT n)).le
  · exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦
      (Real.mul_rpow (mul_pos (hdR n) (hdT n)).le (mul_pos (hdR m) (hdT m)).le).symm

private lemma scalingDisSCPower_eq_sub_offDiag {N : ℕ} (C₀ a : ℝ) {d_R d_T : Fin N → ℝ}
    (hdR : ∀ n, 0 < d_R n) (hdT : ∀ n, 0 < d_T n) : scalingDisSCPower C₀ a d_R d_T =
      C₀ ^ 2 * ((∑ n : Fin N, (d_R n * d_T n) ^ (-a / 2)) ^ 2 - (1 - Real.pi ^ 2 / 16) *
        ∑ n : Fin N, ∑ m ∈ Finset.univ.erase n, (d_R n * d_T n * (d_R m * d_T m)) ^ (-a / 2)) := by
  rw [scalingDisSCPower, sq_sum_rpow_split a hdR hdT]; ring

private lemma scalingDisSCPower_pos {N : ℕ} [NeZero N] {C₀ a : ℝ} (hC₀ : 0 < C₀)
    {d_R d_T : Fin N → ℝ} (hdR : ∀ n, 0 < d_R n) (hdT : ∀ n, 0 < d_T n) :
    0 < scalingDisSCPower C₀ a d_R d_T := by
  rw [scalingDisSCPower]
  exact mul_pos (sq_pos_of_pos hC₀) (add_pos_of_pos_of_nonneg (sum_rpow_pos (-a) (had_pos hdR hdT))
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun m _ ↦
      Real.rpow_nonneg (by positivity [hdR n, hdT n, hdR m, hdT m]) _)))

private lemma scalingDisSCPower_le_sq {N : ℕ} (C₀ a : ℝ) {d_R d_T : Fin N → ℝ}
    (hdR : ∀ n, 0 < d_R n) (hdT : ∀ n, 0 < d_T n) :
    scalingDisSCPower C₀ a d_R d_T ≤ C₀ ^ 2 * (∑ n : Fin N, (d_R n * d_T n) ^ (-a / 2)) ^ 2 := by
  rw [scalingDisSCPower_eq_sub_offDiag C₀ a hdR hdT]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg (sub_pos.mpr
    pi_sq_div_sixteen_lt_one).le (Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun m _ ↦
      Real.rpow_nonneg (by positivity [hdR n, hdT n, hdR m, hdT m]) _))) (sq_nonneg C₀)

/-- Strict upper bound $\mathrm{E}[P_R^{\mathrm{Dis-SC}}] <
C_0^2 \left(\sum_{n=1}^N ([\mathbf{d}_R]_n[\mathbf{d}_T]_n)^{-a/2}\right)^2$ for $N \ge 2$. -/
theorem scalingDisSCPower_lt_sq {N : ℕ} (hN : 2 ≤ N) {C₀ a : ℝ} (hC₀ : 0 < C₀)
    {d_R d_T : Fin N → ℝ} (hdR : ∀ n, 0 < d_R n) (hdT : ∀ n, 0 < d_T n) :
    scalingDisSCPower C₀ a d_R d_T < C₀ ^ 2 * (∑ n : Fin N, (d_R n * d_T n) ^ (-a / 2)) ^ 2 := by
  rw [scalingDisSCPower_eq_sub_offDiag C₀ a hdR hdT]
  let f : Fin N → Fin N → ℝ := fun n m ↦ (d_R n * d_T n * (d_R m * d_T m)) ^ (-a / 2)
  have hf : ∀ n m, 0 < f n m := fun n m ↦
    Real.rpow_pos_of_pos (mul_pos (mul_pos (hdR n) (hdT n)) (mul_pos (hdR m) (hdT m))) _
  have h1 : (⟨1, by omega⟩ : Fin N) ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N) := by
    rw [Finset.mem_erase]; exact ⟨by simp, Finset.mem_univ _⟩
  have hoff := lt_of_lt_of_le (lt_of_lt_of_le (hf _ _)
    (Finset.single_le_sum (fun m _ ↦ (hf _ m).le) h1))
    (Finset.single_le_sum (fun n _ ↦ Finset.sum_nonneg fun m _ ↦ (hf n m).le) (Finset.mem_univ _))
  exact mul_lt_mul_of_pos_left (sub_lt_self _ (mul_pos (sub_pos.mpr pi_sq_div_sixteen_lt_one)
    hoff)) (sq_pos_of_pos hC₀)

private lemma generalizedMean_neg_rpow {N : ℕ} [NeZero N] {a : ℝ} (ha : a ≠ 0)
    {ξ : Fin N → ℝ} (hξ : ∀ n, 0 < ξ n) :
    generalizedMean (-a) ξ ^ a = (N : ℝ) / ∑ n : Fin N, ξ n ^ (-a) := by
  rw [generalizedMean_def, ← Real.rpow_mul (div_nonneg (sum_rpow_pos (-a) hξ).le
    (Nat.cast_nonneg N)), show 1 / (-a) * a = -1 by field_simp [ha], Real.rpow_neg_one, inv_div]

private lemma generalizedMean_neg_half_rpow {N : ℕ} [NeZero N] {a : ℝ} (ha : a ≠ 0)
    {ξ : Fin N → ℝ} (hξ : ∀ n, 0 < ξ n) :
    generalizedMean (-a / 2) ξ ^ a = (N : ℝ) ^ 2 / (∑ n : Fin N, ξ n ^ (-a / 2)) ^ 2 := by
  have hh := generalizedMean_neg_rpow (div_ne_zero ha (by norm_num : (2 : ℝ) ≠ 0)) hξ
  have heq : -a / 2 = -(a / 2) := neg_div 2 a
  rw [show generalizedMean (-a / 2) ξ ^ a = (generalizedMean (-(a / 2)) ξ ^ (a / 2)) ^ 2 by
    rw [heq, ← Real.rpow_two, ← Real.rpow_mul (generalizedMean_pos _ hξ).le]; congr 1; ring,
    hh, div_pow]; simp [heq]

private lemma cauchy_schwarz_rpow {N : ℕ} (a : ℝ) {d_R d_T : Fin N → ℝ}
    (hdR : ∀ n, 0 < d_R n) (hdT : ∀ n, 0 < d_T n) :
    (∑ n : Fin N, (d_R n * d_T n) ^ (-a / 2)) ^ 2 ≤
      (∑ n : Fin N, d_R n ^ (-a)) * (∑ n : Fin N, d_T n ^ (-a)) := by
  simpa [← Real.mul_rpow (hdR _).le (hdT _).le, sq, rpow_neg_half_sq (hdR _).le,
    rpow_neg_half_sq (hdT _).le] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun n : Fin N ↦ d_R n ^ (-a / 2)) (fun n : Fin N ↦ d_T n ^ (-a / 2))

section
variable {N : ℕ} [NeZero N] {C₀ a : ℝ} {d_R d_T : Fin N → ℝ}

/-- Generalized-mean lower bound on $\mathcal{G}^{\mathrm{Dis}}$ for $N \ge 2$. -/
theorem gainDis_gt_generalizedMean (hN : 2 ≤ N) (hC₀ : 0 < C₀) (ha : a ≠ 0)
    (hdR : ∀ n, 0 < d_R n) (hdT : ∀ n, 0 < d_T n) :
    (generalizedMean (-a / 2) (hadamardProd d_R d_T) /
        (generalizedMean (-a) d_R * generalizedMean (-a) d_T)) ^ a < gainDis C₀ a d_R d_T := by
  have hhad := had_pos hdR hdT
  rw [Real.div_rpow (generalizedMean_pos _ hhad).le
      (mul_pos (generalizedMean_pos _ hdR) (generalizedMean_pos _ hdT)).le,
    Real.mul_rpow (generalizedMean_pos _ hdR).le (generalizedMean_pos _ hdT).le,
    generalizedMean_neg_half_rpow ha hhad, generalizedMean_neg_rpow ha hdR,
    generalizedMean_neg_rpow ha hdT]
  have hS2 := (sq_pos_of_pos (sum_rpow_pos (-a / 2) hhad)).ne'
  have hSR := sum_rpow_pos (-a) hdR; have hST := sum_rpow_pos (-a) hdT
  simp only [hadamardProd_apply]
  rw [show ((N : ℝ) ^ 2 / (∑ n : Fin N, (d_R n * d_T n) ^ (-a / 2)) ^ 2) /
      (((N : ℝ) / ∑ n : Fin N, d_R n ^ (-a)) * ((N : ℝ) / ∑ n : Fin N, d_T n ^ (-a))) =
      (C₀ ^ 2 * (∑ n : Fin N, d_R n ^ (-a)) * (∑ n : Fin N, d_T n ^ (-a))) /
        (C₀ ^ 2 * (∑ n : Fin N, (d_R n * d_T n) ^ (-a / 2)) ^ 2) by
      field_simp [Nat.cast_ne_zero.mpr (NeZero.ne N), (sq_pos_of_pos hC₀).ne',
        hS2, hSR.ne', hST.ne'], gainDis, scalingDisFCPower]
  exact div_lt_div_of_pos_left (mul_pos (mul_pos (sq_pos_of_pos hC₀) hSR) hST)
    (scalingDisSCPower_pos hC₀ hdR hdT) (scalingDisSCPower_lt_sq (a := a) hN hC₀ hdR hdT)

/-- Cauchy–Schwarz lower bound $1 \le \mathcal{G}^{\mathrm{Dis}}$. -/
theorem one_le_gainDis (hC₀ : 0 < C₀) (hdR : ∀ n, 0 < d_R n) (hdT : ∀ n, 0 < d_T n) :
    1 ≤ gainDis C₀ a d_R d_T := by
  rw [gainDis, one_le_div (scalingDisSCPower_pos hC₀ hdR hdT), scalingDisFCPower, mul_assoc]
  exact (scalingDisSCPower_le_sq C₀ a hdR hdT).trans
    (mul_le_mul_of_nonneg_left (cauchy_schwarz_rpow a hdR hdT) (sq_nonneg C₀))

/-- Minimum-distance lower bound on $\mathcal{G}^{\mathrm{Dis}}$ for $N \ge 2$ and $a > 0$. -/
theorem gainDis_gt_min_bound (hN : 2 ≤ N) (hC₀ : 0 < C₀) (ha : 0 < a)
    (hdR : ∀ n, 0 < d_R n) (hdT : ∀ n, 0 < d_T n) :
    (vecMin (hadamardProd d_R d_T) / ((N : ℝ) ^ (2 / a) * vecMin d_R * vecMin d_T)) ^ a <
      gainDis C₀ a d_R d_T := by
  have hhad := had_pos hdR hdT
  have hmin : vecMin (hadamardProd d_R d_T) ≤ generalizedMean (-a / 2) (hadamardProd d_R d_T) := by
    simpa [neg_div] using vecMin_le_generalizedMean_neg (half_pos ha) hhad
  have hden : generalizedMean (-a) d_R * generalizedMean (-a) d_T ≤
      (N : ℝ) ^ (2 / a) * vecMin d_R * vecMin d_T := by
    refine (mul_le_mul (generalizedMean_neg_le_mul_vecMin ha hdR)
      (generalizedMean_neg_le_mul_vecMin ha hdT) (generalizedMean_pos _ hdT).le
      (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) (vecMin_pos hdR).le)).trans_eq ?_
    rw [show (N : ℝ) ^ (2 / a) = (N : ℝ) ^ (1 / a) * (N : ℝ) ^ (1 / a) by
      rw [← Real.rpow_add (Nat.cast_pos.mpr (NeZero.pos N))]; ring_nf]; ring
  exact lt_of_le_of_lt (Real.rpow_le_rpow (div_nonneg (vecMin_pos hhad).le (mul_nonneg (mul_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg N) _) (vecMin_pos hdR).le) (vecMin_pos hdT).le))
    (div_le_div₀ (generalizedMean_pos _ hhad).le hmin (mul_pos (generalizedMean_pos _ hdR)
      (generalizedMean_pos _ hdT)) hden) ha.le) (gainDis_gt_generalizedMean hN hC₀ ha.ne' hdR hdT)

end

/-! ### Distributed vs. Localized Single-Connected RIS Gain (Subsection III-C) -/

/-- Gain of distributed over localized single-connected RIS. -/
@[expose] def gainSC {N : ℕ} (C₀ a d_R_loc d_T_loc : ℝ) (d_R d_T : Fin N → ℝ) : ℝ :=
  scalingDisSCPower C₀ a d_R d_T / scalingLocSCPower N C₀ a d_R_loc d_T_loc

/-- Direct ratio of Bochner Rayleigh expectations for single-connected RIS equals `gainSC`. -/
theorem gainSC_eq_expected_power_ratio {N : ℕ} {C₀ a d_R_loc d_T_loc : ℝ} (hC₀ : 0 ≤ C₀)
    (hdRL : 0 ≤ d_R_loc) (hdTL : 0 ≤ d_T_loc) {d_R d_T : Fin N → ℝ}
    (hdR : ∀ n, 0 ≤ d_R n) (hdT : ∀ n, 0 ≤ d_T n) :
    (∫ p : (Fin N → ℂ) × (Fin N → ℂ), (∑ n : Fin N, ‖p.1 n‖ * ‖p.2 n‖) ^ 2
        ∂((rayleighChannelMeasure fun n ↦ C₀ * d_R n ^ (-a)).prod
          (rayleighChannelMeasure fun n ↦ C₀ * d_T n ^ (-a)))) /
      (∫ p : (Fin N → ℂ) × (Fin N → ℂ), (∑ n : Fin N, ‖p.1 n‖ * ‖p.2 n‖) ^ 2
        ∂((rayleighChannelMeasure fun _ : Fin N ↦ C₀ * d_R_loc ^ (-a)).prod
          (rayleighChannelMeasure fun _ : Fin N ↦ C₀ * d_T_loc ^ (-a)))) =
      gainSC C₀ a d_R_loc d_T_loc d_R d_T := by
  rw [expected_disSC_power_eq_scalingDisSCPower hC₀ hdR hdT,
    expected_locSC_power_eq_scalingLocSCPower hC₀ hdRL hdTL, gainSC]

/-- Generalized-mean approximation $\tilde{\mathcal{G}}^{\mathrm{SC}} =
\left(\frac{d_R d_T}{M_{-a/2}(\mathbf{d}_R \odot \mathbf{d}_T)}\right)^a$. -/
@[expose] def gainSCApprox {N : ℕ} (a d_R_loc d_T_loc : ℝ) (d_R d_T : Fin N → ℝ) : ℝ :=
  (d_R_loc * d_T_loc / generalizedMean (-a / 2) (hadamardProd d_R d_T)) ^ a

private lemma rpow_eq_inv_rpow_neg {x a : ℝ} (hx : 0 < x) : x ^ a = (x ^ (-a))⁻¹ := by
  rw [← Real.rpow_neg hx.le, neg_neg]
private lemma rpow_div_lt_of_den_lt {num d₁ d₂ a : ℝ} (ha : 0 < a) (hnum : 0 < num)
    (hd₁ : 0 < d₁) (hlt : d₁ < d₂) : (num / d₂) ^ a < (num / d₁) ^ a :=
  Real.rpow_lt_rpow (div_nonneg hnum.le (hd₁.trans hlt).le) (div_lt_div_of_pos_left hnum hd₁ hlt) ha
private lemma rpow_div_le_of_den_le {num d₁ d₂ a : ℝ} (ha : 0 < a) (hnum : 0 < num)
    (hd₁ : 0 < d₁) (hle : d₁ ≤ d₂) : (num / d₂) ^ a ≤ (num / d₁) ^ a :=
  Real.rpow_le_rpow (div_nonneg hnum.le (hd₁.trans_le hle).le)
    (div_le_div_of_nonneg_left hnum.le hd₁ hle) ha.le
private lemma den_lt_num_of_one_lt_rpow_div {num den a : ℝ} (ha : 0 < a) (hnum : 0 < num)
    (hden : 0 < den) (hgt : 1 < (num / den) ^ a) : den < num := by
  by_contra hle; push Not at hle
  linarith [show (num / den) ^ a ≤ 1 by
    simpa using Real.rpow_le_rpow (div_nonneg hnum.le hden.le) ((div_le_one hden).mpr hle) ha.le]

section
variable {N : ℕ} [NeZero N] {C₀ a d_R_loc d_T_loc : ℝ} {d_R d_T : Fin N → ℝ}

/-- Explicit sum-ratio representation of $\tilde{\mathcal{G}}^{\mathrm{SC}}$. -/
theorem gainSCApprox_eq_sum_ratio (ha : a ≠ 0) (hdRL : 0 < d_R_loc) (hdTL : 0 < d_T_loc)
    (hdR : ∀ n, 0 < d_R n) (hdT : ∀ n, 0 < d_T n) :
    gainSCApprox a d_R_loc d_T_loc d_R d_T = (∑ n : Fin N, (d_R n * d_T n) ^ (-a / 2)) ^ 2 /
      ((N : ℝ) ^ 2 * d_R_loc ^ (-a) * d_T_loc ^ (-a)) := by
  have hhad := had_pos hdR hdT
  rw [gainSCApprox, Real.div_rpow (mul_pos hdRL hdTL).le (generalizedMean_pos _ hhad).le,
    Real.mul_rpow hdRL.le hdTL.le, generalizedMean_neg_half_rpow ha hhad,
    rpow_eq_inv_rpow_neg hdRL, rpow_eq_inv_rpow_neg hdTL]
  simp only [hadamardProd_apply]
  field_simp [Nat.cast_ne_zero.mpr (NeZero.ne N), (Real.rpow_pos_of_pos hdRL _).ne',
    (Real.rpow_pos_of_pos hdTL _).ne', (sq_pos_of_pos (sum_rpow_pos (-a / 2) hhad)).ne']

/-- Lower bound $\frac{\pi^2}{16} \tilde{\mathcal{G}}^{\mathrm{SC}} < \mathcal{G}^{\mathrm{SC}}$. -/
theorem gainSC_gt_lb (hC₀ : 0 < C₀) (ha : a ≠ 0) (hdRL : 0 < d_R_loc) (hdTL : 0 < d_T_loc)
    (hdR : ∀ n, 0 < d_R n) (hdT : ∀ n, 0 < d_T n) :
    Real.pi ^ 2 / 16 * gainSCApprox a d_R_loc d_T_loc d_R d_T <
      gainSC C₀ a d_R_loc d_T_loc d_R d_T := by
  rw [gainSCApprox_eq_sum_ratio ha hdRL hdTL hdR hdT, gainSC]
  have hnum : C₀ ^ 2 * (Real.pi ^ 2 / 16) * (∑ n : Fin N, (d_R n * d_T n) ^ (-a / 2)) ^ 2 <
      scalingDisSCPower C₀ a d_R d_T := by
    rw [scalingDisSCPower, sq_sum_rpow_split a hdR hdT]
    have := mul_pos (sub_pos.mpr pi_sq_div_sixteen_lt_one) (sum_rpow_pos (-a) (had_pos hdR hdT))
    simp only [hadamardProd_apply] at this; nlinarith [sq_pos_of_pos hC₀]
  have hfac : (N : ℝ) + Real.pi ^ 2 / 16 * (N : ℝ) * ((N : ℝ) - 1) ≤ (N : ℝ) ^ 2 := by
    have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast NeZero.pos N)
    nlinarith [pi_sq_div_sixteen_lt_one, mul_nonneg (Nat.cast_nonneg N) hN1]
  have hden : scalingLocSCPower N C₀ a d_R_loc d_T_loc ≤
      (N : ℝ) ^ 2 * C₀ ^ 2 * d_R_loc ^ (-a) * d_T_loc ^ (-a) := by
    rw [scalingLocSCPower]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac
      (sq_nonneg C₀)) (Real.rpow_pos_of_pos hdRL (-a)).le) (Real.rpow_pos_of_pos hdTL (-a)).le
  have hloc := scalingLocSCPower_pos (a := a) (NeZero.pos N) hC₀ hdRL hdTL
  exact lt_of_eq_of_lt (by field_simp [(sq_pos_of_pos hC₀).ne'])
    ((div_lt_div_of_pos_right hnum (lt_of_lt_of_le hloc hden)).trans_le
      (div_le_div_of_nonneg_left (scalingDisSCPower_pos hC₀ hdR hdT).le hloc hden))

/-- Upper bound $\mathcal{G}^{\mathrm{SC}} < \frac{16}{\pi^2} \tilde{\mathcal{G}}^{\mathrm{SC}}$. -/
theorem gainSC_lt_ub (hC₀ : 0 < C₀) (ha : a ≠ 0) (hdRL : 0 < d_R_loc) (hdTL : 0 < d_T_loc)
    (hdR : ∀ n, 0 < d_R n) (hdT : ∀ n, 0 < d_T n) :
    gainSC C₀ a d_R_loc d_T_loc d_R d_T <
      16 / Real.pi ^ 2 * gainSCApprox a d_R_loc d_T_loc d_R d_T := by
  rw [gainSCApprox_eq_sum_ratio ha hdRL hdTL hdR hdT, gainSC]
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hfac : Real.pi ^ 2 / 16 * (N : ℝ) ^ 2 <
      (N : ℝ) + Real.pi ^ 2 / 16 * (N : ℝ) * ((N : ℝ) - 1) := by
    nlinarith [pi_sq_div_sixteen_lt_one]
  have hden : Real.pi ^ 2 / 16 * (N : ℝ) ^ 2 * C₀ ^ 2 * d_R_loc ^ (-a) * d_T_loc ^ (-a) <
      scalingLocSCPower N C₀ a d_R_loc d_T_loc := by
    rw [scalingLocSCPower]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hfac
      (sq_pos_of_pos hC₀)) (Real.rpow_pos_of_pos hdRL (-a))) (Real.rpow_pos_of_pos hdTL (-a))
  have hden_pos :
      0 < Real.pi ^ 2 / 16 * (N : ℝ) ^ 2 * C₀ ^ 2 * d_R_loc ^ (-a) * d_T_loc ^ (-a) := by
    positivity [Real.pi_pos, hN, hC₀, Real.rpow_pos_of_pos hdRL (-a),
      Real.rpow_pos_of_pos hdTL (-a)]
  have hnum_pos := mul_pos (sq_pos_of_pos hC₀)
    (sq_pos_of_pos (sum_rpow_pos (-a / 2) (had_pos hdR hdT)))
  exact ((div_le_div_of_nonneg_right (scalingDisSCPower_le_sq C₀ a hdR hdT)
    (scalingLocSCPower_pos (a := a) (NeZero.pos N) hC₀ hdRL hdTL).le).trans_lt
    (div_lt_div_of_pos_left hnum_pos hden_pos hden)).trans_eq (by
    field_simp [(sq_pos_of_pos hC₀).ne', (sq_pos_of_pos Real.pi_pos).ne'])

/-- Strict lower bound $\left(\frac{d_R d_T}{N^{2/a}\min(\mathbf{d}_R \odot \mathbf{d}_T)}\right)^a
< \tilde{\mathcal{G}}^{\mathrm{SC}}$ for $N \ge 2$ and $a > 0$. -/
theorem gainSCApprox_gt_lb (hN : 2 ≤ N) (ha : 0 < a) (hdRL : 0 < d_R_loc)
    (hdTL : 0 < d_T_loc) (hdR : ∀ n, 0 < d_R n) (hdT : ∀ n, 0 < d_T n) :
    (d_R_loc * d_T_loc / ((N : ℝ) ^ (2 / a) * vecMin (hadamardProd d_R d_T))) ^ a <
      gainSCApprox a d_R_loc d_T_loc d_R d_T := by
  have hm := generalizedMean_neg_lt_mul_vecMin hN (half_pos ha) (had_pos hdR hdT)
  rw [show -(a / 2) = -a / 2 by ring, show 1 / (a / 2) = 2 / a by ring] at hm
  exact rpow_div_lt_of_den_lt ha (mul_pos hdRL hdTL) (generalizedMean_pos _ (had_pos hdR hdT)) hm

/-- Non-strict upper bound $\tilde{\mathcal{G}}^{\mathrm{SC}} \le
\left(\frac{d_R d_T}{\min(\mathbf{d}_R \odot \mathbf{d}_T)}\right)^a$ for $a > 0$. -/
theorem gainSCApprox_le_ub (ha : 0 < a) (hdRL : 0 < d_R_loc) (hdTL : 0 < d_T_loc)
    (hdR : ∀ n, 0 < d_R n) (hdT : ∀ n, 0 < d_T n) :
    gainSCApprox a d_R_loc d_T_loc d_R d_T ≤
      (d_R_loc * d_T_loc / vecMin (hadamardProd d_R d_T)) ^ a := by
  have hm := vecMin_le_generalizedMean_neg (half_pos ha) (had_pos hdR hdT)
  rw [show -(a / 2) = -a / 2 by ring] at hm
  exact rpow_div_le_of_den_le ha (mul_pos hdRL hdTL) (vecMin_pos (had_pos hdR hdT)) hm

/-- Strict upper bound $\tilde{\mathcal{G}}^{\mathrm{SC}} <
\left(\frac{d_R d_T}{\min(\mathbf{d}_R \odot \mathbf{d}_T)}\right)^a$ when $\mathbf{d}_R \odot
\mathbf{d}_T$ is non-constant and $a > 0$. -/
theorem gainSCApprox_lt_ub_of_exists_ne (ha : 0 < a) (hdRL : 0 < d_R_loc) (hdTL : 0 < d_T_loc)
    (hdR : ∀ n, 0 < d_R n) (hdT : ∀ n, 0 < d_T n)
    (hne : ∃ n m : Fin N, hadamardProd d_R d_T n ≠ hadamardProd d_R d_T m) :
    gainSCApprox a d_R_loc d_T_loc d_R d_T <
      (d_R_loc * d_T_loc / vecMin (hadamardProd d_R d_T)) ^ a := by
  have hm : vecMin (hadamardProd d_R d_T) < generalizedMean (-a / 2) (hadamardProd d_R d_T) := by
    have hle := vecMin_le_generalizedMean_neg (half_pos ha) (had_pos hdR hdT)
    rw [show -(a / 2) = -a / 2 by ring] at hle
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    rw [show -a / 2 = -(a / 2) by ring] at heq
    obtain ⟨n, m, hnm⟩ := hne
    exact hnm (((generalizedMean_neg_eq_vecMin_iff (half_pos ha) (had_pos hdR hdT)).mp heq.symm)
      n m)
  exact rpow_div_lt_of_den_lt ha (mul_pos hdRL hdTL) (vecMin_pos (had_pos hdR hdT)) hm

/-- Sufficient condition $N^{2/a} \min(\mathbf{d}_R \odot \mathbf{d}_T) < d_R d_T \implies
1 < \tilde{\mathcal{G}}^{\mathrm{SC}}$ for $N \ge 2$ and $a > 0$. -/
theorem gainSCApprox_gt_one_of_sufficient (hN : 2 ≤ N) (ha : 0 < a) (hdRL : 0 < d_R_loc)
    (hdTL : 0 < d_T_loc) (hdR : ∀ n, 0 < d_R n) (hdT : ∀ n, 0 < d_T n)
    (hsuff : (N : ℝ) ^ (2 / a) * vecMin (hadamardProd d_R d_T) < d_R_loc * d_T_loc) :
    1 < gainSCApprox a d_R_loc d_T_loc d_R d_T := by
  have hden_pos := mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos N)) (2 / a))
    (vecMin_pos (had_pos hdR hdT))
  have h1 : 1 < (d_R_loc * d_T_loc / ((N : ℝ) ^ (2 / a) * vecMin (hadamardProd d_R d_T))) ^ a := by
    simpa using Real.rpow_lt_rpow zero_le_one ((one_lt_div hden_pos).mpr hsuff) ha
  exact h1.trans (gainSCApprox_gt_lb hN ha hdRL hdTL hdR hdT)

/-- Necessary condition $1 < \tilde{\mathcal{G}}^{\mathrm{SC}} \implies
\min(\mathbf{d}_R \odot \mathbf{d}_T) < d_R d_T$ for $a > 0$. -/
theorem vecMin_hadamardProd_lt_of_one_lt_gainSCApprox (ha : 0 < a) (hdRL : 0 < d_R_loc)
    (hdTL : 0 < d_T_loc) (hdR : ∀ n, 0 < d_R n) (hdT : ∀ n, 0 < d_T n)
    (hgt : 1 < gainSCApprox a d_R_loc d_T_loc d_R d_T) :
    vecMin (hadamardProd d_R d_T) < d_R_loc * d_T_loc :=
  den_lt_num_of_one_lt_rpow_div ha (mul_pos hdRL hdTL) (vecMin_pos (had_pos hdR hdT))
    (hgt.trans_le (gainSCApprox_le_ub ha hdRL hdTL hdR hdT))

end

/-! ### Distributed vs. Localized Fully-Connected BD-RIS Gain (Subsection III-D) -/

/-- Gain of distributed over localized fully-connected BD-RIS. -/
@[expose] def gainFC {N : ℕ} (C₀ a d_R_loc d_T_loc : ℝ) (d_R d_T : Fin N → ℝ) : ℝ :=
  scalingDisFCPower C₀ a d_R d_T / scalingLocFCPower N C₀ a d_R_loc d_T_loc

/-- Direct ratio of Bochner Rayleigh expectations for fully-connected BD-RIS equals `gainFC`. -/
theorem gainFC_eq_expected_power_ratio {N : ℕ} {C₀ a d_R_loc d_T_loc : ℝ} (hC₀ : 0 ≤ C₀)
    (hdRL : 0 ≤ d_R_loc) (hdTL : 0 ≤ d_T_loc) {d_R d_T : Fin N → ℝ}
    (hdR : ∀ n, 0 ≤ d_R n) (hdT : ∀ n, 0 ≤ d_T n) :
    (∫ p : (Fin N → ℂ) × (Fin N → ℂ),
        (∑ n : Fin N, ‖p.1 n‖ ^ 2) * (∑ n : Fin N, ‖p.2 n‖ ^ 2)
        ∂((rayleighChannelMeasure fun n ↦ C₀ * d_R n ^ (-a)).prod
          (rayleighChannelMeasure fun n ↦ C₀ * d_T n ^ (-a)))) /
      (∫ p : (Fin N → ℂ) × (Fin N → ℂ),
        (∑ n : Fin N, ‖p.1 n‖ ^ 2) * (∑ n : Fin N, ‖p.2 n‖ ^ 2)
        ∂((rayleighChannelMeasure fun _ : Fin N ↦ C₀ * d_R_loc ^ (-a)).prod
          (rayleighChannelMeasure fun _ : Fin N ↦ C₀ * d_T_loc ^ (-a)))) =
      gainFC C₀ a d_R_loc d_T_loc d_R d_T := by
  rw [expected_disFC_power_eq_scalingDisFCPower hC₀ hdR hdT,
    expected_locFC_power_eq_scalingLocFCPower hC₀ hdRL hdTL, gainFC]

section
variable {N : ℕ} {C₀ a d_R_loc d_T_loc : ℝ} {d_R d_T : Fin N → ℝ}

/-- Explicit sum-ratio representation of $\mathcal{G}^{\mathrm{FC}}$. -/
theorem gainFC_eq_sum_ratio (hC₀ : 0 < C₀) (d_R d_T : Fin N → ℝ) :
    gainFC C₀ a d_R_loc d_T_loc d_R d_T = ((∑ n : Fin N, d_R n ^ (-a)) *
      (∑ n : Fin N, d_T n ^ (-a))) / ((N : ℝ) ^ 2 * d_R_loc ^ (-a) * d_T_loc ^ (-a)) := by
  rw [gainFC, scalingDisFCPower, scalingLocFCPower]; field_simp [(sq_pos_of_pos hC₀).ne']

/-- Generalized-mean identity $\mathcal{G}^{\mathrm{FC}} =
\left(\frac{d_R d_T}{M_{-a}(\mathbf{d}_R) M_{-a}(\mathbf{d}_T)}\right)^a$. -/
theorem gainFC_eq [NeZero N] (hC₀ : 0 < C₀) (ha : a ≠ 0) (hdRL : 0 < d_R_loc) (hdTL : 0 < d_T_loc)
    (hdR : ∀ n, 0 < d_R n) (hdT : ∀ n, 0 < d_T n) :
    gainFC C₀ a d_R_loc d_T_loc d_R d_T =
      (d_R_loc * d_T_loc / (generalizedMean (-a) d_R * generalizedMean (-a) d_T)) ^ a := by
  rw [gainFC_eq_sum_ratio hC₀, Real.div_rpow (mul_pos hdRL hdTL).le
      (mul_pos (generalizedMean_pos _ hdR) (generalizedMean_pos _ hdT)).le,
    Real.mul_rpow hdRL.le hdTL.le,
    Real.mul_rpow (generalizedMean_pos _ hdR).le (generalizedMean_pos _ hdT).le,
    generalizedMean_neg_rpow ha hdR, generalizedMean_neg_rpow ha hdT,
    rpow_eq_inv_rpow_neg hdRL, rpow_eq_inv_rpow_neg hdTL]
  field_simp [Nat.cast_ne_zero.mpr (NeZero.ne N), (Real.rpow_pos_of_pos hdRL _).ne',
    (Real.rpow_pos_of_pos hdTL _).ne', (sum_rpow_pos (-a) hdR).ne', (sum_rpow_pos (-a) hdT).ne']

/-- Repaired Cauchy–Schwarz comparison: $\tilde{\mathcal{G}}^{\mathrm{SC}} \le
\mathcal{G}^{\mathrm{FC}}$. -/
theorem gainSCApprox_le_gainFC [NeZero N] (hC₀ : 0 < C₀) (ha : a ≠ 0) (hdRL : 0 < d_R_loc)
    (hdTL : 0 < d_T_loc) (hdR : ∀ n, 0 < d_R n) (hdT : ∀ n, 0 < d_T n) :
    gainSCApprox a d_R_loc d_T_loc d_R d_T ≤ gainFC C₀ a d_R_loc d_T_loc d_R d_T := by
  rw [gainSCApprox_eq_sum_ratio ha hdRL hdTL hdR hdT, gainFC_eq_sum_ratio hC₀]
  exact div_le_div_of_nonneg_right (cauchy_schwarz_rpow a hdR hdT) (mul_pos (mul_pos
    (sq_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos N))) (Real.rpow_pos_of_pos hdRL (-a)))
    (Real.rpow_pos_of_pos hdTL (-a))).le

/-- Repaired global comparison: $\mathcal{G}^{\mathrm{SC}} <
\frac{16}{\pi^2} \mathcal{G}^{\mathrm{FC}}$. -/
theorem gainSC_lt_sixteen_div_pi_sq_mul_gainFC [NeZero N] (hC₀ : 0 < C₀) (ha : a ≠ 0)
    (hdRL : 0 < d_R_loc) (hdTL : 0 < d_T_loc) (hdR : ∀ n, 0 < d_R n) (hdT : ∀ n, 0 < d_T n) :
    gainSC C₀ a d_R_loc d_T_loc d_R d_T <
      16 / Real.pi ^ 2 * gainFC C₀ a d_R_loc d_T_loc d_R d_T :=
  lt_of_lt_of_le (gainSC_lt_ub hC₀ ha hdRL hdTL hdR hdT) (mul_le_mul_of_nonneg_left
    (gainSCApprox_le_gainFC hC₀ ha hdRL hdTL hdR hdT)
    (div_nonneg (by norm_num) (sq_nonneg Real.pi)))

end

/-- Counterexample showing $\mathcal{G}^{\mathrm{FC}} \ge \mathcal{G}^{\mathrm{SC}}$ fails:
$N = 2$, $C_0 = 1$, $a = 2$, $d_R = d_T = 1$, $\mathbf{d}_R = \mathbf{d}_T = (1, 2)$. -/
theorem gainFC_lt_gainSC_counterexample :
    let d_R : Fin 2 → ℝ := ![1, 2]; let d_T : Fin 2 → ℝ := ![1, 2]
    (∀ n, 0 < d_R n) ∧ (∀ n, 0 < d_T n) ∧ Function.Injective d_R ∧ Function.Injective d_T ∧
      gainFC (1 : ℝ) 2 1 1 d_R d_T = 25 / 64 ∧
      gainFC (1 : ℝ) 2 1 1 d_R d_T < gainSC (1 : ℝ) 2 1 1 d_R d_T := by
  intro d_R d_T
  have hFC : gainFC (1 : ℝ) 2 1 1 d_R d_T = 25 / 64 := by
    rw [gainFC_eq_sum_ratio (by norm_num)]; simp [Fin.sum_univ_two, d_R, d_T]; norm_num
  have hSC : gainSC (1 : ℝ) 2 1 1 d_R d_T =
      (17 / 16 + Real.pi ^ 2 / 32) / (2 + Real.pi ^ 2 / 8) := by
    rw [gainSC, scalingDisSCPower, scalingLocSCPower]
    have hd : ∑ n : Fin 2, (d_R n * d_T n) ^ (-(2 : ℝ)) = 17 / 16 := by
      simp [Fin.sum_univ_two, d_R, d_T]; norm_num
    have ho : ∑ n : Fin 2, ∑ m ∈ Finset.univ.erase n,
        (d_R n * d_T n * (d_R m * d_T m)) ^ (-(2 : ℝ) / 2) = 1 / 2 := by
      rw [Fin.sum_univ_two, show (Finset.univ.erase (0 : Fin 2)) = {1} by decide,
        show (Finset.univ.erase (1 : Fin 2)) = {0} by decide]; simp [d_R, d_T]; norm_num
    rw [hd, ho]; simp only [Nat.cast_ofNat, one_pow, one_mul, mul_one, Real.one_rpow]; ring
  refine ⟨fun n ↦ by fin_cases n <;> norm_num [d_R], fun n ↦ by fin_cases n <;> norm_num [d_T],
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [d_R],
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [d_T], hFC, ?_⟩
  rw [hFC, hSC, lt_div_iff₀ (by nlinarith [Real.pi_gt_three])]
  nlinarith [Real.pi_gt_three, Real.pi_lt_four]

section
variable {N : ℕ} [NeZero N] {C₀ a d_R_loc d_T_loc : ℝ} {d_R d_T : Fin N → ℝ}

/-- Strict lower bound $\left(\frac{d_R d_T}{N^{2/a}\min(\mathbf{d}_R)\min(\mathbf{d}_T)}\right)^a
< \mathcal{G}^{\mathrm{FC}}$ for $N \ge 2$ and $a > 0$. -/
theorem gainFC_gt_lb (hN : 2 ≤ N) (hC₀ : 0 < C₀) (ha : 0 < a) (hdRL : 0 < d_R_loc)
    (hdTL : 0 < d_T_loc) (hdR : ∀ n, 0 < d_R n) (hdT : ∀ n, 0 < d_T n) :
    (d_R_loc * d_T_loc / ((N : ℝ) ^ (2 / a) * vecMin d_R * vecMin d_T)) ^ a <
      gainFC C₀ a d_R_loc d_T_loc d_R d_T := by
  have hden : generalizedMean (-a) d_R * generalizedMean (-a) d_T <
      (N : ℝ) ^ (2 / a) * vecMin d_R * vecMin d_T := by
    refine (mul_lt_mul'' (generalizedMean_neg_lt_mul_vecMin hN ha hdR)
      (generalizedMean_neg_lt_mul_vecMin hN ha hdT) (generalizedMean_pos (-a) hdR).le
      (generalizedMean_pos (-a) hdT).le).trans_eq ?_
    rw [show (N : ℝ) ^ (2 / a) = (N : ℝ) ^ (1 / a) * (N : ℝ) ^ (1 / a) by
      rw [← Real.rpow_add (Nat.cast_pos.mpr (NeZero.pos N))]; ring_nf]; ring
  rw [gainFC_eq hC₀ ha.ne' hdRL hdTL hdR hdT]
  exact rpow_div_lt_of_den_lt ha (mul_pos hdRL hdTL)
    (mul_pos (generalizedMean_pos (-a) hdR) (generalizedMean_pos (-a) hdT)) hden

/-- Non-strict upper bound $\mathcal{G}^{\mathrm{FC}} \le
\left(\frac{d_R d_T}{\min(\mathbf{d}_R)\min(\mathbf{d}_T)}\right)^a$ for $a > 0$. -/
theorem gainFC_le_ub (hC₀ : 0 < C₀) (ha : 0 < a) (hdRL : 0 < d_R_loc)
    (hdTL : 0 < d_T_loc) (hdR : ∀ n, 0 < d_R n) (hdT : ∀ n, 0 < d_T n) :
    gainFC C₀ a d_R_loc d_T_loc d_R d_T ≤
      (d_R_loc * d_T_loc / (vecMin d_R * vecMin d_T)) ^ a := by
  have hden := mul_le_mul (vecMin_le_generalizedMean_neg ha hdR)
    (vecMin_le_generalizedMean_neg ha hdT) (vecMin_pos hdT).le (generalizedMean_pos _ hdR).le
  rw [gainFC_eq hC₀ ha.ne' hdRL hdTL hdR hdT]
  exact rpow_div_le_of_den_le ha (mul_pos hdRL hdTL)
    (mul_pos (vecMin_pos hdR) (vecMin_pos hdT)) hden

/-- Strict upper bound $\mathcal{G}^{\mathrm{FC}} <
\left(\frac{d_R d_T}{\min(\mathbf{d}_R)\min(\mathbf{d}_T)}\right)^a$ when $\mathbf{d}_R$ or
$\mathbf{d}_T$ is non-constant and $a > 0$. -/
theorem gainFC_lt_ub_of_exists_ne (hC₀ : 0 < C₀) (ha : 0 < a) (hdRL : 0 < d_R_loc)
    (hdTL : 0 < d_T_loc) (hdR : ∀ n, 0 < d_R n) (hdT : ∀ n, 0 < d_T n)
    (hne : (∃ n m : Fin N, d_R n ≠ d_R m) ∨ (∃ n m : Fin N, d_T n ≠ d_T m)) :
    gainFC C₀ a d_R_loc d_T_loc d_R d_T <
      (d_R_loc * d_T_loc / (vecMin d_R * vecMin d_T)) ^ a := by
  have hden : vecMin d_R * vecMin d_T < generalizedMean (-a) d_R * generalizedMean (-a) d_T := by
    rcases hne with ⟨n, m, hnm⟩ | ⟨n, m, hnm⟩
    · have hltR : vecMin d_R < generalizedMean (-a) d_R :=
        lt_of_le_of_ne (vecMin_le_generalizedMean_neg ha hdR) fun heq ↦
          hnm (((generalizedMean_neg_eq_vecMin_iff ha hdR).mp heq.symm) n m)
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hltR (vecMin_pos hdT))
        (mul_le_mul_of_nonneg_left (vecMin_le_generalizedMean_neg ha hdT)
          (generalizedMean_pos _ hdR).le)
    · have hltT : vecMin d_T < generalizedMean (-a) d_T :=
        lt_of_le_of_ne (vecMin_le_generalizedMean_neg ha hdT) fun heq ↦
          hnm (((generalizedMean_neg_eq_vecMin_iff ha hdT).mp heq.symm) n m)
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (vecMin_le_generalizedMean_neg ha hdR)
          (vecMin_pos hdT).le)
        (mul_lt_mul_of_pos_left hltT (generalizedMean_pos _ hdR))
  rw [gainFC_eq hC₀ ha.ne' hdRL hdTL hdR hdT]
  exact rpow_div_lt_of_den_lt ha (mul_pos hdRL hdTL)
    (mul_pos (vecMin_pos hdR) (vecMin_pos hdT)) hden

/-- Sufficient condition $N^{2/a} \min(\mathbf{d}_R) \min(\mathbf{d}_T) < d_R d_T \implies
1 < \mathcal{G}^{\mathrm{FC}}$ for $N \ge 2$ and $a > 0$. -/
theorem gainFC_gt_one_of_sufficient (hN : 2 ≤ N) (hC₀ : 0 < C₀) (ha : 0 < a) (hdRL : 0 < d_R_loc)
    (hdTL : 0 < d_T_loc) (hdR : ∀ n, 0 < d_R n) (hdT : ∀ n, 0 < d_T n)
    (hsuff : (N : ℝ) ^ (2 / a) * vecMin d_R * vecMin d_T < d_R_loc * d_T_loc) :
    1 < gainFC C₀ a d_R_loc d_T_loc d_R d_T := by
  have hden_pos := mul_pos (mul_pos
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos N)) (2 / a))
    (vecMin_pos hdR)) (vecMin_pos hdT)
  have h1 : 1 < (d_R_loc * d_T_loc / ((N : ℝ) ^ (2 / a) * vecMin d_R * vecMin d_T)) ^ a := by
    simpa using Real.rpow_lt_rpow zero_le_one ((one_lt_div hden_pos).mpr hsuff) ha
  exact h1.trans (gainFC_gt_lb hN hC₀ ha hdRL hdTL hdR hdT)

/-- Necessary condition $1 < \mathcal{G}^{\mathrm{FC}} \implies
\min(\mathbf{d}_R) \min(\mathbf{d}_T) < d_R d_T$ for $a > 0$. -/
theorem vecMin_mul_vecMin_lt_of_one_lt_gainFC (hC₀ : 0 < C₀) (ha : 0 < a) (hdRL : 0 < d_R_loc)
    (hdTL : 0 < d_T_loc) (hdR : ∀ n, 0 < d_R n) (hdT : ∀ n, 0 < d_T n)
    (hgt : 1 < gainFC C₀ a d_R_loc d_T_loc d_R d_T) :
    vecMin d_R * vecMin d_T < d_R_loc * d_T_loc :=
  den_lt_num_of_one_lt_rpow_div ha (mul_pos hdRL hdTL)
    (mul_pos (vecMin_pos hdR) (vecMin_pos hdT))
    (hgt.trans_le (gainFC_le_ub hC₀ ha hdRL hdTL hdR hdT))

/-- Relaxation of the sufficient condition: the sufficient condition for
$1 < \tilde{\mathcal{G}}^{\mathrm{SC}}$ implies the sufficient condition for
$1 < \mathcal{G}^{\mathrm{FC}}$. -/
theorem sufficient_gainSCApprox_implies_sufficient_gainFC (hdR : ∀ n, 0 ≤ d_R n)
    (hdT : ∀ n, 0 ≤ d_T n)
    (hsuff : (N : ℝ) ^ (2 / a) * vecMin (hadamardProd d_R d_T) < d_R_loc * d_T_loc) :
    (N : ℝ) ^ (2 / a) * vecMin d_R * vecMin d_T < d_R_loc * d_T_loc := by
  rw [mul_assoc]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (vecMin_mul_vecMin_le_vecMin_hadamardProd hdR hdT) (Real.rpow_nonneg (Nat.cast_nonneg N) _))
    hsuff

/-- Relaxation of the necessary condition: the necessary condition for
$1 < \tilde{\mathcal{G}}^{\mathrm{SC}}$ implies the necessary condition for
$1 < \mathcal{G}^{\mathrm{FC}}$. -/
theorem necessary_gainSCApprox_implies_necessary_gainFC (hdR : ∀ n, 0 ≤ d_R n)
    (hdT : ∀ n, 0 ≤ d_T n) (hnec : vecMin (hadamardProd d_R d_T) < d_R_loc * d_T_loc) :
    vecMin d_R * vecMin d_T < d_R_loc * d_T_loc :=
  lt_of_le_of_lt (vecMin_mul_vecMin_le_vecMin_hadamardProd hdR hdT) hnec

end
end Papers.arxiv_2402_05881
