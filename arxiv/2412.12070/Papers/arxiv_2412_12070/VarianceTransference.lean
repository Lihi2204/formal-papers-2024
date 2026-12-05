module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Chow, Han Yu, "Simultaneous and
   multiplicative Diophantine approximation on missing-digit fractals", arXiv:2412.12070,
   https://arxiv.org/abs/2412.12070. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2412_12070.Defs
public import Papers.arxiv_2412_12070.FourierDim
public import Papers.arxiv_2412_12070.MomentTransference
public import Papers.arxiv_2412_12070.BumpSetup
public import Papers.arxiv_2412_12070.VarianceCounting

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Variance Transference Principle — Fourier Identity and Dyadic Bounds (§4)

This module formalizes admissible function systems, normalized Fourier coefficient decay
(Lemma 4.2), and the quantitative dyadic variance difference bound for Section 4 of Chow–Yu,
*Simultaneous and multiplicative Diophantine approximation on
missing-digit fractals* (`arXiv:2412.12070`), building on `VarianceCounting.lean`, proved
completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The final
`SatisfiesVTP` conclusion theorems for Theorem 4.1 live in
`Papers/arxiv_2412_12070/VarianceTransferenceConclusion.lean`.

1. **Admissible function systems**: `admissibleFunc` and `admissibleCoeff` assigning to each
   $n \in D_m = [2^{m-1}, 2^m)$ the finite sum $\sum_{i \in I_m} A^*_n(\cdot; \mathbf{d}_{m,i})$
   and its Fourier coefficients, together with dyadic Lebesgue expectation comparisons
   (`lebesgueCubeIntegral_admissibleFunc_of_mem_Ico`,
   `lebesgueCubeIntegral_admissibleFunc_le_dyadic`).
2. **Normalized Fourier coefficient decay (Lemma 4.2)**: `norm_normalizedCoeff_le` (uniform
   $u = 0$ bound) and `norm_normalizedCoeff_decay` ($|a_{n,i}(\boldsymbol{\xi})| \ll_L
   t^{-L} (\# I_m)^{-1}$ outside $t \mathcal{R}^\vee(\mathbf{d}_{m,i})$).
3. **Quantitative dyadic variance difference bound (Theorem 4.1 `\label{thm: VTP}` core)**:
   `abs_momentVN_sub_lebesgue_admissible_le`:
   $|V_{2^M - 1}(\mu) - V_{2^M - 1}(\lambda_k)| \le C \sum_{1 \le m \le m' \le M} u_m u_{m'}
   2^{-\delta m'}$.

## Main declarations

- `Papers.arxiv_2412_12070.admissibleFunc`, `Papers.arxiv_2412_12070.admissibleCoeff`,
  `Papers.arxiv_2412_12070.admissibleFunc_eq_sum_of_mem_Ico`,
  `Papers.arxiv_2412_12070.admissibleFunc_nonneg`,
  `Papers.arxiv_2412_12070.lebesgueCubeIntegral_admissibleFunc_of_mem_Ico`,
  `Papers.arxiv_2412_12070.lebesgueCubeIntegral_admissibleFunc_le_dyadic`.
- `Papers.arxiv_2412_12070.norm_normalizedCoeff_le`,
  `Papers.arxiv_2412_12070.norm_normalizedCoeff_decay`.
- `Papers.arxiv_2412_12070.abs_momentVN_sub_lebesgue_admissible_le`.

## Source correspondence

Corresponds to `GallagherOnFractals.tex` (`arXiv:2412.12070`), lines 1397–1638 (§4
`\label{sec: VTP}`, Lemma 4.2, §4.3 VTP conclusion, Theorem 4.1 `\label{thm: VTP}`).
-/

public section

open Filter Function MeasureTheory Measure Metric Set
open scoped ENNReal NNReal Topology ContDiff

namespace Papers.arxiv_2412_12070

open DiophantineApproximation

/-! ### Admissible function systems and dyadic partition -/

/-- Admissible function system $f_n(\mathbf{x}) = \sum_{i \in I_m} A^*_n(\mathbf{x};
\mathbf{d}_{m,i})$ for $n \in D_m = [2^{m-1}, 2^m)$, where $m = \lfloor \log_2 n \rfloor + 1$,
and $f_0 = 0$. -/
noncomputable def admissibleFunc {k : ℕ} {ι : Type*} (w : ℝ → ℝ) (y : Fin k → ℝ)
    (I : ℕ → Finset ι) (d : ℕ → ι → Fin k → ℝ) (n : ℕ) (x : Fin k → ℝ) : ℝ :=
  if n = 0 then 0
  else
    let m := Nat.log 2 n + 1
    ∑ i ∈ I m, periodizedRectBump w y n (d m i) x

/-- Definitional expansion of `admissibleFunc`. -/
theorem admissibleFunc_def {k : ℕ} {ι : Type*} (w : ℝ → ℝ) (y : Fin k → ℝ)
    (I : ℕ → Finset ι) (d : ℕ → ι → Fin k → ℝ) (n : ℕ) (x : Fin k → ℝ) :
    admissibleFunc w y I d n x =
      if n = 0 then 0
      else ∑ i ∈ I (Nat.log 2 n + 1), periodizedRectBump w y n (d (Nat.log 2 n + 1) i) x := by
  rw [admissibleFunc]

/-- Fourier coefficients $\hat{f}_n(\boldsymbol{\xi}) = \sum_{i \in I_m}
\widehat{A^*_n}(\boldsymbol{\xi}; \mathbf{d}_{m,i})$ of `admissibleFunc` for
$n \in D_m = [2^{m-1}, 2^m)$. -/
noncomputable def admissibleCoeff {k : ℕ} {ι : Type*} (w : ℝ → ℝ) (y : Fin k → ℝ)
    (I : ℕ → Finset ι) (d : ℕ → ι → Fin k → ℝ) (n : ℕ) (ξ : Fin k → ℤ) : ℂ :=
  if n = 0 then 0
  else
    let m := Nat.log 2 n + 1
    ∑ i ∈ I m, periodizedCoeff w y n (d m i) ξ

/-- Definitional expansion of `admissibleCoeff`. -/
theorem admissibleCoeff_def {k : ℕ} {ι : Type*} (w : ℝ → ℝ) (y : Fin k → ℝ)
    (I : ℕ → Finset ι) (d : ℕ → ι → Fin k → ℝ) (n : ℕ) (ξ : Fin k → ℤ) :
    admissibleCoeff w y I d n ξ =
      if n = 0 then 0
      else ∑ i ∈ I (Nat.log 2 n + 1), periodizedCoeff w y n (d (Nat.log 2 n + 1) i) ξ := by
  rw [admissibleCoeff]

private lemma log_add_one_eq_of_mem_Ico {m n : ℕ} (hm : 1 ≤ m)
    (hn : n ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m)) : Nat.log 2 n + 1 = m := by
  simp only [Finset.mem_Ico] at hn
  have hn1 : 1 ≤ n := le_trans Nat.one_le_two_pow hn.1
  have h1 : m - 1 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le one_lt_two (by omega)).mpr hn.1
  have h2 : Nat.log 2 n < m := (Nat.log_lt_iff_lt_pow one_lt_two (by omega)).mpr hn.2
  omega

/-- For $m \ge 1$ and $n \in [2^{m-1}, 2^m)$, `admissibleFunc` evaluates to the $m$-th block sum. -/
theorem admissibleFunc_eq_sum_of_mem_Ico {k : ℕ} {ι : Type*} (w : ℝ → ℝ) (y : Fin k → ℝ)
    (I : ℕ → Finset ι) (d : ℕ → ι → Fin k → ℝ) {m n : ℕ} (hm : 1 ≤ m)
    (hn : n ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m)) (x : Fin k → ℝ) :
    admissibleFunc w y I d n x = ∑ i ∈ I m, periodizedRectBump w y n (d m i) x := by
  have hn0 : n ≠ 0 := by
    have h1 := (Finset.mem_Ico.mp hn).1
    have hpos : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
    omega
  simp [admissibleFunc_def, hn0, log_add_one_eq_of_mem_Ico hm hn]

/-- Nonnegativity of `admissibleFunc` when $w \ge 0$. -/
theorem admissibleFunc_nonneg {k : ℕ} {ι : Type*} {w : ℝ → ℝ} (hw : ∀ x, 0 ≤ w x)
    (y : Fin k → ℝ) (I : ℕ → Finset ι) (d : ℕ → ι → Fin k → ℝ) (n : ℕ) (x : Fin k → ℝ) :
    0 ≤ admissibleFunc w y I d n x := by
  rw [admissibleFunc_def]
  split_ifs with hn
  · exact le_rfl
  · refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [periodizedRectBump_def]
    refine Finset.prod_nonneg fun j _ ↦ ?_
    rw [periodized1D_def]
    exact tsum_nonneg fun _ ↦ hw _

/-- Partition of $\{1, \dots, 2^M - 1\}$ into dyadic blocks $\bigsqcup_{m=1}^M [2^{m-1}, 2^m)$. -/
theorem finset_Icc_two_pow_sub_one_eq_biUnion (M : ℕ) :
    Finset.Icc 1 (2 ^ M - 1) =
      (Finset.Icc 1 M).biUnion (fun m ↦ Finset.Ico (2 ^ (m - 1)) (2 ^ m)) := by
  ext n
  simp only [Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_Ico]
  constructor
  · rintro ⟨hn1, hn2⟩
    have hM1 : 1 ≤ M := by
      by_contra h
      have hM0 : M = 0 := by omega
      subst hM0; simp at hn2; omega
    have hlt : n < 2 ^ M := by
      have hpow : 1 ≤ 2 ^ M := Nat.one_le_two_pow
      omega
    refine ⟨Nat.log 2 n + 1, ⟨by omega, ?_⟩, ?_, Nat.lt_pow_succ_log_self one_lt_two n⟩
    · have hlog : Nat.log 2 n < M := (Nat.log_lt_iff_lt_pow one_lt_two (by omega)).mpr hlt
      omega
    · simpa using Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  · rintro ⟨m, ⟨hm1, hmM⟩, hn1, hn2⟩
    have h1 : 1 ≤ n := le_trans Nat.one_le_two_pow hn1
    have hpow : 2 ^ m ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) hmM
    exact ⟨h1, by omega⟩

/-- Pairwise disjointness of the dyadic blocks $[2^{m-1}, 2^m)$ for $1 \le m \le M$. -/
theorem pairwiseDisjoint_dyadic_Ico (M : ℕ) :
    ((Finset.Icc 1 M : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun m ↦ Finset.Ico (2 ^ (m - 1)) (2 ^ m)) := by
  intro m₁ hm₁ m₂ hm₂ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro n hn₁ hn₂
  have heq₁ := log_add_one_eq_of_mem_Ico (Finset.mem_Icc.mp hm₁).1 hn₁
  have heq₂ := log_add_one_eq_of_mem_Ico (Finset.mem_Icc.mp hm₂).1 hn₂
  exact hne (heq₁.symm.trans heq₂)

/-- Exact Lebesgue cube expectation of `admissibleFunc` on the $m$-th dyadic block
$D_m = [2^{m-1}, 2^m)$ when all boxes in $I_m$ share common volume $V_m$. -/
theorem lebesgueCubeIntegral_admissibleFunc_of_mem_Ico {k : ℕ} {ι : Type*} {w : ℝ → ℝ}
    (hw_cont : Continuous w) (hw_supp : HasCompactSupport w) (y : Fin k → ℝ)
    (I : ℕ → Finset ι) (d : ℕ → ι → Fin k → ℝ) {m n : ℕ} (hm : 1 ≤ m)
    (hn : n ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m)) (hd : ∀ i ∈ I m, ∀ j : Fin k, 0 < d m i j)
    {V_m : ℝ} (hvol : ∀ i ∈ I m, ∏ j : Fin k, d m i j = V_m) :
    lebesgueCubeIntegral (admissibleFunc w y I d n) =
      ((I m).card : ℝ) * (n : ℝ) ^ k * V_m * (∫ t : ℝ, w t) ^ k := by
  have hn1 : 1 ≤ n := le_trans Nat.one_le_two_pow (Finset.mem_Ico.mp hn).1
  rw [lebesgueCubeIntegral_def, ← unitCubeLebesgue_def]
  have hfun : admissibleFunc w y I d n = fun x ↦ ∑ i ∈ I m, periodizedRectBump w y n (d m i) x :=
    funext fun x ↦ admissibleFunc_eq_sum_of_mem_Ico w y I d hm hn x
  rw [hfun]
  have hint : ∀ i ∈ I m,
      Integrable (periodizedRectBump w y n (d m i)) (unitCubeLebesgue k) := fun i hi ↦
    (memLp_periodizedRectBump hw_cont hw_supp hn1 (hd i hi) y
      (unitCubeLebesgue k)).integrable one_le_two
  rw [integral_finsetSum (I m) hint]
  have hterm : ∀ i ∈ I m,
      ∫ x, periodizedRectBump w y n (d m i) x ∂(unitCubeLebesgue k) =
        (n : ℝ) ^ k * V_m * (∫ t : ℝ, w t) ^ k := fun i hi ↦ by
    rw [unitCubeLebesgue_def,
      lebesgueCubeIntegral_periodizedRectBump hw_cont hw_supp hn1 (hd i hi) y, hvol i hi]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Dyadic expectation comparison: for every $m \ge 1$ and $n \in [2^{m-1}, 2^m)$,
$\lambda_k(f_n) \le 2^{k+1} 2^{-m} \sum_{n' \in D_m} \lambda_k(f_{n'})$. -/
theorem lebesgueCubeIntegral_admissibleFunc_le_dyadic {k : ℕ} {ι : Type*} {w : ℝ → ℝ}
    (hw_cont : Continuous w) (hw_supp : HasCompactSupport w) (hw_nonneg : ∀ x, 0 ≤ w x)
    (y : Fin k → ℝ) (I : ℕ → Finset ι) (d : ℕ → ι → Fin k → ℝ) {m n : ℕ} (hm : 1 ≤ m)
    (hn : n ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m)) (hd : ∀ i ∈ I m, ∀ j : Fin k, 0 < d m i j)
    {V_m : ℝ} (hvol : ∀ i ∈ I m, ∏ j : Fin k, d m i j = V_m) :
    lebesgueCubeIntegral (admissibleFunc w y I d n) ≤
      (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (-(m : ℝ)) *
        ∑ n' ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m),
          lebesgueCubeIntegral (admissibleFunc w y I d n') := by
  have hpow2 : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
    have hm_eq : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm_eq, pow_succ]
    ring
  have hcard : (Finset.Ico (2 ^ (m - 1)) (2 ^ m)).card = 2 ^ (m - 1) := by
    rw [Nat.card_Ico, hpow2, Nat.add_sub_cancel]
  have hterm_le : ∀ n' ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m),
      lebesgueCubeIntegral (admissibleFunc w y I d n) ≤
        (2 : ℝ) ^ k * lebesgueCubeIntegral (admissibleFunc w y I d n') := by
    intro n' hn'
    rw [lebesgueCubeIntegral_admissibleFunc_of_mem_Ico hw_cont hw_supp y I d hm hn hd hvol,
      lebesgueCubeIntegral_admissibleFunc_of_mem_Ico hw_cont hw_supp y I d hm hn' hd hvol]
    have hlt : n < 2 ^ m := (Finset.mem_Ico.mp hn).2
    have hge : 2 ^ (m - 1) ≤ n' := (Finset.mem_Ico.mp hn').1
    have h2 : n ≤ 2 * n' := by omega
    have h2R : (n : ℝ) ^ k ≤ (2 : ℝ) ^ k * (n' : ℝ) ^ k := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg n) (by exact_mod_cast h2) k
    have hV_nn : 0 ≤ ((I m).card : ℝ) * V_m * (∫ t : ℝ, w t) ^ k := by
      rcases (I m).eq_empty_or_nonempty with hemp | ⟨i₀, hi₀⟩
      · simp [hemp]
      · have hVpos : 0 < V_m := by
          rw [← hvol i₀ hi₀]
          exact Finset.prod_pos fun j _ ↦ hd i₀ hi₀ j
        have hwint : 0 ≤ ∫ t : ℝ, w t := integral_nonneg hw_nonneg
        positivity
    have hmul := mul_le_mul_of_nonneg_right h2R hV_nn
    linarith
  have hsum := Finset.sum_le_sum hterm_le
  rw [Finset.sum_const, hcard, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  push_cast at hsum
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ (m - 1) := by positivity
  have hpow_rel : (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (m - 1) = (2 : ℝ) ^ k := by
    have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub hm, Nat.cast_one]
    rw [pow_succ, ← Real.rpow_natCast (2 : ℝ) (m - 1), hm_cast]
    calc (2 : ℝ) ^ k * 2 * (2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ ((m : ℝ) - 1)
        = (2 : ℝ) ^ k * ((2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ ((m : ℝ) - 1)) := by
          rw [Real.rpow_one]; ring
      _ = (2 : ℝ) ^ k * (2 : ℝ) ^ (1 + -(m : ℝ) + ((m : ℝ) - 1)) := by
          rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
      _ = (2 : ℝ) ^ k := by
          have hexp : (1 : ℝ) + -(m : ℝ) + ((m : ℝ) - 1) = 0 := by ring
          rw [hexp, Real.rpow_zero, mul_one]
  have hdiv := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ ((2 : ℝ) ^ (m - 1))⁻¹)
  rw [← mul_assoc, inv_mul_cancel₀ h2m_pos.ne', one_mul] at hdiv
  refine hdiv.trans_eq ?_
  have hcoef : ((2 : ℝ) ^ (m - 1))⁻¹ * (2 : ℝ) ^ k =
      (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (-(m : ℝ)) := by
    rw [← hpow_rel]; field_simp [h2m_pos.ne']
  rw [← mul_assoc, hcoef]

/-! ### Normalized Fourier coefficient decay (Lemma 4.2) -/

private lemma prod_le_prod_nonneg {α : Type*} (s : Finset α) (f g : α → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- Uniform $u = 0$ bound on normalized Fourier coefficients: for nonnegative $w$ with $\int w > 0$,
$n \in D_m$, $i \in I_m$, and constant block volume $V_m$,
$|a_{n,i}(\boldsymbol{\xi})| \le (\# I_m)^{-1}$ for all $\boldsymbol{\xi} \in \mathbb{Z}^k$. -/
theorem norm_normalizedCoeff_le {k : ℕ} {ι : Type*} {w : ℝ → ℝ} (hw_cont : Continuous w)
    (hw_supp : HasCompactSupport w) (hw_nonneg : ∀ x, 0 ≤ w x) (hw_int : 0 < ∫ t : ℝ, w t)
    (y : Fin k → ℝ) (I : ℕ → Finset ι) (d : ℕ → ι → Fin k → ℝ) {m n : ℕ} (hm : 1 ≤ m)
    (hn : n ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m)) (hd : ∀ i ∈ I m, ∀ j : Fin k, 0 < d m i j)
    {V_m : ℝ} (hvol : ∀ i ∈ I m, ∏ j : Fin k, d m i j = V_m) {i : ι} (hi : i ∈ I m)
    (ξ : Fin k → ℤ) :
    ‖periodizedCoeff w y n (d m i) ξ /
      (lebesgueCubeIntegral (admissibleFunc w y I d n) : ℂ)‖ ≤ ((I m).card : ℝ)⁻¹ := by
  have hn1 : 1 ≤ n := le_trans Nat.one_le_two_pow (Finset.mem_Ico.mp hn).1
  have hcard_pos : (0 : ℝ) < ((I m).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨i, hi⟩
  have hV_pos : 0 < V_m := by rw [← hvol i hi]; exact Finset.prod_pos fun j _ ↦ hd i hi j
  have hL_eq := lebesgueCubeIntegral_admissibleFunc_of_mem_Ico hw_cont hw_supp y I d hm hn hd hvol
  have hL_pos : 0 < lebesgueCubeIntegral (admissibleFunc w y I d n) := by
    rw [hL_eq]; positivity
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hL_pos.le, div_le_iff₀ hL_pos]
  have hnum : ‖periodizedCoeff w y n (d m i) ξ‖ ≤
      (n : ℝ) ^ k * V_m * (∫ t : ℝ, w t) ^ k := by
    rw [periodizedCoeff_def]
    split_ifs with hdvd
    · rw [norm_mul, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (Nat.cast_nonneg n), norm_stdAddChar, mul_one, norm_prod]
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd i hi _).le]
      rw [Finset.prod_mul_distrib, hvol i hi]
      have hprod_f : ∏ j : Fin k, ‖fourier1D w (d m i j * (ξ j : ℝ))‖ ≤
          (∫ t : ℝ, w t) ^ k := by
        have h1 : ∀ j : Fin k, ‖fourier1D w (d m i j * (ξ j : ℝ))‖ ≤ ∫ t : ℝ, w t := fun j ↦ by
          refine (norm_fourier1D_le w _).trans_eq ?_
          exact integral_congr_ae (Eventually.of_forall fun t ↦ abs_of_nonneg (hw_nonneg t))
        calc ∏ j : Fin k, ‖fourier1D w (d m i j * (ξ j : ℝ))‖
            ≤ ∏ _j : Fin k, ∫ t : ℝ, w t :=
              prod_le_prod_nonneg _ _ _ (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ h1 j)
          _ = (∫ t : ℝ, w t) ^ k := by simp
      calc (n : ℝ) ^ k * (V_m * ∏ j : Fin k, ‖fourier1D w (d m i j * (ξ j : ℝ))‖)
          ≤ (n : ℝ) ^ k * (V_m * (∫ t : ℝ, w t) ^ k) := by gcongr
        _ = (n : ℝ) ^ k * V_m * (∫ t : ℝ, w t) ^ k := by ring
    · rw [norm_zero]; positivity
  refine hnum.trans_eq ?_
  rw [hL_eq]
  field_simp [hcard_pos.ne']

/-- **Normalized Fourier coefficient rapid decay (Lemma 4.2)**: for smooth compactly supported
$w$ with $\int w > 0$ and any $L \in \mathbb{N}$, there exists $C > 0$ depending only on
$k, w, L$ such that whenever $m \ge 1$, $n \in D_m$, $i \in I_m$, $t \ge 1$, and
$\boldsymbol{\xi} \notin t \mathcal{R}^\vee(\mathbf{d}_{m,i})$,
$|a_{n,i}(\boldsymbol{\xi})| \le C t^{-L} (\# I_m)^{-1}$. -/
theorem norm_normalizedCoeff_decay {k : ℕ} {w : ℝ → ℝ} (hw_smooth : ContDiff ℝ ∞ w)
    (hw_supp : HasCompactSupport w) (hw_int : 0 < ∫ t : ℝ, w t) (L : ℕ) :
    ∃ C > (0 : ℝ), ∀ {ι : Type*} (y : Fin k → ℝ) (I : ℕ → Finset ι) (d : ℕ → ι → Fin k → ℝ)
      (m n : ℕ), 1 ≤ m → n ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m) →
      (∀ i ∈ I m, ∀ j : Fin k, 0 < d m i j) →
      (∃ V_m : ℝ, ∀ i ∈ I m, ∏ j : Fin k, d m i j = V_m) →
      ∀ i ∈ I m, ∀ (t : ℝ), 1 ≤ t → ∀ ξ : Fin k → ℤ, ξ ∉ dualRect (d m i) t →
        ‖periodizedCoeff w y n (d m i) ξ /
          (lebesgueCubeIntegral (admissibleFunc w y I d n) : ℂ)‖ ≤
          C * t ^ (-(L : ℝ)) * ((I m).card : ℝ)⁻¹ := by
  obtain ⟨C₀, hC₀, hdec⟩ := norm_periodizedCoeff_decay (k := k) hw_smooth hw_supp L
  refine ⟨C₀ / (∫ u : ℝ, w u) ^ k, by positivity,
    fun y I d m n hm hn hd ⟨V_m, hvol⟩ i hi t ht ξ hξ ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans Nat.one_le_two_pow (Finset.mem_Ico.mp hn).1
  have hcard_pos : (0 : ℝ) < ((I m).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨i, hi⟩
  have hV_pos : 0 < V_m := by rw [← hvol i hi]; exact Finset.prod_pos fun j _ ↦ hd i hi j
  have hL_eq := lebesgueCubeIntegral_admissibleFunc_of_mem_Ico hw_smooth.continuous hw_supp
    y I d hm hn hd hvol
  have hL_pos : 0 < lebesgueCubeIntegral (admissibleFunc w y I d n) := by
    rw [hL_eq]; positivity
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hL_pos.le, div_le_iff₀ hL_pos]
  have h1 := hdec n hn1 (d m i) (hd i hi) y t ht ξ hξ
  rw [hvol i hi] at h1
  refine h1.trans_eq ?_
  rw [hL_eq]
  have hw_pow_ne : (∫ u : ℝ, w u) ^ k ≠ 0 := (pow_pos hw_int k).ne'
  field_simp [hcard_pos.ne', hw_pow_ne]

/-! ### Variance Transference Principle (Theorem 4.1 `\label{thm: VTP}`) -/

private lemma exists_mem_dualRect_two_pow {k : ℕ} {d : Fin k → ℝ} (hd : ∀ j, 0 < d j)
    (ξ : Fin k → ℤ) : ∃ u : ℕ, ξ ∈ dualRect d ((2 : ℝ) ^ u) := by
  let M : ℝ := ∑ j : Fin k, |(ξ j : ℝ)| * d j
  obtain ⟨u, hu⟩ := pow_unbounded_of_one_lt M one_lt_two
  refine ⟨u, mem_dualRect_iff.mpr fun j ↦ ?_⟩
  rw [le_div_iff₀ (hd j)]
  have hj : |(ξ j : ℝ)| * d j ≤ M :=
    Finset.single_le_sum (f := fun i : Fin k ↦ |(ξ i : ℝ)| * d i)
      (fun i _ ↦ mul_nonneg (abs_nonneg _) (hd i).le) (Finset.mem_univ j)
  exact hj.trans hu.le

private noncomputable def shellIndex {k : ℕ} {d : Fin k → ℝ} (hd : ∀ j, 0 < d j)
    (ξ : Fin k → ℤ) : ℕ := by
  classical
  exact Nat.find (exists_mem_dualRect_two_pow hd ξ)

private lemma mem_dualRect_shellIndex {k : ℕ} {d : Fin k → ℝ} (hd : ∀ j, 0 < d j)
    (ξ : Fin k → ℤ) : ξ ∈ dualRect d ((2 : ℝ) ^ shellIndex hd ξ) := by
  classical
  exact Nat.find_spec (exists_mem_dualRect_two_pow hd ξ)

private lemma not_mem_dualRect_pred_shellIndex {k : ℕ} {d : Fin k → ℝ} (hd : ∀ j, 0 < d j)
    (ξ : Fin k → ℤ) (hpos : 1 ≤ shellIndex hd ξ) :
    ξ ∉ dualRect d ((2 : ℝ) ^ (shellIndex hd ξ - 1)) := by
  classical
  dsimp only [shellIndex] at hpos ⊢
  exact Nat.find_min (exists_mem_dualRect_two_pow hd ξ) (by omega)

private lemma sum_range_half_pow_le_two (n : ℕ) :
    ∑ u ∈ Finset.range n, ((2 : ℝ)⁻¹) ^ u ≤ 2 := by
  have hformula : ∀ m : ℕ, ∑ u ∈ Finset.range m, ((2 : ℝ)⁻¹) ^ u = 2 - 2 * ((2 : ℝ)⁻¹) ^ m := by
    intro m; induction m with
    | zero => norm_num
    | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [hformula n]; have hnn : 0 ≤ 2 * ((2 : ℝ)⁻¹) ^ n := by positivity
  linarith

private lemma sum_product_half_pow_le_four (n m : ℕ) :
    ∑ q ∈ Finset.range n ×ˢ Finset.range m, ((2 : ℝ)⁻¹) ^ q.1 * ((2 : ℝ)⁻¹) ^ q.2 ≤ 4 := by
  rw [Finset.sum_product]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  exact (mul_le_mul (sum_range_half_pow_le_two n) (sum_range_half_pow_le_two m)
    (Finset.sum_nonneg fun _ _ ↦ by positivity) zero_le_two).trans_eq (by norm_num)

private lemma sum_quad_swap {α β γ δ : Type*} (s : Finset α) (t : Finset β) (u : Finset γ)
    (v : Finset δ) (f : α → β → γ → δ → ℝ) :
    (∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, ∑ d ∈ v, f a b c d) =
      ∑ c ∈ u, ∑ d ∈ v, ∑ a ∈ s, ∑ b ∈ t, f a b c d := by
  trans ∑ a ∈ s, ∑ c ∈ u, ∑ d ∈ v, ∑ b ∈ t, f a b c d
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma summable_coeff_prod {k : ℕ} {μ : Measure (Fin k → ℝ)} [IsProbabilityMeasure μ]
    {g₁ g₂ : (Fin k → ℤ) → ℝ} (hg₁ : ∀ ξ, 0 ≤ g₁ ξ) (hg₂ : ∀ ξ, 0 ≤ g₂ ξ)
    (hs₁ : Summable g₁) (hs₂ : Summable g₂) :
    Summable (fun p : {p : (Fin k → ℤ) × (Fin k → ℤ) // p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0} ↦
      g₁ p.1.1 * g₂ p.1.2 * ‖measureFourierCoeff μ (p.1.1 + p.1.2)‖) := by
  refine Summable.of_nonneg_of_le (fun p ↦ mul_nonneg (mul_nonneg (hg₁ _) (hg₂ _)) (norm_nonneg _))
    (fun p ↦ ?_) ((hs₁.mul_of_nonneg hs₂ hg₁ hg₂).subtype _)
  exact (mul_le_mul_of_nonneg_left (norm_measureFourierCoeff_le_one μ _)
    (mul_nonneg (hg₁ _) (hg₂ _))).trans_eq (mul_one _)

private lemma vtp_block_inner_bound {k : ℕ} (hk : 2 ≤ k) {μ : Measure (Fin k → ℝ)}
    [IsProbabilityMeasure μ] (hμ_supp : μ (Set.Icc (0 : Fin k → ℝ) 1)ᶜ = 0)
    {s τ c₁ c_d : ℝ} (hs_gt : (k : ℝ) - ((k : ℝ) - 1) / ((k : ℝ) + 1) < s)
    (hs_lt : s < fourierL1Dim μ) (hτ_pos : 0 < τ)
    (hτ_small : ((k : ℝ) + 5) * τ < ((k : ℝ) - 1) / (k : ℝ) - ((k : ℝ) - s) * (1 + 1 / (k : ℝ)))
    (hc₁ : 0 < c₁) (hc_d : 0 < c_d)
    {w : ℝ → ℝ} (hw_smooth : ContDiff ℝ ∞ w) (hw_supp : HasCompactSupport w)
    (hw_nonneg : ∀ x, 0 ≤ w x) (hw_int : 0 < ∫ t : ℝ, w t) (y : Fin k → ℝ)
    {ι : Type*} (I : ℕ → Finset ι) (d : ℕ → ι → Fin k → ℝ) (fd : ℕ → ℝ)
    (hfd_lb : ∀ (m : ℕ), 1 ≤ m → c_d * (2 : ℝ) ^ (-(1 + (1 + τ) / (k : ℝ)) * (m : ℝ)) ≤ fd m)
    (hd_lb : ∀ (m : ℕ), 1 ≤ m → ∀ i ∈ I m, ∀ j : Fin k,
      c₁ * (2 : ℝ) ^ (-τ * (m : ℝ)) * fd m ≤ d m i j)
    (hd_vol : ∀ (m : ℕ), 1 ≤ m → ∃ V_m : ℝ, ∀ i ∈ I m, ∏ j : Fin k, d m i j = V_m) :
    ∃ C > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (m m' : ℕ), 1 ≤ m → m ≤ m' →
      ∀ (i : ι) (_hi : i ∈ I m) (i' : ι) (_hi' : i' ∈ I m'),
        ∑ n ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m),
          ∑ n' ∈ Finset.Ico (2 ^ (m' - 1)) (2 ^ m'),
            ∑' p : {p : (Fin k → ℤ) × (Fin k → ℤ) // p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0},
              ‖periodizedCoeff w y n (d m i) p.1.1 /
                (lebesgueCubeIntegral (admissibleFunc w y I d n) : ℂ)‖ *
              ‖periodizedCoeff w y n' (d m' i') p.1.2 /
                (lebesgueCubeIntegral (admissibleFunc w y I d n') : ℂ)‖ *
              ‖measureFourierCoeff μ (p.1.1 + p.1.2)‖ ≤
          C * ((I m).card : ℝ)⁻¹ * ((I m').card : ℝ)⁻¹ *
            (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (m' : ℝ) * (2 : ℝ) ^ (-δ * (m' : ℝ)) := by
  classical
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hμ_pos : 0 < μ (Set.Icc (0 : Fin k → ℝ) 1) := by
    rw [(prob_compl_eq_zero_iff isClosed_Icc.measurableSet).mp hμ_supp]; exact zero_lt_one
  have hs_lt' : s < fourierLtDim 1 μ := by rwa [fourierL1Dim_def] at hs_lt
  have hdim_le : fourierLtDim 1 μ ≤ (k : ℝ) := fourierLtDim_le_dim zero_le_one μ hμ_pos
  have hs_lt_k : s < (k : ℝ) := hs_lt'.trans_le hdim_le
  have hks_lt1 : (k : ℝ) - s < 1 := by
    have hfrac : ((k : ℝ) - 1) / ((k : ℝ) + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  let β : ℝ := 1 + (1 + τ) / (k : ℝ) + τ
  have hβ_pos : 0 < β := by dsimp only [β]; positivity
  let γ : ℝ := ((k : ℝ) - 1) / (k : ℝ) - ((k : ℝ) - s) * (1 + 1 / (k : ℝ))
  let coef_τ : ℝ := (k : ℝ) + 1 + (1 + 1 / (k : ℝ)) * (1 + (k : ℝ) - s)
  have hcoef_lt : coef_τ < (k : ℝ) + 5 := by
    dsimp only [coef_τ]
    have h1 : 1 / (k : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hk_pos zero_lt_two]; linarith
    nlinarith
  let gap : ℝ := γ - coef_τ * τ
  have hgap_pos : 0 < gap := by dsimp only [gap, γ]; nlinarith
  let ε : ℝ := min 1 (gap / (4 * β))
  have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have h2βε : 2 * β * ε ≤ gap / 2 := by
    have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * β)).mp (min_le_right 1 (gap / (4 * β)))
    linarith
  let δ : ℝ := gap / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hE₂ : ((k : ℝ) + 1) * τ + ((1 + τ) / (k : ℝ) + τ) + 2 * β * ε + β * ((k : ℝ) - s) - 1 ≤
      -δ := by
    have hident : ((k : ℝ) + 1) * τ + ((1 + τ) / (k : ℝ) + τ) + β * ((k : ℝ) - s) - 1 =
        -γ + coef_τ * τ := by
      dsimp only [β, γ, coef_τ]; field_simp [hk_pos.ne']; ring
    dsimp only [δ, gap] at h2βε ⊢; linarith
  have hE₁ : β * (1 + ε) + β * ε + β * ((k : ℝ) - s) - 2 ≤ -δ := by
    have hle : β * (1 + ε) + β * ε + β * ((k : ℝ) - s) - 2 ≤
        ((k : ℝ) + 1) * τ + ((1 + τ) / (k : ℝ) + τ) + 2 * β * ε + β * ((k : ℝ) - s) - 1 := by
      dsimp only [β]; nlinarith
    exact hle.trans hE₂
  obtain ⟨C_μ, hCμ, hμ_box_rpow⟩ := sum_freqBox_le_of_lt_fourierLtDim zero_le_one hs_lt'
  have hμ_box : ∀ Q : ℝ, 1 ≤ Q →
      ∑ x ∈ freqBox k Q, ‖measureFourierCoeff μ x‖ ≤ C_μ * Q ^ ((k : ℝ) - s) := fun Q hQ ↦ by
    simpa [Real.rpow_one] using hμ_box_rpow Q hQ
  obtain ⟨C₁, hC₁, hN₁⟩ := card_vtpParallelSolutions_le hε_pos
  obtain ⟨C₂, hC₂, hN₂⟩ := card_vtpFullRankSolutions_le k hε_pos
  obtain ⟨C_dec, hC_dec, hdec⟩ :=
    norm_normalizedCoeff_decay (k := k) hw_smooth hw_supp hw_int (k + 5)
  let C_L : ℝ := max 1 (C_dec * (2 : ℝ) ^ (k + 5))
  have hCL_pos : 0 < C_L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C_A : ℝ := max 1 ((c₁ * c_d)⁻¹)
  have hCA_ge1 : 1 ≤ C_A := le_max_left _ _
  let K₁ : ℝ := C_μ * (2 * C_A) ^ ((k : ℝ) - s) * (C₁ * C_A ^ (1 + 2 * ε))
  let K₂ : ℝ := C_μ * (2 * C_A) ^ ((k : ℝ) - s) *
    (C₂ * (6 * C_A) ^ k * ((k : ℝ) * (6 * C_A)) * (2 * (k : ℝ) * C_A) ^ (2 * ε))
  have hK12_pos : 0 < K₁ + K₂ := by dsimp only [K₁, K₂]; positivity
  refine ⟨4 * C_L ^ 2 * (K₁ + K₂), mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hCL_pos)) hK12_pos,
    δ, hδ_pos, fun m m' hm hmm' i hi i' hi' ↦ ?_⟩
  have hm' : 1 ≤ m' := le_trans hm hmm'
  have hfd_pos : ∀ (r : ℕ), 1 ≤ r → 0 < fd r := fun r hr ↦
    lt_of_lt_of_le (by positivity) (hfd_lb r hr)
  have hd_pos : ∀ (r : ℕ), 1 ≤ r → ∀ a ∈ I r, ∀ j : Fin k, 0 < d r a j := fun r hr a ha j ↦
    lt_of_lt_of_le (mul_pos (mul_pos hc₁ (Real.rpow_pos_of_pos two_pos _)) (hfd_pos r hr))
      (hd_lb r hr a ha j)
  let P := {p : (Fin k → ℤ) × (Fin k → ℤ) // p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0}
  let aTerm : ℕ → ℕ → P → ℝ := fun n n' p ↦
    ‖periodizedCoeff w y n (d m i) p.1.1 /
      (lebesgueCubeIntegral (admissibleFunc w y I d n) : ℂ)‖ *
    ‖periodizedCoeff w y n' (d m' i') p.1.2 /
      (lebesgueCubeIntegral (admissibleFunc w y I d n') : ℂ)‖ *
    ‖measureFourierCoeff μ (p.1.1 + p.1.2)‖
  have hsum_nn' : ∀ n ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m),
      ∀ n' ∈ Finset.Ico (2 ^ (m' - 1)) (2 ^ m'), Summable (aTerm n n') := fun n hn n' hn' ↦ by
    have hn1 : 1 ≤ n := le_trans Nat.one_le_two_pow (Finset.mem_Ico.mp hn).1
    have hn'1 : 1 ≤ n' := le_trans Nat.one_le_two_pow (Finset.mem_Ico.mp hn').1
    have hs1 := (summable_norm_periodizedCoeff hw_smooth hw_supp hn1 (hd_pos m hm i hi) y).div_const
      ‖(lebesgueCubeIntegral (admissibleFunc w y I d n) : ℂ)‖
    have hs2 := (summable_norm_periodizedCoeff hw_smooth hw_supp hn'1
      (hd_pos m' hm' i' hi') y).div_const
      ‖(lebesgueCubeIntegral (admissibleFunc w y I d n') : ℂ)‖
    simpa only [aTerm, norm_div] using summable_coeff_prod (μ := μ)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity) hs1 hs2
  have hswap : (∑ n ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m),
      ∑ n' ∈ Finset.Ico (2 ^ (m' - 1)) (2 ^ m'), ∑' p : P, aTerm n n' p) =
      ∑' p : P, ∑ n ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m),
        ∑ n' ∈ Finset.Ico (2 ^ (m' - 1)) (2 ^ m'), aTerm n n' p := by
    have hinner : ∀ n ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m),
        (∑ n' ∈ Finset.Ico (2 ^ (m' - 1)) (2 ^ m'), ∑' p : P, aTerm n n' p) =
          ∑' p : P, ∑ n' ∈ Finset.Ico (2 ^ (m' - 1)) (2 ^ m'), aTerm n n' p := fun n hn ↦
      (Summable.tsum_finsetSum (fun n' hn' ↦ hsum_nn' n hn n' hn')).symm
    rw [Finset.sum_congr rfl hinner]
    exact (Summable.tsum_finsetSum fun n hn ↦ summable_sum fun n' hn' ↦ hsum_nn' n hn n' hn').symm
  have hsum_all : Summable (fun p : P ↦ ∑ n ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m),
      ∑ n' ∈ Finset.Ico (2 ^ (m' - 1)) (2 ^ m'), aTerm n n' p) :=
    summable_sum fun n hn ↦ summable_sum fun n' hn' ↦ hsum_nn' n hn n' hn'
  rw [hswap]
  refine le_of_tendsto hsum_all.hasSum (Eventually.of_forall fun F : Finset P ↦ ?_)
  have hd_i := hd_pos m hm i hi
  have hd_i' := hd_pos m' hm' i' hi'
  let U : ℕ := F.sup fun p ↦ shellIndex hd_i p.1.1
  let U' : ℕ := F.sup fun p ↦ shellIndex hd_i' p.1.2
  let sh : P → ℕ × ℕ := fun p ↦ (shellIndex hd_i p.1.1, shellIndex hd_i' p.1.2)
  have hsh_maps : ∀ p ∈ F, sh p ∈ Finset.range (U + 1) ×ˢ Finset.range (U' + 1) := fun p hp ↦ by
    refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩
    · dsimp only [sh]
      have hle : shellIndex hd_i p.1.1 ≤ U :=
        Finset.le_sup (f := fun q : P ↦ shellIndex hd_i q.1.1) hp
      omega
    · dsimp only [sh]
      have hle : shellIndex hd_i' p.1.2 ≤ U' :=
        Finset.le_sup (f := fun q : P ↦ shellIndex hd_i' q.1.2) hp
      omega
  rw [← Finset.sum_fiberwise_of_maps_to hsh_maps]
  have ha_shell : ∀ {r : ℕ} (hr : 1 ≤ r) {a : ι} (ha : a ∈ I r) {n : ℕ}
      (hn : n ∈ Finset.Ico (2 ^ (r - 1)) (2 ^ r)) (ξ : Fin k → ℤ),
      ‖periodizedCoeff w y n (d r a) ξ /
        (lebesgueCubeIntegral (admissibleFunc w y I d n) : ℂ)‖ ≤
        C_L * (2 : ℝ) ^ (-(((k + 5 : ℕ) : ℝ) * (shellIndex (hd_pos r hr a ha) ξ : ℝ))) *
          ((I r).card : ℝ)⁻¹ := by
    intro r hr a ha n hn ξ
    set u := shellIndex (hd_pos r hr a ha) ξ
    rcases Nat.eq_zero_or_pos u with hu0 | hu_pos
    · rw [hu0, Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero, mul_one]
      obtain ⟨V_r, hvol_r⟩ := hd_vol r hr
      refine (norm_normalizedCoeff_le hw_smooth.continuous hw_supp hw_nonneg hw_int y I d hr hn
        (hd_pos r hr) hvol_r ha ξ).trans ?_
      have h1 : (1 : ℝ) ≤ C_L := le_max_left _ _
      have hinv_nn : 0 ≤ ((I r).card : ℝ)⁻¹ := by positivity
      nlinarith
    · have hnot := not_mem_dualRect_pred_shellIndex (hd_pos r hr a ha) ξ hu_pos
      have ht1 : (1 : ℝ) ≤ (2 : ℝ) ^ (u - 1) := by exact_mod_cast Nat.one_le_two_pow
      have hbd := hdec y I d r n hr hn (hd_pos r hr) (hd_vol r hr) a ha
        ((2 : ℝ) ^ (u - 1)) ht1 ξ hnot
      refine hbd.trans ?_
      have hpow_eq : C_dec * ((2 : ℝ) ^ (u - 1)) ^ (-((k + 5 : ℕ) : ℝ)) =
          (C_dec * (2 : ℝ) ^ (k + 5)) * (2 : ℝ) ^ (-(((k + 5 : ℕ) : ℝ) * (u : ℝ))) := by
        have hu_cast : ((u - 1 : ℕ) : ℝ) = (u : ℝ) - 1 := by
          rw [Nat.cast_sub hu_pos, Nat.cast_one]
        rw [← Real.rpow_natCast (2 : ℝ) (u - 1), ← Real.rpow_mul two_pos.le, hu_cast,
          ← Real.rpow_natCast (2 : ℝ) (k + 5), mul_assoc, ← Real.rpow_add two_pos]
        congr 2; ring
      rw [hpow_eq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)
  have hfiber_bound : ∀ q ∈ Finset.range (U + 1) ×ˢ Finset.range (U' + 1),
      (∑ p ∈ F.filter (fun p ↦ sh p = q),
        ∑ n ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m),
          ∑ n' ∈ Finset.Ico (2 ^ (m' - 1)) (2 ^ m'), aTerm n n' p) ≤
        C_L ^ 2 * ((I m).card : ℝ)⁻¹ * ((I m').card : ℝ)⁻¹ *
          ((K₁ + K₂) * ((2 : ℝ)⁻¹) ^ q.1 * ((2 : ℝ)⁻¹) ^ q.2 *
            (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (m' : ℝ) * (2 : ℝ) ^ (-δ * (m' : ℝ))) := by
    intro ⟨u, u'⟩ _
    let B : Fin k → ℝ := fun j ↦ (2 : ℝ) ^ u / d m i j
    let B' : Fin k → ℝ := fun j ↦ (2 : ℝ) ^ u' / d m' i' j
    have hB_nn : ∀ j, 0 ≤ B j := fun j ↦ div_nonneg (by positivity) (hd_i j).le
    have hB'_nn : ∀ j, 0 ≤ B' j := fun j ↦ div_nonneg (by positivity) (hd_i' j).le
    have hdiv_d_le : ∀ {r : ℕ} (hr : 1 ≤ r) {a : ι} (ha : a ∈ I r) (v : ℕ) (j : Fin k),
        (2 : ℝ) ^ v / d r a j ≤ C_A * (2 : ℝ) ^ v * (2 : ℝ) ^ (β * (r : ℝ)) := by
      intro r hr a ha v j
      have hprod_lb : (c₁ * c_d) * (2 : ℝ) ^ (-β * (r : ℝ)) ≤ d r a j := by
        have h1 := (mul_le_mul_of_nonneg_left (hfd_lb r hr) (by positivity)).trans
          (hd_lb r hr a ha j)
        have hexp : (2 : ℝ) ^ (-β * (r : ℝ)) =
            (2 : ℝ) ^ (-τ * (r : ℝ)) * (2 : ℝ) ^ (-(1 + (1 + τ) / (k : ℝ)) * (r : ℝ)) := by
          rw [← Real.rpow_add two_pos]; congr 1; dsimp only [β]; ring
        refine le_trans ?_ h1; rw [hexp]; ring_nf; exact le_rfl
      rw [div_le_iff₀ (hd_pos r hr a ha j)]
      have hpow_inv : (2 : ℝ) ^ (β * (r : ℝ)) * (2 : ℝ) ^ (-β * (r : ℝ)) = 1 := by
        rw [← Real.rpow_add two_pos, show β * (r : ℝ) + -β * (r : ℝ) = 0 by ring, Real.rpow_zero]
      have hne : c₁ * c_d ≠ 0 := (mul_pos hc₁ hc_d).ne'
      calc (2 : ℝ) ^ v = (c₁ * c_d)⁻¹ * (2 : ℝ) ^ v * (2 : ℝ) ^ (β * (r : ℝ)) *
              ((c₁ * c_d) * (2 : ℝ) ^ (-β * (r : ℝ))) := by
            calc (2 : ℝ) ^ v = ((c₁ * c_d)⁻¹ * (c₁ * c_d)) * (2 : ℝ) ^ v *
                  ((2 : ℝ) ^ (β * (r : ℝ)) * (2 : ℝ) ^ (-β * (r : ℝ))) := by
                    rw [inv_mul_cancel₀ hne, hpow_inv, one_mul, mul_one]
              _ = _ := by ring
        _ ≤ C_A * (2 : ℝ) ^ v * (2 : ℝ) ^ (β * (r : ℝ)) * d r a j := by
            gcongr; exact le_max_right _ _
    have hB_le : ∀ j, B j ≤ C_A * (2 : ℝ) ^ u * (2 : ℝ) ^ (β * (m : ℝ)) :=
      hdiv_d_le hm hi u
    have hB'_le : ∀ j, B' j ≤ C_A * (2 : ℝ) ^ u' * (2 : ℝ) ^ (β * (m' : ℝ)) :=
      hdiv_d_le hm' hi' u'
    let Q : ℝ := 2 * C_A * (2 : ℝ) ^ (u + u') * (2 : ℝ) ^ (β * (m' : ℝ))
    let Fq : Finset P := F.filter (fun p ↦ sh p = (u, u'))
    let G : Finset (P × ℕ × ℕ) :=
      (Fq ×ˢ (Finset.Ico (2 ^ (m - 1)) (2 ^ m) ×ˢ Finset.Ico (2 ^ (m' - 1)) (2 ^ m'))).filter
        fun z ↦ (∀ j : Fin k, (z.2.1 : ℤ) ∣ z.1.1.1 j) ∧ (∀ j : Fin k, (z.2.2 : ℤ) ∣ z.1.1.2 j)
    have hsum_eq_G : (∑ p ∈ Fq, ∑ n ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m),
        ∑ n' ∈ Finset.Ico (2 ^ (m' - 1)) (2 ^ m'), aTerm n n' p) =
        ∑ z ∈ G, aTerm z.2.1 z.2.2 z.1 := by
      have hprod_sum : (∑ p ∈ Fq, ∑ n ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m),
          ∑ n' ∈ Finset.Ico (2 ^ (m' - 1)) (2 ^ m'), aTerm n n' p) =
          ∑ z ∈ Fq ×ˢ (Finset.Ico (2 ^ (m - 1)) (2 ^ m) ×ˢ Finset.Ico (2 ^ (m' - 1)) (2 ^ m')),
            aTerm z.2.1 z.2.2 z.1 := by
        rw [Finset.sum_product]
        exact Finset.sum_congr rfl fun p _ ↦
          (Finset.sum_product _ _ (fun y : ℕ × ℕ ↦ aTerm y.1 y.2 p)).symm
      rw [hprod_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      split_ifs with hdvd
      · rfl
      · push Not at hdvd
        dsimp only [aTerm]
        by_cases h1 : ∀ j : Fin k, (z.2.1 : ℤ) ∣ z.1.1.1 j
        · have h2 := hdvd h1
          rw [periodizedCoeff_def (n := z.2.2)]
          simp [h2]
        · rw [periodizedCoeff_def (n := z.2.1)]
          simp [h1]
    let coef : ℝ := C_L ^ 2 * ((I m).card : ℝ)⁻¹ * ((I m').card : ℝ)⁻¹ *
      (2 : ℝ) ^ (-(((k + 5 : ℕ) : ℝ) * ((u : ℝ) + (u' : ℝ))))
    have hterm_G : ∀ z ∈ G, aTerm z.2.1 z.2.2 z.1 ≤
        coef * ‖measureFourierCoeff μ (z.1.1.1 + z.1.1.2)‖ := by
      intro z hz
      obtain ⟨hprod_mem, _⟩ := Finset.mem_filter.mp hz
      obtain ⟨hp_mem, hnn'_mem⟩ := Finset.mem_product.mp hprod_mem
      obtain ⟨hn_mem, hn'_mem⟩ := Finset.mem_product.mp hnn'_mem
      have hsh_eq := (Finset.mem_filter.mp hp_mem).2
      have hsh1 : shellIndex hd_i z.1.1.1 = u := congrArg Prod.fst hsh_eq
      have hsh2 : shellIndex hd_i' z.1.1.2 = u' := congrArg Prod.snd hsh_eq
      have h1 := ha_shell hm hi hn_mem z.1.1.1
      have h2 := ha_shell hm' hi' hn'_mem z.1.1.2
      rw [hsh1] at h1; rw [hsh2] at h2
      have hpow : (2 : ℝ) ^ (-(((k + 5 : ℕ) : ℝ) * (u : ℝ))) *
          (2 : ℝ) ^ (-(((k + 5 : ℕ) : ℝ) * (u' : ℝ))) =
          (2 : ℝ) ^ (-(((k + 5 : ℕ) : ℝ) * ((u : ℝ) + (u' : ℝ)))) := by
        rw [← Real.rpow_add two_pos]; congr 1; ring
      dsimp only [aTerm, coef]
      calc _ ≤ (C_L * (2 : ℝ) ^ (-(((k + 5 : ℕ) : ℝ) * (u : ℝ))) * ((I m).card : ℝ)⁻¹) *
            (C_L * (2 : ℝ) ^ (-(((k + 5 : ℕ) : ℝ) * (u' : ℝ))) * ((I m').card : ℝ)⁻¹) *
            ‖measureFourierCoeff μ (z.1.1.1 + z.1.1.2)‖ := by gcongr
        _ = _ := by rw [← hpow]; ring
    have hG_maps_x : ∀ z ∈ G, z.1.1.1 + z.1.1.2 ∈ (freqBox k Q).erase 0 := by
      intro z hz
      obtain ⟨hprod_mem, _⟩ := Finset.mem_filter.mp hz
      obtain ⟨hp_mem, _⟩ := Finset.mem_product.mp hprod_mem
      have hsh_eq := (Finset.mem_filter.mp hp_mem).2
      have hsh1 : shellIndex hd_i z.1.1.1 = u := congrArg Prod.fst hsh_eq
      have hsh2 : shellIndex hd_i' z.1.1.2 = u' := congrArg Prod.snd hsh_eq
      have hrect1 : z.1.1.1 ∈ dualRect (d m i) ((2 : ℝ) ^ u) := by
        rw [← hsh1]; exact mem_dualRect_shellIndex hd_i z.1.1.1
      have hrect2 : z.1.1.2 ∈ dualRect (d m' i') ((2 : ℝ) ^ u') := by
        rw [← hsh2]; exact mem_dualRect_shellIndex hd_i' z.1.1.2
      refine Finset.mem_erase.mpr ⟨z.1.2.2.2, mem_freqBox_iff.mpr ⟨by dsimp only [Q]; positivity,
        fun j ↦ ?_⟩⟩
      have hb1 : |(z.1.1.1 j : ℝ)| ≤ B j := mem_dualRect_iff.mp hrect1 j
      have hb2 : |(z.1.1.2 j : ℝ)| ≤ B' j := mem_dualRect_iff.mp hrect2 j
      have hQ_ge : B j + B' j ≤ Q := by
        dsimp only [Q]
        have h1 : (2 : ℝ) ^ u ≤ (2 : ℝ) ^ (u + u') :=
          pow_le_pow_right₀ one_le_two (Nat.le_add_right u u')
        have h2 : (2 : ℝ) ^ u' ≤ (2 : ℝ) ^ (u + u') :=
          pow_le_pow_right₀ one_le_two (Nat.le_add_left u' u)
        have h3 : (2 : ℝ) ^ (β * (m : ℝ)) ≤ (2 : ℝ) ^ (β * (m' : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hmm') hβ_pos.le)
        have hle1 : B j ≤ C_A * (2 : ℝ) ^ (u + u') * (2 : ℝ) ^ (β * (m' : ℝ)) :=
          (hB_le j).trans (by gcongr)
        have hle2 : B' j ≤ C_A * (2 : ℝ) ^ (u + u') * (2 : ℝ) ^ (β * (m' : ℝ)) :=
          (hB'_le j).trans (by gcongr)
        linarith
      have hadd : |((z.1.1.1 + z.1.1.2) j : ℝ)| ≤ |(z.1.1.1 j : ℝ)| + |(z.1.1.2 j : ℝ)| := by
        simp only [Pi.add_apply, Int.cast_add]; exact abs_add_le _ _
      linarith
    have hfiber_card : ∀ x ∈ (freqBox k Q).erase 0,
        (G.filter (fun z ↦ z.1.1.1 + z.1.1.2 = x)).card ≤ (vtpSolutions m m' B B' x).card := by
      intro x _
      let enc : P × ℕ × ℕ → (Fin k → ℤ) × (Fin k → ℤ) × ℕ × ℕ :=
        fun z ↦ ((fun j ↦ z.1.1.1 j / (z.2.1 : ℤ)), (fun j ↦ z.1.1.2 j / (z.2.2 : ℤ)),
          z.2.1, z.2.2)
      refine Finset.card_le_card_of_injOn enc ?_ ?_
      · intro z hz
        obtain ⟨hzG, hxeq⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hz)
        obtain ⟨hprod_mem, hdvd1, hdvd2⟩ := Finset.mem_filter.mp hzG
        obtain ⟨hp_mem, hnn'_mem⟩ := Finset.mem_product.mp hprod_mem
        obtain ⟨hn_mem, hn'_mem⟩ := Finset.mem_product.mp hnn'_mem
        have hsh_eq := (Finset.mem_filter.mp hp_mem).2
        have hsh1 : shellIndex hd_i z.1.1.1 = u := congrArg Prod.fst hsh_eq
        have hsh2 : shellIndex hd_i' z.1.1.2 = u' := congrArg Prod.snd hsh_eq
        have hrect1 : z.1.1.1 ∈ dualRect (d m i) ((2 : ℝ) ^ u) := by
          rw [← hsh1]; exact mem_dualRect_shellIndex hd_i z.1.1.1
        have hrect2 : z.1.1.2 ∈ dualRect (d m' i') ((2 : ℝ) ^ u') := by
          rw [← hsh2]; exact mem_dualRect_shellIndex hd_i' z.1.1.2
        have hmul1 : ∀ j : Fin k, (z.1.1.1 j / (z.2.1 : ℤ)) * (z.2.1 : ℤ) = z.1.1.1 j := fun j ↦
          Int.ediv_mul_cancel (hdvd1 j)
        have hmul2 : ∀ j : Fin k, (z.1.1.2 j / (z.2.2 : ℤ)) * (z.2.2 : ℤ) = z.1.1.2 j := fun j ↦
          Int.ediv_mul_cancel (hdvd2 j)
        rw [Finset.mem_coe, mem_vtpSolutions_iff]
        dsimp only [enc]
        refine ⟨hn_mem, hn'_mem, ?_, ?_, fun j ↦ ?_, fun j ↦ ?_⟩
        · intro h0; apply z.1.2.1; ext j
          have h0j : z.1.1.1 j / (z.2.1 : ℤ) = 0 := congrFun h0 j
          rw [← hmul1 j, h0j, zero_mul]; rfl
        · intro h0; apply z.1.2.2.1; ext j
          have h0j : z.1.1.2 j / (z.2.2 : ℤ) = 0 := congrFun h0 j
          rw [← hmul2 j, h0j, zero_mul]; rfl
        · rw [← Int.cast_mul, ← Int.cast_mul, hmul1 j, hmul2 j]
          exact ⟨mem_dualRect_iff.mp hrect1 j, mem_dualRect_iff.mp hrect2 j⟩
        · rw [hmul1 j, hmul2 j, ← hxeq]; rfl
      · intro z₁ hz₁ z₂ hz₂ henc
        obtain ⟨_, hdvd1₁, hdvd2₁⟩ :=
          Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hz₁)).1
        obtain ⟨_, hdvd1₂, hdvd2₂⟩ :=
          Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hz₂)).1
        have ht1 : (fun j ↦ z₁.1.1.1 j / (z₁.2.1 : ℤ)) = (fun j ↦ z₂.1.1.1 j / (z₂.2.1 : ℤ)) :=
          congrArg Prod.fst henc
        have ht2 : (fun j ↦ z₁.1.1.2 j / (z₁.2.2 : ℤ)) = (fun j ↦ z₂.1.1.2 j / (z₂.2.2 : ℤ)) :=
          congrArg (fun q ↦ q.2.1) henc
        have hn_eq : z₁.2.1 = z₂.2.1 := congrArg (fun q ↦ q.2.2.1) henc
        have hn'_eq : z₁.2.2 = z₂.2.2 := congrArg (fun q ↦ q.2.2.2) henc
        have hξ1 : z₁.1.1.1 = z₂.1.1.1 := funext fun j ↦ by
          rw [← Int.ediv_mul_cancel (hdvd1₁ j), ← Int.ediv_mul_cancel (hdvd1₂ j),
            congrFun ht1 j, hn_eq]
        have hξ2 : z₁.1.1.2 = z₂.1.1.2 := funext fun j ↦ by
          rw [← Int.ediv_mul_cancel (hdvd2₁ j), ← Int.ediv_mul_cancel (hdvd2₂ j),
            congrFun ht2 j, hn'_eq]
        exact Prod.ext (Subtype.ext (Prod.ext hξ1 hξ2)) (Prod.ext hn_eq hn'_eq)
    have hcoef_nn : 0 ≤ coef := mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg C_L)
      (inv_nonneg.mpr (Nat.cast_nonneg _))) (inv_nonneg.mpr (Nat.cast_nonneg _)))
      (Real.rpow_nonneg two_pos.le _)
    have hsum_G_le : ∑ z ∈ G, aTerm z.2.1 z.2.2 z.1 ≤
        coef * ∑ x ∈ (freqBox k Q).erase 0,
          ‖measureFourierCoeff μ x‖ * ((vtpSolutions m m' B B' x).card : ℝ) := by
      calc ∑ z ∈ G, aTerm z.2.1 z.2.2 z.1
          ≤ coef * ∑ z ∈ G, ‖measureFourierCoeff μ (z.1.1.1 + z.1.1.2)‖ := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm_G
        _ = coef * ∑ x ∈ (freqBox k Q).erase 0,
              ‖measureFourierCoeff μ x‖ *
                ((G.filter (fun z ↦ z.1.1.1 + z.1.1.2 = x)).card : ℝ) := by
            rw [← Finset.sum_fiberwise_of_maps_to hG_maps_x]
            congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
            have hcongr : ∑ z ∈ G.filter (fun z ↦ z.1.1.1 + z.1.1.2 = x),
                ‖measureFourierCoeff μ (z.1.1.1 + z.1.1.2)‖ =
                ∑ _z ∈ G.filter (fun z ↦ z.1.1.1 + z.1.1.2 = x), ‖measureFourierCoeff μ x‖ :=
              Finset.sum_congr rfl fun z hz ↦ by rw [(Finset.mem_filter.mp hz).2]
            rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ coef * ∑ x ∈ (freqBox k Q).erase 0,
              ‖measureFourierCoeff μ x‖ * ((vtpSolutions m m' B B' x).card : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x hx ↦
              mul_le_mul_of_nonneg_left (by exact_mod_cast hfiber_card x hx) (norm_nonneg _))
              hcoef_nn
    have hpair : (2 : ℝ) ^ (-(((k + 5 : ℕ) : ℝ) * ((u : ℝ) + (u' : ℝ)))) *
        ∑ x ∈ (freqBox k Q).erase 0,
          ‖measureFourierCoeff μ x‖ * ((vtpSolutions m m' B B' x).card : ℝ) ≤
        (K₁ + K₂) * ((2 : ℝ)⁻¹) ^ u * ((2 : ℝ)⁻¹) ^ u' *
          (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (m' : ℝ) * (2 : ℝ) ^ (-δ * (m' : ℝ)) :=
      vtp_shell_pair_bound hk hs_lt_k hks_lt1 hτ_pos hCA_ge1 hε_pos hε_le1 hδ_pos
        hCμ hC₁ hC₂ hμ_box hN₁ hN₂ hE₁ hE₂ hm hmm' hB_nn hB'_nn hB_le hB'_le
    rw [hsum_eq_G]
    refine hsum_G_le.trans ?_
    dsimp only [coef]; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hpair (mul_nonneg (mul_nonneg (sq_nonneg C_L)
      (inv_nonneg.mpr (Nat.cast_nonneg _))) (inv_nonneg.mpr (Nat.cast_nonneg _)))
  let W : ℝ := C_L ^ 2 * (K₁ + K₂) * ((I m).card : ℝ)⁻¹ * ((I m').card : ℝ)⁻¹ *
    (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (m' : ℝ) * (2 : ℝ) ^ (-δ * (m' : ℝ))
  have hW_nn : 0 ≤ W := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (sq_nonneg C_L) hK12_pos.le)
    (inv_nonneg.mpr (Nat.cast_nonneg _))) (inv_nonneg.mpr (Nat.cast_nonneg _)))
    (Real.rpow_nonneg two_pos.le _)) (Real.rpow_nonneg two_pos.le _))
    (Real.rpow_nonneg two_pos.le _)
  calc ∑ q ∈ Finset.range (U + 1) ×ˢ Finset.range (U' + 1),
        ∑ p ∈ F.filter (fun p ↦ sh p = q),
          ∑ n ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m),
            ∑ n' ∈ Finset.Ico (2 ^ (m' - 1)) (2 ^ m'), aTerm n n' p
      ≤ W * ∑ q ∈ Finset.range (U + 1) ×ˢ Finset.range (U' + 1),
          ((2 : ℝ)⁻¹) ^ q.1 * ((2 : ℝ)⁻¹) ^ q.2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun q hq ↦ (hfiber_bound q hq).trans_eq (by dsimp only [W]; ring)
    _ ≤ W * 4 := mul_le_mul_of_nonneg_left (sum_product_half_pow_le_four (U + 1) (U' + 1)) hW_nn
    _ = 4 * C_L ^ 2 * (K₁ + K₂) * ((I m).card : ℝ)⁻¹ * ((I m').card : ℝ)⁻¹ *
          (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (m' : ℝ) * (2 : ℝ) ^ (-δ * (m' : ℝ)) := by
        dsimp only [W]; ring

/-- **Quantitative dyadic variance difference bound (§4.3)**: under `\eqref{MainAssumption}`
with exponent $s \in (k - (k-1)/(k+1), \dim_{\ell^1}(\mu))$ and sufficiently small $\tau > 0$,
there exist $C_{\mathrm{vtp}} > 0$ and $\delta > 0$ such that for every $M \in \mathbb{N}$,
$|V_{2^M - 1}(\mu) - V_{2^M - 1}(\lambda_k)| \le C_{\mathrm{vtp}} \sum_{1 \le m \le m' \le M}
u_m u_{m'} 2^{-\delta m'}$, where $u_m = \sum_{n \in D_m} \lambda_k(f_n)$. -/
theorem abs_momentVN_sub_lebesgue_admissible_le {k : ℕ} (hk : 1 ≤ k)
    (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ]
    (hμ_supp : μ (Set.Icc (0 : Fin k → ℝ) 1)ᶜ = 0)
    {s τ c₁ c_d : ℝ} (hs_gt : (k : ℝ) - ((k : ℝ) - 1) / ((k : ℝ) + 1) < s)
    (hs_lt : s < fourierL1Dim μ) (hτ_pos : 0 < τ)
    (hτ_small : ((k : ℝ) + 5) * τ < ((k : ℝ) - 1) / (k : ℝ) - ((k : ℝ) - s) * (1 + 1 / (k : ℝ)))
    (hc₁ : 0 < c₁) (hc_d : 0 < c_d)
    {w : ℝ → ℝ} (hw_smooth : ContDiff ℝ ∞ w) (hw_supp : HasCompactSupport w)
    (hw_nonneg : ∀ x, 0 ≤ w x) (hw_int : 0 < ∫ t : ℝ, w t) (y : Fin k → ℝ)
    {ι : Type*} (I : ℕ → Finset ι) (d : ℕ → ι → Fin k → ℝ) (fd : ℕ → ℝ)
    (hfd_lb : ∀ (m : ℕ), 1 ≤ m → c_d * (2 : ℝ) ^ (-(1 + (1 + τ) / (k : ℝ)) * (m : ℝ)) ≤ fd m)
    (hd_lb : ∀ (m : ℕ), 1 ≤ m → ∀ i ∈ I m, ∀ j : Fin k,
      c₁ * (2 : ℝ) ^ (-τ * (m : ℝ)) * fd m ≤ d m i j)
    (hd_vol : ∀ (m : ℕ), 1 ≤ m → ∃ V_m : ℝ, ∀ i ∈ I m, ∏ j : Fin k, d m i j = V_m) :
    ∃ C_vtp > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ M : ℕ,
      |momentVN μ (admissibleFunc w y I d) (2 ^ M - 1) -
        momentVN (unitCubeLebesgue k) (admissibleFunc w y I d) (2 ^ M - 1)| ≤
      C_vtp * ∑ m ∈ Finset.Icc 1 M, ∑ m' ∈ Finset.Icc m M,
        (∑ n ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m),
          lebesgueCubeIntegral (admissibleFunc w y I d n)) *
        (∑ n' ∈ Finset.Ico (2 ^ (m' - 1)) (2 ^ m'),
          lebesgueCubeIntegral (admissibleFunc w y I d n')) *
        (2 : ℝ) ^ (-δ * (m' : ℝ)) := by
  have hμ_pos : 0 < μ (Set.Icc (0 : Fin k → ℝ) 1) := by
    rw [(prob_compl_eq_zero_iff isClosed_Icc.measurableSet).mp hμ_supp]; exact zero_lt_one
  have hk2 : 2 ≤ k := by
    by_contra hlt; have hk1 : k = 1 := by omega
    subst hk1
    have hdim_le : fourierL1Dim μ ≤ (1 : ℝ) := by
      rw [fourierL1Dim_def]; simpa using fourierLtDim_le_dim zero_le_one μ hμ_pos
    norm_num at hs_gt; linarith
  obtain ⟨C₀, hC₀, δ, hδ, hblock⟩ := vtp_block_inner_bound hk2 hμ_supp hs_gt hs_lt hτ_pos hτ_small
    hc₁ hc_d hw_smooth hw_supp hw_nonneg hw_int y I d fd hfd_lb hd_lb hd_vol
  have hfd_pos : ∀ (r : ℕ), 1 ≤ r → 0 < fd r := fun r hr ↦
    lt_of_lt_of_le (by positivity) (hfd_lb r hr)
  have hd_pos : ∀ (r : ℕ), 1 ≤ r → ∀ a ∈ I r, ∀ j : Fin k, 0 < d r a j := fun r hr a ha j ↦
    lt_of_lt_of_le (mul_pos (mul_pos hc₁ (Real.rpow_pos_of_pos two_pos _)) (hfd_pos r hr))
      (hd_lb r hr a ha j)
  let f := admissibleFunc w y I d
  let u : ℕ → ℝ := fun m ↦ ∑ n ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m), lebesgueCubeIntegral (f n)
  have hu_nn : ∀ m, 0 ≤ u m := fun m ↦ Finset.sum_nonneg fun n _ ↦ by
    rw [lebesgueCubeIntegral_def]
    exact setIntegral_nonneg isClosed_Icc.measurableSet fun x _ ↦
      admissibleFunc_nonneg hw_nonneg y I d n x
  refine ⟨2 * (2 : ℝ) ^ (2 * (k + 1)) * C₀, by positivity, δ, hδ, fun M ↦ ?_⟩
  let I_n : ℕ → Finset ι := fun n ↦ I (Nat.log 2 n + 1)
  let d_n : ℕ → ι → Fin k → ℝ := fun n ↦ d (Nat.log 2 n + 1)
  have hd_n : ∀ n ∈ Finset.Icc 1 (2 ^ M - 1), ∀ i ∈ I_n n, ∀ j : Fin k, 0 < d_n n i j :=
    fun n _ i hi j ↦ hd_pos (Nat.log 2 n + 1) (by omega) i hi j
  have hg_n : ∀ n ∈ Finset.Icc 1 (2 ^ M - 1), ∀ x : Fin k → ℝ,
      f n x = ∑ i ∈ I_n n, periodizedRectBump w y n (d_n n i) x := fun n hn x ↦ by
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    simp [f, I_n, d_n, admissibleFunc_def, hn0]
  have habs := abs_momentVN_sub_lebesgue_le hw_smooth hw_supp y I_n d_n (2 ^ M - 1) hd_n f hg_n
    μ hμ_supp
  let P := {p : (Fin k → ℤ) × (Fin k → ℤ) // p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0}
  let term : ℕ → ℕ → ℝ := fun n n' ↦ ∑' p : P,
    ‖∑ i ∈ I_n n, periodizedCoeff w y n (d_n n i) p.1.1‖ *
    ‖∑ i' ∈ I_n n', periodizedCoeff w y n' (d_n n' i') p.1.2‖ *
    ‖measureFourierCoeff μ (p.1.1 + p.1.2)‖
  let T : ℕ → ℕ → ℝ := fun m m' ↦
    ∑ n ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m), ∑ n' ∈ Finset.Ico (2 ^ (m' - 1)) (2 ^ m'), term n n'
  have hT_nn : ∀ m m', 0 ≤ T m m' := fun m m' ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ by positivity
  have hT_symm : ∀ m m', T m m' = T m' m := fun m m' ↦ by
    dsimp only [T]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n' _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only [term]
    let sw : P ≃ P :=
      { toFun := fun p ↦ ⟨(p.1.2, p.1.1), p.2.2.1, p.2.1, by
          dsimp only; rw [add_comm]; exact p.2.2.2⟩
        invFun := fun p ↦ ⟨(p.1.2, p.1.1), p.2.2.1, p.2.1, by
          dsimp only; rw [add_comm]; exact p.2.2.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    rw [← sw.tsum_eq]; refine tsum_congr fun p ↦ ?_
    change ‖∑ i ∈ I_n n, periodizedCoeff w y n (d_n n i) p.1.2‖ *
        ‖∑ i' ∈ I_n n', periodizedCoeff w y n' (d_n n' i') p.1.1‖ *
        ‖measureFourierCoeff μ (p.1.2 + p.1.1)‖ = _
    rw [add_comm p.1.2 p.1.1]; ring
  have hsplit_dyadic : (∑ n ∈ Finset.Icc 1 (2 ^ M - 1), ∑ n' ∈ Finset.Icc 1 (2 ^ M - 1),
      term n n') = ∑ m ∈ Finset.Icc 1 M, ∑ m' ∈ Finset.Icc 1 M, T m m' := by
    rw [finset_Icc_two_pow_sub_one_eq_biUnion M,
      Finset.sum_biUnion (pairwiseDisjoint_dyadic_Ico M)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp_rw [Finset.sum_biUnion (pairwiseDisjoint_dyadic_Ico M)]; rw [Finset.sum_comm]
  have hsymm_le : ∑ m ∈ Finset.Icc 1 M, ∑ m' ∈ Finset.Icc 1 M, T m m' ≤
      2 * ∑ m ∈ Finset.Icc 1 M, ∑ m' ∈ Finset.Icc m M, T m m' := by
    have hsplit : ∀ m ∈ Finset.Icc 1 M, ∑ m' ∈ Finset.Icc 1 M, T m m' ≤
        (∑ m' ∈ Finset.Icc m M, T m m') + ∑ m' ∈ Finset.Icc 1 m, T m m' := fun m hm ↦ by
      have hdisj : Disjoint (Finset.Icc m M) (Finset.Ico 1 m) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2; simp only [Finset.mem_Icc, Finset.mem_Ico] at hx1 hx2; omega
      have heq_u : Finset.Icc 1 M = Finset.Icc m M ∪ Finset.Ico 1 m := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
        have := (Finset.mem_Icc.mp hm).1; have := (Finset.mem_Icc.mp hm).2; omega
      rw [heq_u, Finset.sum_union hdisj]
      exact add_le_add le_rfl
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.Ico_subset_Icc_self fun _ _ _ ↦ hT_nn _ _)
    have hlow_eq : ∑ m ∈ Finset.Icc 1 M, ∑ m' ∈ Finset.Icc 1 m, T m m' =
        ∑ m' ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Icc m' M, T m' m := by
      have h1 : ∀ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc 1 a, T a b =
          ∑ b ∈ Finset.Icc 1 M, if b ≤ a then T a b else 0 := fun a ha ↦ by
        rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext b; simp only [Finset.mem_Icc, Finset.mem_filter]
        have := (Finset.mem_Icc.mp ha).2; omega
      have h2 : ∀ b ∈ Finset.Icc 1 M, ∑ a ∈ Finset.Icc b M, T b a =
          ∑ a ∈ Finset.Icc 1 M, if b ≤ a then T b a else 0 := fun b hb ↦ by
        rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext a; simp only [Finset.mem_Icc, Finset.mem_filter]
        have := (Finset.mem_Icc.mp hb).1; omega
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]; refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [h2 b hb]; refine Finset.sum_congr rfl fun a _ ↦ ?_; split_ifs <;> simp [hT_symm]
    calc ∑ m ∈ Finset.Icc 1 M, ∑ m' ∈ Finset.Icc 1 M, T m m'
        ≤ ∑ m ∈ Finset.Icc 1 M,
            ((∑ m' ∈ Finset.Icc m M, T m m') + ∑ m' ∈ Finset.Icc 1 m, T m m') :=
          Finset.sum_le_sum hsplit
      _ = (∑ m ∈ Finset.Icc 1 M, ∑ m' ∈ Finset.Icc m M, T m m') +
            ∑ m ∈ Finset.Icc 1 M, ∑ m' ∈ Finset.Icc 1 m, T m m' := Finset.sum_add_distrib
      _ = 2 * ∑ m ∈ Finset.Icc 1 M, ∑ m' ∈ Finset.Icc m M, T m m' := by rw [hlow_eq]; ring
  have hT_bound : ∀ m ∈ Finset.Icc 1 M, ∀ m' ∈ Finset.Icc m M,
      T m m' ≤ (2 : ℝ) ^ (2 * (k + 1)) * C₀ * u m * u m' * (2 : ℝ) ^ (-δ * (m' : ℝ)) := by
    intro m hm m' hm'
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmm' : m ≤ m' := (Finset.mem_Icc.mp hm').1
    have hm'1 : 1 ≤ m' := le_trans hm1 hmm'
    have hrhs_nn : 0 ≤ (2 : ℝ) ^ (2 * (k + 1)) * C₀ * u m * u m' * (2 : ℝ) ^ (-δ * (m' : ℝ)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) hC₀.le)
        (hu_nn m)) (hu_nn m')) (Real.rpow_nonneg two_pos.le _)
    rcases (I m).eq_empty_or_nonempty with hIm | hIm_ne
    · have hT0 : T m m' = 0 := Finset.sum_eq_zero fun n hn ↦ Finset.sum_eq_zero fun _ _ ↦ by
        dsimp only [term]
        have hI0 : I_n n = ∅ := by dsimp only [I_n]; rw [log_add_one_eq_of_mem_Ico hm1 hn, hIm]
        refine (tsum_congr fun p ↦ ?_).trans tsum_zero
        rw [hI0, Finset.sum_empty, norm_zero, zero_mul, zero_mul]
      rw [hT0]; exact hrhs_nn
    rcases (I m').eq_empty_or_nonempty with hIm' | hIm'_ne
    · have hT0 : T m m' = 0 := Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun n' hn' ↦ by
        dsimp only [term]
        have hI0 : I_n n' = ∅ := by dsimp only [I_n]; rw [log_add_one_eq_of_mem_Ico hm'1 hn', hIm']
        refine (tsum_congr fun p ↦ ?_).trans tsum_zero
        rw [hI0, Finset.sum_empty, norm_zero, mul_zero, zero_mul]
      rw [hT0]; exact hrhs_nn
    obtain ⟨V_m, hvol_m⟩ := hd_vol m hm1; obtain ⟨V_m', hvol_m'⟩ := hd_vol m' hm'1
    have hL_pos_of : ∀ {r : ℕ} (hr : 1 ≤ r) (hIr : (I r).Nonempty) {V_r : ℝ}
        (hvr : ∀ i ∈ I r, ∏ j : Fin k, d r i j = V_r) {q : ℕ}
        (hq : q ∈ Finset.Ico (2 ^ (r - 1)) (2 ^ r)), 0 < lebesgueCubeIntegral (f q) := by
      intro r hr ⟨i₀, hi₀⟩ V_r hvr q hq
      have hV : 0 < V_r := by
        rw [← hvr i₀ hi₀]; exact Finset.prod_pos fun j _ ↦ hd_pos r hr i₀ hi₀ j
      have hcard : (0 : ℝ) < ((I r).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨i₀, hi₀⟩
      have hq_pos : (0 : ℝ) < (q : ℝ) := by
        exact_mod_cast le_trans Nat.one_le_two_pow (Finset.mem_Ico.mp hq).1
      rw [lebesgueCubeIntegral_admissibleFunc_of_mem_Ico hw_smooth.continuous hw_supp y I d hr
        hq (hd_pos r hr) hvr]
      exact mul_pos (mul_pos (mul_pos hcard (pow_pos hq_pos k)) hV) (pow_pos hw_int k)
    have hterm_le : ∀ n ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m),
        ∀ n' ∈ Finset.Ico (2 ^ (m' - 1)) (2 ^ m'),
        term n n' ≤ ((2 : ℝ) ^ (2 * (k + 1)) * (2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (-(m' : ℝ)) *
          u m * u m') *
          ∑ i ∈ I m, ∑ i' ∈ I m',
            ∑' p : P,
              ‖periodizedCoeff w y n (d m i) p.1.1 / (lebesgueCubeIntegral (f n) : ℂ)‖ *
              ‖periodizedCoeff w y n' (d m' i') p.1.2 / (lebesgueCubeIntegral (f n') : ℂ)‖ *
              ‖measureFourierCoeff μ (p.1.1 + p.1.2)‖ := by
      intro n hn n' hn'
      have hn1 : 1 ≤ n := le_trans Nat.one_le_two_pow (Finset.mem_Ico.mp hn).1
      have hn'1 : 1 ≤ n' := le_trans Nat.one_le_two_pow (Finset.mem_Ico.mp hn').1
      have hlog : Nat.log 2 n + 1 = m := log_add_one_eq_of_mem_Ico hm1 hn
      have hlog' : Nat.log 2 n' + 1 = m' := log_add_one_eq_of_mem_Ico hm'1 hn'
      have hLn_pos := hL_pos_of hm1 hIm_ne hvol_m hn
      have hLn'_pos := hL_pos_of hm'1 hIm'_ne hvol_m' hn'
      have hLn_le := lebesgueCubeIntegral_admissibleFunc_le_dyadic hw_smooth.continuous hw_supp
        hw_nonneg y I d hm1 hn (hd_pos m hm1) hvol_m
      have hLn'_le := lebesgueCubeIntegral_admissibleFunc_le_dyadic hw_smooth.continuous hw_supp
        hw_nonneg y I d hm'1 hn' (hd_pos m' hm'1) hvol_m'
      let normProd : ι → ι → P → ℝ := fun i i' p ↦
        ‖periodizedCoeff w y n (d m i) p.1.1 / (lebesgueCubeIntegral (f n) : ℂ)‖ *
        ‖periodizedCoeff w y n' (d m' i') p.1.2 / (lebesgueCubeIntegral (f n') : ℂ)‖ *
        ‖measureFourierCoeff μ (p.1.1 + p.1.2)‖
      have hsum_ii' : ∀ i ∈ I m, ∀ i' ∈ I m', Summable (normProd i i') := fun i hi i' hi' ↦ by
        have hs1 := (summable_norm_periodizedCoeff hw_smooth hw_supp hn1
          (hd_pos m hm1 i hi) y).div_const ‖(lebesgueCubeIntegral (f n) : ℂ)‖
        have hs2 := (summable_norm_periodizedCoeff hw_smooth hw_supp hn'1
          (hd_pos m' hm'1 i' hi') y).div_const ‖(lebesgueCubeIntegral (f n') : ℂ)‖
        simpa only [normProd, norm_div] using summable_coeff_prod (μ := μ)
          (fun _ ↦ by positivity) (fun _ ↦ by positivity) hs1 hs2
      have hsum_lhs : Summable (fun p : P ↦
          ‖∑ i ∈ I_n n, periodizedCoeff w y n (d_n n i) p.1.1‖ *
          ‖∑ i' ∈ I_n n', periodizedCoeff w y n' (d_n n' i') p.1.2‖ *
          ‖measureFourierCoeff μ (p.1.1 + p.1.2)‖) := by
        have hs1 : Summable (fun ξ ↦ ‖∑ i ∈ I m, periodizedCoeff w y n (d m i) ξ‖) :=
          Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_sum_le _ _)
            (summable_sum fun i hi ↦
              summable_norm_periodizedCoeff hw_smooth hw_supp hn1 (hd_pos m hm1 i hi) y)
        have hs2 : Summable (fun ξ ↦ ‖∑ i' ∈ I m', periodizedCoeff w y n' (d m' i') ξ‖) :=
          Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_sum_le _ _)
            (summable_sum fun i' hi' ↦
              summable_norm_periodizedCoeff hw_smooth hw_supp hn'1 (hd_pos m' hm'1 i' hi') y)
        simpa only [I_n, d_n, hlog, hlog'] using summable_coeff_prod (μ := μ)
          (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) hs1 hs2
      have hsum_rhs : Summable (fun p : P ↦
          (lebesgueCubeIntegral (f n) * lebesgueCubeIntegral (f n')) *
            ∑ i ∈ I m, ∑ i' ∈ I m', normProd i i' p) :=
        (summable_sum fun i hi ↦ summable_sum fun i' hi' ↦ hsum_ii' i hi i' hi').mul_left _
      have hpw : ∀ p : P,
          ‖∑ i ∈ I_n n, periodizedCoeff w y n (d_n n i) p.1.1‖ *
          ‖∑ i' ∈ I_n n', periodizedCoeff w y n' (d_n n' i') p.1.2‖ *
          ‖measureFourierCoeff μ (p.1.1 + p.1.2)‖ ≤
          (lebesgueCubeIntegral (f n) * lebesgueCubeIntegral (f n')) *
            ∑ i ∈ I m, ∑ i' ∈ I m', normProd i i' p := fun p ↦ by
        simp only [I_n, d_n, hlog, hlog']
        let S₁ := ∑ i ∈ I m,
          ‖periodizedCoeff w y n (d m i) p.1.1 / (lebesgueCubeIntegral (f n) : ℂ)‖
        let S₂ := ∑ i' ∈ I m',
          ‖periodizedCoeff w y n' (d m' i') p.1.2 / (lebesgueCubeIntegral (f n') : ℂ)‖
        have h1 : ‖∑ i ∈ I m, periodizedCoeff w y n (d m i) p.1.1‖ ≤
            lebesgueCubeIntegral (f n) * S₁ := by
          dsimp only [S₁]; rw [Finset.mul_sum]
          refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hLn_pos.le,
            mul_div_cancel₀ _ hLn_pos.ne']
        have h2 : ‖∑ i' ∈ I m', periodizedCoeff w y n' (d m' i') p.1.2‖ ≤
            lebesgueCubeIntegral (f n') * S₂ := by
          dsimp only [S₂]; rw [Finset.mul_sum]
          refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i' _ ↦ ?_)
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hLn'_pos.le,
            mul_div_cancel₀ _ hLn'_pos.ne']
        calc ‖∑ i ∈ I m, periodizedCoeff w y n (d m i) p.1.1‖ *
              ‖∑ i' ∈ I m', periodizedCoeff w y n' (d m' i') p.1.2‖ *
              ‖measureFourierCoeff μ (p.1.1 + p.1.2)‖
            ≤ (lebesgueCubeIntegral (f n) * S₁) * (lebesgueCubeIntegral (f n') * S₂) *
              ‖measureFourierCoeff μ (p.1.1 + p.1.2)‖ := by gcongr
          _ = (lebesgueCubeIntegral (f n) * lebesgueCubeIntegral (f n')) *
              ((S₁ * S₂) * ‖measureFourierCoeff μ (p.1.1 + p.1.2)‖) := by ring
          _ = (lebesgueCubeIntegral (f n) * lebesgueCubeIntegral (f n')) *
              ∑ i ∈ I m, ∑ i' ∈ I m', normProd i i' p := by
              congr 1; dsimp only [S₁, S₂, normProd]
              rw [Finset.sum_mul, Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum, Finset.sum_mul]
      have htsum_le := hsum_lhs.tsum_le_tsum hpw hsum_rhs
      rw [tsum_mul_left, Summable.tsum_finsetSum fun i hi ↦
        summable_sum fun i' hi' ↦ hsum_ii' i hi i' hi'] at htsum_le
      have hinner_eq : (∑ i ∈ I m, ∑' p : P, ∑ i' ∈ I m', normProd i i' p) =
          ∑ i ∈ I m, ∑ i' ∈ I m', ∑' p : P, normProd i i' p :=
        Finset.sum_congr rfl fun i hi ↦ Summable.tsum_finsetSum fun i' hi' ↦ hsum_ii' i hi i' hi'
      rw [hinner_eq] at htsum_le
      have hLL_le : lebesgueCubeIntegral (f n) * lebesgueCubeIntegral (f n') ≤
          (2 : ℝ) ^ (2 * (k + 1)) * (2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (-(m' : ℝ)) * u m * u m' := by
        have hbn_nn : 0 ≤ (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (-(m : ℝ)) * u m :=
          mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) (Real.rpow_nonneg two_pos.le _))
            (hu_nn m)
        exact (mul_le_mul hLn_le hLn'_le hLn'_pos.le hbn_nn).trans_eq
          (by rw [two_mul, pow_add]; ring)
      exact htsum_le.trans (mul_le_mul_of_nonneg_right hLL_le
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦
          by dsimp only [normProd]; positivity))
    let qTerm : ℕ → ℕ → ι → ι → ℝ := fun n n' i i' ↦ ∑' p : P,
      ‖periodizedCoeff w y n (d m i) p.1.1 / (lebesgueCubeIntegral (f n) : ℂ)‖ *
      ‖periodizedCoeff w y n' (d m' i') p.1.2 / (lebesgueCubeIntegral (f n') : ℂ)‖ *
      ‖measureFourierCoeff μ (p.1.1 + p.1.2)‖
    let fac : ℝ := (2 : ℝ) ^ (2 * (k + 1)) * (2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (-(m' : ℝ)) *
      u m * u m'
    have hT_le : T m m' ≤ fac * ∑ i ∈ I m, ∑ i' ∈ I m',
        ∑ n ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m),
          ∑ n' ∈ Finset.Ico (2 ^ (m' - 1)) (2 ^ m'), qTerm n n' i i' := by
      dsimp only [T]
      calc ∑ n ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m),
            ∑ n' ∈ Finset.Ico (2 ^ (m' - 1)) (2 ^ m'), term n n'
          ≤ ∑ n ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m),
              ∑ n' ∈ Finset.Ico (2 ^ (m' - 1)) (2 ^ m'),
                fac * ∑ i ∈ I m, ∑ i' ∈ I m', qTerm n n' i i' :=
            Finset.sum_le_sum fun n hn ↦ Finset.sum_le_sum fun n' hn' ↦ hterm_le n hn n' hn'
        _ = fac * ∑ n ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m),
              ∑ n' ∈ Finset.Ico (2 ^ (m' - 1)) (2 ^ m'),
                ∑ i ∈ I m, ∑ i' ∈ I m', qTerm n n' i i' := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun n _ ↦ (Finset.mul_sum _ _ _).symm
        _ = fac * ∑ i ∈ I m, ∑ i' ∈ I m',
              ∑ n ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m),
                ∑ n' ∈ Finset.Ico (2 ^ (m' - 1)) (2 ^ m'), qTerm n n' i i' := by
            rw [sum_quad_swap]
    have hcard_m : ((I m).card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hIm_ne).ne'
    have hcard_m' : ((I m').card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hIm'_ne).ne'
    have havg : (∑ i ∈ I m, ∑ i' ∈ I m',
        ∑ n ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ m),
          ∑ n' ∈ Finset.Ico (2 ^ (m' - 1)) (2 ^ m'), qTerm n n' i i') ≤
        C₀ * (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (m' : ℝ) * (2 : ℝ) ^ (-δ * (m' : ℝ)) := by
      calc _ ≤ ∑ _i ∈ I m, ∑ _i' ∈ I m',
            (C₀ * ((I m).card : ℝ)⁻¹ * ((I m').card : ℝ)⁻¹ *
              (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (m' : ℝ) * (2 : ℝ) ^ (-δ * (m' : ℝ))) :=
            Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun i' hi' ↦
              hblock m m' hm1 hmm' i hi i' hi'
        _ = ((I m).card : ℝ) * (((I m').card : ℝ) *
              (C₀ * ((I m).card : ℝ)⁻¹ * ((I m').card : ℝ)⁻¹ *
                (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (m' : ℝ) * (2 : ℝ) ^ (-δ * (m' : ℝ)))) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = C₀ * (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (m' : ℝ) * (2 : ℝ) ^ (-δ * (m' : ℝ)) := by
            field_simp [hcard_m, hcard_m']
    have hcancel_m : (2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (m : ℝ) = 1 := by
      rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
    have hcancel_m' : (2 : ℝ) ^ (-(m' : ℝ)) * (2 : ℝ) ^ (m' : ℝ) = 1 := by
      rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
    have hfac_nn : 0 ≤ fac := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (pow_nonneg zero_le_two _) (Real.rpow_nonneg two_pos.le _))
      (Real.rpow_nonneg two_pos.le _)) (hu_nn m)) (hu_nn m')
    refine hT_le.trans ((mul_le_mul_of_nonneg_left havg hfac_nn).trans_eq ?_)
    dsimp only [fac]
    calc (2 : ℝ) ^ (2 * (k + 1)) * (2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (-(m' : ℝ)) * u m * u m' *
          (C₀ * (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (m' : ℝ) * (2 : ℝ) ^ (-δ * (m' : ℝ)))
        = (2 : ℝ) ^ (2 * (k + 1)) * C₀ * u m * u m' * (2 : ℝ) ^ (-δ * (m' : ℝ)) *
          ((2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (m : ℝ)) *
          ((2 : ℝ) ^ (-(m' : ℝ)) * (2 : ℝ) ^ (m' : ℝ)) := by ring
      _ = (2 : ℝ) ^ (2 * (k + 1)) * C₀ * u m * u m' * (2 : ℝ) ^ (-δ * (m' : ℝ)) := by
          rw [hcancel_m, hcancel_m', mul_one, mul_one]
  calc |momentVN μ f (2 ^ M - 1) - momentVN (unitCubeLebesgue k) f (2 ^ M - 1)|
      ≤ ∑ n ∈ Finset.Icc 1 (2 ^ M - 1), ∑ n' ∈ Finset.Icc 1 (2 ^ M - 1), term n n' := habs
    _ = ∑ m ∈ Finset.Icc 1 M, ∑ m' ∈ Finset.Icc 1 M, T m m' := hsplit_dyadic
    _ ≤ 2 * ∑ m ∈ Finset.Icc 1 M, ∑ m' ∈ Finset.Icc m M, T m m' := hsymm_le
    _ ≤ 2 * ∑ m ∈ Finset.Icc 1 M, ∑ m' ∈ Finset.Icc m M,
          ((2 : ℝ) ^ (2 * (k + 1)) * C₀ * u m * u m' * (2 : ℝ) ^ (-δ * (m' : ℝ))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm ↦
          Finset.sum_le_sum fun m' hm' ↦ hT_bound m hm m' hm') zero_le_two
    _ = 2 * (2 : ℝ) ^ (2 * (k + 1)) * C₀ *
          ∑ m ∈ Finset.Icc 1 M, ∑ m' ∈ Finset.Icc m M,
            u m * u m' * (2 : ℝ) ^ (-δ * (m' : ℝ)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum (Finset.Icc m M)]
        exact Finset.sum_congr rfl fun m' _ ↦ by ring

end Papers.arxiv_2412_12070
