module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tingyu Tao, "Optimization of the Implicit Constant for Upper Bounds for Moments of the Riemann
Zeta Function", arXiv:2407.20023 (v1), https://arxiv.org/abs/2407.20023v1. Original paper
copyright (c) 2024 the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2407_20023/README.md. -/

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Riemann Zeta Moments, Harper Dyadic Sequences, and Interval Splitting

Foundational definitions and partition results for Harper's dyadic prime-block decomposition of
$\int_T^{2T} |\zeta(1/2 + it)|^{2k}\,dt$ from Tingyu Tao, *Optimization of the Implicit Constant
for Upper Bounds for Moments of the Riemann Zeta Function* (`arXiv:2407.20023v1`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2407_20023`:
- **Moments**: `zetaMoment`, `zetaDyadicMoment`, `zetaMoment_def`, `zetaMoment_nonneg`,
  `zetaDyadicMoment_def`, `zetaDyadicMoment_nonneg`, `zetaDyadicMoment_eq_setIntegral_Icc`,
  `zetaDyadicMoment_eq_zetaMoment_sub`.
- **Harper sequence & cutoff index**: `harperBeta`, `harperBeta_def`, `harperBeta_zero`,
  `harperBeta_succ`, `harperBeta_nonneg`, `harperBeta_pos`, `harperBeta_strictMono`,
  `harperBeta_ratio`, `harperBeta_eq_pow_mul`, `exists_exp_neg_lt_harperBeta`, `harperIndex`,
  `one_le_harperIndex`, `exp_neg_lt_harperBeta_harperIndex`, `harperBeta_harperIndex_sub_one_le`,
  `harperIndex_eq_one_add_max`, `two_le_harperIndex_of_beta_one_le`,
  `harperIndex_sub_le_log_div`, `harperIndex_sub_le_inv_div`.
- **Prime blocks, Dirichlet sums, and partition sets**: `harperBlockPrimes`, `harperG`,
  `harperSetT`, `harperSetTFull`, `harperSetS`, `continuous_harperG`, `sum_harperG_eq_primeSum`,
  `measurableSet_harperSetT`, `measurableSet_harperSetTFull`, `measurableSet_harperSetS`.
- **Covering, partition, integrability, and integral splitting**:
  `harperSetTFull_subset_harperSetT`, `disjoint_harperSetS`, `disjoint_harperSetTFull_harperSetS`,
  `Icc_eq_harperSetT_union_biUnion_harperSetS`, `Icc_eq_harperSetTFull_union_biUnion_harperSetS`,
  `continuous_norm_riemannZeta_rpow`, `integrableOn_norm_riemannZeta_rpow`,
  `zetaDyadicMoment_eq_harperSetTFull_add_sum_harperSetS`,
  `zetaDyadicMoment_le_harperSetT_add_sum_harperSetS`.
- **Concrete non-vacuity checks**: `tao_params_harperIndex_witness`,
  `explicit_harperIndex_eq_four_witness`, `explicit_harperSetT_nonempty_witness`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2407.20023v1`):
- Line 41 ($I_k(T)$): `zetaMoment`.
- Lines 52, 98 (dyadic moment): `zetaDyadicMoment`.
- Line 78 ($\beta_0, \beta_i$): `harperBeta`.
- Line 80 ($\mathcal{I}_{k, T}$): `harperIndex`, `harperIndex_eq_one_add_max`.
- Line 82 ($G_{(i, j)}(t)$): `harperBlockPrimes`, `harperG`.
- Line 84 ($\mathcal{T}_{k, T}$): `harperSetT`.
- Lines 87–88 ($\mathcal{S}_{k, T}(j)$): `harperSetS`.
- Line 94 (covering of $[T, 2T]$): `Icc_eq_harperSetT_union_biUnion_harperSetS`.
- Line 98 (`\label{e2}`, integral decomposition):
  `zetaDyadicMoment_le_harperSetT_add_sum_harperSetS`,
  `zetaDyadicMoment_eq_harperSetTFull_add_sum_harperSetS`.
- Lines 118–119 & 332 ($\mathcal{I} - j$ upper bound): `harperIndex_sub_le_log_div`,
  `harperIndex_sub_le_inv_div`.

## Formalization Notes

In `main.tex` (`arXiv:2407.20023v1`) line 84, $\mathcal{T}$ only
constrains the final index $l = \mathcal{I}$, whereas $\mathcal{S}(j)$ in lines 87–88 constrains
all $i \le l \le \mathcal{I}$; hence $\mathcal{T}$ is a superset of the disjoint complement
$\mathcal{T}_{\mathrm{full}}$ (`harperSetTFull_subset_harperSetT`). The exact equality in line 98
holds with $\mathcal{T}_{\mathrm{full}}$ (`zetaDyadicMoment_eq_harperSetTFull_add_sum_harperSetS`),
and the upper bound holds with $\mathcal{T}$ (`zetaDyadicMoment_le_harperSetT_add_sum_harperSetS`).
-/

@[expose] public section

open MeasureTheory

namespace Papers.arxiv_2407_20023

/-! ### Moments of the Riemann Zeta Function -/

/-- The $2k$-th moment of the Riemann zeta function on $[0, T]$:
$I_k(T) = \int_0^T |\zeta(1/2 + it)|^{2k}\,dt$. -/
noncomputable def zetaMoment (k T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k)

/-- Definitional unfolding of `Papers.arxiv_2407_20023.zetaMoment`. -/
lemma zetaMoment_def (k T : ℝ) : zetaMoment k T =
    ∫ t in (0 : ℝ)..T, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k) := rfl

/-- Nonnegativity of `Papers.arxiv_2407_20023.zetaMoment` when $0 \le T$. -/
theorem zetaMoment_nonneg (k : ℝ) {T : ℝ} (hT : 0 ≤ T) : 0 ≤ zetaMoment k T :=
  zetaMoment_def k T ▸
    intervalIntegral.integral_nonneg hT fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _

/-- The dyadic $2k$-th moment of the Riemann zeta function on $[T, 2T]$:
$\int_T^{2T} |\zeta(1/2 + it)|^{2k}\,dt$. -/
noncomputable def zetaDyadicMoment (k T : ℝ) : ℝ :=
  ∫ t in T..(2 * T), ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k)

/-- Definitional unfolding of `Papers.arxiv_2407_20023.zetaDyadicMoment`. -/
lemma zetaDyadicMoment_def (k T : ℝ) : zetaDyadicMoment k T =
    ∫ t in T..(2 * T), ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k) := rfl

/-- Nonnegativity of `Papers.arxiv_2407_20023.zetaDyadicMoment` when $0 \le T$. -/
theorem zetaDyadicMoment_nonneg (k : ℝ) {T : ℝ} (hT : 0 ≤ T) : 0 ≤ zetaDyadicMoment k T :=
  zetaDyadicMoment_def k T ▸
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _

/-- When $0 \le T$, the dyadic interval integral equals the set integral over $[T, 2T]$. -/
theorem zetaDyadicMoment_eq_setIntegral_Icc (k : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    zetaDyadicMoment k T =
      ∫ t in Set.Icc T (2 * T),
        ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k) := by
  rw [zetaDyadicMoment_def, intervalIntegral.integral_of_le (by linarith),
    MeasureTheory.integral_Icc_eq_integral_Ioc]

/-! ### Harper Sequences and Cutoff Index -/

/-- Harper's dyadic exponent sequence: $\beta_0 = 0$ and
$\beta_i = c_1^{i - 1} / (\log \log T)^2$ for $i \ge 1$. -/
noncomputable def harperBeta (c₁ T : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 0 else c₁ ^ (i - 1) / (Real.log (Real.log T)) ^ 2

/-- Definitional unfolding of `Papers.arxiv_2407_20023.harperBeta`. -/
lemma harperBeta_def (c₁ T : ℝ) (i : ℕ) : harperBeta c₁ T i =
    if i = 0 then 0 else c₁ ^ (i - 1) / (Real.log (Real.log T)) ^ 2 := rfl

@[simp, grind =]
theorem harperBeta_zero (c₁ T : ℝ) : harperBeta c₁ T 0 = 0 := by simp [harperBeta_def]

@[simp, grind =]
theorem harperBeta_succ (c₁ T : ℝ) (i : ℕ) :
    harperBeta c₁ T (i + 1) = c₁ ^ i / (Real.log (Real.log T)) ^ 2 := by simp [harperBeta_def]

/-- Nonnegativity of `harperBeta c₁ T i` when $0 \le c_1$. -/
theorem harperBeta_nonneg {c₁ : ℝ} (hc₁ : 0 ≤ c₁) (T : ℝ) (i : ℕ) : 0 ≤ harperBeta c₁ T i := by
  rw [harperBeta_def]; split_ifs <;> positivity

private lemma log_log_pos_of_exp_one_lt {T : ℝ} (hT : Real.exp 1 < T) :
    0 < Real.log (Real.log T) :=
  Real.log_pos (by linarith [Real.log_exp 1, Real.log_lt_log (Real.exp_pos 1) hT])

/-- Positivity of `harperBeta c₁ T i` when $0 < c_1$, $e < T$, and $1 \le i$. -/
theorem harperBeta_pos {c₁ T : ℝ} {i : ℕ} (hc₁ : 0 < c₁) (hT : Real.exp 1 < T) (hi : 1 ≤ i) :
    0 < harperBeta c₁ T i := by
  have hi0 : i ≠ 0 := by omega
  simp only [harperBeta_def, hi0, ↓reduceIte]
  exact div_pos (pow_pos hc₁ _) (sq_pos_of_pos (log_log_pos_of_exp_one_lt hT))

/-- Strict monotonicity of `harperBeta c₁ T` when $1 < c_1$ and $e < T$. -/
theorem harperBeta_strictMono {c₁ T : ℝ} (hc₁ : 1 < c₁) (hT : Real.exp 1 < T) :
    StrictMono (harperBeta c₁ T) := by
  intro i j hij
  by_cases hi : i = 0
  · subst hi; exact (harperBeta_zero c₁ T).symm ▸ harperBeta_pos (by linarith) hT hij
  · have hj0 : j ≠ 0 := by omega
    have hden : 0 < (Real.log (Real.log T)) ^ 2 := sq_pos_of_pos (log_log_pos_of_exp_one_lt hT)
    simp only [harperBeta_def, hi, hj0, ↓reduceIte]
    exact div_lt_div_of_pos_right (pow_lt_pow_right₀ hc₁ (by omega)) hden

/-- Step ratio for `harperBeta`: $\beta_{i + 1} = c_1 \beta_i$ whenever $1 \le i$. -/
theorem harperBeta_ratio (c₁ T : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    harperBeta c₁ T (i + 1) = c₁ * harperBeta c₁ T i := by
  have hi0 : i ≠ 0 := by omega
  simp only [harperBeta_succ, harperBeta_def, hi0, ↓reduceIte]
  rw [← mul_div_assoc, ← pow_succ', Nat.sub_add_cancel hi]

/-- Power-shift identity for `harperBeta`: $\beta_i = c_1^{i - j} \beta_j$ when $1 \le j \le i$. -/
theorem harperBeta_eq_pow_mul (c₁ T : ℝ) {i j : ℕ} (hj : 1 ≤ j) (hji : j ≤ i) :
    harperBeta c₁ T i = c₁ ^ (i - j) * harperBeta c₁ T j := by
  have hi0 : i ≠ 0 := by omega
  have hj0 : j ≠ 0 := by omega
  simp only [harperBeta_def, hi0, hj0, ↓reduceIte]
  rw [show i - 1 = (i - j) + (j - 1) by omega, pow_add, mul_div_assoc]

/-- Existence of an index $i \in \mathbb{N}$ with $e^{-c_2 k} < \beta_i$ whenever $1 < c_1$ and
$e < T$. -/
theorem exists_exp_neg_lt_harperBeta (c₁ c₂ k T : ℝ) (hc₁ : 1 < c₁) (hT : Real.exp 1 < T) :
    ∃ i : ℕ, Real.exp (-c₂ * k) < harperBeta c₁ T i := by
  have hden : 0 < (Real.log (Real.log T)) ^ 2 := sq_pos_of_pos (log_log_pos_of_exp_one_lt hT)
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (Real.exp (-c₂ * k) * (Real.log (Real.log T)) ^ 2) hc₁
  refine ⟨m + 1, ?_⟩
  rw [harperBeta_succ, lt_div_iff₀ hden]
  exact hm

/-- Minimal Harper cutoff index $\mathcal{I}_{k, T}$ such that $e^{-c_2 k} < \beta_{\mathcal{I}}$,
defined via `Nat.find` when $1 < c_1$ and $e < T$ and guarded to $1$ otherwise. -/
noncomputable def harperIndex (c₁ c₂ k T : ℝ) : ℕ :=
  let := Classical.propDecidable
  if h : 1 < c₁ ∧ Real.exp 1 < T then
    Nat.find (exists_exp_neg_lt_harperBeta c₁ c₂ k T h.1 h.2)
  else 1

/-- `harperIndex c₁ c₂ k T` is always at least $1$. -/
theorem one_le_harperIndex (c₁ c₂ k T : ℝ) : 1 ≤ harperIndex c₁ c₂ k T := by
  classical
  rw [harperIndex]
  split_ifs with h
  · have hspec := Nat.find_spec (exists_exp_neg_lt_harperBeta c₁ c₂ k T h.1 h.2)
    by_contra hlt
    have h0 : Nat.find (exists_exp_neg_lt_harperBeta c₁ c₂ k T h.1 h.2) = 0 := by omega
    rw [h0, harperBeta_zero] at hspec
    exact (Real.exp_pos _).not_gt hspec
  · exact le_rfl

/-- At the cutoff index $\mathcal{I}$, $e^{-c_2 k} < \beta_{\mathcal{I}}$ when $1 < c_1$ and
$e < T$. -/
theorem exp_neg_lt_harperBeta_harperIndex (c₁ c₂ k T : ℝ) (hc₁ : 1 < c₁) (hT : Real.exp 1 < T) :
    Real.exp (-c₂ * k) < harperBeta c₁ T (harperIndex c₁ c₂ k T) := by
  classical
  simpa [harperIndex, hc₁, hT] using Nat.find_spec (exists_exp_neg_lt_harperBeta c₁ c₂ k T hc₁ hT)

/-- Below the cutoff index, $\beta_{\mathcal{I} - 1} \le e^{-c_2 k}$ when $1 < c_1$ and
$e < T$. -/
theorem harperBeta_harperIndex_sub_one_le (c₁ c₂ k T : ℝ) (hc₁ : 1 < c₁)
    (hT : Real.exp 1 < T) :
    harperBeta c₁ T (harperIndex c₁ c₂ k T - 1) ≤ Real.exp (-c₂ * k) := by
  classical
  have h1 := one_le_harperIndex c₁ c₂ k T
  simp only [harperIndex, hc₁, hT, and_self, ↓reduceDIte] at h1 ⊢
  have hlt : Nat.find (exists_exp_neg_lt_harperBeta c₁ c₂ k T hc₁ hT) - 1 <
      Nat.find (exists_exp_neg_lt_harperBeta c₁ c₂ k T hc₁ hT) := by omega
  exact le_of_not_gt (Nat.find_min (exists_exp_neg_lt_harperBeta c₁ c₂ k T hc₁ hT) hlt)

/-- Equivalence with the source formula $\mathcal{I} = 1 + \max \{i : \beta_i \le e^{-c_2 k}\}$
when $1 < c_1$ and $e < T$. -/
theorem harperIndex_eq_one_add_max (c₁ c₂ k T : ℝ) (hc₁ : 1 < c₁) (hT : Real.exp 1 < T) :
    harperIndex c₁ c₂ k T =
      1 + ((Finset.range (harperIndex c₁ c₂ k T)).filter
        (fun i ↦ harperBeta c₁ T i ≤ Real.exp (-c₂ * k))).sup id := by
  classical
  have hI := one_le_harperIndex c₁ c₂ k T
  have hsub := harperBeta_harperIndex_sub_one_le c₁ c₂ k T hc₁ hT
  have hmono := (harperBeta_strictMono hc₁ hT).monotone
  have hflt : (Finset.range (harperIndex c₁ c₂ k T)).filter
      (fun i ↦ harperBeta c₁ T i ≤ Real.exp (-c₂ * k)) =
      Finset.range (harperIndex c₁ c₂ k T) := by
    refine Finset.filter_true_of_mem fun i hi ↦ ?_
    have hi_le : i ≤ harperIndex c₁ c₂ k T - 1 := by
      rw [Finset.mem_range] at hi; omega
    exact (hmono hi_le).trans hsub
  rw [hflt]
  have hsup : (Finset.range (harperIndex c₁ c₂ k T)).sup id = harperIndex c₁ c₂ k T - 1 := by
    refine le_antisymm (Finset.sup_le fun i hi ↦ ?_) (Finset.le_sup (f := id) ?_)
    · rw [Finset.mem_range] at hi; simp only [id]; omega
    · rw [Finset.mem_range]; omega
  rw [hsup]; omega

/-- When $\beta_1 \le e^{-c_2 k}$ (with $1 < c_1$ and $e < T$), we have $\mathcal{I} \ge 2$ and
$\beta_{\mathcal{I}} \le c_1 e^{-c_2 k}$. -/
theorem two_le_harperIndex_of_beta_one_le {c₁ c₂ k T : ℝ} (hc₁ : 1 < c₁) (hT : Real.exp 1 < T)
    (hβ₁ : harperBeta c₁ T 1 ≤ Real.exp (-c₂ * k)) :
    2 ≤ harperIndex c₁ c₂ k T ∧
      harperBeta c₁ T (harperIndex c₁ c₂ k T) ≤ c₁ * Real.exp (-c₂ * k) := by
  have h1 := one_le_harperIndex c₁ c₂ k T
  have hgt := exp_neg_lt_harperBeta_harperIndex c₁ c₂ k T hc₁ hT
  have h2 : 2 ≤ harperIndex c₁ c₂ k T := by
    by_contra hlt
    have hI1 : harperIndex c₁ c₂ k T = 1 := by omega
    rw [hI1] at hgt
    linarith
  refine ⟨h2, ?_⟩
  have hsub := harperBeta_harperIndex_sub_one_le c₁ c₂ k T hc₁ hT
  rw [show harperIndex c₁ c₂ k T = (harperIndex c₁ c₂ k T - 1) + 1 by omega,
    harperBeta_ratio c₁ T (by omega)]
  exact mul_le_mul_of_nonneg_left hsub (by linarith)

/-- Logarithmic bound on remaining Harper steps when $\beta_{\mathcal{I}} \le 1$:
$\mathcal{I} - j \le \frac{\log(1 / \beta_j)}{\log c_1}$ for $1 \le j \le \mathcal{I} - 1$. -/
theorem harperIndex_sub_le_log_div {c₁ c₂ k T : ℝ} {j : ℕ} (hc₁ : 1 < c₁)
    (hT : Real.exp 1 < T) (hβI : harperBeta c₁ T (harperIndex c₁ c₂ k T) ≤ 1)
    (hj1 : 1 ≤ j) (hj2 : j ≤ harperIndex c₁ c₂ k T - 1) :
    ((harperIndex c₁ c₂ k T - j : ℕ) : ℝ) ≤ Real.log (1 / harperBeta c₁ T j) / Real.log c₁ := by
  have h1 := one_le_harperIndex c₁ c₂ k T
  have hβj : 0 < harperBeta c₁ T j := harperBeta_pos (by linarith) hT hj1
  have hpow_mul := harperBeta_eq_pow_mul c₁ T hj1 (by omega : j ≤ harperIndex c₁ c₂ k T)
  have hpow_le : c₁ ^ (harperIndex c₁ c₂ k T - j) ≤ 1 / harperBeta c₁ T j := by
    rw [le_div_iff₀ hβj]
    exact hpow_mul.symm.trans_le hβI
  have hlogc : 0 < Real.log c₁ := Real.log_pos hc₁
  rw [le_div_iff₀ hlogc, ← Real.log_pow]
  exact Real.log_le_log (pow_pos (by linarith) _) hpow_le

/-- Reciprocal bound on remaining Harper steps when $\beta_{\mathcal{I}} \le 1$:
$\mathcal{I} - j \le \frac{1 / \beta_j}{\log c_1}$ for $1 \le j \le \mathcal{I} - 1$. -/
theorem harperIndex_sub_le_inv_div {c₁ c₂ k T : ℝ} {j : ℕ} (hc₁ : 1 < c₁)
    (hT : Real.exp 1 < T) (hβI : harperBeta c₁ T (harperIndex c₁ c₂ k T) ≤ 1)
    (hj1 : 1 ≤ j) (hj2 : j ≤ harperIndex c₁ c₂ k T - 1) :
    ((harperIndex c₁ c₂ k T - j : ℕ) : ℝ) ≤ (1 / harperBeta c₁ T j) / Real.log c₁ := by
  have hβj : 0 < harperBeta c₁ T j := harperBeta_pos (by linarith) hT hj1
  have hlogc : 0 < Real.log c₁ := Real.log_pos hc₁
  have hlog_le : Real.log (1 / harperBeta c₁ T j) ≤ 1 / harperBeta c₁ T j :=
    (Real.log_le_sub_one_of_pos (div_pos one_pos hβj)).trans (by linarith)
  exact (harperIndex_sub_le_log_div hc₁ hT hβI hj1 hj2).trans
    (div_le_div_of_nonneg_right hlog_le hlogc.le)

/-! ### Prime Block Sums and Partition Sets -/

/-- The finite set of primes $p$ in $(T^{\beta_{i - 1}}, T^{\beta_i}]$. -/
noncomputable def harperBlockPrimes (c₁ T : ℝ) (i : ℕ) : Finset ℕ :=
  (Nat.primesBelow (⌊T ^ harperBeta c₁ T i⌋₊ + 1)).filter
    (fun p : ℕ ↦ T ^ harperBeta c₁ T (i - 1) < (p : ℝ))

/-- Definitional unfolding of `Papers.arxiv_2407_20023.harperBlockPrimes`. -/
lemma harperBlockPrimes_def (c₁ T : ℝ) (i : ℕ) :
    harperBlockPrimes c₁ T i =
      (Nat.primesBelow (⌊T ^ harperBeta c₁ T i⌋₊ + 1)).filter
        (fun p : ℕ ↦ T ^ harperBeta c₁ T (i - 1) < (p : ℝ)) := rfl

@[simp, grind =]
theorem harperBlockPrimes_zero (c₁ T : ℝ) : harperBlockPrimes c₁ T 0 = ∅ := by
  ext p
  simp only [harperBlockPrimes_def, harperBeta_zero, Nat.zero_sub, Real.rpow_zero,
    Nat.floor_one, Finset.mem_filter, Nat.mem_primesBelow, Nat.lt_succ_iff,
    Finset.notMem_empty, iff_false, not_and, not_lt]
  intro h
  exact_mod_cast h.1

/-- Membership characterization for `Papers.arxiv_2407_20023.harperBlockPrimes` when $0 \le T$. -/
theorem mem_harperBlockPrimes_iff {c₁ T : ℝ} {i p : ℕ} (hT : 0 ≤ T) :
    p ∈ harperBlockPrimes c₁ T i ↔
      p.Prime ∧ T ^ harperBeta c₁ T (i - 1) < (p : ℝ) ∧ (p : ℝ) ≤ T ^ harperBeta c₁ T i := by
  rw [harperBlockPrimes_def, Finset.mem_filter, Nat.mem_primesBelow, Nat.lt_succ_iff,
    Nat.le_floor_iff (Real.rpow_nonneg hT _)]
  tauto

/-- Every element of `harperBlockPrimes c₁ T i` is prime. -/
theorem prime_of_mem_harperBlockPrimes {c₁ T : ℝ} {i p : ℕ}
    (hp : p ∈ harperBlockPrimes c₁ T i) : p.Prime :=
  (Nat.mem_primesBelow.mp (Finset.mem_filter.mp hp).1).2

/-- Distinct prime blocks are disjoint when $1 < c_1$ and $e < T$. -/
theorem harperBlockPrimes_disjoint {c₁ T : ℝ} {i j : ℕ} (hc₁ : 1 < c₁) (hT : Real.exp 1 < T)
    (hij : i ≠ j) :
    Disjoint (harperBlockPrimes c₁ T i) (harperBlockPrimes c₁ T j) := by
  wlog hlt : i < j with H
  · exact (H hc₁ hT hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  have hT_gt1 : 1 < T := (Real.add_one_lt_exp one_ne_zero).trans' (by linarith) |>.trans hT
  have hmono := (harperBeta_strictMono hc₁ hT).monotone
  rw [Finset.disjoint_left]
  intro p hpi hpj
  rw [mem_harperBlockPrimes_iff (by linarith)] at hpi hpj
  have hle : T ^ harperBeta c₁ T i ≤ T ^ harperBeta c₁ T (j - 1) :=
    Real.rpow_le_rpow_of_exponent_le hT_gt1.le (hmono (by omega))
  linarith

/-- Union of the prime blocks `1..n` equals all primes up to $T^{\beta_n}$ when $1 < c_1$ and
$e < T$. -/
theorem biUnion_harperBlockPrimes_eq_primesBelow {c₁ T : ℝ} (hc₁ : 1 < c₁) (hT : Real.exp 1 < T)
    (n : ℕ) :
    (Finset.Icc 1 n).biUnion (harperBlockPrimes c₁ T) =
      Nat.primesBelow (⌊T ^ harperBeta c₁ T n⌋₊ + 1) := by
  have hT_pos : 0 ≤ T := (Real.exp_pos 1).le.trans hT.le
  have hT_gt1 : 1 ≤ T :=
    ((by linarith [Real.add_one_lt_exp one_ne_zero] : (1 : ℝ) < Real.exp 1).trans hT).le
  have hmono := (harperBeta_strictMono hc₁ hT).monotone
  induction n with
  | zero =>
    have hIcc : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hIcc, Finset.biUnion_empty, harperBeta_zero, Real.rpow_zero, Nat.floor_one]
    ext p
    simp only [Finset.notMem_empty, Nat.mem_primesBelow, false_iff, not_and]
    intro hlt hp
    have := hp.two_le
    omega
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.biUnion_insert, ih]
    ext p
    simp only [Finset.mem_union, mem_harperBlockPrimes_iff hT_pos, Nat.mem_primesBelow,
      Nat.lt_succ_iff, Nat.le_floor_iff (Real.rpow_nonneg hT_pos _), Nat.add_sub_cancel]
    constructor
    · rintro (⟨hp, _, hle⟩ | ⟨hle, hp⟩)
      · exact ⟨hle, hp⟩
      · exact ⟨hle.trans (Real.rpow_le_rpow_of_exponent_le hT_gt1 (hmono (Nat.le_succ n))), hp⟩
    · rintro ⟨hle, hp⟩
      by_cases hgt : T ^ harperBeta c₁ T n < (p : ℝ)
      · exact Or.inl ⟨hp, hgt, hle⟩
      · exact Or.inr ⟨not_lt.mp hgt, hp⟩

/-- The prime-block Dirichlet sum $G_{(i, j)}(t)$ on $(T^{\beta_{i - 1}}, T^{\beta_i}]$. -/
noncomputable def harperG (c₁ T : ℝ) (i j : ℕ) (t : ℝ) : ℂ :=
  ∑ p ∈ harperBlockPrimes c₁ T i,
    (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + 1 / (harperBeta c₁ T j * Real.log T) : ℝ) : ℂ) +
      (t : ℂ) * Complex.I) *
      ((Real.log (T ^ harperBeta c₁ T j / (p : ℝ)) /
        Real.log (T ^ harperBeta c₁ T j) : ℝ) : ℂ)

/-- Definitional unfolding of `Papers.arxiv_2407_20023.harperG`. -/
lemma harperG_def (c₁ T : ℝ) (i j : ℕ) (t : ℝ) :
    harperG c₁ T i j t =
      ∑ p ∈ harperBlockPrimes c₁ T i,
        (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + 1 / (harperBeta c₁ T j * Real.log T) : ℝ) : ℂ) +
          (t : ℂ) * Complex.I) *
          ((Real.log (T ^ harperBeta c₁ T j / (p : ℝ)) /
            Real.log (T ^ harperBeta c₁ T j) : ℝ) : ℂ) := rfl

@[simp, grind =]
theorem harperG_zero_left (c₁ T : ℝ) (j : ℕ) (t : ℝ) : harperG c₁ T 0 j t = 0 := by
  simp [harperG_def]

/-- Continuity of `harperG c₁ T i j` as a function of $t \in \mathbb{R}$. -/
theorem continuous_harperG (c₁ T : ℝ) (i j : ℕ) : Continuous (harperG c₁ T i j) := by
  rw [show harperG c₁ T i j = fun t : ℝ ↦ ∑ p ∈ harperBlockPrimes c₁ T i,
      (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + 1 / (harperBeta c₁ T j * Real.log T) : ℝ) : ℂ) +
        (t : ℂ) * Complex.I) *
        ((Real.log (T ^ harperBeta c₁ T j / (p : ℝ)) /
          Real.log (T ^ harperBeta c₁ T j) : ℝ) : ℂ) from funext (harperG_def c₁ T i j)]
  refine continuous_finsetSum _ fun p hp ↦ ?_
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (prime_of_mem_harperBlockPrimes hp).ne_zero
  have hexp_cont : Continuous (fun t : ℝ ↦
      ((1 / 2 + 1 / (harperBeta c₁ T j * Real.log T) : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
    fun_prop
  have hcpow_cont : Continuous (fun t : ℝ ↦
      (p : ℂ) ^ (((1 / 2 + 1 / (harperBeta c₁ T j * Real.log T) : ℝ) : ℂ) +
        (t : ℂ) * Complex.I)) :=
    hexp_cont.const_cpow (Or.inl hp_ne)
  have hcpow_ne : ∀ t : ℝ,
      (p : ℂ) ^ (((1 / 2 + 1 / (harperBeta c₁ T j * Real.log T) : ℝ) : ℂ) +
        (t : ℂ) * Complex.I) ≠ 0 :=
    fun _ ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl hp_ne)
  exact (continuous_const.div hcpow_cont hcpow_ne).mul continuous_const

/-- Real part formula for `harperG c₁ T i j t`. -/
theorem harperG_re (c₁ T : ℝ) (i j : ℕ) (t : ℝ) :
    (harperG c₁ T i j t).re =
      ∑ p ∈ harperBlockPrimes c₁ T i,
        Real.cos (t * Real.log p) /
          (p : ℝ) ^ (1 / 2 + 1 / (harperBeta c₁ T j * Real.log T)) *
          (Real.log (T ^ harperBeta c₁ T j / (p : ℝ)) / Real.log (T ^ harperBeta c₁ T j)) := by
  rw [harperG_def, Complex.re_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (prime_of_mem_harperBlockPrimes hp).pos
  set σ : ℝ := 1 / 2 + 1 / (harperBeta c₁ T j * Real.log T)
  have hcpow : (1 : ℂ) / (p : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) =
      ((p : ℝ) ^ (-σ) : ℝ) * Complex.exp ((-(t * Real.log p) : ℝ) * Complex.I) := by
    rw [one_div, ← Complex.cpow_neg, Complex.cpow_def_of_ne_zero (by exact_mod_cast hp_pos.ne'),
      ← Complex.ofReal_natCast, ← Complex.ofReal_log hp_pos.le, neg_add, mul_add, Complex.exp_add,
      Real.rpow_def_of_pos hp_pos, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg]
    congr 2; push_cast; ring
  rw [hcpow, mul_assoc, mul_comm (Complex.exp _), ← mul_assoc, ← Complex.ofReal_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_mul_I, Complex.add_re,
    Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, Complex.I_im,
    Complex.sin_ofReal_im]
  simp only [mul_zero, sub_zero, add_zero, zero_mul, Real.cos_neg, Real.rpow_neg hp_pos.le,
    div_eq_inv_mul]
  ring

/-- Summing `harperG c₁ T i j t` over blocks `1..n` recovers the prime sum over
$p \le T^{\beta_n}$ when $1 < c_1$ and $e < T$. -/
theorem sum_harperG_eq_primeSum {c₁ T : ℝ} (hc₁ : 1 < c₁) (hT : Real.exp 1 < T)
    (n j : ℕ) (t : ℝ) :
    ∑ i ∈ Finset.Icc 1 n, harperG c₁ T i j t =
      ∑ p ∈ Nat.primesBelow (⌊T ^ harperBeta c₁ T n⌋₊ + 1),
        (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + 1 / (harperBeta c₁ T j * Real.log T) : ℝ) : ℂ) +
          (t : ℂ) * Complex.I) *
          ((Real.log (T ^ harperBeta c₁ T j / (p : ℝ)) /
            Real.log (T ^ harperBeta c₁ T j) : ℝ) : ℂ) := by
  simp_rw [harperG_def]
  rw [← Finset.sum_biUnion, biUnion_harperBlockPrimes_eq_primesBelow hc₁ hT n]
  intro a _ b _ hab
  exact harperBlockPrimes_disjoint hc₁ hT hab

/-- The main well-behaved subset $\mathcal{T}_{k, T} \subseteq [T, 2T]$ from the paper:
all $t \in [T, 2T]$ with $|\mathrm{Re}\,G_{(i, \mathcal{I})}(t)| \le \beta_i^{-c_3}$ for every
$1 \le i \le \mathcal{I}$. -/
def harperSetT (c₁ c₂ c₃ k T : ℝ) : Set ℝ :=
  {t ∈ Set.Icc T (2 * T) | ∀ i ∈ Finset.Icc 1 (harperIndex c₁ c₂ k T),
    |(harperG c₁ T i (harperIndex c₁ c₂ k T) t).re| ≤ (harperBeta c₁ T i) ^ (-c₃)}

/-- Definitional unfolding of `Papers.arxiv_2407_20023.harperSetT`. -/
lemma harperSetT_def (c₁ c₂ c₃ k T : ℝ) : harperSetT c₁ c₂ c₃ k T =
    {t ∈ Set.Icc T (2 * T) | ∀ i ∈ Finset.Icc 1 (harperIndex c₁ c₂ k T),
      |(harperG c₁ T i (harperIndex c₁ c₂ k T) t).re| ≤ (harperBeta c₁ T i) ^ (-c₃)} := rfl

@[simp]
theorem mem_harperSetT_iff {c₁ c₂ c₃ k T t : ℝ} :
    t ∈ harperSetT c₁ c₂ c₃ k T ↔ t ∈ Set.Icc T (2 * T) ∧
      ∀ i ∈ Finset.Icc 1 (harperIndex c₁ c₂ k T),
        |(harperG c₁ T i (harperIndex c₁ c₂ k T) t).re| ≤ (harperBeta c₁ T i) ^ (-c₃) := Iff.rfl

/-- Every point of `harperSetT` lies in $[T, 2T]$. -/
theorem harperSetT_subset_Icc (c₁ c₂ c₃ k T : ℝ) :
    harperSetT c₁ c₂ c₃ k T ⊆ Set.Icc T (2 * T) := fun _ ht ↦ ht.1

/-- The full well-behaved subset $\mathcal{T}_{\mathrm{full}} \subseteq [T, 2T]$: all
$t \in [T, 2T]$ with $|\mathrm{Re}\,G_{(i, l)}(t)| \le \beta_i^{-c_3}$ for all
$1 \le i \le l \le \mathcal{I}$. -/
def harperSetTFull (c₁ c₂ c₃ k T : ℝ) : Set ℝ :=
  {t ∈ Set.Icc T (2 * T) | ∀ i ∈ Finset.Icc 1 (harperIndex c₁ c₂ k T),
    ∀ l ∈ Finset.Icc i (harperIndex c₁ c₂ k T),
      |(harperG c₁ T i l t).re| ≤ (harperBeta c₁ T i) ^ (-c₃)}

/-- Definitional unfolding of `Papers.arxiv_2407_20023.harperSetTFull`. -/
lemma harperSetTFull_def (c₁ c₂ c₃ k T : ℝ) : harperSetTFull c₁ c₂ c₃ k T =
    {t ∈ Set.Icc T (2 * T) | ∀ i ∈ Finset.Icc 1 (harperIndex c₁ c₂ k T),
      ∀ l ∈ Finset.Icc i (harperIndex c₁ c₂ k T),
        |(harperG c₁ T i l t).re| ≤ (harperBeta c₁ T i) ^ (-c₃)} := rfl

@[simp]
theorem mem_harperSetTFull_iff {c₁ c₂ c₃ k T t : ℝ} :
    t ∈ harperSetTFull c₁ c₂ c₃ k T ↔ t ∈ Set.Icc T (2 * T) ∧
      ∀ i ∈ Finset.Icc 1 (harperIndex c₁ c₂ k T), ∀ l ∈ Finset.Icc i (harperIndex c₁ c₂ k T),
        |(harperG c₁ T i l t).re| ≤ (harperBeta c₁ T i) ^ (-c₃) := Iff.rfl

/-- Every point of `harperSetTFull` lies in $[T, 2T]$. -/
theorem harperSetTFull_subset_Icc (c₁ c₂ c₃ k T : ℝ) :
    harperSetTFull c₁ c₂ c₃ k T ⊆ Set.Icc T (2 * T) := fun _ ht ↦ ht.1

/-- The exceptional set $\mathcal{S}(j) \subseteq [T, 2T]$ where block $j + 1$ is the first
index at which $|\mathrm{Re}\,G_{(i, l)}(t)| > \beta_i^{-c_3}$ occurs for some
$j + 1 \le l \le \mathcal{I}$. -/
def harperSetS (c₁ c₂ c₃ k T : ℝ) (j : ℕ) : Set ℝ :=
  {t ∈ Set.Icc T (2 * T) |
    (∀ i ∈ Finset.Icc 1 j, ∀ l ∈ Finset.Icc i (harperIndex c₁ c₂ k T),
      |(harperG c₁ T i l t).re| ≤ (harperBeta c₁ T i) ^ (-c₃)) ∧
    ∃ l ∈ Finset.Icc (j + 1) (harperIndex c₁ c₂ k T),
      (harperBeta c₁ T (j + 1)) ^ (-c₃) < |(harperG c₁ T (j + 1) l t).re|}

/-- Definitional unfolding of `Papers.arxiv_2407_20023.harperSetS`. -/
lemma harperSetS_def (c₁ c₂ c₃ k T : ℝ) (j : ℕ) : harperSetS c₁ c₂ c₃ k T j =
    {t ∈ Set.Icc T (2 * T) |
      (∀ i ∈ Finset.Icc 1 j, ∀ l ∈ Finset.Icc i (harperIndex c₁ c₂ k T),
        |(harperG c₁ T i l t).re| ≤ (harperBeta c₁ T i) ^ (-c₃)) ∧
      ∃ l ∈ Finset.Icc (j + 1) (harperIndex c₁ c₂ k T),
        (harperBeta c₁ T (j + 1)) ^ (-c₃) < |(harperG c₁ T (j + 1) l t).re|} := rfl

@[simp]
theorem mem_harperSetS_iff {c₁ c₂ c₃ k T : ℝ} {j : ℕ} {t : ℝ} :
    t ∈ harperSetS c₁ c₂ c₃ k T j ↔ t ∈ Set.Icc T (2 * T) ∧
      (∀ i ∈ Finset.Icc 1 j, ∀ l ∈ Finset.Icc i (harperIndex c₁ c₂ k T),
        |(harperG c₁ T i l t).re| ≤ (harperBeta c₁ T i) ^ (-c₃)) ∧
      ∃ l ∈ Finset.Icc (j + 1) (harperIndex c₁ c₂ k T),
        (harperBeta c₁ T (j + 1)) ^ (-c₃) < |(harperG c₁ T (j + 1) l t).re| := Iff.rfl

/-- Every point of `harperSetS` lies in $[T, 2T]$. -/
theorem harperSetS_subset_Icc (c₁ c₂ c₃ k T : ℝ) (j : ℕ) :
    harperSetS c₁ c₂ c₃ k T j ⊆ Set.Icc T (2 * T) := fun _ ht ↦ ht.1

/-! ### Measurability, Disjointness, and Covering of $[T, 2T]$ -/

private lemma measurable_abs_re_harperG (c₁ T : ℝ) (i l : ℕ) :
    Measurable (fun t : ℝ ↦ |(harperG c₁ T i l t).re|) :=
  ((Complex.continuous_re.comp (continuous_harperG c₁ T i l)).abs).measurable

/-- Measurability of `Papers.arxiv_2407_20023.harperSetT`. -/
theorem measurableSet_harperSetT (c₁ c₂ c₃ k T : ℝ) : MeasurableSet (harperSetT c₁ c₂ c₃ k T) := by
  have heq : harperSetT c₁ c₂ c₃ k T =
      Set.Icc T (2 * T) ∩ ⋂ i ∈ Finset.Icc 1 (harperIndex c₁ c₂ k T),
        {t : ℝ | |(harperG c₁ T i (harperIndex c₁ c₂ k T) t).re| ≤
          (harperBeta c₁ T i) ^ (-c₃)} := by ext t; simp [harperSetT_def]
  rw [heq]
  exact measurableSet_Icc.inter <| Finset.measurableSet_biInter _ fun i _ ↦
    measurableSet_le (measurable_abs_re_harperG c₁ T i (harperIndex c₁ c₂ k T)) measurable_const

/-- Measurability of `Papers.arxiv_2407_20023.harperSetTFull`. -/
theorem measurableSet_harperSetTFull (c₁ c₂ c₃ k T : ℝ) :
    MeasurableSet (harperSetTFull c₁ c₂ c₃ k T) := by
  have heq : harperSetTFull c₁ c₂ c₃ k T =
      Set.Icc T (2 * T) ∩
        ⋂ i ∈ Finset.Icc 1 (harperIndex c₁ c₂ k T),
          ⋂ l ∈ Finset.Icc i (harperIndex c₁ c₂ k T),
            {t : ℝ | |(harperG c₁ T i l t).re| ≤ (harperBeta c₁ T i) ^ (-c₃)} := by
    ext t
    simp only [mem_harperSetTFull_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  exact measurableSet_Icc.inter <| Finset.measurableSet_biInter _ fun i _ ↦
    Finset.measurableSet_biInter _ fun l _ ↦
      measurableSet_le (measurable_abs_re_harperG c₁ T i l) measurable_const

/-- Measurability of `Papers.arxiv_2407_20023.harperSetS`. -/
theorem measurableSet_harperSetS (c₁ c₂ c₃ k T : ℝ) (j : ℕ) :
    MeasurableSet (harperSetS c₁ c₂ c₃ k T j) := by
  have heq : harperSetS c₁ c₂ c₃ k T j =
      (Set.Icc T (2 * T) ∩
        ⋂ i ∈ Finset.Icc 1 j,
          ⋂ l ∈ Finset.Icc i (harperIndex c₁ c₂ k T),
            {t : ℝ | |(harperG c₁ T i l t).re| ≤ (harperBeta c₁ T i) ^ (-c₃)}) ∩
        ⋃ l ∈ Finset.Icc (j + 1) (harperIndex c₁ c₂ k T),
          {t : ℝ | (harperBeta c₁ T (j + 1)) ^ (-c₃) < |(harperG c₁ T (j + 1) l t).re|} := by
    ext t
    simp only [mem_harperSetS_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨ht, h1, l, hl, h2⟩ ↦ ⟨⟨ht, h1⟩, l, hl, h2⟩,
      fun ⟨⟨ht, h1⟩, l, hl, h2⟩ ↦ ⟨ht, h1, l, hl, h2⟩⟩
  rw [heq]
  refine (measurableSet_Icc.inter <| Finset.measurableSet_biInter _ fun i _ ↦
    Finset.measurableSet_biInter _ fun l _ ↦
      measurableSet_le (measurable_abs_re_harperG c₁ T i l) measurable_const).inter ?_
  exact Finset.measurableSet_biUnion _ fun l _ ↦
    measurableSet_lt measurable_const (measurable_abs_re_harperG c₁ T (j + 1) l)

/-- `harperSetTFull` is a subset of `harperSetT`. -/
theorem harperSetTFull_subset_harperSetT (c₁ c₂ c₃ k T : ℝ) :
    harperSetTFull c₁ c₂ c₃ k T ⊆ harperSetT c₁ c₂ c₃ k T := fun _ ht ↦
  let ht' := mem_harperSetTFull_iff.mp ht
  mem_harperSetT_iff.mpr ⟨ht'.1, fun i hi ↦
    ht'.2 i hi _ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).2, le_rfl⟩)⟩

/-- Distinct exceptional sets `harperSetS ... j₁` and `harperSetS ... j₂` are disjoint. -/
theorem disjoint_harperSetS (c₁ c₂ c₃ k T : ℝ) {j₁ j₂ : ℕ} (hj : j₁ ≠ j₂) :
    Disjoint (harperSetS c₁ c₂ c₃ k T j₁) (harperSetS c₁ c₂ c₃ k T j₂) := by
  wlog hlt : j₁ < j₂ with H
  · exact (H c₁ c₂ c₃ k T hj.symm (lt_of_le_of_ne (not_lt.mp hlt) hj.symm)).symm
  rw [Set.disjoint_left]; intro t ht₁ ht₂
  obtain ⟨l, hl_mem, hl_gt⟩ := (mem_harperSetS_iff.mp ht₁).2.2
  exact hl_gt.not_ge ((mem_harperSetS_iff.mp ht₂).2.1 (j₁ + 1)
    (Finset.mem_Icc.mpr ⟨Nat.succ_pos j₁, hlt⟩) l hl_mem)

/-- `harperSetTFull` is disjoint from `harperSetS ... j` for every $j$. -/
theorem disjoint_harperSetTFull_harperSetS (c₁ c₂ c₃ k T : ℝ) (j : ℕ) :
    Disjoint (harperSetTFull c₁ c₂ c₃ k T) (harperSetS c₁ c₂ c₃ k T j) := by
  rw [Set.disjoint_left]; intro t htT htS
  obtain ⟨l, hl_mem, hl_gt⟩ := (mem_harperSetS_iff.mp htS).2.2
  have hl_icc := Finset.mem_Icc.mp hl_mem
  exact hl_gt.not_ge ((mem_harperSetTFull_iff.mp htT).2 (j + 1)
    (Finset.mem_Icc.mpr ⟨Nat.succ_pos j, hl_icc.1.trans hl_icc.2⟩) l hl_mem)

/-- Exact partition of $[T, 2T]$ into $\mathcal{T}_{\mathrm{full}}$ and $\mathcal{S}(j)$ for
$0 \le j < \mathcal{I}$. -/
theorem Icc_eq_harperSetTFull_union_biUnion_harperSetS (c₁ c₂ c₃ k T : ℝ) :
    Set.Icc T (2 * T) =
      harperSetTFull c₁ c₂ c₃ k T ∪
        ⋃ j ∈ Finset.range (harperIndex c₁ c₂ k T), harperSetS c₁ c₂ c₃ k T j := by
  classical
  ext t
  simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_range]
  constructor
  · intro ht
    let bad : Finset ℕ := (Finset.Icc 1 (harperIndex c₁ c₂ k T)).filter fun i ↦
      ∃ l ∈ Finset.Icc i (harperIndex c₁ c₂ k T),
        (harperBeta c₁ T i) ^ (-c₃) < |(harperG c₁ T i l t).re|
    by_cases hbad : bad.Nonempty
    · right; set i₀ := bad.min' hbad
      have hi₀_flt := Finset.mem_filter.mp (Finset.min'_mem bad hbad)
      have hi₀_icc := Finset.mem_Icc.mp hi₀_flt.1
      refine ⟨i₀ - 1, by omega, mem_harperSetS_iff.mpr ⟨ht, fun i hi l hl ↦ ?_, ?_⟩⟩
      · have hi_lt : i < i₀ := by have := Finset.mem_Icc.mp hi; omega
        by_contra hlt; push Not at hlt
        have hmin : i₀ ≤ i := Finset.min'_le bad i (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
            (Finset.mem_Icc.mp hi).2.trans (by omega)⟩, ⟨l, hl, hlt⟩⟩)
        omega
      · rw [show i₀ - 1 + 1 = i₀ by omega]; exact hi₀_flt.2
    · left; refine mem_harperSetTFull_iff.mpr ⟨ht, fun i hi l hl ↦ ?_⟩
      by_contra hlt; push Not at hlt
      exact hbad ⟨i, Finset.mem_filter.mpr ⟨hi, l, hl, hlt⟩⟩
  · rintro (ht | ⟨j, _, ht⟩)
    · exact harperSetTFull_subset_Icc c₁ c₂ c₃ k T ht
    · exact harperSetS_subset_Icc c₁ c₂ c₃ k T j ht

/-- Covering of $[T, 2T]$ by $\mathcal{T}$ and $\bigcup_{j = 0}^{\mathcal{I} - 1} \mathcal{S}(j)$.
-/
theorem Icc_eq_harperSetT_union_biUnion_harperSetS (c₁ c₂ c₃ k T : ℝ) :
    Set.Icc T (2 * T) =
      harperSetT c₁ c₂ c₃ k T ∪
        ⋃ j ∈ Finset.range (harperIndex c₁ c₂ k T), harperSetS c₁ c₂ c₃ k T j := by
  apply Set.Subset.antisymm
  · rw [Icc_eq_harperSetTFull_union_biUnion_harperSetS c₁ c₂ c₃ k T]
    exact Set.union_subset_union_left _ (harperSetTFull_subset_harperSetT c₁ c₂ c₃ k T)
  · refine Set.union_subset (harperSetT_subset_Icc c₁ c₂ c₃ k T) ?_
    exact Set.iUnion₂_subset fun j _ ↦ harperSetS_subset_Icc c₁ c₂ c₃ k T j

/-! ### Integrability and Integral Decomposition -/

/-- Continuity of $t \mapsto |\zeta(1/2 + it)|^{2k}$ on $\mathbb{R}$ when $0 \le k$. -/
theorem continuous_norm_riemannZeta_rpow {k : ℝ} (hk : 0 ≤ k) :
    Continuous (fun t : ℝ ↦ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k)) := by
  have hne : ∀ t : ℝ, (1 / 2 : ℂ) + (t : ℂ) * Complex.I ≠ 1 := fun t h ↦ by
    have hre := congr_arg Complex.re h
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
      sub_self, add_zero] at hre
    norm_num at hre
  have hlin : Continuous (fun t : ℝ ↦ (1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
  have hζ : Continuous (fun t : ℝ ↦ riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) :=
    continuous_iff_continuousAt.mpr fun t ↦
      ContinuousAt.comp (g := riemannZeta) (f := fun u : ℝ ↦ (1 / 2 : ℂ) + (u : ℂ) * Complex.I)
        (differentiableAt_riemannZeta (hne t)).continuousAt hlin.continuousAt
  exact hζ.norm.rpow_const fun _ ↦ Or.inr (by linarith)

/-- Integrability of $t \mapsto |\zeta(1/2 + it)|^{2k}$ on $[T, 2T]$ when $0 \le k$. -/
theorem integrableOn_norm_riemannZeta_rpow {k : ℝ} (hk : 0 ≤ k) (T : ℝ) :
    IntegrableOn (fun t : ℝ ↦ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k))
      (Set.Icc T (2 * T)) :=
  (continuous_norm_riemannZeta_rpow hk).continuousOn.integrableOn_Icc

/-- Exact integral decomposition of the dyadic zeta moment over the partition
$[T, 2T] = \mathcal{T}_{\mathrm{full}} \sqcup \bigsqcup_{j=0}^{\mathcal{I}-1} \mathcal{S}(j)$. -/
theorem zetaDyadicMoment_eq_harperSetTFull_add_sum_harperSetS
    (c₁ c₂ c₃ : ℝ) {k T : ℝ} (hk : 0 ≤ k) (hT : 0 ≤ T) :
    zetaDyadicMoment k T =
      (∫ t in harperSetTFull c₁ c₂ c₃ k T,
        ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k)) +
      ∑ j ∈ Finset.range (harperIndex c₁ c₂ k T),
        ∫ t in harperSetS c₁ c₂ c₃ k T j,
          ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k) := by
  let f : ℝ → ℝ := fun t ↦ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k)
  have hf_icc := integrableOn_norm_riemannZeta_rpow hk T
  have hf_S : ∀ j ∈ Finset.range (harperIndex c₁ c₂ k T),
      IntegrableOn f (harperSetS c₁ c₂ c₃ k T j) :=
    fun j _ ↦ hf_icc.mono_set (harperSetS_subset_Icc c₁ c₂ c₃ k T j)
  rw [zetaDyadicMoment_eq_setIntegral_Icc k hT,
    Icc_eq_harperSetTFull_union_biUnion_harperSetS c₁ c₂ c₃ k T,
    setIntegral_union
      (Set.disjoint_iUnion₂_right.mpr fun j _ ↦ disjoint_harperSetTFull_harperSetS c₁ c₂ c₃ k T j)
      (Finset.measurableSet_biUnion _ fun j _ ↦ measurableSet_harperSetS c₁ c₂ c₃ k T j)
      (hf_icc.mono_set (harperSetTFull_subset_Icc c₁ c₂ c₃ k T))
      (integrableOn_finset_iUnion.mpr hf_S),
    integral_biUnion_finset _ (fun j _ ↦ measurableSet_harperSetS c₁ c₂ c₃ k T j)
      (fun _ _ _ _ hj ↦ disjoint_harperSetS c₁ c₂ c₃ k T hj) hf_S]

/-- Dyadic zeta moment upper bound over $\mathcal{T}$ and
$\mathcal{S}(0), \dots, \mathcal{S}(\mathcal{I} - 1)$. -/
theorem zetaDyadicMoment_le_harperSetT_add_sum_harperSetS
    (c₁ c₂ c₃ : ℝ) {k T : ℝ} (hk : 0 ≤ k) (hT : 0 ≤ T) :
    zetaDyadicMoment k T ≤
      (∫ t in harperSetT c₁ c₂ c₃ k T,
        ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k)) +
      ∑ j ∈ Finset.range (harperIndex c₁ c₂ k T),
        ∫ t in harperSetS c₁ c₂ c₃ k T j,
          ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k) := by
  let f : ℝ → ℝ := fun t ↦ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k)
  have hf_T : IntegrableOn f (harperSetT c₁ c₂ c₃ k T) :=
    (integrableOn_norm_riemannZeta_rpow hk T).mono_set (harperSetT_subset_Icc c₁ c₂ c₃ k T)
  have hmono : ∫ t in harperSetTFull c₁ c₂ c₃ k T, f t ≤
      ∫ t in harperSetT c₁ c₂ c₃ k T, f t :=
    setIntegral_mono_set hf_T
      (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (Filter.Eventually.of_forall (harperSetTFull_subset_harperSetT c₁ c₂ c₃ k T))
  rw [zetaDyadicMoment_eq_harperSetTFull_add_sum_harperSetS c₁ c₂ c₃ hk hT]
  exact add_le_add hmono le_rfl

/-- Relation between `zetaDyadicMoment k T` and `zetaMoment k (2 * T) - zetaMoment k T` when
$0 \le k$. -/
theorem zetaDyadicMoment_eq_zetaMoment_sub {k : ℝ} (hk : 0 ≤ k) (T : ℝ) :
    zetaDyadicMoment k T = zetaMoment k (2 * T) - zetaMoment k T := by
  let f : ℝ → ℝ := fun t ↦ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k)
  have hcont := continuous_norm_riemannZeta_rpow hk
  have h0T : IntervalIntegrable f volume 0 T := hcont.intervalIntegrable 0 T
  have hT2T : IntervalIntegrable f volume T (2 * T) := hcont.intervalIntegrable T (2 * T)
  have hadd := intervalIntegral.integral_add_adjacent_intervals h0T hT2T
  change zetaMoment k T + zetaDyadicMoment k T = zetaMoment k (2 * T) at hadd
  linarith

/-! ### Concrete Non-Vacuity Sanity Checks -/

section Witnesses

/-- Non-vacuity check on Tao's Section 4 optimal parameters
$(c_1, c_2, c_3, k, T) = (1.38, 18.63, 0.56, 1, \exp(\exp(100000)))$: verifies
$\mathcal{I} \ge 2$, $\beta_{\mathcal{I}} \le 1$, the remaining-step logarithmic bound at $j = 1$,
and the exact dyadic moment decomposition. -/
theorem tao_params_harperIndex_witness :
    let c₁ : ℝ := 138 / 100
    let c₂ : ℝ := 1863 / 100
    let c₃ : ℝ := 56 / 100
    let k : ℝ := 1
    let T : ℝ := Real.exp (Real.exp 100000)
    2 ≤ harperIndex c₁ c₂ k T ∧
      harperBeta c₁ T (harperIndex c₁ c₂ k T) ≤ 1 ∧
      ((harperIndex c₁ c₂ k T - 1 : ℕ) : ℝ) ≤
        Real.log (1 / harperBeta c₁ T 1) / Real.log c₁ ∧
      zetaDyadicMoment k T ≤
        (∫ t in harperSetT c₁ c₂ c₃ k T,
          ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k)) +
        ∑ j ∈ Finset.range (harperIndex c₁ c₂ k T),
          ∫ t in harperSetS c₁ c₂ c₃ k T j,
            ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k) := by
  intro c₁ c₂ c₃ k T
  have hc₁ : 1 < c₁ := by dsimp [c₁]; norm_num
  have hT : Real.exp 1 < T := Real.exp_lt_exp.mpr
    ((by norm_num : (1 : ℝ) < 100000).trans_le (by linarith [Real.add_one_le_exp (100000 : ℝ)]))
  have hloglog : Real.log (Real.log T) = 100000 := by dsimp [T]; rw [Real.log_exp, Real.log_exp]
  have hexp_le : Real.exp (c₂ * k) ≤ (100000 : ℝ) ^ 2 := by
    have h1 : Real.exp (c₂ * k) ≤ Real.exp 19 := Real.exp_le_exp.mpr (by dsimp [c₂, k]; norm_num)
    have h2 : Real.exp (19 : ℝ) = (Real.exp 1) ^ 19 := by rw [← Real.exp_nat_mul]; simp
    have h3 : (Real.exp 1) ^ 19 < (3 : ℝ) ^ 19 :=
      pow_lt_pow_left₀ (Real.exp_one_lt_d9.trans (by norm_num)) (Real.exp_pos 1).le (by norm_num)
    linarith [show (3 : ℝ) ^ 19 ≤ (100000 : ℝ) ^ 2 by norm_num]
  have hβ₁ : harperBeta c₁ T 1 ≤ Real.exp (-c₂ * k) := by
    rw [show (-c₂ * k : ℝ) = -(c₂ * k) by ring, Real.exp_neg, harperBeta_succ, pow_zero,
      hloglog, one_div]
    exact inv_anti₀ (Real.exp_pos _) hexp_le
  obtain ⟨h2, hβI_le⟩ := two_le_harperIndex_of_beta_one_le hc₁ hT hβ₁
  have hβI_one : harperBeta c₁ T (harperIndex c₁ c₂ k T) ≤ 1 := by
    have hexp_neg : Real.exp (-c₂ * k) ≤ 1 / 2 := by
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hle : Real.exp 1 ≤ Real.exp (c₂ * k) := Real.exp_le_exp.mpr (by dsimp [c₂, k]; norm_num)
      rw [show (-c₂ * k : ℝ) = -(c₂ * k) by ring, Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) (he2.trans hle)
    have hmul := mul_le_mul_of_nonneg_left hexp_neg (by dsimp [c₁]; norm_num : 0 ≤ c₁)
    dsimp [c₁] at hmul hβI_le ⊢; linarith
  refine ⟨h2, hβI_one, harperIndex_sub_le_log_div hc₁ hT hβI_one le_rfl (by omega),
    zetaDyadicMoment_le_harperSetT_add_sum_harperSetS c₁ c₂ c₃
      (by dsimp [k]; norm_num) (Real.exp_pos _).le⟩

/-- Exact evaluation witness for `harperIndex` and `harperBlockPrimes`: with
$(c_1, c_2, c_3, k, T) = (2, 0, 3/4, 1, \exp(\exp 2))$, we have $\mathcal{I} = 4$ and
$2 \in \mathrm{harperBlockPrimes}\,2\,T\,1$ while $2 \notin \mathrm{harperBlockPrimes}\,2\,T\,2$.
-/
theorem explicit_harperIndex_eq_four_witness :
    let c₁ : ℝ := 2
    let c₂ : ℝ := 0
    let k : ℝ := 1
    let T : ℝ := Real.exp (Real.exp 2)
    harperIndex c₁ c₂ k T = 4 ∧
      2 ∈ harperBlockPrimes c₁ T 1 ∧
      2 ∉ harperBlockPrimes c₁ T 2 := by
  intro c₁ c₂ k T
  have hc₁ : 1 < c₁ := by dsimp [c₁]; norm_num
  have hT : Real.exp 1 < T := Real.exp_lt_exp.mpr (Real.one_lt_exp_iff.mpr (by norm_num))
  have hloglog : Real.log (Real.log T) = 2 := by dsimp [T]; rw [Real.log_exp, Real.log_exp]
  have hβ_eval : ∀ i : ℕ, harperBeta c₁ T (i + 1) = (2 : ℝ) ^ i / 4 := fun i ↦ by
    rw [harperBeta_succ, hloglog]; norm_num
  have hI_le : harperIndex c₁ c₂ k T ≤ 4 := by
    classical
    simp only [harperIndex, hc₁, hT, and_self, ↓reduceDIte]
    exact Nat.find_le (by rw [hβ_eval 3]; norm_num [c₂, k])
  have hI_ge : 4 ≤ harperIndex c₁ c₂ k T := by
    by_contra hlt
    have hgt := exp_neg_lt_harperBeta_harperIndex c₁ c₂ k T hc₁ hT
    have hexp0 : Real.exp (-c₂ * k) = 1 := by simp [c₂]
    have hle := (harperBeta_strictMono hc₁ hT).monotone (by omega : harperIndex c₁ c₂ k T ≤ 3)
    rw [hβ_eval 2] at hle; norm_num at hle; linarith
  have hI4 : harperIndex c₁ c₂ k T = 4 := by omega
  have hT_nn : 0 ≤ T := (Real.exp_pos _).le
  have h2_le_T1 : (2 : ℝ) ≤ T ^ harperBeta c₁ T 1 := by
    have hβ1 : harperBeta c₁ T 1 = 1 / 4 := by rw [hβ_eval 0]; norm_num
    have hexp2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) hexp2 4
    have h4_le : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show Real.exp (2 : ℝ) = (Real.exp 1) ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
      nlinarith
    have hT_ge : (2 : ℝ) ^ 4 ≤ T := hpow.trans <| by
      rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by simpa using h4_le)
    rw [hβ1]
    calc (2 : ℝ) = ((2 : ℝ) ^ 4) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ T ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) hT_ge (by norm_num)
  refine ⟨hI4, ?_, ?_⟩
  · rw [mem_harperBlockPrimes_iff hT_nn]
    refine ⟨Nat.prime_two, ?_, h2_le_T1⟩
    rw [Nat.sub_self, harperBeta_zero, Real.rpow_zero]; norm_num
  · rw [mem_harperBlockPrimes_iff hT_nn]
    intro hmem
    have hlt : T ^ harperBeta c₁ T 1 < 2 := by simpa only [Nat.cast_ofNat] using hmem.2.1
    linarith

/-- Non-vacuity witness showing `harperSetT` and `harperSetTFull` are nonempty for
$(c_1, c_2, c_3, k, T) = (2, 10, 3/4, 1, \exp(\exp 2))$. -/
theorem explicit_harperSetT_nonempty_witness :
    let c₁ : ℝ := 2
    let c₂ : ℝ := 10
    let c₃ : ℝ := 3 / 4
    let k : ℝ := 1
    let T : ℝ := Real.exp (Real.exp 2)
    T ∈ harperSetT c₁ c₂ c₃ k T ∧ T ∈ harperSetTFull c₁ c₂ c₃ k T := by
  intro c₁ c₂ c₃ k T
  have hc₁ : 1 < c₁ := by dsimp [c₁]; norm_num
  have hT : Real.exp 1 < T := Real.exp_lt_exp.mpr (Real.one_lt_exp_iff.mpr (by norm_num))
  have hloglog : Real.log (Real.log T) = 2 := by dsimp [T]; rw [Real.log_exp, Real.log_exp]
  have hβ1 : harperBeta c₁ T 1 = 1 / 4 := by rw [harperBeta_succ, pow_zero, hloglog]; norm_num
  have hI1 : harperIndex c₁ c₂ k T = 1 := by
    have h1 := one_le_harperIndex c₁ c₂ k T
    have hlt : Real.exp (-c₂ * k) < harperBeta c₁ T 1 := by
      rw [hβ1, show (-c₂ * k : ℝ) = -10 by dsimp [c₂, k]; norm_num, Real.exp_neg]
      have he2 : (2 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 10
      rw [← Real.exp_nat_mul] at he2; simp only [Nat.cast_ofNat, mul_one] at he2
      linarith [inv_anti₀ (by positivity) he2, show ((2 : ℝ) ^ 10)⁻¹ < 1 / 4 by norm_num]
    classical
    have hle : harperIndex c₁ c₂ k T ≤ 1 := by
      simp only [harperIndex, hc₁, hT, and_self, ↓reduceDIte]; exact Nat.find_le hlt
    omega
  have hT_icc : T ∈ Set.Icc T (2 * T) := ⟨le_rfl, by linarith [(Real.exp_pos (Real.exp 2)).le]⟩
  have hT1_lt_7 : T ^ harperBeta c₁ T 1 < 7 := by
    rw [hβ1]
    have h_exp2_lt : Real.exp 2 < 74 / 10 := by
      have he3 : Real.exp 1 < 27182818286 / 10 ^ 10 := by linarith [Real.exp_one_lt_d9]
      rw [show Real.exp (2 : ℝ) = (Real.exp 1) ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
      exact (pow_lt_pow_left₀ he3 (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)
    rw [show T ^ (1 / 4 : ℝ) = Real.exp (Real.exp 2 / 4) by
      dsimp [T]; rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; ring_nf]
    refine (pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num : (4 : ℕ) ≠ 0)).mp
      ?_
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, show (4 : ℝ) * (Real.exp 2 / 4) = Real.exp 2 by ring]
    have h7_e : Real.exp 7 < (2.72 : ℝ) ^ 7 := by
      rw [show Real.exp (7 : ℝ) = (Real.exp 1) ^ 7 by rw [← Real.exp_nat_mul]; norm_num]
      exact pow_lt_pow_left₀ (Real.exp_one_lt_d9.trans (by norm_num))
        (Real.exp_pos 1).le (by norm_num)
    have h04_e : Real.exp (4 / 10 : ℝ) < 3 / 2 := by
      refine (pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num)
        (by norm_num : (5 : ℕ) ≠ 0)).mp ?_
      rw [← Real.exp_nat_mul, show (5 : ℕ) * (4 / 10 : ℝ) = 2 by norm_num]
      exact h_exp2_lt.trans (by norm_num)
    refine (Real.exp_lt_exp.mpr h_exp2_lt).trans ?_
    rw [show (74 / 10 : ℝ) = 7 + 4 / 10 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (7 : ℝ), Real.exp_pos (4 / 10 : ℝ)]
  have hsub : harperBlockPrimes c₁ T 1 ⊆ {2, 3, 5} := by
    intro p hp
    rw [mem_harperBlockPrimes_iff (Real.exp_pos _).le] at hp
    have hp_lt : p < 7 := by exact_mod_cast hp.2.2.trans_lt hT1_lt_7
    have hp_prime := hp.1
    have := hp_prime.two_le
    simp only [Finset.mem_insert, Finset.mem_singleton]
    interval_cases p <;> first | exact absurd hp_prime (by decide) | simp
  have hbound : |(harperG c₁ T 1 1 T).re| ≤ (harperBeta c₁ T 1) ^ (-c₃) := by
    rw [harperG_re]
    have hT_gt1 : 1 < T ^ harperBeta c₁ T 1 := by
      rw [hβ1]; exact Real.one_lt_rpow ((Real.add_one_lt_exp one_ne_zero).trans' (by norm_num)
        |>.trans hT) (by norm_num)
    have hlogT1 : 0 < Real.log (T ^ harperBeta c₁ T 1) := Real.log_pos hT_gt1
    have hlogT : 0 < Real.log T := Real.log_pos ((by linarith [Real.add_one_lt_exp one_ne_zero] :
      (1 : ℝ) < Real.exp 1).trans hT)
    have hterm : ∀ p ∈ harperBlockPrimes c₁ T 1,
        |Real.cos (T * Real.log p) /
          (p : ℝ) ^ (1 / 2 + 1 / (harperBeta c₁ T 1 * Real.log T)) *
          (Real.log (T ^ harperBeta c₁ T 1 / (p : ℝ)) / Real.log (T ^ harperBeta c₁ T 1))| ≤
          1 / Real.sqrt 2 := fun p hp ↦ by
      rw [mem_harperBlockPrimes_iff (Real.exp_pos _).le] at hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.two_le
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have h_cos : |Real.cos (T * Real.log p)| ≤ 1 := Real.abs_cos_le_one _
      have h_pow : (2 : ℝ) ^ (1 / 2 : ℝ) ≤
          (p : ℝ) ^ (1 / 2 + 1 / (harperBeta c₁ T 1 * Real.log T)) := by
        refine (Real.rpow_le_rpow (by norm_num) hp2 (by norm_num)).trans
          (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_)
        have hβ1_pos : 0 < harperBeta c₁ T 1 := by rw [hβ1]; norm_num
        linarith [div_pos one_pos (mul_pos hβ1_pos hlogT)]
      have h_w_nn : 0 ≤ Real.log (T ^ harperBeta c₁ T 1 / (p : ℝ)) /
          Real.log (T ^ harperBeta c₁ T 1) :=
        div_nonneg (Real.log_nonneg ((one_le_div hp_pos).mpr hp.2.2)) hlogT1.le
      have h_w_le : Real.log (T ^ harperBeta c₁ T 1 / (p : ℝ)) /
          Real.log (T ^ harperBeta c₁ T 1) ≤ 1 :=
        (div_le_one hlogT1).mpr
          (Real.log_le_log (div_pos (by linarith) hp_pos) (div_le_self (by linarith) (by linarith)))
      rw [abs_mul, abs_div, abs_of_pos (Real.rpow_pos_of_pos hp_pos _), abs_of_nonneg h_w_nn]
      calc |Real.cos (T * Real.log p)| /
            (p : ℝ) ^ (1 / 2 + 1 / (harperBeta c₁ T 1 * Real.log T)) *
            (Real.log (T ^ harperBeta c₁ T 1 / (p : ℝ)) / Real.log (T ^ harperBeta c₁ T 1))
          ≤ 1 / Real.sqrt 2 * 1 := by gcongr; rw [Real.sqrt_eq_rpow]; exact h_pow
        _ = 1 / Real.sqrt 2 := mul_one _
    have hsum_le : |∑ p ∈ harperBlockPrimes c₁ T 1,
        Real.cos (T * Real.log p) /
          (p : ℝ) ^ (1 / 2 + 1 / (harperBeta c₁ T 1 * Real.log T)) *
          (Real.log (T ^ harperBeta c₁ T 1 / (p : ℝ)) / Real.log (T ^ harperBeta c₁ T 1))| ≤
        3 * (1 / Real.sqrt 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : (harperBlockPrimes c₁ T 1).card ≤ 3 :=
        (Finset.card_le_card hsub).trans (by decide)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    have hsqrt2 : (7 / 5 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hinv : 3 * (1 / Real.sqrt 2) ≤ 15 / 7 := by
      have hdiv : 1 / Real.sqrt 2 ≤ 5 / 7 := by
        rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]; linarith
      linarith
    have hpow4 : (4 : ℝ) ^ (3 / 4 : ℝ) = 2 * Real.sqrt 2 := by
      calc (4 : ℝ) ^ (3 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ)) ^ (3 / 4 : ℝ) := by norm_num
        _ = (2 : ℝ) ^ ((2 : ℝ) * (3 / 4 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ = (2 : ℝ) ^ (1 + 1 / 2 : ℝ) := by norm_num
        _ = 2 * Real.sqrt 2 := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hrhs : (14 / 5 : ℝ) ≤ (harperBeta c₁ T 1) ^ (-c₃) := by
      rw [hβ1, show c₃ = 3 / 4 by rfl, Real.rpow_neg (by norm_num), one_div,
        Real.inv_rpow (by norm_num), inv_inv, hpow4]
      linarith
    linarith
  have hTFull_mem : T ∈ harperSetTFull c₁ c₂ c₃ k T := by
    rw [mem_harperSetTFull_iff]
    refine ⟨hT_icc, fun i hi l hl ↦ ?_⟩
    rw [hI1] at hi hl
    have hi1 : i = 1 := by have := Finset.mem_Icc.mp hi; omega
    have hl1 : l = 1 := by have := Finset.mem_Icc.mp hl; omega
    subst hi1; subst hl1; exact hbound
  exact ⟨harperSetTFull_subset_harperSetT c₁ c₂ c₃ k T hTFull_mem, hTFull_mem⟩

end Witnesses

end Papers.arxiv_2407_20023
