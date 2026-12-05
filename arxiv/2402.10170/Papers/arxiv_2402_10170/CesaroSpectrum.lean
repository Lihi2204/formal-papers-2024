module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elvis Aponte, Lourival Lima, José Sanabria,
   "The property $(E_A)$ and local spectral theory", arXiv:2402.10170 (v1),
   https://arxiv.org/abs/2402.10170v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fredholm.SemiWeylSpectra
public import Papers.arxiv_2402_10170.BetaProduct
public import Papers.arxiv_2402_10170.CesaroOperator
public import TauCeti.Analysis.Normed.Operator.ApproximatePointSpectrum

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Fredholm.ClosedRange
import TauCeti.Analysis.Fredholm.FiniteRank
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Spectrum, Fredholm Index, and Property $(E_A)$ for the Cesàro Operator on $\ell^p$

This module proves under standard Lean axioms the Rhoades–Neumann spectral disc theorem
$\sigma(C_p) = \Gamma_q$, the González injective Fredholm index $-1$ theorem on
$\mathrm{int}(\Gamma_q)$, the boundary identity $\sigma_a(C_p) = \partial \Gamma_q$, and the
semi-Fredholm, semi-Weyl, essential, and Weyl spectra of the discrete Cesàro operator $C_p$ on
$\ell^p(\mathbb{N}, \mathbb{C})$ for $1 < p < \infty$.

## Main declarations

* `Papers.arxiv_2402_10170.isUnit_sub_cesaroOp_of_notMem`: explicit bounded lower-triangular
  resolvent of $z I - C_p$ for $z \notin \Gamma_q$.
* `Papers.arxiv_2402_10170.injective_sub_cesaroOp_of_mem_interior` and
  `Papers.arxiv_2402_10170.isFredholm_and_index_sub_cesaroOp_of_mem_interior`: for every
  $z \in \mathrm{int}(\Gamma_q)$, $z I - C_p$ is injective and Fredholm of index $-1$.
* `Papers.arxiv_2402_10170.spectrum_cesaroOp`: $\sigma(C_p) = \Gamma_q$.
* `Papers.arxiv_2402_10170.approximatePointSpectrum_cesaroOp`,
  `Papers.arxiv_2402_10170.upperSemiFredholmSpectrum_cesaroOp`,
  `Papers.arxiv_2402_10170.upperSemiWeylSpectrum_cesaroOp`,
  `Papers.arxiv_2402_10170.essentialSpectrum_cesaroOp`, and
  `Papers.arxiv_2402_10170.weylSpectrum_cesaroOp`:
  $\sigma_a(C_p) = \sigma_{\mathrm{uf}}(C_p) = \sigma_{\mathrm{uw}}(C_p) = \sigma_e(C_p) =
  \partial \Gamma_q$ and $\sigma_w(C_p) = \Gamma_q$.

## Source correspondence

* `main.tex`:
  - Example 3.4 (`\label{ejem11}`, lines 349–370): `spectrum_cesaroOp`,
    `injective_sub_cesaroOp_of_mem_interior`, `isFredholm_and_index_sub_cesaroOp_of_mem_interior`,
    `approximatePointSpectrum_cesaroOp`, `upperSemiFredholmSpectrum_cesaroOp`,
    `upperSemiWeylSpectrum_cesaroOp`.
  - Example 4.11 (line 530): $\sigma_a(C_p) = \sigma_{\mathrm{uf}}(C_p)$ for $C_p$.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset Set Topology ContinuousLinearMap
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2402_10170

/-! ### 1. Resolvents Outside $\Gamma_q$ and Spectrum Inclusion $\sigma(C_p) \subseteq \Gamma_q$ -/

private def cesaroLowerKernel (μ : ℂ) (n k : ℕ) : ℂ :=
  (∏ i ∈ Finset.Ico (k + 1) (n + 1), (i : ℂ)) /
    ∏ i ∈ Finset.Ico k (n + 1), (((i + 1 : ℕ) : ℂ) - μ⁻¹)

private lemma notMem_nat_succ_of_inv_re_lt {μ : ℂ} (hre : (μ⁻¹).re < 1) (i : ℕ) :
    ((i + 1 : ℕ) : ℂ) - μ⁻¹ ≠ 0 := by
  intro h
  have h1 : (((i + 1 : ℕ) : ℂ) - μ⁻¹).re = 0 := by rw [h, Complex.zero_re]
  have h2 : (((i + 1 : ℕ) : ℂ) - μ⁻¹).re = (i : ℝ) + 1 - (μ⁻¹).re := by simp
  have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  linarith

private lemma cesaroLowerKernel_self {μ : ℂ} (n : ℕ) :
    cesaroLowerKernel μ n n = (((n + 1 : ℕ) : ℂ) - μ⁻¹)⁻¹ := by
  rw [cesaroLowerKernel, Finset.Ico_self, Finset.prod_empty, Nat.Ico_succ_singleton,
    Finset.prod_singleton, one_div]

private lemma cesaroLowerKernel_succ_left (μ : ℂ) {k n : ℕ} (hkn : k ≤ n) :
    cesaroLowerKernel μ (n + 1) k =
      (((n + 1 : ℕ) : ℂ) / (((n + 2 : ℕ) : ℂ) - μ⁻¹)) * cesaroLowerKernel μ n k := by
  rw [cesaroLowerKernel, cesaroLowerKernel,
    Finset.prod_Ico_succ_top (by omega : k + 1 ≤ n + 1),
    Finset.prod_Ico_succ_top (by omega : k ≤ n + 1)]
  have h1 : n + 1 + 1 = n + 2 := by omega
  rw [h1, div_mul_div_comm]
  congr 1 <;> ring

private lemma norm_cesaroLowerKernel_le {μ : ℂ} (hre : (μ⁻¹).re < 1) :
    ∃ M ≥ 0, ∀ n k, k ≤ n →
      ‖cesaroLowerKernel μ n k‖ ≤
        M * (((n + 1 : ℕ) : ℝ) ^ ((μ⁻¹).re - 1) * ((k + 1 : ℕ) : ℝ) ^ (-(μ⁻¹).re)) := by
  obtain ⟨C, hC, hprod⟩ := prod_Ico_norm_div_add_le (1 - μ⁻¹) fun i _ ↦ by
    have h := notMem_nat_succ_of_inv_re_lt hre i
    rwa [Nat.cast_add, Nat.cast_one, add_sub_assoc] at h
  let c0 : ℝ := min 1 (1 - (μ⁻¹).re)
  have hc0_pos : 0 < c0 := lt_min one_pos (by linarith)
  refine ⟨C * c0⁻¹, mul_nonneg hC (inv_nonneg.mpr hc0_pos.le), fun n k hkn ↦ ?_⟩
  have hk_norm : c0 * ((k + 1 : ℕ) : ℝ) ≤ ‖((k + 1 : ℕ) : ℂ) - μ⁻¹‖ := by
    have h1 : (((k + 1 : ℕ) : ℂ) - μ⁻¹).re = ((k + 1 : ℕ) : ℝ) - (μ⁻¹).re := by simp
    have h2 : ((k + 1 : ℕ) : ℝ) - (μ⁻¹).re ≤ ‖((k + 1 : ℕ) : ℂ) - μ⁻¹‖ :=
      h1 ▸ Complex.re_le_norm _
    have hk_eq : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hc0_le1 : c0 ≤ 1 := min_le_left _ _
    have hc0_le2 : c0 ≤ 1 - (μ⁻¹).re := min_le_right _ _
    have hmul : c0 * ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) - (μ⁻¹).re := by
      rw [hk_eq]
      nlinarith
    exact hmul.trans h2
  have hk_inv : (‖((k + 1 : ℕ) : ℂ) - μ⁻¹‖)⁻¹ ≤
      c0⁻¹ * (((k + 1 : ℕ) : ℝ))⁻¹ := by
    have h1pos : 0 < c0 * ((k + 1 : ℕ) : ℝ) := mul_pos hc0_pos (by positivity)
    calc
      (‖((k + 1 : ℕ) : ℂ) - μ⁻¹‖)⁻¹
        ≤ (c0 * ((k + 1 : ℕ) : ℝ))⁻¹ := inv_anti₀ h1pos hk_norm
      _ = c0⁻¹ * (((k + 1 : ℕ) : ℝ))⁻¹ := by rw [mul_inv]
  have hprod_eq :
      ‖cesaroLowerKernel μ n k‖ =
        (‖((k + 1 : ℕ) : ℂ) - μ⁻¹‖)⁻¹ *
          ∏ i ∈ Finset.Ico (k + 1) (n + 1), ((i : ℝ) / ‖((i : ℂ) + (1 - μ⁻¹))‖) := by
    rw [cesaroLowerKernel, norm_div, norm_prod, norm_prod]
    have hden_split :
        ∏ i ∈ Finset.Ico k (n + 1), ‖((i + 1 : ℕ) : ℂ) - μ⁻¹‖ =
          ‖((k + 1 : ℕ) : ℂ) - μ⁻¹‖ *
            ∏ i ∈ Finset.Ico (k + 1) (n + 1), ‖((i : ℂ) + (1 - μ⁻¹))‖ := by
      have hhead : ∏ i ∈ Finset.Ico k (n + 1), ‖((i + 1 : ℕ) : ℂ) - μ⁻¹‖ =
          ‖((k + 1 : ℕ) : ℂ) - μ⁻¹‖ *
            ∏ i ∈ Finset.Ico (k + 1) (n + 1), ‖((i + 1 : ℕ) : ℂ) - μ⁻¹‖ := by
        have hb := (Finset.prod_Ico_consecutive
          (fun i : ℕ ↦ ‖((i + 1 : ℕ) : ℂ) - μ⁻¹‖) (by omega : k ≤ k + 1)
          (Nat.succ_le_succ hkn)).symm
        simpa [Nat.Ico_succ_singleton] using hb
      rw [hhead]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      congr 2
      push_cast
      ring
    rw [hden_split, div_mul_eq_div_div_swap, ← Finset.prod_div_distrib, div_eq_mul_inv]
    rw [mul_comm _ (‖((k + 1 : ℕ) : ℂ) - μ⁻¹‖)⁻¹]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Complex.norm_natCast]
  have hle := hprod (k + 1) (n + 1) (Nat.succ_pos k) (Nat.succ_le_succ hkn)
  have hre_sub : -(1 - μ⁻¹).re = (μ⁻¹).re - 1 := by simp
  have hre_pos : (1 - μ⁻¹).re = 1 - (μ⁻¹).re := by simp
  rw [hre_sub, hre_pos] at hle
  have hk0 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hk_pow : (((k + 1 : ℕ) : ℝ))⁻¹ * ((k + 1 : ℕ) : ℝ) ^ (1 - (μ⁻¹).re) =
      ((k + 1 : ℕ) : ℝ) ^ (-(μ⁻¹).re) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hk0]
    congr 1
    ring
  rw [hprod_eq]
  calc
    (‖((k + 1 : ℕ) : ℂ) - μ⁻¹‖)⁻¹ *
        ∏ i ∈ Finset.Ico (k + 1) (n + 1), ((i : ℝ) / ‖((i : ℂ) + (1 - μ⁻¹))‖)
      ≤ (c0⁻¹ * (((k + 1 : ℕ) : ℝ))⁻¹) *
          (C * (((n + 1 : ℕ) : ℝ) ^ ((μ⁻¹).re - 1) * ((k + 1 : ℕ) : ℝ) ^ (1 - (μ⁻¹).re))) :=
        mul_le_mul hk_inv hle (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
    _ = (C * c0⁻¹) *
          (((n + 1 : ℕ) : ℝ) ^ ((μ⁻¹).re - 1) *
            ((((k + 1 : ℕ) : ℝ))⁻¹ * ((k + 1 : ℕ) : ℝ) ^ (1 - (μ⁻¹).re))) := by ring
    _ = (C * c0⁻¹) *
          (((n + 1 : ℕ) : ℝ) ^ ((μ⁻¹).re - 1) * ((k + 1 : ℕ) : ℝ) ^ (-(μ⁻¹).re)) := by
        rw [hk_pow]

private lemma sum_cesaroLowerKernel_identity {μ : ℂ} (hre : (μ⁻¹).re < 1)
    (y : ℕ → ℂ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
        (μ⁻¹ * y j + μ⁻¹ ^ 2 * ∑ k ∈ Finset.range (j + 1), cesaroLowerKernel μ j k * y k) =
      ((n + 1 : ℕ) : ℂ) * μ⁻¹ * ∑ k ∈ Finset.range (n + 1), cesaroLowerKernel μ n k * y k := by
  induction n with
  | zero =>
    have h0 : cesaroLowerKernel μ 0 0 = (1 - μ⁻¹)⁻¹ := by
      simpa using cesaroLowerKernel_self (μ := μ) 0
    have hne : 1 - μ⁻¹ ≠ 0 := by
      simpa using notMem_nat_succ_of_inv_re_lt hre 0
    simp only [Finset.range_one, Finset.sum_singleton, zero_add, Nat.cast_one, one_mul, h0]
    have hmul : μ⁻¹ + μ⁻¹ ^ 2 * (1 - μ⁻¹)⁻¹ = μ⁻¹ * (1 - μ⁻¹)⁻¹ := by
      calc
        μ⁻¹ + μ⁻¹ ^ 2 * (1 - μ⁻¹)⁻¹
          = μ⁻¹ * (1 - μ⁻¹) * (1 - μ⁻¹)⁻¹ + μ⁻¹ ^ 2 * (1 - μ⁻¹)⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
        _ = (μ⁻¹ * (1 - μ⁻¹) + μ⁻¹ ^ 2) * (1 - μ⁻¹)⁻¹ := by ring
        _ = μ⁻¹ * (1 - μ⁻¹)⁻¹ := by ring
    calc
      μ⁻¹ * y 0 + μ⁻¹ ^ 2 * ((1 - μ⁻¹)⁻¹ * y 0)
        = (μ⁻¹ + μ⁻¹ ^ 2 * (1 - μ⁻¹)⁻¹) * y 0 := by ring
      _ = (μ⁻¹ * (1 - μ⁻¹)⁻¹) * y 0 := by rw [hmul]
      _ = μ⁻¹ * ((1 - μ⁻¹)⁻¹ * y 0) := by ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hsplit :
        ∑ k ∈ Finset.range (n + 2), cesaroLowerKernel μ (n + 1) k * y k =
          (∑ k ∈ Finset.range (n + 1), cesaroLowerKernel μ (n + 1) k * y k) +
            cesaroLowerKernel μ (n + 1) (n + 1) * y (n + 1) :=
      Finset.sum_range_succ _ (n + 1)
    have hcomb_sub :
        ∑ k ∈ Finset.range (n + 1),
            (((n + 1 : ℕ) : ℂ) * μ⁻¹ * cesaroLowerKernel μ n k +
              μ⁻¹ ^ 2 * cesaroLowerKernel μ (n + 1) k) * y k =
          ((n + 2 : ℕ) : ℂ) * μ⁻¹ *
            ∑ k ∈ Finset.range (n + 1), cesaroLowerKernel μ (n + 1) k * y k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsucc := cesaroLowerKernel_succ_left μ hkn
      have hne : ((n + 2 : ℕ) : ℂ) - μ⁻¹ ≠ 0 := notMem_nat_succ_of_inv_re_lt hre (n + 1)
      have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hn2 : ((n + 2 : ℕ) : ℂ) = ((n + 1 : ℕ) : ℂ) + 1 := by push_cast; ring
      have hker_eq : cesaroLowerKernel μ n k =
          ((((n + 2 : ℕ) : ℂ) - μ⁻¹) / ((n + 1 : ℕ) : ℂ)) * cesaroLowerKernel μ (n + 1) k := by
        rw [hsucc, ← mul_assoc, div_mul_div_cancel₀ hn1, div_self hne, one_mul]
      rw [hker_eq]
      have hcoef : (((n + 1 : ℕ) : ℂ) * μ⁻¹ *
          ((((n + 2 : ℕ) : ℂ) - μ⁻¹) / ((n + 1 : ℕ) : ℂ)) + μ⁻¹ ^ 2) =
          ((n + 2 : ℕ) : ℂ) * μ⁻¹ := by
        rw [mul_comm ((n + 1 : ℕ) : ℂ) μ⁻¹, mul_assoc, mul_div_cancel₀ _ hn1, hn2]
        ring
      calc
        (((n + 1 : ℕ) : ℂ) * μ⁻¹ *
            (((((n + 2 : ℕ) : ℂ) - μ⁻¹) / ((n + 1 : ℕ) : ℂ)) * cesaroLowerKernel μ (n + 1) k) +
            μ⁻¹ ^ 2 * cesaroLowerKernel μ (n + 1) k) * y k
          = ((((n + 1 : ℕ) : ℂ) * μ⁻¹ *
              ((((n + 2 : ℕ) : ℂ) - μ⁻¹) / ((n + 1 : ℕ) : ℂ)) + μ⁻¹ ^ 2) *
              cesaroLowerKernel μ (n + 1) k) * y k := by ring
        _ = ((n + 2 : ℕ) : ℂ) * μ⁻¹ * (cesaroLowerKernel μ (n + 1) k * y k) := by
            rw [hcoef]; ring
    have hne : ((n + 2 : ℕ) : ℂ) - μ⁻¹ ≠ 0 := notMem_nat_succ_of_inv_re_lt hre (n + 1)
    have hself : cesaroLowerKernel μ (n + 1) (n + 1) = (((n + 2 : ℕ) : ℂ) - μ⁻¹)⁻¹ := by
      simpa only [show n + 1 + 1 = n + 2 from rfl] using cesaroLowerKernel_self (μ := μ) (n + 1)
    have hdiag_term :
        (μ⁻¹ + μ⁻¹ ^ 2 * cesaroLowerKernel μ (n + 1) (n + 1)) * y (n + 1) =
          ((n + 2 : ℕ) : ℂ) * μ⁻¹ * cesaroLowerKernel μ (n + 1) (n + 1) * y (n + 1) := by
      rw [hself]
      have hcoef : μ⁻¹ + μ⁻¹ ^ 2 * (((n + 2 : ℕ) : ℂ) - μ⁻¹)⁻¹ =
          ((n + 2 : ℕ) : ℂ) * μ⁻¹ * (((n + 2 : ℕ) : ℂ) - μ⁻¹)⁻¹ := by
        have h1 : (μ⁻¹ * (((n + 2 : ℕ) : ℂ) - μ⁻¹) + μ⁻¹ ^ 2) = ((n + 2 : ℕ) : ℂ) * μ⁻¹ := by
          ring
        calc
          μ⁻¹ + μ⁻¹ ^ 2 * (((n + 2 : ℕ) : ℂ) - μ⁻¹)⁻¹
            = (μ⁻¹ * (((n + 2 : ℕ) : ℂ) - μ⁻¹)) * (((n + 2 : ℕ) : ℂ) - μ⁻¹)⁻¹ +
                μ⁻¹ ^ 2 * (((n + 2 : ℕ) : ℂ) - μ⁻¹)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
          _ = (μ⁻¹ * (((n + 2 : ℕ) : ℂ) - μ⁻¹) + μ⁻¹ ^ 2) * (((n + 2 : ℕ) : ℂ) - μ⁻¹)⁻¹ := by
              ring
          _ = ((n + 2 : ℕ) : ℂ) * μ⁻¹ * (((n + 2 : ℕ) : ℂ) - μ⁻¹)⁻¹ := by rw [h1]
      rw [hcoef]
    have hrearr :
        ((n + 1 : ℕ) : ℂ) * μ⁻¹ * ∑ k ∈ Finset.range (n + 1), cesaroLowerKernel μ n k * y k +
            (μ⁻¹ * y (n + 1) +
              μ⁻¹ ^ 2 * ∑ k ∈ Finset.range (n + 2), cesaroLowerKernel μ (n + 1) k * y k) =
          (∑ k ∈ Finset.range (n + 1),
              (((n + 1 : ℕ) : ℂ) * μ⁻¹ * cesaroLowerKernel μ n k +
                μ⁻¹ ^ 2 * cesaroLowerKernel μ (n + 1) k) * y k) +
            (μ⁻¹ + μ⁻¹ ^ 2 * cesaroLowerKernel μ (n + 1) (n + 1)) * y (n + 1) := by
      rw [hsplit]
      have hsum_eq :
          ∑ k ∈ Finset.range (n + 1),
              (((n + 1 : ℕ) : ℂ) * μ⁻¹ * cesaroLowerKernel μ n k +
                μ⁻¹ ^ 2 * cesaroLowerKernel μ (n + 1) k) * y k =
            ((n + 1 : ℕ) : ℂ) * μ⁻¹ * ∑ k ∈ Finset.range (n + 1), cesaroLowerKernel μ n k * y k +
              μ⁻¹ ^ 2 * ∑ k ∈ Finset.range (n + 1), cesaroLowerKernel μ (n + 1) k * y k := by
        simp only [Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      rw [hsum_eq]
      ring
    calc
      ((n + 1 : ℕ) : ℂ) * μ⁻¹ * ∑ k ∈ Finset.range (n + 1), cesaroLowerKernel μ n k * y k +
          (μ⁻¹ * y (n + 1) +
            μ⁻¹ ^ 2 * ∑ k ∈ Finset.range (n + 2), cesaroLowerKernel μ (n + 1) k * y k)
        = (∑ k ∈ Finset.range (n + 1),
              (((n + 1 : ℕ) : ℂ) * μ⁻¹ * cesaroLowerKernel μ n k +
                μ⁻¹ ^ 2 * cesaroLowerKernel μ (n + 1) k) * y k) +
            (μ⁻¹ + μ⁻¹ ^ 2 * cesaroLowerKernel μ (n + 1) (n + 1)) * y (n + 1) := hrearr
      _ = ((n + 2 : ℕ) : ℂ) * μ⁻¹ *
            ∑ k ∈ Finset.range (n + 1), cesaroLowerKernel μ (n + 1) k * y k +
            ((n + 2 : ℕ) : ℂ) * μ⁻¹ * cesaroLowerKernel μ (n + 1) (n + 1) * y (n + 1) := by
          rw [hcomb_sub, hdiag_term]
      _ = ((n + 2 : ℕ) : ℂ) * μ⁻¹ *
            ∑ k ∈ Finset.range (n + 2), cesaroLowerKernel μ (n + 1) k * y k := by
          rw [hsplit]
          ring

/-- For every $\mu \in \mathbb{C} \setminus \Gamma_q$, the shifted operator $\mu I - C_p$ is a
unit in the bounded operator algebra on $\ell^p(\mathbb{N}, \mathbb{C})$, with explicit
lower-triangular resolvent. -/
theorem isUnit_sub_cesaroOp_of_notMem {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ⊤)
    {μ : ℂ} (hμ : μ ∉ cesaroDisc (cesaroConjExp p)) :
    IsUnit (μ • (1 : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p) - cesaroOp p hp hpt) := by
  obtain ⟨hμ0, hγ⟩ := (notMem_cesaroDisc_iff (cesaroConjExp_pos hp hpt)).mp hμ
  have hre : (μ⁻¹).re < 1 := by
    have hq1 : 1 < cesaroConjExp p := one_lt_cesaroConjExp hp hpt
    have h1q : 1 / cesaroConjExp p < 1 := (div_lt_one (by linarith)).mpr hq1
    exact hγ.trans h1q
  obtain ⟨M, hM, hK⟩ := norm_cesaroLowerKernel_le hre
  let KOp := lowerSchurOp p hp hpt (cesaroLowerKernel μ) hγ hM hK
  let R : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p := μ⁻¹ • 1 + (μ⁻¹ ^ 2) • KOp
  let T : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p := μ • 1 - cesaroOp p hp hpt
  have hTR : T.comp R = ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) p) := by
    ext y n
    have hRx : ∀ j, R y j = μ⁻¹ * y j + μ⁻¹ ^ 2 * ∑ k ∈ Finset.range (j + 1),
        cesaroLowerKernel μ j k * y k := fun j ↦ by
      change (μ⁻¹ • y + (μ⁻¹ ^ 2) • KOp y) j = _
      simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        KOp, lowerSchurOp_apply]
    have hC : cesaroOp p hp hpt (R y) n =
        μ⁻¹ * ∑ k ∈ Finset.range (n + 1), cesaroLowerKernel μ n k * y k := by
      rw [cesaroOp_apply]
      have hsum : ∑ j ∈ Finset.range (n + 1), R y j =
          ((n + 1 : ℕ) : ℂ) * μ⁻¹ * ∑ k ∈ Finset.range (n + 1),
            cesaroLowerKernel μ n k * y k := by
        simp_rw [hRx]
        exact sum_cesaroLowerKernel_identity hre y n
      rw [hsum]
      have hn0 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      field_simp [hn0]
    change μ * R y n - cesaroOp p hp hpt (R y) n = y n
    rw [hRx n, hC]
    field_simp [hμ0]
    ring
  have hT_inj : Function.Injective T := by
    intro x₁ x₂ h
    have hdiff : T (x₁ - x₂) = 0 := by rw [map_sub, h, sub_self]
    suffices hzero : ∀ n : ℕ, (x₁ - x₂) n = 0 by
      ext n
      exact sub_eq_zero.mp (hzero n)
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have h0 : T (x₁ - x₂) n = 0 := by rw [hdiff]; rfl
      change μ * (x₁ - x₂) n - cesaroOp p hp hpt (x₁ - x₂) n = 0 at h0
      rw [cesaroOp_apply, Finset.sum_range_succ] at h0
      have hprev : ∑ k ∈ Finset.range n, (x₁ - x₂) k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ ih k (Finset.mem_range.mp hk)
      rw [hprev, zero_add] at h0
      have hfac : (μ - (((n + 1 : ℕ) : ℂ))⁻¹) * (x₁ - x₂) n = 0 := by
        linear_combination h0
      have hne : μ - (((n + 1 : ℕ) : ℂ))⁻¹ ≠ 0 := by
        intro heq
        have hinv : μ = (((n + 1 : ℕ) : ℂ))⁻¹ := sub_eq_zero.mp heq
        have hμinv : μ⁻¹ = ((n + 1 : ℕ) : ℂ) := by rw [hinv, inv_inv]
        have hbad : ((n + 1 : ℕ) : ℂ) - μ⁻¹ = 0 := by rw [hμinv, sub_self]
        exact notMem_nat_succ_of_inv_re_lt hre n hbad
      exact (mul_eq_zero.mp hfac).resolve_left hne
  have hRT : R.comp T = ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) p) := by
    ext x n
    have hcomp : T (R (T x)) = T x := by
      simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hTR (T x)
    exact congrArg (fun f : lp (fun _ : ℕ ↦ ℂ) p ↦ f n) (hT_inj hcomp)
  have hu1 : R * T = 1 := hRT
  have hu2 : T * R = 1 := hTR
  exact ⟨⟨T, R, hu2, hu1⟩, rfl⟩

/-- Outside the closed disc $\Gamma_q$, every complex scalar belongs to the resolvent set of
$C_p$: $\sigma(C_p) \subseteq \Gamma_q$. -/
theorem spectrum_cesaroOp_subset_cesaroDisc {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hpt : p ≠ ⊤) :
    spectrum ℂ (cesaroOp p hp hpt) ⊆ cesaroDisc (cesaroConjExp p) := by
  intro μ hμ
  by_contra hnot
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hμ
  exact hμ (isUnit_sub_cesaroOp_of_notMem hp hpt hnot)

/-! ### 2. Interior Spectral Analysis: Injectivity and Fredholm Index $-1$ -/

private def cesaroDualCoeff (μ : ℂ) (k : ℕ) : ℂ :=
  (∏ j ∈ Finset.range k, (((j + 1 : ℕ) : ℂ) - μ⁻¹)) / (k.factorial : ℂ)

private lemma cesaroDualCoeff_zero (μ : ℂ) : cesaroDualCoeff μ 0 = 1 := by
  simp [cesaroDualCoeff]

private lemma cesaroDualCoeff_succ (μ : ℂ) (k : ℕ) :
    cesaroDualCoeff μ (k + 1) =
      cesaroDualCoeff μ k * ((((k + 1 : ℕ) : ℂ) - μ⁻¹) / ((k + 1 : ℕ) : ℂ)) := by
  rw [cesaroDualCoeff, cesaroDualCoeff, Finset.prod_range_succ, Nat.factorial_succ,
    Nat.cast_mul]
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  field_simp [hfac, hk1]

private lemma cesaroDualCoeff_diff {μ : ℂ} (hμ : μ ≠ 0) (k : ℕ) :
    μ * cesaroDualCoeff μ k - μ * cesaroDualCoeff μ (k + 1) =
      cesaroDualCoeff μ k / ((k + 1 : ℕ) : ℂ) := by
  rw [cesaroDualCoeff_succ]
  have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  field_simp [hμ, hk1]
  ring

private lemma norm_cesaroDualCoeff_le (μ : ℂ) :
    ∃ M ≥ 0, ∀ k : ℕ, ‖cesaroDualCoeff μ k‖ ≤ M * ((k + 1 : ℕ) : ℝ) ^ (-(μ⁻¹).re) := by
  obtain ⟨C, hC, hprod⟩ := prod_Ico_norm_add_div_le (-μ⁻¹)
  refine ⟨C, hC, fun k ↦ ?_⟩
  rw [cesaroDualCoeff, norm_div, norm_prod, Complex.norm_natCast]
  have hfac : (k.factorial : ℝ) = ∏ i ∈ Finset.Ico 1 (k + 1), (i : ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, ih, Finset.prod_Ico_succ_top (by omega : 1 ≤ k + 1)]
      ring
  have hnum :
      ∏ j ∈ Finset.range k, ‖((j + 1 : ℕ) : ℂ) - μ⁻¹‖ =
        ∏ i ∈ Finset.Ico 1 (k + 1), ‖(i : ℂ) + -μ⁻¹‖ := by
    refine Finset.prod_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      exact Finset.mem_Ico.mpr ⟨Nat.succ_pos j, Nat.succ_lt_succ hj⟩
    · intro _ _ _ _ h
      omega
    · intro i hi
      rw [Finset.mem_Ico] at hi
      exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _
      rw [sub_eq_add_neg]
  rw [hfac, hnum, ← Finset.prod_div_distrib]
  have hle := hprod 1 (k + 1) Nat.one_pos (Nat.succ_le_succ (Nat.zero_le k))
  have hre : (-μ⁻¹).re = -(μ⁻¹).re := by simp
  have hneg : -(-μ⁻¹).re = (μ⁻¹).re := by simp
  rw [hre] at hle
  simpa using hle

private def cesaroUpperKernel (μ : ℂ) (n k : ℕ) : ℂ :=
  (∏ i ∈ Finset.Ico (n + 2) (k + 1), ((i : ℂ) - μ⁻¹)) /
    ∏ i ∈ Finset.Ico (n + 1) (k + 1), (i : ℂ)

private lemma cesaroUpperKernel_succ_diag (μ : ℂ) (n : ℕ) :
    cesaroUpperKernel μ n (n + 1) = (((n + 1 : ℕ) : ℂ))⁻¹ := by
  rw [cesaroUpperKernel, Finset.Ico_self, Finset.prod_empty, Nat.Ico_succ_singleton,
    Finset.prod_singleton, one_div]

private lemma cesaroUpperKernel_left_step {μ : ℂ} {n k : ℕ} (hnk : n + 1 < k) :
    ((n + 1 : ℕ) : ℂ) * cesaroUpperKernel μ n k =
      (((n + 2 : ℕ) : ℂ) - μ⁻¹) * cesaroUpperKernel μ (n + 1) k := by
  rw [cesaroUpperKernel, cesaroUpperKernel]
  have hnum : ∏ i ∈ Finset.Ico (n + 2) (k + 1), ((i : ℂ) - μ⁻¹) =
      (((n + 2 : ℕ) : ℂ) - μ⁻¹) *
        ∏ i ∈ Finset.Ico (n + 3) (k + 1), ((i : ℂ) - μ⁻¹) := by
    have hb := (Finset.prod_Ico_consecutive (fun i : ℕ ↦ ((i : ℂ) - μ⁻¹))
      (by omega : n + 2 ≤ n + 3) (by omega : n + 3 ≤ k + 1)).symm
    simpa [Nat.Ico_succ_singleton] using hb
  have hden : ∏ i ∈ Finset.Ico (n + 1) (k + 1), (i : ℂ) =
      ((n + 1 : ℕ) : ℂ) * ∏ i ∈ Finset.Ico (n + 2) (k + 1), (i : ℂ) := by
    have hb := (Finset.prod_Ico_consecutive (fun i : ℕ ↦ (i : ℂ))
      (by omega : n + 1 ≤ n + 2) (by omega : n + 2 ≤ k + 1)).symm
    simpa [Nat.Ico_succ_singleton] using hb
  have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [hnum, hden]
  field_simp [hn1]

private lemma cesaroDualCoeff_eq_mul_cesaroUpperKernel {μ : ℂ} {k : ℕ} (hk : 0 < k) :
    cesaroDualCoeff μ k = (1 - μ⁻¹) * cesaroUpperKernel μ 0 k := by
  rw [cesaroDualCoeff, cesaroUpperKernel]
  have hfac : (k.factorial : ℂ) = ∏ i ∈ Finset.Ico 1 (k + 1), (i : ℂ) := by
    induction k with
    | zero => omega
    | succ k ih =>
      rcases k with _ | k
      · simp
      · have ih' := ih (Nat.succ_pos k)
        rw [Nat.factorial_succ, Nat.cast_mul, ih', Finset.prod_Ico_succ_top (by omega : 1 ≤ k + 2)]
        ring
  have hnum : ∏ j ∈ Finset.range k, (((j + 1 : ℕ) : ℂ) - μ⁻¹) =
      (1 - μ⁻¹) * ∏ i ∈ Finset.Ico 2 (k + 1), ((i : ℂ) - μ⁻¹) := by
    have hshift : ∏ j ∈ Finset.range k, (((j + 1 : ℕ) : ℂ) - μ⁻¹) =
        ∏ i ∈ Finset.Ico 1 (k + 1), ((i : ℂ) - μ⁻¹) := by
      refine Finset.prod_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_range] at hj
        exact Finset.mem_Ico.mpr ⟨Nat.succ_pos j, Nat.succ_lt_succ hj⟩
      · intro _ _ _ _ h
        omega
      · intro i hi
        rw [Finset.mem_Ico] at hi
        exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _
        rfl
    rw [hshift]
    have hb := (Finset.prod_Ico_consecutive (fun i : ℕ ↦ ((i : ℂ) - μ⁻¹))
      (by omega : 1 ≤ 2) (by omega : 2 ≤ k + 1)).symm
    simpa [Nat.Ico_succ_singleton] using hb
  rw [hfac, hnum]
  simp [mul_div_assoc]

private lemma norm_cesaroUpperKernel_le (μ : ℂ) :
    ∃ M ≥ 0, ∀ n k, n < k →
      ‖cesaroUpperKernel μ n k‖ ≤
        M * (((n + 1 : ℕ) : ℝ) ^ ((μ⁻¹).re - 1) * ((k + 1 : ℕ) : ℝ) ^ (-(μ⁻¹).re)) := by
  obtain ⟨C, hC, hprod⟩ := prod_Ico_norm_add_div_le (-μ⁻¹)
  refine ⟨C * (2 : ℝ) ^ |(μ⁻¹).re|, mul_nonneg hC (by positivity), fun n k hnk ↦ ?_⟩
  rw [cesaroUpperKernel, norm_div, norm_prod, norm_prod]
  have hden_split :
      ∏ i ∈ Finset.Ico (n + 1) (k + 1), ‖(i : ℂ)‖ =
        ((n + 1 : ℕ) : ℝ) * ∏ i ∈ Finset.Ico (n + 2) (k + 1), (i : ℝ) := by
    have hb := (Finset.prod_Ico_consecutive (fun i : ℕ ↦ ‖(i : ℂ)‖)
      (by omega : n + 1 ≤ n + 2) (by omega : n + 2 ≤ k + 1)).symm
    simp only [Nat.Ico_succ_singleton, Finset.prod_singleton, Complex.norm_natCast] at hb ⊢
    exact hb
  have hnum_eq :
      ∏ i ∈ Finset.Ico (n + 2) (k + 1), ‖(i : ℂ) - μ⁻¹‖ =
        ∏ i ∈ Finset.Ico (n + 2) (k + 1), ‖(i : ℂ) + -μ⁻¹‖ :=
    Finset.prod_congr rfl fun _ _ ↦ by rw [sub_eq_add_neg]
  rw [hden_split, hnum_eq, div_mul_eq_div_div_swap, ← Finset.prod_div_distrib, div_eq_mul_inv,
    mul_comm (∏ x ∈ Finset.Ico (n + 2) (k + 1), ‖(x : ℂ) + -μ⁻¹‖ / (x : ℝ))]
  have hle := hprod (n + 2) (k + 1) (Nat.succ_pos (n + 1)) (Nat.succ_le_succ hnk)
  have hre : (-μ⁻¹).re = -(μ⁻¹).re := by simp
  have hneg : -(-μ⁻¹).re = (μ⁻¹).re := by simp
  rw [hre] at hle
  simp only [neg_neg] at hle
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hn2_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  have hratio : ((n + 2 : ℕ) : ℝ) ^ (μ⁻¹).re ≤
      (2 : ℝ) ^ |(μ⁻¹).re| * ((n + 1 : ℕ) : ℝ) ^ (μ⁻¹).re := by
    have hdiv : ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hn1_pos]
      have : ((n + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      have hge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      linarith
    rcases le_or_gt 0 (μ⁻¹).re with hre0 | hre0
    · rw [abs_of_nonneg hre0]
      calc
        ((n + 2 : ℕ) : ℝ) ^ (μ⁻¹).re
          = (((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ (μ⁻¹).re * ((n + 1 : ℕ) : ℝ) ^ (μ⁻¹).re := by
            rw [Real.div_rpow hn2_pos.le hn1_pos.le,
              div_mul_cancel₀ _ (Real.rpow_pos_of_pos hn1_pos _).ne']
        _ ≤ (2 : ℝ) ^ (μ⁻¹).re * ((n + 1 : ℕ) : ℝ) ^ (μ⁻¹).re := by
            gcongr
    · rw [abs_of_neg hre0]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (-(μ⁻¹).re) := Real.one_le_rpow (by norm_num) (by linarith)
      have hle_pow : ((n + 2 : ℕ) : ℝ) ^ (μ⁻¹).re ≤ ((n + 1 : ℕ) : ℝ) ^ (μ⁻¹).re := by
        have hpos : 0 < -(μ⁻¹).re := neg_pos.mpr hre0
        rw [← neg_neg (μ⁻¹).re, Real.rpow_neg hn2_pos.le, Real.rpow_neg hn1_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hn1_pos _)
          (Real.rpow_le_rpow hn1_pos.le (by exact_mod_cast Nat.le_succ (n + 1)) hpos.le)
      exact hle_pow.trans (le_mul_of_one_le_left (by positivity) h1)
  have hpow_n : (((n + 1 : ℕ) : ℝ))⁻¹ * ((n + 1 : ℕ) : ℝ) ^ (μ⁻¹).re =
      ((n + 1 : ℕ) : ℝ) ^ ((μ⁻¹).re - 1) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hn1_pos]
    congr 1
    ring
  calc
    (((n + 1 : ℕ) : ℝ))⁻¹ *
        ∏ i ∈ Finset.Ico (n + 2) (k + 1), (‖(i : ℂ) + -μ⁻¹‖ / (i : ℝ))
      ≤ (((n + 1 : ℕ) : ℝ))⁻¹ *
          (C * (((k + 1 : ℕ) : ℝ) ^ (-(μ⁻¹).re) * ((n + 2 : ℕ) : ℝ) ^ (μ⁻¹).re)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ ≤ (((n + 1 : ℕ) : ℝ))⁻¹ *
          (C * (((k + 1 : ℕ) : ℝ) ^ (-(μ⁻¹).re) *
            ((2 : ℝ) ^ |(μ⁻¹).re| * ((n + 1 : ℕ) : ℝ) ^ (μ⁻¹).re))) := by gcongr
    _ = C * (2 : ℝ) ^ |(μ⁻¹).re| *
          (((((n + 1 : ℕ) : ℝ))⁻¹ * ((n + 1 : ℕ) : ℝ) ^ (μ⁻¹).re) *
            ((k + 1 : ℕ) : ℝ) ^ (-(μ⁻¹).re)) := by ring
    _ = C * (2 : ℝ) ^ |(μ⁻¹).re| *
          (((n + 1 : ℕ) : ℝ) ^ ((μ⁻¹).re - 1) * ((k + 1 : ℕ) : ℝ) ^ (-(μ⁻¹).re)) := by
        rw [hpow_n]

private lemma cesaroDualPairing_exists_bound {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ⊤)
    {μ : ℂ} (hγ : 1 / cesaroConjExp p < (μ⁻¹).re) :
    ∃ C ≥ 0, ∀ (y : lp (fun _ : ℕ ↦ ℂ) p) (L : ℕ),
      ∑ k ∈ Finset.range L, ‖cesaroDualCoeff μ k * y k‖ ≤ C * ‖y‖ := by
  have hp1 : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).mpr hp
  have hp0 : 0 < p.toReal := zero_lt_one.trans hp1
  have hqr0 : 0 < cesaroConjExp p := cesaroConjExp_pos hp hpt
  have hpq : (cesaroConjExp p).HolderConjugate p.toReal :=
    (holderConjugate_cesaroConjExp hp hpt).symm
  obtain ⟨M, hM, hcoeff⟩ := norm_cesaroDualCoeff_le μ
  have hγq : 1 < (μ⁻¹).re * cesaroConjExp p := (div_lt_iff₀ hqr0).mp hγ
  have hsum_w : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ (-(μ⁻¹).re)) ^ cesaroConjExp p) := by
    have hpser : Summable (fun k : ℕ ↦ ((k : ℝ) ^ ((μ⁻¹).re * cesaroConjExp p))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr hγq
    refine (hpser.comp_injective Nat.succ_injective).congr fun k ↦ ?_
    have hk0 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
    rw [← Real.rpow_mul hk0, neg_mul, Real.rpow_neg hk0]
    rfl
  let C : ℝ := M * (∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ (-(μ⁻¹).re)) ^ cesaroConjExp p) ^
    (1 / cesaroConjExp p)
  refine ⟨C, by positivity, fun y L ↦ ?_⟩
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.range L)
    (f := fun k ↦ ((k + 1 : ℕ) : ℝ) ^ (-(μ⁻¹).re))
    (g := fun k ↦ ‖y k‖) hpq (fun _ _ ↦ by positivity) (fun _ _ ↦ norm_nonneg _)
  calc
    ∑ k ∈ Finset.range L, ‖cesaroDualCoeff μ k * y k‖
      ≤ ∑ k ∈ Finset.range L, M * ((k + 1 : ℕ) : ℝ) ^ (-(μ⁻¹).re) * ‖y k‖ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hcoeff k) (norm_nonneg _)
    _ = M * ∑ k ∈ Finset.range L, ((k + 1 : ℕ) : ℝ) ^ (-(μ⁻¹).re) * ‖y k‖ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ M * ((∑ k ∈ Finset.range L, (((k + 1 : ℕ) : ℝ) ^ (-(μ⁻¹).re)) ^ cesaroConjExp p) ^
            (1 / cesaroConjExp p) *
          (∑ k ∈ Finset.range L, ‖y k‖ ^ p.toReal) ^ (1 / p.toReal)) :=
        mul_le_mul_of_nonneg_left hholder hM
    _ ≤ C * ‖y‖ := by
        dsimp [C]
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (by positivity) (by positivity)) hM
        · exact Real.rpow_le_rpow (by positivity)
            (hsum_w.sum_le_tsum _ fun _ _ ↦ by positivity) (by positivity)
        · have hy_sum := lp.sum_rpow_le_norm_rpow hp0 y (Finset.range L)
          have h1 := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hy_sum
            (by positivity : 0 ≤ 1 / p.toReal)
          rwa [← Real.rpow_mul (norm_nonneg y), mul_one_div_cancel hp0.ne', Real.rpow_one] at h1

private lemma cesaroDualPairing_summable {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ⊤)
    {μ : ℂ} (hγ : 1 / cesaroConjExp p < (μ⁻¹).re) (y : lp (fun _ : ℕ ↦ ℂ) p) :
    Summable (fun k : ℕ ↦ cesaroDualCoeff μ k * y k) := by
  obtain ⟨_, _, hpart⟩ := cesaroDualPairing_exists_bound hp hpt hγ
  exact Summable.of_norm (summable_of_sum_range_le (fun _ ↦ norm_nonneg _) (hpart y))

private noncomputable def cesaroDualPairing {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ⊤)
    (μ : ℂ) (hγ : 1 / cesaroConjExp p < (μ⁻¹).re) :
    lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] ℂ :=
  have hbound : ∃ C ≥ 0, ∀ y : lp (fun _ : ℕ ↦ ℂ) p,
      ‖∑' k : ℕ, cesaroDualCoeff μ k * y k‖ ≤ C * ‖y‖ := by
    obtain ⟨C, hC, hpart⟩ := cesaroDualPairing_exists_bound hp hpt hγ
    refine ⟨C, hC, fun y ↦ ?_⟩
    have hnorm_sum : Summable (fun k : ℕ ↦ ‖cesaroDualCoeff μ k * y k‖) :=
      (cesaroDualPairing_summable hp hpt hγ y).norm
    exact (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_of_sum_range_le (hpart y))
  LinearMap.mkContinuous
    { toFun := fun y ↦ ∑' k : ℕ, cesaroDualCoeff μ k * y k
      map_add' := fun x y ↦ by
        simp only [lp.coeFn_add, Pi.add_apply, mul_add]
        exact (cesaroDualPairing_summable hp hpt hγ x).tsum_add
          (cesaroDualPairing_summable hp hpt hγ y)
      map_smul' := fun c x ↦ by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        simp_rw [mul_left_comm (cesaroDualCoeff μ _) c]
        exact tsum_mul_left }
    (Classical.choose hbound)
    (Classical.choose_spec hbound).2

private lemma cesaroDualPairing_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ⊤)
    (μ : ℂ) (hγ : 1 / cesaroConjExp p < (μ⁻¹).re) (y : lp (fun _ : ℕ ↦ ℂ) p) :
    cesaroDualPairing hp hpt μ hγ y = ∑' k : ℕ, cesaroDualCoeff μ k * y k :=
  rfl

private lemma cesaroDualPairing_ne_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ⊤)
    (μ : ℂ) (hγ : 1 / cesaroConjExp p < (μ⁻¹).re) :
    cesaroDualPairing hp hpt μ hγ ≠ 0 := by
  intro h0
  let e₀ : lp (fun _ : ℕ ↦ ℂ) p := lp.single p 0 (1 : ℂ)
  have he := congrArg (fun f ↦ f e₀) h0
  rw [cesaroDualPairing_apply, zero_apply] at he
  have hsingle : ∀ k : ℕ, cesaroDualCoeff μ k * e₀ k = if k = 0 then 1 else 0 := by
    intro k
    rcases k with _ | k
    · simp [e₀, cesaroDualCoeff_zero]
    · have hk : e₀ (k + 1) = 0 := lp.single_apply_ne p 0 (1 : ℂ) (Nat.succ_ne_zero k)
      simp [hk]
  simp_rw [hsingle] at he
  simp at he

private lemma cesaroDualPairing_partial_sum {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ⊤)
    {μ : ℂ} (hμ : μ ≠ 0) (x : lp (fun _ : ℕ ↦ ℂ) p) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1),
        cesaroDualCoeff μ k *
          ((μ • (1 : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p) -
            cesaroOp p hp hpt) x k) =
      μ * cesaroDualCoeff μ (N + 1) * ∑ j ∈ Finset.range (N + 1), x j := by
  let y : lp (fun _ : ℕ ↦ ℂ) p := (μ • 1 - cesaroOp p hp hpt) x
  let S : ℕ → ℂ := fun n ↦ ∑ j ∈ Finset.range (n + 1), x j
  have hy_def : ∀ k : ℕ, y k = μ * x k - (((k + 1 : ℕ) : ℂ))⁻¹ * S k := fun k ↦ by
    change μ * x k - cesaroOp p hp hpt x k = _
    rw [cesaroOp_apply]
  induction N with
  | zero =>
    rw [Finset.range_one, Finset.sum_singleton, cesaroDualCoeff_zero, one_mul, hy_def 0]
    simp only [zero_add, Nat.cast_one, inv_one, one_mul, S, Finset.range_one, Finset.sum_singleton]
    rw [cesaroDualCoeff_succ, cesaroDualCoeff_zero, one_mul]
    field_simp [hμ]
    ring
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hyN : y (N + 1) =
        μ * (S (N + 1) - S N) - (((N + 2 : ℕ) : ℂ))⁻¹ * S (N + 1) := by
      rw [hy_def (N + 1)]
      have hx : x (N + 1) = S (N + 1) - S N := by
        dsimp [S]
        rw [Finset.sum_range_succ, add_sub_cancel_left]
      rw [hx]
    have hdiff : μ * cesaroDualCoeff μ (N + 1) - cesaroDualCoeff μ (N + 1) / ((N + 2 : ℕ) : ℂ) =
        μ * cesaroDualCoeff μ (N + 2) := by
      have := cesaroDualCoeff_diff hμ (N + 1)
      have hcast : ((N + 1 + 1 : ℕ) : ℂ) = ((N + 2 : ℕ) : ℂ) := rfl
      rw [hcast] at this
      linear_combination this
    rw [hyN]
    calc
      μ * cesaroDualCoeff μ (N + 1) * S N +
          cesaroDualCoeff μ (N + 1) *
            (μ * (S (N + 1) - S N) - (((N + 2 : ℕ) : ℂ))⁻¹ * S (N + 1))
        = (μ * cesaroDualCoeff μ (N + 1) - cesaroDualCoeff μ (N + 1) / ((N + 2 : ℕ) : ℂ)) *
            S (N + 1) := by ring
      _ = μ * cesaroDualCoeff μ (N + 2) * S (N + 1) := by rw [hdiff]

private lemma cesaroDualPairing_comp_sub_cesaroOp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hpt : p ≠ ⊤) {μ : ℂ} (hγ : 1 / cesaroConjExp p < (μ⁻¹).re) :
    (cesaroDualPairing hp hpt μ hγ).comp
        (μ • (1 : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p) - cesaroOp p hp hpt) = 0 := by
  ext x
  have hμ0 : μ ≠ 0 := by
    intro h0
    have hre : (μ⁻¹).re = 0 := by simp [h0]
    have hpos : 0 < 1 / cesaroConjExp p := one_div_pos.mpr (cesaroConjExp_pos hp hpt)
    linarith
  let y : lp (fun _ : ℕ ↦ ℂ) p := (μ • 1 - cesaroOp p hp hpt) x
  have hsum : Summable (fun k : ℕ ↦ cesaroDualCoeff μ k * y k) :=
    cesaroDualPairing_summable hp hpt hγ y
  have hpart : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), cesaroDualCoeff μ k * y k)
      atTop (𝓝 (cesaroDualPairing hp hpt μ hγ y)) := by
    rw [cesaroDualPairing_apply]
    exact hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hrem : Tendsto (fun N : ℕ ↦ μ * cesaroDualCoeff μ (N + 1) * ∑ j ∈ Finset.range (N + 1), x j)
      atTop (𝓝 0) := by
    obtain ⟨M, hM, hcoeff⟩ := norm_cesaroDualCoeff_le μ
    have hp1 : 1 < p.toReal := by
      rw [← ENNReal.toReal_one]
      exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).mpr hp
    have hp0 : 0 < p.toReal := zero_lt_one.trans hp1
    have hpq : (cesaroConjExp p).HolderConjugate p.toReal :=
      (holderConjugate_cesaroConjExp hp hpt).symm
    have hbound : ∀ N : ℕ,
        ‖μ * cesaroDualCoeff μ (N + 1) * ∑ j ∈ Finset.range (N + 1), x j‖ ≤
          (‖μ‖ * M * ‖x‖) * ((N + 2 : ℕ) : ℝ) ^ (1 / cesaroConjExp p - (μ⁻¹).re) := by
      intro N
      have hS_norm : ‖∑ j ∈ Finset.range (N + 1), x j‖ ≤
          ((N + 1 : ℕ) : ℝ) ^ (1 / cesaroConjExp p) * ‖x‖ := by
        have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.range (N + 1))
          (f := fun _ ↦ (1 : ℝ)) (g := fun j ↦ ‖x j‖) hpq
          (fun _ _ ↦ zero_le_one) (fun _ _ ↦ norm_nonneg _)
        have hsum1 : (∑ _j ∈ Finset.range (N + 1), (1 : ℝ) ^ cesaroConjExp p) ^
            (1 / cesaroConjExp p) = ((N + 1 : ℕ) : ℝ) ^ (1 / cesaroConjExp p) := by
          simp [Real.one_rpow]
        have hsumx : (∑ j ∈ Finset.range (N + 1), ‖x j‖ ^ p.toReal) ^ (1 / p.toReal) ≤ ‖x‖ := by
          have hy := lp.sum_rpow_le_norm_rpow hp0 x (Finset.range (N + 1))
          have h1 := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hy
            (by positivity : 0 ≤ 1 / p.toReal)
          rwa [← Real.rpow_mul (norm_nonneg x), mul_one_div_cancel hp0.ne', Real.rpow_one] at h1
        calc
          ‖∑ j ∈ Finset.range (N + 1), x j‖ ≤ ∑ j ∈ Finset.range (N + 1), ‖x j‖ := norm_sum_le _ _
          _ = ∑ j ∈ Finset.range (N + 1), (1 : ℝ) * ‖x j‖ := by simp
          _ ≤ (∑ _j ∈ Finset.range (N + 1), (1 : ℝ) ^ cesaroConjExp p) ^ (1 / cesaroConjExp p) *
                (∑ j ∈ Finset.range (N + 1), ‖x j‖ ^ p.toReal) ^ (1 / p.toReal) := hholder
          _ ≤ ((N + 1 : ℕ) : ℝ) ^ (1 / cesaroConjExp p) * ‖x‖ := by
              rw [hsum1]
              exact mul_le_mul_of_nonneg_left hsumx (by positivity)
      have hq_nonneg : 0 ≤ 1 / cesaroConjExp p :=
        one_div_nonneg.mpr (cesaroConjExp_pos hp hpt).le
      have hN1_le : ((N + 1 : ℕ) : ℝ) ^ (1 / cesaroConjExp p) ≤
          ((N + 2 : ℕ) : ℝ) ^ (1 / cesaroConjExp p) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _)
          (by exact_mod_cast Nat.le_succ (N + 1)) hq_nonneg
      have hN2_pos : (0 : ℝ) < ((N + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
      calc
        ‖μ * cesaroDualCoeff μ (N + 1) * ∑ j ∈ Finset.range (N + 1), x j‖
          = ‖μ‖ * ‖cesaroDualCoeff μ (N + 1)‖ * ‖∑ j ∈ Finset.range (N + 1), x j‖ := by
            rw [norm_mul, norm_mul]
        _ ≤ ‖μ‖ * (M * ((N + 2 : ℕ) : ℝ) ^ (-(μ⁻¹).re)) *
              (((N + 1 : ℕ) : ℝ) ^ (1 / cesaroConjExp p) * ‖x‖) := by
            have h1 := hcoeff (N + 1)
            have h2 : ((N + 1 + 1 : ℕ) : ℝ) = ((N + 2 : ℕ) : ℝ) := rfl
            rw [h2] at h1
            have hN2_nn : (0 : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := hN2_pos.le
            exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) hS_norm
              (norm_nonneg _) (mul_nonneg (norm_nonneg _)
                (mul_nonneg hM (Real.rpow_nonneg hN2_nn _)))
        _ ≤ ‖μ‖ * (M * ((N + 2 : ℕ) : ℝ) ^ (-(μ⁻¹).re)) *
              (((N + 2 : ℕ) : ℝ) ^ (1 / cesaroConjExp p) * ‖x‖) := by
            have hN2_nn : (0 : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := hN2_pos.le
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hN1_le (norm_nonneg _)) ?_
            exact mul_nonneg (norm_nonneg _) (mul_nonneg hM (Real.rpow_nonneg hN2_nn _))
        _ = (‖μ‖ * M * ‖x‖) *
              (((N + 2 : ℕ) : ℝ) ^ (1 / cesaroConjExp p) * ((N + 2 : ℕ) : ℝ) ^ (-(μ⁻¹).re)) := by
            ring
        _ = (‖μ‖ * M * ‖x‖) * ((N + 2 : ℕ) : ℝ) ^ (1 / cesaroConjExp p - (μ⁻¹).re) := by
            rw [← Real.rpow_add hN2_pos, ← sub_eq_add_neg]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall hbound)
    rw [← mul_zero (‖μ‖ * M * ‖x‖)]
    refine tendsto_const_nhds.mul ?_
    have hexp : 0 < (μ⁻¹).re - 1 / cesaroConjExp p := sub_pos.mpr hγ
    exact ((tendsto_rpow_neg_atTop hexp).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))).congr fun N ↦ by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat]
        congr 1
        ring
  have hpart_eq :
      (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), cesaroDualCoeff μ k * y k) =
        fun N : ℕ ↦ μ * cesaroDualCoeff μ (N + 1) * ∑ j ∈ Finset.range (N + 1), x j := by
    funext N
    exact cesaroDualPairing_partial_sum hp hpt hμ0 x N
  rw [hpart_eq] at hpart
  exact tendsto_nhds_unique hpart hrem

private lemma cesaroDualPairing_tail_sum {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ⊤)
    {μ : ℂ} (hγ : 1 / cesaroConjExp p < (μ⁻¹).re) (y : lp (fun _ : ℕ ↦ ℂ) p)
    (hy : cesaroDualPairing hp hpt μ hγ y = 0) :
    y 0 = -((1 - μ⁻¹) * ∑' m : ℕ, cesaroUpperKernel μ 0 (m + 1) * y (m + 1)) := by
  have hsum : Summable (fun k : ℕ ↦ cesaroDualCoeff μ k * y k) :=
    cesaroDualPairing_summable hp hpt hγ y
  have hsplit := hsum.tsum_eq_zero_add
  rw [cesaroDualPairing_apply] at hy
  rw [hy, cesaroDualCoeff_zero, one_mul] at hsplit
  have htail_eq :
      ∑' m : ℕ, cesaroDualCoeff μ (m + 1) * y (m + 1) =
        (1 - μ⁻¹) * ∑' m : ℕ, cesaroUpperKernel μ 0 (m + 1) * y (m + 1) := by
    have hcongr : (fun m : ℕ ↦ cesaroDualCoeff μ (m + 1) * y (m + 1)) =
        fun m : ℕ ↦ (1 - μ⁻¹) * (cesaroUpperKernel μ 0 (m + 1) * y (m + 1)) := by
      funext m
      rw [cesaroDualCoeff_eq_mul_cesaroUpperKernel (Nat.succ_pos m), mul_assoc]
    rw [hcongr, tsum_mul_left]
  rw [htail_eq] at hsplit
  exact eq_neg_of_add_eq_zero_left hsplit.symm

private lemma cesaroUpperKernel_right_inv {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ⊤)
    {μ : ℂ} (hγ : 1 / cesaroConjExp p < (μ⁻¹).re) (y : lp (fun _ : ℕ ↦ ℂ) p)
    (hy : cesaroDualPairing hp hpt μ hγ y = 0) :
    ∃ x : lp (fun _ : ℕ ↦ ℂ) p,
      (μ • (1 : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p) - cesaroOp p hp hpt) x = y := by
  have hμ0 : μ ≠ 0 := by
    intro h0
    have hre : (μ⁻¹).re = 0 := by simp [h0]
    have hpos : 0 < 1 / cesaroConjExp p := one_div_pos.mpr (cesaroConjExp_pos hp hpt)
    linarith
  obtain ⟨M, hM, hK⟩ := norm_cesaroUpperKernel_le μ
  let U := upperSchurOp p hp hpt (cesaroUpperKernel μ) hγ hM hK
  let x : lp (fun _ : ℕ ↦ ℂ) p := μ⁻¹ • y - (μ⁻¹ ^ 2) • U y
  refine ⟨x, ?_⟩
  have hx_def : ∀ n : ℕ,
      x n = μ⁻¹ * y n - μ⁻¹ ^ 2 * ∑' m : ℕ, cesaroUpperKernel μ n (m + (n + 1)) * y (m + (n + 1)) :=
    fun n ↦ by
      change (μ⁻¹ • y - (μ⁻¹ ^ 2) • U y) n = _
      simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        U, upperSchurOp_apply]
  have hsum_row : ∀ n : ℕ,
      Summable (fun m : ℕ ↦ cesaroUpperKernel μ n (m + (n + 1)) * y (m + (n + 1))) :=
    fun n ↦ summable_upperSchur_row hp hpt (cesaroUpperKernel μ) hγ hM hK y n
  have hS : ∀ n : ℕ,
      ∑ j ∈ Finset.range (n + 1), x j =
        -((n + 1 : ℕ) : ℂ) * μ⁻¹ *
          ∑' m : ℕ, cesaroUpperKernel μ n (m + (n + 1)) * y (m + (n + 1)) := by
    intro n
    induction n with
    | zero =>
      rw [Finset.range_one, Finset.sum_singleton, hx_def 0, Nat.cast_one]
      rw [cesaroDualPairing_tail_sum hp hpt hγ y hy]
      simp only [zero_add]
      ring
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, hx_def (n + 1)]
      have hsplit_prev := (hsum_row n).tsum_eq_zero_add
      have hdiag : cesaroUpperKernel μ n (0 + (n + 1)) = (((n + 1 : ℕ) : ℂ))⁻¹ := by
        simpa using cesaroUpperKernel_succ_diag μ n
      have htail_shift :
          ∑' m : ℕ, cesaroUpperKernel μ n (m + 1 + (n + 1)) * y (m + 1 + (n + 1)) =
            ((((n + 2 : ℕ) : ℂ) - μ⁻¹) / ((n + 1 : ℕ) : ℂ)) *
              ∑' m : ℕ, cesaroUpperKernel μ (n + 1) (m + (n + 2)) * y (m + (n + 2)) := by
        have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        have hcongr :
            (fun m : ℕ ↦ cesaroUpperKernel μ n (m + 1 + (n + 1)) * y (m + 1 + (n + 1))) =
              fun m : ℕ ↦ ((((n + 2 : ℕ) : ℂ) - μ⁻¹) / ((n + 1 : ℕ) : ℂ)) *
                (cesaroUpperKernel μ (n + 1) (m + (n + 2)) * y (m + (n + 2))) := by
          funext m
          have hstep := cesaroUpperKernel_left_step (μ := μ) (n := n) (k := m + (n + 2)) (by omega)
          have hker : cesaroUpperKernel μ n (m + (n + 2)) =
              ((((n + 2 : ℕ) : ℂ) - μ⁻¹) / ((n + 1 : ℕ) : ℂ)) *
                cesaroUpperKernel μ (n + 1) (m + (n + 2)) := by
            rw [div_mul_eq_mul_div, eq_div_iff hn1, mul_comm]
            exact hstep
          have heq1 : m + 1 + (n + 1) = m + (n + 2) := by omega
          rw [heq1, hker, mul_assoc]
        rw [hcongr, tsum_mul_left]
      rw [hdiag, htail_shift] at hsplit_prev
      have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      rw [hsplit_prev]
      have hidx : n + 1 + 1 = n + 2 := by omega
      rw [hidx]
      have hcoef :
          -((n + 1 : ℕ) : ℂ) * μ⁻¹ *
              ((((n + 1 : ℕ) : ℂ))⁻¹ * y (0 + (n + 1)) +
                ((((n + 2 : ℕ) : ℂ) - μ⁻¹) / ((n + 1 : ℕ) : ℂ)) *
                  ∑' m : ℕ, cesaroUpperKernel μ (n + 1) (m + (n + 2)) * y (m + (n + 2))) +
            (μ⁻¹ * y (n + 1) -
              μ⁻¹ ^ 2 *
                ∑' m : ℕ, cesaroUpperKernel μ (n + 1) (m + (n + 2)) * y (m + (n + 2))) =
            -((n + 2 : ℕ) : ℂ) * μ⁻¹ *
              ∑' m : ℕ, cesaroUpperKernel μ (n + 1) (m + (n + 2)) * y (m + (n + 2)) := by
        have h1 : ((n + 1 : ℕ) : ℂ) * μ⁻¹ * (((n + 1 : ℕ) : ℂ))⁻¹ = μ⁻¹ := by
          rw [mul_comm ((n + 1 : ℕ) : ℂ) μ⁻¹, mul_assoc, mul_inv_cancel₀ hn1, mul_one]
        have h2 : ((n + 1 : ℕ) : ℂ) * μ⁻¹ *
            ((((n + 2 : ℕ) : ℂ) - μ⁻¹) / ((n + 1 : ℕ) : ℂ)) =
            μ⁻¹ * (((n + 2 : ℕ) : ℂ) - μ⁻¹) := by
          rw [mul_comm ((n + 1 : ℕ) : ℂ) μ⁻¹, mul_assoc, mul_div_cancel₀ _ hn1]
        have hn2 : ((n + 2 : ℕ) : ℂ) = ((n + 1 : ℕ) : ℂ) + 1 := by push_cast; ring
        rw [zero_add]
        calc
          -((n + 1 : ℕ) : ℂ) * μ⁻¹ *
              ((((n + 1 : ℕ) : ℂ))⁻¹ * y (n + 1) +
                ((((n + 2 : ℕ) : ℂ) - μ⁻¹) / ((n + 1 : ℕ) : ℂ)) *
                  ∑' m : ℕ, cesaroUpperKernel μ (n + 1) (m + (n + 2)) * y (m + (n + 2))) +
            (μ⁻¹ * y (n + 1) -
              μ⁻¹ ^ 2 *
                ∑' m : ℕ, cesaroUpperKernel μ (n + 1) (m + (n + 2)) * y (m + (n + 2)))
            = -(((n + 1 : ℕ) : ℂ) * μ⁻¹ * (((n + 1 : ℕ) : ℂ))⁻¹) * y (n + 1) -
                (((n + 1 : ℕ) : ℂ) * μ⁻¹ * ((((n + 2 : ℕ) : ℂ) - μ⁻¹) / ((n + 1 : ℕ) : ℂ))) *
                  ∑' m : ℕ, cesaroUpperKernel μ (n + 1) (m + (n + 2)) * y (m + (n + 2)) +
                μ⁻¹ * y (n + 1) -
                μ⁻¹ ^ 2 *
                  ∑' m : ℕ, cesaroUpperKernel μ (n + 1) (m + (n + 2)) * y (m + (n + 2)) := by
              ring
          _ = -(μ⁻¹ * (((n + 2 : ℕ) : ℂ) - μ⁻¹) + μ⁻¹ ^ 2) *
                ∑' m : ℕ, cesaroUpperKernel μ (n + 1) (m + (n + 2)) * y (m + (n + 2)) := by
              rw [h1, h2]
              ring
          _ = -((n + 2 : ℕ) : ℂ) * μ⁻¹ *
                ∑' m : ℕ, cesaroUpperKernel μ (n + 1) (m + (n + 2)) * y (m + (n + 2)) := by
              rw [hn2]
              ring
      exact hcoef
  ext n
  change μ * x n - cesaroOp p hp hpt x n = y n
  rw [cesaroOp_apply, hS n, hx_def n]
  have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  field_simp [hμ0, hn1]
  ring

/-- For every $\mu \in \mathrm{int}(\Gamma_q)$, the operator $\mu I - C_p$ is injective on
$\ell^p(\mathbb{N}, \mathbb{C})$. -/
theorem injective_sub_cesaroOp_of_mem_interior {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hpt : p ≠ ⊤) {μ : ℂ} (hμ : μ ∈ interior (cesaroDisc (cesaroConjExp p))) :
    Function.Injective
      (μ • (1 : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p) - cesaroOp p hp hpt) := by
  obtain ⟨hμ0, hγ⟩ := (mem_interior_cesaroDisc_iff_inv_re (cesaroConjExp_pos hp hpt)).mp hμ
  intro x₁ x₂ h
  let x := x₁ - x₂
  have hx0 :
      (μ • (1 : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p) - cesaroOp p hp hpt) x = 0 := by
    rw [map_sub, h, sub_self]
  let S : ℕ → ℂ := fun n ↦ ∑ j ∈ Finset.range (n + 1), x j
  have hdual : ∀ n : ℕ, cesaroDualCoeff μ (n + 1) * S n = 0 := by
    intro n
    have hps := cesaroDualPairing_partial_sum hp hpt hμ0 x n
    rw [hx0] at hps
    have hz :
        ∑ k ∈ Finset.range (n + 1), cesaroDualCoeff μ k * (0 : lp (fun _ : ℕ ↦ ℂ) p) k = 0 := by
      simp
    rw [hz] at hps
    exact (mul_eq_zero.mp (show μ * (cesaroDualCoeff μ (n + 1) * S n) = 0 by
      linear_combination -hps)).resolve_left hμ0
  suffices hzero : ∀ n : ℕ, x n = 0 by
    ext n
    exact sub_eq_zero.mp (hzero n)
  have hS_zero : ∀ n : ℕ, S n = 0 := by
    by_cases hnat : ∃ m : ℕ, μ⁻¹ = ((m + 1 : ℕ) : ℂ)
    · obtain ⟨m, hm⟩ := hnat
      have hbelow : ∀ n : ℕ, n < m → S n = 0 := by
        intro n hnm
        have hc_ne : cesaroDualCoeff μ (n + 1) ≠ 0 := by
          rw [cesaroDualCoeff, div_ne_zero_iff]
          refine ⟨?_, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)⟩
          rw [Finset.prod_ne_zero_iff]
          intro j hj
          rw [Finset.mem_range] at hj
          intro heq
          rw [hm] at heq
          have hcast : ((j + 1 : ℕ) : ℂ) = ((m + 1 : ℕ) : ℂ) := sub_eq_zero.mp heq
          have hj_eq : j + 1 = m + 1 := Nat.cast_injective hcast
          omega
        exact (mul_eq_zero.mp (hdual n)).resolve_left hc_ne
      have habove_rec : ∀ n : ℕ,
          ((m + 1 : ℕ) : ℂ)⁻¹ * (S (n + 1) - S n) - (((n + 2 : ℕ) : ℂ))⁻¹ * S (n + 1) = 0 := by
        intro n
        have hrow := congrFun (congrArg (fun f : lp (fun _ : ℕ ↦ ℂ) p ↦ (f : ℕ → ℂ)) hx0) (n + 1)
        change μ * x (n + 1) - cesaroOp p hp hpt x (n + 1) = 0 at hrow
        have hμ_val : μ = (((m + 1 : ℕ) : ℂ))⁻¹ := by rw [← inv_inv μ, hm]
        rw [hμ_val, cesaroOp_apply] at hrow
        have hx_step : x (n + 1) = S (n + 1) - S n := by
          dsimp [S]
          rw [Finset.sum_range_succ, add_sub_cancel_left]
        rw [hx_step] at hrow
        have hcast : (((n + 1 + 1 : ℕ) : ℂ)) = ((n + 2 : ℕ) : ℂ) := rfl
        simpa only [S, hcast] using hrow
      have hpole := cesaroPole_partialSum_and_norm_le x m hbelow habove_rec
      have hSm0 : S m = 0 := by
        by_contra hSm
        have hpos : 0 < ‖S m‖ := norm_pos_iff.mpr hSm
        have hp0 : 0 < p.toReal := by
          rw [← ENNReal.toReal_zero]
          exact (ENNReal.toReal_lt_toReal ENNReal.zero_ne_top hpt).mpr (zero_lt_one.trans hp)
        have htend : Tendsto (fun n : ℕ ↦ ‖x n‖ ^ p.toReal) atTop (𝓝 0) :=
          ((lp.memℓp x).summable hp0).tendsto_atTop_zero
        have hnorm_tend : Tendsto (fun n : ℕ ↦ ‖x n‖) atTop (𝓝 0) := by
          have hpow :
              Tendsto (fun y : ℝ ↦ y ^ (p.toReal)⁻¹) (𝓝 0) (𝓝 ((0 : ℝ) ^ (p.toReal)⁻¹)) :=
            (Real.continuous_rpow_const (by positivity : 0 ≤ (p.toReal)⁻¹)).continuousAt.tendsto
          have hcomp := hpow.comp htend
          simp only [Real.zero_rpow (inv_ne_zero hp0.ne')] at hcomp
          refine hcomp.congr fun n ↦ ?_
          change (‖x n‖ ^ p.toReal) ^ p.toReal⁻¹ = ‖x n‖
          rw [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hp0.ne', Real.rpow_one]
        have hshift_tend : Tendsto (fun t : ℕ ↦ ‖x (m + t)‖) atTop (𝓝 0) :=
          hnorm_tend.comp (tendsto_add_atTop_nat m |>.congr fun t ↦ add_comm t m)
        obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp hshift_tend) (‖S m‖) hpos
        have hlt := hT T le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
        linarith [(hpole T).2]
      intro n
      rcases lt_trichotomy n m with hlt | rfl | hgt
      · exact hbelow n hlt
      · exact hSm0
      · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hgt
        have hSt : S (m + (t + 1)) = (Nat.choose (m + (t + 1) + 1) (m + 1) : ℂ) * S m :=
          (hpole (t + 1)).1
        rw [show m + t + 1 = m + (t + 1) by omega, hSt, hSm0, mul_zero]
    · intro n
      have hc_ne : cesaroDualCoeff μ (n + 1) ≠ 0 := by
        rw [cesaroDualCoeff, div_ne_zero_iff]
        refine ⟨?_, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)⟩
        rw [Finset.prod_ne_zero_iff]
        intro j _ heq
        exact hnat ⟨j, (sub_eq_zero.mp heq).symm⟩
      exact (mul_eq_zero.mp (hdual n)).resolve_left hc_ne
  intro n
  rcases n with _ | n
  · simpa [S] using hS_zero 0
  · have hx_eq : x (n + 1) = S (n + 1) - S n := by
      dsimp [S]
      rw [Finset.sum_range_succ, add_sub_cancel_left]
    rw [hx_eq, hS_zero (n + 1), hS_zero n, sub_self]

/-- González theorem (interior Fredholm index $-1$): for every $\mu \in \mathrm{int}(\Gamma_q)$,
$\mu I - C_p$ is a Fredholm operator on $\ell^p(\mathbb{N}, \mathbb{C})$ with Fredholm index
$\mathrm{ind}(\mu I - C_p) = -1$. -/
theorem isFredholm_and_index_sub_cesaroOp_of_mem_interior {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hpt : p ≠ ⊤) {μ : ℂ} (hμ : μ ∈ interior (cesaroDisc (cesaroConjExp p))) :
    (μ • (1 : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p) -
        cesaroOp p hp hpt).IsFredholm ∧
      (μ • (1 : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p) -
        cesaroOp p hp hpt).index = -1 := by
  obtain ⟨_, hγ⟩ := (mem_interior_cesaroDisc_iff_inv_re (cesaroConjExp_pos hp hpt)).mp hμ
  let T : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p := μ • 1 - cesaroOp p hp hpt
  let φ : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] ℂ := cesaroDualPairing hp hpt μ hγ
  have hT_inj : Function.Injective T := injective_sub_cesaroOp_of_mem_interior hp hpt hμ
  have hker_T : LinearMap.ker T.toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot.mpr hT_inj
  have hrange_eq : LinearMap.range T.toLinearMap = LinearMap.ker φ.toLinearMap := by
    apply le_antisymm
    · rintro y ⟨x, rfl⟩
      rw [LinearMap.mem_ker]
      exact DFunLike.congr_fun (cesaroDualPairing_comp_sub_cesaroOp hp hpt hγ) x
    · intro y hy
      exact cesaroUpperKernel_right_inv hp hpt hγ y hy
  have hclosed : IsClosed (LinearMap.range T.toLinearMap : Set (lp (fun _ : ℕ ↦ ℂ) p)) := by
    rw [hrange_eq]
    exact φ.isClosed_ker
  have hfin_ker : FiniteDimensional ℂ (LinearMap.ker T.toLinearMap) := by
    rw [hker_T]
    infer_instance
  have hφ_ne : φ ≠ 0 := cesaroDualPairing_ne_zero hp hpt μ hγ
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : lp (fun _ : ℕ ↦ ℂ) p, φ y₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hφ_ne (ContinuousLinearMap.ext h)
  have hφ_surj : Function.Surjective φ.toLinearMap := by
    intro c
    refine ⟨(c / φ y₀) • y₀, ?_⟩
    simp [map_smul, smul_eq_mul, div_mul_cancel₀ _ hy₀]
  have hquot_equiv :
      (lp (fun _ : ℕ ↦ ℂ) p ⧸ LinearMap.range T.toLinearMap) ≃ₗ[ℂ] ℂ := by
    rw [hrange_eq]
    exact φ.toLinearMap.quotKerEquivOfSurjective hφ_surj
  have hcoker_fin : FiniteDimensional ℂ
      (lp (fun _ : ℕ ↦ ℂ) p ⧸ LinearMap.range T.toLinearMap) :=
    hquot_equiv.symm.finiteDimensional
  have hcoker_dim : Module.finrank ℂ
      (lp (fun _ : ℕ ↦ ℂ) p ⧸ LinearMap.range T.toLinearMap) = 1 := by
    rw [hquot_equiv.finrank_eq, Module.finrank_self]
  have hcoker_cofg : T.range.CoFG := hcoker_fin
  have hfred : T.IsFredholm := .of_finite_ker_coker T hfin_ker hcoker_cofg
  have hidx : T.index = -1 := by
    rw [ContinuousLinearMap.index_eq_finrank_sub]
    have h1 : Module.finrank ℂ (LinearMap.ker T.toLinearMap) = 0 := by
      rw [hker_T, finrank_bot]
    have h2 : Module.finrank ℂ (lp (fun _ : ℕ ↦ ℂ) p ⧸ LinearMap.range T.toLinearMap) = 1 :=
      hcoker_dim
    change (Module.finrank ℂ (LinearMap.ker T.toLinearMap) : ℤ) -
      (Module.finrank ℂ (lp (fun _ : ℕ ↦ ℂ) p ⧸ LinearMap.range T.toLinearMap) : ℤ) = -1
    rw [h1, h2]
    norm_num
  exact ⟨hfred, hidx⟩

/-! ### 3. Full Spectrum, Approximate-Point Spectrum, Semi-Fredholm, and Semi-Weyl Spectra -/

/-- Interior of $\Gamma_q$ is contained in the spectrum of $C_p$. -/
private lemma interior_cesaroDisc_subset_spectrum {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hpt : p ≠ ⊤) :
    interior (cesaroDisc (cesaroConjExp p)) ⊆ spectrum ℂ (cesaroOp p hp hpt) := by
  intro μ hμ hunit
  rw [resolventSet, Set.mem_ofPred_eq, Algebra.algebraMap_eq_smul_one] at hunit
  have hidx := (isFredholm_and_index_sub_cesaroOp_of_mem_interior hp hpt hμ).2
  have h0 : (μ • (1 : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p) -
      cesaroOp p hp hpt).index = 0 := hunit.isWeyl.index_eq_zero
  linarith

/-- Rhoades–Neumann theorem: $\sigma(C_p) = \Gamma_q$ for $1 < p < \infty$. -/
theorem spectrum_cesaroOp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ⊤) :
    spectrum ℂ (cesaroOp p hp hpt) = cesaroDisc (cesaroConjExp p) := by
  refine subset_antisymm (spectrum_cesaroOp_subset_cesaroDisc hp hpt) ?_
  have hcl : closure (interior (cesaroDisc (cesaroConjExp p))) = cesaroDisc (cesaroConjExp p) := by
    rw [cesaroDisc_eq_closedBall,
      interior_closedBall _ (div_pos (cesaroConjExp_pos hp hpt) two_pos).ne',
      closure_ball _ (div_pos (cesaroConjExp_pos hp hpt) two_pos).ne']
  rw [← hcl]
  exact (spectrum.isClosed (cesaroOp p hp hpt)).closure_subset_iff.mpr
    (interior_cesaroDisc_subset_spectrum hp hpt)

/-- Boundary approximate-point spectrum: $\sigma_a(C_p) = \partial \Gamma_q$. -/
theorem approximatePointSpectrum_cesaroOp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ⊤) :
    (cesaroOp p hp hpt).approximatePointSpectrum = frontier (cesaroDisc (cesaroConjExp p)) := by
  apply subset_antisymm
  · intro μ hμ
    have hspec : μ ∈ cesaroDisc (cesaroConjExp p) := by
      rw [← spectrum_cesaroOp hp hpt]
      exact ContinuousLinearMap.approximatePointSpectrum_subset_spectrum _ hμ
    have hnot_int : μ ∉ interior (cesaroDisc (cesaroConjExp p)) := by
      intro hint
      obtain ⟨hfred, _⟩ := isFredholm_and_index_sub_cesaroOp_of_mem_interior hp hpt hint
      have hinj := injective_sub_cesaroOp_of_mem_interior hp hpt hint
      let S : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p := cesaroOp p hp hpt - μ • 1
      have hS_inj : Function.Injective S := by
        intro a b hab
        apply hinj
        have h1 : (μ • (1 : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p) -
            cesaroOp p hp hpt) a = -S a := by
          simp [S, sub_apply, smul_apply]
        have h2 : (μ • (1 : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p) -
            cesaroOp p hp hpt) b = -S b := by
          simp [S, sub_apply, smul_apply]
        rw [h1, h2, hab]
      have hS_fred : S.IsFredholm := by
        rw [show S = -(μ • 1 - cesaroOp p hp hpt) by dsimp [S]; abel]
        exact hfred.neg
      obtain ⟨K, hK⟩ := S.antilipschitz_of_injective_of_isClosed_range hS_inj hS_fred.isClosed_range
      have hK_pos : 0 < (K + 1 : ℝ) := by positivity
      have hc_pos : 0 < (K + 1 : ℝ)⁻¹ := inv_pos.mpr hK_pos
      have hbound : ∀ x : lp (fun _ : ℕ ↦ ℂ) p, (K + 1 : ℝ)⁻¹ * ‖x‖ ≤ ‖S x‖ := fun x ↦ by
        have hx := hK.le_mul_norm (map_zero S) x
        have hx' : ‖x‖ ≤ (K + 1 : ℝ) * ‖S x‖ := by
          have : 0 ≤ ‖S x‖ := norm_nonneg _
          nlinarith [show (K : ℝ) ≤ (K + 1 : ℝ) by linarith]
        exact (inv_mul_le_iff₀ hK_pos).mpr hx'
      have hnot_ap : μ ∉ (cesaroOp p hp hpt).approximatePointSpectrum :=
        ((cesaroOp p hp hpt).notMem_approximatePointSpectrum_iff μ).mpr
          ⟨(K + 1 : ℝ)⁻¹, hc_pos, hbound⟩
      exact hnot_ap hμ
    rw [frontier_eq_closure_inter_closure, (isClosed_cesaroDisc (cesaroConjExp p)).closure_eq]
    refine ⟨hspec, ?_⟩
    rw [closure_compl, mem_compl_iff]
    exact hnot_int
  · rw [← spectrum_cesaroOp hp hpt]
    exact ContinuousLinearMap.frontier_spectrum_subset_approximatePointSpectrum _

/-- Upper semi-Fredholm spectrum of $C_p$: $\sigma_{\mathrm{uf}}(C_p) = \partial \Gamma_q$. -/
theorem upperSemiFredholmSpectrum_cesaroOp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hpt : p ≠ ⊤) :
    upperSemiFredholmSpectrum ℂ (cesaroOp p hp hpt) =
      frontier (cesaroDisc (cesaroConjExp p)) := by
  have huf_sub_ap :
      upperSemiFredholmSpectrum ℂ (cesaroOp p hp hpt) ⊆
        (cesaroOp p hp hpt).approximatePointSpectrum := by
    intro μ hμ
    by_contra hnot
    obtain ⟨c, hc, hbound⟩ := ((cesaroOp p hp hpt).notMem_approximatePointSpectrum_iff μ).mp hnot
    let S : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p := cesaroOp p hp hpt - μ • 1
    have hinj : Function.Injective S := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have h0 := hbound x
      change c * ‖x‖ ≤ ‖S x‖ at h0
      rw [hx, norm_zero] at h0
      have hnx : ‖x‖ ≤ 0 := nonpos_of_mul_nonpos_right h0 hc
      exact norm_eq_zero.mp (le_antisymm hnx (norm_nonneg x))
    have hanti : AntilipschitzWith (Real.toNNReal c⁻¹) S :=
      AntilipschitzWith.of_le_mul_dist fun x y ↦ by
        rw [dist_eq_norm, dist_eq_norm, ← map_sub]
        have h1 := hbound (x - y)
        change c * ‖x - y‖ ≤ ‖S (x - y)‖ at h1
        rw [Real.coe_toNNReal c⁻¹ (by positivity), inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
        exact h1
    have hclosed : IsClosed (S.range : Set (lp (fun _ : ℕ ↦ ℂ) p)) := by
      have hcl := hanti.isClosed_range S.uniformContinuous
      simpa [LinearMap.coe_range, coe_coe] using hcl
    have hker : FiniteDimensional ℂ S.ker := by
      rw [LinearMap.ker_eq_bot.mpr hinj]
      infer_instance
    exact hμ ((ContinuousLinearMap.isUpperSemiFredholm_iff_isClosed_range_and_finite_ker S).mpr
      ⟨hclosed, hker⟩)
  apply subset_antisymm (huf_sub_ap.trans (approximatePointSpectrum_cesaroOp hp hpt).le)
  intro μ hμ
  by_contra hnot
  rw [ContinuousLinearMap.mem_upperSemiFredholmSpectrum_iff, not_not] at hnot
  obtain ⟨ε, hε, hball⟩ := hnot.exists_pos_norm_sub_lt
  have hmem_cl : μ ∈ closure (cesaroDisc (cesaroConjExp p))ᶜ := by
    rw [frontier_eq_closure_inter_closure] at hμ
    exact hμ.2
  have hmem_int_cl : μ ∈ closure (interior (cesaroDisc (cesaroConjExp p))) := by
    have hcl :
        closure (interior (cesaroDisc (cesaroConjExp p))) = cesaroDisc (cesaroConjExp p) := by
      rw [cesaroDisc_eq_closedBall,
        interior_closedBall _ (div_pos (cesaroConjExp_pos hp hpt) two_pos).ne',
        closure_ball _ (div_pos (cesaroConjExp_pos hp hpt) two_pos).ne']
    rw [hcl]
    exact (isClosed_cesaroDisc (cesaroConjExp p)).frontier_subset hμ
  obtain ⟨z₁, hz₁_out, hz₁_dist⟩ := Metric.mem_closure_iff.mp hmem_cl ε hε
  obtain ⟨z₂, hz₂_in, hz₂_dist⟩ := Metric.mem_closure_iff.mp hmem_int_cl ε hε
  have hnorm₁ : ‖(cesaroOp p hp hpt - z₁ • 1) - (cesaroOp p hp hpt - μ • 1)‖ < ε := by
    rw [show (cesaroOp p hp hpt - z₁ • 1) - (cesaroOp p hp hpt - μ • 1) =
        (μ - z₁) • (1 : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p) by
      rw [sub_smul]; abel]
    rw [norm_smul]
    calc
      ‖μ - z₁‖ * ‖(1 : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p)‖
        ≤ ‖μ - z₁‖ * 1 := by
          gcongr
          exact ContinuousLinearMap.norm_id_le
      _ < ε := by simpa [dist_eq_norm, mul_one] using hz₁_dist
  have hnorm₂ : ‖(cesaroOp p hp hpt - z₂ • 1) - (cesaroOp p hp hpt - μ • 1)‖ < ε := by
    rw [show (cesaroOp p hp hpt - z₂ • 1) - (cesaroOp p hp hpt - μ • 1) =
        (μ - z₂) • (1 : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p) by
      rw [sub_smul]; abel]
    rw [norm_smul]
    calc
      ‖μ - z₂‖ * ‖(1 : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p)‖
        ≤ ‖μ - z₂‖ * 1 := by
          gcongr
          exact ContinuousLinearMap.norm_id_le
      _ < ε := by simpa [dist_eq_norm, mul_one] using hz₂_dist
  have hidx₁ := (hball _ hnorm₁).2.2
  have hidx₂ := (hball _ hnorm₂).2.2
  have hunit₁ : IsUnit (cesaroOp p hp hpt - z₁ • 1) := by
    have hu := isUnit_sub_cesaroOp_of_notMem hp hpt hz₁_out
    rw [show cesaroOp p hp hpt - z₁ • 1 = -(z₁ • 1 - cesaroOp p hp hpt) by abel]
    exact hu.neg
  have hweyl₁ : (cesaroOp p hp hpt - z₁ • 1).IsWeyl := hunit₁.isWeyl
  have hext₁ : (cesaroOp p hp hpt - z₁ • 1).extendedIndex = ((0 : ℤ) : ℝ) := by
    rw [ContinuousLinearMap.extendedIndex_of_isFredholm hweyl₁.isFredholm, hweyl₁.index_eq_zero]
  obtain ⟨hfred₂_neg, hidx₂_neg⟩ := isFredholm_and_index_sub_cesaroOp_of_mem_interior hp hpt hz₂_in
  have hfred₂ : (cesaroOp p hp hpt - z₂ • 1).IsFredholm := by
    rw [show cesaroOp p hp hpt - z₂ • 1 = -(z₂ • 1 - cesaroOp p hp hpt) by abel]
    exact hfred₂_neg.neg
  have hidx₂_val : (cesaroOp p hp hpt - z₂ • 1).index = -1 := by
    rw [show cesaroOp p hp hpt - z₂ • 1 = -(z₂ • 1 - cesaroOp p hp hpt) by abel,
      ContinuousLinearMap.index_neg, hidx₂_neg]
  have hext₂ : (cesaroOp p hp hpt - z₂ • 1).extendedIndex = (((-1 : ℤ) : ℝ) : EReal) := by
    rw [ContinuousLinearMap.extendedIndex_of_isFredholm hfred₂, hidx₂_val]
  have heq_ext : (cesaroOp p hp hpt - z₁ • 1).extendedIndex =
      (cesaroOp p hp hpt - z₂ • 1).extendedIndex := hidx₁.trans hidx₂.symm
  rw [hext₁, hext₂] at heq_ext
  have h01 : ((0 : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := EReal.coe_eq_coe_iff.mp heq_ext
  norm_num at h01

/-- Upper semi-Weyl spectrum of $C_p$: $\sigma_{\mathrm{uw}}(C_p) = \partial \Gamma_q$. -/
theorem upperSemiWeylSpectrum_cesaroOp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ⊤) :
    upperSemiWeylSpectrum ℂ (cesaroOp p hp hpt) =
      frontier (cesaroDisc (cesaroConjExp p)) := by
  apply subset_antisymm
  · intro μ hμ
    have hspec : μ ∈ cesaroDisc (cesaroConjExp p) := by
      by_contra hnot
      have hu := isUnit_sub_cesaroOp_of_notMem hp hpt hnot
      have hu' : IsUnit (cesaroOp p hp hpt - μ • 1) := by
        rw [show cesaroOp p hp hpt - μ • 1 = -(μ • 1 - cesaroOp p hp hpt) by abel]
        exact hu.neg
      exact hμ hu'.isWeyl.isUpperSemiWeyl
    have hnot_int : μ ∉ interior (cesaroDisc (cesaroConjExp p)) := by
      intro hint
      obtain ⟨hfred_neg, hidx_neg⟩ := isFredholm_and_index_sub_cesaroOp_of_mem_interior hp hpt hint
      have hfred : (cesaroOp p hp hpt - μ • 1).IsFredholm := by
        rw [show cesaroOp p hp hpt - μ • 1 = -(μ • 1 - cesaroOp p hp hpt) by abel]
        exact hfred_neg.neg
      have hidx : (cesaroOp p hp hpt - μ • 1).index = -1 := by
        rw [show cesaroOp p hp hpt - μ • 1 = -(μ • 1 - cesaroOp p hp hpt) by abel,
          ContinuousLinearMap.index_neg, hidx_neg]
      have huw : (cesaroOp p hp hpt - μ • 1).IsUpperSemiWeyl := by
        refine ⟨hfred.isUpperSemiFredholm, ?_⟩
        rw [ContinuousLinearMap.extendedIndex_of_isFredholm hfred, hidx]
        norm_num
      exact hμ huw
    rw [frontier_eq_closure_inter_closure, (isClosed_cesaroDisc (cesaroConjExp p)).closure_eq]
    refine ⟨hspec, ?_⟩
    rw [closure_compl, mem_compl_iff]
    exact hnot_int
  · rw [← upperSemiFredholmSpectrum_cesaroOp hp hpt]
    exact ContinuousLinearMap.upperSemiFredholmSpectrum_subset_upperSemiWeylSpectrum _

/-- Essential spectrum of $C_p$: $\sigma_e(C_p) = \partial \Gamma_q$. -/
theorem essentialSpectrum_cesaroOp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ⊤) :
    essentialSpectrum ℂ (cesaroOp p hp hpt) = frontier (cesaroDisc (cesaroConjExp p)) := by
  apply subset_antisymm
  · intro μ hμ
    have hspec : μ ∈ cesaroDisc (cesaroConjExp p) := by
      rw [← spectrum_cesaroOp hp hpt]
      exact ContinuousLinearMap.essentialSpectrum_subset_spectrum (cesaroOp p hp hpt) hμ
    have hnot_int : μ ∉ interior (cesaroDisc (cesaroConjExp p)) := by
      intro hint
      obtain ⟨hfred_neg, _⟩ := isFredholm_and_index_sub_cesaroOp_of_mem_interior hp hpt hint
      have hfred : (cesaroOp p hp hpt - μ • 1).IsFredholm := by
        rw [show cesaroOp p hp hpt - μ • 1 = -(μ • 1 - cesaroOp p hp hpt) by abel]
        exact hfred_neg.neg
      rw [ContinuousLinearMap.mem_essentialSpectrum_iff] at hμ
      exact hμ hfred
    rw [frontier_eq_closure_inter_closure, (isClosed_cesaroDisc (cesaroConjExp p)).closure_eq]
    refine ⟨hspec, ?_⟩
    rw [closure_compl, mem_compl_iff]
    exact hnot_int
  · rw [← upperSemiFredholmSpectrum_cesaroOp hp hpt]
    intro μ hμ
    rw [ContinuousLinearMap.mem_essentialSpectrum_iff]
    intro hfred
    exact hμ hfred.isUpperSemiFredholm

/-- Weyl spectrum of $C_p$: $\sigma_w(C_p) = \Gamma_q$. -/
theorem weylSpectrum_cesaroOp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ⊤) :
    weylSpectrum ℂ (cesaroOp p hp hpt) = cesaroDisc (cesaroConjExp p) := by
  apply subset_antisymm
  · rw [← spectrum_cesaroOp hp hpt]
    exact ContinuousLinearMap.weylSpectrum_subset_spectrum (cesaroOp p hp hpt)
  · have hcl :
        closure (interior (cesaroDisc (cesaroConjExp p))) = cesaroDisc (cesaroConjExp p) := by
      rw [cesaroDisc_eq_closedBall,
        interior_closedBall _ (div_pos (cesaroConjExp_pos hp hpt) two_pos).ne',
        closure_ball _ (div_pos (cesaroConjExp_pos hp hpt) two_pos).ne']
    rw [← hcl]
    refine (ContinuousLinearMap.isClosed_weylSpectrum
      (cesaroOp p hp hpt)).closure_subset_iff.mpr ?_
    intro μ hμ
    rw [ContinuousLinearMap.mem_weylSpectrum_iff]
    intro hweyl
    obtain ⟨_, hidx_neg⟩ := isFredholm_and_index_sub_cesaroOp_of_mem_interior hp hpt hμ
    have hidx : (cesaroOp p hp hpt - μ • 1).index = -1 := by
      rw [show cesaroOp p hp hpt - μ • 1 = -(μ • 1 - cesaroOp p hp hpt) by abel,
        ContinuousLinearMap.index_neg, hidx_neg]
    have h0 := hweyl.index_eq_zero
    omega

end Papers.arxiv_2402_10170

end
