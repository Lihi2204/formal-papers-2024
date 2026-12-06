module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William D. Banks, "Shifting the ordinates
   of zeros of the Riemann zeta function", arXiv:2405.11084, https://arxiv.org/abs/2405.11084,
   DOI: https://doi.org/10.1515/forum-2024-0095. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Chebyshev
import Papers.arxiv_2405_11084.ChiFactorAsymptotics
import Papers.arxiv_2405_11084.ConditionalZetaBounds
import Papers.arxiv_2405_11084.SelbergExplicitIdentity
import Papers.arxiv_2405_11084.SelbergMellinKernel
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Conditional Littlewood Bound for the Riemann Zeta Function

This module formalizes Littlewood's conditional upper bound on the Riemann zeta function under the
Riemann Hypothesis (`arXiv:2405.11084v2`, Lemma 2.6, `\eqref{eq:lambdabd}`) and
its shifted-strip corollary on $\mathscr{R}_{\mathbf{T}}$ (`\eqref{eq:bigbound2}`):

1. **Conditional Littlewood bound (`exists_norm_riemannZeta_le_exp_div_log_log`)**:
   under `RiemannHypothesis`, there is an absolute constant $\lambda > 0$ such that
   $\lvert \zeta(\sigma + i t) \rvert \le \exp(\lambda \log\lvert t\rvert / \log\log\lvert t\rvert)$
   uniformly for $\lvert t\rvert \ge 10$ and $\sigma \ge \frac{1}{2} - 2 / \log\log\lvert t\rvert$.
2. **Shifted strip bound (`norm_riemannZeta_shift_le_rpow`)**:
   under `RiemannHypothesis`, for any fixed $y \in \mathbb{R}$, $\lvert \zeta(s \pm i y) \rvert \le
   \mathscr{L}^{\lambda}$ on $\mathscr{R}_{\mathbf{T}} = \{s : \mathrm{Re}\, s \ge b,\,
   \frac{1}{100}\mathbf{T} \le \lvert \mathrm{Im}\, s\rvert \le 100\mathbf{T}\}$ for all
   sufficiently large $\mathbf{T}$.

## Main declarations

- `Papers.arxiv_2405_11084.exists_norm_riemannZeta_le_exp_div_log_log`
- `Papers.arxiv_2405_11084.norm_riemannZeta_shift_le_rpow`

## Source correspondence

- `shiftzeta_v2.tex` (`arXiv:2405.11084v2`):
  - `\label{lem:MV2}`, `\eqref{eq:lambdabd}`: `exists_norm_riemannZeta_le_exp_div_log_log`.
  - `\eqref{eq:bigbound2}`: `norm_riemannZeta_shift_le_rpow`.

## Formalization Notes

None.
-/

@[expose] public section

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology ArithmeticFunction

namespace Papers.arxiv_2405_11084

/-! ### Conditional Littlewood bound on `Re s ≥ 1 / 2` and shifted strips -/

/-- Dyadic-block bound for `∑ n ∈ Finset.Icc 1 N, Λ n * n ^ (-1 / 2 : ℝ)`. -/
private lemma sum_vonMangoldt_rpow_half_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, Λ n * (n : ℝ) ^ (-1 / 2 : ℝ) ≤
      16 * (Real.log 4 + 4) * (N : ℝ) ^ (1 / 2 : ℝ) := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
  set K : ℕ := Nat.log 2 N
  have hpart : Finset.Icc 1 N = (Finset.range (K + 1)).biUnion
      (fun j ↦ (Finset.Icc 1 N).filter (fun n ↦ 2 ^ j ≤ n ∧ n < 2 ^ (j + 1))) := by
    ext n
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨hn1, hnN⟩ ↦ ⟨Nat.log 2 n, Nat.lt_succ_of_le (Nat.log_mono_right hnN),
      ⟨hn1, hnN⟩, Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) n⟩,
      fun ⟨_, _, hn, _⟩ ↦ hn⟩
  have hblock : ∀ j ∈ Finset.range (K + 1),
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ 2 ^ j ≤ n ∧ n < 2 ^ (j + 1)),
        Λ n * (n : ℝ) ^ (-1 / 2 : ℝ) ≤
      2 * (Real.log 4 + 4) * (2 : ℝ) ^ ((j : ℝ) / 2) := by
    intro j _
    set Bj := (Finset.Icc 1 N).filter (fun n ↦ 2 ^ j ≤ n ∧ n < 2 ^ (j + 1))
    have hsub : Bj ⊆ Finset.Icc 1 (2 ^ (j + 1)) := by
      intro n hn
      obtain ⟨hnI, _, hlt⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hnI).1, hlt.le⟩
    have hpsi : ∑ n ∈ Finset.Icc 1 (2 ^ (j + 1)), Λ n ≤
        (Real.log 4 + 4) * ((2 ^ (j + 1) : ℕ) : ℝ) := by
      have h1 : Chebyshev.psi ((2 ^ (j + 1) : ℕ) : ℝ) =
          ∑ n ∈ Finset.Icc 1 (2 ^ (j + 1)), Λ n := by
        rw [Chebyshev.psi_eq_sum_Icc]
        have hfl : ⌊((2 ^ (j + 1) : ℕ) : ℝ)⌋₊ = 2 ^ (j + 1) := Nat.floor_natCast _
        rw [hfl]
        symm
        refine Finset.sum_subset (Finset.Icc_subset_Icc_left (Nat.zero_le 1)) fun x hx0 hx ↦ ?_
        rw [Finset.mem_Icc] at hx0 hx
        have hx_eq : x = 0 := by omega
        subst hx_eq; simp
      rw [← h1]; exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg _)
    calc ∑ n ∈ Bj, Λ n * (n : ℝ) ^ (-1 / 2 : ℝ)
        ≤ ∑ n ∈ Bj, Λ n * ((2 : ℝ) ^ j) ^ (-1 / 2 : ℝ) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          obtain ⟨_, hge, _⟩ := Finset.mem_filter.mp hn
          have h2j : (2 : ℝ) ^ j ≤ (n : ℝ) := by exact_mod_cast hge
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by positivity) h2j (by norm_num))
            ArithmeticFunction.vonMangoldt_nonneg
      _ = (∑ n ∈ Bj, Λ n) * ((2 : ℝ) ^ j) ^ (-1 / 2 : ℝ) := (Finset.sum_mul _ _ _).symm
      _ ≤ ((Real.log 4 + 4) * ((2 ^ (j + 1) : ℕ) : ℝ)) * ((2 : ℝ) ^ j) ^ (-1 / 2 : ℝ) := by
          gcongr
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)).trans hpsi
      _ = 2 * (Real.log 4 + 4) * (2 : ℝ) ^ ((j : ℝ) / 2) := by
          push_cast
          have h1 : ((2 : ℝ) ^ j) ^ (-1 / 2 : ℝ) = (2 : ℝ) ^ (-(j : ℝ) / 2) := by
            rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num)]; congr 1; ring
          have h2 : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ (j : ℝ) := by
            rw [pow_succ', ← Real.rpow_natCast (2 : ℝ) j]
          rw [h1, h2]
          calc (Real.log 4 + 4) * (2 * (2 : ℝ) ^ (j : ℝ)) * (2 : ℝ) ^ (-(j : ℝ) / 2)
              = 2 * (Real.log 4 + 4) * ((2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (-(j : ℝ) / 2)) := by ring
            _ = 2 * (Real.log 4 + 4) * (2 : ℝ) ^ ((j : ℝ) / 2) := by
                rw [← Real.rpow_add (by norm_num)]; congr 2; ring
  have hstep : ∀ j : ℕ, (2 : ℝ) ^ ((j : ℝ) / 2) ≤
      4 * ((2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / 2) - (2 : ℝ) ^ ((j : ℝ) / 2)) := by
    intro j
    have h2h : (5 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) := by
      have : ((5 / 4 : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
        norm_num
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (1 / 2 : ℝ)]
    have hsplit : (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / 2) =
        (2 : ℝ) ^ ((j : ℝ) / 2) * (2 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
    rw [hsplit]
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((j : ℝ) / 2)]
  have htel : ∑ j ∈ Finset.range (K + 1), (2 : ℝ) ^ ((j : ℝ) / 2) ≤
      8 * (N : ℝ) ^ (1 / 2 : ℝ) := by
    calc ∑ j ∈ Finset.range (K + 1), (2 : ℝ) ^ ((j : ℝ) / 2)
        ≤ ∑ j ∈ Finset.range (K + 1),
            4 * ((2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / 2) - (2 : ℝ) ^ ((j : ℝ) / 2)) :=
          Finset.sum_le_sum fun j _ ↦ hstep j
      _ = 4 * ((2 : ℝ) ^ (((K + 1 : ℕ) : ℝ) / 2) - (2 : ℝ) ^ ((0 : ℝ) / 2)) := by
          rw [← Finset.mul_sum, Finset.sum_range_sub (fun j ↦ (2 : ℝ) ^ ((j : ℝ) / 2))]; simp
      _ ≤ 4 * (2 : ℝ) ^ (((K + 1 : ℕ) : ℝ) / 2) := by
          have : 0 ≤ (2 : ℝ) ^ ((0 : ℝ) / 2) := by positivity
          linarith
      _ = 4 * (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ ((K : ℝ) / 2) := by
          have : (2 : ℝ) ^ (((K + 1 : ℕ) : ℝ) / 2) =
              (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ ((K : ℝ) / 2) := by
            rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
          rw [this]; ring
      _ ≤ 8 * (N : ℝ) ^ (1 / 2 : ℝ) := by
          have h2h : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 :=
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans
              (by norm_num)
          have h2K : (2 : ℝ) ^ ((K : ℝ) / 2) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
            have hle : ((2 : ℝ) ^ (K : ℝ)) ≤ (N : ℝ) := by
              rw [Real.rpow_natCast]; exact_mod_cast Nat.pow_log_le_self 2 hN0
            calc (2 : ℝ) ^ ((K : ℝ) / 2) = ((2 : ℝ) ^ (K : ℝ)) ^ (1 / 2 : ℝ) := by
                  rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
              _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hle (by norm_num)
          nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (1 / 2 : ℝ),
            Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((K : ℝ) / 2)]
  calc ∑ n ∈ Finset.Icc 1 N, Λ n * (n : ℝ) ^ (-1 / 2 : ℝ)
      = ∑ j ∈ Finset.range (K + 1),
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ 2 ^ j ≤ n ∧ n < 2 ^ (j + 1)),
            Λ n * (n : ℝ) ^ (-1 / 2 : ℝ) := by
        conv_lhs => rw [hpart]
        rw [Finset.sum_biUnion]
        intro i _ j _ hij
        refine Finset.disjoint_filter.mpr fun n _ hi hj ↦ ?_
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hlt
          omega
        · have : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hgt
          omega
    _ ≤ ∑ j ∈ Finset.range (K + 1), 2 * (Real.log 4 + 4) * (2 : ℝ) ^ ((j : ℝ) / 2) :=
        Finset.sum_le_sum hblock
    _ = 2 * (Real.log 4 + 4) * ∑ j ∈ Finset.range (K + 1), (2 : ℝ) ^ ((j : ℝ) / 2) := by
        rw [Finset.mul_sum]
    _ ≤ 16 * (Real.log 4 + 4) * (N : ℝ) ^ (1 / 2 : ℝ) := by
        have hpos_c : 0 ≤ Real.log 4 + 4 := by positivity
        nlinarith

/-- Prime-reciprocal sum bound `∑ n ∈ Finset.Icc 2 N, Λ n * n ^ (-1 / 2) / log n`. -/
private lemma sum_vonMangoldt_rpow_half_div_log_le {N : ℕ} (hN : 2 ≤ N) :
    ∑ n ∈ Finset.Icc 2 N, Λ n * (n : ℝ) ^ (-1 / 2 : ℝ) / Real.log (n : ℝ) ≤
      (64 * (Real.log 4 + 4) / Real.log 2 + 32 * (Real.log 4 + 4)) *
        (N : ℝ) ^ (1 / 2 : ℝ) / Real.log (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  set M : ℕ := Nat.sqrt N
  have hM_le : M ≤ N := Nat.sqrt_le_self N
  have hsplit : Finset.Icc 2 N = Finset.Icc 2 M ∪ Finset.Ioc M N := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    have hsqrt_pos : 1 ≤ M := Nat.sqrt_pos.mpr (by omega)
    omega
  have hdisj : Disjoint (Finset.Icc 2 M) (Finset.Ioc M N) :=
    Finset.disjoint_left.mpr fun n h1 h2 ↦ by
      linarith [(Finset.mem_Icc.mp h1).2, (Finset.mem_Ioc.mp h2).1]
  rw [hsplit, Finset.sum_union hdisj]
  have hlo : ∑ n ∈ Finset.Icc 2 M, Λ n * (n : ℝ) ^ (-1 / 2 : ℝ) / Real.log (n : ℝ) ≤
      (64 * (Real.log 4 + 4) / Real.log 2) * (N : ℝ) ^ (1 / 2 : ℝ) / Real.log (N : ℝ) := by
    have h1 : ∑ n ∈ Finset.Icc 2 M, Λ n * (n : ℝ) ^ (-1 / 2 : ℝ) / Real.log (n : ℝ) ≤
        (∑ n ∈ Finset.Icc 1 M, Λ n * (n : ℝ) ^ (-1 / 2 : ℝ)) / Real.log 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by norm_num))
        (fun _ _ _ ↦ by positivity) |>.trans' (Finset.sum_le_sum fun n hn ↦ ?_)
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      exact div_le_div_of_nonneg_left (by positivity) (Real.log_pos (by norm_num))
        (Real.log_le_log (by norm_num) hn2)
    have hM_rpow : (M : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      have hM2 : (M : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
        have hsq : (M : ℝ) ^ 2 ≤ ((N : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hN_pos.le]
          norm_num; dsimp [M]; rw [sq]; exact_mod_cast Nat.sqrt_le N
        nlinarith [Real.rpow_nonneg hN_pos.le (1 / 2 : ℝ)]
      calc (M : ℝ) ^ (1 / 2 : ℝ) ≤ ((N : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg M) hM2 (by norm_num)
        _ = (N : ℝ) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_mul hN_pos.le]; norm_num
    have hlog_4 : (N : ℝ) ^ (1 / 4 : ℝ) * Real.log (N : ℝ) ≤ 4 * (N : ℝ) ^ (1 / 2 : ℝ) := by
      have h4 : Real.log (N : ℝ) = 4 * Real.log ((N : ℝ) ^ (1 / 4 : ℝ)) := by
        rw [Real.log_rpow hN_pos]; ring
      have hle : Real.log ((N : ℝ) ^ (1 / 4 : ℝ)) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hN_pos (1 / 4 : ℝ))]
      have hsq : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hN_pos]; congr 1; norm_num
      calc (N : ℝ) ^ (1 / 4 : ℝ) * Real.log (N : ℝ)
          = 4 * ((N : ℝ) ^ (1 / 4 : ℝ) * Real.log ((N : ℝ) ^ (1 / 4 : ℝ))) := by rw [h4]; ring
        _ ≤ 4 * ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) := by
            gcongr
        _ = 4 * (N : ℝ) ^ (1 / 2 : ℝ) := by rw [hsq]
    have h2 : (∑ n ∈ Finset.Icc 1 M, Λ n * (n : ℝ) ^ (-1 / 2 : ℝ)) / Real.log 2 ≤
        (16 * (Real.log 4 + 4) * (N : ℝ) ^ (1 / 4 : ℝ)) / Real.log 2 := by
      have hM_bd : ∑ n ∈ Finset.Icc 1 M, Λ n * (n : ℝ) ^ (-1 / 2 : ℝ) ≤
          16 * (Real.log 4 + 4) * (N : ℝ) ^ (1 / 4 : ℝ) :=
        (sum_vonMangoldt_rpow_half_le M).trans
          (mul_le_mul_of_nonneg_left hM_rpow (by positivity))
      exact div_le_div_of_nonneg_right hM_bd (Real.log_pos (by norm_num)).le
    refine h1.trans (h2.trans ?_)
    rw [div_le_div_iff₀ (Real.log_pos (by norm_num)) hlogN]
    calc 16 * (Real.log 4 + 4) * (N : ℝ) ^ (1 / 4 : ℝ) * Real.log (N : ℝ)
        = 16 * (Real.log 4 + 4) * ((N : ℝ) ^ (1 / 4 : ℝ) * Real.log (N : ℝ)) := by ring
      _ ≤ 16 * (Real.log 4 + 4) * (4 * (N : ℝ) ^ (1 / 2 : ℝ)) := by gcongr
      _ = 64 * (Real.log 4 + 4) / Real.log 2 * (N : ℝ) ^ (1 / 2 : ℝ) * Real.log 2 := by
          field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']; norm_num
  have hhi : ∑ n ∈ Finset.Ioc M N, Λ n * (n : ℝ) ^ (-1 / 2 : ℝ) / Real.log (n : ℝ) ≤
      (32 * (Real.log 4 + 4)) * (N : ℝ) ^ (1 / 2 : ℝ) / Real.log (N : ℝ) := by
    have hsub : Finset.Ioc M N ⊆ Finset.Icc 1 N := by
      intro n hn; obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
    calc ∑ n ∈ Finset.Ioc M N, Λ n * (n : ℝ) ^ (-1 / 2 : ℝ) / Real.log (n : ℝ)
        ≤ ∑ n ∈ Finset.Ioc M N, (Λ n * (n : ℝ) ^ (-1 / 2 : ℝ)) / ((1 / 2) * Real.log (N : ℝ)) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hgt : N < (M + 1) ^ 2 := by dsimp [M]; rw [sq]; exact Nat.lt_succ_sqrt N
          have hn_ge : M + 1 ≤ n := (Finset.mem_Ioc.mp hn).1
          have hnr : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) := by
            have hsq : ((N : ℝ) ^ (1 / 2 : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 := by
              rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hN_pos.le]
              norm_num; exact_mod_cast hgt.le.trans (Nat.pow_le_pow_left hn_ge 2)
            nlinarith [Real.rpow_nonneg hN_pos.le (1 / 2 : ℝ)]
          have hlog_ge : (1 / 2) * Real.log (N : ℝ) ≤ Real.log (n : ℝ) := by
            calc (1 / 2) * Real.log (N : ℝ) = Real.log ((N : ℝ) ^ (1 / 2 : ℝ)) := by
                  rw [Real.log_rpow hN_pos]
              _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.rpow_pos_of_pos hN_pos _) hnr
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_ge
      _ = (∑ n ∈ Finset.Ioc M N, Λ n * (n : ℝ) ^ (-1 / 2 : ℝ)) / ((1 / 2) * Real.log (N : ℝ)) :=
          (Finset.sum_div _ _ _).symm
      _ ≤ (16 * (Real.log 4 + 4) * (N : ℝ) ^ (1 / 2 : ℝ)) / ((1 / 2) * Real.log (N : ℝ)) := by
          gcongr
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)).trans
            (sum_vonMangoldt_rpow_half_le N)
      _ = (32 * (Real.log 4 + 4)) * (N : ℝ) ^ (1 / 2 : ℝ) / Real.log (N : ℝ) := by ring
  exact (add_le_add hlo hhi).trans_eq (by ring)

/-- Derivative of `u ↦ Real.log ‖riemannZeta (u + t * I)‖` along horizontal segments in
`Re s > 1 / 2`. -/
private lemma hasDerivAt_log_norm_riemannZeta {u t : ℝ}
    (hζs : riemannZeta ((u : ℂ) + (t : ℂ) * I) ≠ 0) (ht : 10 ≤ |t|) :
    HasDerivAt (fun x : ℝ ↦ Real.log ‖riemannZeta ((x : ℂ) + (t : ℂ) * I)‖)
      (logDeriv riemannZeta ((u : ℂ) + (t : ℂ) * I)).re u := by
  set s : ℂ := (u : ℂ) + (t : ℂ) * I
  have hs1 : s ≠ 1 := fun h ↦ by
    have ht0 : t = 0 := by simpa [s] using congrArg Complex.im h
    rw [ht0, abs_zero] at ht; linarith
  have hg : HasDerivAt (fun x : ℝ ↦ riemannZeta ((x : ℂ) + (t : ℂ) * I))
      (deriv riemannZeta s) u := by
    have hline : HasDerivAt (fun x : ℝ ↦ (x : ℂ) + (t : ℂ) * I) 1 u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).add_const ((t : ℂ) * I)
    simpa [Function.comp_def] using (differentiableAt_riemannZeta hs1).hasDerivAt.comp u hline
  have hre : HasDerivAt (fun x : ℝ ↦ (riemannZeta ((x : ℂ) + (t : ℂ) * I)).re)
      (deriv riemannZeta s).re u := Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hg
  have him : HasDerivAt (fun x : ℝ ↦ (riemannZeta ((x : ℂ) + (t : ℂ) * I)).im)
      (deriv riemannZeta s).im u := Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hg
  have hnsq : HasDerivAt (fun x : ℝ ↦ Complex.normSq (riemannZeta ((x : ℂ) + (t : ℂ) * I)))
      (2 * ((riemannZeta s).re * (deriv riemannZeta s).re +
        (riemannZeta s).im * (deriv riemannZeta s).im)) u := by
    have hsum : HasDerivAt (fun x : ℝ ↦ (riemannZeta ((x : ℂ) + (t : ℂ) * I)).re ^ 2 +
        (riemannZeta ((x : ℂ) + (t : ℂ) * I)).im ^ 2)
        (↑(2 : ℕ) * (riemannZeta ((u : ℂ) + (t : ℂ) * I)).re ^ (2 - 1) * (deriv riemannZeta s).re +
          ↑(2 : ℕ) * (riemannZeta ((u : ℂ) + (t : ℂ) * I)).im ^ (2 - 1) *
            (deriv riemannZeta s).im) u := (hre.pow 2).add (him.pow 2)
    have hfn : (fun x : ℝ ↦ (riemannZeta ((x : ℂ) + (t : ℂ) * I)).re ^ 2 +
        (riemannZeta ((x : ℂ) + (t : ℂ) * I)).im ^ 2) =
        fun x : ℝ ↦ Complex.normSq (riemannZeta ((x : ℂ) + (t : ℂ) * I)) := by
      ext x; simp only [Complex.normSq_apply, sq]
    rw [hfn] at hsum
    convert hsum using 1; simp [s]; ring
  have hlog_nsq : HasDerivAt
      (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log (Complex.normSq (riemannZeta ((x : ℂ) + (t : ℂ) * I))))
      (logDeriv riemannZeta s).re u := by
    have hnsq_pos : 0 < Complex.normSq (riemannZeta s) := Complex.normSq_pos.mpr hζs
    have h1 := ((Real.hasDerivAt_log hnsq_pos.ne').comp u hnsq).const_mul (1 / 2)
    refine h1.congr_deriv ?_
    rw [logDeriv_apply, Complex.div_re]
    dsimp [s] at hnsq_pos ⊢
    field_simp [hnsq_pos.ne']
  have hfn_eq : (fun x : ℝ ↦ (1 / 2 : ℝ) *
      Real.log (Complex.normSq (riemannZeta ((x : ℂ) + (t : ℂ) * I)))) =
      fun x : ℝ ↦ Real.log ‖riemannZeta ((x : ℂ) + (t : ℂ) * I)‖ := by
    ext x
    rw [Complex.normSq_eq_norm_sq, Real.log_pow]; push_cast; ring
  rwa [hfn_eq] at hlog_nsq

/-- Exact definite integral
`∫ x in u..v, a ^ (c - x) = (a ^ (c - u) - a ^ (c - v)) / Real.log a`. -/
private lemma integral_rpow_sub_eq {a c u v : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) :
    ∫ x in u..v, a ^ (c - x) = (a ^ (c - u) - a ^ (c - v)) / Real.log a := by
  have hlog : Real.log a ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one ha ha1
  have hfn : (fun x : ℝ ↦ a ^ (c - x)) = fun x : ℝ ↦ Real.exp ((c - x) * Real.log a) := by
    ext x; rw [Real.rpow_def_of_pos ha, mul_comm]
  rw [hfn]
  have hderiv : ∀ x ∈ Set.uIcc u v,
      HasDerivAt (fun r : ℝ ↦ -(Real.exp ((c - r) * Real.log a) / Real.log a))
        (Real.exp ((c - x) * Real.log a)) x := by
    intro x _
    have h1 : HasDerivAt (fun r : ℝ ↦ (c - r) * Real.log a) (-Real.log a) x := by
      simpa using ((hasDerivAt_const x c).sub (hasDerivAt_id x)).mul_const (Real.log a)
    have h2 := ((Real.hasDerivAt_exp ((c - x) * Real.log a)).comp x h1).div_const (-Real.log a)
    convert h2 using 1
    · ext r; simp [Function.comp, div_neg]
    · field_simp [hlog]
  have hcont : ContinuousOn (fun x : ℝ ↦ Real.exp ((c - x) * Real.log a)) (Set.uIcc u v) :=
    (Real.continuous_exp.comp
      ((continuous_const.sub continuous_id).mul continuous_const)).continuousOn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos ha, mul_comm (Real.log a),
    mul_comm (Real.log a)]
  field_simp [hlog]
  ring

/-- Pointwise Selberg upper bound for `‖logDeriv riemannZeta (x + t * I)‖` on
`1 / 2 + η ≤ x ≤ 2`. -/
private lemma norm_logDeriv_riemannZeta_le_of_selberg
    {C_sel C_zero x t X η : ℝ} {S_near : Finset ℂ}
    (hx_lo : 1 / 2 + η ≤ x) (_hx_hi : x ≤ 2) (ht : 100 ≤ |t|)
    (hX_eq : X = Real.log |t|) (hX_ge2 : 2 ≤ X) (hX_pos : 0 < X)
    (hlogX_pos : 0 < Real.log X)
    (hη_pos : 0 < η) (hη_eq : η = 1 / Real.log X) (hη_logX : η * Real.log X = 1)
    (hC_sel_nn : 0 ≤ C_sel) (_hC_zero_nn : 0 ≤ C_zero)
    (hρ_half : ∀ ρ ∈ S_near, ρ.re = 1 / 2)
    (hzero_sum : ∑ ρ ∈ S_near,
      (RiemannZeta.zetaZeroOrder ρ : ℝ) *
        (1 / (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * I - ρ)).re ≤ C_zero * X)
    (hsel_x : ‖logDeriv riemannZeta ((x : ℂ) + (t : ℂ) * I) +
      ∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊,
        (Λ n : ℂ) * (selbergWeight X n : ℂ) * (n : ℂ) ^ (-((x : ℂ) + (t : ℂ) * I)) -
      (1 / (Real.log X : ℂ)) * ∑ ρ ∈ S_near,
        (RiemannZeta.zetaZeroOrder ρ : ℂ) *
          (((X : ℂ) ^ (ρ - ((x : ℂ) + (t : ℂ) * I)) -
              (X : ℂ) ^ (2 * (ρ - ((x : ℂ) + (t : ℂ) * I)))) /
            (ρ - ((x : ℂ) + (t : ℂ) * I)) ^ 2)‖ ≤
      C_sel * (Real.log |t| / Real.log X + X / |t| ^ 2)) :
    ‖logDeriv riemannZeta ((x : ℂ) + (t : ℂ) * I)‖ ≤
      (∑ n ∈ Finset.Icc 2 ⌊X ^ 2⌋₊, Λ n * (n : ℝ) ^ (-x)) +
        (2 * C_zero * X) * X ^ (1 / 2 - x) + 2 * C_sel * X * η := by
  set z : ℂ := (x : ℂ) + (t : ℂ) * I
  set s_η : ℂ := ((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * I
  have hprime_x : ‖∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊,
      (Λ n : ℂ) * (selbergWeight X n : ℂ) * (n : ℂ) ^ (-z)‖ ≤
      ∑ n ∈ Finset.Icc 2 ⌊X ^ 2⌋₊, Λ n * (n : ℝ) ^ (-x) := by
    have hfl1 : 1 ≤ ⌊X ^ 2⌋₊ := Nat.le_floor (by
      have : (1 : ℝ) ≤ X ^ 2 := by nlinarith
      exact_mod_cast this)
    have hsplit : Finset.Icc 1 ⌊X ^ 2⌋₊ = insert 1 (Finset.Icc 2 ⌊X ^ 2⌋₊) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp only [ArithmeticFunction.vonMangoldt_apply_one, Complex.ofReal_zero, zero_mul, zero_add]
    calc _ ≤ ∑ n ∈ Finset.Icc 2 ⌊X ^ 2⌋₊,
            ‖(Λ n : ℂ) * (selbergWeight X n : ℂ) * (n : ℂ) ^ (-z)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 2 ⌊X ^ 2⌋₊, Λ n * (n : ℝ) ^ (-x) := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
            have hn1 : 1 ≤ n := by omega
            have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
              abs_of_nonneg (selbergWeight_nonneg (by linarith) n),
              ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
            have hre_n : (-z).re = -x := by simp [z]
            rw [hre_n]
            calc Λ n * selbergWeight X n * (n : ℝ) ^ (-x)
                ≤ Λ n * 1 * (n : ℝ) ^ (-x) := by
                  gcongr
                  exact selbergWeight_le_one (by linarith) hn1
              _ = Λ n * (n : ℝ) ^ (-x) := by ring
  have hzero_x : ‖(1 / (Real.log X : ℂ)) * ∑ ρ ∈ S_near,
      (RiemannZeta.zetaZeroOrder ρ : ℂ) *
        (((X : ℂ) ^ (ρ - z) - (X : ℂ) ^ (2 * (ρ - z))) / (ρ - z) ^ 2)‖ ≤
      (2 * C_zero * X) * X ^ (1 / 2 - x) := by
    rw [norm_mul, one_div, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hlogX_pos]
    have hsum_bd : ‖∑ ρ ∈ S_near,
        (RiemannZeta.zetaZeroOrder ρ : ℂ) *
          (((X : ℂ) ^ (ρ - z) - (X : ℂ) ^ (2 * (ρ - z))) / (ρ - z) ^ 2)‖ ≤
        (2 * Real.log X * X ^ (1 / 2 - x)) * (C_zero * X) := by
      calc _ ≤ ∑ ρ ∈ S_near,
              ‖(RiemannZeta.zetaZeroOrder ρ : ℂ) *
                (((X : ℂ) ^ (ρ - z) - (X : ℂ) ^ (2 * (ρ - z))) / (ρ - z) ^ 2)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ ρ ∈ S_near,
              (2 * Real.log X * X ^ (1 / 2 - x)) *
                ((RiemannZeta.zetaZeroOrder ρ : ℝ) * (1 / (s_η - ρ)).re) := by
            refine Finset.sum_le_sum fun ρ hρ ↦ ?_
            have hr := hρ_half ρ hρ
            have hre1 : (ρ - z).re = 1 / 2 - x := by simp [z, hr]
            have hre2 : (2 * (ρ - z)).re = 2 * (1 / 2 - x) := by simp [z, hr]
            have hnum : ‖(X : ℂ) ^ (ρ - z) - (X : ℂ) ^ (2 * (ρ - z))‖ ≤
                2 * X ^ (1 / 2 - x) := by
              have hle_exp : 2 * (1 / 2 - x) ≤ 1 / 2 - x := by linarith
              calc _ ≤ ‖(X : ℂ) ^ (ρ - z)‖ + ‖(X : ℂ) ^ (2 * (ρ - z))‖ := norm_sub_le _ _
                _ = X ^ (1 / 2 - x) + X ^ (2 * (1 / 2 - x)) := by
                    rw [Complex.norm_cpow_eq_rpow_re_of_pos hX_pos,
                      Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, hre1, hre2]
                _ ≤ X ^ (1 / 2 - x) + X ^ (1 / 2 - x) :=
                    add_le_add le_rfl (Real.rpow_le_rpow_of_exponent_le (by linarith) hle_exp)
                _ = 2 * X ^ (1 / 2 - x) := by ring
            have hnsq_le : Complex.normSq (s_η - ρ) ≤ Complex.normSq (ρ - z) := by
              rw [Complex.normSq_apply, Complex.normSq_apply]
              have ha1 : (s_η - ρ).re = η := by simp [s_η, hr]
              have ha2 : (s_η - ρ).im = t - ρ.im := by simp [s_η]
              have hb1 : (ρ - z).re = 1 / 2 - x := by simp [z, hr]
              have hb2 : (ρ - z).im = ρ.im - t := by simp [z]
              rw [ha1, ha2, hb1, hb2]
              have hsq : η ^ 2 ≤ (1 / 2 - x) ^ 2 := by nlinarith
              nlinarith [show (t - ρ.im) * (t - ρ.im) = (ρ.im - t) * (ρ.im - t) by ring]
            have hnsq_sη_pos : 0 < Complex.normSq (s_η - ρ) := by
              rw [Complex.normSq_pos]; intro h0
              have hre0 : (s_η - ρ).re = 0 := by rw [h0, Complex.zero_re]
              simp [s_η, hr] at hre0; linarith
            have hre_inv : (1 / (s_η - ρ)).re = η / Complex.normSq (s_η - ρ) := by
              rw [one_div, Complex.inv_re]; simp [s_η, hr]
            rw [norm_mul, Complex.norm_natCast, norm_div, norm_pow,
              ← Complex.normSq_eq_norm_sq]
            calc (RiemannZeta.zetaZeroOrder ρ : ℝ) *
                  (‖(X : ℂ) ^ (ρ - z) - (X : ℂ) ^ (2 * (ρ - z))‖ / Complex.normSq (ρ - z))
                ≤ (RiemannZeta.zetaZeroOrder ρ : ℝ) *
                    ((2 * X ^ (1 / 2 - x)) / Complex.normSq (s_η - ρ)) := by
                  gcongr
              _ = (2 * Real.log X * X ^ (1 / 2 - x)) *
                    ((RiemannZeta.zetaZeroOrder ρ : ℝ) * (1 / (s_η - ρ)).re) := by
                  rw [hre_inv]
                  calc (RiemannZeta.zetaZeroOrder ρ : ℝ) *
                        ((2 * X ^ (1 / 2 - x)) / Complex.normSq (s_η - ρ))
                      = (RiemannZeta.zetaZeroOrder ρ : ℝ) *
                          ((2 * (η * Real.log X) * X ^ (1 / 2 - x)) /
                            Complex.normSq (s_η - ρ)) := by rw [hη_logX]; ring
                    _ = (2 * Real.log X * X ^ (1 / 2 - x)) *
                          ((RiemannZeta.zetaZeroOrder ρ : ℝ) * (η / Complex.normSq (s_η - ρ))) := by
                        ring
        _ = (2 * Real.log X * X ^ (1 / 2 - x)) * ∑ ρ ∈ S_near,
              (RiemannZeta.zetaZeroOrder ρ : ℝ) * (1 / (s_η - ρ)).re := by
            rw [Finset.mul_sum]
        _ ≤ (2 * Real.log X * X ^ (1 / 2 - x)) * (C_zero * X) := by gcongr
    calc (Real.log X)⁻¹ * ‖∑ ρ ∈ S_near, _‖
        ≤ (Real.log X)⁻¹ * ((2 * Real.log X * X ^ (1 / 2 - x)) * (C_zero * X)) := by gcongr
      _ = (2 * C_zero * X) * X ^ (1 / 2 - x) := by field_simp [hlogX_pos.ne']
  have hratio : Real.log |t| / Real.log X + X / |t| ^ 2 ≤ 2 * X * η := by
    have h1 : Real.log |t| / Real.log X = X * η := by
      rw [← hX_eq, hη_eq]; ring
    have h2 : X / |t| ^ 2 ≤ X * η := by
      have hlog_le : Real.log X ≤ |t| ^ 2 := by
        have hlt1 : Real.log X ≤ X := by linarith [Real.log_le_sub_one_of_pos hX_pos]
        have hlt2 : X ≤ |t| := by
          rw [hX_eq]; linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < |t|)]
        nlinarith
      calc X / |t| ^ 2 ≤ X / Real.log X :=
            div_le_div_of_nonneg_left hX_pos.le hlogX_pos hlog_le
        _ = X * η := by rw [hη_eq]; ring
    linarith
  set T1 : ℂ := ∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊,
    (Λ n : ℂ) * (selbergWeight X n : ℂ) * (n : ℂ) ^ (-z)
  set T2 : ℂ := (1 / (Real.log X : ℂ)) * ∑ ρ ∈ S_near,
    (RiemannZeta.zetaZeroOrder ρ : ℂ) *
      (((X : ℂ) ^ (ρ - z) - (X : ℂ) ^ (2 * (ρ - z))) / (ρ - z) ^ 2)
  have htri : ‖logDeriv riemannZeta z‖ ≤ ‖logDeriv riemannZeta z + T1 - T2‖ + ‖-T1 + T2‖ := by
    calc ‖logDeriv riemannZeta z‖ =
          ‖(logDeriv riemannZeta z + T1 - T2) + (-T1 + T2)‖ := by ring_nf
      _ ≤ ‖logDeriv riemannZeta z + T1 - T2‖ + ‖-T1 + T2‖ := norm_add_le _ _
  have htri2 : ‖-T1 + T2‖ ≤
      (∑ n ∈ Finset.Icc 2 ⌊X ^ 2⌋₊, Λ n * (n : ℝ) ^ (-x)) +
        (2 * C_zero * X) * X ^ (1 / 2 - x) := by
    calc ‖-T1 + T2‖ ≤ ‖-T1‖ + ‖T2‖ := norm_add_le _ _
      _ = ‖T1‖ + ‖T2‖ := by rw [norm_neg]
      _ ≤ (∑ n ∈ Finset.Icc 2 ⌊X ^ 2⌋₊, Λ n * (n : ℝ) ^ (-x)) +
            (2 * C_zero * X) * X ^ (1 / 2 - x) := add_le_add hprime_x hzero_x
  have herr_bd : ‖logDeriv riemannZeta z + T1 - T2‖ ≤ 2 * C_sel * X * η :=
    hsel_x.trans ((mul_le_mul_of_nonneg_left hratio hC_sel_nn).trans_eq (by ring))
  linarith

/-- Integrability and integral bound for the pointwise Selberg majorant on `[u, 2]`. -/
private lemma integral_selberg_majorant_le
    {C_sel C_zero C_div u X η : ℝ}
    (hu : 1 / 2 + η ≤ u) (hu2 : u < 2)
    (hX_gt4 : 4 < X) (hX_pos : 0 < X) (hlogX_pos : 0 < Real.log X)
    (hη_pos : 0 < η) (hη_eq : η = 1 / Real.log X)
    (hC_sel_nn : 0 ≤ C_sel) (hC_zero_nn : 0 ≤ C_zero)
    (hC_div_eq : C_div = 64 * (Real.log 4 + 4) / Real.log 2 + 32 * (Real.log 4 + 4)) :
    IntervalIntegrable (fun x : ℝ ↦
      (∑ n ∈ Finset.Icc 2 ⌊X ^ 2⌋₊, Λ n * (n : ℝ) ^ (-x)) +
        (2 * C_zero * X) * X ^ (1 / 2 - x) + 2 * C_sel * X * η) MeasureTheory.volume u 2 ∧
    ∫ x in u..2,
      ((∑ n ∈ Finset.Icc 2 ⌊X ^ 2⌋₊, Λ n * (n : ℝ) ^ (-x)) +
        (2 * C_zero * X) * X ^ (1 / 2 - x) + 2 * C_sel * X * η) ≤
      (C_div + 2 * C_zero + 4 * C_sel) * X * η := by
  have hcont_rpow : ∀ {a c : ℝ}, 0 < a → Continuous (fun x : ℝ ↦ a ^ (c - x)) := by
    intro a c ha
    have hfn : (fun x : ℝ ↦ a ^ (c - x)) =
        fun x : ℝ ↦ Real.exp ((c - x) * Real.log a) :=
      funext fun x ↦ by rw [Real.rpow_def_of_pos ha, mul_comm]
    rw [hfn]
    exact Real.continuous_exp.comp
      ((continuous_const.sub continuous_id).mul continuous_const)
  have hprime_int : ∀ n ∈ Finset.Icc 2 ⌊X ^ 2⌋₊,
      IntervalIntegrable (fun x : ℝ ↦ Λ n * (n : ℝ) ^ (-x)) MeasureTheory.volume u 2 := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by linarith [(Finset.mem_Icc.mp hn).1])
    have hfn : (fun x : ℝ ↦ Λ n * (n : ℝ) ^ (-x)) =
        fun x : ℝ ↦ Λ n * (n : ℝ) ^ ((0 : ℝ) - x) := by ext x; simp
    rw [hfn]
    exact (continuous_const.mul (hcont_rpow hn_pos)).intervalIntegrable u 2
  have hzero_int :
      IntervalIntegrable (fun x : ℝ ↦ (2 * C_zero * X) * X ^ (1 / 2 - x))
        MeasureTheory.volume u 2 :=
    (continuous_const.mul (hcont_rpow hX_pos)).intervalIntegrable u 2
  have hsum_fn : ∀ s : Finset ℕ,
      (fun x : ℝ ↦ ∑ n ∈ s, Λ n * (n : ℝ) ^ (-x)) =
        ∑ n ∈ s, fun x : ℝ ↦ Λ n * (n : ℝ) ^ (-x) := fun s ↦ by
    ext x; simp
  have hprime_sum_int : IntervalIntegrable
      (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 2 ⌊X ^ 2⌋₊, Λ n * (n : ℝ) ^ (-x))
      MeasureTheory.volume u 2 := by
    rw [hsum_fn]; exact IntervalIntegrable.sum (Finset.Icc 2 ⌊X ^ 2⌋₊) hprime_int
  have hg_int : IntervalIntegrable (fun x : ℝ ↦
      (∑ n ∈ Finset.Icc 2 ⌊X ^ 2⌋₊, Λ n * (n : ℝ) ^ (-x)) +
        (2 * C_zero * X) * X ^ (1 / 2 - x) + 2 * C_sel * X * η) MeasureTheory.volume u 2 :=
    (hprime_sum_int.add hzero_int).add intervalIntegrable_const
  refine ⟨hg_int, ?_⟩
  have hint_sum : ∫ x in u..2, ∑ n ∈ Finset.Icc 2 ⌊X ^ 2⌋₊, Λ n * (n : ℝ) ^ (-x) =
      ∑ n ∈ Finset.Icc 2 ⌊X ^ 2⌋₊, ∫ x in u..2, Λ n * (n : ℝ) ^ (-x) := by
    have hind : ∀ s : Finset ℕ, (∀ n ∈ s,
        IntervalIntegrable (fun x : ℝ ↦ Λ n * (n : ℝ) ^ (-x)) MeasureTheory.volume u 2) →
        ∫ x in u..2, ∑ n ∈ s, Λ n * (n : ℝ) ^ (-x) =
          ∑ n ∈ s, ∫ x in u..2, Λ n * (n : ℝ) ^ (-x) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro hs
        simp only [Finset.sum_insert ha]
        rw [intervalIntegral.integral_add (hs a (Finset.mem_insert_self a s)) (by
          rw [hsum_fn]
          exact IntervalIntegrable.sum s fun n hn ↦ hs n (Finset.mem_insert_of_mem hn)),
          ih fun n hn ↦ hs n (Finset.mem_insert_of_mem hn)]
    exact hind (Finset.Icc 2 ⌊X ^ 2⌋₊) hprime_int
  rw [intervalIntegral.integral_add (hprime_sum_int.add hzero_int) intervalIntegrable_const,
      intervalIntegral.integral_add hprime_sum_int hzero_int, hint_sum]
  have hp_sum : ∑ n ∈ Finset.Icc 2 ⌊X ^ 2⌋₊,
      (∫ x in u..2, Λ n * (n : ℝ) ^ (-x)) ≤ C_div * X * η := by
    have hterm : ∑ n ∈ Finset.Icc 2 ⌊X ^ 2⌋₊,
        (∫ x in u..2, Λ n * (n : ℝ) ^ (-x)) ≤
        ∑ n ∈ Finset.Icc 2 ⌊X ^ 2⌋₊,
          Λ n * (n : ℝ) ^ (-1 / 2 : ℝ) / Real.log (n : ℝ) := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn1 : (n : ℝ) ≠ 1 := by exact_mod_cast (by omega : n ≠ 1)
      have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hfn : (fun x : ℝ ↦ Λ n * (n : ℝ) ^ (-x)) =
          fun x : ℝ ↦ Λ n * (n : ℝ) ^ ((0 : ℝ) - x) := by ext x; simp
      rw [hfn, intervalIntegral.integral_const_mul, integral_rpow_sub_eq hn_pos hn1]
      simp only [zero_sub]
      have hle_u : (n : ℝ) ^ (-u) ≤ (n : ℝ) ^ (-1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
      have h2_nn : 0 ≤ (n : ℝ) ^ (-2 : ℝ) := Real.rpow_nonneg hn_pos.le _
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) ArithmeticFunction.vonMangoldt_nonneg)
        hlogn.le
    have hfl2 : 2 ≤ ⌊X ^ 2⌋₊ := Nat.le_floor (by
      have : (2 : ℝ) ≤ X ^ 2 := by nlinarith
      exact_mod_cast this)
    have hfl_pos : (0 : ℝ) < (⌊X ^ 2⌋₊ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfl_ge_X : X ≤ (⌊X ^ 2⌋₊ : ℝ) := by
      have h1 : X ^ 2 - 1 ≤ (⌊X ^ 2⌋₊ : ℝ) := (Nat.sub_one_lt_floor _).le
      nlinarith
    have hfl_half : (⌊X ^ 2⌋₊ : ℝ) ^ (1 / 2 : ℝ) ≤ X := by
      have hsq : ((⌊X ^ 2⌋₊ : ℝ) ^ (1 / 2 : ℝ)) ^ 2 ≤ X ^ 2 := by
        rw [← Real.rpow_natCast ((⌊X ^ 2⌋₊ : ℝ) ^ (1 / 2 : ℝ)) 2,
          ← Real.rpow_mul hfl_pos.le]
        norm_num; exact Nat.floor_le (by positivity)
      nlinarith [Real.rpow_nonneg hfl_pos.le (1 / 2 : ℝ)]
    have hdiv_le : (⌊X ^ 2⌋₊ : ℝ) ^ (1 / 2 : ℝ) / Real.log (⌊X ^ 2⌋₊ : ℝ) ≤ X * η := by
      calc (⌊X ^ 2⌋₊ : ℝ) ^ (1 / 2 : ℝ) / Real.log (⌊X ^ 2⌋₊ : ℝ)
          ≤ X / Real.log X :=
            div_le_div₀ hX_pos.le hfl_half hlogX_pos (Real.log_le_log hX_pos hfl_ge_X)
        _ = X * η := by rw [hη_eq]; ring
    refine hterm.trans ((sum_vonMangoldt_rpow_half_div_log_le hfl2).trans ?_)
    rw [← hC_div_eq]
    have hCdiv_nn : 0 ≤ C_div := by rw [hC_div_eq]; positivity
    calc C_div * (⌊X ^ 2⌋₊ : ℝ) ^ (1 / 2 : ℝ) / Real.log (⌊X ^ 2⌋₊ : ℝ)
        = C_div * ((⌊X ^ 2⌋₊ : ℝ) ^ (1 / 2 : ℝ) / Real.log (⌊X ^ 2⌋₊ : ℝ)) := by ring
      _ ≤ C_div * (X * η) := mul_le_mul_of_nonneg_left hdiv_le hCdiv_nn
      _ = C_div * X * η := by ring
  have hz_int : ∫ x in u..2, (2 * C_zero * X) * X ^ (1 / 2 - x) ≤ 2 * C_zero * X * η := by
    rw [intervalIntegral.integral_const_mul, integral_rpow_sub_eq hX_pos (by linarith)]
    have hle1 : X ^ (1 / 2 - u) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have hnn2 : 0 ≤ X ^ (1 / 2 - (2 : ℝ)) := Real.rpow_nonneg hX_pos.le _
    have hdiv : (X ^ (1 / 2 - u) - X ^ (1 / 2 - (2 : ℝ))) / Real.log X ≤ η := by
      calc (X ^ (1 / 2 - u) - X ^ (1 / 2 - (2 : ℝ))) / Real.log X
          ≤ 1 / Real.log X := div_le_div_of_nonneg_right (by linarith) hlogX_pos.le
        _ = η := hη_eq.symm
    have h2CX : 0 ≤ 2 * C_zero * X := by positivity
    calc (2 * C_zero * X) * ((X ^ (1 / 2 - u) - X ^ (1 / 2 - (2 : ℝ))) / Real.log X)
        ≤ (2 * C_zero * X) * η := mul_le_mul_of_nonneg_left hdiv h2CX
      _ = 2 * C_zero * X * η := by ring
  have herr_int : ∫ _x in u..2, 2 * C_sel * X * η ≤ 4 * C_sel * X * η := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hlen : 2 - u ≤ 2 := by linarith
    have h2CXη : 0 ≤ 2 * C_sel * X * η := by positivity
    calc (2 - u) * (2 * C_sel * X * η) ≤ 2 * (2 * C_sel * X * η) :=
          mul_le_mul_of_nonneg_right hlen h2CXη
      _ = 4 * C_sel * X * η := by ring
  linarith

/-- Conditional Littlewood bound in the half-plane `1 / 2 ≤ σ` for `100 ≤ |t|`. -/
private lemma norm_riemannZeta_le_of_rh_right (hRH : RiemannHypothesis) :
    ∃ lam₀ > 0, ∀ (σ t : ℝ), 100 ≤ |t| → 1 / 2 ≤ σ →
      ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        Real.exp (lam₀ * Real.log |t| / Real.log (Real.log |t|)) := by
  obtain ⟨C_pf, hC_pf, hpf⟩ := logDeriv_riemannZeta_local_partial_fraction
  obtain ⟨C_sel, hC_sel, hsel⟩ := selberg_explicit_identity hRH
  set C_ψ : ℝ := 16 * (Real.log 4 + 4)
  set C_div : ℝ := 64 * (Real.log 4 + 4) / Real.log 2 + 32 * (Real.log 4 + 4)
  set C_zero : ℝ := 4 * (C_pf + C_ψ + 2 * C_sel)
  set lam₀ : ℝ := 4 * C_zero + 2 * C_ψ + C_div + 4 * C_sel + C_pf + 2
  refine ⟨lam₀, by positivity, fun σ t ht hσ ↦ ?_⟩
  set X : ℝ := Real.log |t|
  have hlogt_gt4 : 4 < X := by
    dsimp [X]; rw [Real.lt_log_iff_exp_lt (by linarith)]
    have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have he2 : (Real.exp 1) ^ 2 < 9 := by nlinarith [Real.exp_pos 1]
    have he4 : (Real.exp 1) ^ 4 < 81 := by nlinarith [sq_nonneg (Real.exp 1)]
    rw [h4]; linarith
  have hloglogt_gt1 : 1 < Real.log X := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]; linarith [Real.exp_one_lt_d9]
  set η : ℝ := 1 / Real.log X
  rw [show lam₀ * X / Real.log X = lam₀ * X * η by dsimp [η]; ring]
  have hX_ge2 : 2 ≤ X := by linarith
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := by linarith
  have hη_pos : 0 < η := by positivity
  have hη_lt1 : η < 1 := (div_lt_one hlogX_pos).mpr hloglogt_gt1
  have hη_logX : η * Real.log X = 1 := one_div_mul_cancel hlogX_pos.ne'
  have hX_neg_η : X ^ (-η) = Real.exp (-1) := by
    rw [Real.rpow_def_of_pos hX_pos]; congr 1; linear_combination -hη_logX
  set S_near : Finset ℂ :=
    (RiemannZeta.zetaZerosInBox 0 (|t| + 1)).filter (fun ρ ↦ |ρ.im - t| < 1)
  have hρ_half : ∀ ρ ∈ S_near, ρ.re = 1 / 2 := by
    intro ρ hρ
    obtain ⟨hζρ, _, _, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp (Finset.mem_filter.mp hρ).1
    have htriv : ¬ ∃ n : ℕ, ρ = -2 * (n + 1) := by
      rintro ⟨n, hρ_eq⟩; have := congrArg Complex.re hρ_eq; simp at this
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
    have hρ1 : ρ ≠ 1 := fun h ↦ riemannZeta_ne_zero_of_one_le_re (by rw [h, one_re]) hζρ
    exact hRH ρ hζρ htriv hρ1
  have hζ_ne : ∀ u : ℝ, 1 / 2 < u → riemannZeta ((u : ℂ) + (t : ℂ) * I) ≠ 0 := by
    intro u hu h0
    set z : ℂ := (u : ℂ) + (t : ℂ) * I
    have hz1 : z ≠ 1 := fun h ↦ by
      have ht0 : t = 0 := by simpa [z] using congrArg Complex.im h
      rw [ht0, abs_zero] at ht; linarith
    have htriv : ¬ ∃ n : ℕ, z = -2 * (n + 1) := by
      rintro ⟨n, hn⟩
      have hu0 : u = -2 * ((n : ℝ) + 1) := by simpa [z] using congrArg Complex.re hn
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
    have := hRH z h0 htriv hz1
    have hu_half : u = 1 / 2 := by simpa [z] using this
    linarith
  set s_η : ℂ := ((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * I
  have hker_η : ∀ ρ ∈ S_near,
      ‖selbergKernel X (ρ - s_η)‖ ≤ (3 / 4 : ℝ) * (1 / (s_η - ρ)).re := by
    intro ρ hρ
    have hr := hρ_half ρ hρ
    have hre_sub : (s_η - ρ).re = η := by simp [s_η, hr]
    have hre_inv : (1 / (s_η - ρ)).re = η / Complex.normSq (s_η - ρ) := by
      rw [one_div, Complex.inv_re, hre_sub]
    have hnsq_pos : 0 < Complex.normSq (s_η - ρ) := by
      rw [Complex.normSq_pos]; intro h0
      have hre0 : (s_η - ρ).re = 0 := by rw [h0, Complex.zero_re]
      simp [s_η, hr] at hre0; linarith
    have hnum : ‖(X : ℂ) ^ (ρ - s_η) - (X : ℂ) ^ (2 * (ρ - s_η))‖ ≤ 3 / 4 := by
      have he1 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg]; exact (inv_le_comm₀ (Real.exp_pos 1) (by norm_num)).mpr
          (by linarith [Real.exp_one_gt_d9])
      have he2 : Real.exp (-2) ≤ 1 / 4 := by
        have hsq : Real.exp (-2) = (Real.exp (-1)) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        have hsq2 : (Real.exp (-1)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [Real.exp_pos (-1)]
        linarith
      have hX_2η : X ^ (-2 * η) = Real.exp (-2) := by
        rw [Real.rpow_def_of_pos hX_pos]; congr 1; linear_combination -2 * hη_logX
      calc _ ≤ ‖(X : ℂ) ^ (ρ - s_η)‖ + ‖(X : ℂ) ^ (2 * (ρ - s_η))‖ := norm_sub_le _ _
        _ = X ^ (-η) + X ^ (-2 * η) := by
            rw [Complex.norm_cpow_eq_rpow_re_of_pos hX_pos,
              Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
            have h1 : (ρ - s_η).re = -η := by simp [s_η, hr]
            have h2 : (2 * (ρ - s_η)).re = -2 * η := by simp [s_η, hr]
            rw [h1, h2]
        _ = Real.exp (-1) + Real.exp (-2) := by rw [hX_neg_η, hX_2η]
        _ ≤ 3 / 4 := by linarith
    have hden : ‖(ρ - s_η) ^ 2 * (Real.log X : ℂ)‖ = Complex.normSq (s_η - ρ) * Real.log X := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlogX_pos,
        ← Complex.normSq_eq_norm_sq, show ρ - s_η = -(s_η - ρ) by ring, Complex.normSq_neg]
    rw [selbergKernel_def, norm_div, hden]
    calc _ ≤ (3 / 4) / (Complex.normSq (s_η - ρ) * Real.log X) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = (3 / 4) * ((η * Real.log X) / (Complex.normSq (s_η - ρ) * Real.log X)) := by
          rw [hη_logX]; ring
      _ = (3 / 4) * (η / Complex.normSq (s_η - ρ)) := by
          field_simp [hnsq_pos.ne', hlogX_pos.ne']
      _ = (3 / 4) * (1 / (s_η - ρ)).re := by rw [hre_inv]
  have hzero_sum_bd : ∑ ρ ∈ S_near,
      (RiemannZeta.zetaZeroOrder ρ : ℝ) * (1 / (s_η - ρ)).re ≤ C_zero * Real.log |t| := by
    have hpf_η := hpf (1 / 2 + η) t (by linarith) (by linarith) (by linarith)
      (hζ_ne _ (by linarith))
    have hsel_η := hsel (1 / 2 + η) t X (by linarith) (by linarith) (by linarith) hX_ge2
    dsimp only at hsel_η
    have hprime_η : ‖∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊,
        (Λ n : ℂ) * (selbergWeight X n : ℂ) * (n : ℂ) ^ (-s_η)‖ ≤ C_ψ * Real.log |t| := by
      calc _ ≤ ∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊,
              ‖(Λ n : ℂ) * (selbergWeight X n : ℂ) * (n : ℂ) ^ (-s_η)‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊, Λ n * (n : ℝ) ^ (-1 / 2 : ℝ) := by
              refine Finset.sum_le_sum fun n hn ↦ ?_
              have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
              have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
                Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
                abs_of_nonneg (selbergWeight_nonneg (by linarith) n),
                ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
              have hre_n : (-s_η).re = -(1 / 2 + η) := by simp [s_η]
              rw [hre_n]
              calc Λ n * selbergWeight X n * (n : ℝ) ^ (-(1 / 2 + η))
                  ≤ Λ n * 1 * (n : ℝ) ^ (-1 / 2 : ℝ) := by
                    gcongr
                    · exact selbergWeight_le_one (by linarith) hn1
                    · exact_mod_cast hn1
                    · linarith
                _ = Λ n * (n : ℝ) ^ (-1 / 2 : ℝ) := by ring
        _ ≤ C_ψ * (⌊X ^ 2⌋₊ : ℝ) ^ (1 / 2 : ℝ) := by
              dsimp [C_ψ]; exact sum_vonMangoldt_rpow_half_le _
        _ ≤ C_ψ * X := by
              have hfl : (⌊X ^ 2⌋₊ : ℝ) ^ (1 / 2 : ℝ) ≤ X := by
                have hsq : ((⌊X ^ 2⌋₊ : ℝ) ^ (1 / 2 : ℝ)) ^ 2 ≤ X ^ 2 := by
                  rw [← Real.rpow_natCast ((⌊X ^ 2⌋₊ : ℝ) ^ (1 / 2 : ℝ)) 2,
                    ← Real.rpow_mul (Nat.cast_nonneg _)]
                  norm_num; exact Nat.floor_le (by positivity)
                nlinarith [Real.rpow_nonneg (Nat.cast_nonneg ⌊X ^ 2⌋₊) (1 / 2 : ℝ)]
              gcongr
    have hre_diff : (∑ ρ ∈ S_near, (RiemannZeta.zetaZeroOrder ρ : ℝ) * (1 / (s_η - ρ)).re) -
        (∑ ρ ∈ S_near, (RiemannZeta.zetaZeroOrder ρ : ℝ) * (selbergKernel X (ρ - s_η)).re) ≤
        (C_pf + C_ψ + 2 * C_sel) * Real.log |t| := by
      have h1 : (∑ ρ ∈ S_near, (RiemannZeta.zetaZeroOrder ρ : ℝ) * (1 / (s_η - ρ)).re) -
          (logDeriv riemannZeta s_η).re ≤ C_pf * Real.log |t| := by
        have hsum_re : (∑ ρ ∈ S_near, (RiemannZeta.zetaZeroOrder ρ : ℂ) / (s_η - ρ)).re =
            ∑ ρ ∈ S_near, (RiemannZeta.zetaZeroOrder ρ : ℝ) * (1 / (s_η - ρ)).re := by
          rw [Complex.re_sum]; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
          rw [div_eq_mul_inv, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, one_div]
        rw [← hsum_re, ← Complex.sub_re]
        exact (le_abs_self _).trans
          ((Complex.abs_re_le_norm _).trans (by rw [norm_sub_rev]; exact hpf_η))
      have h2 : (logDeriv riemannZeta s_η).re -
          (∑ ρ ∈ S_near, (RiemannZeta.zetaZeroOrder ρ : ℝ) * (selbergKernel X (ρ - s_η)).re) ≤
          (C_ψ + 2 * C_sel) * Real.log |t| := by
        have hsum_re : ((1 / (Real.log X : ℂ)) * ∑ ρ ∈ S_near,
            (RiemannZeta.zetaZeroOrder ρ : ℂ) *
              (((X : ℂ) ^ (ρ - s_η) - (X : ℂ) ^ (2 * (ρ - s_η))) / (ρ - s_η) ^ 2)).re =
            ∑ ρ ∈ S_near, (RiemannZeta.zetaZeroOrder ρ : ℝ) * (selbergKernel X (ρ - s_η)).re := by
          have heq : (1 / (Real.log X : ℂ)) * ∑ ρ ∈ S_near,
              (RiemannZeta.zetaZeroOrder ρ : ℂ) *
                (((X : ℂ) ^ (ρ - s_η) - (X : ℂ) ^ (2 * (ρ - s_η))) / (ρ - s_η) ^ 2) =
              ∑ ρ ∈ S_near, (RiemannZeta.zetaZeroOrder ρ : ℂ) * selbergKernel X (ρ - s_η) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
            rw [selbergKernel_def]; field_simp [ofReal_ne_zero.mpr hlogX_pos.ne']
          rw [heq, Complex.re_sum]; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
          rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]
        have hre_bd := (Complex.abs_re_le_norm _).trans hsel_η
        rw [Complex.sub_re, Complex.add_re, hsum_re] at hre_bd
        have hp_re := (Complex.abs_re_le_norm _).trans hprime_η
        have hratio : Real.log |t| / Real.log X + X / |t| ^ 2 ≤ 2 * Real.log |t| := by
          have : Real.log |t| / Real.log X ≤ Real.log |t| :=
            div_le_self (by positivity) hloglogt_gt1.le
          have : X / |t| ^ 2 ≤ Real.log |t| :=
            div_le_self (by positivity) (by nlinarith)
          linarith
        nlinarith [abs_le.mp hre_bd, abs_le.mp hp_re]
      linarith
    have hker_sum : ∑ ρ ∈ S_near,
        (RiemannZeta.zetaZeroOrder ρ : ℝ) * (selbergKernel X (ρ - s_η)).re ≤
        (3 / 4 : ℝ) * ∑ ρ ∈ S_near, (RiemannZeta.zetaZeroOrder ρ : ℝ) * (1 / (s_η - ρ)).re := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ρ hρ ↦ ?_
      have h1 := (Complex.re_le_norm (selbergKernel X (ρ - s_η))).trans (hker_η ρ hρ)
      have hnn : (0 : ℝ) ≤ (RiemannZeta.zetaZeroOrder ρ : ℝ) := Nat.cast_nonneg _
      nlinarith
    dsimp [C_zero]; linarith
  have hbound_above : ∀ u : ℝ, 1 / 2 + η ≤ u →
      ‖riemannZeta ((u : ℂ) + (t : ℂ) * I)‖ ≤ Real.exp ((lam₀ - C_pf) * X * η) := by
    intro u hu
    rcases le_or_gt 2 u with hu2 | hu2
    · have hz2 := RiemannZeta.norm_riemannZeta_le_one_add_inv (s := (u : ℂ) + (t : ℂ) * I)
        (by simp; linarith)
      have hle2 : ‖riemannZeta ((u : ℂ) + (t : ℂ) * I)‖ ≤ 2 := by
        have : 1 / (((u : ℂ) + (t : ℂ) * I).re - 1) ≤ 1 := by
          rw [div_le_one (by simp; linarith)]; simp; linarith
        linarith
      refine hle2.trans ?_
      have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      refine hexp1.trans (Real.exp_le_exp.mpr ?_)
      have h1 : 1 ≤ X * η := by
        have : 1 ≤ X / Real.log X := (le_div_iff₀ hlogX_pos).mpr
          (by linarith [Real.log_le_sub_one_of_pos hX_pos])
        simpa [η, div_eq_mul_inv] using this
      dsimp [lam₀]; nlinarith [show 0 ≤ 4 * C_zero + 2 * C_ψ + C_div + 4 * C_sel by positivity]
    · have hderiv_eq : ∀ x ∈ Set.uIcc u 2,
          HasDerivAt (fun r : ℝ ↦ Real.log ‖riemannZeta ((r : ℂ) + (t : ℂ) * I)‖)
            (logDeriv riemannZeta ((x : ℂ) + (t : ℂ) * I)).re x := by
        intro x hx
        rw [Set.uIcc_of_le hu2.le] at hx
        exact hasDerivAt_log_norm_riemannZeta (hζ_ne x (by linarith [hx.1])) (by linarith)
      have hcont_ld : ContinuousOn
          (fun x : ℝ ↦ (logDeriv riemannZeta ((x : ℂ) + (t : ℂ) * I)).re) (Set.uIcc u 2) := by
        rw [Set.uIcc_of_le hu2.le]
        intro x hx
        have hz1 : (x : ℂ) + (t : ℂ) * I ≠ 1 := fun h ↦ by
          have ht0 : t = 0 := by simpa using congrArg Complex.im h
          rw [ht0, abs_zero] at ht; linarith
        have hline : Continuous (fun r : ℝ ↦ (r : ℂ) + (t : ℂ) * I) :=
          Complex.continuous_ofReal.add continuous_const
        have hdiff_on : DifferentiableOn ℂ riemannZeta {w : ℂ | w ≠ 1} :=
          fun w hw ↦ (differentiableAt_riemannZeta hw).differentiableWithinAt
        have hderiv_cont : ContinuousAt (deriv riemannZeta) ((x : ℂ) + (t : ℂ) * I) :=
          (hdiff_on.deriv isOpen_ne _ hz1).choose_spec.continuousWithinAt.continuousAt
            (isOpen_ne.mem_nhds hz1)
        have hld_cont : ContinuousAt (fun w ↦ deriv riemannZeta w / riemannZeta w)
            ((x : ℂ) + (t : ℂ) * I) :=
          hderiv_cont.div (differentiableAt_riemannZeta hz1).continuousAt
            (hζ_ne x (by linarith [hx.1]))
        have hcont_at : ContinuousAt
            (fun r : ℝ ↦ (logDeriv riemannZeta ((r : ℂ) + (t : ℂ) * I)).re) x :=
          ContinuousAt.comp (g := Complex.re)
            (f := fun r : ℝ ↦ deriv riemannZeta ((r : ℂ) + (t : ℂ) * I) /
              riemannZeta ((r : ℂ) + (t : ℂ) * I))
            Complex.continuous_re.continuousAt
            (ContinuousAt.comp (g := fun w ↦ deriv riemannZeta w / riemannZeta w)
              (f := fun r : ℝ ↦ (r : ℂ) + (t : ℂ) * I)
              hld_cont (hline.continuousAt (x := x)))
        exact hcont_at.continuousWithinAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_eq
        (hcont_ld.intervalIntegrable)
      have hC_zero_nn : 0 ≤ C_zero := by dsimp [C_zero]; positivity
      have hcoeff : 1 + C_div + 2 * C_zero + 4 * C_sel ≤ lam₀ - C_pf := by
        dsimp [lam₀]
        linarith [show 0 ≤ C_ψ by positivity]
      obtain ⟨hg_int, hint_g⟩ := integral_selberg_majorant_le hu hu2 hlogt_gt4 hX_pos
        hlogX_pos hη_pos rfl hC_sel.le hC_zero_nn rfl
      have hint_le : ‖∫ x in u..2, (logDeriv riemannZeta ((x : ℂ) + (t : ℂ) * I)).re‖ ≤
          (C_div + 2 * C_zero + 4 * C_sel) * X * η := by
        refine (intervalIntegral.norm_integral_le_of_norm_le hu2.le
          (Filter.Eventually.of_forall fun x hx ↦ ?_) hg_int).trans hint_g
        have hsel_x := hsel x t X (by linarith [hx.1]) hx.2 (by linarith) hX_ge2
        dsimp only at hsel_x
        exact (Real.norm_eq_abs _).trans_le
          ((Complex.abs_re_le_norm _).trans
            (norm_logDeriv_riemannZeta_le_of_selberg (by linarith [hx.1]) hx.2
              ht rfl hX_ge2 hX_pos hlogX_pos hη_pos rfl hη_logX
              hC_sel.le hC_zero_nn hρ_half hzero_sum_bd hsel_x))
      have hz2 : ‖riemannZeta ((2 : ℂ) + (t : ℂ) * I)‖ ≤ 2 := by
        have h1 := RiemannZeta.norm_riemannZeta_le_one_add_inv
          (s := (2 : ℂ) + (t : ℂ) * I) (by simp)
        simp only [add_re, re_ofNat, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero] at h1
        linarith
      have hlog_u : Real.log ‖riemannZeta ((u : ℂ) + (t : ℂ) * I)‖ ≤
          (lam₀ - C_pf) * X * η := by
        have hlog2_le : Real.log ‖riemannZeta ((2 : ℂ) + (t : ℂ) * I)‖ ≤ 1 :=
          (Real.log_le_log (norm_pos_iff.mpr (hζ_ne 2 (by norm_num))) hz2).trans
            ((Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num))
        have hint_re : |∫ x in u..2, (logDeriv riemannZeta ((x : ℂ) + (t : ℂ) * I)).re| ≤
            (C_div + 2 * C_zero + 4 * C_sel) * X * η := by
          rwa [Real.norm_eq_abs] at hint_le
        have h1 : 1 ≤ X * η := by
          have : 1 ≤ X / Real.log X := (le_div_iff₀ hlogX_pos).mpr
            (by linarith [Real.log_le_sub_one_of_pos hX_pos])
          simpa [η, div_eq_mul_inv] using this
        have hsub_re : Real.log ‖riemannZeta ((u : ℂ) + (t : ℂ) * I)‖ =
            Real.log ‖riemannZeta ((2 : ℂ) + (t : ℂ) * I)‖ -
              ∫ x in u..2, (logDeriv riemannZeta ((x : ℂ) + (t : ℂ) * I)).re := by
          have h2_eq : ((2 : ℝ) : ℂ) = (2 : ℂ) := rfl
          rw [h2_eq] at hftc
          linarith
        rw [hsub_re]
        have hstep1 : Real.log ‖riemannZeta ((2 : ℂ) + (t : ℂ) * I)‖ -
            ∫ x in u..2, (logDeriv riemannZeta ((x : ℂ) + (t : ℂ) * I)).re ≤
            (1 + C_div + 2 * C_zero + 4 * C_sel) * (X * η) := by
          have hneg := (abs_le.mp hint_re).1
          linarith [show (C_div + 2 * C_zero + 4 * C_sel) * X * η =
            (C_div + 2 * C_zero + 4 * C_sel) * (X * η) by ring]
        exact hstep1.trans (by
          have hXη_nn : 0 ≤ X * η := by positivity
          calc (1 + C_div + 2 * C_zero + 4 * C_sel) * (X * η)
              ≤ (lam₀ - C_pf) * (X * η) := mul_le_mul_of_nonneg_right hcoeff hXη_nn
            _ = (lam₀ - C_pf) * X * η := by ring)
      rw [← Real.exp_log (norm_pos_iff.mpr (hζ_ne u (by linarith)))]
      exact Real.exp_le_exp.mpr hlog_u
  by_cases hσ_ge : 1 / 2 + η ≤ σ
  · exact (hbound_above σ hσ_ge).trans (Real.exp_le_exp.mpr (by
      have : 0 ≤ C_pf * X * η := by positivity
      linarith))
  · push Not at hσ_ge
    by_cases hζσ : riemannZeta ((σ : ℂ) + (t : ℂ) * I) = 0
    · rw [hζσ, norm_zero]; exact (Real.exp_pos _).le
    · have hζ_seg : ∀ x ∈ Set.Icc σ (1 / 2 + η),
          riemannZeta ((x : ℂ) + (t : ℂ) * I) ≠ 0 := by
        intro x hx
        rcases eq_or_lt_of_le hx.1 with rfl | hlt
        · exact hζσ
        · exact hζ_ne x (by linarith)
      have hderiv_eq : ∀ x ∈ Set.uIcc σ (1 / 2 + η),
          HasDerivAt (fun r : ℝ ↦ Real.log ‖riemannZeta ((r : ℂ) + (t : ℂ) * I)‖)
            (logDeriv riemannZeta ((x : ℂ) + (t : ℂ) * I)).re x := by
        intro x hx
        rw [Set.uIcc_of_le hσ_ge.le] at hx
        exact hasDerivAt_log_norm_riemannZeta (hζ_seg x hx) (by linarith)
      have hcont_ld : ContinuousOn
          (fun x : ℝ ↦ (logDeriv riemannZeta ((x : ℂ) + (t : ℂ) * I)).re)
          (Set.uIcc σ (1 / 2 + η)) := by
        rw [Set.uIcc_of_le hσ_ge.le]
        intro x hx
        have hz1 : (x : ℂ) + (t : ℂ) * I ≠ 1 := fun h ↦ by
          have ht0 : t = 0 := by simpa using congrArg Complex.im h
          rw [ht0, abs_zero] at ht; linarith
        have hline : Continuous (fun r : ℝ ↦ (r : ℂ) + (t : ℂ) * I) :=
          Complex.continuous_ofReal.add continuous_const
        have hdiff_on : DifferentiableOn ℂ riemannZeta {w : ℂ | w ≠ 1} :=
          fun w hw ↦ (differentiableAt_riemannZeta hw).differentiableWithinAt
        have hderiv_cont : ContinuousAt (deriv riemannZeta) ((x : ℂ) + (t : ℂ) * I) :=
          (hdiff_on.deriv isOpen_ne _ hz1).choose_spec.continuousWithinAt.continuousAt
            (isOpen_ne.mem_nhds hz1)
        have hld_cont : ContinuousAt (fun w ↦ deriv riemannZeta w / riemannZeta w)
            ((x : ℂ) + (t : ℂ) * I) :=
          hderiv_cont.div (differentiableAt_riemannZeta hz1).continuousAt (hζ_seg x hx)
        have hcont_at : ContinuousAt
            (fun r : ℝ ↦ (logDeriv riemannZeta ((r : ℂ) + (t : ℂ) * I)).re) x :=
          ContinuousAt.comp (g := Complex.re)
            (f := fun r : ℝ ↦ deriv riemannZeta ((r : ℂ) + (t : ℂ) * I) /
              riemannZeta ((r : ℂ) + (t : ℂ) * I))
            Complex.continuous_re.continuousAt
            (ContinuousAt.comp (g := fun w ↦ deriv riemannZeta w / riemannZeta w)
              (f := fun r : ℝ ↦ (r : ℂ) + (t : ℂ) * I)
              hld_cont (hline.continuousAt (x := x)))
        exact hcont_at.continuousWithinAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_eq
        (hcont_ld.intervalIntegrable)
      have hre_lb : ∀ x ∈ Set.Icc σ (1 / 2 + η),
          -C_pf * X ≤ (logDeriv riemannZeta ((x : ℂ) + (t : ℂ) * I)).re := by
        intro x hx
        set z : ℂ := (x : ℂ) + (t : ℂ) * I
        have hpf_x := hpf x t (by linarith [hx.1]) (by linarith [hx.2]) (by linarith) (hζ_seg x hx)
        have hsum_nonneg : 0 ≤ (∑ ρ ∈ S_near,
            (RiemannZeta.zetaZeroOrder ρ : ℂ) / (z - ρ)).re := by
          rw [Complex.re_sum]
          refine Finset.sum_nonneg fun ρ hρ ↦ ?_
          have hr := hρ_half ρ hρ
          rw [div_eq_mul_inv, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.inv_re]
          have hre_sub : (z - ρ).re = x - 1 / 2 := by simp [z, hr]
          rw [hre_sub]
          exact mul_nonneg (Nat.cast_nonneg _)
            (div_nonneg (by linarith [hx.1]) (Complex.normSq_nonneg _))
        have hdiff_re := (Complex.abs_re_le_norm (logDeriv riemannZeta z -
          ∑ ρ ∈ S_near, (RiemannZeta.zetaZeroOrder ρ : ℂ) / (z - ρ))).trans hpf_x
        rw [Complex.sub_re] at hdiff_re
        linarith [(abs_le.mp hdiff_re).1]
      have hlen : (1 / 2 + η) - σ ≤ η := by linarith
      have hmul_le : -C_pf * X * η ≤ ((1 / 2 + η) - σ) * (-C_pf * X) := by
        calc -C_pf * X * η = -(C_pf * X * η) := by ring
          _ ≤ -(C_pf * X * ((1 / 2 + η) - σ)) := by gcongr
          _ = ((1 / 2 + η) - σ) * (-C_pf * X) := by ring
      have hint_lb : -C_pf * X * η ≤
          ∫ x in σ..(1 / 2 + η), (logDeriv riemannZeta ((x : ℂ) + (t : ℂ) * I)).re := by
        have hconst_int : ∫ _x in σ..(1 / 2 + η), (-C_pf * X) =
            ((1 / 2 + η) - σ) * (-C_pf * X) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
        have hle := intervalIntegral.integral_mono_on hσ_ge.le
          (intervalIntegrable_const (μ := MeasureTheory.volume))
          hcont_ld.intervalIntegrable hre_lb
        rw [hconst_int] at hle
        exact hmul_le.trans hle
      have htop_bd := hbound_above (1 / 2 + η) le_rfl
      have hlog_top : Real.log ‖riemannZeta (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
          (lam₀ - C_pf) * X * η :=
        (Real.log_le_log (norm_pos_iff.mpr (hζ_ne (1 / 2 + η) (by linarith))) htop_bd).trans_eq
          (Real.log_exp _)
      rw [← Real.exp_log (norm_pos_iff.mpr hζσ)]
      exact Real.exp_le_exp.mpr (by
        have hcalc : (lam₀ - C_pf) * X * η + C_pf * X * η = lam₀ * X * η := by ring
        linarith)

/-- Conditional Littlewood upper bound (`\label{lem:MV2}`, `\eqref{eq:lambdabd}`):
under `RiemannHypothesis`, there is an absolute constant `lam > 0` such that
`‖riemannZeta (σ + t * I)‖ ≤ Real.exp (lam * Real.log |t| / Real.log (Real.log |t|))`
uniformly for `10 ≤ |t|` and `1 / 2 - 2 / Real.log (Real.log |t|) ≤ σ`. -/
theorem exists_norm_riemannZeta_le_exp_div_log_log (hRH : RiemannHypothesis) :
    ∃ lam > 0, ∀ (σ t : ℝ), 10 ≤ |t| → 1 / 2 - 2 / Real.log (Real.log |t|) ≤ σ →
      ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        Real.exp (lam * Real.log |t| / Real.log (Real.log |t|)) := by
  obtain ⟨lam₀, hlam₀, hright⟩ := norm_riemannZeta_le_of_rh_right hRH
  obtain ⟨C_χ, hC_χ, hχ⟩ := chiFactor_one_sub_add_mul_I_asymptotic (1 / 2) 4
  have hcomp : ∃ M ≥ 2, ∀ (σ t : ℝ), -7 / 2 ≤ σ → σ ≤ 2 → 10 ≤ |t| → |t| ≤ 100 →
      ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤ M := by
    let K : Set (ℝ × ℝ) := Set.Icc (-7 / 2) 2 ×ˢ (Set.Icc (-100) (-10) ∪ Set.Icc 10 100)
    have hK_comp : IsCompact K :=
      isCompact_Icc.prod (isCompact_Icc.union isCompact_Icc)
    let f : ℝ × ℝ → ℂ := fun q ↦ (q.1 : ℂ) + (q.2 : ℂ) * I
    have hf : Continuous f := by fun_prop
    have hcont : ContinuousOn (fun p : ℝ × ℝ ↦
        ‖riemannZeta ((p.1 : ℂ) + (p.2 : ℂ) * I)‖) K := by
      intro p hp
      have hp1 : f p ≠ 1 := by
        intro h; have him := congrArg Complex.im h; simp [f] at him
        rcases hp.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      exact (((differentiableAt_riemannZeta hp1).continuousAt.comp
        (hf.continuousAt (x := p))).norm).continuousWithinAt
    rcases hK_comp.exists_bound_of_continuousOn hcont with ⟨M₀, hM₀⟩
    refine ⟨max M₀ 2, le_max_right M₀ 2, fun σ t hσ1 hσ2 ht1 ht2 ↦ ?_⟩
    have hmem : (σ, t) ∈ K := by
      refine ⟨⟨hσ1, hσ2⟩, ?_⟩
      rcases le_or_gt 0 t with ht0 | ht0
      · right; rw [abs_of_nonneg ht0] at ht1 ht2; exact ⟨ht1, ht2⟩
      · left; rw [abs_of_neg ht0] at ht1 ht2; exact ⟨by linarith, by linarith⟩
    have h0 := hM₀ (σ, t) hmem
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h0
    exact h0.trans (le_max_left M₀ 2)
  obtain ⟨M, hM2, hM_bd⟩ := hcomp
  have hM : 0 < M := by linarith
  have hlogM_pos : 0 < Real.log M := Real.log_pos (by linarith)
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hloglog10_pos : 0 < Real.log (Real.log 10) := by
    rw [Real.lt_log_iff_exp_lt hlog10_pos]
    have h2 : 1 < Real.log 10 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]
    linarith [Real.exp_zero]
  have hloglog100_pos : 0 < Real.log (Real.log 100) := by
    have : Real.log 10 ≤ Real.log 100 := Real.log_le_log (by norm_num) (by norm_num)
    exact lt_of_lt_of_le hloglog10_pos (Real.log_le_log hlog10_pos this)
  set lam_small : ℝ := Real.log M * Real.log (Real.log 100) / Real.log 10
  set lam_big : ℝ := lam₀ + 3 + Real.log (1 + C_χ)
  refine ⟨max (max lam_small lam_big) 1, by positivity, fun σ t ht hσ ↦ ?_⟩
  have hlogt_pos : 0 < Real.log |t| := Real.log_pos (by linarith)
  have hloglogt_pos : 0 < Real.log (Real.log |t|) := by
    have : Real.log 10 ≤ Real.log |t| := Real.log_le_log (by norm_num) ht
    exact lt_of_lt_of_le hloglog10_pos (Real.log_le_log hlog10_pos this)
  by_cases ht100 : |t| ≤ 100
  · have hM_le : M ≤ Real.exp (lam_small * Real.log |t| / Real.log (Real.log |t|)) := by
      rw [← Real.exp_log hM]
      refine Real.exp_le_exp.mpr ?_
      have h1 : Real.log 10 ≤ Real.log |t| := Real.log_le_log (by norm_num) ht
      have h2 : Real.log (Real.log |t|) ≤ Real.log (Real.log 100) :=
        Real.log_le_log hlogt_pos (Real.log_le_log (by linarith) ht100)
      dsimp [lam_small]
      calc Real.log M = Real.log M * (Real.log 10 * Real.log (Real.log |t|)) /
              (Real.log 10 * Real.log (Real.log |t|)) := by
              field_simp [hlog10_pos.ne', hloglogt_pos.ne']
        _ ≤ Real.log M * (Real.log |t| * Real.log (Real.log 100)) /
              (Real.log 10 * Real.log (Real.log |t|)) := by gcongr
        _ = Real.log M * Real.log (Real.log 100) / Real.log 10 * Real.log |t| /
              Real.log (Real.log |t|) := by ring
    have hM_final : M ≤
        Real.exp (max (max lam_small lam_big) 1 * Real.log |t| / Real.log (Real.log |t|)) :=
      hM_le.trans (Real.exp_le_exp.mpr (by
        have h1 : lam_small ≤ max (max lam_small lam_big) 1 :=
          (le_max_left _ _).trans (le_max_left _ _)
        gcongr))
    rcases le_or_gt σ 2 with hσ2 | hσ2
    · have hσ_lo : -7 / 2 ≤ σ := by
        have hloglog_ge : 1 / 2 ≤ Real.log (Real.log |t|) := by
          rw [Real.le_log_iff_exp_le hlogt_pos]
          have he_half : Real.exp (1 / 2 : ℝ) < 2 := by
            have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < 2 ^ 2 := by
              rw [← Real.rpow_natCast (Real.exp (1 / 2 : ℝ)) 2, ← Real.exp_mul]
              norm_num; linarith [Real.exp_one_lt_d9]
            nlinarith [Real.exp_pos (1 / 2 : ℝ)]
          have h2_le_log10 : (2 : ℝ) < Real.log 10 := by
            rw [Real.lt_log_iff_exp_lt (by norm_num)]
            have he2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
            rw [he2]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
          exact (he_half.trans h2_le_log10).le.trans (Real.log_le_log (by norm_num) ht)
        have : 2 / Real.log (Real.log |t|) ≤ 4 := by
          rw [div_le_iff₀ hloglogt_pos]; linarith
        linarith
      exact (hM_bd σ t hσ_lo hσ2 ht ht100).trans hM_final
    · have hle2 : ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤ 2 := by
        have h1 := RiemannZeta.norm_riemannZeta_le_one_add_inv
          (s := (σ : ℂ) + (t : ℂ) * I) (by simp; linarith)
        have : 1 / (((σ : ℂ) + (t : ℂ) * I).re - 1) ≤ 1 := by
          rw [div_le_one (by simp; linarith)]; simp; linarith
        linarith
      exact hle2.trans (hM2.trans hM_final)
  · push Not at ht100
    by_cases hσ_half : 1 / 2 ≤ σ
    · exact (hright σ t ht100.le hσ_half).trans (Real.exp_le_exp.mpr (by
        have h1 : lam₀ ≤ max (max lam_small lam_big) 1 := by
          have : lam₀ ≤ lam_big := by
            dsimp [lam_big]; linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + C_χ)]
          exact this.trans ((le_max_right _ _).trans (le_max_left _ _))
        gcongr))
    · push Not at hσ_half
      suffices hpos_t : ∀ u : ℝ, 100 ≤ u → 1 / 2 - 2 / Real.log (Real.log u) ≤ σ → σ < 1 / 2 →
          ‖riemannZeta ((σ : ℂ) + (u : ℂ) * I)‖ ≤
            Real.exp (max (max lam_small lam_big) 1 * Real.log u / Real.log (Real.log u)) by
        rcases le_or_gt 0 t with ht0 | ht0
        · rw [abs_of_nonneg ht0] at ht100 hσ ⊢
          exact hpos_t t ht100.le hσ hσ_half
        · rw [abs_of_neg ht0] at ht100 hσ ⊢
          have hconj : starRingEnd ℂ ((σ : ℂ) + ((-t : ℝ) : ℂ) * I) =
              (σ : ℂ) + (t : ℂ) * I := by simp
          have hzeta_conj : riemannZeta ((σ : ℂ) + (t : ℂ) * I) =
              starRingEnd ℂ (riemannZeta ((σ : ℂ) + ((-t : ℝ) : ℂ) * I)) := by
            rw [← hconj, riemannZeta_conj]
          rw [hzeta_conj, Complex.norm_conj]
          exact hpos_t (-t) ht100.le hσ hσ_half
      intro u hu hσ_lo hσ_hi
      set s : ℂ := (σ : ℂ) + (u : ℂ) * I
      have hs0 : s ≠ 0 := fun h ↦ by
        have hu0 : u = 0 := by simpa [s] using congrArg Complex.im h
        linarith
      have hs1 : ∀ n : ℕ, s ≠ (n : ℂ) + 1 := fun n h ↦ by
        have hu0 : u = 0 := by simpa [s] using congrArg Complex.im h
        linarith
      rw [riemannZeta_eq_riemannZeta_one_sub_mul_chiFactor hs0 hs1, norm_mul]
      have h1s_eq : 1 - s = ((1 - σ : ℝ) : ℂ) + ((-u : ℝ) : ℂ) * I := by
        simp only [s]; push_cast; ring
      have h1s_bd : ‖riemannZeta (1 - s)‖ ≤
          Real.exp (lam₀ * Real.log u / Real.log (Real.log u)) := by
        rw [h1s_eq]
        have h := hright (1 - σ) (-u) (by rw [abs_neg, abs_of_pos (by linarith)]; exact hu)
          (by linarith)
        rw [abs_neg, abs_of_pos (by linarith)] at h
        exact h
      have hlogu_pos : 0 < Real.log u := Real.log_pos (by linarith)
      have hloglogu_gt1 : 1 < Real.log (Real.log u) := by
        rw [Real.lt_log_iff_exp_lt hlogu_pos]
        have h4 : 4 < Real.log u := by
          rw [Real.lt_log_iff_exp_lt (by linarith)]
          have he4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
          have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
          have he2 : (Real.exp 1) ^ 2 < 9 := by nlinarith [Real.exp_pos 1]
          have he4' : (Real.exp 1) ^ 4 < 81 := by nlinarith [sq_nonneg (Real.exp 1)]
          rw [he4]; linarith
        linarith [Real.exp_one_lt_d9]
      have hχ_s : ‖PaperLib.RiemannZeta.chiFactor s‖ ≤ (1 + C_χ) *
          Real.exp (2 * Real.log u / Real.log (Real.log u)) := by
        have h1σ_lo : 1 / 2 ≤ 1 - σ := by linarith
        have h1σ_hi : 1 - σ ≤ 4 := by
          have : 2 / Real.log (Real.log u) ≤ 2 := div_le_self (by norm_num) hloglogu_gt1.le
          linarith
        have hχ1 := hχ (1 - σ) u h1σ_lo h1σ_hi (by linarith)
        have harg_eq : ((1 - (1 - σ) : ℝ) : ℂ) + (u : ℂ) * I = s := by
          simp only [s]; push_cast; ring
        rw [harg_eq, abs_of_pos (by linarith : 0 < u)] at hχ1
        set main : ℂ := Complex.exp ((Real.pi : ℂ) * I / 4) *
          Complex.exp (-(u : ℂ) * I *
            Complex.log ((u : ℂ) / (2 * (Real.pi : ℂ) * (Real.exp 1 : ℂ)))) *
          (((u / (2 * Real.pi) : ℝ) : ℂ) ^ ((1 - σ - 1 / 2 : ℝ) : ℂ))
        have hmain_norm : ‖main‖ = (u / (2 * Real.pi)) ^ (1 - σ - 1 / 2) := by
          dsimp [main]
          have harg_ofReal : (u : ℂ) / (2 * (Real.pi : ℂ) * (Real.exp 1 : ℂ)) =
              ((u / (2 * Real.pi * Real.exp 1) : ℝ) : ℂ) := by push_cast; ring
          rw [norm_mul, norm_mul,
            show (Real.pi : ℂ) * I / 4 = (((Real.pi / 4 : ℝ) : ℂ) * I) by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul, harg_ofReal,
            show -(u : ℂ) * I * Complex.log (((u / (2 * Real.pi * Real.exp 1) : ℝ) : ℂ)) =
              ((-(u * Real.log (u / (2 * Real.pi * Real.exp 1))) : ℝ) : ℂ) * I by
                rw [← Complex.ofReal_log (by positivity)]; push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul,
            Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
          simp
        have htri : ‖PaperLib.RiemannZeta.chiFactor s‖ ≤
            ‖PaperLib.RiemannZeta.chiFactor s - main‖ + ‖main‖ := by
          calc ‖PaperLib.RiemannZeta.chiFactor s‖
              = ‖(PaperLib.RiemannZeta.chiFactor s - main) + main‖ := by ring_nf
            _ ≤ ‖PaperLib.RiemannZeta.chiFactor s - main‖ + ‖main‖ := norm_add_le _ _
        have hχ_le : ‖PaperLib.RiemannZeta.chiFactor s‖ ≤
            (1 + C_χ * u⁻¹) * (u / (2 * Real.pi)) ^ (1 - σ - 1 / 2) := by
          calc ‖PaperLib.RiemannZeta.chiFactor s‖
              ≤ ‖PaperLib.RiemannZeta.chiFactor s - main‖ + ‖main‖ := htri
            _ ≤ C_χ * (u / (2 * Real.pi)) ^ (1 - σ - 1 / 2) * u⁻¹ +
                  (u / (2 * Real.pi)) ^ (1 - σ - 1 / 2) := add_le_add hχ1 hmain_norm.le
            _ = (1 + C_χ * u⁻¹) * (u / (2 * Real.pi)) ^ (1 - σ - 1 / 2) := by ring
        have hu_inv : C_χ * u⁻¹ ≤ C_χ := mul_le_of_le_one_right hC_χ.le
          (inv_le_one_of_one_le₀ (by linarith))
        have hpow_le : (u / (2 * Real.pi)) ^ (1 - σ - 1 / 2) ≤
            Real.exp (2 * Real.log u / Real.log (Real.log u)) := by
          have hexp_ge : 0 ≤ 1 - σ - 1 / 2 := by linarith
          have hbase_le : u / (2 * Real.pi) ≤ u := div_le_self (by linarith)
            (by linarith [Real.two_le_pi])
          calc (u / (2 * Real.pi)) ^ (1 - σ - 1 / 2)
              ≤ u ^ (1 - σ - 1 / 2) := Real.rpow_le_rpow (by positivity) hbase_le hexp_ge
            _ ≤ u ^ (2 / Real.log (Real.log u)) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
            _ = Real.exp (Real.log u * (2 / Real.log (Real.log u))) :=
                Real.rpow_def_of_pos (by linarith) _
            _ = Real.exp (2 * Real.log u / Real.log (Real.log u)) := by ring_nf
        calc ‖PaperLib.RiemannZeta.chiFactor s‖
            ≤ (1 + C_χ * u⁻¹) * (u / (2 * Real.pi)) ^ (1 - σ - 1 / 2) := hχ_le
          _ ≤ (1 + C_χ) * Real.exp (2 * Real.log u / Real.log (Real.log u)) := by gcongr
      calc ‖riemannZeta (1 - s)‖ * ‖PaperLib.RiemannZeta.chiFactor s‖
          ≤ Real.exp (lam₀ * Real.log u / Real.log (Real.log u)) *
              ((1 + C_χ) * Real.exp (2 * Real.log u / Real.log (Real.log u))) :=
            mul_le_mul h1s_bd hχ_s (norm_nonneg _) (Real.exp_pos _).le
        _ = (1 + C_χ) * (Real.exp (lam₀ * Real.log u / Real.log (Real.log u)) *
              Real.exp (2 * Real.log u / Real.log (Real.log u))) := by ring
        _ = Real.exp (Real.log (1 + C_χ)) *
              Real.exp ((lam₀ + 2) * Real.log u / Real.log (Real.log u)) := by
            rw [Real.exp_log (by positivity), ← Real.exp_add]; congr 1; ring_nf
        _ = Real.exp (Real.log (1 + C_χ) + (lam₀ + 2) * Real.log u / Real.log (Real.log u)) := by
            rw [← Real.exp_add]
        _ ≤ Real.exp (lam_big * Real.log u / Real.log (Real.log u)) := by
            refine Real.exp_le_exp.mpr ?_
            have h1 : 1 ≤ Real.log u / Real.log (Real.log u) :=
              (le_div_iff₀ (by positivity)).mpr (by linarith [Real.log_le_sub_one_of_pos hlogu_pos])
            have hlog_nn : 0 ≤ Real.log (1 + C_χ) := Real.log_nonneg (by linarith)
            have hmul : Real.log (1 + C_χ) ≤
                Real.log (1 + C_χ) * (Real.log u / Real.log (Real.log u)) := by
              simpa using mul_le_mul_of_nonneg_left h1 hlog_nn
            have hR : 0 ≤ Real.log u / Real.log (Real.log u) := by positivity
            have hmul2 : (lam₀ + 2) * Real.log u / Real.log (Real.log u) ≤
                (lam₀ + 3) * (Real.log u / Real.log (Real.log u)) := by
              rw [mul_div_assoc]
              exact mul_le_mul_of_nonneg_right (by linarith) hR
            calc Real.log (1 + C_χ) + (lam₀ + 2) * Real.log u / Real.log (Real.log u)
                ≤ Real.log (1 + C_χ) * (Real.log u / Real.log (Real.log u)) +
                    (lam₀ + 3) * (Real.log u / Real.log (Real.log u)) :=
                  add_le_add hmul hmul2
              _ = lam_big * Real.log u / Real.log (Real.log u) := by dsimp [lam_big]; ring
        _ ≤ Real.exp (max (max lam_small lam_big) 1 * Real.log u / Real.log (Real.log u)) := by
            refine Real.exp_le_exp.mpr ?_
            have h1 : lam_big ≤ max (max lam_small lam_big) 1 :=
              (le_max_right _ _).trans (le_max_left _ _)
            gcongr

/-- Conditional Littlewood bound on the shifted strip `ℜ_T` (`\eqref{eq:bigbound2}`):
under `RiemannHypothesis`, for any fixed `y : ℝ`, there is an absolute constant `lam > 0`
(independent of `y`) and a threshold `T₀(y) > 0` such that for all `Tbf ≥ T₀(y)` and all `s : ℂ`
with `1 / 2 - 1 / Real.log (Real.log Tbf) ≤ s.re` and
`(1 / 100) * Tbf ≤ |s.im| ≤ 100 * Tbf`, both `‖riemannZeta (s + y * I)‖ ≤ L ^ lam` and
`‖riemannZeta (s - y * I)‖ ≤ L ^ lam` hold, where
`L = Real.exp (Real.log Tbf / Real.log (Real.log Tbf))`. -/
theorem norm_riemannZeta_shift_le_rpow (hRH : RiemannHypothesis) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ y : ℝ, ∃ T₀ > 0, ∀ (Tbf : ℝ) (s : ℂ),
      T₀ ≤ Tbf → 1 / 2 - 1 / Real.log (Real.log Tbf) ≤ s.re →
      (1 / 100 : ℝ) * Tbf ≤ |s.im| → |s.im| ≤ 100 * Tbf →
      let L : ℝ := Real.exp (Real.log Tbf / Real.log (Real.log Tbf))
      ‖riemannZeta (s + (y : ℂ) * Complex.I)‖ ≤ L ^ lam ∧
      ‖riemannZeta (s - (y : ℂ) * Complex.I)‖ ≤ L ^ lam := by
  obtain ⟨lam₀, hlam₀, hbd⟩ := exists_norm_riemannZeta_le_exp_div_log_log hRH
  refine ⟨4 * lam₀, by positivity, fun y ↦ ?_⟩
  let T₀ : ℝ := max (Real.exp (Real.exp 4)) (200 * (|y| + 10))
  refine ⟨T₀, lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun Tbf s hT hsre hsim_lo hsim_hi ↦ ?_⟩
  dsimp only
  have hT_exp4 : Real.exp (Real.exp 4) ≤ Tbf := (le_max_left _ _).trans hT
  have hT_y : 200 * (|y| + 10) ≤ Tbf := (le_max_right _ _).trans hT
  have hT_pos : 0 < Tbf := lt_of_lt_of_le (by positivity) hT_y
  have hlogT_ge : Real.exp 4 ≤ Real.log Tbf :=
    (Real.le_log_iff_exp_le hT_pos).mpr hT_exp4
  have hlogT_gt10 : 16 < Real.log Tbf := by
    have he4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he2 : (4 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
    have he4' : (16 : ℝ) < (Real.exp 1) ^ 4 := by nlinarith
    rw [he4] at hlogT_ge; linarith
  have hT_40000 : 40000 ≤ Tbf := by
    have he4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he2 : (4 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
    have he4' : (16 : ℝ) < (Real.exp 1) ^ 4 := by nlinarith
    have h16 : Real.exp 16 ≤ Tbf :=
      (Real.exp_le_exp.mpr (by rw [he4]; linarith)).trans hT_exp4
    have he16 : Real.exp 16 = ((Real.exp 1) ^ 4) ^ 4 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    have he8 : (256 : ℝ) < ((Real.exp 1) ^ 4) ^ 2 := by nlinarith
    have he16' : (65536 : ℝ) < ((Real.exp 1) ^ 4) ^ 4 := by nlinarith
    rw [he16] at h16; linarith
  have hloglogT_ge4 : 4 ≤ Real.log (Real.log Tbf) :=
    (Real.le_log_iff_exp_le (by linarith)).mpr hlogT_ge
  have hshift : ∀ w : ℝ, |w| ≤ |y| →
      ‖riemannZeta (s + (w : ℂ) * I)‖ ≤
        (Real.exp (Real.log Tbf / Real.log (Real.log Tbf))) ^ (4 * lam₀) := by
    intro w hw
    have him_lo : (1 / 200 : ℝ) * Tbf ≤ |s.im + w| := by
      have : |s.im| - |w| ≤ |s.im + w| := by
        simpa [sub_eq_add_neg] using abs_sub_abs_le_abs_sub s.im (-w)
      linarith
    have him_hi : |s.im + w| ≤ 200 * Tbf := by
      linarith [abs_add_le s.im w]
    have him_ge10 : 10 ≤ |s.im + w| := by linarith [abs_nonneg y]
    have hlog_im_pos : 0 < Real.log |s.im + w| := Real.log_pos (by linarith)
    have hloglog_im_ge :
        (1 / 2 : ℝ) * Real.log (Real.log Tbf) ≤ Real.log (Real.log |s.im + w|) := by
      have hsq : Real.sqrt Tbf ≤ |s.im + w| := by
        have h1 : Real.sqrt Tbf ≤ (1 / 200 : ℝ) * Tbf := by
          have : Real.sqrt Tbf ≤ Real.sqrt (((1 / 200 : ℝ) * Tbf) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
          rwa [Real.sqrt_sq (by positivity)] at this
        linarith
      have h1 : (1 / 2 : ℝ) * Real.log Tbf ≤ Real.log |s.im + w| := by
        have := Real.log_le_log (Real.sqrt_pos.mpr hT_pos) hsq
        rw [Real.log_sqrt hT_pos.le] at this; linarith
      have h2 : Real.log ((1 / 2 : ℝ) * Real.log Tbf) ≤ Real.log (Real.log |s.im + w|) :=
        Real.log_le_log (by positivity) h1
      have h3 : Real.log ((1 / 2 : ℝ) * Real.log Tbf) =
          Real.log (Real.log Tbf) - Real.log 2 := by
        rw [one_div, inv_mul_eq_div, Real.log_div (by linarith) (by norm_num)]
      have h4 : Real.log 2 ≤ (1 / 2 : ℝ) * Real.log (Real.log Tbf) := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hloglog_im_pos : 0 < Real.log (Real.log |s.im + w|) := by linarith
    have hnum_le : Real.log |s.im + w| ≤ 2 * Real.log Tbf := by
      have hsq : |s.im + w| ≤ Tbf ^ 2 := by nlinarith
      calc Real.log |s.im + w| ≤ Real.log (Tbf ^ 2) := Real.log_le_log (by linarith) hsq
        _ = 2 * Real.log Tbf := by rw [Real.log_pow]; norm_num
    have hloglog_im_le :
        Real.log (Real.log |s.im + w|) ≤ 2 * Real.log (Real.log Tbf) := by
      have hsq_log : Real.log |s.im + w| ≤ (Real.log Tbf) ^ 2 := by nlinarith
      calc Real.log (Real.log |s.im + w|)
          ≤ Real.log ((Real.log Tbf) ^ 2) := Real.log_le_log hlog_im_pos hsq_log
        _ = 2 * Real.log (Real.log Tbf) := by rw [Real.log_pow]; norm_num
    have hre_cond : 1 / 2 - 2 / Real.log (Real.log |s.im + w|) ≤ s.re := by
      have : 1 / Real.log (Real.log Tbf) ≤ 2 / Real.log (Real.log |s.im + w|) := by
        rw [div_le_div_iff₀ (by linarith) hloglog_im_pos]
        linarith
      linarith
    have hzeta_eq : s + (w : ℂ) * I = ((s.re : ℂ) + ((s.im + w : ℝ) : ℂ) * I) := by
      apply Complex.ext <;> simp
    rw [hzeta_eq]
    refine (hbd s.re (s.im + w) him_ge10 hre_cond).trans ?_
    rw [← Real.exp_mul]
    refine Real.exp_le_exp.mpr ?_
    calc lam₀ * Real.log |s.im + w| / Real.log (Real.log |s.im + w|)
        ≤ lam₀ * (2 * Real.log Tbf) / ((1 / 2 : ℝ) * Real.log (Real.log Tbf)) :=
          div_le_div₀ (by positivity) (by gcongr) (by positivity) hloglog_im_ge
      _ = Real.log Tbf / Real.log (Real.log Tbf) * (4 * lam₀) := by ring
  exact ⟨hshift y le_rfl, by
    have heq : s - (y : ℂ) * I = s + ((-y : ℝ) : ℂ) * I := by push_cast; ring
    rw [heq]; exact hshift (-y) (by rw [abs_neg])⟩

end Papers.arxiv_2405_11084
