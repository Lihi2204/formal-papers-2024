module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seth Hardy, "Bounds for Exponential Sums
   With Random Multiplicative Coefficients", arXiv:2401.16256, https://arxiv.org/abs/2401.16256,
   DOI: https://doi.org/10.1093/imrn/rnae234. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_16256.LowerBound.FrequencySet

import PaperLib.NumberTheory.ArithmeticFunction.VaughanWooleyFactor
import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Chebyshev

/-!
# Conditional Variance and Covariance Estimates (`arXiv:2401.16256`, Section 2.3)

This module formalizes the deterministic conditional variance and covariance functionals over
large primes $N^{6/7} < p \le N$ and proves the asymptotic variance lower bounds and off-diagonal
covariance upper bounds from Section 2.3 (`main.tex:192-205, 219-262`) of Seth Hardy,
*Bounds for exponential sums with random multiplicative coefficients* (`arXiv:2401.16256`), for
both the Steinhaus and Rademacher models.

## Main declarations

- `Papers.arxiv_2401_16256.roughPrimesLB`: primes $N^{6/7} < p \le N$.
- `Papers.arxiv_2401_16256.steinhausCondCov`, `Papers.arxiv_2401_16256.rademacherCondCov`:
  deterministic conditional covariance functionals (`main.tex:194-205`).
- `Papers.arxiv_2401_16256.eventually_steinhausCondCov_self_ge`: Steinhaus variance lower bound
  `(2.3)` (`main.tex:220-243`).
- `Papers.arxiv_2401_16256.eventually_abs_steinhausCondCov_le`: Steinhaus off-diagonal
  covariance bound (`main.tex:246-260`).
- `Papers.arxiv_2401_16256.eventually_rademacherCondCov_self_ge`: Rademacher variance lower
  bound (`main.tex:243-246`).
- `Papers.arxiv_2401_16256.eventually_abs_rademacherCondCov_le`: Rademacher off-diagonal
  covariance bound (`main.tex:260-262`).

## Source correspondence

`main.tex` (`arXiv:2401.16256`):
- Section 2.1 (`main.tex:192-205`): `roughPrimesLB`, `steinhausCondCov`, `rademacherCondCov`.
- `\label{equ:2.3}` & Section 2.3 (`main.tex:219-262`): `eventually_steinhausCondCov_self_ge`,
  `eventually_abs_steinhausCondCov_le`, `eventually_rademacherCondCov_self_ge`,
  `eventually_abs_rademacherCondCov_le`.

## Formalization Notes

None.
-/

public section

open Finset Filter
open scoped BigOperators Topology

namespace Papers.arxiv_2401_16256

/-! ### 1. Conditional variance and covariance functionals (`main.tex:192-205`) -/

/-- Primes $p \in [1, N]$ satisfying $N^{6/7} < p$ (`main.tex:178, 194`). -/
noncomputable def roughPrimesLB (N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun p : ℕ ↦ p.Prime ∧ (N : ℝ) ^ (6 / 7 : ℝ) < (p : ℝ))

theorem roughPrimesLB_def (N : ℕ) :
    roughPrimesLB N =
      (Icc 1 N).filter (fun p : ℕ ↦ p.Prime ∧ (N : ℝ) ^ (6 / 7 : ℝ) < (p : ℝ)) := by
  rfl

/-- Steinhaus conditional covariance functional at $(\theta_1, \theta_2)$ for fixed smooth
realization $w$ (`main.tex:194-200`). -/
noncomputable def steinhausCondCov (w : ℕ → ℂ) (N : ℕ) (θ₁ θ₂ : ℝ) : ℝ :=
  (1 / (2 * (N : ℝ))) * ∑ p ∈ roughPrimesLB N,
    ((∑ m ∈ Icc 1 (N / p), w m * CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * θ₁)) *
      starRingEnd ℂ
        (∑ m ∈ Icc 1 (N / p), w m * CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * θ₂))).re

theorem steinhausCondCov_def (w : ℕ → ℂ) (N : ℕ) (θ₁ θ₂ : ℝ) :
    steinhausCondCov w N θ₁ θ₂ =
      (1 / (2 * (N : ℝ))) * ∑ p ∈ roughPrimesLB N,
        ((∑ m ∈ Icc 1 (N / p), w m * CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * θ₁)) *
          starRingEnd ℂ
            (∑ m ∈ Icc 1 (N / p), w m * CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * θ₂))).re := by
  rfl

theorem steinhausCondCov_self (w : ℕ → ℂ) (N : ℕ) (θ : ℝ) :
    steinhausCondCov w N θ θ =
      (1 / (2 * (N : ℝ))) * ∑ p ∈ roughPrimesLB N,
        ‖∑ m ∈ Icc 1 (N / p), w m * CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * θ)‖ ^ 2 := by
  rw [steinhausCondCov_def]
  congr 1; refine sum_congr rfl fun p _ ↦ ?_
  have h := Complex.mul_conj'
    (∑ m ∈ Icc 1 (N / p), w m * CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * θ))
  rw [← Complex.ofReal_pow] at h
  exact (congrArg Complex.re h).trans (Complex.ofReal_re _)

/-- Rademacher conditional covariance functional at $(\theta_1, \theta_2)$ for fixed smooth
realization $w$ (`main.tex:202-204`). -/
noncomputable def rademacherCondCov (w : ℕ → ℂ) (N : ℕ) (θ₁ θ₂ : ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ p ∈ roughPrimesLB N,
    (∑ m ∈ Icc 1 (N / p), w m * CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * θ₁)).re *
      (∑ m ∈ Icc 1 (N / p), w m * CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * θ₂)).re

theorem rademacherCondCov_def (w : ℕ → ℂ) (N : ℕ) (θ₁ θ₂ : ℝ) :
    rademacherCondCov w N θ₁ θ₂ =
      (1 / (N : ℝ)) * ∑ p ∈ roughPrimesLB N,
        (∑ m ∈ Icc 1 (N / p), w m * CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * θ₁)).re *
          (∑ m ∈ Icc 1 (N / p), w m * CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * θ₂)).re := by
  rfl

theorem rademacherCondCov_self (w : ℕ → ℂ) (N : ℕ) (θ : ℝ) :
    rademacherCondCov w N θ θ =
      (1 / (N : ℝ)) * ∑ p ∈ roughPrimesLB N,
        ((∑ m ∈ Icc 1 (N / p), w m * CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * θ)).re) ^ 2 := by
  rw [rademacherCondCov_def]; congr 1; exact sum_congr rfl fun _ _ ↦ (sq _).symm

private noncomputable def plusCondCov (w : ℕ → ℂ) (N : ℕ) (θ₁ θ₂ : ℝ) : ℝ :=
  (1 / (2 * (N : ℝ))) * ∑ p ∈ roughPrimesLB N,
    ((∑ m ∈ Icc 1 (N / p), w m * CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * θ₁)) *
      (∑ m ∈ Icc 1 (N / p), w m * CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * θ₂))).re

private lemma rademacherCondCov_eq_add_plusCondCov (w : ℕ → ℂ) (N : ℕ) (θ₁ θ₂ : ℝ) :
    rademacherCondCov w N θ₁ θ₂ = steinhausCondCov w N θ₁ θ₂ + plusCondCov w N θ₁ θ₂ := by
  rw [rademacherCondCov_def, steinhausCondCov_def]; dsimp [plusCondCov]
  have hre (z₁ z₂ : ℂ) : z₁.re * z₂.re = ((z₁ * starRingEnd ℂ z₂).re + (z₁ * z₂).re) / 2 := by
    simp [Complex.mul_re]
  simp_rw [hre]; rw [← sum_div, sum_add_distrib]; ring

/-! ### 2. Summation swap and unified oscillatory bilinear bound -/

private lemma le_floor_rpow_one_seven {N p m : ℕ} (hp : p ∈ roughPrimesLB N)
    (hm : m ∈ Icc 1 (N / p)) : m ≤ ⌊(N : ℝ) ^ (1 / 7 : ℝ)⌋₊ := by
  rcases Finset.mem_filter.mp hp with ⟨hp_icc, hpp, hp_lo⟩
  rcases mem_Icc.mp hm with ⟨hm1, hm_hi⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) :=
    Nat.cast_pos.mpr ((mem_Icc.mp hp_icc).1.trans (mem_Icc.mp hp_icc).2)
  have hmp : (m : ℝ) * (p : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Nat.le_div_iff_mul_le hpp.pos).mp hm_hi
  have hsplit : (N : ℝ) = (N : ℝ) ^ (1 / 7 : ℝ) * (N : ℝ) ^ (6 / 7 : ℝ) := by
    rw [← Real.rpow_add hN_pos]; norm_num
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hm_lt : (m : ℝ) < (N : ℝ) ^ (1 / 7 : ℝ) := by
    have h1 : (m : ℝ) * (N : ℝ) ^ (6 / 7 : ℝ) < (N : ℝ) ^ (1 / 7 : ℝ) * (N : ℝ) ^ (6 / 7 : ℝ) :=
      (mul_lt_mul_of_pos_left hp_lo hm_pos).trans_le (hmp.trans_eq hsplit)
    exact lt_of_mul_lt_mul_right h1 (by positivity)
  exact Nat.le_floor hm_lt.le

private lemma filter_roughPrimesLB_eq_Icc {N m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    (roughPrimesLB N).filter (fun p ↦ m₁ ≤ N / p ∧ m₂ ≤ N / p) =
      (Icc (⌊(N : ℝ) ^ (6 / 7 : ℝ)⌋₊ + 1) (min (N / m₁) (N / m₂))).filter Nat.Prime := by
  ext p; simp only [roughPrimesLB_def, Finset.mem_filter, mem_Icc, le_min_iff]
  refine ⟨fun ⟨⟨⟨hp1, hpN⟩, hpp, hp_gt⟩, h1, h2⟩ ↦ ?_, fun ⟨⟨hlo, h1, h2⟩, hpp⟩ ↦ ?_⟩
  · have hfl : ⌊(N : ℝ) ^ (6 / 7 : ℝ)⌋₊ < p := (Nat.floor_lt (by positivity)).mpr hp_gt
    have hp_pos : 0 < p := hpp.pos
    have hm1_p : p ≤ N / m₁ :=
      (Nat.le_div_iff_mul_le hm₁).mpr (mul_comm p m₁ ▸ (Nat.le_div_iff_mul_le hp_pos).mp h1)
    have hm2_p : p ≤ N / m₂ :=
      (Nat.le_div_iff_mul_le hm₂).mpr (mul_comm p m₂ ▸ (Nat.le_div_iff_mul_le hp_pos).mp h2)
    exact ⟨⟨by omega, hm1_p, hm2_p⟩, hpp⟩
  · have hp_pos : 0 < p := hpp.pos
    have hpN : p ≤ N := h1.trans (Nat.div_le_self N m₁)
    have hp_gt : (N : ℝ) ^ (6 / 7 : ℝ) < (p : ℝ) :=
      (Nat.floor_lt (by positivity)).mp (by omega)
    have h1' : m₁ ≤ N / p :=
      (Nat.le_div_iff_mul_le hp_pos).mpr (mul_comm m₁ p ▸ (Nat.le_div_iff_mul_le hm₁).mp h1)
    have h2' : m₂ ≤ N / p :=
      (Nat.le_div_iff_mul_le hp_pos).mpr (mul_comm m₂ p ▸ (Nat.le_div_iff_mul_le hm₂).mp h2)
    exact ⟨⟨⟨by omega, hpN⟩, hpp, hp_gt⟩, h1', h2'⟩

private lemma bilinearPrimeSum_eq_swap (g₁ g₂ : ℕ → ℂ) (N : ℕ) (α₁ α₂ : ℝ) :
    ∑ p ∈ roughPrimesLB N,
      (∑ m₁ ∈ Icc 1 (N / p), g₁ m₁ * CircleMethod.stdExp ((m₁ : ℝ) * (p : ℝ) * α₁)) *
        (∑ m₂ ∈ Icc 1 (N / p), g₂ m₂ * CircleMethod.stdExp ((m₂ : ℝ) * (p : ℝ) * α₂)) =
    ∑ x ∈ Icc 1 ⌊(N : ℝ) ^ (1 / 7 : ℝ)⌋₊ ×ˢ Icc 1 ⌊(N : ℝ) ^ (1 / 7 : ℝ)⌋₊,
      g₁ x.1 * g₂ x.2 *
        ∑ p ∈ (Icc (⌊(N : ℝ) ^ (6 / 7 : ℝ)⌋₊ + 1) (min (N / x.1) (N / x.2))).filter Nat.Prime,
          CircleMethod.stdExp ((p : ℝ) * ((x.1 : ℝ) * α₁ + (x.2 : ℝ) * α₂)) := by
  let M₇ := ⌊(N : ℝ) ^ (1 / 7 : ℝ)⌋₊
  have hp_term : ∀ p ∈ roughPrimesLB N,
      (∑ m₁ ∈ Icc 1 (N / p), g₁ m₁ * CircleMethod.stdExp ((m₁ : ℝ) * (p : ℝ) * α₁)) *
        (∑ m₂ ∈ Icc 1 (N / p), g₂ m₂ * CircleMethod.stdExp ((m₂ : ℝ) * (p : ℝ) * α₂)) =
      ∑ x ∈ Icc 1 M₇ ×ˢ Icc 1 M₇,
        if x.1 ≤ N / p ∧ x.2 ≤ N / p then
          g₁ x.1 * g₂ x.2 * CircleMethod.stdExp ((p : ℝ) * ((x.1 : ℝ) * α₁ + (x.2 : ℝ) * α₂))
        else 0 := fun p hp ↦ by
    have hIcc : Icc 1 (N / p) = (Icc 1 M₇).filter (· ≤ N / p) := by
      ext m; simp only [Finset.mem_filter, mem_Icc]
      exact ⟨fun hm ↦ ⟨⟨hm.1, le_floor_rpow_one_seven hp (mem_Icc.mpr hm)⟩, hm.2⟩,
        fun ⟨⟨hm1, _⟩, hm2⟩ ↦ ⟨hm1, hm2⟩⟩
    have hprod_eq : Icc 1 (N / p) ×ˢ Icc 1 (N / p) =
        (Icc 1 M₇ ×ˢ Icc 1 M₇).filter (fun x ↦ x.1 ≤ N / p ∧ x.2 ≤ N / p) := by
      ext ⟨m₁, m₂⟩; rw [hIcc]; simp only [mem_product, Finset.mem_filter]; tauto
    rw [sum_mul]; simp_rw [mul_sum]; rw [← sum_product', hprod_eq, sum_filter]
    refine sum_congr rfl fun x _ ↦ ?_
    split_ifs with hx
    · rw [show g₁ x.1 * CircleMethod.stdExp ((x.1 : ℝ) * (p : ℝ) * α₁) *
          (g₂ x.2 * CircleMethod.stdExp ((x.2 : ℝ) * (p : ℝ) * α₂)) =
        g₁ x.1 * g₂ x.2 * (CircleMethod.stdExp ((x.1 : ℝ) * (p : ℝ) * α₁) *
          CircleMethod.stdExp ((x.2 : ℝ) * (p : ℝ) * α₂)) by ring,
        ← CircleMethod.stdExp_add]
      congr 2; ring
    · rfl
  rw [sum_congr rfl hp_term, sum_comm]
  refine sum_congr rfl fun x hx ↦ ?_
  rcases mem_product.mp hx with ⟨hx1, hx2⟩
  rw [← sum_filter, filter_roughPrimesLB_eq_Icc (mem_Icc.mp hx1).1 (mem_Icc.mp hx2).1, mul_sum]

private noncomputable def oscErr (N : ℕ) : ℝ :=
  608 * (1 + Real.log (N : ℝ)) ^ 4 / (N : ℝ) ^ (1 / 35 : ℝ)

private lemma tendsto_oscErr_zero : Tendsto oscErr atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ 1 / x ^ (1 / 140 : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))
  have h2 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 / 140 : ℝ)) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 140)).tendsto_div_nhds_zero
  have hsum : Tendsto (fun x : ℝ ↦ (1 + Real.log x) / x ^ (1 / 140 : ℝ)) atTop (nhds 0) := by
    simpa [add_div] using h1.add h2
  have hpow4 : Tendsto (fun x : ℝ ↦ ((1 + Real.log x) / x ^ (1 / 140 : ℝ)) ^ 4) atTop (nhds 0) := by
    simpa using hsum.pow 4
  have hev : (fun x : ℝ ↦ 608 * ((1 + Real.log x) / x ^ (1 / 140 : ℝ)) ^ 4) =ᶠ[atTop]
      fun x : ℝ ↦ 608 * (1 + Real.log x) ^ 4 / x ^ (1 / 35 : ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [div_pow, ← Real.rpow_natCast (x ^ _) 4, ← Real.rpow_mul hx.le]
    norm_num; ring
  rw [show (0 : ℝ) = 608 * 0 by norm_num]
  exact ((hpow4.const_mul 608).congr' hev).comp tendsto_natCast_atTop_atTop

/-! ### 3. Off-diagonal and covariance bounds via `norm_oscBilinear_prime_stdExp_le` -/

private lemma eventually_osc_params :
    ∀ᶠ N : ℕ in atTop, 4 ≤ N ∧ 2 ≤ ⌊(N : ℝ) ^ (6 / 7 : ℝ)⌋₊ ∧
      (∀ p ∈ freqPrimes N, (N : ℝ) ^ (1 / 7 : ℝ) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp 16 * (N : ℝ) ^ (1 / 7 : ℝ)) ∧
      2 * Real.exp 16 * (N : ℝ) ^ (2 / 7 : ℝ) < (bertrandPrimeQ N : ℝ) := by
  have ht67 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (6 / 7 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have htr : Tendsto (fun N : ℕ ↦ 2 * Real.exp 16 / (N : ℝ) ^ (3 / 14 : ℝ)) atTop (nhds 0) :=
    (tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))).comp
      tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 4, ht67.eventually_ge_atTop 2,
    eventually_mem_freqPrimes_bounds, eventually_bertrandPrimeQ_spec,
    htr.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with N hN4 h67 hp_bd hq hsmall
  refine ⟨hN4, Nat.le_floor h67, hp_bd, ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hrpow : (N : ℝ) ^ (2 / 7 : ℝ) * (N : ℝ) ^ (3 / 14 : ℝ) = Real.sqrt (N : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hN_pos]; norm_num
  have hlt := (div_lt_one (Real.rpow_pos_of_pos hN_pos _)).mp hsmall
  have hlt_sq : 2 * Real.exp 16 * (N : ℝ) ^ (2 / 7 : ℝ) < Real.sqrt (N : ℝ) := by
    nlinarith [Real.rpow_pos_of_pos hN_pos (2 / 7 : ℝ)]
  exact hlt_sq.trans_le hq.2.1

private lemma star_sum_stdExp_div (w : ℕ → ℂ) (N p p₂ q : ℕ) :
    starRingEnd ℂ (∑ m ∈ Icc 1 (N / p),
        w m * CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * ((p₂ : ℝ) / (q : ℝ)))) =
      ∑ m ∈ Icc 1 (N / p), starRingEnd ℂ (w m) *
        CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * (-((p₂ : ℝ) / (q : ℝ)))) := by
  rw [map_sum]; refine sum_congr rfl fun m _ ↦ ?_
  rw [map_mul]; change starRingEnd ℂ (w m) * star (CircleMethod.stdExp _) = _
  rw [CircleMethod.star_stdExp]; congr 2; ring

private lemma norm_w_le_one_of_mem_M7 {N m : ℕ} (hN : 1 ≤ N) {w : ℕ → ℂ}
    (hw : ∀ k ∈ Icc 1 N, ‖w k‖ ≤ 1) (hm : m ∈ Icc 1 ⌊(N : ℝ) ^ (1 / 7 : ℝ)⌋₊) :
    ‖w m‖ ≤ 1 := by
  have hM₇ : ⌊(N : ℝ) ^ (1 / 7 : ℝ)⌋₊ ≤ N := Nat.floor_le_of_le <|
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN)
      (by norm_num)).trans_eq (Real.rpow_one _)
  exact hw m (mem_Icc.mpr ⟨(mem_Icc.mp hm).1, (mem_Icc.mp hm).2.trans hM₇⟩)

private lemma abs_plusCondCov_le_oscErr {N : ℕ} (hN4 : 4 ≤ N)
    (hL2 : 2 ≤ ⌊(N : ℝ) ^ (6 / 7 : ℝ)⌋₊)
    (hp_bd : ∀ p ∈ freqPrimes N, (N : ℝ) ^ (1 / 7 : ℝ) < (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp 16 * (N : ℝ) ^ (1 / 7 : ℝ))
    (hq : 2 * Real.exp 16 * (N : ℝ) ^ (2 / 7 : ℝ) < (bertrandPrimeQ N : ℝ))
    {w : ℕ → ℂ} (hw : ∀ m ∈ Icc 1 N, ‖w m‖ ≤ 1)
    {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ∈ freqSetA N) (hθ₂ : θ₂ ∈ freqSetA N) :
    |plusCondCov w N θ₁ θ₂| ≤ oscErr N := by
  rcases mem_freqSetA_iff.mp hθ₁ with ⟨p₁, hp₁, rfl⟩
  rcases mem_freqSetA_iff.mp hθ₂ with ⟨p₂, hp₂, rfl⟩
  set q := bertrandPrimeQ N
  dsimp [plusCondCov]
  rw [← Complex.re_sum, bilinearPrimeSum_eq_swap]
  have hrew (x : ℕ × ℕ) (p : ℕ) :
      CircleMethod.stdExp ((p : ℝ) *
          ((x.1 : ℝ) * ((p₁ : ℝ) / (q : ℝ)) + (x.2 : ℝ) * ((p₂ : ℝ) / (q : ℝ)))) =
        CircleMethod.stdExp ((p : ℝ) *
          ((((x.1 : ℤ) * (p₁ : ℤ) + 1 * ((x.2 : ℤ) * (p₂ : ℤ)) : ℤ) : ℝ) / (q : ℝ))) := by
    congr 1; push_cast; ring
  simp_rw [hrew]
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * (N : ℝ)))]
  refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)).trans ?_
  refine norm_oscBilinear_prime_stdExp_le hN4 hL2 Subset.rfl (fun x ↦ w x.1 * w x.2)
    (fun x hx ↦ ?_) (fun x ↦ (x.1 : ℤ) * (p₁ : ℤ) + 1 * ((x.2 : ℤ) * (p₂ : ℤ))) (fun x hx ↦ ?_)
  · rcases mem_product.mp hx with ⟨hx1, hx2⟩
    rw [norm_mul]
    exact (mul_le_mul (norm_w_le_one_of_mem_M7 (by omega) hw hx1)
      (norm_w_le_one_of_mem_M7 (by omega) hw hx2) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · rcases mem_product.mp hx with ⟨hx1, hx2⟩
    have hx1_pos : 1 ≤ x.1 := (mem_Icc.mp hx1).1
    have hp₁_pos : 0 < p₁ := (prime_of_mem_freqPrimes hp₁).pos
    exact ⟨by positivity, natAbs_mul_add_lt_bertrandPrimeQ (Or.inl rfl) (mem_Icc.mp hx1).2
      (mem_Icc.mp hx2).2 (hp_bd p₁ hp₁).2 (hp_bd p₂ hp₂).2 hq⟩

/-- **Steinhaus off-diagonal covariance bound** (`main.tex:246-260`):
for every $\varepsilon > 0$, eventually for all $w$ with $\|w(m)\| \le 1$ on $[1, N]$ and all
distinct $\theta_1, \theta_2 \in \mathcal{A}$, $|\mathrm{steinhausCondCov}(w, N, \theta_1,
\theta_2)| \le \varepsilon$. -/
theorem eventually_abs_steinhausCondCov_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ w : ℕ → ℂ, (∀ m ∈ Icc 1 N, ‖w m‖ ≤ 1) →
      ∀ θ₁ ∈ freqSetA N, ∀ θ₂ ∈ freqSetA N, θ₁ ≠ θ₂ →
        |steinhausCondCov w N θ₁ θ₂| ≤ ε := by
  filter_upwards [eventually_osc_params,
    tendsto_oscErr_zero.eventually (gt_mem_nhds hε)] with N ⟨hN4, hL2, hp_bd, hq⟩ herr
    w hw θ₁ hθ₁ θ₂ hθ₂ hne
  rcases mem_freqSetA_iff.mp hθ₁ with ⟨p₁, hp₁, rfl⟩
  rcases mem_freqSetA_iff.mp hθ₂ with ⟨p₂, hp₂, rfl⟩
  have hp_ne : p₁ ≠ p₂ := fun h ↦ hne (by rw [h])
  set q := bertrandPrimeQ N
  rw [steinhausCondCov_def, ← Complex.re_sum,
    sum_congr rfl fun p _ ↦ by rw [star_sum_stdExp_div w N p p₂ q], bilinearPrimeSum_eq_swap]
  have hrew (x : ℕ × ℕ) (p : ℕ) :
      CircleMethod.stdExp ((p : ℝ) *
          ((x.1 : ℝ) * ((p₁ : ℝ) / (q : ℝ)) + (x.2 : ℝ) * (-((p₂ : ℝ) / (q : ℝ))))) =
        CircleMethod.stdExp ((p : ℝ) *
          ((((x.1 : ℤ) * (p₁ : ℤ) + (-1) * ((x.2 : ℤ) * (p₂ : ℤ)) : ℤ) : ℝ) / (q : ℝ))) := by
    congr 1; push_cast; ring
  simp_rw [hrew]
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * (N : ℝ)))]
  refine ((mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)).trans ?_).trans
    herr.le
  refine norm_oscBilinear_prime_stdExp_le hN4 hL2 Subset.rfl
    (fun x ↦ w x.1 * starRingEnd ℂ (w x.2)) (fun x hx ↦ ?_)
    (fun x ↦ (x.1 : ℤ) * (p₁ : ℤ) + (-1) * ((x.2 : ℤ) * (p₂ : ℤ))) (fun x hx ↦ ?_)
  · rcases mem_product.mp hx with ⟨hx1, hx2⟩
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_mul (norm_w_le_one_of_mem_M7 (by omega) hw hx1)
      (norm_w_le_one_of_mem_M7 (by omega) hw hx2) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · rcases mem_product.mp hx with ⟨hx1, hx2⟩
    refine ⟨fun hzero ↦ ?_, natAbs_mul_add_lt_bertrandPrimeQ (Or.inr rfl) (mem_Icc.mp hx1).2
      (mem_Icc.mp hx2).2 (hp_bd p₁ hp₁).2 (hp_bd p₂ hp₂).2 hq⟩
    have hmul_eq : x.1 * p₁ = x.2 * p₂ := by
      exact_mod_cast (show (x.1 : ℤ) * p₁ = x.2 * p₂ by omega)
    have hcop_p : Nat.Coprime p₁ p₂ :=
      (Nat.coprime_primes (prime_of_mem_freqPrimes hp₁) (prime_of_mem_freqPrimes hp₂)).mpr hp_ne
    have hdvd : p₁ ∣ x.2 := hcop_p.dvd_of_dvd_mul_right ⟨x.1, by linarith⟩
    have hp₁_le : p₁ ≤ x.2 := Nat.le_of_dvd (mem_Icc.mp hx2).1 hdvd
    have hx2_lt : (x.2 : ℝ) < (p₁ : ℝ) :=
      ((Nat.cast_le.mpr (mem_Icc.mp hx2).2).trans (Nat.floor_le (by positivity))).trans_lt
        (hp_bd p₁ hp₁).1
    exact absurd (Nat.cast_le.mpr hp₁_le) (not_le.mpr hx2_lt)

/-- **Rademacher off-diagonal covariance bound** (`main.tex:260-262`):
for every $\varepsilon > 0$, eventually for all $w$ with $\|w(m)\| \le 1$ on $[1, N]$ and all
distinct $\theta_1, \theta_2 \in \mathcal{A}$, $|\mathrm{rademacherCondCov}(w, N, \theta_1,
\theta_2)| \le \varepsilon$. -/
theorem eventually_abs_rademacherCondCov_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ w : ℕ → ℂ, (∀ m ∈ Icc 1 N, ‖w m‖ ≤ 1) →
      ∀ θ₁ ∈ freqSetA N, ∀ θ₂ ∈ freqSetA N, θ₁ ≠ θ₂ →
        |rademacherCondCov w N θ₁ θ₂| ≤ ε := by
  filter_upwards [eventually_abs_steinhausCondCov_le (half_pos hε), eventually_osc_params,
    tendsto_oscErr_zero.eventually (gt_mem_nhds (half_pos hε))] with N hst ⟨hN4, hL2, hp_bd, hq⟩
    herr w hw θ₁ hθ₁ θ₂ hθ₂ hne
  rw [rademacherCondCov_eq_add_plusCondCov]
  exact (abs_add_le _ _).trans
    ((add_le_add (hst w hw θ₁ hθ₁ θ₂ hθ₂ hne)
      ((abs_plusCondCov_le_oscErr hN4 hL2 hp_bd hq hw hθ₁ hθ₂).trans herr.le)).trans_eq
      (add_halves ε))

/-! ### 4. Diagonal Mertens lower bounds and variance estimates (`(2.3)`, `main.tex:220-246`) -/

private lemma abs_steinhausCondCov_self_sub_diag_le {N : ℕ} (hN4 : 4 ≤ N)
    (hL2 : 2 ≤ ⌊(N : ℝ) ^ (6 / 7 : ℝ)⌋₊)
    (hp_bd : ∀ p ∈ freqPrimes N, (N : ℝ) ^ (1 / 7 : ℝ) < (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp 16 * (N : ℝ) ^ (1 / 7 : ℝ))
    (hq : 2 * Real.exp 16 * (N : ℝ) ^ (2 / 7 : ℝ) < (bertrandPrimeQ N : ℝ))
    {w : ℕ → ℂ} (hw : ∀ m ∈ Icc 1 N, ‖w m‖ ≤ 1)
    {θ : ℝ} (hθ : θ ∈ freqSetA N) :
    |steinhausCondCov w N θ θ -
        (1 / (2 * (N : ℝ))) * ∑ p ∈ roughPrimesLB N, ∑ m ∈ Icc 1 (N / p), ‖w m‖ ^ 2| ≤
      oscErr N := by
  rcases mem_freqSetA_iff.mp hθ with ⟨p₁, hp₁, rfl⟩
  set M₇ := ⌊(N : ℝ) ^ (1 / 7 : ℝ)⌋₊
  set q := bertrandPrimeQ N
  let OD := (Icc 1 M₇ ×ˢ Icc 1 M₇).filter (fun x ↦ x.1 ≠ x.2)
  have hdiff : steinhausCondCov w N ((p₁ : ℝ) / (q : ℝ)) ((p₁ : ℝ) / (q : ℝ)) -
        (1 / (2 * (N : ℝ))) * ∑ p ∈ roughPrimesLB N, ∑ m ∈ Icc 1 (N / p), ‖w m‖ ^ 2 =
      (1 / (2 * (N : ℝ))) *
        (∑ x ∈ OD, (w x.1 * starRingEnd ℂ (w x.2)) *
          ∑ p ∈ (Icc (⌊(N : ℝ) ^ (6 / 7 : ℝ)⌋₊ + 1) (min (N / x.1) (N / x.2))).filter Nat.Prime,
            CircleMethod.stdExp ((p : ℝ) *
              ((((x.1 : ℤ) * (p₁ : ℤ) + (-1) * ((x.2 : ℤ) * (p₁ : ℤ)) : ℤ) : ℝ) /
                (q : ℝ)))).re := by
    rw [steinhausCondCov_def, ← mul_sub, ← Complex.re_sum,
      sum_congr rfl fun p _ ↦ by rw [star_sum_stdExp_div w N p p₁ q], bilinearPrimeSum_eq_swap]
    rw [← sum_filter_add_sum_filter_not (Icc 1 M₇ ×ˢ Icc 1 M₇) (fun x : ℕ × ℕ ↦ x.1 = x.2),
      Complex.add_re]
    have hdiag_eq : (∑ x ∈ (Icc 1 M₇ ×ˢ Icc 1 M₇).filter (fun x : ℕ × ℕ ↦ x.1 = x.2),
        w x.1 * starRingEnd ℂ (w x.2) *
          ∑ p ∈ (Icc (⌊(N : ℝ) ^ (6 / 7 : ℝ)⌋₊ + 1) (min (N / x.1) (N / x.2))).filter Nat.Prime,
            CircleMethod.stdExp ((p : ℝ) *
              ((x.1 : ℝ) * ((p₁ : ℝ) / (q : ℝ)) + (x.2 : ℝ) * (-((p₁ : ℝ) / (q : ℝ)))))).re =
        ∑ p ∈ roughPrimesLB N, ∑ m ∈ Icc 1 (N / p), ‖w m‖ ^ 2 := by
      have himg : (Icc 1 M₇ ×ˢ Icc 1 M₇).filter (fun x : ℕ × ℕ ↦ x.1 = x.2) =
          (Icc 1 M₇).image (fun m ↦ (m, m)) := by
        ext ⟨m₁, m₂⟩; simp only [Finset.mem_filter, mem_product, mem_image, Prod.mk.injEq]
        exact ⟨fun ⟨⟨h1, _⟩, h⟩ ↦ ⟨m₁, h1, rfl, h⟩,
          by rintro ⟨m, hm, rfl, rfl⟩; exact ⟨⟨hm, hm⟩, rfl⟩⟩
      rw [himg, sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1), Complex.re_sum]
      have hm_eq : ∀ m ∈ Icc 1 M₇,
          (w m * starRingEnd ℂ (w m) *
            ∑ p ∈ (Icc (⌊(N : ℝ) ^ (6 / 7 : ℝ)⌋₊ + 1) (min (N / m) (N / m))).filter Nat.Prime,
              CircleMethod.stdExp ((p : ℝ) *
                ((m : ℝ) * ((p₁ : ℝ) / (q : ℝ)) + (m : ℝ) * (-((p₁ : ℝ) / (q : ℝ)))))).re =
            ∑ p ∈ roughPrimesLB N, if m ≤ N / p then ‖w m‖ ^ 2 else 0 := fun m hm ↦ by
        have hexp0 : ∀ p : ℕ, CircleMethod.stdExp ((p : ℝ) *
            ((m : ℝ) * ((p₁ : ℝ) / (q : ℝ)) + (m : ℝ) * (-((p₁ : ℝ) / (q : ℝ))))) = 1 :=
          fun p ↦ by
            rw [show (p : ℝ) * ((m : ℝ) * ((p₁ : ℝ) / (q : ℝ)) +
                  (m : ℝ) * (-((p₁ : ℝ) / (q : ℝ)))) = 0 by ring,
              CircleMethod.stdExp_zero]
        have hmul_conj : w m * starRingEnd ℂ (w m) = ((‖w m‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.ofReal_pow, Complex.mul_conj']
        rw [sum_congr rfl fun p _ ↦ hexp0 p,
          ← filter_roughPrimesLB_eq_Icc (mem_Icc.mp hm).1 (mem_Icc.mp hm).1,
          show (roughPrimesLB N).filter (fun p ↦ m ≤ N / p ∧ m ≤ N / p) =
            (roughPrimesLB N).filter (fun p ↦ m ≤ N / p) by ext; simp,
          hmul_conj, mul_sum]
        simp_rw [mul_one]
        rw [← Complex.ofReal_sum, Complex.ofReal_re, sum_filter]
      rw [sum_congr rfl hm_eq, sum_comm]
      refine sum_congr rfl fun p hp ↦ ?_
      rw [← sum_filter, show (Icc 1 M₇).filter (· ≤ N / p) = Icc 1 (N / p) by
        ext m; simp only [Finset.mem_filter, mem_Icc]
        exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩,
          fun hm ↦ ⟨⟨hm.1, le_floor_rpow_one_seven hp (mem_Icc.mpr hm)⟩, hm.2⟩⟩]
    rw [hdiag_eq, add_sub_cancel_left]
    congr 2; refine sum_congr rfl fun x _ ↦ ?_
    congr 1; exact sum_congr rfl fun _ _ ↦ by congr 1; push_cast; ring
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * (N : ℝ)))]
  refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)).trans ?_
  refine norm_oscBilinear_prime_stdExp_le hN4 hL2 (filter_subset _ _)
    (fun x ↦ w x.1 * starRingEnd ℂ (w x.2)) (fun x hx ↦ ?_)
    (fun x ↦ (x.1 : ℤ) * (p₁ : ℤ) + (-1) * ((x.2 : ℤ) * (p₁ : ℤ))) (fun x hx ↦ ?_)
  · rcases mem_product.mp (Finset.mem_filter.mp hx).1 with ⟨hx1, hx2⟩
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_mul (norm_w_le_one_of_mem_M7 (by omega) hw hx1)
      (norm_w_le_one_of_mem_M7 (by omega) hw hx2) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · rcases Finset.mem_filter.mp hx with ⟨hx_prod, hne⟩
    rcases mem_product.mp hx_prod with ⟨hx1, hx2⟩
    have hp₁_pos : 0 < p₁ := (prime_of_mem_freqPrimes hp₁).pos
    refine ⟨fun hzero ↦ hne ?_, natAbs_mul_add_lt_bertrandPrimeQ (Or.inr rfl) (mem_Icc.mp hx1).2
      (mem_Icc.mp hx2).2 (hp_bd p₁ hp₁).2 (hp_bd p₁ hp₁).2 hq⟩
    have hmul : (x.1 : ℤ) * (p₁ : ℤ) = (x.2 : ℤ) * (p₁ : ℤ) := by omega
    exact Int.ofNat_inj.mp (mul_right_cancel₀ (Int.natCast_ne_zero.mpr hp₁_pos.ne') hmul)

private lemma two_div_thirteen_lt_log_seven_div_six : (2 : ℝ) / 13 < Real.log (7 / 6) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hexp := Real.exp_bound' (x := (2 : ℝ) / 13) (n := 4) (by norm_num) (by norm_num) (by decide)
  refine hexp.trans_lt ?_
  simp only [sum_range_succ, sum_range_zero, Nat.factorial]
  norm_num

private lemma roughPrimesLB_eq_sdiff (N : ℕ) :
    roughPrimesLB N = Nat.primesLE N \ Nat.primesLE ⌊(N : ℝ) ^ (6 / 7 : ℝ)⌋₊ := by
  refine Finset.ext fun p ↦ ?_
  simp only [roughPrimesLB_def, Finset.mem_filter, Finset.mem_Icc, Finset.mem_sdiff,
    Nat.mem_primesLE]
  refine ⟨fun ⟨⟨_, hpN⟩, hpp, hgt⟩ ↦ ⟨⟨hpN, hpp⟩, fun ⟨hle, _⟩ ↦ ?_⟩,
    fun ⟨⟨hpN, hpp⟩, hnot⟩ ↦ ⟨⟨hpp.pos, hpN⟩, hpp, ?_⟩⟩
  · have := (Nat.floor_lt (by positivity)).mpr hgt; omega
  · by_contra! hle; exact hnot ⟨Nat.le_floor hle, hpp⟩

private lemma sum_roughPrimesLB_inv_ge {N : ℕ} (hZ2 : 2 ≤ (N : ℝ) ^ (6 / 7 : ℝ)) :
    Real.log (7 / 6) - 33 / Real.log (N : ℝ) ≤ ∑ p ∈ roughPrimesLB N, (1 / (p : ℝ)) := by
  set Z : ℝ := (N : ℝ) ^ (6 / 7 : ℝ)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    by_contra! hlt
    have : Z ≤ 1 := Real.rpow_le_one (Nat.cast_nonneg N) hlt.le (by norm_num)
    linarith
  have hZN : Z ≤ (N : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)).trans_eq (Real.rpow_one _)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := hZ2.trans hZN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hsub : Nat.primesLE ⌊Z⌋₊ ⊆ Nat.primesLE N :=
    Nat.primesLE_mono (Nat.floor_le_of_le hZN)
  have hsum_eq : ∑ p ∈ roughPrimesLB N, (1 / (p : ℝ)) =
      EulerProduct.mertensSecondSum (N : ℝ) - EulerProduct.mertensSecondSum Z := by
    rw [roughPrimesLB_eq_sdiff, sum_sdiff_eq_sub hsub, EulerProduct.mertensSecondSum_eq,
      EulerProduct.mertensSecondSum_eq, Nat.floor_natCast]
  have hmN := (abs_le.mp
    (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hN2)).1
  have hmZ := (abs_le.mp
    (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hZ2)).2
  have hlogZ : Real.log Z = (6 / 7 : ℝ) * Real.log (N : ℝ) := by
    dsimp [Z]; rw [Real.log_rpow hN_pos]
  have hll_diff : Real.log (Real.log (N : ℝ)) - Real.log (Real.log Z) = Real.log (7 / 6) := by
    rw [hlogZ, ← Real.log_div hlogN_pos.ne' (by positivity),
      show Real.log (N : ℝ) / ((6 / 7 : ℝ) * Real.log (N : ℝ)) = 7 / 6 by
        field_simp [hlogN_pos.ne']]
  have herr_sum : 15 / Real.log (N : ℝ) + 15 / Real.log Z ≤ 33 / Real.log (N : ℝ) := by
    have herr_Z : 15 / Real.log Z = (35 / 2) / Real.log (N : ℝ) := by
      rw [hlogZ]; field_simp [hlogN_pos.ne']; ring
    rw [herr_Z, show (15 : ℝ) / Real.log (N : ℝ) + (35 / 2) / Real.log (N : ℝ) =
      (65 / 2) / Real.log (N : ℝ) by ring]
    exact div_le_div_of_nonneg_right (by norm_num) hlogN_pos.le
  rw [hsum_eq]; linarith

private lemma card_roughPrimesLB_le {N : ℕ} (hN2 : 2 ≤ N) :
    ((roughPrimesLB N).card : ℝ) ≤ 3 * (N : ℝ) / Real.log (N : ℝ) := by
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hsub : roughPrimesLB N ⊆ Nat.primesLE N := by
    rw [roughPrimesLB_eq_sdiff]; exact sdiff_subset
  have hlo : ((roughPrimesLB N).card : ℝ) * ((6 / 7 : ℝ) * Real.log (N : ℝ)) ≤
      ∑ p ∈ roughPrimesLB N, Real.log (p : ℝ) := by
    rw [← nsmul_eq_mul]
    refine card_nsmul_le_sum (roughPrimesLB N) _ _ fun p hp ↦ ?_
    have hp_gt := (Finset.mem_filter.mp hp).2.2
    simpa [Real.log_rpow hN_pos] using Real.log_le_log (by positivity) hp_gt.le
  have hhi : ∑ p ∈ roughPrimesLB N, Real.log (p : ℝ) ≤ Real.log 4 * (N : ℝ) := by
    calc ∑ p ∈ roughPrimesLB N, Real.log (p : ℝ)
        ≤ ∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ Real.log_natCast_nonneg p
      _ = Chebyshev.theta (N : ℝ) := (Chebyshev.theta_eq_sum_primesLE_log N).symm
      _ ≤ Real.log 4 * (N : ℝ) := Chebyshev.theta_le_log4_mul_x hN_pos.le
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast
    linarith [Real.log_two_lt_d9]
  have hprod : ((roughPrimesLB N).card : ℝ) * ((6 / 7 : ℝ) * Real.log (N : ℝ)) ≤ 2 * (N : ℝ) :=
    (hlo.trans hhi).trans (mul_le_mul_of_nonneg_right hlog4 hN_pos.le)
  rw [le_div_iff₀ hlogN_pos]; nlinarith

private lemma sum_Icc_inv_sqrt_le (M : ℕ) :
    ∑ k ∈ Icc 1 M, (1 : ℝ) / Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt (M : ℝ) := by
  induction M with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hs1 : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hmul : 2 * Real.sqrt (n : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) + 1 := by
      nlinarith [sq_nonneg (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)),
        Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt (Nat.cast_nonneg (n + 1)),
        show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
    have hstep : 1 / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((n + 1 : ℕ) : ℝ) - 2 * Real.sqrt (n : ℝ) := by
      rw [div_le_iff₀ hs1]
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg (n + 1)),
        show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
    linarith

private lemma sum_roughPrimesLB_sqrt_div_le {N : ℕ} (hN : 16 ≤ N) :
    ∑ p ∈ roughPrimesLB N, Real.sqrt ((N / p : ℕ) : ℝ) ≤
      5 * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) := by
  have hN_real : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlogN1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have he1 : Real.exp 1 ≤ (N : ℝ) := Real.exp_one_lt_d9.le.trans (by linarith)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he1
  set L : ℝ := Real.log (N : ℝ)
  have hL_pos : 0 < L := by linarith
  set T : ℝ := (N : ℝ) / L ^ (1 / 2 : ℝ)
  rw [← sum_filter_add_sum_filter_not (roughPrimesLB N) (fun p : ℕ ↦ (p : ℝ) ≤ T)]
  have hpart1 : ∑ p ∈ (roughPrimesLB N).filter (fun p : ℕ ↦ (p : ℝ) ≤ T),
        Real.sqrt ((N / p : ℕ) : ℝ) ≤ 2 * (N : ℝ) / L ^ (1 / 4 : ℝ) := by
    have hsub : (roughPrimesLB N).filter (fun p : ℕ ↦ (p : ℝ) ≤ T) ⊆ Icc 1 ⌊T⌋₊ := fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hp_r, hpT⟩
      exact mem_Icc.mpr ⟨(mem_Icc.mp (Finset.mem_filter.mp hp_r).1).1, Nat.le_floor hpT⟩
    have hpt : ∀ p ∈ (roughPrimesLB N).filter (fun p : ℕ ↦ (p : ℝ) ≤ T),
        Real.sqrt ((N / p : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) * (1 / Real.sqrt (p : ℝ)) := fun p _ ↦ by
      calc Real.sqrt ((N / p : ℕ) : ℝ) ≤ Real.sqrt ((N : ℝ) / (p : ℝ)) :=
            Real.sqrt_le_sqrt Nat.cast_div_le
        _ = Real.sqrt (N : ℝ) / Real.sqrt (p : ℝ) := Real.sqrt_div hN_pos.le (p : ℝ)
        _ = Real.sqrt (N : ℝ) * (1 / Real.sqrt (p : ℝ)) := div_eq_mul_one_div _ _
    have hfloor_le : (⌊T⌋₊ : ℝ) ≤ T := Nat.floor_le (by dsimp [T]; positivity)
    calc ∑ p ∈ (roughPrimesLB N).filter (fun p : ℕ ↦ (p : ℝ) ≤ T), Real.sqrt ((N / p : ℕ) : ℝ)
        ≤ ∑ p ∈ (roughPrimesLB N).filter (fun p : ℕ ↦ (p : ℝ) ≤ T),
            Real.sqrt (N : ℝ) * (1 / Real.sqrt (p : ℝ)) := sum_le_sum hpt
      _ ≤ ∑ p ∈ Icc 1 ⌊T⌋₊, Real.sqrt (N : ℝ) * (1 / Real.sqrt (p : ℝ)) :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = Real.sqrt (N : ℝ) * ∑ p ∈ Icc 1 ⌊T⌋₊, (1 : ℝ) / Real.sqrt (p : ℝ) := (mul_sum _ _ _).symm
      _ ≤ Real.sqrt (N : ℝ) * (2 * Real.sqrt (⌊T⌋₊ : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_Icc_inv_sqrt_le ⌊T⌋₊) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (N : ℝ) * (2 * Real.sqrt T) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hfloor_le)
            zero_le_two) (Real.sqrt_nonneg _)
      _ = 2 * (N : ℝ) / L ^ (1 / 4 : ℝ) := by
          dsimp [T]
          rw [Real.sqrt_div hN_pos.le, Real.sqrt_eq_rpow (L ^ _), ← Real.rpow_mul hL_pos.le,
            show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num,
            show Real.sqrt (N : ℝ) * (2 * (Real.sqrt (N : ℝ) / L ^ (1 / 4 : ℝ))) =
              2 * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) / L ^ (1 / 4 : ℝ) by ring,
            Real.mul_self_sqrt hN_pos.le]
  have hpart2 : ∑ p ∈ (roughPrimesLB N).filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ T),
        Real.sqrt ((N / p : ℕ) : ℝ) ≤ 3 * (N : ℝ) / L ^ (1 / 4 : ℝ) := by
    have hpt : ∀ p ∈ (roughPrimesLB N).filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ T),
        Real.sqrt ((N / p : ℕ) : ℝ) ≤ L ^ (1 / 4 : ℝ) := fun p hp ↦ by
      have hpT : T < (p : ℝ) := not_le.mp (Finset.mem_filter.mp hp).2
      have hp_pos : 0 < (p : ℝ) := lt_of_le_of_lt (by dsimp [T]; positivity) hpT
      have hdiv_le : ((N / p : ℕ) : ℝ) ≤ L ^ (1 / 2 : ℝ) := by
        refine Nat.cast_div_le.trans ((div_le_iff₀ hp_pos).mpr ?_)
        have := mul_lt_mul_of_pos_left hpT (Real.rpow_pos_of_pos hL_pos (1 / 2 : ℝ))
        dsimp [T] at this
        rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos hL_pos _).ne'] at this
        linarith
      exact (Real.sqrt_le_sqrt hdiv_le).trans_eq <| by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL_pos.le]; norm_num
    have hcard_le : (((roughPrimesLB N).filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ T)).card : ℝ) ≤
        3 * (N : ℝ) / L :=
      (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (card_roughPrimesLB_le (by omega))
    have hL_le : L ^ (1 / 4 : ℝ) * L ^ (1 / 4 : ℝ) ≤ L := by
      rw [← Real.rpow_add hL_pos]
      exact (Real.rpow_le_rpow_of_exponent_le hlogN1 (by norm_num)).trans_eq (Real.rpow_one L)
    calc ∑ p ∈ (roughPrimesLB N).filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ T), Real.sqrt ((N / p : ℕ) : ℝ)
        ≤ (((roughPrimesLB N).filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ T)).card : ℝ) * L ^ (1 / 4 : ℝ) := by
          refine (sum_le_card_nsmul _ _ _ hpt).trans_eq (nsmul_eq_mul _ _)
      _ ≤ (3 * (N : ℝ) / L) * L ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ ≤ 3 * (N : ℝ) / L ^ (1 / 4 : ℝ) := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ hL_pos (Real.rpow_pos_of_pos hL_pos _)]
          nlinarith
  linarith [show 2 * (N : ℝ) / L ^ (1 / 4 : ℝ) + 3 * (N : ℝ) / L ^ (1 / 4 : ℝ) =
    5 * (N : ℝ) / L ^ (1 / 4 : ℝ) by ring]

/-- **Steinhaus conditional variance lower bound `(2.3)`** (`main.tex:220-243`):
eventually for all $w : \mathbb{N} \to \mathbb{C}$ with $\|w(m)\| = 1$ on $[1, N]$ and all
$\theta \in \mathcal{A}$, $1 / 13 \le \mathrm{steinhausCondCov}(w, N, \theta, \theta)$. -/
theorem eventually_steinhausCondCov_self_ge :
    ∀ᶠ N : ℕ in atTop, ∀ w : ℕ → ℂ, (∀ m ∈ Icc 1 N, ‖w m‖ = 1) →
      ∀ θ ∈ freqSetA N, (1 / 13 : ℝ) ≤ steinhausCondCov w N θ θ := by
  let δ : ℝ := (Real.log (7 / 6) - 2 / 13) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr two_div_thirteen_lt_log_seven_div_six)
  have ht67 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (6 / 7 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hlog_err : Tendsto (fun N : ℕ ↦ 18 / Real.log (N : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_osc_params, ht67.eventually_ge_atTop 2,
    tendsto_oscErr_zero.eventually (gt_mem_nhds (half_pos hδ)),
    hlog_err.eventually (gt_mem_nhds (half_pos hδ))] with N ⟨hN4, hL2, hp_bd, hq⟩ hZ2 herr1 herr2
    w hw θ hθ
  have hw_le : ∀ m ∈ Icc 1 N, ‖w m‖ ≤ 1 := fun m hm ↦ (hw m hm).le
  have hoff := (abs_le.mp (abs_steinhausCondCov_self_sub_diag_le hN4 hL2 hp_bd hq hw_le hθ)).1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hdiag_pt : ∀ p ∈ roughPrimesLB N,
      (N : ℝ) / (p : ℝ) - 1 ≤ ∑ m ∈ Icc 1 (N / p), ‖w m‖ ^ 2 := fun p hp ↦ by
    have hp_icc := (Finset.mem_filter.mp hp).1
    have hp_pos : 0 < p := (mem_Icc.mp hp_icc).1
    have hsum_unit : ∑ m ∈ Icc 1 (N / p), ‖w m‖ ^ 2 = ((N / p : ℕ) : ℝ) := by
      have hm_eq : ∀ m ∈ Icc 1 (N / p), ‖w m‖ ^ 2 = (1 : ℝ) := fun m hm ↦ by
        rw [hw m (mem_Icc.mpr ⟨(mem_Icc.mp hm).1, (mem_Icc.mp hm).2.trans (Nat.div_le_self N p)⟩),
          one_pow]
      rw [sum_congr rfl hm_eq, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
        nsmul_eq_mul, mul_one]
    rw [hsum_unit]
    have hdiv_lt : (N : ℝ) < (((N / p : ℕ) : ℝ) + 1) * (p : ℝ) := by
      exact_mod_cast (by linarith [Nat.lt_div_mul_add (a := N) (b := p) hp_pos] :
        N < (N / p + 1) * p)
    have hp_rpos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
    have := (div_lt_iff₀ hp_rpos).mpr hdiv_lt
    linarith
  have hdiag_lo : (1 / 2 : ℝ) * (Real.log (7 / 6) - 33 / Real.log (N : ℝ)) -
        ((roughPrimesLB N).card : ℝ) / (2 * (N : ℝ)) ≤
      (1 / (2 * (N : ℝ))) * ∑ p ∈ roughPrimesLB N, ∑ m ∈ Icc 1 (N / p), ‖w m‖ ^ 2 := by
    have h1 : (1 / (2 * (N : ℝ))) * ∑ p ∈ roughPrimesLB N, ((N : ℝ) / (p : ℝ) - 1) ≤
        (1 / (2 * (N : ℝ))) * ∑ p ∈ roughPrimesLB N, ∑ m ∈ Icc 1 (N / p), ‖w m‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (sum_le_sum hdiag_pt) (by positivity)
    have hrew : (1 / (2 * (N : ℝ))) * ∑ p ∈ roughPrimesLB N, ((N : ℝ) / (p : ℝ) - 1) =
        (1 / 2 : ℝ) * (∑ p ∈ roughPrimesLB N, 1 / (p : ℝ)) -
          ((roughPrimesLB N).card : ℝ) / (2 * (N : ℝ)) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
      have hdiv_sum : ∑ p ∈ roughPrimesLB N, (N : ℝ) / (p : ℝ) =
          (N : ℝ) * ∑ p ∈ roughPrimesLB N, 1 / (p : ℝ) := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ div_eq_mul_one_div _ _
      rw [hdiv_sum]; field_simp [hN_pos.ne']
    linarith [mul_le_mul_of_nonneg_left (sum_roughPrimesLB_inv_ge hZ2)
      (by positivity : (0 : ℝ) ≤ 1 / 2)]
  have hcard_err : ((roughPrimesLB N).card : ℝ) / (2 * (N : ℝ)) ≤ (3 / 2) / Real.log (N : ℝ) := by
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hc := card_roughPrimesLB_le (by omega : 2 ≤ N)
    rw [div_le_div_iff₀ (by positivity) hlogN_pos]
    have := (le_div_iff₀ hlogN_pos).mp hc
    linarith
  have htot_log : (1 / 2 : ℝ) * (33 / Real.log (N : ℝ)) + (3 / 2) / Real.log (N : ℝ) =
      18 / Real.log (N : ℝ) := by ring
  dsimp [δ] at herr1 herr2
  linarith

/-- **Rademacher conditional variance lower bound** (`main.tex:243-246`):
eventually for all real-valued squarefree-unit sequences $w : \mathbb{N} \to \mathbb{C}$ on
$[1, N]$ and all $\theta \in \mathcal{A}$,
$6 / (13 \pi^2) \le \mathrm{rademacherCondCov}(w, N, \theta, \theta)$. -/
theorem eventually_rademacherCondCov_self_ge :
    ∀ᶠ N : ℕ in atTop, ∀ w : ℕ → ℂ,
      (∀ m ∈ Icc 1 N, (w m).im = 0 ∧ ‖w m‖ = if Squarefree m then 1 else 0) →
        ∀ θ ∈ freqSetA N, 6 / (13 * Real.pi ^ 2) ≤ rademacherCondCov w N θ θ := by
  let δ : ℝ := (3 / Real.pi ^ 2) * (Real.log (7 / 6) - 2 / 13)
  have hδ : 0 < δ := mul_pos (by positivity) (sub_pos.mpr two_div_thirteen_lt_log_seven_div_six)
  have ht67 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (6 / 7 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hlog_err1 : Tendsto (fun N : ℕ ↦ 15 / Real.log (N : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlog_err2 : Tendsto (fun N : ℕ ↦ 8 / (Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop (by norm_num)).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  filter_upwards [eventually_ge_atTop 16, eventually_osc_params, ht67.eventually_ge_atTop 2,
    tendsto_oscErr_zero.eventually (gt_mem_nhds (by positivity : 0 < δ / 4)),
    hlog_err1.eventually (gt_mem_nhds (by positivity : 0 < δ / 4)),
    hlog_err2.eventually (gt_mem_nhds (by positivity : 0 < δ / 4))] with N hN16
    ⟨hN4, hL2, hp_bd, hq⟩ hZ2 herr_osc herr_l1 herr_l2 w hw θ hθ
  have hw_le : ∀ m ∈ Icc 1 N, ‖w m‖ ≤ 1 := fun m hm ↦ by
    rw [(hw m hm).2]; split_ifs <;> norm_num
  have hplus := (abs_le.mp (abs_plusCondCov_le_oscErr hN4 hL2 hp_bd hq hw_le hθ hθ)).1
  have hoff := (abs_le.mp (abs_steinhausCondCov_self_sub_diag_le hN4 hL2 hp_bd hq hw_le hθ)).1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hdiag_pt : ∀ p ∈ roughPrimesLB N,
      (6 / Real.pi ^ 2) * ((N : ℝ) / (p : ℝ)) -
          (3 * Real.sqrt ((N / p : ℕ) : ℝ) + 2) ≤
        ∑ m ∈ Icc 1 (N / p), ‖w m‖ ^ 2 := fun p hp ↦ by
    have hp_pos : 0 < p := (mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have hre_sq : ∀ m ∈ Icc 1 (N / p), ‖w m‖ ^ 2 = if Squarefree m then (1 : ℝ) else 0 :=
      fun m hm ↦ by
        rw [(hw m (mem_Icc.mpr ⟨(mem_Icc.mp hm).1,
          (mem_Icc.mp hm).2.trans (Nat.div_le_self N p)⟩)).2]
        split_ifs <;> norm_num
    have hsum_sf : ∑ m ∈ Icc 1 (N / p), ‖w m‖ ^ 2 =
        (((Icc 1 (N / p)).filter Squarefree).card : ℝ) := by
      rw [sum_congr rfl hre_sq, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have hsf_lo := (abs_le.mp (Nat.abs_card_squarefree_Icc_sub_le (N / p))).1
    have hdiv_lt : (N : ℝ) / (p : ℝ) - 1 ≤ ((N / p : ℕ) : ℝ) := by
      have hp_rpos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
      have hlt : (N : ℝ) < (((N / p : ℕ) : ℝ) + 1) * (p : ℝ) := by
        exact_mod_cast (by linarith [Nat.lt_div_mul_add (a := N) (b := p) hp_pos] :
          N < (N / p + 1) * p)
      have := (div_lt_iff₀ hp_rpos).mpr hlt; linarith
    have h6pi_le1 : 6 / Real.pi ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
    have h6pi_nn : (0 : ℝ) ≤ 6 / Real.pi ^ 2 := by positivity
    rw [hsum_sf]
    nlinarith [mul_le_mul_of_nonneg_left hdiv_lt h6pi_nn]
  have hdiag_lo : (3 / Real.pi ^ 2) * (Real.log (7 / 6) - 33 / Real.log (N : ℝ)) -
        (15 / 2) / (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) - 3 / Real.log (N : ℝ) ≤
      (1 / (2 * (N : ℝ))) * ∑ p ∈ roughPrimesLB N, ∑ m ∈ Icc 1 (N / p), ‖w m‖ ^ 2 := by
    have h1 : (1 / (2 * (N : ℝ))) * ∑ p ∈ roughPrimesLB N,
          ((6 / Real.pi ^ 2) * ((N : ℝ) / (p : ℝ)) - (3 * Real.sqrt ((N / p : ℕ) : ℝ) + 2)) ≤
        (1 / (2 * (N : ℝ))) * ∑ p ∈ roughPrimesLB N, ∑ m ∈ Icc 1 (N / p), ‖w m‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (sum_le_sum hdiag_pt) (by positivity)
    have hrew : (1 / (2 * (N : ℝ))) * ∑ p ∈ roughPrimesLB N,
          ((6 / Real.pi ^ 2) * ((N : ℝ) / (p : ℝ)) - (3 * Real.sqrt ((N / p : ℕ) : ℝ) + 2)) =
        (3 / Real.pi ^ 2) * (∑ p ∈ roughPrimesLB N, 1 / (p : ℝ)) -
          (3 / (2 * (N : ℝ))) * (∑ p ∈ roughPrimesLB N, Real.sqrt ((N / p : ℕ) : ℝ)) -
          ((roughPrimesLB N).card : ℝ) / (N : ℝ) := by
      rw [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
        show ∑ p ∈ roughPrimesLB N, (6 / Real.pi ^ 2) * ((N : ℝ) / (p : ℝ)) =
          (6 / Real.pi ^ 2) * (N : ℝ) * ∑ p ∈ roughPrimesLB N, 1 / (p : ℝ) by
            rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring,
        ← mul_sum]
      field_simp [hN_pos.ne', (sq_pos_of_pos Real.pi_pos).ne']; ring
    have hsq_err : (3 / (2 * (N : ℝ))) * (∑ p ∈ roughPrimesLB N, Real.sqrt ((N / p : ℕ) : ℝ)) ≤
        (15 / 2) / (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) := by
      refine (mul_le_mul_of_nonneg_left
        (sum_roughPrimesLB_sqrt_div_le hN16) (by positivity)).trans_eq ?_
      field_simp [hN_pos.ne', (Real.rpow_pos_of_pos hlogN_pos (1 / 4 : ℝ)).ne']; ring
    have hcard_err : ((roughPrimesLB N).card : ℝ) / (N : ℝ) ≤ 3 / Real.log (N : ℝ) := by
      have hc := card_roughPrimesLB_le (by omega : 2 ≤ N)
      rw [div_le_div_iff₀ hN_pos hlogN_pos]
      have := (le_div_iff₀ hlogN_pos).mp hc
      linarith
    have hmert := mul_le_mul_of_nonneg_left (sum_roughPrimesLB_inv_ge hZ2)
      (by positivity : (0 : ℝ) ≤ 3 / Real.pi ^ 2)
    linarith
  have h3pi_le : (3 / Real.pi ^ 2) * (33 / Real.log (N : ℝ)) + 3 / Real.log (N : ℝ) ≤
      15 / Real.log (N : ℝ) := by
    have h3pi1 : 3 / Real.pi ^ 2 ≤ 9 / 25 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_gt_three]
    have hmul := mul_le_mul_of_nonneg_right h3pi1 (by positivity : 0 ≤ 33 / Real.log (N : ℝ))
    have : (9 / 25 : ℝ) * (33 / Real.log (N : ℝ)) + 3 / Real.log (N : ℝ) ≤
        15 / Real.log (N : ℝ) := by
      rw [show (9 / 25 : ℝ) * (33 / Real.log (N : ℝ)) + 3 / Real.log (N : ℝ) =
        (372 / 25) / Real.log (N : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) hlogN_pos.le
    linarith
  rw [rademacherCondCov_eq_add_plusCondCov]
  have hmain_id : (3 / Real.pi ^ 2) * Real.log (7 / 6) - δ = 6 / (13 * Real.pi ^ 2) := by
    dsimp [δ]; field_simp [(sq_pos_of_pos Real.pi_pos).ne']; ring
  linarith [mul_sub (3 / Real.pi ^ 2) (Real.log (7 / 6)) (33 / Real.log (N : ℝ)),
    show (15 / 2 : ℝ) / (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) ≤
      8 / (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) from
        div_le_div_of_nonneg_right (by norm_num) (by positivity)]

end Papers.arxiv_2401_16256
