module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pulkit Sinha, "Dimension Independent and
   Computationally Efficient Shadow Tomography", arXiv:2411.01420,
   https://arxiv.org/abs/2411.01420. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Papers.arxiv_2411_01420.MainAlgorithm

import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Simultaneous Sample Complexity Corollaries of Algorithm 1

Formalizes Corollary 3.3 (`cor_main`, `main.tex:538-543`) and the small-commutator simultaneous
sample complexity bound (`main.tex:219,643`) of Pulkit Sinha, *Dimension Independent and
Computationally Efficient Shadow Tomography* (`arXiv:2411.01420`), derived from Theorem 3.2
(`thm_sample_cmpl` and `thm_sample_cmpl_commutator`) via the union bound over all $m$ POVM
elements.

## Main results

- `cor_main`: simultaneous estimation of all $m$ shadow expectations $\mathbb{E}_\rho[M_j]$ with
  $n = O(\frac{\sqrt{m}}{\epsilon^2}\log\frac{m}{\delta})$ copies (`main.tex:538-543`).
- `cor_small_commutator`: improved simultaneous sample complexity
  $n = O\bigl((C_{\max}\sqrt{m}+1)\frac{1}{\epsilon^2}\log\frac{m}{\delta} +
  \sqrt{C_{\max}}\frac{\sqrt{m\log(m/\delta)}+\log(m/\delta)}{\epsilon^{3/2}}\bigr)$ when
  $\|[M_j, M_i]\| \le C_{\max}$ (`main.tex:219,643`).
-/

public section

noncomputable section

open Cslib.Quantum Cslib.Probability.PMF Matrix
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2411_01420

section SimultaneousCorollaries

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Finite union bound helper for `PMF.toOuterMeasure`. -/
theorem toOuterMeasure_exists_le_sum {α : Type*} {m : ℕ} (p : PMF α)
    (E : Fin m → Set α) :
    (p.toOuterMeasure {a | ∃ i : Fin m, a ∈ E i}).toReal ≤
      ∑ i : Fin m, (p.toOuterMeasure (E i)).toReal := by
  have hset : {a | ∃ i : Fin m, a ∈ E i} = ⋃ i ∈ (Finset.univ : Finset (Fin m)), E i := by
    ext a; simp
  rw [hset]
  have h1 : p.toOuterMeasure (⋃ i ∈ (Finset.univ : Finset (Fin m)), E i) ≤
      ∑ i : Fin m, p.toOuterMeasure (E i) :=
    MeasureTheory.measure_biUnion_finset_le _ _
  have h2 := ENNReal.toReal_mono
    (ENNReal.sum_ne_top.mpr fun i _ ↦ toOuterMeasure_ne_top p (E i)) h1
  rwa [ENNReal.toReal_sum fun i _ ↦ toOuterMeasure_ne_top p (E i)] at h2

/-- Corollary 3.3 (`cor_main`, `main.tex:538-543`): with `k = ⌈360 / ε^2 * log (m / δ)⌉` and
`n ≥ 4000 * (√m / ε^2) * log (m / δ)`, Algorithm 1 simultaneously estimates all `m` shadow
expectations `𝔼_ρ[M_0], ..., 𝔼_ρ[M_{m-1}]` within additive error `ε` with probability at least
`1 - δ`. -/
theorem cor_main {m : ℕ} (hm : 0 < m) (ρ : Matrix ι ι ℂ) (hρ : IsDensityMatrix ρ)
    (M : Fin m → Matrix ι ι ℂ) (hM : ∀ j, IsPOVMElement (M j))
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    {n : ℕ} (hn : 4000 * (Real.sqrt (m : ℝ) / ε ^ 2) * Real.log ((m : ℝ) / δ) ≤ (n : ℝ)) :
    let k := Nat.ceil (360 * (1 / ε ^ 2) * Real.log ((m : ℝ) / δ))
    ((algorithm1PMF ρ hρ M hM n k).toOuterMeasure
      {b | ∃ i : Fin m, ε < |algorithm1Estimate (b i) - expectVal ρ (M i)|}).toReal ≤ δ := by
  intro k
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hm_ge1
  set δ' : ℝ := δ / (m : ℝ)
  have hδ'0 : 0 < δ' := by positivity
  have hδ'1 : δ' ≤ 1 / 2 := (div_le_iff₀ hm_pos).mpr (by nlinarith)
  have hinvδ' : 1 / δ' = (m : ℝ) / δ := by simp only [δ']; field_simp [hm_pos.ne', hδ0.ne']
  have hlog_ge : Real.log 2 ≤ Real.log ((m : ℝ) / δ) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ0]; nlinarith)
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog_pos : 0 < Real.log ((m : ℝ) / δ) :=
    lt_trans (by norm_num) (lt_of_lt_of_le hlog2_gt hlog_ge)
  have hk_ge : 360 * (1 / ε ^ 2) * Real.log (1 / δ') ≤ (k : ℝ) := by
    rw [hinvδ']; exact Nat.le_ceil _
  have hbase_ge : (2 : ℝ) ≤ (1 / ε ^ 2) * Real.log ((m : ℝ) / δ) := by
    have hεsq : 4 ≤ 1 / ε ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hε0)]
      nlinarith
    nlinarith
  have hk_le : (k : ℝ) ≤ 361 * (1 / ε ^ 2) * Real.log ((m : ℝ) / δ) := by
    have hceil : (k : ℝ) < 360 * (1 / ε ^ 2) * Real.log ((m : ℝ) / δ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith
  have hnk : 10 * k ≤ n := by
    have hR : ((10 * k : ℕ) : ℝ) ≤ (n : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      have h1 : 10 * (k : ℝ) ≤ 3610 * (1 / ε ^ 2) * Real.log ((m : ℝ) / δ) := by linarith
      have h2 : 3610 * (1 / ε ^ 2) * Real.log ((m : ℝ) / δ) ≤
          4000 * (Real.sqrt (m : ℝ) / ε ^ 2) * Real.log ((m : ℝ) / δ) := by
        have hmul : (1 / ε ^ 2) * Real.log ((m : ℝ) / δ) ≤
            (Real.sqrt (m : ℝ) / ε ^ 2) * Real.log ((m : ℝ) / δ) := by
          have : 1 / ε ^ 2 ≤ Real.sqrt (m : ℝ) / ε ^ 2 :=
            div_le_div_of_nonneg_right hsqrt_ge1 (sq_nonneg ε)
          exact mul_le_mul_of_nonneg_right this hlog_pos.le
        nlinarith [mul_pos (one_div_pos.mpr (sq_pos_of_pos hε0)) hlog_pos]
      linarith
    exact Nat.cast_le.mp hR
  have hpi_sq : Real.pi ^ 2 < 10 := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  have hn_sq : (16000000 : ℝ) * (m : ℝ) * (1 / ε ^ 2) ^ 2 * Real.log ((m : ℝ) / δ) ^ 2 ≤
      (n : ℝ) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hn 2
    have hL : (4000 * (Real.sqrt (m : ℝ) / ε ^ 2) * Real.log ((m : ℝ) / δ)) ^ 2 =
        16000000 * (m : ℝ) * (1 / ε ^ 2) ^ 2 * Real.log ((m : ℝ) / δ) ^ 2 := by
      rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hm_pos.le]
      ring
    linarith
  have hfirst : 8 * Real.pi ^ 2 * (m : ℝ) * (k : ℝ) * (1 / ε ^ 2) * Real.log (1 / δ') ≤
      (n : ℝ) ^ 2 := by
    rw [hinvδ']
    have h1 : 8 * Real.pi ^ 2 * (m : ℝ) * (k : ℝ) * (1 / ε ^ 2) * Real.log ((m : ℝ) / δ) ≤
        8 * 10 * (m : ℝ) * (361 * (1 / ε ^ 2) * Real.log ((m : ℝ) / δ)) *
          (1 / ε ^ 2) * Real.log ((m : ℝ) / δ) := by
      gcongr
    have h2 : 8 * 10 * (m : ℝ) * (361 * (1 / ε ^ 2) * Real.log ((m : ℝ) / δ)) *
          (1 / ε ^ 2) * Real.log ((m : ℝ) / δ) =
        28880 * (m : ℝ) * (1 / ε ^ 2) ^ 2 * Real.log ((m : ℝ) / δ) ^ 2 := by ring
    have hpos : (0 : ℝ) ≤ (m : ℝ) * (1 / ε ^ 2) ^ 2 * Real.log ((m : ℝ) / δ) ^ 2 := by positivity
    linarith
  have hsecond : Real.pi ^ 2 * 2 ^ 2 * ((m : ℝ) * (k : ℝ) / (n : ℝ) ^ 2) * Real.log 2 +
      Real.pi ^ 2 * 2 ^ 2 * ((k : ℝ) / (n : ℝ) ^ 2) * Real.log (1 / δ') ≤ ε := by
    rw [hinvδ']
    have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
    rw [show Real.pi ^ 2 * 2 ^ 2 * ((m : ℝ) * (k : ℝ) / (n : ℝ) ^ 2) * Real.log 2 +
        Real.pi ^ 2 * 2 ^ 2 * ((k : ℝ) / (n : ℝ) ^ 2) * Real.log ((m : ℝ) / δ) =
        (4 * Real.pi ^ 2 * (k : ℝ) * ((m : ℝ) * Real.log 2 + Real.log ((m : ℝ) / δ))) /
          (n : ℝ) ^ 2 by ring,
      div_le_iff₀ (sq_pos_of_pos hn_pos)]
    have hsum_log : (m : ℝ) * Real.log 2 + Real.log ((m : ℝ) / δ) ≤
        2 * (m : ℝ) * Real.log ((m : ℝ) / δ) := by
      have h1 : (m : ℝ) * Real.log 2 ≤ (m : ℝ) * Real.log ((m : ℝ) / δ) :=
        mul_le_mul_of_nonneg_left hlog_ge hm_pos.le
      have h2 : Real.log ((m : ℝ) / δ) ≤ (m : ℝ) * Real.log ((m : ℝ) / δ) :=
        le_mul_of_one_le_left hlog_pos.le hm_ge1
      linarith
    have hnum : 4 * Real.pi ^ 2 * (k : ℝ) * ((m : ℝ) * Real.log 2 + Real.log ((m : ℝ) / δ)) ≤
        28880 * (m : ℝ) * (1 / ε ^ 2) * Real.log ((m : ℝ) / δ) ^ 2 := by
      have h1 : 4 * Real.pi ^ 2 * (k : ℝ) * ((m : ℝ) * Real.log 2 + Real.log ((m : ℝ) / δ)) ≤
          4 * 10 * (361 * (1 / ε ^ 2) * Real.log ((m : ℝ) / δ)) *
            (2 * (m : ℝ) * Real.log ((m : ℝ) / δ)) := by
        gcongr
      linarith
    have hε_factor : (1 / ε ^ 2) ≤ ε * (1 / ε ^ 2) ^ 2 := by
      have h1 : ε * (1 / ε ^ 2) ^ 2 = (1 / ε) * (1 / ε ^ 2) := by field_simp [hε0.ne']
      rw [h1]
      have hinv : 1 ≤ 1 / ε := (one_le_div hε0).mpr (by linarith)
      exact le_mul_of_one_le_left (by positivity) hinv
    have hrhs : 28880 * (m : ℝ) * (1 / ε ^ 2) * Real.log ((m : ℝ) / δ) ^ 2 ≤ ε * (n : ℝ) ^ 2 := by
      calc
        28880 * (m : ℝ) * (1 / ε ^ 2) * Real.log ((m : ℝ) / δ) ^ 2
          ≤ 28880 * (m : ℝ) * (ε * (1 / ε ^ 2) ^ 2) * Real.log ((m : ℝ) / δ) ^ 2 := by gcongr
        _ = ε * (28880 * (m : ℝ) * (1 / ε ^ 2) ^ 2 * Real.log ((m : ℝ) / δ) ^ 2) := by ring
        _ ≤ ε * (16000000 * (m : ℝ) * (1 / ε ^ 2) ^ 2 * Real.log ((m : ℝ) / δ) ^ 2) := by
            gcongr; norm_num
        _ ≤ ε * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hn_sq hε0.le
    exact hnum.trans hrhs
  have hunion := toOuterMeasure_exists_le_sum (algorithm1PMF ρ hρ M hM n k)
    (fun i ↦ {b | ε < |algorithm1Estimate (b i) - expectVal ρ (M i)|})
  calc
    ((algorithm1PMF ρ hρ M hM n k).toOuterMeasure
      {b | ∃ i : Fin m, ε < |algorithm1Estimate (b i) - expectVal ρ (M i)|}).toReal
      ≤ ∑ i : Fin m, ((algorithm1PMF ρ hρ M hM n k).toOuterMeasure
          {b | ε < |algorithm1Estimate (b i) - expectVal ρ (M i)|}).toReal := hunion
    _ ≤ ∑ _i : Fin m, δ' :=
        Finset.sum_le_sum fun i _ ↦
          thm_sample_cmpl ρ hρ M hM hε0 hε1 hδ'0 hδ'1 hk_ge hnk hfirst hsecond i
    _ = δ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, δ']
        field_simp [hm_pos.ne']

/-- Small-commutator simultaneous sample complexity (`main.tex:219,643`): when
`∀ j i, ‖[M_j, M_i]‖ ≤ C_max`, Algorithm 1 simultaneously estimates all `m` shadow expectations
within additive error `ε` with probability at least `1 - δ` using
`n = O((C_max * √m + 1) / ε^2 * log (m / δ) +
  √C_max * (√(m * log (m / δ)) + log (m / δ)) / ε^(3/2))` copies of `ρ`. -/
theorem cor_small_commutator {m : ℕ} (hm : 0 < m) (ρ : Matrix ι ι ℂ) (hρ : IsDensityMatrix ρ)
    (M : Fin m → Matrix ι ι ℂ) (hM : ∀ j, IsPOVMElement (M j))
    {C_max : ℝ} (hC0 : 0 ≤ C_max)
    (hC : ∀ j : Fin m, ∀ i : Fin m, ‖commutator (M j) (M i)‖ ≤ C_max)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    {n : ℕ}
    (hn : 4000 * ((C_max * Real.sqrt (m : ℝ) + 1) * (1 / ε ^ 2) * Real.log ((m : ℝ) / δ) +
        Real.sqrt C_max * (Real.sqrt ((m : ℝ) * Real.log ((m : ℝ) / δ)) +
          Real.log ((m : ℝ) / δ)) / (ε ^ (3 / 2 : ℝ))) ≤ (n : ℝ)) :
    let k := Nat.ceil (360 * (1 / ε ^ 2) * Real.log ((m : ℝ) / δ))
    ((algorithm1PMF ρ hρ M hM n k).toOuterMeasure
      {b | ∃ i : Fin m, ε < |algorithm1Estimate (b i) - expectVal ρ (M i)|}).toReal ≤ δ := by
  intro k
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  set δ' : ℝ := δ / (m : ℝ)
  have hδ'0 : 0 < δ' := by positivity
  have hδ'1 : δ' ≤ 1 / 2 := (div_le_iff₀ hm_pos).mpr (by nlinarith)
  have hinvδ' : 1 / δ' = (m : ℝ) / δ := by simp only [δ']; field_simp [hm_pos.ne', hδ0.ne']
  have hlog_ge : Real.log 2 ≤ Real.log ((m : ℝ) / δ) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ0]; nlinarith)
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog_pos : 0 < Real.log ((m : ℝ) / δ) :=
    lt_trans (by norm_num) (lt_of_lt_of_le hlog2_gt hlog_ge)
  have hk_ge : 360 * (1 / ε ^ 2) * Real.log (1 / δ') ≤ (k : ℝ) := by
    rw [hinvδ']; exact Nat.le_ceil _
  have hbase_ge : (2 : ℝ) ≤ (1 / ε ^ 2) * Real.log ((m : ℝ) / δ) := by
    have hεsq : 4 ≤ 1 / ε ^ 2 := by rw [le_div_iff₀ (sq_pos_of_pos hε0)]; nlinarith
    nlinarith
  have hk_le : (k : ℝ) ≤ 361 * (1 / ε ^ 2) * Real.log ((m : ℝ) / δ) := by
    have hceil : (k : ℝ) < 360 * (1 / ε ^ 2) * Real.log ((m : ℝ) / δ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith
  have hterm2_nonneg : 0 ≤ Real.sqrt C_max * (Real.sqrt ((m : ℝ) * Real.log ((m : ℝ) / δ)) +
      Real.log ((m : ℝ) / δ)) / (ε ^ (3 / 2 : ℝ)) := by positivity
  have hn_ge1 : 4000 * (1 / ε ^ 2) * Real.log ((m : ℝ) / δ) ≤ (n : ℝ) := by
    have h1 : (1 / ε ^ 2) * Real.log ((m : ℝ) / δ) ≤
        (C_max * Real.sqrt (m : ℝ) + 1) * (1 / ε ^ 2) * Real.log ((m : ℝ) / δ) := by
      have hge : 1 ≤ C_max * Real.sqrt (m : ℝ) + 1 := by
        linarith [mul_nonneg hC0 (Real.sqrt_nonneg (m : ℝ))]
      have := mul_le_mul_of_nonneg_right hge (show 0 ≤ (1 / ε ^ 2) * Real.log ((m : ℝ) / δ) by
        positivity)
      linarith
    linarith
  have hnk : 10 * k ≤ n := by
    have hR : ((10 * k : ℕ) : ℝ) ≤ (n : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      linarith
    exact Nat.cast_le.mp hR
  have hpi_sq : Real.pi ^ 2 < 10 := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  have hn_ge_first : 4000 * C_max * Real.sqrt (m : ℝ) * (1 / ε ^ 2) * Real.log ((m : ℝ) / δ) ≤
      (n : ℝ) := by
    have h1 : C_max * Real.sqrt (m : ℝ) * (1 / ε ^ 2) * Real.log ((m : ℝ) / δ) ≤
        (C_max * Real.sqrt (m : ℝ) + 1) * (1 / ε ^ 2) * Real.log ((m : ℝ) / δ) := by
      have hge : C_max * Real.sqrt (m : ℝ) ≤ C_max * Real.sqrt (m : ℝ) + 1 := by linarith
      have := mul_le_mul_of_nonneg_right hge (show 0 ≤ (1 / ε ^ 2) * Real.log ((m : ℝ) / δ) by
        positivity)
      linarith
    linarith
  have hfirst : 2 * Real.pi ^ 2 * C_max ^ 2 * (m : ℝ) * (k : ℝ) * (1 / ε ^ 2) *
      Real.log (1 / δ') ≤ (n : ℝ) ^ 2 := by
    rw [hinvδ']
    have hsq := pow_le_pow_left₀ (by positivity) hn_ge_first 2
    have hL : (4000 * C_max * Real.sqrt (m : ℝ) * (1 / ε ^ 2) * Real.log ((m : ℝ) / δ)) ^ 2 =
        16000000 * C_max ^ 2 * (m : ℝ) * (1 / ε ^ 2) ^ 2 * Real.log ((m : ℝ) / δ) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hm_pos.le]
      ring
    have h1 : 2 * Real.pi ^ 2 * C_max ^ 2 * (m : ℝ) * (k : ℝ) * (1 / ε ^ 2) *
          Real.log ((m : ℝ) / δ) ≤
        2 * 10 * C_max ^ 2 * (m : ℝ) * (361 * (1 / ε ^ 2) * Real.log ((m : ℝ) / δ)) *
          (1 / ε ^ 2) * Real.log ((m : ℝ) / δ) := by gcongr
    have h2 : 2 * 10 * C_max ^ 2 * (m : ℝ) * (361 * (1 / ε ^ 2) * Real.log ((m : ℝ) / δ)) *
          (1 / ε ^ 2) * Real.log ((m : ℝ) / δ) =
        7220 * C_max ^ 2 * (m : ℝ) * (1 / ε ^ 2) ^ 2 * Real.log ((m : ℝ) / δ) ^ 2 := by ring
    have hpos : (0 : ℝ) ≤ C_max ^ 2 * (m : ℝ) * (1 / ε ^ 2) ^ 2 * Real.log ((m : ℝ) / δ) ^ 2 := by
      positivity
    linarith
  have hn_ge_sec : 4000 * (Real.sqrt C_max * (Real.sqrt ((m : ℝ) * Real.log ((m : ℝ) / δ)) +
      Real.log ((m : ℝ) / δ)) / (ε ^ (3 / 2 : ℝ))) ≤ (n : ℝ) := by
    have hterm1 : 0 ≤ (C_max * Real.sqrt (m : ℝ) + 1) * (1 / ε ^ 2) * Real.log ((m : ℝ) / δ) := by
      positivity
    linarith
  have hsecond : Real.pi ^ 2 * 2 ^ 2 * ((m : ℝ) * (k : ℝ) / (n : ℝ) ^ 2) * C_max * Real.log 2 +
      Real.pi ^ 2 * 2 ^ 2 * C_max * ((k : ℝ) / (n : ℝ) ^ 2) * Real.log (1 / δ') ≤ ε := by
    rw [hinvδ']
    have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn_ge1
    rw [show Real.pi ^ 2 * 2 ^ 2 * ((m : ℝ) * (k : ℝ) / (n : ℝ) ^ 2) * C_max * Real.log 2 +
        Real.pi ^ 2 * 2 ^ 2 * C_max * ((k : ℝ) / (n : ℝ) ^ 2) * Real.log ((m : ℝ) / δ) =
        (4 * Real.pi ^ 2 * C_max * (k : ℝ) * ((m : ℝ) * Real.log 2 + Real.log ((m : ℝ) / δ))) /
          (n : ℝ) ^ 2 by ring,
      div_le_iff₀ (sq_pos_of_pos hn_pos)]
    have hsq := pow_le_pow_left₀ (by positivity) hn_ge_sec 2
    have hpow3 : (ε ^ (3 / 2 : ℝ)) ^ 2 = ε ^ 3 := by
      rw [← Real.rpow_natCast (ε ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hε0.le]
      norm_num
    have hL : (4000 * (Real.sqrt C_max * (Real.sqrt ((m : ℝ) * Real.log ((m : ℝ) / δ)) +
        Real.log ((m : ℝ) / δ)) / (ε ^ (3 / 2 : ℝ)))) ^ 2 =
        16000000 * C_max * (Real.sqrt ((m : ℝ) * Real.log ((m : ℝ) / δ)) +
          Real.log ((m : ℝ) / δ)) ^ 2 / ε ^ 3 := by
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hC0, hpow3]
      ring
    have hsum_sq : (m : ℝ) * Real.log ((m : ℝ) / δ) + Real.log ((m : ℝ) / δ) ^ 2 ≤
        (Real.sqrt ((m : ℝ) * Real.log ((m : ℝ) / δ)) + Real.log ((m : ℝ) / δ)) ^ 2 := by
      set a := Real.sqrt ((m : ℝ) * Real.log ((m : ℝ) / δ))
      set b := Real.log ((m : ℝ) / δ)
      have ha_sq : a ^ 2 = (m : ℝ) * Real.log ((m : ℝ) / δ) := Real.sq_sqrt (by positivity)
      have hab : 0 ≤ 2 * a * b := by positivity
      linarith [show (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 by ring]
    have hnum : 4 * Real.pi ^ 2 * C_max * (k : ℝ) *
        ((m : ℝ) * Real.log 2 + Real.log ((m : ℝ) / δ)) ≤
        14440 * C_max * ((m : ℝ) * Real.log ((m : ℝ) / δ) + Real.log ((m : ℝ) / δ) ^ 2) /
          ε ^ 2 := by
      have hlog_part : (m : ℝ) * Real.log 2 + Real.log ((m : ℝ) / δ) ≤
          (m : ℝ) * 1 + Real.log ((m : ℝ) / δ) := by
        have hlt1 : Real.log 2 ≤ 1 := by
          have := Real.log_two_lt_d9; linarith
        have := mul_le_mul_of_nonneg_left hlt1 hm_pos.le
        linarith
      have h1 : 4 * Real.pi ^ 2 * C_max * (k : ℝ) *
            ((m : ℝ) * Real.log 2 + Real.log ((m : ℝ) / δ)) ≤
          4 * 10 * C_max * (361 * (1 / ε ^ 2) * Real.log ((m : ℝ) / δ)) *
            ((m : ℝ) * 1 + Real.log ((m : ℝ) / δ)) := by gcongr
      have h2 : 4 * 10 * C_max * (361 * (1 / ε ^ 2) * Real.log ((m : ℝ) / δ)) *
            ((m : ℝ) * 1 + Real.log ((m : ℝ) / δ)) =
          14440 * C_max * ((m : ℝ) * Real.log ((m : ℝ) / δ) + Real.log ((m : ℝ) / δ) ^ 2) /
            ε ^ 2 := by ring
      linarith
    have hrhs : 14440 * C_max * ((m : ℝ) * Real.log ((m : ℝ) / δ) + Real.log ((m : ℝ) / δ) ^ 2) /
        ε ^ 2 ≤ ε * (n : ℝ) ^ 2 := by
      have h3 : 16000000 * C_max * ((m : ℝ) * Real.log ((m : ℝ) / δ) +
          Real.log ((m : ℝ) / δ) ^ 2) / ε ^ 2 ≤ ε * (n : ℝ) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left (hL ▸ hsq) hε0.le
        have heq : ε * (16000000 * C_max * (Real.sqrt ((m : ℝ) * Real.log ((m : ℝ) / δ)) +
            Real.log ((m : ℝ) / δ)) ^ 2 / ε ^ 3) =
            16000000 * C_max * (Real.sqrt ((m : ℝ) * Real.log ((m : ℝ) / δ)) +
              Real.log ((m : ℝ) / δ)) ^ 2 / ε ^ 2 := by
          field_simp [hε0.ne']
        rw [heq] at hmul
        refine (div_le_div_of_nonneg_right ?_ (sq_nonneg ε)).trans hmul
        exact mul_le_mul_of_nonneg_left hsum_sq (by positivity)
      have h4 : 14440 * C_max * ((m : ℝ) * Real.log ((m : ℝ) / δ) + Real.log ((m : ℝ) / δ) ^ 2) /
          ε ^ 2 ≤ 16000000 * C_max * ((m : ℝ) * Real.log ((m : ℝ) / δ) +
            Real.log ((m : ℝ) / δ) ^ 2) / ε ^ 2 := by
        gcongr; norm_num
      exact h4.trans h3
    exact hnum.trans hrhs
  have hunion := toOuterMeasure_exists_le_sum (algorithm1PMF ρ hρ M hM n k)
    (fun i ↦ {b | ε < |algorithm1Estimate (b i) - expectVal ρ (M i)|})
  calc
    ((algorithm1PMF ρ hρ M hM n k).toOuterMeasure
      {b | ∃ i : Fin m, ε < |algorithm1Estimate (b i) - expectVal ρ (M i)|}).toReal
      ≤ ∑ i : Fin m, ((algorithm1PMF ρ hρ M hM n k).toOuterMeasure
          {b | ε < |algorithm1Estimate (b i) - expectVal ρ (M i)|}).toReal := hunion
    _ ≤ ∑ _i : Fin m, δ' :=
        Finset.sum_le_sum fun i _ ↦
          thm_sample_cmpl_commutator ρ hρ M hM hC0 hC hε0 hε1 hδ'0 hδ'1 hk_ge hnk hfirst hsecond i
    _ = δ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, δ']
        field_simp [hm_pos.ne']

end SimultaneousCorollaries

end Papers.arxiv_2411_01420
