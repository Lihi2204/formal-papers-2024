module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo Rodrigues Ferreira, Artur Nicolau,
   "Mixing and ergodicity of compositions of inner functions", arXiv:2405.06411,
   https://arxiv.org/abs/2405.06411, DOI: https://doi.org/10.3934/dcds.2024157. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06411.Scenarios

import Mathlib.Analysis.PSeries

/-!
# Contracting Non-Ergodic Blaschke Counterexample (Proposition 6.1)

Formalizes Proposition 6.1 (`\label{thm:counterexample}`) of *Mixing and ergodicity of
compositions of inner functions* (`arXiv:2405.06411`), constructing the explicit degree-2 Blaschke
product sequence

$$g_n(z) = z \cdot \frac{z + a_n}{1 + a_n z}, \qquad a_n = \frac{n + 1}{n + 2} \quad (n \ge 0)$$

(indexed from `n = 0` in Lean, corresponding to `n/(n+1)` for `n ≥ 1` in the paper) and proving:

1. `{g_n}` is a contracting sequence of inner functions fixing `0`
   (`isContractingInnerSeq_counterexampleSeq`),
2. `{G_n}` satisfies the necessary Cesàro condition `\label{eq:nec}` of Theorem 4.1(b)
   (`tendsto_cesaro_pow_deriv_counterexampleSeq`),
3. `{\hat{G}_n}` is **not** ergodic on `(∂𝔻, m)`
   (`not_isErgodicSeq_innerBoundarySeq_counterexampleSeq`).

## Main declarations

- `Papers.«arxiv-2405.06411».counterexampleSeq`
- `Papers.«arxiv-2405.06411».isInnerFunction_counterexampleSeq`
- `Papers.«arxiv-2405.06411».counterexampleSeq_apply_zero`
- `Papers.«arxiv-2405.06411».deriv_counterexampleSeq_zero`
- `Papers.«arxiv-2405.06411».deriv_innerCompBlock_counterexampleSeq_zero`
- `Papers.«arxiv-2405.06411».isContractingInnerSeq_counterexampleSeq`
- `Papers.«arxiv-2405.06411».tendsto_cesaro_pow_deriv_counterexampleSeq`
- `Papers.«arxiv-2405.06411».not_isErgodicSeq_innerBoundarySeq_counterexampleSeq`

## Source correspondence

- `\label{thm:counterexample}` (Proposition 6.1): `counterexampleSeq`,
  `isContractingInnerSeq_counterexampleSeq`, `tendsto_cesaro_pow_deriv_counterexampleSeq`,
  `not_isErgodicSeq_innerBoundarySeq_counterexampleSeq`.
-/

@[expose] public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2405_06411

section Counterexample

/-- Explicit degree-`2` Blaschke product sequence
`g_n(z) = z * (z + a_n) / (1 + a_n z)` with `a_n = (n + 1) / (n + 2)` (`n ≥ 0`), realizing
Proposition 6.1 (`\label{thm:counterexample}`). -/
def counterexampleSeq (n : ℕ) (z : ℂ) : ℂ :=
  Complex.blaschkeProduct 1 {0, -(((n + 1 : ℝ) / (n + 2 : ℝ)) : ℂ)} z

private lemma counterexampleSeq_eq_mul (n : ℕ) (z : ℂ) :
    counterexampleSeq n z =
      z * Complex.blaschkeFactor (-(((n + 1 : ℝ) / (n + 2 : ℝ)) : ℂ)) z := by
  dsimp [counterexampleSeq]
  simp [Complex.blaschkeProduct_cons, Complex.blaschkeProduct_singleton]

/-- Each `counterexampleSeq n` is an inner function on `𝔻`. -/
theorem isInnerFunction_counterexampleSeq (n : ℕ) :
    Complex.IsInnerFunction (counterexampleSeq n) := by
  refine Complex.isInnerFunction_blaschkeProduct 1 (fun a ha ↦ ?_) Multiset.cons_ne_zero
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · simp
  · rw [norm_neg, norm_div]
    norm_cast
    push_cast
    have h1 : (n + 1 : ℝ) < (n + 2 : ℝ) := by linarith
    exact (div_lt_one (by positivity)).mpr h1

/-- Each `counterexampleSeq n` fixes the origin `0`. -/
@[simp]
theorem counterexampleSeq_apply_zero (n : ℕ) : counterexampleSeq n 0 = 0 := by
  simp [counterexampleSeq_eq_mul]

/-- The derivative of `counterexampleSeq n` at `0` equals `(n + 1) / (n + 2)`. -/
theorem deriv_counterexampleSeq_zero (n : ℕ) :
    deriv (counterexampleSeq n) 0 = ((n + 1 : ℝ) / (n + 2 : ℝ) : ℂ) := by
  let a : ℂ := ((n + 1 : ℝ) / (n + 2 : ℝ) : ℂ)
  have ha_lt : ‖(-a)‖ < 1 := by
    dsimp [a]
    rw [norm_neg, norm_div]
    norm_cast
    push_cast
    exact (div_lt_one (by positivity : (0 : ℝ) < (n + 2 : ℝ))).mpr (by linarith)
  have hbf_diff : DifferentiableAt ℂ (Complex.blaschkeFactor (-a)) 0 :=
    (Complex.analyticOnNhd_blaschkeFactor (a := -a) 0 (by simp)).differentiableAt
  have hmul_deriv : HasDerivAt (fun z : ℂ ↦ z * Complex.blaschkeFactor (-a) z)
      (1 * Complex.blaschkeFactor (-a) 0 +
        0 * deriv (Complex.blaschkeFactor (-a)) 0) 0 :=
    (hasDerivAt_id 0).mul hbf_diff.hasDerivAt
  have hfn : counterexampleSeq n = fun z : ℂ ↦ z * Complex.blaschkeFactor (-a) z :=
    funext (counterexampleSeq_eq_mul n)
  rw [hfn, hmul_deriv.deriv]
  simp [Complex.blaschkeFactor_apply_zero, a]

/-- Telescoping block derivative formula `(G_m^n)'(0) = (m + 1) / (n + 1)` for `m ≤ n`
(`\label{eq:deriv}`). -/
theorem deriv_innerCompBlock_counterexampleSeq_zero {m n : ℕ} (hmn : m ≤ n) :
    deriv (innerCompBlock counterexampleSeq m n) 0 =
      ((m + 1 : ℝ) / (n + 1 : ℝ) : ℂ) := by
  rw [deriv_innerCompBlock_zero isInnerFunction_counterexampleSeq
    counterexampleSeq_apply_zero hmn]
  simp_rw [deriv_counterexampleSeq_zero]
  induction n, hmn using Nat.le_induction with
  | base =>
      simp only [Finset.Ico_self, Finset.prod_empty]
      have hne : ((m + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : m + 1 ≠ 0)
      exact (div_self hne).symm
  | succ k hmk ih =>
      rw [Finset.prod_Ico_succ_top hmk, ih]
      have hk1 : ((k + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : k + 1 ≠ 0)
      have hk2 : ((k + 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : k + 2 ≠ 0)
      push_cast
      field_simp [hk1, hk2]
      congr 1
      ring

/-- **Proposition 6.1(1) (`\label{thm:counterexample}`)**: `counterexampleSeq` is contracting,
i.e., `G_n → 0` locally uniformly on `𝔻`. -/
theorem isContractingInnerSeq_counterexampleSeq :
    IsContractingInnerSeq counterexampleSeq := by
  rw [isContractingInnerSeq_iff_not_summable_one_sub_norm_deriv
    isInnerFunction_counterexampleSeq counterexampleSeq_apply_zero]
  intro hsum
  have hterm : (fun n : ℕ ↦ 1 - ‖deriv (counterexampleSeq n) 0‖) =
      fun n : ℕ ↦ ((n + 2 : ℝ))⁻¹ := by
    ext n
    rw [deriv_counterexampleSeq_zero, norm_div]
    norm_cast
    push_cast
    have hn2 : (n + 2 : ℝ) ≠ 0 := by positivity
    field_simp [hn2]
    ring
  rw [hterm] at hsum
  have hshift : Summable (fun n : ℕ ↦ ((n : ℝ))⁻¹) := by
    rw [← summable_nat_add_iff 2]
    simpa [Nat.cast_add] using hsum
  exact Real.not_summable_natCast_inv hshift

/-- **Proposition 6.1(2) (`\label{thm:counterexample}`)**: `counterexampleSeq` satisfies the
necessary Cesàro condition `\label{eq:nec}` of Theorem 4.1(b). -/
theorem tendsto_cesaro_pow_deriv_counterexampleSeq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (m : ℕ) :
    Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ *
      ∑ n ∈ Finset.Icc (m + 1) N, (deriv (innerCompBlock counterexampleSeq m n) 0) ^ ℓ)
      atTop (𝓝 0) := by
  let a : ℕ → ℝ := fun n ↦
    if m + 1 ≤ n then ((m + 1 : ℝ) / (n + 1 : ℝ)) ^ ℓ else 0
  have ha_nonneg : ∀ n : ℕ, 0 ≤ a n := fun n ↦ by
    dsimp [a]; split_ifs <;> positivity
  have ha_tend : Tendsto a atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((m + 1 : ℝ) * ((n + 1 : ℝ))⁻¹) ^ ℓ) atTop (𝓝 0) := by
      have hbase : Tendsto (fun n : ℕ ↦ (m + 1 : ℝ) * ((n + 1 : ℝ))⁻¹) atTop (𝓝 0) := by
        have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            (tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop (R := ℝ)))
        simpa using hinv.const_mul (m + 1 : ℝ)
      simpa [zero_pow (by omega : ℓ ≠ 0)] using hbase.pow ℓ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall ha_nonneg) ?_
    filter_upwards [Filter.eventually_ge_atTop (m + 1)] with n hn
    dsimp [a]
    split_ifs with hcond
    · rw [div_eq_mul_inv]
    · exact False.elim (hcond hn)
  have hces := tendsto_cesaro_avg_of_tendsto_zero ha_tend
  have hces_c : Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (a n : ℂ)) atTop (𝓝 0) := by
    have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hces
    refine hc.congr fun N ↦ ?_
    simp [Function.comp]
  refine hces_c.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (m + 1)] with N hN
  congr 1
  have hIcc : Finset.Icc 1 N = Finset.Icc 1 m ∪ Finset.Icc (m + 1) N := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) N) := by
    rw [Finset.disjoint_left]; intro n hn1 hn2; simp only [Finset.mem_Icc] at hn1 hn2; omega
  rw [hIcc, Finset.sum_union hdisj]
  have hleft : ∑ n ∈ Finset.Icc 1 m, (a n : ℂ) = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hnm : n ≤ m := (Finset.mem_Icc.mp hn).2
    dsimp [a]
    split_ifs with hcond
    · omega
    · simp
  have hright : ∑ n ∈ Finset.Icc (m + 1) N, (a n : ℂ) =
      ∑ n ∈ Finset.Icc (m + 1) N, (deriv (innerCompBlock counterexampleSeq m n) 0) ^ ℓ := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnm : m + 1 ≤ n := (Finset.mem_Icc.mp hn).1
    dsimp [a]
    split_ifs
    rw [deriv_innerCompBlock_counterexampleSeq_zero (by omega)]
    push_cast
    rfl
  rw [hleft, zero_add, hright]

/-- **Proposition 6.1(3) (`\label{thm:counterexample}`)**: the boundary composition sequence
`{\hat{G}_n}` generated by `counterexampleSeq` is **not** ergodic on `(∂𝔻, m)`. -/
theorem not_isErgodicSeq_innerBoundarySeq_counterexampleSeq :
    ¬ IsErgodicSeq Complex.unitCircleMeasure (innerBoundarySeq counterexampleSeq) := by
  intro herg
  rw [isErgodicSeq_innerBoundarySeq_iff isInnerFunction_counterexampleSeq
    counterexampleSeq_apply_zero] at herg
  have herg1 := herg 1 le_rfl
  simp only [pow_one] at herg1
  have hlower : ∀ N : ℕ, 8 ≤ N → (1 / 128 : ℝ) ≤
      ((N : ℝ) ^ 2)⁻¹ * ∑ m ∈ Finset.Icc 1 (N - 1),
        ∑ n ∈ Finset.Icc (m + 1) N,
          (deriv (innerCompBlock counterexampleSeq m n) 0).re := by
    intro N hN
    let a : ℕ := N / 2
    let b : ℕ := N / 4
    have hb2 : 2 ≤ b := by dsimp [b]; omega
    have hN_le_8b : (N : ℝ) ≤ 8 * (b : ℝ) := by
      have hNat : N ≤ 8 * b := by dsimp [b]; omega
      exact_mod_cast hNat
    have hterm_re : ∀ m ∈ Finset.Icc 1 (N - 1), ∀ n ∈ Finset.Icc (m + 1) N,
        (deriv (innerCompBlock counterexampleSeq m n) 0).re =
          (m + 1 : ℝ) / (n + 1 : ℝ) := by
      intro m _ n hn
      have hmn : m ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
      rw [deriv_innerCompBlock_counterexampleSeq_zero hmn]
      norm_cast
    have hsub_m : Finset.Icc a (a + b - 1) ⊆ Finset.Icc 1 (N - 1) := by
      intro m hm
      simp only [Finset.mem_Icc] at hm ⊢
      dsimp [a, b] at hm; omega
    have hinner_ge : ∀ m ∈ Finset.Icc a (a + b - 1),
        (b : ℝ) * (1 / 2 : ℝ) ≤ ∑ n ∈ Finset.Icc (m + 1) N,
          (deriv (innerCompBlock counterexampleSeq m n) 0).re := by
      intro m hm
      have hm_mem := hsub_m hm
      simp only [Finset.mem_Icc] at hm
      have hsub_n : Finset.Icc (N - b + 1) N ⊆ Finset.Icc (m + 1) N := by
        intro n hn
        simp only [Finset.mem_Icc] at hn ⊢
        dsimp [a, b] at hm hn; omega
      have hbox_le : ∑ n ∈ Finset.Icc (N - b + 1) N, (1 / 2 : ℝ) ≤
          ∑ n ∈ Finset.Icc (N - b + 1) N,
            (deriv (innerCompBlock counterexampleSeq m n) 0).re := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        rw [hterm_re m hm_mem n (hsub_n hn)]
        simp only [Finset.mem_Icc] at hn
        have hratio : (n + 1 : ℝ) ≤ 2 * (m + 1 : ℝ) := by
          have hNat : n + 1 ≤ 2 * (m + 1) := by dsimp [a, b] at hm hn; omega
          exact_mod_cast hNat
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith
      have hcard_n : (Finset.Icc (N - b + 1) N).card = b := by
        rw [Nat.card_Icc]; dsimp [b]; omega
      simp only [Finset.sum_const, nsmul_eq_mul] at hbox_le
      rw [hcard_n] at hbox_le
      refine hbox_le.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_n fun n hn _ ↦ ?_)
      rw [hterm_re m hm_mem n hn]
      positivity
    have houter_ge : (b : ℝ) * ((b : ℝ) * (1 / 2 : ℝ)) ≤
        ∑ m ∈ Finset.Icc 1 (N - 1),
          ∑ n ∈ Finset.Icc (m + 1) N,
            (deriv (innerCompBlock counterexampleSeq m n) 0).re := by
      have hcard_m : (Finset.Icc a (a + b - 1)).card = b := by
        rw [Nat.card_Icc]; dsimp [a, b]; omega
      calc (b : ℝ) * ((b : ℝ) * (1 / 2 : ℝ))
          = ∑ _m ∈ Finset.Icc a (a + b - 1), ((b : ℝ) * (1 / 2 : ℝ)) := by
              simp only [Finset.sum_const, nsmul_eq_mul, hcard_m]
        _ ≤ ∑ m ∈ Finset.Icc a (a + b - 1),
              ∑ n ∈ Finset.Icc (m + 1) N,
                (deriv (innerCompBlock counterexampleSeq m n) 0).re :=
              Finset.sum_le_sum hinner_ge
        _ ≤ ∑ m ∈ Finset.Icc 1 (N - 1),
              ∑ n ∈ Finset.Icc (m + 1) N,
                (deriv (innerCompBlock counterexampleSeq m n) 0).re := by
              refine Finset.sum_le_sum_of_subset_of_nonneg hsub_m fun m hm _ ↦ ?_
              refine Finset.sum_nonneg fun n hn ↦ ?_
              rw [hterm_re m hm n hn]
              positivity
    have hN2_le : (N : ℝ) ^ 2 ≤ 64 * (b : ℝ) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) b]
    have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
    rw [le_inv_mul_iff₀ hN2_pos]
    nlinarith [sq_nonneg (b : ℝ)]
  have hlim_ge : (1 / 128 : ℝ) ≤ 0 :=
    ge_of_tendsto herg1 ((Filter.eventually_ge_atTop 8).mono hlower)
  norm_num at hlim_ge

end Counterexample

end Papers.arxiv_2405_06411
