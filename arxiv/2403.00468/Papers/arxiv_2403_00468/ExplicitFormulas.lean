module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rongrong Xu, Yuankui Ma, Taekyun Kim, Dae San Kim, and Salah Boulaaras,
"Probabilistic Central Bell Polynomials", arXiv:2403.00468 (v1),
https://arxiv.org/abs/2403.00468. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Mathlib.Probability.Moments.MGFAnalytic
public import Papers.arxiv_2403_00468.Defs

import TauCeti.Analysis.Analytic.TaylorSeries
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Explicit Partial-Sum, Probabilistic-Stirling, Infinite-Series, and Fubini Formulas

This module establishes the explicit combinatorial and probabilistic expansions of Section 2
(`Theorem 2.1`, `Theorem 2.3`, `Theorem 2.4`, `Theorem 2.5`, `Theorem 2.6`, `Equation (7)` / line
`239`, and line `170`) of Rongrong Xu, Yuankui Ma, Taekyun Kim, Dae San Kim, and Salah Boulaaras,
*Probabilistic Central Bell Polynomials* (`arXiv:2403.00468v1`,
`main.tex`).

## Main declarations

- `Papers.arxiv_2403_00468.subst_exp_add`: formal power-series exponential addition law
  $\exp(u_1 + u_2) = \exp(u_1)\, \exp(u_2)$ for series of zero constant term.
- `Papers.arxiv_2403_00468.mgf_partialSum_eq_pow`,
  `Papers.arxiv_2403_00468.mgfSeries_partialSum_eq_pow`,
  `Papers.arxiv_2403_00468.probStirlingSecond_eq_sum_partialSum`,
  `Papers.arxiv_2403_00468.moment_partialSum_eq_sum_probStirlingSecond`: partial-sum MGF power
  laws and bidirectional formulas between `probStirlingSecond` and moments of i.i.d. partial sums.
- `Papers.arxiv_2403_00468.two_pow_mul_probCentralFactorialSecond`: explicit partial-sum moment
  convolution for $2^n T^Y(n, k)$.
- `Papers.arxiv_2403_00468.probCentralBellPoly_eq_sum_probBellPoly`,
  `Papers.arxiv_2403_00468.probCentralBellPoly_eq_sum_probStirlingSecond`: expansions of
  $B_n^{(c, Y)}(x)$ in terms of `probBellPoly` and `probStirlingSecond`.
- `Papers.arxiv_2403_00468.summable_probCentralBellPoly_inner`,
  `Papers.arxiv_2403_00468.summable_probCentralBellPoly_outer`,
  `Papers.arxiv_2403_00468.probCentralBellPoly_eq_tsum_partialSum`,
  `Papers.arxiv_2403_00468.centralBellPoly_eq_tsum`: convergent double infinite-series formulas
  for $B_n^{(c, Y)}(x)$ and $B_n^{(c)}(x)$.
- `Papers.arxiv_2403_00468.probCentralFubiniPoly_eq_sum_probCentralFactorialSecond`,
  `Papers.arxiv_2403_00468.probCentralFubiniPoly_eq_sum_probStirlingSecond`: explicit expansions
  of the probabilistic central Fubini polynomials $F_n^{(c, Y)}(x)$.

## Source correspondence

Source file: `main.tex` (`arXiv:2403.00468v1`):

- Line `170` (`main.tex:169-171`): `probStirlingSecond_eq_sum_partialSum`,
  `moment_partialSum_eq_sum_probStirlingSecond`.
- Theorem `2.1` (`main.tex:197-202`): `two_pow_mul_probCentralFactorialSecond`.
- Theorem `2.3` and Equation `(7)` / line `239` (`main.tex:109-111, 230-240`):
  `summable_probCentralBellPoly_inner`, `summable_probCentralBellPoly_outer`,
  `probCentralBellPoly_eq_tsum_partialSum`, `centralBellPoly_eq_tsum`.
- Theorem `2.4` (`main.tex:250-255`): `probCentralBellPoly_eq_sum_probBellPoly`,
  `probCentralBellPoly_eq_sum_probStirlingSecond`.
- Theorem `2.5` (`main.tex:267-272`): `probCentralFubiniPoly_eq_sum_probCentralFactorialSecond`.
- Theorem `2.6` (`main.tex:282-287`): `probCentralFubiniPoly_eq_sum_probStirlingSecond`.

## Formalization Notes

- In Theorem `2.5` (`main.tex:270`, following lines `263`--`264`), the printed subscript in
  $T_n^Y(n, k)$ is a minor typographical repetition for $T^Y(n, k)$ (`probCentralFactorialSecond`);
  `probCentralFubiniPoly_eq_sum_probCentralFactorialSecond` proves the identity with $T^Y(n, k)$
  from the reciprocal generating definition `probCentralFubiniPoly`.
-/

public section

namespace Papers.arxiv_2403_00468

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Polynomial PowerSeries Topology

/-! ### Formal power-series exponential addition law -/

section FormalExpAdd

private lemma constantCoeff_subst_exp {R : Type*} [CommRing R] [Algebra ℚ R] {v : R⟦X⟧}
    (hv : PowerSeries.constantCoeff v = 0) :
    PowerSeries.constantCoeff ((PowerSeries.exp R).subst v) = 1 := by
  have hmv : MvPowerSeries.constantCoeff v = 0 := by rwa [← PowerSeries.constantCoeff_eq]
  rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero hmv,
    PowerSeries.constantCoeff_exp, map_one]

private lemma derivative_subst_exp {R : Type*} [CommRing R] [Algebra ℚ R] {v : R⟦X⟧}
    (hv : PowerSeries.constantCoeff v = 0) :
    PowerSeries.derivative (R := R) ((PowerSeries.exp R).subst v) =
      (PowerSeries.exp R).subst v * PowerSeries.derivative (R := R) v := by
  have hsub : PowerSeries.HasSubst v := PowerSeries.HasSubst.of_constantCoeff_zero' hv
  rw [PowerSeries.derivative_subst hsub, PowerSeries.derivative_exp]

private lemma subst_exp_mul_neg {R : Type*} [CommRing R] [Algebra ℚ R] {v : R⟦X⟧}
    (hv : PowerSeries.constantCoeff v = 0) :
    (PowerSeries.exp R).subst v * (PowerSeries.exp R).subst (-v) = 1 := by
  have : HasUniqueDiv R := .of_module_rat R
  have hnv : PowerSeries.constantCoeff (-v) = 0 := by rw [map_neg, hv, neg_zero]
  refine PowerSeries.derivative.ext ?_ ?_
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_subst_exp hv,
      derivative_subst_exp hnv, map_neg, PowerSeries.derivative_one]
    ring
  · rw [map_mul, constantCoeff_subst_exp hv, constantCoeff_subst_exp hnv, map_one, mul_one]

/-- Exponential addition law under formal power-series substitution:
$\exp(u_1 + u_2) = \exp(u_1)\, \exp(u_2)$ whenever $u_1, u_2 \in R\llbracket X \rrbracket$ have
zero constant term over a commutative $\mathbb{Q}$-algebra $R$. -/
theorem subst_exp_add {R : Type*} [CommRing R] [Algebra ℚ R] {u₁ u₂ : R⟦X⟧}
    (hu₁ : PowerSeries.constantCoeff u₁ = 0) (hu₂ : PowerSeries.constantCoeff u₂ = 0) :
    (PowerSeries.exp R).subst (u₁ + u₂) =
      (PowerSeries.exp R).subst u₁ * (PowerSeries.exp R).subst u₂ := by
  have : HasUniqueDiv R := .of_module_rat R
  have hsum0 : PowerSeries.constantCoeff (u₁ + u₂) = 0 := by rw [map_add, hu₁, hu₂, add_zero]
  have hnu₁ : PowerSeries.constantCoeff (-u₁) = 0 := by rw [map_neg, hu₁, neg_zero]
  have hnu₂ : PowerSeries.constantCoeff (-u₂) = 0 := by rw [map_neg, hu₂, neg_zero]
  let E₁₂ := (PowerSeries.exp R).subst (u₁ + u₂)
  let N₁ := (PowerSeries.exp R).subst (-u₁)
  let N₂ := (PowerSeries.exp R).subst (-u₂)
  have hprod_one : E₁₂ * N₁ * N₂ = 1 := by
    refine PowerSeries.derivative.ext ?_ ?_
    · rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, derivative_subst_exp hsum0, derivative_subst_exp hnu₁,
        derivative_subst_exp hnu₂, map_add, map_neg, map_neg, PowerSeries.derivative_one]
      dsimp [E₁₂, N₁, N₂]
      ring
    · rw [map_mul, map_mul, constantCoeff_subst_exp hsum0, constantCoeff_subst_exp hnu₁,
        constantCoeff_subst_exp hnu₂, map_one, mul_one, mul_one]
  calc
    E₁₂ = E₁₂ * ((N₁ * (PowerSeries.exp R).subst u₁) *
          (N₂ * (PowerSeries.exp R).subst u₂)) := by
        rw [mul_comm N₁, subst_exp_mul_neg hu₁, mul_comm N₂, subst_exp_mul_neg hu₂,
          mul_one, mul_one]
    _ = (E₁₂ * N₁ * N₂) * ((PowerSeries.exp R).subst u₁ * (PowerSeries.exp R).subst u₂) := by ring
    _ = (PowerSeries.exp R).subst u₁ * (PowerSeries.exp R).subst u₂ := by rw [hprod_one, one_mul]

private lemma subst_rescale_right {R : Type*} [CommRing R] {f g : R⟦X⟧}
    (hg : PowerSeries.constantCoeff g = 0) (c : R) :
    f.subst (PowerSeries.rescale c g) = PowerSeries.rescale c (f.subst g) := by
  have hcg : PowerSeries.constantCoeff (PowerSeries.rescale c g) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, hg]
  ext n
  rw [PowerSeries.coeff_subst_eq_sum_range f hcg n, PowerSeries.coeff_rescale,
    PowerSeries.coeff_subst_eq_sum_range f hg n, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← map_pow, PowerSeries.coeff_rescale, smul_eq_mul, smul_eq_mul]
  ring

end FormalExpAdd

/-! ### Partial-sum MGFs and explicit formulas -/

section ExplicitFormulas

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma taylorSeries_mgf_real {Y : Ω → ℝ} {μ : Measure Ω}
    (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ)) :
    TauCeti.taylorSeries (mgf Y μ) 0 = mgfSeries Y μ := by
  ext n
  rw [(hasFPowerSeriesAt_mgf hY).coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
    coeff_mgfSeries, moment_def]
  simp [div_eq_inv_mul]

/-- Moment generating function of an i.i.d. partial sum:
$E[e^{t S_k}] = (E[e^{t Y}])^k$ for all $k \in \mathbb{N}$ and $t \in \mathbb{R}$. -/
theorem mgf_partialSum_eq_pow {Y : Ω → ℝ} {Y_seq : ℕ → Ω → ℝ} {μ : Measure Ω}
    (h_indep : iIndepFun Y_seq μ)
    (h_ident : ∀ j, IdentDistrib (Y_seq j) Y μ μ) (k : ℕ) (t : ℝ) :
    mgf (partialSum Y_seq k) μ t = mgf Y μ t ^ k := by
  rw [partialSum_def, h_indep.mgf_sum₀ (fun j ↦ (h_ident j).aemeasurable_fst) (range k)]
  have hcongr : ∀ j ∈ range k, mgf (Y_seq j) μ t = mgf Y μ t :=
    fun j _ ↦ congrFun (mgf_congr_identDistrib (h_ident j)) t
  rw [prod_congr rfl hcongr, prod_const, card_range]

private lemma zero_mem_interior_integrableExpSet_partialSum {Y : Ω → ℝ} {Y_seq : ℕ → Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ))
    (h_indep : iIndepFun Y_seq μ) (h_ident : ∀ j, IdentDistrib (Y_seq j) Y μ μ) (k : ℕ) :
    (0 : ℝ) ∈ interior (integrableExpSet (partialSum Y_seq k) μ) := by
  have hsub : integrableExpSet Y μ ⊆ integrableExpSet (partialSum Y_seq k) μ := by
    intro t ht
    have hj_int : ∀ j, Integrable (fun ω ↦ Real.exp (t * Y_seq j ω)) μ := fun j ↦ by
      have heq := integrableExpSet_eq_of_mgf (mgf_congr_identDistrib (h_ident j))
      change t ∈ integrableExpSet (Y_seq j) μ
      rwa [heq]
    induction k with
    | zero =>
      simp [integrableExpSet, partialSum_zero]
    | succ m ih =>
      rw [partialSum_succ]
      have hind : partialSum Y_seq m ⟂ᵢ[μ] Y_seq m := by
        rw [partialSum_def]
        exact h_indep.indepFun_finsetSum_of_notMem₀ (fun j ↦ (h_ident j).aemeasurable_fst)
          (by simp)
      exact hind.integrable_exp_mul_add ih (hj_int m)
  exact interior_mono hsub hY

/-- Formal moment generating series of an i.i.d. partial sum:
$\mathcal{M}_{S_k, \mu}(X) = \mathcal{M}_{Y, \mu}(X)^k$ whenever $0 \in
\mathrm{interior}(\mathrm{integrableExpSet}(Y, \mu))$. -/
theorem mgfSeries_partialSum_eq_pow {Y : Ω → ℝ} {Y_seq : ℕ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ))
    (h_indep : iIndepFun Y_seq μ) (h_ident : ∀ j, IdentDistrib (Y_seq j) Y μ μ) (k : ℕ) :
    mgfSeries (partialSum Y_seq k) μ = mgfSeries Y μ ^ k := by
  have hSk := zero_mem_interior_integrableExpSet_partialSum hY h_indep h_ident k
  have hfn : mgf (partialSum Y_seq k) μ = (mgf Y μ) ^ k :=
    funext fun t ↦ mgf_partialSum_eq_pow h_indep h_ident k t
  rw [← taylorSeries_mgf_real hSk, hfn, TauCeti.taylorSeries_pow (analyticAt_mgf hY) k,
    taylorSeries_mgf_real hY]

/-- Partial-sum alternating binomial formula for `probStirlingSecond`:
$\genfrac{\{}{\}}{0pt}{}{n}{k}_Y = \frac{1}{k!} \sum_{j=0}^{k} \binom{k}{j} (-1)^{k - j}
E[S_j^n]$. -/
theorem probStirlingSecond_eq_sum_partialSum {Y : Ω → ℝ} {Y_seq : ℕ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ))
    (h_indep : iIndepFun Y_seq μ) (h_ident : ∀ j, IdentDistrib (Y_seq j) Y μ μ) (n k : ℕ) :
    probStirlingSecond Y μ n k =
      (k.factorial : ℝ)⁻¹ *
        ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) * moment (partialSum Y_seq j) n μ := by
  rw [probStirlingSecond_def, PowerSeries.coeff_smul, smul_eq_mul]
  have hpow : (mgfSeries Y μ - 1) ^ k =
      ∑ j ∈ range (k + 1),
        PowerSeries.C ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)) *
          mgfSeries (partialSum Y_seq j) μ := by
    rw [sub_eq_add_neg, add_pow]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mgfSeries_partialSum_eq_pow hY h_indep h_ident j,
      show (-1 : ℝ⟦X⟧) = PowerSeries.C (-1 : ℝ) by simp, ← map_pow, map_mul]
    calc
      mgfSeries Y μ ^ j * PowerSeries.C ((-1 : ℝ) ^ (k - j)) * (k.choose j : ℝ⟦X⟧)
        = PowerSeries.C (k.choose j : ℝ) * PowerSeries.C ((-1 : ℝ) ^ (k - j)) *
            mgfSeries Y μ ^ j := by
            rw [← map_natCast (PowerSeries.C (R := ℝ))]
            ring
      _ = _ := by rfl
  rw [hpow, map_sum, mul_left_comm (n.factorial : ℝ), mul_sum]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  rw [PowerSeries.coeff_C_mul, coeff_mgfSeries]
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hnf]

private lemma eval_descPochhammer_nat_eq_choose_mul_factorial (l r : ℕ) :
    (descPochhammer ℝ r).eval (l : ℝ) = (l.choose r : ℝ) * (r.factorial : ℝ) := by
  have hsm : (descPochhammer ℤ r).smeval (l : ℝ) = (descPochhammer ℝ r).eval (l : ℝ) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.smeval_mul,
        Polynomial.eval_mul, ih, Polynomial.smeval_sub, Polynomial.smeval_X,
        Polynomial.smeval_natCast]
      simp
  have h := Ring.descPochhammer_eq_factorial_smul_choose (l : ℝ) r
  rw [← hsm, h, nsmul_eq_mul, Ring.choose_natCast, mul_comm]

/-- Falling-factorial probabilistic-Stirling expansion of i.i.d. partial-sum moments:
$E[S_l^m] = \sum_{r=0}^{m} (l)_r \genfrac{\{}{\}}{0pt}{}{m}{r}_Y$. -/
theorem moment_partialSum_eq_sum_probStirlingSecond {Y : Ω → ℝ} {Y_seq : ℕ → Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ))
    (h_indep : iIndepFun Y_seq μ) (h_ident : ∀ j, IdentDistrib (Y_seq j) Y μ μ) (l m : ℕ) :
    moment (partialSum Y_seq l) m μ =
      ∑ r ∈ Finset.range (m + 1),
        (descPochhammer ℝ r).eval (l : ℝ) * probStirlingSecond Y μ m r := by
  have hpow : mgfSeries (partialSum Y_seq l) μ =
      ∑ r ∈ range (l + 1),
        PowerSeries.C ((descPochhammer ℝ r).eval (l : ℝ)) *
          (((r.factorial : ℝ)⁻¹) • (mgfSeries Y μ - 1) ^ r) := by
    conv_lhs =>
      rw [mgfSeries_partialSum_eq_pow hY h_indep h_ident l,
        show mgfSeries Y μ = (mgfSeries Y μ - 1) + 1 by ring, add_pow]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [one_pow, mul_one, eval_descPochhammer_nat_eq_choose_mul_factorial,
      PowerSeries.smul_eq_C_mul, ← mul_assoc, ← map_mul, mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)), mul_one,
      map_natCast, mul_comm]
  have hc := congrArg (fun f ↦ (m.factorial : ℝ) * PowerSeries.coeff m f) hpow
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [coeff_mgfSeries, ← mul_assoc, mul_inv_cancel₀ hmf, one_mul, map_sum, mul_sum] at hc
  have hl_sum : ∑ r ∈ range (l + 1), (m.factorial : ℝ) *
        PowerSeries.coeff m (PowerSeries.C ((descPochhammer ℝ r).eval (l : ℝ)) *
          (((r.factorial : ℝ)⁻¹) • (mgfSeries Y μ - 1) ^ r)) =
      ∑ r ∈ range (l + 1), (descPochhammer ℝ r).eval (l : ℝ) * probStirlingSecond Y μ m r := by
    refine sum_congr rfl fun r _ ↦ ?_
    rw [PowerSeries.coeff_C_mul, inv_factorial_smul_mgfSeries_sub_one_pow, PowerSeries.coeff_mk]
    field_simp [hmf]
  rw [hc, hl_sum]
  rcases le_or_gt l m with hlm | hml
  · refine sum_subset (range_mono (by omega)) fun r _ hnot ↦ ?_
    have hrl : l < r := Nat.lt_of_not_ge fun hle ↦ hnot (mem_range.mpr (Nat.lt_succ_of_le hle))
    rw [eval_descPochhammer_nat_eq_choose_mul_factorial, Nat.choose_eq_zero_of_lt hrl,
      Nat.cast_zero, zero_mul, zero_mul]
  · symm
    refine sum_subset (range_mono (by omega)) fun r _ hnot ↦ ?_
    have hrm : m < r := Nat.lt_of_not_ge fun hle ↦ hnot (mem_range.mpr (Nat.lt_succ_of_le hle))
    rw [probStirlingSecond_eq_zero_of_lt Y μ hrm, mul_zero]

private lemma neg_one_zpow_sub_sub (n l j : ℕ) (hl : l ≤ n) :
    (-1 : ℝ) ^ ((n : ℤ) - (l : ℤ) - (j : ℤ)) = (-1 : ℝ) ^ j * (-1 : ℝ) ^ (n - l) := by
  have hnl : ((n - l : ℕ) : ℤ) = (n : ℤ) - (l : ℤ) := Int.ofNat_sub hl
  rw [← hnl, sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg, zpow_natCast, zpow_natCast,
    inv_eq_one_div]
  rcases neg_one_pow_eq_or ℝ j with h1 | hm1
  · rw [h1]
    ring
  · rw [hm1]
    ring

/-- Explicit i.i.d. partial-sum moment formula for $2^n T^Y(n, k)$:
$$2^n T^Y(n, k) = \frac{1}{k!} \sum_{j=0}^{k} \sum_{l=0}^{n} \binom{n}{l} \binom{k}{j}
(-1)^{n - l - j} E[S_{k - j}^l] E[S_j^{n - l}].$$ -/
theorem two_pow_mul_probCentralFactorialSecond {Y : Ω → ℝ} {Y_seq : ℕ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ))
    (h_indep : iIndepFun Y_seq μ) (h_ident : ∀ j, IdentDistrib (Y_seq j) Y μ μ) (n k : ℕ) :
    (2 : ℝ) ^ n * probCentralFactorialSecond Y μ n k =
      (k.factorial : ℝ)⁻¹ *
        ∑ j ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (n + 1),
          (n.choose l : ℝ) * (k.choose j : ℝ) * (-1 : ℝ) ^ ((n : ℤ) - (l : ℤ) - (j : ℤ)) *
            moment (partialSum Y_seq (k - j)) l μ * moment (partialSum Y_seq j) (n - l) μ := by
  let a : ℝ⟦X⟧ := PowerSeries.rescale (1 / 2 : ℝ) (mgfSeries Y μ)
  let b : ℝ⟦X⟧ := PowerSeries.rescale (-1 / 2 : ℝ) (mgfSeries Y μ)
  have hpow : (a - b) ^ k =
      ∑ j ∈ range (k + 1),
        PowerSeries.C ((k.choose j : ℝ) * (-1 : ℝ) ^ j) *
          (PowerSeries.rescale (1 / 2 : ℝ) (mgfSeries (partialSum Y_seq (k - j)) μ) *
            PowerSeries.rescale (-1 / 2 : ℝ) (mgfSeries (partialSum Y_seq j) μ)) := by
    rw [sub_eq_add_neg, add_comm a (-b), add_pow]
    refine sum_congr rfl fun j _ ↦ ?_
    have ha_pow : a ^ (k - j) =
        PowerSeries.rescale (1 / 2 : ℝ) (mgfSeries (partialSum Y_seq (k - j)) μ) := by
      dsimp [a]
      rw [mgfSeries_partialSum_eq_pow hY h_indep h_ident (k - j), map_pow]
    have hb_pow : (-b) ^ j = PowerSeries.C ((-1 : ℝ) ^ j) *
        PowerSeries.rescale (-1 / 2 : ℝ) (mgfSeries (partialSum Y_seq j) μ) := by
      dsimp [b]
      rw [neg_eq_neg_one_mul, mul_pow, show (-1 : ℝ⟦X⟧) = PowerSeries.C (-1 : ℝ) by simp,
        ← map_pow, ← map_pow (PowerSeries.rescale (-1 / 2 : ℝ)),
        ← mgfSeries_partialSum_eq_pow hY h_indep h_ident j]
    rw [hb_pow, ha_pow, ← map_natCast (PowerSeries.C (R := ℝ)) (k.choose j), map_mul]
    ring
  rw [probCentralFactorialSecond_def, PowerSeries.coeff_smul, smul_eq_mul]
  change (2 : ℝ) ^ n * ((n.factorial : ℝ) * ((k.factorial : ℝ)⁻¹ *
      PowerSeries.coeff n ((a - b) ^ k))) = _
  rw [hpow, map_sum, mul_left_comm (n.factorial : ℝ), ← mul_assoc ((2 : ℝ) ^ n),
    mul_comm ((2 : ℝ) ^ n) ((k.factorial : ℝ)⁻¹), mul_assoc, mul_sum, mul_sum]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← mul_assoc ((2 : ℝ) ^ n),
    mul_left_comm ((2 : ℝ) ^ n * _), mul_sum]
  calc
    (k.choose j : ℝ) * (-1 : ℝ) ^ j *
        ∑ l ∈ range (n + 1), (2 : ℝ) ^ n * (n.factorial : ℝ) *
          (PowerSeries.coeff l
              (PowerSeries.rescale (1 / 2 : ℝ) (mgfSeries (partialSum Y_seq (k - j)) μ)) *
            PowerSeries.coeff (n - l)
              (PowerSeries.rescale (-1 / 2 : ℝ) (mgfSeries (partialSum Y_seq j) μ)))
      = ∑ l ∈ range (n + 1), (k.choose j : ℝ) * (-1 : ℝ) ^ j *
          ((2 : ℝ) ^ n * (n.factorial : ℝ) *
            (PowerSeries.coeff l
                (PowerSeries.rescale (1 / 2 : ℝ) (mgfSeries (partialSum Y_seq (k - j)) μ)) *
              PowerSeries.coeff (n - l)
                (PowerSeries.rescale (-1 / 2 : ℝ) (mgfSeries (partialSum Y_seq j) μ)))) := by
        rw [mul_sum]
    _ = _ := by
      refine sum_congr rfl fun l hl ↦ ?_
      have hln : l ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hl)
      rw [PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, coeff_mgfSeries, coeff_mgfSeries,
        neg_one_zpow_sub_sub n l j hln]
      have hch : (n.choose l : ℝ) * (l.factorial : ℝ) * ((n - l).factorial : ℝ) =
          (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hln
      have hlf : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
      have hnlf : ((n - l).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - l))
      have h2pow : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ l * (-1 / 2 : ℝ) ^ (n - l) =
          (-1 : ℝ) ^ (n - l) := by
        have hn_split : (2 : ℝ) ^ n = (2 : ℝ) ^ l * (2 : ℝ) ^ (n - l) := by
          rw [← pow_add, Nat.add_sub_of_le hln]
        have hneg : (-1 / 2 : ℝ) ^ (n - l) = (-1 : ℝ) ^ (n - l) * (1 / 2 : ℝ) ^ (n - l) := by
          rw [← mul_pow]
          ring_nf
        have h1 : (2 : ℝ) ^ l * (1 / 2 : ℝ) ^ l = 1 := by rw [← mul_pow]; norm_num
        have h2 : (2 : ℝ) ^ (n - l) * (1 / 2 : ℝ) ^ (n - l) = 1 := by rw [← mul_pow]; norm_num
        rw [hn_split, hneg]
        calc
          (2 : ℝ) ^ l * (2 : ℝ) ^ (n - l) * (1 / 2) ^ l *
              ((-1) ^ (n - l) * (1 / 2) ^ (n - l))
            = (-1 : ℝ) ^ (n - l) * ((2 : ℝ) ^ l * (1 / 2) ^ l) *
                ((2 : ℝ) ^ (n - l) * (1 / 2) ^ (n - l)) := by ring
          _ = (-1 : ℝ) ^ (n - l) := by rw [h1, h2]; ring
      have hfac_eq : (n.factorial : ℝ) * (l.factorial : ℝ)⁻¹ * ((n - l).factorial : ℝ)⁻¹ =
          (n.choose l : ℝ) := by
        field_simp [hlf, hnlf]
        linarith
      calc
        (k.choose j : ℝ) * (-1 : ℝ) ^ j *
            ((2 : ℝ) ^ n * (n.factorial : ℝ) *
              ((1 / 2 : ℝ) ^ l * ((l.factorial : ℝ)⁻¹ *
                  moment (partialSum Y_seq (k - j)) l μ) *
                ((-1 / 2 : ℝ) ^ (n - l) * (((n - l).factorial : ℝ)⁻¹ *
                  moment (partialSum Y_seq j) (n - l) μ))))
          = ((n.factorial : ℝ) * (l.factorial : ℝ)⁻¹ * ((n - l).factorial : ℝ)⁻¹) *
              (k.choose j : ℝ) * ((-1 : ℝ) ^ j *
                ((2 : ℝ) ^ n * (1 / 2 : ℝ) ^ l * (-1 / 2 : ℝ) ^ (n - l))) *
              moment (partialSum Y_seq (k - j)) l μ *
              moment (partialSum Y_seq j) (n - l) μ := by ring
        _ = _ := by rw [hfac_eq, h2pow]

/-- Convolution of `probBellPoly` at $x$ and $-x$ yielding `probCentralBellPoly`:
$$B_n^{(c, Y)}(x) = \left(\frac{1}{2}\right)^n \sum_{k=0}^{n} (-1)^k \binom{n}{k}
\phi_{n - k}^Y(x)\, \phi_k^Y(-x).$$ -/
theorem probCentralBellPoly_eq_sum_probBellPoly (Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ) (x : ℝ) :
    probCentralBellPoly Y μ n x =
      (1 / 2 : ℝ) ^ n *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * (n.choose k : ℝ) *
            probBellPoly Y μ (n - k) x * probBellPoly Y μ k (-x) := by
  let w₁ : ℝ⟦X⟧ := PowerSeries.C x * (mgfSeries Y μ - 1)
  let w₂ : ℝ⟦X⟧ := PowerSeries.C (-x) * (mgfSeries Y μ - 1)
  have hw₁0 : PowerSeries.constantCoeff w₁ = 0 := by
    rw [map_mul, map_sub, constantCoeff_mgfSeries, map_one, sub_self, mul_zero]
  have hw₂0 : PowerSeries.constantCoeff w₂ = 0 := by
    rw [map_mul, map_sub, constantCoeff_mgfSeries, map_one, sub_self, mul_zero]
  let u₁ : ℝ⟦X⟧ := PowerSeries.rescale (1 / 2 : ℝ) w₁
  let u₂ : ℝ⟦X⟧ := PowerSeries.rescale (-1 / 2 : ℝ) w₂
  have hu₁0 : PowerSeries.constantCoeff u₁ = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, hw₁0]
  have hu₂0 : PowerSeries.constantCoeff u₂ = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, hw₂0]
  have hu_sum : u₁ + u₂ = PowerSeries.C x *
      (PowerSeries.rescale (1 / 2 : ℝ) (mgfSeries Y μ) -
        PowerSeries.rescale (-1 / 2 : ℝ) (mgfSeries Y μ)) := by
    ext m
    cases m with
    | zero =>
      rw [map_add, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hu₁0, hu₂0, add_zero,
        PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale]
      simp
    | succ m =>
      simp only [u₁, u₂, w₁, w₂, map_add, map_sub, PowerSeries.coeff_rescale,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_one, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte]
      ring
  have hprod := subst_exp_add hu₁0 hu₂0
  rw [hu_sum, subst_exp_probCentralBellPoly Y μ x, subst_rescale_right hw₁0,
    subst_rescale_right hw₂0, subst_exp_probBellPoly Y μ x, subst_exp_probBellPoly Y μ (-x)]
    at hprod
  have hc := congrArg (fun f ↦ (n.factorial : ℝ) * PowerSeries.coeff n f) hprod
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [PowerSeries.coeff_mk, ← mul_assoc, mul_inv_cancel₀ hnf, one_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← sum_range_reflect] at hc
  rw [hc, mul_sum, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [Nat.add_one_sub_one, Nat.sub_sub_self hkn, PowerSeries.coeff_rescale,
    PowerSeries.coeff_rescale, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  have hch : (n.choose k : ℝ) * ((n - k).factorial : ℝ) * (k.factorial : ℝ) =
      (n.factorial : ℝ) := by
    have hnat : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
        (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    linarith
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnkf : ((n - k).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hfac : (n.factorial : ℝ) * ((n - k).factorial : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ =
      (n.choose k : ℝ) := by
    field_simp [hkf, hnkf]
    linarith
  have hpow2 : (1 / 2 : ℝ) ^ (n - k) * (-1 / 2 : ℝ) ^ k =
      (1 / 2 : ℝ) ^ n * (-1 : ℝ) ^ k := by
    have hneg : (-1 / 2 : ℝ) ^ k = (-1 : ℝ) ^ k * (1 / 2 : ℝ) ^ k := by
      rw [← mul_pow]
      ring_nf
    rw [hneg, mul_left_comm, ← pow_add, Nat.sub_add_cancel hkn, mul_comm ((-1 : ℝ) ^ k)]
  calc
    (n.factorial : ℝ) * ((1 / 2 : ℝ) ^ (n - k) *
        (((n - k).factorial : ℝ)⁻¹ * probBellPoly Y μ (n - k) x) *
      ((-1 / 2 : ℝ) ^ k * ((k.factorial : ℝ)⁻¹ * probBellPoly Y μ k (-x))))
      = ((n.factorial : ℝ) * ((n - k).factorial : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹) *
          ((1 / 2 : ℝ) ^ (n - k) * (-1 / 2 : ℝ) ^ k) *
          probBellPoly Y μ (n - k) x * probBellPoly Y μ k (-x) := by ring
    _ = _ := by
      rw [hfac, hpow2]
      ring

/-- Explicit expansion of `probCentralBellPoly` in terms of `probStirlingSecond`:
$$B_n^{(c, Y)}(x) = \left(\frac{1}{2}\right)^n \sum_{k=0}^{n} \sum_{j=0}^{k} \sum_{l=0}^{n - k}
(-1)^{j + k} \binom{n}{k} \genfrac{\{}{\}}{0pt}{}{n - k}{l}_Y \genfrac{\{}{\}}{0pt}{}{k}{j}_Y
x^{j + l}.$$ -/
theorem probCentralBellPoly_eq_sum_probStirlingSecond (Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ) (x : ℝ) :
    probCentralBellPoly Y μ n x =
      (1 / 2 : ℝ) ^ n *
        ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1),
          ∑ l ∈ Finset.range (n - k + 1),
            (-1 : ℝ) ^ (j + k) * (n.choose k : ℝ) *
              probStirlingSecond Y μ (n - k) l * probStirlingSecond Y μ k j * x ^ (j + l) := by
  rw [probCentralBellPoly_eq_sum_probBellPoly Y μ n x]
  congr 1
  refine sum_congr rfl fun k _ ↦ ?_
  rw [probBellPoly_def Y μ (n - k) x, probBellPoly_def Y μ k (-x), mul_assoc, sum_mul, mul_sum]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun l _ ↦ ?_
  have hnx : (-x) ^ j = (-1 : ℝ) ^ j * x ^ j := by
    rw [neg_eq_neg_one_mul, mul_pow]
  rw [hnx, pow_add (-1 : ℝ) j k, pow_add x j l]
  ring

private lemma hasSum_pow_div_factorial_exp (z : ℝ) :
    HasSum (fun q : ℕ ↦ z ^ q / (q.factorial : ℝ)) (Real.exp z) := by
  simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp z

private lemma hasSum_pow_div_factorial_mul_descPochhammer (z : ℝ) (r : ℕ) :
    HasSum (fun l : ℕ ↦ z ^ l / (l.factorial : ℝ) * (descPochhammer ℝ r).eval (l : ℝ))
      (Real.exp z * z ^ r) := by
  rw [← hasSum_nat_add_iff' r]
  have hzero : ∑ i ∈ range r,
      z ^ i / (i.factorial : ℝ) * (descPochhammer ℝ r).eval (i : ℝ) = 0 := by
    refine sum_eq_zero fun i hi ↦ ?_
    rw [eval_descPochhammer_nat_eq_choose_mul_factorial, Nat.choose_eq_zero_of_lt (mem_range.mp hi),
      Nat.cast_zero, zero_mul, mul_zero]
  rw [hzero, sub_zero, mul_comm (Real.exp z) (z ^ r)]
  refine ((hasSum_pow_div_factorial_exp z).mul_left (z ^ r)).congr_fun fun q ↦ ?_
  rw [eval_descPochhammer_nat_eq_choose_mul_factorial]
  have hch : ((q + r).choose r : ℝ) * (r.factorial : ℝ) * (q.factorial : ℝ) =
      ((q + r).factorial : ℝ) := by
    have hle : r ≤ q + r := Nat.le_add_left r q
    have hnat := Nat.choose_mul_factorial_mul_factorial hle
    rw [Nat.add_sub_cancel_right] at hnat
    exact_mod_cast hnat
  have hqf : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  have hqrf : ((q + r).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (q + r))
  rw [pow_add z q r]
  field_simp [hqf, hqrf]
  linear_combination z ^ r * z ^ q * hch

private lemma hasSum_pow_div_factorial_mul_moment_partialSum {Y : Ω → ℝ} {Y_seq : ℕ → Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ))
    (h_indep : iIndepFun Y_seq μ) (h_ident : ∀ j, IdentDistrib (Y_seq j) Y μ μ) (m : ℕ)
    (z : ℝ) :
    HasSum (fun l : ℕ ↦ z ^ l / (l.factorial : ℝ) * moment (partialSum Y_seq l) m μ)
      (Real.exp z * probBellPoly Y μ m z) := by
  have hsum : HasSum
      (fun l : ℕ ↦ ∑ r ∈ range (m + 1),
        probStirlingSecond Y μ m r *
          (z ^ l / (l.factorial : ℝ) * (descPochhammer ℝ r).eval (l : ℝ)))
      (∑ r ∈ range (m + 1), probStirlingSecond Y μ m r * (Real.exp z * z ^ r)) :=
    hasSum_sum fun r _ ↦
      (hasSum_pow_div_factorial_mul_descPochhammer z r).mul_left (probStirlingSecond Y μ m r)
  have hrhs : ∑ r ∈ range (m + 1), probStirlingSecond Y μ m r * (Real.exp z * z ^ r) =
      Real.exp z * probBellPoly Y μ m z := by
    rw [probBellPoly_def, mul_sum]
    exact sum_congr rfl fun r _ ↦ by ring
  rw [← hrhs]
  refine hsum.congr_fun fun l ↦ ?_
  rw [moment_partialSum_eq_sum_probStirlingSecond hY h_indep h_ident l m, mul_sum]
  exact sum_congr rfl fun r _ ↦ by ring

private lemma hasSum_probCentralBellPoly_inner {Y : Ω → ℝ} {Y_seq : ℕ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ))
    (h_indep : iIndepFun Y_seq μ) (h_ident : ∀ j, IdentDistrib (Y_seq j) Y μ μ)
    (n : ℕ) (x : ℝ) (l : ℕ) :
    HasSum
      (fun j : ℕ ↦
        x ^ (l + j) / ((l.factorial : ℝ) * (j.factorial : ℝ)) * (-1 : ℝ) ^ j *
          ∑ m ∈ Finset.range (n + 1),
            (n.choose m : ℝ) * (-1 : ℝ) ^ (n - m) *
              moment (partialSum Y_seq l) m μ * moment (partialSum Y_seq j) (n - m) μ)
      (∑ m ∈ range (n + 1),
        ((n.choose m : ℝ) * (-1 : ℝ) ^ (n - m) *
          (Real.exp (-x) * probBellPoly Y μ (n - m) (-x))) *
          (x ^ l / (l.factorial : ℝ) * moment (partialSum Y_seq l) m μ)) := by
  have hsum : HasSum
      (fun j : ℕ ↦ ∑ m ∈ range (n + 1),
        ((n.choose m : ℝ) * (-1 : ℝ) ^ (n - m) *
          (x ^ l / (l.factorial : ℝ) * moment (partialSum Y_seq l) m μ)) *
          ((-x) ^ j / (j.factorial : ℝ) * moment (partialSum Y_seq j) (n - m) μ))
      (∑ m ∈ range (n + 1),
        ((n.choose m : ℝ) * (-1 : ℝ) ^ (n - m) *
          (x ^ l / (l.factorial : ℝ) * moment (partialSum Y_seq l) m μ)) *
          (Real.exp (-x) * probBellPoly Y μ (n - m) (-x))) :=
    hasSum_sum fun m _ ↦
      (hasSum_pow_div_factorial_mul_moment_partialSum hY h_indep h_ident (n - m) (-x)).mul_left _
  have hrhs : ∑ m ∈ range (n + 1),
        ((n.choose m : ℝ) * (-1 : ℝ) ^ (n - m) *
          (x ^ l / (l.factorial : ℝ) * moment (partialSum Y_seq l) m μ)) *
          (Real.exp (-x) * probBellPoly Y μ (n - m) (-x)) =
      ∑ m ∈ range (n + 1),
        ((n.choose m : ℝ) * (-1 : ℝ) ^ (n - m) *
          (Real.exp (-x) * probBellPoly Y μ (n - m) (-x))) *
          (x ^ l / (l.factorial : ℝ) * moment (partialSum Y_seq l) m μ) :=
    sum_congr rfl fun _ _ ↦ by ring
  rw [← hrhs]
  refine hsum.congr_fun fun j ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  have hnx : (-x) ^ j = x ^ j * (-1 : ℝ) ^ j := by
    rw [neg_eq_neg_one_mul, mul_pow, mul_comm]
  rw [hnx, pow_add x l j, ← div_mul_div_comm]
  ring

/-- Summability of the inner $j$-series in the double infinite-series representation of
`probCentralBellPoly`. -/
theorem summable_probCentralBellPoly_inner {Y : Ω → ℝ} {Y_seq : ℕ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ))
    (h_indep : iIndepFun Y_seq μ) (h_ident : ∀ j, IdentDistrib (Y_seq j) Y μ μ)
    (n : ℕ) (x : ℝ) (l : ℕ) :
    Summable fun j : ℕ ↦
      x ^ (l + j) / ((l.factorial : ℝ) * (j.factorial : ℝ)) * (-1 : ℝ) ^ j *
        ∑ m ∈ Finset.range (n + 1),
          (n.choose m : ℝ) * (-1 : ℝ) ^ (n - m) *
            moment (partialSum Y_seq l) m μ * moment (partialSum Y_seq j) (n - m) μ :=
  (hasSum_probCentralBellPoly_inner hY h_indep h_ident n x l).summable

/-- Summability of the outer $l$-series in the double infinite-series representation of
`probCentralBellPoly`. -/
theorem summable_probCentralBellPoly_outer {Y : Ω → ℝ} {Y_seq : ℕ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ))
    (h_indep : iIndepFun Y_seq μ) (h_ident : ∀ j, IdentDistrib (Y_seq j) Y μ μ)
    (n : ℕ) (x : ℝ) :
    Summable fun l : ℕ ↦ ∑' j : ℕ,
      x ^ (l + j) / ((l.factorial : ℝ) * (j.factorial : ℝ)) * (-1 : ℝ) ^ j *
        ∑ m ∈ Finset.range (n + 1),
          (n.choose m : ℝ) * (-1 : ℝ) ^ (n - m) *
            moment (partialSum Y_seq l) m μ * moment (partialSum Y_seq j) (n - m) μ := by
  simp_rw [fun l ↦ (hasSum_probCentralBellPoly_inner hY h_indep h_ident n x l).tsum_eq]
  exact (hasSum_sum fun m _ ↦
    (hasSum_pow_div_factorial_mul_moment_partialSum hY h_indep h_ident m x).mul_left _).summable

/-- Convergent double infinite-series expansion of `probCentralBellPoly` in terms of i.i.d.
partial-sum moments:
$$B_n^{(c, Y)}(x) = \frac{1}{2^n} \sum_{l=0}^{\infty} \sum_{j=0}^{\infty}
\frac{x^{l + j}}{l!\, j!} (-1)^j \sum_{m=0}^{n} \binom{n}{m} (-1)^{n - m} E[S_l^m] E[S_j^{n - m}].$$
-/
theorem probCentralBellPoly_eq_tsum_partialSum {Y : Ω → ℝ} {Y_seq : ℕ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ))
    (h_indep : iIndepFun Y_seq μ) (h_ident : ∀ j, IdentDistrib (Y_seq j) Y μ μ)
    (n : ℕ) (x : ℝ) :
    probCentralBellPoly Y μ n x =
      (1 / 2 : ℝ) ^ n *
        ∑' l : ℕ, ∑' j : ℕ,
          x ^ (l + j) / ((l.factorial : ℝ) * (j.factorial : ℝ)) * (-1 : ℝ) ^ j *
            ∑ m ∈ Finset.range (n + 1),
              (n.choose m : ℝ) * (-1 : ℝ) ^ (n - m) *
                moment (partialSum Y_seq l) m μ * moment (partialSum Y_seq j) (n - m) μ := by
  simp_rw [fun l ↦ (hasSum_probCentralBellPoly_inner hY h_indep h_ident n x l).tsum_eq]
  have houter : HasSum
      (fun l : ℕ ↦ ∑ m ∈ range (n + 1),
        ((n.choose m : ℝ) * (-1 : ℝ) ^ (n - m) *
          (Real.exp (-x) * probBellPoly Y μ (n - m) (-x))) *
          (x ^ l / (l.factorial : ℝ) * moment (partialSum Y_seq l) m μ))
      (∑ m ∈ range (n + 1),
        ((n.choose m : ℝ) * (-1 : ℝ) ^ (n - m) *
          (Real.exp (-x) * probBellPoly Y μ (n - m) (-x))) *
          (Real.exp x * probBellPoly Y μ m x)) :=
    hasSum_sum fun m _ ↦
      (hasSum_pow_div_factorial_mul_moment_partialSum hY h_indep h_ident m x).mul_left _
  rw [houter.tsum_eq, probCentralBellPoly_eq_sum_probBellPoly Y μ n x, ← sum_range_reflect]
  congr 1
  refine sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have hexp1 : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [Nat.add_one_sub_one, Nat.choose_symm hmn, Nat.sub_sub_self hmn]
  linear_combination (n.choose m : ℝ) * (-1 : ℝ) ^ (n - m) *
    probBellPoly Y μ m x * probBellPoly Y μ (n - m) (-x) * hexp1.symm

/-- Exponential-generating identity for integer powers weighted by Poisson/exponential factors:
$\sum_{l=0}^{\infty} \frac{z^l}{l!} l^m = e^z \phi_m(z)$. -/
theorem hasSum_pow_div_factorial_mul_pow (m : ℕ) (z : ℝ) :
    HasSum (fun l : ℕ ↦ z ^ l / (l.factorial : ℝ) * (l : ℝ) ^ m)
      (Real.exp z * Combinatorics.touchardBellPoly m z) := by
  have hsum : HasSum
      (fun l : ℕ ↦ ∑ r ∈ range (m + 1),
        (Nat.stirlingSecond m r : ℝ) *
          (z ^ l / (l.factorial : ℝ) * (descPochhammer ℝ r).eval (l : ℝ)))
      (∑ r ∈ range (m + 1), (Nat.stirlingSecond m r : ℝ) * (Real.exp z * z ^ r)) :=
    hasSum_sum fun r _ ↦
      (hasSum_pow_div_factorial_mul_descPochhammer z r).mul_left (Nat.stirlingSecond m r : ℝ)
  have hrhs : ∑ r ∈ range (m + 1), (Nat.stirlingSecond m r : ℝ) * (Real.exp z * z ^ r) =
      Real.exp z * Combinatorics.touchardBellPoly m z := by
    rw [Combinatorics.touchardBellPoly_def, mul_sum]
    exact sum_congr rfl fun r _ ↦ by ring
  rw [← hrhs]
  refine hsum.congr_fun fun l ↦ ?_
  rw [pow_eq_sum_stirlingSecond_descPochhammer (l : ℝ) m, mul_sum]
  exact sum_congr rfl fun r _ ↦ by ring

/-- Classical central Bell double infinite-series expansion (`Y = 1` specialization):
$$B_n^{(c)}(x) = \sum_{l=0}^{\infty} \sum_{j=0}^{\infty} \binom{l + j}{l} (-1)^j
\frac{x^{l + j}}{(l + j)!} \left(\frac{l}{2} - \frac{j}{2}\right)^n.$$ -/
theorem centralBellPoly_eq_tsum (n : ℕ) (x : ℝ) :
    centralBellPoly ℝ n x =
      ∑' l : ℕ, ∑' j : ℕ,
        (((l + j).choose l : ℝ) * (-1 : ℝ) ^ j * (x ^ (l + j) / ((l + j).factorial : ℝ)) *
          ((l : ℝ) / 2 - (j : ℝ) / 2) ^ n) := by
  let μ0 : Measure Unit := Measure.dirac ()
  have hconv := probCentralBellPoly_eq_sum_probBellPoly (fun _ : Unit ↦ (1 : ℝ)) μ0 n x
  rw [probCentralBellPoly_const_one] at hconv
  simp_rw [probBellPoly_const_one] at hconv
  have hinner : ∀ l : ℕ,
      (∑' j : ℕ, ((l + j).choose l : ℝ) * (-1 : ℝ) ^ j *
          (x ^ (l + j) / ((l + j).factorial : ℝ)) * ((l : ℝ) / 2 - (j : ℝ) / 2) ^ n) =
        (1 / 2 : ℝ) ^ n * ∑ m ∈ range (n + 1),
          ((n.choose m : ℝ) * (-1 : ℝ) ^ (n - m) *
            (Real.exp (-x) * Combinatorics.touchardBellPoly (n - m) (-x))) *
            (x ^ l / (l.factorial : ℝ) * (l : ℝ) ^ m) := fun l ↦ by
    have hsum : HasSum
        (fun j : ℕ ↦ ∑ m ∈ range (n + 1),
          ((1 / 2 : ℝ) ^ n * (n.choose m : ℝ) * (-1 : ℝ) ^ (n - m) *
            (x ^ l / (l.factorial : ℝ) * (l : ℝ) ^ m)) *
            ((-x) ^ j / (j.factorial : ℝ) * (j : ℝ) ^ (n - m)))
        (∑ m ∈ range (n + 1),
          ((1 / 2 : ℝ) ^ n * (n.choose m : ℝ) * (-1 : ℝ) ^ (n - m) *
            (x ^ l / (l.factorial : ℝ) * (l : ℝ) ^ m)) *
            (Real.exp (-x) * Combinatorics.touchardBellPoly (n - m) (-x))) :=
      hasSum_sum fun m _ ↦ (hasSum_pow_div_factorial_mul_pow (n - m) (-x)).mul_left _
    have hsum' : HasSum
        (fun j : ℕ ↦ ((l + j).choose l : ℝ) * (-1 : ℝ) ^ j *
          (x ^ (l + j) / ((l + j).factorial : ℝ)) * ((l : ℝ) / 2 - (j : ℝ) / 2) ^ n)
        (∑ m ∈ range (n + 1),
          ((1 / 2 : ℝ) ^ n * (n.choose m : ℝ) * (-1 : ℝ) ^ (n - m) *
            (x ^ l / (l.factorial : ℝ) * (l : ℝ) ^ m)) *
            (Real.exp (-x) * Combinatorics.touchardBellPoly (n - m) (-x))) :=
      hsum.congr_fun fun j ↦ by
        have hch : ((l + j).choose l : ℝ) * (l.factorial : ℝ) * (j.factorial : ℝ) =
            ((l + j).factorial : ℝ) := by
          have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right l j)
          rw [Nat.add_sub_cancel_left] at hnat
          exact_mod_cast hnat
        have hlf : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
        have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
        have hljf : ((l + j).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (l + j))
        have hdiv : ((l + j).choose l : ℝ) * (x ^ (l + j) / ((l + j).factorial : ℝ)) =
            x ^ (l + j) / ((l.factorial : ℝ) * (j.factorial : ℝ)) := by
          field_simp [hlf, hjf, hljf]
          linear_combination x ^ (l + j) * hch
        have hhalf : ((l : ℝ) / 2 - (j : ℝ) / 2) ^ n =
            (1 / 2 : ℝ) ^ n * ∑ m ∈ range (n + 1),
              (n.choose m : ℝ) * (-1 : ℝ) ^ (n - m) * (l : ℝ) ^ m * (j : ℝ) ^ (n - m) := by
          have hbin : ((l : ℝ) - (j : ℝ)) ^ n = ∑ m ∈ range (n + 1),
              (n.choose m : ℝ) * (-1 : ℝ) ^ (n - m) * (l : ℝ) ^ m * (j : ℝ) ^ (n - m) := by
            rw [sub_eq_add_neg, add_pow]
            refine sum_congr rfl fun m _ ↦ ?_
            rw [neg_eq_neg_one_mul (j : ℝ), mul_pow]
            ring
          rw [← hbin, ← mul_pow]
          congr 1
          ring
        calc
          ((l + j).choose l : ℝ) * (-1 : ℝ) ^ j * (x ^ (l + j) / ((l + j).factorial : ℝ)) *
              ((l : ℝ) / 2 - (j : ℝ) / 2) ^ n
            = ((-1 : ℝ) ^ j * (((l + j).choose l : ℝ) *
                (x ^ (l + j) / ((l + j).factorial : ℝ)))) *
                ((l : ℝ) / 2 - (j : ℝ) / 2) ^ n := by ring
          _ = ((-1 : ℝ) ^ j * (x ^ (l + j) / ((l.factorial : ℝ) * (j.factorial : ℝ)))) *
                ((1 / 2 : ℝ) ^ n * ∑ m ∈ range (n + 1),
                  (n.choose m : ℝ) * (-1 : ℝ) ^ (n - m) *
                    (l : ℝ) ^ m * (j : ℝ) ^ (n - m)) := by rw [hdiv, hhalf]
          _ = _ := by
              rw [← mul_assoc, mul_sum]
              refine sum_congr rfl fun m _ ↦ ?_
              have hnx : (-x) ^ j = x ^ j * (-1 : ℝ) ^ j := by
                rw [neg_eq_neg_one_mul, mul_pow, mul_comm]
              rw [hnx, pow_add x l j, ← div_mul_div_comm]
              ring
    rw [hsum'.tsum_eq, mul_sum]
    exact sum_congr rfl fun m _ ↦ by ring
  simp_rw [hinner]
  rw [tsum_mul_left]
  have houter : HasSum
      (fun l : ℕ ↦ ∑ m ∈ range (n + 1),
        ((n.choose m : ℝ) * (-1 : ℝ) ^ (n - m) *
          (Real.exp (-x) * Combinatorics.touchardBellPoly (n - m) (-x))) *
          (x ^ l / (l.factorial : ℝ) * (l : ℝ) ^ m))
      (∑ m ∈ range (n + 1),
        ((n.choose m : ℝ) * (-1 : ℝ) ^ (n - m) *
          (Real.exp (-x) * Combinatorics.touchardBellPoly (n - m) (-x))) *
          (Real.exp x * Combinatorics.touchardBellPoly m x)) :=
    hasSum_sum fun m _ ↦ (hasSum_pow_div_factorial_mul_pow m x).mul_left _
  rw [houter.tsum_eq, hconv, ← sum_range_reflect]
  congr 1
  refine sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have hexp1 : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [Nat.add_one_sub_one, Nat.choose_symm hmn, Nat.sub_sub_self hmn]
  linear_combination (n.choose m : ℝ) * (-1 : ℝ) ^ (n - m) *
    Combinatorics.touchardBellPoly m x * Combinatorics.touchardBellPoly (n - m) (-x) * hexp1.symm

private lemma rescale_C_real (c a : ℝ) :
    PowerSeries.rescale c (PowerSeries.C a) = PowerSeries.C a := by
  ext m
  cases m with
  | zero =>
    rw [PowerSeries.coeff_rescale, pow_zero, one_mul]
  | succ m =>
    simp [PowerSeries.coeff_rescale]

/-- Explicit expansion of `probCentralFubiniPoly` in terms of `probCentralFactorialSecond`:
$$F_n^{(c, Y)}(x) = \sum_{k=0}^{n} k!\, T^Y(n, k)\, x^k.$$ -/
theorem probCentralFubiniPoly_eq_sum_probCentralFactorialSecond (Y : Ω → ℝ) (μ : Measure Ω)
    (n : ℕ) (x : ℝ) :
    probCentralFubiniPoly Y μ n x =
      ∑ k ∈ Finset.range (n + 1),
        (k.factorial : ℝ) * probCentralFactorialSecond Y μ n k * x ^ k := by
  let d : ℝ⟦X⟧ := PowerSeries.rescale (1 / 2 : ℝ) (mgfSeries Y μ) -
    PowerSeries.rescale (-1 / 2 : ℝ) (mgfSeries Y μ)
  let u : ℝ⟦X⟧ := PowerSeries.C x * d
  have hu0 : PowerSeries.constantCoeff u = 0 := by
    rw [map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply (φ := d), map_sub,
      PowerSeries.coeff_rescale, PowerSeries.coeff_rescale]
    simp
  let geom : ℝ⟦X⟧ := PowerSeries.mk fun _ ↦ (1 : ℝ)
  have hgeom : (1 - PowerSeries.X : ℝ⟦X⟧) * geom = 1 := by
    ext m
    cases m with
    | zero => simp [geom, sub_mul]
    | succ m =>
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m))]
      simp [geom]
  have hsub : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero' hu0
  have hprod : (1 - u) * geom.subst u = 1 := by
    have h1 : (1 - PowerSeries.X : ℝ⟦X⟧).subst u = 1 - u := by
      rw [PowerSeries.subst_sub hsub, PowerSeries.subst_one, PowerSeries.subst_X hsub]
    rw [← h1, ← PowerSeries.subst_mul hsub, hgeom, PowerSeries.subst_one]
  have hconst : PowerSeries.constantCoeff (1 - u) = ((1 : ℝˣ) : ℝ) := by
    rw [map_sub, map_one, hu0, sub_zero]
    rfl
  have hinv : PowerSeries.invOfUnit (1 - u) 1 = geom.subst u := by
    calc
      PowerSeries.invOfUnit (1 - u) 1
        = PowerSeries.invOfUnit (1 - u) 1 * ((1 - u) * geom.subst u) := by rw [hprod, mul_one]
      _ = geom.subst u := by rw [← mul_assoc, PowerSeries.invOfUnit_mul _ 1 hconst, one_mul]
  rw [probCentralFubiniPoly_def]
  change (n.factorial : ℝ) * PowerSeries.coeff n (PowerSeries.invOfUnit (1 - u) 1) = _
  rw [hinv, PowerSeries.coeff_subst_eq_sum_range geom hu0 n, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  have hc := congrArg (PowerSeries.coeff n) (inv_factorial_smul_centralDiff_mgfSeries_pow Y μ k)
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_mk, smul_eq_mul] at hc
  change (k.factorial : ℝ)⁻¹ * PowerSeries.coeff n (d ^ k) = _ at hc
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hd_coeff : PowerSeries.coeff n (d ^ k) =
      (k.factorial : ℝ) * ((n.factorial : ℝ)⁻¹ * probCentralFactorialSecond Y μ n k) := by
    calc
      PowerSeries.coeff n (d ^ k)
        = (k.factorial : ℝ) * ((k.factorial : ℝ)⁻¹ * PowerSeries.coeff n (d ^ k)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hkf, one_mul]
      _ = _ := by rw [hc]
  rw [smul_eq_mul]
  dsimp [geom, u]
  rw [PowerSeries.coeff_mk, one_mul, mul_pow, ← map_pow, PowerSeries.coeff_C_mul, hd_coeff]
  field_simp [hnf]

/-- Explicit expansion of `probCentralFubiniPoly` in terms of `probStirlingSecond`:
$$F_n^{(c, Y)}(x) = \frac{1}{2^n} \sum_{k=0}^{n} \sum_{j=0}^{k} \sum_{i = k - j}^{n - j}
(-1)^{n - i - j} k! \genfrac{\{}{\}}{0pt}{}{i}{k - j}_Y \genfrac{\{}{\}}{0pt}{}{n - i}{j}_Y
\binom{n}{i} x^k.$$ -/
theorem probCentralFubiniPoly_eq_sum_probStirlingSecond (Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ) (x : ℝ) :
    probCentralFubiniPoly Y μ n x =
      (1 / 2 : ℝ) ^ n *
        ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1),
          ∑ i ∈ Finset.Icc (k - j) (n - j),
            (-1 : ℝ) ^ ((n : ℤ) - (i : ℤ) - (j : ℤ)) * (k.factorial : ℝ) *
              probStirlingSecond Y μ i (k - j) * probStirlingSecond Y μ (n - i) j *
              (n.choose i : ℝ) * x ^ k := by
  rw [probCentralFubiniPoly_eq_sum_probCentralFactorialSecond Y μ n x, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  let p : ℝ⟦X⟧ := PowerSeries.rescale (1 / 2 : ℝ) (mgfSeries Y μ - 1)
  let q : ℝ⟦X⟧ := PowerSeries.rescale (-1 / 2 : ℝ) (mgfSeries Y μ - 1)
  have hd_eq : PowerSeries.rescale (1 / 2 : ℝ) (mgfSeries Y μ) -
      PowerSeries.rescale (-1 / 2 : ℝ) (mgfSeries Y μ) = p - q := by
    ext m
    cases m with
    | zero =>
      simp only [p, q, map_sub, PowerSeries.coeff_rescale, pow_zero, one_mul,
        PowerSeries.coeff_one]
      ring
    | succ m =>
      simp [p, q, PowerSeries.coeff_rescale]
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hT : (k.factorial : ℝ) * probCentralFactorialSecond Y μ n k =
      (n.factorial : ℝ) * PowerSeries.coeff n ((p - q) ^ k) := by
    rw [probCentralFactorialSecond_def, hd_eq, PowerSeries.coeff_smul, smul_eq_mul]
    field_simp [hkf]
  have hpow : (p - q) ^ k =
      ∑ j ∈ range (k + 1),
        PowerSeries.C ((k.factorial : ℝ) * (-1 : ℝ) ^ j) *
          (PowerSeries.rescale (1 / 2 : ℝ)
              (((k - j).factorial : ℝ)⁻¹ • (mgfSeries Y μ - 1) ^ (k - j)) *
            PowerSeries.rescale (-1 / 2 : ℝ) ((j.factorial : ℝ)⁻¹ • (mgfSeries Y μ - 1) ^ j)) := by
    rw [sub_eq_add_neg, add_comm p (-q), add_pow]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hch : (k.choose j : ℝ) * (j.factorial : ℝ) * ((k - j).factorial : ℝ) =
        (k.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
    have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hkjf : ((k - j).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - j))
    have hp_pow : p ^ (k - j) = PowerSeries.C (((k - j).factorial : ℝ)) *
        PowerSeries.rescale (1 / 2 : ℝ)
          (((k - j).factorial : ℝ)⁻¹ • (mgfSeries Y μ - 1) ^ (k - j)) := by
      dsimp [p]
      rw [← map_pow, PowerSeries.smul_eq_C_mul, map_mul, rescale_C_real, ← mul_assoc,
        ← map_mul, mul_inv_cancel₀ hkjf, map_one, one_mul]
    have hnq_pow : (-q) ^ j = PowerSeries.C ((-1 : ℝ) ^ j) * PowerSeries.C (j.factorial : ℝ) *
        PowerSeries.rescale (-1 / 2 : ℝ)
          ((j.factorial : ℝ)⁻¹ • (mgfSeries Y μ - 1) ^ j) := by
      dsimp [q]
      rw [neg_eq_neg_one_mul, mul_pow, show (-1 : ℝ⟦X⟧) = PowerSeries.C (-1 : ℝ) by simp,
        ← map_pow, ← map_pow, PowerSeries.smul_eq_C_mul, map_mul, rescale_C_real,
        ← mul_assoc, mul_assoc (PowerSeries.C ((-1 : ℝ) ^ j)), ← map_mul, mul_inv_cancel₀ hjf,
        map_one, mul_one]
    rw [hnq_pow, hp_pow, ← map_natCast (PowerSeries.C (R := ℝ)) (k.choose j)]
    calc
      PowerSeries.C ((-1 : ℝ) ^ j) * PowerSeries.C (j.factorial : ℝ) *
          PowerSeries.rescale (-1 / 2 : ℝ) ((j.factorial : ℝ)⁻¹ • (mgfSeries Y μ - 1) ^ j) *
          (PowerSeries.C (((k - j).factorial : ℝ)) *
            PowerSeries.rescale (1 / 2 : ℝ)
              (((k - j).factorial : ℝ)⁻¹ • (mgfSeries Y μ - 1) ^ (k - j))) *
          PowerSeries.C (k.choose j : ℝ)
        = (PowerSeries.C (k.choose j : ℝ) * PowerSeries.C (j.factorial : ℝ) *
              PowerSeries.C (((k - j).factorial : ℝ))) *
            PowerSeries.C ((-1 : ℝ) ^ j) *
            (PowerSeries.rescale (1 / 2 : ℝ)
                (((k - j).factorial : ℝ)⁻¹ • (mgfSeries Y μ - 1) ^ (k - j)) *
              PowerSeries.rescale (-1 / 2 : ℝ)
                ((j.factorial : ℝ)⁻¹ • (mgfSeries Y μ - 1) ^ j)) := by ring
      _ = _ := by rw [← map_mul, ← map_mul, hch, ← map_mul]
  rw [hT, hpow, map_sum, mul_sum, sum_mul, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  have hsub_Icc : Finset.Icc (k - j) (n - j) ⊆ range (n + 1) := fun i hi ↦
    mem_range.mpr (by have := mem_Icc.mp hi; omega)
  have htrim : ∑ i ∈ range (n + 1),
        (n.factorial : ℝ) *
          ((k.factorial : ℝ) * (-1 : ℝ) ^ j *
            (PowerSeries.coeff i
                (PowerSeries.rescale (1 / 2 : ℝ)
                  (((k - j).factorial : ℝ)⁻¹ • (mgfSeries Y μ - 1) ^ (k - j))) *
              PowerSeries.coeff (n - i)
                (PowerSeries.rescale (-1 / 2 : ℝ)
                  ((j.factorial : ℝ)⁻¹ • (mgfSeries Y μ - 1) ^ j)))) * x ^ k =
      ∑ i ∈ Finset.Icc (k - j) (n - j),
        (n.factorial : ℝ) *
          ((k.factorial : ℝ) * (-1 : ℝ) ^ j *
            (PowerSeries.coeff i
                (PowerSeries.rescale (1 / 2 : ℝ)
                  (((k - j).factorial : ℝ)⁻¹ • (mgfSeries Y μ - 1) ^ (k - j))) *
              PowerSeries.coeff (n - i)
                (PowerSeries.rescale (-1 / 2 : ℝ)
                  ((j.factorial : ℝ)⁻¹ • (mgfSeries Y μ - 1) ^ j)))) * x ^ k := by
    symm
    refine sum_subset hsub_Icc fun i hi hnot ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
      inv_factorial_smul_mgfSeries_sub_one_pow, inv_factorial_smul_mgfSeries_sub_one_pow,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    rcases hnot with hlt1 | hlt2
    · rw [probStirlingSecond_eq_zero_of_lt Y μ hlt1]
      ring
    · rw [probStirlingSecond_eq_zero_of_lt Y μ (by omega : n - i < j)]
      ring
  rw [mul_sum, sum_mul, htrim, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := by have := mem_Icc.mp hi; omega
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
    inv_factorial_smul_mgfSeries_sub_one_pow, inv_factorial_smul_mgfSeries_sub_one_pow,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk, neg_one_zpow_sub_sub n i j hin]
  have hch : (n.choose i : ℝ) * (i.factorial : ℝ) * ((n - i).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
  have hif : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hnif : ((n - i).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  have hfac : (n.factorial : ℝ) * (i.factorial : ℝ)⁻¹ * ((n - i).factorial : ℝ)⁻¹ =
      (n.choose i : ℝ) := by
    field_simp [hif, hnif]
    linarith
  have hpow2 : (1 / 2 : ℝ) ^ i * (-1 / 2 : ℝ) ^ (n - i) =
      (1 / 2 : ℝ) ^ n * (-1 : ℝ) ^ (n - i) := by
    have hneg : (-1 / 2 : ℝ) ^ (n - i) = (-1 : ℝ) ^ (n - i) * (1 / 2 : ℝ) ^ (n - i) := by
      rw [← mul_pow]
      ring_nf
    rw [hneg, mul_left_comm, ← pow_add, Nat.add_sub_of_le hin, mul_comm ((-1 : ℝ) ^ (n - i))]
  calc
    (n.factorial : ℝ) *
        ((k.factorial : ℝ) * (-1 : ℝ) ^ j *
          ((1 / 2 : ℝ) ^ i * ((i.factorial : ℝ)⁻¹ * probStirlingSecond Y μ i (k - j)) *
            ((-1 / 2 : ℝ) ^ (n - i) * (((n - i).factorial : ℝ)⁻¹ *
              probStirlingSecond Y μ (n - i) j)))) * x ^ k
      = ((n.factorial : ℝ) * (i.factorial : ℝ)⁻¹ * ((n - i).factorial : ℝ)⁻¹) *
          ((1 / 2 : ℝ) ^ i * (-1 / 2 : ℝ) ^ (n - i)) * (-1 : ℝ) ^ j * (k.factorial : ℝ) *
          probStirlingSecond Y μ i (k - j) * probStirlingSecond Y μ (n - i) j * x ^ k := by ring
    _ = _ := by
      rw [hfac, hpow2]
      ring

end ExplicitFormulas

end Papers.arxiv_2403_00468
