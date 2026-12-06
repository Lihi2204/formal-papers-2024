module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lior Bary-Soroker, Noam Goldgraber, "Full
   Galois groups of polynomials with slowly growing coefficients", arXiv:2404.13559,
   https://arxiv.org/abs/2404.13559, DOI: https://doi.org/10.1112/blms.70008. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2404_13559.SquarefreeIndicator

import PaperLib.NumberTheory.FunctionField.MoebiusExpSum
import Mathlib.Analysis.MeanInequalities
import Papers.arxiv_2404_13559.FourierHolderBounds

/-!
# General-Measure Square-Discriminant Bounds over `ℤ` and Finite Fields

This module formalizes Propositions 2.1 and 2.3 (Sections 3.3 and 3.4) of Lior Bary-Soroker and
Noam Goldgraber, *Full Galois groups of polynomials with slowly growing coefficients*
(`arXiv:2404.13559`), bounding the probability that a random monic polynomial has square
discriminant under Fourier `L^γ` (`1 ≤ γ < 4/3`) and square-divisor alternating-sum hypotheses:

1. **Multi-prime general-measure bound (Proposition 2.1)**
   (`prob_isSquare_discr_le_of_fourier_and_sqDivisor`):
   for `0 < α`, `1 ≤ γ < 4/3`, and `0 < c < (4 - 3γ) / (4γ)`, there exists `C > 0` such that
   for any random monic integral polynomial of degree `n ≠ 1` with measurable coefficients, any
   finite set of primes `P` with `min P ≥ C`, and any `ω : Nat.Primes → ℝ` positive on `P`,
   the Fourier `L^γ` bound and the square-divisor alternating-sum bounds across all subsets
   `Q ⊆ P` imply
   `ℙ(disc(f) = □) ≤ (∏_{p ∈ P} (1 + 1 / (2 p^{c n})) - 1) + 2^{-#P} ∏_{p ∈ P} (1 + ω(p)⁻¹)`.
2. **Single-finite-field bound (Proposition 2.3)**
   (`abs_prob_isSquare_discr_sub_half_le_of_finiteField`):
   under the same parameter ranges, for any finite field `F` of odd characteristic with
   `|F| ≥ C` and any random monic polynomial over `F` of degree `n ≠ 1` satisfying the
   single-field Fourier `L^γ` bound and absolute square-divisor alternating-sum bound `≤ ω_q⁻¹`,
   `|ℙ(disc(f) = □) - 1/2| ≤ 1 / (2 |F|^{c n}) + 1 / (2 ω_q)`.

Both proofs invoke the Porritt / Bienvenu–Lê Möbius exponential-sum pillar
(`Polynomial.porritt_bienvenuLe_moebius_exp_sum`).

## Main declarations

* `Papers.arxiv_2404_13559.prob_isSquare_discr_le_of_fourier_and_sqDivisor`: Proposition 2.1 of
  `arXiv:2404.13559` (with `n ≠ 1`).
* `Papers.arxiv_2404_13559.abs_prob_isSquare_discr_sub_half_le_of_finiteField`: Proposition 2.3
  of `arXiv:2404.13559` (with odd characteristic, `n ≠ 1`, and absolute value in the divisor sum).

## Source correspondence

In `main.tex` (`arXiv:2404.13559`):

* Section 2.2 and Section 3.3:
  `Papers.arxiv_2404_13559.prob_isSquare_discr_le_of_fourier_and_sqDivisor`.
* Section 2.2 and Section 3.4:
  `Papers.arxiv_2404_13559.abs_prob_isSquare_discr_sub_half_le_of_finiteField`.

## Formalization Notes

In `arXiv:2404.13559`:

* Both Proposition 2.1 and Proposition 2.3 require `n ≠ 1`; Proposition 2.3 additionally requires
  odd characteristic (`ringChar F ≠ 2`) and absolute value on the square-divisor alternating sum
  (counterexamples formalized in `Papers/arxiv_2404_13559/Errata.lean`).
* In Section 3.3, `\label{eq:bd_S}` bounds `|𝔼_P(μ_Q · ∑_{R ⊆ P \ Q} η_R)|` by
  `2^{#P - #Q} |𝔼_P(μ_Q)|`; because `μ_Q` changes sign, a pointwise bound on `∑ η_R` does not
  pass outside the expectation in general (counterexample formalized in
  `Papers/arxiv_2404_13559/ErrataBdS.lean`). Here the same final bound
  `2^{#P - #Q} (∏_{p ∈ Q} p)^{-c n}` is proved directly by applying Parseval and Hölder to the
  product weight `∏_{p ∈ Q} μ_p · ∏_{p ∈ P \ Q} (1 + η_p)` using Plancherel–`L^∞` interpolation on
  `1 + η_p` (`0 ≤ 1 + η_p ≤ 2`).
-/

public section

open MeasureTheory ProbabilityTheory Polynomial
open scoped Polynomial

namespace Papers.arxiv_2404_13559

/-! ### 1. Auxiliary Real-Power, Plancherel–`L^∞`, and Threshold Helpers -/

section Helpers

private theorem finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem finset_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_le : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have ha_nn : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    exact mul_le_mul ha_le
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (ha_nn.trans ha_le)

private theorem one_le_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  simpa only [Finset.prod_const_one] using
    finset_prod_le_prod s (fun _ _ ↦ zero_le_one) hf

private theorem two_le_three_halves_pow_add_half_pow (s : ℕ) :
    (2 : ℝ) ≤ (3 / 2 : ℝ) ^ s + (1 / 2 : ℝ) ^ s := by
  induction s with
  | zero => norm_num
  | succ k ih =>
    have hle : (1 / 2 : ℝ) ^ k ≤ (3 / 2 : ℝ) ^ k :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have hstep :
        (3 / 2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) ^ (k + 1) =
          ((3 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ k) +
            (1 / 2 : ℝ) * ((3 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ k) := by
      rw [pow_succ, pow_succ]; ring
    linarith

section MoebiusThreshold

universe u

private theorem exists_moebius_threshold {α γ c : ℝ} (hγ1 : 1 ≤ γ)
    (hc0 : 0 < c) (hc_lt : c < (4 - 3 * γ) / (4 * γ)) :
    ∃ (ε₀ C : ℝ), 0 < ε₀ ∧ 3 ≤ C ∧ α ≤ C ^ ε₀ ∧
      3 / 4 + (1 - 1 / γ) + 2 * ε₀ + c = 1 ∧
      ∀ (F : Type u) [Field F] [Finite F], C ≤ (Nat.card F : ℝ) →
        ∀ (n : ℕ), 2 ≤ n → ∀ (ξ : LaurentSeries F),
          ‖moebiusFourier F n ξ‖ ≤ (Nat.card F : ℝ) ^ (((3 : ℝ) / 4 + ε₀) * n) := by
  have hγ0 : 0 < γ := lt_of_lt_of_le zero_lt_one hγ1
  let ε₀ : ℝ := ((4 - 3 * γ) / (4 * γ) - c) / 2
  have hε₀_pos : 0 < ε₀ := by dsimp only [ε₀]; linarith
  have hε₀_lt : ε₀ < 1 / 4 := by
    have hfrac : (4 - 3 * γ) / (4 * γ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    dsimp only [ε₀]; linarith
  have hexp : 3 / 4 + (1 - 1 / γ) + 2 * ε₀ + c = 1 := by
    dsimp only [ε₀]; field_simp [hγ0.ne']; ring
  obtain ⟨q₀, hq₀⟩ := porritt_bienvenuLe_moebius_exp_sum.{u} ε₀ hε₀_pos hε₀_lt
  let C : ℝ := max (max (3 : ℝ) (q₀ : ℝ)) ((max α 1) ^ (1 / ε₀))
  have hC3 : 3 ≤ C := le_trans (le_max_left 3 (q₀ : ℝ)) (le_max_left _ _)
  have hCq₀ : (q₀ : ℝ) ≤ C := le_trans (le_max_right 3 (q₀ : ℝ)) (le_max_left _ _)
  have hαC : α ≤ C ^ ε₀ := by
    have h1 : (max α 1) ^ (1 / ε₀) ≤ C := le_max_right _ _
    have hbase : 0 ≤ max α 1 := le_trans zero_le_one (le_max_right α 1)
    calc α ≤ max α 1 := le_max_left α 1
      _ = ((max α 1) ^ (1 / ε₀)) ^ ε₀ := by
          rw [← Real.rpow_mul hbase, one_div_mul_cancel hε₀_pos.ne', Real.rpow_one]
      _ ≤ C ^ ε₀ := Real.rpow_le_rpow (Real.rpow_nonneg hbase _) h1 hε₀_pos.le
  refine ⟨ε₀, C, hε₀_pos, hC3, hαC, hexp, fun F _ _ hFC n hn ξ ↦ ?_⟩
  exact hq₀ F (by exact_mod_cast (hCq₀.trans hFC)) n hn ξ

end MoebiusThreshold

private theorem rpow_cancel_bound {α γ c ε₀ Q : ℝ} {n : ℕ}
    (hα : 0 < α) (hC_Q : 1 ≤ Q) (hαQ : α ≤ Q ^ ε₀)
    (hexp : 3 / 4 + (1 - 1 / γ) + 2 * ε₀ + c = 1) :
    ((Q ^ n)⁻¹ * (α ^ (n : ℝ) * Q ^ ((3 / 4 + (1 - 1 / γ) + ε₀) * n))) ≤ (Q ^ (c * n))⁻¹ := by
  have hQpos : 0 < Q := lt_of_lt_of_le zero_lt_one hC_Q
  have hαn : α ^ (n : ℝ) ≤ Q ^ (ε₀ * (n : ℝ)) := by
    calc α ^ (n : ℝ)
        ≤ (Q ^ ε₀) ^ (n : ℝ) := Real.rpow_le_rpow hα.le hαQ (Nat.cast_nonneg n)
      _ = Q ^ (ε₀ * (n : ℝ)) := (Real.rpow_mul hQpos.le ε₀ (n : ℝ)).symm
  have hQpow : (Q ^ n)⁻¹ = Q ^ (-(n : ℝ)) := by
    rw [← Real.rpow_natCast Q n, Real.rpow_neg hQpos.le]
  have hQrpow : (Q ^ (c * (n : ℝ)))⁻¹ = Q ^ (-(c * (n : ℝ))) :=
    (Real.rpow_neg hQpos.le (c * n)).symm
  have hstep :
      (Q ^ n)⁻¹ * (α ^ (n : ℝ) * Q ^ ((3 / 4 + (1 - 1 / γ) + ε₀) * n)) ≤
        (Q ^ n)⁻¹ * (Q ^ (ε₀ * (n : ℝ)) * Q ^ ((3 / 4 + (1 - 1 / γ) + ε₀) * n)) := by
    refine mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hαn (Real.rpow_nonneg hQpos.le _))
      (inv_nonneg.mpr (pow_nonneg hQpos.le n))
  refine hstep.trans_eq ?_
  rw [hQpow, hQrpow, ← Real.rpow_add hQpos, ← Real.rpow_add hQpos]
  congr 1
  have hlin : -(n : ℝ) + (ε₀ * (n : ℝ) + (3 / 4 + (1 - 1 / γ) + ε₀) * (n : ℝ)) =
      (3 / 4 + (1 - 1 / γ) + 2 * ε₀ - 1) * (n : ℝ) := by ring
  rw [hlin, show 3 / 4 + (1 - 1 / γ) + 2 * ε₀ - 1 = -c by linarith]; ring

private theorem norm_monicFourier_real_le {F : Type*} [Field F] [Finite F]
    (n : ℕ) (w : F[X] → ℝ) {M : ℝ}
    (hw : ∀ h ∈ monicPolysOfNatDegree F n, |w h| ≤ M) (ξ : LaurentSeries F) :
    ‖monicFourier n (fun h ↦ (w h : ℂ)) ξ‖ ≤ M * (Nat.card F : ℝ) ^ n := by
  rw [monicFourier_eq_sum_toLaurentInf]
  calc ‖∑ h ∈ monicPolysOfNatDegree F n,
          (w h : ℂ) * LaurentSeries.ffAddChar
            (ξ * RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) h))‖
      ≤ ∑ h ∈ monicPolysOfNatDegree F n,
          ‖(w h : ℂ) * LaurentSeries.ffAddChar
            (ξ * RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) h))‖ :=
        norm_sum_le _ _
    _ = ∑ h ∈ monicPolysOfNatDegree F n, |w h| :=
        Finset.sum_congr rfl fun h _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, LaurentSeries.norm_ffAddChar, mul_one]
    _ ≤ ∑ _h ∈ monicPolysOfNatDegree F n, M := Finset.sum_le_sum hw
    _ = M * (Nat.card F : ℝ) ^ n := by
        rw [Finset.sum_const, card_monicPolysOfNatDegree, nsmul_eq_mul, Nat.cast_pow, mul_comm]

private theorem norm_monicFourier_real_neg {F : Type*} [Field F] [Finite F]
    (n : ℕ) (w : F[X] → ℝ) (ξ : LaurentSeries F) :
    ‖monicFourier n (fun h ↦ (w h : ℂ)) (-ξ)‖ = ‖monicFourier n (fun h ↦ (w h : ℂ)) ξ‖ := by
  have hconj :
      monicFourier n (fun h ↦ (w h : ℂ)) (-ξ) =
        starRingEnd ℂ (monicFourier n (fun h ↦ (w h : ℂ)) ξ) := by
    rw [monicFourier_eq_sum_toLaurentInf, monicFourier_eq_sum_toLaurentInf, map_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [map_mul, Complex.conj_ofReal, neg_mul, LaurentSeries.ffAddChar_neg]
  rw [hconj, Complex.norm_conj]

private theorem sum_norm_sq_monicFourier_real_neg_le {F : Type*} [Field F] [Finite F]
    (n : ℕ) (w : F[X] → ℝ) {M : ℝ}
    (hw : ∀ h ∈ monicPolysOfNatDegree F n, |w h| ≤ M) :
    ∑ g ∈ monicPolysOfNatDegree F n,
        ‖monicFourier n (fun h ↦ (w h : ℂ)) (-LaurentSeries.shiftPoly n g)‖ ^ 2 ≤
      (M * (Nat.card F : ℝ) ^ n) ^ 2 := by
  have hq_pos : (0 : ℝ) < (Nat.card F : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr Nat.card_pos) n
  have hpl := monicFourier_plancherel_norm_sq (F := F) n (fun h ↦ (w h : ℂ))
  have hpl' :
      ∑ g ∈ monicPolysOfNatDegree F n,
          ‖monicFourier n (fun h ↦ (w h : ℂ)) (LaurentSeries.shiftPoly n g)‖ ^ 2 =
        (Nat.card F : ℝ) ^ n * ∑ h ∈ monicPolysOfNatDegree F n, |w h| ^ 2 := by
    have hmul := congrArg ((Nat.card F : ℝ) ^ n * ·) hpl.symm
    rw [← mul_assoc, mul_inv_cancel₀ hq_pos.ne', one_mul] at hmul
    rw [hmul]
    congr 1
    exact Finset.sum_congr rfl fun h _ ↦ by rw [Complex.norm_real, Real.norm_eq_abs]
  have hneg :
      ∑ g ∈ monicPolysOfNatDegree F n,
          ‖monicFourier n (fun h ↦ (w h : ℂ)) (-LaurentSeries.shiftPoly n g)‖ ^ 2 =
        ∑ g ∈ monicPolysOfNatDegree F n,
          ‖monicFourier n (fun h ↦ (w h : ℂ)) (LaurentSeries.shiftPoly n g)‖ ^ 2 :=
    Finset.sum_congr rfl fun g _ ↦ by rw [norm_monicFourier_real_neg]
  rw [hneg, hpl']
  have hsum_le : ∑ h ∈ monicPolysOfNatDegree F n, |w h| ^ 2 ≤ (Nat.card F : ℝ) ^ n * M ^ 2 := by
    calc ∑ h ∈ monicPolysOfNatDegree F n, |w h| ^ 2
        ≤ ∑ _h ∈ monicPolysOfNatDegree F n, M ^ 2 :=
          Finset.sum_le_sum fun h hh ↦ pow_le_pow_left₀ (abs_nonneg _) (hw h hh) 2
      _ = (Nat.card F : ℝ) ^ n * M ^ 2 := by
          rw [Finset.sum_const, card_monicPolysOfNatDegree, nsmul_eq_mul, Nat.cast_pow]
  calc (Nat.card F : ℝ) ^ n * ∑ h ∈ monicPolysOfNatDegree F n, |w h| ^ 2
      ≤ (Nat.card F : ℝ) ^ n * ((Nat.card F : ℝ) ^ n * M ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le hq_pos.le
    _ = (M * (Nat.card F : ℝ) ^ n) ^ 2 := by ring

private theorem sum_norm_rpow_monicFourier_real_neg_le {F : Type*} [Field F] [Finite F]
    (n : ℕ) (w : F[X] → ℝ) {M δ : ℝ} (hM : 0 ≤ M) (hδ : 2 ≤ δ)
    (hw : ∀ h ∈ monicPolysOfNatDegree F n, |w h| ≤ M) :
    ∑ g ∈ monicPolysOfNatDegree F n,
        ‖monicFourier n (fun h ↦ (w h : ℂ)) (-LaurentSeries.shiftPoly n g)‖ ^ δ ≤
      (M * (Nat.card F : ℝ) ^ n) ^ δ := by
  have hMq : 0 ≤ M * (Nat.card F : ℝ) ^ n := mul_nonneg hM (pow_nonneg (Nat.cast_nonneg _) n)
  have hδ0 : 0 < δ := lt_of_lt_of_le zero_lt_two hδ
  have hterm :
      ∀ g ∈ monicPolysOfNatDegree F n,
        ‖monicFourier n (fun h ↦ (w h : ℂ)) (-LaurentSeries.shiftPoly n g)‖ ^ δ ≤
          (M * (Nat.card F : ℝ) ^ n) ^ (δ - 2) *
            ‖monicFourier n (fun h ↦ (w h : ℂ)) (-LaurentSeries.shiftPoly n g)‖ ^ 2 := by
    intro g _
    set x := ‖monicFourier n (fun h ↦ (w h : ℂ)) (-LaurentSeries.shiftPoly n g)‖
    have hx0 : 0 ≤ x := norm_nonneg _
    have hx_le : x ≤ M * (Nat.card F : ℝ) ^ n := norm_monicFourier_real_le n w hw _
    rcases eq_or_lt_of_le hx0 with hx_eq | hx_pos
    · rw [← hx_eq, Real.zero_rpow hδ0.ne', zero_pow two_ne_zero, mul_zero]
    · have hsplit : x ^ δ = x ^ (δ - 2) * x ^ 2 := by
        rw [← Real.rpow_two x, ← Real.rpow_add hx_pos, sub_add_cancel]
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hx0 hx_le (sub_nonneg.mpr hδ)) (sq_nonneg x)
  calc ∑ g ∈ monicPolysOfNatDegree F n,
          ‖monicFourier n (fun h ↦ (w h : ℂ)) (-LaurentSeries.shiftPoly n g)‖ ^ δ
      ≤ ∑ g ∈ monicPolysOfNatDegree F n,
          (M * (Nat.card F : ℝ) ^ n) ^ (δ - 2) *
            ‖monicFourier n (fun h ↦ (w h : ℂ)) (-LaurentSeries.shiftPoly n g)‖ ^ 2 :=
        Finset.sum_le_sum hterm
    _ = (M * (Nat.card F : ℝ) ^ n) ^ (δ - 2) *
          ∑ g ∈ monicPolysOfNatDegree F n,
            ‖monicFourier n (fun h ↦ (w h : ℂ)) (-LaurentSeries.shiftPoly n g)‖ ^ 2 := by
        rw [← Finset.mul_sum]
    _ ≤ (M * (Nat.card F : ℝ) ^ n) ^ (δ - 2) * (M * (Nat.card F : ℝ) ^ n) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_norm_sq_monicFourier_real_neg_le n w hw)
          (Real.rpow_nonneg hMq _)
    _ = (M * (Nat.card F : ℝ) ^ n) ^ δ := by
        rcases eq_or_lt_of_le hMq with hMq0 | hMq_pos
        · rw [← hMq0, zero_pow two_ne_zero, mul_zero, Real.zero_rpow hδ0.ne']
        · rw [← Real.rpow_two (M * (Nat.card F : ℝ) ^ n), ← Real.rpow_add hMq_pos, sub_add_cancel]

private theorem measurableSet_monicOfCoeffs_eq {F Ω : Type*} [Field F] [Finite F]
    [MeasurableSpace F] [MeasurableSingletonClass F] [MeasurableSpace Ω]
    (n : ℕ) (ζ : ℕ → Ω → F) (hζ : ∀ k < n, Measurable (ζ k))
    {G : F[X]} (hG : G ∈ monicPolysOfNatDegree F n) :
    MeasurableSet {ω | monicOfCoeffs n (fun k ↦ ζ k ω) = G} := by
  obtain ⟨hGm, hGdeg⟩ := (mem_monicPolysOfNatDegree n).mp hG
  have hset :
      {ω | monicOfCoeffs n (fun k ↦ ζ k ω) = G} =
        ⋂ k : Fin n, {ω | ζ k.1 ω = G.coeff k.1} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hEq k
      have hc := congrArg (fun p : F[X] ↦ p.coeff k.1) hEq
      simpa [coeff_monicOfCoeffs, k.2] using hc
    · intro hcoeff
      ext m
      rw [coeff_monicOfCoeffs]
      split_ifs with hlt heq
      · exact hcoeff ⟨m, hlt⟩
      · subst heq
        have hlc : G.coeff m = 1 := by rw [← hGdeg]; exact hGm.leadingCoeff
        exact hlc.symm
      · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  rw [hset]
  exact MeasurableSet.iInter fun k ↦ hζ k.1 k.2 (measurableSet_singleton (G.coeff k.1))

end Helpers

/-! ### 2. Multi-Prime Signed-Möbius Cross-Term Bound (Section 3.3) -/

section MultiPrimeCrossTerm

private noncomputable def crossTermWeight {P : Finset Nat.Primes} (Q : Finset P)
    (p : P) (h : (ZMod (p.1 : ℕ))[X]) : ℝ :=
  if p ∈ Q then (UniqueFactorizationMonoid.moebius h : ℝ)
  else 1 + if UniqueFactorizationMonoid.moebius h = 0 then (1 : ℝ) else 0

private theorem abs_pushforwardExpect_crossTerm_parseval
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℤ[X])
    (P : Finset Nat.Primes) (Q : Finset P) (n : ℕ) :
    |pushforwardExpect μ f P n
        (fun F ↦ multiMoebius Q F * ∑ R ∈ Qᶜ.powerset, multiNonSqFreeInd R F)| ≤
      ((∏ p ∈ P, (p : ℝ)) ^ n)⁻¹ * ∑ G ∈ multiMonicPolys P n,
        ‖multiMonicFourier P n (fun F ↦ (pushforwardProb μ f P F : ℂ))
          (fun p ↦ LaurentSeries.shiftPoly n (G p))‖ *
          ∏ p : P, ‖monicFourier n (fun h ↦ (crossTermWeight Q p h : ℂ))
            (-LaurentSeries.shiftPoly n (G p))‖ := by
  classical
  have hprod_eq : ∀ F : ∀ p : P, (ZMod (p.1 : ℕ))[X],
      multiMoebius Q F * ∑ R ∈ Qᶜ.powerset, multiNonSqFreeInd R F =
        ∏ p : P, crossTermWeight Q p (F p) := by
    intro F
    have h1 : multiMoebius Q F = ∏ p ∈ Q, crossTermWeight Q p (F p) := by
      rw [multiMoebius_def]
      exact Finset.prod_congr rfl fun p hp ↦ by simp [crossTermWeight, hp]
    have h2 : ∑ R ∈ Qᶜ.powerset, multiNonSqFreeInd R F = ∏ p ∈ Qᶜ, crossTermWeight Q p (F p) := by
      rw [show (∏ p ∈ Qᶜ, crossTermWeight Q p (F p)) =
          ∏ p ∈ Qᶜ, (1 + if UniqueFactorizationMonoid.moebius (F p) = 0 then (1 : ℝ) else 0) from
        Finset.prod_congr rfl fun p hp ↦ by simp [crossTermWeight, Finset.mem_compl.mp hp]]
      rw [Finset.prod_one_add]
      simp only [multiNonSqFreeInd_def]
    rw [h1, h2, Finset.prod_mul_prod_compl]
  have hP_pos : (0 : ℝ) < ∏ p ∈ P, (p : ℝ) := Finset.prod_pos fun p _ ↦ Nat.cast_pos.mpr p.2.pos
  have hEqC :
      (pushforwardExpect μ f P n
          (fun F ↦ multiMoebius Q F * ∑ R ∈ Qᶜ.powerset, multiNonSqFreeInd R F) : ℂ) =
        (((∏ p ∈ P, (p : ℕ) : ℕ) : ℂ) ^ n)⁻¹ *
          ∑ G ∈ multiMonicPolys P n,
            multiMonicFourier P n (fun F ↦ (pushforwardProb μ f P F : ℂ))
              (fun p ↦ LaurentSeries.shiftPoly n (G p)) *
              ∏ p : P, monicFourier n (fun h ↦ (crossTermWeight Q p h : ℂ))
                (-LaurentSeries.shiftPoly n (G p)) := by
    have h1 :
        (pushforwardExpect μ f P n
            (fun F ↦ multiMoebius Q F * ∑ R ∈ Qᶜ.powerset, multiNonSqFreeInd R F) : ℂ) =
          ∑ F ∈ multiMonicPolys P n,
            (pushforwardProb μ f P F : ℂ) * (∏ p : P, (crossTermWeight Q p (F p) : ℂ)) := by
      calc (pushforwardExpect μ f P n
              (fun F ↦ multiMoebius Q F * ∑ R ∈ Qᶜ.powerset, multiNonSqFreeInd R F) : ℂ)
          = ((∑ F ∈ multiMonicPolys P n,
              pushforwardProb μ f P F *
                (multiMoebius Q F * ∑ R ∈ Qᶜ.powerset, multiNonSqFreeInd R F) : ℝ) : ℂ) := by
            rw [pushforwardExpect_def]
        _ = ∑ F ∈ multiMonicPolys P n,
              (pushforwardProb μ f P F : ℂ) * (∏ p : P, (crossTermWeight Q p (F p) : ℂ)) := by
            rw [Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun F _ ↦ ?_
            rw [hprod_eq F, Complex.ofReal_mul, Complex.ofReal_prod]
    rw [h1, multiMonicFourier_parseval]
    congr 1
    refine Finset.sum_congr rfl fun G _ ↦ ?_
    exact congrArg (_ * ·)
      (multiMonicFourier_prod P n (fun p h ↦ (crossTermWeight Q p h : ℂ))
        (fun p ↦ -LaurentSeries.shiftPoly n (G p)))
  have hnorm := congrArg (‖·‖) hEqC
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_inv, norm_pow,
    Complex.norm_natCast, Nat.cast_prod] at hnorm
  rw [hnorm]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (pow_nonneg hP_pos.le n))
  refine (norm_sum_le _ _).trans ?_
  exact Finset.sum_le_sum fun G _ ↦ by rw [norm_mul, norm_prod]

private theorem sum_crossTerm_rpow_le {P : Finset Nat.Primes} (Q : Finset P) {n : ℕ}
    {γ ε₀ δ : ℝ} (hδ2 : 2 ≤ δ) (hinvδ : 1 / δ = 1 - 1 / γ)
    (hmoeb : ∀ p ∈ P, ∀ ξ : LaurentSeries (ZMod (p : ℕ)),
      ‖moebiusFourier (ZMod (p : ℕ)) n ξ‖ ≤ (p : ℝ) ^ (((3 : ℝ) / 4 + ε₀) * n)) :
    (∑ G ∈ multiMonicPolys P n,
        (∏ p : P, ‖monicFourier n (fun h ↦ (crossTermWeight Q p h : ℂ))
          (-LaurentSeries.shiftPoly n (G p))‖) ^ δ) ^ (1 / δ) ≤
      (2 : ℝ) ^ (P.card - Q.card) * (∏ p ∈ Qᶜ, (p.1 : ℝ)) ^ n *
        (∏ p ∈ Q, (p.1 : ℝ)) ^ ((3 / 4 + (1 - 1 / γ) + ε₀) * n) := by
  classical
  let Q_val : ℝ := ∏ p ∈ Q, (p.1 : ℝ)
  let Qc_val : ℝ := ∏ p ∈ Qᶜ, (p.1 : ℝ)
  have hQ_pos : 0 < Q_val := Finset.prod_pos fun p _ ↦ Nat.cast_pos.mpr p.1.2.pos
  have hQc_pos : 0 < Qc_val := Finset.prod_pos fun p _ ↦ Nat.cast_pos.mpr p.1.2.pos
  have hδ0 : 0 < δ := lt_of_lt_of_le zero_lt_two hδ2
  have hQc_card : Qᶜ.card = P.card - Q.card := by rw [Finset.card_compl, Fintype.card_coe]
  have hw_compl : ∀ p ∈ Qᶜ, ∀ h ∈ monicPolysOfNatDegree (ZMod (p.1 : ℕ)) n,
      |crossTermWeight Q p h| ≤ 2 := fun p hp h _ ↦ by
    simp only [crossTermWeight, ite_eq_right (Finset.mem_compl.mp hp)]
    split_ifs <;> norm_num
  have hw_Q : ∀ p ∈ Q, ∀ ξ : LaurentSeries (ZMod (p.1 : ℕ)),
      ‖monicFourier n (fun h ↦ (crossTermWeight Q p h : ℂ)) ξ‖ ≤
        (p.1 : ℝ) ^ (((3 : ℝ) / 4 + ε₀) * n) := fun p hp ξ ↦ by
    have hfun : (fun h ↦ (crossTermWeight Q p h : ℂ)) =
        (fun h ↦ (UniqueFactorizationMonoid.moebius h : ℂ)) := by
      funext h; simp [crossTermWeight, hp]
    rw [hfun, ← moebiusFourier_def]
    exact hmoeb p.1 p.2 ξ
  have hinner :
      ∑ G ∈ multiMonicPolys P n,
          (∏ p : P, ‖monicFourier n (fun h ↦ (crossTermWeight Q p h : ℂ))
            (-LaurentSeries.shiftPoly n (G p))‖) ^ δ ≤
        ((2 : ℝ) ^ (P.card - Q.card) * Qc_val ^ n *
          Q_val ^ ((3 / 4 + (1 - 1 / γ) + ε₀) * n)) ^ δ := by
    have hrew :
        ∑ G ∈ multiMonicPolys P n,
            (∏ p : P, ‖monicFourier n (fun h ↦ (crossTermWeight Q p h : ℂ))
              (-LaurentSeries.shiftPoly n (G p))‖) ^ δ =
          ∏ p : P, ∑ g ∈ monicPolysOfNatDegree (ZMod (p.1 : ℕ)) n,
            ‖monicFourier n (fun h ↦ (crossTermWeight Q p h : ℂ))
              (-LaurentSeries.shiftPoly n g)‖ ^ δ := by
      rw [Finset.sum_congr rfl fun G _ ↦
        finset_prod_rpow Finset.univ _ (fun _ _ ↦ norm_nonneg _) δ, multiMonicPolys_def]
      exact (Finset.prod_univ_sum
        (fun p : P ↦ monicPolysOfNatDegree (ZMod (p.1 : ℕ)) n)
        (fun p g ↦ ‖monicFourier n (fun h ↦ (crossTermWeight Q p h : ℂ))
          (-LaurentSeries.shiftPoly n g)‖ ^ δ)).symm
    rw [hrew, ← Finset.prod_mul_prod_compl Q]
    have hQ_part :
        ∏ p ∈ Q, ∑ g ∈ monicPolysOfNatDegree (ZMod (p.1 : ℕ)) n,
            ‖monicFourier n (fun h ↦ (crossTermWeight Q p h : ℂ))
              (-LaurentSeries.shiftPoly n g)‖ ^ δ ≤
          (Q_val ^ ((3 / 4 + (1 - 1 / γ) + ε₀) * n)) ^ δ := by
      rw [← Real.rpow_mul hQ_pos.le,
        finset_prod_rpow Q (fun p : P ↦ (p.1 : ℝ)) (fun p _ ↦ Nat.cast_nonneg _)]
      refine finset_prod_le_prod Q
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun p hp ↦ ?_
      have hp_pos : (0 : ℝ) < (p.1 : ℝ) := Nat.cast_pos.mpr p.1.2.pos
      calc ∑ g ∈ monicPolysOfNatDegree (ZMod (p.1 : ℕ)) n,
              ‖monicFourier n (fun h ↦ (crossTermWeight Q p h : ℂ))
                (-LaurentSeries.shiftPoly n g)‖ ^ δ
          ≤ ∑ _g ∈ monicPolysOfNatDegree (ZMod (p.1 : ℕ)) n,
              ((p.1 : ℝ) ^ (((3 : ℝ) / 4 + ε₀) * n)) ^ δ :=
            Finset.sum_le_sum fun g _ ↦
              Real.rpow_le_rpow (norm_nonneg _) (hw_Q p hp _) hδ0.le
        _ = (p.1 : ℝ) ^ n * ((p.1 : ℝ) ^ (((3 : ℝ) / 4 + ε₀) * n)) ^ δ := by
            rw [Finset.sum_const, card_monicPolysOfNatDegree, Nat.card_zmod, nsmul_eq_mul,
              Nat.cast_pow]
        _ = (p.1 : ℝ) ^ ((3 / 4 + (1 - 1 / γ) + ε₀) * (n : ℝ) * δ) := by
            rw [← Real.rpow_natCast (p.1 : ℝ) n, ← Real.rpow_mul hp_pos.le,
              ← Real.rpow_add hp_pos]
            congr 1; rw [← hinvδ]; field_simp [hδ0.ne']; ring
    have hQc_part :
        ∏ p ∈ Qᶜ, ∑ g ∈ monicPolysOfNatDegree (ZMod (p.1 : ℕ)) n,
            ‖monicFourier n (fun h ↦ (crossTermWeight Q p h : ℂ))
              (-LaurentSeries.shiftPoly n g)‖ ^ δ ≤
          ((2 : ℝ) ^ (P.card - Q.card) * Qc_val ^ n) ^ δ := by
      calc _ ≤ ∏ p ∈ Qᶜ, (2 * (p.1 : ℝ) ^ n) ^ δ :=
            finset_prod_le_prod Qᶜ
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
              fun p hp ↦ by
                simpa only [Nat.card_zmod] using
                  sum_norm_rpow_monicFourier_real_neg_le n (crossTermWeight Q p) (by norm_num) hδ2
                    (hw_compl p hp)
        _ = (∏ p ∈ Qᶜ, (2 * (p.1 : ℝ) ^ n)) ^ δ :=
            (finset_prod_rpow Qᶜ _ (fun _ _ ↦ by positivity) δ).symm
        _ = ((2 : ℝ) ^ (P.card - Q.card) * Qc_val ^ n) ^ δ := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, hQc_card, Finset.prod_pow]
    calc (∏ p ∈ Q, _) * (∏ p ∈ Qᶜ, _)
        ≤ (Q_val ^ ((3 / 4 + (1 - 1 / γ) + ε₀) * n)) ^ δ *
            ((2 : ℝ) ^ (P.card - Q.card) * Qc_val ^ n) ^ δ :=
          mul_le_mul hQ_part hQc_part
            (Finset.prod_nonneg fun _ _ ↦
              Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            (Real.rpow_nonneg (Real.rpow_nonneg hQ_pos.le _) _)
      _ = ((2 : ℝ) ^ (P.card - Q.card) * Qc_val ^ n *
            Q_val ^ ((3 / 4 + (1 - 1 / γ) + ε₀) * n)) ^ δ := by
          rw [mul_comm, ← Real.mul_rpow (by positivity) (Real.rpow_nonneg hQ_pos.le _)]
  calc _ ≤ (((2 : ℝ) ^ (P.card - Q.card) * Qc_val ^ n *
              Q_val ^ ((3 / 4 + (1 - 1 / γ) + ε₀) * n)) ^ δ) ^ (1 / δ) :=
        Real.rpow_le_rpow
          (Finset.sum_nonneg fun _ _ ↦
            Real.rpow_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) _)
          hinner (one_div_nonneg.mpr hδ0.le)
    _ = _ := by
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hδ0.ne', Real.rpow_one]

private theorem abs_pushforwardExpect_moebius_mul_sum_nonSqFree_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℤ[X])
    {α γ c ε₀ C : ℝ} (hα : 0 < α) (hγ1 : 1 ≤ γ) (hγ43 : γ < 4 / 3)
    (hε₀ : 0 < ε₀) (hC3 : 3 ≤ C) (hαC : α ≤ C ^ ε₀)
    (hexp : 3 / 4 + (1 - 1 / γ) + 2 * ε₀ + c = 1)
    (P : Finset Nat.Primes) {n : ℕ}
    (hPC : ∀ p ∈ P, C ≤ (p : ℝ))
    (hmoeb : ∀ p ∈ P, ∀ ξ : LaurentSeries (ZMod (p : ℕ)),
      ‖moebiusFourier (ZMod (p : ℕ)) n ξ‖ ≤ (p : ℝ) ^ (((3 : ℝ) / 4 + ε₀) * n))
    (hfourier : ∑ G ∈ multiMonicPolys P n,
      ‖multiMonicFourier P n (fun F ↦ (pushforwardProb μ f P F : ℂ))
        (fun p ↦ LaurentSeries.shiftPoly n (G p))‖ ^ γ ≤ α ^ (γ * n))
    {Q : Finset P} (hQ : Q.Nonempty) :
    |pushforwardExpect μ f P n
        (fun F ↦ multiMoebius Q F * ∑ R ∈ Qᶜ.powerset, multiNonSqFreeInd R F)| ≤
      (2 : ℝ) ^ (P.card - Q.card) * ((∏ p ∈ Q, (p.1 : ℝ)) ^ (c * n))⁻¹ := by
  classical
  let P_val : ℝ := ∏ p ∈ P, (p : ℝ)
  let Q_val : ℝ := ∏ p ∈ Q, (p.1 : ℝ)
  let Qc_val : ℝ := ∏ p ∈ Qᶜ, (p.1 : ℝ)
  have hP_split : P_val = Q_val * Qc_val := by
    rw [show P_val = ∏ p : P, (p.1 : ℝ) from
      (Finset.prod_coe_sort P (fun p : Nat.Primes ↦ (p : ℝ))).symm,
      ← Finset.prod_mul_prod_compl Q (fun p : P ↦ (p.1 : ℝ))]
  have hQ_pos : 0 < Q_val := Finset.prod_pos fun p _ ↦ Nat.cast_pos.mpr p.1.2.pos
  have hQc_pos : 0 < Qc_val := Finset.prod_pos fun p _ ↦ Nat.cast_pos.mpr p.1.2.pos
  have hP_pos : 0 < P_val := hP_split ▸ mul_pos hQ_pos hQc_pos
  have hQ_ge_C : C ≤ Q_val := by
    obtain ⟨p₀, hp₀⟩ := hQ
    have hprod1 : (1 : ℝ) ≤ ∏ p ∈ Q.erase p₀, (p.1 : ℝ) :=
      one_le_finset_prod _ fun p _ ↦ le_trans (by linarith) (hPC p.1 p.2)
    calc C ≤ (p₀.1 : ℝ) := hPC p₀.1 p₀.2
      _ = (p₀.1 : ℝ) * 1 := (mul_one _).symm
      _ ≤ (p₀.1 : ℝ) * ∏ p ∈ Q.erase p₀, (p.1 : ℝ) :=
          mul_le_mul_of_nonneg_left hprod1 (Nat.cast_nonneg _)
      _ = Q_val := Finset.mul_prod_erase Q (fun p : P ↦ (p.1 : ℝ)) hp₀
  have hαQ : α ≤ Q_val ^ ε₀ :=
    hαC.trans (Real.rpow_le_rpow (by linarith) hQ_ge_C hε₀.le)
  have hparse := abs_pushforwardExpect_crossTerm_parseval μ f P Q n
  have hsum_le :
      ∑ G ∈ multiMonicPolys P n,
          ‖multiMonicFourier P n (fun F ↦ (pushforwardProb μ f P F : ℂ))
            (fun p ↦ LaurentSeries.shiftPoly n (G p))‖ *
            ∏ p : P, ‖monicFourier n (fun h ↦ (crossTermWeight Q p h : ℂ))
              (-LaurentSeries.shiftPoly n (G p))‖ ≤
        α ^ (n : ℝ) *
          ((2 : ℝ) ^ (P.card - Q.card) * Qc_val ^ n *
            Q_val ^ ((3 / 4 + (1 - 1 / γ) + ε₀) * n)) := by
    rcases eq_or_lt_of_le hγ1 with hγ_eq | hγ_lt
    · have hQc_card : Qᶜ.card = P.card - Q.card := by rw [Finset.card_compl, Fintype.card_coe]
      have hL1 :
          ∑ G ∈ multiMonicPolys P n,
              ‖multiMonicFourier P n (fun F ↦ (pushforwardProb μ f P F : ℂ))
                (fun p ↦ LaurentSeries.shiftPoly n (G p))‖ ≤ α ^ (n : ℝ) := by
        simpa [← hγ_eq] using hfourier
      have hboundG :
          ∀ G ∈ multiMonicPolys P n,
            ∏ p : P, ‖monicFourier n (fun h ↦ (crossTermWeight Q p h : ℂ))
                (-LaurentSeries.shiftPoly n (G p))‖ ≤
              (2 : ℝ) ^ (P.card - Q.card) * Qc_val ^ n *
                Q_val ^ ((3 / 4 + (1 - 1 / γ) + ε₀) * n) := by
        intro G _
        rw [← hγ_eq, div_one, sub_self, add_zero, ← Finset.prod_mul_prod_compl Q]
        have h1 :
            ∏ p ∈ Q, ‖monicFourier n (fun h ↦ (crossTermWeight Q p h : ℂ))
                (-LaurentSeries.shiftPoly n (G p))‖ ≤ Q_val ^ (((3 : ℝ) / 4 + ε₀) * n) := by
          rw [finset_prod_rpow Q (fun p : P ↦ (p.1 : ℝ)) (fun p _ ↦ Nat.cast_nonneg _)]
          refine finset_prod_le_prod Q (fun _ _ ↦ norm_nonneg _) fun p hp ↦ ?_
          have hfun : (fun h ↦ (crossTermWeight Q p h : ℂ)) =
              (fun h ↦ (UniqueFactorizationMonoid.moebius h : ℂ)) := by
            funext h; simp [crossTermWeight, hp]
          rw [hfun, ← moebiusFourier_def]
          exact hmoeb p.1 p.2 _
        have h2 :
            ∏ p ∈ Qᶜ, ‖monicFourier n (fun h ↦ (crossTermWeight Q p h : ℂ))
                (-LaurentSeries.shiftPoly n (G p))‖ ≤ (2 : ℝ) ^ (P.card - Q.card) * Qc_val ^ n := by
          calc _ ≤ ∏ p ∈ Qᶜ, (2 * (p.1 : ℝ) ^ n) :=
                finset_prod_le_prod Qᶜ (fun _ _ ↦ norm_nonneg _) fun p hp ↦ by
                  have hw : ∀ h ∈ monicPolysOfNatDegree (ZMod (p.1 : ℕ)) n,
                      |crossTermWeight Q p h| ≤ 2 := fun h _ ↦ by
                    simp only [crossTermWeight, ite_eq_right (Finset.mem_compl.mp hp)]
                    split_ifs <;> norm_num
                  simpa only [Nat.card_zmod] using norm_monicFourier_real_le n _ hw _
            _ = (2 : ℝ) ^ (P.card - Q.card) * Qc_val ^ n := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, hQc_card, Finset.prod_pow]
        calc (∏ p ∈ Q, _) * (∏ p ∈ Qᶜ, _)
            ≤ Q_val ^ (((3 : ℝ) / 4 + ε₀) * n) * ((2 : ℝ) ^ (P.card - Q.card) * Qc_val ^ n) :=
              mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
                (Real.rpow_nonneg hQ_pos.le _)
          _ = _ := by ring
      calc _ ≤ ∑ G ∈ multiMonicPolys P n,
                ‖multiMonicFourier P n (fun F ↦ (pushforwardProb μ f P F : ℂ))
                  (fun p ↦ LaurentSeries.shiftPoly n (G p))‖ *
                  ((2 : ℝ) ^ (P.card - Q.card) * Qc_val ^ n *
                    Q_val ^ ((3 / 4 + (1 - 1 / γ) + ε₀) * n)) :=
              Finset.sum_le_sum fun G hG ↦
                mul_le_mul_of_nonneg_left (hboundG G hG) (norm_nonneg _)
        _ = (∑ G ∈ multiMonicPolys P n, _) * _ := by rw [← Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hL1 (by positivity)
    · let δ : ℝ := γ / (γ - 1)
      have hγm1 : 0 < γ - 1 := sub_pos.mpr hγ_lt
      have hγ0 : 0 < γ := lt_trans zero_lt_one hγ_lt
      have hδ2 : 2 ≤ δ := (le_div_iff₀ hγm1).mpr (by linarith)
      have hconj : γ.HolderConjugate δ :=
        Real.holderConjugate_iff.mpr
          ⟨hγ_lt, by dsimp only [δ]; field_simp [hγ0.ne', hγm1.ne']; ring⟩
      have hinvδ : 1 / δ = 1 - 1 / γ := by dsimp only [δ]; field_simp [hγ0.ne', hγm1.ne']
      have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := multiMonicPolys P n)
        (f := fun G ↦ ‖multiMonicFourier P n (fun F ↦ (pushforwardProb μ f P F : ℂ))
          (fun p ↦ LaurentSeries.shiftPoly n (G p))‖)
        (g := fun G ↦ ∏ p : P, ‖monicFourier n (fun h ↦ (crossTermWeight Q p h : ℂ))
          (-LaurentSeries.shiftPoly n (G p))‖)
        hconj (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      have hfirst :
          (∑ G ∈ multiMonicPolys P n,
              ‖multiMonicFourier P n (fun F ↦ (pushforwardProb μ f P F : ℂ))
                (fun p ↦ LaurentSeries.shiftPoly n (G p))‖ ^ γ) ^ (1 / γ) ≤ α ^ (n : ℝ) := by
        calc _ ≤ (α ^ (γ * (n : ℝ))) ^ (1 / γ) :=
              Real.rpow_le_rpow
                (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
                hfourier (one_div_nonneg.mpr hγ0.le)
          _ = α ^ (n : ℝ) := by rw [← Real.rpow_mul hα.le]; congr 1; field_simp [hγ0.ne']
      exact hholder.trans (mul_le_mul hfirst (sum_crossTerm_rpow_le Q hδ2 hinvδ hmoeb)
        (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
          Real.rpow_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) _) _)
        (Real.rpow_nonneg hα.le _))
  have hmain := hparse.trans (mul_le_mul_of_nonneg_left hsum_le
    (inv_nonneg.mpr (pow_nonneg hP_pos.le n)))
  have hcancel :
      (P_val ^ n)⁻¹ *
          (α ^ (n : ℝ) *
            ((2 : ℝ) ^ (P.card - Q.card) * Qc_val ^ n *
              Q_val ^ ((3 / 4 + (1 - 1 / γ) + ε₀) * n))) =
        (2 : ℝ) ^ (P.card - Q.card) *
          ((Q_val ^ n)⁻¹ * (α ^ (n : ℝ) * Q_val ^ ((3 / 4 + (1 - 1 / γ) + ε₀) * n))) := by
    have hQc_ne : Qc_val ^ n ≠ 0 := (pow_pos hQc_pos n).ne'
    rw [hP_split, mul_pow, mul_inv]
    field_simp [hQc_ne]
  rw [hcancel] at hmain
  exact hmain.trans (mul_le_mul_of_nonneg_left
    (rpow_cancel_bound hα (by linarith) hαQ hexp) (by positivity))

end MultiPrimeCrossTerm

/-! ### 3. Proposition 2.1: Multi-Prime Square-Discriminant Upper Bound -/

section GeneralResult

/-- **Proposition 2.1: multi-prime general-measure
square-discriminant bound.**
For `0 < α`, `1 ≤ γ < 4 / 3`, and `0 < c < (4 - 3 * γ) / (4 * γ)`, there exists `C > 0` such that
for any probability space `(Ω, μ)`, any degree `n ≠ 1`, any coefficient sequence `ζ : ℕ → Ω → ℤ`
measurable on `k < n`, any finite set of primes `P` with `∀ p ∈ P, C ≤ p`, and any positive weight
function `ω` on `P`, the multi-prime Fourier `L^γ` bound and square-divisor alternating-sum
bounds across all subsets `Q ⊆ P` imply
`μ.real {ω' | IsSquare (monicOfCoeffs n (fun k ↦ ζ k ω')).discr} ≤`
`(∏ p ∈ P, (1 + 1 / (2 * (p : ℝ) ^ (c * n))) - 1) +`
`(1 / (2 : ℝ) ^ P.card) * ∏ p ∈ P, (1 + (ω p)⁻¹)`. -/
theorem prob_isSquare_discr_le_of_fourier_and_sqDivisor
    {α γ c : ℝ} (hα : 0 < α) (hγ1 : 1 ≤ γ) (hγ43 : γ < 4 / 3)
    (hc0 : 0 < c) (hc_lt : c < (4 - 3 * γ) / (4 * γ)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (n : ℕ), n ≠ 1 →
        ∀ (ζ : ℕ → Ω → ℤ), (∀ k < n, Measurable (ζ k)) →
        ∀ (P : Finset Nat.Primes) (ω : Nat.Primes → ℝ),
          (∀ p ∈ P, 0 < ω p) →
          (∀ p ∈ P, C ≤ (p : ℝ)) →
          (∑ G ∈ multiMonicPolys P n,
            ‖multiMonicFourier P n
              (fun F ↦ (pushforwardProb μ (fun ω' ↦ monicOfCoeffs n (fun k ↦ ζ k ω')) P F : ℂ))
              (fun p ↦ LaurentSeries.shiftPoly n (G p))‖ ^ γ ≤ α ^ (γ * n)) →
          (∀ Q : Finset P,
            |nonSqFreeAlternatingSum μ (fun ω' ↦ monicOfCoeffs n (fun k ↦ ζ k ω')) P Q n| ≤
              ∏ p ∈ Q, (ω p.1)⁻¹) →
          μ.real {ω' | IsSquare (monicOfCoeffs n (fun k ↦ ζ k ω')).discr} ≤
            (∏ p ∈ P, (1 + 1 / (2 * (p : ℝ) ^ (c * n))) - 1) +
              (1 / (2 : ℝ) ^ P.card) * ∏ p ∈ P, (1 + (ω p)⁻¹) := by
  obtain ⟨ε₀, C, hε₀_pos, hC3, hαC, hexp, hmoeb_all⟩ :=
    exists_moebius_threshold.{0} (α := α) hγ1 hc0 hc_lt
  refine ⟨C, by linarith, ?_⟩
  intro Ω _ μ _ n hn1 ζ hζ P ω hω_pos hPC hfourier hsqdiv
  rcases eq_or_ne n 0 with rfl | hn0
  · have hprod1 : ∏ p ∈ P, (1 + 1 / (2 * (p : ℝ) ^ (c * (0 : ℕ)))) = (3 / 2 : ℝ) ^ P.card := by
      have hterm : ∀ p ∈ P, (1 : ℝ) + 1 / (2 * (p : ℝ) ^ (c * (0 : ℕ))) = 3 / 2 := fun p _ ↦ by
        simp; norm_num
      rw [Finset.prod_congr rfl hterm, Finset.prod_const]
    have hprod2 : (1 : ℝ) ≤ ∏ p ∈ P, (1 + (ω p)⁻¹) :=
      one_le_finset_prod P fun p hp ↦ by
        have : 0 ≤ (ω p)⁻¹ := inv_nonneg.mpr (hω_pos p hp).le
        linarith
    have hprob1 : μ.real {ω' | IsSquare (monicOfCoeffs 0 (fun k ↦ ζ k ω')).discr} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have htwo := two_le_three_halves_pow_add_half_pow P.card
    rw [hprod1]
    have hhalf : (1 / 2 : ℝ) ^ P.card ≤ (1 / (2 : ℝ) ^ P.card) * ∏ p ∈ P, (1 + (ω p)⁻¹) := by
      rw [one_div_pow]
      calc (1 : ℝ) / (2 : ℝ) ^ P.card
          = (1 / (2 : ℝ) ^ P.card) * 1 := (mul_one _).symm
        _ ≤ (1 / (2 : ℝ) ^ P.card) * ∏ p ∈ P, (1 + (ω p)⁻¹) :=
            mul_le_mul_of_nonneg_left hprod2 (by positivity)
    linarith
  · classical
    have hn2 : 2 ≤ n := by omega
    let f : Ω → ℤ[X] := fun ω' ↦ monicOfCoeffs n (fun k ↦ ζ k ω')
    have hmon : ∀ ω', (f ω').Monic ∧ (f ω').natDegree = n := fun ω' ↦
      ⟨monicOfCoeffs_monic n _, natDegree_monicOfCoeffs n _⟩
    have hmem : ∀ ω', multiReduce P (f ω') ∈ multiMonicPolys P n := fun ω' ↦
      multiReduce_monicOfCoeffs_mem P n _
    have hmeas : ∀ F ∈ multiMonicPolys P n, MeasurableSet {ω' | multiReduce P (f ω') = F} :=
      fun F hF ↦ measurableSet_multiReduce_monicOfCoeffs_eq P n ζ hζ F hF
    have hodd : ∀ p ∈ P, (p : ℕ) ≠ 2 := fun p hp h2 ↦ by
      have hpC : C ≤ (p : ℝ) := hPC p hp
      have : (p : ℝ) = 2 := by exact_mod_cast h2
      linarith
    have hmoeb : ∀ p ∈ P, ∀ ξ : LaurentSeries (ZMod (p : ℕ)),
        ‖moebiusFourier (ZMod (p : ℕ)) n ξ‖ ≤ (p : ℝ) ^ (((3 : ℝ) / 4 + ε₀) * n) := fun p hp ξ ↦ by
      simpa only [Nat.card_zmod] using
        hmoeb_all (ZMod (p : ℕ)) (by simpa only [Nat.card_zmod] using hPC p hp) n hn2 ξ
    have hstep1 := measureReal_isSquare_discr_le_pushforwardExpect (μ := μ) f P n hmon hmeas hodd
    have heta_bound :
        ∑ Q : Finset P, pushforwardExpect μ f P n (multiNonSqFreeInd Q) ≤
          ∏ p ∈ P, (1 + (ω p)⁻¹) :=
      sum_pushforwardExpect_multiNonSqFreeInd_le_prod f P n hmem hmeas ω hsqdiv
    have hcross_bound :
        ((2 : ℝ) ^ P.card)⁻¹ *
          ∑ Q ∈ (Finset.univ : Finset (Finset P)).erase ∅,
            (-1 : ℝ) ^ (n * Q.card) *
              pushforwardExpect μ f P n
                (fun F ↦ multiMoebius Q F * ∑ R ∈ Qᶜ.powerset, multiNonSqFreeInd R F) ≤
          ∏ p ∈ P, (1 + 1 / (2 * (p : ℝ) ^ (c * n))) - 1 := by
      rw [Finset.mul_sum]
      have hterm :
          ∀ Q ∈ (Finset.univ : Finset (Finset P)).erase ∅,
            ((2 : ℝ) ^ P.card)⁻¹ *
              ((-1 : ℝ) ^ (n * Q.card) *
                pushforwardExpect μ f P n
                  (fun F ↦ multiMoebius Q F * ∑ R ∈ Qᶜ.powerset, multiNonSqFreeInd R F)) ≤
              ∏ p ∈ Q, (1 / (2 * (p.1 : ℝ) ^ (c * n))) := by
        intro Q hQ_mem
        have hQ_ne : Q.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hQ_mem).1
        have habs_le :
            (-1 : ℝ) ^ (n * Q.card) *
                pushforwardExpect μ f P n
                  (fun F ↦ multiMoebius Q F * ∑ R ∈ Qᶜ.powerset, multiNonSqFreeInd R F) ≤
              |pushforwardExpect μ f P n
                (fun F ↦ multiMoebius Q F * ∑ R ∈ Qᶜ.powerset, multiNonSqFreeInd R F)| := by
          calc _ ≤ |(-1 : ℝ) ^ (n * Q.card) *
                    pushforwardExpect μ f P n
                      (fun F ↦ multiMoebius Q F * ∑ R ∈ Qᶜ.powerset, multiNonSqFreeInd R F)| :=
                  le_abs_self _
            _ = _ := by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        have hcross := abs_pushforwardExpect_moebius_mul_sum_nonSqFree_le μ f hα hγ1 hγ43 hε₀_pos
          hC3 hαC hexp P hPC hmoeb hfourier hQ_ne
        have hcard_le : Q.card ≤ P.card := by
          simpa only [Fintype.card_coe] using Finset.card_le_univ Q
        have h2pow :
            ((2 : ℝ) ^ P.card)⁻¹ * (2 : ℝ) ^ (P.card - Q.card) = ((2 : ℝ) ^ Q.card)⁻¹ := by
          have hpow : (2 : ℝ) ^ P.card = (2 : ℝ) ^ (P.card - Q.card) * (2 : ℝ) ^ Q.card := by
            rw [← pow_add, Nat.sub_add_cancel hcard_le]
          rw [hpow, mul_inv]; field_simp
        have hprod_id :
            ((2 : ℝ) ^ Q.card)⁻¹ * ((∏ p ∈ Q, (p.1 : ℝ)) ^ (c * n))⁻¹ =
              ∏ p ∈ Q, (1 / (2 * (p.1 : ℝ) ^ (c * n))) := by
          rw [finset_prod_rpow Q (fun p : P ↦ (p.1 : ℝ)) (fun p _ ↦ Nat.cast_nonneg _),
            ← Finset.prod_const (b := (2 : ℝ)), ← mul_inv, ← Finset.prod_mul_distrib,
            ← Finset.prod_inv_distrib]
          exact Finset.prod_congr rfl fun _ _ ↦ (one_div _).symm
        calc _ ≤ ((2 : ℝ) ^ P.card)⁻¹ *
                ((2 : ℝ) ^ (P.card - Q.card) * ((∏ p ∈ Q, (p.1 : ℝ)) ^ (c * n))⁻¹) :=
              mul_le_mul_of_nonneg_left (habs_le.trans hcross) (by positivity)
          _ = ∏ p ∈ Q, (1 / (2 * (p.1 : ℝ) ^ (c * n))) := by rw [← mul_assoc, h2pow, hprod_id]
      calc _ ≤ ∑ Q ∈ (Finset.univ : Finset (Finset P)).erase ∅,
                ∏ p ∈ Q, (1 / (2 * (p.1 : ℝ) ^ (c * n))) := Finset.sum_le_sum hterm
        _ = (∑ Q : Finset P, ∏ p ∈ Q, (1 / (2 * (p.1 : ℝ) ^ (c * n)))) - 1 := by
            have hadd := Finset.add_sum_erase (Finset.univ : Finset (Finset P))
              (fun Q ↦ ∏ p ∈ Q, (1 / (2 * (p.1 : ℝ) ^ (c * n)))) (Finset.mem_univ ∅)
            simp only [Finset.prod_empty] at hadd; linarith
        _ = ∏ p ∈ P, (1 + 1 / (2 * (p : ℝ) ^ (c * n))) - 1 := by
            rw [← Finset.powerset_univ, ← Finset.prod_one_add,
              Finset.prod_coe_sort P (fun p : Nat.Primes ↦ 1 + 1 / (2 * (p : ℝ) ^ (c * n)))]
    calc μ.real {ω' | IsSquare (f ω').discr}
        ≤ ((2 : ℝ) ^ P.card)⁻¹ *
            ((∑ Q : Finset P, pushforwardExpect μ f P n (multiNonSqFreeInd Q)) +
              ∑ Q ∈ (Finset.univ : Finset (Finset P)).erase ∅,
                (-1 : ℝ) ^ (n * Q.card) *
                  pushforwardExpect μ f P n
                    (fun F ↦ multiMoebius Q F * ∑ R ∈ Qᶜ.powerset, multiNonSqFreeInd R F)) :=
          hstep1
      _ = ((2 : ℝ) ^ P.card)⁻¹ *
            (∑ Q ∈ (Finset.univ : Finset (Finset P)).erase ∅,
              (-1 : ℝ) ^ (n * Q.card) *
                pushforwardExpect μ f P n
                  (fun F ↦ multiMoebius Q F * ∑ R ∈ Qᶜ.powerset, multiNonSqFreeInd R F)) +
            ((2 : ℝ) ^ P.card)⁻¹ *
              (∑ Q : Finset P, pushforwardExpect μ f P n (multiNonSqFreeInd Q)) := by ring
      _ ≤ (∏ p ∈ P, (1 + 1 / (2 * (p : ℝ) ^ (c * n))) - 1) +
            (1 / (2 : ℝ) ^ P.card) * ∏ p ∈ P, (1 + (ω p)⁻¹) := by
          rw [one_div]
          exact add_le_add hcross_bound (mul_le_mul_of_nonneg_left heta_bound (by positivity))

end GeneralResult

/-! ### 4. Proposition 2.3: Single Finite Field Square-Discriminant Estimate (Section 3.4) -/

section SingleFiniteField

private theorem abs_fieldPushforwardExpect_moebius_le
    {F : Type*} [Field F] [Finite F] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → F[X])
    {α γ c ε₀ C : ℝ} (hα : 0 < α) (hγ1 : 1 ≤ γ) (hγ43 : γ < 4 / 3)
    (hε₀ : 0 < ε₀) (hC3 : 3 ≤ C) (hαC : α ≤ C ^ ε₀)
    (hexp : 3 / 4 + (1 - 1 / γ) + 2 * ε₀ + c = 1)
    {n : ℕ} (hFC : C ≤ (Nat.card F : ℝ))
    (hmoeb : ∀ ξ : LaurentSeries F,
      ‖moebiusFourier F n ξ‖ ≤ (Nat.card F : ℝ) ^ (((3 : ℝ) / 4 + ε₀) * n))
    (hfourier : ∑ G ∈ monicPolysOfNatDegree F n,
      ‖monicFourier n (fun H ↦ (fieldPushforwardProb μ f H : ℂ))
        (LaurentSeries.shiftPoly n G)‖ ^ γ ≤ α ^ (γ * n)) :
    |fieldPushforwardExpect μ f n (fun H ↦ (UniqueFactorizationMonoid.moebius H : ℝ))| ≤
      ((Nat.card F : ℝ) ^ (c * n))⁻¹ := by
  let q : ℝ := (Nat.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Nat.card_pos
  have hαq : α ≤ q ^ ε₀ := hαC.trans (Real.rpow_le_rpow (by linarith) hFC hε₀.le)
  have hM_nn : 0 ≤ q ^ (((3 : ℝ) / 4 + ε₀) * n) := Real.rpow_nonneg hq_pos.le _
  rcases eq_or_lt_of_le hγ1 with hγ_eq | hγ_lt
  · have hL1 :
        ∑ G ∈ monicPolysOfNatDegree F n,
            ‖monicFourier n (fun H ↦ (fieldPushforwardProb μ f H : ℂ))
              (LaurentSeries.shiftPoly n G)‖ ≤ α ^ (n : ℝ) := by
      simpa [← hγ_eq] using hfourier
    have hstep :=
      abs_fieldPushforwardExpect_moebius_le_one μ f n (fun G _ ↦ hmoeb _)
    have hprod :
        (q ^ n)⁻¹ * (∑ G ∈ monicPolysOfNatDegree F n,
            ‖monicFourier n (fun H ↦ (fieldPushforwardProb μ f H : ℂ))
              (LaurentSeries.shiftPoly n G)‖) * q ^ (((3 : ℝ) / 4 + ε₀) * n) ≤
          (q ^ n)⁻¹ * (α ^ (n : ℝ) * q ^ ((3 / 4 + (1 - 1 / γ) + ε₀) * n)) := by
      rw [← hγ_eq, div_one, sub_self, add_zero, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL1 hM_nn)
        (inv_nonneg.mpr (pow_nonneg hq_pos.le n))
    exact (hstep.trans hprod).trans (rpow_cancel_bound hα (by linarith) hαq hexp)
  · have hγ0 : 0 < γ := lt_trans zero_lt_one hγ_lt
    have hγm1 : 0 < γ - 1 := sub_pos.mpr hγ_lt
    have hinvδ : 1 / (γ / (γ - 1)) = 1 - 1 / γ := by field_simp [hγ0.ne', hγm1.ne']
    have hstep :=
      abs_fieldPushforwardExpect_moebius_le_of_sup μ f n hγ_lt hα.le hM_nn hfourier
        (fun G _ ↦ hmoeb _)
    have heq :
        (q ^ n) ^ (1 / (γ / (γ - 1)) - 1) * α ^ n * q ^ (((3 : ℝ) / 4 + ε₀) * n) =
          (q ^ n)⁻¹ * (α ^ (n : ℝ) * q ^ ((3 / 4 + (1 - 1 / γ) + ε₀) * n)) := by
      have hqn_pos : 0 < q ^ n := pow_pos hq_pos n
      have hpow1 : (q ^ n) ^ (1 / (γ / (γ - 1)) - 1) =
          q ^ ((n : ℝ) * (1 - 1 / γ)) * (q ^ n)⁻¹ := by
        rw [Real.rpow_sub hqn_pos, Real.rpow_one, div_eq_mul_inv, hinvδ]
        congr 1
        rw [← Real.rpow_natCast q n, ← Real.rpow_mul hq_pos.le]
      have hmul :
          q ^ ((n : ℝ) * (1 - 1 / γ)) * q ^ (((3 : ℝ) / 4 + ε₀) * n) =
            q ^ ((3 / 4 + (1 - 1 / γ) + ε₀) * n) := by
        rw [← Real.rpow_add hq_pos]; congr 1; ring
      rw [hpow1, Real.rpow_natCast α n]
      calc q ^ ((n : ℝ) * (1 - 1 / γ)) * (q ^ n)⁻¹ * α ^ n *
              q ^ (((3 : ℝ) / 4 + ε₀) * n)
          = (q ^ n)⁻¹ * (α ^ n *
              (q ^ ((n : ℝ) * (1 - 1 / γ)) * q ^ (((3 : ℝ) / 4 + ε₀) * n))) := by ring
        _ = (q ^ n)⁻¹ * (α ^ n * q ^ ((3 / 4 + (1 - 1 / γ) + ε₀) * n)) := by rw [hmul]
    exact (hstep.trans_eq heq).trans (rpow_cancel_bound hα (by linarith) hαq hexp)

universe u

/-- **Proposition 2.3: single finite-field square-discriminant
probability estimate.**
For `0 < α`, `1 ≤ γ < 4 / 3`, and `0 < c < (4 - 3 * γ) / (4 * γ)`, there exists `C > 0` such that
for any finite field `F` of odd characteristic with `C ≤ |F|`, any probability space `(Ω, μ)`, any
degree `n ≠ 1`, any coefficient sequence `ζ : ℕ → Ω → F` measurable on `k < n`, and any `ω_q > 0`,
the Fourier `L^γ` bound and absolute square-divisor alternating-sum bound `≤ ω_q⁻¹` imply
`|μ.real {ω' | IsSquare (monicOfCoeffs n (fun k ↦ ζ k ω')).discr} - 1 / 2| ≤`
`1 / (2 * (Nat.card F : ℝ) ^ (c * n)) + 1 / (2 * ω_q)`. -/
theorem abs_prob_isSquare_discr_sub_half_le_of_finiteField
    {α γ c : ℝ} (hα : 0 < α) (hγ1 : 1 ≤ γ) (hγ43 : γ < 4 / 3)
    (hc0 : 0 < c) (hc_lt : c < (4 - 3 * γ) / (4 * γ)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type u) [Field F] [Finite F] [MeasurableSpace F] [MeasurableSingletonClass F],
        ringChar F ≠ 2 → C ≤ (Nat.card F : ℝ) →
        ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
          (n : ℕ), n ≠ 1 →
          ∀ (ζ : ℕ → Ω → F), (∀ k < n, Measurable (ζ k)) →
          ∀ (ω_q : ℝ), 0 < ω_q →
            (∑ G ∈ monicPolysOfNatDegree F n,
              ‖monicFourier n
                (fun H ↦ (fieldPushforwardProb μ
                  (fun ω' ↦ monicOfCoeffs n (fun k ↦ ζ k ω')) H : ℂ))
                (LaurentSeries.shiftPoly n G)‖ ^ γ ≤ α ^ (γ * n)) →
            (|∑ i ∈ Finset.Icc 1 (n / 2), ∑ D ∈ monicPolysOfNatDegree F i,
              (UniqueFactorizationMonoid.moebius D : ℝ) *
                μ.real {ω' | D ^ 2 ∣ monicOfCoeffs n (fun k ↦ ζ k ω')}| ≤ ω_q⁻¹) →
            |μ.real {ω' | IsSquare (monicOfCoeffs n (fun k ↦ ζ k ω')).discr} - 1 / 2| ≤
              1 / (2 * (Nat.card F : ℝ) ^ (c * n)) + 1 / (2 * ω_q) := by
  obtain ⟨ε₀, C, hε₀_pos, hC3, hαC, hexp, hmoeb_all⟩ :=
    exists_moebius_threshold.{u} (α := α) hγ1 hc0 hc_lt
  refine ⟨C, by linarith, ?_⟩
  intro F _ _ _ _ hchar hFC Ω _ μ _ n hn1 ζ hζ ω_q hωq hfourier hdiv
  rcases eq_or_ne n 0 with rfl | hn0
  · have hdiscr1 : (1 : F[X]).discr = 1 := by simpa using discr_C (1 : F)
    have huniv : {ω' : Ω | IsSquare (monicOfCoeffs 0 (fun k ↦ ζ k ω')).discr} = Set.univ := by
      ext ω'; simp [monicOfCoeffs_zero, hdiscr1]
    rw [huniv, probReal_univ]
    have hterm2 : 0 ≤ 1 / (2 * ω_q) := by positivity
    simp only [Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one]
    norm_num; linarith
  · classical
    have hn2 : 2 ≤ n := by omega
    let f : Ω → F[X] := fun ω' ↦ monicOfCoeffs n (fun k ↦ ζ k ω')
    have hmem : ∀ ω', f ω' ∈ monicPolysOfNatDegree F n := fun ω' ↦
      monicOfCoeffs_mem_monicPolysOfNatDegree n _
    have hmeas : ∀ G ∈ monicPolysOfNatDegree F n, MeasurableSet {ω' | f ω' = G} := fun G hG ↦
      measurableSet_monicOfCoeffs_eq n ζ hζ hG
    have hsplit := abs_fieldPushforwardExpect_isSquare_discr_sub_half_le (μ := μ) f n hchar hmem
      hmeas
    have hterm1 :
        |fieldPushforwardExpect μ f n (fun H ↦ (UniqueFactorizationMonoid.moebius H : ℝ))| ≤
          ((Nat.card F : ℝ) ^ (c * n))⁻¹ :=
      abs_fieldPushforwardExpect_moebius_le μ f hα hγ1 hγ43 hε₀_pos hC3 hαC hexp hFC
        (fun ξ ↦ hmoeb_all F hFC n hn2 ξ) hfourier
    have hterm2 :
        μ.real {ω' | UniqueFactorizationMonoid.moebius (f ω') = 0} ≤ ω_q⁻¹ := by
      rw [abs_measureReal_moebius_eq_zero_eq f n hmem hmeas]
      exact hdiv
    calc |μ.real {ω' | IsSquare (f ω').discr} - 1 / 2|
        ≤ (1 / 2) *
            |fieldPushforwardExpect μ f n (fun H ↦ (UniqueFactorizationMonoid.moebius H : ℝ))| +
          (1 / 2) * μ.real {ω' | UniqueFactorizationMonoid.moebius (f ω') = 0} := hsplit
      _ ≤ (1 / 2) * ((Nat.card F : ℝ) ^ (c * n))⁻¹ + (1 / 2) * ω_q⁻¹ :=
          add_le_add (mul_le_mul_of_nonneg_left hterm1 (by norm_num))
            (mul_le_mul_of_nonneg_left hterm2 (by norm_num))
      _ = 1 / (2 * (Nat.card F : ℝ) ^ (c * n)) + 1 / (2 * ω_q) := by ring

end SingleFiniteField

end Papers.arxiv_2404_13559
