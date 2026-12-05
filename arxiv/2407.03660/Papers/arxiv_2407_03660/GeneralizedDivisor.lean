module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diksha Rani Bansal, Bibekananda Maji, "A
   number field analogue of Ramanujan's identity for ζ(2m + 1)", arXiv:2407.03660,
   https://arxiv.org/abs/2407.03660, DOI: https://doi.org/10.1016/j.jmaa.2025.129538. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Bernoulli
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial

import Mathlib.NumberTheory.LSeries.Convolution
import TauCeti.NumberTheory.ArithmeticDirichletSeries.FibreBounds

/-!
# Generalized Divisor Function, Grosswald Series, and Ramanujan Polynomials

This module formalizes the arithmetic and analytic building blocks underlying the Dedekind-zeta
generalization of Ramanujan's formula and Grosswald's identity in `arXiv:2407.03660`:

* the **Gupta–Pandit generalized divisor function** `generalizedDivisor`
  ($\sigma_{K, \ell}(n) = \sum_{d \mid n} a_K(d)\,a_K(n / d)\,d^\ell$) attached to a number field
  $K$, its reflection identity in $\ell$, its specialization over $\mathbb{Q}$ to the classical
  divisor power sum $\sigma_\ell(n)$, its Dirichlet series identity
  $L(\sigma_{K, \ell}, s) = \zeta_K(s)\,\zeta_K(s - \ell)$ on
  $\mathrm{Re}(s) > \max(1, 1 + \mathrm{Re}(\ell))$, and its polynomial growth in $n$;
* the **Grosswald divisor series** `grosswaldSeries`
  ($F_\ell(z) = \sum_{n = 1}^\infty \sigma_{-\ell}(n)\,e^{2\pi i n z}$) and its absolute
  convergence and holomorphy (`AnalyticOnNhd`) on the upper half-plane $\{z \in \mathbb{C} \mid
  \mathrm{Im}(z) > 0\}$;
* the **Ramanujan polynomial** `ramanujanPoly` ($R_{2k + 1}(z)$) indexed by $k \in \mathbb{Z}$,
  including its explicit Bernoulli-number sum for $k \ge 0$, boundary values at $k = -1$ and
  $k < -1$, and reciprocal symmetry $z^{2m + 2} R_{2m + 1}(-1 / z) = R_{2m + 1}(z)$.

## Main declarations

* `Papers.arxiv_2407_03660.generalizedDivisor`,
  `Papers.arxiv_2407_03660.generalizedDivisor_def`,
  `Papers.arxiv_2407_03660.generalizedDivisor_zero`,
  `Papers.arxiv_2407_03660.generalizedDivisor_one`,
  `Papers.arxiv_2407_03660.generalizedDivisor_neg`: Gupta–Pandit generalized divisor function
  and basic identities.
* `Papers.arxiv_2407_03660.dedekindZetaCoeff_rat`,
  `Papers.arxiv_2407_03660.generalizedDivisor_rat`: specialization of Dedekind zeta coefficients
  and `generalizedDivisor` to `ℚ`.
* `Papers.arxiv_2407_03660.lSeriesSummable_generalizedDivisor`,
  `Papers.arxiv_2407_03660.lSeries_generalizedDivisor`,
  `Papers.arxiv_2407_03660.exists_norm_generalizedDivisor_le_pow`: Dirichlet series convergence,
  factorization into `dedekindZeta K s * dedekindZeta K (s - ℓ)`, and polynomial upper bound.
* `Papers.arxiv_2407_03660.grosswaldSeries`, `Papers.arxiv_2407_03660.grosswaldSeries_def`,
  `Papers.arxiv_2407_03660.summable_grosswaldSeriesTerm`,
  `Papers.arxiv_2407_03660.analyticOnNhd_grosswaldSeries`: Grosswald divisor series, termwise
  summability, and analyticity on the upper half-plane.
* `Papers.arxiv_2407_03660.ramanujanPoly`, `Papers.arxiv_2407_03660.ramanujanPoly_def`,
  `Papers.arxiv_2407_03660.ramanujanPoly_natCast`,
  `Papers.arxiv_2407_03660.ramanujanPoly_neg_one`,
  `Papers.arxiv_2407_03660.ramanujanPoly_of_lt_neg_one`,
  `Papers.arxiv_2407_03660.pow_mul_ramanujanPoly_neg_one_div`: Ramanujan polynomial and its
  reciprocal functional identity.

## Source correspondence

* `main.tex` (`arXiv:2407.03660`):
  * Equations `\label{infinite series_Grosswald}` and `\label{series_Grosswald}` (lines 182–184,
    270–274): `grosswaldSeries`, `summable_grosswaldSeriesTerm`, `analyticOnNhd_grosswaldSeries`.
  * Equations `\label{Grosswald identity}`, `\label{Ramanujan polynomial}`, and
    `\label{Grosswald's id without finite sum}` (lines 178–193): `ramanujanPoly`,
    `ramanujanPoly_natCast`, `ramanujanPoly_neg_one`, `ramanujanPoly_of_lt_neg_one`,
    `pow_mul_ramanujanPoly_neg_one_div`.
  * Equation `\label{Gupta_Pandit}` (lines 235–238): `generalizedDivisor`,
    `generalizedDivisor_neg`, `dedekindZetaCoeff_rat`, `generalizedDivisor_rat`.
  * Equation `\label{Dirichlet series for generalized divisor function}` (lines 240–243):
    `lSeriesSummable_generalizedDivisor`, `lSeries_generalizedDivisor`,
    `exists_norm_generalizedDivisor_le_pow`.

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2407_03660

open NumberField

/-! ### Gupta–Pandit Generalized Divisor Function -/

/-- The Gupta–Pandit generalized divisor function attached to a number field `K` and complex
parameter `ℓ`, defined for `n : ℕ` by
$\sigma_{K, \ell}(n) = \sum_{d \mid n} a_K(d)\,a_K(n / d)\,d^\ell$, where `a_K(m)` is the number
`TauCeti.dedekindZetaCoeff K m` of integral ideals of $\mathcal{O}_K$ of absolute norm `m`. At
`n = 0` the divisor set is empty and the sum evaluates to `0`. -/
def generalizedDivisor (K : Type*) [Field K] [NumberField K] (ℓ : ℂ) (n : ℕ) : ℂ :=
  ∑ d ∈ n.divisors, (TauCeti.dedekindZetaCoeff K d : ℂ) *
    (TauCeti.dedekindZetaCoeff K (n / d) : ℂ) * (d : ℂ) ^ ℓ

/-- Explicit divisor-sum formula for `generalizedDivisor`. -/
theorem generalizedDivisor_def (K : Type*) [Field K] [NumberField K] (ℓ : ℂ) (n : ℕ) :
    generalizedDivisor K ℓ n =
      ∑ d ∈ n.divisors, (TauCeti.dedekindZetaCoeff K d : ℂ) *
        (TauCeti.dedekindZetaCoeff K (n / d) : ℂ) * (d : ℂ) ^ ℓ :=
  rfl

/-- At `n = 0`, `generalizedDivisor K ℓ 0` vanishes because `0` has empty divisor finset in `ℕ`. -/
@[simp]
theorem generalizedDivisor_zero (K : Type*) [Field K] [NumberField K] (ℓ : ℂ) :
    generalizedDivisor K ℓ 0 = 0 := by
  simp [generalizedDivisor_def]

private theorem dedekindZetaCoeff_one (K : Type*) [Field K] [NumberField K] :
    TauCeti.dedekindZetaCoeff K 1 = 1 := by
  rw [← TauCeti.card_normFiber_eq_dedekindZetaCoeff K one_ne_zero, TauCeti.normFiber_one,
    Finset.card_singleton]

/-- At `n = 1`, `generalizedDivisor K ℓ 1 = 1` for every number field `K` and complex exponent
`ℓ`. -/
@[simp]
theorem generalizedDivisor_one (K : Type*) [Field K] [NumberField K] (ℓ : ℂ) :
    generalizedDivisor K ℓ 1 = 1 := by
  simp [generalizedDivisor_def, dedekindZetaCoeff_one]

/-- Reflection identity in the exponent `ℓ`: for every number field `K`, `ℓ : ℂ`, and nonzero
`n : ℕ`, $\sigma_{K, -\ell}(n) = n^{-\ell}\,\sigma_{K, \ell}(n)$. -/
theorem generalizedDivisor_neg (K : Type*) [Field K] [NumberField K] (ℓ : ℂ) {n : ℕ}
    (hn : n ≠ 0) :
    generalizedDivisor K (-ℓ) n = (n : ℂ) ^ (-ℓ) * generalizedDivisor K ℓ n := by
  rw [generalizedDivisor_def,
    ← Nat.sum_divisorsAntidiagonal (fun a b ↦
      (TauCeti.dedekindZetaCoeff K a : ℂ) * (TauCeti.dedekindZetaCoeff K b : ℂ) * (a : ℂ) ^ (-ℓ)),
    Nat.sum_divisorsAntidiagonal' (fun a b ↦
      (TauCeti.dedekindZetaCoeff K a : ℂ) * (TauCeti.dedekindZetaCoeff K b : ℂ) * (a : ℂ) ^ (-ℓ)),
    generalizedDivisor_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_zero_of_dvd_ne_zero hn hdvd)
  have hmul : (n : ℂ) = ((n / d : ℕ) : ℂ) * (d : ℂ) := by
    exact_mod_cast (Nat.div_mul_cancel hdvd).symm
  have hpow : (n : ℂ) ^ (-ℓ) * (d : ℂ) ^ ℓ = ((n / d : ℕ) : ℂ) ^ (-ℓ) := by
    calc
      (n : ℂ) ^ (-ℓ) * (d : ℂ) ^ ℓ
        = (((n / d : ℕ) : ℂ) * (d : ℂ)) ^ (-ℓ) * (d : ℂ) ^ ℓ := by rw [← hmul]
      _ = ((n / d : ℕ) : ℂ) ^ (-ℓ) * ((d : ℂ) ^ (-ℓ) * (d : ℂ) ^ ℓ) := by
          rw [Complex.natCast_mul_natCast_cpow, mul_assoc]
      _ = ((n / d : ℕ) : ℂ) ^ (-ℓ) := by
          rw [← Complex.cpow_add _ _ hd0, neg_add_cancel, Complex.cpow_zero, mul_one]
  calc
    (TauCeti.dedekindZetaCoeff K (n / d) : ℂ) * (TauCeti.dedekindZetaCoeff K d : ℂ) *
        ((n / d : ℕ) : ℂ) ^ (-ℓ)
      = (TauCeti.dedekindZetaCoeff K (n / d) : ℂ) * (TauCeti.dedekindZetaCoeff K d : ℂ) *
          ((n : ℂ) ^ (-ℓ) * (d : ℂ) ^ ℓ) := by rw [hpow]
    _ = (n : ℂ) ^ (-ℓ) * ((TauCeti.dedekindZetaCoeff K d : ℂ) *
          (TauCeti.dedekindZetaCoeff K (n / d) : ℂ) * (d : ℂ) ^ ℓ) := by ring

/-- Over `ℚ`, every positive integer `n` is the absolute norm of a unique integral ideal of `ℤ`,
so `TauCeti.dedekindZetaCoeff ℚ n = 1`. -/
theorem dedekindZetaCoeff_rat {n : ℕ} (hn : n ≠ 0) :
    TauCeti.dedekindZetaCoeff ℚ n = 1 := by
  have h := TauCeti.normCoeff_one_rat_apply (Nat.pos_of_ne_zero hn)
  rw [TauCeti.normCoeff_one_apply, ite_eq_right hn] at h
  exact_mod_cast h

/-- Over `ℚ`, the Gupta–Pandit generalized divisor function reduces to the classical complex
divisor-power sum $\sigma_\ell(n) = \sum_{d \mid n} d^\ell$ for all `n : ℕ`. -/
theorem generalizedDivisor_rat (ℓ : ℂ) (n : ℕ) :
    generalizedDivisor ℚ ℓ n = ∑ d ∈ n.divisors, (d : ℂ) ^ ℓ := by
  rw [generalizedDivisor_def]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hnd_pos : 0 < n / d := Nat.div_pos (Nat.divisor_le hd) hd_pos
  rw [dedekindZetaCoeff_rat hd_pos.ne', dedekindZetaCoeff_rat hnd_pos.ne']
  simp

/-- Nonnegativity of real values: when `ℓ = (r : ℂ)` for `r : ℝ`, `generalizedDivisor K r n` is a
nonnegative real number cast to `ℂ`. -/
theorem generalizedDivisor_ofReal_im_and_re_nonneg (K : Type*) [Field K] [NumberField K]
    (r : ℝ) (n : ℕ) :
    (generalizedDivisor K (r : ℂ) n).im = 0 ∧ 0 ≤ (generalizedDivisor K (r : ℂ) n).re := by
  rw [generalizedDivisor_def]
  have hcast :
      ∑ d ∈ n.divisors, (TauCeti.dedekindZetaCoeff K d : ℂ) *
          (TauCeti.dedekindZetaCoeff K (n / d) : ℂ) * (d : ℂ) ^ (r : ℂ) =
        ((∑ d ∈ n.divisors, (TauCeti.dedekindZetaCoeff K d : ℝ) *
          (TauCeti.dedekindZetaCoeff K (n / d) : ℝ) * (d : ℝ) ^ r : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast,
      Complex.ofReal_cpow (Nat.cast_nonneg d), Complex.ofReal_natCast]
  rw [hcast, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, Finset.sum_nonneg fun d _ ↦ by positivity⟩

/-! ### Dirichlet Series Identity and Polynomial Growth -/

private lemma term_mul_cpow_eq_term_sub (f : ℕ → ℂ) (ℓ s : ℂ) :
    LSeries.term (fun n : ℕ ↦ f n * (n : ℂ) ^ ℓ) s = LSeries.term f (s - ℓ) := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn,
      Complex.cpow_sub s ℓ (Nat.cast_ne_zero.mpr hn), div_div_eq_mul_div]

private lemma generalizedDivisor_eq_convolution (K : Type*) [Field K] [NumberField K] (ℓ : ℂ) :
    generalizedDivisor K ℓ =
      LSeries.convolution (fun n ↦ (TauCeti.dedekindZetaCoeff K n : ℂ))
        (fun n ↦ (TauCeti.dedekindZetaCoeff K n : ℂ) * (n : ℂ) ^ ℓ) := by
  rw [LSeries.convolution_def]
  ext n
  rw [generalizedDivisor_def,
    Nat.sum_divisorsAntidiagonal' (fun a b ↦
      (TauCeti.dedekindZetaCoeff K a : ℂ) * ((TauCeti.dedekindZetaCoeff K b : ℂ) * (b : ℂ) ^ ℓ))]
  exact Finset.sum_congr rfl fun d _ ↦ by ring

/-- The Dirichlet series of `generalizedDivisor K ℓ` converges absolutely at `s : ℂ` whenever
`1 < s.re` and `1 + ℓ.re < s.re`. -/
theorem lSeriesSummable_generalizedDivisor (K : Type*) [Field K] [NumberField K] {ℓ s : ℂ}
    (hs1 : 1 < s.re) (hs2 : 1 + ℓ.re < s.re) :
    LSeriesSummable (generalizedDivisor K ℓ) s := by
  rw [generalizedDivisor_eq_convolution]
  have ha : LSeriesSummable (fun n ↦ (TauCeti.dedekindZetaCoeff K n : ℂ)) s :=
    (TauCeti.LSeriesSummable_dedekindZetaCoeff_iff K).mpr hs1
  have hb : LSeriesSummable (fun n ↦ (TauCeti.dedekindZetaCoeff K n : ℂ) * (n : ℂ) ^ ℓ) s := by
    rw [LSeriesSummable, term_mul_cpow_eq_term_sub, ← LSeriesSummable]
    exact (TauCeti.LSeriesSummable_dedekindZetaCoeff_iff K).mpr (by rw [Complex.sub_re]; linarith)
  exact ha.convolution hb

/-- On the open half-plane $\mathrm{Re}(s) > \max(1, 1 + \mathrm{Re}(\ell))$, the `LSeries` of
`generalizedDivisor K ℓ` factors as `dedekindZeta K s * dedekindZeta K (s - ℓ)`. -/
theorem lSeries_generalizedDivisor (K : Type*) [Field K] [NumberField K] {ℓ s : ℂ}
    (hs : max 1 (1 + ℓ.re) < s.re) :
    LSeries (generalizedDivisor K ℓ) s = dedekindZeta K s * dedekindZeta K (s - ℓ) := by
  obtain ⟨hs1, hs2⟩ := max_lt_iff.mp hs
  have ha : LSeriesSummable (fun n ↦ (TauCeti.dedekindZetaCoeff K n : ℂ)) s :=
    (TauCeti.LSeriesSummable_dedekindZetaCoeff_iff K).mpr hs1
  have hb : LSeriesSummable (fun n ↦ (TauCeti.dedekindZetaCoeff K n : ℂ) * (n : ℂ) ^ ℓ) s := by
    rw [LSeriesSummable, term_mul_cpow_eq_term_sub, ← LSeriesSummable]
    exact (TauCeti.LSeriesSummable_dedekindZetaCoeff_iff K).mpr (by rw [Complex.sub_re]; linarith)
  rw [generalizedDivisor_eq_convolution, LSeries_convolution' ha hb,
    ← TauCeti.dedekindZeta_eq_LSeries_dedekindZetaCoeff K s,
    TauCeti.dedekindZeta_eq_LSeries_dedekindZetaCoeff K (s - ℓ)]
  simp only [LSeries, term_mul_cpow_eq_term_sub]

private lemma norm_natCast_cpow_le_pow (w : ℂ) {d n : ℕ} (hd : d ∈ n.divisors) :
    ‖(d : ℂ) ^ w‖ ≤ (n : ℝ) ^ ⌈max w.re 0⌉₊ := by
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hd_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
  have hd_le : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.divisor_le hd
  rw [Complex.norm_natCast_cpow_of_pos hd_pos]
  calc
    (d : ℝ) ^ w.re ≤ (d : ℝ) ^ (⌈max w.re 0⌉₊ : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hd_one ((le_max_left _ _).trans (Nat.le_ceil _))
    _ = (d : ℝ) ^ ⌈max w.re 0⌉₊ := Real.rpow_natCast (d : ℝ) _
    _ ≤ (n : ℝ) ^ ⌈max w.re 0⌉₊ := pow_le_pow_left₀ (Nat.cast_nonneg d) hd_le _

/-- Polynomial growth of `generalizedDivisor`: for every number field `K` and parameter `ℓ : ℂ`,
there exist `C > 0` and `M : ℕ` such that `‖generalizedDivisor K ℓ n‖ ≤ C * n ^ M` for all
`n ≥ 1`. -/
theorem exists_norm_generalizedDivisor_le_pow (K : Type*) [Field K] [NumberField K] (ℓ : ℂ) :
    ∃ C > (0 : ℝ), ∃ M : ℕ, ∀ n : ℕ, 1 ≤ n → ‖generalizedDivisor K ℓ n‖ ≤ C * (n : ℝ) ^ M := by
  obtain ⟨b⟩ := TauCeti.idealCount_linearBounds K
  refine ⟨b.upper ^ 2, pow_pos b.upper_pos 2, ⌈max ℓ.re 0⌉₊ + 2, fun n hn ↦ ?_⟩
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  rw [generalizedDivisor_def]
  calc
    ‖∑ d ∈ n.divisors, (TauCeti.dedekindZetaCoeff K d : ℂ) *
        (TauCeti.dedekindZetaCoeff K (n / d) : ℂ) * (d : ℂ) ^ ℓ‖
      ≤ ∑ d ∈ n.divisors, ‖(TauCeti.dedekindZetaCoeff K d : ℂ) *
          (TauCeti.dedekindZetaCoeff K (n / d) : ℂ) * (d : ℂ) ^ ℓ‖ := norm_sum_le _ _
    _ ≤ (n.divisors.card : ℝ) * (b.upper ^ 2 * (n : ℝ) * (n : ℝ) ^ ⌈max ℓ.re 0⌉₊) := by
        refine (Finset.sum_le_card_nsmul n.divisors _
          (b.upper ^ 2 * (n : ℝ) * (n : ℝ) ^ ⌈max ℓ.re 0⌉₊) fun d hd ↦ ?_).trans_eq
            (nsmul_eq_mul _ _)
        have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
        have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn0 hdvd
        have hnd0 : n / d ≠ 0 := (Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_ne_zero hd0)).ne'
        have had : (TauCeti.dedekindZetaCoeff K d : ℝ) ≤ b.upper * (d : ℝ) := by
          rw [← TauCeti.card_normFiber_eq_dedekindZetaCoeff K hd0]
          exact b.card_normFiber_le d
        have hand : (TauCeti.dedekindZetaCoeff K (n / d) : ℝ) ≤
            b.upper * ((n / d : ℕ) : ℝ) := by
          rw [← TauCeti.card_normFiber_eq_dedekindZetaCoeff K hnd0]
          exact b.card_normFiber_le (n / d)
        have hmul_n : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by
          exact_mod_cast Nat.mul_div_cancel' hdvd
        have hprod : (TauCeti.dedekindZetaCoeff K d : ℝ) *
            (TauCeti.dedekindZetaCoeff K (n / d) : ℝ) ≤ b.upper ^ 2 * (n : ℝ) := by
          calc
            (TauCeti.dedekindZetaCoeff K d : ℝ) *
                (TauCeti.dedekindZetaCoeff K (n / d) : ℝ)
              ≤ (b.upper * (d : ℝ)) * (b.upper * ((n / d : ℕ) : ℝ)) :=
                mul_le_mul had hand (Nat.cast_nonneg _)
                  (mul_nonneg b.upper_pos.le (Nat.cast_nonneg _))
            _ = b.upper ^ 2 * ((d : ℝ) * ((n / d : ℕ) : ℝ)) := by ring
            _ = b.upper ^ 2 * (n : ℝ) := by rw [hmul_n]
        rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
        exact mul_le_mul hprod (norm_natCast_cpow_le_pow ℓ hd) (norm_nonneg _)
          (mul_nonneg (sq_nonneg b.upper) (Nat.cast_nonneg n))
    _ ≤ (n : ℝ) * (b.upper ^ 2 * (n : ℝ) * (n : ℝ) ^ ⌈max ℓ.re 0⌉₊) := by
        refine mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.card_divisors_le_self n) ?_
        exact mul_nonneg (mul_nonneg (sq_nonneg b.upper) (Nat.cast_nonneg n))
          (pow_nonneg (Nat.cast_nonneg n) _)
    _ = b.upper ^ 2 * (n : ℝ) ^ (⌈max ℓ.re 0⌉₊ + 2) := by ring

/-! ### Grosswald Divisor Series -/

/-- The Grosswald divisor series
$F_\ell(z) = \sum_{n = 1}^\infty \sigma_{-\ell}(n)\,e^{2\pi i n z}$, indexed over `n : ℕ` via the
shift `n + 1`. -/
def grosswaldSeries (ℓ : ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (∑ d ∈ (n + 1).divisors, (d : ℂ) ^ (-ℓ)) *
    Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * z)

/-- Explicit `tsum` expansion of `grosswaldSeries`. -/
theorem grosswaldSeries_def (ℓ : ℂ) (z : ℂ) :
    grosswaldSeries ℓ z =
      ∑' n : ℕ, (∑ d ∈ (n + 1).divisors, (d : ℂ) ^ (-ℓ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * z) :=
  rfl

private lemma norm_sum_divisors_cpow_le (w : ℂ) (m : ℕ) :
    ‖∑ d ∈ m.divisors, (d : ℂ) ^ w‖ ≤ (m : ℝ) ^ (⌈max w.re 0⌉₊ + 1) := by
  calc
    ‖∑ d ∈ m.divisors, (d : ℂ) ^ w‖
      ≤ ∑ d ∈ m.divisors, ‖(d : ℂ) ^ w‖ := norm_sum_le _ _
    _ ≤ (m.divisors.card : ℝ) * (m : ℝ) ^ ⌈max w.re 0⌉₊ := by
        simpa using Finset.sum_le_card_nsmul m.divisors _ ((m : ℝ) ^ ⌈max w.re 0⌉₊)
          fun d hd ↦ norm_natCast_cpow_le_pow w hd
    _ ≤ (m : ℝ) * (m : ℝ) ^ ⌈max w.re 0⌉₊ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.card_divisors_le_self m)
          (pow_nonneg (Nat.cast_nonneg m) _)
    _ = (m : ℝ) ^ (⌈max w.re 0⌉₊ + 1) := by rw [pow_succ']

private lemma norm_exp_two_pi_I_mul (m : ℕ) (z : ℂ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * z)‖ =
      Real.exp ((m : ℝ) * -(2 * Real.pi * z.im)) := by
  have hre : (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * z).re =
      (m : ℝ) * -(2 * Real.pi * z.im) := by
    have heq : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * z =
        (((2 * Real.pi * (m : ℝ)) : ℝ) : ℂ) * (Complex.I * z) := by
      push_cast
      ring
    rw [heq, Complex.re_ofReal_mul, Complex.I_mul_re]
    ring
  rw [Complex.norm_exp, hre]

/-- For every `ℓ : ℂ` and `z : ℂ` in the upper half-plane (`0 < z.im`), the defining summand of
`grosswaldSeries ℓ z` is summable. -/
theorem summable_grosswaldSeriesTerm (ℓ : ℂ) {z : ℂ} (hz : 0 < z.im) :
    Summable (fun n : ℕ ↦
      (∑ d ∈ (n + 1).divisors, (d : ℂ) ^ (-ℓ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * z)) := by
  let k : ℕ := ⌈max (-ℓ).re 0⌉₊ + 1
  let r : ℝ := Real.exp (-(2 * Real.pi * z.im))
  have hr_norm : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos]
  have hdom : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ k * r ^ (n + 1)) :=
    (summable_nat_add_iff (f := fun m : ℕ ↦ (m : ℝ) ^ k * r ^ m) 1).mpr
      (summable_pow_mul_geometric_of_norm_lt_one k hr_norm)
  refine Summable.of_norm_bounded hdom fun n ↦ ?_
  rw [norm_mul, norm_exp_two_pi_I_mul (n + 1) z, Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_right (norm_sum_divisors_cpow_le (-ℓ) (n + 1))
    (pow_nonneg (Real.exp_nonneg _) _)

/-- For every `ℓ : ℂ`, `grosswaldSeries ℓ` is holomorphic (`AnalyticOnNhd ℂ`) on the open upper
half-plane `{z : ℂ | 0 < z.im}`. -/
theorem analyticOnNhd_grosswaldSeries (ℓ : ℂ) :
    AnalyticOnNhd ℂ (grosswaldSeries ℓ) {z : ℂ | 0 < z.im} := by
  have hH : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  refine DifferentiableOn.analyticOnNhd (fun z₀ hz₀ ↦ ?_) hH
  have hz₀_pos : 0 < z₀.im := hz₀
  set ε : ℝ := z₀.im / 2
  have hε_pos : 0 < ε := half_pos hz₀_pos
  set U : Set ℂ := {w : ℂ | ε < w.im}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hz₀U : z₀ ∈ U := half_lt_self hz₀_pos
  have hzε : 0 < (Complex.I * (ε : ℂ)).im := by simpa using hε_pos
  have hu : Summable (fun n : ℕ ↦
      ‖(∑ d ∈ (n + 1).divisors, (d : ℂ) ^ (-ℓ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * (Complex.I * (ε : ℂ)))‖) :=
    (summable_grosswaldSeriesTerm ℓ hzε).norm
  have hdU : DifferentiableOn ℂ (grosswaldSeries ℓ) U := by
    rw [funext (grosswaldSeries_def ℓ)]
    refine Complex.differentiableOn_tsum_of_summable_norm hu (fun n ↦ ?_) hU (fun n w hw ↦ ?_)
    · exact ((differentiable_id.const_mul _).cexp.const_mul _).differentiableOn
    · have hw_im : ε < w.im := hw
      have him_eq : (Complex.I * (ε : ℂ)).im = ε := by simp
      rw [norm_mul, norm_mul, norm_exp_two_pi_I_mul, norm_exp_two_pi_I_mul, him_eq]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      have hpi : 0 ≤ ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by positivity
      nlinarith
  exact (hdU.differentiableAt (hU.mem_nhds hz₀U)).differentiableWithinAt

/-! ### Ramanujan Polynomial -/

/-- The Ramanujan polynomial $R_{2k + 1}(z)$ attached to an integer index `k : ℤ` and complex
argument `z : ℂ`:
* for `k = m ≥ 0`,
  $R_{2m + 1}(z) = \sum_{j = 0}^{m + 1} z^{2(m + 1 - j)} \frac{B_{2j}}{(2j)!}
  \frac{B_{2(m + 1 - j)}}{(2(m + 1 - j))!}$;
* for `k = -1`, $R_{-1}(z) = 1$;
* for `k < -1`, $R_{2k + 1}(z) = 0$. -/
def ramanujanPoly (k : ℤ) (z : ℂ) : ℂ :=
  match k with
  | Int.ofNat m =>
      ∑ j ∈ Finset.range (m + 2),
        z ^ (2 * (m + 1 - j)) *
          ((bernoulli (2 * j) : ℂ) / ((2 * j).factorial : ℂ)) *
          ((bernoulli (2 * (m + 1 - j)) : ℂ) / ((2 * (m + 1 - j)).factorial : ℂ))
  | Int.negSucc 0 => 1
  | Int.negSucc (_ + 1) => 0

/-- Pattern-matching characterization of `ramanujanPoly`. -/
theorem ramanujanPoly_def (k : ℤ) (z : ℂ) :
    ramanujanPoly k z =
      match k with
      | Int.ofNat m =>
          ∑ j ∈ Finset.range (m + 2),
            z ^ (2 * (m + 1 - j)) *
              ((bernoulli (2 * j) : ℂ) / ((2 * j).factorial : ℂ)) *
              ((bernoulli (2 * (m + 1 - j)) : ℂ) / ((2 * (m + 1 - j)).factorial : ℂ))
      | Int.negSucc 0 => 1
      | Int.negSucc (_ + 1) => 0 :=
  rfl

/-- Explicit Bernoulli-number finite sum for `ramanujanPoly` at a non-negative integer index
`(m : ℤ)`. -/
@[simp]
theorem ramanujanPoly_natCast (m : ℕ) (z : ℂ) :
    ramanujanPoly (m : ℤ) z =
      ∑ j ∈ Finset.range (m + 2),
        z ^ (2 * (m + 1 - j)) *
          ((bernoulli (2 * j) : ℂ) / ((2 * j).factorial : ℂ)) *
          ((bernoulli (2 * (m + 1 - j)) : ℂ) / ((2 * (m + 1 - j)).factorial : ℂ)) :=
  rfl

/-- At `k = -1`, `ramanujanPoly (-1) z = 1` for every `z : ℂ`. -/
@[simp]
theorem ramanujanPoly_neg_one (z : ℂ) : ramanujanPoly (-1) z = 1 :=
  rfl

/-- For every integer `k < -1` and `z : ℂ`, `ramanujanPoly k z = 0`. -/
theorem ramanujanPoly_of_lt_neg_one {k : ℤ} (hk : k < -1) (z : ℂ) :
    ramanujanPoly k z = 0 := by
  cases k with
  | ofNat m =>
    simp only [Int.ofNat_eq_natCast] at hk
    omega
  | negSucc n =>
    cases n with
    | zero =>
      change -1 < -1 at hk
      omega
    | succ n => rfl

/-- Reciprocal symmetry of the Ramanujan polynomial: for every `m : ℕ` and nonzero `z : ℂ`,
$z^{2m + 2}\,R_{2m + 1}(-1 / z) = R_{2m + 1}(z)$. -/
theorem pow_mul_ramanujanPoly_neg_one_div (m : ℕ) {z : ℂ} (hz : z ≠ 0) :
    z ^ (2 * m + 2) * ramanujanPoly (m : ℤ) (-1 / z) = ramanujanPoly (m : ℤ) z := by
  rw [ramanujanPoly_natCast, ramanujanPoly_natCast, Finset.mul_sum]
  have hterm :
      ∑ j ∈ Finset.range (m + 2),
        z ^ (2 * m + 2) * ((-1 / z) ^ (2 * (m + 1 - j)) *
          ((bernoulli (2 * j) : ℂ) / ((2 * j).factorial : ℂ)) *
          ((bernoulli (2 * (m + 1 - j)) : ℂ) / ((2 * (m + 1 - j)).factorial : ℂ))) =
      ∑ j ∈ Finset.range (m + 2),
        z ^ (2 * j) *
          ((bernoulli (2 * j) : ℂ) / ((2 * j).factorial : ℂ)) *
          ((bernoulli (2 * (m + 1 - j)) : ℂ) / ((2 * (m + 1 - j)).factorial : ℂ)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hexp : 2 * m + 2 = 2 * j + 2 * (m + 1 - j) := by omega
    have hz_pow : z ^ (2 * (m + 1 - j)) ≠ 0 := pow_ne_zero _ hz
    have hneg : (-1 / z) ^ (2 * (m + 1 - j)) = 1 / z ^ (2 * (m + 1 - j)) := by
      rw [div_pow, pow_mul (-1 : ℂ), neg_one_sq, one_pow]
    have hcancel : z ^ (2 * m + 2) * (-1 / z) ^ (2 * (m + 1 - j)) = z ^ (2 * j) := by
      rw [hneg, hexp, pow_add, mul_one_div, mul_div_cancel_right₀ _ hz_pow]
    calc
      z ^ (2 * m + 2) * ((-1 / z) ^ (2 * (m + 1 - j)) *
          ((bernoulli (2 * j) : ℂ) / ((2 * j).factorial : ℂ)) *
          ((bernoulli (2 * (m + 1 - j)) : ℂ) / ((2 * (m + 1 - j)).factorial : ℂ)))
        = (z ^ (2 * m + 2) * (-1 / z) ^ (2 * (m + 1 - j))) *
            ((bernoulli (2 * j) : ℂ) / ((2 * j).factorial : ℂ)) *
            ((bernoulli (2 * (m + 1 - j)) : ℂ) / ((2 * (m + 1 - j)).factorial : ℂ)) := by ring
      _ = z ^ (2 * j) *
            ((bernoulli (2 * j) : ℂ) / ((2 * j).factorial : ℂ)) *
            ((bernoulli (2 * (m + 1 - j)) : ℂ) / ((2 * (m + 1 - j)).factorial : ℂ)) := by
          rw [hcancel]
  rw [hterm, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : m + 2 - 1 - j = m + 1 - j := rfl
  rw [hsub, Nat.sub_sub_self hj_le]
  ring

end Papers.arxiv_2407_03660

end
