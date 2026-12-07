module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi Dwivedi, Vivek Sahai, "On the discrete
   analogues of Appell function $F_4$", arXiv:2402.18931, https://arxiv.org/abs/2402.18931v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Appell
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.DiscreteEuler

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Discrete Analogues $\mathcal{F}_4^{(1)}$ and $\mathcal{F}_4^{(2)}$ of Appell's $F_4$:
Core Definitions

Foundational definitions, parameter-shift identities, special cases, termination bridges,
finite bivariate calculus helpers, and convergence / divergence results for the discrete Appell
functions $\mathcal{F}_4^{(1)}$ and $\mathcal{F}_4^{(2)}$ from Dwivedi and Sahai
(`arXiv:2402.18931v2`).

## Main declarations

* `Papers.arxiv_2402_18931.re_ne_neg_nat_add_ne_zero`,
  `Papers.arxiv_2402_18931.ascPochhammer_eval_ne_zero_of_add_ne_zero`,
  `Papers.arxiv_2402_18931.ascPochhammer_eval_ne_zero_of_re_ne_neg_nat`.
* `Papers.arxiv_2402_18931.discreteAppellF4₁Coeff`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁Coeff_def`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁Coeff_symm`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁Series`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁Series_def`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁_def`, `Papers.arxiv_2402_18931.discreteAppellF4₁_symm`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁_swap`.
* `Papers.arxiv_2402_18931.discreteAppellF4₂Coeff`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂Coeff_def`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂Coeff_symm`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂Series`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂Series_def`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂_def`, `Papers.arxiv_2402_18931.discreteAppellF4₂_symm`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂_swap`.
* `Papers.arxiv_2402_18931.discreteAppellF4₁Coeff_zero_zero_eq_appellF4Coeff`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂Coeff_zero_eq_appellF4Coeff`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁_zero_zero_eq_appellF4`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁_one_zero_eq_kampeDeFeriet`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁_zero_one_eq_kampeDeFeriet`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁_one_one_eq_kampeDeFeriet`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁_eq_kampeDeFeriet_split`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂_zero_eq_appellF4`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂_one_eq_kampeDeFeriet`.
* `Papers.arxiv_2402_18931.discreteAppellF4₁Coeff_eq_zero_of_t₁_natCast`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁Coeff_eq_zero_of_t₂_natCast`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁Coeff_eq_zero_of_a_neg_natCast`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁Coeff_eq_zero_of_b_neg_natCast`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂Coeff_eq_zero_of_t_natCast`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂Coeff_eq_zero_of_a_neg_natCast`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂Coeff_eq_zero_of_b_neg_natCast`.
* `Papers.arxiv_2402_18931.bivariateFinsetSum_eq_zero_of_coeff`,
  `Papers.arxiv_2402_18931.bivariateFinsetSum_mul_deriv_fst`,
  `Papers.arxiv_2402_18931.bivariateFinsetSum_mul_deriv_snd`,
  `Papers.arxiv_2402_18931.bivariateFinsetSum_iter_euler_fst`,
  `Papers.arxiv_2402_18931.bivariateFinsetSum_iter_euler_snd`,
  `Papers.arxiv_2402_18931.bivariateFinsetSum_pow_mul_iteratedDeriv_fst`,
  `Papers.arxiv_2402_18931.bivariateFinsetSum_pow_mul_iteratedDeriv_snd`,
  `Papers.arxiv_2402_18931.iteratedDeriv_cpow_const_of_mem_slitPlane`,
  `Papers.arxiv_2402_18931.iteratedDeriv_cpow_mul_bivariateFinsetSum_fst`,
  `Papers.arxiv_2402_18931.iteratedDeriv_cpow_mul_bivariateFinsetSum_snd`,
  `Papers.arxiv_2402_18931.iteratedDeriv_cpow_mul_bivariateFinsetSum_diag_fst`,
  `Papers.arxiv_2402_18931.iteratedDeriv_cpow_mul_bivariateFinsetSum_diag_snd`,
  `Papers.arxiv_2402_18931.discreteTheta_bivariateFinsetSum`.
* `Papers.arxiv_2402_18931.summable_discreteAppellF4₁_zero_zero`,
  `Papers.arxiv_2402_18931.summable_discreteAppellF4₂_zero`,
  `Papers.arxiv_2402_18931.summable_discreteAppellF4₁_of_terminating`,
  `Papers.arxiv_2402_18931.summable_discreteAppellF4₂_of_terminating`,
  `Papers.arxiv_2402_18931.not_tendsto_zero_discreteAppellF4₁_term_at_half`,
  `Papers.arxiv_2402_18931.not_summable_discreteAppellF4₁_at_half`,
  `Papers.arxiv_2402_18931.not_summable_discreteAppellF4₂_at_half`,
  `Papers.arxiv_2402_18931.tenth_zero_mem_hornDomain`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂_one_ne_kampeDeFeriet_at_quarter`.

## Source correspondence

* `main.tex` (`arXiv:2402.18931v2`, `namespace Papers.arxiv_2402_18931`):
  - Section 1 (`lines 55–63`, , ): `discreteAppellF4₁`,
    `discreteAppellF4₂`, and non-pole bridges.
  - Section 2 (`lines 146–175`): `(0,0)`, `(1,0)`, `(0,1)`, `(1,1)` reductions and splitting.
  - Section 2 (`lines 186–205`) and Section 6 (`line 632`): positive convergence for
    `(0,0)` / `0` and terminating parameters, and divergence counterexamples.
  - Section 6 (`lines 639–650`): `k = 0` and `k = 1` reductions of `discreteAppellF4₂`.

## Formalization Notes

* Section 2 (`lines 186–205`) and Section 6 (`line 632`) of `arXiv:2402.18931v2` claim absolute
  convergence on $\sqrt{|x|} + \sqrt{|y|} < 1$ for all $k, k_1, k_2 \in \mathbb{N}$ and
  $t, t_1, t_2 \in \mathbb{C}$. When $k_1 \ge 1$ and $t_1 \notin \mathbb{N}$ (or $k \ge 1$ and
  $t \notin \mathbb{N}$), $(-t_1)_{mk_1}$ grows super-exponentially, so non-terminating series
  diverge inside $\sqrt{|x|} + \sqrt{|y|} < 1$, witnessed by
  `not_summable_discreteAppellF4₁_at_half` and `not_summable_discreteAppellF4₂_at_half`.
* Section 6 (`lines 644–650`) omits the argument minus signs on the $k = 1$ reduction of
  $\mathcal{F}_4^{(2)}$, writing `; x, y)` rather than `; -x, -y)`. The corrected identity is
  `discreteAppellF4₂_one_eq_kampeDeFeriet`, refuted in unnegated form inside Horn's domain by
  `discreteAppellF4₂_one_ne_kampeDeFeriet_at_quarter`.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_18931

open Hypergeometric

open Complex Finset Polynomial
open scoped Nat Topology

/-! ### 1. Standing Non-Pole Bridges -/

/-- If `c.re ≠ -(n : ℝ)` for every `n : ℕ`, then `c + (n : ℂ) ≠ 0` for every `n : ℕ`. -/
theorem re_ne_neg_nat_add_ne_zero {c : ℂ} (hc : ∀ n : ℕ, c.re ≠ -(n : ℝ)) (n : ℕ) :
    c + (n : ℂ) ≠ 0 := by
  intro h
  have hre : c.re + (n : ℝ) = 0 := by
    simpa only [Complex.add_re, Complex.natCast_re, Complex.zero_re] using congrArg Complex.re h
  exact hc n (by linarith)

/-- If `c + (n : ℂ) ≠ 0` for every `n : ℕ`, then `(ascPochhammer ℂ m).eval c ≠ 0` for all `m`. -/
theorem ascPochhammer_eval_ne_zero_of_add_ne_zero {c : ℂ} (hc : ∀ n : ℕ, c + (n : ℂ) ≠ 0)
    (m : ℕ) : (ascPochhammer ℂ m).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, _, hkc⟩
  exact hc k (by linear_combination hkc)

/-- If `c.re ≠ -(n : ℝ)` for all `n : ℕ`, then `(ascPochhammer ℂ m).eval c ≠ 0` for all `m`. -/
theorem ascPochhammer_eval_ne_zero_of_re_ne_neg_nat {c : ℂ} (hc : ∀ n : ℕ, c.re ≠ -(n : ℝ))
    (m : ℕ) : (ascPochhammer ℂ m).eval c ≠ 0 :=
  ascPochhammer_eval_ne_zero_of_add_ne_zero (re_ne_neg_nat_add_ne_zero hc) m

/-! ### 2. Discrete Appell Functions `F₄⁽¹⁾` and `F₄⁽²⁾` -/

/-- Multi-index `(m, n)` coefficient of the first discrete Appell function `F₄⁽¹⁾`. -/
@[expose] def discreteAppellF4₁Coeff (a b c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ m n : ℕ) : ℂ :=
  ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ (m + n)).eval b *
      ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
      ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂))) /
    ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ * ((m ! : ℂ) * (n ! : ℂ)))

/-- Definitional expansion of `Papers.arxiv_2402_18931.discreteAppellF4₁Coeff`. -/
theorem discreteAppellF4₁Coeff_def (a b c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ m n : ℕ) :
    discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k₁ k₂ m n =
      ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ (m + n)).eval b *
          ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
          ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂))) /
        ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ * ((m ! : ℂ) * (n ! : ℂ))) :=
  rfl

/-- Constant-term normalization `discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k₁ k₂ 0 0 = 1`. -/
@[simp, grind =]
theorem discreteAppellF4₁Coeff_zero_zero (a b c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) :
    discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k₁ k₂ 0 0 = 1 := by
  simp [discreteAppellF4₁Coeff_def]

/-- Upper-parameter symmetry `a ↔ b` for `Papers.arxiv_2402_18931.discreteAppellF4₁Coeff`. -/
theorem discreteAppellF4₁Coeff_symm (a b c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ m n : ℕ) :
    discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k₁ k₂ m n =
      discreteAppellF4₁Coeff b a c₁ c₂ t₁ t₂ k₁ k₂ m n := by
  simp only [discreteAppellF4₁Coeff_def, mul_comm ((ascPochhammer ℂ (m + n)).eval a)]

/-- Formal bivariate power series in `MvPowerSeries (Fin 2) ℂ` for `F₄⁽¹⁾`. -/
@[expose] def discreteAppellF4₁Series (a b c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) : MvPowerSeries (Fin 2) ℂ :=
  fun nu ↦ discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k₁ k₂ (nu 0) (nu 1)

/-- Definitional expansion of `Papers.arxiv_2402_18931.discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_def (a b c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) :
    discreteAppellF4₁Series a b c₁ c₂ t₁ t₂ k₁ k₂ =
      fun nu ↦ discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k₁ k₂ (nu 0) (nu 1) :=
  rfl

/-- Coefficient extraction for `Papers.arxiv_2402_18931.discreteAppellF4₁Series`. -/
@[simp, grind =]
theorem coeff_discreteAppellF4₁Series (a b c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (nu : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff nu (discreteAppellF4₁Series a b c₁ c₂ t₁ t₂ k₁ k₂) =
      discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k₁ k₂ (nu 0) (nu 1) :=
  rfl

/-- Constant coefficient of `Papers.arxiv_2402_18931.discreteAppellF4₁Series` equals `1`. -/
@[simp, grind =]
theorem constantCoeff_discreteAppellF4₁Series (a b c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) :
    MvPowerSeries.constantCoeff (discreteAppellF4₁Series a b c₁ c₂ t₁ t₂ k₁ k₂) = 1 := by
  simp [← MvPowerSeries.coeff_zero_eq_constantCoeff]

/-- Upper-parameter symmetry `a ↔ b` for `Papers.arxiv_2402_18931.discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_symm (a b c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) :
    discreteAppellF4₁Series a b c₁ c₂ t₁ t₂ k₁ k₂ =
      discreteAppellF4₁Series b a c₁ c₂ t₁ t₂ k₁ k₂ := by
  ext nu; exact discreteAppellF4₁Coeff_symm a b c₁ c₂ t₁ t₂ k₁ k₂ (nu 0) (nu 1)

/-- Complex bivariate series defining the first discrete Appell function `F₄⁽¹⁾`. -/
@[expose] def discreteAppellF4₁ (a b c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) : ℂ :=
  ∑' mn : ℕ × ℕ, discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k₁ k₂ mn.1 mn.2 * x ^ mn.1 * y ^ mn.2

/-- Definitional expansion of `Papers.arxiv_2402_18931.discreteAppellF4₁`. -/
theorem discreteAppellF4₁_def (a b c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) :
    discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂ x y =
      ∑' mn : ℕ × ℕ,
        discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k₁ k₂ mn.1 mn.2 * x ^ mn.1 * y ^ mn.2 :=
  rfl

private lemma tsum_bivariate_zero_zero (c : ℕ → ℕ → ℂ) (hc : c 0 0 = 1) :
    (∑' mn : ℕ × ℕ, c mn.1 mn.2 * (0 : ℂ) ^ mn.1 * (0 : ℂ) ^ mn.2) = 1 := by
  rw [tsum_eq_single (0, 0)]
  · simp [hc]
  · rintro ⟨m, n⟩ hmn
    by_cases hm : m = 0
    · simp [zero_pow (fun hn ↦ hmn (Prod.ext hm hn))]
    · simp [zero_pow hm]

/-- Origin evaluation `discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂ 0 0 = 1`. -/
@[simp, grind =]
theorem discreteAppellF4₁_zero_zero (a b c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) :
    discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂ 0 0 = 1 :=
  tsum_bivariate_zero_zero _ (discreteAppellF4₁Coeff_zero_zero a b c₁ c₂ t₁ t₂ k₁ k₂)

/-- Upper-parameter symmetry `a ↔ b` for `Papers.arxiv_2402_18931.discreteAppellF4₁`. -/
theorem discreteAppellF4₁_symm (a b c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) :
    discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂ x y =
      discreteAppellF4₁ b a c₁ c₂ t₁ t₂ k₁ k₂ x y := by
  simp only [discreteAppellF4₁_def, discreteAppellF4₁Coeff_symm a b]

/-- Coordinate-swap symmetry `(c₁, t₁, k₁, x) ↔ (c₂, t₂, k₂, y)` for `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_swap (a b c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) :
    discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂ x y =
      discreteAppellF4₁ a b c₂ c₁ t₂ t₁ k₂ k₁ y x := by
  rw [discreteAppellF4₁_def, discreteAppellF4₁_def, ← (Equiv.prodComm ℕ ℕ).tsum_eq]
  refine tsum_congr fun ⟨m, n⟩ ↦ ?_
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, discreteAppellF4₁Coeff_def,
    add_comm n m]
  ring

/-- Multi-index `(m, n)` coefficient of the second discrete Appell function `F₄⁽²⁾`. -/
@[expose] def discreteAppellF4₂Coeff (a b c₁ c₂ t : ℂ) (k m n : ℕ) : ℂ :=
  ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ (m + n)).eval b *
      ((-1 : ℂ) ^ ((m + n) * k) * (ascPochhammer ℂ ((m + n) * k)).eval (-t))) /
    ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ * ((m ! : ℂ) * (n ! : ℂ)))

/-- Definitional expansion of `Papers.arxiv_2402_18931.discreteAppellF4₂Coeff`. -/
theorem discreteAppellF4₂Coeff_def (a b c₁ c₂ t : ℂ) (k m n : ℕ) :
    discreteAppellF4₂Coeff a b c₁ c₂ t k m n =
      ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ (m + n)).eval b *
          ((-1 : ℂ) ^ ((m + n) * k) * (ascPochhammer ℂ ((m + n) * k)).eval (-t))) /
        ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ * ((m ! : ℂ) * (n ! : ℂ))) :=
  rfl

/-- Constant-term normalization `discreteAppellF4₂Coeff a b c₁ c₂ t k 0 0 = 1`. -/
@[simp, grind =]
theorem discreteAppellF4₂Coeff_zero_zero (a b c₁ c₂ t : ℂ) (k : ℕ) :
    discreteAppellF4₂Coeff a b c₁ c₂ t k 0 0 = 1 := by
  simp [discreteAppellF4₂Coeff_def]

/-- Upper-parameter symmetry `a ↔ b` for `Papers.arxiv_2402_18931.discreteAppellF4₂Coeff`. -/
theorem discreteAppellF4₂Coeff_symm (a b c₁ c₂ t : ℂ) (k m n : ℕ) :
    discreteAppellF4₂Coeff a b c₁ c₂ t k m n = discreteAppellF4₂Coeff b a c₁ c₂ t k m n := by
  simp only [discreteAppellF4₂Coeff_def, mul_comm ((ascPochhammer ℂ (m + n)).eval a)]

/-- Formal bivariate power series in `MvPowerSeries (Fin 2) ℂ` for `F₄⁽²⁾`. -/
@[expose] def discreteAppellF4₂Series (a b c₁ c₂ t : ℂ) (k : ℕ) : MvPowerSeries (Fin 2) ℂ :=
  fun nu ↦ discreteAppellF4₂Coeff a b c₁ c₂ t k (nu 0) (nu 1)

/-- Definitional expansion of `Papers.arxiv_2402_18931.discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_def (a b c₁ c₂ t : ℂ) (k : ℕ) :
    discreteAppellF4₂Series a b c₁ c₂ t k =
      fun nu ↦ discreteAppellF4₂Coeff a b c₁ c₂ t k (nu 0) (nu 1) :=
  rfl

/-- Coefficient extraction for `Papers.arxiv_2402_18931.discreteAppellF4₂Series`. -/
@[simp, grind =]
theorem coeff_discreteAppellF4₂Series (a b c₁ c₂ t : ℂ) (k : ℕ) (nu : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff nu (discreteAppellF4₂Series a b c₁ c₂ t k) =
      discreteAppellF4₂Coeff a b c₁ c₂ t k (nu 0) (nu 1) :=
  rfl

/-- Constant coefficient of `Papers.arxiv_2402_18931.discreteAppellF4₂Series` equals `1`. -/
@[simp, grind =]
theorem constantCoeff_discreteAppellF4₂Series (a b c₁ c₂ t : ℂ) (k : ℕ) :
    MvPowerSeries.constantCoeff (discreteAppellF4₂Series a b c₁ c₂ t k) = 1 := by
  simp [← MvPowerSeries.coeff_zero_eq_constantCoeff]

/-- Upper-parameter symmetry `a ↔ b` for `Papers.arxiv_2402_18931.discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_symm (a b c₁ c₂ t : ℂ) (k : ℕ) :
    discreteAppellF4₂Series a b c₁ c₂ t k = discreteAppellF4₂Series b a c₁ c₂ t k := by
  ext nu; exact discreteAppellF4₂Coeff_symm a b c₁ c₂ t k (nu 0) (nu 1)

/-- Complex bivariate series defining the second discrete Appell function `F₄⁽²⁾`. -/
@[expose] def discreteAppellF4₂ (a b c₁ c₂ t : ℂ) (k : ℕ) (x y : ℂ) : ℂ :=
  ∑' mn : ℕ × ℕ, discreteAppellF4₂Coeff a b c₁ c₂ t k mn.1 mn.2 * x ^ mn.1 * y ^ mn.2

/-- Definitional expansion of `Papers.arxiv_2402_18931.discreteAppellF4₂`. -/
theorem discreteAppellF4₂_def (a b c₁ c₂ t : ℂ) (k : ℕ) (x y : ℂ) :
    discreteAppellF4₂ a b c₁ c₂ t k x y =
      ∑' mn : ℕ × ℕ, discreteAppellF4₂Coeff a b c₁ c₂ t k mn.1 mn.2 * x ^ mn.1 * y ^ mn.2 :=
  rfl

/-- Origin evaluation `discreteAppellF4₂ a b c₁ c₂ t k 0 0 = 1`. -/
@[simp, grind =]
theorem discreteAppellF4₂_zero_zero (a b c₁ c₂ t : ℂ) (k : ℕ) :
    discreteAppellF4₂ a b c₁ c₂ t k 0 0 = 1 :=
  tsum_bivariate_zero_zero _ (discreteAppellF4₂Coeff_zero_zero a b c₁ c₂ t k)

/-- Upper-parameter symmetry `a ↔ b` for `Papers.arxiv_2402_18931.discreteAppellF4₂`. -/
theorem discreteAppellF4₂_symm (a b c₁ c₂ t : ℂ) (k : ℕ) (x y : ℂ) :
    discreteAppellF4₂ a b c₁ c₂ t k x y = discreteAppellF4₂ b a c₁ c₂ t k x y := by
  simp only [discreteAppellF4₂_def, discreteAppellF4₂Coeff_symm a b]

/-- Coordinate-swap symmetry `(c₁, x) ↔ (c₂, y)` for `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_swap (a b c₁ c₂ t : ℂ) (k : ℕ) (x y : ℂ) :
    discreteAppellF4₂ a b c₁ c₂ t k x y = discreteAppellF4₂ a b c₂ c₁ t k y x := by
  rw [discreteAppellF4₂_def, discreteAppellF4₂_def, ← (Equiv.prodComm ℕ ℕ).tsum_eq]
  refine tsum_congr fun ⟨m, n⟩ ↦ ?_
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, discreteAppellF4₂Coeff_def,
    add_comm n m]
  ring

/-! ### 3. Coefficient Step-Shift and Parameter-Shift Identities -/

private lemma ascPochhammer_eval_add (p q : ℕ) (u : ℂ) :
    (ascPochhammer ℂ (p + q)).eval u =
      (ascPochhammer ℂ p).eval u * (ascPochhammer ℂ q).eval (u + p) := by
  rw [← ascPochhammer_mul, eval_mul, eval_comp, eval_add, eval_X, eval_natCast]

private lemma ascPochhammer_succ_left_eval (p : ℕ) (u : ℂ) :
    (ascPochhammer ℂ (p + 1)).eval u = u * (ascPochhammer ℂ p).eval (u + 1) := by
  rw [ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one]

private lemma neg_one_pow_ascPochhammer_shift (k p : ℕ) (t : ℂ) :
    (-1 : ℂ) ^ ((p + 1) * k) * (ascPochhammer ℂ ((p + 1) * k)).eval (-t) =
      ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t)) *
        ((-1 : ℂ) ^ (p * k) * (ascPochhammer ℂ (p * k)).eval (-(t - k))) := by
  rw [add_mul, one_mul, add_comm (p * k) k, pow_add, ascPochhammer_eval_add,
    show -(t - (k : ℂ)) = -t + (k : ℂ) by ring]
  ring

private lemma pochBivDen_succ_left (c₁ c₂ : ℂ) (m n : ℕ) :
    (ascPochhammer ℂ (m + 1)).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (((m + 1)! : ℂ) * (n ! : ℂ)) =
      ((m + 1 : ℂ) * (c₁ + m)) * ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        ((m ! : ℂ) * (n ! : ℂ))) := by
  rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]; ring

private lemma pochBivDen_succ_right (c₁ c₂ : ℂ) (m n : ℕ) :
    (ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ (n + 1)).eval c₂ *
        ((m ! : ℂ) * ((n + 1)! : ℂ)) =
      ((n + 1 : ℂ) * (c₂ + n)) * ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        ((m ! : ℂ) * (n ! : ℂ))) := by
  rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]; ring

private lemma pochBivDen_succ_left_shift (c₁ c₂ : ℂ) (m n : ℕ) :
    (ascPochhammer ℂ (m + 1)).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (((m + 1)! : ℂ) * (n ! : ℂ)) =
      ((m + 1 : ℂ) * c₁) * ((ascPochhammer ℂ m).eval (c₁ + 1) * (ascPochhammer ℂ n).eval c₂ *
        ((m ! : ℂ) * (n ! : ℂ))) := by
  rw [ascPochhammer_succ_left_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]; ring

private lemma pochBivDen_succ_right_shift (c₁ c₂ : ℂ) (m n : ℕ) :
    (ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ (n + 1)).eval c₂ *
        ((m ! : ℂ) * ((n + 1)! : ℂ)) =
      ((n + 1 : ℂ) * c₂) * ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval (c₂ + 1) *
        ((m ! : ℂ) * (n ! : ℂ))) := by
  rw [ascPochhammer_succ_left_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]; ring

private lemma mul_div_eq_mul_div_of_mul_eq {α β γ δ : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hden : α * δ = β * γ) (N : ℂ) : β * (N / δ) = α * (N / γ) := by
  rw [mul_div_assoc', mul_div_assoc', ← mul_div_mul_left (β * N) δ hα, hden,
    show α * (β * N) = β * (α * N) by ring, mul_div_mul_left _ _ hβ]

private lemma discreteTheta_const_mul_neg_one_pow_ascPochhammer (A : ℂ) (k : ℕ) (t : ℂ) :
    DiscreteDiff.discreteTheta
        (fun s ↦ A * ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-s))) t =
      (k : ℂ) * (A * ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t))) := by
  rw [DiscreteDiff.discreteTheta_const_mul]; dsimp only
  rw [DiscreteDiff.discreteTheta_neg_one_pow_ascPochhammer]; ring

/-- Left index step identity for `discreteAppellF4₁Coeff` at fixed parameters. -/
theorem discreteAppellF4₁Coeff_succ_left (a b : ℂ) {c₁ : ℂ} (c₂ t₁ t₂ : ℂ)
    (k₁ k₂ m n : ℕ) (hc₁ : c₁ + (m : ℂ) ≠ 0) :
    (m + 1 : ℂ) * (c₁ + m) * discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k₁ k₂ (m + 1) n =
      (a + m + n) * (b + m + n) * ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁)) *
        discreteAppellF4₁Coeff a b c₁ c₂ (t₁ - k₁) t₂ k₁ k₂ m n := by
  rw [discreteAppellF4₁Coeff_def, discreteAppellF4₁Coeff_def, pochBivDen_succ_left,
    mul_div_assoc', mul_div_mul_left _ _ (mul_ne_zero (Nat.cast_add_one_ne_zero m) hc₁),
    mul_div_assoc']
  congr 1; rw [Nat.add_right_comm m 1 n, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
    neg_one_pow_ascPochhammer_shift, Nat.cast_add]; ring

/-- Right index step identity for `discreteAppellF4₁Coeff` at fixed parameters. -/
theorem discreteAppellF4₁Coeff_succ_right (a b c₁ : ℂ) {c₂ : ℂ} (t₁ t₂ : ℂ)
    (k₁ k₂ m n : ℕ) (hc₂ : c₂ + (n : ℂ) ≠ 0) :
    (n + 1 : ℂ) * (c₂ + n) * discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k₁ k₂ m (n + 1) =
      (a + m + n) * (b + m + n) * ((-1 : ℂ) ^ k₂ * (ascPochhammer ℂ k₂).eval (-t₂)) *
        discreteAppellF4₁Coeff a b c₁ c₂ t₁ (t₂ - k₂) k₁ k₂ m n := by
  rw [discreteAppellF4₁Coeff_def, discreteAppellF4₁Coeff_def, pochBivDen_succ_right,
    mul_div_assoc', mul_div_mul_left _ _ (mul_ne_zero (Nat.cast_add_one_ne_zero n) hc₂),
    mul_div_assoc']
  congr 1; rw [← add_assoc m n 1, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
    neg_one_pow_ascPochhammer_shift, Nat.cast_add]; ring

/-- Left index step identity for `discreteAppellF4₁Coeff` with shifted `a + 1, b + 1, c₁ + 1`. -/
theorem discreteAppellF4₁Coeff_succ_left_shift (a b : ℂ) {c₁ : ℂ} (c₂ t₁ t₂ : ℂ)
    (k₁ k₂ m n : ℕ) (hc₁ : c₁ ≠ 0) :
    (m + 1 : ℂ) * c₁ * discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k₁ k₂ (m + 1) n =
      a * b * ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁)) *
        discreteAppellF4₁Coeff (a + 1) (b + 1) (c₁ + 1) c₂ (t₁ - k₁) t₂ k₁ k₂ m n := by
  rw [discreteAppellF4₁Coeff_def, discreteAppellF4₁Coeff_def, pochBivDen_succ_left_shift,
    mul_div_assoc', mul_div_mul_left _ _ (mul_ne_zero (Nat.cast_add_one_ne_zero m) hc₁),
    mul_div_assoc']
  congr 1; rw [Nat.add_right_comm m 1 n, ascPochhammer_succ_left_eval,
    ascPochhammer_succ_left_eval, neg_one_pow_ascPochhammer_shift]; ring

/-- Right index step identity for `discreteAppellF4₁Coeff` with shifted `a + 1, b + 1, c₂ + 1`. -/
theorem discreteAppellF4₁Coeff_succ_right_shift (a b c₁ : ℂ) {c₂ : ℂ} (t₁ t₂ : ℂ)
    (k₁ k₂ m n : ℕ) (hc₂ : c₂ ≠ 0) :
    (n + 1 : ℂ) * c₂ * discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k₁ k₂ m (n + 1) =
      a * b * ((-1 : ℂ) ^ k₂ * (ascPochhammer ℂ k₂).eval (-t₂)) *
        discreteAppellF4₁Coeff (a + 1) (b + 1) c₁ (c₂ + 1) t₁ (t₂ - k₂) k₁ k₂ m n := by
  rw [discreteAppellF4₁Coeff_def, discreteAppellF4₁Coeff_def, pochBivDen_succ_right_shift,
    mul_div_assoc', mul_div_mul_left _ _ (mul_ne_zero (Nat.cast_add_one_ne_zero n) hc₂),
    mul_div_assoc']
  congr 1; rw [← add_assoc m n 1, ascPochhammer_succ_left_eval, ascPochhammer_succ_left_eval,
    neg_one_pow_ascPochhammer_shift]; ring

/-- Contiguous `a ↦ a + 1` relation for `discreteAppellF4₁Coeff`. -/
theorem discreteAppellF4₁Coeff_a_add_one (a b c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ m n : ℕ) :
    a * discreteAppellF4₁Coeff (a + 1) b c₁ c₂ t₁ t₂ k₁ k₂ m n =
      (a + m + n) * discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k₁ k₂ m n := by
  simp only [discreteAppellF4₁Coeff_def, mul_div_assoc']
  congr 1
  have h := (ascPochhammer_succ_left_eval (m + n) a).symm.trans (ascPochhammer_succ_eval (m + n) a)
  rw [Nat.cast_add] at h
  linear_combination (ascPochhammer ℂ (m + n)).eval b *
    ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
    ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂)) * h

/-- Contiguous `a ↦ a - 1` relation for `discreteAppellF4₁Coeff`. -/
theorem discreteAppellF4₁Coeff_a_sub_one (a b c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ m n : ℕ) :
    (a - 1) * discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k₁ k₂ m n =
      (a + m + n - 1) * discreteAppellF4₁Coeff (a - 1) b c₁ c₂ t₁ t₂ k₁ k₂ m n := by
  simpa only [sub_add_cancel, sub_add_eq_add_sub] using
    discreteAppellF4₁Coeff_a_add_one (a - 1) b c₁ c₂ t₁ t₂ k₁ k₂ m n

/-- Contiguous `b ↦ b + 1` relation for `discreteAppellF4₁Coeff`. -/
theorem discreteAppellF4₁Coeff_b_add_one (a b c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ m n : ℕ) :
    b * discreteAppellF4₁Coeff a (b + 1) c₁ c₂ t₁ t₂ k₁ k₂ m n =
      (b + m + n) * discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k₁ k₂ m n := by
  rw [discreteAppellF4₁Coeff_symm a (b + 1), discreteAppellF4₁Coeff_symm a b]
  exact discreteAppellF4₁Coeff_a_add_one b a c₁ c₂ t₁ t₂ k₁ k₂ m n

/-- Contiguous `b ↦ b - 1` relation for `discreteAppellF4₁Coeff`. -/
theorem discreteAppellF4₁Coeff_b_sub_one (a b c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ m n : ℕ) :
    (b - 1) * discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k₁ k₂ m n =
      (b + m + n - 1) * discreteAppellF4₁Coeff a (b - 1) c₁ c₂ t₁ t₂ k₁ k₂ m n := by
  simpa only [sub_add_cancel, sub_add_eq_add_sub] using
    discreteAppellF4₁Coeff_b_add_one a (b - 1) c₁ c₂ t₁ t₂ k₁ k₂ m n

/-- Contiguous `c₁ ↦ c₁ + 1` relation for `discreteAppellF4₁Coeff`. -/
theorem discreteAppellF4₁Coeff_c₁_add_one (a b : ℂ) {c₁ : ℂ} (c₂ t₁ t₂ : ℂ)
    (k₁ k₂ m n : ℕ) (hc₁ : c₁ ≠ 0) (hc₁m : c₁ + (m : ℂ) ≠ 0) :
    (c₁ + m) * discreteAppellF4₁Coeff a b (c₁ + 1) c₂ t₁ t₂ k₁ k₂ m n =
      c₁ * discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k₁ k₂ m n := by
  refine mul_div_eq_mul_div_of_mul_eq hc₁ hc₁m ?_ _
  have h := (ascPochhammer_succ_left_eval m c₁).symm.trans (ascPochhammer_succ_eval m c₁)
  linear_combination (ascPochhammer ℂ n).eval c₂ * ((m ! : ℂ) * (n ! : ℂ)) * h

/-- Contiguous `c₁ ↦ c₁ - 1` relation for `discreteAppellF4₁Coeff`. -/
theorem discreteAppellF4₁Coeff_c₁_sub_one (a b : ℂ) {c₁ : ℂ} (c₂ t₁ t₂ : ℂ)
    (k₁ k₂ m n : ℕ) (hc₁ : c₁ - 1 ≠ 0) (hc₁m : c₁ + (m : ℂ) - 1 ≠ 0) :
    (c₁ - 1) * discreteAppellF4₁Coeff a b (c₁ - 1) c₂ t₁ t₂ k₁ k₂ m n =
      (c₁ + m - 1) * discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k₁ k₂ m n := by
  simpa only [sub_add_cancel, sub_add_eq_add_sub] using
    (discreteAppellF4₁Coeff_c₁_add_one a b (c₁ := c₁ - 1) c₂ t₁ t₂ k₁ k₂ m n hc₁
      (by simpa only [sub_add_eq_add_sub] using hc₁m)).symm

/-- Contiguous `c₂ ↦ c₂ + 1` relation for `discreteAppellF4₁Coeff`. -/
theorem discreteAppellF4₁Coeff_c₂_add_one (a b c₁ : ℂ) {c₂ : ℂ} (t₁ t₂ : ℂ)
    (k₁ k₂ m n : ℕ) (hc₂ : c₂ ≠ 0) (hc₂n : c₂ + (n : ℂ) ≠ 0) :
    (c₂ + n) * discreteAppellF4₁Coeff a b c₁ (c₂ + 1) t₁ t₂ k₁ k₂ m n =
      c₂ * discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k₁ k₂ m n := by
  refine mul_div_eq_mul_div_of_mul_eq hc₂ hc₂n ?_ _
  have h := (ascPochhammer_succ_left_eval n c₂).symm.trans (ascPochhammer_succ_eval n c₂)
  linear_combination (ascPochhammer ℂ m).eval c₁ * ((m ! : ℂ) * (n ! : ℂ)) * h

/-- Contiguous `c₂ ↦ c₂ - 1` relation for `discreteAppellF4₁Coeff`. -/
theorem discreteAppellF4₁Coeff_c₂_sub_one (a b c₁ : ℂ) {c₂ : ℂ} (t₁ t₂ : ℂ)
    (k₁ k₂ m n : ℕ) (hc₂ : c₂ - 1 ≠ 0) (hc₂n : c₂ + (n : ℂ) - 1 ≠ 0) :
    (c₂ - 1) * discreteAppellF4₁Coeff a b c₁ (c₂ - 1) t₁ t₂ k₁ k₂ m n =
      (c₂ + n - 1) * discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k₁ k₂ m n := by
  simpa only [sub_add_cancel, sub_add_eq_add_sub] using
    (discreteAppellF4₁Coeff_c₂_add_one a b c₁ (c₂ := c₂ - 1) t₁ t₂ k₁ k₂ m n hc₂
      (by simpa only [sub_add_eq_add_sub] using hc₂n)).symm

/-- Eigen-relation for `DiscreteDiff.discreteTheta` in `t₁` on `discreteAppellF4₁Coeff`. -/
theorem discreteTheta_discreteAppellF4₁Coeff_fst (a b c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ m n : ℕ) :
    DiscreteDiff.discreteTheta (fun s ↦ discreteAppellF4₁Coeff a b c₁ c₂ s t₂ k₁ k₂ m n) t₁ =
      (m * k₁ : ℂ) * discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k₁ k₂ m n := by
  have hfn : (fun s ↦ discreteAppellF4₁Coeff a b c₁ c₂ s t₂ k₁ k₂ m n) = fun s ↦
      (((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ (m + n)).eval b *
        ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂))) /
        ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ * ((m ! : ℂ) * (n ! : ℂ)))) *
        ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-s)) := by
    ext s; rw [discreteAppellF4₁Coeff_def]; ring
  rw [hfn, discreteTheta_const_mul_neg_one_pow_ascPochhammer, discreteAppellF4₁Coeff_def]
  push_cast; ring

/-- Eigen-relation for `DiscreteDiff.discreteTheta` in `t₂` on `discreteAppellF4₁Coeff`. -/
theorem discreteTheta_discreteAppellF4₁Coeff_snd (a b c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ m n : ℕ) :
    DiscreteDiff.discreteTheta (fun s ↦ discreteAppellF4₁Coeff a b c₁ c₂ t₁ s k₁ k₂ m n) t₂ =
      (n * k₂ : ℂ) * discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k₁ k₂ m n := by
  have hfn : (fun s ↦ discreteAppellF4₁Coeff a b c₁ c₂ t₁ s k₁ k₂ m n) = fun s ↦
      (((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ (m + n)).eval b *
        ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁))) /
        ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ * ((m ! : ℂ) * (n ! : ℂ)))) *
        ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-s)) := by
    ext s; rw [discreteAppellF4₁Coeff_def]; ring
  rw [hfn, discreteTheta_const_mul_neg_one_pow_ascPochhammer, discreteAppellF4₁Coeff_def]
  push_cast; ring

/-- Left index step identity for `discreteAppellF4₂Coeff` at fixed parameters. -/
theorem discreteAppellF4₂Coeff_succ_left (a b : ℂ) {c₁ : ℂ} (c₂ t : ℂ)
    (k m n : ℕ) (hc₁ : c₁ + (m : ℂ) ≠ 0) :
    (m + 1 : ℂ) * (c₁ + m) * discreteAppellF4₂Coeff a b c₁ c₂ t k (m + 1) n =
      (a + m + n) * (b + m + n) * ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t)) *
        discreteAppellF4₂Coeff a b c₁ c₂ (t - k) k m n := by
  rw [discreteAppellF4₂Coeff_def, discreteAppellF4₂Coeff_def, pochBivDen_succ_left,
    mul_div_assoc', mul_div_mul_left _ _ (mul_ne_zero (Nat.cast_add_one_ne_zero m) hc₁),
    mul_div_assoc']
  congr 1; rw [Nat.add_right_comm m 1 n, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
    neg_one_pow_ascPochhammer_shift, Nat.cast_add]; ring

/-- Right index step identity for `discreteAppellF4₂Coeff` at fixed parameters. -/
theorem discreteAppellF4₂Coeff_succ_right (a b c₁ : ℂ) {c₂ : ℂ} (t : ℂ)
    (k m n : ℕ) (hc₂ : c₂ + (n : ℂ) ≠ 0) :
    (n + 1 : ℂ) * (c₂ + n) * discreteAppellF4₂Coeff a b c₁ c₂ t k m (n + 1) =
      (a + m + n) * (b + m + n) * ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t)) *
        discreteAppellF4₂Coeff a b c₁ c₂ (t - k) k m n := by
  rw [discreteAppellF4₂Coeff_def, discreteAppellF4₂Coeff_def, pochBivDen_succ_right,
    mul_div_assoc', mul_div_mul_left _ _ (mul_ne_zero (Nat.cast_add_one_ne_zero n) hc₂),
    mul_div_assoc']
  congr 1; rw [← add_assoc m n 1, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
    neg_one_pow_ascPochhammer_shift, Nat.cast_add]; ring

/-- Left index step identity for `discreteAppellF4₂Coeff` with shifted `a + 1, b + 1, c₁ + 1`. -/
theorem discreteAppellF4₂Coeff_succ_left_shift (a b : ℂ) {c₁ : ℂ} (c₂ t : ℂ)
    (k m n : ℕ) (hc₁ : c₁ ≠ 0) :
    (m + 1 : ℂ) * c₁ * discreteAppellF4₂Coeff a b c₁ c₂ t k (m + 1) n =
      a * b * ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t)) *
        discreteAppellF4₂Coeff (a + 1) (b + 1) (c₁ + 1) c₂ (t - k) k m n := by
  rw [discreteAppellF4₂Coeff_def, discreteAppellF4₂Coeff_def, pochBivDen_succ_left_shift,
    mul_div_assoc', mul_div_mul_left _ _ (mul_ne_zero (Nat.cast_add_one_ne_zero m) hc₁),
    mul_div_assoc']
  congr 1; rw [Nat.add_right_comm m 1 n, ascPochhammer_succ_left_eval,
    ascPochhammer_succ_left_eval, neg_one_pow_ascPochhammer_shift]; ring

/-- Right index step identity for `discreteAppellF4₂Coeff` with shifted `a + 1, b + 1, c₂ + 1`. -/
theorem discreteAppellF4₂Coeff_succ_right_shift (a b c₁ : ℂ) {c₂ : ℂ} (t : ℂ)
    (k m n : ℕ) (hc₂ : c₂ ≠ 0) :
    (n + 1 : ℂ) * c₂ * discreteAppellF4₂Coeff a b c₁ c₂ t k m (n + 1) =
      a * b * ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t)) *
        discreteAppellF4₂Coeff (a + 1) (b + 1) c₁ (c₂ + 1) (t - k) k m n := by
  rw [discreteAppellF4₂Coeff_def, discreteAppellF4₂Coeff_def, pochBivDen_succ_right_shift,
    mul_div_assoc', mul_div_mul_left _ _ (mul_ne_zero (Nat.cast_add_one_ne_zero n) hc₂),
    mul_div_assoc']
  congr 1; rw [← add_assoc m n 1, ascPochhammer_succ_left_eval, ascPochhammer_succ_left_eval,
    neg_one_pow_ascPochhammer_shift]; ring

/-- Contiguous `a ↦ a + 1` relation for `discreteAppellF4₂Coeff`. -/
theorem discreteAppellF4₂Coeff_a_add_one (a b c₁ c₂ t : ℂ) (k m n : ℕ) :
    a * discreteAppellF4₂Coeff (a + 1) b c₁ c₂ t k m n =
      (a + m + n) * discreteAppellF4₂Coeff a b c₁ c₂ t k m n := by
  simp only [discreteAppellF4₂Coeff_def, mul_div_assoc']
  congr 1
  have h := (ascPochhammer_succ_left_eval (m + n) a).symm.trans (ascPochhammer_succ_eval (m + n) a)
  rw [Nat.cast_add] at h
  linear_combination (ascPochhammer ℂ (m + n)).eval b *
    ((-1 : ℂ) ^ ((m + n) * k) * (ascPochhammer ℂ ((m + n) * k)).eval (-t)) * h

/-- Contiguous `a ↦ a - 1` relation for `discreteAppellF4₂Coeff`. -/
theorem discreteAppellF4₂Coeff_a_sub_one (a b c₁ c₂ t : ℂ) (k m n : ℕ) :
    (a - 1) * discreteAppellF4₂Coeff a b c₁ c₂ t k m n =
      (a + m + n - 1) * discreteAppellF4₂Coeff (a - 1) b c₁ c₂ t k m n := by
  simpa only [sub_add_cancel, sub_add_eq_add_sub] using
    discreteAppellF4₂Coeff_a_add_one (a - 1) b c₁ c₂ t k m n

/-- Contiguous `b ↦ b + 1` relation for `discreteAppellF4₂Coeff`. -/
theorem discreteAppellF4₂Coeff_b_add_one (a b c₁ c₂ t : ℂ) (k m n : ℕ) :
    b * discreteAppellF4₂Coeff a (b + 1) c₁ c₂ t k m n =
      (b + m + n) * discreteAppellF4₂Coeff a b c₁ c₂ t k m n := by
  rw [discreteAppellF4₂Coeff_symm a (b + 1), discreteAppellF4₂Coeff_symm a b]
  exact discreteAppellF4₂Coeff_a_add_one b a c₁ c₂ t k m n

/-- Contiguous `b ↦ b - 1` relation for `discreteAppellF4₂Coeff`. -/
theorem discreteAppellF4₂Coeff_b_sub_one (a b c₁ c₂ t : ℂ) (k m n : ℕ) :
    (b - 1) * discreteAppellF4₂Coeff a b c₁ c₂ t k m n =
      (b + m + n - 1) * discreteAppellF4₂Coeff a (b - 1) c₁ c₂ t k m n := by
  simpa only [sub_add_cancel, sub_add_eq_add_sub] using
    discreteAppellF4₂Coeff_b_add_one a (b - 1) c₁ c₂ t k m n

/-- Contiguous `c₁ ↦ c₁ + 1` relation for `discreteAppellF4₂Coeff`. -/
theorem discreteAppellF4₂Coeff_c₁_add_one (a b : ℂ) {c₁ : ℂ} (c₂ t : ℂ)
    (k m n : ℕ) (hc₁ : c₁ ≠ 0) (hc₁m : c₁ + (m : ℂ) ≠ 0) :
    (c₁ + m) * discreteAppellF4₂Coeff a b (c₁ + 1) c₂ t k m n =
      c₁ * discreteAppellF4₂Coeff a b c₁ c₂ t k m n := by
  refine mul_div_eq_mul_div_of_mul_eq hc₁ hc₁m ?_ _
  have h := (ascPochhammer_succ_left_eval m c₁).symm.trans (ascPochhammer_succ_eval m c₁)
  linear_combination (ascPochhammer ℂ n).eval c₂ * ((m ! : ℂ) * (n ! : ℂ)) * h

/-- Contiguous `c₁ ↦ c₁ - 1` relation for `discreteAppellF4₂Coeff`. -/
theorem discreteAppellF4₂Coeff_c₁_sub_one (a b : ℂ) {c₁ : ℂ} (c₂ t : ℂ)
    (k m n : ℕ) (hc₁ : c₁ - 1 ≠ 0) (hc₁m : c₁ + (m : ℂ) - 1 ≠ 0) :
    (c₁ - 1) * discreteAppellF4₂Coeff a b (c₁ - 1) c₂ t k m n =
      (c₁ + m - 1) * discreteAppellF4₂Coeff a b c₁ c₂ t k m n := by
  simpa only [sub_add_cancel, sub_add_eq_add_sub] using
    (discreteAppellF4₂Coeff_c₁_add_one a b (c₁ := c₁ - 1) c₂ t k m n hc₁
      (by simpa only [sub_add_eq_add_sub] using hc₁m)).symm

/-- Contiguous `c₂ ↦ c₂ + 1` relation for `discreteAppellF4₂Coeff`. -/
theorem discreteAppellF4₂Coeff_c₂_add_one (a b c₁ : ℂ) {c₂ : ℂ} (t : ℂ)
    (k m n : ℕ) (hc₂ : c₂ ≠ 0) (hc₂n : c₂ + (n : ℂ) ≠ 0) :
    (c₂ + n) * discreteAppellF4₂Coeff a b c₁ (c₂ + 1) t k m n =
      c₂ * discreteAppellF4₂Coeff a b c₁ c₂ t k m n := by
  refine mul_div_eq_mul_div_of_mul_eq hc₂ hc₂n ?_ _
  have h := (ascPochhammer_succ_left_eval n c₂).symm.trans (ascPochhammer_succ_eval n c₂)
  linear_combination (ascPochhammer ℂ m).eval c₁ * ((m ! : ℂ) * (n ! : ℂ)) * h

/-- Contiguous `c₂ ↦ c₂ - 1` relation for `discreteAppellF4₂Coeff`. -/
theorem discreteAppellF4₂Coeff_c₂_sub_one (a b c₁ : ℂ) {c₂ : ℂ} (t : ℂ)
    (k m n : ℕ) (hc₂ : c₂ - 1 ≠ 0) (hc₂n : c₂ + (n : ℂ) - 1 ≠ 0) :
    (c₂ - 1) * discreteAppellF4₂Coeff a b c₁ (c₂ - 1) t k m n =
      (c₂ + n - 1) * discreteAppellF4₂Coeff a b c₁ c₂ t k m n := by
  simpa only [sub_add_cancel, sub_add_eq_add_sub] using
    (discreteAppellF4₂Coeff_c₂_add_one a b c₁ (c₂ := c₂ - 1) t k m n hc₂
      (by simpa only [sub_add_eq_add_sub] using hc₂n)).symm

/-- Eigen-relation for `DiscreteDiff.discreteTheta` in `t` on `discreteAppellF4₂Coeff`. -/
theorem discreteTheta_discreteAppellF4₂Coeff (a b c₁ c₂ t : ℂ) (k m n : ℕ) :
    DiscreteDiff.discreteTheta (fun s ↦ discreteAppellF4₂Coeff a b c₁ c₂ s k m n) t =
      ((m + n) * k : ℂ) * discreteAppellF4₂Coeff a b c₁ c₂ t k m n := by
  have hfn : (fun s ↦ discreteAppellF4₂Coeff a b c₁ c₂ s k m n) = fun s ↦
      (((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ (m + n)).eval b) /
        ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ * ((m ! : ℂ) * (n ! : ℂ)))) *
        ((-1 : ℂ) ^ ((m + n) * k) * (ascPochhammer ℂ ((m + n) * k)).eval (-s)) := by
    ext s; rw [discreteAppellF4₂Coeff_def]; ring
  rw [hfn, discreteTheta_const_mul_neg_one_pow_ascPochhammer, discreteAppellF4₂Coeff_def]
  push_cast; ring

/-! ### 4. Special Cases and Pochhammer Splitting -/

/-- For `(k₁, k₂) = (0, 0)`, `discreteAppellF4₁Coeff` reduces to `appellF4Coeff`. -/
theorem discreteAppellF4₁Coeff_zero_zero_eq_appellF4Coeff (a b c₁ c₂ t₁ t₂ : ℂ) (m n : ℕ) :
    discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ 0 0 m n = appellF4Coeff a b c₁ c₂ m n := by
  simp [discreteAppellF4₁Coeff_def, appellF4Coeff_def]

/-- For `(k₁, k₂) = (0, 0)`, `discreteAppellF4₁Series` reduces to `appellF4Series`. -/
theorem discreteAppellF4₁Series_zero_zero (a b c₁ c₂ t₁ t₂ : ℂ) :
    discreteAppellF4₁Series a b c₁ c₂ t₁ t₂ 0 0 = appellF4Series a b c₁ c₂ := by
  ext nu; simp [discreteAppellF4₁Coeff_zero_zero_eq_appellF4Coeff]

/-- For `(k₁, k₂) = (0, 0)`, `discreteAppellF4₁` reduces to `appellF4`. -/
theorem discreteAppellF4₁_zero_zero_eq_appellF4 (a b c₁ c₂ t₁ t₂ x y : ℂ) :
    discreteAppellF4₁ a b c₁ c₂ t₁ t₂ 0 0 x y = appellF4 a b c₁ c₂ x y := by
  simp only [discreteAppellF4₁_def, appellF4_def, discreteAppellF4₁Coeff_zero_zero_eq_appellF4Coeff]

/-- Coefficient identity for `discreteAppellF4₁Coeff` at `(k₁, k₂) = (1, 0)`. -/
theorem discreteAppellF4₁Coeff_one_zero (a b c₁ c₂ t₁ t₂ : ℂ) (m n : ℕ) :
    discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ 1 0 m n =
      (-1 : ℂ) ^ m * kampeDeFerietCoeff ![a, b] ![-t₁] ![] ![] ![c₁] ![c₂] m n := by
  simp only [discreteAppellF4₁Coeff_def, kampeDeFerietCoeff_def, Fin.prod_univ_succ,
    Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, mul_one, mul_zero,
    pow_zero, ascPochhammer_zero, eval_one, one_mul]
  ring

/-- Coefficient extraction for `discreteAppellF4₁Series` at `(k₁, k₂) = (1, 0)`. -/
theorem coeff_discreteAppellF4₁Series_one_zero (a b c₁ c₂ t₁ t₂ : ℂ) (nu : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff nu (discreteAppellF4₁Series a b c₁ c₂ t₁ t₂ 1 0) =
      (-1 : ℂ) ^ (nu 0) *
        MvPowerSeries.coeff nu (kampeDeFerietSeries ![a, b] ![-t₁] ![] ![] ![c₁] ![c₂]) := by
  simpa only [coeff_discreteAppellF4₁Series, coeff_kampeDeFerietSeries] using
    discreteAppellF4₁Coeff_one_zero a b c₁ c₂ t₁ t₂ (nu 0) (nu 1)

/-- Reduction of `discreteAppellF4₁` at `(k₁, k₂) = (1, 0)` to `kampeDeFeriet`. -/
theorem discreteAppellF4₁_one_zero_eq_kampeDeFeriet (a b c₁ c₂ t₁ t₂ x y : ℂ) :
    discreteAppellF4₁ a b c₁ c₂ t₁ t₂ 1 0 x y =
      kampeDeFeriet ![a, b] ![-t₁] ![] ![] ![c₁] ![c₂] (-x) y := by
  rw [discreteAppellF4₁_def, kampeDeFeriet_def]
  refine tsum_congr fun ⟨m, n⟩ ↦ ?_
  rw [discreteAppellF4₁Coeff_one_zero, neg_eq_neg_one_mul x, mul_pow]; ring

/-- Coefficient identity for `discreteAppellF4₁Coeff` at `(k₁, k₂) = (0, 1)`. -/
theorem discreteAppellF4₁Coeff_zero_one (a b c₁ c₂ t₁ t₂ : ℂ) (m n : ℕ) :
    discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ 0 1 m n =
      (-1 : ℂ) ^ n * kampeDeFerietCoeff ![a, b] ![] ![-t₂] ![] ![c₁] ![c₂] m n := by
  simp only [discreteAppellF4₁Coeff_def, kampeDeFerietCoeff_def, Fin.prod_univ_succ,
    Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, mul_one, mul_zero,
    pow_zero, ascPochhammer_zero, eval_one, one_mul]
  ring

/-- Coefficient extraction for `discreteAppellF4₁Series` at `(k₁, k₂) = (0, 1)`. -/
theorem coeff_discreteAppellF4₁Series_zero_one (a b c₁ c₂ t₁ t₂ : ℂ) (nu : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff nu (discreteAppellF4₁Series a b c₁ c₂ t₁ t₂ 0 1) =
      (-1 : ℂ) ^ (nu 1) *
        MvPowerSeries.coeff nu (kampeDeFerietSeries ![a, b] ![] ![-t₂] ![] ![c₁] ![c₂]) := by
  simpa only [coeff_discreteAppellF4₁Series, coeff_kampeDeFerietSeries] using
    discreteAppellF4₁Coeff_zero_one a b c₁ c₂ t₁ t₂ (nu 0) (nu 1)

/-- Reduction of `discreteAppellF4₁` at `(k₁, k₂) = (0, 1)` to `kampeDeFeriet`. -/
theorem discreteAppellF4₁_zero_one_eq_kampeDeFeriet (a b c₁ c₂ t₁ t₂ x y : ℂ) :
    discreteAppellF4₁ a b c₁ c₂ t₁ t₂ 0 1 x y =
      kampeDeFeriet ![a, b] ![] ![-t₂] ![] ![c₁] ![c₂] x (-y) := by
  rw [discreteAppellF4₁_def, kampeDeFeriet_def]
  refine tsum_congr fun ⟨m, n⟩ ↦ ?_
  rw [discreteAppellF4₁Coeff_zero_one, neg_eq_neg_one_mul y, mul_pow]; ring

/-- Coefficient identity for `discreteAppellF4₁Coeff` at `(k₁, k₂) = (1, 1)`. -/
theorem discreteAppellF4₁Coeff_one_one (a b c₁ c₂ t₁ t₂ : ℂ) (m n : ℕ) :
    discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ 1 1 m n =
      (-1 : ℂ) ^ (m + n) * kampeDeFerietCoeff ![a, b] ![-t₁] ![-t₂] ![] ![c₁] ![c₂] m n := by
  simp only [discreteAppellF4₁Coeff_def, kampeDeFerietCoeff_def, Fin.prod_univ_succ,
    Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, mul_one, one_mul, pow_add]
  ring

/-- Coefficient extraction for `discreteAppellF4₁Series` at `(k₁, k₂) = (1, 1)`. -/
theorem coeff_discreteAppellF4₁Series_one_one (a b c₁ c₂ t₁ t₂ : ℂ) (nu : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff nu (discreteAppellF4₁Series a b c₁ c₂ t₁ t₂ 1 1) =
      (-1 : ℂ) ^ (nu 0 + nu 1) *
        MvPowerSeries.coeff nu (kampeDeFerietSeries ![a, b] ![-t₁] ![-t₂] ![] ![c₁] ![c₂]) := by
  simpa only [coeff_discreteAppellF4₁Series, coeff_kampeDeFerietSeries] using
    discreteAppellF4₁Coeff_one_one a b c₁ c₂ t₁ t₂ (nu 0) (nu 1)

/-- Reduction of `discreteAppellF4₁` at `(k₁, k₂) = (1, 1)` to `kampeDeFeriet`. -/
theorem discreteAppellF4₁_one_one_eq_kampeDeFeriet (a b c₁ c₂ t₁ t₂ x y : ℂ) :
    discreteAppellF4₁ a b c₁ c₂ t₁ t₂ 1 1 x y =
      kampeDeFeriet ![a, b] ![-t₁] ![-t₂] ![] ![c₁] ![c₂] (-x) (-y) := by
  rw [discreteAppellF4₁_def, kampeDeFeriet_def]
  refine tsum_congr fun ⟨m, n⟩ ↦ ?_
  rw [discreteAppellF4₁Coeff_one_one, neg_eq_neg_one_mul x, neg_eq_neg_one_mul y,
    mul_pow, mul_pow, pow_add]
  ring

/-- For `k = 0`, `discreteAppellF4₂Coeff` reduces to `appellF4Coeff`. -/
theorem discreteAppellF4₂Coeff_zero_eq_appellF4Coeff (a b c₁ c₂ t : ℂ) (m n : ℕ) :
    discreteAppellF4₂Coeff a b c₁ c₂ t 0 m n = appellF4Coeff a b c₁ c₂ m n := by
  simp [discreteAppellF4₂Coeff_def, appellF4Coeff_def]

/-- For `k = 0`, `discreteAppellF4₂Series` reduces to `appellF4Series`. -/
theorem discreteAppellF4₂Series_zero (a b c₁ c₂ t : ℂ) :
    discreteAppellF4₂Series a b c₁ c₂ t 0 = appellF4Series a b c₁ c₂ := by
  ext nu; simp [discreteAppellF4₂Coeff_zero_eq_appellF4Coeff]

/-- For `k = 0`, `discreteAppellF4₂` reduces to `appellF4`. -/
theorem discreteAppellF4₂_zero_eq_appellF4 (a b c₁ c₂ t x y : ℂ) :
    discreteAppellF4₂ a b c₁ c₂ t 0 x y = appellF4 a b c₁ c₂ x y := by
  simp only [discreteAppellF4₂_def, appellF4_def, discreteAppellF4₂Coeff_zero_eq_appellF4Coeff]

/-- Coefficient identity for `discreteAppellF4₂Coeff` at `k = 1`. -/
theorem discreteAppellF4₂Coeff_one (a b c₁ c₂ t : ℂ) (m n : ℕ) :
    discreteAppellF4₂Coeff a b c₁ c₂ t 1 m n =
      (-1 : ℂ) ^ (m + n) * kampeDeFerietCoeff ![a, b, -t] ![] ![] ![] ![c₁] ![c₂] m n := by
  simp only [discreteAppellF4₂Coeff_def, kampeDeFerietCoeff_def, Fin.prod_univ_succ,
    Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, mul_one, one_mul]
  ring

/-- Coefficient extraction for `discreteAppellF4₂Series` at `k = 1`. -/
theorem coeff_discreteAppellF4₂Series_one (a b c₁ c₂ t : ℂ) (nu : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff nu (discreteAppellF4₂Series a b c₁ c₂ t 1) =
      (-1 : ℂ) ^ (nu 0 + nu 1) *
        MvPowerSeries.coeff nu (kampeDeFerietSeries ![a, b, -t] ![] ![] ![] ![c₁] ![c₂]) := by
  simpa only [coeff_discreteAppellF4₂Series, coeff_kampeDeFerietSeries] using
    discreteAppellF4₂Coeff_one a b c₁ c₂ t (nu 0) (nu 1)

/-- Reduction of `discreteAppellF4₂` at `k = 1` to `kampeDeFeriet` at `(-x, -y)`. -/
theorem discreteAppellF4₂_one_eq_kampeDeFeriet (a b c₁ c₂ t x y : ℂ) :
    discreteAppellF4₂ a b c₁ c₂ t 1 x y =
      kampeDeFeriet ![a, b, -t] ![] ![] ![] ![c₁] ![c₂] (-x) (-y) := by
  rw [discreteAppellF4₂_def, kampeDeFeriet_def]
  refine tsum_congr fun ⟨m, n⟩ ↦ ?_
  rw [discreteAppellF4₂Coeff_one, neg_eq_neg_one_mul x, neg_eq_neg_one_mul y,
    mul_pow, mul_pow, pow_add]
  ring

/-- Pochhammer step-splitting coefficient identity for `discreteAppellF4₁Coeff` at `k₁ = k₂ = k`. -/
theorem discreteAppellF4₁Coeff_split (a b c₁ c₂ t₁ t₂ : ℂ) (k m n : ℕ) :
    discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k k m n =
      (-k : ℂ) ^ ((m + n) * k) *
        kampeDeFerietCoeff ![a, b] (fun i : Fin k ↦ (-t₁ + i) / k)
          (fun i : Fin k ↦ (-t₂ + i) / k) ![] ![c₁] ![c₂] m n := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [discreteAppellF4₁Coeff_def, kampeDeFerietCoeff_def, Fin.prod_univ_two]
  · rw [discreteAppellF4₁Coeff_def, kampeDeFerietCoeff_def,
      ascPochhammer_eval_mul_nat hk m (-t₁), ascPochhammer_eval_mul_nat hk n (-t₂)]
    simp only [Fin.prod_univ_two, Fin.prod_univ_one, Fin.prod_univ_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul]
    have hpow : (-1 : ℂ) ^ (m * k) * (k : ℂ) ^ (m * k) *
        ((-1 : ℂ) ^ (n * k) * (k : ℂ) ^ (n * k)) = (-k : ℂ) ^ ((m + n) * k) := by
      rw [← mul_pow, neg_one_mul, ← mul_pow, neg_one_mul, ← pow_add, add_mul]
    rw [mul_div_assoc']; congr 1
    linear_combination ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ (m + n)).eval b *
      (∏ i : Fin k, (ascPochhammer ℂ m).eval ((-t₁ + i) / k)) *
      (∏ i : Fin k, (ascPochhammer ℂ n).eval ((-t₂ + i) / k))) * hpow

/-- Pochhammer step-splitting representation of `discreteAppellF4₁` with `k₁ = k₂ = k`. -/
theorem discreteAppellF4₁_eq_kampeDeFeriet_split (a b c₁ c₂ t₁ t₂ : ℂ) (k : ℕ) (x y : ℂ) :
    discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k k x y =
      kampeDeFeriet ![a, b] (fun i : Fin k ↦ (-t₁ + i) / k)
        (fun i : Fin k ↦ (-t₂ + i) / k) ![] ![c₁] ![c₂]
        ((-k : ℂ) ^ k * x) ((-k : ℂ) ^ k * y) := by
  rw [discreteAppellF4₁_def, kampeDeFeriet_def]
  refine tsum_congr fun ⟨m, n⟩ ↦ ?_
  rw [discreteAppellF4₁Coeff_split, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  have hpow : (-k : ℂ) ^ (k * m) * (-k : ℂ) ^ (k * n) = (-k : ℂ) ^ ((m + n) * k) := by
    rw [← pow_add]; congr 1; ring
  linear_combination (kampeDeFerietCoeff ![a, b] (fun i : Fin k ↦ (-t₁ + i) / k)
    (fun i : Fin k ↦ (-t₂ + i) / k) ![] ![c₁] ![c₂] m n * x ^ m * y ^ n) * hpow.symm

/-! ### 5. Termination, Finite-Sum Bridges, and Bivariate Calculus -/

/-- If `t₁ = (T₁ : ℂ)`, then `discreteAppellF4₁Coeff` vanishes whenever `T₁ < m * k₁`. -/
theorem discreteAppellF4₁Coeff_eq_zero_of_t₁_natCast (a b c₁ c₂ : ℂ) {t₁ : ℂ} (t₂ : ℂ)
    {k₁ k₂ T₁ m n : ℕ} (ht₁ : t₁ = (T₁ : ℂ)) (hm : T₁ < m * k₁) :
    discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k₁ k₂ m n = 0 := by
  simp [discreteAppellF4₁Coeff_def, ht₁ ▸ ascPochhammer_eval_neg_natCast_of_lt hm]

/-- If `k₁ ≠ 0` and `t₁ = (T₁ : ℂ)`, then `discreteAppellF4₁Coeff` vanishes for `T₁ + 1 ≤ m`. -/
theorem discreteAppellF4₁Coeff_eq_zero_of_t₁_natCast_le (a b c₁ c₂ : ℂ) {t₁ : ℂ} (t₂ : ℂ)
    {k₁ k₂ T₁ m n : ℕ} (hk₁ : k₁ ≠ 0) (ht₁ : t₁ = (T₁ : ℂ)) (hm : T₁ + 1 ≤ m) :
    discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k₁ k₂ m n = 0 :=
  discreteAppellF4₁Coeff_eq_zero_of_t₁_natCast a b c₁ c₂ t₂ ht₁ (lt_of_lt_of_le
    (Nat.lt_succ_self T₁) (hm.trans (Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero hk₁))))

/-- If `t₂ = (T₂ : ℂ)`, then `discreteAppellF4₁Coeff` vanishes whenever `T₂ < n * k₂`. -/
theorem discreteAppellF4₁Coeff_eq_zero_of_t₂_natCast (a b c₁ c₂ t₁ : ℂ) {t₂ : ℂ}
    {k₁ k₂ T₂ m n : ℕ} (ht₂ : t₂ = (T₂ : ℂ)) (hn : T₂ < n * k₂) :
    discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k₁ k₂ m n = 0 := by
  simp [discreteAppellF4₁Coeff_def, ht₂ ▸ ascPochhammer_eval_neg_natCast_of_lt hn]

/-- If `k₂ ≠ 0` and `t₂ = (T₂ : ℂ)`, then `discreteAppellF4₁Coeff` vanishes for `T₂ + 1 ≤ n`. -/
theorem discreteAppellF4₁Coeff_eq_zero_of_t₂_natCast_le (a b c₁ c₂ t₁ : ℂ) {t₂ : ℂ}
    {k₁ k₂ T₂ m n : ℕ} (hk₂ : k₂ ≠ 0) (ht₂ : t₂ = (T₂ : ℂ)) (hn : T₂ + 1 ≤ n) :
    discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k₁ k₂ m n = 0 :=
  discreteAppellF4₁Coeff_eq_zero_of_t₂_natCast a b c₁ c₂ t₁ ht₂ (lt_of_lt_of_le
    (Nat.lt_succ_self T₂) (hn.trans (Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero hk₂))))

/-- If `a = -(L : ℂ)`, then `discreteAppellF4₁Coeff` vanishes whenever `L < m + n`. -/
theorem discreteAppellF4₁Coeff_eq_zero_of_a_neg_natCast {a : ℂ} (b c₁ c₂ t₁ t₂ : ℂ)
    {k₁ k₂ L m n : ℕ} (ha : a = -(L : ℂ)) (hmn : L < m + n) :
    discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k₁ k₂ m n = 0 := by
  simp [discreteAppellF4₁Coeff_def, ha ▸ ascPochhammer_eval_neg_natCast_of_lt hmn]

/-- If `b = -(L : ℂ)`, then `discreteAppellF4₁Coeff` vanishes whenever `L < m + n`. -/
theorem discreteAppellF4₁Coeff_eq_zero_of_b_neg_natCast (a : ℂ) {b : ℂ} (c₁ c₂ t₁ t₂ : ℂ)
    {k₁ k₂ L m n : ℕ} (hb : b = -(L : ℂ)) (hmn : L < m + n) :
    discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k₁ k₂ m n = 0 := by
  simp [discreteAppellF4₁Coeff_def, hb ▸ ascPochhammer_eval_neg_natCast_of_lt hmn]

/-- If `t = (T : ℂ)`, then `discreteAppellF4₂Coeff` vanishes whenever `T < (m + n) * k`. -/
theorem discreteAppellF4₂Coeff_eq_zero_of_t_natCast (a b c₁ c₂ : ℂ) {t : ℂ}
    {k T m n : ℕ} (ht : t = (T : ℂ)) (hmn : T < (m + n) * k) :
    discreteAppellF4₂Coeff a b c₁ c₂ t k m n = 0 := by
  simp [discreteAppellF4₂Coeff_def, ht ▸ ascPochhammer_eval_neg_natCast_of_lt hmn]

/-- If `k ≠ 0` and `t = (T : ℂ)`, then `discreteAppellF4₂Coeff` vanishes for `T + 1 ≤ m + n`. -/
theorem discreteAppellF4₂Coeff_eq_zero_of_t_natCast_le (a b c₁ c₂ : ℂ) {t : ℂ}
    {k T m n : ℕ} (hk : k ≠ 0) (ht : t = (T : ℂ)) (hmn : T + 1 ≤ m + n) :
    discreteAppellF4₂Coeff a b c₁ c₂ t k m n = 0 :=
  discreteAppellF4₂Coeff_eq_zero_of_t_natCast a b c₁ c₂ ht (lt_of_lt_of_le
    (Nat.lt_succ_self T) (hmn.trans (Nat.le_mul_of_pos_right (m + n) (Nat.pos_of_ne_zero hk))))

/-- If `a = -(L : ℂ)`, then `discreteAppellF4₂Coeff` vanishes whenever `L < m + n`. -/
theorem discreteAppellF4₂Coeff_eq_zero_of_a_neg_natCast {a : ℂ} (b c₁ c₂ t : ℂ)
    {k L m n : ℕ} (ha : a = -(L : ℂ)) (hmn : L < m + n) :
    discreteAppellF4₂Coeff a b c₁ c₂ t k m n = 0 := by
  simp [discreteAppellF4₂Coeff_def, ha ▸ ascPochhammer_eval_neg_natCast_of_lt hmn]

/-- If `b = -(L : ℂ)`, then `discreteAppellF4₂Coeff` vanishes whenever `L < m + n`. -/
theorem discreteAppellF4₂Coeff_eq_zero_of_b_neg_natCast (a : ℂ) {b : ℂ} (c₁ c₂ t : ℂ)
    {k L m n : ℕ} (hb : b = -(L : ℂ)) (hmn : L < m + n) :
    discreteAppellF4₂Coeff a b c₁ c₂ t k m n = 0 := by
  simp [discreteAppellF4₂Coeff_def, hb ▸ ascPochhammer_eval_neg_natCast_of_lt hmn]

private lemma summable_bivariate_of_support {c : ℕ → ℕ → ℂ} {M N : ℕ}
    (hsupp : ∀ m n, M ≤ m ∨ N ≤ n → c m n = 0) (x y : ℂ) :
    Summable (fun mn : ℕ × ℕ ↦ c mn.1 mn.2 * x ^ mn.1 * y ^ mn.2) := by
  refine summable_of_ne_finset_zero (s := range M ×ˢ range N) fun mn hmn ↦ ?_
  rw [mem_product, mem_range, mem_range, not_and_or, not_lt, not_lt] at hmn
  simp [hsupp mn.1 mn.2 hmn]

private lemma tsum_bivariate_eq_sum_of_support {c : ℕ → ℕ → ℂ} {M N : ℕ}
    (hsupp : ∀ m n, M ≤ m ∨ N ≤ n → c m n = 0) (x y : ℂ) :
    (∑' mn : ℕ × ℕ, c mn.1 mn.2 * x ^ mn.1 * y ^ mn.2) =
      ∑ m ∈ range M, ∑ n ∈ range N, c m n * x ^ m * y ^ n := by
  rw [tsum_eq_sum (s := range M ×ˢ range N), sum_product]
  intro mn hmn
  rw [mem_product, mem_range, mem_range, not_and_or, not_lt, not_lt] at hmn
  simp [hsupp mn.1 mn.2 hmn]

/-- Finite-support summability of `discreteAppellF4₁`. -/
theorem summable_discreteAppellF4₁_of_support {a b c₁ c₂ t₁ t₂ : ℂ} {k₁ k₂ M N : ℕ}
    (hsupp : ∀ m n, M ≤ m ∨ N ≤ n → discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k₁ k₂ m n = 0)
    (x y : ℂ) :
    Summable (fun mn : ℕ × ℕ ↦
      discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k₁ k₂ mn.1 mn.2 * x ^ mn.1 * y ^ mn.2) :=
  summable_bivariate_of_support hsupp x y

/-- Finite rectangular polynomial reduction of `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_eq_sum_of_support {a b c₁ c₂ t₁ t₂ : ℂ} {k₁ k₂ M N : ℕ}
    (hsupp : ∀ m n, M ≤ m ∨ N ≤ n → discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k₁ k₂ m n = 0)
    (x y : ℂ) :
    discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂ x y =
      ∑ m ∈ range M, ∑ n ∈ range N,
        discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k₁ k₂ m n * x ^ m * y ^ n :=
  tsum_bivariate_eq_sum_of_support hsupp x y

/-- Finite-support summability of `discreteAppellF4₂`. -/
theorem summable_discreteAppellF4₂_of_support {a b c₁ c₂ t : ℂ} {k M N : ℕ}
    (hsupp : ∀ m n, M ≤ m ∨ N ≤ n → discreteAppellF4₂Coeff a b c₁ c₂ t k m n = 0)
    (x y : ℂ) :
    Summable (fun mn : ℕ × ℕ ↦
      discreteAppellF4₂Coeff a b c₁ c₂ t k mn.1 mn.2 * x ^ mn.1 * y ^ mn.2) :=
  summable_bivariate_of_support hsupp x y

/-- Finite rectangular polynomial reduction of `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_eq_sum_of_support {a b c₁ c₂ t : ℂ} {k M N : ℕ}
    (hsupp : ∀ m n, M ≤ m ∨ N ≤ n → discreteAppellF4₂Coeff a b c₁ c₂ t k m n = 0)
    (x y : ℂ) :
    discreteAppellF4₂ a b c₁ c₂ t k x y =
      ∑ m ∈ range M, ∑ n ∈ range N,
        discreteAppellF4₂Coeff a b c₁ c₂ t k m n * x ^ m * y ^ n :=
  tsum_bivariate_eq_sum_of_support hsupp x y

/-- Finite-sum evaluation of `discreteAppellF4₁` when `k₁, k₂ ≠ 0` and `t₁, t₂ : ℕ`. -/
theorem discreteAppellF4₁_eq_sum_of_t_natCast (a b c₁ c₂ : ℂ) {t₁ t₂ : ℂ}
    {k₁ k₂ T₁ T₂ : ℕ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (ht₁ : t₁ = (T₁ : ℂ)) (ht₂ : t₂ = (T₂ : ℂ)) (x y : ℂ) :
    discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂ x y =
      ∑ m ∈ range (T₁ + 1), ∑ n ∈ range (T₂ + 1),
        discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k₁ k₂ m n * x ^ m * y ^ n :=
  discreteAppellF4₁_eq_sum_of_support (fun _ _ h ↦ h.elim
    (fun hm ↦ discreteAppellF4₁Coeff_eq_zero_of_t₁_natCast_le a b c₁ c₂ t₂ hk₁ ht₁ hm)
    (fun hn ↦ discreteAppellF4₁Coeff_eq_zero_of_t₂_natCast_le a b c₁ c₂ t₁ hk₂ ht₂ hn)) x y

/-- Finite-sum evaluation of `discreteAppellF4₁` when `a = -(L : ℂ)`. -/
theorem discreteAppellF4₁_eq_sum_of_a_neg_natCast {a : ℂ} (b c₁ c₂ t₁ t₂ : ℂ)
    {k₁ k₂ L : ℕ} (ha : a = -(L : ℂ)) (x y : ℂ) :
    discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂ x y =
      ∑ m ∈ range (L + 1), ∑ n ∈ range (L + 1),
        discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k₁ k₂ m n * x ^ m * y ^ n :=
  discreteAppellF4₁_eq_sum_of_support (fun _ _ _ ↦
    discreteAppellF4₁Coeff_eq_zero_of_a_neg_natCast b c₁ c₂ t₁ t₂ ha (by omega)) x y

/-- Finite-sum evaluation of `discreteAppellF4₁` when `b = -(L : ℂ)`. -/
theorem discreteAppellF4₁_eq_sum_of_b_neg_natCast (a : ℂ) {b : ℂ} (c₁ c₂ t₁ t₂ : ℂ)
    {k₁ k₂ L : ℕ} (hb : b = -(L : ℂ)) (x y : ℂ) :
    discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂ x y =
      ∑ m ∈ range (L + 1), ∑ n ∈ range (L + 1),
        discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k₁ k₂ m n * x ^ m * y ^ n :=
  discreteAppellF4₁_eq_sum_of_support (fun _ _ _ ↦
    discreteAppellF4₁Coeff_eq_zero_of_b_neg_natCast a c₁ c₂ t₁ t₂ hb (by omega)) x y

/-- Finite-sum evaluation of `discreteAppellF4₂` when `k ≠ 0` and `t = (T : ℂ)`. -/
theorem discreteAppellF4₂_eq_sum_of_t_natCast (a b c₁ c₂ : ℂ) {t : ℂ}
    {k T : ℕ} (hk : k ≠ 0) (ht : t = (T : ℂ)) (x y : ℂ) :
    discreteAppellF4₂ a b c₁ c₂ t k x y =
      ∑ m ∈ range (T + 1), ∑ n ∈ range (T + 1),
        discreteAppellF4₂Coeff a b c₁ c₂ t k m n * x ^ m * y ^ n :=
  discreteAppellF4₂_eq_sum_of_support (fun _ _ _ ↦
    discreteAppellF4₂Coeff_eq_zero_of_t_natCast_le a b c₁ c₂ hk ht (by omega)) x y

/-- Finite-sum evaluation of `discreteAppellF4₂` when `a = -(L : ℂ)`. -/
theorem discreteAppellF4₂_eq_sum_of_a_neg_natCast {a : ℂ} (b c₁ c₂ t : ℂ)
    {k L : ℕ} (ha : a = -(L : ℂ)) (x y : ℂ) :
    discreteAppellF4₂ a b c₁ c₂ t k x y =
      ∑ m ∈ range (L + 1), ∑ n ∈ range (L + 1),
        discreteAppellF4₂Coeff a b c₁ c₂ t k m n * x ^ m * y ^ n :=
  discreteAppellF4₂_eq_sum_of_support (fun _ _ _ ↦
    discreteAppellF4₂Coeff_eq_zero_of_a_neg_natCast b c₁ c₂ t ha (by omega)) x y

/-- Finite-sum evaluation of `discreteAppellF4₂` when `b = -(L : ℂ)`. -/
theorem discreteAppellF4₂_eq_sum_of_b_neg_natCast (a : ℂ) {b : ℂ} (c₁ c₂ t : ℂ)
    {k L : ℕ} (hb : b = -(L : ℂ)) (x y : ℂ) :
    discreteAppellF4₂ a b c₁ c₂ t k x y =
      ∑ m ∈ range (L + 1), ∑ n ∈ range (L + 1),
        discreteAppellF4₂Coeff a b c₁ c₂ t k m n * x ^ m * y ^ n :=
  discreteAppellF4₂_eq_sum_of_support (fun _ _ _ ↦
    discreteAppellF4₂Coeff_eq_zero_of_b_neg_natCast a c₁ c₂ t hb (by omega)) x y

/-- Vanishing of a finite rectangular bivariate sum when all coefficients vanish. -/
theorem bivariateFinsetSum_eq_zero_of_coeff {M N : ℕ} {C : ℕ → ℕ → ℂ}
    (hC : ∀ m < M, ∀ n < N, C m n = 0) (x y : ℂ) :
    ∑ m ∈ range M, ∑ n ∈ range N, C m n * x ^ m * y ^ n = 0 :=
  sum_eq_zero fun m hm ↦ sum_eq_zero fun n hn ↦ by
    rw [hC m (mem_range.mp hm) n (mem_range.mp hn), zero_mul, zero_mul]

private lemma sum_mul_deriv_pow {ι : Type*} (s : Finset ι) (A : ι → ℂ) (k : ι → ℕ) (x : ℂ) :
    x * deriv (fun u ↦ ∑ i ∈ s, A i * u ^ k i) x = ∑ i ∈ s, (k i : ℂ) * A i * x ^ k i := by
  have hd : HasDerivAt (fun u ↦ ∑ i ∈ s, A i * u ^ k i)
      (∑ i ∈ s, A i * ((k i : ℂ) * x ^ (k i - 1))) x :=
    HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pow (k i) x).const_mul (A i)
  rw [hd.deriv, Finset.mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  cases hk : k i with
  | zero => simp
  | succ p => rw [Nat.add_sub_cancel, pow_succ]; push_cast; ring

private lemma sum_pow_mul_iteratedDeriv_pow {ι : Type*} (s : Finset ι) (A : ι → ℂ) (k : ι → ℕ)
    (r : ℕ) (x : ℂ) :
    x ^ r * iteratedDeriv r (fun u ↦ ∑ i ∈ s, A i * u ^ k i) x =
      ∑ i ∈ s, (Nat.descFactorial (k i) r : ℂ) * A i * x ^ k i := by
  rw [iteratedDeriv_fun_sum (fun i _ ↦ by fun_prop), Finset.mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow]
  by_cases hkr : k i < r
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hkr]
  · calc x ^ r * (A i * ((Nat.descFactorial (k i) r : ℂ) * x ^ (k i - r)))
        = (Nat.descFactorial (k i) r : ℂ) * A i * (x ^ r * x ^ (k i - r)) := by ring
      _ = (Nat.descFactorial (k i) r : ℂ) * A i * x ^ k i := by
          rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_not_lt hkr)]

/-- Action of the first-variable Euler operator `x * d/dx` on a finite bivariate sum. -/
theorem bivariateFinsetSum_mul_deriv_fst (M N : ℕ) (C : ℕ → ℕ → ℂ) (x y : ℂ) :
    x * deriv (fun u ↦ ∑ m ∈ range M, ∑ n ∈ range N, C m n * u ^ m * y ^ n) x =
      ∑ m ∈ range M, ∑ n ∈ range N, (m : ℂ) * C m n * x ^ m * y ^ n := by
  have hfn : (fun u ↦ ∑ m ∈ range M, ∑ n ∈ range N, C m n * u ^ m * y ^ n) =
      fun u ↦ ∑ mn ∈ range M ×ˢ range N, (C mn.1 mn.2 * y ^ mn.2) * u ^ mn.1 := by
    ext u; rw [← sum_product']; exact sum_congr rfl fun _ _ ↦ by ring
  rw [hfn, sum_mul_deriv_pow, ← sum_product']; exact sum_congr rfl fun _ _ ↦ by ring

/-- Action of the second-variable Euler operator `y * d/dy` on a finite bivariate sum. -/
theorem bivariateFinsetSum_mul_deriv_snd (M N : ℕ) (C : ℕ → ℕ → ℂ) (x y : ℂ) :
    y * deriv (fun v ↦ ∑ m ∈ range M, ∑ n ∈ range N, C m n * x ^ m * v ^ n) y =
      ∑ m ∈ range M, ∑ n ∈ range N, (n : ℂ) * C m n * x ^ m * y ^ n := by
  have hfn : (fun v ↦ ∑ m ∈ range M, ∑ n ∈ range N, C m n * x ^ m * v ^ n) =
      fun v ↦ ∑ mn ∈ range M ×ˢ range N, (C mn.1 mn.2 * x ^ mn.1) * v ^ mn.2 := by
    ext v; rw [← sum_product']
  rw [hfn, sum_mul_deriv_pow, ← sum_product']; exact sum_congr rfl fun _ _ ↦ by ring

/-- Iterated first-variable Euler operator `(x * d/dx)^[r]` on a finite bivariate sum. -/
theorem bivariateFinsetSum_iter_euler_fst (r M N : ℕ) (C : ℕ → ℕ → ℂ) (x y : ℂ) :
    (fun g : ℂ → ℂ ↦ fun u ↦ u * deriv g u)^[r]
        (fun u ↦ ∑ m ∈ range M, ∑ n ∈ range N, C m n * u ^ m * y ^ n) x =
      ∑ m ∈ range M, ∑ n ∈ range N, (m : ℂ) ^ r * C m n * x ^ m * y ^ n := by
  induction r generalizing C with
  | zero => simp
  | succ r ih =>
    have h1 : (fun u ↦ u * deriv (fun u ↦ ∑ m ∈ range M, ∑ n ∈ range N, C m n * u ^ m * y ^ n) u)
        = fun u ↦ ∑ m ∈ range M, ∑ n ∈ range N, ((m : ℂ) * C m n) * u ^ m * y ^ n := by
      ext u; exact bivariateFinsetSum_mul_deriv_fst M N C u y
    rw [Function.iterate_succ_apply, h1, ih (fun m n ↦ (m : ℂ) * C m n)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun n _ ↦ ?_; rw [pow_succ']; ring

/-- Iterated second-variable Euler operator `(y * d/dy)^[r]` on a finite bivariate sum. -/
theorem bivariateFinsetSum_iter_euler_snd (r M N : ℕ) (C : ℕ → ℕ → ℂ) (x y : ℂ) :
    (fun g : ℂ → ℂ ↦ fun v ↦ v * deriv g v)^[r]
        (fun v ↦ ∑ m ∈ range M, ∑ n ∈ range N, C m n * x ^ m * v ^ n) y =
      ∑ m ∈ range M, ∑ n ∈ range N, (n : ℂ) ^ r * C m n * x ^ m * y ^ n := by
  induction r generalizing C with
  | zero => simp
  | succ r ih =>
    have h1 : (fun v ↦ v * deriv (fun v ↦ ∑ m ∈ range M, ∑ n ∈ range N, C m n * x ^ m * v ^ n) v)
        = fun v ↦ ∑ m ∈ range M, ∑ n ∈ range N, ((n : ℂ) * C m n) * x ^ m * v ^ n := by
      ext v; exact bivariateFinsetSum_mul_deriv_snd M N C x v
    rw [Function.iterate_succ_apply, h1, ih (fun m n ↦ (n : ℂ) * C m n)]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun n _ ↦ ?_; rw [pow_succ']; ring

/-- Action of `x ^ r * (d/dx)^r` on a finite bivariate sum. -/
theorem bivariateFinsetSum_pow_mul_iteratedDeriv_fst (r M N : ℕ) (C : ℕ → ℕ → ℂ) (x y : ℂ) :
    x ^ r * iteratedDeriv r
        (fun u ↦ ∑ m ∈ range M, ∑ n ∈ range N, C m n * u ^ m * y ^ n) x =
      ∑ m ∈ range M, ∑ n ∈ range N,
        (Nat.descFactorial m r : ℂ) * C m n * x ^ m * y ^ n := by
  have hfn : (fun u ↦ ∑ m ∈ range M, ∑ n ∈ range N, C m n * u ^ m * y ^ n) =
      fun u ↦ ∑ mn ∈ range M ×ˢ range N, (C mn.1 mn.2 * y ^ mn.2) * u ^ mn.1 := by
    ext u; rw [← sum_product']; exact sum_congr rfl fun _ _ ↦ by ring
  rw [hfn, sum_pow_mul_iteratedDeriv_pow, ← sum_product']; exact sum_congr rfl fun _ _ ↦ by ring

/-- Action of `y ^ r * (d/dy)^r` on a finite bivariate sum. -/
theorem bivariateFinsetSum_pow_mul_iteratedDeriv_snd (r M N : ℕ) (C : ℕ → ℕ → ℂ) (x y : ℂ) :
    y ^ r * iteratedDeriv r
        (fun v ↦ ∑ m ∈ range M, ∑ n ∈ range N, C m n * x ^ m * v ^ n) y =
      ∑ m ∈ range M, ∑ n ∈ range N,
        (Nat.descFactorial n r : ℂ) * C m n * x ^ m * y ^ n := by
  have hfn : (fun v ↦ ∑ m ∈ range M, ∑ n ∈ range N, C m n * x ^ m * v ^ n) =
      fun v ↦ ∑ mn ∈ range M ×ˢ range N, (C mn.1 mn.2 * x ^ mn.1) * v ^ mn.2 := by
    ext v; rw [← sum_product']
  rw [hfn, sum_pow_mul_iteratedDeriv_pow, ← sum_product']; exact sum_congr rfl fun _ _ ↦ by ring

/-- Iterated complex derivative of `w ↦ w ^ c` on `Complex.slitPlane`. -/
theorem iteratedDeriv_cpow_const_of_mem_slitPlane (r : ℕ) (c : ℂ) {x : ℂ}
    (hx : x ∈ Complex.slitPlane) :
    iteratedDeriv r (fun w : ℂ ↦ w ^ c) x = (descPochhammer ℂ r).eval c * x ^ (c - r) := by
  induction r generalizing c with
  | zero => simp
  | succ r ih =>
    have heq : deriv (fun w : ℂ ↦ w ^ c) =ᶠ[𝓝 x] fun y ↦ c * y ^ (c - 1) := by
      filter_upwards [Complex.isOpen_slitPlane.mem_nhds hx] with y hy
      exact (Complex.hasStrictDerivAt_cpow_const hy).hasDerivAt.deriv
    rw [iteratedDeriv_succ', heq.iteratedDeriv_eq, iteratedDeriv_const_mul_field, ih (c - 1),
      ← mul_assoc, show c * (descPochhammer ℂ r).eval (c - 1) =
        (descPochhammer ℂ (r + 1)).eval c by
        simpa only [sub_add_cancel] using (TauCeti.descPochhammer_succ_eval_add_one r (c - 1)).symm]
    congr 2; push_cast; ring

private lemma iteratedDeriv_cpow_mul_sum_pow {ι : Type*} (s : Finset ι) (A : ι → ℂ) (k : ι → ℕ)
    (r : ℕ) (c : ℂ) {x : ℂ} (hx : x ∈ Complex.slitPlane) :
    iteratedDeriv r (fun u ↦ u ^ c * ∑ i ∈ s, A i * u ^ k i) x =
      x ^ (c - r) * ∑ i ∈ s, (descPochhammer ℂ r).eval (c + k i) * A i * x ^ k i := by
  have heq : (fun u ↦ u ^ c * ∑ i ∈ s, A i * u ^ k i) =ᶠ[𝓝 x]
      fun u ↦ ∑ i ∈ s, A i * u ^ (c + k i) := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hx] with u hu
    rw [Finset.mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← Complex.cpow_natCast u (k i), mul_left_comm,
      ← Complex.cpow_add _ _ (Complex.slitPlane_ne_zero hu)]
  have hdiff : ∀ i ∈ s, ContDiffAt ℂ r (fun u : ℂ ↦ A i * u ^ (c + k i)) x :=
    fun i _ ↦ (analyticAt_const.mul (analyticAt_id.cpow analyticAt_const hx)).contDiffAt
  rw [heq.iteratedDeriv_eq, iteratedDeriv_fun_sum hdiff, Finset.mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_cpow_const_of_mem_slitPlane r (c + k i) hx,
    show x ^ (c + (k i : ℂ) - (r : ℂ)) = x ^ (c - r) * x ^ k i by
      rw [show c + (k i : ℂ) - (r : ℂ) = (c - r) + (k i : ℂ) by ring,
        Complex.cpow_add _ _ (Complex.slitPlane_ne_zero hx), Complex.cpow_natCast]]
  ring

/-- Iterated derivative of `u ^ c * ∑ m, ∑ n, C m n * u ^ m * y ^ n` at `x ∈ Complex.slitPlane`. -/
theorem iteratedDeriv_cpow_mul_bivariateFinsetSum_fst (r M N : ℕ) (c : ℂ) (C : ℕ → ℕ → ℂ)
    {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ) :
    iteratedDeriv r
        (fun u ↦ u ^ c * ∑ m ∈ range M, ∑ n ∈ range N, C m n * u ^ m * y ^ n) x =
      x ^ (c - r) * ∑ m ∈ range M, ∑ n ∈ range N,
        (descPochhammer ℂ r).eval (c + m) * C m n * x ^ m * y ^ n := by
  have hfn : (fun u ↦ u ^ c * ∑ m ∈ range M, ∑ n ∈ range N, C m n * u ^ m * y ^ n) =
      fun u ↦ u ^ c * ∑ mn ∈ range M ×ˢ range N, (C mn.1 mn.2 * y ^ mn.2) * u ^ mn.1 := by
    ext u; congr 1; rw [← sum_product']; exact sum_congr rfl fun _ _ ↦ by ring
  rw [hfn, iteratedDeriv_cpow_mul_sum_pow _ _ _ r c hx, ← sum_product']
  congr 1; exact sum_congr rfl fun _ _ ↦ by ring

/-- Iterated derivative of `v ^ c * ∑ m, ∑ n, C m n * x ^ m * v ^ n` at `y ∈ Complex.slitPlane`. -/
theorem iteratedDeriv_cpow_mul_bivariateFinsetSum_snd (r M N : ℕ) (c : ℂ) (C : ℕ → ℕ → ℂ)
    (x : ℂ) {y : ℂ} (hy : y ∈ Complex.slitPlane) :
    iteratedDeriv r
        (fun v ↦ v ^ c * ∑ m ∈ range M, ∑ n ∈ range N, C m n * x ^ m * v ^ n) y =
      y ^ (c - r) * ∑ m ∈ range M, ∑ n ∈ range N,
        (descPochhammer ℂ r).eval (c + n) * C m n * x ^ m * y ^ n := by
  have hfn : (fun v ↦ v ^ c * ∑ m ∈ range M, ∑ n ∈ range N, C m n * x ^ m * v ^ n) =
      fun v ↦ v ^ c * ∑ mn ∈ range M ×ˢ range N, (C mn.1 mn.2 * x ^ mn.1) * v ^ mn.2 := by
    ext v; congr 1; rw [← sum_product']
  rw [hfn, iteratedDeriv_cpow_mul_sum_pow _ _ _ r c hy, ← sum_product']
  congr 1; exact sum_congr rfl fun _ _ ↦ by ring

/-- Diagonal iterated derivative of `u ^ c * ∑ m, ∑ n, C m n * u ^ m * (u * y) ^ n` at
`x ∈ Complex.slitPlane`. -/
theorem iteratedDeriv_cpow_mul_bivariateFinsetSum_diag_fst (r M N : ℕ) (c : ℂ)
    (C : ℕ → ℕ → ℂ) {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ) :
    iteratedDeriv r
        (fun u ↦ u ^ c * ∑ m ∈ range M, ∑ n ∈ range N, C m n * u ^ m * (u * y) ^ n) x =
      x ^ (c - r) * ∑ m ∈ range M, ∑ n ∈ range N,
        (descPochhammer ℂ r).eval (c + m + n) * C m n * x ^ m * (x * y) ^ n := by
  have hfn : (fun u ↦ u ^ c * ∑ m ∈ range M, ∑ n ∈ range N, C m n * u ^ m * (u * y) ^ n) =
      fun u ↦ u ^ c * ∑ mn ∈ range M ×ˢ range N, (C mn.1 mn.2 * y ^ mn.2) * u ^ (mn.1 + mn.2) := by
    ext u; congr 1; rw [← sum_product']
    exact sum_congr rfl fun mn _ ↦ by rw [mul_pow, pow_add]; ring
  rw [hfn, iteratedDeriv_cpow_mul_sum_pow _ _ _ r c hx, ← sum_product']
  congr 1
  exact sum_congr rfl fun mn _ ↦ by rw [mul_pow, pow_add, Nat.cast_add, add_assoc]; ring

/-- Diagonal iterated derivative of `v ^ c * ∑ m, ∑ n, C m n * (x * v) ^ m * v ^ n` at
`y ∈ Complex.slitPlane`. -/
theorem iteratedDeriv_cpow_mul_bivariateFinsetSum_diag_snd (r M N : ℕ) (c : ℂ)
    (C : ℕ → ℕ → ℂ) (x : ℂ) {y : ℂ} (hy : y ∈ Complex.slitPlane) :
    iteratedDeriv r
        (fun v ↦ v ^ c * ∑ m ∈ range M, ∑ n ∈ range N, C m n * (x * v) ^ m * v ^ n) y =
      y ^ (c - r) * ∑ m ∈ range M, ∑ n ∈ range N,
        (descPochhammer ℂ r).eval (c + m + n) * C m n * (x * y) ^ m * y ^ n := by
  have hfn : (fun v ↦ v ^ c * ∑ m ∈ range M, ∑ n ∈ range N, C m n * (x * v) ^ m * v ^ n) =
      fun v ↦ v ^ c * ∑ mn ∈ range M ×ˢ range N, (C mn.1 mn.2 * x ^ mn.1) * v ^ (mn.1 + mn.2) := by
    ext v; congr 1; rw [← sum_product']
    exact sum_congr rfl fun mn _ ↦ by rw [mul_pow, pow_add]; ring
  rw [hfn, iteratedDeriv_cpow_mul_sum_pow _ _ _ r c hy, ← sum_product']
  congr 1
  exact sum_congr rfl fun mn _ ↦ by rw [mul_pow, pow_add, Nat.cast_add, add_assoc]; ring

/-- Commutativity of `DiscreteDiff.discreteTheta` in a parameter `t` with a finite bivariate
polynomial sum. -/
theorem discreteTheta_bivariateFinsetSum (M N : ℕ) (C : ℂ → ℕ → ℕ → ℂ) (x y t : ℂ) :
    DiscreteDiff.discreteTheta
        (fun s ↦ ∑ m ∈ range M, ∑ n ∈ range N, C s m n * x ^ m * y ^ n) t =
      ∑ m ∈ range M, ∑ n ∈ range N,
        DiscreteDiff.discreteTheta (fun s ↦ C s m n) t * x ^ m * y ^ n := by
  simp only [DiscreteDiff.discreteTheta_apply, ← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-! ### 6. Convergence Theorems and Non-Terminating Divergence Counterexamples -/

/-- Positive convergence for `discreteAppellF4₁` at `(k₁, k₂) = (0, 0)` on Horn's domain. -/
theorem summable_discreteAppellF4₁_zero_zero (a b : ℂ) {c₁ c₂ : ℂ}
    (hc₁ : ∀ n : ℕ, c₁.re ≠ -(n : ℝ)) (hc₂ : ∀ n : ℕ, c₂.re ≠ -(n : ℝ))
    (t₁ t₂ : ℂ) {x y : ℂ} (hxy : Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1) :
    Summable (fun mn : ℕ × ℕ ↦
      discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ 0 0 mn.1 mn.2 * x ^ mn.1 * y ^ mn.2) := by
  simp only [discreteAppellF4₁Coeff_zero_zero_eq_appellF4Coeff]
  exact summable_appellF4_of_re_ne_neg_nat a b hc₁ hc₂ hxy

/-- Positive convergence for `discreteAppellF4₂` at `k = 0` on Horn's domain. -/
theorem summable_discreteAppellF4₂_zero (a b : ℂ) {c₁ c₂ : ℂ}
    (hc₁ : ∀ n : ℕ, c₁.re ≠ -(n : ℝ)) (hc₂ : ∀ n : ℕ, c₂.re ≠ -(n : ℝ))
    (t : ℂ) {x y : ℂ} (hxy : Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1) :
    Summable (fun mn : ℕ × ℕ ↦
      discreteAppellF4₂Coeff a b c₁ c₂ t 0 mn.1 mn.2 * x ^ mn.1 * y ^ mn.2) := by
  simp only [discreteAppellF4₂Coeff_zero_eq_appellF4Coeff]
  exact summable_appellF4_of_re_ne_neg_nat a b hc₁ hc₂ hxy

/-- Global summability of `discreteAppellF4₁` in every terminating regime. -/
theorem summable_discreteAppellF4₁_of_terminating {a b c₁ c₂ t₁ t₂ : ℂ} {k₁ k₂ : ℕ}
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    Summable (fun mn : ℕ × ℕ ↦
      discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k₁ k₂ mn.1 mn.2 * x ^ mn.1 * y ^ mn.2) := by
  rcases hterm with ⟨hk₁, hk₂, T₁, T₂, ht₁, ht₂⟩ | ⟨L, ha⟩ | ⟨L, hb⟩
  · exact summable_discreteAppellF4₁_of_support (M := T₁ + 1) (N := T₂ + 1) (fun _ _ h ↦ h.elim
      (fun hm ↦ discreteAppellF4₁Coeff_eq_zero_of_t₁_natCast_le a b c₁ c₂ t₂ hk₁ ht₁ hm)
      (fun hn ↦ discreteAppellF4₁Coeff_eq_zero_of_t₂_natCast_le a b c₁ c₂ t₁ hk₂ ht₂ hn)) x y
  · exact summable_discreteAppellF4₁_of_support (M := L + 1) (N := L + 1) (fun _ _ _ ↦
      discreteAppellF4₁Coeff_eq_zero_of_a_neg_natCast b c₁ c₂ t₁ t₂ ha (by omega)) x y
  · exact summable_discreteAppellF4₁_of_support (M := L + 1) (N := L + 1) (fun _ _ _ ↦
      discreteAppellF4₁Coeff_eq_zero_of_b_neg_natCast a c₁ c₂ t₁ t₂ hb (by omega)) x y

/-- Global summability of `discreteAppellF4₂` in every terminating regime. -/
theorem summable_discreteAppellF4₂_of_terminating {a b c₁ c₂ t : ℂ} {k : ℕ}
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    Summable (fun mn : ℕ × ℕ ↦
      discreteAppellF4₂Coeff a b c₁ c₂ t k mn.1 mn.2 * x ^ mn.1 * y ^ mn.2) := by
  rcases hterm with ⟨hk, T, ht⟩ | ⟨L, ha⟩ | ⟨L, hb⟩
  · exact summable_discreteAppellF4₂_of_support (M := T + 1) (N := T + 1) (fun _ _ _ ↦
      discreteAppellF4₂Coeff_eq_zero_of_t_natCast_le a b c₁ c₂ hk ht (by omega)) x y
  · exact summable_discreteAppellF4₂_of_support (M := L + 1) (N := L + 1) (fun _ _ _ ↦
      discreteAppellF4₂Coeff_eq_zero_of_a_neg_natCast b c₁ c₂ t ha (by omega)) x y
  · exact summable_discreteAppellF4₂_of_support (M := L + 1) (N := L + 1) (fun _ _ _ ↦
      discreteAppellF4₂Coeff_eq_zero_of_b_neg_natCast a c₁ c₂ t hb (by omega)) x y

private lemma ascPochhammer_eval_neg_half_ne_zero (m : ℕ) :
    (ascPochhammer ℂ m).eval (-1 / 2 : ℂ) ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, _, hk⟩
  have hre := congrArg Complex.re hk
  simp only [Complex.neg_re, Complex.div_ofNat_re, Complex.one_re, Complex.natCast_re] at hre
  have h2 : (2 * k : ℤ) = 1 := by exact_mod_cast (by linarith : (2 * k : ℝ) = 1)
  omega

private lemma discreteAppellF4₁_half_term_norm_eq (m : ℕ) :
    ‖discreteAppellF4₁Coeff 1 1 1 1 (1 / 2) 0 1 0 m 0 * (1 / 10 : ℂ) ^ m * (0 : ℂ) ^ 0‖ =
      ‖(ascPochhammer ℂ m).eval (-1 / 2 : ℂ)‖ * (1 / 10 : ℝ) ^ m := by
  have hm : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hterm : discreteAppellF4₁Coeff 1 1 1 1 (1 / 2) 0 1 0 m 0 *
      (1 / 10 : ℂ) ^ m * (0 : ℂ) ^ 0 =
      (-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval (-1 / 2 : ℂ) * (1 / 10 : ℂ) ^ m := by
    simp only [discreteAppellF4₁Coeff_def, add_zero, mul_one, mul_zero, pow_zero,
      ascPochhammer_zero, eval_one, Nat.factorial_zero, Nat.cast_one, ascPochhammer_eval_one]
    rw [show -(1 / 2 : ℂ) = -1 / 2 by ring]; field_simp [hm]
  rw [hterm, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
  congr 2; norm_num

/-- Counterexample witness that the `(m, 0)` term norm of `discreteAppellF4₁` at
`(a, b, c₁, c₂, t₁, t₂, k₁, k₂, x, y) = (1, 1, 1, 1, 1 / 2, 0, 1, 0, 1 / 10, 0)` does not tend
to `0`. -/
theorem not_tendsto_zero_discreteAppellF4₁_term_at_half :
    ¬ Filter.Tendsto (fun m : ℕ ↦
        ‖discreteAppellF4₁Coeff 1 1 1 1 (1 / 2) 0 1 0 m 0 * (1 / 10 : ℂ) ^ m * (0 : ℂ) ^ 0‖)
      Filter.atTop (nhds 0) := by
  have hpos : 0 < ‖discreteAppellF4₁Coeff 1 1 1 1 (1 / 2) 0 1 0 11 0 *
      (1 / 10 : ℂ) ^ 11 * (0 : ℂ) ^ 0‖ := by
    rw [discreteAppellF4₁_half_term_norm_eq]
    exact mul_pos (norm_pos_iff.mpr (ascPochhammer_eval_neg_half_ne_zero 11)) (by positivity)
  have hstep : ∀ m ≥ 11,
      ‖discreteAppellF4₁Coeff 1 1 1 1 (1 / 2) 0 1 0 m 0 * (1 / 10 : ℂ) ^ m * (0 : ℂ) ^ 0‖ ≤
      ‖discreteAppellF4₁Coeff 1 1 1 1 (1 / 2) 0 1 0 (m + 1) 0 *
        (1 / 10 : ℂ) ^ (m + 1) * (0 : ℂ) ^ 0‖ := by
    intro m hm
    rw [discreteAppellF4₁_half_term_norm_eq m, discreteAppellF4₁_half_term_norm_eq (m + 1),
      ascPochhammer_succ_eval, norm_mul, pow_succ]
    have hnorm_ge : (10 : ℝ) ≤ ‖(-1 / 2 : ℂ) + (m : ℂ)‖ := by
      have hm_real : (11 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      rw [show (-1 / 2 : ℂ) + (m : ℂ) = (((m : ℝ) - 1 / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    have hmul_ge : 1 ≤ ‖(-1 / 2 : ℂ) + (m : ℂ)‖ * (1 / 10 : ℝ) := by linarith
    calc ‖(ascPochhammer ℂ m).eval (-1 / 2 : ℂ)‖ * (1 / 10 : ℝ) ^ m
        ≤ (‖(ascPochhammer ℂ m).eval (-1 / 2 : ℂ)‖ * (1 / 10 : ℝ) ^ m) *
            (‖(-1 / 2 : ℂ) + (m : ℂ)‖ * (1 / 10 : ℝ)) :=
          le_mul_of_one_le_right (by positivity) hmul_ge
      _ = ‖(ascPochhammer ℂ m).eval (-1 / 2 : ℂ)‖ * ‖(-1 / 2 : ℂ) + (m : ℂ)‖ *
            ((1 / 10 : ℝ) ^ m * (1 / 10 : ℝ)) := by ring
  have hge11 : ∀ k : ℕ,
      ‖discreteAppellF4₁Coeff 1 1 1 1 (1 / 2) 0 1 0 11 0 * (1 / 10 : ℂ) ^ 11 * (0 : ℂ) ^ 0‖ ≤
      ‖discreteAppellF4₁Coeff 1 1 1 1 (1 / 2) 0 1 0 (11 + k) 0 *
        (1 / 10 : ℂ) ^ (11 + k) * (0 : ℂ) ^ 0‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => exact ih.trans (hstep (11 + k) (by omega))
  intro htend
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend (gt_mem_nhds hpos))
  exact not_lt.mpr (hge11 N) (hN (11 + N) (by omega))

/-- Counterexample showing `discreteAppellF4₁` diverges at
`(a, b, c₁, c₂, t₁, t₂, k₁, k₂, x, y) = (1, 1, 1, 1, 1 / 2, 0, 1, 0, 1 / 10, 0)` inside Horn's
domain. -/
theorem not_summable_discreteAppellF4₁_at_half :
    ¬ Summable (fun mn : ℕ × ℕ ↦
      discreteAppellF4₁Coeff 1 1 1 1 (1 / 2) 0 1 0 mn.1 mn.2 *
        (1 / 10 : ℂ) ^ mn.1 * (0 : ℂ) ^ mn.2) := by
  intro hs
  have hs_row : Summable (fun m : ℕ ↦
      discreteAppellF4₁Coeff 1 1 1 1 (1 / 2) 0 1 0 m 0 * (1 / 10 : ℂ) ^ m * (0 : ℂ) ^ 0) :=
    hs.comp_injective (i := fun m : ℕ ↦ (m, 0)) (fun _ _ h ↦ (Prod.mk.inj h).1)
  have ht := hs_row.tendsto_atTop_zero.norm
  rw [norm_zero] at ht
  exact not_tendsto_zero_discreteAppellF4₁_term_at_half ht

/-- Counterexample showing `discreteAppellF4₂` diverges at
`(a, b, c₁, c₂, t, k, x, y) = (1, 1, 1, 1, 1 / 2, 1, 1 / 10, 0)` inside Horn's domain. -/
theorem not_summable_discreteAppellF4₂_at_half :
    ¬ Summable (fun mn : ℕ × ℕ ↦
      discreteAppellF4₂Coeff 1 1 1 1 (1 / 2) 1 mn.1 mn.2 *
        (1 / 10 : ℂ) ^ mn.1 * (0 : ℂ) ^ mn.2) := by
  intro hs
  have hs_row := hs.comp_injective (i := fun m : ℕ ↦ (m, 0)) (fun _ _ h ↦ (Prod.mk.inj h).1)
  have heq : ((fun mn : ℕ × ℕ ↦ discreteAppellF4₂Coeff 1 1 1 1 (1 / 2) 1 mn.1 mn.2 *
        (1 / 10 : ℂ) ^ mn.1 * (0 : ℂ) ^ mn.2) ∘ fun m : ℕ ↦ (m, 0)) = fun m : ℕ ↦
        discreteAppellF4₁Coeff 1 1 1 1 (1 / 2) 0 1 0 m 0 * (1 / 10 : ℂ) ^ m * (0 : ℂ) ^ 0 := by
    ext m; simp [discreteAppellF4₂Coeff_def, discreteAppellF4₁Coeff_def]
  rw [heq] at hs_row
  have ht := hs_row.tendsto_atTop_zero.norm
  rw [norm_zero] at ht
  exact not_tendsto_zero_discreteAppellF4₁_term_at_half ht

/-- Witness that `(1 / 10, 0)` lies in Horn's domain `Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1`. -/
theorem tenth_zero_mem_hornDomain : Real.sqrt ‖(1 / 10 : ℂ)‖ + Real.sqrt ‖(0 : ℂ)‖ < 1 := by
  rw [norm_zero, Real.sqrt_zero, add_zero, Real.sqrt_lt' one_pos]; norm_num

/-- Counterexample showing the unnegated `k = 1` reduction of `discreteAppellF4₂` fails inside
Horn's domain at `(a, b, c₁, c₂, t, x, y) = (1, 1, 1, 1, 1, 1 / 4, 0)`. -/
theorem discreteAppellF4₂_one_ne_kampeDeFeriet_at_quarter :
    discreteAppellF4₂ 1 1 1 1 1 1 (1 / 4) 0 ≠
      kampeDeFeriet ![1, 1, -1] ![] ![] ![] ![1] ![1] (1 / 4) 0 := by
  have hL : discreteAppellF4₂ 1 1 1 1 1 1 (1 / 4) 0 = (5 / 4 : ℂ) := by
    rw [discreteAppellF4₂_eq_sum_of_t_natCast (T := 1) 1 1 1 1 (by decide) (by norm_num)]
    simp only [Nat.reduceAdd, sum_range_succ, sum_range_zero, zero_add, add_zero, pow_zero,
      pow_one, mul_one, mul_zero, discreteAppellF4₂Coeff_def, ascPochhammer_zero,
      ascPochhammer_one, eval_one, eval_X, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one]
    norm_num [ascPochhammer_succ_right]
  have hR : kampeDeFeriet ![1, 1, -1] ![] ![] ![] ![1] ![1] (1 / 4) 0 = (3 / 4 : ℂ) := by
    rw [kampeDeFeriet_eq_sum_of_a_neg_natCast (k₀ := 2) (L := 1) ![] ![] ![] ![1] ![1]
      (by simp) (1 / 4) 0]
    simp only [Nat.reduceAdd, sum_range_succ, sum_range_zero, zero_add, add_zero, pow_zero,
      pow_one, mul_one, mul_zero, kampeDeFerietCoeff_def, Fin.prod_univ_succ, Fin.prod_univ_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ, ascPochhammer_zero, ascPochhammer_one,
      eval_one, eval_X, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one]
    norm_num [ascPochhammer_succ_right]
  rw [hL, hR]; norm_num

end Papers.arxiv_2402_18931
