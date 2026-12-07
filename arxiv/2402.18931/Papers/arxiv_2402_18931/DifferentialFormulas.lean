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

public import Papers.arxiv_2402_18931.Defs

/-!
# Discrete Analogues $\mathcal{F}_4^{(1)}$ and $\mathcal{F}_4^{(2)}$ of Appell's $F_4$:
Differential and Difference Formulae

Formal `MvPowerSeries (Fin 2) ℂ` and terminating analytic forward-difference and differential
identities on `ℂ` and `Complex.slitPlane` for $\mathcal{F}_4^{(1)}$ and $\mathcal{F}_4^{(2)}$ from
Dwivedi and Sahai (`arXiv:2402.18931v2`).

## Main declarations

* Forward-difference identities (`discreteAppellF4₁`):
  `Papers.arxiv_2402_18931.discreteAppellF4₁Series_fwdDiff_iter_fst`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁Series_fwdDiff_iter_snd`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁_fwdDiff_iter_fst`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁_fwdDiff_iter_snd`.
* First-order (`r = 1`) and repaired all-`r` differential identities for $\mathcal{F}_4^{(1)}$:
  `Papers.arxiv_2402_18931.discreteAppellF4₁Series_coordEulerOp_fst`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁Series_coordEulerOp_snd`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁_mul_deriv_fst`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁_mul_deriv_snd`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁Series_X_pow_mul_pderiv_iter_fst`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁Series_X_pow_mul_pderiv_iter_snd`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁_pow_mul_iteratedDeriv_fst`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁_pow_mul_iteratedDeriv_snd`.
* First-order (`r = 1`) and repaired all-`r` differential identities for $\mathcal{F}_4^{(2)}$
  (`k` general and `k = 1`):
  `Papers.arxiv_2402_18931.discreteAppellF4₂Series_coordEulerOp_fst`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂Series_coordEulerOp_snd`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂_mul_deriv_fst`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂_mul_deriv_snd`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂Series_X_pow_mul_pderiv_iter_fst`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂Series_X_pow_mul_pderiv_iter_snd`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂_pow_mul_iteratedDeriv_fst`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂_pow_mul_iteratedDeriv_snd`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂Series_one_coordEulerOp_fst`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂Series_one_coordEulerOp_snd`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂_one_mul_deriv_fst`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂_one_mul_deriv_snd`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂Series_one_X_pow_mul_pderiv_iter_fst`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂Series_one_X_pow_mul_pderiv_iter_snd`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂_one_pow_mul_iteratedDeriv_fst`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂_one_pow_mul_iteratedDeriv_snd`.
* Second-order Euler-iteration counterexamples:
  `Papers.arxiv_2402_18931.not_iterEuler_sq_discreteAppellF4₁_eq`,
  `Papers.arxiv_2402_18931.not_iterEuler_sq_discreteAppellF4₂_eq`,
  `Papers.arxiv_2402_18931.quarter_zero_mem_hornDomain`,
  `Papers.arxiv_2402_18931.not_iterEuler_sq_discreteAppellF4₁_eq_at_quarter`,
  `Papers.arxiv_2402_18931.not_iterEuler_sq_discreteAppellF4₂_eq_at_quarter`.
* Fractional-power `iteratedDeriv r` shift identities on `Complex.slitPlane`:
  `Papers.arxiv_2402_18931.discreteAppellF4₁_iteratedDeriv_cpow_b_add_fst`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁_iteratedDeriv_cpow_b_add_snd`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁_iteratedDeriv_cpow_a_add_fst`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁_iteratedDeriv_cpow_a_add_snd`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁_iteratedDeriv_cpow_c₁_sub_fst`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁_iteratedDeriv_cpow_c₂_sub_snd`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂_iteratedDeriv_cpow_b_add_fst`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂_iteratedDeriv_cpow_b_add_snd`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂_iteratedDeriv_cpow_a_add_fst`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂_iteratedDeriv_cpow_a_add_snd`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂_iteratedDeriv_cpow_c₁_sub_fst`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂_iteratedDeriv_cpow_c₂_sub_snd`.
* Positive non-vacuity witnesses inside Horn's domain:
  `Papers.arxiv_2402_18931.discreteAppellF4₁_diffFormulas_witness`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂_diffFormulas_witness`.

## Source correspondence

* `main.tex` (`arXiv:2402.18931v2`, `namespace Papers.arxiv_2402_18931`):
  - Section 3 (`lines 330–345`, , ): forward-difference identities,
    `r = 1` Euler formulas, repaired all-`r` differential formulas, and `r = 2` counterexample.
  - Section 3 (`lines 384–400`, ): six `iteratedDeriv r` shift identities on
    `Complex.slitPlane` for `discreteAppellF4₁`.
  - Section 6.1 (`lines 688–719`): `r = 1` Euler formulas, repaired all-`r` differential formulas
    (`k` general and `k = 1`), and `r = 2` counterexample for `discreteAppellF4₂`.
  - Section 6.1 (`lines 720–734`): six `iteratedDeriv r` shift identities on `Complex.slitPlane`
    for `discreteAppellF4₂`.

## Formalization Notes

* Section 3 (`lines 340–343`) and Section 6.1 (`lines 700–703`, `lines 715–718`) of
  `arXiv:2402.18931v2` state the $r$-th order differential formulas with $(\theta)^r$ and
  $(\phi)^r$ ($\theta = x \frac{\partial}{\partial x}$, $\phi = y \frac{\partial}{\partial y}$).
  These hold for $r = 1$, while for $r \ge 2$ the matching operator is
  $x^r \frac{\partial^r}{\partial x^r}$ (and $y^r \frac{\partial^r}{\partial y^r}$). At $r = 2$
  and $(a, b, c_1, c_2, t_1, k_1, x, y) = (1, 1, 1, 1, 1, 1, 1 / 4, 0)$ inside Horn's domain
  (resp. $(t, k) = (1, 1)$, and likewise at $x = 1$), $(\theta)^2$ equals $x$ whereas the
  right-hand side is $0$ (`not_iterEuler_sq_discreteAppellF4₁_eq_at_quarter`,
  `not_iterEuler_sq_discreteAppellF4₂_eq_at_quarter`).
-/

public section

noncomputable section

namespace Papers.arxiv_2402_18931

open Hypergeometric

open Complex Finset Polynomial
open scoped Nat fwdDiff

/-! ### 1. Pochhammer, Power-Series, and Finite-Sum Helpers -/

private lemma ascPochhammer_eval_add (p q : ℕ) (u : ℂ) :
    (ascPochhammer ℂ (p + q)).eval u =
      (ascPochhammer ℂ p).eval u * (ascPochhammer ℂ q).eval (u + p) := by
  rw [← ascPochhammer_mul, eval_mul, eval_comp, eval_add, eval_X, eval_natCast]

private lemma neg_one_pow_ascPochhammer_add (r k m : ℕ) (t : ℂ) :
    (-1 : ℂ) ^ ((m + r) * k) * (ascPochhammer ℂ ((m + r) * k)).eval (-t) =
      ((-1 : ℂ) ^ (r * k) * (ascPochhammer ℂ (r * k)).eval (-t)) *
        ((-1 : ℂ) ^ (m * k) * (ascPochhammer ℂ (m * k)).eval (-(t - (r * k : ℕ)))) := by
  rw [add_mul, add_comm (m * k) (r * k), pow_add, ascPochhammer_eval_add,
    show -(t - ((r * k : ℕ) : ℂ)) = -t + ((r * k : ℕ) : ℂ) by ring]; ring

private lemma pochhammer_descFactorial_shift (a b : ℂ) {c₁ : ℂ} (c₂ : ℂ)
    (hc₁ : ∀ k : ℕ, c₁ + (k : ℂ) ≠ 0) (r m' n : ℕ) (D : ℂ) :
    (Nat.descFactorial (r + m') r : ℂ) *
        ((ascPochhammer ℂ (r + (m' + n))).eval a * (ascPochhammer ℂ (r + (m' + n))).eval b * D /
          ((ascPochhammer ℂ (r + m')).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
            (((r + m')! : ℂ) * (n ! : ℂ)))) =
      ((ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b / (ascPochhammer ℂ r).eval c₁) *
        ((ascPochhammer ℂ (m' + n)).eval (a + r) * (ascPochhammer ℂ (m' + n)).eval (b + r) * D /
          ((ascPochhammer ℂ m').eval (c₁ + r) * (ascPochhammer ℂ n).eval c₂ *
            ((m' ! : ℂ) * (n ! : ℂ)))) := by
  have hm : (m' ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m'.factorial_ne_zero
  have hrm : (((r + m')! : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (r + m').factorial_ne_zero
  have hnat : (m' ! : ℂ) * (Nat.descFactorial (r + m') r : ℂ) = (((r + m')! : ℂ)) := by
    exact_mod_cast by
      simpa only [Nat.add_sub_cancel_left] using
        Nat.factorial_mul_descFactorial (Nat.le_add_right r m')
  have hfac : (Nat.descFactorial (r + m') r : ℂ) * (((r + m')! : ℂ))⁻¹ = (m' ! : ℂ)⁻¹ := by
    rw [mul_inv_eq_iff_eq_mul₀ hrm, eq_inv_mul_iff_mul_eq₀ hm, hnat]
  have hcr := ascPochhammer_eval_ne_zero_of_add_ne_zero hc₁ r
  have hcm' := ascPochhammer_eval_ne_zero_of_add_ne_zero (fun k ↦ by
    rw [show c₁ + (r : ℂ) + (k : ℂ) = c₁ + ((r + k : ℕ) : ℂ) by push_cast; ring]
    exact hc₁ (r + k)) m'
  have hinv : ((ascPochhammer ℂ (r + m')).eval c₁)⁻¹ =
      ((ascPochhammer ℂ r).eval c₁)⁻¹ * ((ascPochhammer ℂ m').eval (c₁ + (r : ℂ)))⁻¹ := by
    rw [ascPochhammer_eval_add]
    exact (eq_inv_of_mul_eq_one_left (by
      rw [mul_mul_mul_comm, inv_mul_cancel₀ hcr, inv_mul_cancel₀ hcm', one_mul])).symm
  rw [ascPochhammer_eval_add r (m' + n) a, ascPochhammer_eval_add r (m' + n) b]
  simp only [div_eq_mul_inv, mul_inv, hinv]
  linear_combination ((ascPochhammer ℂ r).eval a * (ascPochhammer ℂ (m' + n)).eval (a + r) *
    (ascPochhammer ℂ r).eval b * (ascPochhammer ℂ (m' + n)).eval (b + r) * D *
    ((ascPochhammer ℂ r).eval c₁)⁻¹ * ((ascPochhammer ℂ m').eval (c₁ + r))⁻¹ *
    ((ascPochhammer ℂ n).eval c₂)⁻¹ * (n ! : ℂ)⁻¹) * hfac

private lemma cpow_b_add_coeff_eq (b : ℂ) (r m n : ℕ) (num_a_D den : ℂ) :
    (descPochhammer ℂ r).eval ((b + (r : ℂ) - 1) + (m : ℂ) + (n : ℂ)) *
        ((ascPochhammer ℂ (m + n)).eval b * num_a_D / den) =
      (ascPochhammer ℂ r).eval b *
        ((ascPochhammer ℂ (m + n)).eval (b + (r : ℂ)) * num_a_D / den) := by
  have hmul : (descPochhammer ℂ r).eval (b + (r : ℂ) - 1 + (m : ℂ) + (n : ℂ)) *
      (ascPochhammer ℂ (m + n)).eval b =
      (ascPochhammer ℂ r).eval b * (ascPochhammer ℂ (m + n)).eval (b + (r : ℂ)) := by
    rw [descPochhammer_eval_eq_ascPochhammer, show b + (r : ℂ) - 1 + (m : ℂ) + (n : ℂ) -
        (r : ℂ) + 1 = b + ((m + n : ℕ) : ℂ) by push_cast; ring,
      mul_comm, ← ascPochhammer_eval_add, add_comm (m + n) r, ascPochhammer_eval_add]
  simp only [div_eq_mul_inv]; linear_combination (num_a_D * den⁻¹) * hmul

private lemma cpow_c₁_sub_coeff_eq {c₁ : ℂ} (r m : ℕ)
    (hc₁ : ∀ n : ℕ, c₁ - (r : ℂ) + (n : ℂ) ≠ 0) (num den_rest : ℂ) :
    (descPochhammer ℂ r).eval ((c₁ - 1) + (m : ℂ)) *
        (num / ((ascPochhammer ℂ m).eval c₁ * den_rest)) =
      ((-1 : ℂ) ^ r * (ascPochhammer ℂ r).eval (1 - c₁)) *
        (num / ((ascPochhammer ℂ m).eval (c₁ - (r : ℂ)) * den_rest)) := by
  have hc_add : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0 := fun n ↦ by
    rw [show c₁ + (n : ℂ) = c₁ - (r : ℂ) + ((r + n : ℕ) : ℂ) by push_cast; ring]; exact hc₁ (r + n)
  have hneg : (-1 : ℂ) ^ r * (ascPochhammer ℂ r).eval (1 - c₁) =
      (ascPochhammer ℂ r).eval (c₁ - (r : ℂ)) := by
    rw [show (1 - c₁ : ℂ) = -(c₁ - 1) by ring, ascPochhammer_eval_neg_eq_descPochhammer,
      ← mul_assoc, ← mul_pow, show (-1 : ℂ) * (-1) = 1 by ring, one_pow, one_mul,
      descPochhammer_eval_eq_ascPochhammer]
    congr 1; ring
  have hdiv : (descPochhammer ℂ r).eval (c₁ - 1 + (m : ℂ)) / (ascPochhammer ℂ m).eval c₁ =
      (-1 : ℂ) ^ r * (ascPochhammer ℂ r).eval (1 - c₁) /
        (ascPochhammer ℂ m).eval (c₁ - (r : ℂ)) := by
    rw [descPochhammer_eval_eq_ascPochhammer, show c₁ - 1 + (m : ℂ) - (r : ℂ) + 1 =
        c₁ - (r : ℂ) + (m : ℂ) by ring, hneg, div_eq_div_iff
        (ascPochhammer_eval_ne_zero_of_add_ne_zero hc_add m)
        (ascPochhammer_eval_ne_zero_of_add_ne_zero hc₁ m),
      mul_comm _ ((ascPochhammer ℂ m).eval (c₁ - (r : ℂ))),
      ← ascPochhammer_eval_add, add_comm m r, ascPochhammer_eval_add, sub_add_cancel]
  simp only [div_eq_mul_inv, mul_inv] at hdiv ⊢; linear_combination (num * den_rest⁻¹) * hdiv

private lemma coeff_fwdDiff_iter {R : Type*} [CommRing R] (nu : Fin 2 →₀ ℕ) (r : ℕ)
    (F : ℂ → MvPowerSeries (Fin 2) R) (t : ℂ) :
    MvPowerSeries.coeff nu (Δ_[1]^[r] F t) =
      Δ_[1]^[r] (fun s ↦ MvPowerSeries.coeff nu (F s)) t := by
  induction r generalizing F with
  | zero => simp
  | succ r ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih (Δ_[1] F)]; rfl

private lemma mvps_pderiv_iter (i : Fin 2) (r : ℕ) (C C' : ℕ → ℕ → ℂ) (sc : ℂ)
    (f g : MvPowerSeries (Fin 2) ℂ) (hf : ∀ nu, MvPowerSeries.coeff nu f = C (nu 0) (nu 1))
    (hg : ∀ nu, MvPowerSeries.coeff nu g = C' (nu 0) (nu 1))
    (hC : ∀ nu : Fin 2 →₀ ℕ, r ≤ nu i → (Nat.descFactorial (nu i) r : ℂ) * C (nu 0) (nu 1) =
      sc * C' ((nu - Finsupp.single i r) 0) ((nu - Finsupp.single i r) 1)) :
    MvPowerSeries.X i ^ r * (MvPowerSeries.pderiv i)^[r] f = sc • (MvPowerSeries.X i ^ r * g) := by
  ext nu
  rw [MvPowerSeries.coeff_X_pow_mul_pderiv_iter, MvPowerSeries.coeff_smul, MvPowerSeries.X_pow_eq,
    MvPowerSeries.coeff_monomial_mul, hf, hg]
  split_ifs with hle
  · rw [one_mul]; exact hC nu (Finsupp.single_le_iff.mp hle)
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge (Finsupp.single_le_iff.not.mp hle)),
      Nat.cast_zero, zero_mul, mul_zero]

private lemma mvps_pderiv_iter_fst (r : ℕ) (C C' : ℕ → ℕ → ℂ) (sc : ℂ)
    (f g : MvPowerSeries (Fin 2) ℂ) (hf : ∀ nu, MvPowerSeries.coeff nu f = C (nu 0) (nu 1))
    (hg : ∀ nu, MvPowerSeries.coeff nu g = C' (nu 0) (nu 1))
    (hC : ∀ m n : ℕ, r ≤ m → (Nat.descFactorial m r : ℂ) * C m n = sc * C' (m - r) n) :
    MvPowerSeries.X 0 ^ r * (MvPowerSeries.pderiv (0 : Fin 2))^[r] f =
      sc • (MvPowerSeries.X 0 ^ r * g) :=
  mvps_pderiv_iter 0 r C C' sc f g hf hg fun nu hle ↦ by
    simpa only [Finsupp.tsub_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte, tsub_zero]
      using hC (nu 0) (nu 1) hle

private lemma mvps_pderiv_iter_snd (r : ℕ) (C C' : ℕ → ℕ → ℂ) (sc : ℂ)
    (f g : MvPowerSeries (Fin 2) ℂ) (hf : ∀ nu, MvPowerSeries.coeff nu f = C (nu 0) (nu 1))
    (hg : ∀ nu, MvPowerSeries.coeff nu g = C' (nu 0) (nu 1))
    (hC : ∀ m n : ℕ, r ≤ n → (Nat.descFactorial n r : ℂ) * C m n = sc * C' m (n - r)) :
    MvPowerSeries.X 1 ^ r * (MvPowerSeries.pderiv (1 : Fin 2))^[r] f =
      sc • (MvPowerSeries.X 1 ^ r * g) :=
  mvps_pderiv_iter 1 r C C' sc f g hf hg fun nu hle ↦ by
    simpa only [Finsupp.tsub_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte, tsub_zero]
      using hC (nu 0) (nu 1) hle

private lemma bivFun_pow_mul_iteratedDeriv_fst_cases (r : ℕ) (C C' : ℕ → ℕ → ℂ)
    (F F' : ℂ → ℂ → ℂ) (sc : ℂ)
    (hF : ∀ M N, (∀ m n, M ≤ m ∨ N ≤ n → C m n = 0) →
      ∀ u v, F u v = ∑ m ∈ range M, ∑ n ∈ range N, C m n * u ^ m * v ^ n)
    (hF' : ∀ M' N, (∀ m' n, M' ≤ m' ∨ N ≤ n → C' m' n = 0) →
      ∀ u v, F' u v = ∑ m' ∈ range M', ∑ n ∈ range N, C' m' n * u ^ m' * v ^ n)
    (hC : ∀ m n : ℕ, r ≤ m → (Nat.descFactorial m r : ℂ) * C m n = sc * C' (m - r) n)
    (hcase : (∃ M' N : ℕ, (∀ m n, M' + r ≤ m ∨ N ≤ n → C m n = 0) ∧
        (∀ m' n, M' ≤ m' ∨ N ≤ n → C' m' n = 0)) ∨
      (∃ M N : ℕ, (∀ m n, M ≤ m ∨ N ≤ n → C m n = 0) ∧
        (∀ m < M, ∀ n < N, (Nat.descFactorial m r : ℂ) * C m n = 0) ∧ sc = 0)) (x y : ℂ) :
    x ^ r * iteratedDeriv r (fun u ↦ F u y) x = sc * x ^ r * F' x y := by
  rcases hcase with ⟨M', N, hs₁, hs₂⟩ | ⟨M, N, hs, hzero, hsc⟩
  · rw [show (fun u ↦ F u y) = _ from funext fun u ↦ hF _ _ hs₁ u y,
      bivariateFinsetSum_pow_mul_iteratedDeriv_fst, add_comm M' r, Finset.sum_range_add,
      bivariateFinsetSum_eq_zero_of_coeff (fun m hm _ _ ↦ by
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr hm, Nat.cast_zero, zero_mul]) x y,
      zero_add, hF' _ _ hs₂ x y, Finset.mul_sum]
    refine sum_congr rfl fun m' _ ↦ ?_; rw [Finset.mul_sum]
    refine sum_congr rfl fun n _ ↦ ?_
    have hstep := hC (r + m') n (Nat.le_add_right r m')
    rw [Nat.add_sub_cancel_left] at hstep; rw [pow_add]
    linear_combination x ^ r * x ^ m' * y ^ n * hstep
  · rw [show (fun u ↦ F u y) = _ from funext fun u ↦ hF _ _ hs u y,
      bivariateFinsetSum_pow_mul_iteratedDeriv_fst,
      bivariateFinsetSum_eq_zero_of_coeff hzero x y, hsc, zero_mul, zero_mul]

private lemma bivFun_neg_nat_case {r L : ℕ} {C C' : ℕ → ℕ → ℂ} {sc : ℂ}
    (hs : ∀ m n, L < m + n → C m n = 0)
    (hs' : r ≤ L → ∀ m n, L - r < m + n → C' m n = 0)
    (hsc : ¬ r ≤ L → sc = 0) :
    (∃ M' N : ℕ, (∀ m n, M' + r ≤ m ∨ N ≤ n → C m n = 0) ∧
        (∀ m' n, M' ≤ m' ∨ N ≤ n → C' m' n = 0)) ∨
      (∃ M N : ℕ, (∀ m n, M ≤ m ∨ N ≤ n → C m n = 0) ∧
        (∀ m < M, ∀ n < N, (Nat.descFactorial m r : ℂ) * C m n = 0) ∧ sc = 0) := by
  by_cases hL : r ≤ L
  · exact Or.inl ⟨L - r + 1, L + 1, fun _ _ _ ↦ hs _ _ (by omega),
      fun _ _ _ ↦ hs' hL _ _ (by omega)⟩
  · exact Or.inr ⟨L + 1, L + 1, fun _ _ _ ↦ hs _ _ (by omega),
      fun m _ _ _ ↦ by
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, zero_mul], hsc hL⟩

private lemma bivFun_cpow_diag_fst_shift (M N r : ℕ) (c : ℂ) (C C' : ℕ → ℕ → ℂ)
    (F F' : ℂ → ℂ → ℂ) (sc : ℂ)
    (hF : ∀ u v, F u v = ∑ m ∈ range M, ∑ n ∈ range N, C m n * u ^ m * v ^ n)
    (hF' : ∀ u v, F' u v = ∑ m ∈ range M, ∑ n ∈ range N, C' m n * u ^ m * v ^ n)
    (hC : ∀ m n : ℕ, (descPochhammer ℂ r).eval (c + (m : ℂ) + (n : ℂ)) * C m n = sc * C' m n)
    {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ) :
    iteratedDeriv r (fun u : ℂ ↦ u ^ c * F u (u * y)) x = x ^ (c - r) * sc * F' x (x * y) := by
  rw [show (fun u : ℂ ↦ u ^ c * F u (u * y)) = _ from funext fun u ↦ by rw [hF u (u * y)],
    iteratedDeriv_cpow_mul_bivariateFinsetSum_diag_fst r M N c C hx y, hF' x (x * y), mul_assoc]
  congr 1; rw [Finset.mul_sum]
  refine sum_congr rfl fun m _ ↦ ?_; rw [Finset.mul_sum]
  exact sum_congr rfl fun n _ ↦ by linear_combination x ^ m * (x * y) ^ n * hC m n

private lemma bivFun_cpow_b_add_fst_cases (b : ℂ) (r : ℕ) (C C' : ℕ → ℕ → ℂ)
    (F F' : ℂ → ℂ → ℂ)
    (hF : ∀ M N, (∀ m n, M ≤ m ∨ N ≤ n → C m n = 0) →
      ∀ u v, F u v = ∑ m ∈ range M, ∑ n ∈ range N, C m n * u ^ m * v ^ n)
    (hF' : ∀ M N, (∀ m n, M ≤ m ∨ N ≤ n → C' m n = 0) →
      ∀ u v, F' u v = ∑ m ∈ range M, ∑ n ∈ range N, C' m n * u ^ m * v ^ n)
    (hC : ∀ m n : ℕ, (descPochhammer ℂ r).eval ((b + (r : ℂ) - 1) + m + n) * C m n =
      (ascPochhammer ℂ r).eval b * C' m n)
    (hcase : (∃ M N : ℕ, (∀ m n, M ≤ m ∨ N ≤ n → C m n = 0) ∧
        (∀ m n, M ≤ m ∨ N ≤ n → C' m n = 0)) ∨
      (∃ L : ℕ, b = -(L : ℂ) ∧ (∀ m n, L < m + n → C m n = 0) ∧
        (r ≤ L → ∀ m n, L - r < m + n → C' m n = 0)))
    {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ) :
    iteratedDeriv r (fun u : ℂ ↦ u ^ (b + r - 1) * F u (u * y)) x =
      x ^ (b - 1) * (ascPochhammer ℂ r).eval b * F' x (x * y) := by
  rcases hcase with ⟨M, N, hs₁, hs₂⟩ | ⟨L, hb, hs₁, hs₂⟩
  · rw [bivFun_cpow_diag_fst_shift M N r (b + r - 1) C C' F F' ((ascPochhammer ℂ r).eval b)
      (hF _ _ hs₁) (hF' _ _ hs₂) hC hx y, show b + (r : ℂ) - 1 - (r : ℂ) = b - 1 by ring]
  · by_cases hL : r ≤ L
    · rw [bivFun_cpow_diag_fst_shift (L + 1) (L + 1) r (b + r - 1) C C' F F'
        ((ascPochhammer ℂ r).eval b) (hF _ _ (fun _ _ _ ↦ hs₁ _ _ (by omega)))
        (hF' _ _ (fun _ _ _ ↦ hs₂ hL _ _ (by omega))) hC hx y,
        show b + (r : ℂ) - 1 - (r : ℂ) = b - 1 by ring]
    · rw [show (fun u : ℂ ↦ u ^ (b + r - 1) * F u (u * y)) = _ from
          funext fun u ↦ by rw [hF (L + 1) (L + 1) (fun _ _ _ ↦ hs₁ _ _ (by omega)) u (u * y)],
        iteratedDeriv_cpow_mul_bivariateFinsetSum_diag_fst r (L + 1) (L + 1) (b + r - 1) C hx y]
      have hlhs : ∑ m ∈ range (L + 1), ∑ n ∈ range (L + 1),
          (descPochhammer ℂ r).eval ((b + (r : ℂ) - 1) + m + n) * C m n * x ^ m * (x * y) ^ n =
          0 := by
        refine bivariateFinsetSum_eq_zero_of_coeff (fun m _ n _ ↦ ?_) x (x * y)
        by_cases hmn : L < m + n
        · rw [hs₁ m n hmn, mul_zero]
        · have hev : (b + (r : ℂ) - 1) + m + n = ((r - 1 - L + m + n : ℕ) : ℂ) := by
            rw [hb, Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
              Nat.cast_one]; ring
          rw [hev, descPochhammer_eval_natCast_of_lt (by omega), zero_mul]
      rw [hlhs, mul_zero, hb, ascPochhammer_eval_neg_natCast_of_lt (Nat.lt_of_not_ge hL),
        mul_zero, zero_mul]

private lemma bivFun_cpow_c₁_sub_of_support {c₁ : ℂ} (r M N M' N' : ℕ)
    (C₁ C₂ : ℕ → ℕ → ℂ) (F₁ F₂ : ℂ → ℂ → ℂ)
    (hs₁ : ∀ m n, M ≤ m ∨ N ≤ n → C₁ m n = 0) (hs₂ : ∀ m n, M' ≤ m ∨ N' ≤ n → C₂ m n = 0)
    (hF₁ : ∀ M₀ N₀, (∀ m n, M₀ ≤ m ∨ N₀ ≤ n → C₁ m n = 0) →
      ∀ u v, F₁ u v = ∑ m ∈ range M₀, ∑ n ∈ range N₀, C₁ m n * u ^ m * v ^ n)
    (hF₂ : ∀ M₀ N₀, (∀ m n, M₀ ≤ m ∨ N₀ ≤ n → C₂ m n = 0) →
      ∀ u v, F₂ u v = ∑ m ∈ range M₀, ∑ n ∈ range N₀, C₂ m n * u ^ m * v ^ n)
    (hC : ∀ m n : ℕ, (descPochhammer ℂ r).eval ((c₁ - 1) + (m : ℂ)) * C₁ m n =
      ((-1 : ℂ) ^ r * (ascPochhammer ℂ r).eval (1 - c₁)) * C₂ m n)
    {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ) :
    iteratedDeriv r (fun u : ℂ ↦ u ^ (c₁ - 1) * F₁ u y) x =
      (-1 : ℂ) ^ r * (ascPochhammer ℂ r).eval (1 - c₁) * x ^ (c₁ - r - 1) * F₂ x y := by
  have hs₁' : ∀ m n, max M M' ≤ m ∨ max N N' ≤ n → C₁ m n = 0 := fun m n h ↦
    hs₁ m n (h.imp (fun hm ↦ (le_max_left M M').trans hm) (fun hn ↦ (le_max_left N N').trans hn))
  have hs₂' : ∀ m n, max M M' ≤ m ∨ max N N' ≤ n → C₂ m n = 0 := fun m n h ↦
    hs₂ m n (h.imp (fun hm ↦ (le_max_right M M').trans hm) (fun hn ↦ (le_max_right N N').trans hn))
  rw [show (fun u : ℂ ↦ u ^ (c₁ - 1) * F₁ u y) = _ from funext fun u ↦ by rw [hF₁ _ _ hs₁' u y],
    iteratedDeriv_cpow_mul_bivariateFinsetSum_fst r (max M M') (max N N') (c₁ - 1) C₁ hx y,
    hF₂ _ _ hs₂' x y, show c₁ - 1 - (r : ℂ) = c₁ - r - 1 by ring,
    mul_comm ((-1 : ℂ) ^ r * (ascPochhammer ℂ r).eval (1 - c₁)) (x ^ (c₁ - r - 1)),
    mul_assoc (x ^ (c₁ - r - 1))]
  congr 1; rw [Finset.mul_sum]
  refine sum_congr rfl fun m _ ↦ ?_; rw [Finset.mul_sum]
  exact sum_congr rfl fun n _ ↦ by linear_combination x ^ m * y ^ n * hC m n

private lemma discreteAppellF4₁Coeff_swap (a b c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ m n : ℕ) :
    discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k₁ k₂ m n =
      discreteAppellF4₁Coeff a b c₂ c₁ t₂ t₁ k₂ k₁ n m := by
  simp only [discreteAppellF4₁Coeff_def, add_comm m n]; ring

private lemma discreteAppellF4₂Coeff_swap (a b c₁ c₂ t : ℂ) (k m n : ℕ) :
    discreteAppellF4₂Coeff a b c₁ c₂ t k m n = discreteAppellF4₂Coeff a b c₂ c₁ t k n m := by
  simp only [discreteAppellF4₂Coeff_def, add_comm m n]; ring

private lemma discreteAppellF4₁Coeff_descFactorial_add_fst (a b : ℂ) {c₁ : ℂ} (c₂ t₁ t₂ : ℂ)
    (k₁ k₂ r m n : ℕ) (hc₁ : ∀ k : ℕ, c₁ + (k : ℂ) ≠ 0) (hr : r ≤ m) :
    (Nat.descFactorial m r : ℂ) * discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k₁ k₂ m n =
      (((-1 : ℂ) ^ (r * k₁) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b *
        (ascPochhammer ℂ (r * k₁)).eval (-t₁)) / (ascPochhammer ℂ r).eval c₁) *
        discreteAppellF4₁Coeff (a + r) (b + r) (c₁ + r) c₂ (t₁ - (r * k₁ : ℕ)) t₂ k₁ k₂
          (m - r) n := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hr; rw [Nat.add_sub_cancel]
  have hshift := pochhammer_descFactorial_shift a b c₂ hc₁ r m' n
    ((-1 : ℂ) ^ (m' * k₁) * (ascPochhammer ℂ (m' * k₁)).eval (-(t₁ - (r * k₁ : ℕ))) *
      ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂)))
  rw [discreteAppellF4₁Coeff_def, discreteAppellF4₁Coeff_def, neg_one_pow_ascPochhammer_add,
    show m' + r + n = r + (m' + n) by omega, show m' + r = r + m' by omega]
  simp only [div_eq_mul_inv] at hshift ⊢
  linear_combination ((-1 : ℂ) ^ (r * k₁) * (ascPochhammer ℂ (r * k₁)).eval (-t₁)) * hshift

private lemma discreteAppellF4₂Coeff_descFactorial_add_fst (a b : ℂ) {c₁ : ℂ} (c₂ t : ℂ)
    (k r m n : ℕ) (hc₁ : ∀ j : ℕ, c₁ + (j : ℂ) ≠ 0) (hr : r ≤ m) :
    (Nat.descFactorial m r : ℂ) * discreteAppellF4₂Coeff a b c₁ c₂ t k m n =
      (((-1 : ℂ) ^ (r * k) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b *
        (ascPochhammer ℂ (r * k)).eval (-t)) / (ascPochhammer ℂ r).eval c₁) *
        discreteAppellF4₂Coeff (a + r) (b + r) (c₁ + r) c₂ (t - (r * k : ℕ)) k (m - r) n := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hr; rw [Nat.add_sub_cancel]
  have hshift := pochhammer_descFactorial_shift a b c₂ hc₁ r m' n
    ((-1 : ℂ) ^ ((m' + n) * k) * (ascPochhammer ℂ ((m' + n) * k)).eval (-(t - (r * k : ℕ))))
  rw [discreteAppellF4₂Coeff_def, discreteAppellF4₂Coeff_def,
    show m' + r + n = r + (m' + n) by omega,
    show (r + (m' + n)) * k = ((m' + n) + r) * k by ring_nf,
    neg_one_pow_ascPochhammer_add, show m' + r = r + m' by omega]
  simp only [div_eq_mul_inv] at hshift ⊢
  linear_combination ((-1 : ℂ) ^ (r * k) * (ascPochhammer ℂ (r * k)).eval (-t)) * hshift

/-! ### 2. Forward-Difference Formulae for $\mathcal{F}_4^{(1)}$ -/

private lemma discreteAppellF4₁Coeff_fwdDiff_iter_fst (a b : ℂ) {c₁ : ℂ} (c₂ t₁ t₂ : ℂ)
    (k₂ r m n : ℕ) (hc₁ : ∀ k : ℕ, c₁ + (k : ℂ) ≠ 0) :
    Δ_[1]^[r] (fun s ↦ discreteAppellF4₁Coeff a b c₁ c₂ s t₂ 1 k₂ m n) t₁ =
      if r ≤ m then
        ((ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b / (ascPochhammer ℂ r).eval c₁) *
          discreteAppellF4₁Coeff (a + r) (b + r) (c₁ + r) c₂ t₁ t₂ 1 k₂ (m - r) n
      else 0 := by
  let A : ℂ := ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ (m + n)).eval b *
    ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂))) /
    ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ * ((m ! : ℂ) * (n ! : ℂ)))
  have hfn : (fun s ↦ discreteAppellF4₁Coeff a b c₁ c₂ s t₂ 1 k₂ m n) =
      A • fun s ↦ (-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval (-s) := funext fun s ↦ by
    rw [discreteAppellF4₁Coeff_def, Pi.smul_apply, smul_eq_mul, mul_one]; dsimp only [A]; ring
  rw [hfn, fwdDiff_iter_const_smul, Pi.smul_apply, smul_eq_mul,
    DiscreteDiff.fwdDiff_iter_neg_one_pow_ascPochhammer]
  split_ifs with hrm
  · obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hrm; rw [Nat.add_sub_cancel]
    have hshift := pochhammer_descFactorial_shift a b c₂ hc₁ r m' n
      ((-1 : ℂ) ^ m' * (ascPochhammer ℂ m').eval (-t₁) *
        ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂)))
    dsimp only [A]
    rw [discreteAppellF4₁Coeff_def, mul_one, show m' + r + n = r + (m' + n) by omega,
      show m' + r = r + m' by omega]
    convert hshift using 1 <;> ring
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hrm), Nat.cast_zero, zero_mul,
      mul_zero]

private lemma discreteAppellF4₁Coeff_fwdDiff_iter_snd (a b c₁ : ℂ) {c₂ : ℂ} (t₁ t₂ : ℂ)
    (k₁ r m n : ℕ) (hc₂ : ∀ k : ℕ, c₂ + (k : ℂ) ≠ 0) :
    Δ_[1]^[r] (fun s ↦ discreteAppellF4₁Coeff a b c₁ c₂ t₁ s k₁ 1 m n) t₂ =
      if r ≤ n then
        ((ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b / (ascPochhammer ℂ r).eval c₂) *
          discreteAppellF4₁Coeff (a + r) (b + r) c₁ (c₂ + r) t₁ t₂ k₁ 1 m (n - r)
      else 0 := by
  rw [show (fun s ↦ discreteAppellF4₁Coeff a b c₁ c₂ t₁ s k₁ 1 m n) = _ from
      funext fun s ↦ discreteAppellF4₁Coeff_swap a b c₁ c₂ t₁ s k₁ 1 m n,
    discreteAppellF4₁Coeff_fwdDiff_iter_fst a b c₁ t₂ t₁ k₁ r n m hc₂]
  split_ifs <;> [rw [discreteAppellF4₁Coeff_swap]; rfl]

/-- Formal `MvPowerSeries` forward-difference formula in `t₁` at `k₁ = 1` for
`discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_fwdDiff_iter_fst (a b : ℂ) {c₁ : ℂ} (c₂ t₁ t₂ : ℂ)
    (k₂ r : ℕ) (hc₁ : ∀ k : ℕ, c₁ + (k : ℂ) ≠ 0) :
    Δ_[1]^[r] (fun s ↦ discreteAppellF4₁Series a b c₁ c₂ s t₂ 1 k₂) t₁ =
      (((ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b) /
        (ascPochhammer ℂ r).eval c₁) • (MvPowerSeries.X 0 ^ r *
          discreteAppellF4₁Series (a + r) (b + r) (c₁ + r) c₂ t₁ t₂ 1 k₂) := by
  ext nu
  rw [coeff_fwdDiff_iter, MvPowerSeries.coeff_smul, MvPowerSeries.X_pow_eq,
    MvPowerSeries.coeff_monomial_mul]
  simp only [coeff_discreteAppellF4₁Series, Finsupp.single_le_iff]
  rw [discreteAppellF4₁Coeff_fwdDiff_iter_fst a b c₂ t₁ t₂ k₂ r (nu 0) (nu 1) hc₁]
  split_ifs with hle <;> simp [Finsupp.tsub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne]

/-- Formal `MvPowerSeries` forward-difference formula in `t₂` at `k₂ = 1` for
`discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_fwdDiff_iter_snd (a b c₁ : ℂ) {c₂ : ℂ} (t₁ t₂ : ℂ)
    (k₁ r : ℕ) (hc₂ : ∀ k : ℕ, c₂ + (k : ℂ) ≠ 0) :
    Δ_[1]^[r] (fun s ↦ discreteAppellF4₁Series a b c₁ c₂ t₁ s k₁ 1) t₂ =
      (((ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b) /
        (ascPochhammer ℂ r).eval c₂) • (MvPowerSeries.X 1 ^ r *
          discreteAppellF4₁Series (a + r) (b + r) c₁ (c₂ + r) t₁ t₂ k₁ 1) := by
  ext nu
  rw [coeff_fwdDiff_iter, MvPowerSeries.coeff_smul, MvPowerSeries.X_pow_eq,
    MvPowerSeries.coeff_monomial_mul]
  simp only [coeff_discreteAppellF4₁Series, Finsupp.single_le_iff]
  rw [discreteAppellF4₁Coeff_fwdDiff_iter_snd a b c₁ t₁ t₂ k₁ r (nu 0) (nu 1) hc₂]
  split_ifs with hle <;> simp [Finsupp.tsub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne]

private lemma discreteAppellF4₁_fwdDiff_iter_fst_poly {a b c₁ c₂ t₁ t₂ : ℂ} {k₂ r M N : ℕ}
    (hsupp : ∀ j ≤ r, ∀ m n, M ≤ m ∨ N ≤ n →
      discreteAppellF4₁Coeff a b c₁ c₂ (t₁ + j) t₂ 1 k₂ m n = 0) (x y : ℂ) :
    Δ_[1]^[r] (fun s ↦ discreteAppellF4₁ a b c₁ c₂ s t₂ 1 k₂ x y) t₁ =
      ∑ m ∈ range M, ∑ n ∈ range N,
        Δ_[1]^[r] (fun s ↦ discreteAppellF4₁Coeff a b c₁ c₂ s t₂ 1 k₂ m n) t₁ *
          x ^ m * y ^ n := by
  have heq : Δ_[1]^[r] (fun s ↦ discreteAppellF4₁ a b c₁ c₂ s t₂ 1 k₂ x y) t₁ =
      Δ_[1]^[r] (fun s ↦ ∑ m ∈ range M, ∑ n ∈ range N,
        discreteAppellF4₁Coeff a b c₁ c₂ s t₂ 1 k₂ m n * x ^ m * y ^ n) t₁ := by
    rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
    refine sum_congr rfl fun j hj ↦ ?_; rw [nsmul_eq_mul, mul_one]; congr 1
    exact discreteAppellF4₁_eq_sum_of_support (hsupp j (Nat.lt_succ_iff.mp (mem_range.mp hj))) x y
  have hfn : (fun s ↦ ∑ m ∈ range M, ∑ n ∈ range N,
      discreteAppellF4₁Coeff a b c₁ c₂ s t₂ 1 k₂ m n * x ^ m * y ^ n) =
      ∑ m ∈ range M, ∑ n ∈ range N,
        ((x ^ m * y ^ n) • fun s ↦ discreteAppellF4₁Coeff a b c₁ c₂ s t₂ 1 k₂ m n) := by
    ext s; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact sum_congr rfl fun m _ ↦ sum_congr rfl fun n _ ↦ by ring
  rw [heq, hfn, fwdDiff_iter_finsetSum, Finset.sum_apply]
  refine sum_congr rfl fun m _ ↦ ?_; rw [fwdDiff_iter_finsetSum, Finset.sum_apply]
  exact sum_congr rfl fun n _ ↦ by rw [fwdDiff_iter_const_smul, Pi.smul_apply, smul_eq_mul]; ring

private lemma discreteAppellF4₁_fwdDiff_iter_fst_cases (a b : ℂ) {c₁ : ℂ} (c₂ t₁ t₂ : ℂ)
    (k₂ r : ℕ) (hc₁ : ∀ k : ℕ, c₁ + (k : ℂ) ≠ 0)
    (hcase : (∃ M' N : ℕ,
        (∀ j ≤ r, ∀ m n, M' + r ≤ m ∨ N ≤ n →
          discreteAppellF4₁Coeff a b c₁ c₂ (t₁ + j) t₂ 1 k₂ m n = 0) ∧
        (∀ m n, M' ≤ m ∨ N ≤ n →
          discreteAppellF4₁Coeff (a + r) (b + r) (c₁ + r) c₂ t₁ t₂ 1 k₂ m n = 0)) ∨
      (∃ M N : ℕ, M ≤ r ∧
        (∀ j ≤ r, ∀ m n, M ≤ m ∨ N ≤ n →
          discreteAppellF4₁Coeff a b c₁ c₂ (t₁ + j) t₂ 1 k₂ m n = 0) ∧
        (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b = 0)) (x y : ℂ) :
    Δ_[1]^[r] (fun s ↦ discreteAppellF4₁ a b c₁ c₂ s t₂ 1 k₂ x y) t₁ =
      (((ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b * x ^ r) /
        (ascPochhammer ℂ r).eval c₁) *
        discreteAppellF4₁ (a + r) (b + r) (c₁ + r) c₂ t₁ t₂ 1 k₂ x y := by
  rcases hcase with ⟨M', N, hs₁, hs₂⟩ | ⟨M, N, hMr, hs, hz⟩
  · rw [discreteAppellF4₁_fwdDiff_iter_fst_poly hs₁ x y]
    simp_rw [discreteAppellF4₁Coeff_fwdDiff_iter_fst a b c₂ t₁ t₂ k₂ r _ _ hc₁]
    rw [add_comm M' r, Finset.sum_range_add, bivariateFinsetSum_eq_zero_of_coeff
        (fun m hm _ _ ↦ by simp [Nat.not_le.mpr hm]) x y, zero_add,
      discreteAppellF4₁_eq_sum_of_support hs₂ x y, Finset.mul_sum]
    refine sum_congr rfl fun m' _ ↦ ?_; rw [Finset.mul_sum]
    exact sum_congr rfl fun n _ ↦ by
      rw [ite_eq_left (Nat.le_add_right r m'), Nat.add_sub_cancel_left, pow_add]; ring
  · rw [discreteAppellF4₁_fwdDiff_iter_fst_poly hs x y, bivariateFinsetSum_eq_zero_of_coeff
        (fun m hm _ _ ↦ by
          rw [discreteAppellF4₁Coeff_fwdDiff_iter_fst a b c₂ t₁ t₂ k₂ r m _ hc₁,
            ite_eq_right (fun hle ↦ absurd (lt_of_lt_of_le hm hMr) (Nat.not_lt.mpr hle))]) x y,
      show (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b * x ^ r = 0 by
        rw [hz, zero_mul], zero_div, zero_mul]

/-- Analytic forward-difference formula in `t₁` at `k₁ = 1` for `discreteAppellF4₁` when
terminating. -/
theorem discreteAppellF4₁_fwdDiff_iter_fst (a b : ℂ) {c₁ : ℂ} (c₂ t₁ t₂ : ℂ)
    (k₂ r : ℕ) (hc₁ : ∀ k : ℕ, c₁ + (k : ℂ) ≠ 0)
    (hterm : (k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    Δ_[1]^[r] (fun s ↦ discreteAppellF4₁ a b c₁ c₂ s t₂ 1 k₂ x y) t₁ =
      (((ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b * x ^ r) /
        (ascPochhammer ℂ r).eval c₁) *
        discreteAppellF4₁ (a + r) (b + r) (c₁ + r) c₂ t₁ t₂ 1 k₂ x y := by
  refine discreteAppellF4₁_fwdDiff_iter_fst_cases a b c₂ t₁ t₂ k₂ r hc₁ ?_ x y
  rcases hterm with ⟨hk₂, T₁, T₂, ht₁, ht₂⟩ | ⟨L, ha⟩ | ⟨L, hb⟩
  · exact Or.inl ⟨T₁ + 1, T₂ + 1, fun j _ _ _ hmn ↦ hmn.elim
      (fun hm ↦ discreteAppellF4₁Coeff_eq_zero_of_t₁_natCast_le _ _ _ _ _ one_ne_zero
        (by rw [ht₁, Nat.cast_add]) (by omega))
      (fun hn ↦ discreteAppellF4₁Coeff_eq_zero_of_t₂_natCast_le _ _ _ _ _ hk₂ ht₂ hn),
      fun _ _ hmn ↦ hmn.elim
        (fun hm ↦ discreteAppellF4₁Coeff_eq_zero_of_t₁_natCast_le _ _ _ _ _ one_ne_zero ht₁ hm)
        (fun hn ↦ discreteAppellF4₁Coeff_eq_zero_of_t₂_natCast_le _ _ _ _ _ hk₂ ht₂ hn)⟩
  · by_cases hL : r ≤ L
    · exact Or.inl ⟨L - r + 1, L + 1,
        fun _ _ _ _ _ ↦ discreteAppellF4₁Coeff_eq_zero_of_a_neg_natCast _ _ _ _ _ ha (by omega),
        fun _ _ _ ↦ discreteAppellF4₁Coeff_eq_zero_of_a_neg_natCast _ _ _ _ _
          (by rw [ha, Nat.cast_sub hL]; ring) (by omega)⟩
    · exact Or.inr ⟨L + 1, L + 1, by omega,
        fun _ _ _ _ _ ↦ discreteAppellF4₁Coeff_eq_zero_of_a_neg_natCast _ _ _ _ _ ha (by omega),
        by rw [ha, ascPochhammer_eval_neg_natCast_of_lt (Nat.lt_of_not_ge hL), zero_mul]⟩
  · by_cases hL : r ≤ L
    · exact Or.inl ⟨L - r + 1, L + 1,
        fun _ _ _ _ _ ↦ discreteAppellF4₁Coeff_eq_zero_of_b_neg_natCast _ _ _ _ _ hb (by omega),
        fun _ _ _ ↦ discreteAppellF4₁Coeff_eq_zero_of_b_neg_natCast _ _ _ _ _
          (by rw [hb, Nat.cast_sub hL]; ring) (by omega)⟩
    · exact Or.inr ⟨L + 1, L + 1, by omega,
        fun _ _ _ _ _ ↦ discreteAppellF4₁Coeff_eq_zero_of_b_neg_natCast _ _ _ _ _ hb (by omega),
        by rw [hb, ascPochhammer_eval_neg_natCast_of_lt (Nat.lt_of_not_ge hL), mul_zero]⟩

/-- Analytic forward-difference formula in `t₂` at `k₂ = 1` for `discreteAppellF4₁` when
terminating. -/
theorem discreteAppellF4₁_fwdDiff_iter_snd (a b c₁ : ℂ) {c₂ : ℂ} (t₁ t₂ : ℂ)
    (k₁ r : ℕ) (hc₂ : ∀ k : ℕ, c₂ + (k : ℂ) ≠ 0)
    (hterm : (k₁ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    Δ_[1]^[r] (fun s ↦ discreteAppellF4₁ a b c₁ c₂ t₁ s k₁ 1 x y) t₂ =
      (((ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b * y ^ r) /
        (ascPochhammer ℂ r).eval c₂) *
        discreteAppellF4₁ (a + r) (b + r) c₁ (c₂ + r) t₁ t₂ k₁ 1 x y := by
  rw [show (fun s ↦ discreteAppellF4₁ a b c₁ c₂ t₁ s k₁ 1 x y) = _ from
      funext fun s ↦ discreteAppellF4₁_swap a b c₁ c₂ t₁ s k₁ 1 x y,
    discreteAppellF4₁_fwdDiff_iter_fst a b c₁ t₂ t₁ k₁ r hc₂
      (hterm.imp (fun ⟨hk, T₁, T₂, h1, h2⟩ ↦ ⟨hk, T₂, T₁, h2, h1⟩) id) y x,
    discreteAppellF4₁_swap]

/-! ### 3. Euler Operator (`r = 1`), Repaired All-`r`, and `r = 2` Erratum Counterexamples -/

private lemma discreteAppellF4₁_pow_mul_iteratedDeriv_fst_of_coeff {a b c₁ c₂ t₁ t₂ : ℂ}
    {k₁ k₂ r : ℕ}
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)))
    (hcoeff : ∀ m n : ℕ, r ≤ m → (Nat.descFactorial m r : ℂ) *
      discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k₁ k₂ m n =
        (((-1 : ℂ) ^ (r * k₁) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b *
          (ascPochhammer ℂ (r * k₁)).eval (-t₁)) / (ascPochhammer ℂ r).eval c₁) *
          discreteAppellF4₁Coeff (a + r) (b + r) (c₁ + r) c₂ (t₁ - (r * k₁ : ℕ)) t₂ k₁ k₂
            (m - r) n) (x y : ℂ) :
    x ^ r * iteratedDeriv r (fun u ↦ discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂ u y) x =
      (((-1 : ℂ) ^ (r * k₁) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b *
        (ascPochhammer ℂ (r * k₁)).eval (-t₁)) / (ascPochhammer ℂ r).eval c₁) * x ^ r *
        discreteAppellF4₁ (a + r) (b + r) (c₁ + r) c₂ (t₁ - (r * k₁ : ℕ)) t₂ k₁ k₂ x y := by
  refine bivFun_pow_mul_iteratedDeriv_fst_cases r _ _ _ _ _
    (fun _ _ hs ↦ discreteAppellF4₁_eq_sum_of_support hs)
    (fun _ _ hs ↦ discreteAppellF4₁_eq_sum_of_support hs) hcoeff ?_ x y
  rcases hterm with ⟨hk₁, hk₂, T₁, T₂, ht₁, ht₂⟩ | ⟨L, ha⟩ | ⟨L, hb⟩
  · by_cases hT : r * k₁ ≤ T₁
    · exact Or.inl ⟨T₁ + 1, T₂ + 1,
        fun _ _ h ↦ h.elim
          (fun hm ↦ discreteAppellF4₁Coeff_eq_zero_of_t₁_natCast_le _ _ _ _ _ hk₁ ht₁ (by omega))
          (fun hn ↦ discreteAppellF4₁Coeff_eq_zero_of_t₂_natCast_le _ _ _ _ _ hk₂ ht₂ hn),
        fun _ _ h ↦ h.elim
          (fun hm ↦ discreteAppellF4₁Coeff_eq_zero_of_t₁_natCast_le _ _ _ _ _ hk₁
            (by rw [ht₁, Nat.cast_sub hT]) (by omega))
          (fun hn ↦ discreteAppellF4₁Coeff_eq_zero_of_t₂_natCast_le _ _ _ _ _ hk₂ ht₂ hn)⟩
    · exact Or.inr ⟨T₁ + 1, T₂ + 1,
        fun _ _ h ↦ h.elim
          (fun hm ↦ discreteAppellF4₁Coeff_eq_zero_of_t₁_natCast_le _ _ _ _ _ hk₁ ht₁ hm)
          (fun hn ↦ discreteAppellF4₁Coeff_eq_zero_of_t₂_natCast_le _ _ _ _ _ hk₂ ht₂ hn),
        fun m _ _ _ ↦ by
          by_cases hm : m < r
          · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hm, Nat.cast_zero, zero_mul]
          · rw [discreteAppellF4₁Coeff_eq_zero_of_t₁_natCast _ _ _ _ _ ht₁ (lt_of_lt_of_le
              (Nat.lt_of_not_ge hT) (Nat.mul_le_mul_right k₁ (Nat.le_of_not_lt hm))), mul_zero],
        by rw [ht₁, ascPochhammer_eval_neg_natCast_of_lt (Nat.lt_of_not_ge hT), mul_zero, zero_div]⟩
  · exact bivFun_neg_nat_case
      (fun _ _ hmn ↦ discreteAppellF4₁Coeff_eq_zero_of_a_neg_natCast _ _ _ _ _ ha hmn)
      (fun hL _ _ hmn ↦ discreteAppellF4₁Coeff_eq_zero_of_a_neg_natCast _ _ _ _ _
        (by rw [ha, Nat.cast_sub hL]; ring) hmn)
      (fun hL ↦ by simp [ha, ascPochhammer_eval_neg_natCast_of_lt (Nat.lt_of_not_ge hL)])
  · exact bivFun_neg_nat_case
      (fun _ _ hmn ↦ discreteAppellF4₁Coeff_eq_zero_of_b_neg_natCast _ _ _ _ _ hb hmn)
      (fun hL _ _ hmn ↦ discreteAppellF4₁Coeff_eq_zero_of_b_neg_natCast _ _ _ _ _
        (by rw [hb, Nat.cast_sub hL]; ring) hmn)
      (fun hL ↦ by simp [hb, ascPochhammer_eval_neg_natCast_of_lt (Nat.lt_of_not_ge hL)])

private lemma discreteAppellF4₂_pow_mul_iteratedDeriv_fst_of_coeff {a b c₁ c₂ t : ℂ} {k r : ℕ}
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨ (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)))
    (hcoeff : ∀ m n : ℕ, r ≤ m → (Nat.descFactorial m r : ℂ) *
      discreteAppellF4₂Coeff a b c₁ c₂ t k m n =
        (((-1 : ℂ) ^ (r * k) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b *
          (ascPochhammer ℂ (r * k)).eval (-t)) / (ascPochhammer ℂ r).eval c₁) *
          discreteAppellF4₂Coeff (a + r) (b + r) (c₁ + r) c₂ (t - (r * k : ℕ)) k (m - r) n)
    (x y : ℂ) :
    x ^ r * iteratedDeriv r (fun u ↦ discreteAppellF4₂ a b c₁ c₂ t k u y) x =
      (((-1 : ℂ) ^ (r * k) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b *
        (ascPochhammer ℂ (r * k)).eval (-t)) / (ascPochhammer ℂ r).eval c₁) * x ^ r *
        discreteAppellF4₂ (a + r) (b + r) (c₁ + r) c₂ (t - (r * k : ℕ)) k x y := by
  refine bivFun_pow_mul_iteratedDeriv_fst_cases r _ _ _ _ _
    (fun _ _ hs ↦ discreteAppellF4₂_eq_sum_of_support hs)
    (fun _ _ hs ↦ discreteAppellF4₂_eq_sum_of_support hs) hcoeff ?_ x y
  rcases hterm with ⟨hk, T, ht⟩ | ⟨L, ha⟩ | ⟨L, hb⟩
  · by_cases hT : r * k ≤ T
    · exact Or.inl ⟨T + 1, T + 1,
        fun _ _ _ ↦ discreteAppellF4₂Coeff_eq_zero_of_t_natCast_le _ _ _ _ hk ht (by omega),
        fun _ _ _ ↦ discreteAppellF4₂Coeff_eq_zero_of_t_natCast_le _ _ _ _ hk
          (by rw [ht, Nat.cast_sub hT]) (by omega)⟩
    · exact Or.inr ⟨T + 1, T + 1,
        fun _ _ _ ↦ discreteAppellF4₂Coeff_eq_zero_of_t_natCast_le _ _ _ _ hk ht (by omega),
        fun m _ n _ ↦ by
          by_cases hm : m < r
          · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hm, Nat.cast_zero, zero_mul]
          · rw [discreteAppellF4₂Coeff_eq_zero_of_t_natCast _ _ _ _ ht
              (lt_of_lt_of_le (Nat.lt_of_not_ge hT) (Nat.mul_le_mul_right k (by omega))), mul_zero],
        by rw [ht, ascPochhammer_eval_neg_natCast_of_lt (Nat.lt_of_not_ge hT), mul_zero, zero_div]⟩
  · exact bivFun_neg_nat_case
      (fun _ _ hmn ↦ discreteAppellF4₂Coeff_eq_zero_of_a_neg_natCast _ _ _ _ ha hmn)
      (fun hL _ _ hmn ↦ discreteAppellF4₂Coeff_eq_zero_of_a_neg_natCast _ _ _ _
        (by rw [ha, Nat.cast_sub hL]; ring) hmn)
      (fun hL ↦ by simp [ha, ascPochhammer_eval_neg_natCast_of_lt (Nat.lt_of_not_ge hL)])
  · exact bivFun_neg_nat_case
      (fun _ _ hmn ↦ discreteAppellF4₂Coeff_eq_zero_of_b_neg_natCast _ _ _ _ hb hmn)
      (fun hL _ _ hmn ↦ discreteAppellF4₂Coeff_eq_zero_of_b_neg_natCast _ _ _ _
        (by rw [hb, Nat.cast_sub hL]; ring) hmn)
      (fun hL ↦ by simp [hb, ascPochhammer_eval_neg_natCast_of_lt (Nat.lt_of_not_ge hL)])

private lemma one_coeff_left_f4₁ {a b c₁ c₂ t₁ t₂ : ℂ} {k₁ k₂ m n : ℕ}
    (hc₁ : c₁ ≠ 0) (hm : 1 ≤ m) :
    (Nat.descFactorial m 1 : ℂ) * discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k₁ k₂ m n =
      (((-1 : ℂ) ^ k₁ * a * b * (ascPochhammer ℂ k₁).eval (-t₁)) / c₁) *
        discreteAppellF4₁Coeff (a + 1) (b + 1) (c₁ + 1) c₂ (t₁ - k₁) t₂ k₁ k₂ (m - 1) n := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Nat.add_sub_cancel, Nat.descFactorial_one, Nat.cast_add_one, div_mul_eq_mul_div,
    eq_div_iff hc₁]
  linear_combination discreteAppellF4₁Coeff_succ_left_shift a b c₂ t₁ t₂ k₁ k₂ m' n hc₁

private lemma one_coeff_left_f4₂ {a b c₁ c₂ t : ℂ} {k m n : ℕ} (hc₁ : c₁ ≠ 0) (hm : 1 ≤ m) :
    (Nat.descFactorial m 1 : ℂ) * discreteAppellF4₂Coeff a b c₁ c₂ t k m n =
      (((-1 : ℂ) ^ k * a * b * (ascPochhammer ℂ k).eval (-t)) / c₁) *
        discreteAppellF4₂Coeff (a + 1) (b + 1) (c₁ + 1) c₂ (t - k) k (m - 1) n := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Nat.add_sub_cancel, Nat.descFactorial_one, Nat.cast_add_one, div_mul_eq_mul_div,
    eq_div_iff hc₁]
  linear_combination discreteAppellF4₂Coeff_succ_left_shift a b c₂ t k m' n hc₁

/-- First-order formal Euler operator formula (`fst`, `r = 1`) for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_coordEulerOp_fst (a b : ℂ) {c₁ : ℂ} (c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₁ : c₁ ≠ 0) :
    MvPowerSeries.coordEulerOp (0 : Fin 2) (discreteAppellF4₁Series a b c₁ c₂ t₁ t₂ k₁ k₂) =
      (((-1 : ℂ) ^ k₁ * a * b * (ascPochhammer ℂ k₁).eval (-t₁)) / c₁) • (MvPowerSeries.X 0 *
        discreteAppellF4₁Series (a + 1) (b + 1) (c₁ + 1) c₂ (t₁ - k₁) t₂ k₁ k₂) := by
  rw [MvPowerSeries.coordEulerOp_apply, ← pow_one (MvPowerSeries.X (0 : Fin 2)),
    ← Function.iterate_one (MvPowerSeries.pderiv (0 : Fin 2))]
  exact mvps_pderiv_iter_fst 1 _ _ _ _ _
    (fun nu ↦ coeff_discreteAppellF4₁Series a b c₁ c₂ t₁ t₂ k₁ k₂ nu)
    (fun nu ↦ coeff_discreteAppellF4₁Series (a + 1) (b + 1) (c₁ + 1) c₂ (t₁ - k₁) t₂ k₁ k₂ nu)
    (fun _ _ hm ↦ one_coeff_left_f4₁ hc₁ hm)

/-- First-order formal Euler operator formula (`snd`, `r = 1`) for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_coordEulerOp_snd (a b c₁ : ℂ) {c₂ : ℂ} (t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₂ : c₂ ≠ 0) :
    MvPowerSeries.coordEulerOp (1 : Fin 2) (discreteAppellF4₁Series a b c₁ c₂ t₁ t₂ k₁ k₂) =
      (((-1 : ℂ) ^ k₂ * a * b * (ascPochhammer ℂ k₂).eval (-t₂)) / c₂) • (MvPowerSeries.X 1 *
        discreteAppellF4₁Series (a + 1) (b + 1) c₁ (c₂ + 1) t₁ (t₂ - k₂) k₁ k₂) := by
  rw [MvPowerSeries.coordEulerOp_apply, ← pow_one (MvPowerSeries.X (1 : Fin 2)),
    ← Function.iterate_one (MvPowerSeries.pderiv (1 : Fin 2))]
  refine mvps_pderiv_iter_snd 1 _ _ _ _ _
    (fun nu ↦ coeff_discreteAppellF4₁Series a b c₁ c₂ t₁ t₂ k₁ k₂ nu)
    (fun nu ↦ coeff_discreteAppellF4₁Series (a + 1) (b + 1) c₁ (c₂ + 1) t₁ (t₂ - k₂) k₁ k₂ nu)
    fun m n hn ↦ ?_
  rw [discreteAppellF4₁Coeff_swap, one_coeff_left_f4₁ hc₂ hn, discreteAppellF4₁Coeff_swap]

/-- First-order analytic Euler formula in `x` (`r = 1`) for `discreteAppellF4₁` when terminating. -/
theorem discreteAppellF4₁_mul_deriv_fst (a b : ℂ) {c₁ : ℂ} (c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (hc₁ : c₁ ≠ 0) (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    x * deriv (fun u ↦ discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂ u y) x =
      (((-1 : ℂ) ^ k₁ * a * b * (ascPochhammer ℂ k₁).eval (-t₁) * x) / c₁) *
        discreteAppellF4₁ (a + 1) (b + 1) (c₁ + 1) c₂ (t₁ - k₁) t₂ k₁ k₂ x y := by
  have h := discreteAppellF4₁_pow_mul_iteratedDeriv_fst_of_coeff (c₂ := c₂) (r := 1) hterm
    (fun m n hm ↦ by
      simpa only [one_mul, pow_one, ascPochhammer_one, eval_X, Nat.cast_one] using
        one_coeff_left_f4₁ (c₂ := c₂) hc₁ hm) x y
  simp only [pow_one, iteratedDeriv_one, ascPochhammer_one, eval_X, one_mul, Nat.cast_one] at h
  exact h.trans (by ring)

/-- First-order analytic Euler formula in `y` (`r = 1`) for `discreteAppellF4₁` when terminating. -/
theorem discreteAppellF4₁_mul_deriv_snd (a b c₁ : ℂ) {c₂ : ℂ} (t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (hc₂ : c₂ ≠ 0) (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    y * deriv (fun v ↦ discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂ x v) y =
      (((-1 : ℂ) ^ k₂ * a * b * (ascPochhammer ℂ k₂).eval (-t₂) * y) / c₂) *
        discreteAppellF4₁ (a + 1) (b + 1) c₁ (c₂ + 1) t₁ (t₂ - k₂) k₁ k₂ x y := by
  rw [show (fun v ↦ discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂ x v) = _ from
      funext fun v ↦ discreteAppellF4₁_swap a b c₁ c₂ t₁ t₂ k₁ k₂ x v,
    discreteAppellF4₁_mul_deriv_fst a b c₁ t₂ t₁ k₂ k₁ hc₂
      (hterm.imp (fun ⟨h1, h2, T₁, T₂, ht1, ht2⟩ ↦ ⟨h2, h1, T₂, T₁, ht2, ht1⟩) id) y x,
    discreteAppellF4₁_swap]

/-- Repaired all-`r` formal differential formula (`fst`) for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_X_pow_mul_pderiv_iter_fst (a b : ℂ) {c₁ : ℂ} (c₂ t₁ t₂ : ℂ)
    (k₁ k₂ r : ℕ) (hc₁ : ∀ k : ℕ, c₁ + (k : ℂ) ≠ 0) :
    MvPowerSeries.X 0 ^ r *
        (MvPowerSeries.pderiv (0 : Fin 2))^[r] (discreteAppellF4₁Series a b c₁ c₂ t₁ t₂ k₁ k₂) =
      (((-1 : ℂ) ^ (r * k₁) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b *
        (ascPochhammer ℂ (r * k₁)).eval (-t₁)) / (ascPochhammer ℂ r).eval c₁) •
        (MvPowerSeries.X 0 ^ r *
          discreteAppellF4₁Series (a + r) (b + r) (c₁ + r) c₂ (t₁ - r * k₁) t₂ k₁ k₂) := by
  rw [← Nat.cast_mul]
  exact mvps_pderiv_iter_fst r _ _ _ _ _
    (fun nu ↦ coeff_discreteAppellF4₁Series a b c₁ c₂ t₁ t₂ k₁ k₂ nu)
    (fun nu ↦ coeff_discreteAppellF4₁Series (a + r) (b + r) (c₁ + r) c₂
      (t₁ - (r * k₁ : ℕ)) t₂ k₁ k₂ nu)
    (fun m n hm ↦ discreteAppellF4₁Coeff_descFactorial_add_fst a b c₂ t₁ t₂ k₁ k₂ r m n hc₁ hm)

/-- Repaired all-`r` formal differential formula (`snd`) for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_X_pow_mul_pderiv_iter_snd (a b c₁ : ℂ) {c₂ : ℂ} (t₁ t₂ : ℂ)
    (k₁ k₂ r : ℕ) (hc₂ : ∀ k : ℕ, c₂ + (k : ℂ) ≠ 0) :
    MvPowerSeries.X 1 ^ r *
        (MvPowerSeries.pderiv (1 : Fin 2))^[r] (discreteAppellF4₁Series a b c₁ c₂ t₁ t₂ k₁ k₂) =
      (((-1 : ℂ) ^ (r * k₂) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b *
        (ascPochhammer ℂ (r * k₂)).eval (-t₂)) / (ascPochhammer ℂ r).eval c₂) •
        (MvPowerSeries.X 1 ^ r *
          discreteAppellF4₁Series (a + r) (b + r) c₁ (c₂ + r) t₁ (t₂ - r * k₂) k₁ k₂) := by
  rw [← Nat.cast_mul]
  refine mvps_pderiv_iter_snd r _ _ _ _ _
    (fun nu ↦ coeff_discreteAppellF4₁Series a b c₁ c₂ t₁ t₂ k₁ k₂ nu)
    (fun nu ↦ coeff_discreteAppellF4₁Series (a + r) (b + r) c₁ (c₂ + r) t₁
      (t₂ - (r * k₂ : ℕ)) k₁ k₂ nu) fun m n hn ↦ ?_
  rw [discreteAppellF4₁Coeff_swap,
    discreteAppellF4₁Coeff_descFactorial_add_fst a b c₁ t₂ t₁ k₂ k₁ r n m hc₂ hn,
    discreteAppellF4₁Coeff_swap]

/-- Repaired all-`r` analytic formula `x ^ r * iteratedDeriv r` in `x` for `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_pow_mul_iteratedDeriv_fst (a b : ℂ) {c₁ : ℂ} (c₂ t₁ t₂ : ℂ)
    (k₁ k₂ r : ℕ) (hc₁ : ∀ k : ℕ, c₁ + (k : ℂ) ≠ 0)
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    x ^ r * iteratedDeriv r (fun u ↦ discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂ u y) x =
      (((-1 : ℂ) ^ (r * k₁) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b *
        (ascPochhammer ℂ (r * k₁)).eval (-t₁) * x ^ r) / (ascPochhammer ℂ r).eval c₁) *
        discreteAppellF4₁ (a + r) (b + r) (c₁ + r) c₂ (t₁ - r * k₁) t₂ k₁ k₂ x y := by
  have h := discreteAppellF4₁_pow_mul_iteratedDeriv_fst_of_coeff (c₂ := c₂) (r := r) hterm
    (fun m n hm ↦ discreteAppellF4₁Coeff_descFactorial_add_fst a b c₂ t₁ t₂ k₁ k₂ r m n hc₁ hm)
    x y
  rw [← Nat.cast_mul]; exact h.trans (by ring)

/-- Repaired all-`r` analytic formula `y ^ r * iteratedDeriv r` in `y` for `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_pow_mul_iteratedDeriv_snd (a b c₁ : ℂ) {c₂ : ℂ} (t₁ t₂ : ℂ)
    (k₁ k₂ r : ℕ) (hc₂ : ∀ k : ℕ, c₂ + (k : ℂ) ≠ 0)
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    y ^ r * iteratedDeriv r (fun v ↦ discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂ x v) y =
      (((-1 : ℂ) ^ (r * k₂) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b *
        (ascPochhammer ℂ (r * k₂)).eval (-t₂) * y ^ r) / (ascPochhammer ℂ r).eval c₂) *
        discreteAppellF4₁ (a + r) (b + r) c₁ (c₂ + r) t₁ (t₂ - r * k₂) k₁ k₂ x y := by
  rw [show (fun v ↦ discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂ x v) = _ from
      funext fun v ↦ discreteAppellF4₁_swap a b c₁ c₂ t₁ t₂ k₁ k₂ x v,
    discreteAppellF4₁_pow_mul_iteratedDeriv_fst a b c₁ t₂ t₁ k₂ k₁ r hc₂
      (hterm.imp (fun ⟨h1, h2, T₁, T₂, ht1, ht2⟩ ↦ ⟨h2, h1, T₂, T₁, ht2, ht1⟩) id) y x,
    discreteAppellF4₁_swap]

/-- First-order formal Euler operator formula (`fst`, `r = 1`) for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_coordEulerOp_fst (a b : ℂ) {c₁ : ℂ} (c₂ t : ℂ) (k : ℕ)
    (hc₁ : c₁ ≠ 0) :
    MvPowerSeries.coordEulerOp (0 : Fin 2) (discreteAppellF4₂Series a b c₁ c₂ t k) =
      (((-1 : ℂ) ^ k * a * b * (ascPochhammer ℂ k).eval (-t)) / c₁) • (MvPowerSeries.X 0 *
        discreteAppellF4₂Series (a + 1) (b + 1) (c₁ + 1) c₂ (t - k) k) := by
  rw [MvPowerSeries.coordEulerOp_apply, ← pow_one (MvPowerSeries.X (0 : Fin 2)),
    ← Function.iterate_one (MvPowerSeries.pderiv (0 : Fin 2))]
  exact mvps_pderiv_iter_fst 1 _ _ _ _ _
    (fun nu ↦ coeff_discreteAppellF4₂Series a b c₁ c₂ t k nu)
    (fun nu ↦ coeff_discreteAppellF4₂Series (a + 1) (b + 1) (c₁ + 1) c₂ (t - k) k nu)
    (fun _ _ hm ↦ one_coeff_left_f4₂ hc₁ hm)

/-- First-order formal Euler operator formula (`snd`, `r = 1`) for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_coordEulerOp_snd (a b c₁ : ℂ) {c₂ : ℂ} (t : ℂ) (k : ℕ)
    (hc₂ : c₂ ≠ 0) :
    MvPowerSeries.coordEulerOp (1 : Fin 2) (discreteAppellF4₂Series a b c₁ c₂ t k) =
      (((-1 : ℂ) ^ k * a * b * (ascPochhammer ℂ k).eval (-t)) / c₂) • (MvPowerSeries.X 1 *
        discreteAppellF4₂Series (a + 1) (b + 1) c₁ (c₂ + 1) (t - k) k) := by
  rw [MvPowerSeries.coordEulerOp_apply, ← pow_one (MvPowerSeries.X (1 : Fin 2)),
    ← Function.iterate_one (MvPowerSeries.pderiv (1 : Fin 2))]
  refine mvps_pderiv_iter_snd 1 _ _ _ _ _
    (fun nu ↦ coeff_discreteAppellF4₂Series a b c₁ c₂ t k nu)
    (fun nu ↦ coeff_discreteAppellF4₂Series (a + 1) (b + 1) c₁ (c₂ + 1) (t - k) k nu)
    fun m n hn ↦ ?_
  rw [discreteAppellF4₂Coeff_swap, one_coeff_left_f4₂ hc₂ hn, discreteAppellF4₂Coeff_swap]

/-- First-order analytic Euler formula in `x` (`r = 1`) for `discreteAppellF4₂` when terminating. -/
theorem discreteAppellF4₂_mul_deriv_fst (a b : ℂ) {c₁ : ℂ} (c₂ t : ℂ) (k : ℕ) (hc₁ : c₁ ≠ 0)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨ (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)))
    (x y : ℂ) :
    x * deriv (fun u ↦ discreteAppellF4₂ a b c₁ c₂ t k u y) x =
      (((-1 : ℂ) ^ k * a * b * (ascPochhammer ℂ k).eval (-t) * x) / c₁) *
        discreteAppellF4₂ (a + 1) (b + 1) (c₁ + 1) c₂ (t - k) k x y := by
  have h := discreteAppellF4₂_pow_mul_iteratedDeriv_fst_of_coeff (c₂ := c₂) (r := 1) hterm
    (fun m n hm ↦ by
      simpa only [one_mul, pow_one, ascPochhammer_one, eval_X, Nat.cast_one] using
        one_coeff_left_f4₂ (c₂ := c₂) hc₁ hm) x y
  simp only [pow_one, iteratedDeriv_one, ascPochhammer_one, eval_X, one_mul, Nat.cast_one] at h
  exact h.trans (by ring)

/-- First-order analytic Euler formula in `y` (`r = 1`) for `discreteAppellF4₂` when terminating. -/
theorem discreteAppellF4₂_mul_deriv_snd (a b c₁ : ℂ) {c₂ : ℂ} (t : ℂ) (k : ℕ) (hc₂ : c₂ ≠ 0)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨ (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)))
    (x y : ℂ) :
    y * deriv (fun v ↦ discreteAppellF4₂ a b c₁ c₂ t k x v) y =
      (((-1 : ℂ) ^ k * a * b * (ascPochhammer ℂ k).eval (-t) * y) / c₂) *
        discreteAppellF4₂ (a + 1) (b + 1) c₁ (c₂ + 1) (t - k) k x y := by
  rw [show (fun v ↦ discreteAppellF4₂ a b c₁ c₂ t k x v) = _ from
      funext fun v ↦ discreteAppellF4₂_swap a b c₁ c₂ t k x v,
    discreteAppellF4₂_mul_deriv_fst a b c₁ t k hc₂ hterm y x, discreteAppellF4₂_swap]

/-- Repaired all-`r` formal differential formula (`fst`) for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_X_pow_mul_pderiv_iter_fst (a b : ℂ) {c₁ : ℂ} (c₂ t : ℂ)
    (k r : ℕ) (hc₁ : ∀ j : ℕ, c₁ + (j : ℂ) ≠ 0) :
    MvPowerSeries.X 0 ^ r *
        (MvPowerSeries.pderiv (0 : Fin 2))^[r] (discreteAppellF4₂Series a b c₁ c₂ t k) =
      (((-1 : ℂ) ^ (r * k) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b *
        (ascPochhammer ℂ (r * k)).eval (-t)) / (ascPochhammer ℂ r).eval c₁) •
        (MvPowerSeries.X 0 ^ r *
          discreteAppellF4₂Series (a + r) (b + r) (c₁ + r) c₂ (t - r * k) k) := by
  rw [← Nat.cast_mul]
  exact mvps_pderiv_iter_fst r _ _ _ _ _
    (fun nu ↦ coeff_discreteAppellF4₂Series a b c₁ c₂ t k nu)
    (fun nu ↦ coeff_discreteAppellF4₂Series (a + r) (b + r) (c₁ + r) c₂ (t - (r * k : ℕ)) k nu)
    (fun m n hm ↦ discreteAppellF4₂Coeff_descFactorial_add_fst a b c₂ t k r m n hc₁ hm)

/-- Repaired all-`r` formal differential formula (`snd`) for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_X_pow_mul_pderiv_iter_snd (a b c₁ : ℂ) {c₂ : ℂ} (t : ℂ)
    (k r : ℕ) (hc₂ : ∀ j : ℕ, c₂ + (j : ℂ) ≠ 0) :
    MvPowerSeries.X 1 ^ r *
        (MvPowerSeries.pderiv (1 : Fin 2))^[r] (discreteAppellF4₂Series a b c₁ c₂ t k) =
      (((-1 : ℂ) ^ (r * k) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b *
        (ascPochhammer ℂ (r * k)).eval (-t)) / (ascPochhammer ℂ r).eval c₂) •
        (MvPowerSeries.X 1 ^ r *
          discreteAppellF4₂Series (a + r) (b + r) c₁ (c₂ + r) (t - r * k) k) := by
  rw [← Nat.cast_mul]
  refine mvps_pderiv_iter_snd r _ _ _ _ _
    (fun nu ↦ coeff_discreteAppellF4₂Series a b c₁ c₂ t k nu)
    (fun nu ↦ coeff_discreteAppellF4₂Series (a + r) (b + r) c₁ (c₂ + r) (t - (r * k : ℕ)) k nu)
    fun m n hn ↦ ?_
  rw [discreteAppellF4₂Coeff_swap,
    discreteAppellF4₂Coeff_descFactorial_add_fst a b c₁ t k r n m hc₂ hn,
    discreteAppellF4₂Coeff_swap]

/-- Repaired all-`r` analytic formula `x ^ r * iteratedDeriv r` in `x` for `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_pow_mul_iteratedDeriv_fst (a b : ℂ) {c₁ : ℂ} (c₂ t : ℂ) (k r : ℕ)
    (hc₁ : ∀ j : ℕ, c₁ + (j : ℂ) ≠ 0)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨ (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)))
    (x y : ℂ) :
    x ^ r * iteratedDeriv r (fun u ↦ discreteAppellF4₂ a b c₁ c₂ t k u y) x =
      (((-1 : ℂ) ^ (r * k) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b *
        (ascPochhammer ℂ (r * k)).eval (-t) * x ^ r) / (ascPochhammer ℂ r).eval c₁) *
        discreteAppellF4₂ (a + r) (b + r) (c₁ + r) c₂ (t - r * k) k x y := by
  have h := discreteAppellF4₂_pow_mul_iteratedDeriv_fst_of_coeff (c₂ := c₂) (r := r) hterm
    (fun m n hm ↦ discreteAppellF4₂Coeff_descFactorial_add_fst a b c₂ t k r m n hc₁ hm) x y
  rw [← Nat.cast_mul]; exact h.trans (by ring)

/-- Repaired all-`r` analytic formula `y ^ r * iteratedDeriv r` in `y` for `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_pow_mul_iteratedDeriv_snd (a b c₁ : ℂ) {c₂ : ℂ} (t : ℂ) (k r : ℕ)
    (hc₂ : ∀ j : ℕ, c₂ + (j : ℂ) ≠ 0)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨ (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)))
    (x y : ℂ) :
    y ^ r * iteratedDeriv r (fun v ↦ discreteAppellF4₂ a b c₁ c₂ t k x v) y =
      (((-1 : ℂ) ^ (r * k) * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b *
        (ascPochhammer ℂ (r * k)).eval (-t) * y ^ r) / (ascPochhammer ℂ r).eval c₂) *
        discreteAppellF4₂ (a + r) (b + r) c₁ (c₂ + r) (t - r * k) k x y := by
  rw [show (fun v ↦ discreteAppellF4₂ a b c₁ c₂ t k x v) = _ from
      funext fun v ↦ discreteAppellF4₂_swap a b c₁ c₂ t k x v,
    discreteAppellF4₂_pow_mul_iteratedDeriv_fst a b c₁ t k r hc₂ hterm y x,
    discreteAppellF4₂_swap]

/-- First-order formal Euler formula (`fst`, `r = 1`, `k = 1`) for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_one_coordEulerOp_fst (a b : ℂ) {c₁ : ℂ} (c₂ t : ℂ)
    (hc₁ : c₁ ≠ 0) :
    MvPowerSeries.coordEulerOp (0 : Fin 2) (discreteAppellF4₂Series a b c₁ c₂ t 1) =
      ((a * b * t) / c₁) •
        (MvPowerSeries.X 0 * discreteAppellF4₂Series (a + 1) (b + 1) (c₁ + 1) c₂ (t - 1) 1) := by
  simpa only [pow_one, ascPochhammer_one, eval_X, mul_neg, neg_one_mul, neg_mul, neg_neg, one_mul,
    Nat.cast_one] using discreteAppellF4₂Series_coordEulerOp_fst a b c₂ t 1 hc₁

/-- First-order formal Euler formula (`snd`, `r = 1`, `k = 1`) for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_one_coordEulerOp_snd (a b c₁ : ℂ) {c₂ : ℂ} (t : ℂ)
    (hc₂ : c₂ ≠ 0) :
    MvPowerSeries.coordEulerOp (1 : Fin 2) (discreteAppellF4₂Series a b c₁ c₂ t 1) =
      ((a * b * t) / c₂) •
        (MvPowerSeries.X 1 * discreteAppellF4₂Series (a + 1) (b + 1) c₁ (c₂ + 1) (t - 1) 1) := by
  simpa only [pow_one, ascPochhammer_one, eval_X, mul_neg, neg_one_mul, neg_mul, neg_neg, one_mul,
    Nat.cast_one] using discreteAppellF4₂Series_coordEulerOp_snd a b c₁ t 1 hc₂

/-- First-order analytic Euler formula in `x` (`r = 1`, `k = 1`) for `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_one_mul_deriv_fst (a b : ℂ) {c₁ : ℂ} (c₂ t : ℂ) (hc₁ : c₁ ≠ 0)
    (hterm : (∃ T : ℕ, t = (T : ℂ)) ∨ (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)))
    (x y : ℂ) :
    x * deriv (fun u ↦ discreteAppellF4₂ a b c₁ c₂ t 1 u y) x =
      ((a * b * t * x) / c₁) * discreteAppellF4₂ (a + 1) (b + 1) (c₁ + 1) c₂ (t - 1) 1 x y := by
  rw [discreteAppellF4₂_mul_deriv_fst a b c₂ t 1 hc₁ (hterm.imp (fun h ↦ ⟨one_ne_zero, h⟩) id)]
  simp only [pow_one, ascPochhammer_one, eval_X, Nat.cast_one]; ring

/-- First-order analytic Euler formula in `y` (`r = 1`, `k = 1`) for `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_one_mul_deriv_snd (a b c₁ : ℂ) {c₂ : ℂ} (t : ℂ) (hc₂ : c₂ ≠ 0)
    (hterm : (∃ T : ℕ, t = (T : ℂ)) ∨ (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)))
    (x y : ℂ) :
    y * deriv (fun v ↦ discreteAppellF4₂ a b c₁ c₂ t 1 x v) y =
      ((a * b * t * y) / c₂) * discreteAppellF4₂ (a + 1) (b + 1) c₁ (c₂ + 1) (t - 1) 1 x y := by
  rw [discreteAppellF4₂_mul_deriv_snd a b c₁ t 1 hc₂ (hterm.imp (fun h ↦ ⟨one_ne_zero, h⟩) id)]
  simp only [pow_one, ascPochhammer_one, eval_X, Nat.cast_one]; ring

/-- Repaired all-`r` formal differential formula (`fst`, `k = 1`) for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_one_X_pow_mul_pderiv_iter_fst (a b : ℂ) {c₁ : ℂ} (c₂ t : ℂ)
    (r : ℕ) (hc₁ : ∀ j : ℕ, c₁ + (j : ℂ) ≠ 0) :
    MvPowerSeries.X 0 ^ r *
        (MvPowerSeries.pderiv (0 : Fin 2))^[r] (discreteAppellF4₂Series a b c₁ c₂ t 1) =
      (((-1 : ℂ) ^ r * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b *
        (ascPochhammer ℂ r).eval (-t)) / (ascPochhammer ℂ r).eval c₁) •
        (MvPowerSeries.X 0 ^ r *
          discreteAppellF4₂Series (a + r) (b + r) (c₁ + r) c₂ (t - r) 1) := by
  simpa only [mul_one, Nat.cast_one] using
    discreteAppellF4₂Series_X_pow_mul_pderiv_iter_fst a b c₂ t 1 r hc₁

/-- Repaired all-`r` formal differential formula (`snd`, `k = 1`) for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_one_X_pow_mul_pderiv_iter_snd (a b c₁ : ℂ) {c₂ : ℂ} (t : ℂ)
    (r : ℕ) (hc₂ : ∀ j : ℕ, c₂ + (j : ℂ) ≠ 0) :
    MvPowerSeries.X 1 ^ r *
        (MvPowerSeries.pderiv (1 : Fin 2))^[r] (discreteAppellF4₂Series a b c₁ c₂ t 1) =
      (((-1 : ℂ) ^ r * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b *
        (ascPochhammer ℂ r).eval (-t)) / (ascPochhammer ℂ r).eval c₂) •
        (MvPowerSeries.X 1 ^ r *
          discreteAppellF4₂Series (a + r) (b + r) c₁ (c₂ + r) (t - r) 1) := by
  simpa only [mul_one, Nat.cast_one] using
    discreteAppellF4₂Series_X_pow_mul_pderiv_iter_snd a b c₁ t 1 r hc₂

/-- Repaired all-`r` analytic formula in `x` (`k = 1`) for `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_one_pow_mul_iteratedDeriv_fst (a b : ℂ) {c₁ : ℂ} (c₂ t : ℂ) (r : ℕ)
    (hc₁ : ∀ j : ℕ, c₁ + (j : ℂ) ≠ 0)
    (hterm : (∃ T : ℕ, t = (T : ℂ)) ∨ (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)))
    (x y : ℂ) :
    x ^ r * iteratedDeriv r (fun u ↦ discreteAppellF4₂ a b c₁ c₂ t 1 u y) x =
      (((-1 : ℂ) ^ r * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b *
        (ascPochhammer ℂ r).eval (-t) * x ^ r) / (ascPochhammer ℂ r).eval c₁) *
        discreteAppellF4₂ (a + r) (b + r) (c₁ + r) c₂ (t - r) 1 x y := by
  simpa only [mul_one, Nat.cast_one] using discreteAppellF4₂_pow_mul_iteratedDeriv_fst a b c₂ t 1 r
    hc₁ (hterm.imp (fun h ↦ ⟨one_ne_zero, h⟩) id) x y

/-- Repaired all-`r` analytic formula in `y` (`k = 1`) for `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_one_pow_mul_iteratedDeriv_snd (a b c₁ : ℂ) {c₂ : ℂ} (t : ℂ) (r : ℕ)
    (hc₂ : ∀ j : ℕ, c₂ + (j : ℂ) ≠ 0)
    (hterm : (∃ T : ℕ, t = (T : ℂ)) ∨ (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)))
    (x y : ℂ) :
    y ^ r * iteratedDeriv r (fun v ↦ discreteAppellF4₂ a b c₁ c₂ t 1 x v) y =
      (((-1 : ℂ) ^ r * (ascPochhammer ℂ r).eval a * (ascPochhammer ℂ r).eval b *
        (ascPochhammer ℂ r).eval (-t) * y ^ r) / (ascPochhammer ℂ r).eval c₂) *
        discreteAppellF4₂ (a + r) (b + r) c₁ (c₂ + r) (t - r) 1 x y := by
  simpa only [mul_one, Nat.cast_one] using discreteAppellF4₂_pow_mul_iteratedDeriv_snd a b c₁ t 1 r
    hc₂ (hterm.imp (fun h ↦ ⟨one_ne_zero, h⟩) id) x y

private lemma iterEuler_sq_linear_eval (f : ℂ → ℂ) (C : ℕ → ℕ → ℂ)
    (hf : ∀ u, f u = ∑ m ∈ range 2, ∑ n ∈ range 2, C m n * u ^ m * (0 : ℂ) ^ n)
    (hC10 : C 1 0 = 1) (x : ℂ) :
    (fun g : ℂ → ℂ ↦ fun u ↦ u * deriv g u)^[2] f x = x := by
  rw [show f = _ from funext hf, bivariateFinsetSum_iter_euler_fst]; simp [sum_range_succ, hC10]

private lemma iterEuler_sq_f4₁_eval (x : ℂ) :
    (fun g : ℂ → ℂ ↦ fun u ↦ u * deriv g u)^[2]
      (fun u ↦ discreteAppellF4₁ 1 1 1 1 1 1 1 1 u 0) x = x :=
  iterEuler_sq_linear_eval _ (discreteAppellF4₁Coeff 1 1 1 1 1 1 1 1)
    (fun u ↦ by
      have hu := discreteAppellF4₁_eq_sum_of_t_natCast (k₁ := 1) (k₂ := 1) (T₁ := 1) (T₂ := 1)
        1 1 1 1 one_ne_zero one_ne_zero rfl rfl u 0
      simpa only [Nat.cast_one, Nat.reduceAdd] using hu)
    (by simp [discreteAppellF4₁Coeff_def]) x

private lemma iterEuler_sq_f4₂_eval (x : ℂ) :
    (fun g : ℂ → ℂ ↦ fun u ↦ u * deriv g u)^[2]
      (fun u ↦ discreteAppellF4₂ 1 1 1 1 1 1 u 0) x = x :=
  iterEuler_sq_linear_eval _ (discreteAppellF4₂Coeff 1 1 1 1 1 1)
    (fun u ↦ by
      have hu := discreteAppellF4₂_eq_sum_of_t_natCast (k := 1) (T := 1) 1 1 1 1
        one_ne_zero rfl u 0
      simpa only [Nat.cast_one, Nat.reduceAdd] using hu)
    (by simp [discreteAppellF4₂Coeff_def]) x

/-- Counterexample showing `(x d/dx)^[2]` fails the unadjusted `r = 2` formula for
`discreteAppellF4₁` at `(a, b, c₁, c₂, t₁, t₂, k₁, k₂, x, y) = (1, 1, 1, 1, 1, 1, 1, 1, 1, 0)`. -/
theorem not_iterEuler_sq_discreteAppellF4₁_eq :
    (fun g : ℂ → ℂ ↦ fun u ↦ u * deriv g u)^[2]
        (fun u ↦ discreteAppellF4₁ 1 1 1 1 1 1 1 1 u 0) 1 ≠
      (((-1 : ℂ) ^ (2 * 1) * (ascPochhammer ℂ 2).eval 1 * (ascPochhammer ℂ 2).eval 1 *
        (ascPochhammer ℂ (2 * 1)).eval (-1) * (1 : ℂ) ^ 2) / (ascPochhammer ℂ 2).eval 1) *
        discreteAppellF4₁ (1 + 2) (1 + 2) (1 + 2) 1 (1 - (2 * 1 : ℕ)) 1 1 1 1 0 := by
  rw [iterEuler_sq_f4₁_eval 1]; simp [ascPochhammer_succ_right]

/-- Counterexample showing `(x d/dx)^[2]` fails the unadjusted `r = 2` formula for
`discreteAppellF4₂` at `(a, b, c₁, c₂, t, k, x, y) = (1, 1, 1, 1, 1, 1, 1, 0)`. -/
theorem not_iterEuler_sq_discreteAppellF4₂_eq :
    (fun g : ℂ → ℂ ↦ fun u ↦ u * deriv g u)^[2]
        (fun u ↦ discreteAppellF4₂ 1 1 1 1 1 1 u 0) 1 ≠
      (((-1 : ℂ) ^ (2 * 1) * (ascPochhammer ℂ 2).eval 1 * (ascPochhammer ℂ 2).eval 1 *
        (ascPochhammer ℂ (2 * 1)).eval (-1) * (1 : ℂ) ^ 2) / (ascPochhammer ℂ 2).eval 1) *
        discreteAppellF4₂ (1 + 2) (1 + 2) (1 + 2) 1 (1 - (2 * 1 : ℕ)) 1 1 0 := by
  rw [iterEuler_sq_f4₂_eval 1]; simp [ascPochhammer_succ_right]

/-- Witness that `(1 / 4, 0)` lies strictly inside Horn's domain. -/
theorem quarter_zero_mem_hornDomain :
    Real.sqrt ‖(1 / 4 : ℂ)‖ + Real.sqrt ‖(0 : ℂ)‖ < 1 := by
  rw [norm_zero, Real.sqrt_zero, add_zero, Real.sqrt_lt' one_pos]; norm_num

/-- Interior Horn-domain counterexample showing `(x d/dx)^[2]` fails the unadjusted `r = 2`
formula for `discreteAppellF4₁` at `(1, 1, 1, 1, 1, 1, 1, 1, 1 / 4, 0)`. -/
theorem not_iterEuler_sq_discreteAppellF4₁_eq_at_quarter :
    (fun g : ℂ → ℂ ↦ fun u ↦ u * deriv g u)^[2]
        (fun u ↦ discreteAppellF4₁ 1 1 1 1 1 1 1 1 u 0) (1 / 4) ≠
      (((-1 : ℂ) ^ (2 * 1) * (ascPochhammer ℂ 2).eval 1 * (ascPochhammer ℂ 2).eval 1 *
        (ascPochhammer ℂ (2 * 1)).eval (-1) * (1 / 4 : ℂ) ^ 2) / (ascPochhammer ℂ 2).eval 1) *
        discreteAppellF4₁ (1 + 2) (1 + 2) (1 + 2) 1 (1 - (2 * 1 : ℕ)) 1 1 1 (1 / 4) 0 := by
  rw [iterEuler_sq_f4₁_eval (1 / 4)]; simp [ascPochhammer_succ_right]

/-- Interior Horn-domain counterexample showing `(x d/dx)^[2]` fails the unadjusted `r = 2`
formula for `discreteAppellF4₂` at `(1, 1, 1, 1, 1, 1, 1 / 4, 0)`. -/
theorem not_iterEuler_sq_discreteAppellF4₂_eq_at_quarter :
    (fun g : ℂ → ℂ ↦ fun u ↦ u * deriv g u)^[2]
        (fun u ↦ discreteAppellF4₂ 1 1 1 1 1 1 u 0) (1 / 4) ≠
      (((-1 : ℂ) ^ (2 * 1) * (ascPochhammer ℂ 2).eval 1 * (ascPochhammer ℂ 2).eval 1 *
        (ascPochhammer ℂ (2 * 1)).eval (-1) * (1 / 4 : ℂ) ^ 2) / (ascPochhammer ℂ 2).eval 1) *
        discreteAppellF4₂ (1 + 2) (1 + 2) (1 + 2) 1 (1 - (2 * 1 : ℕ)) 1 (1 / 4) 0 := by
  rw [iterEuler_sq_f4₂_eval (1 / 4)]; simp [ascPochhammer_succ_right]

/-! ### 4. Fractional-Power Iterated Derivative Formulae on `Complex.slitPlane` -/

private lemma discreteAppellF4₁_terminating_support {a b c₁ c₂ t₁ t₂ : ℂ} {k₁ k₂ : ℕ}
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) :
    ∃ M N : ℕ, ∀ m n, M ≤ m ∨ N ≤ n → discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k₁ k₂ m n = 0 := by
  rcases hterm with ⟨hk₁, hk₂, T₁, T₂, ht₁, ht₂⟩ | ⟨L, ha⟩ | ⟨L, hb⟩
  · exact ⟨T₁ + 1, T₂ + 1, fun _ _ h ↦ h.elim
      (fun hm ↦ discreteAppellF4₁Coeff_eq_zero_of_t₁_natCast_le _ _ _ _ _ hk₁ ht₁ hm)
      (fun hn ↦ discreteAppellF4₁Coeff_eq_zero_of_t₂_natCast_le _ _ _ _ _ hk₂ ht₂ hn)⟩
  · exact ⟨L + 1, L + 1, fun _ _ _ ↦
      discreteAppellF4₁Coeff_eq_zero_of_a_neg_natCast _ _ _ _ _ ha (by omega)⟩
  · exact ⟨L + 1, L + 1, fun _ _ _ ↦
      discreteAppellF4₁Coeff_eq_zero_of_b_neg_natCast _ _ _ _ _ hb (by omega)⟩

private lemma discreteAppellF4₂_terminating_support {a b c₁ c₂ t : ℂ} {k : ℕ}
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) :
    ∃ M N : ℕ, ∀ m n, M ≤ m ∨ N ≤ n → discreteAppellF4₂Coeff a b c₁ c₂ t k m n = 0 := by
  rcases hterm with ⟨hk, T, ht⟩ | ⟨L, ha⟩ | ⟨L, hb⟩
  · exact ⟨T + 1, T + 1, fun _ _ _ ↦
      discreteAppellF4₂Coeff_eq_zero_of_t_natCast_le _ _ _ _ hk ht (by omega)⟩
  · exact ⟨L + 1, L + 1, fun _ _ _ ↦
      discreteAppellF4₂Coeff_eq_zero_of_a_neg_natCast _ _ _ _ ha (by omega)⟩
  · exact ⟨L + 1, L + 1, fun _ _ _ ↦
      discreteAppellF4₂Coeff_eq_zero_of_b_neg_natCast _ _ _ _ hb (by omega)⟩

/-- Diagonal `x`-derivative shift `b ↦ b + r` on `Complex.slitPlane` for `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_iteratedDeriv_cpow_b_add_fst (a b c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ r : ℕ)
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)))
    {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ) :
    iteratedDeriv r (fun u : ℂ ↦
        u ^ (b + r - 1) * discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂ u (u * y)) x =
      x ^ (b - 1) * (ascPochhammer ℂ r).eval b *
        discreteAppellF4₁ a (b + r) c₁ c₂ t₁ t₂ k₁ k₂ x (x * y) := by
  refine bivFun_cpow_b_add_fst_cases b r _ _ _ _
    (fun _ _ hs ↦ discreteAppellF4₁_eq_sum_of_support hs)
    (fun _ _ hs ↦ discreteAppellF4₁_eq_sum_of_support hs) (fun m n ↦ ?_) ?_ hx y
  · simp only [discreteAppellF4₁Coeff_def]
    convert cpow_b_add_coeff_eq b r m n ((ascPochhammer ℂ (m + n)).eval a *
      ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
      ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂)))
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ * ((m ! : ℂ) * (n ! : ℂ)))
      using 2 <;> ring
  · rcases hterm with ⟨hk₁, hk₂, T₁, T₂, ht₁, ht₂⟩ | ⟨L, ha⟩ | ⟨L, hb⟩
    · refine Or.inl ⟨T₁ + 1, T₂ + 1, ?_, ?_⟩ <;> exact fun _ _ h ↦ h.elim
        (fun hm ↦ discreteAppellF4₁Coeff_eq_zero_of_t₁_natCast_le _ _ _ _ _ hk₁ ht₁ hm)
        (fun hn ↦ discreteAppellF4₁Coeff_eq_zero_of_t₂_natCast_le _ _ _ _ _ hk₂ ht₂ hn)
    · exact Or.inl ⟨L + 1, L + 1,
        fun _ _ _ ↦ discreteAppellF4₁Coeff_eq_zero_of_a_neg_natCast _ _ _ _ _ ha (by omega),
        fun _ _ _ ↦ discreteAppellF4₁Coeff_eq_zero_of_a_neg_natCast _ _ _ _ _ ha (by omega)⟩
    · exact Or.inr ⟨L, hb,
        fun _ _ hmn ↦ discreteAppellF4₁Coeff_eq_zero_of_b_neg_natCast _ _ _ _ _ hb hmn,
        fun hL _ _ hmn ↦ discreteAppellF4₁Coeff_eq_zero_of_b_neg_natCast _ _ _ _ _
          (by rw [hb, Nat.cast_sub hL]; ring) hmn⟩

/-- Diagonal `y`-derivative shift `b ↦ b + r` on `Complex.slitPlane` for `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_iteratedDeriv_cpow_b_add_snd (a b c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ r : ℕ)
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)))
    (x : ℂ) {y : ℂ} (hy : y ∈ Complex.slitPlane) :
    iteratedDeriv r (fun v : ℂ ↦
        v ^ (b + r - 1) * discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂ (x * v) v) y =
      y ^ (b - 1) * (ascPochhammer ℂ r).eval b *
        discreteAppellF4₁ a (b + r) c₁ c₂ t₁ t₂ k₁ k₂ (x * y) y := by
  rw [show (fun v : ℂ ↦ v ^ (b + r - 1) * discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂ (x * v) v) = _
      from funext fun v ↦ by rw [discreteAppellF4₁_swap, mul_comm x v],
    discreteAppellF4₁_iteratedDeriv_cpow_b_add_fst a b c₂ c₁ t₂ t₁ k₂ k₁ r
      (hterm.imp (fun ⟨h1, h2, T₁, T₂, ht1, ht2⟩ ↦ ⟨h2, h1, T₂, T₁, ht2, ht1⟩) id) hy x,
    discreteAppellF4₁_swap, mul_comm y x]

/-- Diagonal `x`-derivative shift `a ↦ a + r` on `Complex.slitPlane` for `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_iteratedDeriv_cpow_a_add_fst (a b c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ r : ℕ)
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)))
    {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ) :
    iteratedDeriv r (fun u : ℂ ↦
        u ^ (a + r - 1) * discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂ u (u * y)) x =
      x ^ (a - 1) * (ascPochhammer ℂ r).eval a *
        discreteAppellF4₁ (a + r) b c₁ c₂ t₁ t₂ k₁ k₂ x (x * y) := by
  rw [show (fun u : ℂ ↦ u ^ (a + r - 1) * discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂ u (u * y)) = _
      from funext fun u ↦ by rw [discreteAppellF4₁_symm],
    discreteAppellF4₁_iteratedDeriv_cpow_b_add_fst b a c₁ c₂ t₁ t₂ k₁ k₂ r
      (hterm.imp id (fun h ↦ h.symm)) hx y, discreteAppellF4₁_symm]

/-- Diagonal `y`-derivative shift `a ↦ a + r` on `Complex.slitPlane` for `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_iteratedDeriv_cpow_a_add_snd (a b c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ r : ℕ)
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)))
    (x : ℂ) {y : ℂ} (hy : y ∈ Complex.slitPlane) :
    iteratedDeriv r (fun v : ℂ ↦
        v ^ (a + r - 1) * discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂ (x * v) v) y =
      y ^ (a - 1) * (ascPochhammer ℂ r).eval a *
        discreteAppellF4₁ (a + r) b c₁ c₂ t₁ t₂ k₁ k₂ (x * y) y := by
  rw [show (fun v : ℂ ↦ v ^ (a + r - 1) * discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂ (x * v) v) = _
      from funext fun v ↦ by rw [discreteAppellF4₁_symm],
    discreteAppellF4₁_iteratedDeriv_cpow_b_add_snd b a c₁ c₂ t₁ t₂ k₁ k₂ r
      (hterm.imp id (fun h ↦ h.symm)) x hy, discreteAppellF4₁_symm]

/-- First-variable `x`-derivative shift `c₁ ↦ c₁ - r` on `Complex.slitPlane` for
`discreteAppellF4₁`. -/
theorem discreteAppellF4₁_iteratedDeriv_cpow_c₁_sub_fst (a b : ℂ) {c₁ : ℂ} (c₂ t₁ t₂ : ℂ)
    (k₁ k₂ r : ℕ) (hc₁ : ∀ n : ℕ, c₁ - (r : ℂ) + (n : ℂ) ≠ 0)
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)))
    {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ) :
    iteratedDeriv r (fun u : ℂ ↦
        u ^ (c₁ - 1) * discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂ u y) x =
      (-1 : ℂ) ^ r * (ascPochhammer ℂ r).eval (1 - c₁) * x ^ (c₁ - r - 1) *
        discreteAppellF4₁ a b (c₁ - r) c₂ t₁ t₂ k₁ k₂ x y := by
  obtain ⟨M, N, hs₁⟩ := discreteAppellF4₁_terminating_support (c₁ := c₁) (c₂ := c₂) hterm
  obtain ⟨M', N', hs₂⟩ := discreteAppellF4₁_terminating_support (c₁ := c₁ - r) (c₂ := c₂) hterm
  refine bivFun_cpow_c₁_sub_of_support r M N M' N' _ _ _ _ hs₁ hs₂
    (fun _ _ hs ↦ discreteAppellF4₁_eq_sum_of_support hs)
    (fun _ _ hs ↦ discreteAppellF4₁_eq_sum_of_support hs) (fun m n ↦ ?_) hx y
  simp only [discreteAppellF4₁Coeff_def]
  convert cpow_c₁_sub_coeff_eq r m hc₁ ((ascPochhammer ℂ (m + n)).eval a *
    (ascPochhammer ℂ (m + n)).eval b * ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval
      (-t₁)) * ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂)))
    ((ascPochhammer ℂ n).eval c₂ * ((m ! : ℂ) * (n ! : ℂ))) using 2 <;> ring

/-- Second-variable `y`-derivative shift `c₂ ↦ c₂ - r` on `Complex.slitPlane` for
`discreteAppellF4₁`. -/
theorem discreteAppellF4₁_iteratedDeriv_cpow_c₂_sub_snd (a b c₁ : ℂ) {c₂ : ℂ} (t₁ t₂ : ℂ)
    (k₁ k₂ r : ℕ) (hc₂ : ∀ n : ℕ, c₂ - (r : ℂ) + (n : ℂ) ≠ 0)
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)))
    (x : ℂ) {y : ℂ} (hy : y ∈ Complex.slitPlane) :
    iteratedDeriv r (fun v : ℂ ↦
        v ^ (c₂ - 1) * discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂ x v) y =
      (-1 : ℂ) ^ r * (ascPochhammer ℂ r).eval (1 - c₂) * y ^ (c₂ - r - 1) *
        discreteAppellF4₁ a b c₁ (c₂ - r) t₁ t₂ k₁ k₂ x y := by
  rw [show (fun v : ℂ ↦ v ^ (c₂ - 1) * discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂ x v) = _ from
      funext fun v ↦ by rw [discreteAppellF4₁_swap],
    discreteAppellF4₁_iteratedDeriv_cpow_c₁_sub_fst a b c₁ t₂ t₁ k₂ k₁ r hc₂
      (hterm.imp (fun ⟨h1, h2, T₁, T₂, ht1, ht2⟩ ↦ ⟨h2, h1, T₂, T₁, ht2, ht1⟩) id) hy x,
    discreteAppellF4₁_swap]

/-- Diagonal `x`-derivative shift `b ↦ b + r` on `Complex.slitPlane` for `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_iteratedDeriv_cpow_b_add_fst (a b c₁ c₂ t : ℂ) (k r : ℕ)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨ (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)))
    {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ) :
    iteratedDeriv r (fun u : ℂ ↦
        u ^ (b + r - 1) * discreteAppellF4₂ a b c₁ c₂ t k u (u * y)) x =
      x ^ (b - 1) * (ascPochhammer ℂ r).eval b *
        discreteAppellF4₂ a (b + r) c₁ c₂ t k x (x * y) := by
  refine bivFun_cpow_b_add_fst_cases b r _ _ _ _
    (fun _ _ hs ↦ discreteAppellF4₂_eq_sum_of_support hs)
    (fun _ _ hs ↦ discreteAppellF4₂_eq_sum_of_support hs) (fun m n ↦ ?_) ?_ hx y
  · simp only [discreteAppellF4₂Coeff_def]
    convert cpow_b_add_coeff_eq b r m n ((ascPochhammer ℂ (m + n)).eval a *
      ((-1 : ℂ) ^ ((m + n) * k) * (ascPochhammer ℂ ((m + n) * k)).eval (-t)))
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ * ((m ! : ℂ) * (n ! : ℂ)))
      using 2 <;> ring
  · rcases hterm with ⟨hk, T, ht⟩ | ⟨L, ha⟩ | ⟨L, hb⟩
    · refine Or.inl ⟨T + 1, T + 1, ?_, ?_⟩ <;> exact fun _ _ _ ↦
        discreteAppellF4₂Coeff_eq_zero_of_t_natCast_le _ _ _ _ hk ht (by omega)
    · exact Or.inl ⟨L + 1, L + 1,
        fun _ _ _ ↦ discreteAppellF4₂Coeff_eq_zero_of_a_neg_natCast _ _ _ _ ha (by omega),
        fun _ _ _ ↦ discreteAppellF4₂Coeff_eq_zero_of_a_neg_natCast _ _ _ _ ha (by omega)⟩
    · exact Or.inr ⟨L, hb,
        fun _ _ hmn ↦ discreteAppellF4₂Coeff_eq_zero_of_b_neg_natCast _ _ _ _ hb hmn,
        fun hL _ _ hmn ↦ discreteAppellF4₂Coeff_eq_zero_of_b_neg_natCast _ _ _ _
          (by rw [hb, Nat.cast_sub hL]; ring) hmn⟩

/-- Diagonal `y`-derivative shift `b ↦ b + r` on `Complex.slitPlane` for `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_iteratedDeriv_cpow_b_add_snd (a b c₁ c₂ t : ℂ) (k r : ℕ)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨ (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)))
    (x : ℂ) {y : ℂ} (hy : y ∈ Complex.slitPlane) :
    iteratedDeriv r (fun v : ℂ ↦
        v ^ (b + r - 1) * discreteAppellF4₂ a b c₁ c₂ t k (x * v) v) y =
      y ^ (b - 1) * (ascPochhammer ℂ r).eval b *
        discreteAppellF4₂ a (b + r) c₁ c₂ t k (x * y) y := by
  rw [show (fun v : ℂ ↦ v ^ (b + r - 1) * discreteAppellF4₂ a b c₁ c₂ t k (x * v) v) = _ from
      funext fun v ↦ by rw [discreteAppellF4₂_swap, mul_comm x v],
    discreteAppellF4₂_iteratedDeriv_cpow_b_add_fst a b c₂ c₁ t k r hterm hy x,
    discreteAppellF4₂_swap, mul_comm y x]

/-- Diagonal `x`-derivative shift `a ↦ a + r` on `Complex.slitPlane` for `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_iteratedDeriv_cpow_a_add_fst (a b c₁ c₂ t : ℂ) (k r : ℕ)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨ (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)))
    {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ) :
    iteratedDeriv r (fun u : ℂ ↦
        u ^ (a + r - 1) * discreteAppellF4₂ a b c₁ c₂ t k u (u * y)) x =
      x ^ (a - 1) * (ascPochhammer ℂ r).eval a *
        discreteAppellF4₂ (a + r) b c₁ c₂ t k x (x * y) := by
  rw [show (fun u : ℂ ↦ u ^ (a + r - 1) * discreteAppellF4₂ a b c₁ c₂ t k u (u * y)) = _ from
      funext fun u ↦ by rw [discreteAppellF4₂_symm],
    discreteAppellF4₂_iteratedDeriv_cpow_b_add_fst b a c₁ c₂ t k r
      (hterm.imp id (fun h ↦ h.symm)) hx y, discreteAppellF4₂_symm]

/-- Diagonal `y`-derivative shift `a ↦ a + r` on `Complex.slitPlane` for `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_iteratedDeriv_cpow_a_add_snd (a b c₁ c₂ t : ℂ) (k r : ℕ)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨ (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)))
    (x : ℂ) {y : ℂ} (hy : y ∈ Complex.slitPlane) :
    iteratedDeriv r (fun v : ℂ ↦
        v ^ (a + r - 1) * discreteAppellF4₂ a b c₁ c₂ t k (x * v) v) y =
      y ^ (a - 1) * (ascPochhammer ℂ r).eval a *
        discreteAppellF4₂ (a + r) b c₁ c₂ t k (x * y) y := by
  rw [show (fun v : ℂ ↦ v ^ (a + r - 1) * discreteAppellF4₂ a b c₁ c₂ t k (x * v) v) = _ from
      funext fun v ↦ by rw [discreteAppellF4₂_symm],
    discreteAppellF4₂_iteratedDeriv_cpow_b_add_snd b a c₁ c₂ t k r
      (hterm.imp id (fun h ↦ h.symm)) x hy, discreteAppellF4₂_symm]

/-- First-variable `x`-derivative shift `c₁ ↦ c₁ - r` on `Complex.slitPlane` for
`discreteAppellF4₂`. -/
theorem discreteAppellF4₂_iteratedDeriv_cpow_c₁_sub_fst (a b : ℂ) {c₁ : ℂ} (c₂ t : ℂ)
    (k r : ℕ) (hc₁ : ∀ n : ℕ, c₁ - (r : ℂ) + (n : ℂ) ≠ 0)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨ (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)))
    {x : ℂ} (hx : x ∈ Complex.slitPlane) (y : ℂ) :
    iteratedDeriv r (fun u : ℂ ↦ u ^ (c₁ - 1) * discreteAppellF4₂ a b c₁ c₂ t k u y) x =
      (-1 : ℂ) ^ r * (ascPochhammer ℂ r).eval (1 - c₁) * x ^ (c₁ - r - 1) *
        discreteAppellF4₂ a b (c₁ - r) c₂ t k x y := by
  obtain ⟨M, N, hs₁⟩ := discreteAppellF4₂_terminating_support (c₁ := c₁) (c₂ := c₂) hterm
  obtain ⟨M', N', hs₂⟩ := discreteAppellF4₂_terminating_support (c₁ := c₁ - r) (c₂ := c₂) hterm
  refine bivFun_cpow_c₁_sub_of_support r M N M' N' _ _ _ _ hs₁ hs₂
    (fun _ _ hs ↦ discreteAppellF4₂_eq_sum_of_support hs)
    (fun _ _ hs ↦ discreteAppellF4₂_eq_sum_of_support hs) (fun m n ↦ ?_) hx y
  simp only [discreteAppellF4₂Coeff_def]
  convert cpow_c₁_sub_coeff_eq r m hc₁ ((ascPochhammer ℂ (m + n)).eval a *
    (ascPochhammer ℂ (m + n)).eval b *
    ((-1 : ℂ) ^ ((m + n) * k) * (ascPochhammer ℂ ((m + n) * k)).eval (-t)))
    ((ascPochhammer ℂ n).eval c₂ * ((m ! : ℂ) * (n ! : ℂ))) using 2 <;> ring

/-- Second-variable `y`-derivative shift `c₂ ↦ c₂ - r` on `Complex.slitPlane` for
`discreteAppellF4₂`. -/
theorem discreteAppellF4₂_iteratedDeriv_cpow_c₂_sub_snd (a b c₁ : ℂ) {c₂ : ℂ} (t : ℂ)
    (k r : ℕ) (hc₂ : ∀ n : ℕ, c₂ - (r : ℂ) + (n : ℂ) ≠ 0)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨ (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)))
    (x : ℂ) {y : ℂ} (hy : y ∈ Complex.slitPlane) :
    iteratedDeriv r (fun v : ℂ ↦ v ^ (c₂ - 1) * discreteAppellF4₂ a b c₁ c₂ t k x v) y =
      (-1 : ℂ) ^ r * (ascPochhammer ℂ r).eval (1 - c₂) * y ^ (c₂ - r - 1) *
        discreteAppellF4₂ a b c₁ (c₂ - r) t k x y := by
  rw [show (fun v : ℂ ↦ v ^ (c₂ - 1) * discreteAppellF4₂ a b c₁ c₂ t k x v) = _ from
      funext fun v ↦ by rw [discreteAppellF4₂_swap],
    discreteAppellF4₂_iteratedDeriv_cpow_c₁_sub_fst a b c₁ t k r hc₂ hterm hy x,
    discreteAppellF4₂_swap]

/-! ### 5. Positive Non-Vacuity Evaluation Witnesses -/

private lemma natCast_three_add_ne_zero (n : ℕ) : (3 : ℂ) + (n : ℂ) ≠ 0 := by
  exact_mod_cast (by omega : 3 + n ≠ 0)

/-- Non-vacuity witness showing the `r = 2` differential formula for `discreteAppellF4₁` holds
inside Horn's domain with nonzero evaluation at
`(a, b, c₁, c₂, t₁, t₂, k₁, k₂, r, x, y) = (1, 2, 3, 4, 2, 1, 1, 1, 2, 1 / 9, 1 / 9)`. -/
theorem discreteAppellF4₁_diffFormulas_witness :
    (1 / 9 : ℂ) ^ 2 * iteratedDeriv 2
        (fun u ↦ discreteAppellF4₁ 1 2 3 4 2 1 1 1 u (1 / 9)) (1 / 9) =
      (((-1 : ℂ) ^ (2 * 1) * (ascPochhammer ℂ 2).eval 1 * (ascPochhammer ℂ 2).eval 2 *
        (ascPochhammer ℂ (2 * 1)).eval (-2) * (1 / 9 : ℂ) ^ 2) / (ascPochhammer ℂ 2).eval 3) *
        discreteAppellF4₁ (1 + (2 : ℕ)) (2 + (2 : ℕ)) (3 + (2 : ℕ)) 4
          (2 - (2 : ℕ) * (1 : ℕ)) 1 1 1 (1 / 9) (1 / 9) ∧
      (1 / 9 : ℂ) ^ 2 * iteratedDeriv 2
        (fun u ↦ discreteAppellF4₁ 1 2 3 4 2 1 1 1 u (1 / 9)) (1 / 9) ≠ 0 := by
  have heq := discreteAppellF4₁_pow_mul_iteratedDeriv_fst 1 2 (c₁ := 3) 4 2 1 1 1 2
    natCast_three_add_ne_zero
    (Or.inl ⟨one_ne_zero, one_ne_zero, 2, 1, by norm_num, by norm_num⟩) (1 / 9) (1 / 9)
  refine ⟨heq, ?_⟩
  rw [heq, discreteAppellF4₁_eq_sum_of_t_natCast (T₁ := 0) (T₂ := 1) (k₁ := 1) (k₂ := 1)
    (1 + (2 : ℕ)) (2 + (2 : ℕ)) (3 + (2 : ℕ)) 4 one_ne_zero one_ne_zero
    (by norm_num) (by norm_num)]
  simp only [Nat.reduceAdd, sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one, mul_one,
    discreteAppellF4₁Coeff_def, ascPochhammer_zero, ascPochhammer_succ_right, eval_one, eval_X,
    eval_mul, eval_add, eval_natCast, Nat.factorial_zero, Nat.factorial_one]
  norm_num

/-- Non-vacuity witness showing the `r = 2` differential formula for `discreteAppellF4₂` holds
inside Horn's domain with nonzero evaluation at
`(a, b, c₁, c₂, t, k, r, x, y) = (1, 2, 3, 4, 2, 1, 2, 1 / 9, 1 / 9)`. -/
theorem discreteAppellF4₂_diffFormulas_witness :
    (1 / 9 : ℂ) ^ 2 * iteratedDeriv 2
        (fun u ↦ discreteAppellF4₂ 1 2 3 4 2 1 u (1 / 9)) (1 / 9) =
      (((-1 : ℂ) ^ (2 * 1) * (ascPochhammer ℂ 2).eval 1 * (ascPochhammer ℂ 2).eval 2 *
        (ascPochhammer ℂ (2 * 1)).eval (-2) * (1 / 9 : ℂ) ^ 2) / (ascPochhammer ℂ 2).eval 3) *
        discreteAppellF4₂ (1 + (2 : ℕ)) (2 + (2 : ℕ)) (3 + (2 : ℕ)) 4
          (2 - (2 : ℕ) * (1 : ℕ)) 1 (1 / 9) (1 / 9) ∧
      (1 / 9 : ℂ) ^ 2 * iteratedDeriv 2
        (fun u ↦ discreteAppellF4₂ 1 2 3 4 2 1 u (1 / 9)) (1 / 9) ≠ 0 := by
  have heq := discreteAppellF4₂_pow_mul_iteratedDeriv_fst 1 2 (c₁ := 3) 4 2 1 2
    natCast_three_add_ne_zero (Or.inl ⟨one_ne_zero, 2, by norm_num⟩) (1 / 9) (1 / 9)
  refine ⟨heq, ?_⟩
  rw [heq, discreteAppellF4₂_eq_sum_of_t_natCast (T := 0) (k := 1)
    (1 + (2 : ℕ)) (2 + (2 : ℕ)) (3 + (2 : ℕ)) 4 one_ne_zero (by norm_num)]
  simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, mul_one,
    discreteAppellF4₂Coeff_def, ascPochhammer_zero, ascPochhammer_succ_right, eval_one, eval_X,
    eval_mul, eval_add, eval_natCast, Nat.factorial_zero]
  norm_num

end Papers.arxiv_2402_18931
