module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pavel Drábek, Stephen B. Robinson, and
Shohreh Gholizadeh Siahmazgi, "On the Convergence of the Variational Iteration Method for
Klein-Gordon Problems with Variable Coefficients II", arXiv:2407.14423 (v1),
https://arxiv.org/abs/2407.14423. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Papers.arxiv_2407_14423.Defs

/-!
# Discrete Beta Integrals and Truncated-Multiplier VIM Coefficient Recurrence

Formalization of the power-moment integrals, discrete Beta function identities, monomial action of
the truncated VIM step operator, polynomial degree bound, Taylor-coefficient recurrence, and
initial Airy-coefficient stabilization for the partial-sum Lagrange multiplier iteration from Pavel
Drábek, Stephen B. Robinson, and Shohreh Gholizadeh Siahmazgi, *On the Convergence of the
Variational Iteration Method for Klein-Gordon Problems with Variable Coefficients II*
(`arXiv:2407.14423v1`, Sections 3.2–3.3).

## Main declarations

* `Papers.arxiv_2407_14423.integral_sub_pow_mul_pow_prod`,
  `Papers.arxiv_2407_14423.integral_sub_one_pow_mul_pow_prod`,
  `Papers.arxiv_2407_14423.discreteBeta_eq_prod`,
  `Papers.arxiv_2407_14423.discreteBeta_eq_re_betaIntegral`,
  `Papers.arxiv_2407_14423.integral_sub_pow_mul_pow`,
* `Papers.arxiv_2407_14423.discreteBeta_succ_right`,
  `Papers.arxiv_2407_14423.mul_discreteBeta_eq_factorial_div_prod`: power-moment interval
  integrals, falling/rising product formulas, agreement with `Complex.betaIntegral`, and step
  recurrence for `Papers.arxiv_2407_14423.discreteBeta`.
* `Papers.arxiv_2407_14423.vimTruncIter_eq_exp_mul_profile`,
  `Papers.arxiv_2407_14423.vimTruncProfileIter_zero_left`,
  `Papers.arxiv_2407_14423.vimTruncIter_zero_left`: separation of variables for the truncated VIM
  iterates and stationary behavior at truncation order `N = 0`.
* `Papers.arxiv_2407_14423.vimTruncStepOp_const_one`,
  `Papers.arxiv_2407_14423.vimTruncStepOp_id`,
  `Papers.arxiv_2407_14423.vimTruncStepOp_pow`: action of
  `Papers.arxiv_2407_14423.vimTruncStepOp` on `1`, `s`, and `s^m` (`m ≥ 2`).
* `Papers.arxiv_2407_14423.natDegree_vimTruncPoly_le`,
  `Papers.arxiv_2407_14423.exists_poly_vimTruncProfileIter`,
  `Papers.arxiv_2407_14423.vimTruncCoeff_eq_zero_of_gt`: polynomial degree bound `(2N + 2) n` for
  the `n`-th truncated profile iterate and vanishing of higher coefficients.
* `Papers.arxiv_2407_14423.vimTruncCoeff_zero_right`,
  `Papers.arxiv_2407_14423.vimTruncCoeff_one_right`,
  `Papers.arxiv_2407_14423.vimTruncCoeff_two_succ`,
  `Papers.arxiv_2407_14423.vimTruncCoeff_succ_of_ge_three`,
  `Papers.arxiv_2407_14423.vimTruncCoeff_succ_of_gt`: low-order Taylor coefficients and step
  recurrence expressing `a_m^{n+1}` in terms of `(a_k^n)`.
* `Papers.arxiv_2407_14423.vimTruncCoeff_eq_airyCoeff_of_le`,
  `Papers.arxiv_2407_14423.vimTruncCoeff_zero_two_ne_airyCoeff`,
  `Papers.arxiv_2407_14423.vimTruncCoeff_one_four_eq_zero`,
  `Papers.arxiv_2407_14423.vimTruncCoeff_one_four_ne_airyCoeff`,
  `Papers.arxiv_2407_14423.exists_counterexample_lemma1_bound`: agreement of `a_m^n` with the Airy
  coefficients `a_m` for `m ≤ 2n + 1` and sharpness counterexamples at `m = 2n + 2`.

## Source correspondence

* `main.tex` (`arXiv:2407.14423v1`):
  - Section 3.2 (Eq. (10), ll. 299–326): `integral_sub_pow_mul_pow_prod`,
    `integral_sub_one_pow_mul_pow_prod`, `discreteBeta_eq_prod`,
    `discreteBeta_eq_re_betaIntegral`, `integral_sub_pow_mul_pow`, `discreteBeta_succ_right`,
    `mul_discreteBeta_eq_factorial_div_prod`.
  - Section 3.3 (Eq. (11), Eq. (12), Lemma 1, Lemma 2, ll. 327–429):
    `vimTruncIter_eq_exp_mul_profile`, `vimTruncProfileIter_zero_left`,
    `vimTruncIter_zero_left`, `vimTruncStepOp_const_one`, `vimTruncStepOp_id`,
    `vimTruncStepOp_pow`, `natDegree_vimTruncPoly_le`, `exists_poly_vimTruncProfileIter`,
    `vimTruncCoeff_eq_zero_of_gt`, `vimTruncCoeff_zero_right`, `vimTruncCoeff_one_right`,
    `vimTruncCoeff_two_succ`, `vimTruncCoeff_succ_of_ge_three`, `vimTruncCoeff_succ_of_gt`,
    `vimTruncCoeff_eq_airyCoeff_of_le`, `vimTruncCoeff_zero_two_ne_airyCoeff`,
    `vimTruncCoeff_one_four_eq_zero`, `vimTruncCoeff_one_four_ne_airyCoeff`,
    `exists_counterexample_lemma1_bound`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_14423

/-! ### Section 3.2: Power integrals and discrete Beta function identities -/

private lemma prod_Icc_one_eq_prod_range {M : Type*} [CommMonoid M] (f : ℕ → M) (k : ℕ) :
    ∏ j ∈ Finset.Icc 1 k, f j = ∏ j ∈ Finset.range k, f (j + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega), Finset.prod_range_succ, ih]

private lemma prod_Icc_nonneg_pos (m n : ℕ) :
    (0 : ℝ) < ∏ j ∈ Finset.Icc 1 (m + 1), ((n + j : ℕ) : ℝ) := by
  refine Finset.prod_pos fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  exact Nat.cast_pos.mpr (by omega)

private lemma factorial_add_sub_one_eq_mul_prod_range (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ((m + n - 1).factorial : ℝ) =
      ((n - 1).factorial : ℝ) * ∏ j ∈ Finset.range m, ((n + j : ℕ) : ℝ) := by
  induction m with
  | zero =>
    have h0 : 0 + n - 1 = n - 1 := by omega
    rw [h0, Finset.prod_range_zero, mul_one]
  | succ m ih =>
    have h1 : m + 1 + n - 1 = (m + n - 1) + 1 := by omega
    have h2 : (m + n - 1) + 1 = n + m := by omega
    rw [h1, Nat.factorial_succ, Nat.cast_mul, ih, Finset.prod_range_succ, h2]
    ring

/-- Power-moment interval integral `∫_0^r (s - r)^m s^n ds` in product-denominator form. -/
theorem integral_sub_pow_mul_pow_prod (m n : ℕ) (r : ℝ) :
    ∫ s in (0 : ℝ)..r, (s - r) ^ m * s ^ n =
      (-1 : ℝ) ^ m * (m.factorial : ℝ) * r ^ (m + n + 1) /
        ∏ j ∈ Finset.Icc 1 (m + 1), ((n + j : ℕ) : ℝ) := by
  induction m generalizing n with
  | zero =>
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, Finset.Icc_self,
      Finset.prod_singleton]
    rw [integral_pow]
    have h0 : (0 : ℝ) ^ (n + 1) = 0 := zero_pow (Nat.succ_ne_zero n)
    rw [h0, sub_zero]
    push_cast
    ring
  | succ m ih =>
    let u : ℝ → ℝ := fun s ↦ (s - r) ^ (m + 1)
    let u' : ℝ → ℝ := fun s ↦ ((m + 1 : ℕ) : ℝ) * (s - r) ^ m
    let v : ℝ → ℝ := fun s ↦ s ^ (n + 1) / ((n + 1 : ℕ) : ℝ)
    let v' : ℝ → ℝ := fun s ↦ s ^ n
    have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hu : ∀ s ∈ Set.uIcc 0 r, HasDerivAt u (u' s) s := by
      intro s _
      have hd := (hasDerivAt_pow (m + 1) (s - r)).comp s ((hasDerivAt_id s).sub_const r)
      dsimp only [Function.comp_def, id_eq] at hd
      convert hd using 1
      rw [Nat.add_sub_cancel, mul_one]
    have hv : ∀ s ∈ Set.uIcc 0 r, HasDerivAt v (v' s) s := by
      intro s _
      have hd := (hasDerivAt_pow (n + 1) s).div_const ((n + 1 : ℕ) : ℝ)
      convert hd using 1
      dsimp only [v']
      rw [Nat.add_sub_cancel, mul_div_cancel_left₀ _ hn1_ne]
    have hu'_int : IntervalIntegrable u' MeasureTheory.volume 0 r :=
      (continuous_const.mul ((continuous_id.sub continuous_const).pow m)).intervalIntegrable 0 r
    have hv'_int : IntervalIntegrable v' MeasureTheory.volume 0 r :=
      (continuous_id.pow n).intervalIntegrable 0 r
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
    have hur : u r = 0 := by simp [u]
    have hv0 : v 0 = 0 := by simp [v]
    have hpull :
        (∫ s in (0 : ℝ)..r, u' s * v s) =
          (((m + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
            ∫ s in (0 : ℝ)..r, (s - r) ^ m * s ^ (n + 1) := by
      have hcongr :
          (fun s ↦ u' s * v s) =
            fun s ↦ (((m + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * ((s - r) ^ m * s ^ (n + 1)) := by
        ext s
        dsimp only [u', v]
        ring
      rw [hcongr, intervalIntegral.integral_const_mul]
    change ∫ s in (0 : ℝ)..r, u s * v' s = _
    rw [hibp, hur, hv0, zero_mul, mul_zero, sub_zero, zero_sub, hpull, ih (n + 1)]
    have hprod :
        ((n + 1 : ℕ) : ℝ) * ∏ j ∈ Finset.Icc 1 (m + 1), ((n + 1 + j : ℕ) : ℝ) =
          ∏ j ∈ Finset.Icc 1 (m + 2), ((n + j : ℕ) : ℝ) := by
      rw [prod_Icc_one_eq_prod_range, prod_Icc_one_eq_prod_range,
        Finset.prod_range_succ' _ (m + 1), mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      congr 1
      omega
    have hadd : m + (n + 1) + 1 = m + 1 + n + 1 := by omega
    rw [hadd, Nat.factorial_succ, Nat.cast_mul, pow_succ (-1 : ℝ), ← hprod]
    have hp_ne : (∏ j ∈ Finset.Icc 1 (m + 1), ((n + 1 + j : ℕ) : ℝ)) ≠ 0 :=
      (prod_Icc_nonneg_pos m (n + 1)).ne'
    field_simp [hn1_ne, hp_ne]

/-- Unit-interval specialization `∫_0^1 (s - 1)^m s^n ds` in product-denominator form. -/
theorem integral_sub_one_pow_mul_pow_prod (m n : ℕ) :
    ∫ s in (0 : ℝ)..1, (s - 1) ^ m * s ^ n =
      (-1 : ℝ) ^ m * (m.factorial : ℝ) /
        ∏ j ∈ Finset.Icc 1 (m + 1), ((n + j : ℕ) : ℝ) := by
  simpa only [one_pow, mul_one] using integral_sub_pow_mul_pow_prod m n 1

/-- Rising-product formula `B(m, n) = (m - 1)! / ∏_{j=0}^{m-1} (n + j)` for `1 ≤ m` and `1 ≤ n`. -/
theorem discreteBeta_eq_prod {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    discreteBeta m n =
      ((m - 1).factorial : ℝ) / ∏ j ∈ Finset.range m, ((n + j : ℕ) : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [discreteBeta_def, Nat.cast_mul, factorial_add_sub_one_eq_mul_prod_range (k + 1) hn]
  have hfac_ne : (((n - 1).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  rw [mul_comm (((n - 1).factorial : ℕ) : ℝ), mul_div_mul_right _ _ hfac_ne]

/-- Agreement of `discreteBeta m n` with the real part of Mathlib's `Complex.betaIntegral` for
positive integers `m` and `n`. -/
theorem discreteBeta_eq_re_betaIntegral {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    discreteBeta m n = (Complex.betaIntegral (m : ℂ) (n : ℂ)).re := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hre : 0 < ((n : ℂ)).re := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_re]
    exact Nat.cast_pos.mpr hn
  have hsymm : Complex.betaIntegral ((k + 1 : ℕ) : ℂ) (n : ℂ) =
      Complex.betaIntegral (n : ℂ) ((k : ℂ) + 1) := by
    rw [Complex.betaIntegral_symm]
    push_cast
    rfl
  rw [hsymm, Complex.betaIntegral_eval_nat_add_one_right hre k, discreteBeta_eq_prod hm hn]
  have hsub : k + 1 - 1 = k := by omega
  rw [hsub]
  have hcast :
      ((k.factorial : ℂ) / ∏ j ∈ Finset.range (k + 1), ((n : ℂ) + (j : ℂ))) =
        (((k.factorial : ℝ) / ∏ j ∈ Finset.range (k + 1), ((n + j : ℕ) : ℝ) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.ofReal_re]

/-- Power-moment interval integral `∫_0^r (s - r)^m s^n ds` expressed via `discreteBeta`. -/
theorem integral_sub_pow_mul_pow (m n : ℕ) (r : ℝ) :
    ∫ s in (0 : ℝ)..r, (s - r) ^ m * s ^ n =
      (-1 : ℝ) ^ m * discreteBeta (m + 1) (n + 1) * r ^ (m + n + 1) := by
  rw [integral_sub_pow_mul_pow_prod, discreteBeta_eq_prod (by omega) (by omega),
    prod_Icc_one_eq_prod_range]
  have hsub : m + 1 - 1 = m := by omega
  have hprod :
      (∏ j ∈ Finset.range (m + 1), ((n + (j + 1) : ℕ) : ℝ)) =
        ∏ j ∈ Finset.range (m + 1), ((n + 1 + j : ℕ) : ℝ) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1
    omega
  rw [hsub, hprod]
  ring

/-- Step recurrence `B(m, n + 1) = B(n, m) * (n / (m + n))` for `1 ≤ m` and `1 ≤ n`. -/
theorem discreteBeta_succ_right {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    discreteBeta m (n + 1) = discreteBeta n m * ((n : ℝ) / ((m + n : ℕ) : ℝ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [discreteBeta_def, discreteBeta_def]
  have h1 : k + 1 - 1 = k := by omega
  have h2 : l + 1 + 1 - 1 = l + 1 := by omega
  have h3 : l + 1 - 1 = l := by omega
  have h4 : k + 1 + (l + 1 + 1) - 1 = (k + l + 1) + 1 := by omega
  have h5 : l + 1 + (k + 1) - 1 = k + l + 1 := by omega
  have h6 : k + 1 + (l + 1) = (k + l + 1) + 1 := by omega
  rw [h1, h2, h3, h4, h5, h6, Nat.factorial_succ l, Nat.factorial_succ (k + l + 1)]
  push_cast
  have hmn_ne : ((k : ℝ) + (l : ℝ) + 1 + 1) ≠ 0 := by positivity
  have hfac_ne : (((k + l + 1).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hmn_ne, hfac_ne]

/-- Cancellation identity `(p + 1) p B(k + 1, p) = k! / ∏_{i = p + 2}^{p + k} i` for `1 ≤ k` and
`1 ≤ p`. -/
theorem mul_discreteBeta_eq_factorial_div_prod {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p) :
    ((p + 1 : ℕ) : ℝ) * (p : ℝ) * discreteBeta (k + 1) p =
      (k.factorial : ℝ) / ∏ i ∈ Finset.Icc (p + 2) (p + k), (i : ℝ) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [discreteBeta_eq_prod (by omega) hp]
  have hsub : k' + 1 + 1 - 1 = k' + 1 := by omega
  rw [hsub, Finset.prod_range_succ', Finset.prod_range_succ']
  have hprod :
      (∏ j ∈ Finset.range k', ((p + (j + 1 + 1) : ℕ) : ℝ)) =
        ∏ i ∈ Finset.Icc (p + 2) (p + (k' + 1)), (i : ℝ) := by
    induction k' with
    | zero =>
      rw [Finset.prod_range_zero, Finset.Icc_eq_empty (by omega), Finset.prod_empty]
    | succ d ih =>
      have htop : p + (d + 1 + 1) = (p + (d + 1)) + 1 := by omega
      rw [Finset.prod_range_succ, ih (by omega) (by omega), htop,
        Finset.prod_Icc_succ_top (by omega)]
  rw [hprod]
  have hp0 : ((p + 0 : ℕ) : ℝ) = (p : ℝ) := by simp
  have hp1 : ((p + (0 + 1) : ℕ) : ℝ) = ((p + 1 : ℕ) : ℝ) := rfl
  rw [hp0, hp1]
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp1_ne : ((p + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hpr_ne : (∏ i ∈ Finset.Icc (p + 2) (p + (k' + 1)), (i : ℝ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    exact Nat.cast_ne_zero.mpr (by omega)
  field_simp [hp_ne, hp1_ne, hpr_ne]

/-! ### Section 3.3: Separation of variables and truncation order `N = 0` -/

private lemma hasDerivAt_cexp_I_mul_trunc (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Complex.exp (Complex.I * (τ : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ Complex.I * (τ : ℂ)) Complex.I t := by
    simpa using (hasDerivAt_id t).ofReal_comp.const_mul Complex.I
  simpa only [Function.comp_def, smul_eq_mul, mul_comm] using
    (Complex.hasDerivAt_exp (Complex.I * (t : ℂ))).scomp t hlin

private lemma continuous_lagrangePartialSum (N : ℕ) (r : ℝ) :
    Continuous (fun s ↦ lagrangePartialSum N r s) := by
  rw [funext (fun s ↦ lagrangePartialSum_def N r s)]
  exact continuous_finsetSum _ fun k _ ↦
    continuous_const.mul ((continuous_id.sub continuous_const).pow k)

/-- Separation of variables `u_n(r, t) = exp(i t) φ_n(r)` for the truncated-multiplier VIM
iterates. -/
theorem vimTruncIter_eq_exp_mul_profile (N n : ℕ) (r t : ℝ) :
    vimTruncIter N n r t = Complex.exp (Complex.I * (t : ℂ)) * (vimTruncProfileIter N n r : ℂ) := by
  induction n generalizing r t with
  | zero => simp [vimTruncIter_zero, vimTruncProfileIter_zero]
  | succ n ih =>
    have hfn : (fun s' ↦ vimTruncIter N n s' t) =
        fun s' ↦ Complex.exp (Complex.I * (t : ℂ)) * (vimTruncProfileIter N n s' : ℂ) :=
      funext fun s' ↦ ih s' t
    have hcn : ContDiff ℝ 2 (vimTruncProfileIter N n) :=
      (contDiff_vimTruncProfileIter N n).of_le (mod_cast le_top)
    have hres_kg : ∀ s : ℝ,
        kleinGordonResidual (vimTruncIter N n) s t =
          Complex.exp (Complex.I * (t : ℂ)) * (airyResidual (vimTruncProfileIter N n) s : ℂ) := by
      intro s
      have hdr1 : ∀ s' : ℝ, HasDerivAt (fun x ↦ vimTruncIter N n x t)
          (Complex.exp (Complex.I * (t : ℂ)) *
            Complex.ofReal (deriv (vimTruncProfileIter N n) s')) s' := by
        intro s'
        rw [hfn]
        exact (hcn.differentiable (by norm_num) s').hasDerivAt.ofReal_comp.const_mul _
      have hderiv_r : (fun s' ↦ deriv (fun x ↦ vimTruncIter N n x t) s') =
          fun s' ↦ Complex.exp (Complex.I * (t : ℂ)) *
            Complex.ofReal (deriv (vimTruncProfileIter N n) s') :=
        funext fun s' ↦ (hdr1 s').deriv
      have hdr2 : HasDerivAt (fun s' ↦ deriv (fun x ↦ vimTruncIter N n x t) s')
          (Complex.exp (Complex.I * (t : ℂ)) *
            Complex.ofReal (deriv (deriv (vimTruncProfileIter N n)) s)) s := by
        rw [hderiv_r]
        exact (hcn.differentiable_deriv_two s).hasDerivAt.ofReal_comp.const_mul _
      have hdt1 : ∀ τ : ℝ, HasDerivAt (fun τ' ↦ vimTruncIter N n s τ')
          (Complex.I * Complex.exp (Complex.I * (τ : ℂ)) *
            (vimTruncProfileIter N n s : ℂ)) τ := by
        intro τ
        have hfun_t : (fun τ' : ℝ ↦ vimTruncIter N n s τ') =
            fun τ' : ℝ ↦ Complex.exp (Complex.I * (τ' : ℂ)) * (vimTruncProfileIter N n s : ℂ) :=
          funext fun τ' ↦ ih s τ'
        rw [hfun_t]
        exact (hasDerivAt_cexp_I_mul_trunc τ).mul_const (vimTruncProfileIter N n s : ℂ)
      have hderiv_t : (fun τ : ℝ ↦ deriv (fun τ' ↦ vimTruncIter N n s τ') τ) =
          fun τ : ℝ ↦ Complex.I * Complex.exp (Complex.I * (τ : ℂ)) *
            (vimTruncProfileIter N n s : ℂ) :=
        funext fun τ ↦ (hdt1 τ).deriv
      have hdt2 : HasDerivAt (fun τ ↦ deriv (fun τ' ↦ vimTruncIter N n s τ') τ)
          (Complex.I * (Complex.I * Complex.exp (Complex.I * (t : ℂ))) *
            (vimTruncProfileIter N n s : ℂ)) t := by
        rw [hderiv_t]
        simpa only [mul_assoc] using
          ((hasDerivAt_cexp_I_mul_trunc t).const_mul Complex.I).mul_const
            (vimTruncProfileIter N n s : ℂ)
      rw [kleinGordonResidual_def, hdr2.deriv, hdt2.deriv, ih s t, airyResidual_def]
      simp only [Complex.ofReal_add, Complex.ofReal_mul]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination
        -Complex.exp (Complex.I * (t : ℂ)) * (vimTruncProfileIter N n s : ℂ) * hI2
    have hcont_res : Continuous (airyResidual (vimTruncProfileIter N n)) := by
      have h1 : ContDiff ℝ ((1 : ℕ∞) + 1) (vimTruncProfileIter N n) := by
        simpa [one_add_one_eq_two] using hcn
      rw [funext (fun s ↦ airyResidual_def (vimTruncProfileIter N n) s)]
      exact ((h1.deriv'.continuous_deriv le_rfl).add (continuous_id.mul hcn.continuous)).add
        hcn.continuous
    have hint_real : IntervalIntegrable
        (fun s ↦ lagrangePartialSum N r s * airyResidual (vimTruncProfileIter N n) s)
        MeasureTheory.volume 0 r :=
      ((continuous_lagrangePartialSum N r).mul hcont_res).intervalIntegrable 0 r
    have hcomm : Complex.ofRealCLM
        (∫ s in (0 : ℝ)..r,
          lagrangePartialSum N r s * airyResidual (vimTruncProfileIter N n) s) =
        ∫ s in (0 : ℝ)..r,
          Complex.ofRealCLM
            (lagrangePartialSum N r s * airyResidual (vimTruncProfileIter N n) s) :=
      (Complex.ofRealCLM.intervalIntegral_comp_comm hint_real).symm
    simp only [Complex.ofRealCLM_apply] at hcomm
    have hcongr :
        (fun s ↦ (lagrangePartialSum N r s : ℂ) *
            kleinGordonResidual (vimTruncIter N n) s t) =
          fun s ↦ Complex.exp (Complex.I * (t : ℂ)) *
            ((lagrangePartialSum N r s *
              airyResidual (vimTruncProfileIter N n) s : ℝ) : ℂ) := by
      ext s
      rw [hres_kg s]
      push_cast
      ring
    rw [vimTruncIter_succ, ih r t, hcongr, intervalIntegral.integral_const_mul, ← hcomm,
      vimTruncProfileIter_succ_eq]
    push_cast
    ring

/-- At truncation order `N = 0`, every spatial VIM profile iterate remains identically `1`. -/
theorem vimTruncProfileIter_zero_left (n : ℕ) (r : ℝ) : vimTruncProfileIter 0 n r = 1 := by
  induction n generalizing r with
  | zero => exact vimTruncProfileIter_zero 0 r
  | succ n ih =>
    rw [vimTruncProfileIter_succ_eq, ih r]
    simp [lagrangePartialSum_zero]

/-- At truncation order `N = 0`, every full VIM iterate remains equal to `exp(i t)`. -/
theorem vimTruncIter_zero_left (n : ℕ) (r t : ℝ) :
    vimTruncIter 0 n r t = Complex.exp (Complex.I * (t : ℂ)) := by
  rw [vimTruncIter_eq_exp_mul_profile, vimTruncProfileIter_zero_left, Complex.ofReal_one, mul_one]

/-! ### Action of `vimTruncStepOp` on monomials and constructive basis polynomials -/

private lemma airyResidual_pow (m : ℕ) (s : ℝ) :
    airyResidual (fun x ↦ x ^ m) s =
      (m : ℝ) * ((m : ℝ) - 1) * s ^ (m - 2) + s ^ m + s ^ (m + 1) := by
  have heval : (fun x : ℝ ↦ x ^ m) = fun x : ℝ ↦ (Polynomial.X ^ m : Polynomial ℝ).eval x := by
    ext x
    simp
  rw [heval, airyResidual_eval_poly]
  rcases m with _ | _ | k
  · simp only [pow_zero, Polynomial.derivative_one, Polynomial.derivative_zero, zero_add, mul_one,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Nat.cast_zero, zero_mul]
    ring
  · simp only [pow_one, Polynomial.derivative_X, Polynomial.derivative_one, zero_add,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Nat.cast_one, sub_self,
      mul_zero]
    ring
  · change Polynomial.eval s
        (Polynomial.derivative (Polynomial.derivative (Polynomial.X ^ (k + 2))) +
          Polynomial.X * Polynomial.X ^ (k + 2) + Polynomial.X ^ (k + 2)) =
      ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) * s ^ (k + 2 - 2) + s ^ (k + 2) +
        s ^ (k + 2 + 1)
    simp only [Polynomial.derivative_X_pow, Polynomial.derivative_C_mul, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have h1 : k + 2 - 1 - 1 = k := by omega
    have h2 : k + 2 - 1 = k + 1 := by omega
    have h3 : k + 2 - 2 = k := by omega
    rw [h1, h2, h3]
    push_cast
    ring

private def lagrangeIntPoly (N q : ℕ) : Polynomial ℝ :=
  -(Polynomial.C (discreteBeta 2 (q + 1)) * Polynomial.X ^ (q + 2)) +
    ∑ k ∈ Finset.Icc 3 N, Polynomial.C ((-1 : ℝ) ^ k) *
      ∑ j ∈ Finset.range (k + 1),
        Polynomial.C (lagrangePolyCoeff k j * discreteBeta (k + 1) (q + 1)) *
          Polynomial.X ^ (k + q + j + 1)

private lemma lagrangeIntPoly_eval {N : ℕ} (hN : 1 ≤ N) (q : ℕ) (r : ℝ) :
    (lagrangeIntPoly N q).eval r =
      ∫ s in (0 : ℝ)..r, lagrangePartialSum N r s * s ^ q := by
  have hcongr :
      (fun s ↦ lagrangePartialSum N r s * s ^ q) =
        fun s ↦ (s - r) ^ 1 * s ^ q +
          ∑ k ∈ Finset.Icc 3 N, lagrangeCoeff k r * ((s - r) ^ k * s ^ q) := by
    ext s
    rw [lagrangePartialSum_eq_sub_add_Icc hN r s, add_mul, Finset.sum_mul, pow_one]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hint1 : IntervalIntegrable (fun s ↦ (s - r) ^ 1 * s ^ q) MeasureTheory.volume 0 r :=
    ((continuous_id.sub continuous_const).pow 1 |>.mul (continuous_id.pow q)).intervalIntegrable 0 r
  have hint_k : ∀ k ∈ Finset.Icc 3 N,
      IntervalIntegrable (fun s ↦ lagrangeCoeff k r * ((s - r) ^ k * s ^ q))
        MeasureTheory.volume 0 r := by
    intro k _
    exact (continuous_const.mul
      (((continuous_id.sub continuous_const).pow k).mul
        (continuous_id.pow q))).intervalIntegrable 0 r
  have hint2 : IntervalIntegrable
      (fun s ↦ ∑ k ∈ Finset.Icc 3 N, lagrangeCoeff k r * ((s - r) ^ k * s ^ q))
      MeasureTheory.volume 0 r := by
    refine (continuous_finsetSum _ fun k _ ↦ ?_).intervalIntegrable 0 r
    exact continuous_const.mul
      (((continuous_id.sub continuous_const).pow k).mul (continuous_id.pow q))
  rw [hcongr, intervalIntegral.integral_add hint1 hint2, integral_sub_pow_mul_pow 1 q r,
    intervalIntegral.integral_finsetSum hint_k]
  unfold lagrangeIntPoly
  simp only [Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum (ι := ℕ) (R := ℝ)]
  have hadd1 : 1 + q + 1 = q + 2 := by omega
  rw [hadd1]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_sub_pow_mul_pow k q r,
      lagrangeCoeff_eq_sum_range k r, Finset.sum_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← show r ^ j * r ^ (k + q + 1) = r ^ (k + q + j + 1) by
      rw [← pow_add]; exact congrArg (r ^ ·) (by omega)]
    ring

private def stepBasisPoly (N m : ℕ) : Polynomial ℝ :=
  Polynomial.X ^ m +
    Polynomial.C ((m : ℝ) * ((m : ℝ) - 1)) * lagrangeIntPoly N (m - 2) +
    lagrangeIntPoly N m +
    lagrangeIntPoly N (m + 1)

private lemma stepBasisPoly_eval {N : ℕ} (hN : 1 ≤ N) (m : ℕ) (r : ℝ) :
    (stepBasisPoly N m).eval r = vimTruncStepOp N (fun s ↦ s ^ m) r := by
  have hint_pow : ∀ q : ℕ,
      IntervalIntegrable (fun s ↦ lagrangePartialSum N r s * s ^ q) MeasureTheory.volume 0 r :=
    fun q ↦ ((continuous_lagrangePartialSum N r).mul (continuous_id.pow q)).intervalIntegrable 0 r
  have hint_c : IntervalIntegrable
      (fun s ↦ ((m : ℝ) * ((m : ℝ) - 1)) * (lagrangePartialSum N r s * s ^ (m - 2)))
      MeasureTheory.volume 0 r :=
    (hint_pow (m - 2)).const_mul _
  have hcongr :
      (fun s ↦ lagrangePartialSum N r s * airyResidual (fun x ↦ x ^ m) s) =
        fun s ↦ (((m : ℝ) * ((m : ℝ) - 1)) * (lagrangePartialSum N r s * s ^ (m - 2)) +
          lagrangePartialSum N r s * s ^ m) + lagrangePartialSum N r s * s ^ (m + 1) := by
    ext s
    rw [airyResidual_pow m s]
    ring
  rw [vimTruncStepOp_def, hcongr,
    intervalIntegral.integral_add (hint_c.add (hint_pow m)) (hint_pow (m + 1)),
    intervalIntegral.integral_add hint_c (hint_pow m),
    intervalIntegral.integral_const_mul]
  unfold stepBasisPoly
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, lagrangeIntPoly_eval hN]
  ring

private lemma discreteBeta_two_right {p : ℕ} (hp : 1 ≤ p) :
    discreteBeta 2 p = 1 / (((p + 1 : ℕ) : ℝ) * (p : ℝ)) := by
  rw [discreteBeta_eq_prod (by omega) hp, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_zero, show ((p + 0 : ℕ) : ℝ) = (p : ℝ) by simp]
  norm_num; ring

private lemma discreteBeta_two_sub_one {m : ℕ} (hm : 2 ≤ m) :
    discreteBeta 2 (m - 1) = 1 / ((m : ℝ) * ((m : ℝ) - 1)) := by
  rw [discreteBeta_two_right (by omega),
    show ((m - 1 + 1 : ℕ) : ℝ) = (m : ℝ) by exact_mod_cast (by omega : m - 1 + 1 = m),
    show ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 by rw [Nat.cast_sub (by omega)]; simp]

private lemma mul_discreteBeta_two_sub_one {m : ℕ} (hm : 2 ≤ m) :
    (m : ℝ) * ((m : ℝ) - 1) * discreteBeta 2 (m - 1) = 1 := by
  rw [discreteBeta_two_sub_one hm]
  exact mul_one_div_cancel (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    (sub_ne_zero.mpr (by exact_mod_cast (by omega : m ≠ 1))))

private lemma combine_double_sum2 (N : ℕ) (f g fg : ℕ → ℕ → ℝ)
    (hfg : ∀ k ∈ Finset.Icc 3 N, ∀ j ∈ Finset.range (k + 1), f k j + g k j = fg k j) :
    (∑ k ∈ Finset.Icc 3 N, (-1 : ℝ) ^ k *
        ∑ j ∈ Finset.range (k + 1), lagrangePolyCoeff k j * f k j) +
      (∑ k ∈ Finset.Icc 3 N, (-1 : ℝ) ^ k *
        ∑ j ∈ Finset.range (k + 1), lagrangePolyCoeff k j * g k j) =
      ∑ k ∈ Finset.Icc 3 N, (-1 : ℝ) ^ k *
        ∑ j ∈ Finset.range (k + 1), lagrangePolyCoeff k j * fg k j := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [← hfg k hk j hj]
  ring

private lemma combine_double_sum3 (N : ℕ) (c : ℝ) (f g h fgh : ℕ → ℕ → ℝ)
    (hfgh : ∀ k ∈ Finset.Icc 3 N, ∀ j ∈ Finset.range (k + 1),
      c * f k j + g k j + h k j = fgh k j) :
    c * (∑ k ∈ Finset.Icc 3 N, (-1 : ℝ) ^ k *
        ∑ j ∈ Finset.range (k + 1), lagrangePolyCoeff k j * f k j) +
      (∑ k ∈ Finset.Icc 3 N, (-1 : ℝ) ^ k *
        ∑ j ∈ Finset.range (k + 1), lagrangePolyCoeff k j * g k j) +
      (∑ k ∈ Finset.Icc 3 N, (-1 : ℝ) ^ k *
        ∑ j ∈ Finset.range (k + 1), lagrangePolyCoeff k j * h k j) =
      ∑ k ∈ Finset.Icc 3 N, (-1 : ℝ) ^ k *
        ∑ j ∈ Finset.range (k + 1), lagrangePolyCoeff k j * fgh k j := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← mul_left_comm ((-1 : ℝ) ^ k), Finset.mul_sum, ← mul_add, ← mul_add,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [← hfgh k hk j hj]
  ring

/-- Action of `vimTruncStepOp N` (`1 ≤ N`) on the constant function `1`. -/
theorem vimTruncStepOp_const_one {N : ℕ} (hN : 1 ≤ N) (r : ℝ) :
    vimTruncStepOp N (fun _ ↦ 1) r =
      1 - (discreteBeta 2 1 * r ^ 2 + discreteBeta 2 2 * r ^ 3) +
        ∑ k ∈ Finset.Icc 3 N, (-1 : ℝ) ^ k *
          ∑ j ∈ Finset.range (k + 1), lagrangePolyCoeff k j *
            (discreteBeta (k + 1) 1 * r ^ (k + j + 1) +
              discreteBeta (k + 1) 2 * r ^ (k + j + 2)) := by
  have hf : (fun _ : ℝ ↦ (1 : ℝ)) = fun s : ℝ ↦ s ^ 0 := by ext; simp
  rw [hf, ← stepBasisPoly_eval hN 0 r]
  unfold stepBasisPoly lagrangeIntPoly
  simp only [pow_zero, Nat.cast_zero, zero_mul, Polynomial.C_0, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum (ι := ℕ) (R := ℝ),
    zero_add, add_zero, mul_assoc]
  change 1 + (-(discreteBeta 2 1 * r ^ 2) +
      ∑ k ∈ Finset.Icc 3 N, (-1 : ℝ) ^ k *
        ∑ j ∈ Finset.range (k + 1),
          lagrangePolyCoeff k j * (discreteBeta (k + 1) 1 * r ^ (k + j + 1))) +
    (-(discreteBeta 2 2 * r ^ 3) +
      ∑ k ∈ Finset.Icc 3 N, (-1 : ℝ) ^ k *
        ∑ j ∈ Finset.range (k + 1),
          lagrangePolyCoeff k j * (discreteBeta (k + 1) 2 * r ^ (k + 1 + j + 1))) = _
  have hsum := combine_double_sum2 N
    (fun k j ↦ discreteBeta (k + 1) 1 * r ^ (k + j + 1))
    (fun k j ↦ discreteBeta (k + 1) 2 * r ^ (k + 1 + j + 1))
    (fun k j ↦ discreteBeta (k + 1) 1 * r ^ (k + j + 1) +
      discreteBeta (k + 1) 2 * r ^ (k + j + 2))
    (fun k _ j _ ↦ by rw [show k + 1 + j + 1 = k + j + 2 by omega])
  linarith [hsum]

/-- Action of `vimTruncStepOp N` (`1 ≤ N`) on the identity function `fun s ↦ s`. -/
theorem vimTruncStepOp_id {N : ℕ} (hN : 1 ≤ N) (r : ℝ) :
    vimTruncStepOp N (fun s ↦ s) r =
      r - (discreteBeta 2 2 * r ^ 3 + discreteBeta 2 3 * r ^ 4) +
        ∑ k ∈ Finset.Icc 3 N, (-1 : ℝ) ^ k *
          ∑ j ∈ Finset.range (k + 1), lagrangePolyCoeff k j *
            (discreteBeta (k + 1) 2 * r ^ (k + j + 2) +
              discreteBeta (k + 1) 3 * r ^ (k + j + 3)) := by
  have hf : (fun s : ℝ ↦ s) = fun s : ℝ ↦ s ^ 1 := by ext; simp
  rw [hf, ← stepBasisPoly_eval hN 1 r]
  unfold stepBasisPoly lagrangeIntPoly
  simp only [pow_one, Nat.cast_one, sub_self, mul_zero, Polynomial.C_0, zero_mul, add_zero,
    Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum (ι := ℕ) (R := ℝ),
    mul_assoc]
  change r + (-(discreteBeta 2 2 * r ^ 3) +
      ∑ k ∈ Finset.Icc 3 N, (-1 : ℝ) ^ k *
        ∑ j ∈ Finset.range (k + 1),
          lagrangePolyCoeff k j * (discreteBeta (k + 1) 2 * r ^ (k + 1 + j + 1))) +
    (-(discreteBeta 2 3 * r ^ 4) +
      ∑ k ∈ Finset.Icc 3 N, (-1 : ℝ) ^ k *
        ∑ j ∈ Finset.range (k + 1),
          lagrangePolyCoeff k j * (discreteBeta (k + 1) 3 * r ^ (k + 2 + j + 1))) = _
  have hsum := combine_double_sum2 N
    (fun k j ↦ discreteBeta (k + 1) 2 * r ^ (k + 1 + j + 1))
    (fun k j ↦ discreteBeta (k + 1) 3 * r ^ (k + 2 + j + 1))
    (fun k j ↦ discreteBeta (k + 1) 2 * r ^ (k + j + 2) +
      discreteBeta (k + 1) 3 * r ^ (k + j + 3))
    (fun k _ j _ ↦ by
      rw [show k + 1 + j + 1 = k + j + 2 by omega, show k + 2 + j + 1 = k + j + 3 by omega])
  linarith [hsum]

/-- Action of `vimTruncStepOp N` (`1 ≤ N`) on a monomial `fun s ↦ s ^ m` for `2 ≤ m`. -/
theorem vimTruncStepOp_pow {N m : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m) (r : ℝ) :
    vimTruncStepOp N (fun s ↦ s ^ m) r =
      -(discreteBeta 2 (m + 1) * r ^ (m + 2) + discreteBeta 2 (m + 2) * r ^ (m + 3)) +
        ∑ k ∈ Finset.Icc 3 N, (-1 : ℝ) ^ k *
          ∑ j ∈ Finset.range (k + 1), lagrangePolyCoeff k j *
            ((m : ℝ) * ((m : ℝ) - 1) * discreteBeta (k + 1) (m - 1) * r ^ (k + m + j - 1) +
              discreteBeta (k + 1) (m + 1) * r ^ (k + m + j + 1) +
              discreteBeta (k + 1) (m + 2) * r ^ (k + m + j + 2)) := by
  rw [← stepBasisPoly_eval hN m r]
  unfold stepBasisPoly lagrangeIntPoly
  simp only [Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum (ι := ℕ) (R := ℝ)]
  rw [show m - 2 + 1 = m - 1 by omega, show m - 2 + 2 = m by omega,
    show m + 1 + 1 = m + 2 from rfl, show m + 1 + 2 = m + 3 from rfl]
  have hlead : r ^ m + (m : ℝ) * ((m : ℝ) - 1) * (-(discreteBeta 2 (m - 1) * r ^ m)) = 0 := by
    calc
      r ^ m + (m : ℝ) * ((m : ℝ) - 1) * (-(discreteBeta 2 (m - 1) * r ^ m))
          = (1 - (m : ℝ) * ((m : ℝ) - 1) * discreteBeta 2 (m - 1)) * r ^ m := by ring
      _ = 0 := by rw [mul_discreteBeta_two_sub_one hm, sub_self, zero_mul]
  simp only [mul_assoc (lagrangePolyCoeff _ _)]
  have hsum := combine_double_sum3 N ((m : ℝ) * ((m : ℝ) - 1))
    (fun k j ↦ discreteBeta (k + 1) (m - 1) * r ^ (k + (m - 2) + j + 1))
    (fun k j ↦ discreteBeta (k + 1) (m + 1) * r ^ (k + m + j + 1))
    (fun k j ↦ discreteBeta (k + 1) (m + 2) * r ^ (k + (m + 1) + j + 1))
    (fun k j ↦ (m : ℝ) * ((m : ℝ) - 1) * (discreteBeta (k + 1) (m - 1) * r ^ (k + m + j - 1)) +
      discreteBeta (k + 1) (m + 1) * r ^ (k + m + j + 1) +
      discreteBeta (k + 1) (m + 2) * r ^ (k + m + j + 2))
    (fun k hk j _ ↦ by
      rw [Finset.mem_Icc] at hk
      rw [show k + (m - 2) + j + 1 = k + m + j - 1 by omega,
        show k + (m + 1) + j + 1 = k + m + j + 2 by omega])
  simp only [← mul_assoc ((m : ℝ) * ((m : ℝ) - 1))] at hsum ⊢
  linarith [hlead, hsum]

/-! ### Polynomial degree bound and Taylor-coefficient recurrence -/

private lemma natDegree_lagrangeIntPoly_le {N : ℕ} (hN : 1 ≤ N) (q : ℕ) :
    (lagrangeIntPoly N q).natDegree ≤ q + 2 * N + 1 := by
  unfold lagrangeIntPoly
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
  · rw [Polynomial.natDegree_neg]
    exact le_trans (Polynomial.natDegree_C_mul_le _ _)
      (le_trans (Polynomial.natDegree_X_pow_le _) (by omega))
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    exact le_trans (Polynomial.natDegree_C_mul_le _ _)
      (le_trans (Polynomial.natDegree_X_pow_le _) (by omega))

private lemma natDegree_stepBasisPoly_le {N : ℕ} (hN : 1 ≤ N) (m : ℕ) :
    (stepBasisPoly N m).natDegree ≤ m + (2 * N + 2) := by
  unfold stepBasisPoly
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
  · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · exact le_trans (Polynomial.natDegree_X_pow_le _) (by omega)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _)
          (le_trans (natDegree_lagrangeIntPoly_le hN (m - 2)) (by omega))
    · exact le_trans (natDegree_lagrangeIntPoly_le hN m) (by omega)
  · exact le_trans (natDegree_lagrangeIntPoly_le hN (m + 1)) (by omega)

private lemma vimTruncPoly_succ_eq_sum_of_le {N : ℕ} (hN : 1 ≤ N) (n M : ℕ)
    (hM : (vimTruncPoly N n).natDegree ≤ M) :
    vimTruncPoly N (n + 1) =
      ∑ m ∈ Finset.range (M + 1), Polynomial.C (vimTruncCoeff N n m) * stepBasisPoly N m := by
  symm
  refine vimTruncPoly_eq_of_eval_eq fun r ↦ ?_
  have hfn : vimTruncProfileIter N n =
      fun s ↦ ∑ m ∈ Finset.range (M + 1), vimTruncCoeff N n m * s ^ m :=
    funext fun s ↦ vimTruncProfileIter_eq_sum_range_of_le N n M hM s
  have hc2 : ∀ m ∈ Finset.range (M + 1), ContDiff ℝ 2 (fun s : ℝ ↦ vimTruncCoeff N n m * s ^ m) :=
    fun m _ ↦ contDiff_const.mul (contDiff_id.pow m)
  rw [vimTruncProfileIter_succ, hfn, vimTruncStepOp_sum N _ _ hc2 r,
    Polynomial.eval_finsetSum (ι := ℕ) (R := ℝ)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hpow_c2 : ContDiff ℝ 2 (fun s : ℝ ↦ s ^ m) := contDiff_id.pow m
  rw [vimTruncStepOp_const_mul N (vimTruncCoeff N n m) hpow_c2 r,
    Polynomial.eval_mul, Polynomial.eval_C, stepBasisPoly_eval hN m r]

/-- The constructive polynomial `vimTruncPoly N n` representing `vimTruncProfileIter N n` has
degree at most `(2N + 2) n`. -/
theorem natDegree_vimTruncPoly_le (N n : ℕ) :
    (vimTruncPoly N n).natDegree ≤ (2 * N + 2) * n := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h1 : vimTruncPoly 0 n = 1 :=
      (vimTruncPoly_eq_of_eval_eq fun r ↦ by simp [vimTruncProfileIter_zero_left]).symm
    rw [h1]
    simp
  · induction n with
    | zero => simp [vimTruncPoly_zero]
    | succ n ih =>
      rw [vimTruncPoly_succ_eq_sum_of_le hN n ((2 * N + 2) * n) ih, Nat.mul_succ]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
      rw [Finset.mem_range] at hm
      exact le_trans (Polynomial.natDegree_C_mul_le _ _)
        (le_trans (natDegree_stepBasisPoly_le hN m) (by omega))

/-- Every truncated spatial VIM iterate `vimTruncProfileIter N n` is given by a polynomial of
degree at most `(2N + 2) n`. -/
theorem exists_poly_vimTruncProfileIter (N n : ℕ) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ (2 * N + 2) * n ∧
      ∀ r : ℝ, vimTruncProfileIter N n r = p.eval r :=
  ⟨vimTruncPoly N n, natDegree_vimTruncPoly_le N n, vimTruncProfileIter_eq_eval N n⟩

/-- Taylor coefficients `vimTruncCoeff N n m` vanish for `m > (2N + 2) n`. -/
theorem vimTruncCoeff_eq_zero_of_gt (N n : ℕ) {m : ℕ} (hm : (2 * N + 2) * n < m) :
    vimTruncCoeff N n m = 0 :=
  vimTruncCoeff_eq_zero_of_natDegree_lt ((natDegree_vimTruncPoly_le N n).trans_lt hm)

private lemma vimTruncCoeff_succ_eq_sum {N : ℕ} (hN : 1 ≤ N) (n B : ℕ)
    (hB : (vimTruncPoly N n).natDegree ≤ B) (d : ℕ) :
    vimTruncCoeff N (n + 1) d =
      ∑ m ∈ Finset.range (B + 1), vimTruncCoeff N n m * (stepBasisPoly N m).coeff d := by
  rw [vimTruncCoeff_def, vimTruncPoly_succ_eq_sum_of_le hN n B hB, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Polynomial.coeff_C_mul]

private lemma lagrangeIntPoly_coeff (N q d : ℕ) :
    (lagrangeIntPoly N q).coeff d =
      -(if d = q + 2 then discreteBeta 2 (q + 1) else 0) +
        ∑ k ∈ Finset.Icc 3 N, (-1 : ℝ) ^ k *
          ∑ j ∈ Finset.range (k + 1), lagrangePolyCoeff k j *
            (if d = k + q + j + 1 then discreteBeta (k + 1) (q + 1) else 0) := by
  unfold lagrangeIntPoly
  simp only [Polynomial.coeff_add, Polynomial.coeff_neg, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff, mul_ite, mul_one, mul_zero]

private lemma stepBasisPoly_base_cancel (m d : ℕ) :
    (if d = m then (1 : ℝ) else 0) +
      (m : ℝ) * ((m : ℝ) - 1) *
        (-(if d = m - 2 + 2 then discreteBeta 2 (m - 2 + 1) else 0)) =
      if m = 0 ∧ d = 0 then 1 else if m = 1 ∧ d = 1 then 1 else 0 := by
  rcases m with _ | _ | k
  · simp
  · by_cases hd : d = 1 <;> simp [hd]
  · change (if d = k + 2 then (1 : ℝ) else 0) +
        ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) *
          (-(if d = k + 2 - 2 + 2 then discreteBeta 2 (k + 2 - 2 + 1) else 0)) =
        if k + 2 = 0 ∧ d = 0 then 1 else if k + 2 = 1 ∧ d = 1 then 1 else 0
    rw [show k + 2 - 2 + 2 = k + 2 by omega, show k + 2 - 2 + 1 = k + 1 by omega]
    have hcancel := mul_discreteBeta_two_sub_one (by omega : 2 ≤ k + 2)
    rw [show k + 2 - 1 = k + 1 by omega] at hcancel
    have h0 : ¬(k + 2 = 0) := by omega
    have h1' : ¬(k + 2 = 1) := by omega
    by_cases hd : d = k + 2
    · rw [ite_eq_left hd, ite_eq_left hd]
      simp only [h0, h1', false_and, ite_false]
      linarith [hcancel]
    · rw [ite_eq_right hd, ite_eq_right hd]
      simp only [h0, h1', false_and, ite_false]
      ring

private def stepKernelTerm (k j m d : ℕ) : ℝ :=
  (m : ℝ) * ((m : ℝ) - 1) *
      (if d = k + (m - 2) + j + 1 then discreteBeta (k + 1) (m - 2 + 1) else 0) +
    (if d = k + m + j + 1 then discreteBeta (k + 1) (m + 1) else 0) +
    (if d = k + (m + 1) + j + 1 then discreteBeta (k + 1) (m + 2) else 0)

private lemma stepKernelTerm_eq_zero_of_lt {k j m d : ℕ} (hd : d < j + k + 1) :
    stepKernelTerm k j m d = 0 := by
  unfold stepKernelTerm
  have e1 : ¬(d = k + (m - 2) + j + 1) := by omega
  have e2 : ¬(d = k + m + j + 1) := by omega
  have e3 : ¬(d = k + (m + 1) + j + 1) := by omega
  rw [ite_eq_right e1, ite_eq_right e2, ite_eq_right e3]
  ring

private lemma stepBasisPoly_coeff (N m d : ℕ) :
    (stepBasisPoly N m).coeff d =
      (if m = 0 ∧ d = 0 then 1 else if m = 1 ∧ d = 1 then 1 else 0) -
        (if d = m + 2 then discreteBeta 2 (m + 1) else 0) -
        (if d = m + 3 then discreteBeta 2 (m + 2) else 0) +
        ∑ k ∈ Finset.Icc 3 N, (-1 : ℝ) ^ k *
          ∑ j ∈ Finset.range (k + 1), lagrangePolyCoeff k j * stepKernelTerm k j m d := by
  unfold stepBasisPoly stepKernelTerm
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    lagrangeIntPoly_coeff]
  have hbase := stepBasisPoly_base_cancel m d
  have hm22 : m + 1 + 1 = m + 2 := rfl
  have hm3 : m + 1 + 2 = m + 3 := rfl
  rw [hm22, hm3]
  have hsum := combine_double_sum3 N ((m : ℝ) * ((m : ℝ) - 1))
    (fun k j ↦ if d = k + (m - 2) + j + 1 then discreteBeta (k + 1) (m - 2 + 1) else 0)
    (fun k j ↦ if d = k + m + j + 1 then discreteBeta (k + 1) (m + 1) else 0)
    (fun k j ↦ if d = k + (m + 1) + j + 1 then discreteBeta (k + 1) (m + 2) else 0)
    (fun k j ↦ (m : ℝ) * ((m : ℝ) - 1) *
        (if d = k + (m - 2) + j + 1 then discreteBeta (k + 1) (m - 2 + 1) else 0) +
      (if d = k + m + j + 1 then discreteBeta (k + 1) (m + 1) else 0) +
      (if d = k + (m + 1) + j + 1 then discreteBeta (k + 1) (m + 2) else 0))
    (fun _ _ _ _ ↦ rfl)
  linarith [hbase, hsum]

private lemma sum_stepKernelTerm_eq_zero_of_le_two (N m : ℕ) {d : ℕ} (hd : d ≤ 2) :
    (∑ k ∈ Finset.Icc 3 N, (-1 : ℝ) ^ k *
      ∑ j ∈ Finset.range (k + 1), lagrangePolyCoeff k j * stepKernelTerm k j m d) = 0 := by
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ ↦ ?_)
  rw [stepKernelTerm_eq_zero_of_lt (by omega), mul_zero]

/-- Constant-term normalization `a_0^n = 1` for every truncation order `N` and iterate `n`. -/
theorem vimTruncCoeff_zero_right (N n : ℕ) : vimTruncCoeff N n 0 = 1 := by
  have hat0 : ∀ k : ℕ, vimTruncProfileIter N k 0 = 1 := by
    intro k
    induction k with
    | zero => exact vimTruncProfileIter_zero N 0
    | succ k ih =>
      rw [vimTruncProfileIter_succ_eq, ih, intervalIntegral.integral_same, add_zero]
  rw [vimTruncCoeff_def, Polynomial.coeff_zero_eq_eval_zero, ← vimTruncProfileIter_eq_eval, hat0]

/-- Linear-term normalization `a_1^n = 0` for every truncation order `N` and iterate `n`. -/
theorem vimTruncCoeff_one_right (N n : ℕ) : vimTruncCoeff N n 1 = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h1 : vimTruncPoly 0 n = 1 :=
      (vimTruncPoly_eq_of_eval_eq fun r ↦ by simp [vimTruncProfileIter_zero_left]).symm
    rw [vimTruncCoeff_def, h1, Polynomial.coeff_one]
    simp
  · induction n with
    | zero => exact vimTruncCoeff_zero_of_pos (by omega) N
    | succ n ih =>
      rw [vimTruncCoeff_succ_eq_sum hN n ((vimTruncPoly N n).natDegree) le_rfl 1]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [stepBasisPoly_coeff, sum_stepKernelTerm_eq_zero_of_le_two N m (by omega),
        ite_eq_right (by omega : ¬(1 = m + 2)), ite_eq_right (by omega : ¬(1 = m + 3))]
      by_cases hm1 : m = 1
      · subst hm1
        simp [ih]
      · simp [hm1]

/-- Quadratic coefficient `a_2^{n+1} = -1 / 2` for `1 ≤ N` and every `n`. -/
theorem vimTruncCoeff_two_succ {N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    vimTruncCoeff N (n + 1) 2 = -(1 / 2) := by
  let B : ℕ := (vimTruncPoly N n).natDegree + 2
  rw [vimTruncCoeff_succ_eq_sum hN n B (by omega) 2]
  have hsingle :
      (∑ m ∈ Finset.range (B + 1), vimTruncCoeff N n m * (stepBasisPoly N m).coeff 2) =
        vimTruncCoeff N n 0 * (stepBasisPoly N 0).coeff 2 := by
    refine Finset.sum_eq_single 0 (fun m _ hm0 ↦ ?_)
      (fun h0 ↦ absurd (Finset.mem_range.mpr (by omega)) h0)
    rw [stepBasisPoly_coeff, sum_stepKernelTerm_eq_zero_of_le_two N m (by omega),
      ite_eq_right (by omega : ¬(2 = m + 2)), ite_eq_right (by omega : ¬(2 = m + 3))]
    have hb0 : (if m = 0 ∧ 2 = 0 then (1 : ℝ) else if m = 1 ∧ 2 = 1 then 1 else 0) = 0 := by simp
    rw [hb0]
    ring
  rw [hsingle, vimTruncCoeff_zero_right, one_mul, stepBasisPoly_coeff,
    sum_stepKernelTerm_eq_zero_of_le_two N 0 (by omega), discreteBeta_two_right (by omega)]
  norm_num

private lemma sum_range_mul_ite_add (a g : ℕ → ℝ) {B c d : ℕ} (hc : c ≤ d) (hd : d ≤ B) :
    (∑ m ∈ Finset.range (B + 1), a m * (if d = m + c then g m else 0)) =
      a (d - c) * g (d - c) := by
  rw [Finset.sum_eq_single (d - c)]
  · rw [ite_eq_left (by omega : d = d - c + c)]
  · intro m _ hne
    rw [ite_eq_right (by omega : ¬(d = m + c)), mul_zero]
  · intro hmem
    exact absurd (Finset.mem_range.mpr (by omega)) hmem

private lemma sum_kernel_piecewise {a : ℕ → ℝ} {B d k j : ℕ} (hk : 3 ≤ k) (hB : d ≤ B) :
    (∑ m ∈ Finset.range (B + 1), a m * stepKernelTerm k j m d) =
      if j + k + 1 = d then
        (2 * a 2 + a 0) * discreteBeta (k + 1) 1
      else if j + k + 2 ≤ d then
        (a (d - j - k + 1) +
          (a (d - j - k - 1) + a (d - j - k - 2)) /
            (((d - j - k + 1 : ℕ) : ℝ) * ((d - j - k : ℕ) : ℝ))) *
          ((k.factorial : ℝ) / ∏ i ∈ Finset.Icc (d - k - j + 2) (d - j), (i : ℝ))
      else 0 := by
  by_cases hle : j + k + 1 ≤ d
  · let p : ℕ := d - j - k
    have hp1 : 1 ≤ p := by omega
    have hsplit :
        (∑ m ∈ Finset.range (B + 1), a m * stepKernelTerm k j m d) =
          (∑ m ∈ Finset.range (B + 1), a m * ((m : ℝ) * ((m : ℝ) - 1) *
              (if d = k + (m - 2) + j + 1 then discreteBeta (k + 1) (m - 2 + 1) else 0))) +
          (∑ m ∈ Finset.range (B + 1),
            a m * (if d = m + (j + k + 1) then discreteBeta (k + 1) (m + 1) else 0)) +
          (∑ m ∈ Finset.range (B + 1),
            a m * (if d = m + (j + k + 2) then discreteBeta (k + 1) (m + 2) else 0)) := by
      unfold stepKernelTerm
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [show k + m + j + 1 = m + (j + k + 1) by omega]
      · refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [show k + (m + 1) + j + 1 = m + (j + k + 2) by omega]
    have hs1 :
        (∑ m ∈ Finset.range (B + 1), a m * ((m : ℝ) * ((m : ℝ) - 1) *
            (if d = k + (m - 2) + j + 1 then discreteBeta (k + 1) (m - 2 + 1) else 0))) =
          a (p + 1) * (((p + 1 : ℕ) : ℝ) * (p : ℝ) * discreteBeta (k + 1) p) := by
      rw [Finset.sum_eq_single (p + 1)]
      · rw [ite_eq_left (by omega : d = k + (p + 1 - 2) + j + 1),
          show p + 1 - 2 + 1 = p by omega]
        push_cast; ring
      · intro m _ hm_ne
        rcases m with _ | _ | m'
        · simp
        · simp
        · rw [ite_eq_right (by omega : ¬(d = k + (m' + 2 - 2) + j + 1)), mul_zero, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_range.mpr (by omega)) hmem
    have hs2 :
        (∑ m ∈ Finset.range (B + 1),
          a m * (if d = m + (j + k + 1) then discreteBeta (k + 1) (m + 1) else 0)) =
          a (p - 1) * discreteBeta (k + 1) p := by
      rw [sum_range_mul_ite_add a (fun m ↦ discreteBeta (k + 1) (m + 1)) hle hB]
      rw [show d - (j + k + 1) = p - 1 by omega, show p - 1 + 1 = p by omega]
    rw [hsplit, hs1, hs2]
    by_cases h1 : j + k + 1 = d
    · have hs3 :
          (∑ m ∈ Finset.range (B + 1),
            a m * (if d = m + (j + k + 2) then discreteBeta (k + 1) (m + 2) else 0)) = 0 :=
        Finset.sum_eq_zero fun m _ ↦ by
          rw [ite_eq_right (by omega : ¬(d = m + (j + k + 2))), mul_zero]
      have hp_eq : p = 1 := by omega
      rw [ite_eq_left h1, hs3, hp_eq]
      norm_num; ring
    · have h2 : j + k + 2 ≤ d := by omega
      have hs3 :
          (∑ m ∈ Finset.range (B + 1),
            a m * (if d = m + (j + k + 2) then discreteBeta (k + 1) (m + 2) else 0)) =
          a (p - 2) * discreteBeta (k + 1) p := by
        rw [sum_range_mul_ite_add a (fun m ↦ discreteBeta (k + 1) (m + 2)) h2 hB]
        rw [show d - (j + k + 2) = p - 2 by omega, show p - 2 + 2 = p by omega]
      rw [ite_eq_right h1, ite_eq_left h2, hs3]
      have hbeta := mul_discreteBeta_eq_factorial_div_prod (by omega : 1 ≤ k) hp1
      rw [show p + 2 = d - k - j + 2 by omega, show p + k = d - j by omega] at hbeta
      have hpp_ne : (((p + 1 : ℕ) : ℝ) * (p : ℝ)) ≠ 0 :=
        mul_ne_zero (by positivity) (Nat.cast_ne_zero.mpr (by omega))
      calc
        a (p + 1) * (((p + 1 : ℕ) : ℝ) * (p : ℝ) * discreteBeta (k + 1) p) +
            a (p - 1) * discreteBeta (k + 1) p + a (p - 2) * discreteBeta (k + 1) p
            = (a (p + 1) + (a (p - 1) + a (p - 2)) / (((p + 1 : ℕ) : ℝ) * (p : ℝ))) *
                (((p + 1 : ℕ) : ℝ) * (p : ℝ) * discreteBeta (k + 1) p) := by
          field_simp [hpp_ne]
          ring
        _ = (a (d - j - k + 1) +
              (a (d - j - k - 1) + a (d - j - k - 2)) /
                (((d - j - k + 1 : ℕ) : ℝ) * ((d - j - k : ℕ) : ℝ))) *
              ((k.factorial : ℝ) / ∏ i ∈ Finset.Icc (d - k - j + 2) (d - j), (i : ℝ)) := by
          rw [hbeta]
  · rw [ite_eq_right (by omega : ¬(j + k + 1 = d)), ite_eq_right (by omega : ¬(j + k + 2 ≤ d))]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [stepKernelTerm_eq_zero_of_lt (by omega), mul_zero]

/-- Full piecewise recurrence for `vimTruncCoeff N (n + 1) m` for `1 ≤ N` and `3 ≤ m`, separating
the boundary index `j + k + 1 = m` (`m - j - k = 1`) from `j + k + 2 ≤ m` (`m - j - k ≥ 2`). -/
theorem vimTruncCoeff_succ_of_ge_three {N m : ℕ} (hN : 1 ≤ N) (hm : 3 ≤ m) (n : ℕ) :
    vimTruncCoeff N (n + 1) m =
      -((vimTruncCoeff N n (m - 2) + vimTruncCoeff N n (m - 3)) /
          ((m : ℝ) * ((m : ℝ) - 1))) +
        ∑ k ∈ Finset.Icc 3 N, (-1 : ℝ) ^ k *
          ∑ j ∈ Finset.range (k + 1), lagrangePolyCoeff k j *
            (if j + k + 1 = m then
              (2 * vimTruncCoeff N n 2 + vimTruncCoeff N n 0) * discreteBeta (k + 1) 1
            else if j + k + 2 ≤ m then
              (vimTruncCoeff N n (m - j - k + 1) +
                (vimTruncCoeff N n (m - j - k - 1) + vimTruncCoeff N n (m - j - k - 2)) /
                  (((m - j - k + 1 : ℕ) : ℝ) * ((m - j - k : ℕ) : ℝ))) *
                ((k.factorial : ℝ) /
                  ∏ i ∈ Finset.Icc (m - k - j + 2) (m - j), (i : ℝ))
            else 0) := by
  let B : ℕ := (vimTruncPoly N n).natDegree + m
  rw [vimTruncCoeff_succ_eq_sum hN n B (by omega) m]
  have hterm : ∀ idx ∈ Finset.range (B + 1),
      vimTruncCoeff N n idx * (stepBasisPoly N idx).coeff m =
        -(vimTruncCoeff N n idx * (if m = idx + 2 then discreteBeta 2 (idx + 1) else 0)) -
          vimTruncCoeff N n idx * (if m = idx + 3 then discreteBeta 2 (idx + 2) else 0) +
          ∑ k ∈ Finset.Icc 3 N, (-1 : ℝ) ^ k *
            ∑ j ∈ Finset.range (k + 1), lagrangePolyCoeff k j *
              (vimTruncCoeff N n idx * stepKernelTerm k j idx m) := by
    intro idx _
    rw [stepBasisPoly_coeff]
    have hd0 : ¬(m = 0) := by omega
    have hd1 : ¬(m = 1) := by omega
    simp only [hd0, hd1, and_false, ite_false]
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_left_comm ((-1 : ℝ) ^ k), Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]
  rw [sum_range_mul_ite_add (vimTruncCoeff N n) (fun idx ↦ discreteBeta 2 (idx + 1))
      (by omega) (by omega),
    sum_range_mul_ite_add (vimTruncCoeff N n) (fun idx ↦ discreteBeta 2 (idx + 2))
      (by omega) (by omega),
    show m - 2 + 1 = m - 1 by omega, show m - 3 + 2 = m - 1 by omega,
    discreteBeta_two_sub_one (by omega)]
  congr 1
  · ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum]
    exact congrArg _ (sum_kernel_piecewise hk.1 (by omega))

/-- Taylor-coefficient recurrence for `vimTruncCoeff N (n + 1) m` when `1 ≤ N` and `2N + 2 < m`. -/
theorem vimTruncCoeff_succ_of_gt {N m : ℕ} (hN : 1 ≤ N) (hm : 2 * N + 2 < m) (n : ℕ) :
    vimTruncCoeff N (n + 1) m =
      -((vimTruncCoeff N n (m - 2) + vimTruncCoeff N n (m - 3)) /
          ((m : ℝ) * ((m : ℝ) - 1))) +
        ∑ k ∈ Finset.Icc 3 N, (-1 : ℝ) ^ k *
          ∑ j ∈ Finset.range (k + 1), lagrangePolyCoeff k j *
            (vimTruncCoeff N n (m - j - k + 1) +
              (vimTruncCoeff N n (m - j - k - 1) + vimTruncCoeff N n (m - j - k - 2)) /
                (((m - j - k + 1 : ℕ) : ℝ) * ((m - j - k : ℕ) : ℝ))) *
            ((k.factorial : ℝ) /
              ∏ i ∈ Finset.Icc (m - k - j + 2) (m - j), (i : ℝ)) := by
  rw [vimTruncCoeff_succ_of_ge_three hN (by omega) n]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [ite_eq_right (by omega : ¬(j + k + 1 = m)), ite_eq_left (by omega : j + k + 2 ≤ m),
    mul_assoc]

/-! ### Initial Airy-coefficient stabilization and sharpness counterexamples -/

/-- For `1 ≤ N`, the truncated VIM iterate coefficients `vimTruncCoeff N n m` agree with the exact
Airy coefficients `airyCoeff m` for all `m ≤ 2n + 1`. -/
theorem vimTruncCoeff_eq_airyCoeff_of_le {N : ℕ} (hN : 1 ≤ N) (n : ℕ) {m : ℕ}
    (hm : m ≤ 2 * n + 1) : vimTruncCoeff N n m = airyCoeff m := by
  induction n generalizing m with
  | zero =>
    interval_cases m
    · simp [vimTruncCoeff_zero_zero, airyCoeff_zero]
    · simp [vimTruncCoeff_zero_of_pos (by omega : 0 < 1) N, airyCoeff_one]
  | succ n ih =>
    rcases lt_or_ge m 3 with hm3 | hm3
    · interval_cases m
      · simp [vimTruncCoeff_zero_right, airyCoeff_zero]
      · simp [vimTruncCoeff_one_right, airyCoeff_one]
      · rw [vimTruncCoeff_two_succ hN n, airyCoeff_two]
    · rw [vimTruncCoeff_succ_of_ge_three hN hm3 n, ih (by omega : m - 2 ≤ 2 * n + 1),
        ih (by omega : m - 3 ≤ 2 * n + 1), airyCoeff_of_ge_three hm3]
      rw [Finset.sum_eq_zero (fun k hk ↦ ?_), add_zero]
      · ring
      · rw [Finset.mem_Icc] at hk
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ ↦ ?_)
        by_cases h1 : j + k + 1 = m
        · rw [ite_eq_left h1, ih (by omega : 2 ≤ 2 * n + 1), ih (by omega : 0 ≤ 2 * n + 1),
            airyCoeff_two, airyCoeff_zero]
          ring
        · rw [ite_eq_right h1]
          by_cases h2 : j + k + 2 ≤ m
          · rw [ite_eq_left h2, ih (by omega : m - j - k + 1 ≤ 2 * n + 1),
              ih (by omega : m - j - k - 1 ≤ 2 * n + 1),
              ih (by omega : m - j - k - 2 ≤ 2 * n + 1)]
            have hairy := airyCoeff_of_ge_three (by omega : 3 ≤ m - j - k + 1)
            have hs1 : m - j - k + 1 - 3 = m - j - k - 2 := by omega
            have hs2 : m - j - k + 1 - 2 = m - j - k - 1 := by omega
            have hc2 : (((m - j - k + 1 : ℕ) : ℝ) - 1) = ((m - j - k : ℕ) : ℝ) := by
              push_cast; ring
            rw [hs1, hs2, hc2] at hairy
            rw [hairy]
            ring
          · rw [ite_eq_right h2, mul_zero]

/-- At `n = 0` and `m = 2 = 2 * 0 + 2`, the initial coefficient `a_2^0 = 0` differs from
`a_2 = -1 / 2`. -/
theorem vimTruncCoeff_zero_two_ne_airyCoeff (N : ℕ) : vimTruncCoeff N 0 2 ≠ airyCoeff 2 := by
  rw [vimTruncCoeff_zero_of_pos (by omega : 0 < 2) N, airyCoeff_two]
  norm_num

/-- At `n = 1` and `m = 4`, the first-iterate coefficient `a_4^1` vanishes for every `N`. -/
theorem vimTruncCoeff_one_four_eq_zero (N : ℕ) : vimTruncCoeff N 1 4 = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h1 : vimTruncPoly 0 1 = 1 :=
      (vimTruncPoly_eq_of_eval_eq fun r ↦ by simp [vimTruncProfileIter_zero_left]).symm
    rw [vimTruncCoeff_def, h1, Polynomial.coeff_one]
    simp
  · rw [vimTruncCoeff_succ_of_ge_three hN (by omega : 3 ≤ 4) 0]
    have h02 : vimTruncCoeff N 0 2 = 0 := vimTruncCoeff_zero_of_pos (by omega) N
    have h01 : vimTruncCoeff N 0 1 = 0 := vimTruncCoeff_zero_of_pos (by omega) N
    have h30 : lagrangePolyCoeff 3 0 = 0 := by
      have heval := lagrangeCoeff_three 0
      rw [lagrangeCoeff_eq_sum_range 3 0, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one] at heval
      linarith
    rw [Finset.sum_eq_zero (fun k hk ↦ ?_), add_zero, show 4 - 2 = 2 by rfl,
      show 4 - 3 = 1 by rfl, h02, h01]
    · norm_num
    · rw [Finset.mem_Icc] at hk
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ ↦ ?_)
      by_cases h1 : j + k + 1 = 4
      · have hj0 : j = 0 := by omega
        have hk3 : k = 3 := by omega
        subst hj0 hk3
        rw [h30, zero_mul]
      · rw [ite_eq_right h1, ite_eq_right (by omega : ¬(j + k + 2 ≤ 4)), mul_zero]

/-- At `n = 1` and `m = 4 = 2 * 1 + 2`, the first-iterate coefficient `a_4^1 = 0` differs from
`a_4 = 1 / 24` for every `N`. -/
theorem vimTruncCoeff_one_four_ne_airyCoeff (N : ℕ) : vimTruncCoeff N 1 4 ≠ airyCoeff 4 := by
  rw [vimTruncCoeff_one_four_eq_zero, airyCoeff_four]
  norm_num

/-- Sharpness witness showing that for any truncation order `1 ≤ N`, there exist `1 ≤ n` and
`m ≤ 2n + 2` for which `vimTruncCoeff N n m ≠ airyCoeff m`. -/
theorem exists_counterexample_lemma1_bound {N : ℕ} (hN : 1 ≤ N) :
    1 ≤ N ∧ ∃ n m : ℕ, 1 ≤ n ∧ m ≤ 2 * n + 2 ∧ vimTruncCoeff N n m ≠ airyCoeff m :=
  ⟨hN, 1, 4, le_rfl, by omega, vimTruncCoeff_one_four_ne_airyCoeff N⟩

end Papers.arxiv_2407_14423
