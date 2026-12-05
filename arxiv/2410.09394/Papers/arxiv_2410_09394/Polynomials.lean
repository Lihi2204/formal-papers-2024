module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Probabilistic
   degenerate derangement polynomials", arXiv:2410.09394, https://arxiv.org/abs/2410.09394.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.DegenerateStirlingSecond
public import PaperLib.Combinatorics.Enumerative.HeterogeneousStirling

import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Algebraic Polynomials and Formal Degenerate Power-Series Identities

Algebraic and formal power-series infrastructure connecting `Combinatorics.degenerateAscFactorial`,
`Combinatorics.degUnsignedStirlingFirst`, `PowerSeries.negDegLogSub`, `PowerSeries.degExp`, and
`PowerSeries.degLog` from `PaperLib.Combinatorics.Enumerative.HeterogeneousStirling` and
`DegenerateStirling`, together with the degenerate compositional logarithm series
$\log_\lambda(1 + X)$ used throughout the formalization of Kim and Kim (`arXiv:2410.09394`).

## Main declarations

- `Papers.arxiv_2410_09394.degenerateDescFactorial_neg_eq`: sign reflection
  $(-x)_{n, \lambda} = (-1)^n \langle x \rangle_{n, \lambda}$.
- `Papers.arxiv_2410_09394.sum_degUnsignedStirlingFirst_mul_degenerateAscFactorial_one`: factorial
  rising-sum identity $\sum_{l=0}^m {m \brack l}_\lambda \langle 1 \rangle_{l, \lambda} = m!$.
- `Papers.arxiv_2410_09394.degCompositionalLog`,
  `Papers.arxiv_2410_09394.C_mul_degCompositionalLog`,
  `Papers.arxiv_2410_09394.degCompositionalLog_neg_mul_X_pow`: formal generating series
  $\log_\lambda(1 + X) = -(-\log_\lambda(1 - (-X)))$ via `PowerSeries.negDegLogSub`.
- `Papers.arxiv_2410_09394.degExp_eq_exp_subst_degLog`,
  `Papers.arxiv_2410_09394.degLog_subst_degCompositionalLog`,
  `Papers.arxiv_2410_09394.degExp_subst_degCompositionalLog`: formal power-series identities
  for $e_\lambda^x(X) = \exp(x L_\lambda(X))$, $L_\lambda(\log_\lambda(1+X)) = \log(1+X)$,
  and $e_\lambda^x(\log_\lambda(1+X)) = \exp(x\log(1+X))$.

## Source correspondence

- `main.tex`:
  - Eq. `\eqref{3-1}`: `Combinatorics.degenerateAscFactorial`
  - Eq. `\eqref{41}`: `Combinatorics.degUnsignedStirlingFirst`,
    `degCompositionalLog_neg_mul_X_pow`,
    `sum_degUnsignedStirlingFirst_mul_degenerateAscFactorial_one`

## Formalization Notes

None in this prerequisite module.
-/

public section

namespace Papers.arxiv_2410_09394

open Finset
open scoped PowerSeries Nat

/-! ### Degenerate rising factorial and unsigned Stirling identities -/

section DegenerateFactorialBridges

variable {A : Type*} [CommRing A]

/-- Sign inversion identity $(-x)_{n, \lambda} = (-1)^n \langle x \rangle_{n, \lambda}$. -/
theorem degenerateDescFactorial_neg_eq (lam x : A) (n : ℕ) :
    degenerateDescFactorial lam (-x) n =
      (-1 : A) ^ n * Combinatorics.degenerateAscFactorial lam x n := by
  have h := congrArg ((-1 : A) ^ n * ·)
    (Combinatorics.degenerateAscFactorial_eq_neg_one_pow_mul_degenerateDescFactorial lam x n)
  rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul] at h
  exact h.symm

/-- Factorial sum identity
$\sum_{l=0}^{m} {m \brack l}_\lambda \langle 1 \rangle_{l, \lambda} = m!$ over any
commutative ring $A$. -/
theorem sum_degUnsignedStirlingFirst_mul_degenerateAscFactorial_one (lam : A) (m : ℕ) :
    ∑ l ∈ Finset.range (m + 1),
        Combinatorics.degUnsignedStirlingFirst lam m l *
          Combinatorics.degenerateAscFactorial lam 1 l = (m.factorial : A) := by
  rw [← Combinatorics.ascPochhammer_eval_eq_sum_degUnsignedStirlingFirst lam 1 m]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, ih, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast, Nat.factorial_succ]
    push_cast
    ring

end DegenerateFactorialBridges

/-! ### Compositional degenerate logarithm and formal exponential relations -/

section DegExpAndCompositionalLog

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The formal degenerate inverse-exponential series
$\log_\lambda(1 + X) = \frac{(1 + X)^\lambda - 1}{\lambda} \in R\llbracket X \rrbracket$,
defined in terms of `PowerSeries.negDegLogSub` via $\log_\lambda(1 + X) = -G_\lambda(-X)$,
well-defined for every $\lambda \in R$ including $\lambda = 0$. -/
noncomputable def degCompositionalLog (lam : R) : R⟦X⟧ :=
  -PowerSeries.rescale (-1 : R) (PowerSeries.negDegLogSub lam)

/-- Definitional formula for `degCompositionalLog`. -/
theorem degCompositionalLog_def (lam : R) :
    degCompositionalLog lam = -PowerSeries.rescale (-1 : R) (PowerSeries.negDegLogSub lam) := (rfl)

@[simp]
theorem coeff_degCompositionalLog_zero (lam : R) :
    PowerSeries.coeff 0 (degCompositionalLog lam) = 0 := by
  rw [degCompositionalLog_def, map_neg, PowerSeries.coeff_rescale,
    PowerSeries.coeff_negDegLogSub_zero]
  simp

@[simp]
theorem coeff_degCompositionalLog_succ (lam : R) (m : ℕ) :
    PowerSeries.coeff (m + 1) (degCompositionalLog lam) =
      (-1 : R) ^ m * algebraMap ℚ R ((m + 1).factorial : ℚ)⁻¹ *
        Combinatorics.degenerateAscFactorial 1 (1 - lam) m := by
  rw [degCompositionalLog_def, map_neg, PowerSeries.coeff_rescale,
    PowerSeries.coeff_negDegLogSub_succ, pow_succ', neg_one_mul]
  ring

@[simp]
theorem constantCoeff_degCompositionalLog (lam : R) :
    PowerSeries.constantCoeff (degCompositionalLog lam) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_degCompositionalLog_zero]

@[simp]
theorem map_degCompositionalLog {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (lam : R) :
    PowerSeries.map f (degCompositionalLog lam) = degCompositionalLog (f lam) := by
  ext (_ | m)
  · simp
  · simp only [PowerSeries.coeff_map, coeff_degCompositionalLog_succ, map_mul, map_pow, map_neg,
      map_one, RingHom.map_rat_algebraMap, RingHom.map_degenerateAscFactorial, map_sub]

omit [Algebra ℚ R] in
private lemma lam_mul_sign_degAsc_one (lam : R) (m : ℕ) :
    lam * ((-1 : R) ^ m * Combinatorics.degenerateAscFactorial 1 (1 - lam) m) =
      ∑ k ∈ Finset.Icc 1 (m + 1), (Nat.signedStirlingFirst (m + 1) k : R) * lam ^ k := by
  have h1 : (-1 : R) ^ m * Combinatorics.degenerateAscFactorial 1 (1 - lam) m =
      degenerateDescFactorial 1 (lam - 1) m := by
    have h := Combinatorics.degenerateAscFactorial_eq_neg_one_pow_mul_degenerateDescFactorial
      (1 : R) (1 - lam) m
    rw [neg_sub] at h
    have hm := congrArg ((-1 : R) ^ m * ·) h
    rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul] at hm
    exact hm
  have h2 : lam * degenerateDescFactorial 1 (lam - 1) m =
      (descPochhammer R (m + 1)).eval lam := by
    rw [← degenerateDescFactorial_one_left lam (m + 1), degenerateDescFactorial_def,
      degenerateDescFactorial_def, Finset.prod_range_succ']
    simp only [Nat.cast_zero, sub_zero, mul_one]
    rw [mul_comm _ lam]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    push_cast
    ring
  rw [h1, h2, descPochhammer_eq_sum_C_signedStirlingFirst, Polynomial.eval_finsetSum]
  simp_rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  have hsub : Finset.Icc 1 (m + 1) ⊆ Finset.range (m + 2) := fun k hk ↦
    Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega)
  rw [← Finset.sum_subset hsub]
  intro k hk hnot
  have hk0 : k = 0 := by
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc] at hnot
    omega
  subst hk0
  simp

/-- Functional equation
$\lambda\, \log_\lambda(1 + X) = \exp(\lambda \log(1 + X)) - 1$ in $R\llbracket X \rrbracket$. -/
theorem C_mul_degCompositionalLog (lam : R) :
    PowerSeries.C lam * degCompositionalLog lam =
      (PowerSeries.exp R).subst (PowerSeries.C lam * PowerSeries.log R) - 1 := by
  ext j
  rw [PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_one]
  cases j with
  | zero =>
    have h0 : MvPowerSeries.constantCoeff (PowerSeries.C lam * PowerSeries.log R) = 0 := by
      rw [← PowerSeries.constantCoeff_eq, map_mul, PowerSeries.constantCoeff_log, mul_zero]
    simp only [coeff_degCompositionalLog_zero, mul_zero, ↓reduceIte,
      PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_eq,
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero h0]
    rw [← PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_exp]
    simp
  | succ j =>
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero j), sub_zero]
    have hsub : PowerSeries.HasSubst (PowerSeries.C lam * PowerSeries.log R) :=
      PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [PowerSeries.constantCoeff_log])
    rw [PowerSeries.coeff_subst' hsub]
    have hfin : (fun m : ℕ ↦ PowerSeries.coeff m (PowerSeries.exp R) •
        PowerSeries.coeff (j + 1) ((PowerSeries.C lam * PowerSeries.log R) ^ m)).support ⊆
        (Finset.Icc 1 (j + 1) : Set ℕ) := by
      intro m hm
      rw [Function.mem_support] at hm
      rw [Finset.mem_coe, Finset.mem_Icc]
      by_contra hnot
      apply hm
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · have hgt : j + 1 < m := by omega
        rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul,
          PowerSeries.log_pow_eq_factorial_smul_stirlingFirstPow,
          PowerSeries.coeff_smul, PowerSeries.coeff_stirlingFirstPow,
          Nat.signedStirlingFirst_eq_zero_of_lt hgt]
        simp
    rw [finsum_eq_sum_of_support_subset _ hfin, coeff_degCompositionalLog_succ,
      show lam * ((-1 : R) ^ j * algebraMap ℚ R ((j + 1).factorial : ℚ)⁻¹ *
        Combinatorics.degenerateAscFactorial 1 (1 - lam) j) =
        algebraMap ℚ R ((j + 1).factorial : ℚ)⁻¹ *
          (lam * ((-1 : R) ^ j * Combinatorics.degenerateAscFactorial 1 (1 - lam) j)) by ring,
      lam_mul_sign_degAsc_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [smul_eq_mul, PowerSeries.coeff_exp, mul_pow, ← map_pow, PowerSeries.coeff_C_mul,
      PowerSeries.log_pow_eq_factorial_smul_stirlingFirstPow, PowerSeries.coeff_smul,
      PowerSeries.coeff_stirlingFirstPow, smul_eq_mul]
    have hm_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hinv_m : algebraMap ℚ R (1 / (m.factorial : ℚ)) * (m.factorial : R) = 1 := by
      rw [← map_natCast (algebraMap ℚ R), ← map_mul, one_div_mul_cancel hm_ne, map_one]
    have hrat_eq : algebraMap ℚ R ((Nat.signedStirlingFirst (j + 1) m : ℚ) / (j + 1).factorial) =
        algebraMap ℚ R ((j + 1).factorial : ℚ)⁻¹ * (Nat.signedStirlingFirst (j + 1) m : R) := by
      rw [← map_intCast (algebraMap ℚ R), ← map_mul]
      congr 1
      ring
    rw [hrat_eq]
    calc algebraMap ℚ R ((j + 1).factorial : ℚ)⁻¹ *
          ((Nat.signedStirlingFirst (j + 1) m : R) * lam ^ m)
        = (algebraMap ℚ R (1 / (m.factorial : ℚ)) * (m.factorial : R)) *
            (lam ^ m * algebraMap ℚ R ((j + 1).factorial : ℚ)⁻¹ *
              (Nat.signedStirlingFirst (j + 1) m : R)) := by rw [hinv_m, one_mul]; ring
      _ = algebraMap ℚ R (1 / (m.factorial : ℚ)) *
            (lam ^ m * ((m.factorial : R) *
              (algebraMap ℚ R ((j + 1).factorial : ℚ)⁻¹ *
                (Nat.signedStirlingFirst (j + 1) m : R)))) := by ring

/-- Substitution identity $\log_\lambda(1 - xX) = -G_\lambda(xX)$ connecting
`degCompositionalLog` to `PowerSeries.negDegLogSub`. -/
theorem degCompositionalLog_subst_neg_mul_X (lam x : R) :
    (degCompositionalLog lam).subst (-(PowerSeries.C x * PowerSeries.X)) =
      -PowerSeries.rescale x (PowerSeries.negDegLogSub lam) := by
  have hsub1 : PowerSeries.HasSubst ((-1 : R) • (PowerSeries.X : R⟦X⟧)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by
      rw [PowerSeries.constantCoeff_smul, PowerSeries.constantCoeff_X, smul_zero])
  have hsub2 : PowerSeries.HasSubst (-(PowerSeries.C x * PowerSeries.X)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hnegX : ((-1 : R) • (PowerSeries.X : R⟦X⟧)).subst (-(PowerSeries.C x * PowerSeries.X)) =
      x • PowerSeries.X := by
    rw [PowerSeries.subst_smul hsub2, PowerSeries.subst_X hsub2, PowerSeries.smul_eq_C_mul,
      PowerSeries.smul_eq_C_mul, map_neg, map_one, neg_one_mul, neg_neg]
  have hneg := map_neg (PowerSeries.substAlgHom hsub2)
    (PowerSeries.rescale (-1 : R) (PowerSeries.negDegLogSub lam))
  rw [PowerSeries.coe_substAlgHom hsub2] at hneg
  rw [degCompositionalLog_def, hneg, PowerSeries.rescale_eq_subst,
    PowerSeries.subst_comp_subst_apply hsub1 hsub2, hnegX, ← PowerSeries.rescale_eq_subst]

/-- Formal power-series identity
$\frac{(-1)^l}{l!} (\log_\lambda(1 - xX))^l =
\sum_{j=0}^{\infty} {j \brack l}_\lambda x^j \frac{X^j}{j!}$ over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem degCompositionalLog_neg_mul_X_pow (lam x : R) (l : ℕ) :
    algebraMap ℚ R ((-1 : ℚ) ^ l / (l.factorial : ℚ)) •
        ((degCompositionalLog lam).subst (-(PowerSeries.C x * PowerSeries.X))) ^ l =
      PowerSeries.mk fun j ↦ algebraMap ℚ R (1 / (j.factorial : ℚ)) *
        Combinatorics.degUnsignedStirlingFirst lam j l * x ^ j := by
  rw [degCompositionalLog_subst_neg_mul_X,
    neg_pow (PowerSeries.rescale x (PowerSeries.negDegLogSub lam)) l,
    show ((-1 : R⟦X⟧) ^ l) = (-1 : R) ^ l • (1 : R⟦X⟧) by rw [Algebra.smul_def]; simp,
    smul_mul_assoc, one_mul, smul_smul]
  have hcoef : algebraMap ℚ R ((-1 : ℚ) ^ l / (l.factorial : ℚ)) * (-1 : R) ^ l =
      algebraMap ℚ R (l.factorial : ℚ)⁻¹ := by
    rw [div_eq_mul_inv, map_mul, map_pow, map_neg, map_one, mul_right_comm, ← mul_pow]
    simp
  rw [hcoef, ← (PowerSeries.rescale x).map_pow]
  ext j
  rw [PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_mk,
    mul_left_comm, ← smul_eq_mul (algebraMap ℚ R (l.factorial : ℚ)⁻¹), ← PowerSeries.coeff_smul,
    mul_comm (x ^ j)]
  have hj := PowerSeries.factorial_mul_coeff_negDegLogSub_pow lam j l
  have hfac : (j.factorial : R) * algebraMap ℚ R (1 / (j.factorial : ℚ)) = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)), map_one]
  calc PowerSeries.coeff j
        (algebraMap ℚ R (l.factorial : ℚ)⁻¹ • PowerSeries.negDegLogSub lam ^ l) * x ^ j
      = (algebraMap ℚ R (1 / (j.factorial : ℚ)) * ((j.factorial : R) *
          PowerSeries.coeff j
            (algebraMap ℚ R (l.factorial : ℚ)⁻¹ • PowerSeries.negDegLogSub lam ^ l))) *
          x ^ j := by rw [← mul_assoc, mul_comm _ (j.factorial : R), hfac, one_mul]
    _ = algebraMap ℚ R (1 / (j.factorial : ℚ)) *
          Combinatorics.degUnsignedStirlingFirst lam j l * x ^ j := by
        rw [hj]

private lemma one_add_C_mul_X_mul_derivative_degLog (lam : R) :
    (1 + PowerSeries.C lam * PowerSeries.X) *
        PowerSeries.derivative (PowerSeries.degLog lam) = 1 := by
  have hderiv : PowerSeries.derivative (PowerSeries.degLog lam) =
      PowerSeries.mk fun k ↦ (-lam) ^ k := by
    ext k
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_degLog_succ, PowerSeries.coeff_mk]
    have hk : ((k : R) + 1) = algebraMap ℚ R ((k : ℚ) + 1) := by push_cast; rfl
    rw [hk]
    calc (-lam) ^ k * algebraMap ℚ R (1 / (↑k + 1)) * algebraMap ℚ R (↑k + 1)
        = (-lam) ^ k * algebraMap ℚ R (1 / ((k : ℚ) + 1) * ((k : ℚ) + 1)) := by
            rw [map_mul]; ring
      _ = (-lam) ^ k := by
            rw [one_div_mul_cancel (by positivity : ((k : ℚ) + 1) ≠ 0), map_one, mul_one]
  rw [hderiv]
  ext n
  cases n with
  | zero => simp [add_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    simp [add_mul, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, pow_succ']

private lemma one_add_C_mul_X_mul_derivative_degExp (lam x : R) :
    (1 + PowerSeries.C lam * PowerSeries.X) *
        PowerSeries.derivative (PowerSeries.degExp lam x) =
      PowerSeries.C x * PowerSeries.degExp lam x := by
  ext n
  rw [add_mul, one_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  have hfac (m : ℕ) : ((m : R) + 1) * algebraMap ℚ R ((m + 1).factorial : ℚ)⁻¹ =
      algebraMap ℚ R (m.factorial : ℚ)⁻¹ := by
    have hm1 : ((m : R) + 1) = algebraMap ℚ R ((m + 1 : ℕ) : ℚ) := by push_cast; rfl
    rw [hm1, ← map_mul, Nat.factorial_succ m]
    congr 1
    have hne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    push_cast; field_simp
  cases n with
  | zero =>
    simp [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_degExp]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative]
    simp only [PowerSeries.coeff_degExp, Algebra.smul_def]
    rw [degenerateDescFactorial_succ lam x (n + 1)]
    have h1 := hfac (n + 1)
    push_cast at h1 ⊢
    linear_combination degenerateDescFactorial lam x (n + 1) * (x - (n + 1 : R) * lam) * h1

private lemma eq_zero_of_one_add_C_mul_X_mul_deriv_eq {lam x : R} {d : R⟦X⟧}
    (hd : (1 + PowerSeries.C lam * PowerSeries.X) * PowerSeries.derivative d =
      PowerSeries.C x * d)
    (hc : PowerSeries.constantCoeff d = 0) :
    d = 0 := by
  have : HasUniqueDiv R := .of_module_rat R
  ext n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hc
    | succ n =>
      have hcoeff := congrArg (PowerSeries.coeff n) hd
      rw [add_mul, one_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
        at hcoeff
      have hdn : PowerSeries.coeff n d = 0 := ih n (Nat.lt_succ_self n)
      have hdx : PowerSeries.coeff n (PowerSeries.X * PowerSeries.derivative d) = 0 := by
        cases n with
        | zero => simp
        | succ m =>
          rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
          simp [ih (m + 1) (by omega)]
      rw [hdn, hdx, mul_zero, mul_zero, add_zero, PowerSeries.coeff_derivative] at hcoeff
      apply nsmul_right_injective (Nat.succ_ne_zero n)
      simpa [nsmul_eq_mul, mul_comm] using hcoeff

/-- Formal exponential relation
$e_\lambda^x(X) = \exp(x \cdot L_\lambda(X))$ in $R\llbracket X \rrbracket$. -/
theorem degExp_eq_exp_subst_degLog (lam x : R) :
    PowerSeries.degExp lam x =
      (PowerSeries.exp R).subst (PowerSeries.C x * PowerSeries.degLog lam) := by
  let f : R⟦X⟧ := PowerSeries.degExp lam x
  let g : R⟦X⟧ := (PowerSeries.exp R).subst (PowerSeries.C x * PowerSeries.degLog lam)
  have hsub : PowerSeries.HasSubst (PowerSeries.C x * PowerSeries.degLog lam) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hg_deriv : (1 + PowerSeries.C lam * PowerSeries.X) * PowerSeries.derivative g =
      PowerSeries.C x * g := by
    have hd : PowerSeries.derivative (PowerSeries.C x * PowerSeries.degLog lam) =
        PowerSeries.C x * PowerSeries.derivative (PowerSeries.degLog lam) := by
      rw [Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul]
    rw [show g = (PowerSeries.exp R).subst (PowerSeries.C x * PowerSeries.degLog lam) from rfl,
      PowerSeries.derivative_subst hsub, PowerSeries.derivative_exp, hd]
    calc (1 + PowerSeries.C lam * PowerSeries.X) *
          (g * (PowerSeries.C x * PowerSeries.derivative (PowerSeries.degLog lam)))
        = (PowerSeries.C x * g) *
            ((1 + PowerSeries.C lam * PowerSeries.X) *
              PowerSeries.derivative (PowerSeries.degLog lam)) := by ring
      _ = PowerSeries.C x * g := by rw [one_add_C_mul_X_mul_derivative_degLog, mul_one]
  have hf_deriv := one_add_C_mul_X_mul_derivative_degExp lam x
  have hdiff : (1 + PowerSeries.C lam * PowerSeries.X) * PowerSeries.derivative (f - g) =
      PowerSeries.C x * (f - g) := by
    rw [map_sub, mul_sub, hf_deriv, hg_deriv, mul_sub]
  have hc : PowerSeries.constantCoeff (f - g) = 0 := by
    have hg0 : PowerSeries.constantCoeff g = 1 := by
      have h0 : MvPowerSeries.constantCoeff (PowerSeries.C x * PowerSeries.degLog lam) = 0 := by
        rw [← PowerSeries.constantCoeff_eq, map_mul, PowerSeries.constantCoeff_degLog, mul_zero]
      dsimp [g]
      rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero h0,
        PowerSeries.constantCoeff_exp, map_one]
    simp [f, hg0]
  exact sub_eq_zero.mp (eq_zero_of_one_add_C_mul_X_mul_deriv_eq hdiff hc)

private lemma degLog_subst_degCompositionalLog_polyX :
    (PowerSeries.degLog (Polynomial.X : Polynomial ℚ)).subst
        (degCompositionalLog (Polynomial.X : Polynomial ℚ)) =
      PowerSeries.log (Polynomial ℚ) := by
  let T : Polynomial ℚ := Polynomial.X
  have hT : T ≠ 0 := Polynomial.X_ne_zero
  have hsub1 : PowerSeries.HasSubst (degCompositionalLog T) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hsub2 : PowerSeries.HasSubst (PowerSeries.C T * PowerSeries.log (Polynomial ℚ)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [PowerSeries.constantCoeff_log])
  have hmul : PowerSeries.C T * (PowerSeries.degLog T).subst (degCompositionalLog T) =
      PowerSeries.C T * PowerSeries.log (Polynomial ℚ) := by
    conv_lhs =>
      rw [PowerSeries.C_apply, ← PowerSeries.subst_C (a := degCompositionalLog T) T]
    rw [← PowerSeries.subst_mul hsub1, PowerSeries.C_mul_degLog,
      PowerSeries.rescale_eq_subst, PowerSeries.smul_eq_C_mul,
      PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.X'.mul_right) hsub1,
      PowerSeries.subst_mul hsub1, PowerSeries.subst_C, ← PowerSeries.C_apply,
      PowerSeries.subst_X hsub1, C_mul_degCompositionalLog,
      show (PowerSeries.exp (Polynomial ℚ)).subst
            (PowerSeries.C T * PowerSeries.log (Polynomial ℚ)) - 1 =
          (PowerSeries.exp (Polynomial ℚ) - 1).subst
            (PowerSeries.C T * PowerSeries.log (Polynomial ℚ)) by
        rw [PowerSeries.subst_sub hsub2, ← PowerSeries.coe_substAlgHom hsub2, map_one,
          PowerSeries.coe_substAlgHom hsub2],
      ← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.exp_sub_one hsub2,
      PowerSeries.subst_log_exp_sub_one, PowerSeries.subst_X hsub2]
  refine PowerSeries.ext fun n ↦ ?_
  have hc := congrArg (PowerSeries.coeff n) hmul
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hc
  exact mul_left_cancel₀ hT hc

/-- Compositional inverse identity
$L_\lambda(\log_\lambda(1 + X)) = \log(1 + X)$ in $R\llbracket X \rrbracket$. -/
theorem degLog_subst_degCompositionalLog (lam : R) :
    (PowerSeries.degLog lam).subst (degCompositionalLog lam) = PowerSeries.log R := by
  let f : Polynomial ℚ →+* R := Polynomial.eval₂RingHom (algebraMap ℚ R) lam
  have hsub : PowerSeries.HasSubst (degCompositionalLog (Polynomial.X : Polynomial ℚ)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hmap := congrArg (PowerSeries.map f) degLog_subst_degCompositionalLog_polyX
  have hms : PowerSeries.map f ((PowerSeries.degLog (Polynomial.X : Polynomial ℚ)).subst
        (degCompositionalLog (Polynomial.X : Polynomial ℚ))) =
      (PowerSeries.map f (PowerSeries.degLog (Polynomial.X : Polynomial ℚ))).subst
        (PowerSeries.map f (degCompositionalLog (Polynomial.X : Polynomial ℚ))) :=
    PowerSeries.map_subst hsub (PowerSeries.degLog Polynomial.X)
  rw [hms, PowerSeries.map_degLog, map_degCompositionalLog, PowerSeries.map_log] at hmap
  simpa [f] using hmap

/-- Formal compositional inverse identity
$e_\lambda^x(\log_\lambda(1 + X)) = \exp(x \log(1 + X))$ in $R\llbracket X \rrbracket$. -/
theorem degExp_subst_degCompositionalLog (lam x : R) :
    (PowerSeries.degExp lam x).subst (degCompositionalLog lam) =
      (PowerSeries.exp R).subst (PowerSeries.C x * PowerSeries.log R) := by
  have hsub1 : PowerSeries.HasSubst (PowerSeries.C x * PowerSeries.degLog lam) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hsub2 : PowerSeries.HasSubst (degCompositionalLog lam) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  rw [degExp_eq_exp_subst_degLog, PowerSeries.subst_comp_subst_apply hsub1 hsub2,
    PowerSeries.subst_mul hsub2, PowerSeries.subst_C, ← PowerSeries.C_apply,
    degLog_subst_degCompositionalLog]

end DegExpAndCompositionalLog

end Papers.arxiv_2410_09394
