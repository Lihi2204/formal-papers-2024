module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, Danielle Kleyn, Kerry
   Porrill, "On structures of the ring of arithmetical functions: prime ideals and beyond",
   arXiv:2410.10824, https://arxiv.org/abs/2410.10824. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, Danielle Kleyn, and Kerry
Porrill, "On structures of the ring of arithmetical functions: prime ideals and beyond",
arXiv:2410.10824 (2025-05-04 staged source), https://arxiv.org/abs/2410.10824. Original paper
copyright (c) 2025 Amartya Goswami, Danielle Kleyn, and Kerry Porrill, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2410_10824/README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.DirichletRing
public import PaperLib.NumberTheory.ArithmeticFunction.JordanTotient
public import PaperLib.NumberTheory.ModularForms.RamanujanTau
public import PaperLib.RingTheory.DedekindDomain.HalfFactorial

/-!
# Classical Complex Arithmetical Functions and Invertibility Classification

This module formalizes Section 1 and Example 2.2 of Goswami, Kleyn, and Porrill,
*"On structures of the ring of arithmetical functions: prime ideals and beyond"*
(`arXiv:2410.10824`), modeled on the complex Dirichlet convolution ring `ArithmeticFunction ℂ`:

* **Dirichlet identity**: pointwise evaluation and invertibility of the Dirichlet identity
  `(1 : ArithmeticFunction ℂ)`.
* **Ten classical arithmetical functions**: Möbius $\mu$, Euler totient $\phi$, von Mangoldt
  $\Lambda$, Liouville $\lambda$, Ramanujan's $\tau$, Dedekind $\psi$, total prime divisor count
  $\Omega$, distinct prime divisor count $\zeta = \omega$, $p$-adic valuation $\nu_p$, and the
  logarithmic function $\log$, together with their defining evaluations, Euler product formulas,
  Ramanujan's $\tau$ generating-series product identity on the open unit disc, additivity or
  complete additivity properties, and invertibility versus non-invertibility in
  `ArithmeticFunction ℂ`.

## Main declarations

* `Papers.arxiv_2410_10824.one_complex_apply`, `Papers.arxiv_2410_10824.isUnit_one_complex`:
  pointwise evaluation and invertibility of the Dirichlet identity $e$.
* `Papers.arxiv_2410_10824.vonMangoldtComplex`,
  `Papers.arxiv_2410_10824.ramanujanTauComplex`,
  `Papers.arxiv_2410_10824.dedekindPsiComplex`,
  `Papers.arxiv_2410_10824.padicValComplex`, `Papers.arxiv_2410_10824.logComplex`:
  complex-valued arithmetical functions $\Lambda$, $\tau$, $\psi$, $\nu_p$, and $\log$, alongside
  coerced `(μ : ArithmeticFunction ℂ)`, `(totient : ArithmeticFunction ℂ)`,
  `(liouville : ArithmeticFunction ℂ)`, `(cardFactors : ArithmeticFunction ℂ)`, and
  `(cardDistinctFactors : ArithmeticFunction ℂ)`.
* `Papers.arxiv_2410_10824.totient_complex_eq_mul_prod_primeFactors`,
  `Papers.arxiv_2410_10824.dedekindPsiComplex_eq_mul_prod_primeFactors`,
  `Papers.arxiv_2410_10824.hasSum_ramanujanTauComplex_succ_of_norm_lt_one`,
  `Papers.arxiv_2410_10824.isGreatest_dvd_padicValNat`: defining product, series, and valuation
  identities from Section 1.
* `Papers.arxiv_2410_10824.isUnit_moebius_complex`,
  `Papers.arxiv_2410_10824.isUnit_totient_complex`,
  `Papers.arxiv_2410_10824.not_isUnit_vonMangoldtComplex`,
  `Papers.arxiv_2410_10824.isUnit_liouville_complex`,
  `Papers.arxiv_2410_10824.isUnit_ramanujanTauComplex`,
  `Papers.arxiv_2410_10824.isUnit_dedekindPsiComplex`,
  `Papers.arxiv_2410_10824.not_isUnit_cardFactors_complex`,
  `Papers.arxiv_2410_10824.not_isUnit_cardDistinctFactors_complex`,
  `Papers.arxiv_2410_10824.not_isUnit_padicValComplex`,
  `Papers.arxiv_2410_10824.not_isUnit_logComplex`: invertibility classification from Example 2.2.

## Source correspondence

* Source file: `saar.tex` (`arXiv:2410.10824`, lines 72–150):
  * Identity $e$ (lines 123–128): `one_complex_apply`, `isUnit_one_complex`.
  * Möbius $\mu$ (lines 77–82, 141): `moebius_complex_apply_one`,
    `moebius_complex_apply_of_squarefree`, `moebius_complex_apply_of_not_squarefree`,
    `isUnit_moebius_complex`.
  * Euler totient $\phi$ (lines 83–85, 141): `totient_complex_eq_mul_prod_primeFactors`,
    `isUnit_totient_complex`.
  * Mangoldt $\Lambda$ (lines 85–92, 141, 150): `vonMangoldtComplex`,
    `vonMangoldtComplex_apply_prime_pow`, `vonMangoldtComplex_apply_of_not_isPrimePow`,
    `not_isUnit_vonMangoldtComplex`, `not_isAdditive_vonMangoldtComplex`,
    `not_isCompletelyAdditive_vonMangoldtComplex`.
  * Liouville $\lambda$ (lines 93–100, 141): `liouville_complex_apply_one`,
    `liouville_complex_apply_of_ne_zero`, `isUnit_liouville_complex`.
  * Ramanujan $\tau$ (lines 101–102, 141): `ramanujanTauComplex`,
    `hasSum_ramanujanTauComplex_of_norm_lt_one`,
    `hasSum_ramanujanTauComplex_succ_of_norm_lt_one`, `isUnit_ramanujanTauComplex`.
  * Dedekind $\psi$ (lines 103–106, 141): `dedekindPsiComplex`,
    `dedekindPsiComplex_eq_mul_prod_primeFactors`, `isUnit_dedekindPsiComplex`.
  * Prime divisor counts $\Omega$ and $\zeta$ (lines 107–108, 141):
    `cardFactors_complex_eq_sum_factorization`, `isCompletelyAdditive_cardFactors_complex`,
    `not_isUnit_cardFactors_complex`, `cardDistinctFactors_complex_eq_card_primeFactors`,
    `isAdditive_cardDistinctFactors_complex`, `not_isUnit_cardDistinctFactors_complex`.
  * $p$-adic valuation $\nu_p$ and logarithm $\log$ (lines 109–110, 141): `padicValComplex`,
    `isGreatest_dvd_padicValNat`, `isCompletelyAdditive_padicValComplex`,
    `not_isUnit_padicValComplex`, `logComplex`, `isCompletelyAdditive_logComplex`,
    `isAdditive_logComplex`, `not_isUnit_logComplex`.

## Formalization Notes

* Prose remark on line 150 (`saar.tex`): states that both $\Lambda$ and $\log$ are non-invertible
  and not additive. Formalization note: $\Lambda$ is indeed a non-invertible, non-additive
  arithmetical function (`not_isUnit_vonMangoldtComplex`, `not_isAdditive_vonMangoldtComplex`),
  whereas the classical logarithmic function $\log(n)$ satisfies $\log(1) = 0$ and $\log(mn) =
  \log(m) + \log(n)$ for all positive integers $m, n$ and is therefore completely additive
  (`isCompletelyAdditive_logComplex`).
-/

public section

namespace Papers.arxiv_2410_10824

open ArithmeticFunction Finset Nat
open scoped ArithmeticFunction.Moebius ArithmeticFunction.omega ArithmeticFunction.Omega

/-- Pointwise evaluation of the Dirichlet identity `(1 : ArithmeticFunction ℂ)`: equal to `1` at
`n = 1` and `0` otherwise. -/
theorem one_complex_apply (n : ℕ) : (1 : ArithmeticFunction ℂ) n = if n = 1 then 1 else 0 :=
  ArithmeticFunction.one_apply

/-- The Dirichlet identity `(1 : ArithmeticFunction ℂ)` is a unit in `ArithmeticFunction ℂ`. -/
theorem isUnit_one_complex : IsUnit (1 : ArithmeticFunction ℂ) := isUnit_one

/-- At `n = 1`, the complex-valued Möbius function `(μ : ArithmeticFunction ℂ)` evaluates to `1`. -/
theorem moebius_complex_apply_one : (μ : ArithmeticFunction ℂ) 1 = 1 := by simp

/-- On any squarefree integer `n`, `(μ : ArithmeticFunction ℂ) n = (-1 : ℂ) ^ (ω n)`. -/
theorem moebius_complex_apply_of_squarefree {n : ℕ} (h : Squarefree n) :
    (μ : ArithmeticFunction ℂ) n = (-1 : ℂ) ^ (ω n) := by
  have hn0 : n ≠ 0 := h.ne_zero
  rw [intCoe_apply, moebius_apply_of_squarefree h,
    ← (cardDistinctFactors_eq_cardFactors_iff_squarefree hn0).mpr h]
  push_cast
  rfl

/-- On any integer `n` that is not squarefree, `(μ : ArithmeticFunction ℂ) n = 0`. -/
theorem moebius_complex_apply_of_not_squarefree {n : ℕ} (h : ¬ Squarefree n) :
    (μ : ArithmeticFunction ℂ) n = 0 := by
  simp [moebius_eq_zero_of_not_squarefree h]

/-- The complex-valued Möbius function `(μ : ArithmeticFunction ℂ)` is invertible under Dirichlet
convolution. -/
theorem isUnit_moebius_complex : IsUnit (μ : ArithmeticFunction ℂ) :=
  isUnit_iff_apply_one_ne_zero.mpr (by simp)

/-- Euler's product formula for `(totient : ArithmeticFunction ℂ)`: for every `n : ℕ`,
`φ(n) = n * ∏_{p ∣ n} (1 - 1 / p)` in `ℂ`. -/
theorem totient_complex_eq_mul_prod_primeFactors (n : ℕ) :
    (ArithmeticFunction.totient : ArithmeticFunction ℂ) n =
      (n : ℂ) * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℂ)) := by
  have hrat := congrArg (algebraMap ℚ ℂ) (Nat.totient_eq_mul_prod_factors n)
  simpa [one_div] using hrat

/-- Euler's totient function `(totient : ArithmeticFunction ℂ)` is invertible under Dirichlet
convolution. -/
theorem isUnit_totient_complex : IsUnit (ArithmeticFunction.totient : ArithmeticFunction ℂ) :=
  isUnit_iff_apply_one_ne_zero.mpr (by simp)

/-- Von Mangoldt's function `Λ` viewed as a complex-valued arithmetical function
`ArithmeticFunction ℂ`. -/
noncomputable def vonMangoldtComplex : ArithmeticFunction ℂ where
  toFun n := (ArithmeticFunction.vonMangoldt n : ℂ)
  map_zero' := by simp

/-- Definitional unfolding of `vonMangoldtComplex`. -/
theorem vonMangoldtComplex_def :
    vonMangoldtComplex =
      ⟨fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ), by simp⟩ := by rfl

/-- Pointwise evaluation of `vonMangoldtComplex` at `n : ℕ`. -/
@[simp, grind =]
theorem vonMangoldtComplex_apply (n : ℕ) :
    vonMangoldtComplex n = (ArithmeticFunction.vonMangoldt n : ℂ) := by rfl

/-- At a prime power `p ^ m` with `p` prime and `1 ≤ m`,
`vonMangoldtComplex (p ^ m) = Complex.ofReal (Real.log p)`. -/
theorem vonMangoldtComplex_apply_prime_pow {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    vonMangoldtComplex (p ^ m) = (Real.log p : ℂ) := by
  rw [vonMangoldtComplex_apply, vonMangoldt_apply_pow (by omega : m ≠ 0),
    vonMangoldt_apply_prime hp]

/-- At any `n : ℕ` that is not a prime power, `vonMangoldtComplex n = 0`. -/
theorem vonMangoldtComplex_apply_of_not_isPrimePow {n : ℕ} (hn : ¬ IsPrimePow n) :
    vonMangoldtComplex n = 0 := by
  rw [vonMangoldtComplex_apply, vonMangoldt_eq_zero_iff.mpr hn, Complex.ofReal_zero]

/-- Von Mangoldt's function `vonMangoldtComplex` is not invertible in `ArithmeticFunction ℂ`. -/
theorem not_isUnit_vonMangoldtComplex : ¬ IsUnit vonMangoldtComplex := by
  rw [isUnit_iff_apply_one_ne_zero]; simp

/-- Von Mangoldt's function `vonMangoldtComplex` is not additive on coprime positive integers. -/
theorem not_isAdditive_vonMangoldtComplex : ¬ vonMangoldtComplex.IsAdditive := by
  intro h
  have h23 := h.map_mul_of_coprime (by decide : (2 : ℕ) ≠ 0) (by decide : (3 : ℕ) ≠ 0)
    (by decide : Nat.Coprime 2 3)
  have h6 : ¬ IsPrimePow 6 := by
    rw [← cardDistinctFactors_eq_one_iff, show (6 : ℕ) = 2 * 3 by rfl,
      cardDistinctFactors_mul (by decide : Nat.Coprime 2 3),
      cardDistinctFactors_apply_prime Nat.prime_two,
      cardDistinctFactors_apply_prime Nat.prime_three]
    decide
  rw [show 2 * 3 = 6 by rfl, vonMangoldtComplex_apply_of_not_isPrimePow h6,
    vonMangoldtComplex_apply, vonMangoldtComplex_apply,
    vonMangoldt_apply_prime Nat.prime_two, vonMangoldt_apply_prime Nat.prime_three,
    ← Complex.ofReal_add] at h23
  have hpos : 0 < Real.log (2 : ℕ) + Real.log (3 : ℕ) :=
    add_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  exact hpos.ne' (Complex.ofReal_eq_zero.mp h23.symm)

/-- Von Mangoldt's function `vonMangoldtComplex` is not completely additive. -/
theorem not_isCompletelyAdditive_vonMangoldtComplex :
    ¬ vonMangoldtComplex.IsCompletelyAdditive :=
  fun h ↦ not_isAdditive_vonMangoldtComplex h.isAdditive

/-- At `n = 1`, Liouville's function `(liouville : ArithmeticFunction ℂ)` evaluates to `1`. -/
theorem liouville_complex_apply_one :
    (ArithmeticFunction.liouville : ArithmeticFunction ℂ) 1 = 1 := by simp [liouville_apply_one]

/-- For any nonzero `n : ℕ`, `(liouville : ArithmeticFunction ℂ) n = (-1 : ℂ) ^ (Ω n)`. -/
theorem liouville_complex_apply_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    (ArithmeticFunction.liouville : ArithmeticFunction ℂ) n = (-1 : ℂ) ^ (Ω n) := by
  rw [intCoe_apply, liouville_apply hn]; push_cast; rfl

/-- Liouville's function `(liouville : ArithmeticFunction ℂ)` is invertible under Dirichlet
convolution. -/
theorem isUnit_liouville_complex :
    IsUnit (ArithmeticFunction.liouville : ArithmeticFunction ℂ) :=
  isUnit_iff_apply_one_ne_zero.mpr (by simp [liouville_apply_one])

/-- Ramanujan's tau function `τ` viewed as a complex-valued arithmetical function
`ArithmeticFunction ℂ`. -/
noncomputable def ramanujanTauComplex : ArithmeticFunction ℂ where
  toFun n := (ModularForm.ramanujanTau n : ℂ)
  map_zero' := by simp

/-- Definitional unfolding of `ramanujanTauComplex`. -/
theorem ramanujanTauComplex_def :
    ramanujanTauComplex =
      ⟨fun n ↦ (ModularForm.ramanujanTau n : ℂ), by simp⟩ := by rfl

/-- Pointwise evaluation of `ramanujanTauComplex` at `n : ℕ`. -/
@[simp, grind =]
theorem ramanujanTauComplex_apply (n : ℕ) :
    ramanujanTauComplex n = (ModularForm.ramanujanTau n : ℂ) := by rfl

/-- Ramanujan's tau function `ramanujanTauComplex` is invertible under Dirichlet convolution. -/
theorem isUnit_ramanujanTauComplex : IsUnit ramanujanTauComplex :=
  isUnit_iff_apply_one_ne_zero.mpr (by simp)

/-- On the open unit disc `‖x‖ < 1`, the power series `∑_{n ≥ 0} τ(n) x^n` converges to the
infinite product `x * ∏'_{j ≥ 0} (1 - x^(j + 1))^24`. -/
theorem hasSum_ramanujanTauComplex_of_norm_lt_one {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ ↦ ramanujanTauComplex n * x ^ n)
      (x * ∏' j : ℕ, (1 - x ^ (j + 1)) ^ 24) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · have hfun : (fun n : ℕ ↦ ramanujanTauComplex n * (0 : ℂ) ^ n) = 0 := by
      ext n; rcases n with _ | n <;> simp
    rw [hfun, zero_mul]
    exact hasSum_zero
  · have him : 0 < (Function.Periodic.invQParam 1 x).im :=
      Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hx hx0
    let τ : UpperHalfPlane := ⟨Function.Periodic.invQParam 1 x, him⟩
    have hq : Function.Periodic.qParam 1 (τ : ℂ) = x :=
      Function.Periodic.qParam_right_inv one_ne_zero hx0
    have hsum := ModularForm.hasSum_ramanujanTau_qParam τ
    have hdisc : ModularForm.discriminant τ = x * ∏' j : ℕ, (1 - x ^ (j + 1)) ^ 24 := by
      rw [ModularForm.discriminant_eq_q_prod τ]
      simp [ModularForm.eta_q, hq]
    simpa only [ramanujanTauComplex_apply, smul_eq_mul, hq, hdisc] using hsum

/-- On the open unit disc `‖x‖ < 1`, Ramanujan's generating series `∑_{n ≥ 1} τ(n) x^n` (indexed
as `n + 1` for `n : ℕ`) converges to `x * ∏'_{j ≥ 0} (1 - x^(j + 1))^24`. -/
theorem hasSum_ramanujanTauComplex_succ_of_norm_lt_one {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ ↦ ramanujanTauComplex (n + 1) * x ^ (n + 1))
      (x * ∏' j : ℕ, (1 - x ^ (j + 1)) ^ 24) := by
  have h := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ ramanujanTauComplex n * x ^ n) 1).mpr
    (hasSum_ramanujanTauComplex_of_norm_lt_one hx)
  rwa [Finset.sum_range_one, ramanujanTauComplex.map_zero, zero_mul, sub_zero] at h

/-- Dedekind's psi function `ψ` viewed as a complex-valued arithmetical function
`ArithmeticFunction ℂ`. -/
def dedekindPsiComplex : ArithmeticFunction ℂ :=
  (ArithmeticFunction.dedekindPsiPow 1 : ArithmeticFunction ℂ)

/-- Definitional unfolding of `dedekindPsiComplex`. -/
theorem dedekindPsiComplex_def :
    dedekindPsiComplex = (ArithmeticFunction.dedekindPsiPow 1 : ArithmeticFunction ℂ) := by rfl

/-- Pointwise evaluation of `dedekindPsiComplex` at `n : ℕ`. -/
@[simp, grind =]
theorem dedekindPsiComplex_apply (n : ℕ) :
    dedekindPsiComplex n = (ArithmeticFunction.dedekindPsiPow 1 n : ℂ) := by rfl

/-- Product formula for Dedekind's psi function: for every nonzero `n : ℕ`,
`ψ(n) = n * ∏_{p ∣ n} (1 + 1 / p)` in `ℂ`. -/
theorem dedekindPsiComplex_eq_mul_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    dedekindPsiComplex n = (n : ℂ) * ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℂ)) := by
  rw [dedekindPsiComplex_apply,
    (isMultiplicative_dedekindPsiPow 1).multiplicative_factorization _ hn, Finsupp.prod,
    Nat.support_factorization, Nat.cast_prod]
  have hn_prod : (n : ℂ) = ∏ p ∈ n.primeFactors, (p : ℂ) ^ (n.factorization p) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    rw [Finsupp.prod, Nat.support_factorization, Nat.cast_prod]
    simp
  rw [hn_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hr : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
  rw [dedekindPsiPow_apply_prime_pow hp_prime hr, one_mul, _root_.pow_one]
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  have hr_eq : n.factorization p - 1 + 1 = n.factorization p := by omega
  push_cast
  conv_rhs => rw [← hr_eq, _root_.pow_succ]
  field_simp [hp0]

/-- Dedekind's psi function `dedekindPsiComplex` is invertible under Dirichlet convolution. -/
theorem isUnit_dedekindPsiComplex : IsUnit dedekindPsiComplex := by
  rw [isUnit_iff_apply_one_ne_zero, dedekindPsiComplex_apply]
  simp [(isMultiplicative_dedekindPsiPow 1).1]

/-- For every `n : ℕ`, `(Ω : ArithmeticFunction ℂ) n` equals the sum of prime-factorization
multiplicities `∑ p ∈ n.primeFactors, (n.factorization p : ℂ)`. -/
theorem cardFactors_complex_eq_sum_factorization (n : ℕ) :
    (Ω : ArithmeticFunction ℂ) n = ∑ p ∈ n.primeFactors, (n.factorization p : ℂ) := by
  rw [natCoe_apply, cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization,
    Nat.cast_sum]

/-- `(Ω : ArithmeticFunction ℂ)` is completely additive. -/
theorem isCompletelyAdditive_cardFactors_complex :
    (Ω : ArithmeticFunction ℂ).IsCompletelyAdditive :=
  isCompletelyAdditive_cardFactors.natCast

/-- `(Ω : ArithmeticFunction ℂ)` is not invertible under Dirichlet convolution. -/
theorem not_isUnit_cardFactors_complex : ¬ IsUnit (Ω : ArithmeticFunction ℂ) :=
  isCompletelyAdditive_cardFactors_complex.not_isUnit

/-- For every `n : ℕ`, `(ω : ArithmeticFunction ℂ) n` equals `(n.primeFactors.card : ℂ)`. -/
theorem cardDistinctFactors_complex_eq_card_primeFactors (n : ℕ) :
    (ω : ArithmeticFunction ℂ) n = (n.primeFactors.card : ℂ) := by
  rw [natCoe_apply, cardDistinctFactors_eq_card_primeFactors]

/-- `(ω : ArithmeticFunction ℂ)` is additive on coprime positive integers. -/
theorem isAdditive_cardDistinctFactors_complex : (ω : ArithmeticFunction ℂ).IsAdditive :=
  isAdditive_cardDistinctFactors.natCast

/-- `(ω : ArithmeticFunction ℂ)` is not invertible under Dirichlet convolution. -/
theorem not_isUnit_cardDistinctFactors_complex : ¬ IsUnit (ω : ArithmeticFunction ℂ) :=
  isAdditive_cardDistinctFactors_complex.not_isUnit

/-- The `p`-adic valuation `ν_p` viewed as a complex-valued arithmetical function
`ArithmeticFunction ℂ`. -/
def padicValComplex (p : ℕ) : ArithmeticFunction ℂ where
  toFun n := (padicValNat p n : ℂ)
  map_zero' := by rw [Nat.padicValNat_def, multiplicity_zero_right, Nat.cast_zero]

/-- Definitional unfolding of `padicValComplex`. -/
theorem padicValComplex_def (p : ℕ) :
    padicValComplex p = ⟨fun n ↦ (padicValNat p n : ℂ),
      by rw [Nat.padicValNat_def, multiplicity_zero_right, Nat.cast_zero]⟩ := by rfl

/-- Pointwise evaluation of `padicValComplex p` at `n : ℕ`. -/
@[simp, grind =]
theorem padicValComplex_apply (p n : ℕ) : padicValComplex p n = (padicValNat p n : ℂ) := by rfl

/-- For any prime `p` and nonzero `n : ℕ`, `padicValNat p n` is the greatest exponent `k : ℕ`
satisfying `p ^ k ∣ n`. -/
theorem isGreatest_dvd_padicValNat {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    IsGreatest {k : ℕ | p ^ k ∣ n} (padicValNat p n) := by
  have heq : padicValNat p n = n.factorization p := by
    rw [Nat.padicValNat_def, ← Nat.factorization_def n hp]
  rw [heq]
  exact ⟨Nat.ordProj_dvd n p, fun k hk ↦ (hp.pow_dvd_iff_le_factorization hn).mp hk⟩

/-- For any prime `p`, `padicValComplex p` is completely additive. -/
theorem isCompletelyAdditive_padicValComplex {p : ℕ} (hp : p.Prime) :
    (padicValComplex p).IsCompletelyAdditive := by
  refine isCompletelyAdditive_iff.mpr ⟨?_, fun {m n} hm hn ↦ ?_⟩
  · rw [padicValComplex_apply, Nat.padicValNat_def, multiplicity_one_right, Nat.cast_zero]
  · simp only [padicValComplex_apply, Nat.padicValNat_def, ← Nat.factorization_def _ hp,
      Nat.factorization_mul hm hn, Finsupp.add_apply, Nat.cast_add]

/-- For every `p : ℕ`, `padicValComplex p` is not invertible under Dirichlet convolution. -/
theorem not_isUnit_padicValComplex (p : ℕ) : ¬ IsUnit (padicValComplex p) := by
  rw [isUnit_iff_apply_one_ne_zero, padicValComplex_apply, Nat.padicValNat_def,
    multiplicity_one_right, Nat.cast_zero]
  exact not_not.mpr rfl

/-- The logarithmic arithmetical function `log` viewed in `ArithmeticFunction ℂ`. -/
noncomputable def logComplex : ArithmeticFunction ℂ where
  toFun n := (ArithmeticFunction.log n : ℂ)
  map_zero' := by simp

/-- Definitional unfolding of `logComplex`. -/
theorem logComplex_def :
    logComplex = ⟨fun n ↦ (ArithmeticFunction.log n : ℂ), by simp⟩ := by rfl

/-- Pointwise evaluation of `logComplex` at `n : ℕ`. -/
@[simp, grind =]
theorem logComplex_apply (n : ℕ) : logComplex n = (ArithmeticFunction.log n : ℂ) := by rfl

/-- `logComplex` is completely additive on positive integers. -/
theorem isCompletelyAdditive_logComplex : logComplex.IsCompletelyAdditive := by
  refine isCompletelyAdditive_iff.mpr ⟨by simp, fun hm hn ↦ ?_⟩
  simp only [logComplex_apply, isCompletelyAdditive_log.map_mul hm hn, Complex.ofReal_add]

/-- `logComplex` is additive on coprime positive integers. -/
theorem isAdditive_logComplex : logComplex.IsAdditive :=
  isCompletelyAdditive_logComplex.isAdditive

/-- `logComplex` is not invertible under Dirichlet convolution. -/
theorem not_isUnit_logComplex : ¬ IsUnit logComplex :=
  isCompletelyAdditive_logComplex.not_isUnit

end Papers.arxiv_2410_10824
