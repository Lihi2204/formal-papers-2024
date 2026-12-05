module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soniya Takshak, Giorgos Kapetanakis,
   Rajendra Kumar Sharma, "$\mathbb{F}_q$-primitive points on varieties over finite fields",
   arXiv:2410.03836 (v1), https://arxiv.org/abs/2410.03836. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03836.MainTheorems

import Mathlib.Tactic.NormNum.Prime

/-!
# Counterexamples to Unqualified Statements in Section 3 (`arXiv:2410.03836v1`)

This module formalizes explicit counterexamples on genuine finite fields ($\mathbb{F}_{269}$,
$\mathbb{F}_{2309}$, and $\mathbb{F}_2$) satisfying every standing and local hypothesis of
Theorem 3.2 (`\label{sufficient_condition}`, `main.tex`, Section 3,
lines 187–192) and Theorem 3.5 (`\label{improved}`, lines 238–244) as stated in
`arXiv:2410.03836v1`, yet failing their conclusion $q \in \mathfrak{B}_f$.

## Main declarations

- `Papers.«arxiv-2410.03836».counterexample269_mem_DeltaSet`
- `Papers.«arxiv-2410.03836».counterexample269_ineq`
- `Papers.«arxiv-2410.03836».counterexample269_not_mem_mathfrakB`
- `Papers.«arxiv-2410.03836».counterexample2309_mem_DeltaSet`
- `Papers.«arxiv-2410.03836».counterexample2309_ineq`
- `Papers.«arxiv-2410.03836».counterexample2309_not_mem_mathfrakB`
- `Papers.«arxiv-2410.03836».counterexample2_mem_DeltaSet`
- `Papers.«arxiv-2410.03836».counterexample2_noPrimMonomialPowerFactor`
- `Papers.«arxiv-2410.03836».counterexample2_ineq`
- `Papers.«arxiv-2410.03836».counterexample2_not_mem_mathfrakB`
- `Papers.«arxiv-2410.03836».improved_sieve_without_monomial_hyp_false`
- `Papers.«arxiv-2410.03836».corollary_3_3_without_monomial_hyp_false`

## Source correspondence

`main.tex` (`arXiv:2410.03836v1`, Section 3, lines 187–244):
- Counterexamples to unqualified Theorem 3.2 (`\label{sufficient_condition}`) and proof step
  lines 213–216 when $f(\alpha, y) = \omega y^t g(y)^s$ ($s \mid q - 1$, $s > 1$,
  $t \not\equiv 0 \pmod s$), and to $q = 2$ ($f(x, y) = x + y$ over $\mathbb{F}_2$): see
  `Papers/arxiv-2410.03836/README.md` (`## Formalization Notes`).
-/

@[expose] public section

open Polynomial Finset ArithmeticFunction
open scoped BigOperators

namespace Papers.arxiv_2410_03836

section ErrataCounterexamples

private lemma evalLastMvPoly_X0 {F : Type*} [Field F] (α : F) :
    evalLastMvPoly ![α] (MvPolynomial.X (0 : Fin 2)) = Polynomial.C α := by
  rw [evalLastMvPoly_def, MvPolynomial.eval₂_X]
  change Fin.lastCases Polynomial.X (fun i : Fin 1 ↦ Polynomial.C (![α] i))
    ((0 : Fin 1).castSucc) = Polynomial.C α
  rw [Fin.lastCases_castSucc]
  simp

private lemma evalLastMvPoly_X1 {F : Type*} [Field F] (α : F) :
    evalLastMvPoly ![α] (MvPolynomial.X (1 : Fin 2)) = Polynomial.X := by
  rw [evalLastMvPoly_def, MvPolynomial.eval₂_X]
  change Fin.lastCases Polynomial.X (fun i : Fin 1 ↦ Polynomial.C (![α] i))
    (Fin.last 1) = Polynomial.X
  rw [Fin.lastCases_last]

private lemma evalLastMvPoly_C {F : Type*} [Field F] (α c : F) :
    evalLastMvPoly ![α] (MvPolynomial.C c) = Polynomial.C c := by
  rw [evalLastMvPoly_def, MvPolynomial.eval₂_C]

private lemma evalLastMvPoly_one {F : Type*} [Field F] (α : F) :
    evalLastMvPoly ![α] (1 : MvPolynomial (Fin 2) F) = 1 := by
  rw [evalLastMvPoly_def, MvPolynomial.eval₂_one]

private lemma isPrimitive_half_pow_eq_neg_one {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (hm : 0 < m) (hcard : Fintype.card F - 1 = 2 * m)
    {α : F} (hα : IsPrimitive α) :
    α ^ m = -1 := by
  have h2m : (α ^ m) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, ← hcard]
    exact hα.pow_eq_one
  have hne1 : α ^ m ≠ 1 := by
    intro h1
    have hdvd := hα.dvd_of_pow_eq_one m h1
    have hle := Nat.le_of_dvd hm hdvd
    omega
  exact (sq_eq_one_iff.mp h2m).resolve_left hne1

/-! ### 1. Counterexample over $\mathbb{F}_{269}$: $r = 1$, $d = 1$, $f(x, y) = 2 / y$ -/

/-- Primality witness for $269$. -/
scoped instance instFactPrime269 : Fact (Nat.Prime 269) := ⟨by norm_num⟩

/-- Numerator $f_1(x, y) = 2 \in \mathbb{F}_{269}[x, y]$. -/
noncomputable def counterexample269Num : MvPolynomial (Fin 2) (ZMod 269) :=
  MvPolynomial.C 2

/-- Denominator $f_2(x, y) = y \in \mathbb{F}_{269}[x, y]$. -/
noncomputable def counterexample269Denom : MvPolynomial (Fin 2) (ZMod 269) :=
  MvPolynomial.X 1

/-- Rational function $f(x, y) = 2 / y \in \mathbb{F}_{269}(x, y)$. -/
noncomputable def counterexample269RatFunc :
    FractionRing (MvPolynomial (Fin 2) (ZMod 269)) :=
  algebraMap (MvPolynomial (Fin 2) (ZMod 269)) _ counterexample269Num /
    algebraMap (MvPolynomial (Fin 2) (ZMod 269)) _ counterexample269Denom

/-- $f(x, y) = 2 / y$ belongs to $\Delta_{269}(1)$. -/
theorem counterexample269_mem_DeltaSet :
    counterexample269RatFunc ∈ DeltaSet (ZMod 269) 1 := by
  have h2_ne0 : (2 : ZMod 269) ≠ 0 := by decide
  refine ⟨counterexample269Num, counterexample269Denom, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · exact MvPolynomial.X_ne_zero 1
  · intro p hp hdiv
    have hunit : IsUnit (counterexample269Num : MvPolynomial (Fin 2) (ZMod 269)) :=
      (MvPolynomial.C : ZMod 269 →+* MvPolynomial (Fin 2) (ZMod 269)).isUnit_map
        (Ne.isUnit h2_ne0)
    exact hp.not_isUnit (isUnit_of_dvd_unit hdiv.1 hunit)
  · rw [counterexample269Num, counterexample269Denom,
      MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  · intro α _
    rw [counterexample269Denom, evalFirstBivar_def, evalLastMvPoly_X1]
    exact Polynomial.X_ne_zero
  · intro hprim_exc
    obtain ⟨α, hα⟩ := exists_primitive_in_field (F := ZMod 269)
    have hQ0 : evalLastMvPoly ![α] counterexample269Denom ≠ 0 := by
      rw [counterexample269Denom, evalLastMvPoly_X1]
      exact Polynomial.X_ne_zero
    have hexc := hprim_exc ![α] (fun i ↦ by fin_cases i; exact hα)
      counterexample269Num counterexample269Denom rfl hQ0
    have hP_eval : evalLastMvPoly ![α] counterexample269Num = Polynomial.C 2 :=
      evalLastMvPoly_C α 2
    have hQ_eval : evalLastMvPoly ![α] counterexample269Denom = Polynomial.X :=
      evalLastMvPoly_X1 α
    rw [hP_eval, hQ_eval, RatFunc.algebraMap_C, RatFunc.algebraMap_X] at hexc
    exact not_isExceptionalRatFunc_C_div_X (Units.mk0 (2 : ZMod 269) h2_ne0) hexc

/-- For $q = 269$, $r = 1$, $d = 1$, the numerical hypothesis
$r d W(q - 1) W((q - 1)/r) = 16 < \sqrt{269}$ holds. -/
theorem counterexample269_ineq :
    (1 : ℝ) * (1 : ℝ) *
      (squarefreeDivisorCount (Fintype.card (ZMod 269) - 1) : ℝ) *
      (squarefreeDivisorCount ((Fintype.card (ZMod 269) - 1) / 1) : ℝ) <
      Real.sqrt (Fintype.card (ZMod 269) : ℝ) := by
  have hcard : Fintype.card (ZMod 269) = 269 := ZMod.card 269
  have hW : squarefreeDivisorCount 268 = 4 := by
    rw [show (268 : ℕ) = 2 ^ 2 * 67 ^ 1 by norm_num,
      squarefreeDivisorCount_mul_of_coprime (by decide),
      squarefreeDivisorCount_primePow (by decide) (by decide),
      squarefreeDivisorCount_primePow (by decide) (by decide)]
  rw [hcard]
  norm_num [hW]
  exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _)
    (by rw [Real.sq_sqrt (by norm_num)]; norm_num)

/-- Yet $269 \notin \mathfrak{B}_{2/y}$ for $r = 1$: no $\mathbb{F}_{269}$-primitive point exists
on $z = 2 / y$, refuting the unguarded sufficient condition without `NoPrimMonomialPowerFactor`. -/
theorem counterexample269_not_mem_mathfrakB :
    Fintype.card (ZMod 269) ∉ mathfrakB 1 counterexample269RatFunc := by
  rintro ⟨_, f₁, f₂, ⟨α, β, γ⟩, hf₂, hf_eq, hpt⟩
  obtain ⟨_, hβ, hγ, hdenom_pt, hγ_pow⟩ := hpt
  dsimp only at hβ hγ hdenom_pt hγ_pow
  have hcross_alg :
      algebraMap (MvPolynomial (Fin 2) (ZMod 269))
        (FractionRing (MvPolynomial (Fin 2) (ZMod 269)))
        (counterexample269Num * f₂) =
      algebraMap _ _ (f₁ * counterexample269Denom) := by
    rw [map_mul, map_mul]
    have hden1 : algebraMap (MvPolynomial (Fin 2) (ZMod 269))
        (FractionRing (MvPolynomial (Fin 2) (ZMod 269))) counterexample269Denom ≠ 0 :=
      fun h ↦ (MvPolynomial.X_ne_zero (R := ZMod 269) 1)
        (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
    have hden2 : algebraMap (MvPolynomial (Fin 2) (ZMod 269))
        (FractionRing (MvPolynomial (Fin 2) (ZMod 269))) f₂ ≠ 0 :=
      fun h ↦ hf₂ (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
    dsimp only [counterexample269RatFunc] at hf_eq
    exact (div_eq_div_iff hden1 hden2).mp hf_eq
  have hcross : counterexample269Num * f₂ = f₁ * counterexample269Denom :=
    IsFractionRing.injective _ _ hcross_alg
  have hev := congrArg (evalBivarPoint α β) hcross
  simp only [counterexample269Num, counterexample269Denom, evalBivarPoint_def,
    map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_one] at hev
  change (2 : ZMod 269) * evalBivarPoint α β f₂ = evalBivarPoint α β f₁ * β at hev
  rw [pow_one] at hγ_pow
  have hprod : γ * β = 2 := by
    rw [hγ_pow, div_mul_eq_mul_div, ← hev, mul_div_cancel_right₀ _ hdenom_pt]
  have hcard : Fintype.card (ZMod 269) - 1 = 2 * 134 := by rw [ZMod.card]
  have hβ134 : β ^ 134 = -1 := isPrimitive_half_pow_eq_neg_one (by decide) hcard hβ
  have hγ134 : γ ^ 134 = -1 := isPrimitive_half_pow_eq_neg_one (by decide) hcard hγ
  have hprod134 : (γ * β) ^ 134 = 1 := by
    rw [mul_pow, hγ134, hβ134]; norm_num
  rw [hprod] at hprod134
  exact (by decide : ((2 : ZMod 269) ^ 134) ≠ 1) hprod134

/-! ### 2. Polynomial Counterexample over $\mathbb{F}_{2309}$: $r = 1$, $d = 3$,
$f(x, y) = 2 y (y + 1)^2$ -/

/-- Primality witness for $2309$. -/
scoped instance instFactPrime2309 : Fact (Nat.Prime 2309) := ⟨by norm_num⟩

/-- Polynomial $f_1(x, y) = 2 y (y + 1)^2 \in \mathbb{F}_{2309}[x, y]$. -/
noncomputable def counterexample2309Num : MvPolynomial (Fin 2) (ZMod 2309) :=
  MvPolynomial.C 2 * MvPolynomial.X 1 * (MvPolynomial.X 1 + 1) ^ 2

/-- Rational function $f(x, y) = 2 y (y + 1)^2 \in \mathbb{F}_{2309}(x, y)$. -/
noncomputable def counterexample2309RatFunc :
    FractionRing (MvPolynomial (Fin 2) (ZMod 2309)) :=
  algebraMap (MvPolynomial (Fin 2) (ZMod 2309)) _ counterexample2309Num /
    algebraMap (MvPolynomial (Fin 2) (ZMod 2309)) _ 1

private lemma evalLast_counterexample2309 (α : ZMod 2309) :
    evalLastMvPoly ![α] counterexample2309Num =
      Polynomial.C 2 * Polynomial.X * (Polynomial.X + 1) ^ 2 := by
  have h1 := evalLastMvPoly_C α (2 : ZMod 2309)
  have h2 := evalLastMvPoly_X1 (F := ZMod 2309) α
  have h3 := evalLastMvPoly_one (F := ZMod 2309) α
  rw [evalLastMvPoly_def] at h1 h2 h3 ⊢
  simp only [counterexample2309Num, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow,
    MvPolynomial.eval₂_add, h1, h2, h3]

/-- $f(x, y) = 2 y (y + 1)^2$ belongs to $\Delta_{2309}(3)$. -/
theorem counterexample2309_mem_DeltaSet :
    counterexample2309RatFunc ∈ DeltaSet (ZMod 2309) 3 := by
  have h2_ne0 : (2 : ZMod 2309) ≠ 0 := by decide
  refine ⟨counterexample2309Num, 1, one_ne_zero, ?_, rfl, ?_, ?_, ?_⟩
  · intro p hp hdiv
    exact hp.not_isUnit (isUnit_of_dvd_unit hdiv.2 isUnit_one)
  · rw [MvPolynomial.totalDegree_one, add_zero]
    have hexp : counterexample2309Num =
        MvPolynomial.C 2 * MvPolynomial.X 1 ^ 3 +
          MvPolynomial.C 4 * MvPolynomial.X 1 ^ 2 +
          MvPolynomial.C 2 * MvPolynomial.X 1 := by
      unfold counterexample2309Num
      rw [show (4 : ZMod 2309) = 2 + 2 by decide, map_add]
      ring
    refine le_antisymm ?_ ?_
    · rw [hexp]
      have ht3 : (MvPolynomial.C (2 : ZMod 2309) * MvPolynomial.X (1 : Fin 2) ^ 3).totalDegree ≤
          3 := by
        calc (MvPolynomial.C (2 : ZMod 2309) * MvPolynomial.X (1 : Fin 2) ^ 3).totalDegree
            ≤ (MvPolynomial.C (2 : ZMod 2309) : MvPolynomial (Fin 2) (ZMod 2309)).totalDegree +
                (MvPolynomial.X (1 : Fin 2) ^ 3 :
                  MvPolynomial (Fin 2) (ZMod 2309)).totalDegree :=
              MvPolynomial.totalDegree_mul _ _
          _ ≤ 0 + 3 := by
              rw [MvPolynomial.totalDegree_C]
              exact Nat.add_le_add_left
                ((MvPolynomial.totalDegree_pow _ _).trans
                  (by rw [MvPolynomial.totalDegree_X, mul_one])) 0
          _ = 3 := Nat.zero_add 3
      have ht2 : (MvPolynomial.C (4 : ZMod 2309) * MvPolynomial.X (1 : Fin 2) ^ 2).totalDegree ≤
          3 := by
        calc (MvPolynomial.C (4 : ZMod 2309) * MvPolynomial.X (1 : Fin 2) ^ 2).totalDegree
            ≤ (MvPolynomial.C (4 : ZMod 2309) : MvPolynomial (Fin 2) (ZMod 2309)).totalDegree +
                (MvPolynomial.X (1 : Fin 2) ^ 2 :
                  MvPolynomial (Fin 2) (ZMod 2309)).totalDegree :=
              MvPolynomial.totalDegree_mul _ _
          _ ≤ 0 + 2 := by
              rw [MvPolynomial.totalDegree_C]
              exact Nat.add_le_add_left
                ((MvPolynomial.totalDegree_pow _ _).trans
                  (by rw [MvPolynomial.totalDegree_X, mul_one])) 0
          _ ≤ 3 := by omega
      have ht1 : (MvPolynomial.C (2 : ZMod 2309) * MvPolynomial.X (1 : Fin 2)).totalDegree ≤
          3 := by
        calc (MvPolynomial.C (2 : ZMod 2309) * MvPolynomial.X (1 : Fin 2)).totalDegree
            ≤ (MvPolynomial.C (2 : ZMod 2309) : MvPolynomial (Fin 2) (ZMod 2309)).totalDegree +
                (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2309)).totalDegree :=
              MvPolynomial.totalDegree_mul _ _
          _ = 0 + 1 := by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
          _ ≤ 3 := by omega
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le ht3 ht2)) ht1)
    · have hmem : Finsupp.single (1 : Fin 2) 3 ∈ counterexample2309Num.support := by
        simp only [MvPolynomial.mem_support_iff, hexp, AddMonoidAlgebra.coeff_add,
          Finsupp.add_apply, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow,
          MvPolynomial.coeff_X]
        have h23 : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single (1 : Fin 2) 3 := fun h ↦ by
          have := Finsupp.ext_iff.mp h 1; simp at this
        have h31 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 3 := fun h ↦ by
          have := Finsupp.ext_iff.mp h 1; simp at this
        simp [h23, h31, h2_ne0]
      simpa using MvPolynomial.le_totalDegree hmem
  · intro α _
    rw [evalFirstBivar_def, evalLastMvPoly_one]
    exact one_ne_zero
  · intro hprim_exc
    obtain ⟨α, hα⟩ := exists_primitive_in_field (F := ZMod 2309)
    have hQ0 : evalLastMvPoly ![α] (1 : MvPolynomial (Fin 2) (ZMod 2309)) ≠ 0 := by
      rw [evalLastMvPoly_one]
      exact one_ne_zero
    obtain ⟨c, h, s, _, hs1, heq⟩ := hprim_exc ![α] (fun i ↦ by fin_cases i; exact hα)
      counterexample2309Num 1 rfl hQ0
    rw [evalLast_counterexample2309, evalLastMvPoly_one, map_one, div_one] at heq
    have hpoly : algebraMap (ZMod 2309)[X] (RatFunc (ZMod 2309))
        (Polynomial.C 2 * Polynomial.X * (Polynomial.X + 1) ^ 2 * h.denom ^ s) =
        algebraMap (ZMod 2309)[X] (RatFunc (ZMod 2309))
          (Polynomial.C (c : ZMod 2309) * h.num ^ s) := by
      have hden_ne0 : algebraMap (ZMod 2309)[X] (RatFunc (ZMod 2309)) h.denom ≠ 0 :=
        RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero h)
      rw [map_mul, map_mul, map_pow, ← RatFunc.algebraMap_C, ← RatFunc.num_div_denom h,
        div_pow, mul_div_assoc', eq_div_iff (pow_ne_zero s hden_ne0)] at heq
      simpa only [map_mul, map_pow] using heq
    have hpoly' : Polynomial.C 2 * Polynomial.X * (Polynomial.X + 1) ^ 2 * h.denom ^ s =
        Polynomial.C (c : ZMod 2309) * h.num ^ s :=
      RatFunc.algebraMap_injective _ hpoly
    have hX_dvd_num : (Polynomial.X : (ZMod 2309)[X]) ∣ h.num := by
      have hX_dvd_lhs : (Polynomial.X : (ZMod 2309)[X]) ∣
          Polynomial.C (c : ZMod 2309) * h.num ^ s := by
        rw [← hpoly']
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
      exact Polynomial.prime_X.dvd_of_dvd_pow
        ((Polynomial.prime_X.dvd_mul.mp hX_dvd_lhs).resolve_left
          fun hXc ↦ Polynomial.irreducible_X.not_isUnit
            (isUnit_of_dvd_unit hXc (Polynomial.isUnit_C.mpr c.isUnit)))
    have hX2_dvd_lhs : (Polynomial.X : (ZMod 2309)[X]) ^ 2 ∣
        Polynomial.C 2 * Polynomial.X * (Polynomial.X + 1) ^ 2 * h.denom ^ s := by
      rw [hpoly']
      exact dvd_mul_of_dvd_right
        (dvd_trans (pow_dvd_pow Polynomial.X hs1) (pow_dvd_pow_of_dvd hX_dvd_num s)) _
    obtain ⟨q, hq⟩ := hX2_dvd_lhs
    have hcancel : Polynomial.C 2 * (Polynomial.X + 1) ^ 2 * h.denom ^ s = Polynomial.X * q := by
      apply mul_right_cancel₀ (Polynomial.X_ne_zero (R := ZMod 2309))
      calc Polynomial.C 2 * (Polynomial.X + 1) ^ 2 * h.denom ^ s * Polynomial.X
          = Polynomial.C 2 * Polynomial.X * (Polynomial.X + 1) ^ 2 * h.denom ^ s := by ring
        _ = Polynomial.X ^ 2 * q := hq
        _ = Polynomial.X * q * Polynomial.X := by ring
    have hX_dvd_denom : (Polynomial.X : (ZMod 2309)[X]) ∣ h.denom := by
      have hdvd1 : (Polynomial.X : (ZMod 2309)[X]) ∣
          Polynomial.C 2 * (Polynomial.X + 1) ^ 2 * h.denom ^ s := ⟨q, hcancel⟩
      have hdvd2 := (Polynomial.prime_X.dvd_mul.mp hdvd1).resolve_left fun hmul ↦ by
        rcases Polynomial.prime_X.dvd_mul.mp hmul with h2 | hX1
        · exact Polynomial.irreducible_X.not_isUnit
            (isUnit_of_dvd_unit h2 (Polynomial.isUnit_C.mpr (Ne.isUnit h2_ne0)))
        · have hX_dvd_X1 : (Polynomial.X : (ZMod 2309)[X]) ∣ Polynomial.X + 1 :=
            Polynomial.prime_X.dvd_of_dvd_pow hX1
          have hX_dvd_1 : (Polynomial.X : (ZMod 2309)[X]) ∣ 1 := by
            simpa using dvd_sub hX_dvd_X1 (dvd_refl (Polynomial.X : (ZMod 2309)[X]))
          exact Polynomial.irreducible_X.not_isUnit (isUnit_of_dvd_unit hX_dvd_1 isUnit_one)
      exact Polynomial.prime_X.dvd_of_dvd_pow hdvd2
    exact Polynomial.irreducible_X.not_isUnit
      ((RatFunc.isCoprime_num_denom h).isUnit_of_dvd' hX_dvd_num hX_dvd_denom)

/-- For $q = 2309$, $r = 1$, $d = 3$, the numerical hypothesis
$r d W(q - 1) W((q - 1)/r) = 48 < \sqrt{2309}$ holds. -/
theorem counterexample2309_ineq :
    (1 : ℝ) * (3 : ℝ) *
      (squarefreeDivisorCount (Fintype.card (ZMod 2309) - 1) : ℝ) *
      (squarefreeDivisorCount ((Fintype.card (ZMod 2309) - 1) / 1) : ℝ) <
      Real.sqrt (Fintype.card (ZMod 2309) : ℝ) := by
  have hcard : Fintype.card (ZMod 2309) = 2309 := ZMod.card 2309
  have hW : squarefreeDivisorCount 2308 = 4 := by
    rw [show (2308 : ℕ) = 2 ^ 2 * 577 ^ 1 by norm_num,
      squarefreeDivisorCount_mul_of_coprime (by decide),
      squarefreeDivisorCount_primePow (by norm_num) (by decide),
      squarefreeDivisorCount_primePow (by norm_num) (by decide)]
  rw [hcard]
  norm_num [hW]
  exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _)
    (by rw [Real.sq_sqrt (by norm_num)]; norm_num)

/-- Yet $2309 \notin \mathfrak{B}_{2y(y+1)^2}$ for $r = 1$: no $\mathbb{F}_{2309}$-primitive point
exists on $z = 2 y (y + 1)^2$. -/
theorem counterexample2309_not_mem_mathfrakB :
    Fintype.card (ZMod 2309) ∉ mathfrakB 1 counterexample2309RatFunc := by
  rintro ⟨_, f₁, f₂, ⟨α, β, γ⟩, hf₂, hf_eq, hpt⟩
  obtain ⟨_, hβ, hγ, hdenom_pt, hγ_pow⟩ := hpt
  dsimp only at hβ hγ hdenom_pt hγ_pow
  have hcross_alg :
      algebraMap (MvPolynomial (Fin 2) (ZMod 2309))
        (FractionRing (MvPolynomial (Fin 2) (ZMod 2309)))
        (counterexample2309Num * f₂) =
      algebraMap _ _ (f₁ * (1 : MvPolynomial (Fin 2) (ZMod 2309))) := by
    rw [map_mul, map_mul]
    have hden1 : algebraMap (MvPolynomial (Fin 2) (ZMod 2309))
        (FractionRing (MvPolynomial (Fin 2) (ZMod 2309))) 1 ≠ 0 := by
      rw [map_one]; exact one_ne_zero
    have hden2 : algebraMap (MvPolynomial (Fin 2) (ZMod 2309))
        (FractionRing (MvPolynomial (Fin 2) (ZMod 2309))) f₂ ≠ 0 :=
      fun h ↦ hf₂ (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
    dsimp only [counterexample2309RatFunc] at hf_eq
    exact (div_eq_div_iff hden1 hden2).mp hf_eq
  have hcross : counterexample2309Num * f₂ = f₁ := by
    simpa using IsFractionRing.injective _ _ hcross_alg
  have hev := congrArg (evalBivarPoint α β) hcross
  simp only [counterexample2309Num, evalBivarPoint_def, map_mul, map_add, map_pow, map_one,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_one] at hev
  change (2 : ZMod 2309) * β * (β + 1) ^ 2 * evalBivarPoint α β f₂ =
    evalBivarPoint α β f₁ at hev
  rw [pow_one, ← hev, mul_div_cancel_right₀ _ hdenom_pt] at hγ_pow
  have hcard : Fintype.card (ZMod 2309) - 1 = 2 * 1154 := by rw [ZMod.card]
  have hβ1154 : β ^ 1154 = -1 := isPrimitive_half_pow_eq_neg_one (by decide) hcard hβ
  have hγ1154 : γ ^ 1154 = -1 := isPrimitive_half_pow_eq_neg_one (by decide) hcard hγ
  have hβ1_ne0 : β + 1 ≠ 0 := by
    intro h0
    have hβ_neg1 : β = -1 := eq_neg_of_add_eq_zero_left h0
    have h1 : (-1 : ZMod 2309) ^ 1154 = 1 := Even.neg_one_pow (by decide)
    rw [hβ_neg1, h1] at hβ1154
    exact (by decide : (1 : ZMod 2309) ≠ -1) hβ1154
  have hsq1154 : ((β + 1) ^ 2) ^ 1154 = 1 := by
    rw [← pow_mul]
    exact ZMod.pow_card_sub_one_eq_one hβ1_ne0
  have hγ_eval1154 : γ ^ 1154 = (2 : ZMod 2309) ^ 1154 * (-1) * 1 := by
    rw [hγ_pow, mul_pow, mul_pow, hβ1154, hsq1154]
  rw [hγ1154] at hγ_eval1154
  exact (by decide : (-1 : ZMod 2309) ≠ (2 : ZMod 2309) ^ 1154 * (-1) * 1) hγ_eval1154

/-! ### 3. Counterexample over $\mathbb{F}_2$: $r = 1$, $d = 1$, $f(x, y) = x + y$ -/

/-- Polynomial $f_1(x, y) = x + y \in \mathbb{F}_2[x, y]$. -/
noncomputable def counterexample2Num : MvPolynomial (Fin 2) (ZMod 2) :=
  MvPolynomial.X 0 + MvPolynomial.X 1

/-- Rational function $f(x, y) = x + y \in \mathbb{F}_2(x, y)$. -/
noncomputable def counterexample2RatFunc :
    FractionRing (MvPolynomial (Fin 2) (ZMod 2)) :=
  algebraMap (MvPolynomial (Fin 2) (ZMod 2)) _ counterexample2Num /
    algebraMap (MvPolynomial (Fin 2) (ZMod 2)) _ 1

/-- $f(x, y) = x + y$ belongs to $\Delta_2(1)$. -/
theorem counterexample2_mem_DeltaSet :
    counterexample2RatFunc ∈ DeltaSet (ZMod 2) 1 := by
  refine ⟨counterexample2Num, 1, one_ne_zero, ?_, rfl, ?_, ?_, ?_⟩
  · intro p hp hdiv
    exact hp.not_isUnit (isUnit_of_dvd_unit hdiv.2 isUnit_one)
  · rw [MvPolynomial.totalDegree_one, add_zero]
    refine le_antisymm ?_ ?_
    · unfold counterexample2Num
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le (by rw [MvPolynomial.totalDegree_X]) (by rw [MvPolynomial.totalDegree_X]))
    · have hmem : Finsupp.single (0 : Fin 2) 1 ∈ counterexample2Num.support := by
        simp only [MvPolynomial.mem_support_iff, counterexample2Num,
          AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_X]
        have h10 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single (0 : Fin 2) 1 := fun h ↦ by
          have := Finsupp.ext_iff.mp h 0; simp at this
        simp [h10]
      simpa using MvPolynomial.le_totalDegree hmem
  · intro α _
    rw [evalFirstBivar_def, evalLastMvPoly_one]
    exact one_ne_zero
  · intro hprim_exc
    obtain ⟨α, hα⟩ := exists_primitive_in_field (F := ZMod 2)
    have hQ0 : evalLastMvPoly ![α] (1 : MvPolynomial (Fin 2) (ZMod 2)) ≠ 0 := by
      rw [evalLastMvPoly_one]
      exact one_ne_zero
    obtain ⟨_, _, s, hs_dvd, hs1, _⟩ := hprim_exc ![α] (fun i ↦ by fin_cases i; exact hα)
      counterexample2Num 1 rfl hQ0
    have hcard : Fintype.card (ZMod 2) - 1 = 1 := by rw [ZMod.card]
    rw [hcard] at hs_dvd
    have hs_le : s ≤ 1 := Nat.le_of_dvd one_pos hs_dvd
    omega

/-- Over $\mathbb{F}_2$, $f(x, y) = x + y$ also satisfies `NoPrimMonomialPowerFactor`
(since $q - 1 = 1$ has no divisor $s > 1$). -/
theorem counterexample2_noPrimMonomialPowerFactor :
    NoPrimMonomialPowerFactor counterexample2RatFunc := by
  intro _ _ _ _ _ _ s hs_dvd hs1 _ _ _ _
  have hcard : Fintype.card (ZMod 2) - 1 = 1 := by rw [ZMod.card]
  rw [hcard] at hs_dvd
  have hs_le : s ≤ 1 := Nat.le_of_dvd one_pos hs_dvd
  omega

/-- For $q = 2$, $r = 1$, $d = 1$, the numerical sufficient inequality
$r d W(q - 1) W((q - 1)/r) = 1 < \sqrt{2}$ (as well as the sieve bound with $\ell = \ell' = 1$,
where $\delta = 1$ and $\mathcal{S} = 1$) holds strictly. -/
theorem counterexample2_ineq :
    (1 : ℝ) * (1 : ℝ) *
      (squarefreeDivisorCount (Fintype.card (ZMod 2) - 1) : ℝ) *
      (squarefreeDivisorCount ((Fintype.card (ZMod 2) - 1) / 1) : ℝ) <
      Real.sqrt (Fintype.card (ZMod 2) : ℝ) := by
  have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  rw [hcard]
  norm_num [squarefreeDivisorCount_one]
  exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _)
    (by rw [Real.sq_sqrt (by norm_num)]; norm_num)

/-- Yet $2 \notin \mathfrak{B}_{x + y}$ for $r = 1$: the unique primitive pair over $\mathbb{F}_2$
is $(1, 1)$, where $1 + 1 = 0 \notin \mathbb{F}_2^*$. -/
theorem counterexample2_not_mem_mathfrakB :
    Fintype.card (ZMod 2) ∉ mathfrakB 1 counterexample2RatFunc := by
  rintro ⟨_, f₁, f₂, ⟨α, β, γ⟩, hf₂, hf_eq, hpt⟩
  obtain ⟨hα, hβ, hγ, _, hγ_pow⟩ := hpt
  dsimp only at hα hβ hγ hγ_pow
  have hcross_alg :
      algebraMap (MvPolynomial (Fin 2) (ZMod 2))
        (FractionRing (MvPolynomial (Fin 2) (ZMod 2)))
        (counterexample2Num * f₂) =
      algebraMap _ _ (f₁ * (1 : MvPolynomial (Fin 2) (ZMod 2))) := by
    rw [map_mul, map_mul]
    have hden1 : algebraMap (MvPolynomial (Fin 2) (ZMod 2))
        (FractionRing (MvPolynomial (Fin 2) (ZMod 2))) 1 ≠ 0 := by
      rw [map_one]; exact one_ne_zero
    have hden2 : algebraMap (MvPolynomial (Fin 2) (ZMod 2))
        (FractionRing (MvPolynomial (Fin 2) (ZMod 2))) f₂ ≠ 0 :=
      fun h ↦ hf₂ (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
    dsimp only [counterexample2RatFunc] at hf_eq
    exact (div_eq_div_iff hden1 hden2).mp hf_eq
  have hcross : counterexample2Num * f₂ = f₁ := by
    simpa using IsFractionRing.injective _ _ hcross_alg
  have hev := congrArg (evalBivarPoint α β) hcross
  simp only [counterexample2Num, evalBivarPoint_def, map_mul, map_add,
    MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at hev
  change (α + β) * evalBivarPoint α β f₂ = evalBivarPoint α β f₁ at hev
  have hα_ne0 : α ≠ 0 := hα.ne_zero
  have hβ_ne0 : β ≠ 0 := hβ.ne_zero
  have hsum0 : α + β = 0 := by
    fin_cases α
    · exact absurd rfl hα_ne0
    · fin_cases β
      · exact absurd rfl hβ_ne0
      · decide
  rw [hsum0, zero_mul] at hev
  rw [pow_one, ← hev, zero_div] at hγ_pow
  exact hγ.ne_zero hγ_pow

/-! ### 4. Public Refutation Summary Theorems -/

/-- Existential refutation of the unguarded sufficient condition without
`NoPrimMonomialPowerFactor` over $\mathbb{F}_{269}$ ($r = 1$, $d = 1$, $f(x, y) = 2 / y$). -/
theorem sufficient_condition_without_monomial_hyp_false :
    ∃ (r d : ℕ) (f : FractionRing (MvPolynomial (Fin 2) (ZMod 269))),
      2 < Fintype.card (ZMod 269) ∧
      0 < r ∧ r ∣ Fintype.card (ZMod 269) - 1 ∧
      f ∈ DeltaSet (ZMod 269) d ∧
      (r : ℝ) * (d : ℝ) *
        (squarefreeDivisorCount (Fintype.card (ZMod 269) - 1) : ℝ) *
        (squarefreeDivisorCount ((Fintype.card (ZMod 269) - 1) / r) : ℝ) <
        Real.sqrt (Fintype.card (ZMod 269) : ℝ) ∧
      Fintype.card (ZMod 269) ∉ mathfrakB r f :=
  ⟨1, 1, counterexample269RatFunc,
    by rw [ZMod.card]; norm_num,
    Nat.one_pos, one_dvd _,
    counterexample269_mem_DeltaSet,
    by simpa only [Nat.cast_one] using counterexample269_ineq,
    counterexample269_not_mem_mathfrakB⟩

/-- Existential refutation of the sufficient condition at $q = 2$ over $\mathbb{F}_2$
($r = 1$, $d = 1$, $f(x, y) = x + y$), even under `NoPrimMonomialPowerFactor`. -/
theorem sufficient_condition_at_card_two_false :
    ∃ (r d : ℕ) (f : FractionRing (MvPolynomial (Fin 2) (ZMod 2))),
      0 < r ∧ r ∣ Fintype.card (ZMod 2) - 1 ∧
      f ∈ DeltaSet (ZMod 2) d ∧
      NoPrimMonomialPowerFactor f ∧
      (r : ℝ) * (d : ℝ) *
        (squarefreeDivisorCount (Fintype.card (ZMod 2) - 1) : ℝ) *
        (squarefreeDivisorCount ((Fintype.card (ZMod 2) - 1) / r) : ℝ) <
        Real.sqrt (Fintype.card (ZMod 2) : ℝ) ∧
      Fintype.card (ZMod 2) ∉ mathfrakB r f :=
  ⟨1, 1, counterexample2RatFunc,
    Nat.one_pos, one_dvd _,
    counterexample2_mem_DeltaSet,
    counterexample2_noPrimMonomialPowerFactor,
    by simpa only [Nat.cast_one] using counterexample2_ineq,
    counterexample2_not_mem_mathfrakB⟩

/-- Existential refutation of the Cohen–Huczynska sieving sufficient condition at $q = 2$
over $\mathbb{F}_2$ ($r = 1$, $d = 1$, $\ell = 1$, $\ell' = 1$, $f(x, y) = x + y$). -/
theorem improved_sieve_at_card_two_false :
    ∃ (r d ℓ ℓ' : ℕ) (f : FractionRing (MvPolynomial (Fin 2) (ZMod 2))),
      0 < r ∧ r ∣ Fintype.card (ZMod 2) - 1 ∧
      0 < ℓ ∧ ℓ ∣ Fintype.card (ZMod 2) - 1 ∧
      0 < ℓ' ∧ ℓ' ∣ (Fintype.card (ZMod 2) - 1) / r ∧
      f ∈ DeltaSet (ZMod 2) d ∧
      NoPrimMonomialPowerFactor f ∧
      (0 < 1 -
        (∑ p ∈ (Fintype.card (ZMod 2) - 1).primeFactors \ ℓ.primeFactors,
          (1 : ℝ) / (p : ℝ)) -
        (∑ p ∈ ((Fintype.card (ZMod 2) - 1) / r).primeFactors \ ℓ'.primeFactors,
          (1 : ℝ) / (p : ℝ))) ∧
      (let P₁ := (Fintype.card (ZMod 2) - 1).primeFactors \ ℓ.primeFactors
       let P₂ := ((Fintype.card (ZMod 2) - 1) / r).primeFactors \ ℓ'.primeFactors
       let δ : ℝ := 1 - (∑ p ∈ P₁, (1 : ℝ) / (p : ℝ)) - ∑ p ∈ P₂, (1 : ℝ) / (p : ℝ)
       let S_sieve : ℝ := (((P₁.card + P₂.card : ℕ) : ℝ) - 1) / δ + 2
       (r : ℝ) * (d : ℝ) * S_sieve *
         (squarefreeDivisorCount ℓ : ℝ) * (squarefreeDivisorCount ℓ' : ℝ) <
         Real.sqrt (Fintype.card (ZMod 2) : ℝ)) ∧
      Fintype.card (ZMod 2) ∉ mathfrakB r f := by
  refine ⟨1, 1, 1, 1, counterexample2RatFunc,
    Nat.one_pos, one_dvd _, Nat.one_pos, one_dvd _, Nat.one_pos, one_dvd _,
    counterexample2_mem_DeltaSet,
    counterexample2_noPrimMonomialPowerFactor,
    by simp, ?_,
    counterexample2_not_mem_mathfrakB⟩
  have h2 := counterexample2_ineq
  simp [squarefreeDivisorCount_one] at h2
  dsimp only
  simp [squarefreeDivisorCount_one]
  linarith

/-- Existential refutation of the Cohen–Huczynska sieving sufficient condition without
`NoPrimMonomialPowerFactor` over $\mathbb{F}_{269}$ ($r = 1$, $d = 1$,
$\ell = \ell' = 268$, $f(x, y) = 2 / y$). -/
theorem improved_sieve_without_monomial_hyp_false :
    ∃ (r d ℓ ℓ' : ℕ) (f : FractionRing (MvPolynomial (Fin 2) (ZMod 269))),
      2 < Fintype.card (ZMod 269) ∧
      0 < r ∧ r ∣ Fintype.card (ZMod 269) - 1 ∧
      0 < ℓ ∧ ℓ ∣ Fintype.card (ZMod 269) - 1 ∧
      0 < ℓ' ∧ ℓ' ∣ (Fintype.card (ZMod 269) - 1) / r ∧
      f ∈ DeltaSet (ZMod 269) d ∧
      (0 < 1 -
        (∑ p ∈ (Fintype.card (ZMod 269) - 1).primeFactors \ ℓ.primeFactors,
          (1 : ℝ) / (p : ℝ)) -
        (∑ p ∈ ((Fintype.card (ZMod 269) - 1) / r).primeFactors \ ℓ'.primeFactors,
          (1 : ℝ) / (p : ℝ))) ∧
      (let P₁ := (Fintype.card (ZMod 269) - 1).primeFactors \ ℓ.primeFactors
       let P₂ := ((Fintype.card (ZMod 269) - 1) / r).primeFactors \ ℓ'.primeFactors
       let δ : ℝ := 1 - (∑ p ∈ P₁, (1 : ℝ) / (p : ℝ)) - ∑ p ∈ P₂, (1 : ℝ) / (p : ℝ)
       let S_sieve : ℝ := (((P₁.card + P₂.card : ℕ) : ℝ) - 1) / δ + 2
       (r : ℝ) * (d : ℝ) * S_sieve *
         (squarefreeDivisorCount ℓ : ℝ) * (squarefreeDivisorCount ℓ' : ℝ) <
         Real.sqrt (Fintype.card (ZMod 269) : ℝ)) ∧
      Fintype.card (ZMod 269) ∉ mathfrakB r f := by
  refine ⟨1, 1, 268, 268, counterexample269RatFunc,
    by rw [ZMod.card]; norm_num,
    Nat.one_pos, one_dvd _, by decide, by rw [ZMod.card],
    by decide, by rw [ZMod.card, Nat.div_one],
    counterexample269_mem_DeltaSet,
    by rw [ZMod.card, Nat.div_one, sdiff_self]; simp, ?_,
    counterexample269_not_mem_mathfrakB⟩
  have h269 := counterexample269_ineq
  rw [ZMod.card] at h269 ⊢
  dsimp only
  rw [Nat.div_one, sdiff_self]
  simp only [Finset.bot_eq_empty, Finset.sum_empty, Finset.card_empty]
  norm_num at h269 ⊢
  exact h269

/-- Refutation of Corollary 3.3 (`exists_threshold_C`) without `NoPrimMonomialPowerFactor`:
for every threshold $C \in \mathbb{R}$, choosing a prime $p > \max(2, C)$ and a primitive element
$c \in \mathbb{F}_p^*$ yields $f(x, y) = c / y \in \Delta_p(1)$ with $p \notin \mathfrak{B}_1(f)$.
-/
theorem corollary_3_3_without_monomial_hyp_false :
    ¬ ∃ C : ℝ, ∀ {F : Type} [Field F] [Fintype F],
      C < (Fintype.card F : ℝ) →
      (1 : ℕ) ∣ Fintype.card F - 1 →
      ∀ {f : FractionRing (MvPolynomial (Fin 2) F)},
        f ∈ DeltaSet F 1 →
        Fintype.card F ∈ mathfrakB 1 f := by
  rintro ⟨C, hC⟩
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max 3 (Nat.ceil C + 1))
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_gt2 : 2 < p := by omega
  have hp_odd : Odd p := hp_prime.odd_of_ne_two (by omega)
  have hC_lt : C < (Fintype.card (ZMod p) : ℝ) := by
    rw [ZMod.card]
    exact Nat.lt_of_ceil_lt (by omega)
  obtain ⟨c, hc_prim⟩ := exists_primitive_in_field (F := ZMod p)
  have hc_ne0 : c ≠ 0 := hc_prim.ne_zero
  let c_u : (ZMod p)ˣ := Units.mk0 c hc_ne0
  let fNum : MvPolynomial (Fin 2) (ZMod p) := MvPolynomial.C c
  let fDenom : MvPolynomial (Fin 2) (ZMod p) := MvPolynomial.X 1
  let f : FractionRing (MvPolynomial (Fin 2) (ZMod p)) :=
    algebraMap _ _ fNum / algebraMap _ _ fDenom
  have hf_Delta : f ∈ DeltaSet (ZMod p) 1 := by
    refine ⟨fNum, fDenom, MvPolynomial.X_ne_zero 1, ?_, rfl, ?_, ?_, ?_⟩
    · intro q hq hdiv
      have hunit : IsUnit fNum :=
        (MvPolynomial.C : ZMod p →+* MvPolynomial (Fin 2) (ZMod p)).isUnit_map
          (Ne.isUnit hc_ne0)
      exact hq.not_isUnit (isUnit_of_dvd_unit hdiv.1 hunit)
    · rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
    · intro α _
      rw [evalFirstBivar_def, evalLastMvPoly_X1]
      exact Polynomial.X_ne_zero
    · intro hprim_exc
      obtain ⟨α, hα⟩ := exists_primitive_in_field (F := ZMod p)
      have hQ0 : evalLastMvPoly ![α] fDenom ≠ 0 := by
        rw [evalLastMvPoly_X1]
        exact Polynomial.X_ne_zero
      have hexc := hprim_exc ![α] (fun i ↦ by fin_cases i; exact hα)
        fNum fDenom rfl hQ0
      have hP_eval : evalLastMvPoly ![α] fNum = Polynomial.C c :=
        evalLastMvPoly_C α c
      have hQ_eval : evalLastMvPoly ![α] fDenom = Polynomial.X :=
        evalLastMvPoly_X1 α
      rw [hP_eval, hQ_eval, RatFunc.algebraMap_C, RatFunc.algebraMap_X] at hexc
      exact not_isExceptionalRatFunc_C_div_X c_u hexc
  obtain ⟨_, f₁, f₂, ⟨α, β, γ⟩, hf₂, hf_eq, hpt⟩ :=
    hC (F := ZMod p) hC_lt (one_dvd _) hf_Delta
  obtain ⟨_, hβ, hγ, hdenom_pt, hγ_pow⟩ := hpt
  dsimp only at hβ hγ hdenom_pt hγ_pow
  have hcross_alg :
      algebraMap (MvPolynomial (Fin 2) (ZMod p))
        (FractionRing (MvPolynomial (Fin 2) (ZMod p)))
        (fNum * f₂) =
      algebraMap _ _ (f₁ * fDenom) := by
    rw [map_mul, map_mul]
    have hden1 : algebraMap (MvPolynomial (Fin 2) (ZMod p))
        (FractionRing (MvPolynomial (Fin 2) (ZMod p))) fDenom ≠ 0 :=
      fun h ↦ (MvPolynomial.X_ne_zero (R := ZMod p) 1)
        (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
    have hden2 : algebraMap (MvPolynomial (Fin 2) (ZMod p))
        (FractionRing (MvPolynomial (Fin 2) (ZMod p))) f₂ ≠ 0 :=
      fun h ↦ hf₂ (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
    exact (div_eq_div_iff hden1 hden2).mp hf_eq
  have hcross : fNum * f₂ = f₁ * fDenom :=
    IsFractionRing.injective _ _ hcross_alg
  have hev := congrArg (evalBivarPoint α β) hcross
  simp only [fNum, fDenom, evalBivarPoint_def,
    map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_one] at hev
  change c * evalBivarPoint α β f₂ = evalBivarPoint α β f₁ * β at hev
  rw [pow_one] at hγ_pow
  have hprod : γ * β = c := by
    rw [hγ_pow, div_mul_eq_mul_div, ← hev, mul_div_cancel_right₀ _ hdenom_pt]
  set m := (p - 1) / 2
  have hm_pos : 0 < m := by omega
  have hcard : Fintype.card (ZMod p) - 1 = 2 * m := by
    rw [ZMod.card]
    obtain ⟨k, rfl⟩ := hp_odd
    omega
  have hβ_m : β ^ m = -1 := isPrimitive_half_pow_eq_neg_one hm_pos hcard hβ
  have hγ_m : γ ^ m = -1 := isPrimitive_half_pow_eq_neg_one hm_pos hcard hγ
  have hc_m : c ^ m = -1 := isPrimitive_half_pow_eq_neg_one hm_pos hcard hc_prim
  have h1_eq_neg1 : (1 : ZMod p) = -1 := by
    calc (1 : ZMod p) = (-1) * (-1) := by ring
      _ = γ ^ m * β ^ m := by rw [hγ_m, hβ_m]
      _ = (γ * β) ^ m := (mul_pow γ β m).symm
      _ = c ^ m := by rw [hprod]
      _ = -1 := hc_m
  have h2_eq0 : ((2 : ℕ) : ZMod p) = 0 := by
    calc ((2 : ℕ) : ZMod p) = 1 + 1 := by norm_num
      _ = 1 + -1 := by rw [← h1_eq_neg1]
      _ = 0 := add_neg_cancel 1
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2_eq0
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

end ErrataCounterexamples

end Papers.arxiv_2410_03836
