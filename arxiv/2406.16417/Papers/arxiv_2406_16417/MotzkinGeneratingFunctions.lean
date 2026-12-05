module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Schager, Michael Wallner, "A
   Bijection between Stacked Directed Polyominoes and Motzkin Paths with Alternative
   Catastrophes", arXiv:2406.16417 (v2), https://arxiv.org/abs/2406.16417, DOI:
   https://doi.org/10.4204/EPTCS.403.34. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16417.KernelGeneratingFunctions
public import Papers.arxiv_2406_16417.ParameterAsymptotics
import Mathlib.Tactic.LinearCombination

/-!
# Motzkin Generating Functions and Formalization Notes

Formalization of the Motzkin specializations of Theorems 5 and 16 from Florian Schager and Michael
Wallner, *A Bijection between Stacked Directed Polyominoes and Motzkin Paths with Alternative
Catastrophes* (`arXiv:2406.16417v2`), together with verified counterexamples to literal formulas in
the source manuscript, proved under standard Lean axioms.

## Source correspondence

- `arXiv_v2.tex` lines 182–222 (`\label{cor:motzkin_meanders}`,
  `\label{cor:motzkin_excursions}`): Motzkin step-set parameters, small branch `u₁(z) = z M(z)`,
  cleared bivariate/univariate meander equations, initial meander and excursion coefficients, and
  Puiseux `RatFunc` expressions.
- `arXiv_v2.tex` lines 391–401 (`\label{ex:motzkin_excursions}`):
  cleared `u₁`-equation, linear recurrence `(2 - 7z) E_M(z) = 1 + (1 - 4z) M(z)`, radical form,
  and initial coefficients (`OEIS A059712`).
- `arXiv_v2.tex` lines 457–461
  (`\label{eq:motzkin_meanders_animals}`): `M_M(z) = E_M(z) / (1 - z E_M(z))`.

## Formalization notes

- Lines 185 and 206 (`cor_motzkin_meanders_bivar_literal_false`): writes `2z(u + 1) - 1 + √Δ` in
  the numerator instead of `2zu + z - 1 + √Δ`, giving `[z^1] = 3 ≠ 2` at `u = 1`.
- Line 190 (`cor_motzkin_meanders_poly_literal_false`): writes `35z^3` instead of `35z^4`, giving
  `[z^3] = 48 ≠ 13` and `[z^4] = 0 ≠ 35`.
- Line 198 (`cor_motzkin_meanders_kernel_literal_false`): writes `1 - z(1 + u + u^2) = 0` instead
  of `u - z(1 + u + u^2) = 0`, whose constant coefficient is `1 ≠ 0`.
- Line 590 (`lem_cum_size_catEndSeries_literal_false`): writes `D(z) = (1 - u₁(z)) / (1 - 3z)`,
  which equals `M(z, 1)` rather than `D(z)` (`[z^1] D = 1 ≠ 2 = [z^1] M(z, 1)`).
- Line 617 (`lem_no_se_literal_expectation_false`): writes `E[X_n] = [z^n] (∂_x E_M(z, 1) /`
  `E_M(z, 1))`, which gives `1 ≠ 1 / 6 = E[X_2]` at `n = 2`.
-/

public section

namespace Papers.arxiv_2406_16417

open scoped PowerSeries

private theorem exists_neg_mem_motzkinStepSet : ∃ s ∈ motzkinStepSet, s < 0 :=
  ⟨-1, by simp, by omega⟩

private theorem exists_pos_mem_motzkinStepSet : ∃ s ∈ motzkinStepSet, 0 < s :=
  ⟨1, by simp, by omega⟩

private theorem forall_mem_motzkinStepSet_ge : ∀ s ∈ motzkinStepSet, -(1 : ℤ) ≤ s := by
  intro s hs; rcases (mem_motzkinStepSet s).mp hs with rfl | rfl | rfl <;> omega

private theorem addVal_puiseuxOfPowerSeries_nonneg {K : Type*} [Field K] (f : PowerSeries K) :
    (0 : WithTop ℚ) ≤ TauCeti.puiseuxField.addVal K (puiseuxOfPowerSeries K f) := by
  rw [puiseuxOfPowerSeries_def]
  have h0 : (0 : WithTop ℚ) = ((((0 : ℤ) : ℚ) / ((1 : ℕ+) : ℕ) : ℚ) : WithTop ℚ) := by simp
  rw [h0, TauCeti.puiseuxField.div_le_addVal_levelEmbedding_iff,
    HahnSeries.le_orderTop_iff_forall]
  intro j hj
  rw [HahnSeries.ofPowerSeries_apply]
  refine HahnSeries.embDomain_notin_image_support fun ⟨n, _, hn⟩ ↦ ?_
  have hj0 : j < (0 : ℤ) := WithTop.coe_lt_coe.mp hj
  simp only [Nat.castOrderEmbedding_apply] at hn
  omega

/-! ### 1. Motzkin step-set parameters and small kernel branch -/

/-- Minimum negative step depth `c = 1` for `motzkinStepSet = {-1, 0, 1}`. -/
theorem minStepDepth_motzkinStepSet : minStepDepth motzkinStepSet = 1 := by
  rw [minStepDepth_def]
  split_ifs with hne
  · have hmin : motzkinStepSet.min' hne = -1 := by
      refine le_antisymm (Finset.min'_le motzkinStepSet (-1 : ℤ) (by simp))
        (Finset.le_min' motzkinStepSet hne (-1 : ℤ) fun s hs ↦ ?_)
      rcases (mem_motzkinStepSet s).mp hs with rfl | rfl | rfl <;> omega
    rw [hmin]; decide
  · exact absurd ⟨-1, by simp⟩ hne

/-- Maximum positive step height `d = 1` for `motzkinStepSet = {-1, 0, 1}`. -/
theorem maxStepHeight_motzkinStepSet : maxStepHeight motzkinStepSet = 1 := by
  rw [maxStepHeight_def]
  split_ifs with hne
  · have hmax : motzkinStepSet.max' hne = 1 := by
      refine le_antisymm (Finset.max'_le motzkinStepSet hne (1 : ℤ) fun s hs ↦ ?_)
        (Finset.le_max' motzkinStepSet (1 : ℤ) (by simp))
      rcases (mem_motzkinStepSet s).mp hs with rfl | rfl | rfl <;> omega
    rw [hmax]; decide
  · exact absurd ⟨1, by simp⟩ hne

/-- Shifted characteristic polynomial `u P(u) = 1 + u + u²` for `motzkinStepSet`. -/
theorem shiftedCharPoly_motzkinStepSet (R : Type*) [CommSemiring R] :
    shiftedCharPoly R motzkinStepSet 1 = 1 + Polynomial.X + Polynomial.X ^ 2 := by
  rw [shiftedCharPoly_def, motzkinStepSet_def,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [show (-1 + (1 : ℕ) : ℤ).toNat = 0 by decide,
    show (0 + (1 : ℕ) : ℤ).toNat = 1 by decide,
    show (1 + (1 : ℕ) : ℤ).toNat = 2 by decide]
  simp [add_assoc]

/-- Cleared kernel series polynomial `u - z (1 + u + u²)` for `motzkinStepSet`. -/
theorem kernelSeriesPoly_motzkinStepSet (R : Type*) [CommRing R] :
    kernelSeriesPoly R motzkinStepSet 1 =
      Polynomial.X - Polynomial.C PowerSeries.X * (1 + Polynomial.X + Polynomial.X ^ 2) := by
  rw [kernelSeriesPoly_def, pow_one, shiftedCharPoly_motzkinStepSet]
  simp

/-- Formal bivariate kernel factor `u - z (1 + u + u²)` in `R[u]⟦z⟧` for `motzkinStepSet`. -/
theorem kernelPowerSeries_motzkinStepSet (R : Type*) [CommRing R] :
    kernelPowerSeries R motzkinStepSet 1 =
      PowerSeries.C Polynomial.X -
        PowerSeries.X * PowerSeries.C (1 + Polynomial.X + Polynomial.X ^ 2) := by
  rw [kernelPowerSeries_def, pow_one, shiftedCharPoly_motzkinStepSet]

/-- Cleared kernel polynomial `u - z (1 + u + u²)` over `TauCeti.puiseuxField K`. -/
theorem kernelPoly_motzkinStepSet (K : Type*) [Field K] :
    kernelPoly K motzkinStepSet 1 =
      Polynomial.X -
        Polynomial.C (TauCeti.puiseuxField.single K 1 1) *
          (1 + Polynomial.X + Polynomial.X ^ 2) := by
  rw [kernelPoly_def, pow_one, shiftedCharPoly_motzkinStepSet]
  simp

/-- The small branch `u₁(z) = z M(z)` satisfies `z u₁² + (z - 1) u₁ + z = 0`. -/
theorem motzkinSmallBranch_quadratic_eq (R : Type*) [CommRing R] :
    let u₁ : R⟦X⟧ := PowerSeries.X * PowerSeries.motzkinSeries R
    PowerSeries.X * u₁ ^ 2 + (PowerSeries.X - 1) * u₁ + PowerSeries.X = 0 := by
  intro u₁
  have hM := PowerSeries.motzkinSeries_eq R
  dsimp [u₁]
  linear_combination PowerSeries.X * hM

/-- The small branch `u₁(z) = z M(z)` satisfies `u₁ - z (1 + u₁ + u₁²) = 0`. -/
theorem motzkinSmallBranch_kernel_eq (R : Type*) [CommRing R] :
    let u₁ : R⟦X⟧ := PowerSeries.X * PowerSeries.motzkinSeries R
    u₁ - PowerSeries.X * (1 + u₁ + u₁ ^ 2) = 0 := by
  intro u₁
  linear_combination -(motzkinSmallBranch_quadratic_eq R)

/-- Radical identity `2 z u₁(z) = 1 - z - √(1 - 2z - 3z²)` for the Motzkin small branch. -/
theorem two_mul_X_mul_motzkinSmallBranch (R : Type*) [CommRing R] [Invertible (2 : R)] :
    let u₁ : R⟦X⟧ := PowerSeries.X * PowerSeries.motzkinSeries R
    2 * PowerSeries.X * u₁ =
      1 - PowerSeries.X - PowerSeries.posSqrt (PowerSeries.motzkinDiscriminant R) := by
  intro u₁
  dsimp [u₁]
  rw [← mul_assoc (2 * PowerSeries.X), mul_assoc (2 : R⟦X⟧) PowerSeries.X PowerSeries.X, ← sq,
    PowerSeries.two_mul_X_sq_mul_motzkinSeries_eq_sub_posSqrt]

/-- Over an algebraically closed field of characteristic zero, `u₁(z) = z M(z)` is the unique
small root of the Motzkin kernel polynomial. -/
theorem smallKernelRoots_motzkinStepSet (K : Type*) [Field K] [IsAlgClosed K] [CharZero K] :
    smallKernelRoots K motzkinStepSet 1 =
      {puiseuxOfPowerSeries K (PowerSeries.X * PowerSeries.motzkinSeries K)} := by
  set u₁ : K⟦X⟧ := PowerSeries.X * PowerSeries.motzkinSeries K
  set α : TauCeti.puiseuxField K := puiseuxOfPowerSeries K u₁
  have hne : kernelPoly K motzkinStepSet 1 ≠ 0 := by
    rw [← minStepDepth_motzkinStepSet]
    exact kernelPoly_ne_zero exists_neg_mem_motzkinStepSet exists_pos_mem_motzkinStepSet
  have heval : (kernelPoly K motzkinStepSet 1).eval α = 0 := by
    rw [kernelPoly_motzkinStepSet, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_X, ← puiseuxOfPowerSeries_X K]
    have hmap := congrArg (puiseuxOfPowerSeries K) (motzkinSmallBranch_kernel_eq K)
    simpa [u₁, α] using hmap
  have hval : (0 : WithTop ℚ) < TauCeti.puiseuxField.addVal K α := by
    have hmul : α = TauCeti.puiseuxField.single K 1 1 *
        puiseuxOfPowerSeries K (PowerSeries.motzkinSeries K) := by
      simp [α, u₁, map_mul, puiseuxOfPowerSeries_X]
    rw [hmul, AddValuation.map_mul, TauCeti.puiseuxField.addVal_single 1 one_ne_zero]
    have hM := addVal_puiseuxOfPowerSeries_nonneg (PowerSeries.motzkinSeries K)
    cases hv : TauCeti.puiseuxField.addVal K (puiseuxOfPowerSeries K (PowerSeries.motzkinSeries K))
    · simp
    · rw [hv, ← WithTop.coe_zero, WithTop.coe_le_coe] at hM
      rw [← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_lt_coe]
      linarith
  have hmem : α ∈ smallKernelRoots K motzkinStepSet 1 :=
    mem_smallKernelRoots.mpr ⟨Polynomial.mem_roots'.mpr ⟨hne, heval⟩, hval⟩
  have hcard : (smallKernelRoots K motzkinStepSet 1).card = 1 := by
    have hgf := (gf_meanders_excursions K motzkinStepSet exists_neg_mem_motzkinStepSet
      exists_pos_mem_motzkinStepSet).1.1
    rwa [minStepDepth_motzkinStepSet] at hgf
  obtain ⟨β, hβ⟩ := Multiset.card_eq_one.mp hcard
  rw [hβ, Multiset.mem_singleton] at hmem
  rw [hβ, hmem]

/-- Explicit linear factorization `N(z, u) = u - z M(z)` of the Motzkin meander numerator. -/
theorem meanderNumeratorPoly_motzkinStepSet (R : Type*) [CommRing R] :
    meanderNumeratorPoly R motzkinStepSet 1 =
      Polynomial.X - Polynomial.C (PowerSeries.X * PowerSeries.motzkinSeries R) := by
  ext i
  rcases i with _ | _ | i
  · rw [coeff_zero_meanderNumeratorPoly le_rfl (by simp) forall_mem_motzkinStepSet_ge,
      excursionSeries_motzkin, Polynomial.coeff_sub, Polynomial.coeff_X_zero,
      Polynomial.coeff_C_zero, zero_sub, neg_mul]
  · rw [meanderNumeratorPoly_def, pow_one, Finset.sum_range_one, Polynomial.coeff_add,
      Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_monomial,
      Finsupp.single_apply, ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega),
      add_zero, sub_zero]
  · rw [meanderNumeratorPoly_def, pow_one, Finset.sum_range_one, Polynomial.coeff_add,
      Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_monomial,
      Finsupp.single_apply, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), add_zero, sub_zero]

/-! ### 2. `cor:motzkin_meanders`, `eq:motzkin_meanders_animals`, and `cor:motzkin_excursions` -/

/-- Cleared bivariate identity `(u - z(1 + u + u²)) M_M(z, u) = u - z M(z)` in `R[u]⟦z⟧`. -/
theorem kernelPowerSeries_mul_meanderBivarSeries_motzkin (R : Type*) [CommRing R] :
    kernelPowerSeries R motzkinStepSet 1 * meanderBivarSeries R motzkinStepSet =
      PowerSeries.C Polynomial.X -
        PowerSeries.X * (PowerSeries.motzkinSeries R).map Polynomial.C := by
  rw [kernelPowerSeries_mul_meanderBivarSeries,
    ← seriesOfPolyPowerSeries_meanderNumeratorPoly forall_mem_motzkinStepSet_ge,
    meanderNumeratorPoly_motzkinStepSet, map_sub]
  have hX : seriesOfPolyPowerSeries R Polynomial.X = PowerSeries.C Polynomial.X := by
    simp [seriesOfPolyPowerSeries_def]
  have hC : seriesOfPolyPowerSeries R (Polynomial.C (PowerSeries.X * PowerSeries.motzkinSeries R)) =
      PowerSeries.X * (PowerSeries.motzkinSeries R).map Polynomial.C := by
    simp [seriesOfPolyPowerSeries_def]
  rw [hX, hC]

/-- **Corollary (`cor:motzkin_meanders`, bivariate radical form, `arXiv_v2.tex` L185):**
`2z (u - z(1 + u + u²)) M_M(z, u) = 2zu + z - 1 + √(1 - 2z - 3z²)`. -/
theorem cor_motzkin_meanders_bivar_eq (R : Type*) [CommRing R] [Invertible (2 : R)] :
    2 * PowerSeries.X * kernelPowerSeries R motzkinStepSet 1 *
        meanderBivarSeries R motzkinStepSet =
      2 * PowerSeries.X * PowerSeries.C Polynomial.X + PowerSeries.X - 1 +
        (PowerSeries.posSqrt (PowerSeries.motzkinDiscriminant R)).map Polynomial.C := by
  have hrel := congrArg (2 * PowerSeries.X * ·)
    (kernelPowerSeries_mul_meanderBivarSeries_motzkin R)
  have hsqrt := congrArg (PowerSeries.map (Polynomial.C (R := R)))
    (PowerSeries.two_mul_X_sq_mul_motzkinSeries_eq_sub_posSqrt R)
  simp only [map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.map_X] at hsqrt
  linear_combination hrel - hsqrt

/-- **Corollary (`cor:motzkin_meanders`, `RatFunc` small-root form):**
`M_M(z, u) = (u - u₁(z)) / (u - z (1 + u + u²))` in `RatFunc (TauCeti.puiseuxField K)`. -/
theorem meanderRatFunc_motzkinStepSet (K : Type*) [Field K] [IsAlgClosed K] [CharZero K] :
    let z := TauCeti.puiseuxField.single K 1 1
    let u₁ := puiseuxOfPowerSeries K (PowerSeries.X * PowerSeries.motzkinSeries K)
    meanderRatFunc K motzkinStepSet =
      (RatFunc.X - RatFunc.C u₁) / (RatFunc.X - RatFunc.C z * (1 + RatFunc.X + RatFunc.X ^ 2)) := by
  intro z u₁
  have hgf := (gf_meanders_excursions K motzkinStepSet exists_neg_mem_motzkinStepSet
    exists_pos_mem_motzkinStepSet).2.2.1.1
  rw [minStepDepth_motzkinStepSet, smallKernelRoots_motzkinStepSet] at hgf
  rw [hgf, Multiset.map_singleton, Multiset.prod_singleton, kernelPoly_motzkinStepSet]
  simp [z, u₁]

/-- **Corollary (`cor:motzkin_meanders`, `RatFunc` radical form):**
`M_M(z, u) = (2zu + z - 1 + √(1 - 2z - 3z²)) / (2z (u - z (1 + u + u²)))`. -/
theorem meanderRatFunc_motzkinStepSet_posSqrt (K : Type*) [Field K] [IsAlgClosed K]
    [CharZero K] :
    let z := TauCeti.puiseuxField.single K 1 1
    let s := puiseuxOfPowerSeries K (PowerSeries.posSqrt (PowerSeries.motzkinDiscriminant K))
    meanderRatFunc K motzkinStepSet =
      (2 * RatFunc.C z * RatFunc.X + RatFunc.C z - 1 + RatFunc.C s) /
        (2 * RatFunc.C z * (RatFunc.X - RatFunc.C z * (1 + RatFunc.X + RatFunc.X ^ 2))) := by
  intro z s
  rw [meanderRatFunc_motzkinStepSet]
  have hz : RatFunc.C z ≠ 0 := by simp [z]
  have h2z : (2 : RatFunc (TauCeti.puiseuxField K)) * RatFunc.C z ≠ 0 := by
    exact mul_ne_zero (by norm_num) hz
  have hsqrt : 2 * z * puiseuxOfPowerSeries K (PowerSeries.X * PowerSeries.motzkinSeries K) =
      1 - z - s := by
    have h := congrArg (puiseuxOfPowerSeries K) (two_mul_X_mul_motzkinSmallBranch K)
    simpa [z, s, map_ofNat] using h
  have hC : 2 * RatFunc.C z *
      RatFunc.C (puiseuxOfPowerSeries K (PowerSeries.X * PowerSeries.motzkinSeries K)) =
      1 - RatFunc.C z - RatFunc.C s := by
    rw [← map_ofNat RatFunc.C 2, ← map_mul, ← map_mul, hsqrt, map_sub, map_sub, map_one]
  have hker_ne : (RatFunc.X - RatFunc.C z * (1 + RatFunc.X + RatFunc.X ^ 2) :
      RatFunc (TauCeti.puiseuxField K)) ≠ 0 := by
    have heq : (RatFunc.X - RatFunc.C z * (1 + RatFunc.X + RatFunc.X ^ 2) :
        RatFunc (TauCeti.puiseuxField K)) =
        algebraMap (Polynomial (TauCeti.puiseuxField K)) _ (kernelPoly K motzkinStepSet 1) := by
      rw [kernelPoly_motzkinStepSet]; simp [z]
    rw [heq]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (by
      rw [← minStepDepth_motzkinStepSet]
      exact kernelPoly_ne_zero exists_neg_mem_motzkinStepSet exists_pos_mem_motzkinStepSet)
  rw [div_eq_div_iff hker_ne (mul_ne_zero h2z hker_ne)]
  linear_combination
    -(RatFunc.X - RatFunc.C z * (1 + RatFunc.X + RatFunc.X ^ 2)) * hC

/-- **Corollary (`cor:motzkin_meanders`, total meanders, `arXiv_v2.tex` L189):**
`(6z² - 2z) M_M(z, 1) = 1 - 3z - √(1 - 2z - 3z²)`. -/
theorem cor_motzkin_meanders_total_eq (R : Type*) [CommRing R] [Invertible (2 : R)] :
    (6 * PowerSeries.X ^ 2 - 2 * PowerSeries.X) * meanderTotalSeries R motzkinStepSet =
      1 - 3 * PowerSeries.X - PowerSeries.posSqrt (PowerSeries.motzkinDiscriminant R) := by
  have h1 := one_sub_three_mul_X_mul_meanderTotalSeries R
  have h2 := PowerSeries.two_mul_X_sq_mul_motzkinSeries_eq_sub_posSqrt R
  linear_combination (-2 * PowerSeries.X) * h1 + h2

/-- **Equation (`eq:motzkin_meanders_animals`, `arXiv_v2.tex` L459):**
`(1 - z E_M(z)) M_M(z, 1) = E_M(z)` over any commutative ring `R`. -/
theorem one_sub_X_mul_motzkinSeries_mul_meanderTotalSeries (R : Type*) [CommRing R] :
    (1 - PowerSeries.X * PowerSeries.motzkinSeries R) * meanderTotalSeries R motzkinStepSet =
      PowerSeries.motzkinSeries R := by
  have hunit : IsUnit (1 - 3 * PowerSeries.X : R⟦X⟧) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  refine hunit.mul_left_cancel ?_
  have htot := one_sub_three_mul_X_mul_meanderTotalSeries R
  have hM := PowerSeries.motzkinSeries_eq R
  calc
    (1 - 3 * PowerSeries.X) *
        ((1 - PowerSeries.X * PowerSeries.motzkinSeries R) *
          meanderTotalSeries R motzkinStepSet)
        = (1 - PowerSeries.X * PowerSeries.motzkinSeries R) *
            ((1 - 3 * PowerSeries.X) * meanderTotalSeries R motzkinStepSet) := by ring
    _ = (1 - PowerSeries.X * PowerSeries.motzkinSeries R) ^ 2 := by rw [htot, sq]
    _ = (1 - 3 * PowerSeries.X) * PowerSeries.motzkinSeries R := by linear_combination hM

/-- Linear recurrence for Motzkin meander counts: `m_{n+1} + M_n = 3 m_n`. -/
theorem card_meander_motzkin_succ (n : ℕ) :
    Fintype.card (Meander motzkinStepSet (n + 1)) + Nat.motzkin n =
      3 * Fintype.card (Meander motzkinStepSet n) := by
  have h := congrArg (PowerSeries.coeff (n + 1)) (one_sub_three_mul_X_mul_meanderTotalSeries ℤ)
  have h3 : (3 : ℤ⟦X⟧) = PowerSeries.C 3 := (map_ofNat (PowerSeries.C (R := ℤ)) 3).symm
  rw [sub_mul, one_mul, h3, mul_assoc, map_sub, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_one, ite_eq_right_iff.mpr (by omega), zero_sub,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
    coeff_meanderTotalSeries, coeff_meanderTotalSeries, PowerSeries.coeff_motzkinSeries] at h
  omega

/-- Number of Motzkin meanders of length `0` is `1`. -/
theorem card_meander_motzkin_zero : Fintype.card (Meander motzkinStepSet 0) = 1 := by
  have h := congrArg (PowerSeries.coeff 0) (one_sub_three_mul_X_mul_meanderTotalSeries ℤ)
  have h3 : (3 : ℤ⟦X⟧) = PowerSeries.C 3 := (map_ofNat (PowerSeries.C (R := ℤ)) 3).symm
  rw [sub_mul, one_mul, h3, mul_assoc, map_sub, map_sub, PowerSeries.coeff_C_mul] at h
  simp only [PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero,
    PowerSeries.coeff_zero_eq_constantCoeff, map_one, coeff_meanderTotalSeries] at h
  omega

private theorem motzkin_seven : Nat.motzkin 7 = 127 := by
  rw [Nat.motzkin_add_two 5, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.motzkin_zero, Nat.motzkin_one, Nat.motzkin_two, Nat.motzkin_three,
    Nat.motzkin_four, Nat.motzkin_five, Nat.motzkin_six]
  norm_num

/-- Initial counts of Motzkin meanders (`n = 0..7`, `OEIS A005773`):
`1, 2, 5, 13, 35, 96, 267, 750`. -/
theorem card_meander_motzkin_initial :
    Fintype.card (Meander motzkinStepSet 0) = 1 ∧
      Fintype.card (Meander motzkinStepSet 1) = 2 ∧
      Fintype.card (Meander motzkinStepSet 2) = 5 ∧
      Fintype.card (Meander motzkinStepSet 3) = 13 ∧
      Fintype.card (Meander motzkinStepSet 4) = 35 ∧
      Fintype.card (Meander motzkinStepSet 5) = 96 ∧
      Fintype.card (Meander motzkinStepSet 6) = 267 ∧
      Fintype.card (Meander motzkinStepSet 7) = 750 := by
  have c0 : Fintype.card (Meander motzkinStepSet 0) = 1 := card_meander_motzkin_zero
  have c1 : Fintype.card (Meander motzkinStepSet 1) = 2 := by
    have h := card_meander_motzkin_succ 0
    rw [show (0 + 1 : ℕ) = 1 from rfl, c0, Nat.motzkin_zero] at h; omega
  have c2 : Fintype.card (Meander motzkinStepSet 2) = 5 := by
    have h := card_meander_motzkin_succ 1
    rw [show (1 + 1 : ℕ) = 2 from rfl, c1, Nat.motzkin_one] at h; omega
  have c3 : Fintype.card (Meander motzkinStepSet 3) = 13 := by
    have h := card_meander_motzkin_succ 2
    rw [show (2 + 1 : ℕ) = 3 from rfl, c2, Nat.motzkin_two] at h; omega
  have c4 : Fintype.card (Meander motzkinStepSet 4) = 35 := by
    have h := card_meander_motzkin_succ 3
    rw [show (3 + 1 : ℕ) = 4 from rfl, c3, Nat.motzkin_three] at h; omega
  have c5 : Fintype.card (Meander motzkinStepSet 5) = 96 := by
    have h := card_meander_motzkin_succ 4
    rw [show (4 + 1 : ℕ) = 5 from rfl, c4, Nat.motzkin_four] at h; omega
  have c6 : Fintype.card (Meander motzkinStepSet 6) = 267 := by
    have h := card_meander_motzkin_succ 5
    rw [show (5 + 1 : ℕ) = 6 from rfl, c5, Nat.motzkin_five] at h; omega
  have c7 : Fintype.card (Meander motzkinStepSet 7) = 750 := by
    have h := card_meander_motzkin_succ 6
    rw [show (6 + 1 : ℕ) = 7 from rfl, c6, Nat.motzkin_six] at h; omega
  exact ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩

/-- Initial coefficients of `meanderTotalSeries R motzkinStepSet` (`n = 0..7`):
`1, 2, 5, 13, 35, 96, 267, 750`. -/
theorem meanderTotalSeries_motzkin_initial_coeffs (R : Type*) [CommSemiring R] :
    PowerSeries.coeff 0 (meanderTotalSeries R motzkinStepSet) = 1 ∧
      PowerSeries.coeff 1 (meanderTotalSeries R motzkinStepSet) = 2 ∧
      PowerSeries.coeff 2 (meanderTotalSeries R motzkinStepSet) = 5 ∧
      PowerSeries.coeff 3 (meanderTotalSeries R motzkinStepSet) = 13 ∧
      PowerSeries.coeff 4 (meanderTotalSeries R motzkinStepSet) = 35 ∧
      PowerSeries.coeff 5 (meanderTotalSeries R motzkinStepSet) = 96 ∧
      PowerSeries.coeff 6 (meanderTotalSeries R motzkinStepSet) = 267 ∧
      PowerSeries.coeff 7 (meanderTotalSeries R motzkinStepSet) = 750 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := card_meander_motzkin_initial
  simp only [coeff_meanderTotalSeries, h0, h1, h2, h3, h4, h5, h6, h7]
  norm_num

/-- **Corollary (`cor:motzkin_excursions`, `arXiv_v2.tex` L218):**
`2z² E_M(z, 1) = 1 - z - √(1 - 2z - 3z²)`. -/
theorem cor_motzkin_excursions_eq (R : Type*) [CommRing R] [Invertible (2 : R)] :
    2 * PowerSeries.X ^ 2 * excursionSeries R motzkinStepSet =
      1 - PowerSeries.X - PowerSeries.posSqrt (PowerSeries.motzkinDiscriminant R) := by
  rw [excursionSeries_motzkin, PowerSeries.two_mul_X_sq_mul_motzkinSeries_eq_sub_posSqrt]

/-- **Corollary (`cor:motzkin_excursions`, `u₁ / z` form in `TauCeti.puiseuxField K`):** -/
theorem puiseuxOfPowerSeries_excursionSeries_motzkin (K : Type*) [Field K] :
    puiseuxOfPowerSeries K (excursionSeries K motzkinStepSet) =
      puiseuxOfPowerSeries K (PowerSeries.X * PowerSeries.motzkinSeries K) /
        TauCeti.puiseuxField.single K 1 1 := by
  rw [excursionSeries_motzkin, map_mul, puiseuxOfPowerSeries_X,
    mul_div_cancel_left₀ _ (by simp [TauCeti.puiseuxField.single_eq_zero_iff])]

/-- Initial coefficients of `excursionSeries R motzkinStepSet` (`n = 0..7`, `OEIS A001006`):
`1, 1, 2, 4, 9, 21, 51, 127`. -/
theorem excursionSeries_motzkin_initial_coeffs (R : Type*) [CommSemiring R] :
    PowerSeries.coeff 0 (excursionSeries R motzkinStepSet) = 1 ∧
      PowerSeries.coeff 1 (excursionSeries R motzkinStepSet) = 1 ∧
      PowerSeries.coeff 2 (excursionSeries R motzkinStepSet) = 2 ∧
      PowerSeries.coeff 3 (excursionSeries R motzkinStepSet) = 4 ∧
      PowerSeries.coeff 4 (excursionSeries R motzkinStepSet) = 9 ∧
      PowerSeries.coeff 5 (excursionSeries R motzkinStepSet) = 21 ∧
      PowerSeries.coeff 6 (excursionSeries R motzkinStepSet) = 51 ∧
      PowerSeries.coeff 7 (excursionSeries R motzkinStepSet) = 127 := by
  simp only [excursionSeries_motzkin, PowerSeries.coeff_motzkinSeries,
    Nat.motzkin_zero, Nat.motzkin_one, Nat.motzkin_two, Nat.motzkin_three,
    Nat.motzkin_four, Nat.motzkin_five, Nat.motzkin_six, motzkin_seven]
  norm_num

/-! ### 3. Corollary 17 (`ex:motzkin_excursions`): Motzkin excursions with catastrophes -/

/-- Corrected cleared equation for `catEndSeries` (`D(z)`):
`(1 + (u₁(z) - 4) z) D(z) = 1 - 3z`. -/
theorem one_add_u₁_sub_four_mul_X_mul_catEndSeries (R : Type*) [CommRing R] :
    (1 + (PowerSeries.X * PowerSeries.motzkinSeries R - 4) * PowerSeries.X) *
        catEndSeries R motzkinStepSet = 1 - 3 * PowerSeries.X := by
  have hQ : (1 - 3 * PowerSeries.X) * (1 - singleCatEndSeries R motzkinStepSet) =
      1 + (PowerSeries.X * PowerSeries.motzkinSeries R - 4) * PowerSeries.X := by
    rw [singleCatEndSeries_eq]
    linear_combination -(PowerSeries.X * one_sub_three_mul_X_mul_meanderTotalSeries R)
  rw [← hQ, mul_assoc, one_sub_singleCatEndSeries_mul_catEndSeries, mul_one]

/-- **Corollary 17 (`ex:motzkin_excursions`, `u₁`-form, `arXiv_v2.tex` L394):**
`(1 + (u₁(z) - 4) z) z E_cat(z) = u₁(z) (1 - 3z)`. -/
theorem ex_motzkin_excursions_u₁_eq (R : Type*) [CommRing R] :
    (1 + (PowerSeries.X * PowerSeries.motzkinSeries R - 4) * PowerSeries.X) * PowerSeries.X *
        catExcursionSeries R motzkinStepSet =
      (PowerSeries.X * PowerSeries.motzkinSeries R) * (1 - 3 * PowerSeries.X) := by
  rw [catExcursionSeries_eq, excursionSeries_motzkin]
  calc
    (1 + (PowerSeries.X * PowerSeries.motzkinSeries R - 4) * PowerSeries.X) * PowerSeries.X *
        (catEndSeries R motzkinStepSet * PowerSeries.motzkinSeries R)
        = (PowerSeries.X * PowerSeries.motzkinSeries R) *
            ((1 + (PowerSeries.X * PowerSeries.motzkinSeries R - 4) * PowerSeries.X) *
              catEndSeries R motzkinStepSet) := by ring
    _ = (PowerSeries.X * PowerSeries.motzkinSeries R) * (1 - 3 * PowerSeries.X) := by
        rw [one_add_u₁_sub_four_mul_X_mul_catEndSeries]

private theorem catExcursion_linear_alg {A : Type*} [CommRing A] {z M E_cat : A}
    (hM : z ^ 2 * M ^ 2 + z * M + 1 = M)
    (hE : (1 + (z * M - 4) * z) * z * E_cat = (z * M) * (1 - 3 * z)) :
    (1 - 3 * z) * (z * ((2 - 7 * z) * E_cat)) =
      (1 - 3 * z) * (z * (1 + (1 - 4 * z) * M)) := by
  linear_combination (2 - 5 * z - z ^ 2 * M) * hE + (z ^ 3 * E_cat - z * (1 - 3 * z)) * hM

/-- Linear recurrence identity `(2 - 7z) E_cat(z) = 1 + (1 - 4z) M(z)` over any commutative ring
`R`. -/
theorem two_sub_seven_mul_X_mul_catExcursionSeries (R : Type*) [CommRing R] :
    (2 - 7 * PowerSeries.X) * catExcursionSeries R motzkinStepSet =
      1 + (1 - 4 * PowerSeries.X) * PowerSeries.motzkinSeries R := by
  have heq := catExcursion_linear_alg (PowerSeries.motzkinSeries_eq R)
    (ex_motzkin_excursions_u₁_eq R)
  have hunit : IsUnit (1 - 3 * PowerSeries.X : R⟦X⟧) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  have hcancel := hunit.mul_left_cancel heq
  have hpow :
      (PowerSeries.X ^ 1 : R⟦X⟧) *
          ((2 - 7 * PowerSeries.X) * catExcursionSeries R motzkinStepSet) =
        (PowerSeries.X ^ 1 : R⟦X⟧) *
          (1 + (1 - 4 * PowerSeries.X) * PowerSeries.motzkinSeries R) := by
    simpa only [pow_one] using hcancel
  exact eq_of_X_pow_mul_eq (m := 1) hpow

/-- **Corollary 17 (`ex:motzkin_excursions`, cleared radical form):**
`2z² (2 - 7z) E_cat(z) = (1 - 2z)(1 - 3z) - (1 - 4z) √(1 - 2z - 3z²)`. -/
theorem ex_motzkin_excursions_radical_eq (R : Type*) [CommRing R] [Invertible (2 : R)] :
    2 * PowerSeries.X ^ 2 * (2 - 7 * PowerSeries.X) * catExcursionSeries R motzkinStepSet =
      (1 - 2 * PowerSeries.X) * (1 - 3 * PowerSeries.X) -
        (1 - 4 * PowerSeries.X) * PowerSeries.posSqrt (PowerSeries.motzkinDiscriminant R) := by
  have h1 := congrArg (2 * PowerSeries.X ^ 2 * ·) (two_sub_seven_mul_X_mul_catExcursionSeries R)
  have h2 := PowerSeries.two_mul_X_sq_mul_motzkinSeries_eq_sub_posSqrt R
  linear_combination h1 + (1 - 4 * PowerSeries.X) * h2

private theorem two_mul_card_motzkinCatExcursion_succ (n : ℕ) :
    2 * Fintype.card (MotzkinCatExcursion (n + 1)) -
        7 * (Fintype.card (MotzkinCatExcursion n) : ℤ) =
      (Nat.motzkin (n + 1) : ℤ) - 4 * (Nat.motzkin n : ℤ) := by
  have h := congrArg (PowerSeries.coeff (n + 1)) (two_sub_seven_mul_X_mul_catExcursionSeries ℤ)
  have h2 : (2 : ℤ⟦X⟧) = PowerSeries.C 2 := (map_ofNat (PowerSeries.C (R := ℤ)) 2).symm
  have h4 : (4 : ℤ⟦X⟧) = PowerSeries.C 4 := (map_ofNat (PowerSeries.C (R := ℤ)) 4).symm
  have h7 : (7 : ℤ⟦X⟧) = PowerSeries.C 7 := (map_ofNat (PowerSeries.C (R := ℤ)) 7).symm
  rw [sub_mul, h2, h7, mul_assoc (PowerSeries.C 7), map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, coeff_catExcursionSeries,
    coeff_catExcursionSeries] at h
  rw [map_add, sub_mul, one_mul, h4, mul_assoc (PowerSeries.C 4), map_sub,
    PowerSeries.coeff_one, ite_eq_right_iff.mpr (by omega), zero_add,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_motzkinSeries,
    PowerSeries.coeff_motzkinSeries] at h
  exact h

/-- Number of Motzkin excursions with catastrophes of length `0` is `1`. -/
theorem card_motzkinCatExcursion_zero : Fintype.card (MotzkinCatExcursion 0) = 1 :=
  Fintype.card_eq_one_iff.mpr ⟨.nil 0, fun w ↦ by cases w; rfl⟩

/-- Initial counts of Motzkin excursions with catastrophes (`n = 0..7`, `OEIS A059712`):
`1, 2, 6, 19, 63, 213, 729, 2513`. -/
theorem card_motzkinCatExcursion_initial :
    Fintype.card (MotzkinCatExcursion 0) = 1 ∧
      Fintype.card (MotzkinCatExcursion 1) = 2 ∧
      Fintype.card (MotzkinCatExcursion 2) = 6 ∧
      Fintype.card (MotzkinCatExcursion 3) = 19 ∧
      Fintype.card (MotzkinCatExcursion 4) = 63 ∧
      Fintype.card (MotzkinCatExcursion 5) = 213 ∧
      Fintype.card (MotzkinCatExcursion 6) = 729 ∧
      Fintype.card (MotzkinCatExcursion 7) = 2513 := by
  have e0 : Fintype.card (MotzkinCatExcursion 0) = 1 := card_motzkinCatExcursion_zero
  have e1 : Fintype.card (MotzkinCatExcursion 1) = 2 := by
    have h := two_mul_card_motzkinCatExcursion_succ 0
    rw [show (0 + 1 : ℕ) = 1 from rfl, e0, Nat.motzkin_zero, Nat.motzkin_one] at h; omega
  have e2 : Fintype.card (MotzkinCatExcursion 2) = 6 := by
    have h := two_mul_card_motzkinCatExcursion_succ 1
    rw [show (1 + 1 : ℕ) = 2 from rfl, e1, Nat.motzkin_one, Nat.motzkin_two] at h; omega
  have e3 : Fintype.card (MotzkinCatExcursion 3) = 19 := by
    have h := two_mul_card_motzkinCatExcursion_succ 2
    rw [show (2 + 1 : ℕ) = 3 from rfl, e2, Nat.motzkin_two, Nat.motzkin_three] at h; omega
  have e4 : Fintype.card (MotzkinCatExcursion 4) = 63 := by
    have h := two_mul_card_motzkinCatExcursion_succ 3
    rw [show (3 + 1 : ℕ) = 4 from rfl, e3, Nat.motzkin_three, Nat.motzkin_four] at h; omega
  have e5 : Fintype.card (MotzkinCatExcursion 5) = 213 := by
    have h := two_mul_card_motzkinCatExcursion_succ 4
    rw [show (4 + 1 : ℕ) = 5 from rfl, e4, Nat.motzkin_four, Nat.motzkin_five] at h; omega
  have e6 : Fintype.card (MotzkinCatExcursion 6) = 729 := by
    have h := two_mul_card_motzkinCatExcursion_succ 5
    rw [show (5 + 1 : ℕ) = 6 from rfl, e5, Nat.motzkin_five, Nat.motzkin_six] at h; omega
  have e7 : Fintype.card (MotzkinCatExcursion 7) = 2513 := by
    have h := two_mul_card_motzkinCatExcursion_succ 6
    rw [show (6 + 1 : ℕ) = 7 from rfl, e6, Nat.motzkin_six, motzkin_seven] at h; omega
  exact ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩

/-- Initial coefficients of `catExcursionSeries R motzkinStepSet` (`n = 0..7`, `OEIS A059712`):
`1, 2, 6, 19, 63, 213, 729, 2513`. -/
theorem catExcursionSeries_motzkin_initial_coeffs (R : Type*) [CommSemiring R] :
    PowerSeries.coeff 0 (catExcursionSeries R motzkinStepSet) = 1 ∧
      PowerSeries.coeff 1 (catExcursionSeries R motzkinStepSet) = 2 ∧
      PowerSeries.coeff 2 (catExcursionSeries R motzkinStepSet) = 6 ∧
      PowerSeries.coeff 3 (catExcursionSeries R motzkinStepSet) = 19 ∧
      PowerSeries.coeff 4 (catExcursionSeries R motzkinStepSet) = 63 ∧
      PowerSeries.coeff 5 (catExcursionSeries R motzkinStepSet) = 213 ∧
      PowerSeries.coeff 6 (catExcursionSeries R motzkinStepSet) = 729 ∧
      PowerSeries.coeff 7 (catExcursionSeries R motzkinStepSet) = 2513 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := card_motzkinCatExcursion_initial
  simp only [coeff_catExcursionSeries, h0, h1, h2, h3, h4, h5, h6, h7]
  norm_num

/-! ### 4. Source discrepancy counterexamples (`arXiv_v2.tex`) -/

private theorem coeff_one_sqrt_motzkinDiscriminant_int {sqrtΔ : ℤ⟦X⟧}
    (hsq : sqrtΔ ^ 2 = PowerSeries.motzkinDiscriminant ℤ)
    (hc0 : PowerSeries.constantCoeff sqrtΔ = 1) :
    PowerSeries.coeff 1 sqrtΔ = -1 := by
  have h1 := congrArg (PowerSeries.coeff 1) hsq
  have hant : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
  rw [sq, PowerSeries.coeff_mul, hant, Finset.sum_insert (by decide), Finset.sum_singleton,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, hc0, one_mul, mul_one,
    PowerSeries.coeff_one_motzkinDiscriminant] at h1
  dsimp only at h1
  omega

/-- **Counterexample for `cor:motzkin_meanders` at `u = 1` (`arXiv_v2.tex` L185 & L206):**
evaluating the literal numerator `2z(u + 1) - 1 + √Δ` at `u = 1` yields `[z^1] = 3 ≠ 2 =`
`[z^1] (2z (1 - 3z) M_M(z, 1))` for every formal square root `√Δ` of `1 - 2z - 3z²` with
constant term `1` (in particular `1 - z - 2z² M(z)`). -/
theorem cor_motzkin_meanders_total_literal_false :
    (∃ sqrtΔ : ℤ⟦X⟧,
      sqrtΔ ^ 2 = PowerSeries.motzkinDiscriminant ℤ ∧ PowerSeries.constantCoeff sqrtΔ = 1) ∧
      ∀ sqrtΔ : ℤ⟦X⟧,
        sqrtΔ ^ 2 = PowerSeries.motzkinDiscriminant ℤ →
        PowerSeries.constantCoeff sqrtΔ = 1 →
        2 * PowerSeries.X * (1 - 3 * PowerSeries.X) * meanderTotalSeries ℤ motzkinStepSet ≠
          2 * PowerSeries.X * 2 - 1 + sqrtΔ := by
  refine ⟨⟨1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 * PowerSeries.motzkinSeries ℤ,
    PowerSeries.sq_one_sub_X_sub_two_mul_X_sq_mul_motzkinSeries ℤ, by simp⟩,
    fun sqrtΔ hsq hc0 heq ↦ ?_⟩
  have h1 := congrArg (PowerSeries.coeff 1) heq
  have htot := one_sub_three_mul_X_mul_meanderTotalSeries ℤ
  have h2 : (2 : ℤ⟦X⟧) = PowerSeries.C 2 := (map_ofNat (PowerSeries.C (R := ℤ)) 2).symm
  have hLHS : PowerSeries.coeff 1
      (2 * PowerSeries.X * (1 - 3 * PowerSeries.X) * meanderTotalSeries ℤ motzkinStepSet) = 2 := by
    rw [mul_assoc (2 * PowerSeries.X), htot, h2, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul]
    simp
  have h4 : (2 : ℤ⟦X⟧) * PowerSeries.X * 2 = PowerSeries.C 4 * PowerSeries.X := by
    rw [mul_right_comm, h2, ← map_mul]
    norm_num
  have hRHS : PowerSeries.coeff 1 (2 * PowerSeries.X * 2 - 1 + sqrtΔ) = 3 := by
    rw [map_add, map_sub, h4, PowerSeries.coeff_C_mul, PowerSeries.coeff_one_X, mul_one,
      PowerSeries.coeff_one, coeff_one_sqrt_motzkinDiscriminant_int hsq hc0]
    norm_num
  rw [hLHS, hRHS] at h1
  omega

/-- **Counterexample for `cor:motzkin_meanders` (`arXiv_v2.tex` L185 & L206):**
the literal numerator `2z(u + 1) - 1 + √Δ` disagrees with `2z (u - z(1 + u + u²)) M_M(z, u)` in
`ℤ[u]⟦z⟧` (and in `ℚ[u]⟦z⟧` with `PowerSeries.posSqrt`), failing at `u = 1`, `[z^1]`. -/
theorem cor_motzkin_meanders_bivar_literal_false :
    ∀ sqrtΔ : ℤ⟦X⟧,
      sqrtΔ ^ 2 = PowerSeries.motzkinDiscriminant ℤ →
      PowerSeries.constantCoeff sqrtΔ = 1 →
      2 * PowerSeries.X * kernelPowerSeries ℤ motzkinStepSet 1 *
          meanderBivarSeries ℤ motzkinStepSet ≠
        2 * PowerSeries.X * (PowerSeries.C Polynomial.X + 1) - 1 + sqrtΔ.map Polynomial.C := by
  intro sqrtΔ hsq hc0 heq
  have hev := congrArg (PowerSeries.map (Polynomial.evalRingHom (1 : ℤ))) heq
  have hker : (kernelPowerSeries ℤ motzkinStepSet 1).map (Polynomial.evalRingHom (1 : ℤ)) =
      1 - 3 * PowerSeries.X := by
    rw [kernelPowerSeries_motzkinStepSet]
    simp
    ring
  have hmap_sqrt : (sqrtΔ.map (Polynomial.C (R := ℤ))).map (Polynomial.evalRingHom (1 : ℤ)) =
      sqrtΔ := by
    ext n; simp
  simp only [map_add, map_sub, map_mul, map_one, map_ofNat, PowerSeries.map_X, PowerSeries.map_C,
    Polynomial.coe_evalRingHom, Polynomial.eval_X, hker, ← meanderTotalSeries_eq_map_eval_one,
    hmap_sqrt] at hev
  norm_num at hev
  exact (cor_motzkin_meanders_total_literal_false.2 sqrtΔ hsq hc0) hev

/-- Rational `PowerSeries.posSqrt` version of the `cor:motzkin_meanders` L185/L206 discrepancy. -/
theorem cor_motzkin_meanders_bivar_literal_false_rat :
    2 * PowerSeries.X * kernelPowerSeries ℚ motzkinStepSet 1 *
        meanderBivarSeries ℚ motzkinStepSet ≠
      2 * PowerSeries.X * (PowerSeries.C Polynomial.X + 1) - 1 +
        (PowerSeries.posSqrt (PowerSeries.motzkinDiscriminant ℚ)).map Polynomial.C := by
  intro heq
  have hev := congrArg (PowerSeries.map (Polynomial.evalRingHom (1 : ℚ))) heq
  have hker : (kernelPowerSeries ℚ motzkinStepSet 1).map (Polynomial.evalRingHom (1 : ℚ)) =
      1 - 3 * PowerSeries.X := by
    rw [kernelPowerSeries_motzkinStepSet]; simp; ring
  have hmap_sqrt :
      ((PowerSeries.posSqrt (PowerSeries.motzkinDiscriminant ℚ)).map
          (Polynomial.C (R := ℚ))).map (Polynomial.evalRingHom (1 : ℚ)) =
        PowerSeries.posSqrt (PowerSeries.motzkinDiscriminant ℚ) := by
    ext n; simp
  simp only [map_add, map_sub, map_mul, map_one, map_ofNat, PowerSeries.map_X, PowerSeries.map_C,
    Polynomial.coe_evalRingHom, Polynomial.eval_X, hker, ← meanderTotalSeries_eq_map_eval_one,
    hmap_sqrt] at hev
  have h1 := congrArg (PowerSeries.coeff 1) hev
  have h2 : (2 : ℚ⟦X⟧) = PowerSeries.C 2 := (map_ofNat (PowerSeries.C (R := ℚ)) 2).symm
  have hLHS : PowerSeries.coeff 1
      (2 * PowerSeries.X * (1 - 3 * PowerSeries.X) * meanderTotalSeries ℚ motzkinStepSet) = 2 := by
    rw [mul_assoc (2 * PowerSeries.X), one_sub_three_mul_X_mul_meanderTotalSeries ℚ, h2, mul_assoc,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
    simp
  have hS1 :
      PowerSeries.coeff 1 (PowerSeries.posSqrt (PowerSeries.motzkinDiscriminant ℚ)) = -1 := by
    rw [PowerSeries.coeff_one_posSqrt, PowerSeries.coeff_one_motzkinDiscriminant]
    norm_num
  have h4 : (2 : ℚ⟦X⟧) * PowerSeries.X * (1 + 1) = PowerSeries.C 4 * PowerSeries.X := by
    rw [mul_right_comm, show (1 + 1 : ℚ⟦X⟧) = PowerSeries.C 2 by rw [← h2]; norm_num, h2,
      ← map_mul]
    norm_num
  have hRHS : PowerSeries.coeff 1 (2 * PowerSeries.X * (1 + 1) - 1 +
      PowerSeries.posSqrt (PowerSeries.motzkinDiscriminant ℚ)) = 3 := by
    rw [map_add, map_sub, h4, PowerSeries.coeff_C_mul, PowerSeries.coeff_one_X, mul_one,
      PowerSeries.coeff_one, hS1]
    norm_num
  rw [hLHS, hRHS] at h1
  norm_num at h1

/-- **Counterexample for `cor:motzkin_meanders` (`arXiv_v2.tex` L190):**
the literal truncated polynomial `1 + 2z + 5z² + 13z³ + 35z³ + 96z⁵ + 267z⁶ + 750z⁷` has
`[z³] = 48 ≠ 13` and `[z⁴] = 0 ≠ 35`. -/
theorem cor_motzkin_meanders_poly_literal_false :
    let P : Polynomial ℕ :=
      1 + 2 * Polynomial.X + 5 * Polynomial.X ^ 2 + 13 * Polynomial.X ^ 3 +
        35 * Polynomial.X ^ 3 + 96 * Polynomial.X ^ 5 + 267 * Polynomial.X ^ 6 +
        750 * Polynomial.X ^ 7
    P.coeff 3 = 48 ∧ P.coeff 4 = 0 ∧
      P.coeff 3 ≠ PowerSeries.coeff 3 (meanderTotalSeries ℕ motzkinStepSet) ∧
      P.coeff 4 ≠ PowerSeries.coeff 4 (meanderTotalSeries ℕ motzkinStepSet) := by
  intro P
  obtain ⟨_, _, _, h3, h4, _, _, _⟩ := meanderTotalSeries_motzkin_initial_coeffs ℕ
  have hP3 : P.coeff 3 = 48 := by
    simp [P, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  have hP4 : P.coeff 4 = 0 := by
    simp [P, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  rw [hP3, hP4, h3, h4]
  decide

/-- **Counterexample for `cor:motzkin_meanders` (`arXiv_v2.tex` L198):**
the unshifted literal equation `1 - z (1 + u + u²) = 0` fails for `u₁(z) = z M(z)` (its constant
coefficient is `1 ≠ 0`). -/
theorem cor_motzkin_meanders_kernel_literal_false (R : Type*) [CommRing R] [Nontrivial R] :
    let u₁ : R⟦X⟧ := PowerSeries.X * PowerSeries.motzkinSeries R
    1 - PowerSeries.X * (1 + u₁ + u₁ ^ 2) ≠ 0 := by
  intro u₁ h0
  have hc := congrArg PowerSeries.constantCoeff h0
  simp at hc

/-- **Counterexample for Lemma 23 (`lem:cum_size`, `arXiv_v2.tex` L590):**
the literal formula `D(z) = (1 - u₁(z)) / (1 - 3z)` gives `M(z, 1)` instead of `D(z)`, failing at
`[z^1]`: `coeff 1 (catEndSeries ℤ motzkinStepSet) = 1 ≠ 2 = coeff 1 (meanderTotalSeries ℤ ...)`. -/
theorem lem_cum_size_catEndSeries_literal_false :
    PowerSeries.coeff 1 (catEndSeries ℤ motzkinStepSet) = 1 ∧
      PowerSeries.coeff 1 (meanderTotalSeries ℤ motzkinStepSet) = 2 ∧
      (1 - 3 * PowerSeries.X) * catEndSeries ℤ motzkinStepSet ≠
        1 - PowerSeries.X * PowerSeries.motzkinSeries ℤ := by
  have hc0 : PowerSeries.coeff 0 (catEndSeries ℤ motzkinStepSet) = 1 := by
    rw [coeff_catEndSeries, card_endsWithCatOrNil_zero, Nat.cast_one]
  have hc1 : PowerSeries.coeff 1 (catEndSeries ℤ motzkinStepSet) = 1 := by
    have hD := congrArg (PowerSeries.coeff 1) (one_add_u₁_sub_four_mul_X_mul_catEndSeries ℤ)
    have h4 : (4 : ℤ⟦X⟧) = PowerSeries.C 4 := (map_ofNat (PowerSeries.C (R := ℤ)) 4).symm
    have h3 : (3 : ℤ⟦X⟧) = PowerSeries.C 3 := (map_ofNat (PowerSeries.C (R := ℤ)) 3).symm
    rw [add_mul, one_mul, mul_assoc, mul_left_comm (_ - 4) PowerSeries.X, map_add,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      map_sub, h4, map_mul, PowerSeries.constantCoeff_X, zero_mul,
      PowerSeries.constantCoeff_C, zero_sub, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hc0,
      mul_one] at hD
    rw [map_sub, PowerSeries.coeff_one, ite_eq_right_iff.mpr (by decide), zero_sub, h3,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_one_X, mul_one] at hD
    omega
  have hm1 := (meanderTotalSeries_motzkin_initial_coeffs ℤ).2.1
  refine ⟨hc1, hm1, fun heq ↦ ?_⟩
  have h1 := congrArg (PowerSeries.coeff 1) heq
  have h3 : (3 : ℤ⟦X⟧) = PowerSeries.C 3 := (map_ofNat (PowerSeries.C (R := ℤ)) 3).symm
  rw [sub_mul, one_mul, h3, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul, hc1, hc0] at h1
  rw [map_sub, PowerSeries.coeff_one, ite_eq_right_iff.mpr (by decide), zero_sub,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_motzkinSeries, Nat.motzkin_zero] at h1
  omega

private theorem motzkinCatExcursion_one_seStepCount (w : MotzkinCatExcursion 1) :
    w.seStepCount = 0 := by
  cases w with
  | @cons _ _ k _ st hst tail =>
    cases tail
    cases st with
    | cat s => simp
    | reg s hs =>
      rcases (mem_motzkinStepSet s).mp hs with rfl | rfl | rfl
      · simp at hst
      · simp
      · simp at hst

private theorem motzkinCatExcursion_two_seStepCount_sum :
    ∑ w : MotzkinCatExcursion 2, (w.seStepCount : ℝ) = 1 := by
  let sePath : MotzkinCatExcursion 2 :=
    .cons (k := 1) (.reg 1 (by simp)) (by simp)
      (.cons (k := 0) (.reg (-1) (by simp)) (by simp) (.nil 0))
  have hval : ∀ w : MotzkinCatExcursion 2,
      w.seStepCount = if w = sePath then 1 else 0 := by
    intro w
    cases w with
    | @cons _ _ k₁ _ st₁ hst₁ tail₁ =>
      cases tail₁ with
      | @cons _ _ k₂ _ st₂ hst₂ tail₂ =>
        cases tail₂
        cases st₁ with
        | cat s₁ =>
          obtain ⟨rfl, rfl⟩ := CatStep.nextAlt?_cat_eq_some_iff.mp hst₁
          have hne : CatMeander.cons (.cat (S := motzkinStepSet) 0) hst₁
              (CatMeander.cons st₂ hst₂ (.nil 0)) ≠ sePath := by
            intro h
            have hs := congrArg (fun x : MotzkinCatExcursion 2 ↦ x.step 0) h
            simp [sePath] at hs
          rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne), CatMeander.seStepCount_cons,
            CatStep.seWeight_cat, zero_add,
            motzkinCatExcursion_one_seStepCount (CatMeander.cons st₂ hst₂ (.nil 0))]
        | reg s₁ hs₁ =>
          rcases (mem_motzkinStepSet s₁).mp hs₁ with rfl | rfl | rfl
          · simp at hst₁
          · have hk₁ : k₁ = 0 := by simpa using hst₁.symm
            subst hk₁
            have hne : CatMeander.cons (.reg (S := motzkinStepSet) 0 hs₁) hst₁
                (CatMeander.cons st₂ hst₂ (.nil 0)) ≠ sePath := by
              intro h
              have hs := congrArg (fun x : MotzkinCatExcursion 2 ↦ x.step 0) h
              simp [sePath] at hs
            rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne), CatMeander.seStepCount_cons,
              CatStep.seWeight_reg, ite_eq_right_iff.mpr (by decide), zero_add,
              motzkinCatExcursion_one_seStepCount (CatMeander.cons st₂ hst₂ (.nil 0))]
          · have hk₁ : k₁ = 1 := by simpa using hst₁.symm
            subst hk₁
            cases st₂ with
            | cat s₂ =>
              obtain ⟨rfl, _⟩ := CatStep.nextAlt?_cat_eq_some_iff.mp hst₂
              have hne : CatMeander.cons (.reg (S := motzkinStepSet) 1 hs₁) hst₁
                  (CatMeander.cons (.cat 1) hst₂ (.nil 0)) ≠ sePath := by
                intro h
                have hs := congrArg
                  (fun x : MotzkinCatExcursion 2 ↦ x.step (0 : Fin 1).succ) h
                dsimp only [sePath] at hs
                rw [CatMeander.step_cons_succ, CatMeander.step_cons_zero,
                  CatMeander.step_cons_succ, CatMeander.step_cons_zero] at hs
                cases hs
              rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne)]
              simp
            | reg s₂ hs₂ =>
              rcases (mem_motzkinStepSet s₂).mp hs₂ with rfl | rfl | rfl
              · have heq : CatMeander.cons (.reg (S := motzkinStepSet) 1 hs₁) hst₁
                    (CatMeander.cons (.reg (-1) hs₂) hst₂ (.nil 0)) = sePath := rfl
                rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd heq hnot)]
                simp
              · simp at hst₂
              · simp at hst₂
  have hsum : (∑ w : MotzkinCatExcursion 2, (w.seStepCount : ℝ)) =
      ∑ w : MotzkinCatExcursion 2, if w = sePath then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [hval w]
    split_ifs <;> simp
  rw [hsum, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ sePath) h]

/-- **Counterexample for Lemma 24 (`lem:no-SE`, `arXiv_v2.tex` L617):**
the literal formula `E[X_n] = [z^n] (∂_x E_M(z, 1) / E_M(z, 1))` yields `[z^2] = 1 ≠ 1 / 6 =`
`expectedCatSeSteps 2` at `n = 2`. -/
theorem lem_no_se_literal_expectation_false :
    (∃ G : ℝ⟦X⟧, catExcursionSeries ℝ motzkinStepSet * G = catSeSumSeries ℝ) ∧
      ∀ G : ℝ⟦X⟧, catExcursionSeries ℝ motzkinStepSet * G = catSeSumSeries ℝ →
        PowerSeries.coeff 2 G = 1 ∧ expectedCatSeSteps 2 = 1 / 6 ∧
          PowerSeries.coeff 2 G ≠ expectedCatSeSteps 2 := by
  have hu : IsUnit (catExcursionSeries ℝ motzkinStepSet) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        (catExcursionSeries_motzkin_initial_coeffs ℝ).1]
      exact isUnit_one)
  refine ⟨⟨hu.unit⁻¹.1 * catSeSumSeries ℝ, ?_⟩, fun G hG ↦ ?_⟩
  · rw [← mul_assoc]
    change (hu.unit.1 * hu.unit⁻¹.1) * catSeSumSeries ℝ = catSeSumSeries ℝ
    rw [Units.mul_inv, one_mul]
  · have hE := catExcursionSeries_motzkin_initial_coeffs ℝ
    simp only [coeff_catExcursionSeries] at hE
    have hS0 : PowerSeries.coeff 0 (catSeSumSeries ℝ) = 0 := by
      rw [coeff_catSeSumSeries]
      simp [show ∀ w : MotzkinCatExcursion 0, w.seStepCount = 0 from fun w ↦ by cases w; simp]
    have hS1 : PowerSeries.coeff 1 (catSeSumSeries ℝ) = 0 := by
      rw [coeff_catSeSumSeries]
      simp [motzkinCatExcursion_one_seStepCount]
    have hS2 : PowerSeries.coeff 2 (catSeSumSeries ℝ) = 1 := by
      rw [coeff_catSeSumSeries]
      exact motzkinCatExcursion_two_seStepCount_sum
    have hant0 : Finset.HasAntidiagonal.antidiagonal (0 : ℕ) = {(0, 0)} := by decide
    have hant1 : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
    have hant2 : Finset.HasAntidiagonal.antidiagonal (2 : ℕ) = {(0, 2), (1, 1), (2, 0)} := by
      decide
    have h0 : PowerSeries.constantCoeff G = 0 := by
      have h0' := congrArg (PowerSeries.coeff 0) hG
      rw [PowerSeries.coeff_mul, hant0] at h0'
      simpa [hE.1, hS0] using h0'
    have h1 : PowerSeries.coeff 1 G = 0 := by
      have h1' := congrArg (PowerSeries.coeff 1) hG
      rw [PowerSeries.coeff_mul, hant1] at h1'
      simpa [hE.1, hE.2.1, h0, hS1] using h1'
    have h2 : PowerSeries.coeff 2 G = 1 := by
      have h2' := congrArg (PowerSeries.coeff 2) hG
      rw [PowerSeries.coeff_mul, hant2] at h2'
      simpa [hE.1, hE.2.1, hE.2.2.1, h0, h1, hS2] using h2'
    have hexp : expectedCatSeSteps 2 = 1 / 6 := by
      rw [expectedCatSeSteps_def, motzkinCatExcursion_two_seStepCount_sum,
        card_motzkinCatExcursion_initial.2.2.1]
      norm_num
    refine ⟨h2, hexp, ?_⟩
    rw [h2, hexp]
    norm_num

end Papers.arxiv_2406_16417
