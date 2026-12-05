module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Díaz, "Continuous Analogues for the
   Pochhammer Symbol", arXiv:2401.10004, https://arxiv.org/abs/2401.10004. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2401_10004.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Pochhammer Symbols, Stirling Representations, and Simplex Integrals (Sections 1–2)

This module formalizes Sections 1 and 2 of Rafael Díaz,
*Continuous Analogues for the Pochhammer Symbol* (`arXiv:2401.10004`), under standard Lean axioms:

1. **Specializations of `pochhammerSymbol` (Section 1)**:
   * Factorials `n! = r(1, 1, n) = r(n, -1, n)`.
   * Rising and falling factorials `r(x, 1, n) = (ascPochhammer R n).eval x` and
     `r(x, -1, n) = (descPochhammer R n).eval x`.
   * Odd double factorials `(2n - 1)!! = r(1, 2, n) = r(2n - 1, -2, n - 1)`.
   * Pochhammer `k`-symbol `r(x, k, n) = ∏ l ∈ Finset.range n, (x + l * k)`.
2. **Continuous extension via the `y`-Gamma function (Equation (1))**:
   * `Γ_y(x) = y ^ (x / y - 1) * Γ(x / y)` for `0 < y` and `0 < x`.
   * `r(x, y, z) = y ^ z * (Γ(x / y + z) / Γ(x / y)) = y ^ z * r(x / y, 1, z)` for `0 < x`,
     `0 < y`, and `0 ≤ z`, agreeing with `pochhammerSymbol x y n` at natural numbers `z = n`.
3. **Stirling representations and inversion (Proposition `\label{r2}`, Example `\label{r3}`)**:
   * Subset-product and strict-simplex representations of `Nat.stirlingFirst n k`.
   * Homogeneous expansion `r(x, y, n) = ∑_{k=0}^n r_{n, k} x^k y^{n-k}` and its specializations,
     along with Stirling inversion between `s_{n, k}` and `S_{n, k}`.
4. **Ordered simplex volume and moments (Lemma `\label{r1}`)**:
   * `vol(Δ^k_x) = x^k / k!` and
     `a_{x, k} = x^{2k} / (2^k k!) = vol(Δ^k_{x^2/2}) = (2k-1)!! x^{2k} / (2k)!`,
     linking `rTildeCoeff n k` to `simplexMoment (n - 1) (n - k)`.
-/

@[expose] public section

namespace Papers.arxiv_2401_10004

open MeasureTheory Set Finset

/-! ### Section 1: Specializations of the Pochhammer Symbol -/

/-- Rising factorial specialization `r(x, 1, n) = (ascPochhammer R n).eval x` (Section 1(b)). -/
theorem pochhammerSymbol_one_right {R : Type*} [CommSemiring R] (x : R) (n : ℕ) :
    pochhammerSymbol x 1 n = (ascPochhammer R n).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pochhammerSymbol_succ_right, ih, ascPochhammer_succ_eval, mul_one]

/-- Factorial specialization `n! = r(1, 1, n)` over any commutative semiring (Section 1(a)). -/
theorem factorial_eq_pochhammerSymbol_one {R : Type*} [CommSemiring R] (n : ℕ) :
    (n.factorial : R) = pochhammerSymbol (1 : R) 1 n := by
  rw [pochhammerSymbol_one_right, ascPochhammer_eval_one]

/-- Falling factorial specialization `r(x, -1, n) = (descPochhammer R n).eval x`
(Section 1(c)). -/
theorem pochhammerSymbol_neg_one_right {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    pochhammerSymbol x (-1) n = (descPochhammer R n).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pochhammerSymbol_succ_right, ih, descPochhammer_succ_eval, mul_neg_one, sub_eq_add_neg]

/-- Factorial specialization `n! = r(n, -1, n)` over any commutative ring (Section 1(a)). -/
theorem factorial_eq_pochhammerSymbol_neg_one {R : Type*} [CommRing R] (n : ℕ) :
    (n.factorial : R) = pochhammerSymbol (n : R) (-1) n := by
  rw [pochhammerSymbol_neg_one_right, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_self]

/-- Odd double factorial specialization `(2n - 1)!! = r(1, 2, n)` over any commutative semiring
(Section 1(d)). -/
theorem doubleFactorial_eq_pochhammerSymbol_two {R : Type*} [CommSemiring R] (n : ℕ) :
    ((2 * n - 1).doubleFactorial : R) = pochhammerSymbol (1 : R) 2 n := by
  have h : (2 * n - 1).doubleFactorial = pochhammerSymbol (1 : ℕ) 2 n := by
    cases n with
    | zero => simp
    | succ m =>
      have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [hsub, Nat.doubleFactorial_eq_prod_odd, pochhammerSymbol_def, Finset.prod_range_succ']
      simp only [Nat.cast_id]
      rw [zero_mul, add_zero, mul_one]
      refine Finset.prod_congr rfl fun i _ ↦ by ring
  rw [h, pochhammerSymbol_def, pochhammerSymbol_def, Nat.cast_prod]
  simp

/-- Descending odd double factorial specialization `(2n - 1)!! = r(2n - 1, -2, n - 1)` for `1 ≤ n`
over any commutative ring (Section 1(d)). -/
theorem doubleFactorial_eq_pochhammerSymbol_neg_two {R : Type*} [CommRing R]
    {n : ℕ} (hn : 1 ≤ n) :
    ((2 * n - 1).doubleFactorial : R) = pochhammerSymbol ((2 * n - 1 : ℕ) : R) (-2) (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsub1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have hsub2 : m + 1 - 1 = m := Nat.add_sub_cancel m 1
  rw [hsub1, hsub2, Nat.doubleFactorial_eq_prod_odd, Nat.cast_prod, pochhammerSymbol_def,
    ← Finset.prod_range_reflect (fun l ↦ ((2 * m + 1 : ℕ) : R) + (l : R) * (-2)) m]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have him : i < m := Finset.mem_range.mp hi
  have hcast : ((m - 1 - i : ℕ) : R) = (m : R) - 1 - (i : R) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast]
  push_cast
  ring

/-- Pochhammer `k`-symbol representation `r(x, k, n) = ∏ l ∈ Finset.range n, (x + l * k)`
(Section 1(e)). -/
theorem pochhammerSymbol_natCast_step {R : Type*} [CommSemiring R] (x : R) (k n : ℕ) :
    pochhammerSymbol x ((k : ℕ) : R) n = ∏ l ∈ Finset.range n, (x + (l : R) * k) :=
  rfl

/-! ### Section 1, Equation (1): Continuous Extension via the `y`-Gamma Function -/

/-- Relation `Γ_y(x) = y ^ (x / y - 1) * Real.Gamma (x / y)` for `0 < y` and `0 < x`. -/
theorem yGamma_eq_rpow_mul_Gamma {y x : ℝ} (hy : 0 < y) (hx : 0 < x) :
    yGamma y x = y ^ (x / y - 1) * Real.Gamma (x / y) := by
  have hxy : 0 < x / y := div_pos hx hy
  have hy1 : 0 < 1 / y := one_div_pos.mpr hy
  let g : ℝ → ℝ := fun u ↦ (1 / y) * (u ^ (x / y - 1) * Real.exp (-((1 / y) * u)))
  have hsub := integral_comp_rpow_Ioi_of_pos (g := g) hy
  have hcongr : EqOn (fun t ↦ (y * t ^ (y - 1)) • g (t ^ y))
      (fun t ↦ t ^ (x - 1) * Real.exp (-(t ^ y / y))) (Ioi 0) := by
    intro t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hpow : (t ^ y) ^ (x / y - 1) = t ^ (x - y) := by
      rw [← Real.rpow_mul ht0.le]
      congr 1
      field_simp [hy.ne']
    have hpow2 : t ^ (y - 1) * t ^ (x - y) = t ^ (x - 1) := by
      rw [← Real.rpow_add ht0]
      congr 1
      ring
    dsimp only [g, smul_eq_mul]
    rw [hpow]
    calc
      y * t ^ (y - 1) * ((1 / y) * (t ^ (x - y) * Real.exp (-((1 / y) * t ^ y))))
          = (y * (1 / y)) * (t ^ (y - 1) * t ^ (x - y)) * Real.exp (-((1 / y) * t ^ y)) := by
            ring
      _ = t ^ (x - 1) * Real.exp (-(t ^ y / y)) := by
            rw [mul_one_div_cancel hy.ne', one_mul, hpow2, one_div_mul_eq_div]
  rw [yGamma_def, ← setIntegral_congr_fun measurableSet_Ioi hcongr, hsub]
  dsimp only [g]
  rw [MeasureTheory.integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hxy hy1,
    one_div_one_div, one_div, ← mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hy]
  congr 2
  ring

/-- Positivity of `yGamma y x` for `0 < y` and `0 < x`. -/
theorem yGamma_pos {y x : ℝ} (hy : 0 < y) (hx : 0 < x) : 0 < yGamma y x := by
  rw [yGamma_eq_rpow_mul_Gamma hy hx]
  exact mul_pos (Real.rpow_pos_of_pos hy _) (Real.Gamma_pos_of_pos (div_pos hx hy))

/-- Gamma-ratio formula `r(x, y, z) = y ^ z * (Real.Gamma (x / y + z) / Real.Gamma (x / y))`
for `0 < x`, `0 < y`, and `0 ≤ z` (Equation (1), `\label{30114a}`). -/
theorem pochhammerCont_eq_Gamma_ratio {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 ≤ z) :
    pochhammerCont x y z = y ^ z * (Real.Gamma (x / y + z) / Real.Gamma (x / y)) := by
  have hxyz : 0 < x + y * z := by positivity
  rw [pochhammerCont_def, yGamma_eq_rpow_mul_Gamma hy hxyz, yGamma_eq_rpow_mul_Gamma hy hx]
  have hdiv : (x + y * z) / y = x / y + z := by
    rw [add_div, mul_div_cancel_left₀ z hy.ne']
  rw [hdiv]
  have hrpow : y ^ (x / y + z - 1) / y ^ (x / y - 1) = y ^ z := by
    rw [← Real.rpow_sub hy]
    congr 1
    ring
  rw [mul_div_mul_comm, hrpow]

/-- Scaling relation `r(x, y, z) = y ^ z * r(x / y, 1, z)` for `0 < x`, `0 < y`, and `0 ≤ z`
(Equation (1), `\label{30114a}`). -/
theorem pochhammerCont_eq_rpow_mul_one {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 ≤ z) :
    pochhammerCont x y z = y ^ z * pochhammerCont (x / y) 1 z := by
  rw [pochhammerCont_eq_Gamma_ratio hx hy hz,
    pochhammerCont_eq_Gamma_ratio (div_pos hx hy) zero_lt_one hz,
    Real.one_rpow, one_mul, div_one]

/-- Agreement of `pochhammerCont x y n` with `pochhammerSymbol x y n` at natural numbers `n`
for `0 < x` and `0 < y`. -/
theorem pochhammerCont_natCast {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (n : ℕ) :
    pochhammerCont x y n = pochhammerSymbol x y n := by
  induction n with
  | zero =>
    rw [pochhammerCont_def, Nat.cast_zero, mul_zero, add_zero,
      div_self (yGamma_pos hy hx).ne', pochhammerSymbol_zero]
  | succ n ih =>
    have hpos : 0 < x / y + (n : ℝ) := add_pos_of_pos_of_nonneg (div_pos hx hy) (Nat.cast_nonneg n)
    rw [pochhammerCont_eq_Gamma_ratio hx hy (Nat.cast_nonneg (n + 1)), Nat.cast_add, Nat.cast_one,
      Real.rpow_add hy, Real.rpow_one, ← add_assoc, Real.Gamma_add_one hpos.ne']
    have hstep :
        y ^ (n : ℝ) * y *
          ((x / y + (n : ℝ)) * Real.Gamma (x / y + (n : ℝ)) / Real.Gamma (x / y)) =
          (y ^ (n : ℝ) * (Real.Gamma (x / y + (n : ℝ)) / Real.Gamma (x / y))) *
            (x + (n : ℝ) * y) := by
      have hyx : y * (x / y + (n : ℝ)) = x + (n : ℝ) * y := by
        rw [mul_add, mul_div_cancel₀ x hy.ne', mul_comm y]
      calc
        y ^ (n : ℝ) * y *
            ((x / y + (n : ℝ)) * Real.Gamma (x / y + (n : ℝ)) / Real.Gamma (x / y))
            = (y ^ (n : ℝ) * (Real.Gamma (x / y + (n : ℝ)) / Real.Gamma (x / y))) *
                (y * (x / y + (n : ℝ))) := by ring
        _ = (y ^ (n : ℝ) * (Real.Gamma (x / y + (n : ℝ)) / Real.Gamma (x / y))) *
              (x + (n : ℝ) * y) := by rw [hyx]
    rw [hstep, ← pochhammerCont_eq_Gamma_ratio hx hy (Nat.cast_nonneg n), ih,
      pochhammerSymbol_succ_right]

/-! ### Section 2: Stirling Representations and Inversion (`\label{r2}`, `\label{r3}`) -/

/-- Subset-product representation `stirlingSubsetSum n k = Nat.stirlingFirst n k`
(Proposition `\label{r2}`). -/
theorem stirlingSubsetSum_eq_stirlingFirst (n k : ℕ) :
    stirlingSubsetSum n k = Nat.stirlingFirst n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [stirlingSubsetSum_def]
    | succ k => simp [stirlingSubsetSum_def]
  | succ n ih =>
    cases k with
    | zero =>
      simp only [stirlingSubsetSum_def, Finset.powersetCard_zero, Finset.sum_singleton,
        Finset.sdiff_empty, Nat.stirlingFirst_succ_zero]
      exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos n)) rfl
    | succ k =>
      rw [stirlingSubsetSum_def, Finset.range_add_one,
        Finset.powersetCard_succ_insert Finset.notMem_range_self, Finset.sum_union]
      · rw [Finset.sum_image]
        · have h1 :
              ∑ A ∈ (Finset.range n).powersetCard (k + 1),
                ∏ i ∈ insert n (Finset.range n) \ A, i =
              n * stirlingSubsetSum n (k + 1) := by
            rw [stirlingSubsetSum_def, Finset.mul_sum]
            refine Finset.sum_congr rfl fun A hA ↦ ?_
            have hnA : n ∉ A := fun hn ↦
              Finset.notMem_range_self ((Finset.mem_powersetCard.mp hA).1 hn)
            rw [Finset.insert_sdiff_of_notMem _ hnA, Finset.prod_insert]
            simp [hnA]
          have h2 :
              ∑ A ∈ (Finset.range n).powersetCard k,
                ∏ i ∈ insert n (Finset.range n) \ insert n A, i =
              stirlingSubsetSum n k := by
            rw [stirlingSubsetSum_def]
            refine Finset.sum_congr rfl fun A _ ↦ ?_
            have hnot : n ∉ Finset.range n \ A :=
              Finset.notMem_sdiff_of_notMem_left Finset.notMem_range_self
            rw [Finset.insert_sdiff_insert, Finset.sdiff_insert,
              Finset.erase_eq_of_notMem hnot]
          rw [h1, h2, ih (k + 1), ih k, Nat.stirlingFirst_succ_succ]
        · intro A hA B hB hAB
          have hnA : n ∉ A := fun hn ↦
            Finset.notMem_range_self ((Finset.mem_powersetCard.mp hA).1 hn)
          have hnB : n ∉ B := fun hn ↦
            Finset.notMem_range_self ((Finset.mem_powersetCard.mp hB).1 hn)
          have h1 := congr_arg (fun S ↦ S.erase n) hAB
          simpa [Finset.erase_insert hnA, Finset.erase_insert hnB] using h1
      · rw [Finset.disjoint_left]
        intro S hS1 hS2
        rcases Finset.mem_image.mp hS2 with ⟨A, _, rfl⟩
        exact Finset.notMem_range_self
          ((Finset.mem_powersetCard.mp hS1).1 (Finset.mem_insert_self n A))

/-- Strict integer simplex sum `strictSimplexSum n k = Nat.stirlingFirst n k` for `k ≤ n`
(Proposition `\label{r2}`). -/
theorem strictSimplexSum_eq_stirlingFirst {n k : ℕ} (hk : k ≤ n) :
    strictSimplexSum n k = Nat.stirlingFirst n k := by
  rw [← stirlingSubsetSum_eq_stirlingFirst, stirlingSubsetSum_def, strictSimplexSum_def]
  refine Finset.sum_nbij (fun A ↦ Finset.range n \ A) ?_ ?_ ?_ ?_
  · intro A hA
    rcases Finset.mem_powersetCard.mp hA with ⟨hsub, hcard⟩
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.sdiff_subset, ?_⟩
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_range, hcard]
    omega
  · intro A hA B hB hAB
    dsimp only at hAB
    have hAsub := (Finset.mem_powersetCard.mp hA).1
    have hBsub := (Finset.mem_powersetCard.mp hB).1
    rw [← Finset.sdiff_sdiff_eq_self hAsub, ← Finset.sdiff_sdiff_eq_self hBsub, hAB]
  · intro S hS
    rcases Finset.mem_powersetCard.mp hS with ⟨hsub, hcard⟩
    refine ⟨Finset.range n \ S, Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, ?_⟩,
      Finset.sdiff_sdiff_eq_self hsub⟩
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_range, hcard]
  · intro A hA
    rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp hA).1]

/-- Homogeneous expansion `r(x, y, n) = ∑_{k=0}^n r_{n, k} x^k y^{n-k}` over any commutative
semiring (Proposition `\label{r2}`). -/
theorem pochhammerSymbol_eq_sum_stirlingFirst {R : Type*} [CommSemiring R] (x y : R) (n : ℕ) :
    pochhammerSymbol x y n =
      ∑ k ∈ Finset.range (n + 1), (Nat.stirlingFirst n k : R) * x ^ k * y ^ (n - k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pochhammerSymbol_succ_right, ih, Finset.sum_mul]
    have hsplit :
        (∑ k ∈ Finset.range (n + 1),
          (Nat.stirlingFirst n k : R) * x ^ k * y ^ (n - k) * (x + (n : R) * y)) =
        (∑ k ∈ Finset.range (n + 1), (Nat.stirlingFirst n k : R) * x ^ (k + 1) * y ^ (n - k)) +
        (∑ k ∈ Finset.range (n + 1),
          ((n * Nat.stirlingFirst n k : ℕ) : R) * x ^ k * y ^ (n + 1 - k)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : n + 1 - k = (n - k) + 1 := by omega
      rw [hsub, pow_succ, pow_succ y, Nat.cast_mul]
      ring
    have hzero0 : n * Nat.stirlingFirst n 0 = 0 := by
      cases n <;> simp
    have hsec :
        (∑ k ∈ Finset.range (n + 1),
          ((n * Nat.stirlingFirst n k : ℕ) : R) * x ^ k * y ^ (n + 1 - k)) =
        ∑ k ∈ Finset.range (n + 1),
          ((n * Nat.stirlingFirst n (k + 1) : ℕ) : R) * x ^ (k + 1) * y ^ (n - k) := by
      rw [Finset.sum_range_succ'
          (fun k ↦ ((n * Nat.stirlingFirst n k : ℕ) : R) * x ^ k * y ^ (n + 1 - k)) n,
        hzero0, Nat.cast_zero, zero_mul, zero_mul, add_zero,
        Finset.sum_range_succ
          (fun k ↦ ((n * Nat.stirlingFirst n (k + 1) : ℕ) : R) * x ^ (k + 1) * y ^ (n - k)) n,
        Nat.stirlingFirst_eq_zero_of_lt (Nat.lt_succ_self n), mul_zero, Nat.cast_zero,
        zero_mul, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.succ_sub_succ_eq_sub]
    rw [hsplit, hsec, ← Finset.sum_add_distrib,
      Finset.sum_range_succ'
        (fun k ↦ (Nat.stirlingFirst (n + 1) k : R) * x ^ k * y ^ (n + 1 - k)) (n + 1),
      Nat.stirlingFirst_succ_zero, Nat.cast_zero, zero_mul, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.succ_sub_succ_eq_sub, Nat.stirlingFirst_succ_succ, Nat.cast_add]
    ring

/-- Expansion `n! = ∑_{k=0}^n r_{n, k}` (Example `\label{r3}`(a)). -/
theorem factorial_eq_sum_stirlingFirst {R : Type*} [CommSemiring R] (n : ℕ) :
    (n.factorial : R) = ∑ k ∈ Finset.range (n + 1), (Nat.stirlingFirst n k : R) := by
  rw [factorial_eq_pochhammerSymbol_one, pochhammerSymbol_eq_sum_stirlingFirst]
  simp

/-- Rising factorial expansion `r(x, 1, n) = ∑_{k=0}^n r_{n, k} x^k` (Example `\label{r3}`(b)). -/
theorem pochhammerSymbol_one_eq_sum_stirlingFirst {R : Type*} [CommSemiring R] (x : R) (n : ℕ) :
    pochhammerSymbol x 1 n = ∑ k ∈ Finset.range (n + 1), (Nat.stirlingFirst n k : R) * x ^ k := by
  rw [pochhammerSymbol_eq_sum_stirlingFirst]
  simp

/-- Falling factorial expansion `r(x, -1, n) = ∑_{k=0}^n s_{n, k} x^k` over any commutative ring
(Example `\label{r3}`(c)). -/
theorem pochhammerSymbol_neg_one_eq_sum_stirlingFirstSigned {R : Type*} [CommRing R]
    (x : R) (n : ℕ) :
    pochhammerSymbol x (-1) n =
      ∑ k ∈ Finset.range (n + 1), (stirlingFirstSigned n k : R) * x ^ k := by
  rw [pochhammerSymbol_eq_sum_stirlingFirst]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [stirlingFirstSigned_def, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast]
  ring

/-- Expansion of powers into falling factorials `x^n = ∑_{k=0}^n S_{n, k} r(x, -1, k)` over any
commutative ring (Example `\label{r3}`(c)). -/
theorem pow_eq_sum_stirlingSecond_mul_pochhammerSymbol_neg_one {R : Type*} [CommRing R]
    (x : R) (n : ℕ) :
    x ^ n =
      ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : R) * pochhammerSymbol x (-1) k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep :
        (∑ k ∈ Finset.range (n + 1),
          (Nat.stirlingSecond n k : R) * ((k : R) * pochhammerSymbol x (-1) k)) =
        ∑ k ∈ Finset.range (n + 1),
          ((k + 1 : ℕ) : R) *
            ((Nat.stirlingSecond n (k + 1) : R) * pochhammerSymbol x (-1) (k + 1)) := by
      rw [Finset.sum_range_succ'
          (fun k : ℕ ↦ (Nat.stirlingSecond n k : R) * ((k : R) * pochhammerSymbol x (-1) k)) n,
        Finset.sum_range_succ
          (fun k : ℕ ↦ ((k + 1 : ℕ) : R) *
            ((Nat.stirlingSecond n (k + 1) : R) * pochhammerSymbol x (-1) (k + 1))) n,
        Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self n)]
      simp [mul_left_comm]
    have hmul : ∀ k, pochhammerSymbol x (-1) k * x =
        pochhammerSymbol x (-1) (k + 1) + (k : R) * pochhammerSymbol x (-1) k := by
      intro k
      rw [pochhammerSymbol_succ_right]
      ring
    rw [pow_succ, ih, Finset.sum_mul,
      Finset.sum_range_succ'
        (fun k : ℕ ↦ (Nat.stirlingSecond (n + 1) k : R) * pochhammerSymbol x (-1) k) (n + 1)]
    simp only [mul_assoc, hmul, mul_add, Finset.sum_add_distrib, hstep,
      Nat.stirlingSecond_succ_succ, Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul,
      add_zero]
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma coeff_finset_sum (s : Finset ℕ) (f : ℕ → Polynomial ℤ) (m : ℕ) :
    (∑ k ∈ s, f k).coeff m = ∑ k ∈ s, (f k).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ih => simp [Finset.sum_insert ha]

private lemma descPochhammer_int_eq_pochhammerSymbol (n : ℕ) :
    descPochhammer ℤ n = pochhammerSymbol (Polynomial.X : Polynomial ℤ) (-1) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, ih, pochhammerSymbol_succ_right]
    simp [sub_eq_add_neg]

private lemma descPochhammer_int_eq_sum_stirlingFirstSigned (n : ℕ) :
    descPochhammer ℤ n =
      ∑ k ∈ Finset.range (n + 1), Polynomial.C (stirlingFirstSigned n k) * Polynomial.X ^ k := by
  rw [descPochhammer_int_eq_pochhammerSymbol, pochhammerSymbol_neg_one_eq_sum_stirlingFirstSigned]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

private lemma X_pow_int_eq_sum_stirlingSecond_mul_descPochhammer (n : ℕ) :
    (Polynomial.X : Polynomial ℤ) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (Nat.stirlingSecond n k : ℤ) * descPochhammer ℤ k := by
  rw [pow_eq_sum_stirlingSecond_mul_pochhammerSymbol_neg_one (Polynomial.X : Polynomial ℤ) n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [descPochhammer_int_eq_pochhammerSymbol]
  simp

private lemma descPochhammer_int_linearIndependent {n : ℕ} {c : ℕ → ℤ}
    (hc : ∑ k ∈ Finset.range (n + 1), Polynomial.C (c k) * descPochhammer ℤ k = 0) :
    ∀ k ≤ n, c k = 0 := by
  suffices h : ∀ d ≤ n, c (n - d) = 0 by
    intro k hk
    have h1 := h (n - k) (Nat.sub_le n k)
    rwa [Nat.sub_sub_self hk] at h1
  intro d
  refine Nat.strongRecOn d fun d ih hd ↦ ?_
  let m := n - d
  have hcoeff := congr_arg (fun p : Polynomial ℤ ↦ p.coeff m) hc
  rw [coeff_finset_sum, Polynomial.coeff_zero, Finset.sum_eq_single m] at hcoeff
  · have hmon : (descPochhammer ℤ m).coeff m = 1 := by
      have hm := (monic_descPochhammer ℤ m).coeff_natDegree
      rwa [descPochhammer_natDegree] at hm
    simp only [Polynomial.coeff_C_mul, hmon, mul_one] at hcoeff
    exact hcoeff
  · intro k hk hkm
    rcases lt_trichotomy k m with hklt | rfl | hkgt
    · have hdeg : (descPochhammer ℤ k).natDegree < m := by
        rw [descPochhammer_natDegree]; exact hklt
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
    · exact absurd rfl hkm
    · have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hck := ih (n - k) (by omega) (by omega)
      rw [Nat.sub_sub_self hkn] at hck
      simp [hck]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- Stirling inversion orthogonality `∑_{l=k}^n S_{n, l} s_{l, k} = δ_{n, k}` for `k ≤ n`
(Section 2). -/
theorem sum_stirlingSecond_mul_stirlingFirstSigned {n k : ℕ} (_hk : k ≤ n) :
    ∑ l ∈ Finset.Icc k n, (Nat.stirlingSecond n l : ℤ) * stirlingFirstSigned l k =
      if n = k then 1 else 0 := by
  have hcoeff := congr_arg (fun p : Polynomial ℤ ↦ p.coeff k)
    (X_pow_int_eq_sum_stirlingSecond_mul_descPochhammer n)
  rw [Polynomial.coeff_X_pow, coeff_finset_sum] at hcoeff
  simp only [eq_comm (a := k) (b := n)] at hcoeff
  rw [hcoeff, Nat.range_succ_eq_Iic,
    ← Finset.sum_subset Finset.Icc_subset_Iic_self]
  · refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hkl : k ≤ l := (Finset.mem_Icc.mp hl).1
    rw [descPochhammer_int_eq_sum_stirlingFirstSigned, Polynomial.coeff_C_mul, coeff_finset_sum,
      Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      simp [hjk.symm]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkl)) hnot
  · intro l hl hnot
    have hln : l ≤ n := Finset.mem_Iic.mp hl
    have hlk : l < k := by
      rw [Finset.mem_Icc] at hnot
      omega
    have hdeg : (descPochhammer ℤ l).natDegree < k := by
      rw [descPochhammer_natDegree]; exact hlk
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]

/-- Stirling inversion orthogonality `∑_{l=k}^n s_{n, l} S_{l, k} = δ_{n, k}` for `k ≤ n`
(Section 2). -/
theorem sum_stirlingFirstSigned_mul_stirlingSecond {n k : ℕ} (hk : k ≤ n) :
    ∑ l ∈ Finset.Icc k n, stirlingFirstSigned n l * (Nat.stirlingSecond l k : ℤ) =
      if n = k then 1 else 0 := by
  have hpoly1 :
      descPochhammer ℤ n =
        ∑ k ∈ Finset.range (n + 1),
          Polynomial.C
            (∑ l ∈ Finset.Icc k n, stirlingFirstSigned n l * (Nat.stirlingSecond l k : ℤ)) *
            descPochhammer ℤ k := by
    calc
      descPochhammer ℤ n
          = ∑ l ∈ Finset.range (n + 1),
              Polynomial.C (stirlingFirstSigned n l) * Polynomial.X ^ l :=
            descPochhammer_int_eq_sum_stirlingFirstSigned n
      _ = ∑ l ∈ Finset.range (n + 1),
            Polynomial.C (stirlingFirstSigned n l) *
              (∑ k ∈ Finset.range (l + 1),
                Polynomial.C (Nat.stirlingSecond l k : ℤ) * descPochhammer ℤ k) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [X_pow_int_eq_sum_stirlingSecond_mul_descPochhammer]
      _ = ∑ l ∈ Finset.range (n + 1),
            ∑ k ∈ Finset.range (n + 1),
              if k ≤ l then
                Polynomial.C (stirlingFirstSigned n l * (Nat.stirlingSecond l k : ℤ)) *
                  descPochhammer ℤ k
              else 0 := by
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
          rw [Finset.mul_sum, ← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hln 1))]
          · refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hkl : k ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            simp only [hkl, ↓reduceIte, map_mul]
            ring
          · intro k _ hnot
            have hkl : ¬ k ≤ l := fun h ↦ hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
            simp [hkl]
      _ = ∑ k ∈ Finset.range (n + 1),
            Polynomial.C
              (∑ l ∈ Finset.Icc k n, stirlingFirstSigned n l * (Nat.stirlingSecond l k : ℤ)) *
              descPochhammer ℤ k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_sum, Finset.sum_mul, Nat.range_succ_eq_Iic,
            ← Finset.sum_subset Finset.Icc_subset_Iic_self]
          · refine Finset.sum_congr rfl fun l hl ↦ ?_
            have hkl : k ≤ l := (Finset.mem_Icc.mp hl).1
            simp [hkl]
          · intro l hl hnot
            have hln : l ≤ n := Finset.mem_Iic.mp hl
            have hkl : ¬ k ≤ l := fun h ↦ hnot (Finset.mem_Icc.mpr ⟨h, hln⟩)
            simp [hkl]
  have hzero :
      ∑ j ∈ Finset.range (n + 1),
        Polynomial.C
          ((∑ l ∈ Finset.Icc j n, stirlingFirstSigned n l * (Nat.stirlingSecond l j : ℤ)) -
            (if n = j then 1 else 0)) *
          descPochhammer ℤ j = 0 := by
    have hdiag :
        descPochhammer ℤ n =
          ∑ j ∈ Finset.range (n + 1),
            Polynomial.C (if n = j then (1 : ℤ) else 0) * descPochhammer ℤ j := by
      rw [Finset.sum_eq_single n]
      · simp
      · intro j _ hjn
        simp [Ne.symm hjn]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot
    calc
      ∑ j ∈ Finset.range (n + 1),
          Polynomial.C
            ((∑ l ∈ Finset.Icc j n, stirlingFirstSigned n l * (Nat.stirlingSecond l j : ℤ)) -
              (if n = j then 1 else 0)) *
            descPochhammer ℤ j
          = (∑ j ∈ Finset.range (n + 1),
              Polynomial.C
                (∑ l ∈ Finset.Icc j n, stirlingFirstSigned n l * (Nat.stirlingSecond l j : ℤ)) *
                descPochhammer ℤ j) -
            (∑ j ∈ Finset.range (n + 1),
              Polynomial.C (if n = j then (1 : ℤ) else 0) * descPochhammer ℤ j) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_sub, sub_mul]
      _ = descPochhammer ℤ n - descPochhammer ℤ n := by rw [← hpoly1, ← hdiag]
      _ = 0 := sub_self _
  exact sub_eq_zero.mp (descPochhammer_int_linearIndependent hzero k hk)

/-- Odd double factorial expansion `(2n - 1)!! = ∑_{k=0}^n r_{n, k} 2^{n-k}`
(Example `\label{r3}`(d)). -/
theorem doubleFactorial_eq_sum_stirlingFirst {R : Type*} [CommSemiring R] (n : ℕ) :
    ((2 * n - 1).doubleFactorial : R) =
      ∑ k ∈ Finset.range (n + 1), (Nat.stirlingFirst n k : R) * 2 ^ (n - k) := by
  rw [doubleFactorial_eq_pochhammerSymbol_two, pochhammerSymbol_eq_sum_stirlingFirst]
  simp

/-! ### Section 2: Ordered Simplex Volume and Moments (Lemma `\label{r1}`) -/

private lemma measurableSet_orderedSimplex (k : ℕ) (x : ℝ) :
    MeasurableSet (orderedSimplex k x) := by
  have h1 : MeasurableSet {s : Fin k → ℝ | ∀ i, 0 ≤ s i ∧ s i ≤ x} := by
    have heq : {s : Fin k → ℝ | ∀ i, 0 ≤ s i ∧ s i ≤ x} =
        ⋂ i : Fin k, {s : Fin k → ℝ | 0 ≤ s i ∧ s i ≤ x} := by
      ext s; simp
    rw [heq]
    refine MeasurableSet.iInter fun i ↦ ?_
    exact (measurableSet_Ici.preimage (measurable_pi_apply i)).inter
      (measurableSet_Iic.preimage (measurable_pi_apply i))
  have h2 : MeasurableSet {s : Fin k → ℝ | Monotone s} := by
    have heq : {s : Fin k → ℝ | Monotone s} =
        ⋂ (i : Fin k) (j : Fin k) (_ : i ≤ j), {s : Fin k → ℝ | s i ≤ s j} := by
      ext s
      simp [Monotone]
    rw [heq]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)
  exact h1.inter h2

private lemma mem_orderedSimplex_succ_iff {x : ℝ} {k : ℕ} (s : Fin (k + 1) → ℝ) :
    s ∈ orderedSimplex (k + 1) x ↔
      s (Fin.last k) ∈ Icc (0 : ℝ) x ∧
        (fun j : Fin k ↦ s j.castSucc) ∈ orderedSimplex k (s (Fin.last k)) := by
  constructor
  · rintro ⟨hbnd, hmono⟩
    refine ⟨hbnd (Fin.last k),
      ⟨fun j ↦ ?_, fun i j hij ↦ hmono (Fin.castSucc_le_castSucc_iff.mpr hij)⟩⟩
    exact ⟨(hbnd j.castSucc).1, hmono (Fin.le_last j.castSucc)⟩
  · rintro ⟨ht, ⟨hbnd', hmono'⟩⟩
    refine ⟨fun i ↦ Fin.lastCases ht (fun j ↦ ⟨(hbnd' j).1, (hbnd' j).2.trans ht.2⟩) i, ?_⟩
    intro i₁ i₂ hij
    refine Fin.lastCases ?_ (fun j₂ ↦ ?_) i₂ hij
    · intro _
      refine Fin.lastCases le_rfl (fun j₁ ↦ (hbnd' j₁).2) i₁
    · refine Fin.lastCases (fun hle ↦ ?_) (fun j₁ hle ↦ ?_) i₁
      · exact absurd hle (not_le_of_gt (Fin.castSucc_lt_last j₂))
      · exact hmono' (Fin.castSucc_le_castSucc_iff.mp hle)

private lemma integral_orderedSimplex_succ {x : ℝ} (hx : 0 ≤ x) (k : ℕ)
    {φ : ℝ → ℝ} (hφ : Continuous φ) {ψ : (Fin k → ℝ) → ℝ} (hψ : Continuous ψ) :
    (∫ s in orderedSimplex (k + 1) x, φ (s (Fin.last k)) * ψ (fun j ↦ s j.castSucc)) =
      ∫ t in (0 : ℝ)..x, φ t * ∫ s' in orderedSimplex k t, ψ s' := by
  classical
  let e : (Fin (k + 1) → ℝ) ≃ᵐ ℝ × (Fin k → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)
  have he : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)
  let S : Set (ℝ × (Fin k → ℝ)) :=
    {p : ℝ × (Fin k → ℝ) | p.1 ∈ Icc (0 : ℝ) x ∧ p.2 ∈ orderedSimplex k p.1}
  let F : (Fin (k + 1) → ℝ) → ℝ :=
    (orderedSimplex (k + 1) x).indicator
      (fun s ↦ φ (s (Fin.last k)) * ψ (fun j ↦ s j.castSucc))
  let G : ℝ × (Fin k → ℝ) → ℝ :=
    S.indicator (fun p ↦ φ p.1 * ψ p.2)
  have hS_meas : MeasurableSet S := by
    have hm1 : MeasurableSet {p : ℝ × (Fin k → ℝ) | p.1 ∈ Icc (0 : ℝ) x} :=
      measurableSet_Icc.preimage measurable_fst
    have h1 : MeasurableSet {p : ℝ × (Fin k → ℝ) | ∀ j, 0 ≤ p.2 j ∧ p.2 j ≤ p.1} := by
      have heq : {p : ℝ × (Fin k → ℝ) | ∀ j, 0 ≤ p.2 j ∧ p.2 j ≤ p.1} =
          ⋂ j : Fin k, {p : ℝ × (Fin k → ℝ) | 0 ≤ p.2 j ∧ p.2 j ≤ p.1} := by
        ext p; simp
      rw [heq]
      refine MeasurableSet.iInter fun j ↦ ?_
      have hj : Measurable fun p : ℝ × (Fin k → ℝ) ↦ p.2 j := by fun_prop
      exact (measurableSet_Ici.preimage hj).inter (measurableSet_le hj measurable_fst)
    have h2 : MeasurableSet {p : ℝ × (Fin k → ℝ) | Monotone p.2} := by
      have heq : {p : ℝ × (Fin k → ℝ) | Monotone p.2} =
          ⋂ (i : Fin k) (j : Fin k) (_ : i ≤ j), {p : ℝ × (Fin k → ℝ) | p.2 i ≤ p.2 j} := by
        ext p; simp [Monotone]
      rw [heq]
      refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
        MeasurableSet.iInter fun _ ↦ ?_
      exact measurableSet_le (by fun_prop) (by fun_prop)
    exact hm1.inter (h1.inter h2)
  have hFG : ∀ p : ℝ × (Fin k → ℝ), F (e.symm p) = G p := by
    rintro ⟨t, s'⟩
    have hlast : e.symm (t, s') (Fin.last k) = t := by simp [e]
    have hcast : (fun j : Fin k ↦ e.symm (t, s') j.castSucc) = s' := by
      ext j; simp [e]
    by_cases hp : (t, s') ∈ S
    · have hs : e.symm (t, s') ∈ orderedSimplex (k + 1) x := by
        rw [mem_orderedSimplex_succ_iff, hlast, hcast]
        exact hp
      simp [F, G, Set.indicator_of_mem, hs, hp, hlast, hcast]
    · have hs : e.symm (t, s') ∉ orderedSimplex (k + 1) x := by
        rw [mem_orderedSimplex_succ_iff, hlast, hcast]
        exact hp
      simp [F, G, Set.indicator_of_notMem, hs, hp]
  have hG_int : Integrable G (volume.prod volume) := by
    let B : Set (ℝ × (Fin k → ℝ)) :=
      Icc (0 : ℝ) x ×ˢ Set.pi Set.univ (fun _ : Fin k ↦ Icc (0 : ℝ) x)
    let C₁ : ℝ := sSup ((fun t ↦ ‖φ t‖) '' Icc 0 x)
    let C₂ : ℝ := sSup ((fun s' ↦ ‖ψ s'‖) '' Set.pi Set.univ (fun _ : Fin k ↦ Icc (0 : ℝ) x))
    have hcomp1 : IsCompact (Icc (0 : ℝ) x) := isCompact_Icc
    have hcomp2 : IsCompact (Set.pi Set.univ (fun _ : Fin k ↦ Icc (0 : ℝ) x)) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hmeas : AEStronglyMeasurable G (volume.prod volume) :=
      ((hφ.comp continuous_fst).mul (hψ.comp continuous_snd)).aestronglyMeasurable.indicator hS_meas
    have hdom :
        Integrable (B.indicator (fun _ : ℝ × (Fin k → ℝ) ↦ C₁ * C₂)) (volume.prod volume) := by
      refine IntegrableOn.integrable_indicator ?_
        (measurableSet_Icc.prod (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc))
      rw [integrableOn_const_iff]
      right
      rw [Measure.prod_prod,
        @volume_pi_pi (Fin k) (fun _ ↦ ℝ) _ _ _ (fun _ ↦ Icc (0 : ℝ) x), Real.volume_Icc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top)
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ S
    · have hp_box : p ∈ B := ⟨hp.1, fun j _ ↦ ⟨(hp.2.1 j).1, (hp.2.1 j).2.trans hp.1.2⟩⟩
      rw [show G p = φ p.1 * ψ p.2 from Set.indicator_of_mem hp _,
        Set.indicator_of_mem hp_box, Real.norm_eq_abs, abs_mul]
      refine mul_le_mul ?_ ?_ (abs_nonneg _) ?_
      · exact le_csSup (hcomp1.image hφ.norm).bddAbove ⟨p.1, hp.1, rfl⟩
      · exact le_csSup (hcomp2.image hψ.norm).bddAbove ⟨p.2, hp_box.2, rfl⟩
      · exact le_trans (abs_nonneg _) (le_csSup (hcomp1.image hφ.norm).bddAbove ⟨p.1, hp.1, rfl⟩)
    · rw [show G p = 0 from Set.indicator_of_notMem hp _, norm_zero]
      exact Set.indicator_nonneg (s := B) (fun q hq ↦ mul_nonneg
        (le_trans (abs_nonneg _) (le_csSup (hcomp1.image hφ.norm).bddAbove ⟨q.1, hq.1, rfl⟩))
        (le_trans (abs_nonneg _) (le_csSup (hcomp2.image hψ.norm).bddAbove ⟨q.2, hq.2, rfl⟩))) p
  rw [← integral_indicator (measurableSet_orderedSimplex (k + 1) x),
    ← he.symm.integral_comp' F]
  simp_rw [hFG]
  rw [MeasureTheory.integral_prod G hG_int, intervalIntegral.integral_of_le hx,
    ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  by_cases ht : t ∈ Icc (0 : ℝ) x
  · rw [Set.indicator_of_mem ht]
    have hslice : (fun s' : Fin k → ℝ ↦ G (t, s')) =
        (orderedSimplex k t).indicator (fun s' ↦ φ t * ψ s') := by
      ext s'
      by_cases hs' : s' ∈ orderedSimplex k t
      · have hts : (t, s') ∈ S := ⟨ht, hs'⟩
        simp [G, Set.indicator_of_mem, hts, hs']
      · have hts : (t, s') ∉ S := fun h ↦ hs' h.2
        simp [G, Set.indicator_of_notMem, hts, hs']
    rw [hslice, integral_indicator (measurableSet_orderedSimplex k t),
      MeasureTheory.integral_const_mul]
  · rw [Set.indicator_of_notMem ht]
    have hslice : (fun s' : Fin k → ℝ ↦ G (t, s')) = 0 := by
      ext s'
      have hts : (t, s') ∉ S := fun h ↦ ht h.1
      simp [G, Set.indicator_of_notMem, hts]
    rw [hslice]
    exact integral_zero _ _

/-- Volume of the `k`-dimensional ordered simplex `vol(Δ^k_x) = x^k / k!` for `0 ≤ x`
(Lemma `\label{r1}`). -/
theorem volume_orderedSimplex {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    (volume (orderedSimplex k x)).toReal = x ^ k / (k.factorial : ℝ) := by
  have hvol_eq : ∀ {y : ℝ} (m : ℕ), (volume (orderedSimplex m y)).toReal =
      ∫ _s in orderedSimplex m y, (1 : ℝ) := by
    intro y m
    rw [MeasureTheory.integral_const, Measure.real_def, Measure.restrict_apply_univ,
      smul_eq_mul, mul_one]
  induction k generalizing x with
  | zero =>
    have huniv : orderedSimplex 0 x = Set.univ := by
      ext s
      simp [orderedSimplex_def, Monotone]
    rw [huniv, volume_pi, Measure.pi_of_empty, Measure.dirac_apply_of_mem (Set.mem_univ _),
      ENNReal.toReal_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  | succ k ih =>
    rw [hvol_eq (k + 1)]
    have hrec := integral_orderedSimplex_succ hx k (φ := fun _ ↦ (1 : ℝ)) continuous_const
      (ψ := fun _ ↦ (1 : ℝ)) continuous_const
    simp only [one_mul] at hrec
    rw [hrec]
    have hcongr : EqOn (fun t : ℝ ↦ ∫ _s' in orderedSimplex k t, (1 : ℝ))
        (fun t : ℝ ↦ t ^ k / (k.factorial : ℝ)) (uIcc (0 : ℝ) x) := by
      intro t ht
      dsimp only
      rw [uIcc_of_le hx] at ht
      rw [← hvol_eq k, ih ht.1]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_div,
      integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero, div_div, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add_one, mul_comm ((k : ℝ) + 1)]

/-- Weighted simplex integral `a_{x, k} = x^{2k} / (2^k k!)` for `0 ≤ x` (Lemma `\label{r1}`). -/
theorem simplexMoment_eq {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    simplexMoment x k = x ^ (2 * k) / (2 ^ k * (k.factorial : ℝ)) := by
  induction k generalizing x with
  | zero =>
    have huniv : orderedSimplex 0 x = Set.univ := by
      ext s; simp [orderedSimplex_def, Monotone]
    rw [simplexMoment_def, huniv]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, MeasureTheory.integral_const,
      Measure.real_def, Measure.restrict_apply_univ, smul_eq_mul, mul_one, mul_zero, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one]
    rw [volume_pi, Measure.pi_of_empty, Measure.dirac_apply_of_mem (Set.mem_univ _),
      ENNReal.toReal_one]
  | succ k ih =>
    rw [simplexMoment_def]
    have hprod : ∀ s : Fin (k + 1) → ℝ,
        (∏ i : Fin (k + 1), s i) = s (Fin.last k) * ∏ j : Fin k, s j.castSucc := by
      intro s
      rw [Fin.prod_univ_castSucc, mul_comm]
    simp_rw [hprod]
    have hrec := integral_orderedSimplex_succ hx k (φ := fun t : ℝ ↦ t) continuous_id
      (ψ := fun s' : Fin k → ℝ ↦ ∏ j : Fin k, s' j) (by fun_prop)
    rw [hrec]
    have hcongr : EqOn (fun t : ℝ ↦ t * ∫ s' in orderedSimplex k t, ∏ j : Fin k, s' j)
        (fun t : ℝ ↦ t ^ (2 * k + 1) / (2 ^ k * (k.factorial : ℝ))) (uIcc (0 : ℝ) x) := by
      intro t ht
      dsimp only
      rw [uIcc_of_le hx] at ht
      rw [← simplexMoment_def, ih ht.1, mul_div_assoc', ← pow_succ']
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_div,
      integral_pow, zero_pow (Nat.succ_ne_zero (2 * k + 1)), sub_zero]
    have hpow : x ^ (2 * k + 1 + 1) = x ^ (2 * (k + 1)) := by ring
    rw [hpow, div_div]
    congr 1
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    ring

/-- Volume identity `a_{x, k} = vol(Δ^k_{x^2 / 2})` for `0 ≤ x` (Lemma `\label{r1}`). -/
theorem simplexMoment_eq_volume_orderedSimplex {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    simplexMoment x k = (volume (orderedSimplex k (x ^ 2 / 2))).toReal := by
  have hx2 : 0 ≤ x ^ 2 / 2 := by positivity
  rw [simplexMoment_eq hx, volume_orderedSimplex hx2, div_pow, ← pow_mul, mul_comm 2 k, div_div]

/-- Double-factorial identity `a_{x, k} = (2k - 1)!! * (x^{2k} / (2k)!)` for `0 ≤ x`
(Lemma `\label{r1}`). -/
theorem simplexMoment_eq_doubleFactorial {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    simplexMoment x k =
      ((2 * k - 1).doubleFactorial : ℝ) * (x ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
  have hfac : (2 * k).factorial = 2 ^ k * k.factorial * (2 * k - 1).doubleFactorial := by
    cases k with
    | zero => simp
    | succ m =>
      have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
      have h2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [h2, h1, Nat.factorial_eq_mul_doubleFactorial, ← h1, Nat.doubleFactorial_two_mul,
        mul_assoc]
  have hfacR :
      ((2 * k).factorial : ℝ) =
        2 ^ k * (k.factorial : ℝ) * ((2 * k - 1).doubleFactorial : ℝ) := by
    exact_mod_cast hfac
  have hne1 : (2 : ℝ) ^ k * (k.factorial : ℝ) ≠ 0 := by positivity
  have hne2 : ((2 * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [simplexMoment_eq hx, hfacR]
  field_simp [hne1, hne2]

/-- Link between continuous Stirling coefficients and simplex moments
`\widetilde{r}_{n, k} = a_{n - 1, n - k}` for `0 < k ≤ n` (Section 3, Eq. (2)). -/
theorem rTildeCoeff_eq_simplexMoment {n k : ℕ} (hk0 : 0 < k) (hkn : k ≤ n) :
    (rTildeCoeff n k : ℝ) = simplexMoment ((n - 1 : ℕ) : ℝ) (n - k) := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : 1 ≤ n := by omega
  rw [rTildeCoeff_def, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hn0),
    ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hk0, hkn⟩ h),
    simplexMoment_eq (Nat.cast_nonneg _) (n - k)]
  push_cast [Nat.cast_sub hn1]
  rfl

end Papers.arxiv_2401_10004

end
