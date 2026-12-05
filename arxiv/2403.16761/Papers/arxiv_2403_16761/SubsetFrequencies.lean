module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Jin, Shreyas Singh, Zhuo Zhang, AJ
   Hildebrand, "On the Continued Fraction Expansion of Almost All Real Numbers",
   arXiv:2403.16761, https://arxiv.org/abs/2403.16761, DOI:
   https://doi.org/10.2140/involve.2025.18.583. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2403_16761.GaussKuzmin

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Shifted Prime Power and Shifted Power Continued-Fraction Digit Frequencies

This module formalizes the closed-form subset continued-fraction digit frequency theorems of Alex
Jin, Shreyas Singh, Zhuo Zhang, and AJ Hildebrand, *On the Continued Fraction Expansion of Almost
All Real Numbers* (`arXiv:2403.16761`), under standard Lean axioms.

## Main declarations

- `shiftedPrimePowers`, `shiftedSquares`, `shiftedPowers`: digit subsets `{p^k - 1 : p prime}`,
  `{n^2 - 1 : n > 1}`, and `{n^k - 1 : n > 1}`.
- `subsetProb_shiftedPrimePowers`, `ae_tendsto_subsetFreq_shiftedPrimePowers`,
  `riemannZeta_two_mul_im_eq_zero`, `riemannZeta_two_mul_re_pos`,
  `norm_riemannZeta_two_mul_eq_re`, `subsetProb_shiftedPrimes`,
  `ae_tendsto_subsetFreq_shiftedPrimes`: closed-form frequencies `log₂ ζ(2k)` and `log₂(π² / 6)`
  via Euler's product formula, together with reality and positivity of `ζ(2k)`.
- `subsetProb_shiftedSquares`, `ae_tendsto_subsetFreq_shiftedSquares`: closed-form frequency
  `log₂(8π / (e^π - e^{-π}))` via telescoping and Euler's sine product at `z = i`.
- `subsetProb_shiftedPowers`, `ae_tendsto_subsetFreq_shiftedPowers`: closed-form frequency
  `-log₂ |1 / (2 k π^{k - 1}) ∏_{h = 1}^{k - 1} sin(π exp(π i h / k))|` for `k ≥ 2`.

## Source correspondence

- `cf-paper-arxiv.tex`:
  `shiftedPrimePowers`, `subsetProb_shiftedPrimePowers`,
  `ae_tendsto_subsetFreq_shiftedPrimePowers`, `subsetProb_shiftedPrimes`,
  `ae_tendsto_subsetFreq_shiftedPrimes`.
- `cf-paper-arxiv.tex`:
  `shiftedSquares`, `subsetProb_shiftedSquares`, `ae_tendsto_subsetFreq_shiftedSquares`.
- `cf-paper-arxiv.tex`:
  `shiftedPowers`, `subsetProb_shiftedPowers`, `ae_tendsto_subsetFreq_shiftedPowers`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped BigOperators

namespace Papers.arxiv_2403_16761

/-! ### Shifted Prime Power and Shifted Power Digit Sets -/

/-- The set of shifted `k`-th powers of primes `{p^k - 1 : p prime}`. -/
def shiftedPrimePowers (k : ℕ) : Set ℕ :=
  {a : ℕ | ∃ p : ℕ, p.Prime ∧ a = p ^ k - 1}

/-- The set of shifted squares `{n^2 - 1 : n > 1}`. -/
def shiftedSquares : Set ℕ :=
  {a : ℕ | ∃ n : ℕ, 1 < n ∧ a = n ^ 2 - 1}

/-- The set of shifted `k`-th powers `{n^k - 1 : n > 1}`. -/
def shiftedPowers (k : ℕ) : Set ℕ :=
  {a : ℕ | ∃ n : ℕ, 1 < n ∧ a = n ^ k - 1}

/-- Every element of `shiftedPrimePowers k` (`k ≥ 1`) is a positive integer. -/
lemma one_le_of_mem_shiftedPrimePowers {k : ℕ} (hk : 1 ≤ k) {a : ℕ}
    (ha : a ∈ shiftedPrimePowers k) : 1 ≤ a := by
  rcases ha with ⟨p, hp, rfl⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hpow : 2 ≤ p ^ k :=
    calc
      2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      _ ≤ p ^ k := Nat.pow_le_pow_left hp2 k
  omega

/-- Every element of `shiftedPowers k` (`k ≥ 1`) is a positive integer. -/
lemma one_le_of_mem_shiftedPowers {k : ℕ} (hk : 1 ≤ k) {a : ℕ}
    (ha : a ∈ shiftedPowers k) : 1 ≤ a := by
  rcases ha with ⟨n, hn, rfl⟩
  have hn2 : 2 ≤ n := hn
  have hpow : 2 ≤ n ^ k :=
    calc
      2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      _ ≤ n ^ k := Nat.pow_le_pow_left hn2 k
  omega

/-- Every element of `shiftedSquares` is a positive integer. -/
lemma one_le_of_mem_shiftedSquares {a : ℕ} (ha : a ∈ shiftedSquares) : 1 ≤ a :=
  one_le_of_mem_shiftedPowers (k := 2) (by omega) ha

/-- The set `shiftedPowers 2` coincides definitionally with `shiftedSquares`. -/
lemma shiftedPowers_two_eq_shiftedSquares : shiftedPowers 2 = shiftedSquares := rfl

/-! ### Shifted Prime Powers and the Riemann Zeta Function -/

/-- Bijection between `Nat.Primes` and `shiftedPrimePowers k` (`k ≥ 1`) sending `p` to `p^k - 1`. -/
private noncomputable def equivPrimesShiftedPrimePowers {k : ℕ} (hk : 1 ≤ k) :
    Nat.Primes ≃ shiftedPrimePowers k :=
  Equiv.ofBijective
    (fun p : Nat.Primes ↦ ⟨(p : ℕ) ^ k - 1, (p : ℕ), p.2, rfl⟩)
    ⟨by
      intro p q hpq
      have hsub : (p : ℕ) ^ k - 1 = (q : ℕ) ^ k - 1 := congrArg Subtype.val hpq
      have hp1 : 1 ≤ (p : ℕ) ^ k := one_le_pow₀ p.2.one_le
      have hq1 : 1 ≤ (q : ℕ) ^ k := one_le_pow₀ q.2.one_le
      have hpow : (p : ℕ) ^ k = (q : ℕ) ^ k := by omega
      exact Subtype.ext (Nat.pow_left_injective (by omega : k ≠ 0) hpow),
     by
      rintro ⟨a, p, hp, rfl⟩
      exact ⟨⟨p, hp⟩, rfl⟩⟩

private lemma equivPrimesShiftedPrimePowers_val {k : ℕ} (hk : 1 ≤ k) (p : Nat.Primes) :
    ((equivPrimesShiftedPrimePowers hk p : shiftedPrimePowers k) : ℕ) = (p : ℕ) ^ k - 1 := rfl

/-- Complex Euler product identification of the real infinite product over `shiftedPrimePowers k`
with `riemannZeta (2 * k)` for every `k ≥ 1`. -/
private lemma riemannZeta_two_mul_eq_ofReal_tprod {k : ℕ} (hk : 1 ≤ k) :
    riemannZeta (2 * (k : ℂ)) =
      ((∏' a : shiftedPrimePowers k, (1 - 1 / (((a : ℕ) : ℝ) + 1) ^ 2)⁻¹ : ℝ) : ℂ) := by
  let P : ℝ := ∏' a : shiftedPrimePowers k, (1 - 1 / (((a : ℕ) : ℝ) + 1) ^ 2)⁻¹
  have hP_prod : HasProd
      (fun a : shiftedPrimePowers k ↦ (1 - 1 / (((a : ℕ) : ℝ) + 1) ^ 2)⁻¹) P :=
    (multipliable_one_sub_inv_sq_inv (fun _ ha ↦ one_le_of_mem_shiftedPrimePowers hk ha)).hasProd
  have hP_primes : HasProd
      (fun p : Nat.Primes ↦ ((1 : ℝ) - 1 / ((p : ℕ) : ℝ) ^ (2 * k))⁻¹) P := by
    have hreidx := (equivPrimesShiftedPrimePowers hk).hasProd_iff.mpr hP_prod
    refine hreidx.congr_fun fun p ↦ ?_
    have hp1 : 1 ≤ (p : ℕ) ^ k := one_le_pow₀ p.2.one_le
    have hcast : ((((p : ℕ) ^ k - 1 : ℕ) : ℝ) + 1) = ((p : ℕ) : ℝ) ^ k := by
      have hnat : ((p : ℕ) ^ k - 1) + 1 = (p : ℕ) ^ k := Nat.sub_add_cancel hp1
      exact_mod_cast hnat
    rw [Function.comp_apply, equivPrimesShiftedPrimePowers_val, hcast, ← pow_mul, mul_comm k 2]
  have hP_complex : HasProd
      (fun p : Nat.Primes ↦ ((1 : ℂ) - ((p : ℕ) : ℂ) ^ (-(2 * (k : ℂ))))⁻¹) (P : ℂ) := by
    have hmap := hP_primes.map Complex.ofRealHom Complex.continuous_ofReal
    refine hmap.congr_fun fun p ↦ ?_
    dsimp only [Function.comp_apply, Complex.ofRealHom_eq_coe]
    push_cast
    congr 2
    rw [Complex.cpow_neg, one_div]
    congr 1
    have h2k : (2 * (k : ℂ)) = ((2 * k : ℕ) : ℂ) := by push_cast; ring
    rw [h2k, Complex.cpow_natCast]
  have hs : 1 < (2 * (k : ℂ)).re := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.natCast_re, Complex.im_ofNat,
      Complex.natCast_im, mul_zero, sub_zero]
    linarith
  rw [← riemannZeta_eulerProduct_tprod hs]
  exact hP_complex.tprod_eq

/-- For every `k ≥ 1`, `riemannZeta (2 * k)` has zero imaginary part. -/
theorem riemannZeta_two_mul_im_eq_zero {k : ℕ} (hk : 1 ≤ k) :
    (riemannZeta (2 * (k : ℂ))).im = 0 := by
  rw [riemannZeta_two_mul_eq_ofReal_tprod hk, Complex.ofReal_im]

/-- For every `k ≥ 1`, the real part of `riemannZeta (2 * k)` is strictly positive. -/
theorem riemannZeta_two_mul_re_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < (riemannZeta (2 * (k : ℂ))).re := by
  rw [riemannZeta_two_mul_eq_ofReal_tprod hk, Complex.ofReal_re]
  exact tprod_one_sub_inv_sq_inv_pos (fun _ ha ↦ one_le_of_mem_shiftedPrimePowers hk ha)

/-- For every `k ≥ 1`, `‖riemannZeta (2 * k)‖ = (riemannZeta (2 * k)).re`. -/
theorem norm_riemannZeta_two_mul_eq_re {k : ℕ} (hk : 1 ≤ k) :
    ‖riemannZeta (2 * (k : ℂ))‖ = (riemannZeta (2 * (k : ℂ))).re := by
  rw [riemannZeta_two_mul_eq_ofReal_tprod hk, Complex.norm_real, Complex.ofReal_re]
  exact abs_of_pos
    (tprod_one_sub_inv_sq_inv_pos (fun _ ha ↦ one_le_of_mem_shiftedPrimePowers hk ha))

/-- Subset probability formula for shifted prime powers:
`subsetProb (shiftedPrimePowers k) = log₂ ζ(2k)` for every `k ≥ 1`. -/
theorem subsetProb_shiftedPrimePowers {k : ℕ} (hk : 1 ≤ k) :
    subsetProb (shiftedPrimePowers k) = Real.logb 2 (riemannZeta (2 * (k : ℂ))).re := by
  rw [subsetProb_def, riemannZeta_two_mul_eq_ofReal_tprod hk, Complex.ofReal_re]

/-- Almost every real number has asymptotic frequency `log₂ ζ(2k)` for continued-fraction digits
of the form `p^k - 1` (`p` prime, `k ≥ 1`). -/
theorem ae_tendsto_subsetFreq_shiftedPrimePowers {k : ℕ} (hk : 1 ≤ k) :
    ∀ᵐ x ∂(volume : Measure ℝ),
      Tendsto (subsetFreq (shiftedPrimePowers k) x) atTop
        (𝓝 (Real.logb 2 (riemannZeta (2 * (k : ℂ))).re)) := by
  rw [← subsetProb_shiftedPrimePowers hk]
  exact ae_tendsto_subsetFreq (fun _ ha ↦ one_le_of_mem_shiftedPrimePowers hk ha)

/-- Specialization to shifted primes: `subsetProb (shiftedPrimePowers 1) = log₂(π² / 6)`. -/
theorem subsetProb_shiftedPrimes :
    subsetProb (shiftedPrimePowers 1) = Real.logb 2 (Real.pi ^ 2 / 6) := by
  rw [subsetProb_shiftedPrimePowers (le_refl 1)]
  have hzeta : riemannZeta (2 * ((1 : ℕ) : ℂ)) = (Real.pi : ℂ) ^ 2 / 6 := by
    simpa using riemannZeta_two
  rw [hzeta]
  have hre : (((Real.pi : ℂ) ^ 2 / 6) : ℂ).re = Real.pi ^ 2 / 6 := by
    rw [show ((Real.pi : ℂ) ^ 2 / 6 : ℂ) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
  rw [hre]

/-- Almost every real number has asymptotic frequency `log₂(π² / 6)` for shifted prime
continued-fraction digits `p - 1`. -/
theorem ae_tendsto_subsetFreq_shiftedPrimes :
    ∀ᵐ x ∂(volume : Measure ℝ),
      Tendsto (subsetFreq (shiftedPrimePowers 1) x) atTop (𝓝 (Real.logb 2 (Real.pi ^ 2 / 6))) := by
  rw [← subsetProb_shiftedPrimes]
  exact ae_tendsto_subsetFreq (fun _ ha ↦ one_le_of_mem_shiftedPrimePowers (le_refl 1) ha)

/-! ### Shifted Squares via Telescoping and Euler's Sine Product -/

/-- Finite telescoping product `∏_{m < N} (1 - 1 / (m + 2)^2) = (N + 2) / (2 (N + 1))`. -/
private lemma prod_range_one_sub_inv_sq_shift (N : ℕ) :
    ∏ m ∈ Finset.range N, ((1 : ℝ) - 1 / ((m + 2 : ℕ) : ℝ) ^ 2) =
      ((N : ℝ) + 2) / (2 * ((N : ℝ) + 1)) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.prod_range_succ, ih]
    have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (N : ℝ) + 2 ≠ 0 := by positivity
    push_cast
    field_simp [h1, h2]
    ring

/-- The infinite telescoping product `∏_{m ≥ 0} (1 - 1 / (m + 2)^2) = 1 / 2`. -/
theorem hasProd_one_sub_inv_sq_shift :
    HasProd (fun m : ℕ ↦ (1 : ℝ) - 1 / ((m + 2 : ℕ) : ℝ) ^ 2) (1 / 2) := by
  let e : ℕ ≃ Set.Ici (1 : ℕ) :=
    Equiv.ofBijective (fun m : ℕ ↦ ⟨m + 1, Set.mem_Ici.mpr (by omega)⟩)
      ⟨fun _ _ h ↦ by simpa using congrArg Subtype.val h,
       fun ⟨a, ha⟩ ↦ ⟨a - 1, Subtype.ext (Nat.sub_add_cancel ha)⟩⟩
  have hmult : Multipliable (fun m : ℕ ↦ (1 : ℝ) - 1 / ((m + 2 : ℕ) : ℝ) ^ 2) := by
    have h0 := (multipliable_one_sub_inv_sq (A := Set.Ici (1 : ℕ)) (fun _ ha ↦ ha))
    have h1 := e.multipliable_iff.mpr h0
    refine h1.congr fun m ↦ ?_
    change 1 - 1 / (((m + 1 : ℕ) : ℝ) + 1) ^ 2 = 1 - 1 / ((m + 2 : ℕ) : ℝ) ^ 2
    push_cast
    ring
  have htend : Tendsto
      (fun N : ℕ ↦ ∏ m ∈ Finset.range N, ((1 : ℝ) - 1 / ((m + 2 : ℕ) : ℝ) ^ 2))
      atTop (𝓝 (1 / 2 : ℝ)) := by
    simp_rw [prod_range_one_sub_inv_sq_shift]
    have hrewrite : (fun N : ℕ ↦ ((N : ℝ) + 2) / (2 * ((N : ℝ) + 1))) =
        fun N : ℕ ↦ (1 / 2 : ℝ) * (1 + 1 / ((N : ℝ) + 1)) := by
      ext N
      have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
      field_simp [h1]
      ring
    rw [hrewrite]
    have hzero : Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim := (tendsto_const_nhds (x := (1 : ℝ)).add hzero).const_mul (1 / 2 : ℝ)
    simpa only [add_zero, mul_one] using hlim
  have heq : (∏' m : ℕ, ((1 : ℝ) - 1 / ((m + 2 : ℕ) : ℝ) ^ 2)) = 1 / 2 :=
    tendsto_nhds_unique hmult.hasProd.tendsto_prod_nat htend
  exact heq ▸ hmult.hasProd

/-- Evaluation of `sin(π i) / (2 π i)` as `(e^π - e^{-π}) / (4 π)`. -/
private lemma complex_sin_pi_I_div :
    Complex.sin ((Real.pi : ℂ) * Complex.I) / (2 * (Real.pi : ℂ) * Complex.I) =
      (((Real.exp Real.pi - Real.exp (-Real.pi)) / (4 * Real.pi) : ℝ) : ℂ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  rw [Complex.sin]
  have h1 : -((Real.pi : ℂ) * Complex.I) * Complex.I = (Real.pi : ℂ) := by
    rw [neg_mul, mul_assoc, Complex.I_mul_I, mul_neg_one, neg_neg]
  have h2 : (Real.pi : ℂ) * Complex.I * Complex.I = -(Real.pi : ℂ) := by
    rw [mul_assoc, Complex.I_mul_I, mul_neg_one]
  rw [h1, h2]
  push_cast
  rw [← Complex.ofReal_exp, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
  field_simp [hpi, hI]
  ring

/-- The infinite product `∏_{m ≥ 0} (1 + 1 / (m + 2)^2) = (e^π - e^{-π}) / (4 π)` from Euler's
sine product at `z = i`. -/
theorem hasProd_one_add_inv_sq_shift :
    HasProd (fun m : ℕ ↦ (1 : ℝ) + 1 / ((m + 2 : ℕ) : ℝ) ^ 2)
      ((Real.exp Real.pi - Real.exp (-Real.pi)) / (4 * Real.pi)) := by
  have hpos : ∀ m : ℕ, 0 < (1 : ℝ) + 1 / ((m + 2 : ℕ) : ℝ) ^ 2 := fun m ↦ by positivity
  have hsum_log : Summable (fun m : ℕ ↦ Real.log ((1 : ℝ) + 1 / ((m + 2 : ℕ) : ℝ) ^ 2)) := by
    have hdom : Summable (fun m : ℕ ↦ (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ^ 2) :=
      (Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective (add_left_injective 2)
    refine Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_) hdom
    · exact Real.log_nonneg (by linarith [show (0 : ℝ) ≤ 1 / ((m + 2 : ℕ) : ℝ) ^ 2 by positivity])
    · have hle := Real.log_le_sub_one_of_pos (hpos m)
      linarith
  have hmult : Multipliable (fun m : ℕ ↦ (1 : ℝ) + 1 / ((m + 2 : ℕ) : ℝ) ^ 2) :=
    Real.multipliable_of_summable_log hpos hsum_log
  have heuler := (Complex.tendsto_euler_sin_prod Complex.I).comp (tendsto_add_atTop_nat 1)
  have hpiI : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have heuler_div := heuler.div_const (2 * (Real.pi : ℂ) * Complex.I)
  rw [complex_sin_pi_I_div] at heuler_div
  have hcomp_re : Tendsto
      (fun N : ℕ ↦ (((Real.pi : ℂ) * Complex.I *
        ∏ j ∈ Finset.range (N + 1), ((1 : ℂ) - Complex.I ^ 2 / ((j : ℂ) + 1) ^ 2)) /
        (2 * (Real.pi : ℂ) * Complex.I)).re)
      atTop (𝓝 ((Real.exp Real.pi - Real.exp (-Real.pi)) / (4 * Real.pi))) := by
    have hre := (Complex.continuous_re.tendsto _).comp heuler_div
    rw [Complex.ofReal_re] at hre
    exact hre
  have htend : Tendsto
      (fun N : ℕ ↦ ∏ m ∈ Finset.range N, ((1 : ℝ) + 1 / ((m + 2 : ℕ) : ℝ) ^ 2))
      atTop (𝓝 ((Real.exp Real.pi - Real.exp (-Real.pi)) / (4 * Real.pi))) := by
    refine hcomp_re.congr fun N ↦ ?_
    rw [Finset.prod_range_succ']
    have hzero_term : (1 : ℂ) - Complex.I ^ 2 / (((0 : ℕ) : ℂ) + 1) ^ 2 = 2 := by
      simp only [Nat.cast_zero, zero_add, one_pow, div_one, Complex.I_sq, sub_neg_eq_add]
      norm_num
    rw [hzero_term]
    have hprod_eq :
        ∏ m ∈ Finset.range N, ((1 : ℂ) - Complex.I ^ 2 / (((m + 1 : ℕ) : ℂ) + 1) ^ 2) =
        ((∏ m ∈ Finset.range N, ((1 : ℝ) + 1 / ((m + 2 : ℕ) : ℝ) ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      simp only [Complex.I_sq, neg_div, sub_neg_eq_add, Complex.ofReal_add, Complex.ofReal_one,
        Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
      push_cast
      ring
    rw [hprod_eq]
    have hcancel :
        (Real.pi : ℂ) * Complex.I *
          (((∏ m ∈ Finset.range N, ((1 : ℝ) + 1 / ((m + 2 : ℕ) : ℝ) ^ 2) : ℝ) : ℂ) * 2) /
          (2 * (Real.pi : ℂ) * Complex.I) =
        ((∏ m ∈ Finset.range N, ((1 : ℝ) + 1 / ((m + 2 : ℕ) : ℝ) ^ 2) : ℝ) : ℂ) := by
      field_simp [hpiI]
    rw [hcancel, Complex.ofReal_re]
  have heq : (∏' m : ℕ, ((1 : ℝ) + 1 / ((m + 2 : ℕ) : ℝ) ^ 2)) =
      (Real.exp Real.pi - Real.exp (-Real.pi)) / (4 * Real.pi) :=
    tendsto_nhds_unique hmult.hasProd.tendsto_prod_nat htend
  exact heq ▸ hmult.hasProd

/-- Bijection between `ℕ` and `shiftedPowers k` (`k ≥ 1`) sending `m` to `(m + 2)^k - 1`. -/
private noncomputable def equivNatShiftedPowers {k : ℕ} (hk : 1 ≤ k) :
    ℕ ≃ shiftedPowers k :=
  Equiv.ofBijective
    (fun m : ℕ ↦ ⟨(m + 2) ^ k - 1, ⟨m + 2, by omega, rfl⟩⟩)
    ⟨by
      intro m n hmn
      have hsub : (m + 2) ^ k - 1 = (n + 2) ^ k - 1 := congrArg Subtype.val hmn
      have hm1 : 1 ≤ (m + 2) ^ k := one_le_pow₀ (by omega)
      have hn1 : 1 ≤ (n + 2) ^ k := one_le_pow₀ (by omega)
      have hpow : (m + 2) ^ k = (n + 2) ^ k := by omega
      have hadd := Nat.pow_left_injective (by omega : k ≠ 0) hpow
      omega,
     by
      rintro ⟨a, n, hn, rfl⟩
      refine ⟨n - 2, Subtype.ext ?_⟩
      change (n - 2 + 2) ^ k - 1 = n ^ k - 1
      rw [show n - 2 + 2 = n by omega]⟩

private lemma equivNatShiftedPowers_val {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    ((equivNatShiftedPowers hk m : shiftedPowers k) : ℕ) = (m + 2) ^ k - 1 := rfl

/-- Subset probability formula for shifted squares:
`subsetProb shiftedSquares = log₂(8 π / (e^π - e^{-π}))`. -/
theorem subsetProb_shiftedSquares :
    subsetProb shiftedSquares =
      Real.logb 2 (8 * Real.pi / (Real.exp Real.pi - Real.exp (-Real.pi))) := by
  rw [← shiftedPowers_two_eq_shiftedSquares,
    subsetProb_eq_neg_logb_tprod (fun _ ha ↦ one_le_of_mem_shiftedPowers (by omega) ha)]
  have hmul := hasProd_one_sub_inv_sq_shift.mul hasProd_one_add_inv_sq_shift
  have hprod_nat : HasProd (fun m : ℕ ↦ (1 : ℝ) - 1 / ((m + 2 : ℕ) : ℝ) ^ 4)
      ((Real.exp Real.pi - Real.exp (-Real.pi)) / (8 * Real.pi)) := by
    have hval : (1 / 2 : ℝ) * ((Real.exp Real.pi - Real.exp (-Real.pi)) / (4 * Real.pi)) =
        (Real.exp Real.pi - Real.exp (-Real.pi)) / (8 * Real.pi) := by ring
    rw [hval] at hmul
    refine hmul.congr_fun fun m ↦ ?_
    ring
  have hprod_sq : HasProd (fun a : shiftedPowers 2 ↦ (1 : ℝ) - 1 / (((a : ℕ) : ℝ) + 1) ^ 2)
      ((Real.exp Real.pi - Real.exp (-Real.pi)) / (8 * Real.pi)) := by
    refine (equivNatShiftedPowers (k := 2) (by omega)).hasProd_iff.mp ?_
    refine hprod_nat.congr_fun fun m ↦ ?_
    have hm1 : 1 ≤ (m + 2) ^ 2 := one_le_pow₀ (by omega)
    have hcast : ((((m + 2) ^ 2 - 1 : ℕ) : ℝ) + 1) = ((m + 2 : ℕ) : ℝ) ^ 2 := by
      have hnat : ((m + 2) ^ 2 - 1) + 1 = (m + 2) ^ 2 := Nat.sub_add_cancel hm1
      exact_mod_cast hnat
    rw [Function.comp_apply, equivNatShiftedPowers_val, hcast]
    ring
  rw [hprod_sq.tprod_eq, ← Real.logb_inv, inv_div]

/-- Almost every real number has asymptotic frequency `log₂(8 π / (e^π - e^{-π}))` for shifted
square continued-fraction digits `n² - 1` (`n > 1`). -/
theorem ae_tendsto_subsetFreq_shiftedSquares :
    ∀ᵐ x ∂(volume : Measure ℝ),
      Tendsto (subsetFreq shiftedSquares x) atTop
        (𝓝 (Real.logb 2 (8 * Real.pi / (Real.exp Real.pi - Real.exp (-Real.pi))))) := by
  rw [← subsetProb_shiftedSquares]
  exact ae_tendsto_subsetFreq (fun _ ha ↦ one_le_of_mem_shiftedSquares ha)

/-! ### Shifted `k`-th Powers via Roots of Unity and Euler's Sine Product -/

/-- Auxiliary identity `exp(π i h / k)^2 = (exp(2 π i / k))^h`. -/
private lemma exp_pi_I_div_sq (k h : ℕ) :
    Complex.exp (Real.pi * Complex.I * (h : ℂ) / (k : ℂ)) ^ 2 =
      Complex.exp (2 * Real.pi * Complex.I / (k : ℂ)) ^ h := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Polynomial factorization `X^k - 1 = ∏_{h < k} (X - exp(2 π i / k)^h)` over `ℂ`. -/
private lemma X_pow_sub_one_eq_prod_range {k : ℕ} (hk : 1 ≤ k) :
    (Polynomial.X ^ k - 1 : Polynomial ℂ) =
      ∏ h ∈ Finset.range k,
        (Polynomial.X - Polynomial.C (Complex.exp (2 * Real.pi * Complex.I / (k : ℂ)) ^ h)) := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (k : ℂ))
  have hζ : IsPrimitiveRoot ζ k := Complex.isPrimitiveRoot_exp k (by omega)
  have himg : (Finset.range k).image (fun h : ℕ ↦ ζ ^ h) = Polynomial.nthRootsFinset k (1 : ℂ) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro w hw
      rcases Finset.mem_image.mp hw with ⟨h, _, rfl⟩
      rw [Polynomial.mem_nthRootsFinset (by omega : 0 < k)]
      rw [← pow_mul, mul_comm h k, pow_mul, hζ.pow_eq_one, one_pow]
    · rw [Finset.card_image_of_injOn hζ.injOn_pow, Finset.card_range, hζ.card_nthRootsFinset]
  rw [Polynomial.X_pow_sub_one_eq_prod (by omega : 0 < k) hζ, ← himg,
    Finset.prod_image hζ.injOn_pow]

/-- Root-of-unity factorization `1 - z^k = ∏_{h < k} (1 - z * exp(π i h / k)^2)` for `k ≥ 1`. -/
theorem one_sub_pow_eq_prod_exp {k : ℕ} (hk : 1 ≤ k) (z : ℂ) :
    1 - z ^ k =
      ∏ h ∈ Finset.range k,
        (1 - z * Complex.exp (Real.pi * Complex.I * (h : ℂ) / (k : ℂ)) ^ 2) := by
  by_cases hz : z = 0
  · subst hz
    simp [zero_pow (by omega : k ≠ 0)]
  · have heval := congrArg (Polynomial.eval z⁻¹) (X_pow_sub_one_eq_prod_range hk)
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_prod, Polynomial.eval_C] at heval
    have hmul := congrArg (fun w : ℂ ↦ z ^ k * w) heval
    have hlhs : z ^ k * ((z⁻¹) ^ k - 1) = 1 - z ^ k := by
      rw [mul_sub, mul_one, ← mul_pow, mul_inv_cancel₀ hz, one_pow]
    have hrhs :
        z ^ k * ∏ h ∈ Finset.range k,
            (z⁻¹ - Complex.exp (2 * Real.pi * Complex.I / (k : ℂ)) ^ h) =
          ∏ h ∈ Finset.range k,
            (1 - z * Complex.exp (Real.pi * Complex.I * (h : ℂ) / (k : ℂ)) ^ 2) := by
      have hzk : z ^ k = ∏ _h ∈ Finset.range k, z := by simp
      rw [hzk, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun h _ ↦ ?_
      rw [mul_sub, mul_inv_cancel₀ hz, exp_pi_I_div_sq]
    exact hlhs.symm.trans (hmul.trans hrhs)

/-- Decomposition of `Finset.range k` as `insert 0 (Finset.Icc 1 (k - 1))` for `k ≥ 1`. -/
private lemma range_eq_insert_zero_Icc {k : ℕ} (hk : 1 ≤ k) :
    Finset.range k = insert 0 (Finset.Icc 1 (k - 1)) := by
  ext h
  simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
  omega

/-- Product identity `∏_{h = 1}^{k - 1} (1 - exp(π i h / k)^2) = k` for `k ≥ 1`. -/
theorem prod_Icc_one_sub_exp_sq {k : ℕ} (hk : 1 ≤ k) :
    ∏ h ∈ Finset.Icc 1 (k - 1),
      (1 - Complex.exp (Real.pi * Complex.I * (h : ℂ) / (k : ℂ)) ^ 2) = (k : ℂ) := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (k : ℂ))
  have hpoly := X_pow_sub_one_eq_prod_range hk
  rw [range_eq_insert_zero_Icc hk, Finset.prod_insert (by simp)] at hpoly
  simp only [pow_zero, map_one] at hpoly
  have hgeom : (Polynomial.X ^ k - 1 : Polynomial ℂ) =
      (Polynomial.X - 1) * ∑ i ∈ Finset.range k, Polynomial.X ^ i := by
    simpa [mul_comm] using (geom_sum_mul (Polynomial.X : Polynomial ℂ) k).symm
  have hcancel : (∑ i ∈ Finset.range k, (Polynomial.X : Polynomial ℂ) ^ i) =
      ∏ h ∈ Finset.Icc 1 (k - 1), (Polynomial.X - Polynomial.C (ζ ^ h)) := by
    apply mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (1 : ℂ))
    simpa [map_one] using hgeom.symm.trans hpoly
  have heval := congrArg (Polynomial.eval (1 : ℂ)) hcancel
  have hlhs : Polynomial.eval (1 : ℂ) (∑ i ∈ Finset.range k, (Polynomial.X : Polynomial ℂ) ^ i) =
      (k : ℂ) := by
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp
  rw [hlhs, Polynomial.eval_prod] at heval
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at heval
  refine Eq.trans ?_ heval.symm
  refine Finset.prod_congr rfl fun h _ ↦ ?_
  rw [exp_pi_I_div_sq]

/-- For `1 ≤ h ≤ k - 1`, the `n = 1` factor `1 - exp(π i h / k)^2` is nonzero. -/
private lemma one_sub_exp_sq_ne_zero {k h : ℕ} (h1 : 1 ≤ h) (hk : h ≤ k - 1) :
    1 - Complex.exp (Real.pi * Complex.I * (h : ℂ) / (k : ℂ)) ^ 2 ≠ 0 := by
  have hk_ne : k ≠ 0 := by omega
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (k : ℂ))) k :=
    Complex.isPrimitiveRoot_exp k hk_ne
  rw [exp_pi_I_div_sq, sub_ne_zero]
  intro heq
  have hpow1 : Complex.exp (2 * Real.pi * Complex.I / (k : ℂ)) ^ h = 1 := heq.symm
  have hdvd : k ∣ h := hζ.dvd_of_pow_eq_one h hpow1
  have hle : k ≤ h := Nat.le_of_dvd (by omega) hdvd
  omega

/-- Limit of the shifted Euler sine product at `ω_h = exp(π i h / k)` for `1 ≤ h ≤ k - 1`. -/
private lemma tendsto_prod_range_one_sub_exp_sq_div {k h : ℕ} (h1 : 1 ≤ h) (hk : h ≤ k - 1) :
    Tendsto
      (fun N : ℕ ↦ ∏ m ∈ Finset.range N,
        ((1 : ℂ) - Complex.exp (Real.pi * Complex.I * (h : ℂ) / (k : ℂ)) ^ 2 /
          ((m + 2 : ℕ) : ℂ) ^ 2))
      atTop
      (𝓝 (Complex.sin (Real.pi * Complex.exp (Real.pi * Complex.I * (h : ℂ) / (k : ℂ))) /
        ((Real.pi : ℂ) * Complex.exp (Real.pi * Complex.I * (h : ℂ) / (k : ℂ)) *
          (1 - Complex.exp (Real.pi * Complex.I * (h : ℂ) / (k : ℂ)) ^ 2)))) := by
  set ω : ℂ := Complex.exp (Real.pi * Complex.I * (h : ℂ) / (k : ℂ))
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hω : ω ≠ 0 := Complex.exp_ne_zero _
  have hsub : 1 - ω ^ 2 ≠ 0 := one_sub_exp_sq_ne_zero h1 hk
  have hden : (Real.pi : ℂ) * ω * (1 - ω ^ 2) ≠ 0 := mul_ne_zero (mul_ne_zero hpi hω) hsub
  have heuler := (Complex.tendsto_euler_sin_prod ω).comp (tendsto_add_atTop_nat 1)
  have hdiv := heuler.div_const ((Real.pi : ℂ) * ω * (1 - ω ^ 2))
  refine hdiv.congr fun N ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Finset.prod_range_succ']
  have h0 : (1 : ℂ) - ω ^ 2 / (((0 : ℕ) : ℂ) + 1) ^ 2 = 1 - ω ^ 2 := by simp
  rw [h0]
  have hprod :
      ∏ m ∈ Finset.range N, ((1 : ℂ) - ω ^ 2 / (((m + 1 : ℕ) : ℂ) + 1) ^ 2) =
      ∏ m ∈ Finset.range N, ((1 : ℂ) - ω ^ 2 / ((m + 2 : ℕ) : ℂ) ^ 2) := by
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    push_cast
    ring
  rw [hprod]
  field_simp [hden]

/-- Finite product of convergent sequences in `ℂ` converges to the product of their limits. -/
private lemma tendsto_finset_prod_complex {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ)
    (L : ι → ℂ) (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (L i))) :
    Tendsto (fun N : ℕ ↦ ∏ i ∈ s, f i N) atTop (𝓝 (∏ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_lim := hf a (Finset.mem_insert_self a s)
    have hs_lim := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hmul := ha_lim.mul hs_lim
    simpa only [Finset.prod_insert ha] using hmul

/-- Closed-form subset probability for shifted `k`-th powers (`k ≥ 2`):
`subsetProb (shiftedPowers k) =
  -log₂ ‖1 / (2 k π^{k - 1}) ∏_{h = 1}^{k - 1} sin(π exp(π i h / k))‖`. -/
theorem subsetProb_shiftedPowers {k : ℕ} (hk : 2 ≤ k) :
    subsetProb (shiftedPowers k) =
      -Real.logb 2
        ‖(1 : ℂ) / (2 * (k : ℂ) * (Real.pi : ℂ) ^ (k - 1)) *
          ∏ h ∈ Finset.Icc 1 (k - 1),
            Complex.sin (Real.pi * Complex.exp (Real.pi * Complex.I * (h : ℂ) / (k : ℂ)))‖ := by
  have hk1 : 1 ≤ k := by omega
  let ω : ℕ → ℂ := fun h ↦ Complex.exp (Real.pi * Complex.I * (h : ℂ) / (k : ℂ))
  let P : ℝ := ∏' a : shiftedPowers k, (1 - 1 / (((a : ℕ) : ℝ) + 1) ^ 2)
  have hP_pos : 0 < P := by
    have hlog_inv := summable_log_one_sub_inv_sq_inv (fun _ ha ↦ one_le_of_mem_shiftedPowers hk1 ha)
    have hlog :
        Summable (fun a : shiftedPowers k ↦ Real.log (1 - 1 / (((a : ℕ) : ℝ) + 1) ^ 2)) := by
      simpa [Real.log_inv] using hlog_inv.neg
    have hexp := Real.rexp_tsum_eq_tprod
      (fun a : shiftedPowers k ↦ one_sub_inv_add_one_sq_pos (one_le_of_mem_shiftedPowers hk1 a.2))
      hlog
    dsimp only [P]
    rw [← hexp]
    exact Real.exp_pos _
  have hP_prod : HasProd (fun a : shiftedPowers k ↦ (1 : ℝ) - 1 / (((a : ℕ) : ℝ) + 1) ^ 2) P :=
    (multipliable_one_sub_inv_sq (fun _ ha ↦ one_le_of_mem_shiftedPowers hk1 ha)).hasProd
  have hP_nat : HasProd (fun m : ℕ ↦ (1 : ℝ) - 1 / ((m + 2 : ℕ) : ℝ) ^ (2 * k)) P := by
    have hreidx := (equivNatShiftedPowers hk1).hasProd_iff.mpr hP_prod
    refine hreidx.congr_fun fun m ↦ ?_
    have hm1 : 1 ≤ (m + 2) ^ k := one_le_pow₀ (by omega)
    have hcast : ((((m + 2) ^ k - 1 : ℕ) : ℝ) + 1) = ((m + 2 : ℕ) : ℝ) ^ k := by
      have hnat : ((m + 2) ^ k - 1) + 1 = (m + 2) ^ k := Nat.sub_add_cancel hm1
      exact_mod_cast hnat
    rw [Function.comp_apply, equivNatShiftedPowers_val, hcast, ← pow_mul, mul_comm k 2]
  have htend_lhs : Tendsto
      (fun N : ℕ ↦ ∏ m ∈ Finset.range N, ((1 : ℂ) - 1 / ((m + 2 : ℕ) : ℂ) ^ (2 * k)))
      atTop (𝓝 (P : ℂ)) := by
    have h1 := (Complex.continuous_ofReal.tendsto P).comp hP_nat.tendsto_prod_nat
    refine h1.congr fun N ↦ ?_
    simp only [Function.comp_apply, Complex.ofReal_prod, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
  have htend_zero : Tendsto
      (fun N : ℕ ↦ ∏ m ∈ Finset.range N, ((1 : ℂ) - 1 / ((m + 2 : ℕ) : ℂ) ^ 2))
      atTop (𝓝 ((1 / 2 : ℝ) : ℂ)) := by
    have h1 := (Complex.continuous_ofReal.tendsto (1 / 2 : ℝ)).comp
      hasProd_one_sub_inv_sq_shift.tendsto_prod_nat
    refine h1.congr fun N ↦ ?_
    simp only [Function.comp_apply, Complex.ofReal_prod, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
  have htend_Icc : Tendsto
      (fun N : ℕ ↦ ∏ h ∈ Finset.Icc 1 (k - 1),
        ∏ m ∈ Finset.range N, ((1 : ℂ) - ω h ^ 2 / ((m + 2 : ℕ) : ℂ) ^ 2))
      atTop
      (𝓝 (∏ h ∈ Finset.Icc 1 (k - 1),
        (Complex.sin (Real.pi * ω h) / ((Real.pi : ℂ) * ω h * (1 - ω h ^ 2))))) := by
    refine tendsto_finset_prod_complex (Finset.Icc 1 (k - 1)) _ _ fun h hh ↦ ?_
    have hh' := Finset.mem_Icc.mp hh
    exact tendsto_prod_range_one_sub_exp_sq_div hh'.1 hh'.2
  have htend_rhs := htend_zero.mul htend_Icc
  have hseq_eq : ∀ N : ℕ,
      (∏ m ∈ Finset.range N, ((1 : ℂ) - 1 / ((m + 2 : ℕ) : ℂ) ^ (2 * k))) =
      (∏ m ∈ Finset.range N, ((1 : ℂ) - 1 / ((m + 2 : ℕ) : ℂ) ^ 2)) *
        ∏ h ∈ Finset.Icc 1 (k - 1),
          ∏ m ∈ Finset.range N, ((1 : ℂ) - ω h ^ 2 / ((m + 2 : ℕ) : ℂ) ^ 2) := by
    intro N
    have hfactor : ∀ m : ℕ,
        ((1 : ℂ) - 1 / ((m + 2 : ℕ) : ℂ) ^ (2 * k)) =
        ∏ h ∈ Finset.range k, ((1 : ℂ) - ω h ^ 2 / ((m + 2 : ℕ) : ℂ) ^ 2) := by
      intro m
      have hpow : (1 : ℂ) / ((m + 2 : ℕ) : ℂ) ^ (2 * k) =
          ((1 : ℂ) / ((m + 2 : ℕ) : ℂ) ^ 2) ^ k := by
        rw [div_pow, one_pow, ← pow_mul]
      rw [hpow, one_sub_pow_eq_prod_exp hk1]
      refine Finset.prod_congr rfl fun h _ ↦ ?_
      dsimp only [ω]
      ring
    simp_rw [hfactor]
    rw [Finset.prod_comm, range_eq_insert_zero_Icc hk1, Finset.prod_insert (by simp)]
    congr 1
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    have hω0 : ω 0 = 1 := by simp [ω]
    rw [hω0, one_pow]
  have hP_eq : (P : ℂ) =
      ((1 / 2 : ℝ) : ℂ) *
        ∏ h ∈ Finset.Icc 1 (k - 1),
          (Complex.sin (Real.pi * ω h) / ((Real.pi : ℂ) * ω h * (1 - ω h ^ 2))) :=
    tendsto_nhds_unique htend_lhs (htend_rhs.congr (fun N ↦ (hseq_eq N).symm))
  have hprod_div :
      (∏ h ∈ Finset.Icc 1 (k - 1),
        (Complex.sin (Real.pi * ω h) / ((Real.pi : ℂ) * ω h * (1 - ω h ^ 2)))) =
      (∏ h ∈ Finset.Icc 1 (k - 1), Complex.sin (Real.pi * ω h)) /
        ((Real.pi : ℂ) ^ (k - 1) * (∏ h ∈ Finset.Icc 1 (k - 1), ω h) * (k : ℂ)) := by
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Nat.card_Icc, show k - 1 + 1 - 1 = k - 1 by omega,
      prod_Icc_one_sub_exp_sq hk1]
  have hP_simp : (P : ℂ) =
      ((1 : ℂ) / (2 * (k : ℂ) * (Real.pi : ℂ) ^ (k - 1)) *
        ∏ h ∈ Finset.Icc 1 (k - 1), Complex.sin (Real.pi * ω h)) /
        (∏ h ∈ Finset.Icc 1 (k - 1), ω h) := by
    rw [hP_eq, hprod_div]
    push_cast
    ring
  have hnorm_ω : ‖∏ h ∈ Finset.Icc 1 (k - 1), ω h‖ = 1 := by
    rw [norm_prod]
    refine Finset.prod_eq_one fun h _ ↦ ?_
    dsimp only [ω]
    rw [Complex.norm_exp]
    have hre : (Real.pi * Complex.I * (h : ℂ) / (k : ℂ)).re = 0 := by
      rw [show (Real.pi : ℂ) * Complex.I * (h : ℂ) / (k : ℂ) =
          (((Real.pi * (h : ℝ) / (k : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      simp [Complex.mul_re]
    rw [hre, Real.exp_zero]
  have hP_norm : P =
      ‖(1 : ℂ) / (2 * (k : ℂ) * (Real.pi : ℂ) ^ (k - 1)) *
        ∏ h ∈ Finset.Icc 1 (k - 1), Complex.sin (Real.pi * ω h)‖ := by
    have h1 : ‖(P : ℂ)‖ = P := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP_pos]
    rw [← h1, hP_simp, norm_div, hnorm_ω, div_one]
  rw [subsetProb_eq_neg_logb_tprod (fun _ ha ↦ one_le_of_mem_shiftedPowers hk1 ha)]
  exact congrArg (fun x : ℝ ↦ -Real.logb 2 x) hP_norm

/-- Almost every real number has asymptotic frequency
`-log₂ ‖1 / (2 k π^{k - 1}) ∏_{h = 1}^{k - 1} sin(π exp(π i h / k))‖` for shifted `k`-th power
continued-fraction digits `n^k - 1` (`n > 1`, `k ≥ 2`). -/
theorem ae_tendsto_subsetFreq_shiftedPowers {k : ℕ} (hk : 2 ≤ k) :
    ∀ᵐ x ∂(volume : Measure ℝ),
      Tendsto (subsetFreq (shiftedPowers k) x) atTop
        (𝓝 (-Real.logb 2
          ‖(1 : ℂ) / (2 * (k : ℂ) * (Real.pi : ℂ) ^ (k - 1)) *
            ∏ h ∈ Finset.Icc 1 (k - 1),
              Complex.sin (Real.pi * Complex.exp (Real.pi * Complex.I * (h : ℂ) / (k : ℂ)))‖)) := by
  rw [← subsetProb_shiftedPowers hk]
  exact ae_tendsto_subsetFreq (fun _ ha ↦ one_le_of_mem_shiftedPowers (by omega) ha)

end Papers.arxiv_2403_16761
