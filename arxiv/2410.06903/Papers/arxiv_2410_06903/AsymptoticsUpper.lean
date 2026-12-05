module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Jawecki, "On the restriction to
   unitarity for rational approximations to the exponential function", arXiv:2410.06903v1,
   https://arxiv.org/abs/2410.06903v1. Original paper copyright (c) 2024 Tobias Jawecki, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.PadeExp
public import Papers.arxiv_2410_06903.Existence

import PaperLib.NumericalAnalysis.Approximation.Equioscillation.Alternation
import PaperLib.NumericalAnalysis.Approximation.Equioscillation.Basic
import PaperLib.NumericalAnalysis.Approximation.Equioscillation.Remez
import PaperLib.NumericalAnalysis.Approximation.ExpRationalOrder
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Diagonal Padé Remainder and Small-Frequency Unitary Upper Bound

Shared $[n/n]$ diagonal exponential Padé remainder, coprimality, finite-dimensional polynomial
and Hankel–Padé stability lemmas, and the quantitative small-frequency upper bound on the unitary
best rational approximation error $E_{n,\omega}^u$ to $z \mapsto \mathrm{e}^{\omega z}$ on
$\mathrm{i}[-1, 1]$, formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_06903.asympErrorCoeff`: the leading small-frequency asymptotic error
  coefficient $2^{-2n} (n!)^2 / ((2n)!\,(2n+1)!)$, with `asympErrorCoeff_zero`,
  `asympErrorCoeff_pos`, and `asympErrorCoeff_eq_zpow`.
* `Papers.arxiv_2410_06903.coeff_two_mul_add_one_padeExp_diag`,
  `Papers.arxiv_2410_06903.isCoprime_padeExpNum_padeExpDenom`: exact $(2n+1)$-st formal Taylor
  remainder coefficient $(-1)^n (n!)^2 / ((2n)!\,(2n+1)!)$ and polynomial coprimality of the
  $[n/n]$ diagonal exponential Padé approximant.
* `Papers.arxiv_2410_06903.exists_unitaryError_le_asymp`: quantitative small-frequency upper
  bound on $E_{n,\omega}^u$ via odd Chebyshev perturbation of the diagonal Padé denominator.

## Source correspondence

`unitarityrestriction.tex`:
* Section 2 (`\label{prop:asymerr}`, `\label{eq:asymerr}`, lines 104–127): `asympErrorCoeff`,
  `coeff_two_mul_add_one_padeExp_diag`, `isCoprime_padeExpNum_padeExpDenom`,
  `exists_unitaryError_le_asymp`.
-/

public section

open scoped Nat Polynomial Topology

namespace Papers.arxiv_2410_06903

namespace Polynomial
export PaperLib.NumericalAnalysis.Approximation (padeExpNum padeExpDenom
  padeExpNum_ne_zero padeExpDenom_ne_zero natDegree_padeExpNum natDegree_padeExpDenom
  coeff_padeExpDenom padeExpOmega_of_gt padeExpOmega_def padeExpDenom_comp_neg_X
  eval_zero_padeExpDenom)
end Polynomial

/-! ### Leading small-frequency asymptotic coefficient -/

/-- The leading small-frequency asymptotic error coefficient
$\frac{2^{-2n} (n!)^2}{(2n)!\,(2n+1)!}$ shared by the Chebyshev rational error $E_{n,\omega}^c$ and
the unitary rational error $E_{n,\omega}^u$ as $\omega \to 0^+$. -/
noncomputable def asympErrorCoeff (n : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ (2 * n) * ((n ! : ℝ) ^ 2) / (((2 * n)! : ℝ) * ((2 * n + 1)! : ℝ))

theorem asympErrorCoeff_def (n : ℕ) :
    asympErrorCoeff n =
      (2 : ℝ)⁻¹ ^ (2 * n) * ((n ! : ℝ) ^ 2) / (((2 * n)! : ℝ) * ((2 * n + 1)! : ℝ)) := by rfl

@[simp, grind =]
theorem asympErrorCoeff_zero : asympErrorCoeff 0 = 1 := by
  simp [asympErrorCoeff]

/-- Strict positivity of `asympErrorCoeff n` for every degree $n \in \mathbb{N}$. -/
theorem asympErrorCoeff_pos (n : ℕ) : 0 < asympErrorCoeff n := by
  rw [asympErrorCoeff_def]
  have h1 : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have h2 : (0 : ℝ) < ((2 * n)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (2 * n))
  have h3 : (0 : ℝ) < ((2 * n + 1)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (2 * n + 1))
  positivity

/-- Representation of `asympErrorCoeff n` using integer power `(2 : ℝ) ^ (-(2 * n : ℤ))`. -/
theorem asympErrorCoeff_eq_zpow (n : ℕ) :
    asympErrorCoeff n =
      (2 : ℝ) ^ (-(2 * n : ℤ)) * ((n ! : ℝ) ^ 2) / (((2 * n)! : ℝ) * ((2 * n + 1)! : ℝ)) := by
  have hcast : (2 * (n : ℤ)) = ((2 * n : ℕ) : ℤ) := by push_cast; rfl
  rw [asympErrorCoeff_def, zpow_neg, hcast, zpow_natCast, inv_pow]

/-- Magnitude $(n!)^2 / ((2n)!\,(2n+1)!)$ of the leading $(2n+1)$-st Taylor remainder coefficient
of the $[n/n]$ diagonal Padé approximant to $\mathrm{e}^z$ at $z = 0$. -/
noncomputable def padeDiagRemCoeff (n : ℕ) : ℝ :=
  ((n ! : ℝ) ^ 2) / (((2 * n)! : ℝ) * ((2 * n + 1)! : ℝ))

theorem padeDiagRemCoeff_def (n : ℕ) :
    padeDiagRemCoeff n = ((n ! : ℝ) ^ 2) / (((2 * n)! : ℝ) * ((2 * n + 1)! : ℝ)) := by rfl

theorem padeDiagRemCoeff_pos (n : ℕ) : 0 < padeDiagRemCoeff n := by
  rw [padeDiagRemCoeff_def]
  have h1 : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have h2 : (0 : ℝ) < ((2 * n)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (2 * n))
  have h3 : (0 : ℝ) < ((2 * n + 1)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (2 * n + 1))
  positivity

theorem asympErrorCoeff_eq_mul_padeDiagRemCoeff (n : ℕ) :
    asympErrorCoeff n = (2 : ℝ)⁻¹ ^ (2 * n) * padeDiagRemCoeff n := by
  rw [asympErrorCoeff_def, padeDiagRemCoeff_def]; ring

/-! ### Exact $(2n+1)$-st Taylor remainder and coprimality of diagonal Padé approximants -/

private lemma sum_alt_choose_div (a b : ℕ) :
    ∑ k ∈ Finset.range (a + 1),
      (-1 : ℚ) ^ k * (a.choose k : ℚ) / ((b + 1 + k : ℕ) : ℚ) =
      (a ! : ℚ) * (b ! : ℚ) / ((a + b + 1)! : ℚ) := by
  induction a generalizing b with
  | zero =>
    rw [Finset.sum_range_one]
    have hb : (b ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
    have hb1 : ((b + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero b)
    simp only [pow_zero, Nat.choose_self, Nat.cast_one, mul_one, add_zero, zero_add,
      Nat.factorial_zero, one_mul, Nat.factorial_succ]
    push_cast; field_simp [hb, hb1]
  | succ a ih =>
    rw [Finset.sum_range_succ']
    have hsplit : ∑ k ∈ Finset.range (a + 1),
          (-1 : ℚ) ^ (k + 1) * ((a + 1).choose (k + 1) : ℚ) / ((b + 1 + (k + 1) : ℕ) : ℚ) =
        (∑ k ∈ Finset.range (a + 1),
          (-1 : ℚ) ^ (k + 1) * (a.choose (k + 1) : ℚ) / ((b + 1 + (k + 1) : ℕ) : ℚ)) -
        ∑ k ∈ Finset.range (a + 1),
          (-1 : ℚ) ^ k * (a.choose k : ℚ) / (((b + 1) + 1 + k : ℕ) : ℚ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ,
        show b + 1 + (k + 1) = (b + 1) + 1 + k by omega]
      ring
    rw [hsplit]
    have hfirst : (-1 : ℚ) ^ 0 * ((a + 1).choose 0 : ℚ) / ((b + 1 + 0 : ℕ) : ℚ) +
          ∑ k ∈ Finset.range (a + 1),
            (-1 : ℚ) ^ (k + 1) * (a.choose (k + 1) : ℚ) / ((b + 1 + (k + 1) : ℕ) : ℚ) =
        ∑ k ∈ Finset.range (a + 1),
          (-1 : ℚ) ^ k * (a.choose k : ℚ) / ((b + 1 + k : ℕ) : ℚ) := by
      have h0 : (-1 : ℚ) ^ 0 * ((a + 1).choose 0 : ℚ) / ((b + 1 + 0 : ℕ) : ℚ) =
          (-1 : ℚ) ^ 0 * (a.choose 0 : ℚ) / ((b + 1 + 0 : ℕ) : ℚ) := by simp
      rw [h0, add_comm, ← Finset.sum_range_succ' (fun k ↦
        (-1 : ℚ) ^ k * (a.choose k : ℚ) / ((b + 1 + k : ℕ) : ℚ)) (a + 1),
        Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self a)]
      simp
    have hlhs : (-1 : ℚ) ^ 0 * ((a + 1).choose 0 : ℚ) / ((b + 1 + 0 : ℕ) : ℚ) +
          ((∑ k ∈ Finset.range (a + 1),
              (-1 : ℚ) ^ (k + 1) * (a.choose (k + 1) : ℚ) / ((b + 1 + (k + 1) : ℕ) : ℚ)) -
            ∑ k ∈ Finset.range (a + 1),
              (-1 : ℚ) ^ k * (a.choose k : ℚ) / (((b + 1) + 1 + k : ℕ) : ℚ)) =
        (a ! : ℚ) * (b ! : ℚ) / ((a + b + 1)! : ℚ) -
          (a ! : ℚ) * ((b + 1)! : ℚ) / ((a + (b + 1) + 1)! : ℚ) := by
      rw [← add_sub_assoc, hfirst, ih b, ih (b + 1)]
    rw [add_comm, hlhs]
    have hidx1 : a + (b + 1) + 1 = (a + b + 1) + 1 := by omega
    have hidx2 : (a + 1) + b + 1 = (a + b + 1) + 1 := by omega
    rw [hidx1, hidx2, Nat.factorial_succ (a + b + 1), Nat.factorial_succ b, Nat.factorial_succ a]
    have hf1 : ((a + b + 1)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : (((a + b + 1) + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    push_cast
    field_simp [hf1, hf2]
    ring

/-- Exact $(2n+1)$-st formal power series coefficient of the $[n/n]$ diagonal exponential Padé
residual $q_{n,n}(X) \mathrm{e}^X - p_{n,n}(X)$ over $\mathbb{Q}$. -/
theorem coeff_two_mul_add_one_padeExp_diag (n : ℕ) :
    PowerSeries.coeff (2 * n + 1)
      ((Polynomial.padeExpDenom n n : PowerSeries ℚ) * PowerSeries.exp ℚ -
        (Polynomial.padeExpNum n n : PowerSeries ℚ)) =
      (-1 : ℚ) ^ n * ((n ! : ℚ) ^ 2) / (((2 * n)! : ℚ) * ((2 * n + 1)! : ℚ)) := by
  rw [map_sub, Polynomial.coeff_coe,
    Polynomial.coeff_eq_zero_of_natDegree_lt
      (by rw [Polynomial.natDegree_padeExpNum]; omega),
    sub_zero, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      PowerSeries.coeff i (Polynomial.padeExpDenom n n : PowerSeries ℚ) *
        PowerSeries.coeff j (PowerSeries.exp ℚ))]
  rw [← Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ 2 * n + 2)) fun j _ hjnot ↦ by
    have hgt : n < j := by simp only [Finset.mem_range] at hjnot; omega
    rw [Polynomial.coeff_coe, Polynomial.coeff_padeExpDenom,
      Polynomial.padeExpOmega_of_gt hgt, mul_zero, zero_mul]]
  have hterms : ∑ j ∈ Finset.range (n + 1),
        PowerSeries.coeff j (Polynomial.padeExpDenom n n : PowerSeries ℚ) *
          PowerSeries.coeff (2 * n + 1 - j) (PowerSeries.exp ℚ) =
      (1 / ((2 * n)! : ℚ)) * ∑ j ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ j * (n.choose j : ℚ) / ((2 * n + 1 - j : ℕ) : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Polynomial.coeff_coe, Polynomial.coeff_padeExpDenom, Polynomial.padeExpOmega_def,
      ite_eq_left hjn, PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply,
      show n + n = 2 * n by omega]
    have hsub : 2 * n + 1 - j = (2 * n - j) + 1 := by omega
    have hfac : ((2 * n + 1 - j)! : ℚ) = ((2 * n + 1 - j : ℕ) : ℚ) * ((2 * n - j)! : ℚ) := by
      conv_lhs => rw [hsub, Nat.factorial_succ]
      rw [← hsub]; push_cast; rfl
    have hf1 : ((2 * n)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : ((2 * n - j)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf3 : ((2 * n + 1 - j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hfac]
    field_simp [hf1, hf2, hf3]
  rw [hterms, ← Finset.sum_range_reflect]
  have hreflect : (∑ k ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ (n + 1 - 1 - k) * (n.choose (n + 1 - 1 - k) : ℚ) /
          ((2 * n + 1 - (n + 1 - 1 - k) : ℕ) : ℚ)) =
      (-1 : ℚ) ^ n * ∑ k ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ k * (n.choose k : ℚ) / ((n + 1 + k : ℕ) : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1 : n + 1 - 1 - k = n - k := by omega
    have h2 : 2 * n + 1 - (n - k) = n + 1 + k := by omega
    have hsign : (-1 : ℚ) ^ (n - k) = (-1 : ℚ) ^ n * (-1 : ℚ) ^ k := by
      have hsum : n = (n - k) + k := (Nat.sub_add_cancel hkn).symm
      conv_rhs => rw [hsum, pow_add, mul_assoc, ← mul_pow]
      norm_num
    rw [h1, h2, Nat.choose_symm hkn, hsign]
    ring
  rw [hreflect, sum_alt_choose_div n n, show n + n + 1 = 2 * n + 1 by omega]
  have hf1 : ((2 * n)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : ((2 * n + 1)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hf1, hf2]

/-- Polynomial coprimality of the $[n/n]$ diagonal exponential Padé numerator and denominator over
any characteristic-zero field $K$. -/
theorem isCoprime_padeExpNum_padeExpDenom {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    IsCoprime ((Polynomial.padeExpNum n n).map (algebraMap ℚ K))
      ((Polynomial.padeExpDenom n n).map (algebraMap ℚ K)) := by
  classical
  set N : K[X] := (Polynomial.padeExpNum n n).map (algebraMap ℚ K)
  set D : K[X] := (Polynomial.padeExpDenom n n).map (algebraMap ℚ K)
  set G : K[X] := EuclideanDomain.gcd N D
  have hord : Polynomial.IsExpRationalOrder (N / G) (D / G) (n + n) :=
    (Polynomial.isExpRationalOrder_padeExp n n).div_of_dvd
      (EuclideanDomain.gcd_dvd_left N D) (EuclideanDomain.gcd_dvd_right N D)
  have hle := hord.le_add_natDegree
  have hN0 : N ≠ 0 := Polynomial.map_ne_zero (Polynomial.padeExpNum_ne_zero n n)
  have hD0 : D ≠ 0 := Polynomial.map_ne_zero (Polynomial.padeExpDenom_ne_zero n n)
  have hG0 : G ≠ 0 := fun h0 ↦ hN0 (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left N D))
  have hN_mul : G * (N / G) = N :=
    EuclideanDomain.mul_div_cancel' hG0 (EuclideanDomain.gcd_dvd_left N D)
  have hD_mul : G * (D / G) = D :=
    EuclideanDomain.mul_div_cancel' hG0 (EuclideanDomain.gcd_dvd_right N D)
  have hN_deg : N.natDegree = n := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ K).injective,
      Polynomial.natDegree_padeExpNum]
  have hD_deg : D.natDegree = n := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ K).injective,
      Polynomial.natDegree_padeExpDenom]
  have hNG0 : N / G ≠ 0 := fun h0 ↦ hN0 (by rw [← hN_mul, h0, mul_zero])
  have hDG0 : D / G ≠ 0 := fun h0 ↦ hD0 (by rw [← hD_mul, h0, mul_zero])
  have hdeg1 := congrArg Polynomial.natDegree hN_mul
  have hdeg2 := congrArg Polynomial.natDegree hD_mul
  rw [Polynomial.natDegree_mul hG0 hNG0, hN_deg] at hdeg1
  rw [Polynomial.natDegree_mul hG0 hDG0, hD_deg] at hdeg2
  have hG_deg : G.natDegree = 0 := by omega
  have hG_eq : G = Polynomial.C (G.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hG_deg
  have hc0 : G.coeff 0 ≠ 0 := fun hc ↦ hG0 (by rw [hG_eq, hc, map_zero])
  have hbez := EuclideanDomain.gcd_eq_gcd_ab N D
  refine ⟨Polynomial.C (G.coeff 0)⁻¹ * EuclideanDomain.gcdA N D,
    Polynomial.C (G.coeff 0)⁻¹ * EuclideanDomain.gcdB N D, ?_⟩
  calc Polynomial.C (G.coeff 0)⁻¹ * EuclideanDomain.gcdA N D * N +
        Polynomial.C (G.coeff 0)⁻¹ * EuclideanDomain.gcdB N D * D
      = Polynomial.C (G.coeff 0)⁻¹ *
          (N * EuclideanDomain.gcdA N D + D * EuclideanDomain.gcdB N D) := by ring
    _ = Polynomial.C (G.coeff 0)⁻¹ * G := by rw [← hbez]
    _ = 1 := by nth_rw 2 [hG_eq]; rw [← Polynomial.C_mul, inv_mul_cancel₀ hc0, map_one]

/-! ### Shared analytic and finite-dimensional norm helpers -/

theorem asymp_exists_exp_sub_sum_le (M : ℕ) :
    ∃ C > 0, ∃ r > 0, ∀ z : ℂ, ‖z‖ < r →
      ‖Complex.exp z - ∑ j ∈ Finset.range M, z ^ j / (j ! : ℂ)‖ ≤ C * ‖z‖ ^ M := by
  have hexp :=
    (NormedSpace.exp_hasFPowerSeriesAt_zero (𝕂 := ℂ) (𝔸 := ℂ)).isBigO_sub_partialSum_pow M
  have hpart : ∀ z : ℂ, (NormedSpace.expSeries ℂ ℂ).partialSum M z =
      ∑ j ∈ Finset.range M, z ^ j / (j ! : ℂ) := fun z ↦
    Finset.sum_congr rfl fun j _ ↦ NormedSpace.expSeries_apply_eq_div z j
  have hexp' : (fun z : ℂ ↦ Complex.exp z - ∑ j ∈ Finset.range M, z ^ j / (j ! : ℂ)) =O[𝓝 0]
      (fun z : ℂ ↦ ‖z ^ M‖) := by
    simpa only [zero_add, ← Complex.exp_eq_exp_ℂ, hpart, norm_pow] using hexp
  have hO := hexp'.of_norm_right
  obtain ⟨C₀, hC₀⟩ := hO.bound
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hC₀
  set C : ℝ := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le one_pos (le_max_right C₀ 1)
  refine ⟨C, hC_pos, r, hr_pos, fun z hz ↦ ?_⟩
  have h1 := hr (by rwa [dist_zero_right])
  rw [norm_pow] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 1) (by positivity))

theorem asymp_linearMap_pi_norm_bound {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (L : (Fin n → 𝕜) →ₗ[𝕜] (Fin n → 𝕜)) :
    ∃ K > 0, ∀ y : Fin n → 𝕜, ‖L y‖ ≤ K * ‖y‖ := by
  set K : ℝ := 1 + ∑ j : Fin n, ‖L (Pi.single j 1)‖
  have hK_pos : 0 < K := by positivity
  refine ⟨K, hK_pos, fun y ↦ ?_⟩
  have hy : y = ∑ j : Fin n, y j • Pi.single j (1 : 𝕜) := by
    ext i; simp [Pi.single_apply]
  calc ‖L y‖ = ‖∑ j : Fin n, y j • L (Pi.single j 1)‖ := by
          conv_lhs => rw [hy]
          rw [map_sum]; simp_rw [map_smul]
    _ ≤ ∑ j : Fin n, ‖y j • L (Pi.single j 1)‖ := norm_sum_le _ _
    _ = ∑ j : Fin n, ‖y j‖ * ‖L (Pi.single j 1)‖ := by simp_rw [norm_smul]
    _ ≤ ∑ j : Fin n, ‖y‖ * ‖L (Pi.single j 1)‖ :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (norm_le_pi_norm y j) (norm_nonneg _)
    _ = (∑ j : Fin n, ‖L (Pi.single j 1)‖) * ‖y‖ := by rw [← Finset.mul_sum, mul_comm]
    _ ≤ K * ‖y‖ := mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (norm_nonneg _)

theorem coeff_padeExp_diag_field_le {K : Type*} [Field K] [CharZero K] (n m : ℕ)
    (hm : m ≤ 2 * n) :
    PowerSeries.coeff m
      ((((Polynomial.padeExpDenom n n).map (algebraMap ℚ K) : K[X]) : PowerSeries K) *
        PowerSeries.exp K -
        (((Polynomial.padeExpNum n n).map (algebraMap ℚ K) : K[X]) : PowerSeries K)) = 0 := by
  have hord : Polynomial.IsExpRationalOrder
      ((Polynomial.padeExpNum n n).map (algebraMap ℚ K))
      ((Polynomial.padeExpDenom n n).map (algebraMap ℚ K)) (n + n) :=
    Polynomial.isExpRationalOrder_padeExp n n
  exact ((Polynomial.isExpRationalOrder_iff _ _ _).mp hord).2 m (by omega)

theorem coeff_two_mul_add_one_padeExp_diag_field {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    PowerSeries.coeff (2 * n + 1)
      ((((Polynomial.padeExpDenom n n).map (algebraMap ℚ K) : K[X]) : PowerSeries K) *
        PowerSeries.exp K -
        (((Polynomial.padeExpNum n n).map (algebraMap ℚ K) : K[X]) : PowerSeries K)) =
      (-1 : K) ^ n * ((n ! : K) ^ 2) / (((2 * n)! : K) * ((2 * n + 1)! : K)) := by
  have hmap_coe : ∀ P : ℚ[X], ((P.map (algebraMap ℚ K) : K[X]) : PowerSeries K) =
      PowerSeries.map (algebraMap ℚ K) (P : PowerSeries ℚ) := fun P ↦ by
    ext k; simp
  rw [hmap_coe, hmap_coe, ← PowerSeries.map_exp (algebraMap ℚ K), ← map_mul, ← map_sub,
    PowerSeries.coeff_map, coeff_two_mul_add_one_padeExp_diag]
  simp only [map_div₀, map_mul, map_pow, map_neg, map_one, map_natCast]

/-! ### Quantitative upper bound on $E_{n,\omega}^u$ via odd Chebyshev Padé perturbation -/

private noncomputable def polyOfPosVec {R : Type*} [Semiring R] (n : ℕ) (v : Fin n → R) : R[X] :=
  ∑ j : Fin n, Polynomial.C (v j) * Polynomial.X ^ ((j : ℕ) + 1)

private lemma natDegree_polyOfPosVec_le {R : Type*} [Semiring R] (n : ℕ) (v : Fin n → R) :
    (polyOfPosVec n v).natDegree ≤ n := by
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  exact ⟨Nat.zero_le n, fun j _ ↦
    (Polynomial.natDegree_C_mul_X_pow_le (v j) ((j : ℕ) + 1)).trans (Nat.succ_le_of_lt j.isLt)⟩

private lemma eval_zero_polyOfPosVec {R : Type*} [Semiring R] (n : ℕ) (v : Fin n → R) :
    (polyOfPosVec n v).eval 0 = 0 := by
  simp [polyOfPosVec, Polynomial.eval_finsetSum]

private lemma coeff_polyOfPosVec_succ {R : Type*} [Semiring R] (n : ℕ) (v : Fin n → R)
    (j : Fin n) :
    (polyOfPosVec n v).coeff ((j : ℕ) + 1) = v j := by
  rw [polyOfPosVec, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [ite_eq_right]
    exact fun h ↦ hij (Fin.ext (Nat.succ.inj h.symm))
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma polyOfPosVec_eq_zero_iff {R : Type*} [Semiring R] (n : ℕ) (v : Fin n → R) :
    polyOfPosVec n v = 0 ↔ v = 0 := by
  constructor
  · intro h; ext j
    have := congrArg (fun P : R[X] ↦ P.coeff ((j : ℕ) + 1)) h
    simpa [coeff_polyOfPosVec_succ] using this
  · rintro rfl; simp [polyOfPosVec]

private noncomputable def symmExpSeries (P : ℝ[X]) : PowerSeries ℝ :=
  (P : PowerSeries ℝ) * PowerSeries.rescale (1 / 2 : ℝ) (PowerSeries.exp ℝ) -
    (P.comp (-Polynomial.X) : PowerSeries ℝ) *
      PowerSeries.rescale (-1 / 2 : ℝ) (PowerSeries.exp ℝ)

private lemma coeff_comp_neg_X {R : Type*} [CommRing R] (P : R[X]) (m : ℕ) :
    (P.comp (-Polynomial.X)).coeff m = (-1 : R) ^ m * P.coeff m := by
  have hneg : (-Polynomial.X : R[X]) = Polynomial.C (-1 : R) * Polynomial.X := by simp
  rw [hneg, Polynomial.comp_C_mul_X_coeff, mul_comm]

private lemma coeff_even_symmExpSeries (P : ℝ[X]) (m : ℕ) :
    PowerSeries.coeff (2 * m) (symmExpSeries P) = 0 := by
  rw [symmExpSeries, map_sub, PowerSeries.coeff_mul, PowerSeries.coeff_mul, sub_eq_zero]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have hsum : ij.1 + ij.2 = 2 * m := Finset.mem_antidiagonal.mp hij
  rw [Polynomial.coeff_coe, Polynomial.coeff_coe, coeff_comp_neg_X,
    PowerSeries.coeff_rescale, PowerSeries.coeff_rescale]
  have hpow : (-1 : ℝ) ^ ij.1 * (-1 / 2 : ℝ) ^ ij.2 = (1 / 2 : ℝ) ^ ij.2 := by
    have hsplit : (-1 / 2 : ℝ) ^ ij.2 = (-1 : ℝ) ^ ij.2 * (1 / 2 : ℝ) ^ ij.2 := by
      rw [← mul_pow]; congr 1; ring
    rw [hsplit, ← mul_assoc, ← pow_add, hsum, pow_mul]; norm_num
  linear_combination P.coeff ij.1 * PowerSeries.coeff ij.2 (PowerSeries.exp ℝ) * hpow.symm

private lemma symmExpSeries_mul_expHalf (P : ℝ[X]) :
    symmExpSeries P * PowerSeries.rescale (1 / 2 : ℝ) (PowerSeries.exp ℝ) =
      (P : PowerSeries ℝ) * PowerSeries.exp ℝ -
        (P.comp (-Polynomial.X) : PowerSeries ℝ) := by
  rw [symmExpSeries, sub_mul, mul_assoc, mul_assoc, PowerSeries.exp_mul_exp_eq_exp_add,
    PowerSeries.exp_mul_exp_eq_exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
    show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, PowerSeries.rescale_one, RingHom.id_apply,
    PowerSeries.rescale_zero, RingHom.comp_apply, PowerSeries.constantCoeff_exp, map_one, mul_one]

private lemma symmExpSeries_eq_mul_expNegHalf (P : ℝ[X]) :
    symmExpSeries P =
      ((P : PowerSeries ℝ) * PowerSeries.exp ℝ - (P.comp (-Polynomial.X) : PowerSeries ℝ)) *
        PowerSeries.rescale (-1 / 2 : ℝ) (PowerSeries.exp ℝ) := by
  rw [symmExpSeries, sub_mul]
  congr 1
  calc (P : PowerSeries ℝ) * PowerSeries.rescale (1 / 2 : ℝ) (PowerSeries.exp ℝ)
      = (P : PowerSeries ℝ) *
          (PowerSeries.rescale (1 : ℝ) (PowerSeries.exp ℝ) *
            PowerSeries.rescale (-1 / 2 : ℝ) (PowerSeries.exp ℝ)) := by
          rw [PowerSeries.exp_mul_exp_eq_exp_add, show (1 : ℝ) + (-1 / 2) = 1 / 2 by norm_num]
    _ = (P : PowerSeries ℝ) * PowerSeries.exp ℝ *
          PowerSeries.rescale (-1 / 2 : ℝ) (PowerSeries.exp ℝ) := by
          rw [PowerSeries.rescale_one, RingHom.id_apply, mul_assoc]

private lemma coeff_symmExpSeries_padeExpDenom_le (n m : ℕ) (hm : m ≤ 2 * n) :
    PowerSeries.coeff m
      (symmExpSeries ((Polynomial.padeExpDenom n n).map (algebraMap ℚ ℝ))) = 0 := by
  have hcomp : ((Polynomial.padeExpDenom n n).map (algebraMap ℚ ℝ)).comp (-Polynomial.X) =
      (Polynomial.padeExpNum n n).map (algebraMap ℚ ℝ) := by
    rw [← Polynomial.padeExpDenom_comp_neg_X n n, Polynomial.map_comp, Polynomial.map_neg,
      Polynomial.map_X]
  rw [symmExpSeries_eq_mul_expNegHalf, hcomp, PowerSeries.coeff_mul]
  exact Finset.sum_eq_zero fun ij hij ↦ by
    have hij_le : ij.1 ≤ 2 * n :=
      (Nat.le_add_right ij.1 ij.2).trans ((Finset.mem_antidiagonal.mp hij).le.trans hm)
    rw [coeff_padeExp_diag_field_le n ij.1 hij_le, zero_mul]

private lemma coeff_two_mul_add_one_symmExpSeries_padeExpDenom (n : ℕ) :
    PowerSeries.coeff (2 * n + 1)
      (symmExpSeries ((Polynomial.padeExpDenom n n).map (algebraMap ℚ ℝ))) =
      (-1 : ℝ) ^ n * padeDiagRemCoeff n := by
  have hcomp : ((Polynomial.padeExpDenom n n).map (algebraMap ℚ ℝ)).comp (-Polynomial.X) =
      (Polynomial.padeExpNum n n).map (algebraMap ℚ ℝ) := by
    rw [← Polynomial.padeExpDenom_comp_neg_X n n, Polynomial.map_comp, Polynomial.map_neg,
      Polynomial.map_X]
  rw [symmExpSeries_eq_mul_expNegHalf, hcomp, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      PowerSeries.coeff i
        ((((Polynomial.padeExpDenom n n).map (algebraMap ℚ ℝ) : ℝ[X]) : PowerSeries ℝ) *
          PowerSeries.exp ℝ -
          (((Polynomial.padeExpNum n n).map (algebraMap ℚ ℝ) : ℝ[X]) : PowerSeries ℝ)) *
        PowerSeries.coeff j (PowerSeries.rescale (-1 / 2 : ℝ) (PowerSeries.exp ℝ))),
    Finset.sum_range_succ, Finset.sum_eq_zero fun i hi ↦ by
      have hi_le : i ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [coeff_padeExp_diag_field_le n i hi_le, zero_mul]]
  rw [zero_add, Nat.sub_self, PowerSeries.coeff_rescale, pow_zero, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_exp, mul_one,
    coeff_two_mul_add_one_padeExp_diag_field]
  dsimp [padeDiagRemCoeff]; ring

private noncomputable def oddPerturbMap (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun v k := PowerSeries.coeff (2 * (k : ℕ) + 1) (symmExpSeries (polyOfPosVec n v))
  map_add' u v := by
    ext k
    have hp : polyOfPosVec n (u + v) = polyOfPosVec n u + polyOfPosVec n v := by
      simp [polyOfPosVec, Finset.sum_add_distrib, add_mul]
    have hs : symmExpSeries (polyOfPosVec n u + polyOfPosVec n v) =
        symmExpSeries (polyOfPosVec n u) + symmExpSeries (polyOfPosVec n v) := by
      simp only [symmExpSeries, Polynomial.add_comp, Polynomial.coe_add]
      ring
    simp [hp, hs]
  map_smul' c v := by
    ext k
    have hp : polyOfPosVec n (c • v) = Polynomial.C c * polyOfPosVec n v := by
      simp only [polyOfPosVec, Pi.smul_apply, smul_eq_mul, Polynomial.C_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hcoe : ∀ A B : ℝ[X], ((A * B : ℝ[X]) : PowerSeries ℝ) =
        (A : PowerSeries ℝ) * (B : PowerSeries ℝ) := fun A B ↦ by
      ext m; simp [PowerSeries.coeff_mul]
    have hs : symmExpSeries (Polynomial.C c * polyOfPosVec n v) =
        (Polynomial.C c : PowerSeries ℝ) * symmExpSeries (polyOfPosVec n v) := by
      simp only [symmExpSeries, Polynomial.mul_comp, Polynomial.C_comp, hcoe]
      ring
    rw [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, hp, hs,
      Polynomial.coe_C, PowerSeries.coeff_C_mul]

private lemma oddPerturbMap_injective (n : ℕ) : Function.Injective (oddPerturbMap n) := by
  intro u v huv
  rw [← sub_eq_zero] at huv ⊢
  rw [← map_sub] at huv
  set w := u - v
  set δq := polyOfPosVec n w
  have hvanish_symm : ∀ m ≤ 2 * n, PowerSeries.coeff m (symmExpSeries δq) = 0 := fun m hm ↦ by
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul]; exact coeff_even_symmExpSeries δq k
    · have hk : k < n := by omega
      exact congrFun huv ⟨k, hk⟩
  have hvanish_exp : ∀ m ≤ 2 * n,
      PowerSeries.coeff m ((δq : PowerSeries ℝ) * PowerSeries.exp ℝ -
        (δq.comp (-Polynomial.X) : PowerSeries ℝ)) = 0 := fun m hm ↦ by
    rw [← symmExpSeries_mul_expHalf δq, PowerSeries.coeff_mul]
    exact Finset.sum_eq_zero fun ij hij ↦ by
      have hij_le : ij.1 ≤ 2 * n :=
        (Nat.le_add_right ij.1 ij.2).trans ((Finset.mem_antidiagonal.mp hij).le.trans hm)
      rw [hvanish_symm ij.1 hij_le, zero_mul]
  set p_n : ℝ[X] := (Polynomial.padeExpNum n n).map (algebraMap ℚ ℝ)
  set q_n : ℝ[X] := (Polynomial.padeExpDenom n n).map (algebraMap ℚ ℝ)
  set H : ℝ[X] := q_n * δq.comp (-Polynomial.X) - p_n * δq
  have hq_deg : q_n.natDegree = n := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective,
      Polynomial.natDegree_padeExpDenom]
  have hp_deg : p_n.natDegree = n := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective,
      Polynomial.natDegree_padeExpNum]
  have hδq_deg : δq.natDegree ≤ n := natDegree_polyOfPosVec_le n w
  have hδq_neg_deg : (δq.comp (-Polynomial.X)).natDegree ≤ n := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one]
    exact hδq_deg
  have hH_deg : H.natDegree ≤ 2 * n :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le
      (Polynomial.natDegree_mul_le.trans (by omega))
      (Polynomial.natDegree_mul_le.trans (by omega)))
  have hcoe_mul : ∀ A B : ℝ[X], ((A * B : ℝ[X]) : PowerSeries ℝ) =
      (A : PowerSeries ℝ) * (B : PowerSeries ℝ) := fun A B ↦ by
    ext m; simp [PowerSeries.coeff_mul]
  have hH_series : (H : PowerSeries ℝ) =
      (δq : PowerSeries ℝ) * ((q_n : PowerSeries ℝ) * PowerSeries.exp ℝ - (p_n : PowerSeries ℝ)) -
        (q_n : PowerSeries ℝ) *
          ((δq : PowerSeries ℝ) * PowerSeries.exp ℝ -
            (δq.comp (-Polynomial.X) : PowerSeries ℝ)) := by
    dsimp [H]; rw [Polynomial.coe_sub, hcoe_mul, hcoe_mul]; ring
  have hH_zero : H = 0 := by
    ext m; rw [Polynomial.coeff_zero]
    by_cases hm : m ≤ 2 * n
    · rw [← Polynomial.coeff_coe, hH_series, map_sub, PowerSeries.coeff_mul,
        PowerSeries.coeff_mul,
        Finset.sum_eq_zero fun ij hij ↦ by
          have hij_le : ij.2 ≤ 2 * n :=
            (Nat.le_add_left ij.2 ij.1).trans ((Finset.mem_antidiagonal.mp hij).le.trans hm)
          rw [coeff_padeExp_diag_field_le n ij.2 hij_le, mul_zero],
        Finset.sum_eq_zero fun ij hij ↦ by
          have hij_le : ij.2 ≤ 2 * n :=
            (Nat.le_add_left ij.2 ij.1).trans ((Finset.mem_antidiagonal.mp hij).le.trans hm)
          rw [hvanish_exp ij.2 hij_le, mul_zero], sub_zero]
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (hH_deg.trans_lt (lt_of_not_ge hm))
  have hmul_eq : q_n * δq.comp (-Polynomial.X) = p_n * δq := sub_eq_zero.mp hH_zero
  have hcop : IsCoprime p_n q_n := isCoprime_padeExpNum_padeExpDenom n
  have hdvd : q_n ∣ δq := hcop.symm.dvd_of_dvd_mul_left ⟨δq.comp (-Polynomial.X), hmul_eq.symm⟩
  rcases hdvd with ⟨Q, hQ⟩
  have hQ0 : Q = 0 := by
    by_contra hQ_ne
    have hq_ne : q_n ≠ 0 := Polynomial.map_ne_zero (Polynomial.padeExpDenom_ne_zero n n)
    have hdeg_eq : δq.natDegree = n + Q.natDegree := by
      rw [hQ, Polynomial.natDegree_mul hq_ne hQ_ne, hq_deg]
    have hQ_deg : Q.natDegree = 0 := by omega
    have hQ_c : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQ_deg
    have hev0 := congrArg (Polynomial.eval 0) hQ
    have hq0 : q_n.eval 0 = 1 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map,
        Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_zero_padeExpDenom, map_one]
    rw [eval_zero_polyOfPosVec, Polynomial.eval_mul, hq0, one_mul, hQ_c, Polynomial.eval_C] at hev0
    exact hQ_ne (by rw [hQ_c, ← hev0, map_zero])
  rw [hQ0, mul_zero] at hQ
  exact (polyOfPosVec_eq_zero_iff n w).mp hQ

private lemma comp_neg_X_monicChebyshevT_odd (n : ℕ) :
    (Polynomial.monicChebyshevT (2 * n + 1)).comp (-Polynomial.X) =
      -Polynomial.monicChebyshevT (2 * n + 1) := by
  apply Polynomial.funext
  intro x
  rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, Polynomial.eval_neg,
    Polynomial.eval_monicChebyshevT, Polynomial.eval_monicChebyshevT,
    Polynomial.Chebyshev.T_eval_neg]
  have hodd : Odd ((2 * n + 1 : ℕ) : ℤ) := ⟨n, by push_cast; ring⟩
  rw [Int.negOnePow_odd _ hodd, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
  ring

private lemma coeff_even_monicChebyshevT_odd (n k : ℕ) :
    (Polynomial.monicChebyshevT (2 * n + 1)).coeff (2 * k) = 0 := by
  have h := congrArg (fun P : ℝ[X] ↦ P.coeff (2 * k)) (comp_neg_X_monicChebyshevT_odd n)
  rw [coeff_comp_neg_X, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul,
    Polynomial.coeff_neg] at h
  linarith

private lemma eval_monicChebyshevT_odd_eq_sum (n : ℕ) (x : ℝ) :
    (Polynomial.monicChebyshevT (2 * n + 1)).eval x =
      x ^ (2 * n + 1) +
        ∑ k : Fin n,
          (Polynomial.monicChebyshevT (2 * n + 1)).coeff (2 * (k : ℕ) + 1) *
            x ^ (2 * (k : ℕ) + 1) := by
  set T := Polynomial.monicChebyshevT (2 * n + 1)
  have hdeg : T.natDegree < 2 * n + 2 := by
    rw [Polynomial.natDegree_monicChebyshevT]; omega
  rw [Polynomial.eval_eq_sum_range' hdeg]
  have hpair : ∀ m : ℕ, ∑ j ∈ Finset.range (2 * m), T.coeff j * x ^ j =
      ∑ k ∈ Finset.range m, T.coeff (2 * k + 1) * x ^ (2 * k + 1) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, coeff_even_monicChebyshevT_odd n m, zero_mul, add_zero,
        Finset.sum_range_succ]
  have h2n2 : 2 * n + 2 = 2 * (n + 1) := by omega
  have hlead : T.coeff (2 * n + 1) = 1 := by
    have hm := Polynomial.monic_monicChebyshevT (2 * n + 1)
    rwa [Polynomial.Monic, Polynomial.leadingCoeff, Polynomial.natDegree_monicChebyshevT] at hm
  rw [h2n2, hpair (n + 1), Finset.sum_range_succ, hlead, one_mul, add_comm,
    ← Fin.sum_univ_eq_sum_range]

private noncomputable def truncExpPoly (M : ℕ) (a : ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range M, Polynomial.C (a ^ j / (j ! : ℝ)) * Polynomial.X ^ j

private lemma coeff_truncExpPoly_of_lt {M j : ℕ} (hj : j < M) (a : ℝ) :
    (truncExpPoly M a).coeff j = a ^ j / (j ! : ℝ) := by
  rw [truncExpPoly, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr hj)]

private lemma natDegree_truncExpPoly_le (M : ℕ) (a : ℝ) :
    (truncExpPoly (M + 1) a).natDegree ≤ M := by
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  exact ⟨Nat.zero_le M, fun j hj ↦
    (Polynomial.natDegree_C_mul_X_pow_le _ j).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))⟩

private lemma aeval_truncExpPoly (M : ℕ) (a : ℝ) (w : ℂ) :
    Polynomial.aeval w (truncExpPoly M a) =
      ∑ j ∈ Finset.range M, ((a : ℂ) * w) ^ j / (j ! : ℂ) := by
  rw [truncExpPoly, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_natCast]
  rw [mul_pow, div_mul_eq_mul_div]

private noncomputable def symmTruncPoly (n : ℕ) (P : ℝ[X]) : ℝ[X] :=
  P * truncExpPoly (2 * n + 2) (1 / 2) -
    P.comp (-Polynomial.X) * truncExpPoly (2 * n + 2) (-1 / 2)

private lemma coeff_symmTruncPoly_eq (n : ℕ) (P : ℝ[X]) {m : ℕ} (hm : m ≤ 2 * n + 1) :
    (symmTruncPoly n P).coeff m = PowerSeries.coeff m (symmExpSeries P) := by
  rw [symmTruncPoly, symmExpSeries, Polynomial.coeff_sub, map_sub,
    Polynomial.coeff_mul, PowerSeries.coeff_mul,
    Polynomial.coeff_mul, PowerSeries.coeff_mul]
  congr 1 <;> refine Finset.sum_congr rfl fun ij hij ↦ ?_
  · have hj : ij.2 < 2 * n + 2 :=
      lt_of_le_of_lt ((Nat.le_add_left ij.2 ij.1).trans (Finset.mem_antidiagonal.mp hij).le)
        (Nat.lt_succ_iff.mpr hm)
    rw [Polynomial.coeff_coe, coeff_truncExpPoly_of_lt hj, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp, map_div₀, map_one, map_natCast, mul_one_div]
  · have hj : ij.2 < 2 * n + 2 :=
      lt_of_le_of_lt ((Nat.le_add_left ij.2 ij.1).trans (Finset.mem_antidiagonal.mp hij).le)
        (Nat.lt_succ_iff.mpr hm)
    rw [Polynomial.coeff_coe, coeff_truncExpPoly_of_lt hj, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp, map_div₀, map_one, map_natCast, mul_one_div]

private lemma natDegree_symmTruncPoly_le (n : ℕ) {P : ℝ[X]} (hP : P.natDegree ≤ n) :
    (symmTruncPoly n P).natDegree ≤ 3 * n + 1 := by
  have hneg : (P.comp (-Polynomial.X)).natDegree ≤ n := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one]
    exact hP
  have ht1 : (truncExpPoly (2 * n + 2) (1 / 2)).natDegree ≤ 2 * n + 1 :=
    natDegree_truncExpPoly_le (2 * n + 1) (1 / 2)
  have ht2 : (truncExpPoly (2 * n + 2) (-1 / 2)).natDegree ≤ 2 * n + 1 :=
    natDegree_truncExpPoly_le (2 * n + 1) (-1 / 2)
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le
    (Polynomial.natDegree_mul_le.trans (by omega))
    (Polynomial.natDegree_mul_le.trans (by omega)))

private lemma coeff_symmTruncPoly_bound (n : ℕ) {P : ℝ[X]} {B : ℝ} (hB : 0 ≤ B)
    (hP : ∀ j, |P.coeff j| ≤ B) (m : ℕ) :
    |(symmTruncPoly n P).coeff m| ≤ 2 * (m + 1 : ℝ) * B := by
  have htrunc : ∀ (a : ℝ), |a| ≤ 1 → ∀ k : ℕ, |(truncExpPoly (2 * n + 2) a).coeff k| ≤ 1 := by
    intro a ha k
    by_cases hk : k < 2 * n + 2
    · rw [coeff_truncExpPoly_of_lt hk, abs_div, abs_pow, Nat.abs_cast]
      exact div_le_one_of_le₀
        ((pow_le_one₀ (abs_nonneg a) ha).trans
          (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos k)))
        (by positivity)
    · rw [truncExpPoly, Polynomial.finsetSum_coeff]
      simp_rw [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq, ite_eq_right (by simpa [Finset.mem_range] using hk), abs_zero]
      exact zero_le_one
  have hprod : ∀ (Q : ℝ[X]) (a : ℝ), (∀ j, |Q.coeff j| ≤ B) → |a| ≤ 1 →
      |(Q * truncExpPoly (2 * n + 2) a).coeff m| ≤ (m + 1 : ℝ) * B := by
    intro Q a hQ ha
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ Q.coeff i * (truncExpPoly (2 * n + 2) a).coeff j)]
    calc |∑ i ∈ Finset.range (m + 1), Q.coeff i * (truncExpPoly (2 * n + 2) a).coeff (m - i)|
        ≤ ∑ i ∈ Finset.range (m + 1),
            |Q.coeff i * (truncExpPoly (2 * n + 2) a).coeff (m - i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range (m + 1), B := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul]
          calc |Q.coeff i| * |(truncExpPoly (2 * n + 2) a).coeff (m - i)|
              ≤ B * 1 := mul_le_mul (hQ i) (htrunc a ha (m - i)) (abs_nonneg _) hB
            _ = B := mul_one B
      _ = (m + 1 : ℝ) * B := by simp
  have hnegP : ∀ j, |(P.comp (-Polynomial.X)).coeff j| ≤ B := fun j ↦ by
    rw [coeff_comp_neg_X, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hP j
  rw [symmTruncPoly, Polynomial.coeff_sub]
  have h1 := hprod P (1 / 2) hP (by norm_num)
  have h2 := hprod (P.comp (-Polynomial.X)) (-1 / 2) hnegP (by norm_num)
  have htri := abs_sub ((P * truncExpPoly (2 * n + 2) (1 / 2)).coeff m)
    ((P.comp (-Polynomial.X) * truncExpPoly (2 * n + 2) (-1 / 2)).coeff m)
  linarith

private lemma imag_pow_two_mul_add_one (k : ℕ) (ω x : ℝ) :
    (Complex.I * (ω : ℂ) * (x : ℂ)) ^ (2 * k + 1) =
      Complex.I * ((-1 : ℂ) ^ k * (ω : ℂ) ^ (2 * k + 1) * (x : ℂ) ^ (2 * k + 1)) := by
  have hI : Complex.I ^ (2 * k + 1) = Complex.I * (-1 : ℂ) ^ k := by
    rw [pow_add, pow_one, pow_mul, Complex.I_sq]; ring
  calc (Complex.I * (ω : ℂ) * (x : ℂ)) ^ (2 * k + 1)
      = Complex.I ^ (2 * k + 1) * (ω : ℂ) ^ (2 * k + 1) * (x : ℂ) ^ (2 * k + 1) := by ring
    _ = Complex.I * ((-1 : ℂ) ^ k * (ω : ℂ) ^ (2 * k + 1) * (x : ℂ) ^ (2 * k + 1)) := by
        rw [hI]; ring

private lemma paraConj_map_real (P : ℝ[X]) :
    paraConj (P.map (algebraMap ℝ ℂ)) = (P.comp (-Polynomial.X)).map (algebraMap ℝ ℂ) := by
  ext k
  rw [coeff_paraConj, Polynomial.coeff_map, Polynomial.coeff_map, coeff_comp_neg_X]
  simp [RCLike.star_def]

private lemma aeval_sub_one_le {A : ℝ[X]} {n : ℕ} {B_A C_lin ω : ℝ}
    (hA_deg : A.natDegree ≤ n) (hA0 : A.eval 0 = 1) (hA_coeff : ∀ j, |A.coeff j| ≤ B_A)
    (hB_A : 0 ≤ B_A) (hC_lin : (n : ℝ) * B_A ≤ C_lin) (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1)
    {w : ℂ} (hw_norm : ‖w‖ ≤ ω) :
    ‖Polynomial.aeval w A - 1‖ ≤ C_lin * ω := by
  have hw_le1 : ‖w‖ ≤ 1 := hw_norm.trans hω1
  have hsum : Polynomial.aeval w A =
      1 + ∑ j ∈ Finset.range n, (A.coeff (j + 1) : ℂ) * w ^ (j + 1) := by
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hA_deg), Finset.sum_range_succ']
    have hc0 : A.coeff 0 = 1 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
    simp [hc0, add_comm]
  rw [hsum, add_sub_cancel_left]
  calc ‖∑ j ∈ Finset.range n, (A.coeff (j + 1) : ℂ) * w ^ (j + 1)‖
      ≤ ∑ j ∈ Finset.range n, ‖(A.coeff (j + 1) : ℂ) * w ^ (j + 1)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range n, B_A * ω := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, pow_succ']
        have hwj : ‖w‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg w) hw_le1
        calc |A.coeff (j + 1)| * (‖w‖ * ‖w‖ ^ j)
            ≤ B_A * (ω * 1) := mul_le_mul (hA_coeff (j + 1))
              (mul_le_mul hw_norm hwj (by positivity) hω0) (by positivity) hB_A
          _ = B_A * ω := by ring
    _ = (n : ℝ) * (B_A * ω) := by simp
    _ ≤ C_lin * ω := by nlinarith

private lemma aeval_symmExp_sub_trunc_le {A : ℝ[X]} {n : ℕ} {B_A C_exp r_exp ω : ℝ}
    (hA_deg : A.natDegree ≤ n) (hA_coeff : ∀ j, |A.coeff j| ≤ B_A) (hB_A : 0 ≤ B_A)
    (hC_exp : 0 ≤ C_exp) (hr_exp : 0 < r_exp)
    (h_exp_rem : ∀ z : ℂ, ‖z‖ < r_exp →
      ‖Complex.exp z - ∑ j ∈ Finset.range (2 * n + 2), z ^ j / (j ! : ℂ)‖ ≤
        C_exp * ‖z‖ ^ (2 * n + 2))
    (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (hω_r : ω ≤ r_exp) {w : ℂ} (hw_norm : ‖w‖ ≤ ω) :
    ‖(Polynomial.aeval w A * Complex.exp (w / 2) -
        Polynomial.aeval (-w) A * Complex.exp (-w / 2)) -
        Polynomial.aeval w (symmTruncPoly n A)‖ ≤
      (2 * (((n : ℝ) + 1) * B_A) * C_exp) * ω ^ (2 * n + 2) := by
  have hw_le1 : ‖w‖ ≤ 1 := hw_norm.trans hω1
  have hdiff : (Polynomial.aeval w A * Complex.exp (w / 2) -
        Polynomial.aeval (-w) A * Complex.exp (-w / 2)) -
      Polynomial.aeval w (symmTruncPoly n A) =
      Polynomial.aeval w A *
        (Complex.exp (w / 2) - ∑ j ∈ Finset.range (2 * n + 2), (w / 2) ^ j / (j ! : ℂ)) -
      Polynomial.aeval (-w) A *
        (Complex.exp (-w / 2) - ∑ j ∈ Finset.range (2 * n + 2), (-w / 2) ^ j / (j ! : ℂ)) := by
    dsimp [symmTruncPoly]
    rw [map_sub, map_mul, map_mul, aeval_truncExpPoly, aeval_truncExpPoly,
      Polynomial.aeval_comp, map_neg, Polynomial.aeval_X]
    have h1 : ((1 / 2 : ℝ) : ℂ) * w = w / 2 := by push_cast; ring
    have h2 : ((-1 / 2 : ℝ) : ℂ) * w = -w / 2 := by push_cast; ring
    rw [h1, h2]
    ring
  have hA_bound : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖Polynomial.aeval z A‖ ≤ ((n : ℝ) + 1) * B_A := fun z hz ↦ by
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hA_deg)]
    calc ‖∑ j ∈ Finset.range (n + 1), A.coeff j • z ^ j‖
        ≤ ∑ j ∈ Finset.range (n + 1), ‖A.coeff j • z ^ j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range (n + 1), B_A := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, norm_pow]
          calc |A.coeff j| * ‖z‖ ^ j ≤ B_A * 1 :=
                mul_le_mul (hA_coeff j) (pow_le_one₀ (norm_nonneg z) hz) (by positivity) hB_A
            _ = B_A := mul_one B_A
      _ = ((n : ℝ) + 1) * B_A := by simp
  have hw2_lt : ‖w / 2‖ < r_exp := by
    rw [norm_div, Complex.norm_ofNat]
    calc ‖w‖ / 2 ≤ ω / 2 := div_le_div_of_nonneg_right hw_norm (by norm_num)
      _ < r_exp := by linarith
  have hnw2_lt : ‖-w / 2‖ < r_exp := by rwa [neg_div, norm_neg]
  have hw2_pow : ‖w / 2‖ ^ (2 * n + 2) ≤ ω ^ (2 * n + 2) := by
    rw [norm_div, Complex.norm_ofNat]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hnw2_pow : ‖-w / 2‖ ^ (2 * n + 2) ≤ ω ^ (2 * n + 2) := by rwa [neg_div, norm_neg]
  have he1 := (h_exp_rem (w / 2) hw2_lt).trans (mul_le_mul_of_nonneg_left hw2_pow hC_exp)
  have he2 := (h_exp_rem (-w / 2) hnw2_lt).trans (mul_le_mul_of_nonneg_left hnw2_pow hC_exp)
  rw [hdiff]
  have htri := norm_sub_le
    (Polynomial.aeval w A *
      (Complex.exp (w / 2) - ∑ j ∈ Finset.range (2 * n + 2), (w / 2) ^ j / (j ! : ℂ)))
    (Polynomial.aeval (-w) A *
      (Complex.exp (-w / 2) - ∑ j ∈ Finset.range (2 * n + 2), (-w / 2) ^ j / (j ! : ℂ)))
  rw [norm_mul, norm_mul] at htri
  calc ‖Polynomial.aeval w A *
          (Complex.exp (w / 2) - ∑ j ∈ Finset.range (2 * n + 2), (w / 2) ^ j / (j ! : ℂ)) -
        Polynomial.aeval (-w) A *
          (Complex.exp (-w / 2) - ∑ j ∈ Finset.range (2 * n + 2), (-w / 2) ^ j / (j ! : ℂ))‖
      ≤ ‖Polynomial.aeval w A‖ *
          ‖Complex.exp (w / 2) - ∑ j ∈ Finset.range (2 * n + 2), (w / 2) ^ j / (j ! : ℂ)‖ +
        ‖Polynomial.aeval (-w) A‖ *
          ‖Complex.exp (-w / 2) - ∑ j ∈ Finset.range (2 * n + 2), (-w / 2) ^ j / (j ! : ℂ)‖ := htri
    _ ≤ (((n : ℝ) + 1) * B_A) * (C_exp * ω ^ (2 * n + 2)) +
        (((n : ℝ) + 1) * B_A) * (C_exp * ω ^ (2 * n + 2)) :=
        add_le_add
          (mul_le_mul (hA_bound w hw_le1) he1 (norm_nonneg _) (by positivity))
          (mul_le_mul (hA_bound (-w) (by rwa [norm_neg])) he2 (norm_nonneg _) (by positivity))
    _ = (2 * (((n : ℝ) + 1) * B_A) * C_exp) * ω ^ (2 * n + 2) := by ring

private lemma aeval_symmTruncPoly_tail_le {A : ℝ[X]} {n : ℕ} {B_A ω : ℝ}
    (hA_coeff : ∀ j, |A.coeff j| ≤ B_A) (hB_A : 0 ≤ B_A) (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1)
    {w : ℂ} (hw_norm : ‖w‖ ≤ ω) :
    ‖∑ m ∈ Finset.Ico (2 * n + 2) (3 * n + 2),
        ((symmTruncPoly n A).coeff m : ℂ) * w ^ m‖ ≤
      (((n : ℝ) + 1) * (2 * ((3 * n + 2 : ℕ) : ℝ) * B_A)) * ω ^ (2 * n + 2) := by
  have hw_le1 : ‖w‖ ≤ 1 := hw_norm.trans hω1
  have h2pos : (0 : ℝ) ≤ 2 * ((3 * n + 2 : ℕ) : ℝ) * B_A := by positivity
  calc ‖∑ m ∈ Finset.Ico (2 * n + 2) (3 * n + 2), ((symmTruncPoly n A).coeff m : ℂ) * w ^ m‖
      ≤ ∑ m ∈ Finset.Ico (2 * n + 2) (3 * n + 2),
          ‖((symmTruncPoly n A).coeff m : ℂ) * w ^ m‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ Finset.Ico (2 * n + 2) (3 * n + 2),
          (2 * ((3 * n + 2 : ℕ) : ℝ) * B_A) * ω ^ (2 * n + 2) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hm_mem := Finset.mem_Ico.mp hm
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
        have hc_le : |(symmTruncPoly n A).coeff m| ≤ 2 * ((3 * n + 2 : ℕ) : ℝ) * B_A := by
          have hbound := coeff_symmTruncPoly_bound n hB_A hA_coeff m
          have hm_le : (m : ℝ) + 1 ≤ ((3 * n + 2 : ℕ) : ℝ) := by exact_mod_cast hm_mem.2
          exact hbound.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hm_le (by norm_num)) hB_A)
        have hw_m : ‖w‖ ^ m ≤ ω ^ (2 * n + 2) :=
          (pow_le_pow_of_le_one (norm_nonneg w) hw_le1 hm_mem.1).trans
            (pow_le_pow_left₀ (norm_nonneg w) hw_norm _)
        exact mul_le_mul hc_le hw_m (by positivity) h2pos
    _ = ((3 * n + 2 - (2 * n + 2) : ℕ) : ℝ) *
          ((2 * ((3 * n + 2 : ℕ) : ℝ) * B_A) * ω ^ (2 * n + 2)) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ (((n : ℝ) + 1) * (2 * ((3 * n + 2 : ℕ) : ℝ) * B_A)) * ω ^ (2 * n + 2) := by
        have hcard : ((3 * n + 2 - (2 * n + 2) : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
          have : 3 * n + 2 - (2 * n + 2) = n := by omega
          rw [this]; linarith
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard h2pos)
          (pow_nonneg hω0 _)

private lemma aeval_symmTruncPoly_split {n : ℕ} {q_n δq_ω : ℝ[X]} (ω : ℝ)
    (hA_deg : (q_n + δq_ω).natDegree ≤ n)
    (hqn : ∀ k : Fin n, PowerSeries.coeff (2 * (k : ℕ) + 1) (symmExpSeries q_n) = 0)
    (hqn_top : PowerSeries.coeff (2 * n + 1) (symmExpSeries q_n) =
      (-1 : ℝ) ^ n * padeDiagRemCoeff n)
    (hδq : ∀ k : Fin n, PowerSeries.coeff (2 * (k : ℕ) + 1) (symmExpSeries δq_ω) =
      (-1 : ℝ) ^ (k : ℕ) * padeDiagRemCoeff n *
        (Polynomial.monicChebyshevT (2 * n + 1)).coeff (2 * (k : ℕ) + 1) *
        ω ^ (2 * (n - (k : ℕ)))) (x : ℝ) :
    Polynomial.aeval (Complex.I * (ω : ℂ) * (x : ℂ)) (symmTruncPoly n (q_n + δq_ω)) =
      Complex.I * (padeDiagRemCoeff n : ℂ) * (ω : ℂ) ^ (2 * n + 1) *
          (((Polynomial.monicChebyshevT (2 * n + 1)).eval x : ℝ) : ℂ) +
        (((PowerSeries.coeff (2 * n + 1) (symmExpSeries δq_ω) : ℝ) : ℂ) *
            (Complex.I * (ω : ℂ) * (x : ℂ)) ^ (2 * n + 1) +
          ∑ m ∈ Finset.Ico (2 * n + 2) (3 * n + 2),
            ((symmTruncPoly n (q_n + δq_ω)).coeff m : ℂ) *
              (Complex.I * (ω : ℂ) * (x : ℂ)) ^ m) := by
  set w : ℂ := Complex.I * (ω : ℂ) * (x : ℂ)
  set A_ω : ℝ[X] := q_n + δq_ω
  set T_odd : ℝ[X] := Polynomial.monicChebyshevT (2 * n + 1)
  have hdeg_st : (symmTruncPoly n A_ω).natDegree < 3 * n + 2 :=
    Nat.lt_succ_of_le (natDegree_symmTruncPoly_le n hA_deg)
  have hpair : ∀ r : ℕ, r ≤ n + 1 →
      ∑ m ∈ Finset.range (2 * r), ((symmTruncPoly n A_ω).coeff m : ℂ) * w ^ m =
      ∑ k ∈ Finset.range r,
        ((PowerSeries.coeff (2 * k + 1) (symmExpSeries A_ω) : ℝ) : ℂ) * w ^ (2 * k + 1) := by
    intro r hr; induction r with
    | zero => simp
    | succ r ih =>
      rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        ih (by omega), coeff_symmTruncPoly_eq n A_ω (by omega : 2 * r ≤ 2 * n + 1),
        coeff_even_symmExpSeries A_ω r, Complex.ofReal_zero, zero_mul, add_zero,
        coeff_symmTruncPoly_eq n A_ω (by omega : 2 * r + 1 ≤ 2 * n + 1), Finset.sum_range_succ]
  have hA_symm : symmExpSeries A_ω = symmExpSeries q_n + symmExpSeries δq_ω := by
    dsimp [A_ω, symmExpSeries]; rw [Polynomial.add_comp, Polynomial.coe_add, Polynomial.coe_add]
    ring
  have hlow_sum : ∑ k ∈ Finset.range n,
        ((PowerSeries.coeff (2 * k + 1) (symmExpSeries A_ω) : ℝ) : ℂ) * w ^ (2 * k + 1) =
      ∑ k : Fin n, Complex.I * (padeDiagRemCoeff n : ℂ) * (ω : ℂ) ^ (2 * n + 1) *
        ((T_odd.coeff (2 * (k : ℕ) + 1) : ℝ) : ℂ) * (x : ℂ) ^ (2 * (k : ℕ) + 1) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hA_symm, map_add, hqn k, zero_add, hδq k]
    dsimp [w]; rw [imag_pow_two_mul_add_one (k : ℕ) ω x]
    have hpow_tot : (ω : ℂ) ^ (2 * (n - (k : ℕ))) * (ω : ℂ) ^ (2 * (k : ℕ) + 1) =
        (ω : ℂ) ^ (2 * n + 1) := by rw [← pow_add]; congr 1; omega
    have hneg1 : (-1 : ℂ) ^ (k : ℕ) * (-1 : ℂ) ^ (k : ℕ) = 1 := by
      rw [← mul_pow]; norm_num
    push_cast
    linear_combination (Complex.I * (padeDiagRemCoeff n : ℂ) *
      (T_odd.coeff (2 * (k : ℕ) + 1) : ℂ) * (x : ℂ) ^ (2 * (k : ℕ) + 1) *
      (ω : ℂ) ^ (2 * (n - (k : ℕ))) * (ω : ℂ) ^ (2 * (k : ℕ) + 1)) * hneg1 +
      (Complex.I * (padeDiagRemCoeff n : ℂ) * (T_odd.coeff (2 * (k : ℕ) + 1) : ℂ) *
        (x : ℂ) ^ (2 * (k : ℕ) + 1)) * hpow_tot
  have htop_coeff :
      ((PowerSeries.coeff (2 * n + 1) (symmExpSeries A_ω) : ℝ) : ℂ) * w ^ (2 * n + 1) =
      Complex.I * (padeDiagRemCoeff n : ℂ) * (ω : ℂ) ^ (2 * n + 1) * (x : ℂ) ^ (2 * n + 1) +
        ((PowerSeries.coeff (2 * n + 1) (symmExpSeries δq_ω) : ℝ) : ℂ) * w ^ (2 * n + 1) := by
    rw [hA_symm, map_add, hqn_top, Complex.ofReal_add, add_mul]; congr 1
    dsimp [w]; rw [imag_pow_two_mul_add_one n ω x]
    have hneg1 : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by rw [← mul_pow]; norm_num
    push_cast
    linear_combination (Complex.I * (padeDiagRemCoeff n : ℂ) * (ω : ℂ) ^ (2 * n + 1) *
      (x : ℂ) ^ (2 * n + 1)) * hneg1
  have hmain_eq : (∑ k : Fin n,
        Complex.I * (padeDiagRemCoeff n : ℂ) * (ω : ℂ) ^ (2 * n + 1) *
          ((T_odd.coeff (2 * (k : ℕ) + 1) : ℝ) : ℂ) * (x : ℂ) ^ (2 * (k : ℕ) + 1)) +
        Complex.I * (padeDiagRemCoeff n : ℂ) * (ω : ℂ) ^ (2 * n + 1) * (x : ℂ) ^ (2 * n + 1) =
      Complex.I * (padeDiagRemCoeff n : ℂ) * (ω : ℂ) ^ (2 * n + 1) *
        ((T_odd.eval x : ℝ) : ℂ) := by
    rw [eval_monicChebyshevT_odd_eq_sum n x]; push_cast
    rw [mul_add, Finset.mul_sum, add_comm]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [Polynomial.aeval_eq_sum_range' hdeg_st,
    ← Finset.sum_range_add_sum_Ico _ (by omega : 2 * n + 2 ≤ 3 * n + 2)]
  simp_rw [Complex.real_smul]
  rw [show 2 * n + 2 = 2 * (n + 1) by omega, hpair (n + 1) le_rfl, Finset.sum_range_succ,
    hlow_sum, htop_coeff, ← add_assoc, hmain_eq, add_assoc]

/-- Quantitative small-frequency upper bound on the unitary best rational approximation error:
$E_{n,\omega}^u \le \text{asympErrorCoeff } n \cdot \omega^{2n+1} + C \omega^{2n+2}$ for small
$\omega \ge 0$. -/
theorem exists_unitaryError_le_asymp (n : ℕ) :
    ∃ C > 0, ∃ δ > 0, ∀ ω ∈ Set.Icc 0 δ,
      unitaryError n ω ≤ asympErrorCoeff n * ω ^ (2 * n + 1) + C * ω ^ (2 * n + 2) := by
  set Ψ_equiv : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    LinearEquiv.ofBijective (oddPerturbMap n)
      ⟨oddPerturbMap_injective n,
        LinearMap.injective_iff_surjective.mp (oddPerturbMap_injective n)⟩
  obtain ⟨K_Ψ, hK_Ψ_pos, hK_Ψ⟩ := asymp_linearMap_pi_norm_bound Ψ_equiv.symm.toLinearMap
  obtain ⟨C_exp, hC_exp_pos, r_exp, hr_exp_pos, h_exp_rem⟩ :=
    asymp_exists_exp_sub_sum_le (2 * n + 2)
  set q_n : ℝ[X] := (Polynomial.padeExpDenom n n).map (algebraMap ℚ ℝ)
  set T_odd : ℝ[X] := Polynomial.monicChebyshevT (2 * n + 1)
  set B_u : ℝ := padeDiagRemCoeff n * (1 + ∑ k : Fin n, |T_odd.coeff (2 * (k : ℕ) + 1)|)
  have hB_u_pos : 0 < B_u := mul_pos (padeDiagRemCoeff_pos n) (by positivity)
  set C_v : ℝ := K_Ψ * B_u
  have hC_v_pos : 0 < C_v := mul_pos hK_Ψ_pos hB_u_pos
  set B_qn : ℝ := 1 + ∑ j ∈ Finset.range (n + 1), |q_n.coeff j|
  have hB_qn_pos : 0 < B_qn := by positivity
  have hqn_coeff_le : ∀ j : ℕ, |q_n.coeff j| ≤ B_qn := fun j ↦ by
    by_cases hj : j ≤ n
    · have hle := Finset.single_le_sum (fun i _ ↦ abs_nonneg (q_n.coeff i))
        (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj))
      dsimp [B_qn]; linarith
    · have hdeg : q_n.natDegree = n := by
        rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective,
          Polynomial.natDegree_padeExpDenom]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), abs_zero]; exact hB_qn_pos.le
  set B_A : ℝ := B_qn + C_v
  have hB_A_pos : 0 < B_A := add_pos hB_qn_pos hC_v_pos
  set C_lin : ℝ := (n : ℝ) * B_A + 1
  have hC_lin_pos : 0 < C_lin := by positivity
  set δ : ℝ := min 1 (min r_exp ((4 * C_lin)⁻¹))
  have hδ_pos : 0 < δ := lt_min one_pos (lt_min hr_exp_pos (by positivity))
  set C_tail_poly : ℝ := ((n : ℝ) + 1) * (2 * ((3 * n + 2 : ℕ) : ℝ) * B_A)
  set C_tail_exp : ℝ := 2 * (((n : ℝ) + 1) * B_A) * C_exp
  set C_extra2n1 : ℝ := 2 * ((2 * n + 2 : ℕ) : ℝ) * C_v
  set C_B : ℝ := C_extra2n1 + C_tail_poly + C_tail_exp + 1
  have hC_B_pos : 0 < C_B := by positivity
  set C_tot : ℝ := 2 * C_lin * asympErrorCoeff n + 2 * C_B
  have hC_tot_pos : 0 < C_tot := by have := asympErrorCoeff_pos n; positivity
  refine ⟨C_tot, hC_tot_pos, δ, hδ_pos, fun ω hω ↦ ?_⟩
  have hω0 : 0 ≤ ω := hω.1
  have hω1 : ω ≤ 1 := hω.2.trans (min_le_left _ _)
  have hω_rexp : ω ≤ r_exp := hω.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hω_lin : ω ≤ (4 * C_lin)⁻¹ := hω.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hC_lin_ω_le : C_lin * ω ≤ 1 / 4 := by
    calc C_lin * ω ≤ C_lin * (4 * C_lin)⁻¹ := mul_le_mul_of_nonneg_left hω_lin hC_lin_pos.le
      _ = 1 / 4 := by field_simp [hC_lin_pos.ne']
  set u_ω : Fin n → ℝ := fun k ↦
    (-1 : ℝ) ^ (k : ℕ) * padeDiagRemCoeff n *
      T_odd.coeff (2 * (k : ℕ) + 1) * ω ^ (2 * (n - 1 - (k : ℕ)))
  have hu_norm : ‖u_ω‖ ≤ B_u := by
    refine (pi_norm_le_iff_of_nonneg hB_u_pos.le).mpr fun k ↦ ?_
    change |(-1 : ℝ) ^ (k : ℕ) * padeDiagRemCoeff n *
      T_odd.coeff (2 * (k : ℕ) + 1) * ω ^ (2 * (n - 1 - (k : ℕ)))| ≤ B_u
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (padeDiagRemCoeff_pos n), abs_pow, abs_of_nonneg hω0]
    have hcoeff_le : |T_odd.coeff (2 * (k : ℕ) + 1)| ≤
        1 + ∑ i : Fin n, |T_odd.coeff (2 * (i : ℕ) + 1)| := by
      linarith [Finset.single_le_sum (f := fun i : Fin n ↦ |T_odd.coeff (2 * (i : ℕ) + 1)|)
        (fun i _ ↦ abs_nonneg _) (Finset.mem_univ k)]
    have hγ_nn : 0 ≤ padeDiagRemCoeff n := (padeDiagRemCoeff_pos n).le
    calc padeDiagRemCoeff n * |T_odd.coeff (2 * (k : ℕ) + 1)| * ω ^ (2 * (n - 1 - (k : ℕ)))
        ≤ padeDiagRemCoeff n * |T_odd.coeff (2 * (k : ℕ) + 1)| * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ hω0 hω1) (mul_nonneg hγ_nn (abs_nonneg _))
      _ ≤ B_u := by rw [mul_one]; dsimp [B_u]; exact mul_le_mul_of_nonneg_left hcoeff_le hγ_nn
  set v_ω : Fin n → ℝ := ω ^ 2 • Ψ_equiv.symm u_ω
  have hv_norm : ‖v_ω‖ ≤ C_v * ω ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg ω)]
    calc ω ^ 2 * ‖Ψ_equiv.symm u_ω‖ ≤ ω ^ 2 * (K_Ψ * ‖u_ω‖) :=
          mul_le_mul_of_nonneg_left (hK_Ψ u_ω) (sq_nonneg ω)
      _ ≤ ω ^ 2 * (K_Ψ * B_u) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_norm hK_Ψ_pos.le) (sq_nonneg ω)
      _ = C_v * ω ^ 2 := by dsimp [C_v]; ring
  set δq_ω : ℝ[X] := polyOfPosVec n v_ω
  have hδq_coeff : ∀ j : ℕ, |δq_ω.coeff j| ≤ C_v * ω ^ 2 := fun j ↦ by
    rcases j with _ | j'
    · rw [Polynomial.coeff_zero_eq_eval_zero, eval_zero_polyOfPosVec, abs_zero]; positivity
    · by_cases hj' : j' < n
      · let idx : Fin n := ⟨j', hj'⟩
        change |δq_ω.coeff ((idx : ℕ) + 1)| ≤ C_v * ω ^ 2
        rw [coeff_polyOfPosVec_succ, ← Real.norm_eq_abs]
        exact (norm_le_pi_norm v_ω idx).trans hv_norm
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
          ((natDegree_polyOfPosVec_le n v_ω).trans_lt (by omega)), abs_zero]; positivity
  set A_ω : ℝ[X] := q_n + δq_ω
  have hqn_deg : q_n.natDegree = n := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective,
      Polynomial.natDegree_padeExpDenom]
  have hA_deg : A_ω.natDegree ≤ n :=
    (Polynomial.natDegree_add_le _ _).trans (max_le hqn_deg.le (natDegree_polyOfPosVec_le n v_ω))
  have hA_zero : A_ω.eval 0 = 1 := by
    have hq0 : q_n.eval 0 = 1 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map,
        Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_zero_padeExpDenom, map_one]
    rw [Polynomial.eval_add, hq0, eval_zero_polyOfPosVec, add_zero]
  have hA_coeff : ∀ j : ℕ, |A_ω.coeff j| ≤ B_A := fun j ↦ by
    rw [Polynomial.coeff_add]
    have h1 := hqn_coeff_le j
    have h2 : |δq_ω.coeff j| ≤ C_v :=
      (hδq_coeff j).trans (mul_le_of_le_one_right hC_v_pos.le (pow_le_one₀ hω0 hω1))
    have htri := abs_add_le (q_n.coeff j) (δq_ω.coeff j)
    dsimp [B_A]; linarith
  set Q_ω : ℂ[X] := (A_ω.comp (Polynomial.C ω * Polynomial.X)).map (algebraMap ℝ ℂ)
  have hQ_deg : Q_ω.natDegree ≤ n := by
    rw [Polynomial.natDegree_map, Polynomial.natDegree_comp]
    have hlin : (Polynomial.C ω * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le ω Polynomial.X).trans (by simp)
    exact (Nat.mul_le_mul_left _ hlin).trans (by omega)
  have hQ_ne : Q_ω ≠ 0 := fun h0 ↦ by
    have hev : Q_ω.eval 0 = 1 := by
      rw [Polynomial.eval_map, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero,
        Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_zero,
        hA_zero, map_one]
    rw [h0, Polynomial.eval_zero] at hev; norm_num at hev
  set r_ω : RatFunc ℂ :=
    algebraMap ℂ[X] (RatFunc ℂ) (paraConj Q_ω) / algebraMap ℂ[X] (RatFunc ℂ) Q_ω
  have hr_mem : r_ω ∈ unitaryApproxClass n := paraConj_div_mem_unitaryApproxClass hQ_deg hQ_ne
  have hpf := isPoleFreeOn_imagUnitIcc_of_mem_unitaryApproxClass hr_mem
  have hcont_err : ContinuousOn
      (fun x : ℝ ↦ ratEval r_ω (Complex.I * (x : ℂ)) - expScaled ω (Complex.I * (x : ℂ)))
      (Set.Icc (-1 : ℝ) 1) := by
    have hexp : ContinuousOn (expScaled ω) imagUnitIcc := by
      rw [show expScaled ω = fun z : ℂ ↦ Complex.exp ((ω : ℂ) * z) from funext (expScaled_apply ω)]
      exact (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    exact (hpf.continuousOn_ratEval.sub hexp).comp
      (continuous_const.mul Complex.continuous_ofReal).continuousOn
      (fun x hx ↦ mem_imagUnitIcc_iff.mpr ⟨x, hx, rfl⟩)
  refine (unitaryError_le_of_mem hr_mem).trans ?_
  rw [imagUniformNorm_le_iff hcont_err]
  intro x hx
  set w : ℂ := Complex.I * (ω : ℂ) * (x : ℂ)
  have hw_norm : ‖w‖ ≤ ω := by
    dsimp [w]; rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hω0, Real.norm_eq_abs]
    exact mul_le_of_le_one_right hω0 (abs_le.mpr hx)
  have hA_aeval_ge : 1 - C_lin * ω ≤ ‖Polynomial.aeval w A_ω‖ := by
    have hsub := aeval_sub_one_le hA_deg hA_zero hA_coeff hB_A_pos.le
      (le_add_of_nonneg_right zero_le_one) hω0 hω1 hw_norm
    have htri := norm_sub_norm_le (1 : ℂ) (1 - Polynomial.aeval w A_ω)
    rw [sub_sub_cancel, norm_one, norm_sub_rev] at htri; linarith
  have hA_aeval_pos : 0 < ‖Polynomial.aeval w A_ω‖ := by linarith [hC_lin_ω_le]
  have hQ_eval_w : Q_ω.eval (Complex.I * (x : ℂ)) = Polynomial.aeval w A_ω := by
    rw [Polynomial.eval_map, ← Polynomial.aeval_def, Polynomial.aeval_comp, map_mul,
      Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, Complex.real_smul,
      mul_one, show (ω : ℂ) * (Complex.I * (x : ℂ)) = w by dsimp [w]; ring]
  have hQ_dag_eval_w : (paraConj Q_ω).eval (Complex.I * (x : ℂ)) = Polynomial.aeval (-w) A_ω := by
    rw [paraConj_map_real, Polynomial.eval_map, ← Polynomial.aeval_def, Polynomial.aeval_comp,
      map_neg, Polynomial.aeval_X, Polynomial.aeval_comp, map_mul, Polynomial.aeval_C,
      Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one,
      show (ω : ℂ) * -(Complex.I * (x : ℂ)) = -w by dsimp [w]; ring]
  have hQ_ne_x : Q_ω.eval (Complex.I * (x : ℂ)) ≠ 0 := by
    rw [hQ_eval_w]; exact norm_ne_zero_iff.mp hA_aeval_pos.ne'
  rw [ratEval_div_algebraMap_of_eval_ne_zero hQ_ne_x, hQ_eval_w, hQ_dag_eval_w, expScaled_apply,
    show (ω : ℂ) * (Complex.I * (x : ℂ)) = w by dsimp [w]; ring]
  set f_val : ℂ := Polynomial.aeval w A_ω * Complex.exp (w / 2) -
    Polynomial.aeval (-w) A_ω * Complex.exp (-w / 2)
  have hident : Polynomial.aeval (-w) A_ω / Polynomial.aeval w A_ω - Complex.exp w =
      -(Complex.exp (w / 2) / Polynomial.aeval w A_ω) * f_val := by
    have hAw_ne : Polynomial.aeval w A_ω ≠ 0 := norm_ne_zero_iff.mp hA_aeval_pos.ne'
    have he1 : Complex.exp (w / 2) * Complex.exp (w / 2) = Complex.exp w := by
      rw [← Complex.exp_add, add_halves]
    have he2 : Complex.exp (w / 2) * Complex.exp (-w / 2) = 1 := by
      rw [← Complex.exp_add, show w / 2 + -w / 2 = 0 by ring, Complex.exp_zero]
    rw [← he1]
    have hnum : Polynomial.aeval (-w) A_ω - Polynomial.aeval w A_ω * Complex.exp (w / 2) ^ 2 =
      -(Complex.exp (w / 2) *
          (Polynomial.aeval w A_ω * Complex.exp (w / 2) -
            Polynomial.aeval (-w) A_ω * Complex.exp (-(w / 2)))) := by
      calc Polynomial.aeval (-w) A_ω - Polynomial.aeval w A_ω * Complex.exp (w / 2) ^ 2
          = Polynomial.aeval (-w) A_ω * (Complex.exp (w / 2) * Complex.exp (-w / 2)) -
              Polynomial.aeval w A_ω * (Complex.exp (w / 2) * Complex.exp (w / 2)) := by
              rw [he2, mul_one, sq]
        _ = -(Complex.exp (w / 2) *
              (Polynomial.aeval w A_ω * Complex.exp (w / 2) -
                Polynomial.aeval (-w) A_ω * Complex.exp (-(w / 2)))) := by
              rw [neg_div]; ring
    dsimp [f_val]; field_simp [hAw_ne]; exact hnum
  have hexp_half_norm : ‖Complex.exp (w / 2)‖ = 1 := by
    rw [show w / 2 = (((ω * x / 2 : ℝ) : ℂ) * Complex.I) by dsimp [w]; push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [hident, norm_mul, norm_neg, norm_div, hexp_half_norm]
  have hinv_le : 1 / ‖Polynomial.aeval w A_ω‖ ≤ 1 + 2 * C_lin * ω := by
    rw [div_le_iff₀ hA_aeval_pos]
    have h1 : (1 + 2 * C_lin * ω) * (1 - C_lin * ω) ≤
        (1 + 2 * C_lin * ω) * ‖Polynomial.aeval w A_ω‖ :=
      mul_le_mul_of_nonneg_left hA_aeval_ge (by positivity)
    have : 0 ≤ C_lin * ω * (1 - 2 * (C_lin * ω)) :=
      mul_nonneg (by positivity) (by linarith [hC_lin_ω_le])
    nlinarith
  have hf_sub_trunc : ‖f_val - Polynomial.aeval w (symmTruncPoly n A_ω)‖ ≤
      C_tail_exp * ω ^ (2 * n + 2) :=
    aeval_symmExp_sub_trunc_le hA_deg hA_coeff hB_A_pos.le hC_exp_pos.le hr_exp_pos h_exp_rem
      hω0 hω1 hω_rexp hw_norm
  have hδq_match : ∀ k : Fin n,
      PowerSeries.coeff (2 * (k : ℕ) + 1) (symmExpSeries δq_ω) =
        (-1 : ℝ) ^ (k : ℕ) * padeDiagRemCoeff n *
          T_odd.coeff (2 * (k : ℕ) + 1) * ω ^ (2 * (n - (k : ℕ))) := fun k ↦ by
    change oddPerturbMap n v_ω k = _
    have happ : oddPerturbMap n v_ω = ω ^ 2 • u_ω := by
      dsimp [v_ω]; rw [map_smul]; exact congrArg (ω ^ 2 • ·) (Ψ_equiv.apply_symm_apply u_ω)
    rw [happ, Pi.smul_apply, smul_eq_mul]; dsimp [u_ω]
    have hp : ω ^ 2 * ω ^ (2 * (n - 1 - (k : ℕ))) = ω ^ (2 * (n - (k : ℕ))) := by
      rw [← pow_add]; congr 1; omega
    linear_combination ((-1 : ℝ) ^ (k : ℕ) * padeDiagRemCoeff n *
      T_odd.coeff (2 * (k : ℕ) + 1)) * hp
  have htrunc_split := aeval_symmTruncPoly_split ω hA_deg
    (fun k ↦ coeff_symmExpSeries_padeExpDenom_le n (2 * (k : ℕ) + 1) (by omega))
    (coeff_two_mul_add_one_symmExpSeries_padeExpDenom n) hδq_match x
  have hextra_le :
      ‖((PowerSeries.coeff (2 * n + 1) (symmExpSeries δq_ω) : ℝ) : ℂ) * w ^ (2 * n + 1)‖ ≤
      C_extra2n1 * ω ^ (2 * n + 2) := by
    rw [← coeff_symmTruncPoly_eq n δq_ω le_rfl, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_pow]
    have hc_le :=
      coeff_symmTruncPoly_bound n (by positivity : 0 ≤ C_v * ω ^ 2) hδq_coeff (2 * n + 1)
    calc |(symmTruncPoly n δq_ω).coeff (2 * n + 1)| * ‖w‖ ^ (2 * n + 1)
        ≤ (2 * ((2 * n + 1 : ℕ) + 1 : ℝ) * (C_v * ω ^ 2)) * ω ^ (2 * n + 1) :=
          mul_le_mul hc_le (pow_le_pow_left₀ (norm_nonneg w) hw_norm _)
            (by positivity) (by positivity)
      _ = C_extra2n1 * (ω * ω ^ (2 * n + 2)) := by dsimp [C_extra2n1]; push_cast; ring
      _ ≤ C_extra2n1 * (1 * ω ^ (2 * n + 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hω1 (pow_nonneg hω0 _)) (by positivity)
      _ = C_extra2n1 * ω ^ (2 * n + 2) := by ring
  have htail_poly_le : ‖∑ m ∈ Finset.Ico (2 * n + 2) (3 * n + 2),
        ((symmTruncPoly n A_ω).coeff m : ℂ) * w ^ m‖ ≤ C_tail_poly * ω ^ (2 * n + 2) :=
    aeval_symmTruncPoly_tail_le hA_coeff hB_A_pos.le hω0 hω1 hw_norm
  have hT_le : |T_odd.eval x| ≤ (2 : ℝ)⁻¹ ^ (2 * n) := by
    have hnorm := Polynomial.norm_monicChebyshevT_Icc (2 * n + 1)
    have hle := ContinuousMap.norm_coe_le_norm
      (T_odd.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) ⟨x, hx⟩
    change |T_odd.eval x| ≤ _ at hle; rwa [hnorm, show 2 * n + 1 - 1 = 2 * n by omega] at hle
  have hmain_term_le : ‖Complex.I * (padeDiagRemCoeff n : ℂ) * (ω : ℂ) ^ (2 * n + 1) *
        ((T_odd.eval x : ℝ) : ℂ)‖ ≤ asympErrorCoeff n * ω ^ (2 * n + 1) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (padeDiagRemCoeff_pos n).le, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hω0, Complex.norm_real, Real.norm_eq_abs,
      asympErrorCoeff_eq_mul_padeDiagRemCoeff]
    have hγ_nn : 0 ≤ padeDiagRemCoeff n := (padeDiagRemCoeff_pos n).le
    calc padeDiagRemCoeff n * ω ^ (2 * n + 1) * |T_odd.eval x|
        ≤ padeDiagRemCoeff n * ω ^ (2 * n + 1) * (2 : ℝ)⁻¹ ^ (2 * n) :=
          mul_le_mul_of_nonneg_left hT_le (mul_nonneg hγ_nn (pow_nonneg hω0 _))
      _ = (2 : ℝ)⁻¹ ^ (2 * n) * padeDiagRemCoeff n * ω ^ (2 * n + 1) := by ring
  have hf_norm_le : ‖f_val‖ ≤ asympErrorCoeff n * ω ^ (2 * n + 1) + C_B * ω ^ (2 * n + 2) := by
    have hstep1 : ‖f_val‖ ≤ ‖f_val - Polynomial.aeval w (symmTruncPoly n A_ω)‖ +
        ‖Polynomial.aeval w (symmTruncPoly n A_ω)‖ := by
      conv_lhs => rw [show f_val = (f_val - Polynomial.aeval w (symmTruncPoly n A_ω)) +
        Polynomial.aeval w (symmTruncPoly n A_ω) by ring]
      exact norm_add_le _ _
    have hstep2 : ‖Polynomial.aeval w (symmTruncPoly n A_ω)‖ ≤
        ‖Complex.I * (padeDiagRemCoeff n : ℂ) * (ω : ℂ) ^ (2 * n + 1) *
            ((T_odd.eval x : ℝ) : ℂ)‖ +
          (‖((PowerSeries.coeff (2 * n + 1) (symmExpSeries δq_ω) : ℝ) : ℂ) * w ^ (2 * n + 1)‖ +
            ‖∑ m ∈ Finset.Ico (2 * n + 2) (3 * n + 2),
              ((symmTruncPoly n A_ω).coeff m : ℂ) * w ^ m‖) := by
      rw [htrunc_split]; exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    have hpow_nn : 0 ≤ ω ^ (2 * n + 2) := pow_nonneg hω0 _
    have hsum1 : ‖f_val - Polynomial.aeval w (symmTruncPoly n A_ω)‖ +
        (‖Complex.I * (padeDiagRemCoeff n : ℂ) * (ω : ℂ) ^ (2 * n + 1) *
            ((T_odd.eval x : ℝ) : ℂ)‖ +
          (‖((PowerSeries.coeff (2 * n + 1) (symmExpSeries δq_ω) : ℝ) : ℂ) * w ^ (2 * n + 1)‖ +
            ‖∑ m ∈ Finset.Ico (2 * n + 2) (3 * n + 2),
              ((symmTruncPoly n A_ω).coeff m : ℂ) * w ^ m‖)) ≤
        asympErrorCoeff n * ω ^ (2 * n + 1) + C_B * ω ^ (2 * n + 2) := by
      dsimp [C_B]; linarith
    exact hstep1.trans ((add_le_add le_rfl hstep2).trans hsum1)
  have hprod_le : 1 / ‖Polynomial.aeval w A_ω‖ * ‖f_val‖ ≤
      (1 + 2 * C_lin * ω) * (asympErrorCoeff n * ω ^ (2 * n + 1) + C_B * ω ^ (2 * n + 2)) :=
    mul_le_mul hinv_le hf_norm_le (norm_nonneg _) (by positivity)
  have hexpand : (1 + 2 * C_lin * ω) *
        (asympErrorCoeff n * ω ^ (2 * n + 1) + C_B * ω ^ (2 * n + 2)) =
      asympErrorCoeff n * ω ^ (2 * n + 1) +
        (2 * C_lin * asympErrorCoeff n + C_B + 2 * C_lin * ω * C_B) * ω ^ (2 * n + 2) := by
    rw [pow_succ _ (2 * n + 1)]; ring
  have hlin2 : 2 * C_lin * ω * C_B ≤ C_B := by
    calc 2 * C_lin * ω * C_B = (2 * (C_lin * ω)) * C_B := by ring
      _ ≤ 1 * C_B := mul_le_mul_of_nonneg_right (by linarith [hC_lin_ω_le]) hC_B_pos.le
      _ = C_B := one_mul C_B
  exact hprod_le.trans (hexpand.le.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (by dsimp [C_tot]; linarith) (pow_nonneg hω0 _))))

/-! ### Finite-dimensional polynomial and Hankel–Padé stability lemmas -/

private noncomputable def hankelPadeMap (n : ℕ) :
    (Fin (2 * n + 1) → ℂ) →ₗ[ℂ] (Fin (2 * n + 1) → ℂ) where
  toFun v m := PowerSeries.coeff (m : ℕ)
    (((∑ j : Fin (n + 1), Polynomial.C (v ⟨j, by omega⟩) * Polynomial.X ^ (j : ℕ) : ℂ[X]) :
        PowerSeries ℂ) -
      ((∑ k : Fin n, Polynomial.C (v ⟨n + 1 + k, by omega⟩) *
          Polynomial.X ^ ((k : ℕ) + 1) : ℂ[X]) : PowerSeries ℂ) * PowerSeries.exp ℂ)
  map_add' u v := by
    ext m
    have hL : (∑ j : Fin (n + 1), Polynomial.C (u ⟨j, by omega⟩) * Polynomial.X ^ (j : ℕ)) +
        (∑ j : Fin (n + 1), Polynomial.C (v ⟨j, by omega⟩) * Polynomial.X ^ (j : ℕ)) =
        ∑ j : Fin (n + 1), Polynomial.C ((u + v) ⟨j, by omega⟩) * Polynomial.X ^ (j : ℕ) := by
      simp [Finset.sum_add_distrib, add_mul]
    have hR : (∑ k : Fin n, Polynomial.C (u ⟨n + 1 + k, by omega⟩) *
          Polynomial.X ^ ((k : ℕ) + 1)) +
        (∑ k : Fin n, Polynomial.C (v ⟨n + 1 + k, by omega⟩) *
          Polynomial.X ^ ((k : ℕ) + 1)) =
        ∑ k : Fin n, Polynomial.C ((u + v) ⟨n + 1 + k, by omega⟩) *
          Polynomial.X ^ ((k : ℕ) + 1) := by
      simp [Finset.sum_add_distrib, add_mul]
    simp only [← hL, ← hR, Polynomial.coe_add]
    rw [show ∀ a b c d e : PowerSeries ℂ, (a + b) - (c + d) * e = (a - c * e) + (b - d * e) from
      fun _ _ _ _ _ ↦ by ring, map_add]; rfl
  map_smul' c v := by
    ext m
    have hL : (∑ j : Fin (n + 1),
          Polynomial.C ((c • v) ⟨j, by omega⟩) * Polynomial.X ^ (j : ℕ)) =
        Polynomial.C c * ∑ j : Fin (n + 1), Polynomial.C (v ⟨j, by omega⟩) *
          Polynomial.X ^ (j : ℕ) := by
      simp only [Pi.smul_apply, smul_eq_mul, Polynomial.C_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hR : (∑ k : Fin n,
          Polynomial.C ((c • v) ⟨n + 1 + k, by omega⟩) * Polynomial.X ^ ((k : ℕ) + 1)) =
        Polynomial.C c * ∑ k : Fin n, Polynomial.C (v ⟨n + 1 + k, by omega⟩) *
          Polynomial.X ^ ((k : ℕ) + 1) := by
      simp only [Pi.smul_apply, smul_eq_mul, Polynomial.C_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hcoe : ∀ A B : ℂ[X], ((A * B : ℂ[X]) : PowerSeries ℂ) =
        (A : PowerSeries ℂ) * (B : PowerSeries ℂ) := fun A B ↦ by
      ext r; simp [PowerSeries.coeff_mul]
    rw [RingHom.id_apply, hL, hR, hcoe, hcoe, mul_assoc, ← mul_sub, Polynomial.coe_C,
      PowerSeries.coeff_C_mul]; rfl

theorem poly_coeff_bound_of_Icc (d : ℕ) :
    ∃ K > 0, ∀ (H : ℂ[X]) (B : ℝ), 0 ≤ B → H.natDegree ≤ d →
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖H.eval (x : ℂ)‖ ≤ B) → ∀ m ≤ d, ‖H.coeff m‖ ≤ K * B := by
  let polyOf : (Fin (d + 1) → ℂ) → ℂ[X] := fun v ↦
    ∑ j : Fin (d + 1), Polynomial.C (v j) * Polynomial.X ^ (j : ℕ)
  have hpoly_deg : ∀ v, (polyOf v).natDegree ≤ d := fun v ↦ by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    exact ⟨Nat.zero_le d, fun j _ ↦
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp j.isLt)⟩
  have hpoly_coeff : ∀ v (j : Fin (d + 1)), (polyOf v).coeff (j : ℕ) = v j := fun v j ↦ by
    rw [Polynomial.finsetSum_coeff]; simp_rw [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; rw [ite_eq_right]; exact fun h ↦ absurd (Fin.ext h.symm) hij
    · intro hm; exact absurd (Finset.mem_univ j) hm
  let E : (Fin (d + 1) → ℂ) →ₗ[ℂ] (Fin (d + 1) → ℂ) :=
    { toFun := fun v k ↦ (polyOf v).eval (((k : ℝ) / ((d : ℝ) + 1) : ℝ) : ℂ)
      map_add' := fun u v ↦ by
        ext k; have hp : polyOf (u + v) = polyOf u + polyOf v := by
          simp [polyOf, Finset.sum_add_distrib, add_mul]
        simp [hp]
      map_smul' := fun c v ↦ by
        ext k; have hp : polyOf (c • v) = Polynomial.C c * polyOf v := by
          simp only [polyOf, Pi.smul_apply, smul_eq_mul, Polynomial.C_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        simp [hp] }
  have hinj : Function.Injective E := fun u v huv ↦ by
    rw [← sub_eq_zero] at huv ⊢; rw [← map_sub] at huv
    have hP0 : polyOf (u - v) = 0 := Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero
      Finset.univ (fun i _ j _ hij ↦ by
        have hr := Complex.ofReal_injective hij
        have hd : (d : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hd] at hr; exact Fin.ext (by exact_mod_cast hr))
      (by rw [Finset.card_univ, Fintype.card_fin]
          exact (Polynomial.degree_le_natDegree.trans
            (Nat.cast_le.mpr (hpoly_deg _))).trans_lt (by norm_cast; omega))
      (fun k _ ↦ congrFun huv k)
    ext j; have := congrArg (fun P : ℂ[X] ↦ P.coeff (j : ℕ)) hP0
    simpa [hpoly_coeff] using this
  set E_eq := LinearEquiv.ofBijective E ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  obtain ⟨K, hK_pos, hK⟩ := asymp_linearMap_pi_norm_bound E_eq.symm.toLinearMap
  refine ⟨K, hK_pos, fun H B hB hdeg hbd m hm ↦ ?_⟩
  let v : Fin (d + 1) → ℂ := fun j ↦ H.coeff (j : ℕ)
  have hPv : polyOf v = H := by
    ext k; by_cases hk : k < d + 1
    · exact hpoly_coeff v ⟨k, hk⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((hpoly_deg v).trans_lt (by omega)),
        Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (by omega))]
  have hEv : ‖E v‖ ≤ B := (pi_norm_le_iff_of_nonneg hB).mpr fun k ↦ by
    change ‖(polyOf v).eval (((k : ℝ) / ((d : ℝ) + 1) : ℝ) : ℂ)‖ ≤ B
    rw [hPv]
    refine hbd _ ⟨le_trans (by norm_num)
      (by positivity : (0 : ℝ) ≤ (k : ℝ) / ((d : ℝ) + 1)), ?_⟩
    rw [div_le_one (by positivity)]
    exact_mod_cast (Nat.lt_succ_iff.mp k.isLt).trans (Nat.le_succ d)
  have hle : ‖H.coeff m‖ ≤ ‖v‖ := norm_le_pi_norm v ⟨m, Nat.lt_succ_of_le hm⟩
  rw [(E_eq.symm_apply_apply v).symm] at hle
  exact hle.trans ((hK (E v)).trans (mul_le_mul_of_nonneg_left hEv hK_pos.le))

theorem pade_decomp_coeff_bound (n : ℕ) :
    ∃ K > 0, ∀ (A B : ℂ[X]) (M : ℝ), 0 ≤ M → A.natDegree ≤ n → B.natDegree ≤ n →
      B.eval 0 = 0 →
      (∀ m ≤ 2 * n, ‖PowerSeries.coeff m
        ((A : PowerSeries ℂ) - (B : PowerSeries ℂ) * PowerSeries.exp ℂ)‖ ≤ M) →
      (∀ j, ‖A.coeff j‖ ≤ K * M) ∧ (∀ j, ‖B.coeff j‖ ≤ K * M) := by
  let LOf : (Fin (2 * n + 1) → ℂ) → ℂ[X] := fun v ↦
    ∑ j : Fin (n + 1), Polynomial.C (v ⟨j, by omega⟩) * Polynomial.X ^ (j : ℕ)
  let ROf : (Fin (2 * n + 1) → ℂ) → ℂ[X] := fun v ↦
    ∑ k : Fin n, Polynomial.C (v ⟨n + 1 + k, by omega⟩) * Polynomial.X ^ ((k : ℕ) + 1)
  have hL_deg : ∀ v, (LOf v).natDegree ≤ n := fun v ↦ by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    exact ⟨Nat.zero_le n, fun j _ ↦
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp j.isLt)⟩
  have hR_deg : ∀ v, (ROf v).natDegree ≤ n := fun v ↦ by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    exact ⟨Nat.zero_le n, fun k _ ↦
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.succ_le_of_lt k.isLt)⟩
  have hL_c : ∀ v {r : ℕ} (hr : r < n + 1), (LOf v).coeff r = v ⟨r, by omega⟩ := fun v r hr ↦ by
    rw [Polynomial.finsetSum_coeff]; simp_rw [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single ⟨r, hr⟩]
    · simp
    · intro j _ hj; rw [ite_eq_right]; exact fun h ↦ absurd (Fin.ext h.symm) hj
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hR_c : ∀ v {r : ℕ} (hr : r < n), (ROf v).coeff (r + 1) = v ⟨n + 1 + r, by omega⟩ :=
      fun v r hr ↦ by
    rw [Polynomial.finsetSum_coeff]; simp_rw [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single ⟨r, hr⟩]
    · simp
    · intro k _ hk; rw [ite_eq_right]; exact fun h ↦ absurd (Fin.ext (Nat.succ.inj h).symm) hk
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hinj : Function.Injective (hankelPadeMap n) := fun u v huv ↦ by
    rw [← sub_eq_zero] at huv ⊢; rw [← map_sub] at huv
    set w := u - v; set A := LOf w; set B := ROf w
    set p_n : ℂ[X] := (Polynomial.padeExpNum n n).map (algebraMap ℚ ℂ)
    set q_n : ℂ[X] := (Polynomial.padeExpDenom n n).map (algebraMap ℚ ℂ)
    set H : ℂ[X] := q_n * A - p_n * B
    have hq_deg : q_n.natDegree = n := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective,
        Polynomial.natDegree_padeExpDenom]
    have hp_deg : p_n.natDegree = n := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective,
        Polynomial.natDegree_padeExpNum]
    have hH_deg : H.natDegree ≤ 2 * n := (Polynomial.natDegree_sub_le _ _).trans
      (max_le (Polynomial.natDegree_mul_le.trans (by linarith [hL_deg w]))
        (Polynomial.natDegree_mul_le.trans (by linarith [hR_deg w])))
    have hcoe : ∀ X Y : ℂ[X], ((X * Y : ℂ[X]) : PowerSeries ℂ) =
        (X : PowerSeries ℂ) * (Y : PowerSeries ℂ) := fun X Y ↦ by
      ext m; simp [PowerSeries.coeff_mul]
    have hH_ser : (H : PowerSeries ℂ) =
        (q_n : PowerSeries ℂ) *
          ((A : PowerSeries ℂ) - (B : PowerSeries ℂ) * PowerSeries.exp ℂ) +
        (B : PowerSeries ℂ) *
          ((q_n : PowerSeries ℂ) * PowerSeries.exp ℂ - (p_n : PowerSeries ℂ)) := by
      dsimp [H]; rw [Polynomial.coe_sub, hcoe, hcoe]; ring
    have hH0 : H = 0 := by
      ext m; rw [Polynomial.coeff_zero]; by_cases hm : m ≤ 2 * n
      · rw [← Polynomial.coeff_coe, hH_ser, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
          Finset.sum_eq_zero fun ij hij ↦ by
            have hle : ij.2 ≤ 2 * n :=
              (Nat.le_add_left ij.2 ij.1).trans ((Finset.mem_antidiagonal.mp hij).le.trans hm)
            have hw0 : PowerSeries.coeff ij.2 ((A : PowerSeries ℂ) -
                (B : PowerSeries ℂ) * PowerSeries.exp ℂ) = 0 :=
              congrFun huv ⟨ij.2, by omega⟩
            rw [hw0, mul_zero],
          Finset.sum_eq_zero fun ij hij ↦ by
            have hle : ij.2 ≤ 2 * n :=
              (Nat.le_add_left ij.2 ij.1).trans ((Finset.mem_antidiagonal.mp hij).le.trans hm)
            rw [coeff_padeExp_diag_field_le n ij.2 hle, mul_zero], add_zero]
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (hH_deg.trans_lt (lt_of_not_ge hm))
    obtain ⟨Q, hQ⟩ := (isCoprime_padeExpNum_padeExpDenom (K := ℂ) n).symm.dvd_of_dvd_mul_left
      ⟨A, (sub_eq_zero.mp hH0).symm⟩
    have hQ0 : Q = 0 := by
      by_contra hQ_ne
      have hq_ne : q_n ≠ 0 := Polynomial.map_ne_zero (Polynomial.padeExpDenom_ne_zero n n)
      have hdeg_eq : B.natDegree = n + Q.natDegree := by
        rw [hQ, Polynomial.natDegree_mul hq_ne hQ_ne, hq_deg]
      have hQ_c := Polynomial.eq_C_of_natDegree_eq_zero (by linarith [hR_deg w] : Q.natDegree = 0)
      have hev0 := congrArg (Polynomial.eval 0) hQ
      have hq0 : q_n.eval 0 = 1 := by
        rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map,
          Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_zero_padeExpDenom, map_one]
      have hB0 : B.eval 0 = 0 := by simp [B, ROf, Polynomial.eval_finsetSum]
      rw [hB0, Polynomial.eval_mul, hq0, one_mul, hQ_c, Polynomial.eval_C] at hev0
      exact hQ_ne (by rw [hQ_c, ← hev0, map_zero])
    have hB0 : B = 0 := by rw [hQ, hQ0, mul_zero]
    have hA0 : A = 0 := (mul_eq_zero.mp (by rw [sub_eq_zero.mp hH0, hB0, mul_zero])).resolve_left
      (Polynomial.map_ne_zero (Polynomial.padeExpDenom_ne_zero n n))
    ext m; by_cases hm : (m : ℕ) < n + 1
    · have hc := congrArg (fun P : ℂ[X] ↦ P.coeff (m : ℕ)) hA0
      rw [hL_c w hm, Polynomial.coeff_zero] at hc
      rwa [show (⟨(m : ℕ), by omega⟩ : Fin (2 * n + 1)) = m from Fin.ext rfl] at hc
    · have hk : (m : ℕ) - (n + 1) < n := by omega
      have hc := congrArg (fun P : ℂ[X] ↦ P.coeff ((m : ℕ) - (n + 1) + 1)) hB0
      rw [hR_c w hk, Polynomial.coeff_zero] at hc
      rwa [show (⟨n + 1 + ((m : ℕ) - (n + 1)), by omega⟩ : Fin (2 * n + 1)) = m from
        Fin.ext (by dsimp; omega)] at hc
  set L_eq := LinearEquiv.ofBijective (hankelPadeMap n)
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  obtain ⟨K, hK_pos, hK⟩ := asymp_linearMap_pi_norm_bound L_eq.symm.toLinearMap
  refine ⟨K, hK_pos, fun A B M hM hA_deg hB_deg hB0 hbound ↦ ?_⟩
  let v : Fin (2 * n + 1) → ℂ := fun m ↦
    if (m : ℕ) < n + 1 then A.coeff (m : ℕ) else B.coeff ((m : ℕ) - n)
  have hLv : LOf v = A ∧ ROf v = B := by
    constructor <;> ext r
    · by_cases hr : r < n + 1
      · rw [hL_c v hr]; dsimp [v]; rw [ite_eq_left hr]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((hL_deg v).trans_lt (by omega)),
          Polynomial.coeff_eq_zero_of_natDegree_lt (hA_deg.trans_lt (by omega))]
    · rcases r with _ | r'
      · rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero, hB0]
        simp [ROf, Polynomial.eval_finsetSum]
      · by_cases hr : r' < n
        · rw [hR_c v hr]; dsimp [v]
          rw [ite_eq_right (by omega), show n + 1 + r' - n = r' + 1 by omega]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((hR_deg v).trans_lt (by omega)),
            Polynomial.coeff_eq_zero_of_natDegree_lt (hB_deg.trans_lt (by omega))]
  have hmap_le : ‖hankelPadeMap n v‖ ≤ M := (pi_norm_le_iff_of_nonneg hM).mpr fun m ↦ by
    change ‖PowerSeries.coeff (m : ℕ) ((LOf v : PowerSeries ℂ) -
      (ROf v : PowerSeries ℂ) * PowerSeries.exp ℂ)‖ ≤ M
    rw [hLv.1, hLv.2]; exact hbound (m : ℕ) (by omega)
  have hv_le : ‖v‖ ≤ K * M := by
    rw [(L_eq.symm_apply_apply v).symm]
    exact (hK _).trans (mul_le_mul_of_nonneg_left hmap_le hK_pos.le)
  exact ⟨fun j ↦ by
    by_cases hj : j < n + 1
    · have hle := norm_le_pi_norm v ⟨j, by omega⟩; dsimp [v] at hle; rw [ite_eq_left hj] at hle
      exact hle.trans hv_le
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hA_deg.trans_lt (by omega)), norm_zero]
      positivity,
    fun j ↦ by
    rcases j with _ | j'
    · rw [Polynomial.coeff_zero_eq_eval_zero, hB0, norm_zero]; positivity
    · by_cases hj : j' < n
      · have hle := norm_le_pi_norm v ⟨n + 1 + j', by omega⟩; dsimp [v] at hle
        rw [ite_eq_right (by omega), show n + 1 + j' - n = j' + 1 by omega] at hle
        exact hle.trans hv_le
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hB_deg.trans_lt (by omega)), norm_zero]
        positivity⟩

end Papers.arxiv_2410_06903
