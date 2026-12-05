module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André LeClair, "Thermodynamic formulation
   of vacuum energy density in flat spacetime and potential implications for the cosmological
   constant", arXiv:2404.02350 (v1), https://arxiv.org/abs/2404.02350. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Papers.arxiv_2404_02350.ThermalAsymptotics

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# All-`D` Heat-Kernel Modularity and `D = 2` Bosonic SpC Modularity (Section IV.C)

This module formalizes the all-dimension Schwinger heat-kernel modularity identity and the
`D = 2` bosonic spatially compactified (SpC) cutoff modularity calculation from Section IV.C
(and Property 4) of André LeClair, *Thermodynamic formulation of vacuum energy density in flat
spacetime and potential implications for the cosmological constant* (`arXiv:2404.02350v1`,
JHEP 2024):

- Riemann's functional equation `chi_functional_eq_spc` (`χ(z) = χ(1 - z)`).
- The subtracted Poisson theta kernel `spcThetaDiff a u`, Gaussian integral identity
  `integral_exp_neg_pi_sq_mul`, half-integer theta splitting `tsum_exp_neg_mul_half_add_sq`,
  the `s = -1` theta duality `tsum_neg_one_pow_exp_neg_mul_int_sq`, and the exact all-`D`
  heat-kernel modularity representation `freeEnergyThermal_eq_spcHeatKernel`.
- `D = 2` SpC bosonic mode sum `spcSumTwoBoson` and subtracted continuum integral `spcIntTwo`,
  exact FTC evaluation `spcIntTwo_eq`, `O(N^{-2})` asymptotic `spcIntTwo_isBigO` (together with
  the uniform bound `spcIntTwo_sub_asym_bound`), explicit `log N` vs. `harmonic N` cancellation
  `spcTwoBoson_zetaReg_eq`, and `N → ∞` convergence `tendsto_spcTwoBoson_sub_int` to the
  thermal-channel free energy density `freeEnergyThermal 1 1 m β`.

## Main declarations

* `chi_functional_eq_spc`, `spcThetaDiff`, `spcThetaDiff_def`, `spcThetaDiff_apply`,
  `integral_exp_neg_pi_sq_mul`, `summable_exp_neg_mul_add_sq`,
  `tsum_exp_neg_mul_half_add_sq`, `tsum_neg_one_pow_exp_neg_mul_int_sq`,
  `integral_Ioi_comp_inv`, `freeEnergyThermal_eq_spcHeatKernel`.
* `spcSumTwoBoson`, `spcSumTwoBoson_def`, `spcSumTwoBoson_apply`,
  `spcIntTwo`, `spcIntTwo_def`, `spcIntTwo_apply`, `spcSumTwoBoson_eq`,
  `spcIntTwo_eq`, `spcIntTwo_sub_asym_bound`, `spcIntTwo_isBigO`,
  `spcTwoBoson_zeta_neg_one`, `spcTwoBoson_zetaReg_eq`, `tendsto_spcTwoBoson_sub_int`.

## Source correspondence

* `CCDefined.tex`:
  - Property 4 (lines 680–688) and eq. `func` (line 532): `chi_functional_eq_spc`,
    `freeEnergyThermal_eq_spcHeatKernel`.
  - Section IV.C (lines 951–1046), eqs. `spactified1`, `D2Boson`, `D2Boson2`, `sums1`,
    `D2Boson4`, `D2Boson5`, `zetareg`: `spcSumTwoBoson`, `spcIntTwo`, `spcSumTwoBoson_eq`,
    `spcIntTwo_eq`, `spcIntTwo_isBigO`, `spcTwoBoson_zeta_neg_one`,
    `spcTwoBoson_zetaReg_eq`, `tendsto_spcTwoBoson_sub_int`.
-/

public section

namespace Papers.arxiv_2404_02350

open Asymptotics Filter MeasureTheory Set Real Complex
open scoped Topology

/-! ### Section 1: All-`D` Heat-Kernel Modularity and Riemann Functional Equation -/

/-- Riemann's functional equation `χ(z) = χ(1 - z)` underlying Modularity
(Property 4, eq. `func`). -/
theorem chi_functional_eq_spc (z : ℂ) : chi z = chi (1 - z) :=
  (chi_one_sub z).symm

/-- Subtracted theta kernel in the spatially compactified (SpC) heat-kernel representation:
`∑_{l ∈ ℤ} exp(-π (l + a)^2 u) - ∫_ℝ exp(-π x^2 u) dx`. -/
noncomputable def spcThetaDiff (a u : ℝ) : ℝ :=
  (∑' l : ℤ, Real.exp (-π * (l + a : ℝ) ^ 2 * u)) - ∫ x : ℝ, Real.exp (-π * x ^ 2 * u)

/-- Unapplied definitional equality for `spcThetaDiff`. -/
theorem spcThetaDiff_def :
    spcThetaDiff = fun a u : ℝ ↦
      (∑' l : ℤ, Real.exp (-π * (l + a : ℝ) ^ 2 * u)) -
        ∫ x : ℝ, Real.exp (-π * x ^ 2 * u) := by
  ext a u
  rw [spcThetaDiff]

/-- Definitional expansion of `spcThetaDiff`. -/
@[simp]
theorem spcThetaDiff_apply (a u : ℝ) :
    spcThetaDiff a u =
      (∑' l : ℤ, Real.exp (-π * (l + a : ℝ) ^ 2 * u)) -
        ∫ x : ℝ, Real.exp (-π * x ^ 2 * u) := by
  rw [spcThetaDiff]

/-- Exact evaluation of the Gaussian integral `∫_ℝ exp(-π x^2 u) dx = u^{-1/2}` for `u > 0`. -/
theorem integral_exp_neg_pi_sq_mul {u : ℝ} (hu : 0 < u) :
    ∫ x : ℝ, Real.exp (-π * x ^ 2 * u) = u ^ (-1 / 2 : ℝ) := by
  have hcongr : (∫ x : ℝ, Real.exp (-π * x ^ 2 * u)) =
      ∫ x : ℝ, Real.exp (-(π * u) * x ^ 2) := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    ring_nf
  rw [hcongr, integral_gaussian (π * u),
    show π / (π * u) = u⁻¹ by field_simp [Real.pi_ne_zero],
    Real.sqrt_eq_rpow, Real.inv_rpow hu.le, ← Real.rpow_neg hu.le]
  congr 1
  ring

/-- Summability of the shifted theta series `∑_{l ∈ ℤ} exp(-π (l + a)^2 u)` for `u > 0`. -/
theorem summable_exp_neg_mul_add_sq (a : ℝ) {u : ℝ} (hu : 0 < u) :
    Summable fun l : ℤ ↦ Real.exp (-π * (l + a : ℝ) ^ 2 * u) := by
  have hnat : ∀ sgn : ℝ, Summable fun n : ℕ ↦ Real.exp (-π * ((n : ℝ) + sgn) ^ 2 * u) := by
    intro sgn
    have hpiu : 0 < π * u := mul_pos Real.pi_pos hu
    have hgeom : Summable fun n : ℕ ↦ (Real.exp (-π * u)) ^ n :=
      summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by linarith))
    obtain ⟨N, hN⟩ := exists_nat_ge (2 * |sgn| + 4)
    rw [← summable_nat_add_iff N]
    refine ((summable_nat_add_iff N).mpr hgeom).of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le)
      fun n ↦ ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have h2 : ((n + N : ℕ) : ℝ) ≤ (((n + N : ℕ) : ℝ) + sgn) ^ 2 := by
      have hk : 2 * |sgn| + 4 ≤ ((n + N : ℕ) : ℝ) := by
        have hcast : ((n + N : ℕ) : ℝ) = (n : ℝ) + (N : ℝ) := by push_cast; rfl
        linarith [n.cast_nonneg (α := ℝ)]
      have hk4 : (4 : ℝ) ≤ ((n + N : ℕ) : ℝ) := by
        linarith [abs_nonneg sgn]
      have hhalf : ((n + N : ℕ) : ℝ) / 2 ≤ ((n + N : ℕ) : ℝ) + sgn := by
        linarith [neg_abs_le sgn]
      have hsq1 : (((n + N : ℕ) : ℝ) / 2) ^ 2 ≤ (((n + N : ℕ) : ℝ) + sgn) ^ 2 :=
        sq_le_sq' (by linarith [n.cast_nonneg (α := ℝ)]) hhalf
      have hsq0 : ((n + N : ℕ) : ℝ) ≤ (((n + N : ℕ) : ℝ) / 2) ^ 2 := by
        nlinarith
      exact hsq0.trans hsq1
    calc -π * (((n + N : ℕ) : ℝ) + sgn) ^ 2 * u
        = -(π * u) * (((n + N : ℕ) : ℝ) + sgn) ^ 2 := by ring
      _ ≤ -(π * u) * ((n + N : ℕ) : ℝ) := mul_le_mul_of_nonpos_left h2 (neg_nonpos.mpr hpiu.le)
      _ = ((n + N : ℕ) : ℝ) * (-π * u) := by ring
  refine Summable.of_nat_of_neg (hnat a) ?_
  refine (hnat (-a)).congr fun n ↦ ?_
  congr 1
  push_cast
  ring

private def intEvenOddEquiv : ℤ ⊕ ℤ ≃ ℤ where
  toFun := Sum.elim (fun m ↦ 2 * m) (fun m ↦ 2 * m + 1)
  invFun k := if k % 2 = 0 then Sum.inl (k / 2) else Sum.inr ((k - 1) / 2)
  left_inv s := by
    cases s with
    | inl m => simp
    | inr m =>
      change (if (2 * m + 1) % 2 = 0 then Sum.inl ((2 * m + 1) / 2)
        else Sum.inr ((2 * m + 1 - 1) / 2)) = Sum.inr m
      split_ifs with h
      · omega
      · congr 1
        omega
  right_inv k := by
    by_cases hk : k % 2 = 0 <;> simp [hk] <;> omega

private lemma tsum_int_split_even_odd {f : ℤ → ℝ} (hf : Summable f) :
    (∑' k : ℤ, f k) = (∑' m : ℤ, f (2 * m)) + ∑' m : ℤ, f (2 * m + 1) := by
  have heven : Summable fun m : ℤ ↦ f (2 * m) :=
    hf.comp_injective fun _ _ h ↦ by omega
  have hodd : Summable fun m : ℤ ↦ f (2 * m + 1) :=
    hf.comp_injective fun _ _ h ↦ by omega
  have hsum : HasSum (fun s : ℤ ⊕ ℤ ↦ f (intEvenOddEquiv s))
      ((∑' m : ℤ, f (2 * m)) + ∑' m : ℤ, f (2 * m + 1)) :=
    HasSum.sum heven.hasSum hodd.hasSum
  rw [← intEvenOddEquiv.tsum_eq f]
  exact hsum.tsum_eq

/-- Half-integer theta splitting identity for `u > 0`:
`∑_{l ∈ ℤ} exp(-π (l + 1/2)^2 u) = ∑_{k ∈ ℤ} exp(-π (u/4) k^2) - ∑_{n ∈ ℤ} exp(-π u n^2)`. -/
theorem tsum_exp_neg_mul_half_add_sq {u : ℝ} (hu : 0 < u) :
    (∑' l : ℤ, Real.exp (-π * (l + 1 / 2 : ℝ) ^ 2 * u)) =
      (∑' k : ℤ, Real.exp (-π * (u / 4) * (k : ℝ) ^ 2)) -
        ∑' n : ℤ, Real.exp (-π * u * (n : ℝ) ^ 2) := by
  have hsum4 : Summable fun k : ℤ ↦ Real.exp (-π * (u / 4) * (k : ℝ) ^ 2) :=
    (summable_exp_neg_mul_add_sq 0 (u := u / 4) (by positivity)).congr fun k ↦
      congrArg Real.exp (by simp only [add_zero]; ring)
  have hsplit := tsum_int_split_even_odd hsum4
  have heven : (∑' m : ℤ, Real.exp (-π * (u / 4) * ((2 * m : ℤ) : ℝ) ^ 2)) =
      ∑' n : ℤ, Real.exp (-π * u * (n : ℝ) ^ 2) := by
    refine tsum_congr fun m ↦ congrArg Real.exp (by push_cast; ring)
  have hodd : (∑' m : ℤ, Real.exp (-π * (u / 4) * ((2 * m + 1 : ℤ) : ℝ) ^ 2)) =
      ∑' l : ℤ, Real.exp (-π * (l + 1 / 2 : ℝ) ^ 2 * u) := by
    refine tsum_congr fun l ↦ congrArg Real.exp (by push_cast; ring)
  rw [heven, hodd] at hsplit
  linarith

/-- Exact `s = -1` alternating theta duality identity for `t > 0`:
`∑_{k ∈ ℤ} (-1)^k exp(-π t k^2) = t^{-1/2} ∑_{l ∈ ℤ} exp(-π (l + 1/2)^2 / t)`. -/
theorem tsum_neg_one_pow_exp_neg_mul_int_sq {t : ℝ} (ht : 0 < t) :
    (∑' k : ℤ, (-1 : ℝ) ^ k * Real.exp (-π * t * (k : ℝ) ^ 2)) =
      t ^ (-1 / 2 : ℝ) * ∑' l : ℤ, Real.exp (-π * (l + 1 / 2 : ℝ) ^ 2 / t) := by
  have hsum_t : Summable fun k : ℤ ↦ Real.exp (-π * t * (k : ℝ) ^ 2) :=
    (summable_exp_neg_mul_add_sq 0 ht).congr fun k ↦
      congrArg Real.exp (by simp only [add_zero]; ring)
  have hsum_alt : Summable fun k : ℤ ↦ (-1 : ℝ) ^ k * Real.exp (-π * t * (k : ℝ) ^ 2) := by
    refine hsum_t.of_norm_bounded fun k ↦ ?_
    have hz : |(-1 : ℝ) ^ k| = 1 := by
      have : (-1 : ℝ) ^ k = 1 ∨ (-1 : ℝ) ^ k = -1 := by
        rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
        · left
          rw [zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
        · right
          rw [zpow_add₀ (by norm_num), zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num,
            one_zpow, zpow_one, one_mul]
      rcases this with h | h <;> simp [h]
    rw [norm_mul, Real.norm_eq_abs, hz, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hsplit_alt := tsum_int_split_even_odd hsum_alt
  have hsplit_t := tsum_int_split_even_odd hsum_t
  have h_even_alt : (∑' m : ℤ, (-1 : ℝ) ^ (2 * m) * Real.exp (-π * t * ((2 * m : ℤ) : ℝ) ^ 2)) =
      ∑' m : ℤ, Real.exp (-π * (4 * t) * (m : ℝ) ^ 2) := by
    refine tsum_congr fun m ↦ ?_
    rw [zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul]
    exact congrArg Real.exp (by push_cast; ring)
  have h_odd_alt :
      (∑' m : ℤ, (-1 : ℝ) ^ (2 * m + 1) * Real.exp (-π * t * ((2 * m + 1 : ℤ) : ℝ) ^ 2)) =
        -∑' m : ℤ, Real.exp (-π * t * ((2 * m + 1 : ℤ) : ℝ) ^ 2) := by
    rw [← tsum_neg]
    refine tsum_congr fun m ↦ ?_
    rw [zpow_add₀ (by norm_num), zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num,
      one_zpow, zpow_one, one_mul, neg_one_mul]
  have h_even_t : (∑' m : ℤ, Real.exp (-π * t * ((2 * m : ℤ) : ℝ) ^ 2)) =
      ∑' m : ℤ, Real.exp (-π * (4 * t) * (m : ℝ) ^ 2) :=
    tsum_congr fun m ↦ congrArg Real.exp (by push_cast; ring)
  have hcomb : (∑' k : ℤ, (-1 : ℝ) ^ k * Real.exp (-π * t * (k : ℝ) ^ 2)) =
      2 * (∑' m : ℤ, Real.exp (-π * (4 * t) * (m : ℝ) ^ 2)) -
        ∑' k : ℤ, Real.exp (-π * t * (k : ℝ) ^ 2) := by
    rw [h_even_alt, h_odd_alt] at hsplit_alt
    rw [h_even_t] at hsplit_t
    linarith
  have hp4 := Real.tsum_exp_neg_mul_int_sq (by positivity : 0 < 4 * t)
  have hpt := Real.tsum_exp_neg_mul_int_sq ht
  have h4pow : (1 : ℝ) / (4 * t) ^ (1 / 2 : ℝ) = (1 / 2 : ℝ) * t ^ (-1 / 2 : ℝ) := by
    rw [Real.mul_rpow zero_le_four ht.le,
      show (4 : ℝ) ^ (1 / 2 : ℝ) = 2 by
        rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
      one_div, mul_inv, ← Real.rpow_neg ht.le]
    ring_nf
  have htpow : (1 : ℝ) / t ^ (1 / 2 : ℝ) = t ^ (-1 / 2 : ℝ) := by
    rw [one_div, ← Real.rpow_neg ht.le]
    congr 1
    ring
  have hsum4_eq : (∑' n : ℤ, Real.exp (-π / (4 * t) * (n : ℝ) ^ 2)) =
      ∑' n : ℤ, Real.exp (-π * (t⁻¹ / 4) * (n : ℝ) ^ 2) :=
    tsum_congr fun n ↦ congrArg Real.exp (by ring)
  have hsumt_eq : (∑' n : ℤ, Real.exp (-π / t * (n : ℝ) ^ 2)) =
      ∑' n : ℤ, Real.exp (-π * t⁻¹ * (n : ℝ) ^ 2) :=
    tsum_congr fun n ↦ congrArg Real.exp (by ring)
  have hhalf_eq : (∑' l : ℤ, Real.exp (-π * (l + 1 / 2 : ℝ) ^ 2 / t)) =
      ∑' l : ℤ, Real.exp (-π * (l + 1 / 2 : ℝ) ^ 2 * t⁻¹) :=
    tsum_congr fun l ↦ congrArg Real.exp (by ring)
  rw [hcomb, hp4, hpt, h4pow, htpow, hsum4_eq, hsumt_eq, hhalf_eq,
    tsum_exp_neg_mul_half_add_sq (inv_pos.mpr ht)]
  ring

/-- Inversion change of variables on `(0, ∞)`:
`∫ t in (0, ∞), f t = ∫ u in (0, ∞), u^{-2} * f (u⁻¹)`. -/
theorem integral_Ioi_comp_inv (f : ℝ → ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), f t = ∫ u in Set.Ioi (0 : ℝ), u ^ (-2 : ℝ) * f u⁻¹ := by
  have himg : (fun u : ℝ ↦ u⁻¹) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext t
    simp only [Set.mem_image, Set.mem_Ioi]
    refine ⟨fun ⟨u, hu, h⟩ ↦ h ▸ inv_pos.mpr hu, fun ht ↦ ⟨t⁻¹, inv_pos.mpr ht, inv_inv t⟩⟩
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (measurableSet_Ioi (a := (0 : ℝ)))
    (fun u (hu : 0 < u) ↦ (hasDerivAt_inv hu.ne').hasDerivWithinAt)
    inv_injective.injOn f
  rw [himg] at hsub
  rw [hsub]
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
  rw [smul_eq_mul, abs_neg, abs_inv, abs_of_pos (sq_pos_of_pos hu),
    show (u ^ 2)⁻¹ = u ^ (-2 : ℝ) by
      rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two,
        ← sq]]

private lemma tsum_alt_split_one_based {t : ℝ} (ht : 0 < t) :
    (∑' n : ℕ, (-1 : ℝ) ^ (n + 2) * Real.exp (-π * t * (n + 1 : ℝ) ^ 2)) =
      -(1 / 2 : ℝ) * ((∑' k : ℤ, (-1 : ℝ) ^ k * Real.exp (-π * t * (k : ℝ) ^ 2)) - 1) := by
  have hsum_t : Summable fun k : ℤ ↦ Real.exp (-π * t * (k : ℝ) ^ 2) :=
    (summable_exp_neg_mul_add_sq 0 ht).congr fun k ↦
      congrArg Real.exp (by simp only [add_zero]; ring)
  have hsum_alt : Summable fun k : ℤ ↦ (-1 : ℝ) ^ k * Real.exp (-π * t * (k : ℝ) ^ 2) := by
    refine hsum_t.of_norm_bounded fun k ↦ ?_
    have hz : |(-1 : ℝ) ^ k| = 1 := by
      rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
      · simp [zpow_mul]
      · simp [zpow_add₀, zpow_mul]
    rw [norm_mul, Real.norm_eq_abs, hz, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hsplit := tsum_int_eq_zero_add_two_mul_tsum_pnat (fun k ↦ by
    rw [Int.cast_neg, neg_sq, zpow_neg, inv_eq_one_div,
      show (1 : ℝ) / (-1 : ℝ) ^ k = (-1 : ℝ) ^ k by
        rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
        · simp [zpow_mul]
        · simp [zpow_add₀, zpow_mul]]) hsum_alt
  have hpnat : (∑' n : ℕ+, (-1 : ℝ) ^ ((n : ℕ) : ℤ) * Real.exp (-π * t * ((n : ℕ) : ℝ) ^ 2)) =
      -∑' n : ℕ, (-1 : ℝ) ^ (n + 2) * Real.exp (-π * t * (n + 1 : ℝ) ^ 2) := by
    rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦
      (-1 : ℝ) ^ (n : ℤ) * Real.exp (-π * t * (n : ℝ) ^ 2)), ← tsum_neg]
    refine tsum_congr fun n ↦ ?_
    rw [zpow_natCast, show (-1 : ℝ) ^ (n + 2) = -(-1 : ℝ) ^ (n + 1) by
      rw [pow_succ _ (n + 1)]; ring]
    push_cast
    ring
  simp only [zpow_zero, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, Real.exp_zero, mul_one, Int.cast_natCast, nsmul_eq_mul, Nat.cast_ofNat] at hsplit
  rw [hpnat] at hsplit
  linarith

/-- Exact all-`D` heat-kernel modularity identity for `d ≥ 1`, `s = ±1`, `m > 0`, and `β > 0`:
`F(d, s, m, β) = -(s / (2 β^{d+1})) ∫_0^∞ u^{-(d+2)/2} exp(-(m β)^2 u / (4 π)) spcThetaDiff a u du`,
where `a = 0` for bosons (`s = 1`) and `a = 1 / 2` for fermions (`s = -1`)
(Section IV.C & Property 4). -/
theorem freeEnergyThermal_eq_spcHeatKernel {d : ℕ} (hd : 1 ≤ d) {s m β : ℝ}
    (hs : s = 1 ∨ s = -1) (hm : 0 < m) (hβ : 0 < β) :
    let a : ℝ := if s = 1 then 0 else 1 / 2
    freeEnergyThermal d s m β =
      -(s / (2 * β ^ (d + 1))) * ∫ u in Set.Ioi (0 : ℝ),
        u ^ (-((d : ℝ) + 2) / 2) * Real.exp (-(m * β) ^ 2 * u / (4 * π)) *
          spcThetaDiff a u := by
  intro a
  rw [freeEnergyThermal_eq_heatKernel hd hs hm hβ]
  have hinner : ∀ t ∈ Set.Ioi (0 : ℝ),
      (∑' n : ℕ, s ^ (n + 2) * Real.exp (-π * t * (n + 1 : ℝ) ^ 2)) =
        (s / 2) * t ^ (-1 / 2 : ℝ) * spcThetaDiff a t⁻¹ := by
    intro t (ht : 0 < t)
    have hgauss := integral_exp_neg_pi_sq_mul (inv_pos.mpr ht)
    have ht_pow : (t⁻¹) ^ (-1 / 2 : ℝ) = (t ^ (-1 / 2 : ℝ))⁻¹ := by
      rw [Real.inv_rpow ht.le, inv_eq_one_div, one_div]
    rcases hs with rfl | rfl
    · have ha : a = 0 := by simp [a]
      have hs1 : (∑' n : ℕ, (1 : ℝ) ^ (n + 2) * Real.exp (-π * t * (n + 1 : ℝ) ^ 2)) =
          ∑' n : ℕ, Real.exp (-π * t * (n + 1 : ℝ) ^ 2) := tsum_congr fun _ ↦ by simp
      have hsplit := tsum_exp_neg_mul_int_sq_split ht
      have hpois := Real.tsum_exp_neg_mul_int_sq ht
      have hsum_eq : (∑' l : ℤ, Real.exp (-π / t * (l : ℝ) ^ 2)) =
          ∑' l : ℤ, Real.exp (-π * (l + a : ℝ) ^ 2 * t⁻¹) :=
        tsum_congr fun l ↦ congrArg Real.exp (by rw [ha, add_zero]; ring)
      have hpow : (1 : ℝ) / t ^ (1 / 2 : ℝ) = t ^ (-1 / 2 : ℝ) := by
        rw [one_div, ← Real.rpow_neg ht.le]
        congr 1
        ring
      rw [hs1, show (∑' n : ℕ, Real.exp (-π * t * (n + 1 : ℝ) ^ 2)) =
          (1 / 2 : ℝ) * ((∑' k : ℤ, Real.exp (-π * t * (k : ℝ) ^ 2)) - 1) by linarith,
        hpois, hpow, hsum_eq, spcThetaDiff_apply, hgauss, ht_pow]
      have htne : t ^ (-1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
      field_simp [htne]
    · have ha : a = 1 / 2 := by simp [a]; norm_num
      have hsplit := tsum_alt_split_one_based ht
      have hpois := tsum_neg_one_pow_exp_neg_mul_int_sq ht
      have hsum_eq : (∑' l : ℤ, Real.exp (-π * (l + 1 / 2 : ℝ) ^ 2 / t)) =
          ∑' l : ℤ, Real.exp (-π * (l + a : ℝ) ^ 2 * t⁻¹) :=
        tsum_congr fun l ↦ congrArg Real.exp (by rw [ha]; ring)
      rw [hsplit, hpois, hsum_eq, spcThetaDiff_apply, hgauss, ht_pow]
      have htne : t ^ (-1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
      field_simp [htne]
  have hrewrite :
      (∫ t in Set.Ioi (0 : ℝ),
          t ^ (((d + 1 : ℕ) : ℝ) / 2 - 1) * Real.exp (-(m * β) ^ 2 / (4 * π * t)) *
            ∑' n : ℕ, s ^ (n + 2) * Real.exp (-π * t * (n + 1 : ℝ) ^ 2)) =
        ∫ u in Set.Ioi (0 : ℝ),
          (s / 2) * (u ^ (-((d : ℝ) + 2) / 2) * Real.exp (-(m * β) ^ 2 * u / (4 * π)) *
            spcThetaDiff a u) := by
    rw [integral_Ioi_comp_inv]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    rw [hinner u⁻¹ (inv_pos.mpr hu), inv_inv]
    have hp1 : (u⁻¹) ^ (((d + 1 : ℕ) : ℝ) / 2 - 1) =
        u ^ (-((((d + 1 : ℕ) : ℝ) / 2) - 1)) := by
      rw [Real.inv_rpow hu.le, ← Real.rpow_neg hu.le]
    have hp2 : (u⁻¹) ^ (-1 / 2 : ℝ) = u ^ (1 / 2 : ℝ) := by
      rw [Real.inv_rpow hu.le, ← Real.rpow_neg hu.le]
      congr 1
      ring
    have hp_comb : u ^ (-2 : ℝ) * u ^ (-((((d + 1 : ℕ) : ℝ) / 2) - 1)) * u ^ (1 / 2 : ℝ) =
        u ^ (-((d : ℝ) + 2) / 2) := by
      rw [← Real.rpow_add hu, ← Real.rpow_add hu]
      congr 1
      push_cast
      ring
    have hexp : -(m * β) ^ 2 / (4 * π * u⁻¹) = -(m * β) ^ 2 * u / (4 * π) := by
      field_simp [Real.pi_ne_zero, hu.ne']
    rw [hp1, hp2, hexp, ← hp_comb]
    ring
  rw [hrewrite, integral_const_mul]
  ring

/-! ### Section 2: `D = 2` SpC Cutoff Integrals and Bosonic Modularity -/

/-- `D = 2` spatially compactified bosonic mode sum with Matsubara cutoff `N`
(Section IV.C, eq. `D2Boson`):
`F_sum(N, m, β) = (1 / (2 β)) ∑_{n=-N}^N √(m^2 + (2 π n / β)^2)`. -/
noncomputable def spcSumTwoBoson (N : ℕ) (m β : ℝ) : ℝ :=
  (1 / (2 * β)) * ∑ n ∈ Finset.Icc (-(N : ℤ)) N, √(m ^ 2 + (2 * π * (n : ℝ) / β) ^ 2)

/-- Unapplied definitional equality for `spcSumTwoBoson`. -/
theorem spcSumTwoBoson_def :
    spcSumTwoBoson = fun (N : ℕ) (m β : ℝ) ↦
      (1 / (2 * β)) * ∑ n ∈ Finset.Icc (-(N : ℤ)) N, √(m ^ 2 + (2 * π * (n : ℝ) / β) ^ 2) := by
  ext N m β
  rw [spcSumTwoBoson]

/-- Definitional expansion of `spcSumTwoBoson`. -/
@[simp]
theorem spcSumTwoBoson_apply (N : ℕ) (m β : ℝ) :
    spcSumTwoBoson N m β =
      (1 / (2 * β)) * ∑ n ∈ Finset.Icc (-(N : ℤ)) N, √(m ^ 2 + (2 * π * (n : ℝ) / β) ^ 2) := by
  rw [spcSumTwoBoson]

/-- `D = 2` SpC subtracted continuum integral with cutoff `N` and statistical parameter `s`
(Section IV.C, eqs. `spactified1`, `D2Boson4`):
`F_int(s, N, m, β) = (s / (2 β)) ∫_{-N}^N √(m^2 + (2 π x / β)^2) dx`. -/
noncomputable def spcIntTwo (s N m β : ℝ) : ℝ :=
  (s / (2 * β)) * ∫ x in (-N : ℝ)..N, √(m ^ 2 + (2 * π * x / β) ^ 2)

/-- Unapplied definitional equality for `spcIntTwo`. -/
theorem spcIntTwo_def :
    spcIntTwo = fun s N m β : ℝ ↦
      (s / (2 * β)) * ∫ x in (-N : ℝ)..N, √(m ^ 2 + (2 * π * x / β) ^ 2) := by
  ext s N m β
  rw [spcIntTwo]

/-- Definitional expansion of `spcIntTwo`. -/
@[simp]
theorem spcIntTwo_apply (s N m β : ℝ) :
    spcIntTwo s N m β =
      (s / (2 * β)) * ∫ x in (-N : ℝ)..N, √(m ^ 2 + (2 * π * x / β) ^ 2) := by
  rw [spcIntTwo]

/-- Symmetric decomposition of `spcSumTwoBoson` into the `n = 0` zero mode and `n ≥ 1` pairs
(Section IV.C, eq. `D2Boson2`) for `m > 0` and `β > 0`. -/
theorem spcSumTwoBoson_eq (N : ℕ) {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) :
    spcSumTwoBoson N m β =
      (π / β ^ 2) *
        ((m * β) / (2 * π) +
          2 * ∑ n ∈ Finset.range N, √((n + 1 : ℝ) ^ 2 + (m * β / (2 * π)) ^ 2)) := by
  have hsum_split :
      (∑ n ∈ Finset.Icc (-(N : ℤ)) N, √(m ^ 2 + (2 * π * (n : ℝ) / β) ^ 2)) =
        m + 2 * ∑ k ∈ Finset.range N, √(m ^ 2 + (2 * π * (k + 1 : ℝ) / β) ^ 2) := by
    induction N with
    | zero =>
      simp [Real.sqrt_sq hm.le]
    | succ N ih =>
      have hIcc : Finset.Icc (-(N + 1 : ℤ)) (N + 1 : ℤ) =
          insert (-(N + 1 : ℤ)) (insert (N + 1 : ℤ) (Finset.Icc (-(N : ℤ)) N)) := by
        ext n
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hmem1 : (-(N + 1 : ℤ)) ∉ insert (N + 1 : ℤ) (Finset.Icc (-(N : ℤ)) N) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      have hmem2 : (N + 1 : ℤ) ∉ Finset.Icc (-(N : ℤ)) N := by
        simp only [Finset.mem_Icc]
        omega
      rw [Nat.cast_add, Nat.cast_one, hIcc, Finset.sum_insert hmem1, Finset.sum_insert hmem2,
        ih, Finset.sum_range_succ]
      have hneg : √(m ^ 2 + (2 * π * ((-(N + 1 : ℤ) : ℤ) : ℝ) / β) ^ 2) =
          √(m ^ 2 + (2 * π * (N + 1 : ℝ) / β) ^ 2) := by
        congr 2
        push_cast
        ring
      have hpos : √(m ^ 2 + (2 * π * ((N + 1 : ℤ) : ℝ) / β) ^ 2) =
          √(m ^ 2 + (2 * π * (N + 1 : ℝ) / β) ^ 2) := by
        congr 2
        push_cast
        ring
      rw [hneg, hpos]
      ring
  have hterm : ∀ k ∈ Finset.range N,
      √(m ^ 2 + (2 * π * (k + 1 : ℝ) / β) ^ 2) =
        (2 * π / β) * √((k + 1 : ℝ) ^ 2 + (m * β / (2 * π)) ^ 2) := by
    intro k _
    have hc : 0 < 2 * π / β := by positivity
    rw [← Real.sqrt_sq hc.le, ← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    field_simp [Real.pi_ne_zero, hβ.ne']
    ring
  rw [spcSumTwoBoson_apply, hsum_split, Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  field_simp [Real.pi_ne_zero, hβ.ne']

private lemma add_sqrt_sq_add_pos (x : ℝ) {a : ℝ} (ha : 0 < a) :
    0 < x + √(x ^ 2 + a ^ 2) := by
  rcases le_or_gt 0 x with hx | hx
  · positivity
  · have hlt : (-x) ^ 2 < x ^ 2 + a ^ 2 := by nlinarith
    linarith [Real.lt_sqrt_of_sq_lt hlt]

/-- Exact closed-form evaluation of `spcIntTwo s N m β` for `m > 0` and `β > 0`
(Section IV.C, eq. `D2Boson5`). -/
theorem spcIntTwo_eq (s N : ℝ) {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) :
    let a : ℝ := m * β / (2 * π)
    spcIntTwo s N m β =
      s * (π / β ^ 2) *
        (N * √(N ^ 2 + a ^ 2) + a ^ 2 * Real.log ((N + √(N ^ 2 + a ^ 2)) / a)) := by
  intro a
  have ha : 0 < a := by positivity
  let F : ℝ → ℝ := fun x ↦
    (1 / 2 : ℝ) * (x * √(x ^ 2 + a ^ 2) + a ^ 2 * Real.log ((x + √(x ^ 2 + a ^ 2)) / a))
  have hF : ∀ x ∈ Set.uIcc (-N) N, HasDerivAt F √(x ^ 2 + a ^ 2) x := by
    intro x _
    have hpos : 0 < x ^ 2 + a ^ 2 := by positivity
    have hsq_ne : √(x ^ 2 + a ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hsum_pos : 0 < x + √(x ^ 2 + a ^ 2) := add_sqrt_sq_add_pos x ha
    have hsqrt : HasDerivAt (fun t : ℝ ↦ √(t ^ 2 + a ^ 2)) (x / √(x ^ 2 + a ^ 2)) x := by
      have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 + a ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x).add_const (a ^ 2)
      refine (hd.sqrt hpos.ne').congr_deriv ?_
      ring
    have hlog_arg : HasDerivAt (fun t : ℝ ↦ (t + √(t ^ 2 + a ^ 2)) / a)
        ((1 + x / √(x ^ 2 + a ^ 2)) / a) x :=
      ((hasDerivAt_id' x).fun_add hsqrt).div_const a
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log ((t + √(t ^ 2 + a ^ 2)) / a))
        (1 / √(x ^ 2 + a ^ 2)) x := by
      refine (hlog_arg.log (div_pos hsum_pos ha).ne').congr_deriv ?_
      field_simp [ha.ne', hsq_ne, hsum_pos.ne']
      ring
    have hmul := (hasDerivAt_id' x).fun_mul hsqrt
    refine ((hmul.fun_add (hlog.const_mul (a ^ 2))).const_mul (1 / 2 : ℝ)).congr_deriv ?_
    field_simp [hsq_ne]
    rw [Real.sq_sqrt hpos.le]
    ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ √(x ^ 2 + a ^ 2)) volume (-N) N :=
    (by fun_prop : Continuous fun x : ℝ ↦ √(x ^ 2 + a ^ 2)).intervalIntegrable (-N) N
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint
  have hF_even : F (-N) = -F N := by
    dsimp only [F]
    have hneg_arg : (-N + √((-N) ^ 2 + a ^ 2)) / a = ((N + √(N ^ 2 + a ^ 2)) / a)⁻¹ := by
      have hpos1 : 0 < N + √(N ^ 2 + a ^ 2) := add_sqrt_sq_add_pos N ha
      have hsq : (N + √(N ^ 2 + a ^ 2)) * (-N + √(N ^ 2 + a ^ 2)) = a ^ 2 := by
        have hs : √(N ^ 2 + a ^ 2) ^ 2 = N ^ 2 + a ^ 2 := Real.sq_sqrt (by positivity)
        nlinarith
      rw [neg_sq]
      field_simp [ha.ne', hpos1.ne']
      linarith
    rw [hneg_arg, Real.log_inv, neg_sq]
    ring
  have heq_int : (∫ x in (-N : ℝ)..N, √(m ^ 2 + (2 * π * x / β) ^ 2)) =
      (2 * π / β) * ∫ x in (-N : ℝ)..N, √(x ^ 2 + a ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hc : 0 < 2 * π / β := by positivity
    rw [← Real.sqrt_sq hc.le, ← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    dsimp only [a]
    field_simp [Real.pi_ne_zero, hβ.ne']
    ring
  rw [spcIntTwo_apply, heq_int, hftc, hF_even]
  dsimp only [F]
  field_simp [Real.pi_ne_zero, hβ.ne']
  ring

/-- Uniform `O((m β)^4 / (β^2 N^2))` bound on the `spcIntTwo` large-`N` asymptotic remainder,
valid for all `N ≥ 1`, `m > 0`, and `β > 0`. -/
theorem spcIntTwo_sub_asym_bound {N : ℕ} (hN : 1 ≤ N) {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) :
    |spcIntTwo 1 (N : ℝ) m β -
        (π / β ^ 2) *
          ((N : ℝ) ^ 2 + (m * β) ^ 2 / (4 * π ^ 2) *
            (Real.log (4 * π / (m * β)) + Real.log N + 1 / 2))| ≤
      3 * (m * β) ^ 4 / (128 * π ^ 3 * β ^ 2) * (N : ℝ) ^ (-2 : ℝ) := by
  let a : ℝ := m * β / (2 * π)
  have ha : 0 < a := by positivity
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let S : ℝ := √((N : ℝ) ^ 2 + a ^ 2)
  have hS_ge : (N : ℝ) ≤ S :=
    (Real.sqrt_sq hN_pos.le).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg a]))
  have hS_sq : S ^ 2 = (N : ℝ) ^ 2 + a ^ 2 := Real.sq_sqrt (by positivity)
  have hterm1 : |(N : ℝ) * S - ((N : ℝ) ^ 2 + a ^ 2 / 2)| ≤ a ^ 4 / (8 * (N : ℝ) ^ 2) := by
    have hden_pos : 0 < S + N + a ^ 2 / (2 * N) := by positivity
    have hprod : (S - N - a ^ 2 / (2 * N)) * (S + N + a ^ 2 / (2 * N)) =
        -(a ^ 4 / (4 * (N : ℝ) ^ 2)) := by
      calc (S - N - a ^ 2 / (2 * N)) * (S + N + a ^ 2 / (2 * N))
          = S ^ 2 - (N + a ^ 2 / (2 * N)) ^ 2 := by ring
        _ = -(a ^ 4 / (4 * (N : ℝ) ^ 2)) := by
            rw [hS_sq]
            field_simp [hN_pos.ne']
            ring
    have heq : S - N - a ^ 2 / (2 * N) =
        -(a ^ 4 / (4 * (N : ℝ) ^ 2 * (S + N + a ^ 2 / (2 * N)))) := by
      rw [eq_div_of_mul_eq hden_pos.ne' hprod]
      field_simp [hN_pos.ne', hden_pos.ne']
    have hden_ge : 2 * (N : ℝ) ≤ S + N + a ^ 2 / (2 * N) := by
      linarith [show 0 ≤ a ^ 2 / (2 * (N : ℝ)) by positivity]
    have hdiff_eq : (N : ℝ) * S - ((N : ℝ) ^ 2 + a ^ 2 / 2) =
        N * (S - N - a ^ 2 / (2 * N)) := by
      field_simp [hN_pos.ne']
      ring
    rw [hdiff_eq, abs_mul, abs_of_pos hN_pos, heq, abs_neg, abs_of_nonneg (by positivity)]
    calc (N : ℝ) * (a ^ 4 / (4 * (N : ℝ) ^ 2 * (S + N + a ^ 2 / (2 * N))))
        ≤ (N : ℝ) * (a ^ 4 / (4 * (N : ℝ) ^ 2 * (2 * N))) := by gcongr
      _ = a ^ 4 / (8 * (N : ℝ) ^ 2) := by field_simp [hN_pos.ne']; ring
  have hterm2 : |Real.log ((N + S) / a) - Real.log (2 * N / a)| ≤ a ^ 2 / (4 * (N : ℝ) ^ 2) := by
    have hu0 : 0 ≤ (a / N) ^ 2 := by positivity
    have hratio : (N + S) / a = (2 * N / a) * ((1 + √(1 + (a / N) ^ 2)) / 2) := by
      have hS_eq : S = N * √(1 + (a / N) ^ 2) := by
        refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
        rw [hS_sq, mul_pow, Real.sq_sqrt (by positivity)]
        field_simp [hN_pos.ne']
      rw [hS_eq]
      field_simp [hN_pos.ne', ha.ne']
    have h2_ge : 1 ≤ (1 + √(1 + (a / N) ^ 2)) / 2 := by
      have : 1 ≤ √(1 + (a / N) ^ 2) := by
        nth_rw 1 [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by linarith)
      linarith
    have h2_pos : 0 < (1 + √(1 + (a / N) ^ 2)) / 2 := by positivity
    have hlog_eq : Real.log ((N + S) / a) - Real.log (2 * N / a) =
        Real.log ((1 + √(1 + (a / N) ^ 2)) / 2) := by
      rw [hratio, Real.log_mul (by positivity) h2_pos.ne']
      ring
    have hsqrt_le : √(1 + (a / N) ^ 2) ≤ 1 + (a / N) ^ 2 / 2 := by
      have hnn : 0 ≤ 1 + (a / N) ^ 2 / 2 := by positivity
      rw [← Real.sqrt_sq hnn]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hlog_le : Real.log ((1 + √(1 + (a / N) ^ 2)) / 2) ≤ (a / N) ^ 2 / 4 := by
      linarith [Real.log_le_sub_one_of_pos h2_pos]
    rw [hlog_eq, abs_of_nonneg (Real.log_nonneg h2_ge)]
    exact hlog_le.trans_eq (by ring)
  have hlog_id : Real.log (2 * N / a) = Real.log (4 * π / (m * β)) + Real.log N := by
    have h1 : 2 * (N : ℝ) / a = (4 * π / (m * β)) * N := by
      dsimp only [a]
      field_simp [Real.pi_ne_zero, hm.ne', hβ.ne']
      norm_num
    rw [h1, Real.log_mul (by positivity) hN_pos.ne']
  have hdiff : spcIntTwo 1 (N : ℝ) m β -
      (π / β ^ 2) *
        ((N : ℝ) ^ 2 + (m * β) ^ 2 / (4 * π ^ 2) *
          (Real.log (4 * π / (m * β)) + Real.log N + 1 / 2)) =
      (π / β ^ 2) *
        (((N : ℝ) * S - ((N : ℝ) ^ 2 + a ^ 2 / 2)) +
          a ^ 2 * (Real.log ((N + S) / a) - Real.log (2 * N / a))) := by
    rw [spcIntTwo_eq 1 (N : ℝ) hm hβ, ← hlog_id]
    dsimp only [a, S]
    field_simp [Real.pi_ne_zero, hβ.ne']
    ring
  rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < π / β ^ 2)]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans ?_
  rw [abs_mul, abs_of_nonneg (sq_nonneg a)]
  calc (π / β ^ 2) * (|(N : ℝ) * S - ((N : ℝ) ^ 2 + a ^ 2 / 2)| +
          a ^ 2 * |Real.log ((N + S) / a) - Real.log (2 * N / a)|)
      ≤ (π / β ^ 2) * (a ^ 4 / (8 * (N : ℝ) ^ 2) + a ^ 2 * (a ^ 2 / (4 * (N : ℝ) ^ 2))) := by
        gcongr
    _ = 3 * (m * β) ^ 4 / (128 * π ^ 3 * β ^ 2) * (N : ℝ) ^ (-2 : ℝ) := by
        rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two,
          ← sq]
        dsimp only [a]
        field_simp [Real.pi_ne_zero, hβ.ne', hN_pos.ne']
        ring

/-- Large-`N` asymptotic expansion of `spcIntTwo 1 N m β` with `O(N^{-2})` remainder
(Section IV.C, eq. `D2Boson5`). -/
theorem spcIntTwo_isBigO {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) :
    (fun N : ℕ ↦ spcIntTwo 1 (N : ℝ) m β -
      (π / β ^ 2) * ((N : ℝ) ^ 2 + (m * β) ^ 2 / (4 * π ^ 2) *
        (Real.log (4 * π / (m * β)) + Real.log N + 1 / 2)))
      =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (-2 : ℝ) := by
  refine Asymptotics.IsBigO.of_bound (3 * (m * β) ^ 4 / (128 * π ^ 3 * β ^ 2)) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hN_pos.le _)]
  exact spcIntTwo_sub_asym_bound hN hm hβ

/-- Zeta value `2 ζ(-1) = -1 / 6` for `∑_{n ∈ ℤ} |n|` (Section IV.C, eq. `sums1`). -/
theorem spcTwoBoson_zeta_neg_one : (2 : ℂ) * riemannZeta (-1) = -1 / 6 := by
  have hz := riemannZeta_neg_nat_eq_bernoulli 1
  simp only [Nat.cast_one, pow_one, one_add_one_eq_two] at hz
  rw [hz]
  norm_num [bernoulli]

/-- Explicit UV-divergence cancellation in `D = 2` bosonic SpC modularity (Section IV.C,
eq. `zetareg`): all `N^2`, `N`, and `log N` divergences cancel identically, leaving
`harmonic N - Real.log N` plus the finite `O(N^{-2})` remainder. -/
theorem spcTwoBoson_zetaReg_eq (N : ℕ) {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) :
    let r : ℝ := m * β
    let a : ℝ := r / (2 * π)
    let T : ℕ → ℝ := fun l ↦ √((l + 1 : ℝ) ^ 2 + a ^ 2) - (l + 1 : ℝ) - a ^ 2 / (2 * (l + 1 : ℝ))
    spcSumTwoBoson N m β - spcIntTwo 1 (N : ℝ) m β - (π / β ^ 2) * ((N : ℝ) + 1 / 6) =
      -π / (6 * β ^ 2) + r / (2 * β ^ 2) -
        r ^ 2 / (4 * π * β ^ 2) *
          (Real.log (4 * π / r) + 1 / 2 - (harmonic N - Real.log N)) +
        (2 * π / β ^ 2) * ∑ l ∈ Finset.range N, T l -
        (spcIntTwo 1 (N : ℝ) m β -
          (π / β ^ 2) *
            ((N : ℝ) ^ 2 + r ^ 2 / (4 * π ^ 2) *
              (Real.log (4 * π / r) + Real.log N + 1 / 2))) := by
  intro r a T
  have hsum_lin : ∑ l ∈ Finset.range N, (l + 1 : ℝ) = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  have hsum_harm : ∑ l ∈ Finset.range N, (1 : ℝ) / (l + 1 : ℝ) = harmonic N := by
    clear hsum_lin
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, harmonic_succ]
      push_cast
      simp [one_div]
  have hT_split : (∑ l ∈ Finset.range N, T l) =
      (∑ l ∈ Finset.range N, √((l + 1 : ℝ) ^ 2 + a ^ 2)) -
        (N : ℝ) * ((N : ℝ) + 1) / 2 - (a ^ 2 / 2) * harmonic N := by
    have hrewrite : (∑ l ∈ Finset.range N, T l) =
        ∑ l ∈ Finset.range N, (√((l + 1 : ℝ) ^ 2 + a ^ 2) - (l + 1 : ℝ) -
          (a ^ 2 / 2) * ((1 : ℝ) / (l + 1 : ℝ))) :=
      Finset.sum_congr rfl fun l _ ↦ by
        dsimp only [T]
        simp only [div_eq_mul_inv, mul_inv]
        ring
    rw [hrewrite, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum_lin,
      ← Finset.mul_sum, hsum_harm]
  rw [spcSumTwoBoson_eq N hm hβ, hT_split]
  dsimp only [r, a]
  field_simp [Real.pi_ne_zero, hβ.ne']
  ring

/-- Exact `D = 2` bosonic SpC modularity (Section IV.C, eqs. `D2Boson`–`zetareg`):
the regularized SpC difference converges as `N → ∞` to `freeEnergyThermal 1 1 m β`. -/
theorem tendsto_spcTwoBoson_sub_int {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) :
    Tendsto (fun N : ℕ ↦
        spcSumTwoBoson N m β - spcIntTwo 1 (N : ℝ) m β - (π / β ^ 2) * ((N : ℝ) + 1 / 6))
      atTop (𝓝 (freeEnergyThermal 1 1 m β)) := by
  let r : ℝ := m * β
  let a : ℝ := r / (2 * π)
  let T : ℕ → ℝ := fun l ↦ √((l + 1 : ℝ) ^ 2 + a ^ 2) - (l + 1 : ℝ) - a ^ 2 / (2 * (l + 1 : ℝ))
  have hr : 0 < r := mul_pos hm hβ
  have hF_eq : freeEnergyThermal 1 1 m β =
      -π / (6 * β ^ 2) + r / (2 * β ^ 2) -
        r ^ 2 / (4 * π * β ^ 2) *
          (Real.log (4 * π / r) + 1 / 2 - Real.eulerMascheroniConstant) +
        (2 * π / β ^ 2) * ∑' l : ℕ, T l := by
    rw [freeEnergyThermal_eq_radial le_rfl 1 m hβ,
      freeEnergyThermalRadial_eq_cBessel le_rfl (Or.inl rfl) hm hβ,
      freeEnergyOfScaling_apply, show ((1 + 1 : ℕ) : ℝ) = 2 by norm_num, chiReal_two,
      cBessel_two_boson_eq hr]
    dsimp only [r, a, T]
    field_simp [Real.pi_ne_zero, hβ.ne']
    ring
  have h1 : Tendsto (fun N : ℕ ↦
      -π / (6 * β ^ 2) + r / (2 * β ^ 2) -
        r ^ 2 / (4 * π * β ^ 2) *
          (Real.log (4 * π / r) + 1 / 2 - (harmonic N - Real.log N)))
      atTop
      (𝓝 (-π / (6 * β ^ 2) + r / (2 * β ^ 2) -
        r ^ 2 / (4 * π * β ^ 2) *
          (Real.log (4 * π / r) + 1 / 2 - Real.eulerMascheroniConstant))) := by
    have hharm := Real.tendsto_harmonic_sub_log
    exact ((tendsto_const_nhds.sub
      (((tendsto_const_nhds.sub hharm).const_mul _)))).congr fun N ↦ by rfl
  have h2 : Tendsto (fun N : ℕ ↦ (2 * π / β ^ 2) * ∑ l ∈ Finset.range N, T l)
      atTop (𝓝 ((2 * π / β ^ 2) * ∑' l : ℕ, T l)) :=
    ((summable_termT_shifted (a := 1) (by norm_num) r).hasSum.tendsto_sum_nat).const_mul _
  have h3 : Tendsto (fun N : ℕ ↦
      spcIntTwo 1 (N : ℝ) m β -
        (π / β ^ 2) *
          ((N : ℝ) ^ 2 + r ^ 2 / (4 * π ^ 2) *
            (Real.log (4 * π / r) + Real.log N + 1 / 2)))
      atTop (𝓝 0) :=
    (spcIntTwo_isBigO hm hβ).trans_tendsto
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop)
  have hall := ((h1.add h2).sub h3).congr (fun N ↦ (spcTwoBoson_zetaReg_eq N hm hβ).symm)
  rw [sub_zero, ← hF_eq] at hall
  exact hall

end Papers.arxiv_2404_02350
