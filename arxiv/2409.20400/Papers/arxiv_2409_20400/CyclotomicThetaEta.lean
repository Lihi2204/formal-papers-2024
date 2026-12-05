module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, George E. Andrews,
   Roberto Tauraso, "Further study on MacMahon-type sums of divisors", arXiv:2409.20400v1,
   https://arxiv.org/abs/2409.20400, DOI: https://doi.org/10.1007/s40993-024-00611-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ModularForms.WeierstrassZeta
public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import Papers.arxiv_2409_20400.Defs

import PaperLib.NumberTheory.ModularForms.JacobiTheta.TripleProductExt
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic

/-!
# Half-Index Jacobi Theta and Cyclotomic Dedekind $\eta$-Quotients

Formalization of the half-index Jacobi theta series $\vartheta_{1/2}$, its Jacobi triple product
and iterated heat equation, the cyclotomic infinite-product denominator, its explicit Dedekind
$\eta$-quotient formulas for $a \in \{1, -1, 0\}$, and the MacMahon generating-quotient identity in
Section 8 (`lines 643–689`) of `main.tex` (`arXiv:2409.20400v1`),
proved under standard Lean axioms.

## Main declarations

- `varthetaHalf`, `hasSum_varthetaHalf`, `differentiable_varthetaHalf`,
  `mdifferentiable_varthetaHalf_left`, `varthetaHalf_add_int_mul_tau_add_int`,
  `varthetaHalf_eq_tprod`: the index-$1/2$ Jacobi theta series
  $\vartheta_{1/2}(\tau, z) = \vartheta(\tau, z - 1/2)$, its bilateral series, holomorphy,
  $\mathbb{Z}^2$ elliptic law, and Jacobi triple product expansion.
- `normalizedZDeriv`, `hasSum_iterate_normalizedZDeriv_varthetaHalf`,
  `iterate_normalizedZDeriv_varthetaHalf_succ_succ`: the normalized $z$-derivative
  $\delta_z = (2\pi i)^{-1} d/dz$ and the iterated heat equation
  $\delta_z^{r + 2} \vartheta_{1/2} = 2 D_\tau \delta_z^r \vartheta_{1/2}$.
- `cyclotomicEtaDenom`, `cyclotomicEtaDenom_one`, `cyclotomicEtaDenom_neg_one`,
  `cyclotomicEtaDenom_zero`: the cyclotomic denominator infinite product and its explicit
  identifications with $\eta(3\tau)$, $\eta(\tau)^2 \eta(6\tau) / (\eta(2\tau)\eta(3\tau))$, and
  $\eta(\tau)\eta(4\tau) / \eta(2\tau)$.
- `cyclotomicBasePoint`, `cyclotomicCoord`, `cos_mul_tsum_macMahonUpper_eq_varthetaHalf_div`,
  `varthetaHalf_basePoint`, `varthetaHalf_basePoint_ne_zero`: local trigonometric coordinates at
  $z_a \in \{1/6, 1/3, 1/4\}$ and the MacMahon generating-quotient identity.

## Source correspondence & errata

- `main.tex`, Section 8 (`lines 648–689`): half-index Jacobi theta,
  generating quotient, and Dedekind $\eta$-quotient specializations (half-binomial Taylor
  convolutions continue in `CyclotomicTaylor.lean`). Zero errata in `lines 648–689`.
-/

public noncomputable section

open UpperHalfPlane hiding I
open Real Complex Filter Function Derivative
open scoped Manifold ModularForm Topology

namespace Papers.arxiv_2409_20400

open ModularForm

/-! ### 1. Half-Index Jacobi Theta $\vartheta_{1/2}$, Triple Product, and Heat Equation -/

section VarthetaHalf

/-- The half-index Jacobi theta series $\vartheta_{1/2}(\tau, z) = \vartheta(\tau, z - 1/2)$. -/
def varthetaHalf (τ : ℍ) (z : ℂ) : ℂ := τ.jacobiOddTheta (z - 1 / 2)

theorem varthetaHalf_def (τ : ℍ) (z : ℂ) : varthetaHalf τ z = τ.jacobiOddTheta (z - 1 / 2) := (rfl)

/-- Half-integer bilateral series representation of `varthetaHalf`. -/
theorem hasSum_varthetaHalf (τ : ℍ) (z : ℂ) :
    HasSum (fun m : ℤ ↦
        cexp (π * I * ((m : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) + 2 * π * I * ((m : ℂ) + 1 / 2) * z))
      (varthetaHalf τ z) := by
  rw [varthetaHalf_def]
  exact (UpperHalfPlane.hasSum_jacobiOddTheta τ (z - 1 / 2)).congr_fun fun _ ↦ by
    rw [sub_add_cancel]

/-- For fixed $\tau \in \mathbb{H}$, `varthetaHalf τ` is entire on $\mathbb{C}$. -/
theorem differentiable_varthetaHalf (τ : ℍ) : Differentiable ℂ (varthetaHalf τ) :=
  fun z ↦ (UpperHalfPlane.differentiable_jacobiOddTheta τ (z - 1 / 2)).comp z
    (differentiableAt_id.sub_const (1 / 2))

theorem analyticAt_varthetaHalf (τ : ℍ) (z : ℂ) : AnalyticAt ℂ (varthetaHalf τ) z :=
  (differentiable_varthetaHalf τ).analyticAt z

@[simp]
theorem varthetaHalf_neg (τ : ℍ) (z : ℂ) : varthetaHalf τ (-z) = varthetaHalf τ z := by
  rw [varthetaHalf_def, varthetaHalf_def, show -z - (1 / 2 : ℂ) = -(z - 1 / 2 + 1) by ring,
    UpperHalfPlane.jacobiOddTheta_neg, UpperHalfPlane.jacobiOddTheta_add_one, neg_neg]

/-- Index-$1/2$ elliptic transformation law of `varthetaHalf` under $\mathbb{Z}\tau + \mathbb{Z}$
shifts. -/
theorem varthetaHalf_add_int_mul_tau_add_int (τ : ℍ) (z : ℂ) (a b : ℤ) :
    varthetaHalf τ (z + (a : ℂ) * (τ : ℂ) + (b : ℂ)) =
      (-1 : ℂ) ^ b * cexp (-π * I * (a : ℂ) ^ 2 * (τ : ℂ) - 2 * π * I * (a : ℂ) * z) *
        varthetaHalf τ z := by
  rw [varthetaHalf_def, varthetaHalf_def,
    show z + (a : ℂ) * (τ : ℂ) + (b : ℂ) - 1 / 2 = (z - 1 / 2) + (a : ℂ) * (τ : ℂ) + (b : ℂ) by
      ring,
    UpperHalfPlane.jacobiOddTheta_add_int_mul_tau_add_int]
  have hexp : cexp (-π * I * (a : ℂ) ^ 2 * (τ : ℂ) - 2 * π * I * (a : ℂ) * (z - 1 / 2)) =
      (-1 : ℂ) ^ a * cexp (-π * I * (a : ℂ) ^ 2 * (τ : ℂ) - 2 * π * I * (a : ℂ) * z) := by
    rw [show -π * I * (a : ℂ) ^ 2 * (τ : ℂ) - 2 * π * I * (a : ℂ) * (z - 1 / 2) =
      (a : ℂ) * (π * I) + (-π * I * (a : ℂ) ^ 2 * (τ : ℂ) - 2 * π * I * (a : ℂ) * z) by ring,
      Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  have hsign : (-1 : ℂ) ^ (a + b) * (-1 : ℂ) ^ a = (-1 : ℂ) ^ b := by
    rw [zpow_add₀ (by norm_num), mul_right_comm, ← zpow_add₀ (by norm_num),
      show a + a = 2 * a by ring, zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow,
      one_mul]
  rw [hexp, ← mul_assoc, hsign]

private lemma multipliable_one_add_mul_pow {q : ℂ} (hq : ‖q‖ < 1) (u : ℂ) :
    Multipliable fun n : ℕ ↦ 1 + u * q ^ (n + 1) := by
  refine multipliable_one_add_of_summable ?_
  simp_rw [norm_mul, norm_pow]
  exact ((summable_nat_add_iff 1).mpr
    (summable_geometric_of_lt_one (norm_nonneg q) hq)).mul_left ‖u‖

/-- Jacobi triple product expansion of `varthetaHalf`. -/
theorem varthetaHalf_eq_tprod (τ : ℍ) (z : ℂ) :
    varthetaHalf τ z =
      cexp (2 * π * I * (τ : ℂ) / 8) * (2 * Complex.cos (π * z)) *
        ∏' n : ℕ, (1 - Function.Periodic.qParam 1 τ ^ (n + 1)) *
          (1 + cexp (2 * π * I * z) * Function.Periodic.qParam 1 τ ^ (n + 1)) *
          (1 + cexp (-2 * π * I * z) * Function.Periodic.qParam 1 τ ^ (n + 1)) := by
  set q : ℂ := Function.Periodic.qParam 1 τ
  have hq : ‖q‖ < 1 := Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
  have hq_eq : q = cexp (2 * π * I * (τ : ℂ)) := by simp [q, Function.Periodic.qParam]
  set ζ : ℂ := cexp (2 * π * I * z)
  have hζ_ne : ζ ≠ 0 := Complex.exp_ne_zero _
  have hζ_inv : ζ⁻¹ = cexp (-2 * π * I * z) := by rw [← Complex.exp_neg]; congr 1; ring
  have htri := (Complex.hasSum_triangular_jacobi_triple_product hq hζ_ne).mul_left
    (cexp (2 * π * I * (τ : ℂ) / 8) * cexp (π * I * z))
  have hterm : (fun m : ℤ ↦ cexp (2 * π * I * (τ : ℂ) / 8) * cexp (π * I * z) *
        (q ^ ((m * (m + 1)).toNat / 2) * ζ ^ m)) =
      fun m : ℤ ↦
        cexp (π * I * ((m : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) + 2 * π * I * ((m : ℂ) + 1 / 2) * z) := by
    ext m
    set tm : ℕ := (m * (m + 1)).toNat / 2
    have htm : (2 : ℂ) * (tm : ℂ) = (m : ℂ) * ((m : ℂ) + 1) := by
      exact_mod_cast (Int.mul_add_one_nonneg_and_dvd m).2.2
    rw [hq_eq, ← Complex.exp_nat_mul, ← Complex.exp_int_mul, ← mul_assoc, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1; linear_combination π * I * (τ : ℂ) * htm
  rw [hterm] at htri
  have hcos : cexp (π * I * z) * (1 + ζ⁻¹) = 2 * Complex.cos (π * z) := by
    rw [hζ_inv, mul_add, mul_one, ← Complex.exp_add,
      show π * I * z + -2 * π * I * z = -(π * z * I) by ring,
      show π * I * z = π * z * I by ring, Complex.cos]; ring
  have hm1 := ModularForm.multipliable_one_sub_pow hq
  have hm2 := multipliable_one_add_mul_pow hq ζ
  have hm3 := multipliable_one_add_mul_pow hq ζ⁻¹
  have hprod : (∏' n : ℕ, (1 - q ^ (n + 1))) * (∏' n : ℕ, (1 + q ^ (n + 1) * ζ⁻¹)) *
        (∏' n : ℕ, (1 + q ^ (n + 1) * ζ)) =
      ∏' n : ℕ, (1 - q ^ (n + 1)) * (1 + ζ * q ^ (n + 1)) * (1 + ζ⁻¹ * q ^ (n + 1)) := by
    rw [show (∏' n : ℕ, (1 + q ^ (n + 1) * ζ⁻¹)) = ∏' n : ℕ, (1 + ζ⁻¹ * q ^ (n + 1)) from
        tprod_congr fun _ ↦ by ring,
      show (∏' n : ℕ, (1 + q ^ (n + 1) * ζ)) = ∏' n : ℕ, (1 + ζ * q ^ (n + 1)) from
        tprod_congr fun _ ↦ by ring,
      mul_right_comm (∏' n : ℕ, (1 - q ^ (n + 1))), ← hm1.tprod_mul hm2,
      ← (hm1.mul hm2).tprod_mul hm3]
  rw [(hasSum_varthetaHalf τ z).unique htri]
  calc cexp (2 * π * I * (τ : ℂ) / 8) * cexp (π * I * z) *
        ((1 + ζ⁻¹) * (∏' n : ℕ, (1 - q ^ (n + 1))) *
          (∏' n : ℕ, (1 + q ^ (n + 1) * ζ⁻¹)) * (∏' n : ℕ, (1 + q ^ (n + 1) * ζ)))
      = cexp (2 * π * I * (τ : ℂ) / 8) * (cexp (π * I * z) * (1 + ζ⁻¹)) *
          ((∏' n : ℕ, (1 - q ^ (n + 1))) * (∏' n : ℕ, (1 + q ^ (n + 1) * ζ⁻¹)) *
            (∏' n : ℕ, (1 + q ^ (n + 1) * ζ))) := by ring
    _ = _ := by rw [hcos, hprod, hζ_inv]

/-- The normalized elliptic derivative operator $\delta_z g(z) = (2\pi i)^{-1} g'(z)$. -/
def normalizedZDeriv (g : ℂ → ℂ) (z : ℂ) : ℂ := (2 * π * I)⁻¹ * deriv g z

theorem normalizedZDeriv_def (g : ℂ → ℂ) :
    normalizedZDeriv g = fun z ↦ (2 * π * I)⁻¹ * deriv g z := (rfl)

@[simp, grind =]
theorem normalizedZDeriv_apply (g : ℂ → ℂ) (z : ℂ) :
    normalizedZDeriv g z = (2 * π * I)⁻¹ * deriv g z := (rfl)

/-- Relation $g^{(r)}(z) = (2\pi i)^r (\delta_z^r g)(z)$ between `iteratedDeriv` and
`normalizedZDeriv`. -/
theorem iteratedDeriv_eq_pow_mul_iterate_normalizedZDeriv (g : ℂ → ℂ) (r : ℕ) (z : ℂ) :
    iteratedDeriv r g z = (2 * π * I) ^ r * (normalizedZDeriv^[r] g) z := by
  have h2piI : (2 * (π : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  suffices h : ∀ k : ℕ, normalizedZDeriv^[k] g =
      fun w ↦ ((2 * π * I)⁻¹) ^ k * iteratedDeriv k g w by
    rw [h r, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ h2piI, one_pow, one_mul]
  intro k; induction k with
  | zero => ext w; simp
  | succ k ih =>
    ext w; rw [Function.iterate_succ_apply', ih, normalizedZDeriv_apply, deriv_const_mul_field,
      ← iteratedDeriv_succ, pow_succ]; ring

private def varthetaHalfTerm (r : ℕ) (m : ℤ) (w u : ℂ) : ℂ :=
  ((m : ℂ) + 1 / 2) ^ r *
    cexp (π * I * ((m : ℂ) + 1 / 2) ^ 2 * w + 2 * π * I * ((m : ℂ) + 1 / 2) * u)

private lemma summable_varthetaHalf_majorant (r : ℕ) {ε : ℝ} (hε : 0 < ε) (S : ℝ) :
    ∃ B : ℤ → ℝ, Summable B ∧
      ∀ (m : ℤ) (w u : ℂ), ε < w.im → |u.im| < S → ‖varthetaHalfTerm r m w u‖ ≤ B m := by
  set c : ℝ := π * (ε / 4)
  have hc : 0 < c := by positivity
  set C₁ : ℝ := (2 / c) ^ r * (r.factorial : ℝ)
  set C₂ : ℝ := 2 * π * S ^ 2 / ε
  let B : ℤ → ℝ := fun m ↦ C₁ * Real.exp C₂ * Real.exp (-c * ((m : ℝ) + 1 / 2) ^ 2)
  have hB_sum : Summable B := by
    have hr0 : 0 ≤ Real.exp (-c) := (Real.exp_pos _).le
    have hr1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc)
    have hgeom : Summable fun m : ℤ ↦
        C₁ * Real.exp C₂ * Real.exp c * (Real.exp (-c)) ^ m.natAbs :=
      summable_int_iff_summable_nat_and_neg.mpr
        ⟨by simpa using (summable_geometric_of_lt_one hr0 hr1).mul_left _,
          by simpa using (summable_geometric_of_lt_one hr0 hr1).mul_left _⟩
    refine Summable.of_nonneg_of_le (fun _ ↦ by dsimp [B]; positivity) (fun m ↦ ?_) hgeom
    have hm_sq : ((m.natAbs : ℝ) - 1) ≤ ((m : ℝ) + 1 / 2) ^ 2 := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      rcases le_or_gt 0 (m : ℝ) with hm | hm
      · rw [abs_of_nonneg hm]; nlinarith
      · rw [abs_of_neg hm]; nlinarith [sq_nonneg ((m : ℝ) + 1)]
    dsimp only [B]; rw [mul_assoc (C₁ * Real.exp C₂), ← Real.exp_nat_mul, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
  refine ⟨B, hB_sum, fun m w u hw hu ↦ ?_⟩
  set um : ℝ := (m : ℝ) + 1 / 2
  have hum_cast : ((m : ℂ) + 1 / 2) = (um : ℂ) := by dsimp [um]; push_cast; ring
  have hum_half : 1 / 2 ≤ |um| := by
    have hodd : (1 : ℝ) ≤ |(2 * m + 1 : ℤ)| := by
      exact_mod_cast Int.one_le_abs (by omega : 2 * m + 1 ≠ 0)
    rw [Int.cast_abs, show ((2 * m + 1 : ℤ) : ℝ) = 2 * um by dsimp [um]; push_cast; ring,
      abs_mul, abs_of_pos two_pos] at hodd
    linarith
  have hum_sq2 : |um| ≤ 2 * um ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hum_half (abs_nonneg um), sq_abs um]
  have hpow_bound : |um| ^ r ≤ C₁ * Real.exp (c * um ^ 2) := by
    have hc_nn : 0 ≤ c * um ^ 2 := by positivity
    have hfac : (c * um ^ 2) ^ r ≤ Real.exp (c * um ^ 2) * (r.factorial : ℝ) :=
      (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos r))).mp
        (Real.pow_div_factorial_le_exp (x := c * um ^ 2) hc_nn r)
    calc |um| ^ r ≤ (2 * um ^ 2) ^ r := pow_le_pow_left₀ (abs_nonneg um) hum_sq2 r
      _ = (2 / c) ^ r * (c * um ^ 2) ^ r := by rw [← mul_pow]; congr 1; field_simp [hc.ne']
      _ ≤ (2 / c) ^ r * (Real.exp (c * um ^ 2) * (r.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hfac (by positivity)
      _ = C₁ * Real.exp (c * um ^ 2) := by dsimp [C₁]; ring
  have hexp_bound : ‖cexp (π * I * (um : ℂ) ^ 2 * w + 2 * π * I * (um : ℂ) * u)‖ ≤
      Real.exp (-2 * c * um ^ 2 + C₂) := by
    have hre : (π * I * (um : ℂ) ^ 2 * w + 2 * π * I * (um : ℂ) * u).re =
        -π * w.im * um ^ 2 - 2 * π * um * u.im := by
      rw [show π * I * (um : ℂ) ^ 2 * w = ((π * um ^ 2 : ℝ) : ℂ) * w * I by push_cast; ring,
        show 2 * π * I * (um : ℂ) * u = ((2 * π * um : ℝ) : ℂ) * u * I by push_cast; ring,
        Complex.add_re, Complex.mul_I_re, Complex.mul_I_re, Complex.im_ofReal_mul,
        Complex.im_ofReal_mul]; ring
    rw [Complex.norm_exp, Real.exp_le_exp, hre]
    have hlin : -2 * π * um * u.im ≤ 2 * π * S * |um| := by
      have habs : -(um * u.im) ≤ |um| * |u.im| := abs_mul um u.im ▸ neg_le_abs _
      nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left hu.le (abs_nonneg um)]
    have hamgm : 2 * π * S * |um| ≤ π * (ε / 2) * um ^ 2 + C₂ := by
      dsimp [C₂]; rw [← sub_nonneg]
      convert (show 0 ≤ π / (2 * ε) * (ε * |um| - 2 * S) ^ 2 by positivity) using 1
      rw [← sq_abs um]; field_simp [hε.ne']; ring
    have hquad := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hw.le Real.pi_pos.le) (sq_nonneg um)
    have hc_eq : -π * ε * um ^ 2 + π * (ε / 2) * um ^ 2 = -2 * c * um ^ 2 := by dsimp [c]; ring
    linarith
  dsimp only [varthetaHalfTerm, B]
  rw [hum_cast, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  calc |um| ^ r * ‖cexp (π * I * (um : ℂ) ^ 2 * w + 2 * π * I * (um : ℂ) * u)‖
      ≤ (C₁ * Real.exp (c * um ^ 2)) * Real.exp (-2 * c * um ^ 2 + C₂) :=
        mul_le_mul hpow_bound hexp_bound (norm_nonneg _) (by positivity)
    _ = C₁ * Real.exp C₂ * Real.exp (-c * um ^ 2) := by
        rw [mul_assoc, ← Real.exp_add,
          show c * um ^ 2 + (-2 * c * um ^ 2 + C₂) = C₂ + (-c * um ^ 2) by ring, Real.exp_add]; ring

/-- Termwise bilateral series expansion of $\delta_z^r \vartheta_{1/2}(\tau, z)$. -/
theorem hasSum_iterate_normalizedZDeriv_varthetaHalf (r : ℕ) (τ : ℍ) (z : ℂ) :
    HasSum (fun m : ℤ ↦
        ((m : ℂ) + 1 / 2) ^ r *
          cexp (π * I * ((m : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) + 2 * π * I * ((m : ℂ) + 1 / 2) * z))
      ((normalizedZDeriv^[r] (varthetaHalf τ)) z) := by
  change HasSum (fun m : ℤ ↦ varthetaHalfTerm r m (τ : ℂ) z)
    ((normalizedZDeriv^[r] (varthetaHalf τ)) z)
  induction r generalizing z with
  | zero => simpa [varthetaHalfTerm] using hasSum_varthetaHalf τ z
  | succ r ih =>
    have h2piI : (2 * (π : ℂ) * I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    let U : Set ℂ := {u : ℂ | |u.im| < |z.im| + 1}
    have hUo : IsOpen U :=
      isOpen_lt (_root_.continuous_abs.comp Complex.continuous_im) continuous_const
    obtain ⟨B, hB_sum, hB_le⟩ := summable_varthetaHalf_majorant r (half_pos τ.im_pos) (|z.im| + 1)
    have hdiff_m (m : ℤ) : DifferentiableOn ℂ (fun u ↦ varthetaHalfTerm r m (τ : ℂ) u) U := by
      dsimp [varthetaHalfTerm]
      exact ((((differentiable_id.const_mul _).const_add _).cexp).const_mul _).differentiableOn
    have hderiv_m (m : ℤ) : HasDerivAt (fun x ↦ varthetaHalfTerm r m (τ : ℂ) x)
        ((2 * π * I) * varthetaHalfTerm (r + 1) m (τ : ℂ) z) z := by
      dsimp [varthetaHalfTerm]
      have hlin : HasDerivAt
          (fun x ↦ π * I * ((m : ℂ) + 1 / 2) ^ 2 * (τ : ℂ) + 2 * π * I * ((m : ℂ) + 1 / 2) * x)
          (2 * π * I * ((m : ℂ) + 1 / 2)) z := by
        simpa using ((hasDerivAt_id z).const_mul (2 * π * I * ((m : ℂ) + 1 / 2))).const_add
          (π * I * ((m : ℂ) + 1 / 2) ^ 2 * (τ : ℂ))
      convert hlin.cexp.const_mul (((m : ℂ) + 1 / 2) ^ r) using 1
      rw [pow_succ]; ring
    have hd_hasSum := hasSum_deriv_of_summable_norm hB_sum hdiff_m hUo
      (fun m u hu ↦ hB_le m (τ : ℂ) u (half_lt_self τ.im_pos) hu) (by dsimp [U]; linarith)
    rw [show (fun u : ℂ ↦ ∑' m : ℤ, varthetaHalfTerm r m (τ : ℂ) u) =
      normalizedZDeriv^[r] (varthetaHalf τ) from funext fun u ↦ (ih u).tsum_eq] at hd_hasSum
    rw [Function.iterate_succ_apply', normalizedZDeriv_apply]
    exact (hd_hasSum.mul_left (2 * π * I)⁻¹).congr_fun fun m ↦ by
      rw [(hderiv_m m).deriv, ← mul_assoc, inv_mul_cancel₀ h2piI, one_mul]

/-- Entireness of $\delta_z^r \vartheta_{1/2}(\tau, \cdot)$ on $\mathbb{C}$. -/
theorem differentiable_iterate_normalizedZDeriv_varthetaHalf (r : ℕ) (τ : ℍ) :
    Differentiable ℂ (normalizedZDeriv^[r] (varthetaHalf τ)) := by
  induction r with
  | zero => exact differentiable_varthetaHalf τ
  | succ r ih =>
    rw [Function.iterate_succ_apply', normalizedZDeriv_def]
    exact ih.deriv.const_mul (2 * π * I)⁻¹

private lemma tau_deriv_iterate_normalizedZDeriv_varthetaHalf_aux (r : ℕ) (z : ℂ) (τ : ℍ) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        (fun τ' : ℍ ↦ (normalizedZDeriv^[r] (varthetaHalf τ')) z) τ ∧
      HasSum (fun m : ℤ ↦ (1 / 2 : ℂ) * varthetaHalfTerm (r + 2) m (τ : ℂ) z)
        (D (fun τ' : ℍ ↦ (normalizedZDeriv^[r] (varthetaHalf τ')) z) τ) := by
  have h2piI : (2 * (π : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  let V : Set ℂ := {w : ℂ | τ.im / 2 < w.im}
  have hVo : IsOpen V := isOpen_lt continuous_const Complex.continuous_im
  have hτV : (τ : ℂ) ∈ V := half_lt_self τ.im_pos
  obtain ⟨B, hB_sum, hB_le⟩ := summable_varthetaHalf_majorant r (half_pos τ.im_pos) (|z.im| + 1)
  have hdiff_m (m : ℤ) : DifferentiableOn ℂ (fun w ↦ varthetaHalfTerm r m w z) V := by
    dsimp [varthetaHalfTerm]
    exact ((((differentiable_id.const_mul _).add_const _).cexp).const_mul _).differentiableOn
  have hderiv_m (m : ℤ) : HasDerivAt (fun w ↦ varthetaHalfTerm r m w z)
      ((π * I) * varthetaHalfTerm (r + 2) m (τ : ℂ) z) (τ : ℂ) := by
    dsimp [varthetaHalfTerm]
    have hlin : HasDerivAt
        (fun w ↦ π * I * ((m : ℂ) + 1 / 2) ^ 2 * w + 2 * π * I * ((m : ℂ) + 1 / 2) * z)
        (π * I * ((m : ℂ) + 1 / 2) ^ 2) (τ : ℂ) := by
      simpa using ((hasDerivAt_id (τ : ℂ)).const_mul (π * I * ((m : ℂ) + 1 / 2) ^ 2)).add_const
        (2 * π * I * ((m : ℂ) + 1 / 2) * z)
    convert hlin.cexp.const_mul (((m : ℂ) + 1 / 2) ^ r) using 1
    rw [pow_add]; ring
  have hev : ((fun τ' : ℍ ↦ (normalizedZDeriv^[r] (varthetaHalf τ')) z) ∘ ofComplex) =ᶠ[𝓝 (τ : ℂ)]
      fun w : ℂ ↦ ∑' m : ℤ, varthetaHalfTerm r m w z := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw]
    exact (hasSum_iterate_normalizedZDeriv_varthetaHalf r ⟨w, hw⟩ z).tsum_eq.symm
  have hd_on := differentiableOn_tsum_of_summable_norm hB_sum hdiff_m hVo
    (fun m w hw ↦ hB_le m w z hw (by linarith))
  refine ⟨mdifferentiableAt_iff.mpr
    ((hd_on.differentiableAt (hVo.mem_nhds hτV)).congr_of_eventuallyEq hev), ?_⟩
  have hd_hasSum := hasSum_deriv_of_summable_norm hB_sum hdiff_m hVo
    (fun m w hw ↦ hB_le m w z hw (by linarith)) hτV
  rw [Derivative.normalizedDerivOfComplex, hev.deriv_eq]
  exact (hd_hasSum.mul_left (2 * π * I)⁻¹).congr_fun fun m ↦ by
    rw [(hderiv_m m).deriv, ← mul_assoc]; congr 1; field_simp [h2piI]

/-- Holomorphy on $\mathbb{H}$ of $\tau \mapsto (\delta_z^r \vartheta_{1/2}(\tau, \cdot))(z)$. -/
theorem mdifferentiable_iterate_normalizedZDeriv_varthetaHalf_left (r : ℕ) (z : ℂ) :
    MDiff (fun τ : ℍ ↦ (normalizedZDeriv^[r] (varthetaHalf τ)) z) :=
  fun τ ↦ (tau_deriv_iterate_normalizedZDeriv_varthetaHalf_aux r z τ).1

theorem mdifferentiable_varthetaHalf_left (z : ℂ) : MDiff (fun τ : ℍ ↦ varthetaHalf τ z) :=
  mdifferentiable_iterate_normalizedZDeriv_varthetaHalf_left 0 z

/-- Iterated heat equation $(\delta_z^{r + 2} \vartheta_{1/2}(\tau, \cdot))(z) =
2\,D_\tau(\tau' \mapsto (\delta_z^r \vartheta_{1/2}(\tau', \cdot))(z))(\tau)$. -/
theorem iterate_normalizedZDeriv_varthetaHalf_succ_succ (r : ℕ) (τ : ℍ) (z : ℂ) :
    (normalizedZDeriv^[r + 2] (varthetaHalf τ)) z =
      2 * D (fun τ' : ℍ ↦ (normalizedZDeriv^[r] (varthetaHalf τ')) z) τ :=
  (hasSum_iterate_normalizedZDeriv_varthetaHalf (r + 2) τ z).unique
    (((tau_deriv_iterate_normalizedZDeriv_varthetaHalf_aux r z τ).2.mul_left 2).congr_fun
      fun _ ↦ by dsimp only [varthetaHalfTerm]; ring)

end VarthetaHalf

/-! ### 2. Dedekind $\eta$-Quotients and the Generating-Quotient Identity -/

section EtaQuotients

/-- The cyclotomic infinite-product denominator
$e^{2\pi i \tau / 8} \prod_{n=0}^\infty (1 - q^{n+1})(1 + a q^{n+1} + q^{2(n+1)})$ on $\mathbb{H}$.
-/
def cyclotomicEtaDenom (a : ℤ) (τ : ℍ) : ℂ :=
  cexp (2 * π * I * (τ : ℂ) / 8) *
    ∏' n : ℕ, (1 - Function.Periodic.qParam 1 τ ^ (n + 1)) *
      (1 + (a : ℂ) * Function.Periodic.qParam 1 τ ^ (n + 1) +
        Function.Periodic.qParam 1 τ ^ (2 * (n + 1)))

theorem cyclotomicEtaDenom_def (a : ℤ) (τ : ℍ) :
    cyclotomicEtaDenom a τ =
      cexp (2 * π * I * (τ : ℂ) / 8) *
        ∏' n : ℕ, (1 - Function.Periodic.qParam 1 τ ^ (n + 1)) *
          (1 + (a : ℂ) * Function.Periodic.qParam 1 τ ^ (n + 1) +
            Function.Periodic.qParam 1 τ ^ (2 * (n + 1))) := (rfl)

private lemma cyclotomic_param_facts {a : ℤ} (ha : a ∈ ({-1, 0, 1} : Finset ℤ)) :
    a ∈ macMahonParamSet ∧ 0 < (a : ℝ) + 2 ∧ ((a : ℂ) + 2) ≠ 0 := by
  rcases Finset.mem_insert.mp ha with rfl | h1
  · exact ⟨by simp, by norm_num, by norm_num⟩
  · rcases Finset.mem_insert.mp h1 with rfl | h2
    · exact ⟨by simp, by norm_num, by norm_num⟩
    · obtain rfl := Finset.mem_singleton.mp h2; exact ⟨by simp, by norm_num, by norm_num⟩

private lemma summable_quad_tail (a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖a * q ^ (n + 1) + q ^ (2 * (n + 1))‖ := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hs1 :=
    ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg q) hq)).mul_left ‖a‖
  have hs2 := (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hq2)
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun _ ↦ (norm_add_le _ _).trans (by rw [norm_mul, norm_pow, pow_mul, norm_pow])) (hs1.add hs2)

private lemma multipliable_quad_factor (a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable fun n : ℕ ↦ 1 + a * q ^ (n + 1) + q ^ (2 * (n + 1)) :=
  (multipliable_one_add_of_summable (summable_quad_tail a hq)).congr fun _ ↦ by ring

private lemma multipliable_cyclotomicEtaDenom_factor (a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable fun n : ℕ ↦
      (1 - q ^ (n + 1)) * (1 + a * q ^ (n + 1) + q ^ (2 * (n + 1))) :=
  (ModularForm.multipliable_one_sub_pow hq).mul (multipliable_quad_factor a hq)

/-- Nonvanishing of `cyclotomicEtaDenom a τ` on $\mathbb{H}$ for $a \in \{-2, -1, 0, 1, 2\}$. -/
theorem cyclotomicEtaDenom_ne_zero_of_mem_macMahonParamSet {a : ℤ} (ha : a ∈ macMahonParamSet)
    (τ : ℍ) : cyclotomicEtaDenom a τ ≠ 0 := by
  set q : ℂ := Function.Periodic.qParam 1 τ
  have hq : ‖q‖ < 1 := Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
  change cexp (2 * π * I * (τ : ℂ) / 8) *
    (∏' n : ℕ, (1 - q ^ (n + 1)) * (1 + (a : ℂ) * q ^ (n + 1) + q ^ (2 * (n + 1)))) ≠ 0
  rw [(ModularForm.multipliable_one_sub_pow hq).tprod_mul (multipliable_quad_factor (a : ℂ) hq)]
  refine mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (TauCeti.tprod_one_sub_pow_ne_zero hq) ?_)
  have hne : ∀ n : ℕ, 1 + ((a : ℂ) * q ^ (n + 1) + q ^ (2 * (n + 1))) ≠ 0 := fun n ↦ by
    simpa [add_assoc] using
      one_add_mul_pow_add_pow_two_mul_ne_zero_of_mem_macMahonParamSet ha hq (Nat.le_add_left 1 n)
  simpa [add_assoc] using tprod_one_add_ne_zero_of_summable hne (summable_quad_tail (a : ℂ) hq)

theorem cyclotomicEtaDenom_ne_zero {a : ℤ} (ha : a ∈ ({-1, 0, 1} : Finset ℤ)) (τ : ℍ) :
    cyclotomicEtaDenom a τ ≠ 0 :=
  cyclotomicEtaDenom_ne_zero_of_mem_macMahonParamSet (cyclotomic_param_facts ha).1 τ

private lemma eta_nat_mul_eq (d : ℕ) (hd : 1 ≤ d) (τ : ℍ) :
    η ((d : ℂ) * (τ : ℂ)) ≠ 0 ∧
      Multipliable (fun n : ℕ ↦ 1 - Function.Periodic.qParam 1 τ ^ (d * (n + 1))) ∧
      η ((d : ℂ) * (τ : ℂ)) =
        cexp (2 * π * I * ((d : ℂ) * (τ : ℂ)) / 24) *
          ∏' n : ℕ, (1 - Function.Periodic.qParam 1 τ ^ (d * (n + 1))) := by
  have him : 0 < ((d : ℂ) * (τ : ℂ)).im := by
    rw [show (d : ℂ) = ((d : ℝ) : ℂ) by norm_cast, Complex.im_ofReal_mul]
    exact mul_pos (by exact_mod_cast hd) τ.im_pos
  set q : ℂ := Function.Periodic.qParam 1 τ
  have hq : ‖q‖ < 1 := Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
  have hqd : ‖q ^ d‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.pos_iff_ne_zero.mp hd)
  refine ⟨ModularForm.eta_ne_zero him,
    (ModularForm.multipliable_one_sub_pow hqd).congr fun _ ↦ by rw [pow_mul], ?_⟩
  rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod]
  congr 1; refine tprod_congr fun n ↦ ?_
  dsimp [q, Function.Periodic.qParam]
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

/-- Dedekind $\eta$-quotient identity at $a = 1$: `cyclotomicEtaDenom 1 τ = η (3 * τ)`. -/
theorem cyclotomicEtaDenom_one (τ : ℍ) : cyclotomicEtaDenom 1 τ = η (3 * (τ : ℂ)) := by
  obtain ⟨-, -, heta3⟩ := eta_nat_mul_eq 3 (by norm_num) τ
  rw [cyclotomicEtaDenom_def, show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, heta3]
  congr 1
  · congr 1; push_cast; ring
  · exact tprod_congr fun _ ↦ by rw [mul_comm 2, pow_mul, mul_comm 3, pow_mul]; push_cast; ring

/-- Dedekind $\eta$-quotient identity at $a = -1$:
`cyclotomicEtaDenom (-1) τ = η τ ^ 2 * η (6 * τ) / (η (2 * τ) * η (3 * τ))`. -/
theorem cyclotomicEtaDenom_neg_one (τ : ℍ) :
    cyclotomicEtaDenom (-1) τ =
      η (τ : ℂ) ^ 2 * η (6 * (τ : ℂ)) / (η (2 * (τ : ℂ)) * η (3 * (τ : ℂ))) := by
  obtain ⟨-, hm1, heta1⟩ := eta_nat_mul_eq 1 le_rfl τ
  obtain ⟨h2_ne, hm2, heta2⟩ := eta_nat_mul_eq 2 (by norm_num) τ
  obtain ⟨h3_ne, hm3, heta3⟩ := eta_nat_mul_eq 3 (by norm_num) τ
  obtain ⟨-, hm6, heta6⟩ := eta_nat_mul_eq 6 (by norm_num) τ
  simp only [Nat.cast_one, one_mul] at hm1 heta1
  refine eq_div_of_mul_eq (by simpa using mul_ne_zero h2_ne h3_ne) ?_
  rw [cyclotomicEtaDenom_def, show (2 : ℂ) * (τ : ℂ) = ((2 : ℕ) : ℂ) * (τ : ℂ) by norm_num,
    show (3 : ℂ) * (τ : ℂ) = ((3 : ℕ) : ℂ) * (τ : ℂ) by norm_num,
    show (6 : ℂ) * (τ : ℂ) = ((6 : ℕ) : ℂ) * (τ : ℂ) by norm_num, heta1, heta2, heta3, heta6]
  set q : ℂ := Function.Periodic.qParam 1 τ
  have hmc := multipliable_cyclotomicEtaDenom_factor (-1 : ℂ)
    (Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos)
  have hlhs_prod : (∏' n : ℕ, (1 - q ^ (n + 1)) * (1 + ((-1 : ℤ) : ℂ) * q ^ (n + 1) +
        q ^ (2 * (n + 1)))) * ((∏' n : ℕ, (1 - q ^ (2 * (n + 1)))) *
          ∏' n : ℕ, (1 - q ^ (3 * (n + 1)))) =
      (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2 * ∏' n : ℕ, (1 - q ^ (6 * (n + 1))) := by
    rw [Int.cast_neg, Int.cast_one, ← hm2.tprod_mul hm3, ← hmc.tprod_mul (hm2.mul hm3), sq,
      ← hm1.tprod_mul hm1, ← (hm1.mul hm1).tprod_mul hm6]
    exact tprod_congr fun _ ↦ by
      rw [mul_comm 2, pow_mul, mul_comm 3, pow_mul, mul_comm 6, pow_mul]; ring
  have hexp : cexp (2 * π * I * (τ : ℂ) / 8) *
      (cexp (2 * π * I * (((2 : ℕ) : ℂ) * (τ : ℂ)) / 24) *
        cexp (2 * π * I * (((3 : ℕ) : ℂ) * (τ : ℂ)) / 24)) =
      cexp (2 * π * I * (τ : ℂ) / 24) ^ 2 *
        cexp (2 * π * I * (((6 : ℕ) : ℂ) * (τ : ℂ)) / 24) := by
    rw [sq, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  linear_combination (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2 *
    (∏' n : ℕ, (1 - q ^ (6 * (n + 1)))) * hexp +
    cexp (2 * π * I * (τ : ℂ) / 8) * (cexp (2 * π * I * (((2 : ℕ) : ℂ) * (τ : ℂ)) / 24) *
      cexp (2 * π * I * (((3 : ℕ) : ℂ) * (τ : ℂ)) / 24)) * hlhs_prod

/-- Dedekind $\eta$-quotient identity at $a = 0$:
`cyclotomicEtaDenom 0 τ = η τ * η (4 * τ) / η (2 * τ)`. -/
theorem cyclotomicEtaDenom_zero (τ : ℍ) :
    cyclotomicEtaDenom 0 τ = η (τ : ℂ) * η (4 * (τ : ℂ)) / η (2 * (τ : ℂ)) := by
  obtain ⟨-, hm1, heta1⟩ := eta_nat_mul_eq 1 le_rfl τ
  obtain ⟨h2_ne, hm2, heta2⟩ := eta_nat_mul_eq 2 (by norm_num) τ
  obtain ⟨-, hm4, heta4⟩ := eta_nat_mul_eq 4 (by norm_num) τ
  simp only [Nat.cast_one, one_mul] at hm1 heta1
  refine eq_div_of_mul_eq (by simpa using h2_ne) ?_
  rw [cyclotomicEtaDenom_def, show (2 : ℂ) * (τ : ℂ) = ((2 : ℕ) : ℂ) * (τ : ℂ) by norm_num,
    show (4 : ℂ) * (τ : ℂ) = ((4 : ℕ) : ℂ) * (τ : ℂ) by norm_num, heta1, heta2, heta4]
  set q : ℂ := Function.Periodic.qParam 1 τ
  have hmc := multipliable_cyclotomicEtaDenom_factor (0 : ℂ)
    (Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos)
  have hlhs_prod : (∏' n : ℕ, (1 - q ^ (n + 1)) * (1 + ((0 : ℤ) : ℂ) * q ^ (n + 1) +
        q ^ (2 * (n + 1)))) * (∏' n : ℕ, (1 - q ^ (2 * (n + 1)))) =
      (∏' n : ℕ, (1 - q ^ (n + 1))) * ∏' n : ℕ, (1 - q ^ (4 * (n + 1))) := by
    rw [Int.cast_zero, ← hmc.tprod_mul hm2, ← hm1.tprod_mul hm4]
    exact tprod_congr fun _ ↦ by rw [mul_comm 2, pow_mul, mul_comm 4, pow_mul]; ring
  have hexp : cexp (2 * π * I * (τ : ℂ) / 8) *
      cexp (2 * π * I * (((2 : ℕ) : ℂ) * (τ : ℂ)) / 24) =
      cexp (2 * π * I * (τ : ℂ) / 24) *
        cexp (2 * π * I * (((4 : ℕ) : ℂ) * (τ : ℂ)) / 24) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  linear_combination (∏' n : ℕ, (1 - q ^ (n + 1))) *
    (∏' n : ℕ, (1 - q ^ (4 * (n + 1)))) * hexp +
    cexp (2 * π * I * (τ : ℂ) / 8) *
      cexp (2 * π * I * (((2 : ℕ) : ℂ) * (τ : ℂ)) / 24) * hlhs_prod

/-- The cyclotomic base point $z_a \in \{1/6, 1/3, 1/4\}$ associated to $a \in \{1, -1, 0\}$. -/
def cyclotomicBasePoint (a : ℤ) : ℂ :=
  if a = 1 then 1 / 6 else if a = -1 then 1 / 3 else 1 / 4

theorem cyclotomicBasePoint_def (a : ℤ) :
    cyclotomicBasePoint a = if a = 1 then 1 / 6 else if a = -1 then 1 / 3 else 1 / 4 := (rfl)

@[simp] theorem cyclotomicBasePoint_one : cyclotomicBasePoint 1 = 1 / 6 := by
  simp [cyclotomicBasePoint]

@[simp] theorem cyclotomicBasePoint_neg_one : cyclotomicBasePoint (-1) = 1 / 3 := by
  simp [cyclotomicBasePoint]

@[simp] theorem cyclotomicBasePoint_zero : cyclotomicBasePoint 0 = 1 / 4 := by
  simp [cyclotomicBasePoint]

/-- The local coordinate $y_a(z) = 2\cos(2\pi z) - a$ vanishing at `cyclotomicBasePoint a`. -/
def cyclotomicCoord (a : ℤ) (z : ℂ) : ℂ := 2 * Complex.cos (2 * π * z) - (a : ℂ)

theorem cyclotomicCoord_def (a : ℤ) :
    cyclotomicCoord a = fun z : ℂ ↦ 2 * Complex.cos (2 * π * z) - (a : ℂ) := (rfl)

theorem cyclotomicCoord_apply (a : ℤ) (z : ℂ) :
    cyclotomicCoord a z = 2 * Complex.cos (2 * π * z) - (a : ℂ) := (rfl)

/-- Entireness of `cyclotomicCoord a` on $\mathbb{C}$. -/
theorem differentiable_cyclotomicCoord (a : ℤ) : Differentiable ℂ (cyclotomicCoord a) := by
  rw [cyclotomicCoord_def]
  exact ((Complex.differentiable_cos.comp (differentiable_id.const_mul (2 * (π : ℂ)))).const_mul
    (2 : ℂ)).sub_const (a : ℂ)

theorem analyticAt_cyclotomicCoord (a : ℤ) (z : ℂ) : AnalyticAt ℂ (cyclotomicCoord a) z :=
  (differentiable_cyclotomicCoord a).analyticAt z

/-- Explicit derivative formula `deriv (cyclotomicCoord a) z = -4 * π * Complex.sin (2 * π * z)`. -/
theorem deriv_cyclotomicCoord (a : ℤ) (z : ℂ) :
    deriv (cyclotomicCoord a) z = -4 * π * Complex.sin (2 * π * z) := by
  have hlin : HasDerivAt (fun w : ℂ ↦ 2 * (π : ℂ) * w) (2 * (π : ℂ)) z := by
    simpa using (hasDerivAt_id z).const_mul (2 * (π : ℂ))
  have hd : HasDerivAt (cyclotomicCoord a)
      ((2 : ℂ) * (-Complex.sin (2 * (π : ℂ) * z) * (2 * (π : ℂ)))) z := by
    rw [cyclotomicCoord_def]
    exact (((Complex.hasDerivAt_cos _).comp z hlin).const_mul (2 : ℂ)).sub_const (a : ℂ)
  rw [hd.deriv]; ring

private lemma trig_at_cyclotomicBasePoint {a : ℤ} (ha : a ∈ ({-1, 0, 1} : Finset ℤ)) :
    2 * Complex.cos (2 * π * cyclotomicBasePoint a) = (a : ℂ) ∧
      2 * Complex.cos (π * cyclotomicBasePoint a) = (Real.sqrt ((a : ℝ) + 2) : ℂ) ∧
      deriv (cyclotomicCoord a) (cyclotomicBasePoint a) ≠ 0 := by
  have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsq3 : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  rcases Finset.mem_insert.mp ha with rfl | h1
  · simp only [cyclotomicBasePoint_neg_one, Int.cast_neg, Int.cast_one]
    have h2pi3 : (2 : ℂ) * π * (1 / 3) = ((π - π / 3 : ℝ) : ℂ) := by push_cast; ring
    have hpi3 : (π : ℂ) * (1 / 3) = ((π / 3 : ℝ) : ℂ) := by push_cast; ring
    refine ⟨by rw [h2pi3, ← Complex.ofReal_cos, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num,
      by rw [hpi3, ← Complex.ofReal_cos, Real.cos_pi_div_three, show (-1 : ℝ) + 2 = 1 by norm_num,
          Real.sqrt_one]; norm_num, ?_⟩
    rw [deriv_cyclotomicCoord, h2pi3, ← Complex.ofReal_sin, Real.sin_pi_sub, Real.sin_pi_div_three]
    exact fun h0 ↦ mul_ne_zero (mul_ne_zero (by norm_num : (-2 : ℂ) ≠ 0) hpi_ne) hsq3
      (by push_cast at h0; linear_combination h0)
  · rcases Finset.mem_insert.mp h1 with rfl | h2
    · simp only [cyclotomicBasePoint_zero, Int.cast_zero, zero_add]
      have hpi2 : (2 : ℂ) * π * (1 / 4) = ((π / 2 : ℝ) : ℂ) := by push_cast; ring
      have hpi4 : (π : ℂ) * (1 / 4) = ((π / 4 : ℝ) : ℂ) := by push_cast; ring
      refine ⟨by rw [hpi2, ← Complex.ofReal_cos, Real.cos_pi_div_two]; simp,
        by rw [hpi4, ← Complex.ofReal_cos, Real.cos_pi_div_four]; push_cast; ring, ?_⟩
      rw [deriv_cyclotomicCoord, hpi2, ← Complex.ofReal_sin, Real.sin_pi_div_two]; simp [hpi_ne]
    · obtain rfl := Finset.mem_singleton.mp h2
      simp only [cyclotomicBasePoint_one, Int.cast_one]
      have hpi3 : (2 : ℂ) * π * (1 / 6) = ((π / 3 : ℝ) : ℂ) := by push_cast; ring
      have hpi6 : (π : ℂ) * (1 / 6) = ((π / 6 : ℝ) : ℂ) := by push_cast; ring
      refine ⟨by rw [hpi3, ← Complex.ofReal_cos, Real.cos_pi_div_three]; norm_num,
        by rw [hpi6, ← Complex.ofReal_cos, Real.cos_pi_div_six,
            show (1 : ℝ) + 2 = 3 by norm_num]; push_cast; ring, ?_⟩
      rw [deriv_cyclotomicCoord, hpi3, ← Complex.ofReal_sin, Real.sin_pi_div_three]
      exact fun h0 ↦ mul_ne_zero (mul_ne_zero (by norm_num : (-2 : ℂ) ≠ 0) hpi_ne) hsq3
        (by push_cast at h0; linear_combination h0)

@[simp]
theorem cyclotomicCoord_basePoint {a : ℤ} (ha : a ∈ ({-1, 0, 1} : Finset ℤ)) :
    cyclotomicCoord a (cyclotomicBasePoint a) = 0 := by
  rw [cyclotomicCoord_apply, (trig_at_cyclotomicBasePoint ha).1, sub_self]

theorem two_mul_cos_pi_mul_basePoint {a : ℤ} (ha : a ∈ ({-1, 0, 1} : Finset ℤ)) :
    2 * Complex.cos (π * cyclotomicBasePoint a) = (Real.sqrt ((a : ℝ) + 2) : ℂ) :=
  (trig_at_cyclotomicBasePoint ha).2.1

theorem deriv_cyclotomicCoord_basePoint_ne_zero {a : ℤ} (ha : a ∈ ({-1, 0, 1} : Finset ℤ)) :
    deriv (cyclotomicCoord a) (cyclotomicBasePoint a) ≠ 0 :=
  (trig_at_cyclotomicBasePoint ha).2.2

/-- Generating-quotient identity: $2\cos(\pi z) \sum_{t=0}^\infty U_t(a, q(\tau))\,y_a(z)^t =
\vartheta_{1/2}(\tau, z) / \mathrm{cyclotomicEtaDenom}(a, \tau)$ for $a \in \{-2, -1, 0, 1, 2\}$. -/
theorem cos_mul_tsum_macMahonUpper_eq_varthetaHalf_div {a : ℤ} (ha : a ∈ macMahonParamSet)
    (τ : ℍ) (z : ℂ) :
    2 * Complex.cos (π * z) * (∑' t : ℕ, macMahonUpper (a : ℂ) t τ * cyclotomicCoord a z ^ t) =
      varthetaHalf τ z / cyclotomicEtaDenom a τ := by
  set q : ℂ := Function.Periodic.qParam 1 τ
  have hq : ‖q‖ < 1 := Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
  set y : ℂ := cyclotomicCoord a z
  have hgen : (∑' t : ℕ, macMahonUpper (a : ℂ) t τ * y ^ t) =
      ∏' n : ℕ, (1 + y * macMahonTerm (a : ℂ) q (n + 1)) := by
    simpa only [macMahonUpper_apply] using (hasSum_macMahonSeries_mul_pow (a : ℂ) y hq).tsum_eq
  refine eq_div_of_mul_eq (cyclotomicEtaDenom_ne_zero_of_mem_macMahonParamSet ha τ) ?_
  have hcos2 : y + (a : ℂ) = cexp (2 * π * I * z) + cexp (-2 * π * I * z) := by
    dsimp [y]; rw [cyclotomicCoord_apply, sub_add_cancel, Complex.cos,
      show 2 * π * z * I = 2 * π * I * z by ring, show -(2 * π * z) * I = -2 * π * I * z by ring]
    ring
  have hprod : (∏' n : ℕ, (1 - q ^ (n + 1)) * (1 + (a : ℂ) * q ^ (n + 1) + q ^ (2 * (n + 1)))) *
        (∏' n : ℕ, (1 + y * macMahonTerm (a : ℂ) q (n + 1))) =
      ∏' n : ℕ, (1 - q ^ (n + 1)) * (1 + cexp (2 * π * I * z) * q ^ (n + 1)) *
        (1 + cexp (-2 * π * I * z) * q ^ (n + 1)) := by
    rw [← (multipliable_cyclotomicEtaDenom_factor (a : ℂ) hq).tprod_mul
      (multipliable_one_add_mul_macMahonTerm (a : ℂ) y hq)]
    refine tprod_congr fun n ↦ ?_
    have hden := one_add_mul_pow_add_pow_two_mul_ne_zero_of_mem_macMahonParamSet ha hq
      (Nat.le_add_left 1 n)
    have hexp_mul : cexp (2 * π * I * z) * cexp (-2 * π * I * z) = 1 := by
      rw [← Complex.exp_add, show 2 * π * I * z + -2 * π * I * z = 0 by ring, Complex.exp_zero]
    rw [macMahonTerm_def]
    set x : ℂ := q ^ (n + 1)
    have hx2 : q ^ (2 * (n + 1)) = x ^ 2 := by dsimp [x]; rw [mul_comm, pow_mul]
    have hden_x : 1 + (a : ℂ) * x + x ^ 2 ≠ 0 := hx2 ▸ hden
    have hclear : (1 + (a : ℂ) * x + x ^ 2) * (1 + y * (x / (1 + (a : ℂ) * x + x ^ 2))) =
        1 + (y + (a : ℂ)) * x + x ^ 2 := by
      rw [mul_add, mul_one, mul_left_comm, mul_div_cancel₀ _ hden_x]; ring
    rw [hx2, mul_assoc (1 - x), hclear, hcos2]
    linear_combination -(1 - x) * x ^ 2 * hexp_mul
  rw [hgen, cyclotomicEtaDenom_def, varthetaHalf_eq_tprod]
  calc 2 * Complex.cos (π * z) * (∏' n : ℕ, (1 + y * macMahonTerm (a : ℂ) q (n + 1))) *
        (cexp (2 * π * I * (τ : ℂ) / 8) *
          ∏' n : ℕ, (1 - q ^ (n + 1)) * (1 + (a : ℂ) * q ^ (n + 1) + q ^ (2 * (n + 1))))
      = cexp (2 * π * I * (τ : ℂ) / 8) * (2 * Complex.cos (π * z)) *
          ((∏' n : ℕ, (1 - q ^ (n + 1)) * (1 + (a : ℂ) * q ^ (n + 1) + q ^ (2 * (n + 1)))) *
            ∏' n : ℕ, (1 + y * macMahonTerm (a : ℂ) q (n + 1))) := by ring
    _ = _ := by rw [hprod]

/-- Evaluation $\vartheta_{1/2}(\tau, z_a) = \sqrt{a + 2} \cdot \mathrm{cyclotomicEtaDenom}(a,
\tau)$ at `cyclotomicBasePoint a` for $a \in \{-1, 0, 1\}$. -/
theorem varthetaHalf_basePoint {a : ℤ} (ha : a ∈ ({-1, 0, 1} : Finset ℤ)) (τ : ℍ) :
    varthetaHalf τ (cyclotomicBasePoint a) =
      (Real.sqrt ((a : ℝ) + 2) : ℂ) * cyclotomicEtaDenom a τ := by
  have h := cos_mul_tsum_macMahonUpper_eq_varthetaHalf_div (cyclotomic_param_facts ha).1 τ
    (cyclotomicBasePoint a)
  rw [cyclotomicCoord_basePoint ha, two_mul_cos_pi_mul_basePoint ha,
    tsum_eq_single 0 (fun t ht ↦ by rw [zero_pow ht, mul_zero]), pow_zero, mul_one,
    macMahonUpper_zero, Function.const_apply, mul_one] at h
  exact (div_eq_iff (cyclotomicEtaDenom_ne_zero ha τ)).mp h.symm

theorem varthetaHalf_basePoint_ne_zero {a : ℤ} (ha : a ∈ ({-1, 0, 1} : Finset ℤ)) (τ : ℍ) :
    varthetaHalf τ (cyclotomicBasePoint a) ≠ 0 := by
  rw [varthetaHalf_basePoint ha τ]
  exact mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (cyclotomic_param_facts ha).2.1))
    (cyclotomicEtaDenom_ne_zero ha τ)

end EtaQuotients

end Papers.arxiv_2409_20400

end
