module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Keqin Liu, Zhi-Wei Sun, and Li-Yuan Wang, "On a determinant involving linear combinations of
Legendre symbols", arXiv:2408.07034, https://arxiv.org/abs/2408.07034. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Papers.arxiv_2408_07034.QuadraticFieldParams

import PaperLib.NumberTheory.LegendreSymbol.GaussSum
import PaperLib.NumberTheory.TwoPowerCyclotomic.DedekindRegulator
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Half-Interval Cyclotomic Products and Class-Number Regulator Identities

This module establishes the cyclotomic logarithm identity for real quadratic fields
$\mathbb{Q}(\sqrt{p})$ with prime $p \equiv 1 \pmod{4}$ and derives Lemma 4.3 (`\label{a+-b}`,
`\eqref{bp}`, `\eqref{ap}`) of Liu, Sun, and Wang (`arXiv:2408.07034`):

1. **Half-interval cyclotomic logarithm formula**: combining Dirichlet's analytic class number
   formula (`two_mul_realQuadClassNumber_mul_log_fundUnit`) with the primitive even `L(1, ψ)`
   logarithm formula (`DirichletCharacter.gaussSum_mul_LFunction_one_of_even_isPrimitive`) gives
   `h_p * log ε_p = -∑_{j=1}^{(p-1)/2} (j/p) * log ‖1 - ζ^{-j}‖`.
2. **Tangent-cotangent quotient product**: grouping `‖1 + ζ^{-j}‖ = ‖1 - ζ^{-2j}‖ / ‖1 - ζ^{-j}‖`,
   identifying phases via `prod_legendreSym_Icc_mod_four_eq_one`, and matching logarithms yields
   `∏_{j=1}^{(p-1)/2} (1 + (j/p) ζ^{-j}) / (1 - (j/p) ζ^{-j}) = a_p' + b_p' √p`.
3. **Lemma 4.3 (`\label{a+-b}`) and `\eqref{bp}`, `\eqref{ap}`**: combining the quotient product
   with Gauss's square-sum product formula (`IsPrimitiveRoot.sum_pow_sq_eq_prod_Icc`) and the
   negative Pell equation (`realQuadAPrime_sq_sub_mul_bPrime_sq`) evaluates the squared
   half-interval products for `ζ^{-j}` and, by complex conjugation, for `ζ^j`.

## Main declarations

* `Papers.arxiv_2408_07034.realQuadClassNumber_mul_log_fundUnit_eq_sum_log_norm`
* `Papers.arxiv_2408_07034.prod_one_add_div_one_sub_legendre_eq`
* `Papers.arxiv_2408_07034.lemma_4_3_pos_neg`
* `Papers.arxiv_2408_07034.lemma_4_3_neg_neg`
* `Papers.arxiv_2408_07034.lemma_4_3_sum_half`
* `Papers.arxiv_2408_07034.lemma_4_3_sub_half`

## Source correspondence

* Section 4, Lemma 4.3 (`\label{a+-b}`): `lemma_4_3_pos_neg`, `lemma_4_3_neg_neg`
* Section 4, equations `\eqref{bp}` and `\eqref{ap}`: `lemma_4_3_sum_half`, `lemma_4_3_sub_half`
-/

public section

namespace Papers.arxiv_2408_07034

open scoped Papers.arxiv_2408_07034

/-! ### 1. Cyclotomic Root-of-Unity and Legendre Helpers -/

private noncomputable def zetaC (p : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))

private lemma zetaC_ne_zero (p : ℕ) : zetaC p ≠ 0 :=
  Complex.exp_ne_zero _

private lemma isPrimitiveRoot_zetaC {p : ℕ} [Fact p.Prime] :
    IsPrimitiveRoot (zetaC p) p := by
  simpa [zetaC] using Complex.isPrimitiveRoot_exp p (Fact.out : p.Prime).ne_zero

private lemma zetaC_pow_prime {p : ℕ} [Fact p.Prime] : zetaC p ^ p = 1 :=
  isPrimitiveRoot_zetaC.pow_eq_one

private lemma conj_zetaC (p : ℕ) : starRingEnd ℂ (zetaC p) = (zetaC p)⁻¹ := by
  rw [zetaC, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
  ring

private lemma conj_zetaC_zpow (p : ℕ) (k : ℤ) :
    starRingEnd ℂ (zetaC p ^ k) = zetaC p ^ (-k) := by
  rw [map_zpow₀, conj_zetaC, inv_zpow', zpow_neg]

private lemma zetaC_zpow_natCast (p : ℕ) (j : ℕ) : zetaC p ^ (j : ℤ) = zetaC p ^ j :=
  zpow_natCast _ j

private lemma zetaC_zpow_neg (p : ℕ) (j : ℕ) : zetaC p ^ (-(j : ℤ)) = (zetaC p ^ j)⁻¹ :=
  zpow_neg _ j

private lemma exp_two_pi_I_div_nat_eq_zetaC_pow (p j : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (((j : ℝ) : ℂ) / (p : ℂ))) = zetaC p ^ j := by
  rw [zetaC, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma exp_two_pi_I_sub_div_eq_zetaC_neg_zpow {p : ℕ} [Fact p.Prime] {j : ℕ}
    (hj : j ≤ p) :
    Complex.exp (2 * Real.pi * Complex.I * ((((p - j : ℕ) : ℝ) : ℂ) / (p : ℂ))) =
      zetaC p ^ (-(j : ℤ)) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have harg : 2 * Real.pi * Complex.I * ((((p - j : ℕ) : ℝ) : ℂ) / (p : ℂ)) =
      2 * Real.pi * Complex.I + (-(j : ℤ) : ℂ) * (2 * Real.pi * Complex.I / (p : ℂ)) := by
    rw [Nat.cast_sub hj]
    push_cast
    field_simp [hp0]
    ring
  rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul, zetaC, ← Complex.exp_int_mul]
  simp only [Int.cast_neg, Int.cast_natCast]

private lemma legendreSym_ne_zero_of_Icc {p : ℕ} [Fact p.Prime] {j : ℕ}
    (hj : j ∈ Finset.Icc 1 ((p - 1) / 2)) :
    (legendreSym p j : ℤ) = 1 ∨ (legendreSym p j : ℤ) = -1 := by
  rw [Finset.mem_Icc] at hj
  refine legendreSym.eq_one_or_neg_one p ?_
  rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
  intro hdvd
  have hle : p ≤ j := Nat.le_of_dvd hj.1 hdvd
  omega

private lemma legendreSym_sq_complex_of_Icc {p : ℕ} [Fact p.Prime] {j : ℕ}
    (hj : j ∈ Finset.Icc 1 ((p - 1) / 2)) :
    (legendreSym p j : ℂ) ^ 2 = 1 := by
  rcases legendreSym_ne_zero_of_Icc hj with h | h <;> rw [h] <;> norm_num

private lemma legendreSym_neg_one_of_mod_four {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    legendreSym p (-1) = 1 := by
  rw [legendreSym.at_neg_one (by omega), ZMod.χ₄_nat_one_mod_four hp]

private lemma legendreSym_sub_prime_of_mod_four {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    {k : ℕ} (hk : k ≤ p) :
    legendreSym p ((p - k : ℕ) : ℤ) = legendreSym p k := by
  rw [Nat.cast_sub hk]
  have hmod : ((p : ℤ) - k) ≡ -(k : ℤ) [ZMOD p] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-1, by ring⟩
  rw [legendreSym.mod, Int.ModEq.eq hmod, ← legendreSym.mod,
    show -(k : ℤ) = (-1) * (k : ℤ) by ring, legendreSym.mul,
    legendreSym_neg_one_of_mod_four hp, one_mul]

private lemma half_angle_pos_and_lt_pi_div_two {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    {j : ℕ} (hj : j ∈ Finset.Icc 1 ((p - 1) / 2)) :
    0 < Real.pi * (j : ℝ) / (p : ℝ) ∧ Real.pi * (j : ℝ) / (p : ℝ) < Real.pi / 2 := by
  rw [Finset.mem_Icc] at hj
  have hp5 : 5 ≤ p := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj.1
  have h2j_lt : (2 * j : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 2 * j < p)
  refine ⟨by positivity, ?_⟩
  rw [div_lt_div_iff₀ hp_pos zero_lt_two]
  nlinarith [Real.pi_pos]

private lemma sin_half_angle_pos {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    {j : ℕ} (hj : j ∈ Finset.Icc 1 ((p - 1) / 2)) :
    0 < Real.sin (Real.pi * (j : ℝ) / (p : ℝ)) := by
  obtain ⟨h0, h2⟩ := half_angle_pos_and_lt_pi_div_two hp hj
  exact Real.sin_pos_of_pos_of_lt_pi h0 (lt_trans h2 (half_lt_self Real.pi_pos))

private lemma cos_half_angle_pos {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    {j : ℕ} (hj : j ∈ Finset.Icc 1 ((p - 1) / 2)) :
    0 < Real.cos (Real.pi * (j : ℝ) / (p : ℝ)) := by
  obtain ⟨h0, h2⟩ := half_angle_pos_and_lt_pi_div_two hp hj
  exact Real.cos_pos_of_mem_Ioo
    ⟨lt_trans (neg_lt_zero.mpr (div_pos Real.pi_pos zero_lt_two)) h0, h2⟩

private lemma one_add_zetaC_neg_eq (p j : ℕ) :
    1 + zetaC p ^ (-(j : ℤ)) =
      Complex.exp (-((Real.pi * (j : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I) *
        (2 * (Real.cos (Real.pi * (j : ℝ) / (p : ℝ)) : ℂ)) := by
  set θ : ℝ := Real.pi * (j : ℝ) / (p : ℝ)
  have hz : zetaC p ^ (-(j : ℤ)) =
      Complex.exp (-(θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) := by
    rw [zetaC, ← Complex.exp_int_mul, ← Complex.exp_add]
    congr 1
    push_cast [θ]
    ring
  have hunit : Complex.exp (-(θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    simp
  have hcos : Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I) =
      2 * (Real.cos θ : ℂ) := by
    rw [show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [hz, ← hunit, ← mul_add, hcos]

private lemma one_sub_zetaC_neg_eq (p j : ℕ) :
    1 - zetaC p ^ (-(j : ℤ)) =
      Complex.exp (-((Real.pi * (j : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I) *
        (2 * Complex.I * (Real.sin (Real.pi * (j : ℝ) / (p : ℝ)) : ℂ)) := by
  set θ : ℝ := Real.pi * (j : ℝ) / (p : ℝ)
  have hz : zetaC p ^ (-(j : ℤ)) =
      Complex.exp (-(θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) := by
    rw [zetaC, ← Complex.exp_int_mul, ← Complex.exp_add]
    congr 1
    push_cast [θ]
    ring
  have hunit : Complex.exp (-(θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    simp
  have hsin : Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-(θ : ℂ) * Complex.I) =
      2 * Complex.I * (Real.sin θ : ℂ) := by
    rw [show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [hz, ← hunit, ← mul_sub, hsin]

private lemma one_add_zetaC_neg_ne_zero {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    {j : ℕ} (hj : j ∈ Finset.Icc 1 ((p - 1) / 2)) :
    1 + zetaC p ^ (-(j : ℤ)) ≠ 0 := by
  rw [one_add_zetaC_neg_eq]
  exact mul_ne_zero (Complex.exp_ne_zero _)
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (cos_half_angle_pos hp hj).ne'))

private lemma one_sub_zetaC_neg_ne_zero {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    {j : ℕ} (hj : j ∈ Finset.Icc 1 ((p - 1) / 2)) :
    1 - zetaC p ^ (-(j : ℤ)) ≠ 0 := by
  rw [one_sub_zetaC_neg_eq]
  exact mul_ne_zero (Complex.exp_ne_zero _)
    (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr (sin_half_angle_pos hp hj).ne'))

private lemma one_add_legendre_zetaC_neg_ne_zero {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    {j : ℕ} (hj : j ∈ Finset.Icc 1 ((p - 1) / 2)) :
    1 + (legendreSym p j : ℂ) * zetaC p ^ (-(j : ℤ)) ≠ 0 := by
  rcases legendreSym_ne_zero_of_Icc hj with h | h <;> rw [h]
  · simpa using one_add_zetaC_neg_ne_zero hp hj
  · simpa [sub_eq_add_neg] using one_sub_zetaC_neg_ne_zero hp hj

private lemma one_sub_legendre_zetaC_neg_ne_zero {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    {j : ℕ} (hj : j ∈ Finset.Icc 1 ((p - 1) / 2)) :
    1 - (legendreSym p j : ℂ) * zetaC p ^ (-(j : ℤ)) ≠ 0 := by
  rcases legendreSym_ne_zero_of_Icc hj with h | h <;> rw [h]
  · simpa using one_sub_zetaC_neg_ne_zero hp hj
  · simpa [sub_eq_add_neg] using one_add_zetaC_neg_ne_zero hp hj

private lemma norm_one_sub_zetaC_pow_eq_neg_zpow (p j : ℕ) :
    ‖1 - zetaC p ^ j‖ = ‖1 - zetaC p ^ (-(j : ℤ))‖ := by
  calc ‖1 - zetaC p ^ j‖
    _ = ‖starRingEnd ℂ (1 - zetaC p ^ j)‖ := (Complex.norm_conj _).symm
    _ = ‖1 - zetaC p ^ (-(j : ℤ))‖ := by
      rw [map_sub, map_one, ← zetaC_zpow_natCast, conj_zetaC_zpow]

/-! ### 2. Half-Interval Class Number Logarithm Formula -/

private lemma quadChar_dirichlet_ne_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) ≠ 1 := by
  intro h1
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha IsSquare.zero
  have hq : quadraticChar (ZMod p) a = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr ha
  have hval := congrArg (fun χ : DirichletCharacter ℂ p ↦ χ a) h1
  have hunit : IsUnit a := isUnit_iff_ne_zero.mpr ha0
  rw [MulChar.ringHomComp_apply, hq, MulChar.one_apply hunit] at hval
  norm_num at hval

/-- **Half-interval cyclotomic logarithm formula for `p ≡ 1 (mod 4)`**:
`h_p * log ε_p = -∑_{j=1}^{(p-1)/2} (j/p) * log ‖1 - ζ^{-j}‖` for `ζ = exp(2πi / p)`. -/
theorem realQuadClassNumber_mul_log_fundUnit_eq_sum_log_norm
    {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    (realQuadClassNumber p : ℝ) *
        Real.log (posRealSqrtHom p
          (realQuadFundUnit p : QuadraticAlgebra ℚ (p : ℚ) 0)) =
      -∑ j ∈ Finset.Icc 1 ((p - 1) / 2),
        (legendreSym p j : ℝ) *
          Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I / (p : ℂ)) ^ (-(j : ℤ))‖ := by
  have hp5 : 5 ≤ p := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  have hp2 : p ≠ 2 := by omega
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  let ψ : DirichletCharacter ℂ p := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  have hψ_inv : ψ⁻¹ = ψ := by
    ext a
    rw [MulChar.inv_apply_eq_inv', MulChar.ringHomComp_apply, Int.coe_castRingHom]
    rcases quadraticChar_isQuadratic (ZMod p) a with h | h | h
    · simp [h]
    · simp [h]
    · simp [h]
  have hψ_even : ψ.Even := by
    rw [DirichletCharacter.Even, MulChar.ringHomComp_apply, Int.coe_castRingHom,
      quadraticChar_neg_one (by rwa [ZMod.ringChar_zmod_n]), ZMod.card p,
      ZMod.χ₄_nat_one_mod_four hp]
    norm_num
  have hψ1 : ψ ≠ 1 := quadChar_dirichlet_ne_one hp2
  have hψ_prim : ψ.IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def]
    rcases (Nat.dvd_prime Fact.out).mp ψ.conductor_dvd_level with hc1 | hcp
    · exact absurd (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hc1) hψ1
    · exact hcp
  have hL := DirichletCharacter.gaussSum_mul_LFunction_one_of_even_isPrimitive hψ_prim hψ_even hψ1
  have hgauss : gaussSum ψ⁻¹ ZMod.stdAddChar = (Real.sqrt (p : ℝ) : ℂ) := by
    rw [hψ_inv, ZMod.gaussSum_quadraticChar_stdAddChar_eq_quadGaussSum hp2,
      ZMod.quadGaussSum_one_of_odd_eq_I_pow hp_odd, show (p - 1) / 2 % 2 = 0 by omega,
      pow_zero, one_mul]
  rw [hgauss] at hL
  have hcn := two_mul_realQuadClassNumber_mul_log_fundUnit hp
  change 2 * (realQuadClassNumber p : ℂ) *
      (Real.log (posRealSqrtHom p (realQuadFundUnit p : QuadraticAlgebra ℚ (p : ℚ) 0)) : ℂ) =
    (Real.sqrt (p : ℝ) : ℂ) * ψ.LFunction 1 at hcn
  rw [hL] at hcn
  have hsum_Icc : ∑ a : (ZMod p)ˣ, ψ⁻¹ (a : ZMod p) *
      ((Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I *
        (((a : ZMod p).val : ℝ) / p))‖ : ℝ) : ℂ) =
      ∑ j ∈ Finset.Icc 1 (p - 1),
        (legendreSym p j : ℂ) *
          ((Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I *
            (((j : ℝ) : ℂ) / (p : ℂ)))‖ : ℝ) : ℂ) := by
    refine Finset.sum_nbij' (fun a : (ZMod p)ˣ ↦ (a : ZMod p).val)
      (fun j ↦ if h : j.Coprime p then ZMod.unitOfCoprime j h else 1) ?_ ?_ ?_ ?_ ?_
    · intro a _
      rw [Finset.mem_Icc]
      have hpos : 0 < (a : ZMod p).val :=
        Nat.pos_of_ne_zero fun h0 ↦ a.ne_zero ((ZMod.val_eq_zero _).mp h0)
      have hlt : (a : ZMod p).val < p := ZMod.val_lt _
      exact ⟨hpos, by omega⟩
    · intro _ _
      exact Finset.mem_univ _
    · intro a _
      have hcop : (a : ZMod p).val.Coprime p := ZMod.val_coe_unit_coprime a
      split_ifs
      ext
      simp [ZMod.coe_unitOfCoprime]
    · intro j hj
      rw [Finset.mem_Icc] at hj
      have hcop : j.Coprime p :=
        (((Fact.out : p.Prime).coprime_iff_not_dvd).mpr fun hdvd ↦ by
          have := Nat.le_of_dvd hj.1 hdvd
          omega).symm
      split_ifs
      rw [ZMod.coe_unitOfCoprime]
      exact ZMod.val_natCast_of_lt (by omega)
    · intro a _
      rw [hψ_inv]
      have hleg : ψ (a : ZMod p) = (legendreSym p ((a : ZMod p).val : ℤ) : ℂ) := by
        rw [MulChar.ringHomComp_apply, Int.coe_castRingHom]
        dsimp only
        rw [legendreSym, Int.cast_natCast, ZMod.natCast_zmod_val]
      rw [hleg]
  rw [hsum_Icc] at hcn
  set n : ℕ := (p - 1) / 2
  have hn_eq : 2 * n + 1 = p := by omega
  have hunion : Finset.Icc 1 (p - 1) =
      Finset.Icc 1 n ∪ (Finset.Icc 1 n).image (fun j ↦ p - j) := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
    refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
    · by_cases hle : a ≤ n
      · exact Or.inl ⟨ha.1, hle⟩
      · exact Or.inr ⟨p - a, ⟨by omega, by omega⟩, by omega⟩
    · rcases ha with ha | ⟨j, hj, rfl⟩ <;> omega
  have hdisj : Disjoint (Finset.Icc 1 n) ((Finset.Icc 1 n).image (fun j ↦ p - j)) := by
    rw [Finset.disjoint_left]
    rintro a ha
    simp only [Finset.mem_Icc, Finset.mem_image] at ha ⊢
    rintro ⟨j, hj, rfl⟩
    omega
  have hinj : Set.InjOn (fun j ↦ p - j) (Finset.Icc 1 n : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ h
    simp only [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
    dsimp only at h
    omega
  have hfirst : ∑ j ∈ Finset.Icc 1 n, (legendreSym p j : ℂ) *
      ((Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I * (((j : ℝ) : ℂ) / (p : ℂ)))‖ :
        ℝ) : ℂ) =
      ∑ j ∈ Finset.Icc 1 n, (legendreSym p j : ℂ) *
        ((Real.log ‖1 - zetaC p ^ (-(j : ℤ))‖ : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [exp_two_pi_I_div_nat_eq_zetaC_pow, norm_one_sub_zetaC_pow_eq_neg_zpow]
  have hsecond : ∑ j ∈ Finset.Icc 1 n, (legendreSym p (p - j : ℕ) : ℂ) *
      ((Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I *
        ((((p - j : ℕ) : ℝ) : ℂ) / (p : ℂ)))‖ : ℝ) : ℂ) =
      ∑ j ∈ Finset.Icc 1 n, (legendreSym p j : ℂ) *
        ((Real.log ‖1 - zetaC p ^ (-(j : ℤ))‖ : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hjp : j ≤ p := by omega
    rw [Nat.cast_sub hjp, show ((p : ℤ) - (j : ℤ)) = ((p - j : ℕ) : ℤ) by
      rw [Nat.cast_sub hjp], legendreSym_sub_prime_of_mod_four hp hjp,
      exp_two_pi_I_sub_div_eq_zetaC_neg_zpow hjp]
  have hdouble : ∑ j ∈ Finset.Icc 1 (p - 1), (legendreSym p j : ℂ) *
      ((Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I * (((j : ℝ) : ℂ) / (p : ℂ)))‖ :
        ℝ) : ℂ) =
      2 * ∑ j ∈ Finset.Icc 1 n, (legendreSym p j : ℂ) *
        ((Real.log ‖1 - zetaC p ^ (-(j : ℤ))‖ : ℝ) : ℂ) := by
    rw [hunion, Finset.sum_union hdisj, Finset.sum_image hinj, hfirst, hsecond]
    ring
  rw [hdouble] at hcn
  have hhalf : (realQuadClassNumber p : ℂ) *
      (Real.log (posRealSqrtHom p (realQuadFundUnit p : QuadraticAlgebra ℚ (p : ℚ) 0)) : ℂ) =
      -∑ j ∈ Finset.Icc 1 n, (legendreSym p j : ℂ) *
        ((Real.log ‖1 - zetaC p ^ (-(j : ℤ))‖ : ℝ) : ℂ) := by
    linear_combination hcn / 2
  apply Complex.ofReal_injective
  push_cast
  simpa only [zetaC, Complex.ofReal_intCast] using hhalf

/-! ### 3. Half-Interval Quotient Product (`∏ (1 + (j/p) ζ^{-j}) / (1 - (j/p) ζ^{-j})`) -/

private noncomputable def halfFactorReal (p : ℕ) [Fact p.Prime] (j : ℕ) : ℝ :=
  if legendreSym p j = 1 then
    Real.cos (Real.pi * (j : ℝ) / (p : ℝ)) / Real.sin (Real.pi * (j : ℝ) / (p : ℝ))
  else
    Real.sin (Real.pi * (j : ℝ) / (p : ℝ)) / Real.cos (Real.pi * (j : ℝ) / (p : ℝ))

private lemma halfFactorReal_pos {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    {j : ℕ} (hj : j ∈ Finset.Icc 1 ((p - 1) / 2)) :
    0 < halfFactorReal p j := by
  dsimp only [halfFactorReal]
  split_ifs
  · exact div_pos (cos_half_angle_pos hp hj) (sin_half_angle_pos hp hj)
  · exact div_pos (sin_half_angle_pos hp hj) (cos_half_angle_pos hp hj)

private lemma quot_factor_eq_phase_mul_halfFactorReal {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    {j : ℕ} (hj : j ∈ Finset.Icc 1 ((p - 1) / 2)) :
    (1 + (legendreSym p j : ℂ) * zetaC p ^ (-(j : ℤ))) /
        (1 - (legendreSym p j : ℂ) * zetaC p ^ (-(j : ℤ))) =
      (-(legendreSym p j : ℂ) * Complex.I) * (halfFactorReal p j : ℂ) := by
  have hcos : (Real.cos (Real.pi * (j : ℝ) / (p : ℝ)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (cos_half_angle_pos hp hj).ne'
  have hsin : (Real.sin (Real.pi * (j : ℝ) / (p : ℝ)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sin_half_angle_pos hp hj).ne'
  have hexp : Complex.exp (-((Real.pi * (j : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I) ≠ 0 :=
    Complex.exp_ne_zero _
  rcases legendreSym_ne_zero_of_Icc hj with h | h
  · have hpos : halfFactorReal p j =
        Real.cos (Real.pi * (j : ℝ) / (p : ℝ)) / Real.sin (Real.pi * (j : ℝ) / (p : ℝ)) := by
      simp [halfFactorReal, h]
    rw [hpos, h, Int.cast_one, one_mul, one_add_zetaC_neg_eq, one_sub_zetaC_neg_eq]
    push_cast
    field_simp [hexp, hsin]
    rw [Complex.I_sq]
    ring
  · have hneg : halfFactorReal p j =
        Real.sin (Real.pi * (j : ℝ) / (p : ℝ)) / Real.cos (Real.pi * (j : ℝ) / (p : ℝ)) := by
      simp [halfFactorReal, h]
    rw [hneg, h, Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg, sub_neg_eq_add,
      one_sub_zetaC_neg_eq, one_add_zetaC_neg_eq]
    push_cast
    field_simp [hexp, hcos]

private lemma log_norm_quot_factor_eq {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    {j : ℕ} (hj : j ∈ Finset.Icc 1 ((p - 1) / 2)) :
    Real.log ‖(1 + (legendreSym p j : ℂ) * zetaC p ^ (-(j : ℤ))) /
        (1 - (legendreSym p j : ℂ) * zetaC p ^ (-(j : ℤ)))‖ =
      (legendreSym p j : ℝ) *
        (Real.log ‖1 - zetaC p ^ (-(2 * j : ℤ))‖ -
          2 * Real.log ‖1 - zetaC p ^ (-(j : ℤ))‖) := by
  have h1p : ‖1 + zetaC p ^ (-(j : ℤ))‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (one_add_zetaC_neg_ne_zero hp hj)
  have h1m : ‖1 - zetaC p ^ (-(j : ℤ))‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (one_sub_zetaC_neg_ne_zero hp hj)
  have hmul : 1 - zetaC p ^ (-(2 * j : ℤ)) =
      (1 - zetaC p ^ (-(j : ℤ))) * (1 + zetaC p ^ (-(j : ℤ))) := by
    have hz : zetaC p ^ (-(2 * j : ℤ)) = zetaC p ^ (-(j : ℤ)) * zetaC p ^ (-(j : ℤ)) := by
      rw [← zpow_add₀ (zetaC_ne_zero p)]
      congr 1
      omega
    rw [hz]
    ring
  have hlog_add : Real.log ‖1 + zetaC p ^ (-(j : ℤ))‖ =
      Real.log ‖1 - zetaC p ^ (-(2 * j : ℤ))‖ - Real.log ‖1 - zetaC p ^ (-(j : ℤ))‖ := by
    rw [hmul, norm_mul, Real.log_mul h1m h1p]
    ring
  rcases legendreSym_ne_zero_of_Icc hj with h | h <;> rw [h]
  · simp only [Int.cast_one, one_mul, norm_div, Real.log_div h1p h1m, hlog_add]
    ring
  · simp only [Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg, sub_neg_eq_add,
      norm_div, Real.log_div h1m h1p, hlog_add]
    ring

private lemma sum_legendreSym_mul_log_double {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    ∑ j ∈ Finset.Icc 1 ((p - 1) / 2),
        (legendreSym p j : ℝ) * Real.log ‖1 - zetaC p ^ (-(2 * j : ℤ))‖ =
      (legendreSym p 2 : ℝ) *
        ∑ k ∈ Finset.Icc 1 ((p - 1) / 2),
          (legendreSym p k : ℝ) * Real.log ‖1 - zetaC p ^ (-(k : ℤ))‖ := by
  have hp5 : 5 ≤ p := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  have hp2 : p ≠ 2 := by omega
  set n : ℕ := (p - 1) / 2
  have hn_eq : 2 * n + 1 = p := by omega
  have hsq2 : (legendreSym p 2 : ℝ) ^ 2 = 1 := by
    have : legendreSym p 2 ^ 2 = 1 := legendreSym.sq_one p (by
      rw [show ((2 : ℤ) : ZMod p) = (2 : ℕ) by norm_cast, Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd
      exact hp2 (((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left
        (Fact.out : p.Prime).ne_one))
    exact_mod_cast this
  rw [Finset.mul_sum]
  refine Finset.sum_nbij'
    (fun j ↦ if 2 * j ≤ n then 2 * j else p - 2 * j)
    (fun k ↦ if k % 2 = 0 then k / 2 else (p - k) / 2) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Icc] at hj ⊢
    split_ifs <;> omega
  · intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    split_ifs <;> omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    split_ifs <;> omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    split_ifs <;> omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    have hleg2j : legendreSym p (2 * j : ℕ) = legendreSym p 2 * legendreSym p j := by
      rw [Nat.cast_mul, Nat.cast_ofNat, legendreSym.mul]
    by_cases hle : 2 * j ≤ n
    · simp only [hle, ↓reduceIte, hleg2j]
      push_cast
      linear_combination
        ((legendreSym p j : ℝ) * Real.log ‖1 - zetaC p ^ (-(2 * j : ℤ))‖) * hsq2.symm
    · simp only [hle, ↓reduceIte]
      rw [legendreSym_sub_prime_of_mod_four hp (by omega), hleg2j]
      have hnorm : ‖1 - zetaC p ^ (-((p - 2 * j : ℕ) : ℤ))‖ =
          ‖1 - zetaC p ^ (-(2 * j : ℤ))‖ := by
        have hpow : zetaC p ^ (-((p - 2 * j : ℕ) : ℤ)) = zetaC p ^ (2 * j : ℕ) := by
          rw [Nat.cast_sub (by omega), show -((p : ℤ) - ((2 * j : ℕ) : ℤ)) =
            ((2 * j : ℕ) : ℤ) + -(p : ℤ) by ring, zpow_add₀ (zetaC_ne_zero p), zpow_neg]
          simp only [zpow_natCast, zetaC_pow_prime, inv_one, mul_one]
        rw [hpow, norm_one_sub_zetaC_pow_eq_neg_zpow]
        simp only [Nat.cast_mul, Nat.cast_ofNat]
      rw [hnorm]
      push_cast
      linear_combination
        ((legendreSym p j : ℝ) * Real.log ‖1 - zetaC p ^ (-(2 * j : ℤ))‖) * hsq2.symm

/-- **Half-interval quotient product formula for `p ≡ 1 (mod 4)`**:
`∏_{j=1}^{(p-1)/2} (1 + (j/p) ζ^{-j}) / (1 - (j/p) ζ^{-j}) = a_p' + b_p' √p`. -/
theorem prod_one_add_div_one_sub_legendre_eq
    {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    ∏ j ∈ Finset.Icc 1 ((p - 1) / 2),
        ((1 + (legendreSym p j : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I / (p : ℂ)) ^ (-(j : ℤ))) /
          (1 - (legendreSym p j : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I / (p : ℂ)) ^ (-(j : ℤ)))) =
      (realQuadAPrime p : ℂ) + (realQuadBPrime p : ℂ) * (Real.sqrt p : ℂ) := by
  set n : ℕ := (p - 1) / 2
  set R : ℝ := ∏ j ∈ Finset.Icc 1 n, halfFactorReal p j
  have hR_pos : 0 < R := Finset.prod_pos fun j hj ↦ halfFactorReal_pos hp hj
  have hphase : ∏ j ∈ Finset.Icc 1 n, (-(legendreSym p j : ℂ) * Complex.I) = 1 := by
    have hn_even : n = 2 * ((p - 1) / 4) := by omega
    have hrewrite : ∏ j ∈ Finset.Icc 1 n, (-(legendreSym p j : ℂ) * Complex.I) =
        (-Complex.I) ^ n * ∏ j ∈ Finset.Icc 1 n, (legendreSym p j : ℂ) := by
      have hterm : ∀ j : ℕ, (-(legendreSym p j : ℂ) * Complex.I) =
          (-Complex.I) * (legendreSym p j : ℂ) := fun _ ↦ by ring
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
        show n + 1 - 1 = n by omega]
    have hprod_leg : ∏ j ∈ Finset.Icc 1 n, (legendreSym p j : ℂ) =
        (-1 : ℂ) ^ ((p - 1) / 4) := by
      have h := congrArg (fun z : ℤ ↦ (z : ℂ)) (prod_legendreSym_Icc_mod_four_eq_one hp)
      simpa only [Int.cast_prod, Int.cast_pow, Int.cast_neg, Int.cast_one] using h
    rw [hrewrite, hprod_leg, hn_even, pow_mul (-Complex.I),
      show (-Complex.I) ^ 2 = (-1 : ℂ) by rw [neg_sq, Complex.I_sq],
      ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hP_eq_R : ∏ j ∈ Finset.Icc 1 n,
      ((1 + (legendreSym p j : ℂ) * zetaC p ^ (-(j : ℤ))) /
        (1 - (legendreSym p j : ℂ) * zetaC p ^ (-(j : ℤ)))) = (R : ℂ) := by
    calc ∏ j ∈ Finset.Icc 1 n,
          ((1 + (legendreSym p j : ℂ) * zetaC p ^ (-(j : ℤ))) /
            (1 - (legendreSym p j : ℂ) * zetaC p ^ (-(j : ℤ))))
      _ = ∏ j ∈ Finset.Icc 1 n,
            ((-(legendreSym p j : ℂ) * Complex.I) * (halfFactorReal p j : ℂ)) :=
        Finset.prod_congr rfl fun j hj ↦ quot_factor_eq_phase_mul_halfFactorReal hp hj
      _ = (∏ j ∈ Finset.Icc 1 n, (-(legendreSym p j : ℂ) * Complex.I)) * (R : ℂ) := by
        rw [Finset.prod_mul_distrib, ← Complex.ofReal_prod]
      _ = (R : ℂ) := by rw [hphase, one_mul]
  have hnorm_P : ‖∏ j ∈ Finset.Icc 1 n,
      ((1 + (legendreSym p j : ℂ) * zetaC p ^ (-(j : ℤ))) /
        (1 - (legendreSym p j : ℂ) * zetaC p ^ (-(j : ℤ))))‖ = R := by
    rw [hP_eq_R, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
  have hfactor_ne : ∀ j ∈ Finset.Icc 1 n,
      ‖(1 + (legendreSym p j : ℂ) * zetaC p ^ (-(j : ℤ))) /
        (1 - (legendreSym p j : ℂ) * zetaC p ^ (-(j : ℤ)))‖ ≠ 0 := fun j hj ↦
    norm_ne_zero_iff.mpr (div_ne_zero (one_add_legendre_zetaC_neg_ne_zero hp hj)
      (one_sub_legendre_zetaC_neg_ne_zero hp hj))
  have hlog_R : Real.log R =
      Real.log ((realQuadAPrime p : ℝ) + (realQuadBPrime p : ℝ) * Real.sqrt (p : ℝ)) := by
    calc Real.log R
      _ = Real.log (∏ j ∈ Finset.Icc 1 n,
            ‖(1 + (legendreSym p j : ℂ) * zetaC p ^ (-(j : ℤ))) /
              (1 - (legendreSym p j : ℂ) * zetaC p ^ (-(j : ℤ)))‖) := by
        rw [← hnorm_P, norm_prod]
      _ = ∑ j ∈ Finset.Icc 1 n,
            Real.log ‖(1 + (legendreSym p j : ℂ) * zetaC p ^ (-(j : ℤ))) /
              (1 - (legendreSym p j : ℂ) * zetaC p ^ (-(j : ℤ)))‖ :=
        Real.log_prod hfactor_ne
      _ = ∑ j ∈ Finset.Icc 1 n, (legendreSym p j : ℝ) *
            (Real.log ‖1 - zetaC p ^ (-(2 * j : ℤ))‖ -
              2 * Real.log ‖1 - zetaC p ^ (-(j : ℤ))‖) :=
        Finset.sum_congr rfl fun j hj ↦ log_norm_quot_factor_eq hp hj
      _ = (∑ j ∈ Finset.Icc 1 n,
            (legendreSym p j : ℝ) * Real.log ‖1 - zetaC p ^ (-(2 * j : ℤ))‖) -
            2 * ∑ j ∈ Finset.Icc 1 n,
              (legendreSym p j : ℝ) * Real.log ‖1 - zetaC p ^ (-(j : ℤ))‖ := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      _ = (2 - legendreSym p 2 : ℝ) *
            (-∑ j ∈ Finset.Icc 1 n,
              (legendreSym p j : ℝ) * Real.log ‖1 - zetaC p ^ (-(j : ℤ))‖) := by
        rw [sum_legendreSym_mul_log_double hp]
        ring
      _ = ((2 - legendreSym p 2).toNat : ℝ) *
            ((realQuadClassNumber p : ℝ) *
              Real.log (posRealSqrtHom p
                (realQuadFundUnit p : QuadraticAlgebra ℚ (p : ℚ) 0))) := by
        have hpos_int : 0 ≤ 2 - legendreSym p 2 := by
          have hp2 : p ≠ 2 := by omega
          have h2ne : ((2 : ℤ) : ZMod p) ≠ 0 := by
            rw [show ((2 : ℤ) : ZMod p) = (2 : ℕ) by norm_cast, Ne, ZMod.natCast_eq_zero_iff]
            intro hdvd
            exact hp2 (((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left
              (Fact.out : p.Prime).ne_one)
          rcases legendreSym.eq_one_or_neg_one p h2ne with h | h <;> omega
        have htoNat : ((2 - legendreSym p 2).toNat : ℝ) = (2 - legendreSym p 2 : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hpos_int
        have hsum_log := realQuadClassNumber_mul_log_fundUnit_eq_sum_log_norm hp
        change _ = -∑ j ∈ Finset.Icc 1 n,
          (legendreSym p j : ℝ) * Real.log ‖1 - zetaC p ^ (-(j : ℤ))‖ at hsum_log
        rw [htoNat, ← hsum_log]
      _ = Real.log (posRealSqrtHom p (realQuadFundUnit p : QuadraticAlgebra ℚ (p : ℚ) 0) ^
            ((2 - legendreSym p 2).toNat * realQuadClassNumber p)) := by
        rw [Real.log_pow, Nat.cast_mul, mul_assoc]
      _ = Real.log ((realQuadAPrime p : ℝ) + (realQuadBPrime p : ℝ) * Real.sqrt (p : ℝ)) := by
        rw [posRealSqrtHom_realQuadFundUnit_pow_prime p]
  have hrhs_pos : 0 < (realQuadAPrime p : ℝ) + (realQuadBPrime p : ℝ) * Real.sqrt (p : ℝ) := by
    have ha : (0 : ℝ) < (realQuadAPrime p : ℝ) := by exact_mod_cast realQuadAPrime_pos hp
    have hb : (0 : ℝ) < (realQuadBPrime p : ℝ) := by exact_mod_cast realQuadBPrime_pos hp
    positivity
  have hR_eq : R = (realQuadAPrime p : ℝ) + (realQuadBPrime p : ℝ) * Real.sqrt (p : ℝ) :=
    Real.log_injOn_pos hR_pos hrhs_pos hlog_R
  change ∏ j ∈ Finset.Icc 1 n,
      ((1 + (legendreSym p j : ℂ) * zetaC p ^ (-(j : ℤ))) /
        (1 - (legendreSym p j : ℂ) * zetaC p ^ (-(j : ℤ)))) =
    (realQuadAPrime p : ℂ) + (realQuadBPrime p : ℂ) * (Real.sqrt p : ℂ)
  rw [hP_eq_R, hR_eq]
  push_cast
  rfl

/-! ### 4. Lemma 4.3 (`\label{a+-b}`, `\eqref{bp}`, `\eqref{ap}`) -/

private lemma prod_one_sub_zetaC_neg_two_mul {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    ∏ j ∈ Finset.Icc 1 ((p - 1) / 2), (1 - zetaC p ^ (-(2 * j : ℤ))) =
      (-1 : ℂ) ^ (((p - 1) / 2) / 2) *
        zetaC p ^ (-((((p - 1) / 2) * ((p - 1) / 2 + 1) / 2 : ℕ) : ℤ)) *
        (Real.sqrt p : ℂ) := by
  set n : ℕ := (p - 1) / 2
  have hn_eq : 2 * n + 1 = p := by omega
  have hζ : IsPrimitiveRoot (zetaC p) (2 * n + 1) := by
    rw [hn_eq]
    exact isPrimitiveRoot_zetaC
  have hgauss_sum : ∑ x ∈ Finset.range (2 * n + 1), zetaC p ^ (x ^ 2) = (Real.sqrt p : ℂ) := by
    have hq : ∑ x ∈ Finset.range p, zetaC p ^ (x ^ 2) = ZMod.quadGaussSum 1 p := by
      rw [ZMod.quadGaussSum_def]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [zetaC, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hn_eq, hq, ZMod.quadGaussSum_one_of_odd_eq_I_pow (Nat.odd_iff.mpr (by omega)),
      show (p - 1) / 2 % 2 = 0 by omega, pow_zero, one_mul]
  have hprod_diff : ∏ k ∈ Finset.Icc 1 n, (zetaC p ^ k - (zetaC p)⁻¹ ^ k) =
      (-1 : ℂ) ^ (n / 2) * (Real.sqrt p : ℂ) := by
    have h := hζ.sum_pow_sq_eq_prod_Icc
    rw [hgauss_sum] at h
    have hsq : (-1 : ℂ) ^ (n / 2) * (-1 : ℂ) ^ (n / 2) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    calc ∏ k ∈ Finset.Icc 1 n, (zetaC p ^ k - (zetaC p)⁻¹ ^ k)
      _ = 1 * ∏ k ∈ Finset.Icc 1 n, (zetaC p ^ k - (zetaC p)⁻¹ ^ k) := (one_mul _).symm
      _ = ((-1 : ℂ) ^ (n / 2) * (-1 : ℂ) ^ (n / 2)) *
            ∏ k ∈ Finset.Icc 1 n, (zetaC p ^ k - (zetaC p)⁻¹ ^ k) := by rw [hsq]
      _ = (-1 : ℂ) ^ (n / 2) *
            ((-1 : ℂ) ^ (n / 2) * ∏ k ∈ Finset.Icc 1 n, (zetaC p ^ k - (zetaC p)⁻¹ ^ k)) :=
          mul_assoc _ _ _
      _ = (-1 : ℂ) ^ (n / 2) * (Real.sqrt p : ℂ) := by rw [← h]
  have hfactor : ∏ j ∈ Finset.Icc 1 n, (1 - zetaC p ^ (-(2 * j : ℤ))) =
      (∏ j ∈ Finset.Icc 1 n, zetaC p ^ (-(j : ℤ))) *
        ∏ j ∈ Finset.Icc 1 n, (zetaC p ^ j - (zetaC p)⁻¹ ^ j) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [mul_sub, ← zetaC_zpow_natCast, ← zpow_add₀ (zetaC_ne_zero p), neg_add_cancel, zpow_zero,
      inv_pow, ← zetaC_zpow_neg, ← zpow_add₀ (zetaC_ne_zero p)]
    congr 2
    omega
  have hsum_id : ∑ j ∈ Finset.Icc 1 n, j = n * (n + 1) / 2 := by
    rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one]
    have h := Finset.sum_range_id (n + 1)
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n + 1)] at h
    simpa [Nat.add_sub_cancel, mul_comm] using h
  have hprod_zpow : ∏ j ∈ Finset.Icc 1 n, zetaC p ^ (-(j : ℤ)) =
      zetaC p ^ (-((n * (n + 1) / 2 : ℕ) : ℤ)) := by
    simp_rw [zetaC_zpow_neg, ← inv_pow]
    rw [Finset.prod_pow_eq_pow_sum, hsum_id, inv_pow, ← zetaC_zpow_neg]
  rw [hfactor, hprod_zpow, hprod_diff]
  ring

private lemma prod_one_add_mul_prod_one_sub {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    (∏ j ∈ Finset.Icc 1 ((p - 1) / 2),
        (1 + (legendreSym p j : ℂ) * zetaC p ^ (-(j : ℤ)))) *
      (∏ j ∈ Finset.Icc 1 ((p - 1) / 2),
        (1 - (legendreSym p j : ℂ) * zetaC p ^ (-(j : ℤ)))) =
      (-1 : ℂ) ^ (((p - 1) / 2) / 2) *
        zetaC p ^ (-((((p - 1) / 2) * ((p - 1) / 2 + 1) / 2 : ℕ) : ℤ)) *
        (Real.sqrt p : ℂ) := by
  rw [← Finset.prod_mul_distrib]
  have hprod_eq : ∏ j ∈ Finset.Icc 1 ((p - 1) / 2),
      ((1 + (legendreSym p j : ℂ) * zetaC p ^ (-(j : ℤ))) *
        (1 - (legendreSym p j : ℂ) * zetaC p ^ (-(j : ℤ)))) =
      ∏ j ∈ Finset.Icc 1 ((p - 1) / 2), (1 - zetaC p ^ (-(2 * j : ℤ))) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hleg2 := legendreSym_sq_complex_of_Icc hj
    have hz2 : zetaC p ^ (-(2 * j : ℤ)) = (zetaC p ^ (-(j : ℤ))) ^ 2 := by
      rw [show -(2 * (j : ℤ)) = (-(j : ℤ)) * (2 : ℕ) by ring, zpow_mul, zpow_natCast]
    rw [hz2]
    linear_combination -(zetaC p ^ (-(j : ℤ))) ^ 2 * hleg2
  rw [hprod_eq]
  exact prod_one_sub_zetaC_neg_two_mul hp

/-- **Lemma 4.3 (`\label{a+-b}`, positive sign with `ζ^{-j}`)**:
`∏_{j=1}^{(p-1)/2} (1 + (j/p) ζ^{-j})^2 = (-1)^{n/2} ζ^{-n(n+1)/2} (b_p' p + a_p' √p)`. -/
theorem lemma_4_3_pos_neg {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    ∏ j ∈ Finset.Icc 1 ((p - 1) / 2),
        (1 + (legendreSym p j : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I / (p : ℂ)) ^ (-(j : ℤ))) ^ 2 =
      (-1 : ℂ) ^ (((p - 1) / 2) / 2) *
        Complex.exp (2 * Real.pi * Complex.I / (p : ℂ)) ^
          (-((((p - 1) / 2) * ((p - 1) / 2 + 1) / 2 : ℕ) : ℤ)) *
        ((realQuadBPrime p : ℂ) * (p : ℂ) +
          (realQuadAPrime p : ℂ) * (Real.sqrt p : ℂ)) := by
  set n : ℕ := (p - 1) / 2
  set A : ℂ := ∏ j ∈ Finset.Icc 1 n, (1 + (legendreSym p j : ℂ) * zetaC p ^ (-(j : ℤ)))
  set B : ℂ := ∏ j ∈ Finset.Icc 1 n, (1 - (legendreSym p j : ℂ) * zetaC p ^ (-(j : ℤ)))
  have hB_ne : B ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj ↦
    one_sub_legendre_zetaC_neg_ne_zero hp hj
  have hdiv : A / B = (realQuadAPrime p : ℂ) + (realQuadBPrime p : ℂ) * (Real.sqrt p : ℂ) := by
    rw [← Finset.prod_div_distrib]
    exact prod_one_add_div_one_sub_legendre_eq hp
  have hmul : A * B = (-1 : ℂ) ^ (n / 2) * zetaC p ^ (-((n * (n + 1) / 2 : ℕ) : ℤ)) *
      (Real.sqrt p : ℂ) :=
    prod_one_add_mul_prod_one_sub hp
  have hsq_sqrt : (Real.sqrt (p : ℝ) : ℂ) * (Real.sqrt (p : ℝ) : ℂ) = (p : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast]
  rw [Finset.prod_pow]
  change A ^ 2 = _
  have hA2 : A ^ 2 = (A * B) * (A / B) := by
    field_simp [hB_ne]
  rw [hA2, hmul, hdiv]
  change (-1 : ℂ) ^ (n / 2) * zetaC p ^ (-((n * (n + 1) / 2 : ℕ) : ℤ)) * (Real.sqrt p : ℂ) *
      ((realQuadAPrime p : ℂ) + (realQuadBPrime p : ℂ) * (Real.sqrt p : ℂ)) =
    (-1 : ℂ) ^ (n / 2) * zetaC p ^ (-((n * (n + 1) / 2 : ℕ) : ℤ)) *
      ((realQuadBPrime p : ℂ) * (p : ℂ) + (realQuadAPrime p : ℂ) * (Real.sqrt p : ℂ))
  linear_combination (-1 : ℂ) ^ (n / 2) * zetaC p ^ (-((n * (n + 1) / 2 : ℕ) : ℤ)) *
    (realQuadBPrime p : ℂ) * hsq_sqrt

/-- **Lemma 4.3 (`\label{a+-b}`, negative sign with `ζ^{-j}`)**:
`∏_{j=1}^{(p-1)/2} (1 - (j/p) ζ^{-j})^2 = (-1)^{n/2} ζ^{-n(n+1)/2} (b_p' p - a_p' √p)`. -/
theorem lemma_4_3_neg_neg {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    ∏ j ∈ Finset.Icc 1 ((p - 1) / 2),
        (1 - (legendreSym p j : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I / (p : ℂ)) ^ (-(j : ℤ))) ^ 2 =
      (-1 : ℂ) ^ (((p - 1) / 2) / 2) *
        Complex.exp (2 * Real.pi * Complex.I / (p : ℂ)) ^
          (-((((p - 1) / 2) * ((p - 1) / 2 + 1) / 2 : ℕ) : ℤ)) *
        ((realQuadBPrime p : ℂ) * (p : ℂ) -
          (realQuadAPrime p : ℂ) * (Real.sqrt p : ℂ)) := by
  set n : ℕ := (p - 1) / 2
  set A : ℂ := ∏ j ∈ Finset.Icc 1 n, (1 + (legendreSym p j : ℂ) * zetaC p ^ (-(j : ℤ)))
  set B : ℂ := ∏ j ∈ Finset.Icc 1 n, (1 - (legendreSym p j : ℂ) * zetaC p ^ (-(j : ℤ)))
  have hB_ne : B ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj ↦
    one_sub_legendre_zetaC_neg_ne_zero hp hj
  have hdiv : A / B = (realQuadAPrime p : ℂ) + (realQuadBPrime p : ℂ) * (Real.sqrt p : ℂ) := by
    rw [← Finset.prod_div_distrib]
    exact prod_one_add_div_one_sub_legendre_eq hp
  have hmul : A * B = (-1 : ℂ) ^ (n / 2) * zetaC p ^ (-((n * (n + 1) / 2 : ℕ) : ℤ)) *
      (Real.sqrt p : ℂ) :=
    prod_one_add_mul_prod_one_sub hp
  have hsq_sqrt : (Real.sqrt (p : ℝ) : ℂ) * (Real.sqrt (p : ℝ) : ℂ) = (p : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast]
  have hpell_c : (p : ℂ) * (realQuadBPrime p : ℂ) ^ 2 - (realQuadAPrime p : ℂ) ^ 2 = 1 := by
    exact_mod_cast realQuadAPrime_sq_sub_mul_bPrime_sq hp
  have hinv : ((realQuadAPrime p : ℂ) + (realQuadBPrime p : ℂ) * (Real.sqrt p : ℂ)) *
      ((realQuadBPrime p : ℂ) * (Real.sqrt p : ℂ) - (realQuadAPrime p : ℂ)) = 1 := by
    linear_combination hpell_c + (realQuadBPrime p : ℂ) ^ 2 * hsq_sqrt
  have hB2_aux : B ^ 2 = (A * B) *
      ((realQuadBPrime p : ℂ) * (Real.sqrt p : ℂ) - (realQuadAPrime p : ℂ)) := by
    have hA : A = B * ((realQuadAPrime p : ℂ) + (realQuadBPrime p : ℂ) * (Real.sqrt p : ℂ)) :=
      ((div_eq_iff hB_ne).mp hdiv).trans (mul_comm _ B)
    calc B ^ 2
      _ = (B * A) *
            ((realQuadBPrime p : ℂ) * (Real.sqrt p : ℂ) - (realQuadAPrime p : ℂ)) := by
        rw [hA]
        linear_combination B ^ 2 * hinv.symm
      _ = (A * B) *
            ((realQuadBPrime p : ℂ) * (Real.sqrt p : ℂ) - (realQuadAPrime p : ℂ)) := by ring
  rw [Finset.prod_pow]
  change B ^ 2 = _
  rw [hB2_aux, hmul]
  change (-1 : ℂ) ^ (n / 2) * zetaC p ^ (-((n * (n + 1) / 2 : ℕ) : ℤ)) * (Real.sqrt p : ℂ) *
      ((realQuadBPrime p : ℂ) * (Real.sqrt p : ℂ) - (realQuadAPrime p : ℂ)) =
    (-1 : ℂ) ^ (n / 2) * zetaC p ^ (-((n * (n + 1) / 2 : ℕ) : ℤ)) *
      ((realQuadBPrime p : ℂ) * (p : ℂ) - (realQuadAPrime p : ℂ) * (Real.sqrt p : ℂ))
  linear_combination (-1 : ℂ) ^ (n / 2) * zetaC p ^ (-((n * (n + 1) / 2 : ℕ) : ℤ)) *
    (realQuadBPrime p : ℂ) * hsq_sqrt

private lemma conj_lemma_4_3_pos {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    ∏ j ∈ Finset.Icc 1 ((p - 1) / 2),
        (1 + (legendreSym p j : ℂ) * zetaC p ^ j) ^ 2 =
      (-1 : ℂ) ^ (((p - 1) / 2) / 2) *
        zetaC p ^ (((p - 1) / 2) * ((p - 1) / 2 + 1) / 2) *
        ((realQuadBPrime p : ℂ) * (p : ℂ) +
          (realQuadAPrime p : ℂ) * (Real.sqrt p : ℂ)) := by
  have h := congrArg (starRingEnd ℂ) (lemma_4_3_pos_neg hp)
  change starRingEnd ℂ (∏ j ∈ Finset.Icc 1 ((p - 1) / 2),
      (1 + (legendreSym p j : ℂ) * zetaC p ^ (-(j : ℤ))) ^ 2) =
    starRingEnd ℂ ((-1 : ℂ) ^ (((p - 1) / 2) / 2) *
      zetaC p ^ (-((((p - 1) / 2) * ((p - 1) / 2 + 1) / 2 : ℕ) : ℤ)) *
      ((realQuadBPrime p : ℂ) * (p : ℂ) +
        (realQuadAPrime p : ℂ) * (Real.sqrt p : ℂ))) at h
  simp only [map_prod, map_pow, map_add, map_mul, map_one, map_neg, map_natCast,
    conj_zetaC_zpow, neg_neg, zpow_natCast, map_ratCast, Complex.conj_ofReal, map_intCast] at h
  exact h

private lemma conj_lemma_4_3_neg {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    ∏ j ∈ Finset.Icc 1 ((p - 1) / 2),
        (1 - (legendreSym p j : ℂ) * zetaC p ^ j) ^ 2 =
      (-1 : ℂ) ^ (((p - 1) / 2) / 2) *
        zetaC p ^ (((p - 1) / 2) * ((p - 1) / 2 + 1) / 2) *
        ((realQuadBPrime p : ℂ) * (p : ℂ) -
          (realQuadAPrime p : ℂ) * (Real.sqrt p : ℂ)) := by
  have h := congrArg (starRingEnd ℂ) (lemma_4_3_neg_neg hp)
  change starRingEnd ℂ (∏ j ∈ Finset.Icc 1 ((p - 1) / 2),
      (1 - (legendreSym p j : ℂ) * zetaC p ^ (-(j : ℤ))) ^ 2) =
    starRingEnd ℂ ((-1 : ℂ) ^ (((p - 1) / 2) / 2) *
      zetaC p ^ (-((((p - 1) / 2) * ((p - 1) / 2 + 1) / 2 : ℕ) : ℤ)) *
      ((realQuadBPrime p : ℂ) * (p : ℂ) -
        (realQuadAPrime p : ℂ) * (Real.sqrt p : ℂ))) at h
  simp only [map_prod, map_pow, map_sub, map_mul, map_one, map_neg, map_natCast,
    conj_zetaC_zpow, neg_neg, zpow_natCast, map_ratCast, Complex.conj_ofReal, map_intCast] at h
  exact h

/-- **Equation `\eqref{bp}` of Lemma 4.3**:
`(1/2) * (∏ (1 + (j/p) ζ^j)^2 + ∏ (1 - (j/p) ζ^j)^2) = (-1)^{n/2} ζ^{n(n+1)/2} (b_p' p)`. -/
theorem lemma_4_3_sum_half {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    (2 : ℂ)⁻¹ *
        (∏ j ∈ Finset.Icc 1 ((p - 1) / 2),
            (1 + (legendreSym p j : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I / (p : ℂ)) ^ j) ^ 2 +
          ∏ j ∈ Finset.Icc 1 ((p - 1) / 2),
            (1 - (legendreSym p j : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I / (p : ℂ)) ^ j) ^ 2) =
      (-1 : ℂ) ^ (((p - 1) / 2) / 2) *
        Complex.exp (2 * Real.pi * Complex.I / (p : ℂ)) ^
          (((p - 1) / 2) * ((p - 1) / 2 + 1) / 2) *
        ((realQuadBPrime p : ℂ) * (p : ℂ)) := by
  change (2 : ℂ)⁻¹ *
      (∏ j ∈ Finset.Icc 1 ((p - 1) / 2), (1 + (legendreSym p j : ℂ) * zetaC p ^ j) ^ 2 +
        ∏ j ∈ Finset.Icc 1 ((p - 1) / 2), (1 - (legendreSym p j : ℂ) * zetaC p ^ j) ^ 2) = _
  rw [conj_lemma_4_3_pos hp, conj_lemma_4_3_neg hp]
  change (2 : ℂ)⁻¹ * _ =
    (-1 : ℂ) ^ (((p - 1) / 2) / 2) * zetaC p ^ (((p - 1) / 2) * ((p - 1) / 2 + 1) / 2) *
      ((realQuadBPrime p : ℂ) * (p : ℂ))
  ring

/-- **Equation `\eqref{ap}` of Lemma 4.3**:
`(1/2) * (∏ (1 + (j/p) ζ^j)^2 - ∏ (1 - (j/p) ζ^j)^2) = (-1)^{n/2} ζ^{n(n+1)/2} (a_p' √p)`. -/
theorem lemma_4_3_sub_half {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    (2 : ℂ)⁻¹ *
        (∏ j ∈ Finset.Icc 1 ((p - 1) / 2),
            (1 + (legendreSym p j : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I / (p : ℂ)) ^ j) ^ 2 -
          ∏ j ∈ Finset.Icc 1 ((p - 1) / 2),
            (1 - (legendreSym p j : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I / (p : ℂ)) ^ j) ^ 2) =
      (-1 : ℂ) ^ (((p - 1) / 2) / 2) *
        Complex.exp (2 * Real.pi * Complex.I / (p : ℂ)) ^
          (((p - 1) / 2) * ((p - 1) / 2 + 1) / 2) *
        ((realQuadAPrime p : ℂ) * (Real.sqrt p : ℂ)) := by
  change (2 : ℂ)⁻¹ *
      (∏ j ∈ Finset.Icc 1 ((p - 1) / 2), (1 + (legendreSym p j : ℂ) * zetaC p ^ j) ^ 2 -
        ∏ j ∈ Finset.Icc 1 ((p - 1) / 2), (1 - (legendreSym p j : ℂ) * zetaC p ^ j) ^ 2) = _
  rw [conj_lemma_4_3_pos hp, conj_lemma_4_3_neg hp]
  change (2 : ℂ)⁻¹ * _ =
    (-1 : ℂ) ^ (((p - 1) / 2) / 2) * zetaC p ^ (((p - 1) / 2) * ((p - 1) / 2 + 1) / 2) *
      ((realQuadAPrime p : ℂ) * (Real.sqrt p : ℂ))
  ring

end Papers.arxiv_2408_07034
