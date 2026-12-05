module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Blanes, Fernando Casas, Cesáreo
   González, Mechthild Thalhammer, "Symmetric-conjugate splitting methods for evolution
   equations of parabolic type", arXiv:2401.04196, https://arxiv.org/abs/2401.04196v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sergio Blanes, Fernando Casas, Cesáreo González,
and Mechthild Thalhammer, "Symmetric-conjugate splitting methods for evolution equations of
parabolic type", arXiv:2401.04196 (v1), https://arxiv.org/abs/2401.04196v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2401_04196/README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2401_04196.FourierModel

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Fourier Spectral Collocation Discretization and Ground-State Benchmark Matrices

Formalization of the one-dimensional quartic double-well ground-state test problem
(`\label{eq:TestProblem1}` in `arXiv:2401.04196v1`), its shifted Gaussian initial profile, uniform
periodic grid, unitary discrete Fourier collocation basis, symmetric Fourier spectral Laplace
matrix, and the benchmark operators `testProblemMatrixA` and `testProblemMatrixB` with strictly
negative eigenvalues and non-commuting structure, proved under standard Lean axioms.

## Main declarations

- `quarticDoubleWellPotential`, `quarticDoubleWellPotential_def`,
  `quarticDoubleWellPotential_eq_sq`, `quarticDoubleWellPotential_nonneg`,
  `quarticDoubleWellPotential_pos_of_rat`.
- `testProblemInitialState`, `testProblemInitialState_def`, `testProblemInitialState_pos`,
  `integral_sq_testProblemInitialState`.
- `periodicGridPoint`, `periodicGridPoint_def`, `periodicGridPoint_apply`,
  `quarticDoubleWellPotential_periodicGridPoint_pos`.
- `fourierCenteredMode`, `fourierCenteredMode_def`, `fourierCenteredMode_apply`.
- `fourierLaplaceMatrix`, `fourierLaplaceMatrix_def`, `fourierCollocationUnitary`,
  `fourierCollocationUnitary_def`, `fourierCollocationUnitary_mem_unitaryGroup`,
  `fourierLaplaceMatrix_eq_spectral`, `isSymm_fourierLaplaceMatrix`,
  `neg_fourierLaplaceMatrix_dotProduct_mulVec`, `posSemidef_neg_fourierLaplaceMatrix`.
- `testProblemMatrixA`, `testProblemMatrixA_def`, `isSymm_testProblemMatrixA`,
  `posSemidef_neg_testProblemMatrixA`.
- `testProblemMatrixB`, `testProblemMatrixB_def`, `isSymm_testProblemMatrixB`,
  `posDef_neg_testProblemMatrixB`.
- `isSymm_testProblemMatrixA_add_testProblemMatrixB`,
  `isHermitian_testProblemMatrixA_add_testProblemMatrixB`,
  `posDef_neg_testProblemMatrixA_add_testProblemMatrixB`,
  `eigenvalues_testProblemMatrixA_add_testProblemMatrixB_neg`,
  `testProblemMatrixA_mul_testProblemMatrixB_ne`.

## Source correspondence

- `arXiv:2401.04196v1` (`CCParabolic.tex`): Section 2 (Fourier series truncation and trapezoidal
  quadrature on periodic grids, lines 422–430) and Section 4 (`\label{eq:TestProblem1}`, quartic
  double-well potential, shifted Gaussian initial state, and Fourier spectral collocation matrices,
  lines 780–799).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_04196

open MeasureTheory
open scoped Matrix

/-- The quartic double-well potential $V(x) = 5 - \frac{1}{2} x^2 + \frac{1}{80} x^4$ for the
one-dimensional ground-state test problem. -/
@[expose] noncomputable def quarticDoubleWellPotential (x : ℝ) : ℝ :=
  5 - (1 / 2 : ℝ) * x ^ 2 + (1 / 80 : ℝ) * x ^ 4

/-- Unfolding identity for `quarticDoubleWellPotential`. -/
theorem quarticDoubleWellPotential_def (x : ℝ) :
    quarticDoubleWellPotential x = 5 - (1 / 2 : ℝ) * x ^ 2 + (1 / 80 : ℝ) * x ^ 4 := rfl

/-- Exact square factorization $V(x) = \frac{1}{80} (x^2 - 20)^2$ of
`quarticDoubleWellPotential`. -/
theorem quarticDoubleWellPotential_eq_sq (x : ℝ) :
    quarticDoubleWellPotential x = (1 / 80 : ℝ) * (x ^ 2 - 20) ^ 2 := by
  rw [quarticDoubleWellPotential_def]; ring

/-- The quartic double-well potential takes non-negative values everywhere on $\mathbb{R}$. -/
theorem quarticDoubleWellPotential_nonneg (x : ℝ) : 0 ≤ quarticDoubleWellPotential x := by
  rw [quarticDoubleWellPotential_eq_sq]; positivity

/-- At every rational coordinate $q \in \mathbb{Q}$, `quarticDoubleWellPotential` is strictly
positive because $\sqrt{20} = 2\sqrt{5}$ is irrational. -/
theorem quarticDoubleWellPotential_pos_of_rat (q : ℚ) :
    0 < quarticDoubleWellPotential (q : ℝ) := by
  rw [quarticDoubleWellPotential_eq_sq]
  have hne_real : (q : ℝ) ^ 2 - 20 ≠ 0 := by
    intro hzero
    have hsq_rat : q ^ 2 = (20 : ℚ) := by exact_mod_cast sub_eq_zero.mp hzero
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
    have hdiv : ((q.num : ℚ) / (q.den : ℚ)) ^ 2 = 20 := by rwa [q.num_div_den]
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hden_ne)] at hdiv
    have hint : q.num ^ 2 = 20 * (q.den : ℤ) ^ 2 := by exact_mod_cast hdiv
    have hnat : q.num.natAbs ^ 2 = 20 * q.den ^ 2 := by
      have habs : ((q.num.natAbs ^ 2 : ℕ) : ℤ) = ((20 * q.den ^ 2 : ℕ) : ℤ) := by
        push_cast; rwa [sq_abs]
      exact Int.ofNat.inj habs
    have hprime5 : Nat.Prime 5 := by decide
    obtain ⟨k, hk⟩ := hprime5.dvd_of_dvd_pow (⟨4 * q.den ^ 2, by omega⟩ : 5 ∣ q.num.natAbs ^ 2)
    rw [hk, mul_pow] at hnat
    have hdvd_four_den : 5 ∣ 4 * q.den ^ 2 := ⟨k ^ 2, by omega⟩
    have hdvd_den : 5 ∣ q.den := hprime5.dvd_of_dvd_pow
      ((by decide : Nat.Coprime 5 4).dvd_of_dvd_mul_left hdvd_four_den)
    have hdvd_gcd : 5 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd ⟨k, hk⟩ hdvd_den
    rw [q.reduced] at hdvd_gcd; omega
  exact mul_pos (by norm_num) (sq_pos_of_ne_zero hne_real)

/-- Shifted Gaussian initial state $U_0(x) = \pi^{-1/4} \exp(-(x - 1)^2 / 2)$ for the
one-dimensional ground-state test problem. -/
@[expose] noncomputable def testProblemInitialState (x : ℝ) : ℝ :=
  Real.pi ^ (-(1 / 4 : ℝ)) * Real.exp (-(x - 1) ^ 2 / 2)

/-- Unfolding identity for `testProblemInitialState`. -/
theorem testProblemInitialState_def (x : ℝ) :
    testProblemInitialState x = Real.pi ^ (-(1 / 4 : ℝ)) * Real.exp (-(x - 1) ^ 2 / 2) := rfl

/-- The Gaussian initial state `testProblemInitialState` is strictly positive everywhere on
$\mathbb{R}$. -/
theorem testProblemInitialState_pos (x : ℝ) : 0 < testProblemInitialState x :=
  mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.exp_pos _)

/-- The Gaussian initial state `testProblemInitialState` has unit $L^2(\mathbb{R})$ norm
$\int_{\mathbb{R}} U_0(x)^2 \, \mathrm{d}x = 1$. -/
theorem integral_sq_testProblemInitialState :
    (∫ x : ℝ, (testProblemInitialState x) ^ 2) = 1 := by
  have hsq : ∀ x : ℝ, (testProblemInitialState x) ^ 2 =
      Real.pi ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 : ℝ) * (x - 1) ^ 2) := fun x ↦ by
    rw [testProblemInitialState_def, mul_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul Real.pi_pos.le, sq (Real.exp _), ← Real.exp_add]
    congr 1; · congr 1; norm_num
    · congr 1; ring
  simp_rw [hsq]
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub_right_eq_self (fun y : ℝ ↦ Real.exp (-(1 : ℝ) * y ^ 2)) 1,
    integral_gaussian 1, div_one, Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]
  norm_num

/-- Uniform periodic spatial grid point $x_k = -a + 2 a k / M$ on $[-a, a)$ for $k \in
\{0, \dots, M - 1\}$. -/
@[expose] noncomputable def periodicGridPoint (a : ℝ) (M : ℕ) (k : Fin M) : ℝ :=
  -a + 2 * a * (k.val : ℝ) / (M : ℝ)

/-- Function-level unfolding identity for `periodicGridPoint`. -/
theorem periodicGridPoint_def (a : ℝ) (M : ℕ) :
    periodicGridPoint a M = fun k ↦ -a + 2 * a * (k.val : ℝ) / (M : ℝ) := rfl

@[simp, grind =]
theorem periodicGridPoint_apply (a : ℝ) (M : ℕ) (k : Fin M) :
    periodicGridPoint a M k = -a + 2 * a * (k.val : ℝ) / (M : ℝ) := rfl

/-- On any grid with rational half-width $q \in \mathbb{Q}$, the quartic double-well potential is
strictly positive at every grid node `periodicGridPoint (q : ℝ) M k`. -/
theorem quarticDoubleWellPotential_periodicGridPoint_pos (q : ℚ) (M : ℕ) (k : Fin M) :
    0 < quarticDoubleWellPotential (periodicGridPoint (q : ℝ) M k) := by
  rw [show periodicGridPoint (q : ℝ) M k = ((-q + 2 * q * (k.val : ℚ) / (M : ℚ) : ℚ) : ℝ) by
    rw [periodicGridPoint_apply]; push_cast; rfl]
  exact quarticDoubleWellPotential_pos_of_rat _

/-- Centered 1D Fourier integer wave-number $m_r = r - \lfloor M / 2 \rfloor \in \mathbb{Z}$
for $r \in \{0, \dots, M - 1\}$. -/
@[expose] def fourierCenteredMode (M : ℕ) (r : Fin M) : ℤ :=
  (r.val : ℤ) - ((M / 2 : ℕ) : ℤ)

/-- Function-level unfolding identity for `fourierCenteredMode`. -/
theorem fourierCenteredMode_def (M : ℕ) :
    fourierCenteredMode M = fun r ↦ (r.val : ℤ) - ((M / 2 : ℕ) : ℤ) := rfl

@[simp, grind =]
theorem fourierCenteredMode_apply (M : ℕ) (r : Fin M) :
    fourierCenteredMode M r = (r.val : ℤ) - ((M / 2 : ℕ) : ℤ) := rfl

/-- One-dimensional real symmetric Fourier spectral collocation Laplace matrix on $M$ uniform
nodes over $[-a, a]$. -/
@[expose] noncomputable def fourierLaplaceMatrix (a : ℝ) (M : ℕ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun j ℓ ↦
    (M : ℝ)⁻¹ * ∑ r : Fin M,
      laplaceEigenvalue 1 a (fun _ ↦ fourierCenteredMode M r) *
        Real.cos (2 * Real.pi * (fourierCenteredMode M r : ℝ) *
          ((j.val : ℝ) - (ℓ.val : ℝ)) / (M : ℝ))

/-- Unfolding identity for `fourierLaplaceMatrix`. -/
theorem fourierLaplaceMatrix_def (a : ℝ) (M : ℕ) :
    fourierLaplaceMatrix a M =
      Matrix.of fun j ℓ ↦
        (M : ℝ)⁻¹ * ∑ r : Fin M,
          laplaceEigenvalue 1 a (fun _ ↦ fourierCenteredMode M r) *
            Real.cos (2 * Real.pi * (fourierCenteredMode M r : ℝ) *
              ((j.val : ℝ) - (ℓ.val : ℝ)) / (M : ℝ)) := rfl

/-- Unitary discrete Fourier collocation basis matrix $F \in \mathbb{C}^{M \times M}$ with entries
$F_{j, r} = M^{-1/2} \exp(2 \pi i m_r j / M)$. -/
@[expose] noncomputable def fourierCollocationUnitary (M : ℕ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun j r ↦
    ((Real.sqrt (M : ℝ) : ℂ)⁻¹) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (fourierCenteredMode M r : ℂ) * (j.val : ℂ) / (M : ℂ))

/-- Unfolding identity for `fourierCollocationUnitary`. -/
theorem fourierCollocationUnitary_def (M : ℕ) :
    fourierCollocationUnitary M =
      Matrix.of fun j r ↦
        ((Real.sqrt (M : ℝ) : ℂ)⁻¹) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            (fourierCenteredMode M r : ℂ) * (j.val : ℂ) / (M : ℂ)) := rfl

/-- For every positive grid size $M > 0$, `fourierCollocationUnitary M` belongs to the unitary
group `Matrix.unitaryGroup (Fin M) ℂ`. -/
theorem fourierCollocationUnitary_mem_unitaryGroup (M : ℕ) [NeZero M] :
    fourierCollocationUnitary M ∈ Matrix.unitaryGroup (Fin M) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hM_c : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM_real.ne'
  have hpref : ((Real.sqrt (M : ℝ) : ℂ)⁻¹) * ((Real.sqrt (M : ℝ) : ℂ)⁻¹) = (M : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hM_real.le, Complex.ofReal_natCast]
  ext r s
  rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply]
  let k : ℤ := (s.val : ℤ) - (r.val : ℤ)
  let z : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (M : ℂ))
  have hterm : ∀ j : Fin M,
      (fourierCollocationUnitary M)ᴴ r j * fourierCollocationUnitary M j s =
        (M : ℂ)⁻¹ * z ^ j.val := fun j ↦ by
    simp only [fourierCollocationUnitary_def, Matrix.conjTranspose_apply, Matrix.of_apply,
      star_mul', Complex.star_def, ← Complex.exp_conj]
    have hconj_pref :
        (starRingEnd ℂ) ((Real.sqrt (M : ℝ) : ℂ)⁻¹) = (Real.sqrt (M : ℝ) : ℂ)⁻¹ := by
      rw [map_inv₀, Complex.conj_ofReal]
    rw [hconj_pref, mul_mul_mul_comm, hpref, ← Complex.exp_add]
    congr 1; rw [← Complex.exp_nat_mul]; congr 1
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast,
      fourierCenteredMode_apply, Int.cast_sub, Int.cast_natCast, k]
    rw [map_sub, map_natCast, map_natCast]
    ring
  simp_rw [hterm, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j ↦ z ^ j) M]
  by_cases hrs : r = s
  · subst hrs; simp [z, k, inv_mul_cancel₀ hM_c]
  · simp only [hrs, ↓reduceIte]
    have hz_pow : z ^ M = 1 := by
      dsimp [z]
      rw [← Complex.exp_nat_mul,
        show (M : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (M : ℂ)) =
          (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by rw [mul_div_cancel₀ _ hM_c]; ring,
        Complex.exp_int_mul_two_pi_mul_I]
    have hz_ne : z - 1 ≠ 0 := by
      intro hz0
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp hz0)
      have hc_ne : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hk_eq_c : (k : ℂ) = ((n * (M : ℤ) : ℤ) : ℂ) := by
        have h1 : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) =
            (2 * (Real.pi : ℂ) * Complex.I) * ((n : ℂ) * (M : ℂ)) := by
          rw [div_eq_iff hM_c] at hn; linear_combination hn
        exact_mod_cast mul_left_cancel₀ hc_ne h1
      have hk_eq : k = n * (M : ℤ) := Int.cast_inj.mp hk_eq_c
      have hk_ne : k ≠ 0 := sub_ne_zero.mpr (Int.ofNat_inj.not.mpr (Fin.val_ne_of_ne (Ne.symm hrs)))
      rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
      · have : n * (M : ℤ) ≤ (-1) * (M : ℤ) :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        dsimp [k] at hk_eq; omega
      · exact hk_ne (by simpa using hk_eq)
      · have : 1 * (M : ℤ) ≤ n * (M : ℤ) :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        dsimp [k] at hk_eq; omega
    have hsum0 : ∑ i ∈ Finset.range M, z ^ i = 0 :=
      (mul_eq_zero.mp (by rw [mul_geom_sum, hz_pow, sub_self])).resolve_left hz_ne
    rw [hsum0, mul_zero]

private def fourierModeReflect (M : ℕ) [NeZero M] : Equiv.Perm (Fin M) :=
  have hM : 0 < M := NeZero.pos M
  { toFun := fun r ↦
      if M % 2 = 0 then if _h0 : r.val = 0 then r else ⟨M - r.val, by omega⟩
      else ⟨M - 1 - r.val, by omega⟩
    invFun := fun r ↦
      if M % 2 = 0 then if _h0 : r.val = 0 then r else ⟨M - r.val, by omega⟩
      else ⟨M - 1 - r.val, by omega⟩
    left_inv := fun r ↦ by
      have hr_lt : r.val < M := r.isLt
      ext; dsimp only
      by_cases hev : M % 2 = 0 <;> by_cases hr0 : r.val = 0
      · simp [hev, hr0]
      · simp only [hev, hr0, ↓reduceIte, ↓reduceDIte]
        have hnz : M - r.val ≠ 0 := by omega
        simp only [hnz, ↓reduceDIte]; omega
      · simp [hev]; omega
      · simp [hev]; omega
    right_inv := fun r ↦ by
      have hr_lt : r.val < M := r.isLt
      ext; dsimp only
      by_cases hev : M % 2 = 0 <;> by_cases hr0 : r.val = 0
      · simp [hev, hr0]
      · simp only [hev, hr0, ↓reduceIte, ↓reduceDIte]
        have hnz : M - r.val ≠ 0 := by omega
        simp only [hnz, ↓reduceDIte]; omega
      · simp [hev]; omega
      · simp [hev]; omega }

/-- Spectral factorization of `fourierLaplaceMatrix a M` over `ℂ` in the unitary discrete Fourier
collocation basis `fourierCollocationUnitary M` with diagonal entries `laplaceEigenvalue 1 a`. -/
theorem fourierLaplaceMatrix_eq_spectral (a : ℝ) (M : ℕ) [NeZero M] :
    (fourierLaplaceMatrix a M).map Complex.ofReal =
      fourierCollocationUnitary M *
        (Matrix.diagonal fun r : Fin M ↦
          laplaceEigenvalue 1 a (fun _ ↦ fourierCenteredMode M r)).map Complex.ofReal *
        (fourierCollocationUnitary M)ᴴ := by
  have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hpref : ((Real.sqrt (M : ℝ) : ℂ)⁻¹) * ((Real.sqrt (M : ℝ) : ℂ)⁻¹) =
      (((M : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hM_real.le, Complex.ofReal_inv]
  rw [Matrix.diagonal_map Complex.ofReal_zero]
  ext j ℓ
  rw [Matrix.map_apply, fourierLaplaceMatrix_def, Matrix.of_apply, Matrix.mul_apply]
  let θ : Fin M → ℝ := fun r ↦
    2 * Real.pi * (fourierCenteredMode M r : ℝ) * ((j.val : ℝ) - (ℓ.val : ℝ)) / (M : ℝ)
  let lam : Fin M → ℝ := fun r ↦ laplaceEigenvalue 1 a (fun _ ↦ fourierCenteredMode M r)
  have hterm : ∀ r : Fin M,
      (fourierCollocationUnitary M * Matrix.diagonal fun m ↦ (lam m : ℂ)) j r *
        (fourierCollocationUnitary M)ᴴ r ℓ =
        (((M : ℝ)⁻¹ : ℝ) : ℂ) *
          ((lam r : ℂ) * ((Real.cos (θ r) : ℂ) + (Real.sin (θ r) : ℂ) * Complex.I)) := fun r ↦ by
    rw [Matrix.mul_diagonal]
    simp only [fourierCollocationUnitary_def, Matrix.conjTranspose_apply, Matrix.of_apply,
      star_mul', Complex.star_def, ← Complex.exp_conj]
    have hconj_pref :
        (starRingEnd ℂ) ((Real.sqrt (M : ℝ) : ℂ)⁻¹) = (Real.sqrt (M : ℝ) : ℂ)⁻¹ := by
      rw [map_inv₀, Complex.conj_ofReal]
    have hexp :
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            (fourierCenteredMode M r : ℂ) * (j.val : ℂ) / (M : ℂ)) *
          Complex.exp ((starRingEnd ℂ) (2 * (Real.pi : ℂ) * Complex.I *
            (fourierCenteredMode M r : ℂ) * (ℓ.val : ℂ) / (M : ℂ))) =
          (Real.cos (θ r) : ℂ) + (Real.sin (θ r) : ℂ) * Complex.I := by
      rw [← Complex.exp_add, ← Complex.exp_ofReal_mul_I (θ r)]
      congr 1
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast,
        map_natCast, θ]
      push_cast; ring
    rw [hconj_pref]
    calc
      ((Real.sqrt (M : ℝ) : ℂ)⁻¹) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            (fourierCenteredMode M r : ℂ) * (j.val : ℂ) / (M : ℂ)) *
          (lam r : ℂ) *
          (((Real.sqrt (M : ℝ) : ℂ)⁻¹) *
            Complex.exp ((starRingEnd ℂ) (2 * (Real.pi : ℂ) * Complex.I *
              (fourierCenteredMode M r : ℂ) * (ℓ.val : ℂ) / (M : ℂ))))
        = (((Real.sqrt (M : ℝ) : ℂ)⁻¹) * ((Real.sqrt (M : ℝ) : ℂ)⁻¹)) *
            ((lam r : ℂ) * (Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                (fourierCenteredMode M r : ℂ) * (j.val : ℂ) / (M : ℂ)) *
              Complex.exp ((starRingEnd ℂ) (2 * (Real.pi : ℂ) * Complex.I *
                (fourierCenteredMode M r : ℂ) * (ℓ.val : ℂ) / (M : ℂ))))) := by ring
      _ = (((M : ℝ)⁻¹ : ℝ) : ℂ) *
            ((lam r : ℂ) * ((Real.cos (θ r) : ℂ) + (Real.sin (θ r) : ℂ) * Complex.I)) := by
          rw [hpref, hexp]
  have hsum_eq :
      (∑ r : Fin M,
        (fourierCollocationUnitary M * Matrix.diagonal fun m ↦ (lam m : ℂ)) j r *
          (fourierCollocationUnitary M)ᴴ r ℓ) =
        (((M : ℝ)⁻¹ : ℝ) : ℂ) * ∑ r : Fin M,
          ((lam r : ℂ) * ((Real.cos (θ r) : ℂ) + (Real.sin (θ r) : ℂ) * Complex.I)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ hterm r
  change _ = ∑ r : Fin M,
      (fourierCollocationUnitary M * Matrix.diagonal fun m ↦ (lam m : ℂ)) j r *
        (fourierCollocationUnitary M)ᴴ r ℓ
  rw [hsum_eq]
  let g : Fin M → ℝ := fun r ↦ lam r * Real.sin (θ r)
  have hg_reflect : ∀ r : Fin M, g (fourierModeReflect M r) = -g r := fun r ↦ by
    by_cases heven0 : M % 2 = 0 ∧ r.val = 0
    · rcases heven0 with ⟨heven, hr0⟩
      have hrefl_eq : fourierModeReflect M r = r := by
        ext; dsimp [fourierModeReflect]; simp [heven, hr0]
      rw [hrefl_eq]
      have hK_ne : ((M / 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hM_eq : (M : ℝ) = 2 * ((M / 2 : ℕ) : ℝ) := by
        exact_mod_cast (show M = 2 * (M / 2) by omega)
      have hm0 : (fourierCenteredMode M r : ℝ) = -((M / 2 : ℕ) : ℝ) := by
        simp only [fourierCenteredMode_apply, hr0, Nat.cast_zero, zero_sub, Int.cast_neg,
          Int.cast_natCast]
      have hθ0 : θ r = (((ℓ.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ) * Real.pi := by
        change 2 * Real.pi * (fourierCenteredMode M r : ℝ) * ((j.val : ℝ) - (ℓ.val : ℝ)) / (M : ℝ) =
          (((ℓ.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ) * Real.pi
        rw [hm0, hM_eq]; push_cast; field_simp [hK_ne]; ring
      dsimp [g]; rw [hθ0, Real.sin_int_mul_pi, mul_zero, neg_zero]
    · have hm_neg : fourierCenteredMode M (fourierModeReflect M r) = -fourierCenteredMode M r := by
        have hr_lt : r.val < M := r.isLt
        dsimp [fourierModeReflect, fourierCenteredMode]
        split_ifs with h1 h2
        · exact False.elim (heven0 ⟨h1, h2⟩)
        · dsimp only; omega
        · dsimp only; omega
      have hlam_eq : lam (fourierModeReflect M r) = lam r := by
        have hfun : (fun _ : Fin 1 ↦ fourierCenteredMode M (fourierModeReflect M r)) =
            -(fun _ : Fin 1 ↦ fourierCenteredMode M r) := funext fun _ ↦ hm_neg
        change laplaceEigenvalue 1 a (fun _ ↦ fourierCenteredMode M (fourierModeReflect M r)) =
          laplaceEigenvalue 1 a (fun _ ↦ fourierCenteredMode M r)
        rw [hfun, laplaceEigenvalue_neg]
      have hθ_neg : θ (fourierModeReflect M r) = -θ r := by
        change 2 * Real.pi * (fourierCenteredMode M (fourierModeReflect M r) : ℝ) *
            ((j.val : ℝ) - (ℓ.val : ℝ)) / (M : ℝ) =
          -(2 * Real.pi * (fourierCenteredMode M r : ℝ) * ((j.val : ℝ) - (ℓ.val : ℝ)) / (M : ℝ))
        rw [hm_neg, Int.cast_neg]; ring
      dsimp [g]; rw [hlam_eq, hθ_neg, Real.sin_neg, mul_neg]
  have hsin_sum : ∑ r : Fin M, g r = 0 := by
    have hsum_neg : ∑ r : Fin M, g r = -(∑ r : Fin M, g r) := by
      conv_lhs => rw [← Equiv.sum_comp (fourierModeReflect M) g]
      simp_rw [hg_reflect, Finset.sum_neg_distrib]
    linarith
  have hsplit :
      (∑ r : Fin M, (lam r : ℂ) * ((Real.cos (θ r) : ℂ) + (Real.sin (θ r) : ℂ) * Complex.I)) =
        ((∑ r : Fin M, lam r * Real.cos (θ r) : ℝ) : ℂ) +
          ((∑ r : Fin M, g r : ℝ) : ℂ) * Complex.I := by
    have hterm_c : ∀ r : Fin M,
        (lam r : ℂ) * ((Real.cos (θ r) : ℂ) + (Real.sin (θ r) : ℂ) * Complex.I) =
          ((lam r * Real.cos (θ r) : ℝ) : ℂ) + ((g r : ℝ) : ℂ) * Complex.I := fun r ↦ by
      dsimp [g]; push_cast; ring
    simp_rw [hterm_c, Finset.sum_add_distrib, ← Finset.sum_mul, Complex.ofReal_sum]
  rw [hsplit, hsin_sum, Complex.ofReal_zero, zero_mul, add_zero, ← Complex.ofReal_mul]

/-- The Fourier spectral collocation Laplace matrix `fourierLaplaceMatrix a M` is real
symmetric. -/
theorem isSymm_fourierLaplaceMatrix (a : ℝ) (M : ℕ) :
    (fourierLaplaceMatrix a M).IsSymm := by
  ext j ℓ
  simp only [fourierLaplaceMatrix_def, Matrix.transpose_apply, Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ congrArg _ ?_
  rw [← Real.cos_neg]; congr 1; ring

/-- Quadratic-form identity expressing $x^\top (-D^{\mathrm{Fourier}}_{a, M}) x$ as a weighted sum
of squared cosine and sine Fourier projections. -/
theorem neg_fourierLaplaceMatrix_dotProduct_mulVec (a : ℝ) (M : ℕ) (x : Fin M → ℝ) :
    star x ⬝ᵥ ((-fourierLaplaceMatrix a M) *ᵥ x) =
      (M : ℝ)⁻¹ * ∑ r : Fin M,
        (-laplaceEigenvalue 1 a (fun _ ↦ fourierCenteredMode M r)) *
          ((∑ j : Fin M,
              x j * Real.cos (2 * Real.pi * (fourierCenteredMode M r : ℝ) *
                (j.val : ℝ) / (M : ℝ))) ^ 2 +
            (∑ j : Fin M,
              x j * Real.sin (2 * Real.pi * (fourierCenteredMode M r : ℝ) *
                (j.val : ℝ) / (M : ℝ))) ^ 2) := by
  let θ : Fin M → Fin M → ℝ := fun r j ↦
    2 * Real.pi * (fourierCenteredMode M r : ℝ) * (j.val : ℝ) / (M : ℝ)
  let lam : Fin M → ℝ := fun r ↦ laplaceEigenvalue 1 a (fun _ ↦ fourierCenteredMode M r)
  simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.neg_apply, fourierLaplaceMatrix_def,
    Matrix.of_apply]
  have hcos : ∀ r j ℓ : Fin M,
      Real.cos (2 * Real.pi * (fourierCenteredMode M r : ℝ) *
        ((j.val : ℝ) - (ℓ.val : ℝ)) / (M : ℝ)) =
        Real.cos (θ r j) * Real.cos (θ r ℓ) + Real.sin (θ r j) * Real.sin (θ r ℓ) :=
    fun r j ℓ ↦ by
      rw [show 2 * Real.pi * (fourierCenteredMode M r : ℝ) *
          ((j.val : ℝ) - (ℓ.val : ℝ)) / (M : ℝ) = θ r j - θ r ℓ by dsimp [θ]; ring,
        Real.cos_sub]
  simp_rw [hcos]
  have hlhs :
      (∑ j : Fin M, x j * ∑ ℓ : Fin M,
        -((M : ℝ)⁻¹ * ∑ r : Fin M, lam r *
          (Real.cos (θ r j) * Real.cos (θ r ℓ) + Real.sin (θ r j) * Real.sin (θ r ℓ))) * x ℓ) =
        ∑ j : Fin M, ∑ ℓ : Fin M, ∑ r : Fin M,
          (M : ℝ)⁻¹ * (-lam r) * (x j * x ℓ *
            (Real.cos (θ r j) * Real.cos (θ r ℓ) + Real.sin (θ r j) * Real.sin (θ r ℓ))) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [show -((M : ℝ)⁻¹ * ∑ r : Fin M, lam r *
          (Real.cos (θ r j) * Real.cos (θ r ℓ) + Real.sin (θ r j) * Real.sin (θ r ℓ))) * x ℓ =
        (-(M : ℝ)⁻¹ * x ℓ) * ∑ r : Fin M, lam r *
          (Real.cos (θ r j) * Real.cos (θ r ℓ) + Real.sin (θ r j) * Real.sin (θ r ℓ)) by ring,
      Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  change (∑ j : Fin M, x j * ∑ ℓ : Fin M,
      -((M : ℝ)⁻¹ * ∑ r : Fin M, lam r *
        (Real.cos (θ r j) * Real.cos (θ r ℓ) + Real.sin (θ r j) * Real.sin (θ r ℓ))) * x ℓ) =
    (M : ℝ)⁻¹ * ∑ r : Fin M, (-lam r) *
      ((∑ j : Fin M, x j * Real.cos (θ r j)) ^ 2 + (∑ j : Fin M, x j * Real.sin (θ r j)) ^ 2)
  rw [hlhs, Finset.sum_comm]
  have hswap : ∀ ℓ : Fin M,
      (∑ j : Fin M, ∑ r : Fin M, (M : ℝ)⁻¹ * (-lam r) * (x j * x ℓ *
        (Real.cos (θ r j) * Real.cos (θ r ℓ) + Real.sin (θ r j) * Real.sin (θ r ℓ)))) =
      (∑ r : Fin M, ∑ j : Fin M, (M : ℝ)⁻¹ * (-lam r) * (x j * x ℓ *
        (Real.cos (θ r j) * Real.cos (θ r ℓ) + Real.sin (θ r j) * Real.sin (θ r ℓ)))) :=
    fun _ ↦ Finset.sum_comm
  simp_rw [hswap]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hsq :
      (∑ j : Fin M, x j * Real.cos (θ r j)) ^ 2 + (∑ j : Fin M, x j * Real.sin (θ r j)) ^ 2 =
        ∑ ℓ : Fin M, ∑ j : Fin M,
          x j * x ℓ *
            (Real.cos (θ r j) * Real.cos (θ r ℓ) + Real.sin (θ r j) * Real.sin (θ r ℓ)) := by
    rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib,
      Finset.sum_comm (s := Finset.univ)]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsq, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Finset.mul_sum]

/-- For $a > 0$, the negated Fourier spectral collocation Laplace matrix
`-fourierLaplaceMatrix a M` is positive semidefinite. -/
theorem posSemidef_neg_fourierLaplaceMatrix {a : ℝ} (ha : 0 < a) (M : ℕ) :
    (-fourierLaplaceMatrix a M).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_fourierLaplaceMatrix a M).neg) fun x ↦ ?_
  rw [neg_fourierLaplaceMatrix_dotProduct_mulVec]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M)) (Finset.sum_nonneg fun r _ ↦ ?_)
  exact mul_nonneg (neg_nonneg.mpr (laplaceEigenvalue_nonpos ha _))
    (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Spatial discretization matrix $A = \frac{1}{2} D^{\mathrm{Fourier}}_{a, M} \in
\mathbb{R}^{M \times M}$ of the kinetic diffusion operator $\frac{1}{2} \Delta$ on $[-a, a]$. -/
@[expose] noncomputable def testProblemMatrixA (a : ℝ) (M : ℕ) : Matrix (Fin M) (Fin M) ℝ :=
  (1 / 2 : ℝ) • fourierLaplaceMatrix a M

/-- Unfolding identity for `testProblemMatrixA`. -/
theorem testProblemMatrixA_def (a : ℝ) (M : ℕ) :
    testProblemMatrixA a M = (1 / 2 : ℝ) • fourierLaplaceMatrix a M := rfl

/-- The discretized diffusion matrix `testProblemMatrixA a M` is real symmetric. -/
theorem isSymm_testProblemMatrixA (a : ℝ) (M : ℕ) : (testProblemMatrixA a M).IsSymm :=
  (isSymm_fourierLaplaceMatrix a M).smul (1 / 2 : ℝ)

/-- For $a > 0$, `-testProblemMatrixA a M` is positive semidefinite. -/
theorem posSemidef_neg_testProblemMatrixA {a : ℝ} (ha : 0 < a) (M : ℕ) :
    (-testProblemMatrixA a M).PosSemidef := by
  rw [testProblemMatrixA_def, ← smul_neg]
  exact (posSemidef_neg_fourierLaplaceMatrix ha M).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)

/-- Spatial discretization matrix $B = -\mathrm{diag}(V(x_0), \dots, V(x_{M-1})) \in
\mathbb{R}^{M \times M}$ of the negated quartic double-well potential on $[-a, a]$. -/
@[expose] noncomputable def testProblemMatrixB (a : ℝ) (M : ℕ) : Matrix (Fin M) (Fin M) ℝ :=
  -Matrix.diagonal (fun k : Fin M ↦ quarticDoubleWellPotential (periodicGridPoint a M k))

/-- Unfolding identity for `testProblemMatrixB`. -/
theorem testProblemMatrixB_def (a : ℝ) (M : ℕ) :
    testProblemMatrixB a M =
      -Matrix.diagonal (fun k : Fin M ↦ quarticDoubleWellPotential (periodicGridPoint a M k)) := rfl

/-- The diagonal potential matrix `testProblemMatrixB a M` is real symmetric. -/
theorem isSymm_testProblemMatrixB (a : ℝ) (M : ℕ) : (testProblemMatrixB a M).IsSymm :=
  (Matrix.isSymm_diagonal _).neg

/-- For any rational domain half-width $q \in \mathbb{Q}$, `-testProblemMatrixB (q : ℝ) M` is
strictly positive definite. -/
theorem posDef_neg_testProblemMatrixB (q : ℚ) (M : ℕ) :
    (-testProblemMatrixB (q : ℝ) M).PosDef := by
  rw [testProblemMatrixB_def, neg_neg, Matrix.posDef_diagonal_iff]
  exact quarticDoubleWellPotential_periodicGridPoint_pos q M

/-- The full discretized spatial operator $A + B$ for the ground-state test problem is real
symmetric. -/
theorem isSymm_testProblemMatrixA_add_testProblemMatrixB (a : ℝ) (M : ℕ) :
    (testProblemMatrixA a M + testProblemMatrixB a M).IsSymm :=
  (isSymm_testProblemMatrixA a M).add (isSymm_testProblemMatrixB a M)

/-- The full discretized spatial operator $A + B$ for the ground-state test problem is Hermitian. -/
theorem isHermitian_testProblemMatrixA_add_testProblemMatrixB (a : ℝ) (M : ℕ) :
    (testProblemMatrixA a M + testProblemMatrixB a M).IsHermitian := by
  simpa [Matrix.isHermitian_iff_isSymm] using
    isSymm_testProblemMatrixA_add_testProblemMatrixB a M

/-- For any positive rational half-width $q > 0$ (including $q = 10$, $M = 256$), the negated
discretized operator `-(testProblemMatrixA (q : ℝ) M + testProblemMatrixB (q : ℝ) M)` is strictly
positive definite. -/
theorem posDef_neg_testProblemMatrixA_add_testProblemMatrixB {q : ℚ}
    (hq : 0 < (q : ℝ)) (M : ℕ) :
    (-(testProblemMatrixA (q : ℝ) M + testProblemMatrixB (q : ℝ) M)).PosDef := by
  rw [neg_add]
  exact Matrix.PosDef.posSemidef_add
    (posSemidef_neg_testProblemMatrixA hq M) (posDef_neg_testProblemMatrixB q M)

/-- Every Hermitian eigenvalue of `testProblemMatrixA (q : ℝ) M + testProblemMatrixB (q : ℝ) M`
is strictly negative ($E_k < 0$) for any positive rational half-width $q > 0$. -/
theorem eigenvalues_testProblemMatrixA_add_testProblemMatrixB_neg {q : ℚ}
    (hq : 0 < (q : ℝ)) (M : ℕ) (k : Fin M) :
    (isHermitian_testProblemMatrixA_add_testProblemMatrixB (q : ℝ) M).eigenvalues k < 0 := by
  let hH := isHermitian_testProblemMatrixA_add_testProblemMatrixB (q : ℝ) M
  let v : Fin M → ℝ := ⇑(hH.eigenvectorBasis k)
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have hnorm : ‖hH.eigenvectorBasis k‖ = 1 := hH.eigenvectorBasis.orthonormal.1 k
    have hv_zero : hH.eigenvectorBasis k = 0 := by ext i; exact congr_fun hv0 i
    rw [hv_zero, norm_zero] at hnorm; norm_num at hnorm
  have hpos :
      0 < star v ⬝ᵥ ((-(testProblemMatrixA (q : ℝ) M + testProblemMatrixB (q : ℝ) M)) *ᵥ v) :=
    (posDef_neg_testProblemMatrixA_add_testProblemMatrixB hq M).dotProduct_mulVec_pos hv_ne
  rw [Matrix.neg_mulVec, dotProduct_neg, Left.neg_pos_iff] at hpos
  simpa [hH.eigenvalues_eq k] using hpos

/-- For the benchmark parameters $a = 10$ and $M = 256$, the Fourier spectral diffusion matrix
`testProblemMatrixA 10 256` and diagonal potential matrix `testProblemMatrixB 10 256` do not
commute. -/
theorem testProblemMatrixA_mul_testProblemMatrixB_ne :
    testProblemMatrixA 10 256 * testProblemMatrixB 10 256 ≠
      testProblemMatrixB 10 256 * testProblemMatrixA 10 256 := by
  intro hcomm
  have hentry := congr_fun (congr_fun hcomm (0 : Fin 256)) (128 : Fin 256)
  rw [testProblemMatrixB_def, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_apply, Matrix.neg_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul] at hentry
  have hv0 : quarticDoubleWellPotential (periodicGridPoint 10 256 (0 : Fin 256)) = 80 := by
    norm_num [periodicGridPoint_apply, quarticDoubleWellPotential_def]
  have hv128 : quarticDoubleWellPotential (periodicGridPoint 10 256 (128 : Fin 256)) = 5 := by
    norm_num [periodicGridPoint_apply, quarticDoubleWellPotential_def]
  rw [hv0, hv128] at hentry
  have hA_zero : testProblemMatrixA 10 256 (0 : Fin 256) (128 : Fin 256) = 0 := by linarith
  have hterm : ∀ r : Fin 256,
      laplaceEigenvalue 1 10 (fun _ ↦ fourierCenteredMode 256 r) *
        Real.cos (2 * Real.pi * (fourierCenteredMode 256 r : ℝ) *
          (((0 : Fin 256).val : ℝ) - ((128 : Fin 256).val : ℝ)) / (256 : ℝ)) =
        -(Real.pi ^ 2 / 100) * ((((r.val : ℤ) - 128) ^ 2 * (-1 : ℤ) ^ r.val : ℤ) : ℝ) :=
    fun r ↦ by
      have hangle :
          2 * Real.pi * (fourierCenteredMode 256 r : ℝ) *
              (((0 : Fin 256).val : ℝ) - ((128 : Fin 256).val : ℝ)) / (256 : ℝ) =
            -((fourierCenteredMode 256 r : ℝ) * Real.pi) := by
        simp only [Fin.val_zero]; norm_num; ring
      have hcos_val :
          Real.cos (-((fourierCenteredMode 256 r : ℝ) * Real.pi)) = (-1 : ℝ) ^ r.val := by
        rw [Real.cos_neg, Real.cos_int_mul_pi, fourierCenteredMode_apply]
        change (-1 : ℝ) ^ ((r.val : ℤ) - (128 : ℤ)) = (-1 : ℝ) ^ r.val
        rw [zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_natCast]; norm_num
      rw [hangle, hcos_val, laplaceEigenvalue_def, Fin.sum_univ_one, fourierCenteredMode_apply]
      push_cast; ring
  have hsum_pair : ∀ k : Fin 128,
      ((((2 * k.val : ℤ) - 128) ^ 2 * ((-1 : ℤ) ^ (2 * k.val)) : ℤ) : ℝ) +
        ((((2 * k.val + 1 : ℤ) - 128) ^ 2 * ((-1 : ℤ) ^ (2 * k.val + 1)) : ℤ) : ℝ) =
        255 - 4 * (k.val : ℝ) := fun k ↦ by
    have hpow_even : (-1 : ℤ) ^ (2 * k.val) = 1 := by rw [pow_mul]; norm_num
    have hpow_odd : (-1 : ℤ) ^ (2 * k.val + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [hpow_even, hpow_odd]; push_cast; ring
  have hsum_real :
      (∑ r : Fin 256, ((((r.val : ℤ) - 128) ^ 2 * (-1 : ℤ) ^ r.val : ℤ) : ℝ)) = 128 := by
    let f : ℕ → ℝ := fun r ↦ ((((r : ℤ) - 128) ^ 2 * (-1 : ℤ) ^ r : ℤ) : ℝ)
    let e : Fin 128 × Fin 2 ≃ Fin 256 :=
      finProdFinEquiv.trans (finCongr (by norm_num : 128 * 2 = 256))
    have hhalf : ∑ r : Fin 256, f r.val = ∑ k : Fin 128, (f (2 * k.val) + f (2 * k.val + 1)) := by
      have hbij := Fintype.sum_equiv e (fun p : Fin 128 × Fin 2 ↦ f (2 * p.1.val + p.2.val))
        (fun r : Fin 256 ↦ f r.val) fun p ↦ by
          rcases p with ⟨k, j⟩
          fin_cases j <;> simp [e, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
      rw [← hbij, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [Fin.sum_univ_two]; rfl
    change ∑ r : Fin 256, f r.val = 128
    rw [hhalf]
    have hlin : (∑ k : Fin 128, (f (2 * k.val) + f (2 * k.val + 1))) =
        (∑ _k : Fin 128, (255 : ℝ)) - 4 * ∑ k : Fin 128, (k.val : ℝ) := by
      have hsub : ∀ k : Fin 128, f (2 * k.val) + f (2 * k.val + 1) = 255 - 4 * (k.val : ℝ) :=
        fun k ↦ by dsimp [f]; rw [hsum_pair k]
      simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsum_nat : (∑ k : Fin 128, (k.val : ℝ)) = 128 * 127 / 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (k : ℝ)) 128, ← Nat.cast_sum,
        Finset.sum_range_id]
      norm_num
    rw [hlin, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hsum_nat]; norm_num
  have hA_val :
      testProblemMatrixA 10 256 (0 : Fin 256) (128 : Fin 256) = -(Real.pi ^ 2) / 400 := by
    rw [testProblemMatrixA_def, Matrix.smul_apply, fourierLaplaceMatrix_def, Matrix.of_apply,
      smul_eq_mul]
    have hsum_rw :
        (∑ r : Fin 256,
          laplaceEigenvalue 1 10 (fun _ ↦ fourierCenteredMode 256 r) *
            Real.cos (2 * Real.pi * (fourierCenteredMode 256 r : ℝ) *
              (((0 : Fin 256).val : ℝ) - ((128 : Fin 256).val : ℝ)) / (256 : ℝ))) =
          -(Real.pi ^ 2 / 100) * 128 := by
      rw [← hsum_real, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ hterm r
    change (1 / 2 : ℝ) * (((256 : ℕ) : ℝ)⁻¹ * ∑ r : Fin 256,
      laplaceEigenvalue 1 10 (fun _ ↦ fourierCenteredMode 256 r) *
        Real.cos (2 * Real.pi * (fourierCenteredMode 256 r : ℝ) *
          (((0 : Fin 256).val : ℝ) - ((128 : Fin 256).val : ℝ)) / ((256 : ℕ) : ℝ))) = _
    rw [Nat.cast_ofNat, hsum_rw]; ring
  have hA_neg : testProblemMatrixA 10 256 (0 : Fin 256) (128 : Fin 256) < 0 := by
    rw [hA_val]; have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos; linarith
  exact hA_neg.ne hA_zero

end Papers.arxiv_2401_04196

end
