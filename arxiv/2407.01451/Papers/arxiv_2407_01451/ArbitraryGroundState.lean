module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Penghua Chen, Bowen Yan, Shawn X. Cui,
   "Representing arbitrary ground states of the toric code by a restricted Boltzmann machine",
   arXiv:2407.01451 (v3), https://arxiv.org/abs/2407.01451v3, DOI:
   https://doi.org/10.1103/PhysRevB.111.045101. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_01451.NonLocalRBM
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arbitrary Ground-State Representation, Basis Selection & Constructive $1 : 2 : 3 : 4$ Solution

This module formalizes the logical-basis selection, explicit $1 : 2 : 3 : 4$ weight formula, exact
non-degenerate ground-state solvability, and universal arbitrary-precision approximation results of
Section 6 and Appendix D (`\label{sec:appendix for abitrary}`, Figures 20–23) of Penghua Chen,
Bowen Yan, and Shawn X. Cui, *Representing arbitrary ground states of the toric code by a
restricted Boltzmann machine* (`arXiv:2407.01451v3`), under standard Lean axioms.

## Main declarations

- `basis00_rbm_solution` .. `basis11_rbm_solution`, `nonLocalRbmState_eq_smul_basis00` ..
  `nonLocalRbmState_eq_smul_basis11`: exact bias parameters selecting each individual logical basis
  vector $|00\rangle, |01\rangle, |10\rangle, |11\rangle$.
- `realArcoth`, `oneTwoThreeFourParams`, `nonLocalRbm_one_two_three_four_explicit`,
  `nonLocalRbmState_one_two_three_four`, `nonLocalRbm_one_two_three_four_solution`: explicit
  Appendix D hyperbolic arccotangent weights $(b_x, b_y, b_z) = (\coth^{-1}(2\sqrt{2/3}) +
  \frac{\pi}{4} i, \coth^{-1}(\sqrt{6}) + \frac{\pi}{4} i, \coth^{-1}(\sqrt{3/2}))$ and exact
  $1 : 2 : 3 : 4$ Hilbert-space ground-state representation.
- `nonLocalRbm_arbitrary_exact_solution`, `nonLocalRbmState_exact_groundState`: exact solvability
  for any generic non-degenerate toric code ground state $|\psi\rangle$.
- `nonLocalRbm_arbitrary_ray_approx`, `nonLocalRbmState_arbitrary_ray_approx`,
  `nonLocalRbmState_figure23_approx`: universal ray-approximation density for **every** toric
  code ground state including zero-amplitude targets such as $|01\rangle + |10\rangle +
  |11\rangle$ (Figure 23).
-/

namespace Papers.arxiv_2407_01451

open QuantumInformation
open scoped BigOperators

public section

private lemma cosh_halfPi_pi_I_vals :
    Complex.cosh ((Real.pi / 2 : ℂ) * Complex.I) = 0 ∧
    Complex.cosh ((Real.pi : ℂ) * Complex.I) = -1 ∧
    Complex.sinh ((Real.pi / 2 : ℂ) * Complex.I) = Complex.I :=
  ⟨by rw [show (Real.pi / 2 : ℂ) * Complex.I = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
      push_cast; rfl, Complex.cosh_mul_I, ← Complex.ofReal_cos, Real.cos_pi_div_two,
    Complex.ofReal_zero],
   by rw [Complex.cosh_mul_I, Complex.cos_pi],
   by rw [show (Real.pi / 2 : ℂ) * Complex.I = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
      push_cast; rfl, Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sin_pi_div_two,
    Complex.ofReal_one, one_mul]⟩

private lemma basis_arg_identities :
    (3 * Real.pi / 4 : ℂ) * Complex.I + (Real.pi / 4 : ℂ) * Complex.I =
      (Real.pi : ℂ) * Complex.I ∧
    (3 * Real.pi / 4 : ℂ) * Complex.I - (Real.pi / 4 : ℂ) * Complex.I =
      (Real.pi / 2 : ℂ) * Complex.I ∧
    (Real.pi / 4 : ℂ) * Complex.I + (Real.pi / 4 : ℂ) * Complex.I =
      (Real.pi / 2 : ℂ) * Complex.I ∧
    (Real.pi / 2 : ℂ) * Complex.I + (Real.pi / 2 : ℂ) * Complex.I =
      (Real.pi : ℂ) * Complex.I := ⟨by ring, by ring, by ring, by ring⟩

/-- **Logical Basis $|00\rangle$ Selection (Section 6 & Appendix D)**: setting
$(b_x, b_y, b_z) = (\frac{3\pi}{4} i, \frac{3\pi}{4} i, \frac{\pi}{2} i)$ yields
$\Psi_M(S_1) \neq 0$ and $\Psi_M(S_2) = \Psi_M(S_3) = \Psi_M(S_4) = 0$. -/
theorem basis00_rbm_solution (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Lx ≡ 3 [MOD 4]) (hLy : Ly ≡ 3 [MOD 4]) :
    let P := nonLocalRbmQuarterPiParams ((3 * Real.pi / 4 : ℂ) * Complex.I)
      ((3 * Real.pi / 4 : ℂ) * Complex.I) ((Real.pi / 2 : ℂ) * Complex.I)
    nonLocalRbmWave P Lx Ly (configS1 Lx Ly) ≠ 0 ∧ nonLocalRbmWave P Lx Ly (configS2 Lx Ly) = 0 ∧
    nonLocalRbmWave P Lx Ly (configS3 Lx Ly) = 0 ∧
    nonLocalRbmWave P Lx Ly (configS4 Lx Ly) = 0 := by
  dsimp only; obtain ⟨ha1, ha2, _, ha4⟩ := basis_arg_identities
  obtain ⟨hc0, hc1, _⟩ := cosh_halfPi_pi_I_vals
  rw [nonLocalRbmWave_sector00 _ _ _ _ _ hLx hLy, nonLocalRbmWave_sector01 _ _ _ _ _ hLx hLy,
    nonLocalRbmWave_sector10 _ _ _ _ _ hLx hLy, nonLocalRbmWave_sector11 _ _ _ _ _ hLx hLy,
    ha1, ha2, ha4, hc1, hc0]
  exact ⟨by simp, by ring, by ring, by ring⟩

/-- Full Hilbert-space realization of the logical basis state $|00\rangle$ by the non-local RBM.
-/
theorem nonLocalRbmState_eq_smul_basis00 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Lx ≡ 3 [MOD 4]) (hLy : Ly ≡ 3 [MOD 4]) :
    nonLocalRbmState (nonLocalRbmQuarterPiParams ((3 * Real.pi / 4 : ℂ) * Complex.I)
      ((3 * Real.pi / 4 : ℂ) * Complex.I) ((Real.pi / 2 : ℂ) * Complex.I)) Lx Ly =
      (8 * (2 : ℂ) ^ (2 * (Lx * Ly))) • groundBasis00 Lx Ly := by
  obtain ⟨ha1, ha2, _, ha4⟩ := basis_arg_identities
  obtain ⟨hc0, hc1, _⟩ := cosh_halfPi_pi_I_vals
  rw [nonLocalRbmState_eq_basis_expansion _ _ _ _ _ hLx hLy, ha1, ha2, ha4, hc1, hc0]
  simp only [neg_neg, mul_one, mul_neg, zero_mul, mul_zero, zero_smul, add_zero, one_smul]

/-- **Logical Basis $|01\rangle$ Selection**: setting
$(b_x, b_y, b_z) = (\frac{\pi}{4} i, \frac{3\pi}{4} i, 0)$ yields $\Psi_M(S_2) \neq 0$ and
$\Psi_M(S_1) = \Psi_M(S_3) = \Psi_M(S_4) = 0$. -/
theorem basis01_rbm_solution (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Lx ≡ 3 [MOD 4]) (hLy : Ly ≡ 3 [MOD 4]) :
    let P := nonLocalRbmQuarterPiParams ((Real.pi / 4 : ℂ) * Complex.I)
      ((3 * Real.pi / 4 : ℂ) * Complex.I) 0
    nonLocalRbmWave P Lx Ly (configS1 Lx Ly) = 0 ∧ nonLocalRbmWave P Lx Ly (configS2 Lx Ly) ≠ 0 ∧
    nonLocalRbmWave P Lx Ly (configS3 Lx Ly) = 0 ∧
    nonLocalRbmWave P Lx Ly (configS4 Lx Ly) = 0 := by
  dsimp only; obtain ⟨ha1, ha2, ha3, _⟩ := basis_arg_identities
  obtain ⟨hc0, hc1, _⟩ := cosh_halfPi_pi_I_vals
  rw [nonLocalRbmWave_sector00 _ _ _ _ _ hLx hLy, nonLocalRbmWave_sector01 _ _ _ _ _ hLx hLy,
    nonLocalRbmWave_sector10 _ _ _ _ _ hLx hLy, nonLocalRbmWave_sector11 _ _ _ _ _ hLx hLy,
    ha3, ha1, ha2, sub_self, Complex.cosh_zero, hc1, hc0]
  exact ⟨by ring, by simp, by ring, by ring⟩

/-- Full Hilbert-space realization of the logical basis state $|01\rangle$ by the non-local RBM.
-/
theorem nonLocalRbmState_eq_smul_basis01 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Lx ≡ 3 [MOD 4]) (hLy : Ly ≡ 3 [MOD 4]) :
    nonLocalRbmState (nonLocalRbmQuarterPiParams ((Real.pi / 4 : ℂ) * Complex.I)
      ((3 * Real.pi / 4 : ℂ) * Complex.I) 0) Lx Ly =
      -(8 * (2 : ℂ) ^ (2 * (Lx * Ly))) • groundBasis01 Lx Ly := by
  obtain ⟨ha1, ha2, ha3, _⟩ := basis_arg_identities
  obtain ⟨hc0, hc1, _⟩ := cosh_halfPi_pi_I_vals
  rw [nonLocalRbmState_eq_basis_expansion _ _ _ _ _ hLx hLy, ha3, ha1, ha2, sub_self,
    Complex.cosh_zero, hc1, hc0]
  simp

/-- **Logical Basis $|10\rangle$ Selection**: setting
$(b_x, b_y, b_z) = (\frac{3\pi}{4} i, \frac{\pi}{4} i, 0)$ yields $\Psi_M(S_3) \neq 0$ and
$\Psi_M(S_1) = \Psi_M(S_2) = \Psi_M(S_4) = 0$. -/
theorem basis10_rbm_solution (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Lx ≡ 3 [MOD 4]) (hLy : Ly ≡ 3 [MOD 4]) :
    let P := nonLocalRbmQuarterPiParams ((3 * Real.pi / 4 : ℂ) * Complex.I)
      ((Real.pi / 4 : ℂ) * Complex.I) 0
    nonLocalRbmWave P Lx Ly (configS1 Lx Ly) = 0 ∧ nonLocalRbmWave P Lx Ly (configS2 Lx Ly) = 0 ∧
    nonLocalRbmWave P Lx Ly (configS3 Lx Ly) ≠ 0 ∧
    nonLocalRbmWave P Lx Ly (configS4 Lx Ly) = 0 := by
  dsimp only; obtain ⟨ha1, ha2, ha3, _⟩ := basis_arg_identities
  obtain ⟨hc0, hc1, _⟩ := cosh_halfPi_pi_I_vals
  rw [nonLocalRbmWave_sector00 _ _ _ _ _ hLx hLy, nonLocalRbmWave_sector01 _ _ _ _ _ hLx hLy,
    nonLocalRbmWave_sector10 _ _ _ _ _ hLx hLy, nonLocalRbmWave_sector11 _ _ _ _ _ hLx hLy,
    ha1, ha2, ha3, sub_self, Complex.cosh_zero, hc1, hc0]
  exact ⟨by ring, by ring, by simp, by ring⟩

/-- Full Hilbert-space realization of the logical basis state $|10\rangle$ by the non-local RBM.
-/
theorem nonLocalRbmState_eq_smul_basis10 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Lx ≡ 3 [MOD 4]) (hLy : Ly ≡ 3 [MOD 4]) :
    nonLocalRbmState (nonLocalRbmQuarterPiParams ((3 * Real.pi / 4 : ℂ) * Complex.I)
      ((Real.pi / 4 : ℂ) * Complex.I) 0) Lx Ly =
      -(8 * (2 : ℂ) ^ (2 * (Lx * Ly))) • groundBasis10 Lx Ly := by
  obtain ⟨ha1, ha2, ha3, _⟩ := basis_arg_identities
  obtain ⟨hc0, hc1, _⟩ := cosh_halfPi_pi_I_vals
  rw [nonLocalRbmState_eq_basis_expansion _ _ _ _ _ hLx hLy, ha1, ha2, ha3, sub_self,
    Complex.cosh_zero, hc1, hc0]
  simp

/-- **Logical Basis $|11\rangle$ Selection**: setting
$(b_x, b_y, b_z) = (\frac{\pi}{4} i, \frac{\pi}{4} i, \frac{\pi}{2} i)$ yields
$\Psi_M(S_4) \neq 0$ and $\Psi_M(S_1) = \Psi_M(S_2) = \Psi_M(S_3) = 0$. -/
theorem basis11_rbm_solution (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Lx ≡ 3 [MOD 4]) (hLy : Ly ≡ 3 [MOD 4]) :
    let P := nonLocalRbmQuarterPiParams ((Real.pi / 4 : ℂ) * Complex.I)
      ((Real.pi / 4 : ℂ) * Complex.I) ((Real.pi / 2 : ℂ) * Complex.I)
    nonLocalRbmWave P Lx Ly (configS1 Lx Ly) = 0 ∧ nonLocalRbmWave P Lx Ly (configS2 Lx Ly) = 0 ∧
    nonLocalRbmWave P Lx Ly (configS3 Lx Ly) = 0 ∧
    nonLocalRbmWave P Lx Ly (configS4 Lx Ly) ≠ 0 := by
  dsimp only; obtain ⟨_, _, ha3, _⟩ := basis_arg_identities
  obtain ⟨hc0, _, _⟩ := cosh_halfPi_pi_I_vals
  rw [nonLocalRbmWave_sector00 _ _ _ _ _ hLx hLy, nonLocalRbmWave_sector01 _ _ _ _ _ hLx hLy,
    nonLocalRbmWave_sector10 _ _ _ _ _ hLx hLy, nonLocalRbmWave_sector11 _ _ _ _ _ hLx hLy,
    ha3, sub_self, Complex.cosh_zero, hc0]
  exact ⟨by ring, by ring, by ring, by simp⟩

/-- Full Hilbert-space realization of the logical basis state $|11\rangle$ by the non-local RBM.
-/
theorem nonLocalRbmState_eq_smul_basis11 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Lx ≡ 3 [MOD 4]) (hLy : Ly ≡ 3 [MOD 4]) :
    nonLocalRbmState (nonLocalRbmQuarterPiParams ((Real.pi / 4 : ℂ) * Complex.I)
      ((Real.pi / 4 : ℂ) * Complex.I) ((Real.pi / 2 : ℂ) * Complex.I)) Lx Ly =
      -(8 * (2 : ℂ) ^ (2 * (Lx * Ly))) • groundBasis11 Lx Ly := by
  obtain ⟨_, _, ha3, _⟩ := basis_arg_identities
  obtain ⟨hc0, _, _⟩ := cosh_halfPi_pi_I_vals
  rw [nonLocalRbmState_eq_basis_expansion _ _ _ _ _ hLx hLy, ha3, sub_self,
    Complex.cosh_zero, hc0]
  simp

private lemma cosh_add_halfPi_I (z : ℂ) :
    Complex.cosh (z + (Real.pi / 2 : ℂ) * Complex.I) = Complex.I * Complex.sinh z := by
  rw [Complex.cosh_add, cosh_halfPi_pi_I_vals.1, cosh_halfPi_pi_I_vals.2.2]; ring

private lemma cosh_sub_halfPi_I (z : ℂ) :
    Complex.cosh (z - (Real.pi / 2 : ℂ) * Complex.I) = -Complex.I * Complex.sinh z := by
  rw [Complex.cosh_sub, cosh_halfPi_pi_I_vals.1, cosh_halfPi_pi_I_vals.2.2]; ring

/-- Real inverse hyperbolic cotangent $\coth^{-1}(r) = \frac{1}{2} \ln\left(\frac{r + 1}{r - 1}
\right)$ for $r > 1$ (Appendix D). -/
noncomputable def realArcoth (r : ℝ) : ℝ :=
  Real.log ((r + 1) / (r - 1)) / 2

/-- Definitional expansion of `realArcoth`. -/
lemma realArcoth_def (r : ℝ) : realArcoth r = Real.log ((r + 1) / (r - 1)) / 2 := by
  unfold realArcoth; rfl

/-- Explicit Appendix D bias parameters
$(b_x, b_y, b_z) = (\coth^{-1}(2\sqrt{2/3}) + \frac{\pi}{4} i,
\coth^{-1}(\sqrt{6}) + \frac{\pi}{4} i, \coth^{-1}(\sqrt{3/2}))$ realizing the ground state
$|00\rangle + 2|01\rangle + 3|10\rangle + 4|11\rangle$. -/
noncomputable def oneTwoThreeFourParams : NonLocalRBMParams :=
  nonLocalRbmQuarterPiParams
    ((realArcoth (2 * Real.sqrt (2 / 3)) : ℂ) + (Real.pi / 4 : ℂ) * Complex.I)
    ((realArcoth (Real.sqrt 6) : ℂ) + (Real.pi / 4 : ℂ) * Complex.I)
    (realArcoth (Real.sqrt (3 / 2)) : ℂ)

lemma oneTwoThreeFourParams_def :
    oneTwoThreeFourParams = nonLocalRbmQuarterPiParams
      ((realArcoth (2 * Real.sqrt (2 / 3)) : ℂ) + (Real.pi / 4 : ℂ) * Complex.I)
      ((realArcoth (Real.sqrt 6) : ℂ) + (Real.pi / 4 : ℂ) * Complex.I)
      (realArcoth (Real.sqrt (3 / 2)) : ℂ) := by
  unfold oneTwoThreeFourParams; rfl

private lemma sinh_cosh_realArcoth {r : ℝ} (hr : 1 < r) :
    Complex.sinh ((realArcoth r : ℝ) : ℂ) ≠ 0 ∧
      Complex.cosh ((realArcoth r : ℝ) : ℂ) = (r : ℂ) * Complex.sinh ((realArcoth r : ℝ) : ℂ) := by
  have hr1 : 0 < r - 1 := by linarith
  have hq : 0 < (r + 1) / (r - 1) := div_pos (by linarith) hr1
  set x : ℝ := realArcoth r
  set e : ℂ := Complex.exp (x : ℂ)
  have he_real : e = (Real.exp x : ℂ) := (Complex.ofReal_exp x).symm
  have he_ne : e ≠ 0 := Complex.exp_ne_zero _
  have he2 : e ^ 2 = ((r + 1 : ℂ) / (r - 1 : ℂ)) := by
    rw [he_real, ← Complex.ofReal_pow, ← Real.exp_nat_mul,
      show (2 : ℕ) * x = Real.log ((r + 1) / (r - 1)) by simp only [x, realArcoth_def]; ring,
      Real.exp_log hq]
    push_cast; rfl
  have hr1C : (r : ℂ) - 1 ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr hr1.ne'
  have hsinh : Complex.sinh (x : ℂ) = (e ^ 2 - 1) / (2 * e) := by
    rw [Complex.sinh, Complex.exp_neg]; change (e - e⁻¹) / 2 = _; field_simp [he_ne]
  have hcosh : Complex.cosh (x : ℂ) = (e ^ 2 + 1) / (2 * e) := by
    rw [Complex.cosh, Complex.exp_neg]; change (e + e⁻¹) / 2 = _; field_simp [he_ne]
  have hs_val : Complex.sinh (x : ℂ) = 1 / (((r : ℂ) - 1) * e) := by
    rw [hsinh, he2]; field_simp [hr1C, he_ne]; ring
  have hc_val : Complex.cosh (x : ℂ) = (r : ℂ) / (((r : ℂ) - 1) * e) := by
    rw [hcosh, he2]; field_simp [hr1C, he_ne]; ring
  refine ⟨by rw [hs_val]; exact one_div_ne_zero (mul_ne_zero hr1C he_ne), ?_⟩
  rw [hc_val, hs_val]; ring

/-- **Explicit Appendix D $1 : 2 : 3 : 4$ Amplitude Ratios**: the exact closed-form parameter set
`oneTwoThreeFourParams` yields non-zero amplitude on $S_1$ and exact ratios $1 : 2 : 3 : 4$ across
$(S_1, S_2, S_3, S_4)$ on every $(4k+3) \times (4m+3)$ torus. -/
theorem nonLocalRbm_one_two_three_four_explicit (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Lx ≡ 3 [MOD 4]) (hLy : Ly ≡ 3 [MOD 4]) :
    nonLocalRbmWave oneTwoThreeFourParams Lx Ly (configS1 Lx Ly) ≠ 0 ∧
    nonLocalRbmWave oneTwoThreeFourParams Lx Ly (configS2 Lx Ly) =
      2 * nonLocalRbmWave oneTwoThreeFourParams Lx Ly (configS1 Lx Ly) ∧
    nonLocalRbmWave oneTwoThreeFourParams Lx Ly (configS3 Lx Ly) =
      3 * nonLocalRbmWave oneTwoThreeFourParams Lx Ly (configS1 Lx Ly) ∧
    nonLocalRbmWave oneTwoThreeFourParams Lx Ly (configS4 Lx Ly) =
      4 * nonLocalRbmWave oneTwoThreeFourParams Lx Ly (configS1 Lx Ly) := by
  set rx : ℝ := 2 * Real.sqrt (2 / 3); set ry : ℝ := Real.sqrt 6; set rz : ℝ := Real.sqrt (3 / 2)
  have hrx : 1 < rx := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3),
      Real.sqrt_nonneg (2 / 3)]
  have hry : 1 < ry := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), Real.sqrt_nonneg 6]
  have hrz : 1 < rz := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2), Real.sqrt_nonneg (3 / 2)]
  obtain ⟨hsx_ne, hcx⟩ := sinh_cosh_realArcoth hrx
  obtain ⟨hsy_ne, hcy⟩ := sinh_cosh_realArcoth hry
  obtain ⟨hsz_ne, hcz⟩ := sinh_cosh_realArcoth hrz
  have hrxz : rx * rz = 2 := by
    calc rx * rz = 2 * (Real.sqrt (2 / 3) * Real.sqrt (3 / 2)) := by simp only [rx, rz]; ring
      _ = 2 * Real.sqrt ((2 / 3) * (3 / 2)) := by rw [← Real.sqrt_mul (by norm_num)]
      _ = 2 := by norm_num
  have hryz : ry * rz = 3 := by
    calc ry * rz = Real.sqrt (6 * (3 / 2)) := by
          simp only [ry, rz]; rw [← Real.sqrt_mul (by norm_num)]
      _ = Real.sqrt (3 ^ 2) := by norm_num
      _ = 3 := Real.sqrt_sq (by norm_num)
  have hrxy : rx * ry = 4 := by
    calc rx * ry = 2 * (Real.sqrt (2 / 3) * Real.sqrt 6) := by simp only [rx, ry]; ring
      _ = 2 * Real.sqrt ((2 / 3) * 6) := by rw [← Real.sqrt_mul (by norm_num)]
      _ = 2 * Real.sqrt (2 ^ 2) := by norm_num
      _ = 4 := by rw [Real.sqrt_sq (by norm_num)]; norm_num
  set zx : ℂ := (realArcoth rx : ℂ); set zy : ℂ := (realArcoth ry : ℂ)
  set zz : ℂ := (realArcoth rz : ℂ)
  set C : ℂ := 8 * (2 : ℂ) ^ (2 * (Lx * Ly))
  have hS1 : nonLocalRbmWave oneTwoThreeFourParams Lx Ly (configS1 Lx Ly) =
      C * (Complex.I * (Complex.sinh zx * Complex.sinh zy * Complex.sinh zz)) := by
    rw [oneTwoThreeFourParams_def, nonLocalRbmWave_sector00 _ _ _ _ _ hLx hLy,
      show zx + (Real.pi / 4 : ℂ) * Complex.I + (Real.pi / 4 : ℂ) * Complex.I =
        zx + (Real.pi / 2 : ℂ) * Complex.I by ring,
      show zy + (Real.pi / 4 : ℂ) * Complex.I + (Real.pi / 4 : ℂ) * Complex.I =
        zy + (Real.pi / 2 : ℂ) * Complex.I by ring,
      cosh_add_halfPi_I, cosh_add_halfPi_I, cosh_add_halfPi_I]
    linear_combination -C * Complex.I * (Complex.sinh zx * Complex.sinh zy * Complex.sinh zz) *
      Complex.I_sq
  have hS2 : nonLocalRbmWave oneTwoThreeFourParams Lx Ly (configS2 Lx Ly) =
      2 * nonLocalRbmWave oneTwoThreeFourParams Lx Ly (configS1 Lx Ly) := by
    conv_lhs => rw [oneTwoThreeFourParams_def, nonLocalRbmWave_sector01 _ _ _ _ _ hLx hLy]
    rw [hS1, show zx + (Real.pi / 4 : ℂ) * Complex.I - (Real.pi / 4 : ℂ) * Complex.I = zx by ring,
      show zy + (Real.pi / 4 : ℂ) * Complex.I + (Real.pi / 4 : ℂ) * Complex.I =
        zy + (Real.pi / 2 : ℂ) * Complex.I by ring,
      cosh_add_halfPi_I, hcx, hcz]
    have hrxzC : (rx : ℂ) * (rz : ℂ) = 2 := by exact_mod_cast hrxz
    linear_combination C * Complex.I * Complex.sinh zx * Complex.sinh zy * Complex.sinh zz * hrxzC
  have hS3 : nonLocalRbmWave oneTwoThreeFourParams Lx Ly (configS3 Lx Ly) =
      3 * nonLocalRbmWave oneTwoThreeFourParams Lx Ly (configS1 Lx Ly) := by
    conv_lhs => rw [oneTwoThreeFourParams_def, nonLocalRbmWave_sector10 _ _ _ _ _ hLx hLy]
    rw [hS1, show zx + (Real.pi / 4 : ℂ) * Complex.I + (Real.pi / 4 : ℂ) * Complex.I =
        zx + (Real.pi / 2 : ℂ) * Complex.I by ring,
      show zy + (Real.pi / 4 : ℂ) * Complex.I - (Real.pi / 4 : ℂ) * Complex.I = zy by ring,
      cosh_add_halfPi_I, hcy, hcz]
    have hryzC : (ry : ℂ) * (rz : ℂ) = 3 := by exact_mod_cast hryz
    linear_combination C * Complex.I * Complex.sinh zx * Complex.sinh zy * Complex.sinh zz * hryzC
  have hS4 : nonLocalRbmWave oneTwoThreeFourParams Lx Ly (configS4 Lx Ly) =
      4 * nonLocalRbmWave oneTwoThreeFourParams Lx Ly (configS1 Lx Ly) := by
    conv_lhs => rw [oneTwoThreeFourParams_def, nonLocalRbmWave_sector11 _ _ _ _ _ hLx hLy]
    rw [hS1, show zx + (Real.pi / 4 : ℂ) * Complex.I - (Real.pi / 4 : ℂ) * Complex.I = zx by ring,
      show zy + (Real.pi / 4 : ℂ) * Complex.I - (Real.pi / 4 : ℂ) * Complex.I = zy by ring,
      cosh_sub_halfPi_I, hcx, hcy]
    have hrxyC : (rx : ℂ) * (ry : ℂ) = 4 := by exact_mod_cast hrxy
    linear_combination C * Complex.I * Complex.sinh zx * Complex.sinh zy * Complex.sinh zz * hrxyC
  have hC_ne : C ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))
  exact ⟨by rw [hS1]; exact mul_ne_zero hC_ne (mul_ne_zero Complex.I_ne_zero
    (mul_ne_zero (mul_ne_zero hsx_ne hsy_ne) hsz_ne)), hS2, hS3, hS4⟩

/-- Full Hilbert-space realization of $|00\rangle + 2|01\rangle + 3|10\rangle + 4|11\rangle$ by
`oneTwoThreeFourParams` on any $(4k+3) \times (4m+3)$ torus (Appendix D). -/
theorem nonLocalRbmState_one_two_three_four (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Lx ≡ 3 [MOD 4]) (hLy : Ly ≡ 3 [MOD 4]) :
    let κ := nonLocalRbmWave oneTwoThreeFourParams Lx Ly (configS1 Lx Ly)
    κ ≠ 0 ∧ nonLocalRbmState oneTwoThreeFourParams Lx Ly = κ • (groundBasis00 Lx Ly +
      (2 : ℂ) • groundBasis01 Lx Ly + (3 : ℂ) • groundBasis10 Lx Ly +
      (4 : ℂ) • groundBasis11 Lx Ly) := by
  have hLx2 : 2 ≤ Lx := by have : Lx % 4 = 3 := hLx; omega
  have hLy2 : 2 ≤ Ly := by have : Ly % 4 = 3 := hLy; omega
  obtain ⟨h1, h2, h3, h4⟩ := nonLocalRbm_one_two_three_four_explicit Lx Ly hLx hLy
  refine ⟨h1, ?_⟩
  have hgs : IsToricGroundState Lx Ly (nonLocalRbmState oneTwoThreeFourParams Lx Ly) := by
    rw [oneTwoThreeFourParams_def]
    exact nonLocalRbmState_isToricGroundState _ _ _ Lx Ly hLx2 hLy2
  have hexp := isToricGroundState_eq_basis_expansion hLx2 hLy2 hgs
  simp only [nonLocalRbmState_apply] at hexp
  rw [h2, h3, h4] at hexp
  rw [hexp]
  ext S
  simp
  ring

private lemma exists_sinh_div_cosh_eq {t : ℂ} (ht1 : t ≠ 1) (htm1 : t ≠ -1) :
    ∃ z : ℂ, Complex.cosh z ≠ 0 ∧ Complex.sinh z = t * Complex.cosh z ∧
      Complex.cosh z ^ 2 * (1 - t ^ 2) = 1 := by
  have hden : 1 - t ≠ 0 := fun h ↦ ht1 (by linear_combination -h)
  set ζ : ℂ := (1 + t) / (1 - t)
  have hζ : ζ ≠ 0 := div_ne_zero (fun h ↦ htm1 (by linear_combination h)) hden
  set z : ℂ := Complex.log ζ / 2; have hexp_ne : Complex.exp z ≠ 0 := Complex.exp_ne_zero z
  have hexp_sq : Complex.exp z ^ 2 = ζ := by
    rw [← Complex.exp_nat_mul, show (2 : ℕ) * z = Complex.log ζ by simp only [z]; push_cast; ring,
      Complex.exp_log hζ]
  have hcosh_val : Complex.cosh z = 1 / ((1 - t) * Complex.exp z) := by
    rw [Complex.cosh, Complex.exp_neg, show (Complex.exp z + (Complex.exp z)⁻¹) / 2 =
        (Complex.exp z ^ 2 + 1) / (2 * Complex.exp z) by field_simp [hexp_ne],
      hexp_sq]; simp only [ζ]; field_simp [hden, hexp_ne]; ring
  have hratio : Complex.sinh z = t * Complex.cosh z := by
    rw [Complex.sinh, Complex.exp_neg, show (Complex.exp z - (Complex.exp z)⁻¹) / 2 =
        (Complex.exp z ^ 2 - 1) / (2 * Complex.exp z) by field_simp [hexp_ne],
      hexp_sq, hcosh_val]; simp only [ζ]; field_simp [hden, hexp_ne]; ring
  have hid := Complex.cosh_sq_sub_sinh_sq z; rw [hratio] at hid
  exact ⟨z, by rw [hcosh_val]; exact one_div_ne_zero (mul_ne_zero hden hexp_ne),
    hratio, by linear_combination hid⟩

private lemma exists_nonLocalRbm_with_exact_ratios (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Lx ≡ 3 [MOD 4]) (hLy : Ly ≡ 3 [MOD 4])
    (c00 c01 c10 c11 : ℂ) (hc00 : c00 ≠ 0) (hc01 : c01 ≠ 0) (hc10 : c10 ≠ 0) (hc11 : c11 ≠ 0)
    (hd1 : c01 * c11 - c00 * c10 ≠ 0) (hd2 : c10 * c11 - c00 * c01 ≠ 0)
    (hd3 : c01 * c10 - c00 * c11 ≠ 0) :
    ∃ (bx «by» bz κ : ℂ), κ ≠ 0 ∧
      nonLocalRbmWave (nonLocalRbmQuarterPiParams bx «by» bz) Lx Ly (configS1 Lx Ly) = κ * c00 ∧
      nonLocalRbmWave (nonLocalRbmQuarterPiParams bx «by» bz) Lx Ly (configS2 Lx Ly) = κ * c01 ∧
      nonLocalRbmWave (nonLocalRbmQuarterPiParams bx «by» bz) Lx Ly (configS3 Lx Ly) = κ * c10 ∧
      nonLocalRbmWave (nonLocalRbmQuarterPiParams bx «by» bz) Lx Ly (configS4 Lx Ly) = κ * c11 ∧
      ‖κ‖ ^ 2 * (‖c01 * c11 - c00 * c10‖ * ‖c10 * c11 - c00 * c01‖ * ‖c01 * c10 - c00 * c11‖) =
        ‖8 * (2 : ℂ) ^ (2 * (Lx * Ly))‖ ^ 2 * (‖c00‖ * ‖c01‖ * ‖c10‖ * ‖c11‖) := by
  have hprod_ne : c01 * c10 * c11 ≠ 0 := mul_ne_zero (mul_ne_zero hc01 hc10) hc11
  set lam_sq : ℂ := -c00 / (c01 * c10 * c11)
  have hlam_sq_ne : lam_sq ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc00) hprod_ne
  set lam : ℂ := Complex.exp (Complex.log lam_sq / 2)
  have hlam_ne : lam ≠ 0 := Complex.exp_ne_zero _
  have hlam2 : lam ^ 2 = lam_sq := by
    rw [sq, ← Complex.exp_add, show Complex.log lam_sq / 2 + Complex.log lam_sq / 2 =
      Complex.log lam_sq by ring, Complex.exp_log hlam_sq_ne]
  set u : ℂ := lam * c10; set v : ℂ := lam * c01; set w : ℂ := lam * c11
  have h1u2 : 1 + u ^ 2 = (c01 * c11 - c00 * c10) / (c01 * c11) := by
    rw [show u ^ 2 = lam ^ 2 * c10 ^ 2 by simp only [u]; ring, hlam2]
    simp only [lam_sq]; field_simp [hc01, hc10, hc11]; ring
  have h1v2 : 1 + v ^ 2 = (c10 * c11 - c00 * c01) / (c10 * c11) := by
    rw [show v ^ 2 = lam ^ 2 * c01 ^ 2 by simp only [v]; ring, hlam2]
    simp only [lam_sq]; field_simp [hc01, hc10, hc11]; ring
  have h1w2 : 1 + w ^ 2 = (c01 * c10 - c00 * c11) / (c01 * c10) := by
    rw [show w ^ 2 = lam ^ 2 * c11 ^ 2 by simp only [w]; ring, hlam2]
    simp only [lam_sq]; field_simp [hc01, hc10, hc11]; ring
  have h1sq (q : ℂ) : 1 - (-Complex.I * q) ^ 2 = 1 + q ^ 2 := by
    linear_combination -q ^ 2 * Complex.I_sq
  have hIq (q : ℂ) : Complex.I * (-Complex.I * q) = q := by
    linear_combination -q * Complex.I_mul_I
  have htx_ne : 1 - (-Complex.I * u) ^ 2 ≠ 0 := by
    rw [h1sq, h1u2]; exact div_ne_zero hd1 (mul_ne_zero hc01 hc11)
  have hty_ne : 1 - (-Complex.I * v) ^ 2 ≠ 0 := by
    rw [h1sq, h1v2]; exact div_ne_zero hd2 (mul_ne_zero hc10 hc11)
  have htz_ne : 1 - (-Complex.I * w) ^ 2 ≠ 0 := by
    rw [h1sq, h1w2]; exact div_ne_zero hd3 (mul_ne_zero hc01 hc10)
  obtain ⟨zx, hcx_ne, hsx, hsqx⟩ := exists_sinh_div_cosh_eq (t := -Complex.I * u)
    (fun h ↦ htx_ne (by rw [h]; norm_num)) (fun h ↦ htx_ne (by rw [h]; norm_num))
  obtain ⟨zy, hcy_ne, hsy, hsqy⟩ := exists_sinh_div_cosh_eq (t := -Complex.I * v)
    (fun h ↦ hty_ne (by rw [h]; norm_num)) (fun h ↦ hty_ne (by rw [h]; norm_num))
  obtain ⟨bz, hcz_ne, hsz, hsqz⟩ := exists_sinh_div_cosh_eq (t := -Complex.I * w)
    (fun h ↦ htz_ne (by rw [h]; norm_num)) (fun h ↦ htz_ne (by rw [h]; norm_num))
  set bx : ℂ := zx + (Real.pi / 4 : ℂ) * Complex.I
  set «by» : ℂ := zy + (Real.pi / 4 : ℂ) * Complex.I
  set C : ℂ := 8 * (2 : ℂ) ^ (2 * (Lx * Ly))
  set M : ℂ := Complex.cosh bz * Complex.cosh zx * Complex.cosh zy; set κ : ℂ := C * M * lam
  have hC_ne : C ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))
  refine ⟨bx, «by», bz, κ, mul_ne_zero (mul_ne_zero hC_ne
      (mul_ne_zero (mul_ne_zero hcz_ne hcx_ne) hcy_ne)) hlam_ne, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nonLocalRbmWave_sector00 _ _ _ _ _ hLx hLy,
      show bx + (Real.pi / 4 : ℂ) * Complex.I = zx + (Real.pi / 2 : ℂ) * Complex.I by
        simp only [bx]; ring,
      show «by» + (Real.pi / 4 : ℂ) * Complex.I = zy + (Real.pi / 2 : ℂ) * Complex.I by
        simp only [«by»]; ring,
      cosh_add_halfPi_I, cosh_add_halfPi_I, cosh_add_halfPi_I, hsx, hsy, hsz,
      show C * (-(Complex.I * (-Complex.I * u * Complex.cosh zx)) *
          (Complex.I * (-Complex.I * v * Complex.cosh zy)) *
          (Complex.I * (-Complex.I * w * Complex.cosh bz))) =
        C * M * (-((Complex.I * (-Complex.I * u)) * (Complex.I * (-Complex.I * v)) *
          (Complex.I * (-Complex.I * w)))) by simp only [M]; ring, hIq, hIq, hIq,
      show -(u * v * w) = lam * c00 by rw [show -(u * v * w) = -(lam ^ 2 * (c01 * c10 * c11)) *
        lam by simp only [u, v, w]; ring, hlam2]; simp only [lam_sq]; field_simp [hprod_ne]]
    simp only [κ]; ring
  · rw [nonLocalRbmWave_sector01 _ _ _ _ _ hLx hLy, show bx - (Real.pi / 4 : ℂ) * Complex.I = zx
        by simp only [bx]; ring, show «by» + (Real.pi / 4 : ℂ) * Complex.I =
        zy + (Real.pi / 2 : ℂ) * Complex.I by simp only [«by»]; ring,
      cosh_add_halfPi_I, hsy, ← mul_assoc Complex.I (-Complex.I * v), hIq]
    simp only [M, v, κ]; ring
  · rw [nonLocalRbmWave_sector10 _ _ _ _ _ hLx hLy, show bx + (Real.pi / 4 : ℂ) * Complex.I =
        zx + (Real.pi / 2 : ℂ) * Complex.I by simp only [bx]; ring,
      show «by» - (Real.pi / 4 : ℂ) * Complex.I = zy by simp only [«by»]; ring,
      cosh_add_halfPi_I, hsx, ← mul_assoc Complex.I (-Complex.I * u), hIq]
    simp only [M, u, κ]; ring
  · rw [nonLocalRbmWave_sector11 _ _ _ _ _ hLx hLy, show bx - (Real.pi / 4 : ℂ) * Complex.I = zx
        by simp only [bx]; ring, show «by» - (Real.pi / 4 : ℂ) * Complex.I = zy by
        simp only [«by»]; ring, cosh_sub_halfPi_I, hsz, show C * (-Complex.cosh zx *
        Complex.cosh zy * (-Complex.I * (-Complex.I * w * Complex.cosh bz))) =
        C * M * (Complex.I * (-Complex.I * w)) by simp only [M]; ring, hIq]; simp only [κ]; ring
  · have hM2 : M ^ 2 * ((1 + u ^ 2) * (1 + v ^ 2) * (1 + w ^ 2)) = 1 := by
      rw [← h1sq u, ← h1sq v, ← h1sq w, show M ^ 2 * ((1 - (-Complex.I * u) ^ 2) *
        (1 - (-Complex.I * v) ^ 2) * (1 - (-Complex.I * w) ^ 2)) =
        (Complex.cosh bz ^ 2 * (1 - (-Complex.I * w) ^ 2)) * (Complex.cosh zx ^ 2 *
          (1 - (-Complex.I * u) ^ 2)) * (Complex.cosh zy ^ 2 * (1 - (-Complex.I * v) ^ 2)) by
          simp only [M]; ring, hsqz, hsqx, hsqy]; ring
    have hκ2_id : κ ^ 2 * ((c01 * c11 - c00 * c10) * (c10 * c11 - c00 * c01) *
        (c01 * c10 - c00 * c11)) = C ^ 2 * (-c00 * c01 * c10 * c11) := by
      rw [show (c01 * c11 - c00 * c10) * (c10 * c11 - c00 * c01) * (c01 * c10 - c00 * c11) =
          ((1 + u ^ 2) * (1 + v ^ 2) * (1 + w ^ 2)) * (c01 * c10 * c11) ^ 2 by
          rw [h1u2, h1v2, h1w2]; field_simp [hc01, hc10, hc11],
        show κ ^ 2 * (((1 + u ^ 2) * (1 + v ^ 2) * (1 + w ^ 2)) * (c01 * c10 * c11) ^ 2) =
          C ^ 2 * (M ^ 2 * ((1 + u ^ 2) * (1 + v ^ 2) * (1 + w ^ 2))) *
            (lam ^ 2 * (c01 * c10 * c11) ^ 2) by simp only [κ]; ring,
        hM2, hlam2]; simp only [lam_sq]; field_simp [hprod_ne]
    have hnorm := congr_arg norm hκ2_id; simp only [norm_mul, norm_pow, norm_neg] at hnorm
    linarith [show ‖c00‖ * ‖c01‖ * ‖c10‖ * ‖c11‖ = ‖c00‖ * (‖c01‖ * (‖c10‖ * ‖c11‖)) by ring,
      show ‖c01 * c11 - c00 * c10‖ * ‖c10 * c11 - c00 * c01‖ * ‖c01 * c10 - c00 * c11‖ =
        ‖c01 * c11 - c00 * c10‖ * (‖c10 * c11 - c00 * c01‖ * ‖c01 * c10 - c00 * c11‖) by ring]

/-- **Constructive $1 : 2 : 3 : 4$ Ground-State Solution (Section 6 & Appendix D)**: there exist
bias parameters $(b_x, b_y, b_z) \in \mathbb{C}^3$ such that the non-local RBM reproduces the
unnormalized ground-state amplitude ratio $\Psi_M(S_1) : \Psi_M(S_2) : \Psi_M(S_3) : \Psi_M(S_4) =
1 : 2 : 3 : 4$. -/
theorem nonLocalRbm_one_two_three_four_solution (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Lx ≡ 3 [MOD 4]) (hLy : Ly ≡ 3 [MOD 4]) :
    ∃ bx «by» bz : ℂ, let P := nonLocalRbmQuarterPiParams bx «by» bz
      nonLocalRbmWave P Lx Ly (configS1 Lx Ly) ≠ 0 ∧
      nonLocalRbmWave P Lx Ly (configS2 Lx Ly) = 2 * nonLocalRbmWave P Lx Ly (configS1 Lx Ly) ∧
      nonLocalRbmWave P Lx Ly (configS3 Lx Ly) = 3 * nonLocalRbmWave P Lx Ly (configS1 Lx Ly) ∧
      nonLocalRbmWave P Lx Ly (configS4 Lx Ly) =
        4 * nonLocalRbmWave P Lx Ly (configS1 Lx Ly) := by
  obtain ⟨bx, «by», bz, κ, hκ, h1, h2, h3, h4, _⟩ := exists_nonLocalRbm_with_exact_ratios Lx Ly
    hLx hLy 1 2 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨bx, «by», bz, by rw [h1, mul_one]; exact hκ,
    by rw [h1, h2]; ring, by rw [h1, h3]; ring, by rw [h1, h4]; ring⟩

/-- **Exact Solvability for Generic Non-Degenerate Ground States (Section 6 & Appendix D)**:
for any target ground-state amplitudes $(c_{00}, c_{01}, c_{10}, c_{11}) \in \mathbb{C}^4$ with
$c_{00}, c_{01}, c_{10}, c_{11} \neq 0$ and non-degenerate cross-products
$c_{00}c_{10} \neq c_{01}c_{11}$, $c_{00}c_{01} \neq c_{10}c_{11}$,
$c_{00}c_{11} \neq c_{01}c_{10}$, there exist $(b_x, b_y, b_z) \in \mathbb{C}^3$ and
$\kappa \in \mathbb{C}^{\times}$ such that $\Psi_M(S_{ij}) = \kappa c_{ij}$ across all four
logical sectors. -/
theorem nonLocalRbm_arbitrary_exact_solution (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Lx ≡ 3 [MOD 4]) (hLy : Ly ≡ 3 [MOD 4])
    (c00 c01 c10 c11 : ℂ) (hc00 : c00 ≠ 0) (hc01 : c01 ≠ 0) (hc10 : c10 ≠ 0) (hc11 : c11 ≠ 0)
    (hd1 : c00 * c10 ≠ c01 * c11) (hd2 : c00 * c01 ≠ c10 * c11)
    (hd3 : c00 * c11 ≠ c01 * c10) :
    ∃ (bx «by» bz κ : ℂ), κ ≠ 0 ∧ let P := nonLocalRbmQuarterPiParams bx «by» bz
      nonLocalRbmWave P Lx Ly (configS1 Lx Ly) = κ * c00 ∧
      nonLocalRbmWave P Lx Ly (configS2 Lx Ly) = κ * c01 ∧
      nonLocalRbmWave P Lx Ly (configS3 Lx Ly) = κ * c10 ∧
      nonLocalRbmWave P Lx Ly (configS4 Lx Ly) = κ * c11 := by
  have ⟨bx, «by», bz, κ, hκ, h1, h2, h3, h4, _⟩ :=
    exists_nonLocalRbm_with_exact_ratios Lx Ly hLx hLy c00 c01 c10 c11 hc00 hc01 hc10 hc11
      (sub_ne_zero.mpr hd1.symm) (sub_ne_zero.mpr hd2.symm) (sub_ne_zero.mpr hd3.symm)
  exact ⟨bx, «by», bz, κ, hκ, h1, h2, h3, h4⟩

private lemma nonLocalRbmState_eq_smul_of_waves {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx2 : 2 ≤ Lx) (hLy2 : 2 ≤ Ly) (bx «by» bz κ : ℂ)
    {ψ : QubitSpace (numQubits Lx Ly)} (hψ : IsToricGroundState Lx Ly ψ)
    (h1 : nonLocalRbmWave (nonLocalRbmQuarterPiParams bx «by» bz) Lx Ly (configS1 Lx Ly) =
      κ * ψ.ofLp (configS1 Lx Ly))
    (h2 : nonLocalRbmWave (nonLocalRbmQuarterPiParams bx «by» bz) Lx Ly (configS2 Lx Ly) =
      κ * ψ.ofLp (configS2 Lx Ly))
    (h3 : nonLocalRbmWave (nonLocalRbmQuarterPiParams bx «by» bz) Lx Ly (configS3 Lx Ly) =
      κ * ψ.ofLp (configS3 Lx Ly))
    (h4 : nonLocalRbmWave (nonLocalRbmQuarterPiParams bx «by» bz) Lx Ly (configS4 Lx Ly) =
      κ * ψ.ofLp (configS4 Lx Ly)) :
    nonLocalRbmState (nonLocalRbmQuarterPiParams bx «by» bz) Lx Ly = κ • ψ := by
  have hrbm := isToricGroundState_eq_basis_expansion hLx2 hLy2
    (nonLocalRbmState_isToricGroundState bx «by» bz Lx Ly hLx2 hLy2)
  have hψexp := isToricGroundState_eq_basis_expansion hLx2 hLy2 hψ
  simp only [nonLocalRbmState_apply] at hrbm
  rw [h1, h2, h3, h4] at hrbm
  conv_rhs => rw [hψexp]
  rw [hrbm]
  ext S; simp; ring

/-- Full Hilbert-space exact ground-state representation: for every generic non-degenerate toric
code ground state $|\psi\rangle$ on a $(4k+3) \times (4m+3)$ torus, there exist biases
$(b_x, b_y, b_z)$ and $\kappa \in \mathbb{C}^{\times}$ such that
`nonLocalRbmState (nonLocalRbmQuarterPiParams bx by bz) Lx Ly = κ • ψ`. -/
theorem nonLocalRbmState_exact_groundState (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Lx ≡ 3 [MOD 4]) (hLy : Ly ≡ 3 [MOD 4]) {ψ : QubitSpace (numQubits Lx Ly)}
    (hψ : IsToricGroundState Lx Ly ψ)
    (hc00 : ψ.ofLp (configS1 Lx Ly) ≠ 0) (hc01 : ψ.ofLp (configS2 Lx Ly) ≠ 0)
    (hc10 : ψ.ofLp (configS3 Lx Ly) ≠ 0) (hc11 : ψ.ofLp (configS4 Lx Ly) ≠ 0)
    (hd1 : ψ.ofLp (configS1 Lx Ly) * ψ.ofLp (configS3 Lx Ly) ≠
      ψ.ofLp (configS2 Lx Ly) * ψ.ofLp (configS4 Lx Ly))
    (hd2 : ψ.ofLp (configS1 Lx Ly) * ψ.ofLp (configS2 Lx Ly) ≠
      ψ.ofLp (configS3 Lx Ly) * ψ.ofLp (configS4 Lx Ly))
    (hd3 : ψ.ofLp (configS1 Lx Ly) * ψ.ofLp (configS4 Lx Ly) ≠
      ψ.ofLp (configS2 Lx Ly) * ψ.ofLp (configS3 Lx Ly)) :
    ∃ (bx «by» bz κ : ℂ), κ ≠ 0 ∧
      nonLocalRbmState (nonLocalRbmQuarterPiParams bx «by» bz) Lx Ly = κ • ψ := by
  have hLx2 : 2 ≤ Lx := by have : Lx % 4 = 3 := hLx; omega
  have hLy2 : 2 ≤ Ly := by have : Ly % 4 = 3 := hLy; omega
  obtain ⟨bx, «by», bz, κ, hκ, h1, h2, h3, h4⟩ := nonLocalRbm_arbitrary_exact_solution Lx Ly
    hLx hLy _ _ _ _ hc00 hc01 hc10 hc11 hd1 hd2 hd3
  exact ⟨bx, «by», bz, κ, hκ,
    nonLocalRbmState_eq_smul_of_waves hLx2 hLy2 bx «by» bz κ hψ h1 h2 h3 h4⟩

private lemma exists_perturbed_nondegenerate_quadruple (c00 c01 c10 c11 : ℂ) {η : ℝ}
    (hη : 0 < η) :
    ∃ c00' c01' c10' c11' : ℂ, c00' ≠ 0 ∧ c01' ≠ 0 ∧ c10' ≠ 0 ∧ c11' ≠ 0 ∧
      c01' * c11' - c00' * c10' ≠ 0 ∧ c10' * c11' - c00' * c01' ≠ 0 ∧
      c01' * c10' - c00' * c11' ≠ 0 ∧
      ‖c00' - c00‖ < η ∧ ‖c01' - c01‖ < η ∧ ‖c10' - c10‖ < η ∧ ‖c11' - c11‖ < η := by
  have pick_nz (c : ℂ) : ∃ c' : ℂ, c' ≠ 0 ∧ ‖c' - c‖ < η := by
    by_cases hc : c = 0
    · refine ⟨((η / 2 : ℝ) : ℂ), Complex.ofReal_ne_zero.mpr (by linarith), ?_⟩
      rw [hc, sub_zero, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
    · exact ⟨c, hc, by simp [hη]⟩
  obtain ⟨c00', hc00', h00⟩ := pick_nz c00; obtain ⟨c01', hc01', h01⟩ := pick_nz c01
  obtain ⟨c10', hc10', h10⟩ := pick_nz c10
  let forbidden : Finset ℂ :=
    {0, (c00' * c10') / c01', (c00' * c01') / c10', (c01' * c10') / c00'}
  let step : ℂ := ((η / 8 : ℝ) : ℂ)
  have hstep_ne : step ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  let cand : Finset ℂ := (Finset.range 5).image (fun k : ℕ ↦ c11 + (k : ℂ) * step)
  have hcard_cand : cand.card = 5 := by
    rw [Finset.card_image_of_injective _ fun k₁ k₂ h ↦ by
      have hsub : ((k₁ : ℂ) - (k₂ : ℂ)) * step = 0 := by linear_combination h
      exact Nat.cast_injective (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hstep_ne))]
    simp
  have hcard_lt : forbidden.card < cand.card := by
    have h4 : forbidden.card ≤ 4 := (Finset.card_insert_le _ _).trans (by
      have h3 := Finset.card_insert_le ((c00' * c10') / c01')
        ({(c00' * c01') / c10', (c01' * c10') / c00'} : Finset ℂ)
      have h2 := Finset.card_insert_le ((c00' * c01') / c10')
        ({(c01' * c10') / c00'} : Finset ℂ); simp at h2 h3; omega)
    omega
  obtain ⟨c11', hmem_cand, hnotmem⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  simp only [cand, Finset.mem_image, Finset.mem_range] at hmem_cand
  obtain ⟨k, hk5, rfl⟩ := hmem_cand
  simp only [forbidden, Finset.mem_insert, Finset.mem_singleton, not_or] at hnotmem
  obtain ⟨hc11', hne1, hne2, hne3⟩ := hnotmem
  refine ⟨c00', c01', c10', c11 + (k : ℂ) * step, hc00', hc01', hc10', hc11',
    fun h ↦ hne1 (by rw [eq_div_iff hc01']; linear_combination h),
    fun h ↦ hne2 (by rw [eq_div_iff hc10']; linear_combination h),
    fun h ↦ hne3 (by rw [eq_div_iff hc00']; linear_combination -h), h00, h01, h10, ?_⟩
  rw [show c11 + (k : ℂ) * step - c11 = (((k : ℝ) * (η / 8) : ℝ) : ℂ) by
    simp only [step]; push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hk4 : (k : ℝ) ≤ 4 := by exact_mod_cast (by omega : k ≤ 4)
  nlinarith

/-- **Universal Projective Ray Approximation (Section 6 & Appendix D)**: for **every** target
four-sector amplitude vector $(c_{00}, c_{01}, c_{10}, c_{11}) \in \mathbb{C}^4$ (including
zero-amplitude states such as $|01\rangle + |10\rangle + |11\rangle$ of Figure 23) and every
$\varepsilon > 0$, there exist bias parameters $(b_x, b_y, b_z) \in \mathbb{C}^3$ and a nonzero
normalization factor $\kappa \in \mathbb{C}^{\times}$ such that
$\|\kappa \Psi_M(S_{ij}) - c_{ij}\| < \varepsilon$ for all four logical sectors. -/
theorem nonLocalRbm_arbitrary_ray_approx (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Lx ≡ 3 [MOD 4]) (hLy : Ly ≡ 3 [MOD 4])
    (c00 c01 c10 c11 : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (bx «by» bz κ : ℂ), κ ≠ 0 ∧ let P := nonLocalRbmQuarterPiParams bx «by» bz
      ‖κ * nonLocalRbmWave P Lx Ly (configS1 Lx Ly) - c00‖ < ε ∧
      ‖κ * nonLocalRbmWave P Lx Ly (configS2 Lx Ly) - c01‖ < ε ∧
      ‖κ * nonLocalRbmWave P Lx Ly (configS3 Lx Ly) - c10‖ < ε ∧
      ‖κ * nonLocalRbmWave P Lx Ly (configS4 Lx Ly) - c11‖ < ε := by
  obtain ⟨c00', c01', c10', c11', hc00', hc01', hc10', hc11', hd1, hd2, hd3,
    h00, h01, h10, h11⟩ := exists_perturbed_nondegenerate_quadruple c00 c01 c10 c11 hε
  obtain ⟨bx, «by», bz, μ, hμ, h1, h2, h3, h4, _⟩ := exists_nonLocalRbm_with_exact_ratios Lx Ly
    hLx hLy c00' c01' c10' c11' hc00' hc01' hc10' hc11' hd1 hd2 hd3
  exact ⟨bx, «by», bz, μ⁻¹, inv_ne_zero hμ,
    by rw [h1, inv_mul_cancel_left₀ hμ]; exact h00,
    by rw [h2, inv_mul_cancel_left₀ hμ]; exact h01,
    by rw [h3, inv_mul_cancel_left₀ hμ]; exact h10,
    by rw [h4, inv_mul_cancel_left₀ hμ]; exact h11⟩

private lemma norm_add_four_le {E : Type*} [SeminormedAddGroup E] (x1 x2 x3 x4 : E) :
    ‖x1 + x2 + x3 + x4‖ ≤ ‖x1‖ + ‖x2‖ + ‖x3‖ + ‖x4‖ :=
  (norm_add_le _ x4).trans <| add_le_add
    ((norm_add_le _ x3).trans <| add_le_add (norm_add_le x1 x2) le_rfl) le_rfl

private lemma hilbert_basis_error_bound {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    {a00 a01 a10 a11 ε : ℝ} (hε : 0 < ε)
    (h00 : a00 < ε / (4 * (‖groundBasis00 Lx Ly‖ + ‖groundBasis01 Lx Ly‖ +
      ‖groundBasis10 Lx Ly‖ + ‖groundBasis11 Lx Ly‖ + 1)))
    (h01 : a01 < ε / (4 * (‖groundBasis00 Lx Ly‖ + ‖groundBasis01 Lx Ly‖ +
      ‖groundBasis10 Lx Ly‖ + ‖groundBasis11 Lx Ly‖ + 1)))
    (h10 : a10 < ε / (4 * (‖groundBasis00 Lx Ly‖ + ‖groundBasis01 Lx Ly‖ +
      ‖groundBasis10 Lx Ly‖ + ‖groundBasis11 Lx Ly‖ + 1)))
    (h11 : a11 < ε / (4 * (‖groundBasis00 Lx Ly‖ + ‖groundBasis01 Lx Ly‖ +
      ‖groundBasis10 Lx Ly‖ + ‖groundBasis11 Lx Ly‖ + 1))) :
    a00 * ‖groundBasis00 Lx Ly‖ + a01 * ‖groundBasis01 Lx Ly‖ +
      a10 * ‖groundBasis10 Lx Ly‖ + a11 * ‖groundBasis11 Lx Ly‖ < ε := by
  set M : ℝ := ‖groundBasis00 Lx Ly‖ + ‖groundBasis01 Lx Ly‖ +
    ‖groundBasis10 Lx Ly‖ + ‖groundBasis11 Lx Ly‖ + 1
  have hM : 0 < M := by positivity
  have q00 : a00 * ‖groundBasis00 Lx Ly‖ ≤ (ε / (4 * M)) * ‖groundBasis00 Lx Ly‖ :=
    mul_le_mul_of_nonneg_right h00.le (norm_nonneg _)
  have q01 : a01 * ‖groundBasis01 Lx Ly‖ ≤ (ε / (4 * M)) * ‖groundBasis01 Lx Ly‖ :=
    mul_le_mul_of_nonneg_right h01.le (norm_nonneg _)
  have q10 : a10 * ‖groundBasis10 Lx Ly‖ ≤ (ε / (4 * M)) * ‖groundBasis10 Lx Ly‖ :=
    mul_le_mul_of_nonneg_right h10.le (norm_nonneg _)
  have q11 : a11 * ‖groundBasis11 Lx Ly‖ ≤ (ε / (4 * M)) * ‖groundBasis11 Lx Ly‖ :=
    mul_le_mul_of_nonneg_right h11.le (norm_nonneg _)
  have hle : a00 * ‖groundBasis00 Lx Ly‖ + a01 * ‖groundBasis01 Lx Ly‖ +
      a10 * ‖groundBasis10 Lx Ly‖ + a11 * ‖groundBasis11 Lx Ly‖ ≤ (ε / (4 * M)) * M := by
    nlinarith [show 0 ≤ ε / (4 * M) by positivity]
  have hlt : (ε / (4 * M)) * M < ε := by
    rw [show (ε / (4 * M)) * M = ε / 4 by field_simp [hM.ne']]
    linarith
  exact lt_of_le_of_lt hle hlt

private lemma nonLocalRbmState_sub_basis_norm_lt {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx2 : 2 ≤ Lx) (hLy2 : 2 ≤ Ly) (bx «by» bz κ1 κ2 : ℂ)
    {ψ : QubitSpace (numQubits Lx Ly)} (hψ : IsToricGroundState Lx Ly ψ) {ε : ℝ} (hε : 0 < ε)
    (h00 : ‖κ1 * nonLocalRbmWave (nonLocalRbmQuarterPiParams bx «by» bz) Lx Ly (configS1 Lx Ly) -
      κ2 * ψ.ofLp (configS1 Lx Ly)‖ <
      ε / (4 * (‖groundBasis00 Lx Ly‖ + ‖groundBasis01 Lx Ly‖ +
        ‖groundBasis10 Lx Ly‖ + ‖groundBasis11 Lx Ly‖ + 1)))
    (h01 : ‖κ1 * nonLocalRbmWave (nonLocalRbmQuarterPiParams bx «by» bz) Lx Ly (configS2 Lx Ly) -
      κ2 * ψ.ofLp (configS2 Lx Ly)‖ <
      ε / (4 * (‖groundBasis00 Lx Ly‖ + ‖groundBasis01 Lx Ly‖ +
        ‖groundBasis10 Lx Ly‖ + ‖groundBasis11 Lx Ly‖ + 1)))
    (h10 : ‖κ1 * nonLocalRbmWave (nonLocalRbmQuarterPiParams bx «by» bz) Lx Ly (configS3 Lx Ly) -
      κ2 * ψ.ofLp (configS3 Lx Ly)‖ <
      ε / (4 * (‖groundBasis00 Lx Ly‖ + ‖groundBasis01 Lx Ly‖ +
        ‖groundBasis10 Lx Ly‖ + ‖groundBasis11 Lx Ly‖ + 1)))
    (h11 : ‖κ1 * nonLocalRbmWave (nonLocalRbmQuarterPiParams bx «by» bz) Lx Ly (configS4 Lx Ly) -
      κ2 * ψ.ofLp (configS4 Lx Ly)‖ <
      ε / (4 * (‖groundBasis00 Lx Ly‖ + ‖groundBasis01 Lx Ly‖ +
        ‖groundBasis10 Lx Ly‖ + ‖groundBasis11 Lx Ly‖ + 1))) :
    ‖κ1 • nonLocalRbmState (nonLocalRbmQuarterPiParams bx «by» bz) Lx Ly - κ2 • ψ‖ < ε := by
  have hrbm := isToricGroundState_eq_basis_expansion hLx2 hLy2
    (nonLocalRbmState_isToricGroundState bx «by» bz Lx Ly hLx2 hLy2)
  have hψexp := isToricGroundState_eq_basis_expansion hLx2 hLy2 hψ
  simp only [nonLocalRbmState_apply] at hrbm
  have hdiff : κ1 • nonLocalRbmState (nonLocalRbmQuarterPiParams bx «by» bz) Lx Ly - κ2 • ψ =
      (κ1 * nonLocalRbmWave (nonLocalRbmQuarterPiParams bx «by» bz) Lx Ly (configS1 Lx Ly) -
        κ2 * ψ.ofLp (configS1 Lx Ly)) • groundBasis00 Lx Ly +
      (κ1 * nonLocalRbmWave (nonLocalRbmQuarterPiParams bx «by» bz) Lx Ly (configS2 Lx Ly) -
        κ2 * ψ.ofLp (configS2 Lx Ly)) • groundBasis01 Lx Ly +
      (κ1 * nonLocalRbmWave (nonLocalRbmQuarterPiParams bx «by» bz) Lx Ly (configS3 Lx Ly) -
        κ2 * ψ.ofLp (configS3 Lx Ly)) • groundBasis10 Lx Ly +
      (κ1 * nonLocalRbmWave (nonLocalRbmQuarterPiParams bx «by» bz) Lx Ly (configS4 Lx Ly) -
        κ2 * ψ.ofLp (configS4 Lx Ly)) • groundBasis11 Lx Ly := by
    conv_lhs => rw [hrbm, hψexp]
    ext S; simp; ring
  rw [hdiff]
  refine lt_of_le_of_lt (norm_add_four_le _ _ _ _) ?_
  simp only [norm_smul]
  exact hilbert_basis_error_bound hε h00 h01 h10 h11

/-- **Universal Hilbert-Space Ground-State Density (Section 6)**: **every** toric code ground state
$|\psi\rangle \in \mathcal{H}_{\mathrm{GS}}$ on a $(4k+3) \times (4m+3)$ torus (with zero or
nonzero amplitudes) can be approximated arbitrarily closely in `QubitSpace` norm by a scalar
multiple of `nonLocalRbmState`. -/
theorem nonLocalRbmState_arbitrary_ray_approx (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Lx ≡ 3 [MOD 4]) (hLy : Ly ≡ 3 [MOD 4]) {ψ : QubitSpace (numQubits Lx Ly)}
    (hψ : IsToricGroundState Lx Ly ψ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (bx «by» bz κ : ℂ), κ ≠ 0 ∧
      ‖κ • nonLocalRbmState (nonLocalRbmQuarterPiParams bx «by» bz) Lx Ly - ψ‖ < ε := by
  have hLx2 : 2 ≤ Lx := by have : Lx % 4 = 3 := hLx; omega
  have hLy2 : 2 ≤ Ly := by have : Ly % 4 = 3 := hLy; omega
  set M : ℝ := ‖groundBasis00 Lx Ly‖ + ‖groundBasis01 Lx Ly‖ +
    ‖groundBasis10 Lx Ly‖ + ‖groundBasis11 Lx Ly‖ + 1
  have hη : 0 < ε / (4 * M) := div_pos hε (by positivity)
  obtain ⟨bx, «by», bz, κ, hκ, h1, h2, h3, h4⟩ := nonLocalRbm_arbitrary_ray_approx Lx Ly hLx hLy
    (ψ.ofLp (configS1 Lx Ly)) (ψ.ofLp (configS2 Lx Ly))
    (ψ.ofLp (configS3 Lx Ly)) (ψ.ofLp (configS4 Lx Ly)) hη
  refine ⟨bx, «by», bz, κ, hκ, ?_⟩
  simpa using nonLocalRbmState_sub_basis_norm_lt hLx2 hLy2 bx «by» bz κ 1 hψ hε
    (by simpa using h1) (by simpa using h2) (by simpa using h3) (by simpa using h4)

/-- Explicit Hilbert-space instantiation on the zero-amplitude target ground state
$|\psi\rangle = |01\rangle + |10\rangle + |11\rangle$ of Appendix D and Figure 23. -/
theorem nonLocalRbmState_figure23_approx (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Lx ≡ 3 [MOD 4]) (hLy : Ly ≡ 3 [MOD 4]) :
    let ψ := groundBasis01 Lx Ly + groundBasis10 Lx Ly + groundBasis11 Lx Ly
    IsToricGroundState Lx Ly ψ ∧
      ∀ {ε : ℝ}, 0 < ε → ∃ (bx «by» bz κ : ℂ), κ ≠ 0 ∧
        ‖κ • nonLocalRbmState (nonLocalRbmQuarterPiParams bx «by» bz) Lx Ly - ψ‖ < ε := by
  have hLx2 : 2 ≤ Lx := by have : Lx % 4 = 3 := hLx; omega
  have hLy2 : 2 ≤ Ly := by have : Ly % 4 = 3 := hLy; omega
  have h01 := groundBasis01_isToricGroundState Lx Ly hLx2 hLy2
  have h10 := groundBasis10_isToricGroundState Lx Ly hLx2 hLy2
  have h11 := groundBasis11_isToricGroundState Lx Ly hLx2 hLy2
  have hgs : IsToricGroundState Lx Ly
      (groundBasis01 Lx Ly + groundBasis10 Lx Ly + groundBasis11 Lx Ly) := by
    rw [isToricGroundState_iff] at h01 h10 h11 ⊢
    refine ⟨fun v ↦ ?_, fun f ↦ ?_⟩
    · simp only [map_add, h01.1 v, h10.1 v, h11.1 v]
    · simp only [map_add, h01.2 f, h10.2 f, h11.2 f]
  exact ⟨hgs, fun {ε} hε ↦ nonLocalRbmState_arbitrary_ray_approx Lx Ly hLx hLy hgs hε⟩

end

end Papers.arxiv_2407_01451
