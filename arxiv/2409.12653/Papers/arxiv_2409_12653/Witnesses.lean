module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Hamil, B. C. Lütfüoğlu, M. Merad,
   "Dunkl-Schrodinger Equation in Higher Dimension", arXiv:2409.12653 (v1),
   https://arxiv.org/abs/2409.12653, DOI: https://doi.org/10.1088/1402-4896/ada9b2. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12653.Operators
public import Papers.arxiv_2409_12653.ConfluentBridge
public import Papers.arxiv_2409_12653.PolarCoords
public import Papers.arxiv_2409_12653.Angular
public import Papers.arxiv_2409_12653.RadialHarmonic
public import Papers.arxiv_2409_12653.RadialCoulomb
public import Papers.arxiv_2409_12653.PolarChart
public import Papers.arxiv_2409_12653.BoundStates

import all Papers.arxiv_2409_12653.Operators
import all Papers.arxiv_2409_12653.ConfluentBridge
import all Papers.arxiv_2409_12653.PolarCoords
import all Papers.arxiv_2409_12653.Angular
import all Papers.arxiv_2409_12653.RadialHarmonic
import all Papers.arxiv_2409_12653.RadialCoulomb
import all Papers.arxiv_2409_12653.PolarChart
import all Papers.arxiv_2409_12653.BoundStates
import Mathlib.Tactic.Positivity

/-!
# Concrete 3D Non-Vacuity Witnesses for Polar Dunkl Bound-State Theorems

Proves unconditional concrete `d = 3` non-vacuity witnesses (`r₀ = 1`, `θ₀ = (π/4, π/4)`,
`μ = (0, 0, 0)`, `s = (1, 1, 1)`, `m = (0, 0)`, `n = 0`) showing that all hypotheses of
`dunklHarmonicHamiltonian_polarEigenfun`, `dunklSchrodingerOp_phoPotential_polarEigenfun`, and
`dunklSchrodingerOp_coulombPotential_polarEigenfun` hold simultaneously with nonvanishing
wavefunctions and exact eigenvalues:

* `Papers.arxiv_2409_12653.polar_harmonic_3d_witness`: `E₀ = 3 / 2`, `ψ(x) = exp(-1 / 2) ≠ 0`.
* `Papers.arxiv_2409_12653.polar_pho_3d_witness`: `E₀ = -2 + (5 / 2) √2`, `ψ(x) ≠ 0`.
* `Papers.arxiv_2409_12653.polar_coulomb_3d_witness`: `E₀ = -1 / 2`, `ψ(x) = exp(-1) ≠ 0`.
-/

public section

noncomputable section

open Finset Filter
open scoped Real Topology

namespace Papers.arxiv_2409_12653

section PolarNonVacuityWitnesses

private lemma witness3d_polarToCart_ne_zero :
    let θ₀ : Fin 2 → ℝ := ![Real.pi / 4, Real.pi / 4]
    (∀ j : Fin 3, polarToCart 3 1 θ₀ j ≠ 0) ∧
      (∀ k : Fin 2, 1 ≤ k.1 → 0 < Real.sin (θ₀ k)) := by
  intro θ₀
  have hs : Real.sin (Real.pi / 4) ≠ 0 := by rw [Real.sin_pi_div_four]; positivity
  have hc : Real.cos (Real.pi / 4) ≠ 0 := by rw [Real.cos_pi_div_four]; positivity
  have hs_pos : 0 < Real.sin (Real.pi / 4) := by rw [Real.sin_pi_div_four]; positivity
  have hp0 : (∏ k : Fin 2, if 1 ≤ k.1 then Real.sin (θ₀ k) else 1) = Real.sin (Real.pi / 4) := by
    rw [Fin.prod_univ_two]
    simp [θ₀]
  refine ⟨fun j ↦ ?_, fun k hk ↦ ?_⟩
  · fin_cases j
    · rw [polarToCart_zero (by omega), hp0]
      exact mul_ne_zero (mul_ne_zero one_ne_zero (by simp [θ₀])) hs
    · rw [polarToCart_one (by omega), hp0]
      exact mul_ne_zero (mul_ne_zero one_ne_zero (by simp [θ₀])) hs
    · rw [polarToCart_last (by omega)]
      exact mul_ne_zero one_ne_zero (by simp [θ₀])
  · fin_cases k
    · exact absurd hk (by decide)
    · simp [θ₀]

private lemma witness3d_angular_one :
    let μ : Fin 3 → ℝ := fun _ ↦ 0
    let s : Fin 3 → ℝ := fun _ ↦ 1
    let m : Fin 2 → ℕ := fun _ ↦ 0
    let θ₀ : Fin 2 → ℝ := ![Real.pi / 4, Real.pi / 4]
    polarAngularFactor s μ m ⟨0, by omega⟩ (θ₀ ⟨0, by omega⟩) = 1 ∧
      polarAngularFactor s μ m ⟨1, by omega⟩ (θ₀ ⟨1, by omega⟩) = 1 := by
  intro μ s m θ₀
  refine ⟨?_, ?_⟩
  · rw [polarAngularFactor_zero (by omega), angularSolFirst_apply]
    simp [s, m, Polynomial.jacobiPoly_zero]
  · rw [polarAngularFactor_of_pos s μ m (by decide : 1 ≤ (⟨1, by omega⟩ : Fin 2).1),
      angularSolAt_apply, angularSolHigher_apply]
    have htwo : twoPartialAngularNat s m (1 - 1) = 0 := by
      apply Nat.cast_injective (R := ℝ)
      rw [twoPartialAngularNat_eq, partialAngularSum_def, Fin.sum_univ_two,
        show (0 : Fin 2) = ⟨0, by omega⟩ from rfl,
        show (1 : Fin 2) = ⟨1, by omega⟩ from rfl,
        angularQuantumFamily_zero (by omega : 2 ≤ 3)]
      simp [s, m, angularQuantumNumFirst_def]
    simp only [htwo, pow_zero, mul_one, s, m, parityNat_one,
      Polynomial.jacobiPoly_zero, Polynomial.eval_one]

private lemma polarTotalQuantumL_three_trivial :
    polarTotalQuantumL (d := 3) (fun _ ↦ 1) (fun _ ↦ 0) = 0 := by
  rw [polarTotalQuantumL_def, Fin.sum_univ_two,
    show (0 : Fin 2) = ⟨0, by omega⟩ from rfl,
    show (1 : Fin 2) = ⟨1, by omega⟩ from rfl,
    angularQuantumFamily_zero (by omega),
    angularQuantumFamily_of_pos _ _ (by decide : 1 ≤ (⟨1, by omega⟩ : Fin 2).1)]
  simp [angularQuantumNumFirst_def, angularQuantumNumHigher_def]

/-- Concrete 3D non-vacuity witness for `dunklHarmonicHamiltonian_polarEigenfun` at
`d = 3, ħ = 1, mass = 1, ω = 1, μ = (0, 0, 0), s = (1, 1, 1), m = (0, 0), n = 0, r₀ = 1,
θ₀ = (π/4, π/4)`: `E₀ = 3 / 2`, `ψ(x) = exp(-1 / 2) ≠ 0`, and `H ψ(x) = (3 / 2) ψ(x)`. -/
theorem polar_harmonic_3d_witness :
    let μ : Fin 3 → ℝ := fun _ ↦ 0
    let s : Fin 3 → ℝ := fun _ ↦ 1
    let m : Fin 2 → ℕ := fun _ ↦ 0
    let θ₀ : Fin 2 → ℝ := ![Real.pi / 4, Real.pi / 4]
    let L := polarTotalQuantumL s m
    let E := harmonicEnergy 3 0 1 1 L (∑ j : Fin 3, μ j)
    let U := harmonicRadialEigenfun 1 1 1 L (∑ j : Fin 3, μ j) E 3
    E = 3 / 2 ∧
      polarTotalEigenfun U s μ m 1 θ₀ ≠ 0 ∧
      dunklHarmonicHamiltonian 1 1 1 μ
          (polarCartesianEigenfun (by omega : 2 ≤ 3) U s μ m θ₀) (polarToCart 3 1 θ₀) =
        E * polarTotalEigenfun U s μ m 1 θ₀ := by
  intro μ s m θ₀ L E U
  have hL : L = 0 := polarTotalQuantumL_three_trivial
  have hM : (∑ j : Fin 3, μ j) = 0 := by simp [μ]
  have hE : E = 3 / 2 := by
    dsimp only [E]
    rw [harmonicEnergy_dim_three, hL, hM]
    norm_num
  have hU1 : U 1 = Real.exp (-(1 / 2)) := by
    dsimp only [U]
    rw [harmonicRadialEigenfun_def]
    have hvar : harmonicRadialVar 1 1 1 1 = 1 := by rw [harmonicRadialVar_def]; norm_num
    rw [hvar, hL, hM, hE]
    dsimp only
    have ha : (0 : ℝ) + ((3 : ℕ) + 2 * 0) / 4 - (3 / 2 : ℝ) / (2 * 1 * 1) = 0 := by norm_num
    have hlag := confluentHypergeometric_neg_nat_eq_genLaguerre
      (b := ((3 : ℕ) + 2 * 0) / 2 + 2 * 0) 0
      (fun j hj ↦ (Nat.not_lt_zero j hj).elim) 1
    simp only [Nat.cast_zero, neg_zero, Nat.factorial_zero, Nat.cast_one, ascPochhammer_zero,
      Polynomial.eval_one, div_one, Polynomial.genLaguerre_zero] at hlag
    rw [ha, hlag]
    norm_num
  obtain ⟨hΘ0, hΘ1⟩ := witness3d_angular_one
  have hpsi_ne : polarTotalEigenfun U s μ m 1 θ₀ ≠ 0 := by
    rw [polarTotalEigenfun_def, Fin.prod_univ_two,
      show (0 : Fin 2) = ⟨0, by omega⟩ from rfl,
      show (1 : Fin 2) = ⟨1, by omega⟩ from rfl, hU1, hΘ0, hΘ1]
    positivity
  obtain ⟨hx₀, hsin_pos⟩ := witness3d_polarToCart_ne_zero
  have hb : ∀ kn : ℕ, (kn : ℝ) ≠ -(((3 : ℝ) + 2 * ∑ j : Fin 3, μ j) / 2 + 2 * L) := by
    intro kn hkn
    rw [hL, hM] at hkn
    have hk0 : (0 : ℝ) ≤ (kn : ℝ) := Nat.cast_nonneg kn
    linarith
  exact ⟨hE, hpsi_ne, dunklHarmonicHamiltonian_polarEigenfun (by omega : 2 ≤ 3)
    zero_lt_one zero_lt_one zero_lt_one μ s (fun _ ↦ Or.inl rfl) m 0 hb zero_lt_one
    hx₀ hsin_pos⟩

/-- Concrete 3D non-vacuity witness for `dunklSchrodingerOp_phoPotential_polarEigenfun` at
`d = 3, ħ = 1, mass = 1, D_e = 1, r_e = 1, μ = (0, 0, 0), s = (1, 1, 1), m = (0, 0), n = 0,
r₀ = 1, θ₀ = (π/4, π/4)`: exact corrected ground-state energy `E₀ = -2 + (5 / 2) √2`. -/
theorem polar_pho_3d_witness :
    let μ : Fin 3 → ℝ := fun _ ↦ 0
    let s : Fin 3 → ℝ := fun _ ↦ 1
    let m : Fin 2 → ℕ := fun _ ↦ 0
    let θ₀ : Fin 2 → ℝ := ![Real.pi / 4, Real.pi / 4]
    let ϖsq := separationConst μ (angularQuantumFamily s m)
    let Mtotal := ∑ j : Fin 3, μ j
    let E := phoEnergyExact 3 0 1 1 1 1 ϖsq Mtotal
    let U := phoRadialEigenfun 3 0 1 1 1 1 ϖsq Mtotal
    E = -2 + 5 / 2 * Real.sqrt 2 ∧
      polarTotalEigenfun U s μ m 1 θ₀ ≠ 0 ∧
      dunklSchrodingerOp 1 1 μ (fun y ↦ phoPotential 1 1 ‖y‖)
          (polarCartesianEigenfun (by omega : 2 ≤ 3) U s μ m θ₀) (polarToCart 3 1 θ₀) =
        E * polarTotalEigenfun U s μ m 1 θ₀ := by
  intro μ s m θ₀ ϖsq Mtotal E U
  have hL : polarTotalQuantumL s m = 0 := polarTotalQuantumL_three_trivial
  have hϖ : ϖsq = 0 := by
    dsimp only [ϖsq]
    rw [separationConst_def]
    change 4 * polarTotalQuantumL s m * _ = 0
    rw [hL]
    ring
  have hM : Mtotal = 0 := by simp [Mtotal, μ]
  have hsqrt94 : Real.sqrt (9 / 4 : ℝ) = 3 / 2 := by
    rw [show (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrad : (1 : ℝ) + (0 + (3 : ℝ) / 2) * (0 + (3 : ℝ) / 2 - 2) + 0 +
      2 * 1 * 1 * 1 ^ 2 / 1 ^ 2 = 9 / 4 := by norm_num
  have hE : E = -2 + 5 / 2 * Real.sqrt 2 := by
    dsimp only [E]
    rw [hϖ, hM, phoEnergyExact_def]
    simp only [Nat.cast_zero, Nat.cast_ofNat]
    rw [hrad, hsqrt94, show (1 : ℝ) / (1 * 1 ^ 2) = 1 by norm_num, Real.sqrt_one]
    ring
  have hU1_ne : U 1 ≠ 0 := by
    dsimp only [U]
    rw [hϖ, hM]
    exact pho_paper_energy_fails_exact_eigenfun.1
  obtain ⟨hΘ0, hΘ1⟩ := witness3d_angular_one
  have hpsi_ne : polarTotalEigenfun U s μ m 1 θ₀ ≠ 0 := by
    rw [polarTotalEigenfun_def, Fin.prod_univ_two,
      show (0 : Fin 2) = ⟨0, by omega⟩ from rfl,
      show (1 : Fin 2) = ⟨1, by omega⟩ from rfl, hΘ0, hΘ1, mul_one, mul_one]
    exact hU1_ne
  obtain ⟨hx₀, hsin_pos⟩ := witness3d_polarToCart_ne_zero
  have hdisc : 0 ≤ 1 + (∑ j : Fin 3, μ j + (3 : ℝ) / 2) *
      (∑ j : Fin 3, μ j + (3 : ℝ) / 2 - 2) +
      separationConst μ (angularQuantumFamily s m) + 2 * 1 * 1 * 1 ^ 2 / 1 ^ 2 := by
    change 0 ≤ 1 + (Mtotal + (3 : ℝ) / 2) * (Mtotal + (3 : ℝ) / 2 - 2) +
      ϖsq + 2 * 1 * 1 * 1 ^ 2 / 1 ^ 2
    rw [hM, hϖ, hrad]
    norm_num
  exact ⟨hE, hpsi_ne, dunklSchrodingerOp_phoPotential_polarEigenfun (by omega : 2 ≤ 3)
    zero_lt_one zero_lt_one zero_lt_one zero_lt_one μ s (fun _ ↦ Or.inl rfl) m 0
    hdisc zero_lt_one hx₀ hsin_pos⟩

/-- Concrete 3D non-vacuity witness for `dunklSchrodingerOp_coulombPotential_polarEigenfun` at
`d = 3, ħ = 1, mass = 1, e_charge = 1, μ = (0, 0, 0), s = (1, 1, 1), m = (0, 0), n = 0,
r₀ = 1, θ₀ = (π/4, π/4)`: `E₀ = -1 / 2`, `ψ(x) = exp(-1) ≠ 0`, and `H ψ(x) = (-1 / 2) ψ(x)`. -/
theorem polar_coulomb_3d_witness :
    let μ : Fin 3 → ℝ := fun _ ↦ 0
    let s : Fin 3 → ℝ := fun _ ↦ 1
    let m : Fin 2 → ℕ := fun _ ↦ 0
    let θ₀ : Fin 2 → ℝ := ![Real.pi / 4, Real.pi / 4]
    let L := polarTotalQuantumL s m
    let E := coulombEnergy 3 0 1 1 1 L (∑ j : Fin 3, μ j)
    let U := coulombRadialEigenfun 3 1 1 1 L (∑ j : Fin 3, μ j) E
    E = -(1 / 2) ∧
      polarTotalEigenfun U s μ m 1 θ₀ ≠ 0 ∧
      dunklSchrodingerOp 1 1 μ (fun y ↦ coulombRadialPotential 1 ‖y‖)
          (polarCartesianEigenfun (by omega : 2 ≤ 3) U s μ m θ₀) (polarToCart 3 1 θ₀) =
        E * polarTotalEigenfun U s μ m 1 θ₀ := by
  intro μ s m θ₀ L E U
  have hL : L = 0 := polarTotalQuantumL_three_trivial
  have hM : (∑ j : Fin 3, μ j) = 0 := by simp [μ]
  have hE : E = -(1 / 2) := by
    dsimp only [E]
    rw [hL, hM, coulombEnergy_three]
    norm_num
  have hb : ∀ kn : ℕ, (kn : ℝ) ≠ -coulombParamB 3 L (∑ j : Fin 3, μ j) := by
    rw [hL, hM]
    exact coulombParamB_not_negNat_of_pos (by rw [coulombParamB_def]; norm_num)
  have hU1 : U 1 = Real.exp (-1) := by
    dsimp only [U]
    rw [hL, hM, hE]
    have hlag := coulombRadialEigenfun_coulombEnergy_eq_laguerreEigenfun 3 0
      (ħ := 1) (m := 1) (e_charge := 1) (L := 0) (Mtotal := 0)
      zero_lt_one zero_lt_one one_ne_zero (by rw [coulombEffN_def]; norm_num)
      (coulombParamB_not_negNat_of_pos (by rw [coulombParamB_def]; norm_num)) 1
    have hE0 : coulombEnergy 3 0 1 1 1 0 0 = -(1 / 2) := by rw [coulombEnergy_three]; norm_num
    rw [hE0] at hlag
    rw [hlag, Nat.factorial_zero, Nat.cast_one, ascPochhammer_zero, Polynomial.eval_one,
      div_one, one_mul, coulomb_3d_ground_witness.2.2.1 1]
  obtain ⟨hΘ0, hΘ1⟩ := witness3d_angular_one
  have hpsi_ne : polarTotalEigenfun U s μ m 1 θ₀ ≠ 0 := by
    rw [polarTotalEigenfun_def, Fin.prod_univ_two,
      show (0 : Fin 2) = ⟨0, by omega⟩ from rfl,
      show (1 : Fin 2) = ⟨1, by omega⟩ from rfl, hU1, hΘ0, hΘ1]
    positivity
  obtain ⟨hx₀, hsin_pos⟩ := witness3d_polarToCart_ne_zero
  have hneff : 0 < coulombEffN 3 0 L (∑ j : Fin 3, μ j) := by
    rw [hL, hM, coulombEffN_def]
    norm_num
  exact ⟨hE, hpsi_ne, dunklSchrodingerOp_coulombPotential_polarEigenfun (by omega : 2 ≤ 3)
    zero_lt_one zero_lt_one one_ne_zero μ s (fun _ ↦ Or.inl rfl) m 0
    hneff hb zero_lt_one hx₀ hsin_pos⟩

end PolarNonVacuityWitnesses

end Papers.arxiv_2409_12653
