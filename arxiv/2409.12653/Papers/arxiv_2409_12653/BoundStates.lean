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
public import Papers.arxiv_2409_12653.PolarCoords
public import Papers.arxiv_2409_12653.Angular
public import Papers.arxiv_2409_12653.RadialHarmonic
public import Papers.arxiv_2409_12653.RadialCoulomb
public import Papers.arxiv_2409_12653.PolarChart

import Papers.arxiv_2409_12653.ConfluentBridge
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Full `d`-Dimensional Polar Bound-State Eigenfunctions

Synthesizes Sections 2.2, 3, 3.1, and 4 of `main.tex`
(`arXiv:2409.12653v1`) into complete `d`-dimensional Cartesian-space (`EuclideanSpace ℝ (Fin d)`)
eigenfunctions and bound-state eigenvalue theorems for the isotropic harmonic oscillator,
pseudoharmonic oscillator (PHO), and Coulomb potential:

* `polarCartesianEigenfun`: smooth (`ContDiffAt ℝ 2`) Cartesian-space separated polar wavefunction
  `ψ(y) = U(‖y‖) ∏_{k=0}^{d-2} Θ_k(θ_loc,k(y))` around `polarToCart d r₀ θ₀`.
* `dunklSchrodingerOp_polar_product`: general separated polar Dunkl–Schrödinger eigenvalue
  theorem on `EuclideanSpace ℝ (Fin d)`.
* `dunklHarmonicHamiltonian_polarEigenfun`: isotropic harmonic oscillator (`main.tex:205, 502`).
* `dunklSchrodingerOp_phoPotential_polarEigenfun`: pseudoharmonic oscillator (`main.tex:572`).
* `dunklSchrodingerOp_coulombPotential_polarEigenfun`: Coulomb potential (`main.tex:632`).
* `harmonicEnergy_uniform_mu`, `coulombEnergy_uniform_mu`: uniform-parameter specializations
  (`μ_j = μ₀`, `main.tex:110`).

## Main declarations

* `Papers.arxiv_2409_12653.polarCartesianEigenfun`,
  `Papers.arxiv_2409_12653.polarCartesianEigenfun_def`.
* `Papers.arxiv_2409_12653.dunklSchrodingerOp_polar_product`,
  `Papers.arxiv_2409_12653.dunklHarmonicHamiltonian_polarEigenfun`,
  `Papers.arxiv_2409_12653.dunklSchrodingerOp_phoPotential_polarEigenfun`,
  `Papers.arxiv_2409_12653.dunklSchrodingerOp_coulombPotential_polarEigenfun`.
* `Papers.arxiv_2409_12653.harmonicEnergy_uniform_mu`,
  `Papers.arxiv_2409_12653.coulombEnergy_uniform_mu`,
  `Papers.arxiv_2409_12653.harmonicEnergy_uniform_mu_tendsto_high_dim`,
  `Papers.arxiv_2409_12653.tendsto_sq_mul_coulombEnergy_uniform_mu`.

## Source correspondence

`main.tex` (`arXiv:2409.12653v1`), compiled Eqs. `(26)`, `(33)`,
`(42)`, `(54)`, `(64)`, `(65)`, `(74)` (`main.tex:232-241, 286-289, 335-340,
477-480, 571-576, 582-587, 631-636`).
-/

public section

noncomputable section

open Finset Filter
open scoped Real Topology

namespace Papers.arxiv_2409_12653

section PolarCartesianWavefunction

/-- Cartesian-space polar wavefunction `ψ(y)` defined in a neighborhood of `polarToCart d r₀ θ₀`
via smooth local polar coordinates `(‖y‖, θ_loc(y))`. -/
def polarCartesianEigenfun {d : ℕ} (hd : 2 ≤ d) (U : ℝ → ℝ) (s μ : Fin d → ℝ)
    (m : Fin (d - 1) → ℕ) (θ₀ : Fin (d - 1) → ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  U ‖y‖ * ∏ k : Fin (d - 1), polarAngularFactor s μ m k (polarLocalAngle hd θ₀ k y)

theorem polarCartesianEigenfun_def {d : ℕ} (hd : 2 ≤ d) (U : ℝ → ℝ) (s μ : Fin d → ℝ)
    (m : Fin (d - 1) → ℕ) (θ₀ : Fin (d - 1) → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    polarCartesianEigenfun hd U s μ m θ₀ y =
      U ‖y‖ * ∏ k : Fin (d - 1), polarAngularFactor s μ m k (polarLocalAngle hd θ₀ k y) := by
  rfl

private lemma contDiffAt_polarCartesianEigenfun {d : ℕ} (hd : 2 ≤ d) {U : ℝ → ℝ}
    (s μ : Fin d → ℝ) (m : Fin (d - 1) → ℕ) {r₀ : ℝ} {θ₀ : Fin (d - 1) → ℝ}
    (hr₀ : 0 < r₀) (hx₀ : ∀ j : Fin d, polarToCart d r₀ θ₀ j ≠ 0)
    (hsin_pos : ∀ k : Fin (d - 1), 1 ≤ k.1 → 0 < Real.sin (θ₀ k))
    (hU : ContDiffAt ℝ 2 U r₀) :
    ContDiffAt ℝ 2 (polarCartesianEigenfun hd U s μ m θ₀) (polarToCart d r₀ θ₀) := by
  obtain ⟨_, hcos₀, _⟩ := polarToCart_params_from_ne hd hx₀
  have hnorm_eq : ‖polarToCart d r₀ θ₀‖ = r₀ := by
    rw [norm_polarToCart hd, abs_of_pos hr₀]
  have hnorm_cd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖)
      (polarToCart d r₀ θ₀) := by
    have hsq_pos : 0 < ∑ j : Fin d, (polarToCart d r₀ θ₀ j) ^ 2 := by
      rw [sum_sq_polarToCart hd r₀ θ₀]; positivity
    have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) =
        fun y ↦ Real.sqrt (∑ j : Fin d, (y j) ^ 2) := by
      ext y; rw [EuclideanSpace.norm_eq]; simp only [Real.norm_eq_abs, sq_abs]
    rw [heq]
    have hsum_cd : ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ j : Fin d, (y j) ^ 2) :=
      ContDiff.sum fun j _ ↦ ContDiff.pow (contDiff_euclideanCoord j) 2
    exact ((contDiffAt_real_sqrt hsq_pos).comp
      (polarToCart d r₀ θ₀) hsum_cd.contDiffAt).of_le le_top
  have hrad_cd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ U ‖y‖)
      (polarToCart d r₀ θ₀) :=
    (hnorm_eq ▸ hU).comp (polarToCart d r₀ θ₀) hnorm_cd
  have hang_cd : ContDiffAt ℝ 2
      (fun y : EuclideanSpace ℝ (Fin d) ↦
        ∏ k : Fin (d - 1), polarAngularFactor s μ m k (polarLocalAngle hd θ₀ k y))
      (polarToCart d r₀ θ₀) := by
    refine contDiffAt_finset_prod Finset.univ _ _ fun k _ ↦ ?_
    refine ((contDiff_polarAngularFactor s μ m k).contDiffAt.of_le le_top).comp
      (polarToCart d r₀ θ₀)
      ((contDiffAt_polarLocalAngle_of_polar hd θ₀ k hx₀ ?_).of_le le_top)
    by_cases hk0 : k.1 = 0
    · simp only [hk0, ↓reduceIte]
      rw [show k = ⟨0, by omega⟩ from Fin.ext hk0,
        polarToCart_zero_eq_scale hd r₀ θ₀, polarToCart_one_eq_scale hd r₀ θ₀]
      exact branchBase_not_half_of_polar
        (polarScale_pos_of_sin_pos hr₀ hsin_pos (by decide : 1 ≤ (1 : ℕ)) (by omega))
        (hcos₀ ⟨0, by omega⟩) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    · simp only [hk0, ↓reduceIte]
      have hk1 : 1 ≤ k.1 := by omega
      rw [polarPrefixSq_polarToCart hd r₀ θ₀ hk1 (by omega),
        polarToCart_pos_eq_scale r₀ θ₀ hk1,
        Real.sqrt_sq (polarScale_pos_of_sin_pos hr₀ hsin_pos hk1 (by omega)).le,
        polarScale_succ_eq_sin_mul r₀ θ₀ hk1, mul_comm (Real.sin (θ₀ k))]
      exact branchBase_not_half_of_polar
        (polarScale_succ_pos_of_sin_pos hd hr₀ hsin_pos k) (hcos₀ k)
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  exact hrad_cd.mul hang_cd

private lemma contDiffAt_polarCartesianEigenfun_reflect {d : ℕ} (hd : 2 ≤ d) {U : ℝ → ℝ}
    (s μ : Fin d → ℝ) (m : Fin (d - 1) → ℕ) {r₀ : ℝ} {θ₀ : Fin (d - 1) → ℝ}
    (hr₀ : 0 < r₀) (hx₀ : ∀ j : Fin d, polarToCart d r₀ θ₀ j ≠ 0)
    (hsin_pos : ∀ k : Fin (d - 1), 1 ≤ k.1 → 0 < Real.sin (θ₀ k))
    (hU : ContDiffAt ℝ 2 U r₀) (j : Fin d) :
    ContDiffAt ℝ 2 (polarCartesianEigenfun hd U s μ m θ₀)
      (coordReflect j (polarToCart d r₀ θ₀)) := by
  obtain ⟨_, hcos₀, hsin₀⟩ := polarToCart_params_from_ne hd hx₀
  have hxj : ∀ i : Fin d, coordReflect j (polarToCart d r₀ θ₀) i ≠ 0 := fun i ↦ by
    rw [coordReflect_apply]
    split_ifs
    · exact neg_ne_zero.mpr (hx₀ i)
    · exact hx₀ i
  have hnorm_eq : ‖coordReflect j (polarToCart d r₀ θ₀)‖ = r₀ := by
    rw [norm_coordReflect, norm_polarToCart hd, abs_of_pos hr₀]
  have hnorm_cd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖)
      (coordReflect j (polarToCart d r₀ θ₀)) := by
    have hsq_pos : 0 < ∑ i : Fin d, (coordReflect j (polarToCart d r₀ θ₀) i) ^ 2 := by
      have h0 : 0 < (coordReflect j (polarToCart d r₀ θ₀) ⟨0, by omega⟩) ^ 2 :=
        sq_pos_of_ne_zero (hxj ⟨0, by omega⟩)
      exact lt_of_lt_of_le h0 (Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ _))
    have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) =
        fun y ↦ Real.sqrt (∑ i : Fin d, (y i) ^ 2) := by
      ext y; rw [EuclideanSpace.norm_eq]; simp only [Real.norm_eq_abs, sq_abs]
    rw [heq]
    have hsum_cd : ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, (y i) ^ 2) :=
      ContDiff.sum fun i _ ↦ ContDiff.pow (contDiff_euclideanCoord i) 2
    exact ((contDiffAt_real_sqrt hsq_pos).comp
      (coordReflect j (polarToCart d r₀ θ₀)) hsum_cd.contDiffAt).of_le le_top
  have hrad_cd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ U ‖y‖)
      (coordReflect j (polarToCart d r₀ θ₀)) :=
    (hnorm_eq ▸ hU).comp _ hnorm_cd
  have hang_cd : ContDiffAt ℝ 2
      (fun y : EuclideanSpace ℝ (Fin d) ↦
        ∏ k : Fin (d - 1), polarAngularFactor s μ m k (polarLocalAngle hd θ₀ k y))
      (coordReflect j (polarToCart d r₀ θ₀)) := by
    refine contDiffAt_finset_prod Finset.univ _ _ fun k _ ↦ ?_
    refine ((contDiff_polarAngularFactor s μ m k).contDiffAt.of_le le_top).comp _
      ((contDiffAt_polarLocalAngle_of_polar hd θ₀ k hxj ?_).of_le le_top)
    by_cases hk0 : k.1 = 0
    · simp only [hk0, ↓reduceIte]
      rw [show k = ⟨0, by omega⟩ from Fin.ext hk0]
      have hs1 := polarScale_pos_of_sin_pos hr₀ hsin_pos (by decide : 1 ≤ (1 : ℕ)) (by omega)
      by_cases hj0 : j = ⟨0, by omega⟩
      · subst hj0
        have hne10 : (⟨1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := by
          intro h; simp [Fin.ext_iff] at h
        rw [coordReflect_self, coordReflect_of_ne hne10,
          polarToCart_zero_eq_scale hd r₀ θ₀, polarToCart_one_eq_scale hd r₀ θ₀]
        exact branchBase_not_half_pi_sub_self hs1 (hcos₀ ⟨0, by omega⟩) (hsin₀ ⟨0, by omega⟩)
      · by_cases hj1 : j = ⟨1, by omega⟩
        · subst hj1
          have hne01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by
            intro h; simp [Fin.ext_iff] at h
          rw [coordReflect_self, coordReflect_of_ne hne01,
            polarToCart_zero_eq_scale hd r₀ θ₀, polarToCart_one_eq_scale hd r₀ θ₀]
          exact branchBase_not_half_neg_self hs1 (hcos₀ ⟨0, by omega⟩)
        · rw [coordReflect_of_ne (Ne.symm hj0), coordReflect_of_ne (Ne.symm hj1),
            polarToCart_zero_eq_scale hd r₀ θ₀, polarToCart_one_eq_scale hd r₀ θ₀]
          exact branchBase_not_half_of_polar hs1 (hcos₀ ⟨0, by omega⟩)
            (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    · simp only [hk0, ↓reduceIte]
      have hk1 : 1 ≤ k.1 := by omega
      rw [polarPrefixSq_coordReflect, polarPrefixSq_polarToCart hd r₀ θ₀ hk1 (by omega),
        Real.sqrt_sq (polarScale_pos_of_sin_pos hr₀ hsin_pos hk1 (by omega)).le,
        polarScale_succ_eq_sin_mul r₀ θ₀ hk1, mul_comm (Real.sin (θ₀ k))]
      by_cases hjk : (⟨k.1 + 1, by omega⟩ : Fin d) = j
      · rw [hjk, coordReflect_self, ← hjk, polarToCart_pos_eq_scale r₀ θ₀ hk1]
        exact branchBase_not_half_pi_sub_self
          (polarScale_succ_pos_of_sin_pos hd hr₀ hsin_pos k) (hcos₀ k) (hsin₀ k)
      · rw [coordReflect_of_ne hjk, polarToCart_pos_eq_scale r₀ θ₀ hk1]
        exact branchBase_not_half_of_polar
          (polarScale_succ_pos_of_sin_pos hd hr₀ hsin_pos k) (hcos₀ k)
          (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  exact hrad_cd.mul hang_cd

private lemma polarLocalAngle_reflect_pos_ne {d : ℕ} (hd : 2 ≤ d) {r₀ : ℝ}
    {θ₀ : Fin (d - 1) → ℝ} (hr₀ : 0 < r₀)
    (hcos₀ : ∀ k : Fin (d - 1), Real.cos (θ₀ k) ≠ 0)
    (hsin_pos : ∀ k : Fin (d - 1), 1 ≤ k.1 → 0 < Real.sin (θ₀ k))
    {j : Fin d} {k : Fin (d - 1)} (hk1 : 1 ≤ k.1)
    (hnej : (⟨k.1 + 1, by omega⟩ : Fin d) ≠ j) :
    polarLocalAngle hd θ₀ k (coordReflect j (polarToCart d r₀ θ₀)) = θ₀ k := by
  simp only [polarLocalAngle_of_pos hd θ₀ hk1,
    polarPrefixSq_coordReflect, coordReflect_of_ne hnej,
    polarPrefixSq_polarToCart hd r₀ θ₀ hk1 (by omega),
    polarToCart_pos_eq_scale r₀ θ₀ hk1]
  rw [Real.sqrt_sq (polarScale_pos_of_sin_pos hr₀ hsin_pos hk1 (by omega)).le,
    polarScale_succ_eq_sin_mul r₀ θ₀ hk1, mul_comm (Real.sin (θ₀ k)),
    branchAngle2_eq_of_close (polarScale_succ_pos_of_sin_pos hd hr₀ hsin_pos k) (hcos₀ k)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

private lemma polarCartesianEigenfun_reflect_zero {d : ℕ} (hd : 2 ≤ d) (U : ℝ → ℝ)
    (s μ : Fin d → ℝ) (m : Fin (d - 1) → ℕ) {r₀ : ℝ} {θ₀ : Fin (d - 1) → ℝ}
    (hr₀ : 0 < r₀) (hx₀ : ∀ j : Fin d, polarToCart d r₀ θ₀ j ≠ 0)
    (hsin_pos : ∀ k : Fin (d - 1), 1 ≤ k.1 → 0 < Real.sin (θ₀ k)) :
    polarCartesianEigenfun hd U s μ m θ₀ (coordReflect ⟨0, by omega⟩ (polarToCart d r₀ θ₀)) =
      U r₀ * ∏ k : Fin (d - 1), polarAngularFactor s μ m k
        (Function.update θ₀ ⟨0, by omega⟩ (Real.pi - θ₀ ⟨0, by omega⟩) k) := by
  obtain ⟨_, hcos₀, _⟩ := polarToCart_params_from_ne hd hx₀
  rw [polarCartesianEigenfun_def, norm_coordReflect, norm_polarToCart hd, abs_of_pos hr₀]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  by_cases hk0 : k.1 = 0
  · rw [show k = ⟨0, by omega⟩ from Fin.ext hk0]
    have hne10 : (⟨1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := by
      intro h; simp [Fin.ext_iff] at h
    simp only [polarLocalAngle_zero, Function.update_self, coordReflect_self,
      coordReflect_of_ne hne10,
      polarToCart_zero_eq_scale hd r₀ θ₀, polarToCart_one_eq_scale hd r₀ θ₀]
    obtain ⟨n, hn⟩ := branchAngle2_pi_sub
      (polarScale_pos_of_sin_pos hr₀ hsin_pos (by decide : 1 ≤ (1 : ℕ)) (by omega))
      (hcos₀ ⟨0, by omega⟩)
    rw [hn, polarAngularFactor_periodic]
  · have hne : k ≠ ⟨0, by omega⟩ := fun h ↦ hk0 (congrArg Fin.val h)
    have hnek0 : (⟨k.1 + 1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := by
      intro h; simp [Fin.ext_iff] at h
    rw [Function.update_of_ne hne,
      polarLocalAngle_reflect_pos_ne hd hr₀ hcos₀ hsin_pos (by omega) hnek0]

private lemma polarCartesianEigenfun_reflect_one {d : ℕ} (hd : 2 ≤ d) (U : ℝ → ℝ)
    (s μ : Fin d → ℝ) (m : Fin (d - 1) → ℕ) {r₀ : ℝ} {θ₀ : Fin (d - 1) → ℝ}
    (hr₀ : 0 < r₀) (hx₀ : ∀ j : Fin d, polarToCart d r₀ θ₀ j ≠ 0)
    (hsin_pos : ∀ k : Fin (d - 1), 1 ≤ k.1 → 0 < Real.sin (θ₀ k)) :
    polarCartesianEigenfun hd U s μ m θ₀ (coordReflect ⟨1, by omega⟩ (polarToCart d r₀ θ₀)) =
      U r₀ * ∏ k : Fin (d - 1), polarAngularFactor s μ m k
        (Function.update θ₀ ⟨0, by omega⟩ (-θ₀ ⟨0, by omega⟩) k) := by
  obtain ⟨_, hcos₀, _⟩ := polarToCart_params_from_ne hd hx₀
  rw [polarCartesianEigenfun_def, norm_coordReflect, norm_polarToCart hd, abs_of_pos hr₀]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  by_cases hk0 : k.1 = 0
  · rw [show k = ⟨0, by omega⟩ from Fin.ext hk0]
    have hne01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by
      intro h; simp [Fin.ext_iff] at h
    simp only [polarLocalAngle_zero, Function.update_self, coordReflect_self,
      coordReflect_of_ne hne01,
      polarToCart_zero_eq_scale hd r₀ θ₀, polarToCart_one_eq_scale hd r₀ θ₀]
    obtain ⟨n, hn⟩ := branchAngle2_neg
      (polarScale_pos_of_sin_pos hr₀ hsin_pos (by decide : 1 ≤ (1 : ℕ)) (by omega))
      (hcos₀ ⟨0, by omega⟩)
    rw [hn, polarAngularFactor_periodic]
  · have hne : k ≠ ⟨0, by omega⟩ := fun h ↦ hk0 (congrArg Fin.val h)
    have hnek1 : (⟨k.1 + 1, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by
      intro h; simp [Fin.ext_iff] at h; omega
    rw [Function.update_of_ne hne,
      polarLocalAngle_reflect_pos_ne hd hr₀ hcos₀ hsin_pos (by omega) hnek1]

private lemma polarCartesianEigenfun_reflect_ge {d : ℕ} (hd : 2 ≤ d) (U : ℝ → ℝ)
    (s μ : Fin d → ℝ) (m : Fin (d - 1) → ℕ) {r₀ : ℝ} {θ₀ : Fin (d - 1) → ℝ}
    (hr₀ : 0 < r₀) (hx₀ : ∀ j : Fin d, polarToCart d r₀ θ₀ j ≠ 0)
    (hsin_pos : ∀ k : Fin (d - 1), 1 ≤ k.1 → 0 < Real.sin (θ₀ k))
    {j : Fin d} (hj : 2 ≤ j.1) :
    polarCartesianEigenfun hd U s μ m θ₀ (coordReflect j (polarToCart d r₀ θ₀)) =
      U r₀ * ∏ k : Fin (d - 1), polarAngularFactor s μ m k
        (Function.update θ₀ ⟨j.1 - 1, by omega⟩ (Real.pi - θ₀ ⟨j.1 - 1, by omega⟩) k) := by
  obtain ⟨_, hcos₀, _⟩ := polarToCart_params_from_ne hd hx₀
  rw [polarCartesianEigenfun_def, norm_coordReflect, norm_polarToCart hd, abs_of_pos hr₀]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  by_cases hk0 : k.1 = 0
  · rw [show k = ⟨0, by omega⟩ from Fin.ext hk0]
    have hne : (⟨0, by omega⟩ : Fin (d - 1)) ≠ ⟨j.1 - 1, by omega⟩ := by
      intro h; simp [Fin.ext_iff] at h; omega
    have hne0j : (⟨0, by omega⟩ : Fin d) ≠ j := by
      intro h; simp [Fin.ext_iff] at h; omega
    have hne1j : (⟨1, by omega⟩ : Fin d) ≠ j := by
      intro h; simp [Fin.ext_iff] at h; omega
    simp only [polarLocalAngle_zero, Function.update_of_ne hne,
      coordReflect_of_ne hne0j, coordReflect_of_ne hne1j,
      polarToCart_zero_eq_scale hd r₀ θ₀, polarToCart_one_eq_scale hd r₀ θ₀]
    rw [branchAngle2_eq_of_close
      (polarScale_pos_of_sin_pos hr₀ hsin_pos (by decide : 1 ≤ (1 : ℕ)) (by omega))
      (hcos₀ ⟨0, by omega⟩) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  · have hk1 : 1 ≤ k.1 := by omega
    by_cases hkj : k.1 = j.1 - 1
    · rw [show k = ⟨j.1 - 1, by omega⟩ from Fin.ext hkj]
      have heq : (⟨j.1 - 1 + 1, by omega⟩ : Fin d) = j := by ext; simp; omega
      have hjm1 : j.1 - 1 < d - 1 := by omega
      have hcoord : coordReflect j (polarToCart d r₀ θ₀) ⟨j.1 - 1 + 1, by omega⟩ =
          -(polarToCart d r₀ θ₀ ⟨j.1 - 1 + 1, by omega⟩) := by
        rw [heq, coordReflect_self]
      have hsc_le :=
        (polarScale_pos_of_sin_pos hr₀ hsin_pos (k := j.1 - 1) (by omega) (by omega)).le
      simp only [polarLocalAngle_of_pos hd θ₀ (k := ⟨j.1 - 1, hjm1⟩) (by dsimp; omega),
        Function.update_self, polarPrefixSq_coordReflect]
      rw [hcoord,
        polarPrefixSq_polarToCart hd r₀ θ₀ (by omega) (by omega),
        polarToCart_pos_eq_scale (m := ⟨j.1 - 1, hjm1⟩) r₀ θ₀ (by dsimp; omega),
        Real.sqrt_sq hsc_le,
        polarScale_succ_eq_sin_mul (m := ⟨j.1 - 1, hjm1⟩) r₀ θ₀ (by dsimp; omega),
        mul_comm (Real.sin (θ₀ ⟨j.1 - 1, hjm1⟩))]
      obtain ⟨n, hn⟩ := branchAngle2_pi_sub
        (polarScale_succ_pos_of_sin_pos hd hr₀ hsin_pos ⟨j.1 - 1, hjm1⟩)
        (hcos₀ ⟨j.1 - 1, hjm1⟩)
      rw [hn, polarAngularFactor_periodic]
    · have hne : k ≠ ⟨j.1 - 1, by omega⟩ := fun h ↦ hkj (congrArg Fin.val h)
      have hnej : (⟨k.1 + 1, by omega⟩ : Fin d) ≠ j := by
        intro h; simp [Fin.ext_iff] at h; omega
      rw [Function.update_of_ne hne,
        polarLocalAngle_reflect_pos_ne hd hr₀ hcos₀ hsin_pos hk1 hnej]

end PolarCartesianWavefunction

section FullDimensionEigenfunctions

/-- General separated polar Dunkl–Schrödinger theorem on `EuclideanSpace ℝ (Fin d)`:
if `U` solves the radial Dunkl ODE with separation eigenvalue
`ϖ² = separationConst μ (angularQuantumFamily s m)`, then `polarCartesianEigenfun` is a genuine
`C²` eigenfunction of `dunklSchrodingerOp ħ mass μ (fun y ↦ V ‖y‖)` evaluated at
`polarToCart d r₀ θ₀` (`main.tex:286-331, 424-435`). -/
theorem dunklSchrodingerOp_polar_product {d : ℕ} (hd : 2 ≤ d) (ħ mass E : ℝ)
    (μ s : Fin d → ℝ) (hs : ∀ j : Fin d, s j = 1 ∨ s j = -1) (m : Fin (d - 1) → ℕ)
    (V U : ℝ → ℝ) {r₀ : ℝ} {θ₀ : Fin (d - 1) → ℝ} (hr₀ : 0 < r₀)
    (hx₀ : ∀ j : Fin d, polarToCart d r₀ θ₀ j ≠ 0)
    (hsin_pos : ∀ k : Fin (d - 1), 1 ≤ k.1 → 0 < Real.sin (θ₀ k))
    (hU : ContDiffAt ℝ 2 U r₀)
    (hrad : radialDunklOp d ħ mass (∑ j : Fin d, μ j)
      (separationConst μ (angularQuantumFamily s m)) V U r₀ = E * U r₀) :
    dunklSchrodingerOp ħ mass μ (fun y ↦ V ‖y‖)
        (polarCartesianEigenfun hd U s μ m θ₀) (polarToCart d r₀ θ₀) =
      E * polarTotalEigenfun U s μ m r₀ θ₀ := by
  obtain ⟨_, hcos₀, hsin₀⟩ := polarToCart_params_from_ne hd hx₀
  let ℓ := angularQuantumFamily s m
  let lam : Fin (d - 1) → ℝ := fun k ↦ angularEigenval μ ℓ k.1
  have hsep : ∀ᶠ p : ℝ × (Fin (d - 1) → ℝ) in 𝓝 (r₀, θ₀),
      polarCartesianEigenfun hd U s μ m θ₀ (polarToCart d p.1 p.2) =
        U p.1 * ∏ k : Fin (d - 1), polarAngularFactor s μ m k (p.2 k) := by
    filter_upwards [polarLocalAngle_polarToCart_nhds hd hr₀ hx₀ hsin_pos] with p ⟨hpr, _, _, hloc⟩
    rw [polarCartesianEigenfun_def, norm_polarToCart hd, abs_of_pos hpr]
    congr 1
    exact Finset.prod_congr rfl fun k _ ↦ by rw [hloc k]
  have hang0 : angularOpFirstR (μ ⟨0, by omega⟩) (μ ⟨1, by omega⟩)
      (polarAngularFactor s μ m ⟨0, by omega⟩) (θ₀ ⟨0, by omega⟩) =
      lam ⟨0, by omega⟩ * polarAngularFactor s μ m ⟨0, by omega⟩ (θ₀ ⟨0, by omega⟩) := by
    rw [polarAngularFactor_zero hd]
    have h0 := angularOpFirstR_angularSolFirst (μ ⟨0, by omega⟩) (μ ⟨1, by omega⟩)
      (hs ⟨0, by omega⟩) (hs ⟨1, by omega⟩) (m ⟨0, by omega⟩)
      (hcos₀ ⟨0, by omega⟩) (hsin₀ ⟨0, by omega⟩)
    have hlam0 : lam ⟨0, by omega⟩ =
        4 * angularQuantumNumFirst (s ⟨0, by omega⟩) (s ⟨1, by omega⟩) (m ⟨0, by omega⟩) *
          (angularQuantumNumFirst (s ⟨0, by omega⟩) (s ⟨1, by omega⟩) (m ⟨0, by omega⟩) +
            μ ⟨0, by omega⟩ + μ ⟨1, by omega⟩) := by
      dsimp only [lam, ℓ]
      rw [angularEigenval_first hd, angularQuantumFamily_zero hd]
    rw [hlam0]
    exact h0
  have hang_hi : ∀ (k : Fin (d - 1)) (hk : 1 ≤ k.1),
      angularOpHigherR (partialDunklSum μ k.1) (μ ⟨k.1 + 1, by omega⟩) k.1
          (polarAngularFactor s μ m k) (θ₀ k) +
        (lam ⟨k.1 - 1, by omega⟩ / (Real.sin (θ₀ k)) ^ 2) *
          polarAngularFactor s μ m k (θ₀ k) =
      lam k * polarAngularFactor s μ m k (θ₀ k) := fun k hk ↦ by
    have hklt := k.isLt
    rw [polarAngularFactor_of_pos s μ m hk]
    have hhi := angularOpHigherR_angularSolHigher (twoPartialAngularNat s m (k.1 - 1))
      (partialDunklSum μ k.1) (μ ⟨k.1 + 1, by omega⟩) (hs ⟨k.1 + 1, by omega⟩) hk (m k)
      (hcos₀ k) (hsin₀ k)
    have hLprev : (twoPartialAngularNat s m (k.1 - 1) : ℝ) / 2 = partialAngularSum ℓ (k.1 - 1) := by
      rw [twoPartialAngularNat_eq]; ring
    have hLnext : (twoPartialAngularNat s m (k.1 - 1) : ℝ) / 2 +
        angularQuantumNumHigher (s ⟨k.1 + 1, by omega⟩) (m k) = partialAngularSum ℓ k.1 := by
      rw [hLprev, partialAngularSum_def, partialAngularSum_def,
        sum_ite_le_step _ hk k.isLt]
      dsimp only [ℓ]
      rw [angularQuantumFamily_of_pos s m hk]
    have hMnext : partialDunklSum μ k.1 + μ ⟨k.1 + 1, by omega⟩ =
        partialDunklSum μ (k.1 + 1) := by
      rw [partialDunklSum_def, partialDunklSum_def]
      exact (sum_ite_le_step μ (by omega : 1 ≤ k.1 + 1) (by omega)).symm
    have hsub : k.1 - 1 + 1 = k.1 := by omega
    have hlam_prev : lam ⟨k.1 - 1, by omega⟩ =
        4 * partialAngularSum ℓ (k.1 - 1) *
          (partialAngularSum ℓ (k.1 - 1) + partialDunklSum μ k.1 + ((k.1 : ℝ) - 1) / 2) := by
      dsimp only [lam]
      rw [angularEigenval_def]
      simp only [hsub]
      rw [Nat.cast_sub hk, Nat.cast_one]
    have hlam_curr : lam k =
        4 * partialAngularSum ℓ k.1 *
          (partialAngularSum ℓ k.1 + partialDunklSum μ (k.1 + 1) + (k.1 : ℝ) / 2) :=
      angularEigenval_def μ ℓ k.1
    dsimp only [lam] at hlam_prev hlam_curr ⊢
    rw [hlam_prev, hlam_curr]
    change angularOpHigherR (partialDunklSum μ k.1) (μ ⟨k.1 + 1, by omega⟩) k.1
        (angularSolHigher (twoPartialAngularNat s m (k.1 - 1)) (partialDunklSum μ k.1)
          (μ ⟨k.1 + 1, by omega⟩) (s ⟨k.1 + 1, by omega⟩) k.1 (m k)) (θ₀ k) +
      4 * partialAngularSum ℓ (k.1 - 1) *
        (partialAngularSum ℓ (k.1 - 1) + partialDunklSum μ k.1 + ((k.1 : ℝ) - 1) / 2) /
        Real.sin (θ₀ k) ^ 2 *
        angularSolHigher (twoPartialAngularNat s m (k.1 - 1)) (partialDunklSum μ k.1)
          (μ ⟨k.1 + 1, by omega⟩) (s ⟨k.1 + 1, by omega⟩) k.1 (m k) (θ₀ k) =
      4 * partialAngularSum ℓ k.1 *
        (partialAngularSum ℓ k.1 + partialDunklSum μ (k.1 + 1) + (k.1 : ℝ) / 2) *
        angularSolHigher (twoPartialAngularNat s m (k.1 - 1)) (partialDunklSum μ k.1)
          (μ ⟨k.1 + 1, by omega⟩) (s ⟨k.1 + 1, by omega⟩) k.1 (m k) (θ₀ k)
    rw [← hLprev, ← hLnext, ← hMnext]
    exact hhi
  have hrad' : radialDunklOp d ħ mass (∑ j : Fin d, μ j) (lam ⟨d - 2, by omega⟩) V U r₀ =
      E * U r₀ := by
    dsimp only [lam, ℓ]
    rwa [← separationConst_eq_angularEigenval hd]
  have hmain := polar_separation_of_variables hd ħ mass E μ V U
    (polarAngularFactor s μ m) lam (polarCartesianEigenfun hd U s μ m θ₀) hr₀ hx₀
    (contDiffAt_polarCartesianEigenfun hd s μ m hr₀ hx₀ hsin_pos hU)
    (contDiffAt_polarCartesianEigenfun_reflect hd s μ m hr₀ hx₀ hsin_pos hU)
    hsep
    (polarCartesianEigenfun_reflect_zero hd U s μ m hr₀ hx₀ hsin_pos)
    (polarCartesianEigenfun_reflect_one hd U s μ m hr₀ hx₀ hsin_pos)
    (fun j hj ↦ polarCartesianEigenfun_reflect_ge hd U s μ m hr₀ hx₀ hsin_pos hj)
    hang0 hang_hi hrad'
  have hval : polarCartesianEigenfun hd U s μ m θ₀ (polarToCart d r₀ θ₀) =
      polarTotalEigenfun U s μ m r₀ θ₀ := hsep.self_of_nhds
  rwa [hval] at hmain

private lemma contDiffAt_harmonicRadialEigenfun {d : ℕ} {ħ m ω L Mtotal E r : ℝ}
    (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (hr : 0 < r)
    (hb : ∀ kn : ℕ, (kn : ℝ) ≠ -(((d : ℝ) + 2 * Mtotal) / 2 + 2 * L)) :
    ContDiffAt ℝ 2 (harmonicRadialEigenfun ħ m ω L Mtotal E d) r := by
  let a : ℝ := L + ((d : ℝ) + 2 * Mtotal) / 4 - E / (2 * ħ * ω)
  let b : ℝ := ((d : ℝ) + 2 * Mtotal) / 2 + 2 * L
  let ρ : ℝ := harmonicRadialVar m ω ħ r
  have hρ : 0 < ρ := harmonicRadialVar_pos hħ hm hω hr.ne'
  have hvar_cd : ContDiffAt ℝ 2 (harmonicRadialVar m ω ħ) r := by
    rw [show harmonicRadialVar m ω ħ = fun t : ℝ ↦ (m * ω / ħ) * t ^ 2 from
      funext (harmonicRadialVar_def m ω ħ)]
    exact (contDiff_const.mul (contDiff_id.pow 2)).contDiffAt.of_le le_top
  have hpow : ContDiffAt ℝ 2 (fun x : ℝ ↦ x ^ L) ρ :=
    Real.contDiffAt_rpow_const_of_ne hρ.ne'
  have hexp : ContDiffAt ℝ 2 (fun x : ℝ ↦ Real.exp (-x / 2)) ρ :=
    ((contDiff_id.neg.div_const (2 : ℝ)).exp).contDiffAt.of_le le_top
  have hkum : ContDiffAt ℝ 2 (fun x : ℝ ↦ SpecialFunctions.confluentHypergeometric a b x) ρ :=
    (contDiff_confluentHypergeometric_real a hb).contDiffAt.of_le le_top
  have hW : ContDiffAt ℝ 2
      (fun x : ℝ ↦ x ^ L * Real.exp (-x / 2) * SpecialFunctions.confluentHypergeometric a b x)
      ρ :=
    (hpow.mul hexp).mul hkum
  have hfun : harmonicRadialEigenfun ħ m ω L Mtotal E d =
      fun t : ℝ ↦ (harmonicRadialVar m ω ħ t) ^ L *
        Real.exp (-(harmonicRadialVar m ω ħ t) / 2) *
        SpecialFunctions.confluentHypergeometric a b (harmonicRadialVar m ω ħ t) := by
    ext t; exact harmonicRadialEigenfun_def ħ m ω L Mtotal E d t
  rw [hfun]
  exact hW.comp r hvar_cd

private lemma contDiffAt_coulombRadialEigenfun {d : ℕ} {ħ m : ℝ}
    (e_charge L Mtotal : ℝ) (E : ℝ)
    (hb : ∀ kn : ℕ, (kn : ℝ) ≠ -coulombParamB d L Mtotal) {r : ℝ} (hr : 0 < r) :
    ContDiffAt ℝ 2 (coulombRadialEigenfun d ħ m e_charge L Mtotal E) r := by
  let η := coulombEta ħ m E
  let A := coulombParamA d ħ m e_charge η L Mtotal
  let B := coulombParamB d L Mtotal
  have hpow : ContDiffAt ℝ 2 (fun t : ℝ ↦ t ^ (2 * L)) r :=
    Real.contDiffAt_rpow_const_of_ne hr.ne'
  have hexp : ContDiffAt ℝ 2 (fun t : ℝ ↦ Real.exp (-η * t)) r :=
    ((contDiff_const.mul contDiff_id).exp).contDiffAt.of_le le_top
  have hkum : ContDiffAt ℝ 2
      (fun t : ℝ ↦ SpecialFunctions.confluentHypergeometric A B (2 * η * t)) r :=
    ((contDiff_confluentHypergeometric_real A hb).comp
      (contDiff_const.mul contDiff_id)).contDiffAt.of_le le_top
  have hfun : coulombRadialEigenfun d ħ m e_charge L Mtotal E =
      fun t : ℝ ↦ t ^ (2 * L) * Real.exp (-η * t) *
        SpecialFunctions.confluentHypergeometric A B (2 * η * t) := by
    ext t; exact coulombRadialEigenfun_def d ħ m e_charge L Mtotal E t
  rw [hfun]
  exact (hpow.mul hexp).mul hkum

/-- **Full `d`-dimensional polar harmonic oscillator bound-state eigenvalue theorem**
(`main.tex:205, 502`): for `2 ≤ d`, `0 < ħ`, `0 < mass`, `0 < ω`, parity signs `s_j ∈ {+1, -1}`,
angular quantum numbers `m : Fin (d - 1) → ℕ`, radial quantum number `n : ℕ`, and total angular
quantum number `L = polarTotalQuantumL s m`, the polar bound-state wavefunction satisfies
`H ψ = E_{n, ℓ₁, ..., ℓ_{d-1}, d} ψ` with energy
`harmonicEnergy d n ħ ω L (∑ j, μ j) = 2 ħ ω (n + ∑ ℓ_i + (d + 2 ∑ μ_j) / 4)`. -/
theorem dunklHarmonicHamiltonian_polarEigenfun {d : ℕ} (hd : 2 ≤ d)
    {ħ mass ω : ℝ} (hħ : 0 < ħ) (hm : 0 < mass) (hω : 0 < ω)
    (μ s : Fin d → ℝ) (hs : ∀ j : Fin d, s j = 1 ∨ s j = -1)
    (m : Fin (d - 1) → ℕ) (n : ℕ)
    (hb : ∀ kn : ℕ, (kn : ℝ) ≠ -(((d : ℝ) + 2 * ∑ j : Fin d, μ j) / 2 +
      2 * polarTotalQuantumL s m))
    {r₀ : ℝ} {θ₀ : Fin (d - 1) → ℝ} (hr₀ : 0 < r₀)
    (hx₀ : ∀ j : Fin d, polarToCart d r₀ θ₀ j ≠ 0)
    (hsin_pos : ∀ k : Fin (d - 1), 1 ≤ k.1 → 0 < Real.sin (θ₀ k)) :
    let L := polarTotalQuantumL s m
    let Mtotal := ∑ j : Fin d, μ j
    let E := harmonicEnergy d n ħ ω L Mtotal
    let U := harmonicRadialEigenfun ħ mass ω L Mtotal E d
    dunklHarmonicHamiltonian ħ mass ω μ (polarCartesianEigenfun hd U s μ m θ₀)
        (polarToCart d r₀ θ₀) =
      E * polarTotalEigenfun U s μ m r₀ θ₀ := by
  intro L Mtotal E U
  rw [dunklHarmonicHamiltonian_def]
  have hpot : harmonicPotential mass ω =
      fun y : EuclideanSpace ℝ (Fin d) ↦ harmonicRadialPotential mass ω ‖y‖ :=
    funext (harmonicPotential_eq_harmonicRadialPotential mass ω)
  rw [hpot]
  have hrad := radialDunklOp_harmonicRadialEigenfun_separationConst μ
    (angularQuantumFamily s m) (E := E) hħ hm hω hr₀ hb
  exact dunklSchrodingerOp_polar_product hd ħ mass E μ s hs m
    (harmonicRadialPotential mass ω) U hr₀ hx₀ hsin_pos
    (contDiffAt_harmonicRadialEigenfun hħ hm hω hr₀ hb) hrad

/-- **Full `d`-dimensional polar pseudoharmonic oscillator (PHO) bound-state eigenvalue theorem**
(`main.tex:555-575`): for `2 ≤ d`, `0 < ħ`, `0 < mass`, `0 < D_e`, `0 < r_e`, parity signs
`s_j ∈ {+1, -1}`, angular quantum numbers `m : Fin (d - 1) → ℕ`, and radial quantum number
`n : ℕ`, the PHO polar eigenfunction solves the `d`-dimensional Dunkl–Schrödinger equation with
potential `V(y) = D_e (‖y‖ / r_e - r_e / ‖y‖)²` and exact corrected energy
`phoEnergyExact d n ħ mass D_e r_e (separationConst μ (angularQuantumFamily s m)) (∑ j, μ j)`. -/
theorem dunklSchrodingerOp_phoPotential_polarEigenfun {d : ℕ} (hd : 2 ≤ d)
    {ħ mass D_e r_e : ℝ} (hħ : 0 < ħ) (hm : 0 < mass) (hDe : 0 < D_e) (hre : 0 < r_e)
    (μ s : Fin d → ℝ) (hs : ∀ j : Fin d, s j = 1 ∨ s j = -1)
    (m : Fin (d - 1) → ℕ) (n : ℕ)
    (hdisc : 0 ≤ 1 + (∑ j : Fin d, μ j + (d : ℝ) / 2) *
      (∑ j : Fin d, μ j + (d : ℝ) / 2 - 2) +
      separationConst μ (angularQuantumFamily s m) + 2 * D_e * mass * r_e ^ 2 / ħ ^ 2)
    {r₀ : ℝ} {θ₀ : Fin (d - 1) → ℝ} (hr₀ : 0 < r₀)
    (hx₀ : ∀ j : Fin d, polarToCart d r₀ θ₀ j ≠ 0)
    (hsin_pos : ∀ k : Fin (d - 1), 1 ≤ k.1 → 0 < Real.sin (θ₀ k)) :
    let ϖsq := separationConst μ (angularQuantumFamily s m)
    let Mtotal := ∑ j : Fin d, μ j
    let E := phoEnergyExact d n ħ mass D_e r_e ϖsq Mtotal
    let U := phoRadialEigenfun d n ħ mass D_e r_e ϖsq Mtotal
    dunklSchrodingerOp ħ mass μ (fun y ↦ phoPotential D_e r_e ‖y‖)
        (polarCartesianEigenfun hd U s μ m θ₀) (polarToCart d r₀ θ₀) =
      E * polarTotalEigenfun U s μ m r₀ θ₀ := by
  intro ϖsq Mtotal E U
  let Ω := Real.sqrt (2 * D_e / (mass * r_e ^ 2))
  let L_eff := phoEffectiveL d ħ mass D_e r_e ϖsq Mtotal
  let E_eff := harmonicEnergy d n ħ Ω L_eff Mtotal
  have hΩ : 0 < Ω := Real.sqrt_pos.mpr (by positivity)
  have hb_eff : ∀ kn : ℕ, (kn : ℝ) ≠ -(((d : ℝ) + 2 * Mtotal) / 2 + 2 * L_eff) := by
    intro kn hkn
    have hge := phoEffectiveL_b_ge_one d ħ mass D_e r_e ϖsq Mtotal
    have hk0 : (0 : ℝ) ≤ (kn : ℝ) := Nat.cast_nonneg kn
    linarith
  have hU_eq : U = harmonicRadialEigenfun ħ mass Ω L_eff Mtotal E_eff d := by
    ext r; exact phoRadialEigenfun_def d n ħ mass D_e r_e ϖsq Mtotal r
  have hU_cd : ContDiffAt ℝ 2 U r₀ := by
    rw [hU_eq]
    exact contDiffAt_harmonicRadialEigenfun hħ hm hΩ hr₀ hb_eff
  have hrad := phoEnergyExact_solves_ode (d := d) (n := n) hħ hm hDe hre hr₀ hdisc
  exact dunklSchrodingerOp_polar_product hd ħ mass E μ s hs m
    (phoPotential D_e r_e) U hr₀ hx₀ hsin_pos hU_cd hrad

/-- **Full `d`-dimensional polar Coulomb bound-state eigenvalue theorem** (`main.tex:583-635`):
for `2 ≤ d`, `0 < ħ`, `0 < mass`, `e_charge ≠ 0`, parity signs `s_j ∈ {+1, -1}`, angular quantum
numbers `m : Fin (d - 1) → ℕ`, and radial quantum number `n : ℕ` with positive effective quantum
number `coulombEffN d n L Mtotal > 0` and `coulombParamB d L Mtotal ∉ -ℕ`, the polar Coulomb
eigenfunction solves the `d`-dimensional Dunkl–Schrödinger equation with potential
`V(y) = -e² / ‖y‖` and exact bound-state energy
`coulombEnergy d n ħ mass e_charge L Mtotal =
  -(m e⁴ / (2 ħ²)) / (n + 2 ∑ ℓ_i + ∑ μ_j + (d - 1)/2)²`. -/
theorem dunklSchrodingerOp_coulombPotential_polarEigenfun {d : ℕ} (hd : 2 ≤ d)
    {ħ mass e_charge : ℝ} (hħ : 0 < ħ) (hm : 0 < mass) (he : e_charge ≠ 0)
    (μ s : Fin d → ℝ) (hs : ∀ j : Fin d, s j = 1 ∨ s j = -1)
    (m : Fin (d - 1) → ℕ) (n : ℕ)
    (hneff : 0 < coulombEffN d n (polarTotalQuantumL s m) (∑ j : Fin d, μ j))
    (hb : ∀ kn : ℕ, (kn : ℝ) ≠ -coulombParamB d (polarTotalQuantumL s m) (∑ j : Fin d, μ j))
    {r₀ : ℝ} {θ₀ : Fin (d - 1) → ℝ} (hr₀ : 0 < r₀)
    (hx₀ : ∀ j : Fin d, polarToCart d r₀ θ₀ j ≠ 0)
    (hsin_pos : ∀ k : Fin (d - 1), 1 ≤ k.1 → 0 < Real.sin (θ₀ k)) :
    let L := polarTotalQuantumL s m
    let Mtotal := ∑ j : Fin d, μ j
    let E := coulombEnergy d n ħ mass e_charge L Mtotal
    let U := coulombRadialEigenfun d ħ mass e_charge L Mtotal E
    dunklSchrodingerOp ħ mass μ (fun y ↦ coulombRadialPotential e_charge ‖y‖)
        (polarCartesianEigenfun hd U s μ m θ₀) (polarToCart d r₀ θ₀) =
      E * polarTotalEigenfun U s μ m r₀ θ₀ := by
  intro L Mtotal E U
  have hE_neg : E < 0 := coulombEnergy_neg hħ hm he hneff.ne'
  have hU_cd : ContDiffAt ℝ 2 U r₀ :=
    contDiffAt_coulombRadialEigenfun e_charge L Mtotal E hb hr₀
  have hrad := radialDunklOp_coulombRadialEigenfun_separation μ
    (angularQuantumFamily s m) (E := E) hħ hm e_charge hE_neg hb hr₀
  exact dunklSchrodingerOp_polar_product hd ħ mass E μ s hs m
    (coulombRadialPotential e_charge) U hr₀ hx₀ hsin_pos hU_cd hrad

/-- Uniform-Wigner-parameter specialization (`μ_j = μ₀`, `main.tex:110`) of the `d`-dimensional
harmonic oscillator energy: `E = 2 ħ ω (n + L + d / 4 + d μ₀ / 2)`. -/
theorem harmonicEnergy_uniform_mu (d n : ℕ) (ħ ω L μ₀ : ℝ) :
    harmonicEnergy d n ħ ω L (∑ _ : Fin d, μ₀) =
      2 * ħ * ω * ((n : ℝ) + L + (d : ℝ) / 4 + (d : ℝ) * μ₀ / 2) := by
  rw [harmonicEnergy_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Uniform-Wigner-parameter specialization (`μ_j = μ₀`, `main.tex:110`) of the `d`-dimensional
Coulomb bound-state energy:
`E = -(m e⁴ / (2 ħ²)) / (n + 2 L + d (μ₀ + 1 / 2) - 1 / 2)²`. -/
theorem coulombEnergy_uniform_mu (d n : ℕ) (ħ mass e_charge L μ₀ : ℝ) :
    coulombEnergy d n ħ mass e_charge L (∑ _ : Fin d, μ₀) =
      -(mass * e_charge ^ 4 / (2 * ħ ^ 2)) /
        ((n : ℝ) + 2 * L + (d : ℝ) * (μ₀ + 1 / 2) - 1 / 2) ^ 2 := by
  rw [coulombEnergy_def, coulombEffN_def, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Uniform-Wigner-parameter high-dimensional asymptotic limit (`μ_j = μ₀` fixed as `d → ∞`,
`main.tex:110, 526`): `harmonicEnergy d n ħ ω L (∑ _ : Fin d, μ₀) / (d ħ ω / 2) → 1 + 2 μ₀`. -/
theorem harmonicEnergy_uniform_mu_tendsto_high_dim (n : ℕ) {ħ ω : ℝ}
    (hħ : 0 < ħ) (hω : 0 < ω) (L μ₀ : ℝ) :
    Filter.Tendsto
      (fun d : ℕ ↦ harmonicEnergy d n ħ ω L (∑ _ : Fin d, μ₀) / ((d : ℝ) * ħ * ω / 2))
      Filter.atTop (nhds (1 + 2 * μ₀)) := by
  let c : ℝ := 4 * ((n : ℝ) + L)
  have hev :
      (fun d : ℕ ↦ harmonicEnergy d n ħ ω L (∑ _ : Fin d, μ₀) / ((d : ℝ) * ħ * ω / 2)) =ᶠ[atTop]
        fun d : ℕ ↦ (1 + 2 * μ₀) + c / (d : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with d hd
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    rw [harmonicEnergy_uniform_mu]
    dsimp only [c]
    field_simp [hħ.ne', hω.ne', hd_ne]
    ring
  have hlim : Tendsto (fun d : ℕ ↦ (1 + 2 * μ₀) + c / (d : ℝ)) atTop
      (nhds ((1 + 2 * μ₀) + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at hlim
  exact hlim.congr' hev.symm

/-- Uniform-Wigner-parameter high-dimensional Coulomb asymptotic limit (`μ_j = μ₀` fixed as
`d → ∞` with `μ₀ ≠ -1 / 2`, `main.tex:110, 639-642`):
`d² E_d → -(2 m e⁴ / ħ²) / (1 + 2 μ₀)²`. -/
theorem tendsto_sq_mul_coulombEnergy_uniform_mu (n : ℕ) (ħ mass e_charge L : ℝ)
    {μ₀ : ℝ} (hμ : μ₀ ≠ -1 / 2) :
    Filter.Tendsto
      (fun d : ℕ ↦ (d : ℝ) ^ 2 * coulombEnergy d n ħ mass e_charge L (∑ _ : Fin d, μ₀))
      Filter.atTop (nhds (-(2 * mass * e_charge ^ 4 / ħ ^ 2) / (1 + 2 * μ₀) ^ 2)) := by
  let c : ℝ := (n : ℝ) + 2 * L - 1 / 2
  let α : ℝ := 1 + 2 * μ₀
  let K : ℝ := -(2 * mass * e_charge ^ 4 / ħ ^ 2)
  have hα : α ≠ 0 := by dsimp only [α]; intro h; apply hμ; linarith
  have hdiv : Tendsto (fun d : ℕ ↦ 2 * c / (d : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hden : Tendsto (fun d : ℕ ↦ (α + 2 * c / (d : ℝ)) ^ 2) atTop (nhds ((α + 0) ^ 2)) :=
    (tendsto_const_nhds.add hdiv).pow 2
  have hlim : Tendsto (fun d : ℕ ↦ K / (α + 2 * c / (d : ℝ)) ^ 2) atTop
      (nhds (K / α ^ 2)) := by
    have hinv := (hden.inv₀ (by simpa [add_zero] using pow_ne_zero 2 hα)).const_mul K
    simpa [add_zero, div_eq_mul_inv] using hinv.congr fun d ↦ (div_eq_mul_inv K _).symm
  refine hlim.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (max (0 : ℝ) (-(2 * c) / α) + 1)
  have hpos : ∀ d : ℕ, N ≤ d → 0 < (d : ℝ) ∧ α * (d : ℝ) + 2 * c ≠ 0 := by
    intro d hd
    have hd_gt : max (0 : ℝ) (-(2 * c) / α) + 1 < (d : ℝ) :=
      lt_of_lt_of_le hN (Nat.cast_le.mpr hd)
    have hd_pos : 0 < (d : ℝ) := by linarith [le_max_left (0 : ℝ) (-(2 * c) / α)]
    refine ⟨hd_pos, ?_⟩
    intro hzero
    have hdeq : (d : ℝ) = -(2 * c) / α :=
      eq_div_of_mul_eq hα (by linarith)
    linarith [le_max_right (0 : ℝ) (-(2 * c) / α)]
  filter_upwards [eventually_ge_atTop N] with d hd
  obtain ⟨hd_pos, hden1⟩ := hpos d hd
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hden2 : α + 2 * c / (d : ℝ) ≠ 0 := by
    rw [show α + 2 * c / (d : ℝ) = (α * (d : ℝ) + 2 * c) / (d : ℝ) by field_simp [hd_ne]]
    exact div_ne_zero hden1 hd_ne
  have hden3 : (n : ℝ) + 2 * L + (d : ℝ) * (μ₀ + 1 / 2) - 1 / 2 ≠ 0 := by
    rw [show (n : ℝ) + 2 * L + (d : ℝ) * (μ₀ + 1 / 2) - 1 / 2 =
      (α * (d : ℝ) + 2 * c) / 2 by dsimp only [α, c]; ring]
    exact div_ne_zero hden1 (by norm_num)
  rw [coulombEnergy_uniform_mu]
  have hnum : -(mass * e_charge ^ 4 / (2 * ħ ^ 2)) = K / 4 := by dsimp only [K]; ring
  rw [hnum]
  have hlin : (n : ℝ) + 2 * L + (d : ℝ) * (μ₀ + 1 / 2) - 1 / 2 =
      (α * (d : ℝ) + 2 * c) / 2 := by dsimp only [α, c]; ring
  rw [hlin]
  field_simp [hd_ne, hden1, hden2]
  ring

end FullDimensionEigenfunctions

end Papers.arxiv_2409_12653
