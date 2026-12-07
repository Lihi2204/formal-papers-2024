module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondrej Maxian, Aleksandar Donev, "A
   simulation platform for slender, semiflexible, and inextensible fibers with Brownian
   hydrodynamics and steric repulsion", arXiv:2408.15913 (v2; initial submission v1),
   https://arxiv.org/abs/2408.15913v3.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15913.ContinuumKinematics
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Steric Repulsion Potential, Uniform Resampling, and Segment Pruning

This file formalizes under standard Lean axioms Sections 4, 4.1, and 4.2 (Steps 1–3 and 7)
of Maxian and Donev (`arXiv:2408.15913v3`): the error-function steric potential density,
physical `E₀ = B * k_B * T` scaling, `4δ` cutoff Gaussian tail bound, continuum and
homogeneous/heterogeneous discrete steric pair energies, exact Chebyshev nodal steric force
gradients and action-reaction force balance, uniform composite trapezoid and Gauss-Legendre
node counts, straight-segment quadratic distance minimization with first-order KKT optimality,
and midpoint-cutoff and chord-deviation segment pruning soundness.

## Main declarations

* `Papers.arxiv_2408_15913.stericPotentialDensity`,
  `Papers.arxiv_2408_15913.stericPotentialDeriv`,
  `Papers.arxiv_2408_15913.hasDerivAt_stericPotentialDensity`,
  `Papers.arxiv_2408_15913.strictMono_stericPotentialDensity`,
  `Papers.arxiv_2408_15913.stericCutoffRadius`,
  `Papers.arxiv_2408_15913.stericEnergyScale`,
  `Papers.arxiv_2408_15913.stericPotentialDeriv_le_of_cutoff_le`:
  error-function potential density, Gaussian radial derivative, strict monotonicity, physical
  scaling, and `4δ` cutoff tail bound.
* `Papers.arxiv_2408_15913.continuumStericEnergy`,
  `Papers.arxiv_2408_15913.upsamplePoint`,
  `Papers.arxiv_2408_15913.discreteStericPairEnergy`,
  `Papers.arxiv_2408_15913.stericNodalForce`,
  `Papers.arxiv_2408_15913.hasGradientAt_discreteStericPairEnergy`,
  `Papers.arxiv_2408_15913.sum_stericNodalForce_add_eq_zero`,
  `Papers.arxiv_2408_15913.discreteStericPairEnergyHet`,
  `Papers.arxiv_2408_15913.stericNodalForceHet`,
  `Papers.arxiv_2408_15913.hasGradientAt_discreteStericPairEnergyHet`,
  `Papers.arxiv_2408_15913.sum_stericNodalForceHet_add_eq_zero`:
  continuum, homogeneous, and heterogeneous discrete steric energies, exact nodal gradients,
  and Newton's third law.
* `Papers.arxiv_2408_15913.uniformNode`, `Papers.arxiv_2408_15913.trapezoidWeight`,
  `Papers.arxiv_2408_15913.sum_trapezoidWeight`,
  `Papers.arxiv_2408_15913.trapezoid_exact_affine`,
  `Papers.arxiv_2408_15913.gaussLegendreCount`,
  `Papers.arxiv_2408_15913.gaussLegendreCount_le_max`:
  uniform resampling quadratures and Gauss-Legendre node counts.
* `Papers.arxiv_2408_15913.midpoint_cutoff_sound`,
  `Papers.arxiv_2408_15913.midpoint_dist_lt_cutoff_of_close_contact`,
  `Papers.arxiv_2408_15913.straightSegment`,
  `Papers.arxiv_2408_15913.segmentPairSqDist`,
  `Papers.arxiv_2408_15913.exists_segmentPairSqDist_min`,
  `Papers.arxiv_2408_15913.segmentPairSqDist_eq_quadratic`,
  `Papers.arxiv_2408_15913.segmentPairSqDist_min_kkt`,
  `Papers.arxiv_2408_15913.chord_deviation_pruning_sound`:
  segment-based contact pruning and straight-segment quadratic minimization soundness.

## Source correspondence

* Section 4: `\eqref{eq:EDCInt}`, `\eqref{eq:PotSter}`, line 529,
  `\eqref{eq:sumForceUp}`, Subsection 4.1, and Subsection 4.2
  (`\label{sec:SterSeg}`, `\eqref{eq:NGL}`, Steps 1–3 and 7).
-/

public section

noncomputable section

open scoped RealInnerProductSpace Gradient Topology

namespace Papers.arxiv_2408_15913

/-! ### 1. Continuum and Discrete Gaussian/Erf Steric Repulsion -/

/-- Error-function steric potential density `(E₀ / a) * erf(r / (δ * √2))`. -/
def stericPotentialDensity (E0 a δ r : ℝ) : ℝ :=
  (E0 / a) * TauCeti.Real.erf (r / (δ * Real.sqrt 2))

/-- Unfolding identity for `stericPotentialDensity`. -/
theorem stericPotentialDensity_def (E0 a δ r : ℝ) :
    stericPotentialDensity E0 a δ r = (E0 / a) * TauCeti.Real.erf (r / (δ * Real.sqrt 2)) := by
  unfold stericPotentialDensity; rfl

/-- At zero separation, the error-function steric potential density vanishes. -/
@[simp, grind =]
theorem stericPotentialDensity_zero (E0 a δ : ℝ) : stericPotentialDensity E0 a δ 0 = 0 := by
  simp [stericPotentialDensity]

/-- Gaussian radial derivative `(E₀ / (a * δ)) * √(2 / π) * exp(-r² / (2 * δ²))`. -/
def stericPotentialDeriv (E0 a δ r : ℝ) : ℝ :=
  (E0 / (a * δ)) * Real.sqrt (2 / Real.pi) * Real.exp (-(r ^ 2) / (2 * δ ^ 2))

/-- Unfolding identity for `stericPotentialDeriv`. -/
theorem stericPotentialDeriv_def (E0 a δ r : ℝ) :
    stericPotentialDeriv E0 a δ r =
      (E0 / (a * δ)) * Real.sqrt (2 / Real.pi) * Real.exp (-(r ^ 2) / (2 * δ ^ 2)) := by
  unfold stericPotentialDeriv; rfl

/-- Radial derivative of `stericPotentialDensity E0 a δ` equals `stericPotentialDeriv E0 a δ r`
for every nonzero decay scale `δ ≠ 0`. -/
theorem hasDerivAt_stericPotentialDensity (E0 a : ℝ) {δ : ℝ} (hδ : δ ≠ 0) (r : ℝ) :
    HasDerivAt (stericPotentialDensity E0 a δ) (stericPotentialDeriv E0 a δ r) r := by
  have hinner : HasDerivAt (fun x : ℝ => x / (δ * Real.sqrt 2)) (1 / (δ * Real.sqrt 2)) r := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id r).div_const (δ * Real.sqrt 2)
  have hmul := ((TauCeti.Real.hasDerivAt_erf (r / (δ * Real.sqrt 2))).comp r hinner).const_mul
    (E0 / a)
  refine hmul.congr_deriv ?_
  have hexp : -(r / (δ * Real.sqrt 2)) ^ 2 = -(r ^ 2) / (2 * δ ^ 2) := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by positivity)
  have hsqrtpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hrad : 2 / Real.sqrt Real.pi * (1 / (δ * Real.sqrt 2)) =
      (1 / δ) * Real.sqrt (2 / Real.pi) := by
    rw [Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2)]; field_simp [hδ, hsqrt2.ne', hsqrtpi.ne']
    linarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
  rw [hexp]; unfold stericPotentialDeriv
  have h1 : E0 / a * (2 / Real.sqrt Real.pi * Real.exp (-(r ^ 2) / (2 * δ ^ 2)) *
      (1 / (δ * Real.sqrt 2))) = (E0 / a) * (2 / Real.sqrt Real.pi * (1 / (δ * Real.sqrt 2))) *
        Real.exp (-(r ^ 2) / (2 * δ ^ 2)) := by ring
  rw [h1, hrad]; field_simp [hδ]

/-- The steric potential density is strictly increasing in `r` when `0 < E₀ / a` and `0 < δ`. -/
theorem strictMono_stericPotentialDensity {E0 a δ : ℝ} (hEa : 0 < E0 / a) (hδ : 0 < δ) :
    StrictMono (stericPotentialDensity E0 a δ) := fun _ _ hr =>
  mul_lt_mul_of_pos_left (TauCeti.Real.strictMono_erf
    (div_lt_div_of_pos_right hr (mul_pos hδ (Real.sqrt_pos.mpr (by positivity))))) hEa

/-- Continuum double-integral steric interaction energy between two fibers `X_i, X_j`. -/
def continuumStericEnergy (uHat : ℝ → ℝ) (L : ℝ) (X_i X_j : ℝ → Vec3) : ℝ :=
  ∫ s_i in (0 : ℝ)..L, ∫ s_j in (0 : ℝ)..L, uHat ‖X_i s_i - X_j s_j‖

/-- Unfolding identity for `continuumStericEnergy`. -/
theorem continuumStericEnergy_def (uHat : ℝ → ℝ) (L : ℝ) (X_i X_j : ℝ → Vec3) :
    continuumStericEnergy uHat L X_i X_j =
      ∫ s_i in (0 : ℝ)..L, ∫ s_j in (0 : ℝ)..L, uHat ‖X_i s_i - X_j s_j‖ := by
  unfold continuumStericEnergy; rfl

/-- Upsampled centerline point `(E X)_k = ∑_p E_{k,p} X_p` from Chebyshev nodes `X`. -/
def upsamplePoint {Nu Nx : ℕ} (E : Matrix (Fin Nu) (Fin Nx) ℝ) (X : Fin Nx → Vec3)
    (k : Fin Nu) : Vec3 :=
  ∑ p : Fin Nx, E k p • X p

/-- Unfolding identity for `upsamplePoint`. -/
@[simp, grind =]
theorem upsamplePoint_apply {Nu Nx : ℕ} (E : Matrix (Fin Nu) (Fin Nx) ℝ) (X : Fin Nx → Vec3)
    (k : Fin Nu) : upsamplePoint E X k = ∑ p : Fin Nx, E k p • X p := by
  unfold upsamplePoint; rfl

/-- Discretized double-sum steric interaction energy between two Chebyshev-discretized fibers. -/
def discreteStericPairEnergy {Nu Nx : ℕ} (E0 a δ : ℝ)
    (E : Matrix (Fin Nu) (Fin Nx) ℝ) (w : Fin Nu → ℝ) (X_i X_j : Fin Nx → Vec3) : ℝ :=
  ∑ k : Fin Nu, ∑ j : Fin Nu,
    stericPotentialDensity E0 a δ ‖upsamplePoint E X_i k - upsamplePoint E X_j j‖ * w k * w j

/-- Unfolding identity for `discreteStericPairEnergy`. -/
theorem discreteStericPairEnergy_def {Nu Nx : ℕ} (E0 a δ : ℝ)
    (E : Matrix (Fin Nu) (Fin Nx) ℝ) (w : Fin Nu → ℝ) (X_i X_j : Fin Nx → Vec3) :
    discreteStericPairEnergy E0 a δ E w X_i X_j = ∑ k : Fin Nu, ∑ j : Fin Nu,
      stericPotentialDensity E0 a δ ‖upsamplePoint E X_i k - upsamplePoint E X_j j‖ *
        w k * w j := by
  unfold discreteStericPairEnergy; rfl

/-- Symmetry of `discreteStericPairEnergy` under swapping the two fibers. -/
theorem discreteStericPairEnergy_comm {Nu Nx : ℕ} (E0 a δ : ℝ)
    (E : Matrix (Fin Nu) (Fin Nx) ℝ) (w : Fin Nu → ℝ) (X_i X_j : Fin Nx → Vec3) :
    discreteStericPairEnergy E0 a δ E w X_i X_j =
      discreteStericPairEnergy E0 a δ E w X_j X_i := by
  unfold discreteStericPairEnergy; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by
    rw [norm_sub_rev]; ring

/-- Chebyshev nodal steric force `F^(i)_node` on fiber `i` due to fiber `j`. -/
def stericNodalForce {Nu Nx : ℕ} (E0 a δ : ℝ)
    (E : Matrix (Fin Nu) (Fin Nx) ℝ) (w : Fin Nu → ℝ)
    (X_i X_j : Fin Nx → Vec3) (node : Fin Nx) : Vec3 :=
  -∑ k : Fin Nu, ∑ j : Fin Nu,
    (stericPotentialDeriv E0 a δ ‖upsamplePoint E X_i k - upsamplePoint E X_j j‖ *
      E k node * w k * w j) • (‖upsamplePoint E X_i k - upsamplePoint E X_j j‖⁻¹ •
        (upsamplePoint E X_i k - upsamplePoint E X_j j))

/-- Unfolding identity for `stericNodalForce`. -/
theorem stericNodalForce_def {Nu Nx : ℕ} (E0 a δ : ℝ) (E : Matrix (Fin Nu) (Fin Nx) ℝ)
    (w : Fin Nu → ℝ) (X_i X_j : Fin Nx → Vec3) (node : Fin Nx) :
    stericNodalForce E0 a δ E w X_i X_j node = -∑ k : Fin Nu, ∑ j : Fin Nu,
      (stericPotentialDeriv E0 a δ ‖upsamplePoint E X_i k - upsamplePoint E X_j j‖ *
        E k node * w k * w j) • (‖upsamplePoint E X_i k - upsamplePoint E X_j j‖⁻¹ •
          (upsamplePoint E X_i k - upsamplePoint E X_j j)) := by
  unfold stericNodalForce; rfl

/-- Gradient of `x ↦ ‖x‖` at a nonzero vector `x ≠ 0`. -/
private theorem hasGradientAt_norm_of_ne_zero {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {x : F} (hx : x ≠ 0) :
    HasGradientAt (fun y : F => ‖y‖) (‖x‖⁻¹ • x) x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hcomp := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hpos.ne')).comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have heq : (Real.sqrt ∘ fun y : F => ‖y‖ ^ 2) = fun y : F => ‖y‖ :=
    funext fun y => Real.sqrt_sq (norm_nonneg y)
  rw [heq, Real.sqrt_sq hpos.le] at hcomp; rw [hasGradientAt_iff_hasFDerivAt]
  refine hcomp.congr_fderiv ?_; ext v
  simp only [smul_apply, InnerProductSpace.toDual_apply_apply, inner_smul_left, RCLike.conj_to_real,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply]
  field_simp [hpos.ne']

/-- Rewriting `upsamplePoint E (Function.update X node y) k` as an affine function of `y`. -/
private theorem upsamplePoint_update {Nu Nx : ℕ} (E : Matrix (Fin Nu) (Fin Nx) ℝ)
    (X : Fin Nx → Vec3) (node : Fin Nx) (y : Vec3) (k : Fin Nu) :
    upsamplePoint E (Function.update X node y) k =
      E k node • y + (upsamplePoint E X k - E k node • X node) := by
  classical
  unfold upsamplePoint
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ node), Function.update_self]
  have hrest : ∑ p ∈ Finset.univ.erase node, E k p • Function.update X node y p =
      ∑ p ∈ Finset.univ.erase node, E k p • X p :=
    Finset.sum_congr rfl fun p hp => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hp)]
  rw [hrest, ← Finset.add_sum_erase _ _ (Finset.mem_univ node)]; abel

/-- Gradient of `y ↦ g ‖upsamplePoint M (Function.update X node y) k - Y‖` at `X node`. -/
theorem hasGradientAt_radial_upsample {Nu Nx : ℕ} (M : Matrix (Fin Nu) (Fin Nx) ℝ)
    (X : Fin Nx → Vec3) (k : Fin Nu) (node : Fin Nx) (Y : Vec3)
    (hne : upsamplePoint M X k ≠ Y) {g : ℝ → ℝ} {g' : ℝ}
    (hg : HasDerivAt g g' ‖upsamplePoint M X k - Y‖) :
    HasGradientAt (fun y : Vec3 => g ‖upsamplePoint M (Function.update X node y) k - Y‖)
      ((g' * M k node) • (‖upsamplePoint M X k - Y‖⁻¹ • (upsamplePoint M X k - Y)))
      (X node) := by
  set c : Vec3 := (upsamplePoint M X k - M k node • X node) - Y
  have hbase : M k node • X node + c = upsamplePoint M X k - Y := by dsimp only [c]; abel
  have hne' : M k node • X node + c ≠ 0 := hbase ▸ sub_ne_zero.mpr hne
  have hlin : HasFDerivAt (fun y : Vec3 => M k node • y + c)
      (M k node • ContinuousLinearMap.id ℝ Vec3) (X node) := by
    simpa using ((ContinuousLinearMap.id ℝ Vec3).hasFDerivAt.const_smul (M k node)).add_const c
  have hnorm := (hasGradientAt_norm_of_ne_zero hne').hasFDerivAt.comp (X node) hlin
  have hg' : HasDerivAt g g' ‖M k node • X node + c‖ := by simpa [hbase] using hg
  have hcomp : HasFDerivAt (fun y : Vec3 => g ‖M k node • y + c‖)
      (g' • ((InnerProductSpace.toDual ℝ Vec3) (‖M k node • X node + c‖⁻¹ •
        (M k node • X node + c))).comp (M k node • ContinuousLinearMap.id ℝ Vec3)) (X node) :=
    hg'.comp_hasFDerivAt (X node) hnorm
  have hrew : (fun y : Vec3 => g ‖upsamplePoint M (Function.update X node y) k - Y‖) =
      fun y : Vec3 => g ‖M k node • y + c‖ := by
    ext y; congr 2; rw [upsamplePoint_update]; dsimp only [c]; abel
  rw [hrew, hasGradientAt_iff_hasFDerivAt]; refine hcomp.congr_fderiv ?_
  rw [hbase]; ext v
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  ring

/-- Gradient of a finite sum of scalar functions in an inner product space. -/
private theorem hasGradientAt_sum {ι F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (s : Finset ι) {f : ι → F → ℝ} {g : ι → F} {x : F}
    (h : ∀ i ∈ s, HasGradientAt (f i) (g i) x) :
    HasGradientAt (fun y => ∑ i ∈ s, f i y) (∑ i ∈ s, g i) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sum]
  exact HasFDerivAt.fun_sum fun i hi => (h i hi).hasFDerivAt

/-- Exact nodal gradient theorem: when `0 < δ` and every interacting upsampled pair `(k, j)`
(`w k * w j ≠ 0`) has `upsamplePoint E X_i k ≠ upsamplePoint E X_j j`, the gradient of
`discreteStericPairEnergy` wrt `X_i node` is `-stericNodalForce E0 a δ E w X_i X_j node`. -/
theorem hasGradientAt_discreteStericPairEnergy {Nu Nx : ℕ} (E0 a : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (E : Matrix (Fin Nu) (Fin Nx) ℝ) (w : Fin Nu → ℝ)
    (X_i X_j : Fin Nx → Vec3) (node : Fin Nx)
    (hne : ∀ k j : Fin Nu, w k * w j ≠ 0 → upsamplePoint E X_i k ≠ upsamplePoint E X_j j) :
    HasGradientAt
      (fun y : Vec3 => discreteStericPairEnergy E0 a δ E w (Function.update X_i node y) X_j)
      (-stericNodalForce E0 a δ E w X_i X_j node) (X_i node) := by
  unfold discreteStericPairEnergy stericNodalForce; rw [neg_neg]
  refine hasGradientAt_sum Finset.univ fun k _ => hasGradientAt_sum Finset.univ fun j _ => ?_
  by_cases hw : w k * w j = 0
  · have hfn : (fun y : Vec3 => stericPotentialDensity E0 a δ
        ‖upsamplePoint E (Function.update X_i node y) k - upsamplePoint E X_j j‖ *
        w k * w j) = fun _ => 0 := funext fun y => by
      linear_combination stericPotentialDensity E0 a δ
        ‖upsamplePoint E (Function.update X_i node y) k - upsamplePoint E X_j j‖ * hw
    have hsc : stericPotentialDeriv E0 a δ ‖upsamplePoint E X_i k - upsamplePoint E X_j j‖ *
        E k node * w k * w j = 0 := by
      linear_combination stericPotentialDeriv E0 a δ
        ‖upsamplePoint E X_i k - upsamplePoint E X_j j‖ * E k node * hw
    rw [hfn, hsc, zero_smul]; exact hasGradientAt_const (0 : ℝ) (x := X_i node)
  · have hrad := hasGradientAt_radial_upsample E X_i k node (upsamplePoint E X_j j) (hne k j hw)
      (hasDerivAt_stericPotentialDensity E0 a hδ.ne' _)
    have hfn : (fun y : Vec3 => stericPotentialDensity E0 a δ
        ‖upsamplePoint E (Function.update X_i node y) k - upsamplePoint E X_j j‖ *
        w k * w j) = fun y => (w k * w j) * stericPotentialDensity E0 a δ
          ‖upsamplePoint E (Function.update X_i node y) k - upsamplePoint E X_j j‖ :=
      funext fun _ => by ring
    rw [hfn, hasGradientAt_iff_hasFDerivAt]
    refine (hrad.hasFDerivAt.const_mul (w k * w j)).congr_fderiv ?_; ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, InnerProductSpace.toDual_apply_apply,
      smul_eq_mul, inner_smul_left, RCLike.conj_to_real]; ring

/-- Negative gradient formulation `-∇_{X_i node} discreteStericPairEnergy = stericNodalForce`. -/
theorem neg_gradient_discreteStericPairEnergy_eq_stericNodalForce {Nu Nx : ℕ} (E0 a : ℝ)
    {δ : ℝ} (hδ : 0 < δ) (E : Matrix (Fin Nu) (Fin Nx) ℝ) (w : Fin Nu → ℝ)
    (X_i X_j : Fin Nx → Vec3) (node : Fin Nx)
    (hne : ∀ k j : Fin Nu, w k * w j ≠ 0 → upsamplePoint E X_i k ≠ upsamplePoint E X_j j) :
    -∇ (fun y : Vec3 => discreteStericPairEnergy E0 a δ E w (Function.update X_i node y) X_j)
        (X_i node) = stericNodalForce E0 a δ E w X_i X_j node := by
  rw [(hasGradientAt_discreteStericPairEnergy E0 a hδ E w X_i X_j node hne).gradient, neg_neg]

/-- Newton's third law for Chebyshev nodal steric forces when `∑ a, E k a = 1` for all `k`. -/
theorem sum_stericNodalForce_add_eq_zero {Nu Nx : ℕ} (E0 a δ : ℝ)
    (E : Matrix (Fin Nu) (Fin Nx) ℝ) (w : Fin Nu → ℝ)
    (hE : ∀ k : Fin Nu, ∑ node : Fin Nx, E k node = 1) (X_i X_j : Fin Nx → Vec3) :
    (∑ node : Fin Nx, stericNodalForce E0 a δ E w X_i X_j node) +
      (∑ node : Fin Nx, stericNodalForce E0 a δ E w X_j X_i node) = 0 := by
  have hsum_fiber : ∀ Y_1 Y_2 : Fin Nx → Vec3,
      ∑ node : Fin Nx, stericNodalForce E0 a δ E w Y_1 Y_2 node =
        -∑ k : Fin Nu, ∑ j : Fin Nu,
          (stericPotentialDeriv E0 a δ ‖upsamplePoint E Y_1 k - upsamplePoint E Y_2 j‖ *
            w k * w j) • (‖upsamplePoint E Y_1 k - upsamplePoint E Y_2 j‖⁻¹ •
              (upsamplePoint E Y_1 k - upsamplePoint E Y_2 j)) := by
    intro Y_1 Y_2; unfold stericNodalForce
    rw [Finset.sum_neg_distrib, neg_inj, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    set uvec : Vec3 := ‖upsamplePoint E Y_1 k - upsamplePoint E Y_2 j‖⁻¹ •
        (upsamplePoint E Y_1 k - upsamplePoint E Y_2 j)
    have hfactor : ∀ node : Fin Nx,
        (stericPotentialDeriv E0 a δ ‖upsamplePoint E Y_1 k - upsamplePoint E Y_2 j‖ *
          E k node * w k * w j) • uvec =
        E k node • ((stericPotentialDeriv E0 a δ
          ‖upsamplePoint E Y_1 k - upsamplePoint E Y_2 j‖ * w k * w j) • uvec) := fun node => by
      dsimp only [uvec]; rw [smul_smul, smul_smul, smul_smul]; ring_nf
    simp_rw [hfactor, ← Finset.sum_smul, hE k, one_smul]
  rw [hsum_fiber X_i X_j, hsum_fiber X_j X_i, ← neg_add, neg_eq_zero,
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun k j =>
      (stericPotentialDeriv E0 a δ ‖upsamplePoint E X_j k - upsamplePoint E X_i j‖ * w k * w j) •
        (‖upsamplePoint E X_j k - upsamplePoint E X_i j‖⁻¹ •
          (upsamplePoint E X_j k - upsamplePoint E X_i j))), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ => ?_; rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [norm_sub_rev (upsamplePoint E X_j j), show upsamplePoint E X_j j - upsamplePoint E X_i k =
    -(upsamplePoint E X_i k - upsamplePoint E X_j j) from (neg_sub _ _).symm,
    show stericPotentialDeriv E0 a δ ‖upsamplePoint E X_i k - upsamplePoint E X_j j‖ * w j * w k =
      stericPotentialDeriv E0 a δ ‖upsamplePoint E X_i k - upsamplePoint E X_j j‖ * w k * w j by
        ring, smul_neg, smul_neg, add_neg_cancel]

/-! ### 2. Global Uniform Point Resampling and Gauss-Legendre Node Count -/

/-- Uniform resampling arclength spacing `Δs_u = L / (Nu - 1)` for `Nu` points on `[0, L]`. -/
def uniformSpacing (L : ℝ) (Nu : ℕ) : ℝ := L / ((Nu : ℝ) - 1)

/-- Unfolding identity for `uniformSpacing`. -/
theorem uniformSpacing_def (L : ℝ) (Nu : ℕ) : uniformSpacing L Nu = L / ((Nu : ℝ) - 1) := by
  unfold uniformSpacing; rfl

/-- Uniform arclength coordinate `s_k = k * Δs_u` for `k ∈ Fin Nu` on `[0, L]`. -/
def uniformNode (L : ℝ) (Nu : ℕ) (k : Fin Nu) : ℝ := (k : ℝ) * uniformSpacing L Nu

/-- Unfolding identity for `uniformNode`. -/
@[simp, grind =]
theorem uniformNode_def (L : ℝ) (Nu : ℕ) (k : Fin Nu) :
    uniformNode L Nu k = (k : ℝ) * (L / ((Nu : ℝ) - 1)) := by
  unfold uniformNode uniformSpacing; rfl

/-- Composite trapezoid quadrature weight (`Δs_u / 2` at endpoints, `Δs_u` internally). -/
def trapezoidWeight (L : ℝ) (Nu : ℕ) (k : Fin Nu) : ℝ :=
  if (k : ℕ) = 0 ∨ (k : ℕ) + 1 = Nu then uniformSpacing L Nu / 2 else uniformSpacing L Nu

/-- Unfolding identity for `trapezoidWeight`. -/
theorem trapezoidWeight_def (L : ℝ) (Nu : ℕ) (k : Fin Nu) :
    trapezoidWeight L Nu k =
      if (k : ℕ) = 0 ∨ (k : ℕ) + 1 = Nu then uniformSpacing L Nu / 2
      else uniformSpacing L Nu := by
  unfold trapezoidWeight; rfl

/-- Unit trapezoid weight sum over `Fin (m + 2)` equals `m + 1`. -/
private theorem sum_trapezoid_unit (m : ℕ) :
    (∑ k : Fin (m + 2),
      if (k : ℕ) = 0 ∨ (k : ℕ) + 1 = m + 2 then (1 / 2 : ℝ) else (1 : ℝ)) = (m : ℝ) + 1 := by
  rw [Fin.sum_univ_castSucc]
  have hlast : ((Fin.last (m + 1) : ℕ) = 0 ∨ (Fin.last (m + 1) : ℕ) + 1 = m + 2) := Or.inr (by simp)
  rw [ite_eq_left_iff.mpr fun h => absurd hlast h, Fin.sum_univ_succ]
  have hfirst : (((0 : Fin (m + 1)).castSucc : ℕ) = 0 ∨
      ((0 : Fin (m + 1)).castSucc : ℕ) + 1 = m + 2) := Or.inl rfl
  rw [ite_eq_left_iff.mpr fun h => absurd hfirst h]
  have hint : ∑ i : Fin m, (if ((i.succ.castSucc : Fin (m + 2)) : ℕ) = 0 ∨
      ((i.succ.castSucc : Fin (m + 2)) : ℕ) + 1 = m + 2 then (1 / 2 : ℝ) else 1) = (m : ℝ) := by
    trans ∑ _i : Fin m, (1 : ℝ)
    · refine Finset.sum_congr rfl fun i _ => ite_eq_right_iff.mpr fun hi => ?_
      simp only [Fin.val_castSucc, Fin.val_succ] at hi; omega
    · simp
  rw [hint]; ring

/-- Unit first-moment trapezoid sum over `Fin (m + 2)` equals `(m + 1)² / 2`. -/
private theorem sum_trapezoid_linear_unit (m : ℕ) :
    (∑ k : Fin (m + 2),
      (k : ℝ) * (if (k : ℕ) = 0 ∨ (k : ℕ) + 1 = m + 2 then (1 / 2 : ℝ) else (1 : ℝ))) =
      ((m : ℝ) + 1) ^ 2 / 2 := by
  have hrange : (∑ i ∈ Finset.range m, ((i : ℝ) + 1)) = ((m : ℝ) * ((m : ℝ) + 1)) / 2 := by
    induction m with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one]; ring
  rw [Fin.sum_univ_castSucc]
  have hlast : ((Fin.last (m + 1) : ℕ) = 0 ∨ (Fin.last (m + 1) : ℕ) + 1 = m + 2) := Or.inr (by simp)
  rw [ite_eq_left_iff.mpr fun h => absurd hlast h, Fin.sum_univ_succ]
  simp only [Fin.val_castSucc, Fin.val_zero, Nat.cast_zero, zero_mul, zero_add, Fin.val_last,
    Nat.cast_add, Nat.cast_one]
  have hint : ∑ i : Fin m, ((i.succ : ℕ) : ℝ) *
      (if (i.succ : ℕ) = 0 ∨ (i.succ : ℕ) + 1 = m + 2 then (1 / 2 : ℝ) else 1) =
      ((m : ℝ) * ((m : ℝ) + 1)) / 2 := by
    rw [← hrange, ← Fin.sum_univ_eq_sum_range (fun j : ℕ => (j : ℝ) + 1) m]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hnot : ¬((i.succ : ℕ) = 0 ∨ (i.succ : ℕ) + 1 = m + 2) := by simp only [Fin.val_succ]; omega
    rw [ite_eq_right_iff.mpr fun h => absurd h hnot, mul_one, Fin.val_succ, Nat.cast_add,
      Nat.cast_one]
  rw [hint]; ring

/-- For `2 ≤ Nu`, the trapezoid weights on `[0, L]` sum to the fiber length `L`. -/
theorem sum_trapezoidWeight (L : ℝ) {Nu : ℕ} (hNu : 2 ≤ Nu) :
    ∑ k : Fin Nu, trapezoidWeight L Nu k = L := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, Nu = m + 2 := ⟨Nu - 2, by omega⟩
  have hfac : ∀ k : Fin (m + 2), trapezoidWeight L (m + 2) k = uniformSpacing L (m + 2) *
      (if (k : ℕ) = 0 ∨ (k : ℕ) + 1 = m + 2 then (1 / 2 : ℝ) else 1) := fun k => by
    unfold trapezoidWeight; split_ifs <;> ring
  simp_rw [hfac, ← Finset.mul_sum, sum_trapezoid_unit]; unfold uniformSpacing
  rw [show ((m + 2 : ℕ) : ℝ) - 1 = (m : ℝ) + 1 by push_cast; ring]
  exact div_mul_cancel₀ L (by positivity)

/-- Exactness of the uniform trapezoid rule on all affine functions `s ↦ c₀ + c₁ * s` on
`[0, L]` for `2 ≤ Nu`. -/
theorem trapezoid_exact_affine (L c0 c1 : ℝ) {Nu : ℕ} (hNu : 2 ≤ Nu) :
    (∑ k : Fin Nu, (c0 + c1 * uniformNode L Nu k) * trapezoidWeight L Nu k) =
      ∫ s in (0 : ℝ)..L, (c0 + c1 * s) := by
  have hint : ∫ s in (0 : ℝ)..L, (c0 + c1 * s) = c0 * L + c1 * (L ^ 2 / 2) := by
    have hi : (∫ s in (0 : ℝ)..L, (c0 + c1 * s)) =
        (∫ _ in (0 : ℝ)..L, c0) + ∫ s in (0 : ℝ)..L, c1 * s :=
      intervalIntegral.integral_add intervalIntegrable_const
        ((continuous_const.mul continuous_id).intervalIntegrable 0 L)
    rw [hi, intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    simp [smul_eq_mul]; ring
  rw [hint]
  have hsplit : (∑ k : Fin Nu, (c0 + c1 * uniformNode L Nu k) * trapezoidWeight L Nu k) =
      c0 * (∑ k : Fin Nu, trapezoidWeight L Nu k) +
      c1 * (∑ k : Fin Nu, uniformNode L Nu k * trapezoidWeight L Nu k) := by
    simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [hsplit, sum_trapezoidWeight L hNu]; congr 1
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, Nu = m + 2 := ⟨Nu - 2, by omega⟩
  have hlin : ∀ k : Fin (m + 2), uniformNode L (m + 2) k * trapezoidWeight L (m + 2) k =
      uniformSpacing L (m + 2) ^ 2 *
        ((k : ℝ) * (if (k : ℕ) = 0 ∨ (k : ℕ) + 1 = m + 2 then (1 / 2 : ℝ) else 1)) := fun k => by
    unfold uniformNode trapezoidWeight; split_ifs <;> ring
  simp_rw [hlin, ← Finset.mul_sum, sum_trapezoid_linear_unit]; unfold uniformSpacing
  have hm : ((m + 2 : ℕ) : ℝ) - 1 = (m : ℝ) + 1 := by push_cast; ring
  have hpos : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [hm]; field_simp [hpos]

/-- Gauss-Legendre quadrature count `N_GL = ⌊N_δ * (L_int / δ)⌋ + 1`. -/
def gaussLegendreCount (Nδ Lint δ : ℝ) : ℕ := Int.toNat ⌊Nδ * (Lint / δ)⌋ + 1

/-- Unfolding identity for `gaussLegendreCount`. -/
theorem gaussLegendreCount_def (Nδ Lint δ : ℝ) :
    gaussLegendreCount Nδ Lint δ = Int.toNat ⌊Nδ * (Lint / δ)⌋ + 1 := by
  unfold gaussLegendreCount; rfl

/-- Equivalence between `gaussLegendreCount` and `Nat.floor + 1`. -/
theorem gaussLegendreCount_eq_natFloor_add_one (Nδ Lint δ : ℝ) :
    gaussLegendreCount Nδ Lint δ = ⌊Nδ * (Lint / δ)⌋₊ + 1 := by
  unfold gaussLegendreCount; rw [Int.floor_toNat]

/-- Every interaction interval receives at least one Gauss-Legendre node. -/
theorem one_le_gaussLegendreCount (Nδ Lint δ : ℝ) : 1 ≤ gaussLegendreCount Nδ Lint δ :=
  Nat.le_add_left 1 _

/-- Monotonicity of `gaussLegendreCount` in `Lint` for `0 ≤ Nδ` and `0 < δ`. -/
theorem gaussLegendreCount_mono {Nδ Lint₁ Lint₂ δ : ℝ} (hNδ : 0 ≤ Nδ) (hδ : 0 < δ)
    (hL : Lint₁ ≤ Lint₂) : gaussLegendreCount Nδ Lint₁ δ ≤ gaussLegendreCount Nδ Lint₂ δ := by
  unfold gaussLegendreCount
  exact Nat.add_le_add_right (Int.toNat_le_toNat (Int.floor_mono
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hL hδ.le) hNδ))) 1

/-- Any subinterval `Lint ≤ L` is bounded by the pretabulated maximum `gaussLegendreCount`. -/
theorem gaussLegendreCount_le_max {Nδ : ℝ} (Lint L : ℝ) {δ : ℝ} (hNδ : 0 ≤ Nδ) (hδ : 0 < δ)
    (hLint : Lint ≤ L) :
    gaussLegendreCount Nδ Lint δ ≤ gaussLegendreCount Nδ L δ :=
  gaussLegendreCount_mono hNδ hδ hLint

/-! ### 3. Segment-Based Pruning Soundness (Midpoint Cutoff and Chord Deviation) -/

/-- Every differentiable curve with `‖X'(s)‖ ≤ 1` on a convex set `I` is `1`-Lipschitz on `I`. -/
theorem lipschitzOnWith_one_of_norm_deriv_le_one {X : ℝ → Vec3} {I : Set ℝ}
    (hconv : Convex ℝ I) (hdiff : DifferentiableOn ℝ X I)
    (hunit : ∀ s ∈ I, ‖derivWithin X I s‖ ≤ 1) : LipschitzOnWith 1 X I :=
  Convex.lipschitzOnWith_of_nnNorm_derivWithin_le hconv hdiff fun s hs => mod_cast hunit s hs

/-- Soundness of Step 1 midpoint-cutoff pruning: `1`-Lipschitz pieces of length `ℓ_s ≥ 0` whose
midpoints satisfy `ℓ_s + r_max ≤ ‖X_i(s_im) - X_j(s_jm)‖` are everywhere at least `r_max`
apart. -/
theorem midpoint_cutoff_sound {X_i X_j : ℝ → Vec3} {s_i0 s_j0 ℓ_s r_max : ℝ}
    (hℓ : 0 ≤ ℓ_s)
    (hLip_i : LipschitzOnWith 1 X_i (Set.Icc s_i0 (s_i0 + ℓ_s)))
    (hLip_j : LipschitzOnWith 1 X_j (Set.Icc s_j0 (s_j0 + ℓ_s)))
    (hcut : ℓ_s + r_max ≤ ‖X_i (s_i0 + ℓ_s / 2) - X_j (s_j0 + ℓ_s / 2)‖) :
    ∀ s_i ∈ Set.Icc s_i0 (s_i0 + ℓ_s), ∀ s_j ∈ Set.Icc s_j0 (s_j0 + ℓ_s),
      r_max ≤ ‖X_i s_i - X_j s_j‖ := by
  intro s_i hs_i s_j hs_j
  have hdi : ‖X_i (s_i0 + ℓ_s / 2) - X_i s_i‖ ≤ ℓ_s / 2 := by
    have h1 := hLip_i.dist_le_mul (s_i0 + ℓ_s / 2) ⟨by linarith, by linarith⟩ s_i hs_i
    rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq] at h1
    exact h1.trans (abs_le.mpr ⟨by linarith [hs_i.2], by linarith [hs_i.1]⟩)
  have hdj : ‖X_j s_j - X_j (s_j0 + ℓ_s / 2)‖ ≤ ℓ_s / 2 := by
    have h1 := hLip_j.dist_le_mul s_j hs_j (s_j0 + ℓ_s / 2) ⟨by linarith, by linarith⟩
    rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq] at h1
    exact h1.trans (abs_le.mpr ⟨by linarith [hs_j.1], by linarith [hs_j.2]⟩)
  have hdecomp : X_i (s_i0 + ℓ_s / 2) - X_j (s_j0 + ℓ_s / 2) =
      (X_i (s_i0 + ℓ_s / 2) - X_i s_i) + (X_i s_i - X_j s_j) +
        (X_j s_j - X_j (s_j0 + ℓ_s / 2)) := by abel
  have h1 := norm_add_le
    ((X_i (s_i0 + ℓ_s / 2) - X_i s_i) + (X_i s_i - X_j s_j)) (X_j s_j - X_j (s_j0 + ℓ_s / 2))
  have h2 := norm_add_le (X_i (s_i0 + ℓ_s / 2) - X_i s_i) (X_i s_i - X_j s_j)
  rw [← hdecomp] at h1; linarith

/-- Contrapositive contact completeness of Step 1 midpoint neighbor search. -/
theorem midpoint_dist_lt_cutoff_of_close_contact {X_i X_j : ℝ → Vec3}
    {s_i0 s_j0 ℓ_s : ℝ} (r_max : ℝ) {s_i s_j : ℝ} (hℓ : 0 ≤ ℓ_s)
    (hLip_i : LipschitzOnWith 1 X_i (Set.Icc s_i0 (s_i0 + ℓ_s)))
    (hLip_j : LipschitzOnWith 1 X_j (Set.Icc s_j0 (s_j0 + ℓ_s)))
    (hs_i : s_i ∈ Set.Icc s_i0 (s_i0 + ℓ_s)) (hs_j : s_j ∈ Set.Icc s_j0 (s_j0 + ℓ_s))
    (hclose : ‖X_i s_i - X_j s_j‖ < r_max) :
    ‖X_i (s_i0 + ℓ_s / 2) - X_j (s_j0 + ℓ_s / 2)‖ < ℓ_s + r_max := by
  by_contra hge; push Not at hge
  linarith [midpoint_cutoff_sound hℓ hLip_i hLip_j hge s_i hs_i s_j hs_j]

/-- Soundness of Step 3 straight-segment chord-deviation pruning: if `‖X_i - seg_i‖ ≤ Δh_i` on
`I_i`, `‖X_j - seg_j‖ ≤ Δh_j` on `I_j`, and `r_max + Δh_i + Δh_j ≤ d_segs ≤ ‖seg_i - seg_j‖`,
then `r_max ≤ ‖X_i s_i - X_j s_j‖` across `I_i × I_j`. -/
theorem chord_deviation_pruning_sound {X_i X_j seg_i seg_j : ℝ → Vec3}
    {I_i I_j : Set ℝ} {Δh_i Δh_j d_segs r_max : ℝ}
    (hdev_i : ∀ s_i ∈ I_i, ‖X_i s_i - seg_i s_i‖ ≤ Δh_i)
    (hdev_j : ∀ s_j ∈ I_j, ‖X_j s_j - seg_j s_j‖ ≤ Δh_j)
    (hseg : ∀ s_i ∈ I_i, ∀ s_j ∈ I_j, d_segs ≤ ‖seg_i s_i - seg_j s_j‖)
    (hprune : r_max + Δh_i + Δh_j ≤ d_segs) :
    ∀ s_i ∈ I_i, ∀ s_j ∈ I_j, r_max ≤ ‖X_i s_i - X_j s_j‖ := by
  intro s_i hs_i s_j hs_j
  have hi := hdev_i s_i hs_i; have hj := hdev_j s_j hs_j; have hd := hseg s_i hs_i s_j hs_j
  have hdecomp : seg_i s_i - seg_j s_j =
      (seg_i s_i - X_i s_i) + (X_i s_i - X_j s_j) + (X_j s_j - seg_j s_j) := by abel
  have h1 := norm_add_le ((seg_i s_i - X_i s_i) + (X_i s_i - X_j s_j)) (X_j s_j - seg_j s_j)
  have h2 := norm_add_le (seg_i s_i - X_i s_i) (X_i s_i - X_j s_j)
  rw [← hdecomp] at h1; rw [norm_sub_rev (seg_i s_i) (X_i s_i)] at h2; linarith

/-! ### 4. Heterogeneous Gauss-Legendre Resampling (`\eqref{eq:sumForceUp}`, `\eqref{eq:NGL}`) -/

/-- Discretized double-sum steric interaction energy between two Chebyshev-discretized fibers
using separate upsampling grids `(Nu_i, E_i, w_i)` for fiber `i` and `(Nu_j, E_j, w_j)` for
fiber `j`. -/
def discreteStericPairEnergyHet {Nu_i Nu_j Nx_i Nx_j : ℕ} (E0 a δ : ℝ)
    (E_i : Matrix (Fin Nu_i) (Fin Nx_i) ℝ) (w_i : Fin Nu_i → ℝ)
    (E_j : Matrix (Fin Nu_j) (Fin Nx_j) ℝ) (w_j : Fin Nu_j → ℝ)
    (X_i : Fin Nx_i → Vec3) (X_j : Fin Nx_j → Vec3) : ℝ :=
  ∑ k : Fin Nu_i, ∑ j : Fin Nu_j,
    stericPotentialDensity E0 a δ ‖upsamplePoint E_i X_i k - upsamplePoint E_j X_j j‖ *
      w_i k * w_j j

/-- Unfolding identity for `discreteStericPairEnergyHet`. -/
theorem discreteStericPairEnergyHet_def {Nu_i Nu_j Nx_i Nx_j : ℕ} (E0 a δ : ℝ)
    (E_i : Matrix (Fin Nu_i) (Fin Nx_i) ℝ) (w_i : Fin Nu_i → ℝ)
    (E_j : Matrix (Fin Nu_j) (Fin Nx_j) ℝ) (w_j : Fin Nu_j → ℝ)
    (X_i : Fin Nx_i → Vec3) (X_j : Fin Nx_j → Vec3) :
    discreteStericPairEnergyHet E0 a δ E_i w_i E_j w_j X_i X_j =
      ∑ k : Fin Nu_i, ∑ j : Fin Nu_j,
        stericPotentialDensity E0 a δ ‖upsamplePoint E_i X_i k - upsamplePoint E_j X_j j‖ *
          w_i k * w_j j := by
  unfold discreteStericPairEnergyHet; rfl

/-- Equal-grid specialization of `discreteStericPairEnergyHet` recovers
`discreteStericPairEnergy`. -/
@[simp]
theorem discreteStericPairEnergyHet_eq_self {Nu Nx : ℕ} (E0 a δ : ℝ)
    (E : Matrix (Fin Nu) (Fin Nx) ℝ) (w : Fin Nu → ℝ) (X_i X_j : Fin Nx → Vec3) :
    discreteStericPairEnergyHet E0 a δ E w E w X_i X_j =
      discreteStericPairEnergy E0 a δ E w X_i X_j := by
  unfold discreteStericPairEnergyHet discreteStericPairEnergy; rfl

/-- Symmetry of `discreteStericPairEnergyHet` under swapping the two fibers and their grids. -/
theorem discreteStericPairEnergyHet_comm {Nu_i Nu_j Nx_i Nx_j : ℕ} (E0 a δ : ℝ)
    (E_i : Matrix (Fin Nu_i) (Fin Nx_i) ℝ) (w_i : Fin Nu_i → ℝ)
    (E_j : Matrix (Fin Nu_j) (Fin Nx_j) ℝ) (w_j : Fin Nu_j → ℝ)
    (X_i : Fin Nx_i → Vec3) (X_j : Fin Nx_j → Vec3) :
    discreteStericPairEnergyHet E0 a δ E_i w_i E_j w_j X_i X_j =
      discreteStericPairEnergyHet E0 a δ E_j w_j E_i w_i X_j X_i := by
  unfold discreteStericPairEnergyHet; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
    rw [norm_sub_rev]; ring

/-- Chebyshev nodal steric force `F^(i)_node` on fiber `i` due to fiber `j` using separate
upsampling grids `(Nu_i, E_i, w_i)` and `(Nu_j, E_j, w_j)`. -/
def stericNodalForceHet {Nu_i Nu_j Nx_i Nx_j : ℕ} (E0 a δ : ℝ)
    (E_i : Matrix (Fin Nu_i) (Fin Nx_i) ℝ) (w_i : Fin Nu_i → ℝ)
    (E_j : Matrix (Fin Nu_j) (Fin Nx_j) ℝ) (w_j : Fin Nu_j → ℝ)
    (X_i : Fin Nx_i → Vec3) (X_j : Fin Nx_j → Vec3) (node : Fin Nx_i) : Vec3 :=
  -∑ k : Fin Nu_i, ∑ j : Fin Nu_j,
    (stericPotentialDeriv E0 a δ ‖upsamplePoint E_i X_i k - upsamplePoint E_j X_j j‖ *
      E_i k node * w_i k * w_j j) •
      (‖upsamplePoint E_i X_i k - upsamplePoint E_j X_j j‖⁻¹ •
        (upsamplePoint E_i X_i k - upsamplePoint E_j X_j j))

/-- Unfolding identity for `stericNodalForceHet`. -/
theorem stericNodalForceHet_def {Nu_i Nu_j Nx_i Nx_j : ℕ} (E0 a δ : ℝ)
    (E_i : Matrix (Fin Nu_i) (Fin Nx_i) ℝ) (w_i : Fin Nu_i → ℝ)
    (E_j : Matrix (Fin Nu_j) (Fin Nx_j) ℝ) (w_j : Fin Nu_j → ℝ)
    (X_i : Fin Nx_i → Vec3) (X_j : Fin Nx_j → Vec3) (node : Fin Nx_i) :
    stericNodalForceHet E0 a δ E_i w_i E_j w_j X_i X_j node =
      -∑ k : Fin Nu_i, ∑ j : Fin Nu_j,
        (stericPotentialDeriv E0 a δ ‖upsamplePoint E_i X_i k - upsamplePoint E_j X_j j‖ *
          E_i k node * w_i k * w_j j) •
          (‖upsamplePoint E_i X_i k - upsamplePoint E_j X_j j‖⁻¹ •
            (upsamplePoint E_i X_i k - upsamplePoint E_j X_j j)) := by
  unfold stericNodalForceHet; rfl

/-- Equal-grid specialization of `stericNodalForceHet` recovers `stericNodalForce`. -/
@[simp]
theorem stericNodalForceHet_eq_self {Nu Nx : ℕ} (E0 a δ : ℝ)
    (E : Matrix (Fin Nu) (Fin Nx) ℝ) (w : Fin Nu → ℝ) (X_i X_j : Fin Nx → Vec3)
    (node : Fin Nx) :
    stericNodalForceHet E0 a δ E w E w X_i X_j node =
      stericNodalForce E0 a δ E w X_i X_j node := by
  unfold stericNodalForceHet stericNodalForce; rfl

/-- Exact nodal gradient theorem for heterogeneous upsampling grids: when `0 < δ` and every
interacting upsampled pair `(k, j)` (`w_i k * w_j j ≠ 0`) has
`upsamplePoint E_i X_i k ≠ upsamplePoint E_j X_j j`, the gradient of
`discreteStericPairEnergyHet` wrt `X_i node` is
`-stericNodalForceHet E0 a δ E_i w_i E_j w_j X_i X_j node`. -/
theorem hasGradientAt_discreteStericPairEnergyHet {Nu_i Nu_j Nx_i Nx_j : ℕ} (E0 a : ℝ) {δ : ℝ}
    (hδ : 0 < δ) (E_i : Matrix (Fin Nu_i) (Fin Nx_i) ℝ) (w_i : Fin Nu_i → ℝ)
    (E_j : Matrix (Fin Nu_j) (Fin Nx_j) ℝ) (w_j : Fin Nu_j → ℝ)
    (X_i : Fin Nx_i → Vec3) (X_j : Fin Nx_j → Vec3) (node : Fin Nx_i)
    (hne : ∀ (k : Fin Nu_i) (j : Fin Nu_j),
      w_i k * w_j j ≠ 0 → upsamplePoint E_i X_i k ≠ upsamplePoint E_j X_j j) :
    HasGradientAt
      (fun y : Vec3 =>
        discreteStericPairEnergyHet E0 a δ E_i w_i E_j w_j (Function.update X_i node y) X_j)
      (-stericNodalForceHet E0 a δ E_i w_i E_j w_j X_i X_j node) (X_i node) := by
  unfold discreteStericPairEnergyHet stericNodalForceHet; rw [neg_neg]
  refine hasGradientAt_sum Finset.univ fun k _ => hasGradientAt_sum Finset.univ fun j _ => ?_
  by_cases hw : w_i k * w_j j = 0
  · have hfn : (fun y : Vec3 => stericPotentialDensity E0 a δ
        ‖upsamplePoint E_i (Function.update X_i node y) k - upsamplePoint E_j X_j j‖ *
        w_i k * w_j j) = fun _ => 0 := funext fun y => by
      linear_combination stericPotentialDensity E0 a δ
        ‖upsamplePoint E_i (Function.update X_i node y) k - upsamplePoint E_j X_j j‖ * hw
    have hsc : stericPotentialDeriv E0 a δ
        ‖upsamplePoint E_i X_i k - upsamplePoint E_j X_j j‖ *
        E_i k node * w_i k * w_j j = 0 := by
      linear_combination stericPotentialDeriv E0 a δ
        ‖upsamplePoint E_i X_i k - upsamplePoint E_j X_j j‖ * E_i k node * hw
    rw [hfn, hsc, zero_smul]; exact hasGradientAt_const (0 : ℝ) (x := X_i node)
  · have hrad := hasGradientAt_radial_upsample E_i X_i k node (upsamplePoint E_j X_j j)
      (hne k j hw) (hasDerivAt_stericPotentialDensity E0 a hδ.ne' _)
    have hfn : (fun y : Vec3 => stericPotentialDensity E0 a δ
        ‖upsamplePoint E_i (Function.update X_i node y) k - upsamplePoint E_j X_j j‖ *
        w_i k * w_j j) = fun y => (w_i k * w_j j) * stericPotentialDensity E0 a δ
          ‖upsamplePoint E_i (Function.update X_i node y) k - upsamplePoint E_j X_j j‖ :=
      funext fun _ => by ring
    rw [hfn, hasGradientAt_iff_hasFDerivAt]
    refine (hrad.hasFDerivAt.const_mul (w_i k * w_j j)).congr_fderiv ?_; ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, InnerProductSpace.toDual_apply_apply,
      smul_eq_mul, inner_smul_left, RCLike.conj_to_real]; ring

/-- Negative gradient formulation `-∇_{X_i node} discreteStericPairEnergyHet =
stericNodalForceHet`. -/
theorem neg_gradient_discreteStericPairEnergyHet_eq_stericNodalForceHet
    {Nu_i Nu_j Nx_i Nx_j : ℕ} (E0 a : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (E_i : Matrix (Fin Nu_i) (Fin Nx_i) ℝ) (w_i : Fin Nu_i → ℝ)
    (E_j : Matrix (Fin Nu_j) (Fin Nx_j) ℝ) (w_j : Fin Nu_j → ℝ)
    (X_i : Fin Nx_i → Vec3) (X_j : Fin Nx_j → Vec3) (node : Fin Nx_i)
    (hne : ∀ (k : Fin Nu_i) (j : Fin Nu_j),
      w_i k * w_j j ≠ 0 → upsamplePoint E_i X_i k ≠ upsamplePoint E_j X_j j) :
    -∇ (fun y : Vec3 =>
        discreteStericPairEnergyHet E0 a δ E_i w_i E_j w_j (Function.update X_i node y) X_j)
        (X_i node) = stericNodalForceHet E0 a δ E_i w_i E_j w_j X_i X_j node := by
  rw [(hasGradientAt_discreteStericPairEnergyHet E0 a hδ E_i w_i E_j w_j X_i X_j node
    hne).gradient, neg_neg]

/-- Newton's third law for heterogeneous upsampling grids when both `E_i` and `E_j` have row
sums equal to `1`. -/
theorem sum_stericNodalForceHet_add_eq_zero {Nu_i Nu_j Nx_i Nx_j : ℕ} (E0 a δ : ℝ)
    (E_i : Matrix (Fin Nu_i) (Fin Nx_i) ℝ) (w_i : Fin Nu_i → ℝ)
    (E_j : Matrix (Fin Nu_j) (Fin Nx_j) ℝ) (w_j : Fin Nu_j → ℝ)
    (hEi : ∀ k : Fin Nu_i, ∑ node : Fin Nx_i, E_i k node = 1)
    (hEj : ∀ j : Fin Nu_j, ∑ node : Fin Nx_j, E_j j node = 1)
    (X_i : Fin Nx_i → Vec3) (X_j : Fin Nx_j → Vec3) :
    (∑ node : Fin Nx_i, stericNodalForceHet E0 a δ E_i w_i E_j w_j X_i X_j node) +
      (∑ node : Fin Nx_j, stericNodalForceHet E0 a δ E_j w_j E_i w_i X_j X_i node) = 0 := by
  have hsum_fiber : ∀ {Ma Na Mb Nb : ℕ}
      (Ea : Matrix (Fin Ma) (Fin Na) ℝ) (wa : Fin Ma → ℝ)
      (Eb : Matrix (Fin Mb) (Fin Nb) ℝ) (wb : Fin Mb → ℝ)
      (hEa : ∀ k : Fin Ma, ∑ node : Fin Na, Ea k node = 1)
      (Ya : Fin Na → Vec3) (Yb : Fin Nb → Vec3),
      ∑ node : Fin Na, stericNodalForceHet E0 a δ Ea wa Eb wb Ya Yb node =
        -∑ k : Fin Ma, ∑ j : Fin Mb,
          (stericPotentialDeriv E0 a δ ‖upsamplePoint Ea Ya k - upsamplePoint Eb Yb j‖ *
            wa k * wb j) • (‖upsamplePoint Ea Ya k - upsamplePoint Eb Yb j‖⁻¹ •
              (upsamplePoint Ea Ya k - upsamplePoint Eb Yb j)) := by
    intro Ma Na Mb Nb Ea wa Eb wb hEa Ya Yb
    unfold stericNodalForceHet
    rw [Finset.sum_neg_distrib, neg_inj, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    set uvec : Vec3 := ‖upsamplePoint Ea Ya k - upsamplePoint Eb Yb j‖⁻¹ •
        (upsamplePoint Ea Ya k - upsamplePoint Eb Yb j)
    have hfactor : ∀ node : Fin Na,
        (stericPotentialDeriv E0 a δ ‖upsamplePoint Ea Ya k - upsamplePoint Eb Yb j‖ *
          Ea k node * wa k * wb j) • uvec =
        Ea k node • ((stericPotentialDeriv E0 a δ
          ‖upsamplePoint Ea Ya k - upsamplePoint Eb Yb j‖ * wa k * wb j) • uvec) := fun node => by
      dsimp only [uvec]; rw [smul_smul, smul_smul, smul_smul]; ring_nf
    simp_rw [hfactor, ← Finset.sum_smul, hEa k, one_smul]
  rw [hsum_fiber E_i w_i E_j w_j hEi X_i X_j, hsum_fiber E_j w_j E_i w_i hEj X_j X_i,
    ← neg_add, neg_eq_zero,
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j k =>
      (stericPotentialDeriv E0 a δ ‖upsamplePoint E_j X_j j - upsamplePoint E_i X_i k‖ *
        w_j j * w_i k) • (‖upsamplePoint E_j X_j j - upsamplePoint E_i X_i k‖⁻¹ •
          (upsamplePoint E_j X_j j - upsamplePoint E_i X_i k))), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ => ?_; rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [norm_sub_rev (upsamplePoint E_j X_j j),
    show upsamplePoint E_j X_j j - upsamplePoint E_i X_i k =
      -(upsamplePoint E_i X_i k - upsamplePoint E_j X_j j) from (neg_sub _ _).symm,
    show stericPotentialDeriv E0 a δ ‖upsamplePoint E_i X_i k - upsamplePoint E_j X_j j‖ *
        w_j j * w_i k =
      stericPotentialDeriv E0 a δ ‖upsamplePoint E_i X_i k - upsamplePoint E_j X_j j‖ *
        w_i k * w_j j by ring,
    smul_neg, smul_neg, add_neg_cancel]

/-! ### 5. Physical Steric Parameter Scaling and `4δ` Cutoff Tail Bound -/

/-- Four-standard-deviation steric cutoff radius `r_max = 4 * δ` (Section 4, line 529). -/
def stericCutoffRadius (δ : ℝ) : ℝ := 4 * δ

/-- Unfolding identity for `stericCutoffRadius`. -/
@[simp, grind =]
theorem stericCutoffRadius_def (δ : ℝ) : stericCutoffRadius δ = 4 * δ := by
  unfold stericCutoffRadius; rfl

/-- Physical steric energy scale `E₀ = B * k_B * T` (Section 4, line 529). -/
def stericEnergyScale (B kBT : ℝ) : ℝ := B * kBT

/-- Unfolding identity for `stericEnergyScale`. -/
@[simp, grind =]
theorem stericEnergyScale_def (B kBT : ℝ) : stericEnergyScale B kBT = B * kBT := by
  unfold stericEnergyScale; rfl

/-- Gaussian tail bound beyond the `4δ` truncation cutoff: when `0 ≤ E₀ / (a * δ)`, `0 < δ`,
and `stericCutoffRadius δ ≤ r`, the radial derivative is at most
`(E₀ / (a * δ)) * √(2 / π) * exp(-8)`. -/
theorem stericPotentialDeriv_le_of_cutoff_le {E0 a δ r : ℝ}
    (hEaδ : 0 ≤ E0 / (a * δ)) (hδ : 0 < δ) (hr : stericCutoffRadius δ ≤ r) :
    stericPotentialDeriv E0 a δ r ≤
      (E0 / (a * δ)) * Real.sqrt (2 / Real.pi) * Real.exp (-8) := by
  unfold stericPotentialDeriv
  have hr4 : 4 * δ ≤ r := by simpa [stericCutoffRadius] using hr
  have hsq : 16 * δ ^ 2 ≤ r ^ 2 := by
    have h4 : (4 * δ) ^ 2 ≤ r ^ 2 := by
      nlinarith [sq_nonneg (r - 4 * δ)]
    linarith
  have hden : 0 < 2 * δ ^ 2 := by positivity
  have hexp_arg : -(r ^ 2) / (2 * δ ^ 2) ≤ -8 := by
    have hdiv : (16 * δ ^ 2) / (2 * δ ^ 2) ≤ r ^ 2 / (2 * δ ^ 2) :=
      div_le_div_of_nonneg_right hsq hden.le
    have h8 : (16 * δ ^ 2) / (2 * δ ^ 2) = 8 := by
      field_simp [hδ.ne']; norm_num
    rw [h8] at hdiv
    rw [neg_div]; linarith
  have hexp : Real.exp (-(r ^ 2) / (2 * δ ^ 2)) ≤ Real.exp (-8) :=
    Real.exp_le_exp.mpr hexp_arg
  exact mul_le_mul_of_nonneg_left hexp (mul_nonneg hEaδ (Real.sqrt_nonneg _))

/-! ### 6. Straight-Segment Quadratic Distance Minimization (Section 4.2, Step 2) -/

/-- Affine straight-segment parameterization `(1 - t) • p₀ + t • p₁` between endpoints
`p₀, p₁ : Vec3` (Section 4.2 Step 2, line 562, and Fig. `\ref{fig:SegSch}(b)`). -/
def straightSegment (p₀ p₁ : Vec3) (t : ℝ) : Vec3 :=
  (1 - t) • p₀ + t • p₁

/-- Unfolding identity for `straightSegment`. -/
@[simp, grind =]
theorem straightSegment_def (p₀ p₁ : Vec3) (t : ℝ) :
    straightSegment p₀ p₁ t = (1 - t) • p₀ + t • p₁ := by
  unfold straightSegment; rfl

/-- Endpoint-increment form `straightSegment p₀ p₁ t = p₀ + t • (p₁ - p₀)`. -/
theorem straightSegment_eq_add_smul (p₀ p₁ : Vec3) (t : ℝ) :
    straightSegment p₀ p₁ t = p₀ + t • (p₁ - p₀) := by
  unfold straightSegment; rw [sub_smul, one_smul, smul_sub]; abel

/-- Squared Euclidean distance `‖straightSegment p₀ p₁ t - straightSegment q₀ q₁ u‖²`
between two straight segments. -/
def segmentPairSqDist (p₀ p₁ q₀ q₁ : Vec3) (t u : ℝ) : ℝ :=
  ‖straightSegment p₀ p₁ t - straightSegment q₀ q₁ u‖ ^ 2

/-- Unfolding identity for `segmentPairSqDist`. -/
theorem segmentPairSqDist_def (p₀ p₁ q₀ q₁ : Vec3) (t u : ℝ) :
    segmentPairSqDist p₀ p₁ q₀ q₁ t u =
      ‖straightSegment p₀ p₁ t - straightSegment q₀ q₁ u‖ ^ 2 := by
  unfold segmentPairSqDist; rfl

/-- Continuity of `straightSegment p₀ p₁`. -/
private theorem continuous_straightSegment (p₀ p₁ : Vec3) :
    Continuous (straightSegment p₀ p₁) := by
  have h : straightSegment p₀ p₁ = fun t => (1 - t) • p₀ + t • p₁ := rfl
  rw [h]
  exact ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)

/-- Continuity of `(t, u) ↦ segmentPairSqDist p₀ p₁ q₀ q₁ t u`. -/
private theorem continuous_segmentPairSqDist (p₀ p₁ q₀ q₁ : Vec3) :
    Continuous (fun z : ℝ × ℝ => segmentPairSqDist p₀ p₁ q₀ q₁ z.1 z.2) := by
  have h : (fun z : ℝ × ℝ => segmentPairSqDist p₀ p₁ q₀ q₁ z.1 z.2) =
      fun z : ℝ × ℝ => ‖straightSegment p₀ p₁ z.1 - straightSegment q₀ q₁ z.2‖ ^ 2 := rfl
  rw [h]
  exact (((continuous_straightSegment p₀ p₁).comp continuous_fst).sub
    ((continuous_straightSegment q₀ q₁).comp continuous_snd)).norm.pow 2

private theorem exists_min_on_unitSquare {f : ℝ → ℝ → ℝ}
    (hf : Continuous (fun z : ℝ × ℝ => f z.1 z.2)) :
    ∃ t_star ∈ Set.Icc (0 : ℝ) 1, ∃ u_star ∈ Set.Icc (0 : ℝ) 1,
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
        f t_star u_star ≤ f t u := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have hne : (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).Nonempty :=
    (Set.nonempty_Icc.mpr zero_le_one).prod (Set.nonempty_Icc.mpr zero_le_one)
  obtain ⟨⟨t_star, u_star⟩, hmem, hmin⟩ := hcomp.exists_isMinOn hne hf.continuousOn
  exact ⟨t_star, hmem.1, u_star, hmem.2, fun t ht u hu => isMinOn_iff.mp hmin (t, u) ⟨ht, hu⟩⟩

/-- Existence of a global minimizer `(t_star, u_star) ∈ [0, 1]²` of `segmentPairSqDist`
by compactness of `[0, 1] × [0, 1]`. -/
theorem exists_segmentPairSqDist_min (p₀ p₁ q₀ q₁ : Vec3) :
    ∃ t_star ∈ Set.Icc (0 : ℝ) 1, ∃ u_star ∈ Set.Icc (0 : ℝ) 1,
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
        segmentPairSqDist p₀ p₁ q₀ q₁ t_star u_star ≤ segmentPairSqDist p₀ p₁ q₀ q₁ t u :=
  exists_min_on_unitSquare (continuous_segmentPairSqDist p₀ p₁ q₀ q₁)

/-- Exact quadratic expansion of `segmentPairSqDist p₀ p₁ q₀ q₁ t u` in `(t, u)`. -/
theorem segmentPairSqDist_eq_quadratic (p₀ p₁ q₀ q₁ : Vec3) (t u : ℝ) :
    segmentPairSqDist p₀ p₁ q₀ q₁ t u =
      ‖p₁ - p₀‖ ^ 2 * t ^ 2 - 2 * ⟪p₁ - p₀, q₁ - q₀⟫ * t * u + ‖q₁ - q₀‖ ^ 2 * u ^ 2 +
        2 * ⟪p₁ - p₀, p₀ - q₀⟫ * t - 2 * ⟪q₁ - q₀, p₀ - q₀⟫ * u + ‖p₀ - q₀‖ ^ 2 := by
  unfold segmentPairSqDist
  rw [straightSegment_eq_add_smul, straightSegment_eq_add_smul]
  have hdiff : (p₀ + t • (p₁ - p₀)) - (q₀ + u • (q₁ - q₀)) =
      (p₀ - q₀) + (t • (p₁ - p₀) - u • (q₁ - q₀)) := by abel
  rw [hdiff, norm_add_sq_real, norm_sub_sq_real (t • (p₁ - p₀)) (u • (q₁ - q₀))]
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (p₀ - q₀) (p₁ - p₀), real_inner_comm (p₀ - q₀) (q₁ - q₀)]
  ring

/-- First-order variational inequality (KKT optimality condition) for any minimizer
`(t_star, u_star) ∈ [0, 1]²` of `segmentPairSqDist`:
`0 ≤ ⟪p₁ - p₀, d_star⟫ * (t - t_star) - ⟪q₁ - q₀, d_star⟫ * (u - u_star)` for all
`(t, u) ∈ [0, 1]²`, where `d_star = straightSegment p₀ p₁ t_star - straightSegment q₀ q₁ u_star`. -/
theorem segmentPairSqDist_min_kkt (p₀ p₁ q₀ q₁ : Vec3)
    {t_star u_star : ℝ} (ht_star : t_star ∈ Set.Icc (0 : ℝ) 1)
      (hu_star : u_star ∈ Set.Icc (0 : ℝ) 1)
    (hmin : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      segmentPairSqDist p₀ p₁ q₀ q₁ t_star u_star ≤ segmentPairSqDist p₀ p₁ q₀ q₁ t u)
    {t u : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ ⟪p₁ - p₀, straightSegment p₀ p₁ t_star - straightSegment q₀ q₁ u_star⟫ * (t - t_star) -
      ⟪q₁ - q₀, straightSegment p₀ p₁ t_star - straightSegment q₀ q₁ u_star⟫ * (u - u_star) := by
  set d_star : Vec3 := straightSegment p₀ p₁ t_star - straightSegment q₀ q₁ u_star
  set w : Vec3 := (t - t_star) • (p₁ - p₀) - (u - u_star) • (q₁ - q₀)
  have hlin : ⟪w, d_star⟫ =
      ⟪p₁ - p₀, d_star⟫ * (t - t_star) - ⟪q₁ - q₀, d_star⟫ * (u - u_star) := by
    dsimp only [w]
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]; ring
  rw [← hlin]
  by_contra hlt
  push Not at hlt
  set θ : ℝ := min 1 (-⟪w, d_star⟫ / (‖w‖ ^ 2 + 1))
  have hden : 0 < ‖w‖ ^ 2 + 1 := by positivity
  have hθ_pos : 0 < θ := lt_min one_pos (div_pos (neg_pos.mpr hlt) hden)
  have hθ_le_one : θ ≤ 1 := min_le_left _ _
  have hθ_le_ratio : θ ≤ -⟪w, d_star⟫ / (‖w‖ ^ 2 + 1) := min_le_right _ _
  have htθ : t_star + θ * (t - t_star) ∈ Set.Icc (0 : ℝ) 1 := by
    have h0 : 0 ≤ (1 - θ) * t_star + θ * t :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr hθ_le_one) ht_star.1) (mul_nonneg hθ_pos.le ht.1)
    have h1 : (1 - θ) * t_star + θ * t ≤ (1 - θ) * 1 + θ * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left ht_star.2 (sub_nonneg.mpr hθ_le_one))
        (mul_le_mul_of_nonneg_left ht.2 hθ_pos.le)
    refine ⟨?_, ?_⟩ <;> linarith
  have huθ : u_star + θ * (u - u_star) ∈ Set.Icc (0 : ℝ) 1 := by
    have h0 : 0 ≤ (1 - θ) * u_star + θ * u :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr hθ_le_one) hu_star.1) (mul_nonneg hθ_pos.le hu.1)
    have h1 : (1 - θ) * u_star + θ * u ≤ (1 - θ) * 1 + θ * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left hu_star.2 (sub_nonneg.mpr hθ_le_one))
        (mul_le_mul_of_nonneg_left hu.2 hθ_pos.le)
    refine ⟨?_, ?_⟩ <;> linarith
  have hstep := hmin (t_star + θ * (t - t_star)) htθ (u_star + θ * (u - u_star)) huθ
  have hvec : straightSegment p₀ p₁ (t_star + θ * (t - t_star)) -
      straightSegment q₀ q₁ (u_star + θ * (u - u_star)) = d_star + θ • w := by
    dsimp only [d_star, w]
    simp only [straightSegment_eq_add_smul, add_smul, smul_smul, smul_sub]
    abel
  have hsq : segmentPairSqDist p₀ p₁ q₀ q₁ (t_star + θ * (t - t_star))
      (u_star + θ * (u - u_star)) =
      ‖d_star‖ ^ 2 + 2 * θ * ⟪w, d_star⟫ + θ ^ 2 * ‖w‖ ^ 2 := by
    unfold segmentPairSqDist
    rw [hvec, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, real_inner_comm d_star w]
    ring
  have hle0 : 0 ≤ 2 * θ * ⟪w, d_star⟫ + θ ^ 2 * ‖w‖ ^ 2 := by
    have hbase : segmentPairSqDist p₀ p₁ q₀ q₁ t_star u_star = ‖d_star‖ ^ 2 := rfl
    rw [hbase, hsq] at hstep
    linarith
  have hdiv0 : 0 ≤ 2 * ⟪w, d_star⟫ + θ * ‖w‖ ^ 2 := by
    have hfac : 2 * θ * ⟪w, d_star⟫ + θ ^ 2 * ‖w‖ ^ 2 =
        θ * (2 * ⟪w, d_star⟫ + θ * ‖w‖ ^ 2) := by ring
    rw [hfac] at hle0
    exact nonneg_of_mul_nonneg_right hle0 hθ_pos
  have hθ_mul : θ * (‖w‖ ^ 2 + 1) ≤ -⟪w, d_star⟫ :=
    (le_div_iff₀ hden).mp hθ_le_ratio
  have hθ_sq : θ * ‖w‖ ^ 2 ≤ -⟪w, d_star⟫ := by nlinarith [hθ_pos.le]
  linarith

end Papers.arxiv_2408_15913
