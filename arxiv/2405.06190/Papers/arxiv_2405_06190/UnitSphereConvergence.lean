module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Needham, Clayton Shonkwiler, "Geometric
   approaches to matrix normalization and graph balancing", arXiv:2405.06190,
   https://arxiv.org/abs/2405.06190, DOI: https://doi.org/10.1017/fms.2025.10105. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_06190/README.md.
-/

public import Mathlib.Topology.Homotopy.Equiv
public import Papers.arxiv_2405_06190.UnitSphereFlow
public import TauCeti.Topology.Homotopy.DeformationRetract

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Unit-Sphere Gradient Flow Convergence, Local Minima, and Spherical Deformation Retracts

This module completes §3.1 of Needham and Shonkwiler, *Geometric Approaches to Matrix Normalization
and Graph Balancing* (`arXiv:2405.06190`, `main.tex:432-550`), proving nilpotency of non-minimizing
critical points, the spherical $\theta = 3/4$ Łojasiewicz inequality, preservation of
non-nilpotency, asymptotic convergence of `sphereEnergyFlow` to a unit-norm normal matrix, and the
absence of spurious local minima of $\overline{E}$, together with the complex and real spherical
strong deformation retracts onto $\mathcal{U}\mathcal{N}_d$ and
$\mathcal{U}\mathcal{N}_d^\mathbb{R}$ used in §4.3 (`main.tex:888-890`), under standard Lean axioms.

## Main declarations

* Non-minimizing critical points and spherical $\theta = 3/4$ Łojasiewicz inequality:
  `isMinOn_restrictedNonNormalEnergy_iff`, `isNilpotent_of_riemGradEnergy_eq_zero`,
  `isNilpotent_of_riemGradEnergy_eq_zero_of_not_isMinOn`,
  `isNilpotent_of_mgradient_nonNormalEnergy_eq_zero`, `sphereLojasiewiczThreshold`,
  `sphereLojasiewiczConst`, `lojasiewicz_restrictedNonNormalEnergy`,
  `exists_lojasiewicz_restrictedNonNormalEnergy`.
* Non-nilpotency preservation, asymptotic convergence (`thm:constrained gradient flow`), and absence
  of spurious local minima (`cor:no local mins`):
  `nonNormalEnergy_sphereEnergyFlow_le_div`, `tendsto_nonNormalEnergy_sphereEnergyFlow_zero`,
  `norm_sphereEnergyFlow_sub_le`, `sphereEnergyFlowLimit`, `tendsto_sphereEnergyFlowLimit`,
  `not_isNilpotent_sphereEnergyFlow`, `not_isNilpotent_sphereEnergyFlowLimit`,
  `sphereEnergyFlowLimit_mem_unitNormalMatrices`, `isRealMatrix_sphereEnergyFlowLimit`,
  `sphereEnergyFlowLimit_eq_self_of_mem_unitNormalMatrices`, `tendsto_sphereEnergyFlow`,
  `dist_sphereEnergyFlow_limit_le`, `isStarNormal_of_isLocalMin_restrictedNonNormalEnergy`,
  `isMinOn_of_isLocalMin_restrictedNonNormalEnergy`.
* Spherical strong deformation retracts and homotopy equivalences (§4.3):
  `unitSphereNonNilpotentMatrices`, `realUnitSphereNonNilpotentMatrices`,
  `continuousOn_sphereEnergyFlow_uncurry`, `compactifiedSphereEnergyFlow`,
  `continuousOn_compactifiedSphereEnergyFlow`, `continuousOn_sphereEnergyFlowLimit`,
  `unitNormalMatrices_strongDeformationRetract_unitSphereNonNilpotent`,
  `unitNormalHomotopyEquivUnitSphereNonNilpotent`,
  `realUnitNormalMatrices_strongDeformationRetract_realUnitSphereNonNilpotent`,
  `realUnitNormalHomotopyEquivRealUnitSphereNonNilpotent`.

## Source correspondence

* §3.1 (`prop:critical points`, `main.tex:441`, `main.tex:531-545`):
  `isNilpotent_of_riemGradEnergy_eq_zero`, `isNilpotent_of_riemGradEnergy_eq_zero_of_not_isMinOn`,
  `isNilpotent_of_mgradient_nonNormalEnergy_eq_zero`, `lojasiewicz_restrictedNonNormalEnergy`.
* §3.1 (`prop:non-nilpotency`, `thm:constrained gradient flow`, `cor:no local mins`,
  `main.tex:432-550`):
  `not_isNilpotent_sphereEnergyFlow`, `not_isNilpotent_sphereEnergyFlowLimit`,
  `tendsto_sphereEnergyFlow`, `isStarNormal_of_isLocalMin_restrictedNonNormalEnergy`,
  `isMinOn_of_isLocalMin_restrictedNonNormalEnergy`.
* §4.3 (`thm:topology_balanced_graphs` proof, `main.tex:888-890`):
  `unitNormalMatrices_strongDeformationRetract_unitSphereNonNilpotent`,
  `unitNormalHomotopyEquivUnitSphereNonNilpotent`,
  `realUnitNormalMatrices_strongDeformationRetract_realUnitSphereNonNilpotent`,
  `realUnitNormalHomotopyEquivRealUnitSphereNonNilpotent`.

## Formalization Notes

None in the convergence, local-minimum, and deformation-retract results formalized here.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_06190

open Filter Matrix MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff ContinuousMap InnerProductSpace Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology unitInterval

/-! ### Critical Points and Spherical $\theta = 3/4$ Łojasiewicz Inequality -/

section CriticalPointsAndLojasiewicz

/-- Global minima of `restrictedNonNormalEnergy` on $\mathcal{U}_d$ are precisely the unit-norm
normal matrices. -/
theorem isMinOn_restrictedNonNormalEnergy_iff {d : ℕ} (A : ↥(unitSphereMatrices d)) :
    IsMinOn restrictedNonNormalEnergy Set.univ A ↔ IsStarNormal A.1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hnorm0 : ‖A.1‖ = 0 := by
      rw [Matrix.frobenius_norm_def]
      simp
    exact absurd (hnorm0.symm.trans A.2) zero_ne_one
  · rw [isMinOn_iff, ← nonNormalEnergy_eq_zero_iff]
    constructor
    · intro hmin
      let i₀ : Fin d := ⟨0, hd⟩
      let E0 : Matrix (Fin d) (Fin d) ℂ := Matrix.single i₀ i₀ 1
      have hE0_unit : E0 ∈ unitSphereMatrices d := by
        rw [mem_unitSphereMatrices_iff]
        refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
        rw [one_pow, Matrix.frobenius_norm_sq_eq_sum_normSq, Finset.sum_eq_single i₀]
        · rw [Finset.sum_eq_single i₀]
          · simp [E0]
          · intro j _ hj; simp [E0, hj.symm]
          · intro h; exact absurd (Finset.mem_univ i₀) h
        · intro i _ hi
          exact Finset.sum_eq_zero fun j _ ↦ by simp [E0, hi.symm]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      have hE0_norm : IsStarNormal E0 := by
        have hct : E0ᴴ = E0 := by
          ext i j
          by_cases hi : i₀ = i <;> by_cases hj : i₀ = j <;>
            simp [E0, Matrix.conjTranspose_apply, Matrix.single_apply, hi, hj]
        rw [isStarNormal_iff, commute_iff_eq, star_eq_conjTranspose, hct]
      have hle := hmin ⟨E0, hE0_unit⟩ (Set.mem_univ _)
      simp only [restrictedNonNormalEnergy_apply,
        (nonNormalEnergy_eq_zero_iff E0).mpr hE0_norm] at hle
      exact le_antisymm hle (nonNormalEnergy_nonneg A.1)
    · intro h0 B _
      simp only [restrictedNonNormalEnergy_apply, h0]
      exact nonNormalEnergy_nonneg B.1

/-- **Non-minimizing critical points of $\overline{E}$ are nilpotent (`prop:critical points`,
`main.tex:531-545`)**: if `riemGradEnergy A = 0` and $A$ is not normal, then $A$ is nilpotent. -/
theorem isNilpotent_of_riemGradEnergy_eq_zero {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hcrit : riemGradEnergy A = 0) (hnot : ¬IsStarNormal A) :
    IsNilpotent A := by
  have hE_ne : nonNormalEnergy A ≠ 0 := fun h0 ↦ hnot ((nonNormalEnergy_eq_zero_iff A).mp h0)
  set M : Matrix (Fin d) (Fin d) ℂ := A * Aᴴ - Aᴴ * A
  have hsum0 : A * M - M * A + nonNormalEnergy A • A = 0 := by
    have h1 := congrArg (((-1 / 4 : ℝ)) • ·) (riemGradEnergy_eq A ▸ hcrit)
    rw [smul_smul, smul_zero] at h1
    have hcoeff : (-1 / 4 : ℝ) * (-4 : ℝ) = 1 := by norm_num
    rwa [hcoeff, one_smul] at h1
  let B : Matrix (Fin d) (Fin d) ℂ := (-(nonNormalEnergy A)⁻¹ : ℝ) • M
  have hAB : A * B - B * A = A := by
    have hcomm_eq : A * M - M * A = -(nonNormalEnergy A • A) := eq_neg_of_add_eq_zero_left hsum0
    dsimp only [B]
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, hcomm_eq, smul_neg, smul_smul]
    have hcoeff : -(-(nonNormalEnergy A)⁻¹ * nonNormalEnergy A) = 1 := by
      rw [neg_mul, neg_neg, inv_mul_cancel₀ hE_ne]
    rw [← neg_smul, hcoeff, one_smul]
  have hcomm : Commute A (A * B - B * A) := hAB.symm ▸ Commute.refl A
  have hnil := jacobson_nilpotent_of_commute hcomm
  rwa [hAB] at hnil

/-- Formulation of `prop:critical points` directly in terms of `IsMinOn restrictedNonNormalEnergy`:
any critical point of $\overline{E}$ on $\mathcal{U}_d$ that is not a global minimum is nilpotent.
-/
theorem isNilpotent_of_riemGradEnergy_eq_zero_of_not_isMinOn {d : ℕ}
    {A : ↥(unitSphereMatrices d)} (hcrit : riemGradEnergy A.1 = 0)
    (hnot : ¬IsMinOn restrictedNonNormalEnergy Set.univ A) :
    IsNilpotent A.1 :=
  isNilpotent_of_riemGradEnergy_eq_zero hcrit fun hnorm ↦
    hnot ((isMinOn_restrictedNonNormalEnergy_iff A).mpr hnorm)

/-- Formulation of `prop:critical points` directly in terms of `TauCeti.Manifold.mgradient` on the
isometric round unit sphere: any non-normal critical point of $\overline{E}$ on $\mathcal{U}_d$ is
nilpotent. -/
theorem isNilpotent_of_mgradient_nonNormalEnergy_eq_zero {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A ∈ unitSphereMatrices d)
    (hnot : ¬IsStarNormal A) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℂ (Fin d × Fin d)) = (2 * d ^ 2 - 1) + 1) :=
      fact_finrank_real_frobEuclidean (one_le_of_mem_unitSphereMatrices hA)
    TauCeti.Manifold.mgradient (𝓡 (2 * d ^ 2 - 1))
      (fun q : Metric.sphere (0 : EuclideanSpace ℂ (Fin d × Fin d)) 1 ↦
        nonNormalEnergy ((frobEuclideanCLE d).symm (q : EuclideanSpace ℂ (Fin d × Fin d))))
      (frobSpherePoint hA) = 0 →
      IsNilpotent A := by
  intro _ hcrit
  refine isNilpotent_of_riemGradEnergy_eq_zero ?_ hnot
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℂ (Fin d × Fin d)) = (2 * d ^ 2 - 1) + 1) :=
    fact_finrank_real_frobEuclidean (one_le_of_mem_unitSphereMatrices hA)
  have hdef := frobSpherePullbackMGradient_def nonNormalEnergy hA
  dsimp only at hdef
  rw [← mvfderiv_coe_mgradient_nonNormalEnergy_sphere hA, hdef, hcrit, map_zero, map_zero]

/-- Energy threshold $c_d^4 / 1024 > 0$ below which the radial component $16 E(A)^2$ on
$\mathcal{U}_d$ is absorbed into half of $\|\nabla E(A)\|_{\mathrm{F}}^2$. -/
def sphereLojasiewiczThreshold (d : ℕ) : ℝ :=
  benergyLojasiewiczConst d ^ 4 / 1024

/-- Definitional expansion of `sphereLojasiewiczThreshold`. -/
theorem sphereLojasiewiczThreshold_def (d : ℕ) :
    sphereLojasiewiczThreshold d = benergyLojasiewiczConst d ^ 4 / 1024 := by rfl

/-- `sphereLojasiewiczThreshold d` is strictly positive for all $d$. -/
theorem sphereLojasiewiczThreshold_pos (d : ℕ) : 0 < sphereLojasiewiczThreshold d := by
  rw [sphereLojasiewiczThreshold_def]
  exact div_pos (pow_pos (benergyLojasiewiczConst_pos d) 4) (by norm_num)

/-- Spherical $\theta = 3/4$ Łojasiewicz constant $c_d / \sqrt{2} > 0$ on $\mathcal{U}_d$. -/
def sphereLojasiewiczConst (d : ℕ) : ℝ :=
  benergyLojasiewiczConst d / Real.sqrt 2

/-- Definitional expansion of `sphereLojasiewiczConst`. -/
theorem sphereLojasiewiczConst_def (d : ℕ) :
    sphereLojasiewiczConst d = benergyLojasiewiczConst d / Real.sqrt 2 := by rfl

/-- `sphereLojasiewiczConst d` is strictly positive for all $d$. -/
theorem sphereLojasiewiczConst_pos (d : ℕ) : 0 < sphereLojasiewiczConst d := by
  rw [sphereLojasiewiczConst_def]
  exact div_pos (benergyLojasiewiczConst_pos d) (Real.sqrt_pos.mpr (by norm_num))

/-- **Explicit spherical $\theta = 3/4$ Łojasiewicz inequality**: for every $A \in \mathcal{U}_d$
with $E(A) \le c_d^4 / 1024$,
$(c_d / \sqrt{2}) \, E(A)^{3/4} \le \|\mathrm{grad}\,\overline{E}(A)\|_{\mathrm{F}}$. -/
theorem lojasiewicz_restrictedNonNormalEnergy {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A ∈ unitSphereMatrices d) (hE : nonNormalEnergy A ≤ sphereLojasiewiczThreshold d) :
    sphereLojasiewiczConst d * nonNormalEnergy A ^ (3 / 4 : ℝ) ≤ ‖riemGradEnergy A‖ := by
  set c := benergyLojasiewiczConst d
  have hc : 0 < c := benergyLojasiewiczConst_pos d
  set E := nonNormalEnergy A
  have hE_nn : 0 ≤ E := nonNormalEnergy_nonneg A
  let u : ℝ := Real.sqrt E
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg E
  have hu_sq : u ^ 2 = E := Real.sq_sqrt hE_nn
  have hu_le : u ≤ c ^ 2 / 32 := by
    refine (sq_le_sq₀ hu_nn (by positivity)).mp ?_
    rw [hu_sq]
    have hthr : sphereLojasiewiczThreshold d = (c ^ 2 / 32) ^ 2 := by
      rw [sphereLojasiewiczThreshold_def]
      ring
    rwa [hthr] at hE
  have hrpow_sq : (E ^ (3 / 4 : ℝ)) ^ 2 = u ^ 3 := by
    rw [← Real.rpow_natCast (E ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul hE_nn,
      show (3 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 3 / 2 by norm_num, ← hu_sq, ← Real.rpow_natCast u 2,
      ← Real.rpow_mul hu_nn, show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have hgrad_sq : c ^ 2 * u ^ 3 ≤ ‖gradEnergy A‖ ^ 2 := by
    have hloj := lojasiewicz_nonNormalEnergy A
    have hsq := (sq_le_sq₀ (mul_nonneg hc.le (Real.rpow_nonneg hE_nn _)) (norm_nonneg _)).mpr hloj
    rwa [mul_pow, hrpow_sq] at hsq
  have hrad_le : 16 * E ^ 2 ≤ (c ^ 2 / 2) * u ^ 3 := by
    have hE2 : 16 * E ^ 2 = (16 * u) * u ^ 3 := by rw [← hu_sq]; ring
    rw [hE2]
    exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hu_nn 3)
  have hdecomp := norm_gradEnergy_sq_eq_of_mem_unitSphere hA
  have hlhs_nn : 0 ≤ sphereLojasiewiczConst d * E ^ (3 / 4 : ℝ) :=
    mul_nonneg (sphereLojasiewiczConst_pos d).le (Real.rpow_nonneg hE_nn _)
  refine (sq_le_sq₀ hlhs_nn (norm_nonneg _)).mp ?_
  have hlhs_sq : (sphereLojasiewiczConst d * E ^ (3 / 4 : ℝ)) ^ 2 = (c ^ 2 / 2) * u ^ 3 := by
    rw [sphereLojasiewiczConst_def, mul_pow, div_pow, Real.sq_sqrt (by norm_num), hrpow_sq]
  linarith

/-- Existential Łojasiewicz neighborhood bound on $\mathcal{U}_d$ (`main.tex:441`). -/
theorem exists_lojasiewicz_restrictedNonNormalEnergy (d : ℕ) :
    ∃ ε > 0, ∃ c > 0, ∀ A ∈ unitSphereMatrices d,
      nonNormalEnergy A < ε → c * nonNormalEnergy A ^ (3 / 4 : ℝ) ≤ ‖riemGradEnergy A‖ :=
  ⟨sphereLojasiewiczThreshold d, sphereLojasiewiczThreshold_pos d, sphereLojasiewiczConst d,
    sphereLojasiewiczConst_pos d, fun _ hA hlt ↦
      lojasiewicz_restrictedNonNormalEnergy hA hlt.le⟩

end CriticalPointsAndLojasiewicz

/-! ### Energy Decay, `prop:non-nilpotency`, `thm:constrained gradient flow`, and
`cor:no local mins` -/

section ConvergenceAndNoLocalMins

/-- Explicit $O(1/t)$ energy decay along `sphereEnergyFlow` for non-nilpotent initial data
$A_0 \in \mathcal{U}_d$: for all $t > 0$,
$E(\overline{\Phi}(A_0, t)) \le \frac{\log(1 / s(A_0))}{8 t}$. -/
theorem nonNormalEnergy_sphereEnergyFlow_le_div {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) (hnil : ¬IsNilpotent A₀) {t : ℝ} (ht : 0 < t) :
    nonNormalEnergy (sphereEnergyFlow d A₀ t) ≤ Real.log (1 / eigNormSqSum A₀) / (8 * t) := by
  have hs0_pos : 0 < eigNormSqSum A₀ := (eigNormSqSum_pos_iff_not_isNilpotent A₀).mpr hnil
  have hst_le_one : eigNormSqSum (sphereEnergyFlow d A₀ t) ≤ 1 := by
    have hle := eigNormSqSum_le_norm_sq (sphereEnergyFlow d A₀ t)
    rwa [norm_sphereEnergyFlow hA₀ ht.le, one_pow] at hle
  rw [eigNormSqSum_sphereEnergyFlow hA₀ ht.le] at hst_le_one
  have hexp_le : Real.exp (8 * ∫ τ in (0 : ℝ)..t, nonNormalEnergy (sphereEnergyFlow d A₀ τ)) ≤
      1 / eigNormSqSum A₀ := (le_div_iff₀ hs0_pos).mpr hst_le_one
  have hlog_le : 8 * ∫ τ in (0 : ℝ)..t, nonNormalEnergy (sphereEnergyFlow d A₀ τ) ≤
      Real.log (1 / eigNormSqSum A₀) := by
    rw [← Real.log_exp (8 * ∫ τ in (0 : ℝ)..t, nonNormalEnergy (sphereEnergyFlow d A₀ τ))]
    exact Real.log_le_log (Real.exp_pos _) hexp_le
  have hcont_E : ContinuousOn (fun τ ↦ nonNormalEnergy (sphereEnergyFlow d A₀ τ))
      (Set.uIcc 0 t) :=
    (contDiff_nonNormalEnergy d).continuous.continuousOn.comp
      ((continuousOn_sphereEnergyFlow A₀).mono fun τ hτ ↦ by
        rw [Set.uIcc_of_le ht.le] at hτ
        exact hτ.1) (Set.mapsTo_univ _ _)
  have hint_ge : t * nonNormalEnergy (sphereEnergyFlow d A₀ t) ≤
      ∫ τ in (0 : ℝ)..t, nonNormalEnergy (sphereEnergyFlow d A₀ τ) := by
    have hconst_int : ∫ _τ in (0 : ℝ)..t, nonNormalEnergy (sphereEnergyFlow d A₀ t) =
        t * nonNormalEnergy (sphereEnergyFlow d A₀ t) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    rw [← hconst_int]
    exact intervalIntegral.integral_mono_on ht.le intervalIntegrable_const
      hcont_E.intervalIntegrable fun τ hτ ↦
        nonNormalEnergy_sphereEnergyFlow_le hA₀ hτ.1 hτ.2
  exact (le_div_iff₀ (by positivity : 0 < 8 * t)).mpr (by linarith)

/-- For every non-nilpotent $A_0 \in \mathcal{U}_d$, $E(\overline{\Phi}(A_0, t)) \to 0$ as
$t \to \infty$. -/
theorem tendsto_nonNormalEnergy_sphereEnergyFlow_zero {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) (hnil : ¬IsNilpotent A₀) :
    Tendsto (fun t ↦ nonNormalEnergy (sphereEnergyFlow d A₀ t)) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun t : ℝ ↦ Real.log (1 / eigNormSqSum A₀) / (8 * t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ (Real.log (1 / eigNormSqSum A₀) / 8) * t⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul (Real.log (1 / eigNormSqSum A₀) / 8)
    refine h1.congr fun t ↦ ?_
    ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv
    (Filter.Eventually.of_forall fun _ ↦ nonNormalEnergy_nonneg _)
    (Filter.eventually_atTop.mpr ⟨1, fun t ht ↦
      nonNormalEnergy_sphereEnergyFlow_le_div hA₀ hnil (lt_of_lt_of_le zero_lt_one ht)⟩)

private lemma norm_sphereEnergyFlow_sub_le_of_pos {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hE_thr : nonNormalEnergy (sphereEnergyFlow d A₀ s) ≤ sphereLojasiewiczThreshold d)
    (hpos : ∀ τ ∈ Set.Icc s t, 0 < nonNormalEnergy (sphereEnergyFlow d A₀ τ)) :
    ‖sphereEnergyFlow d A₀ t - sphereEnergyFlow d A₀ s‖ ≤
      (4 / sphereLojasiewiczConst d) * nonNormalEnergy (sphereEnergyFlow d A₀ s) ^ (1 / 4 : ℝ) -
        (4 / sphereLojasiewiczConst d) *
          nonNormalEnergy (sphereEnergyFlow d A₀ t) ^ (1 / 4 : ℝ) := by
  set γ := sphereEnergyFlow d A₀
  set c := sphereLojasiewiczConst d
  have hc : 0 < c := sphereLojasiewiczConst_pos d
  have hcont_riem : Continuous (riemGradEnergy (d := d)) := (contDiff_riemGradEnergy d).continuous
  have hcont_flow : ContinuousOn γ (Set.Ici 0) := continuousOn_sphereEnergyFlow A₀
  have hsub_Ici : Set.uIcc s t ⊆ Set.Ici 0 := fun τ hτ ↦
    hs.trans ((Set.uIcc_of_le hst).symm ▸ hτ).1
  have huIcc : Set.uIcc s t = Set.Icc s t := Set.uIcc_of_le hst
  let Ψ : ℝ → ℝ := fun τ ↦ (4 / c) * nonNormalEnergy (γ τ) ^ (1 / 4 : ℝ)
  let Ψ' : ℝ → ℝ :=
    fun τ ↦ -(1 / c) * nonNormalEnergy (γ τ) ^ (-3 / 4 : ℝ) * ‖riemGradEnergy (γ τ)‖ ^ 2
  have hΨ_deriv : ∀ τ ∈ Set.uIcc s t, HasDerivAt Ψ (Ψ' τ) τ := fun τ hτ ↦ by
    have hf_pos := hpos τ (huIcc ▸ hτ)
    have hf_d := hasDerivAt_nonNormalEnergy_sphereEnergyFlow hA₀ (hsub_Ici hτ)
    refine ((hf_d.rpow_const (Or.inl hf_pos.ne')).const_mul (4 / c)).congr_deriv ?_
    dsimp only [Ψ']
    rw [show (1 / 4 : ℝ) - 1 = -3 / 4 by norm_num]
    ring
  have hΨ'_cont : ContinuousOn Ψ' (Set.uIcc s t) := by
    have hE_cont : ContinuousOn (fun τ ↦ nonNormalEnergy (γ τ)) (Set.uIcc s t) :=
      (contDiff_nonNormalEnergy d).continuous.continuousOn.comp (hcont_flow.mono hsub_Ici)
        (Set.mapsTo_univ _ _)
    have hrpow_cont : ContinuousOn (fun τ ↦ nonNormalEnergy (γ τ) ^ (-3 / 4 : ℝ))
        (Set.uIcc s t) :=
      hE_cont.rpow_const fun τ hτ ↦ Or.inl (hpos τ (huIcc ▸ hτ)).ne'
    exact (continuousOn_const.mul hrpow_cont).mul
      ((hcont_riem.norm.pow 2).continuousOn.comp (hcont_flow.mono hsub_Ici) (Set.mapsTo_univ _ _))
  have hgrad_le : ∀ τ ∈ Set.Icc s t, ‖riemGradEnergy (γ τ)‖ ≤ -Ψ' τ := fun τ hτ ↦ by
    have hf_pos := hpos τ hτ
    have hτ_unit : γ τ ∈ unitSphereMatrices d :=
      sphereEnergyFlow_mem_unitSphereMatrices hA₀ (hs.trans hτ.1)
    have hτ_thr : nonNormalEnergy (γ τ) ≤ sphereLojasiewiczThreshold d :=
      (nonNormalEnergy_sphereEnergyFlow_le hA₀ hs hτ.1).trans hE_thr
    have hloj := lojasiewicz_restrictedNonNormalEnergy hτ_unit hτ_thr
    have hmul1 : (1 / c) * nonNormalEnergy (γ τ) ^ (-3 / 4 : ℝ) *
        (c * nonNormalEnergy (γ τ) ^ (3 / 4 : ℝ)) ≤
        (1 / c) * nonNormalEnergy (γ τ) ^ (-3 / 4 : ℝ) * ‖riemGradEnergy (γ τ)‖ :=
      mul_le_mul_of_nonneg_left hloj
        (mul_nonneg (one_div_nonneg.mpr hc.le) (Real.rpow_nonneg hf_pos.le _))
    have hcancel : (1 / c) * nonNormalEnergy (γ τ) ^ (-3 / 4 : ℝ) *
        (c * nonNormalEnergy (γ τ) ^ (3 / 4 : ℝ)) = 1 := by
      calc (1 / c) * nonNormalEnergy (γ τ) ^ (-3 / 4 : ℝ) *
            (c * nonNormalEnergy (γ τ) ^ (3 / 4 : ℝ))
          = ((1 / c) * c) *
              (nonNormalEnergy (γ τ) ^ (-3 / 4 : ℝ) * nonNormalEnergy (γ τ) ^ (3 / 4 : ℝ)) := by
            ring
        _ = 1 * 1 := by
            rw [one_div_mul_cancel hc.ne', ← Real.rpow_add hf_pos]
            norm_num
        _ = 1 := one_mul 1
    rw [hcancel] at hmul1
    have hmul2 := mul_le_mul_of_nonneg_right hmul1 (norm_nonneg (riemGradEnergy (γ τ)))
    dsimp only [Ψ']
    linarith [show 1 * ‖riemGradEnergy (γ τ)‖ = ‖riemGradEnergy (γ τ)‖ from one_mul _,
      show (1 / c) * nonNormalEnergy (γ τ) ^ (-3 / 4 : ℝ) * ‖riemGradEnergy (γ τ)‖ *
        ‖riemGradEnergy (γ τ)‖ =
        -(-(1 / c) * nonNormalEnergy (γ τ) ^ (-3 / 4 : ℝ) * ‖riemGradEnergy (γ τ)‖ ^ 2) by ring]
  have hcont_v : ContinuousOn (fun τ ↦ -riemGradEnergy (γ τ)) (Set.uIcc s t) :=
    hcont_riem.neg.continuousOn.comp (hcont_flow.mono hsub_Ici) (Set.mapsTo_univ _ _)
  have hFTC_γ := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ hτ ↦ hasDerivAt_sphereEnergyFlow hA₀ (hsub_Ici hτ)) hcont_v.intervalIntegrable
  have hcont_n : ContinuousOn (fun τ ↦ ‖riemGradEnergy (γ τ)‖) (Set.uIcc s t) :=
    hcont_riem.norm.continuousOn.comp (hcont_flow.mono hsub_Ici) (Set.mapsTo_univ _ _)
  have hFTC_Ψ := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ hτ ↦ (hΨ_deriv τ hτ).neg) hΨ'_cont.neg.intervalIntegrable
  calc ‖γ t - γ s‖
      = ‖∫ τ in s..t, (-riemGradEnergy (γ τ))‖ := by rw [hFTC_γ]
    _ ≤ ∫ τ in s..t, ‖riemGradEnergy (γ τ)‖ :=
        intervalIntegral.norm_integral_le_of_norm_le hst
          (Filter.Eventually.of_forall fun _ _ ↦ by rw [norm_neg]) hcont_n.intervalIntegrable
    _ ≤ ∫ τ in s..t, (-Ψ' τ) :=
        intervalIntegral.integral_mono_on hst hcont_n.intervalIntegrable
          hΨ'_cont.neg.intervalIntegrable fun τ hτ ↦ hgrad_le τ ⟨hτ.1, hτ.2⟩
    _ = -Ψ t - -Ψ s := hFTC_Ψ
    _ = Ψ s - Ψ t := by ring

/-- **Finite-horizon spherical Łojasiewicz displacement bound**: once
$E(\overline{\Phi}(A_0, s)) \le c_d^4 / 1024$, for all $t \ge s \ge 0$,
$\|\overline{\Phi}(A_0, t) - \overline{\Phi}(A_0, s)\|_{\mathrm{F}} \le
\frac{4 \sqrt{2}}{c_d}\big(E(\overline{\Phi}(A_0, s))^{1/4} -
E(\overline{\Phi}(A_0, t))^{1/4}\big)$. -/
theorem norm_sphereEnergyFlow_sub_le {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hE_thr : nonNormalEnergy (sphereEnergyFlow d A₀ s) ≤ sphereLojasiewiczThreshold d) :
    ‖sphereEnergyFlow d A₀ t - sphereEnergyFlow d A₀ s‖ ≤
      (4 / sphereLojasiewiczConst d) * nonNormalEnergy (sphereEnergyFlow d A₀ s) ^ (1 / 4 : ℝ) -
        (4 / sphereLojasiewiczConst d) *
          nonNormalEnergy (sphereEnergyFlow d A₀ t) ^ (1 / 4 : ℝ) := by
  set γ := sphereEnergyFlow d A₀
  set c := sphereLojasiewiczConst d
  have hc : 0 < c := sphereLojasiewiczConst_pos d
  by_cases hex0 : ∃ τ ∈ Set.Icc s t, nonNormalEnergy (γ τ) = 0
  · obtain ⟨τ₀, hτ₀, hE0⟩ := hex0
    let S₀ : Set ℝ := {τ ∈ Set.Icc s t | nonNormalEnergy (γ τ) = 0}
    have hE_cont : ContinuousOn (fun τ ↦ nonNormalEnergy (γ τ)) (Set.Icc s t) :=
      (contDiff_nonNormalEnergy d).continuous.continuousOn.comp
        ((continuousOn_sphereEnergyFlow A₀).mono fun τ hτ ↦ hs.trans hτ.1) (Set.mapsTo_univ _ _)
    have hS₀_closed : IsClosed S₀ :=
      hE_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    let tstar : ℝ := sInf S₀
    have htstar_mem : tstar ∈ S₀ :=
      hS₀_closed.csInf_mem ⟨τ₀, hτ₀, hE0⟩ ⟨s, fun _ h ↦ h.1.1⟩
    have hts_nn : 0 ≤ tstar := hs.trans htstar_mem.1.1
    have htstar_un : γ tstar ∈ unitNormalMatrices d :=
      ⟨sphereEnergyFlow_mem_unitSphereMatrices hA₀ hts_nn,
       (nonNormalEnergy_eq_zero_iff _).mp htstar_mem.2⟩
    have hγt_eq : γ t = γ tstar := by
      have hdiff_nn : 0 ≤ t - tstar := sub_nonneg.mpr htstar_mem.1.2
      calc γ t
          = sphereEnergyFlow d A₀ (tstar + (t - tstar)) := by rw [add_sub_cancel]
        _ = sphereEnergyFlow d (γ tstar) (t - tstar) := sphereEnergyFlow_add hA₀ hts_nn hdiff_nn
        _ = γ tstar := sphereEnergyFlow_eq_self_of_mem_unitNormalMatrices htstar_un hdiff_nn
    have hEt0 : nonNormalEnergy (γ t) = 0 := by rw [hγt_eq, htstar_mem.2]
    rw [hEt0, Real.zero_rpow (by norm_num), mul_zero, sub_zero, hγt_eq]
    rcases eq_or_lt_of_le htstar_mem.1.1 with h_eq | h_lt
    · rw [← h_eq, sub_self, norm_zero]
      exact mul_nonneg (div_nonneg (by norm_num) hc.le)
        (Real.rpow_nonneg (nonNormalEnergy_nonneg _) _)
    · have hbefore : ∀ u ∈ Set.Ioo s tstar,
          ‖γ u - γ s‖ ≤ (4 / c) * nonNormalEnergy (γ s) ^ (1 / 4 : ℝ) := fun u hu ↦ by
        have hpos_u : ∀ τ ∈ Set.Icc s u, 0 < nonNormalEnergy (γ τ) := fun τ hτ ↦
          lt_of_le_of_ne (nonNormalEnergy_nonneg _) fun h0 ↦
            (not_le_of_gt (hτ.2.trans_lt hu.2))
              (csInf_le ⟨s, fun _ h ↦ h.1.1⟩
                ⟨⟨hτ.1, (hτ.2.trans hu.2.le).trans htstar_mem.1.2⟩, h0.symm⟩)
        have h1 := norm_sphereEnergyFlow_sub_le_of_pos hA₀ hs hu.1.le hE_thr hpos_u
        have hnn : 0 ≤ (4 / c) * nonNormalEnergy (γ u) ^ (1 / 4 : ℝ) :=
          mul_nonneg (div_nonneg (by norm_num) hc.le)
            (Real.rpow_nonneg (nonNormalEnergy_nonneg _) _)
        linarith
      have hcont_tstar : Filter.Tendsto (fun u ↦ ‖γ u - γ s‖) (𝓝[<] tstar)
          (𝓝 ‖γ tstar - γ s‖) := by
        have hγ_lim : Filter.Tendsto γ (𝓝[<] tstar) (𝓝 (γ tstar)) :=
          ((continuousOn_sphereEnergyFlow A₀ tstar (hs.trans h_lt.le)).mono_left
            (nhdsWithin_le_of_mem (Filter.mem_of_superset (Ioo_mem_nhdsLT h_lt)
              fun u hu ↦ hs.trans hu.1.le)))
        exact (hγ_lim.sub tendsto_const_nhds).norm
      exact le_of_tendsto hcont_tstar (Filter.mem_of_superset (Ioo_mem_nhdsLT h_lt) hbefore)
  · exact norm_sphereEnergyFlow_sub_le_of_pos hA₀ hs hst hE_thr fun τ hτ ↦
      lt_of_le_of_ne (nonNormalEnergy_nonneg _) fun h0 ↦ hex0 ⟨τ, hτ, h0.symm⟩

private lemma exists_tendsto_sphereEnergyFlow {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) (hnil : ¬IsNilpotent A₀) :
    ∃ A_inf : Matrix (Fin d) (Fin d) ℂ,
      Tendsto (sphereEnergyFlow d A₀) atTop (𝓝 A_inf) := by
  set γ := sphereEnergyFlow d A₀
  let γE : ℝ → EuclideanSpace ℂ (Fin d × Fin d) := fun t ↦ frobEuclideanCLE d (γ t)
  set c := sphereLojasiewiczConst d
  have hc : 0 < c := sphereLojasiewiczConst_pos d
  let Ψ : ℝ → ℝ := fun t ↦ (4 / c) * nonNormalEnergy (γ t) ^ (1 / 4 : ℝ)
  have hE0 := tendsto_nonNormalEnergy_sphereEnergyFlow_zero hA₀ hnil
  have hΨ0 : Tendsto Ψ atTop (𝓝 0) := by
    have hrpow : Tendsto (fun t ↦ nonNormalEnergy (γ t) ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
      have h := hE0.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 4))
      rwa [Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] at h
    simpa only [Ψ, mul_zero] using hrpow.const_mul (4 / c)
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp
    (hE0.eventually (Iio_mem_nhds (sphereLojasiewiczThreshold_pos d)))
  have hca : Cauchy (Filter.map γE atTop) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε ↦ ?_⟩
    obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp (hΨ0.eventually (Iio_mem_nhds (half_pos hε)))
    let T : ℝ := max 0 (max T₀ T₁)
    have hT_nn : 0 ≤ T := le_max_left _ _
    have hT_thr : nonNormalEnergy (γ T) ≤ sphereLojasiewiczThreshold d :=
      (hT₀ T ((le_max_left T₀ T₁).trans (le_max_right _ _))).le
    have hΨT : Ψ T < ε / 2 := hT₁ T ((le_max_right T₀ T₁).trans (le_max_right _ _))
    refine ⟨γE '' Set.Ici T, Filter.image_mem_map (Filter.mem_atTop T), ?_⟩
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
    have hbound : ∀ t : ℝ, T ≤ t → dist (γE t) (γE T) < ε / 2 := fun t ht ↦ by
      have hsub := norm_sphereEnergyFlow_sub_le hA₀ hT_nn ht hT_thr
      have hΨt_nn : 0 ≤ Ψ t :=
        mul_nonneg (div_nonneg (by norm_num) hc.le)
          (Real.rpow_nonneg (nonNormalEnergy_nonneg _) _)
      rw [dist_frobEuclideanCLE, dist_eq_norm]
      linarith
    calc dist (γE t₁) (γE t₂)
        ≤ dist (γE t₁) (γE T) + dist (γE t₂) (γE T) := dist_triangle_right (γE t₁) (γE t₂) (γE T)
      _ < ε / 2 + ε / 2 := add_lt_add (hbound t₁ ht₁) (hbound t₂ ht₂)
      _ = ε := add_halves ε
  obtain ⟨v, hv⟩ := cauchy_map_iff_exists_tendsto.mp hca
  refine ⟨(frobEuclideanCLE d).symm v, ?_⟩
  have hcomp := (((frobEuclideanCLE d).symm.continuous.tendsto v).comp hv)
  exact hcomp.congr fun t ↦ (frobEuclideanCLE d).symm_apply_apply (γ t)

/-- Asymptotic limit $A_\infty = \lim_{t \to \infty} \overline{\Phi}(A_0, t)$ for non-nilpotent
$A_0 \in \mathcal{U}_d$ (extended as $A_0$ otherwise). -/
def sphereEnergyFlowLimit (d : ℕ) (A₀ : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  @dite _ (A₀ ∈ unitSphereMatrices d ∧ ¬IsNilpotent A₀) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (exists_tendsto_sphereEnergyFlow h.1 h.2)) (fun _ ↦ A₀)

/-- For any non-nilpotent $A_0 \in \mathcal{U}_d$, `sphereEnergyFlow d A₀ t` converges to
`sphereEnergyFlowLimit d A₀` as $t \to \infty$. -/
theorem tendsto_sphereEnergyFlowLimit {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) (hnil : ¬IsNilpotent A₀) :
    Tendsto (sphereEnergyFlow d A₀) atTop (𝓝 (sphereEnergyFlowLimit d A₀)) := by
  dsimp only [sphereEnergyFlowLimit]
  rw [dite_eq_left ⟨hA₀, hnil⟩]
  exact Classical.choose_spec (exists_tendsto_sphereEnergyFlow hA₀ hnil)

/-- **Preservation of non-nilpotency at finite times (`prop:non-nilpotency`, `main.tex:516-526`)**:
if $A_0 \in \mathcal{U}_d$ is non-nilpotent, then $\overline{\Phi}(A_0, t)$ is non-nilpotent for
every $t \ge 0$. -/
theorem not_isNilpotent_sphereEnergyFlow {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) (hnil : ¬IsNilpotent A₀) {t : ℝ} (ht : 0 ≤ t) :
    ¬IsNilpotent (sphereEnergyFlow d A₀ t) := by
  rw [← eigNormSqSum_pos_iff_not_isNilpotent] at hnil ⊢
  exact hnil.trans_le (eigNormSqSum_le_sphereEnergyFlow hA₀ ht)

/-- Monotonicity inequality $s(A_0) \le s(A_\infty)$ at the asymptotic limit
`sphereEnergyFlowLimit`. -/
theorem eigNormSqSum_le_sphereEnergyFlowLimit {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) (hnil : ¬IsNilpotent A₀) :
    eigNormSqSum A₀ ≤ eigNormSqSum (sphereEnergyFlowLimit d A₀) := by
  have hs_lim : Tendsto (fun t ↦ eigNormSqSum (sphereEnergyFlow d A₀ t)) atTop
      (𝓝 (eigNormSqSum (sphereEnergyFlowLimit d A₀))) :=
    ((continuous_eigNormSqSum d).tendsto _).comp (tendsto_sphereEnergyFlowLimit hA₀ hnil)
  exact ge_of_tendsto hs_lim
    (Filter.eventually_atTop.mpr ⟨0, fun _ ht ↦ eigNormSqSum_le_sphereEnergyFlow hA₀ ht⟩)

/-- **Preservation of non-nilpotency in the limit (`prop:non-nilpotency`, `main.tex:516-526`)**: if
$A_0 \in \mathcal{U}_d$ is non-nilpotent, then $A_\infty = \lim_{t \to \infty}
\overline{\Phi}(A_0, t)$ is also non-nilpotent. -/
theorem not_isNilpotent_sphereEnergyFlowLimit {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) (hnil : ¬IsNilpotent A₀) :
    ¬IsNilpotent (sphereEnergyFlowLimit d A₀) := by
  rw [← eigNormSqSum_pos_iff_not_isNilpotent] at hnil ⊢
  exact hnil.trans_le (eigNormSqSum_le_sphereEnergyFlowLimit hA₀
    ((eigNormSqSum_pos_iff_not_isNilpotent A₀).mp hnil))

/-- The asymptotic limit `sphereEnergyFlowLimit d A₀` has unit Frobenius norm. -/
theorem sphereEnergyFlowLimit_mem_unitSphereMatrices {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) (hnil : ¬IsNilpotent A₀) :
    sphereEnergyFlowLimit d A₀ ∈ unitSphereMatrices d :=
  (isClosed_unitSphereMatrices d).mem_of_tendsto (tendsto_sphereEnergyFlowLimit hA₀ hnil)
    (Filter.eventually_atTop.mpr ⟨0, fun _ ht ↦ sphereEnergyFlow_mem_unitSphereMatrices hA₀ ht⟩)

/-- The asymptotic limit `sphereEnergyFlowLimit d A₀` is a critical point of $\overline{E}$ on
$\mathcal{U}_d$ (`riemGradEnergy (sphereEnergyFlowLimit d A₀) = 0`). -/
theorem riemGradEnergy_sphereEnergyFlowLimit_eq_zero {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) (hnil : ¬IsNilpotent A₀) :
    riemGradEnergy (sphereEnergyFlowLimit d A₀) = 0 := by
  set A_inf := sphereEnergyFlowLimit d A₀
  have hlim := tendsto_sphereEnergyFlowLimit hA₀ hnil
  have hcont_riem : Continuous (riemGradEnergy (d := d)) := (contDiff_riemGradEnergy d).continuous
  have hcont_flow : ContinuousOn (sphereEnergyFlow d A₀) (Set.Ici 0) :=
    continuousOn_sphereEnergyFlow A₀
  by_contra hgrad_ne
  set ε := ‖riemGradEnergy A_inf‖ / 2
  have hε : 0 < ε := half_pos (norm_pos_iff.mpr hgrad_ne)
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp
    (((hcont_riem.norm.tendsto A_inf).comp hlim).eventually
      (Ioi_mem_nhds (half_lt_self (norm_pos_iff.mpr hgrad_ne))))
  set T := max T₀ 0
  let N : ℝ := (nonNormalEnergy (sphereEnergyFlow d A₀ T) + 1) / ε ^ 2
  have hN_pos : 0 < N := div_pos
    (add_pos_of_nonneg_of_pos (nonNormalEnergy_nonneg _) zero_lt_one) (sq_pos_of_pos hε)
  have hderiv_E : ∀ τ ∈ Set.uIcc T (T + N),
      HasDerivAt (fun s ↦ nonNormalEnergy (sphereEnergyFlow d A₀ s))
        (-‖riemGradEnergy (sphereEnergyFlow d A₀ τ)‖ ^ 2) τ := fun τ hτ ↦ by
    rw [Set.uIcc_of_le (by linarith : T ≤ T + N)] at hτ
    exact hasDerivAt_nonNormalEnergy_sphereEnergyFlow hA₀ ((le_max_right T₀ 0).trans hτ.1)
  have hcont_int : ContinuousOn (fun τ ↦ -‖riemGradEnergy (sphereEnergyFlow d A₀ τ)‖ ^ 2)
      (Set.uIcc T (T + N)) :=
    (hcont_riem.norm.pow 2).neg.continuousOn.comp
      (hcont_flow.mono fun τ hτ ↦ by
        rw [Set.uIcc_of_le (by linarith : T ≤ T + N)] at hτ
        exact (le_max_right T₀ 0).trans hτ.1)
      (Set.mapsTo_univ _ _)
  have hFTC :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_E hcont_int.intervalIntegrable
  have hbound : ∫ τ in T..(T + N), (-‖riemGradEnergy (sphereEnergyFlow d A₀ τ)‖ ^ 2) ≤
      ∫ _τ in T..(T + N), (-ε ^ 2) := by
    refine intervalIntegral.integral_mono_on (by linarith) hcont_int.intervalIntegrable
      intervalIntegrable_const fun τ hτ ↦ ?_
    have hgeε : ε ≤ ‖riemGradEnergy (sphereEnergyFlow d A₀ τ)‖ :=
      (hT₀ τ ((le_max_left _ _).trans hτ.1)).le
    linarith [sq_le_sq' (by linarith) hgeε]
  rw [intervalIntegral.integral_const, smul_eq_mul, show T + N - T = N by ring, hFTC] at hbound
  have hN_mul : N * (-ε ^ 2) = -(nonNormalEnergy (sphereEnergyFlow d A₀ T) + 1) := by
    dsimp [N]
    field_simp [hε.ne']
  linarith [nonNormalEnergy_nonneg (sphereEnergyFlow d A₀ (T + N))]

/-- By `prop:non-nilpotency` and `prop:critical points` (`main.tex:548-550`), the limit
`sphereEnergyFlowLimit d A₀` of any non-nilpotent $A_0 \in \mathcal{U}_d$ lies in
`unitNormalMatrices d`. -/
theorem sphereEnergyFlowLimit_mem_unitNormalMatrices {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) (hnil : ¬IsNilpotent A₀) :
    sphereEnergyFlowLimit d A₀ ∈ unitNormalMatrices d := by
  refine ⟨sphereEnergyFlowLimit_mem_unitSphereMatrices hA₀ hnil, ?_⟩
  by_contra hnot_norm
  exact not_isNilpotent_sphereEnergyFlowLimit hA₀ hnil
    (isNilpotent_of_riemGradEnergy_eq_zero
      (riemGradEnergy_sphereEnergyFlowLimit_eq_zero hA₀ hnil) hnot_norm)

/-- If $A_0 \in \mathcal{U}_d$ is non-nilpotent and real, then `sphereEnergyFlowLimit d A₀` is
real. -/
theorem isRealMatrix_sphereEnergyFlowLimit {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) (hnil : ¬IsNilpotent A₀) (hreal : IsRealMatrix A₀) :
    IsRealMatrix (sphereEnergyFlowLimit d A₀) := by
  intro i j
  have hentry : Continuous fun M : Matrix (Fin d) (Fin d) ℂ ↦ (M i j).im :=
    Complex.continuous_im.comp ((continuous_apply j).comp (continuous_apply i))
  have hlim := (hentry.tendsto _).comp (tendsto_sphereEnergyFlowLimit hA₀ hnil)
  have hzero : Tendsto (fun t ↦ (sphereEnergyFlow d A₀ t i j).im) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr
      ⟨0, fun _ ht ↦ (isRealMatrix_sphereEnergyFlow hA₀ hreal ht i j).symm⟩)
  exact tendsto_nhds_unique hlim hzero

/-- Every unit-norm normal matrix is fixed by `sphereEnergyFlowLimit`. -/
theorem sphereEnergyFlowLimit_eq_self_of_mem_unitNormalMatrices {d : ℕ}
    {A₀ : Matrix (Fin d) (Fin d) ℂ} (hA₀ : A₀ ∈ unitNormalMatrices d) :
    sphereEnergyFlowLimit d A₀ = A₀ := by
  have hnil : ¬IsNilpotent A₀ := by
    rw [← eigNormSqSum_pos_iff_not_isNilpotent, eigNormSqSum_eq_norm_sq_of_isStarNormal hA₀.2,
      hA₀.1]
    norm_num
  exact tendsto_nhds_unique (tendsto_sphereEnergyFlowLimit hA₀.1 hnil)
    (tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr
      ⟨0, fun _ ht ↦ (sphereEnergyFlow_eq_self_of_mem_unitNormalMatrices hA₀ ht).symm⟩))

/-- **Constrained gradient-flow convergence (`thm:constrained gradient flow`,
`main.tex:432-434`)**: for any non-nilpotent $A_0 \in \mathcal{U}_d$, the limit
$A_\infty = \lim_{t \to \infty} \overline{\Phi}(A_0, t)$ exists, is normal, has Frobenius norm $1$,
is non-nilpotent, and is real whenever $A_0$ is real. -/
theorem tendsto_sphereEnergyFlow {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) (hnil : ¬IsNilpotent A₀) :
    ∃ A_inf : Matrix (Fin d) (Fin d) ℂ,
      Tendsto (sphereEnergyFlow d A₀) atTop (𝓝 A_inf) ∧
      IsStarNormal A_inf ∧
      ‖A_inf‖ = 1 ∧
      ¬IsNilpotent A_inf ∧
      (IsRealMatrix A₀ → IsRealMatrix A_inf) := by
  have hun := sphereEnergyFlowLimit_mem_unitNormalMatrices hA₀ hnil
  exact ⟨sphereEnergyFlowLimit d A₀, tendsto_sphereEnergyFlowLimit hA₀ hnil, hun.2, hun.1,
    not_isNilpotent_sphereEnergyFlowLimit hA₀ hnil, isRealMatrix_sphereEnergyFlowLimit hA₀ hnil⟩

/-- **Spherical Łojasiewicz tail distance bound**: for any non-nilpotent $A_0 \in \mathcal{U}_d$
and $t \ge 0$ with $E(\overline{\Phi}(A_0, t)) \le c_d^4 / 1024$,
$\mathrm{dist}(\overline{\Phi}(A_0, t), A_\infty) \le
\frac{4 \sqrt{2}}{c_d}\, E(\overline{\Phi}(A_0, t))^{1/4}$. -/
theorem dist_sphereEnergyFlow_limit_le {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) (hnil : ¬IsNilpotent A₀) {t : ℝ} (ht : 0 ≤ t)
    (hE_thr : nonNormalEnergy (sphereEnergyFlow d A₀ t) ≤ sphereLojasiewiczThreshold d) :
    dist (sphereEnergyFlow d A₀ t) (sphereEnergyFlowLimit d A₀) ≤
      (4 / sphereLojasiewiczConst d) * nonNormalEnergy (sphereEnergyFlow d A₀ t) ^ (1 / 4 : ℝ) := by
  set c := sphereLojasiewiczConst d
  have hc : 0 < c := sphereLojasiewiczConst_pos d
  rw [dist_eq_norm]
  have hlim_norm : Tendsto (fun u ↦ ‖sphereEnergyFlow d A₀ t - sphereEnergyFlow d A₀ u‖)
      atTop (𝓝 ‖sphereEnergyFlow d A₀ t - sphereEnergyFlowLimit d A₀‖) :=
    (tendsto_const_nhds.sub (tendsto_sphereEnergyFlowLimit hA₀ hnil)).norm
  refine le_of_tendsto hlim_norm (Filter.eventually_atTop.mpr ⟨t, fun u hu ↦ ?_⟩)
  have h1 := norm_sphereEnergyFlow_sub_le hA₀ ht hu hE_thr
  have hnn : 0 ≤ (4 / c) * nonNormalEnergy (sphereEnergyFlow d A₀ u) ^ (1 / 4 : ℝ) :=
    mul_nonneg (div_nonneg (by norm_num) hc.le)
      (Real.rpow_nonneg (nonNormalEnergy_nonneg _) _)
  rw [norm_sub_rev]
  linarith

/-- **Absence of spurious local minima on $\mathcal{U}_d$ (`cor:no local mins`,
`main.tex:445-447`)**: every local minimum of `restrictedNonNormalEnergy` on $\mathcal{U}_d$ is a
normal matrix. -/
theorem isStarNormal_of_isLocalMin_restrictedNonNormalEnergy {d : ℕ}
    {A : ↥(unitSphereMatrices d)} (hmin : IsLocalMin restrictedNonNormalEnergy A) :
    IsStarNormal A.1 := by
  set X := A.1
  have hX_norm : ‖X‖ = 1 := A.2
  have hcrit : riemGradEnergy X = 0 := by
    let V : Matrix (Fin d) (Fin d) ℂ := -riemGradEnergy X
    have hXV : ⟪X, V⟫_ℝ = 0 := by
      rw [inner_neg_right, real_inner_comm, inner_riemGradEnergy_self_of_mem_unitSphere A.2,
        neg_zero]
    have hnorm_sq : ∀ t : ℝ, ‖X + t • V‖ ^ 2 = 1 + t ^ 2 * ‖V‖ ^ 2 := fun t ↦ by
      rw [norm_add_sq_real, hX_norm, one_pow, real_inner_comm, Matrix.frobenius_inner_smul_left,
        conj_trivial, real_inner_comm, hXV, mul_zero, mul_zero, add_zero, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]
    let r : ℝ → ℝ := fun t ↦ (Real.sqrt (1 + t ^ 2 * ‖V‖ ^ 2))⁻¹
    have hmem : ∀ t : ℝ, r t • (X + t • V) ∈ unitSphereMatrices d := fun t ↦ by
      have hpos : 0 < 1 + t ^ 2 * ‖V‖ ^ 2 := by positivity
      rw [mem_unitSphereMatrices_iff]
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [one_pow, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hnorm_sq t]
      dsimp only [r]
      rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    have hr_deriv0 : HasDerivAt r 0 0 := by
      have hquad : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2 * ‖V‖ ^ 2) 0 0 := by
        have h1 := ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (‖V‖ ^ 2)
        simpa using h1.const_add 1
      have hsq : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2 * ‖V‖ ^ 2)) 0 0 :=
        (hquad.sqrt (by norm_num)).congr_deriv (by norm_num)
      exact (hsq.inv (by norm_num)).congr_deriv (by norm_num)
    have hcurve_deriv0 : HasDerivAt (fun t : ℝ ↦ r t • (X + t • V)) V 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ X + t • V) V 0 :=
        (((hasDerivAt_id (0 : ℝ)).smul_const V).congr_deriv (one_smul ℝ V)).const_add X
      exact (hr_deriv0.smul hlin).congr_deriv (by simp [r])
    have hE_deriv0 : HasDerivAt (fun t : ℝ ↦ nonNormalEnergy (r t • (X + t • V)))
        (-‖riemGradEnergy X‖ ^ 2) 0 := by
      have hr0 : r 0 • (X + (0 : ℝ) • V) = X := by simp [r]
      have hc := hasDerivAt_nonNormalEnergy_comp hcurve_deriv0
      rw [hr0] at hc
      refine hc.congr_deriv ?_
      have hdecomp : gradEnergy X = riemGradEnergy X + (4 * nonNormalEnergy X) • X := by
        rw [riemGradEnergy_def, inner_gradEnergy_self, sub_add_cancel]
      dsimp only [V]
      rw [inner_neg_right, hdecomp, inner_add_left, real_inner_self_eq_norm_sq,
        Matrix.frobenius_inner_smul_left, conj_trivial, real_inner_comm,
        inner_riemGradEnergy_self_of_mem_unitSphere A.2, mul_zero, add_zero]
    let γ : ℝ → ↥(unitSphereMatrices d) := fun t ↦ ⟨r t • (X + t • V), hmem t⟩
    have hcurve0 : r 0 • (X + (0 : ℝ) • V) = A.1 := by simp [r, X]
    have hγ_tendsto : Tendsto γ (𝓝 0) (𝓝 A) :=
      tendsto_subtype_rng.mpr (hcurve0 ▸ hcurve_deriv0.continuousAt.tendsto)
    have hloc0 : IsLocalMin (fun t ↦ nonNormalEnergy (r t • (X + t • V))) 0 := by
      refine (hγ_tendsto.eventually hmin).mono fun t ht ↦ ?_
      simpa only [restrictedNonNormalEnergy_apply, γ, hcurve0] using ht
    have hzero := hloc0.hasDerivAt_eq_zero hE_deriv0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (neg_eq_zero.mp hzero))
  by_contra hnot_norm
  have hE_pos : 0 < nonNormalEnergy X :=
    lt_of_le_of_ne (nonNormalEnergy_nonneg X) fun h0 ↦
      hnot_norm ((nonNormalEnergy_eq_zero_iff X).mp h0.symm)
  have hnil : IsNilpotent X := isNilpotent_of_riemGradEnergy_eq_zero hcrit hnot_norm
  have hnil2 : IsNilpotent (X * X) := by
    rcases hnil with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [← sq, ← pow_mul, mul_comm 2 k, pow_mul, hk, zero_pow two_ne_zero]
  have htr0 : (X * X).trace = 0 :=
    IsReduced.eq_zero _ (Matrix.isNilpotent_trace_of_isNilpotent hnil2)
  have hXXH_perp : ⟪X, Xᴴ⟫_ℝ = 0 := by
    rw [frobInner_eq_re_trace_conjTranspose_mul, Matrix.conjTranspose_conjTranspose, htr0,
      Complex.zero_re]
  have hXH_norm : ‖Xᴴ‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [← hX_norm, Matrix.frobenius_norm_sq_eq_sum_normSq,
      Matrix.frobenius_norm_sq_eq_sum_normSq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.conjTranspose_apply, Complex.normSq_conj]
  let s : ℝ → ℝ := fun t ↦ (Real.sqrt (1 + t ^ 2))⁻¹
  have hmem_s : ∀ t : ℝ, s t • (X + t • Xᴴ) ∈ unitSphereMatrices d := fun t ↦ by
    have hpos : 0 < 1 + t ^ 2 := by positivity
    have hnorm_Y : ‖X + t • Xᴴ‖ ^ 2 = 1 + t ^ 2 := by
      rw [norm_add_sq_real, hX_norm, one_pow, real_inner_comm, Matrix.frobenius_inner_smul_left,
        conj_trivial, real_inner_comm, hXXH_perp, mul_zero, mul_zero, add_zero, norm_smul,
        hXH_norm, mul_one, Real.norm_eq_abs, sq_abs]
    rw [mem_unitSphereMatrices_iff]
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hnorm_Y]
    dsimp only [s]
    rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  let γ₂ : ℝ → ↥(unitSphereMatrices d) := fun t ↦ ⟨s t • (X + t • Xᴴ), hmem_s t⟩
  have hγ₂_cont : Continuous γ₂ := by
    refine Continuous.subtype_mk ?_ _
    have hs_cont : Continuous s :=
      ((continuous_const.add (continuous_id.pow 2)).sqrt).inv₀ fun t ↦
        (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg t))).ne'
    exact hs_cont.smul (continuous_const.add (continuous_id.smul continuous_const))
  have hγ₂0 : γ₂ 0 = A := Subtype.ext (by simp [γ₂, s, X])
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    ((hγ₂0 ▸ hγ₂_cont.continuousAt.tendsto).eventually hmin)
  let ε : ℝ := min (δ / 2) (1 / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (by norm_num)
  have hε_lt1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hε_dist : dist ε 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hle_ε : nonNormalEnergy X ≤ nonNormalEnergy (s ε • (X + ε • Xᴴ)) := hδ hε_dist
  have hcomm_Y :
      (X + ε • Xᴴ) * (X + ε • Xᴴ)ᴴ - (X + ε • Xᴴ)ᴴ * (X + ε • Xᴴ) =
        (1 - ε ^ 2) • (X * Xᴴ - Xᴴ * X) := by
    have hct : (X + ε • Xᴴ)ᴴ = Xᴴ + ε • X := by
      ext i j; simp [Matrix.conjTranspose_apply, Complex.real_smul]
    rw [hct]
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast
    ring
  have hEY : nonNormalEnergy (s ε • (X + ε • Xᴴ)) =
      ((1 - ε ^ 2) / (1 + ε ^ 2)) ^ 2 * nonNormalEnergy X := by
    have hpos1 : 0 < 1 + ε ^ 2 := by positivity
    rw [nonNormalEnergy_smul_real, nonNormalEnergy_def, hcomm_Y, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, ← nonNormalEnergy_def]
    dsimp only [s]
    have hs4 : (Real.sqrt (1 + ε ^ 2))⁻¹ ^ 4 = 1 / (1 + ε ^ 2) ^ 2 := by
      rw [inv_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hpos1.le, one_div]
    rw [hs4]
    field_simp [hpos1.ne']
  have hfrac_lt : ((1 - ε ^ 2) / (1 + ε ^ 2)) ^ 2 < 1 := by
    have hpos1 : 0 < 1 + ε ^ 2 := by positivity
    have hnn_num : 0 ≤ (1 - ε ^ 2) / (1 + ε ^ 2) :=
      div_nonneg (by nlinarith [hε_pos, hε_lt1]) hpos1.le
    have hlt_num : (1 - ε ^ 2) / (1 + ε ^ 2) < 1 :=
      (div_lt_one hpos1).mpr (by nlinarith [sq_pos_of_pos hε_pos])
    simpa only [one_pow] using (sq_lt_sq₀ hnn_num zero_le_one).mpr hlt_num
  have hlt_E : nonNormalEnergy (s ε • (X + ε • Xᴴ)) < nonNormalEnergy X := by
    rw [hEY]
    simpa using mul_lt_mul_of_pos_right hfrac_lt hE_pos
  exact not_lt_of_ge hle_ε hlt_E

/-- Every local minimum of `restrictedNonNormalEnergy` on $\mathcal{U}_d$ is a global minimum
(`cor:no local mins`, `main.tex:445-447`). -/
theorem isMinOn_of_isLocalMin_restrictedNonNormalEnergy {d : ℕ}
    {A : ↥(unitSphereMatrices d)} (hmin : IsLocalMin restrictedNonNormalEnergy A) :
    IsMinOn restrictedNonNormalEnergy Set.univ A :=
  (isMinOn_restrictedNonNormalEnergy_iff A).mpr
    (isStarNormal_of_isLocalMin_restrictedNonNormalEnergy hmin)

end ConvergenceAndNoLocalMins

/-! ### Spherical Strong Deformation Retracts onto $\mathcal{U}\mathcal{N}_d$ and
$\mathcal{U}\mathcal{N}_d^\mathbb{R}$ -/

section SphericalDeformationRetracts

/-- The open subset $\mathcal{U}_d \cap \mathcal{M}_d$ of unit-norm non-nilpotent complex
matrices. -/
@[expose]
def unitSphereNonNilpotentMatrices (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℂ) :=
  unitSphereMatrices d ∩ nonNilpotentMatrices d

/-- Membership characterization for `unitSphereNonNilpotentMatrices`. -/
@[simp]
theorem mem_unitSphereNonNilpotentMatrices_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} :
    A ∈ unitSphereNonNilpotentMatrices d ↔ ‖A‖ = 1 ∧ ¬IsNilpotent A := Iff.rfl

/-- The open subset $\mathcal{U}_d^\mathbb{R} \cap \mathcal{M}_d^\mathbb{R}$ of real unit-norm
non-nilpotent matrices. -/
@[expose]
def realUnitSphereNonNilpotentMatrices (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  realUnitSphereMatrices d ∩ realNonNilpotentMatrices d

/-- Membership characterization for `realUnitSphereNonNilpotentMatrices`. -/
@[simp]
theorem mem_realUnitSphereNonNilpotentMatrices_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} :
    A ∈ realUnitSphereNonNilpotentMatrices d ↔ ‖A‖ = 1 ∧ ¬IsNilpotent A := Iff.rfl

/-- Every unit-norm normal matrix is unit-norm and non-nilpotent:
$\mathcal{U}\mathcal{N}_d \subseteq \mathcal{U}_d \cap \mathcal{M}_d$. -/
theorem unitNormalMatrices_subset_unitSphereNonNilpotentMatrices {d : ℕ} :
    unitNormalMatrices d ⊆ unitSphereNonNilpotentMatrices d := by
  rintro A ⟨hA_unit, hA_norm⟩
  refine ⟨hA_unit, ?_⟩
  rw [mem_nonNilpotentMatrices_iff, ← eigNormSqSum_pos_iff_not_isNilpotent,
    eigNormSqSum_eq_norm_sq_of_isStarNormal hA_norm, hA_unit]
  norm_num

/-- Every real unit-norm normal matrix is real unit-norm and non-nilpotent:
$\mathcal{U}\mathcal{N}_d^\mathbb{R} \subseteq \mathcal{U}_d^\mathbb{R} \cap
\mathcal{M}_d^\mathbb{R}$. -/
theorem realUnitNormalMatrices_subset_realUnitSphereNonNilpotentMatrices {d : ℕ} :
    realUnitNormalMatrices d ⊆ realUnitSphereNonNilpotentMatrices d := by
  rintro R ⟨hR_unit, hR_norm⟩
  refine ⟨hR_unit, ?_⟩
  rw [mem_realNonNilpotentMatrices_iff, ← isNilpotent_realToComplexMatrix_iff (d := d)]
  have hRC_un : realToComplexMatrix d R ∈ unitNormalMatrices d :=
    ⟨by rw [mem_unitSphereMatrices_iff, (realToComplexMatrix d).norm_map]; exact hR_unit,
     (isStarNormal_realToComplexMatrix_iff R).mpr hR_norm⟩
  exact (unitNormalMatrices_subset_unitSphereNonNilpotentMatrices hRC_un).2

private lemma exists_gronwall_lip_unitSphere (d : ℕ) :
    ∃ K : NNReal, ∀ ⦃A₁ A₂ : Matrix (Fin d) (Fin d) ℂ⦄,
      A₁ ∈ unitSphereMatrices d → A₂ ∈ unitSphereMatrices d → ∀ ⦃t : ℝ⦄, 0 ≤ t →
        dist (sphereEnergyFlow d A₁ t) (sphereEnergyFlow d A₂ t) ≤
          dist A₁ A₂ * Real.exp ((K : ℝ) * t) := by
  let B : Set (Matrix (Fin d) (Fin d) ℂ) := Metric.closedBall 0 1
  have hcd : ContDiffOn ℝ 1 (fun A : Matrix (Fin d) (Fin d) ℂ ↦ -riemGradEnergy A) B :=
    ((contDiff_riemGradEnergy d).neg.of_le (by simp)).contDiffOn
  obtain ⟨K, hK⟩ :=
    hcd.exists_lipschitzOnWith one_ne_zero (convex_closedBall 0 1) (isCompact_closedBall 0 1)
  refine ⟨K, fun A₁ A₂ hA₁ hA₂ t ht ↦ ?_⟩
  have hmem₁ : ∀ τ ∈ Set.Ico 0 t, sphereEnergyFlow d A₁ τ ∈ B := fun τ hτ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, norm_sphereEnergyFlow hA₁ hτ.1]
  have hmem₂ : ∀ τ ∈ Set.Ico 0 t, sphereEnergyFlow d A₂ τ ∈ B := fun τ hτ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, norm_sphereEnergyFlow hA₂ hτ.1]
  have hgron := dist_le_of_trajectories_ODE_of_mem
    (v := fun _ A ↦ -riemGradEnergy A) (s := fun _ ↦ B) (K := K) (a := 0) (b := t)
    (δ := dist A₁ A₂)
    (fun _ _ ↦ hK)
    ((continuousOn_sphereEnergyFlow A₁).mono Set.Icc_subset_Ici_self)
    (fun τ hτ ↦ (hasDerivAt_sphereEnergyFlow hA₁ hτ.1).hasDerivWithinAt)
    hmem₁
    ((continuousOn_sphereEnergyFlow A₂).mono Set.Icc_subset_Ici_self)
    (fun τ hτ ↦ (hasDerivAt_sphereEnergyFlow hA₂ hτ.1).hasDerivWithinAt)
    hmem₂
    (by simp only [sphereEnergyFlow_zero]; exact le_rfl)
    t ⟨ht, le_rfl⟩
  simpa only [sub_zero] using hgron

/-- Joint continuity of `(t, A) ↦ sphereEnergyFlow d A t` on $[0, \infty) \times \mathcal{U}_d$. -/
theorem continuousOn_sphereEnergyFlow_uncurry (d : ℕ) :
    ContinuousOn (fun p : ℝ × Matrix (Fin d) (Fin d) ℂ ↦ sphereEnergyFlow d p.2 p.1)
      (Set.Ici 0 ×ˢ unitSphereMatrices d) := by
  rintro ⟨t₀, A₀⟩ ⟨ht₀, hA₀⟩
  have h0_le_t₀ : (0 : ℝ) ≤ t₀ := ht₀
  obtain ⟨K, hK⟩ := exists_gronwall_lip_unitSphere d
  refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.continuousWithinAt_iff.mp (continuousOn_sphereEnergyFlow A₀ t₀ h0_le_t₀)
      (ε / 2) (half_pos hε)
  let M : ℝ := Real.exp ((K : ℝ) * (t₀ + 1))
  have hM_pos : 0 < M := Real.exp_pos _
  refine ⟨min (min δ₁ 1) ((ε / 2) / M),
    lt_min (lt_min hδ₁_pos zero_lt_one) (div_pos (half_pos hε) hM_pos), ?_⟩
  rintro ⟨t, A⟩ ⟨ht, hA⟩ hdist
  have ht_nn : 0 ≤ t := ht
  have hdt_δ₁ : dist t t₀ < δ₁ :=
    (le_max_left _ _).trans_lt ((hdist.trans_le (min_le_left _ _)).trans_le (min_le_left _ _))
  have hdt_1 : dist t t₀ < 1 :=
    (le_max_left _ _).trans_lt ((hdist.trans_le (min_le_left _ _)).trans_le (min_le_right _ _))
  have hdA_M : dist A A₀ < (ε / 2) / M :=
    (le_max_right _ _).trans_lt (hdist.trans_le (min_le_right _ _))
  have ht_le : t ≤ t₀ + 1 := by
    rw [Real.dist_eq] at hdt_1
    linarith [le_abs_self (t - t₀)]
  have hexp_le : Real.exp ((K : ℝ) * t) ≤ M :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht_le K.2)
  have h1 : dist (sphereEnergyFlow d A t) (sphereEnergyFlow d A₀ t) < ε / 2 := by
    calc dist (sphereEnergyFlow d A t) (sphereEnergyFlow d A₀ t)
        ≤ dist A A₀ * Real.exp ((K : ℝ) * t) := hK hA hA₀ ht_nn
      _ ≤ dist A A₀ * M := mul_le_mul_of_nonneg_left hexp_le dist_nonneg
      _ < ((ε / 2) / M) * M := mul_lt_mul_of_pos_right hdA_M hM_pos
      _ = ε / 2 := div_mul_cancel₀ _ hM_pos.ne'
  have h2 : dist (sphereEnergyFlow d A₀ t) (sphereEnergyFlow d A₀ t₀) < ε / 2 := hδ₁ ht hdt_δ₁
  calc dist (sphereEnergyFlow d A t) (sphereEnergyFlow d A₀ t₀)
      ≤ dist (sphereEnergyFlow d A t) (sphereEnergyFlow d A₀ t) +
          dist (sphereEnergyFlow d A₀ t) (sphereEnergyFlow d A₀ t₀) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

private lemma continuousOn_sphereEnergyFlow_left (d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun A : Matrix (Fin d) (Fin d) ℂ ↦ sphereEnergyFlow d A t)
      (unitSphereMatrices d) :=
  (continuousOn_sphereEnergyFlow_uncurry d).comp (continuousOn_const.prodMk continuousOn_id)
    fun _ hA ↦ ⟨ht, hA⟩

/-- Compactified unit-sphere negative gradient flow on $[0, 1] \times M_d(\mathbb{C})$, sending
$(s, A) \mapsto \overline{\Phi}(A, s / (1 - s))$ for $s < 1$ and $(1, A) \mapsto
\text{sphereEnergyFlowLimit } d\, A$. -/
def compactifiedSphereEnergyFlow (d : ℕ) (p : unitInterval × Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  @ite _ ((p.1 : ℝ) < 1) (Classical.propDecidable _)
    (sphereEnergyFlow d p.2 ((p.1 : ℝ) / (1 - (p.1 : ℝ))))
    (sphereEnergyFlowLimit d p.2)

/-- Definitional expansion of `compactifiedSphereEnergyFlow`. -/
theorem compactifiedSphereEnergyFlow_def (d : ℕ) (p : unitInterval × Matrix (Fin d) (Fin d) ℂ) :
    compactifiedSphereEnergyFlow d p =
      @ite _ ((p.1 : ℝ) < 1) (Classical.propDecidable _)
        (sphereEnergyFlow d p.2 ((p.1 : ℝ) / (1 - (p.1 : ℝ))))
        (sphereEnergyFlowLimit d p.2) := by rfl

private lemma compactifiedSphereEnergyFlow_of_lt_one {d : ℕ} {s : unitInterval}
    (hs : (s : ℝ) < 1) (A : Matrix (Fin d) (Fin d) ℂ) :
    compactifiedSphereEnergyFlow d (s, A) = sphereEnergyFlow d A ((s : ℝ) / (1 - (s : ℝ))) := by
  simp [compactifiedSphereEnergyFlow, hs]

@[simp]
private lemma compactifiedSphereEnergyFlow_zero (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) :
    compactifiedSphereEnergyFlow d (0, A) = A := by
  simp [compactifiedSphereEnergyFlow]

@[simp]
private lemma compactifiedSphereEnergyFlow_one (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) :
    compactifiedSphereEnergyFlow d (1, A) = sphereEnergyFlowLimit d A := by
  simp [compactifiedSphereEnergyFlow]

private lemma compactifiedSphereEnergyFlow_mem_unitSphereNonNilpotent {d : ℕ} (s : unitInterval)
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A ∈ unitSphereNonNilpotentMatrices d) :
    compactifiedSphereEnergyFlow d (s, A) ∈ unitSphereNonNilpotentMatrices d := by
  rw [compactifiedSphereEnergyFlow_def]
  split_ifs with hs
  · have ht : 0 ≤ (s : ℝ) / (1 - (s : ℝ)) := div_nonneg s.2.1 (sub_pos.mpr hs).le
    exact ⟨sphereEnergyFlow_mem_unitSphereMatrices hA.1 ht,
      not_isNilpotent_sphereEnergyFlow hA.1 hA.2 ht⟩
  · exact ⟨(sphereEnergyFlowLimit_mem_unitNormalMatrices hA.1 hA.2).1,
      not_isNilpotent_sphereEnergyFlowLimit hA.1 hA.2⟩

private lemma compactifiedSphereEnergyFlow_eq_self_of_mem_unitNormalMatrices {d : ℕ}
    (s : unitInterval) {A : Matrix (Fin d) (Fin d) ℂ} (hA : A ∈ unitNormalMatrices d) :
    compactifiedSphereEnergyFlow d (s, A) = A := by
  rw [compactifiedSphereEnergyFlow_def]
  split_ifs with hs
  · exact sphereEnergyFlow_eq_self_of_mem_unitNormalMatrices hA
      (div_nonneg s.2.1 (sub_pos.mpr hs).le)
  · exact sphereEnergyFlowLimit_eq_self_of_mem_unitNormalMatrices hA

/-- **Joint continuity of `compactifiedSphereEnergyFlow`** on
$[0, 1] \times (\mathcal{U}_d \cap \mathcal{M}_d)$. -/
theorem continuousOn_compactifiedSphereEnergyFlow (d : ℕ) :
    ContinuousOn (compactifiedSphereEnergyFlow d)
      ((Set.univ : Set unitInterval) ×ˢ unitSphereNonNilpotentMatrices d) := by
  rintro ⟨s₀, A₀⟩ ⟨-, hA₀_mem⟩
  obtain ⟨hA₀_unit, hA₀_nil⟩ := hA₀_mem
  rcases lt_or_eq_of_le s₀.2.2 with hs₀ | hs₀
  · let V : Set (unitInterval × Matrix (Fin d) (Fin d) ℂ) := {p | (p.1 : ℝ) < 1}
    have hV_open : IsOpen V :=
      isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const
    let g : unitInterval × Matrix (Fin d) (Fin d) ℂ → ℝ × Matrix (Fin d) (Fin d) ℂ :=
      fun p ↦ ((p.1 : ℝ) / (1 - (p.1 : ℝ)), p.2)
    let W : Set (unitInterval × Matrix (Fin d) (Fin d) ℂ) :=
      ((Set.univ : Set unitInterval) ×ˢ unitSphereNonNilpotentMatrices d) ∩ V
    have hg_cont : ContinuousOn g W :=
      ((continuous_subtype_val.comp continuous_fst).continuousOn.div
        (continuousOn_const.sub (continuous_subtype_val.comp continuous_fst).continuousOn)
        fun p (hp : p ∈ W) ↦ sub_ne_zero.mpr (ne_of_gt hp.2)).prodMk continuousOn_snd
    have hg_maps : Set.MapsTo g W (Set.Ici 0 ×ˢ unitSphereMatrices d) := fun p hp ↦
      ⟨div_nonneg p.1.2.1 (sub_pos.mpr hp.2).le, hp.1.2.1⟩
    have hcont_W : ContinuousOn (compactifiedSphereEnergyFlow d) W :=
      ((continuousOn_sphereEnergyFlow_uncurry d).comp hg_cont hg_maps).congr fun p hp ↦
        compactifiedSphereEnergyFlow_of_lt_one hp.2 p.2
    exact (hcont_W ⟨s₀, A₀⟩ ⟨⟨trivial, hA₀_unit, hA₀_nil⟩, hs₀⟩).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin _ (hV_open.mem_nhds hs₀))
  · have hs₀_eq : s₀ = 1 := Subtype.ext hs₀
    subst hs₀_eq
    refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_
    set C : ℝ := 4 / sphereLojasiewiczConst d
    have hC_pos : 0 < C := div_pos (by norm_num) (sphereLojasiewiczConst_pos d)
    let φ : Matrix (Fin d) (Fin d) ℂ → ℝ := fun M ↦ C * nonNormalEnergy M ^ (1 / 4 : ℝ)
    have hφ_cont : Continuous φ :=
      continuous_const.mul ((contDiff_nonNormalEnergy d).continuous.rpow_const fun _ ↦
        Or.inr (by norm_num))
    have hE0 := tendsto_nonNormalEnergy_sphereEnergyFlow_zero hA₀_unit hA₀_nil
    have hφ0 : Tendsto (fun t ↦ φ (sphereEnergyFlow d A₀ t)) atTop (𝓝 0) := by
      have hrpow : Tendsto (fun t ↦ nonNormalEnergy (sphereEnergyFlow d A₀ t) ^ (1 / 4 : ℝ))
          atTop (𝓝 0) := by
        have h := hE0.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 4))
        rwa [Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] at h
      simpa only [φ, mul_zero] using hrpow.const_mul C
    have hlim_dist : ∀ᶠ t in atTop,
        dist (sphereEnergyFlow d A₀ t) (sphereEnergyFlowLimit d A₀) < ε / 4 :=
      Metric.tendsto_nhds.mp (tendsto_sphereEnergyFlowLimit hA₀_unit hA₀_nil) (ε / 4)
        (by positivity)
    have hlim_thr : ∀ᶠ t in atTop,
        nonNormalEnergy (sphereEnergyFlow d A₀ t) < sphereLojasiewiczThreshold d :=
      hE0.eventually (Iio_mem_nhds (sphereLojasiewiczThreshold_pos d))
    have hlim_φ : ∀ᶠ t in atTop, φ (sphereEnergyFlow d A₀ t) < ε / 4 :=
      hφ0.eventually (Iio_mem_nhds (by positivity))
    obtain ⟨T, ⟨⟨hT, hdist_T⟩, hthr_T⟩, hφ_T⟩ :=
      ((Filter.eventually_ge_atTop (0 : ℝ)).and hlim_dist |>.and hlim_thr |>.and hlim_φ).exists
    have hflowT_cont : ContinuousWithinAt
        (fun A : Matrix (Fin d) (Fin d) ℂ ↦ sphereEnergyFlow d A T) (unitSphereMatrices d) A₀ :=
      continuousOn_sphereEnergyFlow_left d hT A₀ hA₀_unit
    have hnhds1 : ∀ᶠ A in 𝓝[unitSphereMatrices d] A₀,
        dist (sphereEnergyFlow d A T) (sphereEnergyFlow d A₀ T) < ε / 4 :=
      Metric.tendsto_nhds.mp hflowT_cont (ε / 4) (by positivity)
    have hnhds2 : ∀ᶠ A in 𝓝[unitSphereMatrices d] A₀,
        nonNormalEnergy (sphereEnergyFlow d A T) < sphereLojasiewiczThreshold d :=
      (((contDiff_nonNormalEnergy d).continuous.tendsto _).comp hflowT_cont).eventually
        (Iio_mem_nhds hthr_T)
    have hnhds3 : ∀ᶠ A in 𝓝[unitSphereMatrices d] A₀, φ (sphereEnergyFlow d A T) < ε / 4 :=
      ((hφ_cont.tendsto _).comp hflowT_cont).eventually (Iio_mem_nhds hφ_T)
    obtain ⟨δA, hδA_pos, hδA⟩ :=
      Metric.mem_nhdsWithin_iff.mp (hnhds1.and (hnhds2.and hnhds3))
    have hT1_pos : 0 < T + 1 := by linarith
    refine ⟨min (1 / (T + 1)) δA, lt_min (one_div_pos.mpr hT1_pos) hδA_pos, ?_⟩
    rintro ⟨s, A⟩ ⟨-, hA_unit, hA_nil⟩ hdist_p
    rw [compactifiedSphereEnergyFlow_one]
    have hds : dist s (1 : unitInterval) < 1 / (T + 1) :=
      (le_max_left _ _).trans_lt (hdist_p.trans_le (min_le_left _ _))
    have hdA : dist A A₀ < δA :=
      (le_max_right _ _).trans_lt (hdist_p.trans_le (min_le_right _ _))
    obtain ⟨hAT_A₀T, hthr_AT, hφ_AT⟩ := hδA ⟨Metric.mem_ball.mpr hdA, hA_unit⟩
    have htail_T : dist (sphereEnergyFlowLimit d A) (sphereEnergyFlow d A T) < ε / 4 := by
      rw [dist_comm]
      exact (dist_sphereEnergyFlow_limit_le hA_unit hA_nil hT hthr_AT.le).trans_lt hφ_AT
    rw [compactifiedSphereEnergyFlow_def]
    split_ifs with hs_lt
    · set t : ℝ := (s : ℝ) / (1 - (s : ℝ))
      have h1s_pos : 0 < 1 - (s : ℝ) := sub_pos.mpr hs_lt
      have h1s_lt : 1 - (s : ℝ) < 1 / (T + 1) := by
        have hd_real : |(s : ℝ) - 1| < 1 / (T + 1) := by
          rw [Subtype.dist_eq, Real.dist_eq] at hds
          exact hds
        rwa [abs_sub_comm, abs_of_pos h1s_pos] at hd_real
      have hT_le_t : T ≤ t := by
        refine (le_div_iff₀ h1s_pos).mpr ?_
        have hmul : (1 - (s : ℝ)) * (T + 1) < 1 := by
          calc (1 - (s : ℝ)) * (T + 1)
              < (1 / (T + 1)) * (T + 1) := mul_lt_mul_of_pos_right h1s_lt hT1_pos
            _ = 1 := one_div_mul_cancel hT1_pos.ne'
        linarith
      have ht_nn : 0 ≤ t := hT.trans hT_le_t
      have hE_le := nonNormalEnergy_sphereEnergyFlow_le hA_unit hT hT_le_t
      have htail_t : dist (sphereEnergyFlow d A t) (sphereEnergyFlowLimit d A) < ε / 4 := by
        have hrpow_le : nonNormalEnergy (sphereEnergyFlow d A t) ^ (1 / 4 : ℝ) ≤
            nonNormalEnergy (sphereEnergyFlow d A T) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (nonNormalEnergy_nonneg _) hE_le (by norm_num)
        exact (dist_sphereEnergyFlow_limit_le hA_unit hA_nil ht_nn
          (hE_le.trans hthr_AT.le)).trans_lt
          ((mul_le_mul_of_nonneg_left hrpow_le hC_pos.le).trans_lt hφ_AT)
      have htri1 := dist_triangle (sphereEnergyFlow d A t) (sphereEnergyFlowLimit d A)
        (sphereEnergyFlowLimit d A₀)
      have htri2 := dist_triangle (sphereEnergyFlowLimit d A) (sphereEnergyFlow d A T)
        (sphereEnergyFlowLimit d A₀)
      have htri3 := dist_triangle (sphereEnergyFlow d A T) (sphereEnergyFlow d A₀ T)
        (sphereEnergyFlowLimit d A₀)
      linarith
    · have htri1 := dist_triangle (sphereEnergyFlowLimit d A) (sphereEnergyFlow d A T)
        (sphereEnergyFlowLimit d A₀)
      have htri2 := dist_triangle (sphereEnergyFlow d A T) (sphereEnergyFlow d A₀ T)
        (sphereEnergyFlowLimit d A₀)
      linarith

/-- Continuity of `sphereEnergyFlowLimit` on $\mathcal{U}_d \cap \mathcal{M}_d$. -/
theorem continuousOn_sphereEnergyFlowLimit (d : ℕ) :
    ContinuousOn (sphereEnergyFlowLimit d) (unitSphereNonNilpotentMatrices d) := by
  have heq : sphereEnergyFlowLimit d = fun A ↦ compactifiedSphereEnergyFlow d (1, A) :=
    funext fun A ↦ (compactifiedSphereEnergyFlow_one d A).symm
  rw [heq]
  exact (continuousOn_compactifiedSphereEnergyFlow d).comp
    (continuousOn_const.prodMk continuousOn_id) fun _ hA ↦ ⟨trivial, hA⟩

/-- **Strong deformation retraction of $\mathcal{U}_d \cap \mathcal{M}_d$ onto
$\mathcal{U}\mathcal{N}_d$** induced by `compactifiedSphereEnergyFlow` (§4.3 `main.tex:888-890`).
-/
theorem unitNormalMatrices_strongDeformationRetract_unitSphereNonNilpotent (d : ℕ) :
    ∃ r : C(↥(unitSphereNonNilpotentMatrices d), ↥(unitNormalMatrices d)),
      (∀ x, r (ContinuousMap.inclusion
        unitNormalMatrices_subset_unitSphereNonNilpotentMatrices x) = x) ∧
      Nonempty (((ContinuousMap.inclusion
        unitNormalMatrices_subset_unitSphereNonNilpotentMatrices).comp
          r).HomotopyRel (.id _) {x | x.1 ∈ unitNormalMatrices d}) := by
  let r : C(↥(unitSphereNonNilpotentMatrices d), ↥(unitNormalMatrices d)) :=
    ⟨fun x ↦ ⟨sphereEnergyFlowLimit d x.1,
      sphereEnergyFlowLimit_mem_unitNormalMatrices x.2.1 x.2.2⟩,
     ((continuousOn_sphereEnergyFlowLimit d).comp_continuous continuous_subtype_val
       fun x ↦ x.2).subtype_mk _⟩
  refine ⟨r, fun x ↦ Subtype.ext (sphereEnergyFlowLimit_eq_self_of_mem_unitNormalMatrices x.2),
    ⟨?_⟩⟩
  refine ContinuousMap.HomotopyWith.symm
    { toFun := fun p ↦ ⟨compactifiedSphereEnergyFlow d (p.1, p.2.1),
        compactifiedSphereEnergyFlow_mem_unitSphereNonNilpotent p.1 p.2.2⟩
      continuous_toFun :=
        ((continuousOn_compactifiedSphereEnergyFlow d).comp_continuous
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
          fun p ↦ ⟨trivial, p.2.2⟩).subtype_mk _
      map_zero_left := fun x ↦ Subtype.ext (compactifiedSphereEnergyFlow_zero d x.1)
      map_one_left := fun x ↦ Subtype.ext (compactifiedSphereEnergyFlow_one d x.1)
      prop' := fun s _ hx ↦
        Subtype.ext ((compactifiedSphereEnergyFlow_eq_self_of_mem_unitNormalMatrices s hx).trans
          (sphereEnergyFlowLimit_eq_self_of_mem_unitNormalMatrices hx).symm) }

/-- **Homotopy equivalence $\mathcal{U}\mathcal{N}_d \simeq_{\mathrm{h}} (\mathcal{U}_d \cap
\mathcal{M}_d)$** induced by
`unitNormalMatrices_strongDeformationRetract_unitSphereNonNilpotent`. -/
def unitNormalHomotopyEquivUnitSphereNonNilpotent (d : ℕ) :
    ↥(unitNormalMatrices d) ≃ₕ ↥(unitSphereMatrices d ∩ nonNilpotentMatrices d) :=
  let h := unitNormalMatrices_strongDeformationRetract_unitSphereNonNilpotent d
  ContinuousMap.HomotopyEquiv.ofRetraction
    unitNormalMatrices_subset_unitSphereNonNilpotentMatrices
    (Classical.choose h)
    (Classical.choose_spec h).1
    (Classical.choice (Classical.choose_spec h).2).toHomotopy

private def sphereComplexToRealCLM (d : ℕ) :
    Matrix (Fin d) (Fin d) ℂ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M.map Complex.re
      map_add' := fun _ _ ↦ by ext i j; simp
      map_smul' := fun _ _ ↦ by ext i j; simp [Complex.real_smul] }

private lemma realToComplex_sphereComplexToRealCLM {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : IsRealMatrix M) :
    realToComplexMatrix d (sphereComplexToRealCLM d M) = M := by
  ext i j
  apply Complex.ext
  · simp [sphereComplexToRealCLM]
  · simpa [sphereComplexToRealCLM] using (hM i j).symm

private lemma realToComplex_mem_unitSphereNonNilpotent {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R ∈ realUnitSphereNonNilpotentMatrices d) :
    realToComplexMatrix d R ∈ unitSphereNonNilpotentMatrices d :=
  ⟨by rw [mem_unitSphereMatrices_iff, (realToComplexMatrix d).norm_map]; exact hR.1,
   fun hnil ↦ hR.2 ((isNilpotent_realToComplexMatrix_iff R).mp hnil)⟩

private def realCompactifiedSphereFlow (d : ℕ) (p : unitInterval × Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  sphereComplexToRealCLM d (compactifiedSphereEnergyFlow d (p.1, realToComplexMatrix d p.2))

private lemma realToComplex_realCompactifiedSphereFlow {d : ℕ} (s : unitInterval)
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R ∈ realUnitSphereNonNilpotentMatrices d) :
    realToComplexMatrix d (realCompactifiedSphereFlow d (s, R)) =
      compactifiedSphereEnergyFlow d (s, realToComplexMatrix d R) := by
  have hRC := realToComplex_mem_unitSphereNonNilpotent hR
  refine realToComplex_sphereComplexToRealCLM ?_
  rw [compactifiedSphereEnergyFlow_def]
  split_ifs with hs
  · exact isRealMatrix_sphereEnergyFlow hRC.1 (isRealMatrix_realToComplexMatrix R)
      (div_nonneg s.2.1 (sub_pos.mpr hs).le)
  · exact isRealMatrix_sphereEnergyFlowLimit hRC.1 hRC.2 (isRealMatrix_realToComplexMatrix R)

/-- **Strong deformation retraction of $\mathcal{U}_d^\mathbb{R} \cap \mathcal{M}_d^\mathbb{R}$
onto $\mathcal{U}\mathcal{N}_d^\mathbb{R}$** (§4.3 `main.tex:888-890`). -/
theorem realUnitNormalMatrices_strongDeformationRetract_realUnitSphereNonNilpotent (d : ℕ) :
    ∃ r : C(↥(realUnitSphereNonNilpotentMatrices d), ↥(realUnitNormalMatrices d)),
      (∀ x, r (ContinuousMap.inclusion
        realUnitNormalMatrices_subset_realUnitSphereNonNilpotentMatrices x) = x) ∧
      Nonempty (((ContinuousMap.inclusion
        realUnitNormalMatrices_subset_realUnitSphereNonNilpotentMatrices).comp
          r).HomotopyRel (.id _) {x | x.1 ∈ realUnitNormalMatrices d}) := by
  have hH_cont : ContinuousOn (realCompactifiedSphereFlow d)
      ((Set.univ : Set unitInterval) ×ˢ realUnitSphereNonNilpotentMatrices d) :=
    (sphereComplexToRealCLM d).continuous.comp_continuousOn
      ((continuousOn_compactifiedSphereEnergyFlow d).comp
        (continuousOn_fst.prodMk ((realToComplexMatrix d).continuous.continuousOn.comp
          continuousOn_snd (Set.mapsTo_univ _ _)))
        fun p hp ↦ ⟨trivial, realToComplex_mem_unitSphereNonNilpotent hp.2⟩)
  have hH_mem : ∀ (s : unitInterval) {R : Matrix (Fin d) (Fin d) ℝ},
      R ∈ realUnitSphereNonNilpotentMatrices d →
        realCompactifiedSphereFlow d (s, R) ∈ realUnitSphereNonNilpotentMatrices d := by
    intro s R hR
    have hRC := compactifiedSphereEnergyFlow_mem_unitSphereNonNilpotent s
      (realToComplex_mem_unitSphereNonNilpotent hR)
    rw [← realToComplex_realCompactifiedSphereFlow s hR] at hRC
    refine ⟨?_, fun hnil ↦ hRC.2 ((isNilpotent_realToComplexMatrix_iff _).mpr hnil)⟩
    rw [mem_realUnitSphereMatrices_iff, ← (realToComplexMatrix d).norm_map]
    exact hRC.1
  have h1_mem : ∀ {R : Matrix (Fin d) (Fin d) ℝ},
      R ∈ realUnitSphereNonNilpotentMatrices d →
        realCompactifiedSphereFlow d (1, R) ∈ realUnitNormalMatrices d := by
    intro R hR
    have hRC := realToComplex_mem_unitSphereNonNilpotent hR
    have hun := sphereEnergyFlowLimit_mem_unitNormalMatrices hRC.1 hRC.2
    rw [← compactifiedSphereEnergyFlow_one d, ← realToComplex_realCompactifiedSphereFlow 1 hR]
      at hun
    refine ⟨?_, (isStarNormal_realToComplexMatrix_iff _).mp hun.2⟩
    rw [mem_realUnitSphereMatrices_iff, ← (realToComplexMatrix d).norm_map]
    exact hun.1
  have h_fix : ∀ (s : unitInterval) {R : Matrix (Fin d) (Fin d) ℝ},
      R ∈ realUnitNormalMatrices d → realCompactifiedSphereFlow d (s, R) = R := by
    intro s R hR
    apply (realToComplexMatrix d).injective
    rw [realToComplex_realCompactifiedSphereFlow s
      (realUnitNormalMatrices_subset_realUnitSphereNonNilpotentMatrices hR)]
    exact compactifiedSphereEnergyFlow_eq_self_of_mem_unitNormalMatrices s
      ⟨by rw [mem_unitSphereMatrices_iff, (realToComplexMatrix d).norm_map]; exact hR.1,
       (isStarNormal_realToComplexMatrix_iff R).mpr hR.2⟩
  let r : C(↥(realUnitSphereNonNilpotentMatrices d), ↥(realUnitNormalMatrices d)) :=
    ⟨fun x ↦ ⟨realCompactifiedSphereFlow d (1, x.1), h1_mem x.2⟩,
     (hH_cont.comp_continuous (continuous_const.prodMk continuous_subtype_val)
       fun x ↦ ⟨trivial, x.2⟩).subtype_mk _⟩
  refine ⟨r, fun x ↦ Subtype.ext (h_fix 1 x.2), ⟨?_⟩⟩
  refine ContinuousMap.HomotopyWith.symm
    { toFun := fun p ↦ ⟨realCompactifiedSphereFlow d (p.1, p.2.1), hH_mem p.1 p.2.2⟩
      continuous_toFun :=
        (hH_cont.comp_continuous
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
          fun p ↦ ⟨trivial, p.2.2⟩).subtype_mk _
      map_zero_left := fun x ↦ Subtype.ext ((realToComplexMatrix d).injective
        ((realToComplex_realCompactifiedSphereFlow 0 x.2).trans
          (compactifiedSphereEnergyFlow_zero d _)))
      map_one_left := fun _ ↦ rfl
      prop' := fun s _ hx ↦ Subtype.ext ((h_fix s hx).trans (h_fix 1 hx).symm) }

/-- **Homotopy equivalence $\mathcal{U}\mathcal{N}_d^\mathbb{R} \simeq_{\mathrm{h}}
(\mathcal{U}_d^\mathbb{R} \cap \mathcal{M}_d^\mathbb{R})$** induced by
`realUnitNormalMatrices_strongDeformationRetract_realUnitSphereNonNilpotent`. -/
def realUnitNormalHomotopyEquivRealUnitSphereNonNilpotent (d : ℕ) :
    ↥(realUnitNormalMatrices d) ≃ₕ ↥(realUnitSphereMatrices d ∩ realNonNilpotentMatrices d) :=
  let h := realUnitNormalMatrices_strongDeformationRetract_realUnitSphereNonNilpotent d
  ContinuousMap.HomotopyEquiv.ofRetraction
    realUnitNormalMatrices_subset_realUnitSphereNonNilpotentMatrices
    (Classical.choose h)
    (Classical.choose_spec h).1
    (Classical.choice (Classical.choose_spec h).2).toHomotopy

end SphericalDeformationRetracts

end Papers.arxiv_2405_06190

end
