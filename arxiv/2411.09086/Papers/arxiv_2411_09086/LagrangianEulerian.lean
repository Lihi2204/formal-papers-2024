module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manas Bhatnagar, Robin Young, "A Convergent
   Front Tracking Scheme", arXiv:2411.09086, https://arxiv.org/abs/2411.09086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Antilipschitz
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2411_09086.BVPartition
public import Papers.arxiv_2411_09086.Continuation
public import Papers.arxiv_2411_09086.EulerLagrangian
public import Papers.arxiv_2411_09086.WaveBookkeeping
public import Papers.arxiv_2411_09086.WeakStar

import all Papers.arxiv_2411_09086.ConservationLaw
import all Papers.arxiv_2411_09086.EulerLagrangian
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Equivalence of Material and Spatial Frames for Compressible Gas Dynamics

Eulerian (spatial) conservation-law formulation, `BV` Wagner coordinate transformation and
inversion, characteristic and Rankine–Hugoniot wavespeed equivalence, extended $4 \times 4$
jump-residual equivalence, and full Lagrangian–Eulerian mFT wave-sequence, $BV$/$L^1_{\mathrm{loc}}$
limit, and $BV$-weak* solution equivalence from Subsection 8.2 of Manas Bhatnagar and Robin Young,
*Weak\* solutions III: A convergent front tracking scheme* (`arXiv:2411.09086`), formalized on
`EuclideanSpace ℝ (Fin 3)` and `EuclideanSpace ℝ (Fin 4)` under standard Lean axioms.

## Main declarations

* `ThermodynamicEnthalpy.density`, `ThermodynamicEnthalpy.deriv_density_eq`.
* `eulerConservedE`, `eulerFluxE`, `eulerEigenvalE`, `eulerJacobianConservedE`,
  `eulerJacobianFluxE`, `eulerSpatialLaw`.
* `eigenval_eulerSpatialLaw_eq`, `eigenvec_eulerSpatialLaw_eq`, `eulerSpeedOfLagrangian`,
  `hasRankineHugoniot_eulerSpatialLaw_iff`.
* `spatialToMaterial`, `materialToSpatial`, `wagnerCoord_biLipschitz`,
  `wagnerCoord_biLipschitz_of_boundedVariationOn`, `hasDerivAt_spatialToMaterial_of_continuousAt`,
  `materialToSpatial_spatialToMaterial`, `spatialToMaterial_materialToSpatial`,
  `trajectory_eulerSpeed_eq`.
* `extConservedL`, `extFluxL`, `extConservedE`, `extFluxE`, `extJumpResidualL`, `extJumpResidualE`,
  `extJumpResidual_matrix_eq`, `eulerResidualTransfer`, `det_eulerResidualTransfer`,
  `eulerJumpResidual_transfer_eq`, `eulerJumpResidual_equiv_on_compact`.
* `eulerianWaveSeq`, `eulerianWaveSeq_monotone_pos_iff`, `waveSeqRealization_eulerianWaveSeq_comp`,
  `eVariationOn_waveSeqRealization_eulerianWaveSeq`, `eulerianWaveSeq_residual_equiv_on_compact`,
  `wagnerSpatialCoord`, `wagnerMaterialCoord`, `eulerianStateOfLagrangian`,
  `wagner_bv_and_limit_equiv`, `eulerian_mft_limit_isBVWeakStarSolution`.

## Source correspondence

* Spatial Euler equations, density-sound-speed identities, and eigensystem (`\eqref{euy}`,
  `\eqref{gde}`, `\eqref{sound}`, `\eqref{gdevE}`, `\eqref{simpcomp}`):
  `ThermodynamicEnthalpy.density`, `ThermodynamicEnthalpy.deriv_density_eq`, `eulerConservedE`,
  `eulerFluxE`, `eulerSpatialLaw`, `eigenval_eulerSpatialLaw_eq`, `eigenvec_eulerSpatialLaw_eq`.
* Wagner coordinate maps, `BV` bi-Lipschitz inversion, and wavespeed equivalence (`\eqref{ytox}`,
  `\eqref{xtoy}`, `\eqref{bmv}`, `\eqref{LEs}`): `eulerSpeedOfLagrangian`,
  `hasRankineHugoniot_eulerSpatialLaw_iff`, `spatialToMaterial`, `materialToSpatial`,
  `wagnerCoord_biLipschitz`, `wagnerCoord_biLipschitz_of_boundedVariationOn`,
  `materialToSpatial_spatialToMaterial`, `spatialToMaterial_materialToSpatial`,
  `trajectory_eulerSpeed_eq`.
* Extended $4 \times 4$ system, wave-sequence residual equivalence, and full Lagrangian–Eulerian
  mFT limit and weak* solution equivalence (`\label{lem:mFTequiv}`, `\eqref{qfLE}`,
  `\eqref{vres}`): `extConservedL`, `extFluxL`, `extConservedE`, `extFluxE`, `extJumpResidualL`,
  `extJumpResidualE`, `extJumpResidual_matrix_eq`, `eulerResidualTransfer`,
  `eulerJumpResidual_transfer_eq`, `eulerJumpResidual_equiv_on_compact`, `eulerianWaveSeq`,
  `eVariationOn_waveSeqRealization_eulerianWaveSeq`, `eulerianWaveSeq_residual_equiv_on_compact`,
  `wagner_bv_and_limit_equiv`, `eulerian_mft_limit_isBVWeakStarSolution`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_09086

open Set Filter Topology MeasureTheory intervalIntegral
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Mass Density and Four-Component Helpers -/

namespace ThermodynamicEnthalpy

variable (H : ThermodynamicEnthalpy)

/-- Mass density $\rho(p, s) := 1 / v(p, s)$. -/
noncomputable def density (p s : ℝ) : ℝ := (H.specificVolume p s)⁻¹
theorem density_def (p s : ℝ) : H.density p s = (H.specificVolume p s)⁻¹ := by rfl
/-- Positivity of mass density $\rho(p, s) > 0$. -/
theorem density_pos {p : ℝ} (hp : 0 < p) (s : ℝ) : 0 < H.density p s :=
  inv_pos.mpr (H.specificVolume_pos hp s)
/-- Reciprocal identity $\rho(p, s) v(p, s) = 1$. -/
theorem density_mul_specificVolume {p : ℝ} (hp : 0 < p) (s : ℝ) :
    H.density p s * H.specificVolume p s = 1 :=
  inv_mul_cancel₀ (ne_of_gt (H.specificVolume_pos hp s))
/-- Product identity $\rho(p, s) a(p, s) = c(p, s)$. -/
theorem density_mul_soundSpeed {p : ℝ} (hp : 0 < p) (s : ℝ) :
    H.density p s * H.soundSpeed p s = H.acousticImpedance p s := by
  rw [H.soundSpeed_def, ← mul_assoc, mul_comm (H.density p s), mul_assoc,
    H.density_mul_specificVolume hp s, mul_one]
/-- $C^3$ smoothness of mass density $\rho(p, s)$ on $p > 0$. -/
theorem contDiffOn_density :
    ContDiffOn ℝ 3 (Function.uncurry H.density) {ps : ℝ × ℝ | 0 < ps.1} :=
  fun ps hps ↦ (H.contDiffOn_specificVolume ps hps).inv (ne_of_gt (H.specificVolume_pos hps ps.2))
/-- Fréchet derivative of mass density $\rho(p, s)$ on $p > 0$. -/
theorem hasFDerivAt_density {p s : ℝ} (hp : 0 < p) :
    HasFDerivAt (Function.uncurry H.density)
      (deriv (fun q ↦ H.density q s) p • .fst ℝ ℝ ℝ +
        deriv (fun η ↦ H.density p η) s • .snd ℝ ℝ ℝ) (p, s) := by
  have hd := ((H.contDiffOn_density (p, s) hp).contDiffAt
    ((isOpen_lt continuous_const continuous_fst).mem_nhds hp)).differentiableAt
    (by norm_num) |>.hasFDerivAt
  have hfst : HasDerivAt (fun q ↦ H.density q s)
      (fderiv ℝ (Function.uncurry H.density) (p, s) (1, 0)) p :=
    HasFDerivAt.comp_hasDerivAt (l := Function.uncurry H.density) (f := fun q ↦ (q, s)) p hd
      ((hasDerivAt_id' p).prodMk (hasDerivAt_const p s))
  have hsnd : HasDerivAt (fun η ↦ H.density p η)
      (fderiv ℝ (Function.uncurry H.density) (p, s) (0, 1)) s :=
    HasFDerivAt.comp_hasDerivAt (l := Function.uncurry H.density) (f := fun η ↦ (p, η)) s hd
      ((hasDerivAt_const s p).prodMk (hasDerivAt_id' s))
  refine hd.congr_fderiv (ContinuousLinearMap.ext fun ⟨dp, ds⟩ ↦ ?_)
  conv_lhs => rw [show (dp, ds) = dp • ((1 : ℝ), (0 : ℝ)) + ds • ((0 : ℝ), (1 : ℝ)) by simp]
  rw [map_add, map_smul, map_smul, hfst.deriv, hsnd.deriv]; simp [mul_comm]
/-- Pressure derivative $\partial_p \rho(p, s) = a(p, s)^{-2}$. -/
theorem deriv_density_eq {p : ℝ} (hp : 0 < p) (s : ℝ) :
    deriv (fun q ↦ H.density q s) p = (H.soundSpeed p s) ^ (-2 : ℤ) := by
  have hinv := ((H.hasDerivAt_specificVolume_fst hp s).inv
    (ne_of_gt (H.specificVolume_pos hp s))).deriv
  have hv0 : H.specificVolume p s ≠ 0 := ne_of_gt (H.specificVolume_pos hp s)
  have hc0 : H.acousticImpedance p s ≠ 0 := ne_of_gt (H.acousticImpedance_pos hp s)
  change deriv (fun q ↦ (H.specificVolume q s)⁻¹) p = _
  rw [show (fun q ↦ (H.specificVolume q s)⁻¹) = (fun q ↦ H.specificVolume q s)⁻¹ from rfl, hinv,
    H.soundSpeed_def, zpow_neg, zpow_two]; field_simp

end ThermodynamicEnthalpy

/-- Four-component Euclidean vector $(a, b, c, d)^\top \in \mathbb{R}^4$. -/
noncomputable def vec4 (a b c d : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1 +
    c • EuclideanSpace.single 2 1 + d • EuclideanSpace.single 3 1

@[simp] theorem vec4_zero (a b c d : ℝ) : vec4 a b c d 0 = a := by simp [vec4]
@[simp] theorem vec4_one (a b c d : ℝ) : vec4 a b c d 1 = b := by simp [vec4]
@[simp] theorem vec4_two (a b c d : ℝ) : vec4 a b c d 2 = c := by simp [vec4]
@[simp] theorem vec4_three (a b c d : ℝ) : vec4 a b c d 3 = d := by simp [vec4]

private lemma ext_fin3 {x y : EuclideanSpace ℝ (Fin 3)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i; fin_cases i <;> assumption
private lemma contDiffOn_vec3 {n : WithTop ℕ∞} {f0 f1 f2 : EuclideanSpace ℝ (Fin 3) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin 3))} (h0 : ContDiffOn ℝ n f0 s)
    (h1 : ContDiffOn ℝ n f1 s) (h2 : ContDiffOn ℝ n f2 s) :
    ContDiffOn ℝ n (fun w ↦ vec3 (f0 w) (f1 w) (f2 w)) s :=
  ((h0.smul contDiffOn_const).add (h1.smul contDiffOn_const)).add (h2.smul contDiffOn_const)
private noncomputable def linForm3 (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  a • EuclideanSpace.proj (𝕜 := ℝ) 0 + b • EuclideanSpace.proj (𝕜 := ℝ) 1 +
    c • EuclideanSpace.proj (𝕜 := ℝ) 2
private lemma hasFDerivAt_vec3 {f0 f1 f2 : EuclideanSpace ℝ (Fin 3) → ℝ}
    {w : EuclideanSpace ℝ (Fin 3)} {a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ}
    (h0 : HasFDerivAt f0 (linForm3 a00 a01 a02) w) (h1 : HasFDerivAt f1 (linForm3 a10 a11 a12) w)
    (h2 : HasFDerivAt f2 (linForm3 a20 a21 a22) w) :
    HasFDerivAt (fun x ↦ vec3 (f0 x) (f1 x) (f2 x))
      ((Matrix.of ![![a00, a01, a02], ![a10, a11, a12], ![a20, a21, a22]]).toEuclideanLin
        |>.toContinuousLinearMap) w := by
  refine (((h0.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add
    (h1.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))).add
    (h2.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ext_fin3 ?_ ?_ ?_ <;>
    simp [linForm3, ContinuousLinearMap.smulRight_apply, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
private lemma det_toEuclideanLin {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    (M.toEuclideanLin.toContinuousLinearMap :
      EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)).det = M.det := by
  change LinearMap.det (Matrix.toEuclideanLin M) = M.det
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
private lemma det_matrix3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ) :
    (Matrix.of ![![a00, a01, a02], ![a10, a11, a12], ![a20, a21, a22]]).det =
      a00 * (a11 * a22 - a12 * a21) - a01 * (a10 * a22 - a12 * a20) +
        a02 * (a10 * a21 - a11 * a20) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]; ring
private noncomputable def psProj : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) 0).prod (EuclideanSpace.proj (𝕜 := ℝ) 2)
private lemma mapsTo_psProj : MapsTo psProj eulerDomain {ps : ℝ × ℝ | 0 < ps.1} := fun _ hw ↦ hw

/-! ### Spatial (Eulerian) Conservation Law and Wavespeed Equivalence -/

/-- Eulerian conserved vector $q^E(w) = (\rho, \rho u, \rho(\frac{1}{2} u^2 + h) - p)$. -/
noncomputable def eulerConservedE (H : ThermodynamicEnthalpy)
    (w : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let ρ := H.density (w 0) (w 2)
  vec3 ρ (ρ * w 1) (ρ * (2⁻¹ * (w 1) ^ 2 + H.enthalpy (w 0) (w 2)) - w 0)

/-- Eulerian flux vector $f^E(w) = (\rho u, \rho u^2 + p, \rho u (\frac{1}{2} u^2 + h))$. -/
noncomputable def eulerFluxE (H : ThermodynamicEnthalpy)
    (w : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let ρ := H.density (w 0) (w 2)
  vec3 (ρ * w 1) (ρ * (w 1) ^ 2 + w 0) (ρ * w 1 * (2⁻¹ * (w 1) ^ 2 + H.enthalpy (w 0) (w 2)))

/-- Eulerian characteristic speeds $u - a$, $u$, and $u + a$. -/
noncomputable def eulerEigenvalE (H : ThermodynamicEnthalpy) (k : Fin 3)
    (w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  match k with
  | 0 => w 1 - H.soundSpeed (w 0) (w 2)
  | 1 => w 1
  | 2 => w 1 + H.soundSpeed (w 0) (w 2)

/-- Eulerian Jacobian $Dq^E(w)$ of conserved quantities. -/
noncomputable def eulerJacobianConservedE (H : ThermodynamicEnthalpy)
    (w : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  let ρ := H.density (w 0) (w 2)
  let ρp := deriv (fun q ↦ H.density q (w 2)) (w 0)
  let ρs := deriv (fun η ↦ H.density (w 0) η) (w 2)
  let E := 2⁻¹ * (w 1) ^ 2 + H.enthalpy (w 0) (w 2)
  Matrix.of ![![ρp, 0, ρs], ![ρp * w 1, ρ, ρs * w 1],
    ![ρp * E, ρ * w 1, ρs * E + ρ * H.temperature (w 0) (w 2)]]

/-- Eulerian Jacobian $Df^E(w)$ of fluxes. -/
noncomputable def eulerJacobianFluxE (H : ThermodynamicEnthalpy)
    (w : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  let ρ := H.density (w 0) (w 2)
  let ρp := deriv (fun q ↦ H.density q (w 2)) (w 0)
  let ρs := deriv (fun η ↦ H.density (w 0) η) (w 2)
  let E := 2⁻¹ * (w 1) ^ 2 + H.enthalpy (w 0) (w 2)
  Matrix.of ![![ρp * w 1, ρ, ρs * w 1], ![ρp * (w 1) ^ 2 + 1, 2 * ρ * w 1, ρs * (w 1) ^ 2],
    ![ρp * w 1 * E + w 1, 3 / 2 * ρ * (w 1) ^ 2 + ρ * H.enthalpy (w 0) (w 2),
      ρs * w 1 * E + ρ * H.temperature (w 0) (w 2) * w 1]]

private lemma fderiv_eulerConservedE (H : ThermodynamicEnthalpy)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ eulerDomain) :
    fderiv ℝ (eulerConservedE H) w =
      (eulerJacobianConservedE H w).toEuclideanLin.toContinuousLinearMap := by
  have hρ := (H.hasFDerivAt_density (s := w 2) hw).comp w (psProj.hasFDerivAt (x := w))
  have hh := (H.hasFDerivAt_enthalpy (s := w 2) hw).comp w (psProj.hasFDerivAt (x := w))
  have hp := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := w)
  have hu := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt (x := w)
  have hρv := H.density_mul_specificVolume hw (w 2)
  refine (hasFDerivAt_vec3 (hρ.congr_fderiv ?_) ((hρ.mul hu).congr_fderiv ?_)
    (((hρ.mul (((hu.pow 2).const_mul (2⁻¹ : ℝ)).add hh)).sub hp).congr_fderiv ?_)).fderiv <;>
    refine ContinuousLinearMap.ext fun x ↦ ?_ <;>
    simp only [linForm3, psProj, ContinuousLinearMap.comp_apply, sub_apply, add_apply, smul_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Function.comp_apply, Function.uncurry_apply_pair, EuclideanSpace.proj, PiLp.proj_apply,
      Pi.add_apply, smul_eq_mul]
  · ring
  · ring
  · linear_combination (x 0) * hρv

private lemma fderiv_eulerFluxE (H : ThermodynamicEnthalpy)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ eulerDomain) :
    fderiv ℝ (eulerFluxE H) w =
      (eulerJacobianFluxE H w).toEuclideanLin.toContinuousLinearMap := by
  have hρ := (H.hasFDerivAt_density (s := w 2) hw).comp w (psProj.hasFDerivAt (x := w))
  have hh := (H.hasFDerivAt_enthalpy (s := w 2) hw).comp w (psProj.hasFDerivAt (x := w))
  have hp := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := w)
  have hu := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt (x := w)
  have hρv := H.density_mul_specificVolume hw (w 2)
  refine (hasFDerivAt_vec3 ((hρ.mul hu).congr_fderiv ?_) (((hρ.mul (hu.pow 2)).add hp).congr_fderiv
    ?_) (((hρ.mul hu).mul (((hu.pow 2).const_mul (2⁻¹ : ℝ)).add hh)).congr_fderiv ?_)).fderiv <;>
    refine ContinuousLinearMap.ext fun x ↦ ?_ <;>
    simp only [linForm3, psProj, ContinuousLinearMap.comp_apply, add_apply, smul_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Function.comp_apply, Function.uncurry_apply_pair, EuclideanSpace.proj, PiLp.proj_apply,
      Pi.add_apply, Pi.mul_apply, smul_eq_mul]
  · ring
  · ring
  · linear_combination (w 1 * x 0) * hρv

private lemma contDiffOn_eulerE_aux (H : ThermodynamicEnthalpy) :
    ContDiffOn ℝ 2 (eulerConservedE H) eulerDomain ∧ ContDiffOn ℝ 2 (eulerFluxE H) eulerDomain := by
  have hρ := (H.contDiffOn_density.of_le (by norm_num)).comp
    ((psProj.contDiff (n := 2)).contDiffOn (s := eulerDomain)) mapsTo_psProj
  have hh := (H.contDiffOn_enthalpy.of_le (by norm_num)).comp
    ((psProj.contDiff (n := 2)).contDiffOn (s := eulerDomain)) mapsTo_psProj
  have hp := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff (n := 2)).contDiffOn
    (s := eulerDomain)
  have hu := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff (n := 2)).contDiffOn
    (s := eulerDomain)
  exact ⟨contDiffOn_vec3 hρ (hρ.mul hu)
    ((hρ.mul ((contDiffOn_const.mul (hu.pow 2)).add hh)).sub hp),
    contDiffOn_vec3 (hρ.mul hu) ((hρ.mul (hu.pow 2)).add hp)
      ((hρ.mul hu).mul ((contDiffOn_const.mul (hu.pow 2)).add hh))⟩

/-- Strictly hyperbolic $3 \times 3$ compressible Euler equations in spatial (Eulerian)
coordinates. -/
noncomputable def eulerSpatialLaw (H : ThermodynamicEnthalpy) : ConservationLaw 3 where
  domain := eulerDomain
  isOpen_domain := isOpen_eulerDomain
  conserved := eulerConservedE H
  flux := eulerFluxE H
  contDiffOn_conserved := (contDiffOn_eulerE_aux H).1
  contDiffOn_flux := (contDiffOn_eulerE_aux H).2
  det_fderiv_conserved_ne_zero := fun w hw ↦ by
    have hdet : (eulerJacobianConservedE H w).det =
        deriv (fun q ↦ H.density q (w 2)) (w 0) * (H.density (w 0) (w 2)) ^ 2 *
          H.temperature (w 0) (w 2) := by
      dsimp [eulerJacobianConservedE]; rw [det_matrix3]; ring
    rw [fderiv_eulerConservedE H hw, det_toEuclideanLin, hdet, H.deriv_density_eq hw (w 2),
      zpow_neg, zpow_two]
    exact ne_of_gt (mul_pos (mul_pos (inv_pos.mpr (mul_pos (H.soundSpeed_pos hw (w 2))
      (H.soundSpeed_pos hw (w 2)))) (sq_pos_of_pos (H.density_pos hw (w 2))))
      (H.temperature_pos hw (w 2)))
  eigenval := eulerEigenvalE H
  eigenvec := eulerEigenvecL H
  contDiffOn_eigenval := fun k ↦ by
    have ha := (H.contDiffOn_soundSpeed.of_le (by norm_num)).comp
      (psProj.contDiff (n := 1)).contDiffOn mapsTo_psProj
    have hu := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff (n := 1)).contDiffOn
      (s := eulerDomain)
    fin_cases k <;> [exact hu.sub ha; exact hu; exact hu.add ha]
  contDiffOn_eigenvec := (eulerLagrangianLaw H).contDiffOn_eigenvec
  eigenvec_ne_zero := (eulerLagrangianLaw H).eigenvec_ne_zero
  generalized_eigenvalue := fun k w hw ↦ by
    rw [fderiv_eulerFluxE H hw, fderiv_eulerConservedE H hw]
    have hρp := H.deriv_density_eq hw (w 2); rw [zpow_neg, zpow_two] at hρp
    have hρa := H.density_mul_soundSpeed hw (w 2)
    have ha0 : H.soundSpeed (w 0) (w 2) ≠ 0 := ne_of_gt (H.soundSpeed_pos hw (w 2))
    have hc0 : H.acousticImpedance (w 0) (w 2) ≠ 0 := ne_of_gt (H.acousticImpedance_pos hw (w 2))
    have hρ0 : H.density (w 0) (w 2) ≠ 0 := ne_of_gt (H.density_pos hw (w 2))
    fin_cases k <;> refine ext_fin3 ?_ ?_ ?_ <;> (
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three, PiLp.smul_apply, smul_eq_mul,
        eulerJacobianFluxE, eulerJacobianConservedE, eulerEigenvalE, eulerEigenvecL_zero,
        eulerEigenvecL_one, eulerEigenvecL_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        vec3_zero, vec3_one, vec3_two, hρp, ← hρa]
      field_simp [ha0, hc0, hρ0]; ring)
  strictly_hyperbolic := fun w hw i j hij ↦ by
    have ha := H.soundSpeed_pos hw (w 2)
    fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.reduceLT, eulerEigenvalE] at hij ⊢ <;> linarith

/-- Characteristic speed relation $\lambda^E_k(w) = u + v(p, s) \lambda^L_k(w)$. -/
theorem eigenval_eulerSpatialLaw_eq (H : ThermodynamicEnthalpy) (k : Fin 3)
    (w : EuclideanSpace ℝ (Fin 3)) :
    (eulerSpatialLaw H).eigenval k w =
      w 1 + H.specificVolume (w 0) (w 2) * (eulerLagrangianLaw H).eigenval k w := by
  fin_cases k <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    eulerSpatialLaw, eulerLagrangianLaw_eigenval, eulerEigenvalE, eulerEigenvalL_zero,
    eulerEigenvalL_one, eulerEigenvalL_two, H.soundSpeed_def] <;> ring

/-- Equality of Eulerian and Lagrangian right generalized eigenvectors. -/
theorem eigenvec_eulerSpatialLaw_eq (H : ThermodynamicEnthalpy) (k : Fin 3)
    (w : EuclideanSpace ℝ (Fin 3)) :
    (eulerSpatialLaw H).eigenvec k w = (eulerLagrangianLaw H).eigenvec k w := by rfl

/-- Discontinuity wave speed transformation $\sigma^E = \bar{u} + \bar{v} \sigma^L$. -/
noncomputable def eulerSpeedOfLagrangian (H : ThermodynamicEnthalpy)
    (wL wR : EuclideanSpace ℝ (Fin 3)) (σL : ℝ) : ℝ :=
  (wL 1 + wR 1) / 2 + (H.specificVolume (wL 0) (wL 2) + H.specificVolume (wR 0) (wR 2)) / 2 * σL

/-! ### Wagner Coordinate Transformations and Trajectory Speeds -/

/-- Spatial-to-material Wagner map $x(y) = x_0 + \int_{y_0}^y \rho(\tilde{y})\,d\tilde{y}$. -/
noncomputable def spatialToMaterial (ρ : ℝ → ℝ) (y₀ x₀ y : ℝ) : ℝ := x₀ + ∫ z in y₀..y, ρ z

/-- Material-to-spatial Wagner map $y(x) = y_0 + \int_{x_0}^x v(\tilde{x})\,d\tilde{x}$. -/
noncomputable def materialToSpatial (v : ℝ → ℝ) (x₀ y₀ x : ℝ) : ℝ := y₀ + ∫ z in x₀..x, v z

private lemma intervalIntegrable_of_boundedVariationOn {ρ : ℝ → ℝ}
    (hbv : BoundedVariationOn ρ Set.univ) (a b : ℝ) :
    IntervalIntegrable ρ volume a b :=
  (integrableOn_Icc_of_boundedVariationOn (a := min a b) (b := max a b) min_le_max
    (hbv.mono (subset_univ _))).intervalIntegrable

/-- Uniformly positive bounded interval-integrable density produces a bi-Lipschitz, strictly
monotone, surjective coordinate map $x(y) = x_0 + \int_{y_0}^y \rho(\tilde{y})\,d\tilde{y}$. -/
theorem wagnerCoord_biLipschitz {ρ : ℝ → ℝ}
    (hρ_int : ∀ a b : ℝ, IntervalIntegrable ρ volume a b) {m M : ℝ} (hm : 0 < m)
    (hbounds : ∀ y, m ≤ ρ y ∧ ρ y ≤ M) (y₀ x₀ : ℝ) :
    LipschitzWith ⟨M, le_trans (le_of_lt hm) (hbounds 0).1 |>.trans (hbounds 0).2⟩
      (spatialToMaterial ρ y₀ x₀) ∧
    AntilipschitzWith ⟨m⁻¹, inv_nonneg.mpr (le_of_lt hm)⟩ (spatialToMaterial ρ y₀ x₀) ∧
    StrictMono (spatialToMaterial ρ y₀ x₀) ∧
    Function.Surjective (spatialToMaterial ρ y₀ x₀) := by
  have hdiff (y₁ y₂ : ℝ) :
      spatialToMaterial ρ y₀ x₀ y₂ - spatialToMaterial ρ y₀ x₀ y₁ = ∫ z in y₁..y₂, ρ z := by
    dsimp [spatialToMaterial]
    linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hρ_int y₀ y₁) (hρ_int y₁ y₂)]
  have hmono : ∀ a b, a ≤ b → m * (b - a) ≤ ∫ z in a..b, ρ z := fun a b hab ↦ by
    have h1 := intervalIntegral.integral_mono_on (μ := volume) hab intervalIntegrable_const
      (hρ_int a b) fun z _ ↦ (hbounds z).1
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h1; exact h1
  have hlip : LipschitzWith ⟨M, le_trans (le_of_lt hm) (hbounds 0).1 |>.trans (hbounds 0).2⟩
      (spatialToMaterial ρ y₀ x₀) :=
    lipschitzWith_iff_dist_le_mul.mpr fun y₁ y₂ ↦ by
      rw [Real.dist_eq, Real.dist_eq, ← neg_sub (spatialToMaterial ρ y₀ x₀ y₂), abs_neg, hdiff]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := y₁) (b := y₂) (C := M)
        fun z _ ↦ by rw [Real.norm_of_nonneg (hm.le.trans (hbounds z).1)]; exact (hbounds z).2
      change |∫ z in y₁..y₂, ρ z| ≤ M * |y₁ - y₂|
      simpa [Real.norm_eq_abs, abs_sub_comm] using hbd
  have hanti : AntilipschitzWith ⟨m⁻¹, inv_nonneg.mpr (le_of_lt hm)⟩
      (spatialToMaterial ρ y₀ x₀) :=
    antilipschitzWith_iff_le_mul_dist.mpr fun y₁ y₂ ↦ by
      rw [Real.dist_eq, Real.dist_eq]
      change |y₁ - y₂| ≤ m⁻¹ * |spatialToMaterial ρ y₀ x₀ y₁ - spatialToMaterial ρ y₀ x₀ y₂|
      rcases le_total y₁ y₂ with hle | hle
      · have h0 := le_trans (mul_nonneg hm.le (sub_nonneg.mpr hle)) (hmono y₁ y₂ hle)
        rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_sub_comm, hdiff, abs_of_nonneg h0,
          inv_mul_eq_div, le_div_iff₀ hm]; linarith [hmono y₁ y₂ hle]
      · have h0 := le_trans (mul_nonneg hm.le (sub_nonneg.mpr hle)) (hmono y₂ y₁ hle)
        rw [abs_of_nonneg (sub_nonneg.mpr hle), hdiff, abs_of_nonneg h0,
          inv_mul_eq_div, le_div_iff₀ hm]; linarith [hmono y₂ y₁ hle]
  have hstrict : StrictMono (spatialToMaterial ρ y₀ x₀) := fun y₁ y₂ hlt ↦ by
    linarith [hmono y₁ y₂ hlt.le, mul_pos hm (sub_pos.mpr hlt), hdiff y₁ y₂]
  have hsurj : Function.Surjective (spatialToMaterial ρ y₀ x₀) := fun x ↦ by
    let yLo := min y₀ (y₀ - |x - x₀| / m - 1); let yHi := max y₀ (y₀ + |x - x₀| / m + 1)
    have hx0 : spatialToMaterial ρ y₀ x₀ y₀ = x₀ := by simp [spatialToMaterial]
    have hLo : |x - x₀| ≤ m * (y₀ - yLo) := by
      have : |x - x₀| / m ≤ y₀ - yLo := by linarith [min_le_right y₀ (y₀ - |x - x₀| / m - 1)]
      rwa [div_le_iff₀ hm, mul_comm] at this
    have hHi : |x - x₀| ≤ m * (yHi - y₀) := by
      have : |x - x₀| / m ≤ yHi - y₀ := by linarith [le_max_right y₀ (y₀ + |x - x₀| / m + 1)]
      rwa [div_le_iff₀ hm, mul_comm] at this
    have hxmem : x ∈ Icc (spatialToMaterial ρ y₀ x₀ yLo) (spatialToMaterial ρ y₀ x₀ yHi) :=
      ⟨by linarith [hmono yLo y₀ (min_le_left _ _), hdiff yLo y₀, neg_le_abs (x - x₀)],
       by linarith [hmono y₀ yHi (le_max_left _ _), hdiff y₀ yHi, le_abs_self (x - x₀)]⟩
    obtain ⟨y, _, hy⟩ := intermediate_value_Icc ((min_le_left _ _).trans (le_max_left _ _))
      hlip.continuous.continuousOn hxmem
    exact ⟨y, hy⟩
  exact ⟨hlip, hanti, hstrict, hsurj⟩

/-- Specialization of `wagnerCoord_biLipschitz` to uniformly positive bounded `BV` densities. -/
theorem wagnerCoord_biLipschitz_of_boundedVariationOn {ρ : ℝ → ℝ}
    (hbv : BoundedVariationOn ρ Set.univ) {m M : ℝ} (hm : 0 < m)
    (hbounds : ∀ y, m ≤ ρ y ∧ ρ y ≤ M) (y₀ x₀ : ℝ) :
    LipschitzWith ⟨M, le_trans (le_of_lt hm) (hbounds 0).1 |>.trans (hbounds 0).2⟩
      (spatialToMaterial ρ y₀ x₀) ∧
    AntilipschitzWith ⟨m⁻¹, inv_nonneg.mpr (le_of_lt hm)⟩ (spatialToMaterial ρ y₀ x₀) ∧
    StrictMono (spatialToMaterial ρ y₀ x₀) ∧
    Function.Surjective (spatialToMaterial ρ y₀ x₀) :=
  wagnerCoord_biLipschitz (intervalIntegrable_of_boundedVariationOn hbv) hm hbounds y₀ x₀

/-- Pointwise differentiability of `spatialToMaterial ρ y₀ x₀` at every continuity point of a `BV`
density $\rho$. -/
theorem hasDerivAt_spatialToMaterial_of_continuousAt {ρ : ℝ → ℝ}
    (hbv : BoundedVariationOn ρ Set.univ) {y : ℝ} (hcont : ContinuousAt ρ y) (y₀ x₀ : ℝ) :
    HasDerivAt (spatialToMaterial ρ y₀ x₀) (ρ y) y :=
  (intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_of_boundedVariationOn hbv y₀ y)
    (measurable_of_countable_not_continuousAt
      hbv.countable_not_continuousAt).stronglyMeasurable.stronglyMeasurableAtFilter
    hcont).const_add x₀

/-- Left-inverse identity `materialToSpatial v x₀ y₀ (spatialToMaterial ρ y₀ x₀ y) = y` for
`BV` densities satisfying $0 < m \le \rho \le M$ and $v(x(y)) = \rho(y)^{-1}$. -/
theorem materialToSpatial_spatialToMaterial {ρ v : ℝ → ℝ}
    (hbv_ρ : BoundedVariationOn ρ Set.univ) (hbv_v : BoundedVariationOn v Set.univ)
    {m M : ℝ} (hm : 0 < m) (hbounds : ∀ y, m ≤ ρ y ∧ ρ y ≤ M) {y₀ x₀ : ℝ}
    (hv : ∀ y, v (spatialToMaterial ρ y₀ x₀ y) = (ρ y)⁻¹) (y : ℝ) :
    materialToSpatial v x₀ y₀ (spatialToMaterial ρ y₀ x₀ y) = y := by
  obtain ⟨hlip, _, hstrict, _⟩ :=
    wagnerCoord_biLipschitz_of_boundedVariationOn hbv_ρ hm hbounds y₀ x₀
  have hv_cont : Continuous (materialToSpatial v x₀ y₀) :=
    continuous_const.add
      (intervalIntegral.continuous_primitive (intervalIntegrable_of_boundedVariationOn hbv_v) x₀)
  let x := spatialToMaterial ρ y₀ x₀
  let g : ℝ → ℝ := fun z ↦ materialToSpatial v x₀ y₀ (x z) - z
  have hS : ({z | ¬ ContinuousAt ρ z} ∪ x ⁻¹' {w | ¬ ContinuousAt v w}).Countable :=
    hbv_ρ.countable_not_continuousAt.union
      (hbv_v.countable_not_continuousAt.preimage hstrict.injective)
  have hint := MeasureTheory.integral_eq_of_hasDerivAt_off_countable g (fun _ ↦ (0 : ℝ)) hS
    ((hv_cont.comp hlip.continuous).sub continuous_id).continuousOn (fun z hz ↦ by
      have hx := hasDerivAt_spatialToMaterial_of_continuousAt hbv_ρ
        (not_not.mp fun h ↦ hz.2 (Or.inl h)) y₀ x₀
      have hy : HasDerivAt (materialToSpatial v x₀ y₀) (v (x z)) (x z) :=
        hasDerivAt_spatialToMaterial_of_continuousAt hbv_v
          (not_not.mp fun h ↦ hz.2 (Or.inr h)) x₀ y₀
      exact ((hy.comp z hx).sub (hasDerivAt_id z)).congr_deriv
        (by rw [hv z, inv_mul_cancel₀ (lt_of_lt_of_le hm (hbounds z).1).ne', sub_self]))
    intervalIntegrable_const (a := y₀) (b := y)
  have hg0 : g y₀ = 0 := by simp [g, x, spatialToMaterial, materialToSpatial]
  rw [intervalIntegral.integral_zero] at hint; linarith [hint, hg0]

/-- Right-inverse identity `spatialToMaterial ρ y₀ x₀ (materialToSpatial v x₀ y₀ x) = x` for
`BV` densities satisfying $0 < m \le v \le M$ and $\rho(y(x)) = v(x)^{-1}$. -/
theorem spatialToMaterial_materialToSpatial {ρ v : ℝ → ℝ}
    (hbv_ρ : BoundedVariationOn ρ Set.univ) (hbv_v : BoundedVariationOn v Set.univ)
    {m M : ℝ} (hm : 0 < m) (hbounds : ∀ x, m ≤ v x ∧ v x ≤ M) {x₀ y₀ : ℝ}
    (hρ : ∀ x, ρ (materialToSpatial v x₀ y₀ x) = (v x)⁻¹) (x : ℝ) :
    spatialToMaterial ρ y₀ x₀ (materialToSpatial v x₀ y₀ x) = x :=
  materialToSpatial_spatialToMaterial hbv_v hbv_ρ hm hbounds hρ x

/-- Chain-rule trajectory velocity transformation $\frac{dy}{dt} = u + v \frac{dx}{dt}$ along a
smooth material trajectory $x(t)$. -/
theorem trajectory_eulerSpeed_eq {y : ℝ → ℝ → ℝ} {x : ℝ → ℝ} {t u v aL : ℝ}
    (hy : HasFDerivAt (Function.uncurry y)
      (v • ContinuousLinearMap.fst ℝ ℝ ℝ + u • ContinuousLinearMap.snd ℝ ℝ ℝ) (x t, t))
    (hx : HasDerivAt x aL t) : HasDerivAt (fun τ ↦ y (x τ) τ) (u + v * aL) t :=
  (HasFDerivAt.comp_hasDerivAt (l := Function.uncurry y) (f := fun τ ↦ (x τ, τ)) t hy
    (hx.prodMk (hasDerivAt_id' t))).congr_deriv <| by
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]; ring

/-! ### Extended $4 \times 4$ System and Jump-Residual Equivalence -/

/-- Extended $4$-component Lagrangian conserved vector $\hat{q}^L = (1, -v, u, e)$. -/
noncomputable def extConservedL (H : ThermodynamicEnthalpy) (w : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 4) := vec4 1 (-H.specificVolume (w 0) (w 2)) (w 1)
  (2⁻¹ * (w 1) ^ 2 + H.enthalpy (w 0) (w 2) - w 0 * H.specificVolume (w 0) (w 2))
/-- Extended $4$-component Lagrangian flux vector $\hat{f}^L = (0, u, p, u p)$. -/
noncomputable def extFluxL (w : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  vec4 0 (w 1) (w 0) (w 1 * w 0)
/-- Extended $4$-component Eulerian conserved vector $\hat{q}^E = \rho \hat{q}^L$. -/
noncomputable def extConservedE (H : ThermodynamicEnthalpy) (w : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 4) := H.density (w 0) (w 2) • extConservedL H w
/-- Extended $4$-component Eulerian flux vector $\hat{f}^E = \hat{f}^L + u \hat{q}^E$. -/
noncomputable def extFluxE (H : ThermodynamicEnthalpy) (w : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 4) := extFluxL w + w 1 • extConservedE H w
/-- Extended Lagrangian jump residual $\hat{R}^L = [\hat{f}^L] - a^L [\hat{q}^L]$. -/
noncomputable def extJumpResidualL (H : ThermodynamicEnthalpy) (wL wR : EuclideanSpace ℝ (Fin 3))
    (aL : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  (extFluxL wR - extFluxL wL) - aL • (extConservedL H wR - extConservedL H wL)
/-- Extended Eulerian jump residual $\hat{R}^E = [\hat{f}^E] - a^E [\hat{q}^E]$. -/
noncomputable def extJumpResidualE (H : ThermodynamicEnthalpy) (wL wR : EuclideanSpace ℝ (Fin 3))
    (aE : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  (extFluxE H wR - extFluxE H wL) - aE • (extConservedE H wR - extConservedE H wL)

/-- Exact $4 \times 4$ rank-one transfer identity
$(I_4 + \overline{\hat{q}^E} e_1^\top) \hat{R}^L = \hat{R}^E + (a^E - \bar{u} - a^L \bar{v})
[\hat{q}^E]$. -/
theorem extJumpResidual_matrix_eq (H : ThermodynamicEnthalpy)
    {wL wR : EuclideanSpace ℝ (Fin 3)} (hwL : wL ∈ eulerDomain) (hwR : wR ∈ eulerDomain)
    (aL aE : ℝ) :
    extJumpResidualL H wL wR aL +
      (extJumpResidualL H wL wR aL 1) • ((2⁻¹ : ℝ) • (extConservedE H wL + extConservedE H wR)) =
    extJumpResidualE H wL wR aE +
      (aE - eulerSpeedOfLagrangian H wL wR aL) • (extConservedE H wR - extConservedE H wL) := by
  have hvL : H.specificVolume (wL 0) (wL 2) ≠ 0 := ne_of_gt (H.specificVolume_pos hwL (wL 2))
  have hvR : H.specificVolume (wR 0) (wR 2) ≠ 0 := ne_of_gt (H.specificVolume_pos hwR (wR 2))
  ext i; fin_cases i <;> (
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, extJumpResidualL, extJumpResidualE,
      extFluxE, extConservedE, extFluxL, extConservedL, eulerSpeedOfLagrangian,
      ThermodynamicEnthalpy.density_def, vec4_zero, vec4_one, vec4_two, vec4_three]
    field_simp [hvL, hvR]; ring)

/-- Invertible $3 \times 3$ lower-triangular residual transfer matrix $T(w_l, w_r)$ mapping
$R^L \mapsto R^E$ when $a^E = \bar{u} + \bar{v} a^L$. -/
noncomputable def eulerResidualTransfer (H : ThermodynamicEnthalpy)
    (wL wR : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  let ρbar := (H.density (wL 0) (wL 2) + H.density (wR 0) (wR 2)) / 2
  let mubar := (H.density (wL 0) (wL 2) * wL 1 + H.density (wR 0) (wR 2) * wR 1) / 2
  let ebar := (H.density (wL 0) (wL 2) * (2⁻¹ * (wL 1) ^ 2 + H.enthalpy (wL 0) (wL 2) -
      wL 0 * H.specificVolume (wL 0) (wL 2)) + H.density (wR 0) (wR 2) *
      (2⁻¹ * (wR 1) ^ 2 + H.enthalpy (wR 0) (wR 2) - wR 0 * H.specificVolume (wR 0) (wR 2))) / 2
  Matrix.of ![![ρbar, 0, 0], ![mubar, 1, 0], ![ebar, 0, 1]]

/-- Determinant $\det T(w_l, w_r) = \bar{\rho} > 0$. -/
theorem det_eulerResidualTransfer (H : ThermodynamicEnthalpy)
    (wL wR : EuclideanSpace ℝ (Fin 3)) :
    (eulerResidualTransfer H wL wR).det =
      (H.density (wL 0) (wL 2) + H.density (wR 0) (wR 2)) / 2 := by
  dsimp [eulerResidualTransfer]; rw [det_matrix3]; ring

/-- Physical $3 \times 3$ jump residual relation $R^E = T(w_l, w_r) R^L$ at
$a^E = \bar{u} + \bar{v} a^L$. -/
theorem eulerJumpResidual_transfer_eq (H : ThermodynamicEnthalpy)
    {wL wR : EuclideanSpace ℝ (Fin 3)} (hwL : wL ∈ eulerDomain) (hwR : wR ∈ eulerDomain) (aL : ℝ) :
    ((eulerSpatialLaw H).flux wR - (eulerSpatialLaw H).flux wL) -
      eulerSpeedOfLagrangian H wL wR aL •
        ((eulerSpatialLaw H).conserved wR - (eulerSpatialLaw H).conserved wL) =
    (eulerResidualTransfer H wL wR).toEuclideanLin
      (((eulerLagrangianLaw H).flux wR - (eulerLagrangianLaw H).flux wL) -
        aL • ((eulerLagrangianLaw H).conserved wR - (eulerLagrangianLaw H).conserved wL)) := by
  have h4 := extJumpResidual_matrix_eq H hwL hwR aL (eulerSpeedOfLagrangian H wL wR aL)
  rw [sub_self, zero_smul, add_zero] at h4
  have hρvL := H.density_mul_specificVolume hwL (wL 2)
  have hρvR := H.density_mul_specificVolume hwR (wR 2)
  have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0) h4
  have h2 := congr_arg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 2) h4
  have h3 := congr_arg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 3) h4
  refine ext_fin3 ?_ ?_ ?_ <;> (
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, extJumpResidualL,
      extJumpResidualE, extFluxE, extConservedE, extFluxL, extConservedL, vec4_zero, vec4_one,
      vec4_two, vec4_three, eulerSpatialLaw, eulerLagrangianLaw_flux, eulerLagrangianLaw_conserved,
      eulerFluxE, eulerConservedE, eulerFluxL_zero, eulerFluxL_one, eulerFluxL_two,
      eulerConservedL_zero, eulerConservedL_one, eulerConservedL_two, eulerResidualTransfer,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, vec3_zero, vec3_one, vec3_two] at h0 h2 h3 ⊢)
  · linarith
  · linarith
  · linear_combination -h3 + (wR 1 * wR 0 - eulerSpeedOfLagrangian H wL wR aL * wR 0) * hρvR -
      (wL 1 * wL 0 - eulerSpeedOfLagrangian H wL wR aL * wL 0) * hρvL

/-- Equivalence of Lagrangian and Eulerian Rankine–Hugoniot jump relations under
$\sigma^E = \bar{u} + \bar{v} \sigma^L$. -/
theorem hasRankineHugoniot_eulerSpatialLaw_iff (H : ThermodynamicEnthalpy)
    (wL wR : EuclideanSpace ℝ (Fin 3)) (σL : ℝ) :
    (eulerSpatialLaw H).HasRankineHugoniot wL wR (eulerSpeedOfLagrangian H wL wR σL) ↔
      (eulerLagrangianLaw H).HasRankineHugoniot wL wR σL := by
  refine ⟨fun ⟨hwL, hwR, hrh⟩ ↦ ⟨hwL, hwR, ?_⟩, fun ⟨hwL, hwR, hrh⟩ ↦ ⟨hwL, hwR, ?_⟩⟩
  · have htr := eulerJumpResidual_transfer_eq H hwL hwR σL
    rw [sub_eq_zero.mpr hrh] at htr
    have hρ : 0 < (H.density (wL 0) (wL 2) + H.density (wR 0) (wR 2)) / 2 :=
      half_pos (add_pos (H.density_pos hwL (wL 2)) (H.density_pos hwR (wR 2)))
    have h0 := congr_arg (· 0) htr.symm; have h1 := congr_arg (· 1) htr.symm
    have h2 := congr_arg (· 2) htr.symm
    simp only [eulerResidualTransfer, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, PiLp.zero_apply, zero_mul,
      one_mul, add_zero] at h0 h1 h2
    have hr0 : (((eulerLagrangianLaw H).flux wR - (eulerLagrangianLaw H).flux wL) -
        σL • ((eulerLagrangianLaw H).conserved wR - (eulerLagrangianLaw H).conserved wL)) 0 = 0 :=
      (mul_eq_zero.mp h0).resolve_left hρ.ne'
    exact sub_eq_zero.mp (ext_fin3 hr0 (by rwa [hr0, mul_zero, zero_add] at h1)
      (by rwa [hr0, mul_zero, zero_add] at h2))
  · rw [← sub_eq_zero, eulerJumpResidual_transfer_eq H hwL hwR σL, sub_eq_zero.mpr hrh, map_zero]

private lemma sq_le_of_abs_le {x M : ℝ} (h : |x| ≤ M) : x ^ 2 ≤ M ^ 2 := by
  rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg _) h 2

private lemma lowerTriangular3_equiv {a b c ρ₀ M x0 x1 x2 : ℝ}
    (hρ₀ : 0 < ρ₀) (ha_ge : ρ₀ ≤ a) (ha_le : |a| ≤ M) (hb_le : |b| ≤ M) (hc_le : |c| ≤ M) :
    let lhs := (a * x0) ^ 2 + (b * x0 + x1) ^ 2 + (c * x0 + x2) ^ 2
    let rhs := x0 ^ 2 + x1 ^ 2 + x2 ^ 2
    rhs ≤ (4 * (ρ₀⁻¹ ^ 2 * (1 + M ^ 2) + 1)) * lhs ∧ lhs ≤ (5 * (M ^ 2 + 1)) * rhs := by
  intro lhs rhs
  have ha_pos : 0 < a := lt_of_lt_of_le hρ₀ ha_ge
  have ha2 := sq_le_of_abs_le ha_le; have hb2 := sq_le_of_abs_le hb_le
  have hc2 := sq_le_of_abs_le hc_le
  have hinv_le : a⁻¹ ^ 2 ≤ ρ₀⁻¹ ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.mpr ha_pos.le) (inv_anti₀ hρ₀ ha_ge) 2
  constructor
  · have hx0 : x0 ^ 2 = a⁻¹ ^ 2 * (a * x0) ^ 2 := by field_simp [ha_pos.ne']
    have hbc : (1 + 2 * b ^ 2 + 2 * c ^ 2) * x0 ^ 2 ≤
        4 * (ρ₀⁻¹ ^ 2 * (1 + M ^ 2)) * (a * x0) ^ 2 := by
      calc (1 + 2 * b ^ 2 + 2 * c ^ 2) * x0 ^ 2
          ≤ (4 * (1 + M ^ 2)) * (a⁻¹ ^ 2 * (a * x0) ^ 2) := by
              rw [← hx0]; exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg M]) (sq_nonneg _)
        _ = 4 * (a⁻¹ ^ 2 * (1 + M ^ 2)) * (a * x0) ^ 2 := by ring
        _ ≤ 4 * (ρ₀⁻¹ ^ 2 * (1 + M ^ 2)) * (a * x0) ^ 2 := by gcongr
    have hk : 0 ≤ ρ₀⁻¹ ^ 2 * (1 + M ^ 2) := by positivity
    nlinarith [sq_nonneg (a * x0), sq_nonneg (b * x0 + x1), sq_nonneg (c * x0 + x2),
      sq_nonneg (2 * b * x0 + x1), sq_nonneg (2 * c * x0 + x2)]
  · have h2 := mul_le_mul_of_nonneg_right
      (by linarith [sq_nonneg M] : a ^ 2 + 2 * b ^ 2 + 2 * c ^ 2 ≤ 5 * (M ^ 2 + 1)) (sq_nonneg x0)
    nlinarith [sq_nonneg x1, sq_nonneg x2, sq_nonneg M, sq_nonneg (b * x0 - x1),
      sq_nonneg (c * x0 - x2)]

/-- Uniform two-sided norm equivalence of Eulerian and Lagrangian jump residuals on any compact
subset $K \subseteq \mathcal{U}$. -/
theorem eulerJumpResidual_equiv_on_compact (H : ThermodynamicEnthalpy)
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K) (hKsub : K ⊆ eulerDomain) :
    ∃ C > 0, ∀ wL ∈ K, ∀ wR ∈ K, ∀ aL : ℝ,
      let rL := ((eulerLagrangianLaw H).flux wR - (eulerLagrangianLaw H).flux wL) -
        aL • ((eulerLagrangianLaw H).conserved wR - (eulerLagrangianLaw H).conserved wL)
      let rE := ((eulerSpatialLaw H).flux wR - (eulerSpatialLaw H).flux wL) -
        eulerSpeedOfLagrangian H wL wR aL •
          ((eulerSpatialLaw H).conserved wR - (eulerSpatialLaw H).conserved wL)
      C⁻¹ * ‖rL‖ ≤ ‖rE‖ ∧ ‖rE‖ ≤ C * ‖rL‖ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun _ h ↦ False.elim h⟩
  let fρ : EuclideanSpace ℝ (Fin 3) → ℝ := fun w ↦ H.density (w 0) (w 2)
  let fE : EuclideanSpace ℝ (Fin 3) → ℝ := fun w ↦
    fρ w * (2⁻¹ * (w 1) ^ 2 + H.enthalpy (w 0) (w 2) - w 0 * H.specificVolume (w 0) (w 2))
  have hρ_cont : ContinuousOn fρ K :=
    H.contDiffOn_density.continuousOn.comp psProj.continuous.continuousOn fun _ hw ↦ hKsub hw
  have hE_cont : ContinuousOn fE K := hρ_cont.mul
    (((continuousOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.continuousOn
      |>.pow 2)).add (H.contDiffOn_enthalpy.continuousOn.comp psProj.continuous.continuousOn
      fun _ hw ↦ hKsub hw)).sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.continuousOn
      |>.mul (H.contDiffOn_specificVolume.continuousOn.comp psProj.continuous.continuousOn
        fun _ hw ↦ hKsub hw)))
  obtain ⟨wmin, hwminK, hρmin⟩ := hK.exists_isMinOn hne hρ_cont
  let ρ₀ := fρ wmin; have hρ₀ : 0 < ρ₀ := H.density_pos (hKsub hwminK) (wmin 2)
  obtain ⟨wmax, _, hMmax⟩ := hK.exists_isMaxOn hne
    (show ContinuousOn (fun w ↦ |fρ w| + |fρ w * w 1| + |fE w|) K from (hρ_cont.abs.add
      ((hρ_cont.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.continuousOn).abs)).add
      hE_cont.abs)
  let M := |fρ wmax| + |fρ wmax * wmax 1| + |fE wmax|
  let C : ℝ := max (Real.sqrt (5 * (M ^ 2 + 1))) (Real.sqrt (4 * (ρ₀⁻¹ ^ 2 * (1 + M ^ 2) + 1)))
  have hCpos : 0 < C := lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) (le_max_left _ _)
  refine ⟨C, hCpos, fun wL hwL wR hwR aL ↦ ?_⟩
  dsimp only; rw [eulerJumpResidual_transfer_eq H (hKsub hwL) (hKsub hwR) aL]
  let rL := ((eulerLagrangianLaw H).flux wR - (eulerLagrangianLaw H).flux wL) -
    aL • ((eulerLagrangianLaw H).conserved wR - (eulerLagrangianLaw H).conserved wL)
  let a := (fρ wL + fρ wR) / 2; let b := (fρ wL * wL 1 + fρ wR * wR 1) / 2
  let c := (fE wL + fE wR) / 2
  have ha_ge : ρ₀ ≤ a := by
    dsimp only [a, ρ₀]; linarith [isMinOn_iff.mp hρmin wL hwL, isMinOn_iff.mp hρmin wR hwR]
  have habc_le : |a| ≤ M ∧ |b| ≤ M ∧ |c| ≤ M := by
    have hML := isMaxOn_iff.mp hMmax wL hwL; have hMR := isMaxOn_iff.mp hMmax wR hwR
    have h1 := abs_add_le (fρ wL) (fρ wR); have h2 := abs_add_le (fρ wL * wL 1) (fρ wR * wR 1)
    have h3 := abs_add_le (fE wL) (fE wR)
    refine ⟨?_, ?_, ?_⟩ <;> (
      dsimp only [M, a, b, c] at hML hMR ⊢
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_nonneg (fρ wL), abs_nonneg (fρ wR), abs_nonneg (fρ wL * wL 1),
        abs_nonneg (fρ wR * wR 1), abs_nonneg (fE wL), abs_nonneg (fE wR)])
  have hT_sq : ‖(eulerResidualTransfer H wL wR).toEuclideanLin rL‖ ^ 2 =
      (a * rL 0) ^ 2 + (b * rL 0 + rL 1) ^ 2 + (c * rL 0 + rL 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [eulerResidualTransfer, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, a, b, c, fρ, fE]; ring
  have hrL_sq : ‖rL‖ ^ 2 = (rL 0) ^ 2 + (rL 1) ^ 2 + (rL 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  obtain ⟨hlow, hupp⟩ :=
    lowerTriangular3_equiv hρ₀ ha_ge habc_le.1 habc_le.2.1 habc_le.2.2 (x0 := rL 0) (x1 := rL 1)
      (x2 := rL 2)
  rw [← hT_sq, ← hrL_sq] at hlow hupp
  have fromSq : ∀ {x y K' : ℝ}, 0 ≤ x → 0 ≤ y → x ^ 2 ≤ K' * y ^ 2 → K' ≤ C ^ 2 → x ≤ C * y :=
    fun hx hy hxy hK' ↦ by
      have hsq := hxy.trans (mul_le_mul_of_nonneg_right hK' (sq_nonneg _))
      rw [← mul_pow] at hsq
      simpa only [abs_of_nonneg hx] using (abs_le_of_sq_le_sq' hsq (mul_nonneg hCpos.le hy)).2
  exact ⟨(inv_mul_le_iff₀ hCpos).mpr (fromSq (norm_nonneg _) (norm_nonneg _) hlow
      (by rw [← Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 4 * (ρ₀⁻¹ ^ 2 * (1 + M ^ 2) + 1))]
          exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2)),
    fromSq (norm_nonneg _) (norm_nonneg _) hupp
      (by rw [← Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 5 * (M ^ 2 + 1))]
          exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) 2)⟩

/-! ### Full Lagrangian–Eulerian mFT Wave-Sequence Equivalence -/

/-- Eulerian wave sequence obtained from a Lagrangian wave sequence $\Gamma$ at time $t$ under a
Wagner spatial coordinate map `yMap`, preserving levels, strengths, and families while setting
positions $y_j^p(t) = \mathrm{yMap}(x_j^p(t))$, speeds $a_j^E = \bar{u}_j + \bar{v}_j a_j^L$,
and identity preconditioners. -/
@[expose] noncomputable def eulerianWaveSeq (H : ThermodynamicEnthalpy) (Γ : WaveSequence 3)
    (yMap : ℝ → ℝ) (t : ℝ) : WaveSequence 3 where
  count := Γ.count
  waves j :=
    let γ := Γ.waves j
    { γ with
      speed := eulerSpeedOfLagrangian H γ.leftLevel γ.rightLevel γ.speed
      centerPos := yMap (γ.pos t)
      centerTime := t
      widthRate := (eulerSpatialLaw H).eigenval γ.family γ.rightLevel -
        (eulerSpatialLaw H).eigenval γ.family γ.leftLevel
      precond := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) }

@[simp] theorem eulerianWaveSeq_count (H : ThermodynamicEnthalpy) (Γ : WaveSequence 3)
    (yMap : ℝ → ℝ) (t : ℝ) : (eulerianWaveSeq H Γ yMap t).count = Γ.count := by rfl

theorem eulerianWaveSeq_wave_pos (H : ThermodynamicEnthalpy) (Γ : WaveSequence 3)
    (yMap : ℝ → ℝ) (t : ℝ) (j : Fin Γ.count) :
    ((eulerianWaveSeq H Γ yMap t).waves j).pos t = yMap ((Γ.waves j).pos t) := by
  simp [eulerianWaveSeq]

@[simp] theorem eulerianWaveSeq_variation (H : ThermodynamicEnthalpy) (Γ : WaveSequence 3)
    (yMap : ℝ → ℝ) (t : ℝ) : (eulerianWaveSeq H Γ yMap t).variation = Γ.variation := by
  simp only [WaveSequence.variation_def, eulerianWaveSeq]

/-- Strictly monotone coordinate maps preserve wave-front ordering. -/
theorem eulerianWaveSeq_monotone_pos_iff (H : ThermodynamicEnthalpy) (Γ : WaveSequence 3)
    {yMap : ℝ → ℝ} (hy : StrictMono yMap) (t : ℝ) :
    Monotone (fun j : Fin Γ.count ↦ (Γ.waves j).pos t) ↔
      Monotone (fun j : Fin (eulerianWaveSeq H Γ yMap t).count ↦
        ((eulerianWaveSeq H Γ yMap t).waves j).pos t) :=
  ⟨fun h _ _ hij ↦ by
    simpa only [eulerianWaveSeq, WaveFront.pos_apply, sub_self, mul_zero, add_zero] using
      hy.monotone (h hij),
   fun h i j hij ↦ hy.le_iff_le.mp <| by
    simpa only [eulerianWaveSeq, WaveFront.pos_apply, sub_self, mul_zero, add_zero] using h hij⟩

/-- Bijective level correspondence: pulling back the Eulerian wave-sequence realization along a
strictly monotone coordinate map `yMap` recovers the Lagrangian realization pointwise. -/
theorem waveSeqRealization_eulerianWaveSeq_comp (H : ThermodynamicEnthalpy)
    (uLeft : EuclideanSpace ℝ (Fin 3)) (Γ : WaveSequence 3)
    {yMap : ℝ → ℝ} (hy : StrictMono yMap) (t x : ℝ) :
    waveSeqRealization uLeft (eulerianWaveSeq H Γ yMap t) t (yMap x) =
      waveSeqRealization uLeft Γ t x := by
  rw [waveSeqRealization_def, waveSeqRealization_def]
  refine congrArg (uLeft + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  have hpos : ((eulerianWaveSeq H Γ yMap t).waves j).pos t = yMap ((Γ.waves j).pos t) :=
    eulerianWaveSeq_wave_pos H Γ yMap t j
  rw [hpos]; refine congrArg (· • _) ?_
  rcases lt_trichotomy x ((Γ.waves j).pos t) with h | h | h
  · rw [heavisideMidpoint_of_neg (sub_neg.mpr (hy h)), heavisideMidpoint_of_neg (sub_neg.mpr h)]
  · rw [h, sub_self, sub_self]
  · rw [heavisideMidpoint_of_pos (sub_pos.mpr (hy h)), heavisideMidpoint_of_pos (sub_pos.mpr h)]

/-- Total variation invariance between Lagrangian and Eulerian wave-sequence realizations under a
strictly monotone surjective Wagner coordinate map. -/
theorem eVariationOn_waveSeqRealization_eulerianWaveSeq (H : ThermodynamicEnthalpy)
    (uLeft : EuclideanSpace ℝ (Fin 3)) (Γ : WaveSequence 3)
    {yMap : ℝ → ℝ} (hy : StrictMono yMap) (hy_surj : Function.Surjective yMap) (t : ℝ) :
    eVariationOn (waveSeqRealization uLeft (eulerianWaveSeq H Γ yMap t) t) Set.univ =
      eVariationOn (waveSeqRealization uLeft Γ t) Set.univ := by
  have hcomp : waveSeqRealization uLeft Γ t =
      (waveSeqRealization uLeft (eulerianWaveSeq H Γ yMap t) t) ∘ yMap :=
    funext fun x ↦ (waveSeqRealization_eulerianWaveSeq_comp H uLeft Γ hy t x).symm
  rw [hcomp, eVariationOn.comp_eq_of_monotoneOn _ yMap (hy.monotone.monotoneOn Set.univ),
    Set.image_univ, hy_surj.range_eq]

/-- Uniform two-sided equivalence of summed jump residuals and residual measure total variations
between a Lagrangian wave sequence $\Gamma$ and `eulerianWaveSeq H Γ yMap t` on any compact
$K \subseteq \mathcal{U}$. -/
theorem eulerianWaveSeq_residual_equiv_on_compact (H : ThermodynamicEnthalpy)
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K) (hKsub : K ⊆ eulerDomain) :
    ∃ C > 0, ∀ (Γ : WaveSequence 3) (t : ℝ) (yMap : ℝ → ℝ),
      (∀ j : Fin Γ.count, (Γ.waves j).leftLevel ∈ K ∧ (Γ.waves j).rightLevel ∈ K) →
      let ΓE := eulerianWaveSeq H Γ yMap t
      let sumL := ∑ j : Fin Γ.count,
        ‖jumpResidualVec (eulerLagrangianLaw H).conserved (eulerLagrangianLaw H).flux
          (Γ.waves j).leftLevel (Γ.waves j).rightLevel (Γ.waves j).speed‖
      let sumE := ∑ j : Fin ΓE.count,
        ‖jumpResidualVec (eulerSpatialLaw H).conserved (eulerSpatialLaw H).flux
          (ΓE.waves j).leftLevel (ΓE.waves j).rightLevel (ΓE.waves j).speed‖
      (C⁻¹ * sumL ≤ sumE ∧ sumE ≤ C * sumL) ∧
      (Function.Injective (fun j : Fin Γ.count ↦ (Γ.waves j).pos t) →
        StrictMono yMap →
        (∀ j : Fin Γ.count,
          (Γ.waves j).precond = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) →
        C⁻¹ * (Γ.residual (eulerLagrangianLaw H) t).variation.real Set.univ ≤
          (ΓE.residual (eulerSpatialLaw H) t).variation.real Set.univ ∧
        (ΓE.residual (eulerSpatialLaw H) t).variation.real Set.univ ≤
          C * (Γ.residual (eulerLagrangianLaw H) t).variation.real Set.univ) := by
  obtain ⟨C, hCpos, hC⟩ := eulerJumpResidual_equiv_on_compact H hK hKsub
  refine ⟨C, hCpos, fun Γ t yMap hΓK ↦ ?_⟩
  intro ΓE sumL sumE
  have hsum : C⁻¹ * sumL ≤ sumE ∧ sumE ≤ C * sumL := by
    refine ⟨?_, ?_⟩ <;> (
      dsimp only [sumL, sumE, ΓE]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_)
    · simpa only [eulerianWaveSeq, jumpResidualVec_def] using
        (hC _ (hΓK j).1 _ (hΓK j).2 (Γ.waves j).speed).1
    · simpa only [eulerianWaveSeq, jumpResidualVec_def] using
        (hC _ (hΓK j).1 _ (hΓK j).2 (Γ.waves j).speed).2
  refine ⟨hsum, fun hinj hy hid ↦ ?_⟩
  have hinjE : Function.Injective (fun j : Fin ΓE.count ↦ (ΓE.waves j).pos t) := fun i j hij ↦ by
    have hi := eulerianWaveSeq_wave_pos H Γ yMap t i
    have hj := eulerianWaveSeq_wave_pos H Γ yMap t j
    exact hinj (hy.injective (hi.symm.trans (hij.trans hj)))
  rw [WaveSequence.residual_variation_of_injective (eulerLagrangianLaw H) Γ hinj,
    WaveSequence.residual_variation_of_injective (eulerSpatialLaw H) ΓE hinjE]
  have hidE : ∀ j : Fin ΓE.count,
      (ΓE.waves j).precond = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := fun _ ↦ rfl
  simpa only [WaveFront.vectorResidual_apply, hid, hidE, ContinuousLinearMap.id_apply] using hsum

/-! ### Full Lagrangian–Eulerian mFT Limit and Weak* Solution Equivalence -/

/-- Material-to-spatial Wagner coordinate map associated to a Lagrangian state profile $w$. -/
noncomputable def wagnerSpatialCoord (H : ThermodynamicEnthalpy)
    (w : ℝ → EuclideanSpace ℝ (Fin 3)) (x₀ y₀ : ℝ) : ℝ → ℝ :=
  materialToSpatial (fun z ↦ H.specificVolume (w z 0) (w z 2)) x₀ y₀

/-- Inverse spatial-to-material Wagner coordinate map associated to a Lagrangian profile $w$. -/
noncomputable def wagnerMaterialCoord (H : ThermodynamicEnthalpy)
    (w : ℝ → EuclideanSpace ℝ (Fin 3)) (x₀ y₀ : ℝ) : ℝ → ℝ :=
  Function.invFun (wagnerSpatialCoord H w x₀ y₀)

/-- Eulerian state profile $w^E(y) = w^L(x(y))$ obtained by pulling back along the inverse Wagner
coordinate map. -/
noncomputable def eulerianStateOfLagrangian (H : ThermodynamicEnthalpy)
    (w : ℝ → EuclideanSpace ℝ (Fin 3)) (x₀ y₀ : ℝ) : ℝ → EuclideanSpace ℝ (Fin 3) :=
  fun y ↦ w (wagnerMaterialCoord H w x₀ y₀ y)

private lemma compact_lipschitzOnWith {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {U K : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {f : EuclideanSpace ℝ (Fin 3) → E'} (hf : ContDiffOn ℝ 1 f U) :
    ∃ C : ℝ≥0, LipschitzOnWith C f K := by
  have hloc : LocallyLipschitzOn K f := fun x hx ↦ by
    obtain ⟨C, t, ht, hlip⟩ :=
      ((hf x (hKU hx)).contDiffAt (hU.mem_nhds (hKU hx))).exists_lipschitzOnWith
    exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hlip⟩
  exact hloc.exists_lipschitzOnWith_of_compact hK

private lemma bv_measurable {E' : Type*} [NormedAddCommGroup E'] [MeasurableSpace E']
    [BorelSpace E'] {f : ℝ → E'}
    (hbv : BoundedVariationOn f Set.univ) : Measurable f :=
  measurable_of_countable_not_continuousAt hbv.countable_not_continuousAt

private lemma specificVolume_compact_bounds (H : ThermodynamicEnthalpy)
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K) (hne : K.Nonempty)
    (hKsub : K ⊆ eulerDomain) :
    ∃ (vMin vMax : ℝ) (Lv Lρ : ℝ≥0), 0 < vMin ∧
      (∀ w ∈ K, vMin ≤ H.specificVolume (w 0) (w 2) ∧ H.specificVolume (w 0) (w 2) ≤ vMax) ∧
      LipschitzOnWith Lv (fun w : EuclideanSpace ℝ (Fin 3) ↦ H.specificVolume (w 0) (w 2)) K ∧
      LipschitzOnWith Lρ (fun w : EuclideanSpace ℝ (Fin 3) ↦ H.density (w 0) (w 2)) K := by
  have hcdv : ContDiffOn ℝ 1 (fun w : EuclideanSpace ℝ (Fin 3) ↦ H.specificVolume (w 0) (w 2))
      eulerDomain := (H.contDiffOn_specificVolume.of_le (by norm_num)).comp
        (psProj.contDiff (n := 1)).contDiffOn mapsTo_psProj
  have hcdρ : ContDiffOn ℝ 1 (fun w : EuclideanSpace ℝ (Fin 3) ↦ H.density (w 0) (w 2))
      eulerDomain := (H.contDiffOn_density.of_le (by norm_num)).comp
        (psProj.contDiff (n := 1)).contDiffOn mapsTo_psProj
  obtain ⟨Lv, hLv⟩ := compact_lipschitzOnWith isOpen_eulerDomain hK hKsub hcdv
  obtain ⟨Lρ, hLρ⟩ := compact_lipschitzOnWith isOpen_eulerDomain hK hKsub hcdρ
  obtain ⟨wMin, hwMinK, hmin⟩ := hK.exists_isMinOn hne (hcdv.continuousOn.mono hKsub)
  obtain ⟨wMax, _, hmax⟩ := hK.exists_isMaxOn hne (hcdv.continuousOn.mono hKsub)
  exact ⟨H.specificVolume (wMin 0) (wMin 2), H.specificVolume (wMax 0) (wMax 2), Lv, Lρ,
    H.specificVolume_pos (hKsub hwMinK) (wMin 2),
    fun w hw ↦ ⟨isMinOn_iff.mp hmin w hw, isMaxOn_iff.mp hmax w hw⟩, hLv, hLρ⟩

private structure WagnerInvData (v : ℝ → ℝ) (x₀ y₀ m M : ℝ) (hm : 0 < m) (hM : 0 ≤ M) where
  antiY : AntilipschitzWith ⟨m⁻¹, inv_nonneg.mpr hm.le⟩ (materialToSpatial v x₀ y₀)
  leftInv : ∀ x, Function.invFun (materialToSpatial v x₀ y₀) (materialToSpatial v x₀ y₀ x) = x
  rightInv : ∀ y, materialToSpatial v x₀ y₀ (Function.invFun (materialToSpatial v x₀ y₀) y) = y
  lipX : LipschitzWith ⟨m⁻¹, inv_nonneg.mpr hm.le⟩ (Function.invFun (materialToSpatial v x₀ y₀))
  antiX : AntilipschitzWith ⟨M, hM⟩ (Function.invFun (materialToSpatial v x₀ y₀))
  strictX : StrictMono (Function.invFun (materialToSpatial v x₀ y₀))
  surjX : Function.Surjective (Function.invFun (materialToSpatial v x₀ y₀))

private lemma mkWagnerInvData {v : ℝ → ℝ} (hbv : BoundedVariationOn v Set.univ)
    {m M : ℝ} (hm : 0 < m) (hbounds : ∀ x, m ≤ v x ∧ v x ≤ M) (x₀ y₀ : ℝ) :
    WagnerInvData v x₀ y₀ m M hm (le_trans hm.le (hbounds 0).1 |>.trans (hbounds 0).2) := by
  obtain ⟨hlip, hanti, hstrict, hsurj⟩ :=
    wagnerCoord_biLipschitz_of_boundedVariationOn hbv hm hbounds x₀ y₀
  have hleft := Function.leftInverse_invFun hstrict.injective
  have hright : ∀ y, spatialToMaterial v x₀ y₀ (Function.invFun (materialToSpatial v x₀ y₀) y) =
    y :=
    Function.rightInverse_invFun hsurj
  refine ⟨hanti, hleft, hright,
    lipschitzWith_iff_dist_le_mul.mpr fun y₁ y₂ ↦ ?_,
    antilipschitzWith_iff_le_mul_dist.mpr fun y₁ y₂ ↦ ?_,
    fun y₁ y₂ hlt ↦ hstrict.lt_iff_lt.mp <| by simpa only [hright] using hlt,
    fun x ↦ ⟨materialToSpatial v x₀ y₀ x, hleft x⟩⟩
  · simpa only [hright] using antilipschitzWith_iff_le_mul_dist.mp hanti
      (Function.invFun (materialToSpatial v x₀ y₀) y₁)
      (Function.invFun (materialToSpatial v x₀ y₀) y₂)
  · simpa only [hright] using lipschitzWith_iff_dist_le_mul.mp hlip
      (Function.invFun (materialToSpatial v x₀ y₀) y₁)
      (Function.invFun (materialToSpatial v x₀ y₀) y₂)

private lemma wagnerInv_mapsTo {v : ℝ → ℝ} {x₀ y₀ m M : ℝ} {hm : 0 < m} {hM : 0 ≤ M}
    (d : WagnerInvData v x₀ y₀ m M hm hM) (R_y : ℝ) {y : ℝ} (hy : y ∈ Icc (-R_y) R_y) :
    Function.invFun (materialToSpatial v x₀ y₀) y ∈
      Icc (-(|x₀| + m⁻¹ * (max R_y 0 + |y₀|))) (|x₀| + m⁻¹ * (max R_y 0 + |y₀|)) := by
  have h0 : Function.invFun (materialToSpatial v x₀ y₀) y₀ = x₀ := by
    simpa [materialToSpatial] using d.leftInv x₀
  have hd := lipschitzWith_iff_dist_le_mul.mp d.lipX y y₀
  rw [h0, Real.dist_eq, Real.dist_eq] at hd
  change |Function.invFun (materialToSpatial v x₀ y₀) y - x₀| ≤ m⁻¹ * |y - y₀| at hd
  have hyM : |y| ≤ max R_y 0 :=
    abs_le.mpr ⟨by linarith [hy.1, le_max_left R_y 0], hy.2.trans (le_max_left R_y 0)⟩
  have h2 := mul_le_mul_of_nonneg_left
    ((abs_sub y y₀).trans (by linarith : |y| + |y₀| ≤ max R_y 0 + |y₀|)) (inv_nonneg.mpr hm.le)
  have htri := abs_add_le (Function.invFun (materialToSpatial v x₀ y₀) y - x₀) x₀
  rw [sub_add_cancel] at htri; exact abs_le.mp (by linarith)

private lemma hausdorff_pullback_integral_le {xMap g : ℝ → ℝ} {L : ℝ≥0}
    (hx_anti : AntilipschitzWith L xMap) (hx_cont : Continuous xMap)
    (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x) {M R : ℝ}
    (hmaps : ∀ y ∈ Icc (-M) M, xMap y ∈ Icc (-R) R) (hg_int : IntegrableOn g (Icc (-R) R) volume) :
    ∫ y in Icc (-M) M, g (xMap y) ≤ (L : ℝ) * ∫ x in Icc (-R) R, g x := by
  have hmap : Measure.map xMap volume ≤ (L : ℝ≥0∞) • volume := Measure.le_iff.mpr fun s hs ↦ by
    rw [Measure.map_apply hx_cont.measurable hs, smul_apply, smul_eq_mul, ← hausdorffMeasure_real]
    simpa only [ENNReal.rpow_one] using hx_anti.hausdorffMeasure_preimage_le zero_le_one s
  have hlint : ∫⁻ y in Icc (-M) M, ENNReal.ofReal (g (xMap y)) ∂volume ≤
      (L : ℝ≥0∞) * ∫⁻ x in Icc (-R) R, ENNReal.ofReal (g x) ∂volume := by
    rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc]
    refine (lintegral_mono fun y ↦ ?_).trans <|
      (lintegral_map ((ENNReal.measurable_ofReal.comp hg_meas).indicator measurableSet_Icc)
        hx_cont.measurable).symm.trans_le <|
        (lintegral_mono' hmap le_rfl).trans_eq (lintegral_smul_measure _ _)
    by_cases hy : y ∈ Icc (-M) M
    · rw [indicator_of_mem hy, indicator_of_mem (hmaps y hy)]; rfl
    · rw [indicator_of_notMem hy]; exact zero_le
  have hfin : (∫⁻ x in Icc (-R) R, ENNReal.ofReal (g x) ∂volume) ≠ ⊤ := by
    rw [show (fun x ↦ ENNReal.ofReal (g x)) = fun x ↦ ‖g x‖ₑ from
      funext fun x ↦ (Real.eNorm_eq_ofReal (hg_nn x)).symm]; exact hg_int.2.ne
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ hg_nn _)
        (hg_meas.comp hx_cont.measurable).aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ hg_nn _)
        hg_meas.aestronglyMeasurable]
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin) hlint).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.coe_toReal])

private lemma integrableOn_norm_sub_of_bdd {E' : Type*} [NormedAddCommGroup E'] [MeasurableSpace E']
    [BorelSpace E'] [SecondCountableTopology E'] {f g : ℝ → E'} {B M : ℝ}
    (hf : Measurable f) (hg : Measurable g) (hfB : ∀ x, ‖f x‖ ≤ B) (hgB : ∀ x, ‖g x‖ ≤ B) :
    IntegrableOn (fun x ↦ ‖f x - g x‖) (Icc (-M) M) volume :=
  IntegrableOn.of_bound measure_Icc_lt_top (hf.sub hg).norm.aestronglyMeasurable (2 * B) <|
    Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (by linarith [hfB x, hgB x])

private lemma wagnerMaterialCoord_eq_spatialToMaterial (H : ThermodynamicEnthalpy)
    {K : Set (EuclideanSpace ℝ (Fin 3))} {vMin vMax : ℝ} {Lv Lρ : ℝ≥0} (hvMin : 0 < vMin)
    (hvBds : ∀ w ∈ K, vMin ≤ H.specificVolume (w 0) (w 2) ∧ H.specificVolume (w 0) (w 2) ≤ vMax)
    (hLv : LipschitzOnWith Lv (fun w : EuclideanSpace ℝ (Fin 3) ↦ H.specificVolume (w 0) (w 2)) K)
    (hLρ : LipschitzOnWith Lρ (fun w : EuclideanSpace ℝ (Fin 3) ↦ H.density (w 0) (w 2)) K)
    {w : ℝ → EuclideanSpace ℝ (Fin 3)} (hwK : ∀ x, w x ∈ K)
    (hwbv : BoundedVariationOn w Set.univ) (x₀ y₀ y : ℝ) :
    let wE := eulerianStateOfLagrangian H w x₀ y₀
    eVariationOn wE Set.univ = eVariationOn w Set.univ ∧
    wagnerMaterialCoord H w x₀ y₀ y =
      spatialToMaterial (fun z ↦ H.density (wE z 0) (wE z 2)) y₀ x₀ y := by
  intro wE
  have hbv_v : BoundedVariationOn (fun z ↦ H.specificVolume (w z 0) (w z 2)) Set.univ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hwbv)
      (hLv.comp_eVariationOn_le fun z _ ↦ hwK z)
  have d := mkWagnerInvData hbv_v hvMin (fun z ↦ hvBds (w z) (hwK z)) x₀ y₀
  have hvar : eVariationOn wE Set.univ = eVariationOn w Set.univ := by
    have h := eVariationOn.comp_eq_of_monotoneOn (t := Set.univ) w (wagnerMaterialCoord H w x₀ y₀)
      (d.strictX.monotone.monotoneOn Set.univ)
    rw [Set.image_univ] at h
    exact h.trans (congrArg (eVariationOn w) d.surjX.range_eq)
  have hbv_ρ : BoundedVariationOn (fun z ↦ H.density (wE z 0) (wE z 2)) Set.univ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (hvar.symm ▸ hwbv))
      (hLρ.comp_eVariationOn_le fun z _ ↦ hwK _)
  have hinv := spatialToMaterial_materialToSpatial hbv_ρ hbv_v hvMin
    (fun z ↦ hvBds (w z) (hwK z)) (x₀ := x₀) (y₀ := y₀) (fun z ↦ by
      dsimp only [wE, eulerianStateOfLagrangian, wagnerMaterialCoord, wagnerSpatialCoord]
      rw [d.leftInv z, ThermodynamicEnthalpy.density_def]) (wagnerMaterialCoord H w x₀ y₀ y)
  refine ⟨hvar, ?_⟩
  simpa only [wagnerMaterialCoord, wagnerSpatialCoord, d.rightInv y] using hinv.symm

/-- Equivalence of uniform $BV$ bounds, Wagner coordinate homeomorphisms, locally uniform
coordinate convergence, and $L^1_{\mathrm{loc}}$ limits between Lagrangian and Eulerian states on
any compact $K \subseteq \mathcal{U}$. -/
theorem wagner_bv_and_limit_equiv (H : ThermodynamicEnthalpy)
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K) (hKsub : K ⊆ eulerDomain)
    {V : ℝ≥0} (x₀ y₀ : ℝ)
    {U_L : ℕ → ℝ → EuclideanSpace ℝ (Fin 3)} {u_L : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hU_K : ∀ n x, U_L n x ∈ K) (hu_K : ∀ x, u_L x ∈ K)
    (hU_bv : ∀ n, eVariationOn (U_L n) Set.univ ≤ V)
    (hu_bv : eVariationOn u_L Set.univ ≤ V)
    (hU_L1 : ∀ M : ℝ, Tendsto (fun n ↦ ∫ x in Icc (-M) M, ‖U_L n x - u_L x‖) atTop (𝓝 0)) :
    let y_n := fun n ↦ wagnerSpatialCoord H (U_L n) x₀ y₀
    let yLim := wagnerSpatialCoord H u_L x₀ y₀
    let x_n := fun n ↦ wagnerMaterialCoord H (U_L n) x₀ y₀
    let xLim := wagnerMaterialCoord H u_L x₀ y₀
    let U_E := fun n ↦ eulerianStateOfLagrangian H (U_L n) x₀ y₀
    let u_E := eulerianStateOfLagrangian H u_L x₀ y₀
    (∀ n, eVariationOn (U_E n) Set.univ = eVariationOn (U_L n) Set.univ) ∧
    (eVariationOn u_E Set.univ = eVariationOn u_L Set.univ) ∧
    (∀ n y, x_n n y = spatialToMaterial
      (fun z ↦ H.density (U_E n z 0) (U_E n z 2)) y₀ x₀ y) ∧
    (∀ y, xLim y = spatialToMaterial (fun z ↦ H.density (u_E z 0) (u_E z 2)) y₀ x₀ y) ∧
    (∀ R : ℝ, TendstoUniformlyOn y_n yLim atTop (Icc (-R) R)) ∧
    (∀ M : ℝ, TendstoUniformlyOn x_n xLim atTop (Icc (-M) M)) ∧
    (∀ M : ℝ, Tendsto (fun n ↦ ∫ y in Icc (-M) M, ‖U_E n y - u_E y‖) atTop (𝓝 0)) := by
  intro y_n yLim x_n xLim U_E u_E
  obtain ⟨vMin, vMax, Lv, Lρ, hvMin, hvBds, hLv, hLρ⟩ :=
    specificVolume_compact_bounds H hK ⟨u_L 0, hu_K 0⟩ hKsub
  obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
  let v_n := fun n z ↦ H.specificVolume (U_L n z 0) (U_L n z 2)
  let vLim := fun z ↦ H.specificVolume (u_L z 0) (u_L z 2)
  have hU_bv' : ∀ n, BoundedVariationOn (U_L n) Set.univ :=
    fun n ↦ ne_top_of_le_ne_top ENNReal.coe_ne_top (hU_bv n)
  have hu_bv' : BoundedVariationOn u_L Set.univ := ne_top_of_le_ne_top ENNReal.coe_ne_top hu_bv
  have hv_n_bv : ∀ n, BoundedVariationOn (v_n n) Set.univ := fun n ↦
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (hU_bv' n))
      (hLv.comp_eVariationOn_le fun z _ ↦ hU_K n z)
  have hvLim_bv : BoundedVariationOn vLim Set.univ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hu_bv')
      (hLv.comp_eVariationOn_le fun z _ ↦ hu_K z)
  have dn := fun n ↦ mkWagnerInvData (hv_n_bv n) hvMin (fun z ↦ hvBds (U_L n z) (hU_K n z)) x₀ y₀
  have dL := mkWagnerInvData hvLim_bv hvMin (fun z ↦ hvBds (u_L z) (hu_K z)) x₀ y₀
  have hpair_n := fun n y ↦
    wagnerMaterialCoord_eq_spatialToMaterial H hvMin hvBds hLv hLρ (hU_K n) (hU_bv' n) x₀ y₀ y
  have hpair_L := fun y ↦
    wagnerMaterialCoord_eq_spatialToMaterial H hvMin hvBds hLv hLρ hu_K hu_bv' x₀ y₀ y
  have hy_unif : ∀ R : ℝ, TendstoUniformlyOn y_n yLim atTop (Icc (-R) R) := fun R ↦ by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    let R' : ℝ := max (max R 0) |x₀|
    have hR'_ge : R ≤ R' := (le_max_left R 0).trans (le_max_left _ _)
    have hL1_R' := (hU_L1 R').const_mul (Lv : ℝ); rw [mul_zero] at hL1_R'
    filter_upwards [Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hL1_R' ε hε)]
      with n hn x hx
    have hnn : 0 ≤ (Lv : ℝ) * ∫ z in Icc (-R') R', ‖U_L n z - u_L z‖ :=
      mul_nonneg Lv.2 (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hn
    have hsub : yLim x - y_n n x = ∫ z in x₀..x, (vLim z - v_n n z) := by
      dsimp only [yLim, y_n, wagnerSpatialCoord, materialToSpatial, vLim, v_n]
      rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
        (intervalIntegrable_of_boundedVariationOn hvLim_bv x₀ x)
        (intervalIntegrable_of_boundedVariationOn (hv_n_bv n) x₀ x)]
    have hsubI : uIoc x₀ x ⊆ Icc (-R') R' := fun z hz ↦ by
      have hz' := uIoc_subset_uIcc hz; rw [uIcc_eq_union] at hz'
      rcases hz' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨(by linarith [neg_abs_le x₀, le_max_right (max R 0) |x₀|] : -R' ≤ x₀).trans h1,
          h2.trans (hx.2.trans hR'_ge)⟩
      · exact ⟨(by linarith [hx.1] : -R' ≤ x).trans h1,
          h2.trans ((le_abs_self x₀).trans (le_max_right _ _))⟩
    have hint_v := integrableOn_norm_sub_of_bdd (bv_measurable hvLim_bv) (bv_measurable (hv_n_bv n))
      (fun z ↦ by
        rw [Real.norm_of_nonneg (hvMin.le.trans (hvBds _ (hu_K z)).1)]; exact (hvBds _ (hu_K z)).2)
      (fun z ↦ by
        rw [Real.norm_of_nonneg (hvMin.le.trans (hvBds _ (hU_K n z)).1)]
        exact (hvBds _ (hU_K n z)).2) (M := R')
    have hint_u := integrableOn_norm_sub_of_bdd (bv_measurable (hU_bv' n)) (bv_measurable hu_bv')
      (fun z ↦ hB _ (hU_K n z)) (fun z ↦ hB _ (hu_K z)) (M := R')
    rw [Real.dist_eq]
    refine ((by rw [hsub]; simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm_uIoc (f := fun z ↦ vLim z - v_n n z) :
        |yLim x - y_n n x| ≤ ∫ z in uIoc x₀ x, |vLim z - v_n n z|).trans ?_).trans_lt hn
    rw [← MeasureTheory.integral_const_mul]
    refine (setIntegral_mono_set hint_v (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Eventually.of_forall fun _ hz ↦ hsubI hz)).trans (setIntegral_mono_on hint_v
        (hint_u.const_mul _) measurableSet_Icc fun z _ ↦ ?_)
    have hlip := hLv.dist_le_mul (u_L z) (hu_K z) (U_L n z) (hU_K n z)
    rwa [Real.dist_eq, dist_eq_norm, norm_sub_rev] at hlip
  have hx_unif : ∀ M : ℝ, TendstoUniformlyOn x_n xLim atTop (Icc (-M) M) := fun M ↦ by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp
      (hy_unif (|x₀| + vMin⁻¹ * (max M 0 + |y₀|))) (vMin * ε) (mul_pos hvMin hε)] with n hn y hy
    have hanti : dist (xLim y) (x_n n y) ≤ vMin⁻¹ * dist (y_n n (xLim y)) (y_n n (x_n n y)) :=
      antilipschitzWith_iff_le_mul_dist.mp (dn n).antiY (xLim y) (x_n n y)
    have hyn : y_n n (x_n n y) = y := (dn n).rightInv y
    have hyl : yLim (xLim y) = y := dL.rightInv y
    have hy_lt := hn (xLim y) (wagnerInv_mapsTo dL M hy); rw [dist_comm] at hy_lt
    calc dist (xLim y) (x_n n y)
        ≤ vMin⁻¹ * dist (y_n n (xLim y)) (yLim (xLim y)) := by
          rw [hyn] at hanti; exact hanti.trans_eq (by rw [hyl])
      _ < vMin⁻¹ * (vMin * ε) := by gcongr
      _ = ε := by field_simp [hvMin.ne']
  have hUE_L1 : ∀ M : ℝ, Tendsto (fun n ↦ ∫ y in Icc (-M) M, ‖U_E n y - u_E y‖) atTop (𝓝 0) :=
    fun M ↦ by
    let R := |x₀| + vMin⁻¹ * (max M 0 + |y₀|)
    have hterm1 : Tendsto (fun n ↦ ∫ y in Icc (-M) M, ‖U_L n (x_n n y) - u_L (x_n n y)‖)
        atTop (𝓝 0) :=
      squeeze_zero (g := fun n ↦ vMax * ∫ x in Icc (-R) R, ‖U_L n x - u_L x‖)
        (fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _)
        (fun n ↦ hausdorff_pullback_integral_le (g := fun x ↦ ‖U_L n x - u_L x‖)
          (dn n).antiX (dn n).lipX.continuous
          ((bv_measurable (hU_bv' n)).sub (bv_measurable hu_bv')).norm (fun _ ↦ norm_nonneg _)
          (fun y hy ↦ wagnerInv_mapsTo (dn n) M hy)
          (integrableOn_norm_sub_of_bdd (bv_measurable (hU_bv' n)) (bv_measurable hu_bv')
            (fun z ↦ hB _ (hU_K n z)) (fun z ↦ hB _ (hu_K z))))
        (by simpa only [mul_zero] using (hU_L1 R).const_mul vMax)
    have hterm2 : Tendsto (fun n ↦ ∫ y in Icc (-M) M, ‖u_L (x_n n y) - u_L (xLim y)‖)
        atTop (𝓝 0) := by
      rw [← (by simp : ∫ _ in Icc (-M) M, (0 : ℝ) = 0)]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * B)
        (fun n ↦ (((bv_measurable hu_bv').comp (dn n).lipX.continuous.measurable).sub
          ((bv_measurable hu_bv').comp dL.lipX.continuous.measurable)).norm.aestronglyMeasurable)
        (integrableOn_const measure_Icc_lt_top.ne)
        (fun n ↦ Eventually.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact (norm_sub_le _ _).trans (by linarith [hB _ (hu_K (x_n n y)), hB _ (hu_K (xLim y))]))
        ?_
      have hres : (volume.restrict (Icc (-M) M)) (xLim ⁻¹' {z | ¬ ContinuousAt u_L z}) = 0 := by
        rw [Measure.restrict_apply' measurableSet_Icc]
        exact measure_mono_null inter_subset_left
          ((hu_bv'.countable_not_continuousAt.preimage dL.strictX.injective).measure_zero volume)
      filter_upwards [compl_mem_ae_iff.mpr hres, ae_restrict_mem measurableSet_Icc] with y hy hyI
      simpa only [Function.comp_def, sub_self, norm_zero] using
        (((not_not.mp hy).tendsto.comp ((hx_unif M).tendsto_at hyI)).sub
          (tendsto_const_nhds (x := u_L (xLim y)))).norm
    refine squeeze_zero (fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (by simpa only [add_zero] using hterm1.add hterm2)
    have hmU : Measurable (fun y ↦ U_L n (x_n n y)) :=
      (bv_measurable (hU_bv' n)).comp (dn n).lipX.continuous.measurable
    have hmu_n : Measurable (fun y ↦ u_L (x_n n y)) :=
      (bv_measurable hu_bv').comp (dn n).lipX.continuous.measurable
    have hmu_L : Measurable (fun y ↦ u_L (xLim y)) :=
      (bv_measurable hu_bv').comp dL.lipX.continuous.measurable
    have h1 := integrableOn_norm_sub_of_bdd hmU hmu_n (fun _ ↦ hB _ (hU_K n _))
      (fun _ ↦ hB _ (hu_K _)) (M := M)
    have h2 := integrableOn_norm_sub_of_bdd hmu_n hmu_L (fun _ ↦ hB _ (hu_K _))
      (fun _ ↦ hB _ (hu_K _)) (M := M)
    have hE := integrableOn_norm_sub_of_bdd hmU hmu_L (fun _ ↦ hB _ (hU_K n _))
      (fun _ ↦ hB _ (hu_K _)) (M := M)
    rw [← MeasureTheory.integral_add h1 h2]
    exact setIntegral_mono_on hE (h1.add h2) measurableSet_Icc
      fun _ _ ↦ norm_sub_le_norm_sub_add_norm_sub _ _ _
  exact ⟨fun n ↦ (hpair_n n 0).1, (hpair_L 0).1, fun n y ↦ (hpair_n n y).2,
    fun y ↦ (hpair_L y).2, hy_unif, hx_unif, hUE_L1⟩

private lemma integrable_inner_comp_of_bv {K : Set (EuclideanSpace ℝ (Fin 3))}
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {LF : ℝ≥0} {BF : ℝ}
    (hLF : LipschitzOnWith LF F K) (hBF : ∀ w ∈ K, ‖F w‖ ≤ BF)
    {w : ℝ → EuclideanSpace ℝ (Fin 3)} (hwK : ∀ y, w y ∈ K) (hwbv : BoundedVariationOn w Set.univ)
    {ψ : ℝ → EuclideanSpace ℝ (Fin 3)} (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ) :
    Integrable (fun y ↦ ⟪F (w y), ψ y⟫) volume :=
  ((hψ.integrable_of_hasCompactSupport hcψ).norm.const_mul BF).mono'
    ((bv_measurable (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hwbv)
      (hLF.comp_eVariationOn_le fun y _ ↦ hwK y))).aestronglyMeasurable.inner
      hψ.aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hBF _ (hwK y)) (norm_nonneg _)))

private lemma integral_inner_comp_tendsto {K : Set (EuclideanSpace ℝ (Fin 3))}
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {LF : ℝ≥0} {BF : ℝ}
    (hLF : LipschitzOnWith LF F K) (hBF : ∀ w ∈ K, ‖F w‖ ≤ BF)
    {U : ℕ → ℝ → EuclideanSpace ℝ (Fin 3)} {u : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hUK : ∀ n y, U n y ∈ K) (huK : ∀ y, u y ∈ K)
    (hUbv : ∀ n, BoundedVariationOn (U n) Set.univ) (hubv : BoundedVariationOn u Set.univ)
    (hL1 : ∀ M : ℝ, Tendsto (fun n ↦ ∫ y in Icc (-M) M, ‖U n y - u y‖) atTop (𝓝 0))
    {ψ : ℝ → EuclideanSpace ℝ (Fin 3)} (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ) :
    Tendsto (fun n ↦ ∫ y, ⟪F (U n y), ψ y⟫) atTop (𝓝 (∫ y, ⟪F (u y), ψ y⟫)) := by
  obtain ⟨R₀, hR₀⟩ := hcψ.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let M : ℝ := max R₀ 1
  obtain ⟨Mψ, hMψ⟩ := hψ.bounded_above_of_compact_support hcψ
  have hint_U := fun n ↦ integrable_inner_comp_of_bv hLF hBF (hUK n) (hUbv n) hψ hcψ
  have hint_u := integrable_inner_comp_of_bv hLF hBF huK hubv hψ hcψ
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa only [mul_zero] using (hL1 M).const_mul ((LF : ℝ) * Mψ))
  rw [← MeasureTheory.integral_sub (hint_U n) hint_u,
    show (fun y ↦ ⟪F (U n y), ψ y⟫ - ⟪F (u y), ψ y⟫) =
        (Icc (-M) M).indicator (fun y ↦ ⟪F (U n y) - F (u y), ψ y⟫) from funext fun y ↦ by
      rw [← inner_sub_left]; by_cases hy : y ∈ Icc (-M) M
      · rw [indicator_of_mem hy]
      · rw [indicator_of_notMem hy,
          image_eq_zero_of_notMem_tsupport (f := ψ) (x := y) fun hy' ↦ hy <| by
            have h1 := abs_le.mp (by simpa [Real.dist_eq] using hR₀ hy')
            exact ⟨by linarith [h1.1, le_max_left R₀ 1], by linarith [h1.2, le_max_left R₀ 1]⟩,
          inner_zero_right],
    MeasureTheory.integral_indicator measurableSet_Icc]
  have hint_diff : IntegrableOn (fun y ↦ ‖U n y - u y‖) (Icc (-M) M) volume :=
    (integrableOn_Icc_of_boundedVariationOn (by dsimp [M]; linarith [le_max_right R₀ 1])
      (((hUbv n).mono (subset_univ _)).sub (hubv.mono (subset_univ _)))).norm
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  rw [← MeasureTheory.integral_const_mul]
  refine setIntegral_mono_on (IntegrableOn.congr_fun ((hint_U n).sub hint_u).integrableOn.norm
      (fun y _ ↦ by simp [inner_sub_left]) measurableSet_Icc)
    (hint_diff.const_mul _) measurableSet_Icc fun y _ ↦ ?_
  have hlip := hLF.dist_le_mul (U n y) (hUK n y) (u y) (huK y)
  rw [dist_eq_norm, dist_eq_norm] at hlip; rw [Real.norm_eq_abs]
  exact ((abs_real_inner_le_norm _ _).trans (mul_le_mul hlip (hMψ y) (norm_nonneg _)
    (mul_nonneg LF.2 (norm_nonneg _)))).trans_eq (by ring)

private noncomputable def smoothAvg {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (h : ℝ) (φ : ℝ → E') (x : ℝ) : E' := h⁻¹ • ∫ y in x..(x + h), φ y

private lemma intervalIntegrable_fluxDerivPair_of_c1_meas {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [CompleteSpace E'] [FiniteDimensional ℝ E']
    {T : ℝ} {Vf : ℝ≥0} {g : ℝ → ℝ → E'} (hVf : ∀ s ∈ Icc 0 T, eVariationOn (g s) Set.univ ≤ Vf)
    (hmeas : ∀ t ∈ Icc 0 T, ∀ ψ : ℝ → E', ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      AEStronglyMeasurable (fun s ↦ ∫ y, ⟪g s y, deriv ψ y⟫) (volume.restrict (Icc 0 t)))
    {t : ℝ} (ht : t ∈ Icc 0 T) (ht0 : 0 ≤ t) {φ : ℝ → E'}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ) :
    IntervalIntegrable (fun s ↦ fluxDerivPair (g s) φ) volume 0 t := by
  let r : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hr_pos : ∀ k, 0 < r k := fun k ↦ inv_pos.mpr (by positivity)
  have hcd : ∀ k, ContDiff ℝ 1 (smoothAvg (r k) φ) := fun k ↦ by
    have hd : ∀ x, HasDerivAt (smoothAvg (r k) φ) ((r k)⁻¹ • (φ (x + r k) - φ x)) x := fun x ↦ by
      have h1 : HasDerivAt (fun z ↦ ∫ y in (0 : ℝ)..(z + r k), φ y) (φ (x + r k)) x := by
        simpa only [Function.comp_def, id_eq, one_smul] using
          (intervalIntegral.integral_hasDerivAt_right (a := 0) (b := x + r k)
            (hφ.intervalIntegrable _ _) hφ.stronglyMeasurable.stronglyMeasurableAtFilter
            hφ.continuousAt).scomp x ((hasDerivAt_id x).add_const (r k))
      have h2 := intervalIntegral.integral_hasDerivAt_right (a := 0) (b := x)
        (hφ.intervalIntegrable _ _) hφ.stronglyMeasurable.stronglyMeasurableAtFilter hφ.continuousAt
      have heq : ((fun z ↦ ∫ y in (0 : ℝ)..(z + r k), φ y) - fun z ↦ ∫ y in (0 : ℝ)..z, φ y) =
          fun z ↦ ∫ y in z..(z + r k), φ y := funext fun z ↦
        (Pi.sub_apply _ _ z).trans <| intervalIntegral.integral_interval_sub_left
          (hφ.intervalIntegrable _ _) (hφ.intervalIntegrable _ _)
      exact (heq ▸ (h1.sub h2)).const_smul (r k)⁻¹
    exact contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hd x).differentiableAt,
      (show deriv (smoothAvg (r k) φ) = fun x ↦ (r k)⁻¹ • (φ (x + r k) - φ x) from
        funext fun x ↦ (hd x).deriv) ▸
      continuous_const.smul ((hφ.comp (continuous_id.add continuous_const)).sub hφ)⟩
  have hcs : ∀ k, HasCompactSupport (smoothAvg (r k) φ) := fun k ↦ by
    obtain ⟨R, hR⟩ := hcφ.isCompact.isBounded.subset_closedBall (0 : ℝ)
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(max R 0 + 1)) (b := max R 0 + 1)) fun x hx ↦ by
        by_contra hxK; refine hx ?_
        rw [smoothAvg, intervalIntegral.integral_of_le (by linarith [hr_pos k]),
          setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦
            image_eq_zero_of_notMem_tsupport fun hy' ↦ hxK ⟨?_, ?_⟩, smul_zero]
        · have hyR := abs_le.mp (by simpa [Real.dist_eq] using hR hy')
          have hr1 : r k ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
          linarith [hy.2, hyR.1, le_max_left R 0]
        · have hyR := abs_le.mp (by simpa [Real.dist_eq] using hR hy')
          linarith [hy.1, hyR.2, le_max_left R 0]
  have hunif : TendstoUniformly (fun k x ↦ smoothAvg (r k) φ x) φ atTop := by
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp
      (hcφ.uniformContinuous_of_continuous hφ) (ε / 2) (by positivity)
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt δ⁻¹
    refine Filter.eventually_atTop.mpr ⟨K₀, fun k hk x ↦ ?_⟩
    have hrδ : r k < δ := (inv_lt_comm₀ hδ (by positivity)).mp
      (hK₀.trans_le (by exact_mod_cast Nat.le_succ_of_le hk))
    rw [dist_comm, dist_eq_norm, smoothAvg, show φ x = (r k)⁻¹ • ∫ _ in x..(x + r k), φ x by
        rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_smul,
          inv_mul_cancel₀ (hr_pos k).ne', one_smul],
      ← smul_sub, ← intervalIntegral.integral_sub (hφ.intervalIntegrable _ _)
        intervalIntegrable_const, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hr_pos k).le)]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := x + r k)
      (C := ε / 2) fun y hy ↦ by
        rw [uIoc_of_le (by linarith [hr_pos k])] at hy
        exact (dist_eq_norm (φ y) (φ x) ▸ huc (by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]; linarith [hy.2])).le
    rw [add_sub_cancel_left, abs_of_pos (hr_pos k)] at hbd
    exact (mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr (hr_pos k).le)).trans_lt <| by
      rw [← mul_assoc, inv_mul_eq_div, div_mul_cancel₀ _ (hr_pos k).ne']; linarith
  have hpair_bd : ∀ {s : ℝ} (hsT : s ∈ Icc 0 T) (hbv : BoundedVariationOn (g s) Set.univ)
      {ψ : ℝ → E'} (C : ℝ) (hC : ∀ x, ‖ψ x‖ ≤ C), ‖measurePair hbv.vectorMeasure ψ‖ ≤ C * Vf :=
    fun {s} hsT hbv {ψ} C hC ↦ by
      have hvar : hbv.vectorMeasure.variation.real Set.univ ≤ Vf := by
        rw [Measure.real]; exact ENNReal.toReal_le_of_le_ofReal Vf.coe_nonneg
          (hbv.variation_vectorMeasure_univ_le.trans
            (by simpa [ENNReal.ofReal_coe_nnreal] using hVf s hsT))
      have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0)
      have h1 : C * ‖innerSL ℝ (E := E')‖ * hbv.vectorMeasure.variation.real Set.univ ≤
          C * 1 * Vf := mul_le_mul (mul_le_mul_of_nonneg_left (norm_innerSL_le ℝ) hC0) hvar
        ENNReal.toReal_nonneg (mul_nonneg hC0 zero_le_one)
      rw [measurePair_def]
      exact ((VectorMeasure.norm_integral_le_of_norm_le_const (μ := hbv.vectorMeasure)
        (B := innerSL ℝ) (C := C) (Eventually.of_forall hC)).trans h1).trans_eq (by ring)
  have hmeas_k : ∀ k, AEStronglyMeasurable (fun s ↦ fluxDerivPair (g s) (smoothAvg (r k) φ))
      (volume.restrict (Icc 0 t)) := fun k ↦
    ((hmeas t ht _ (hcd k) (hcs k)).neg).congr <|
      ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ by
      have hbv : BoundedVariationOn (g s) Set.univ :=
        ne_top_of_le_ne_top ENNReal.coe_ne_top (hVf s ⟨hs.1, hs.2.trans ht.2⟩)
      dsimp only [Pi.neg_apply]
      rw [fluxDerivPair_of_bv hbv,
        measurePair_vectorMeasure_eq_neg_integral_deriv hbv (hcd k) (hcs k)]
  have hlim_s : ∀ᵐ s ∂(volume.restrict (Icc 0 t)),
      Tendsto (fun k ↦ fluxDerivPair (g s) (smoothAvg (r k) φ)) atTop (𝓝 (fluxDerivPair (g s) φ)) :=
    ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ by
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have hbv : BoundedVariationOn (g s) Set.univ :=
        ne_top_of_le_ne_top ENNReal.coe_ne_top (hVf s hsT)
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp <|
        Metric.tendstoUniformly_iff.mp hunif (ε / ((Vf : ℝ) + 1)) (div_pos hε (by positivity))
      refine ⟨K₀, fun k hk ↦ ?_⟩
      obtain ⟨Ck, hCk⟩ := (hcd k).continuous.bounded_above_of_compact_support (hcs k)
      obtain ⟨C0, hC0⟩ := hφ.bounded_above_of_compact_support hcφ
      rw [Real.dist_eq, fluxDerivPair_of_bv hbv, fluxDerivPair_of_bv hbv, measurePair_def,
        measurePair_def, ← VectorMeasure.integral_sub
          (MeasureTheory.Integrable.of_bound (hcd k).continuous.aestronglyMeasurable Ck
            (Eventually.of_forall hCk))
          (MeasureTheory.Integrable.of_bound hφ.aestronglyMeasurable C0 (Eventually.of_forall hC0)),
        ← measurePair_def]
      have hle := hpair_bd hsT hbv (ψ := smoothAvg (r k) φ - φ) (ε / ((Vf : ℝ) + 1)) fun x ↦ by
        have hx := hK₀ k hk x; rw [dist_comm, dist_eq_norm] at hx; exact hx.le
      refine hle.trans_lt ?_
      rw [div_mul_eq_mul_div]; exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
  obtain ⟨Mφ, hMφ⟩ := hφ.bounded_above_of_compact_support hcφ
  have hint_Icc : IntegrableOn (fun s ↦ fluxDerivPair (g s) φ) (Icc 0 t) volume :=
    IntegrableOn.of_bound measure_Icc_lt_top
      (aestronglyMeasurable_of_tendsto_ae atTop hmeas_k hlim_s) (Mφ * Vf) <|
      ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ by
        have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
        have hbv : BoundedVariationOn (g s) Set.univ :=
          ne_top_of_le_ne_top ENNReal.coe_ne_top (hVf s hsT)
        rw [fluxDerivPair_of_bv hbv]; exact hpair_bd hsT hbv Mφ hMφ
  exact (uIcc_of_le ht0 ▸ hint_Icc).intervalIntegrable

/-- **Full Lagrangian–Eulerian mFT weak* solution equivalence**: if Lagrangian BV approximations
$U^L_n$ in a compact $K \subseteq \mathcal{U}$ have uniformly bounded variation and converge in
$L^1_{\mathrm{loc}}$ at every $t \in [0, T]$ to $u^L$, and the Wagner-transformed Eulerian
approximations $U^E_n(t, y) = U^L_n(t, x_n(t, y))$ have measurable flux pairings and vanishing
Eulerian weak* residual, then the Wagner-transformed limit $u^E(t, y) = u^L(t, x(t, y))$ is an
Eulerian $BV$-weak* solution on $[0, T]$ with initial trace $u^E_0 = u^E(0)$. -/
theorem eulerian_mft_limit_isBVWeakStarSolution (H : ThermodynamicEnthalpy) {T : ℝ} (hT : 0 ≤ T)
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K) (hKsub : K ⊆ eulerDomain)
    {V : ℝ≥0} (x₀ y₀ : ℝ) {U_L : ℕ → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    {u_L : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} {uE₀ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hU_K : ∀ n, ∀ t ∈ Icc 0 T, ∀ x, U_L n t x ∈ K)
    (hu_K : ∀ t ∈ Icc 0 T, ∀ x, u_L t x ∈ K)
    (hU_bv : ∀ n, ∀ t ∈ Icc 0 T, eVariationOn (U_L n t) Set.univ ≤ V)
    (hu_bv : ∀ t ∈ Icc 0 T, eVariationOn (u_L t) Set.univ ≤ V)
    (hU_L1 : ∀ t ∈ Icc 0 T, ∀ M : ℝ,
      Tendsto (fun n ↦ ∫ x in Icc (-M) M, ‖U_L n t x - u_L t x‖) atTop (𝓝 0))
    (huE0 : eulerianStateOfLagrangian H (u_L 0) x₀ y₀ = uE₀)
    (hflux_meas : ∀ n, ∀ t ∈ Icc 0 T, ∀ φ : ℝ → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ 1 φ → HasCompactSupport φ →
      AEStronglyMeasurable (fun s ↦ ∫ y, ⟪(eulerSpatialLaw H).flux
        (eulerianStateOfLagrangian H (U_L n s) x₀ y₀ y), deriv φ y⟫) (volume.restrict (Icc 0 t)))
    (hresE : ∀ t ∈ Icc 0 T, ∀ φ : ℝ → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ 1 φ → HasCompactSupport φ →
      Tendsto (fun n ↦
        (∫ y, ⟪(eulerSpatialLaw H).conserved (eulerianStateOfLagrangian H (U_L n t) x₀ y₀ y) -
          (eulerSpatialLaw H).conserved (eulerianStateOfLagrangian H (U_L n 0) x₀ y₀ y), φ y⟫) -
        ∫ s in (0 : ℝ)..t, ∫ y, ⟪(eulerSpatialLaw H).flux
          (eulerianStateOfLagrangian H (U_L n s) x₀ y₀ y), deriv φ y⟫) atTop (𝓝 0)) :
    IsBVWeakStarSolution (eulerSpatialLaw H).conserved (eulerSpatialLaw H).flux
      (Icc 0 T) uE₀ (fun t ↦ eulerianStateOfLagrangian H (u_L t) x₀ y₀) := by
  let U_E := fun n t ↦ eulerianStateOfLagrangian H (U_L n t) x₀ y₀
  let u_E := fun t ↦ eulerianStateOfLagrangian H (u_L t) x₀ y₀
  obtain ⟨Lq, hLq⟩ := compact_lipschitzOnWith isOpen_eulerDomain hK hKsub
    ((eulerSpatialLaw H).contDiffOn_conserved.of_le (by norm_num))
  obtain ⟨Lf, hLf⟩ := compact_lipschitzOnWith isOpen_eulerDomain hK hKsub
    ((eulerSpatialLaw H).contDiffOn_flux.of_le (by norm_num))
  obtain ⟨Bq, hBq⟩ := hK.exists_bound_of_continuousOn
    ((eulerSpatialLaw H).contDiffOn_conserved.continuousOn.mono hKsub)
  obtain ⟨Bf, hBf⟩ := hK.exists_bound_of_continuousOn
    ((eulerSpatialLaw H).contDiffOn_flux.continuousOn.mono hKsub)
  have hslice := fun t (ht : t ∈ Icc 0 T) ↦
    wagner_bv_and_limit_equiv H hK hKsub x₀ y₀ (fun n x ↦ hU_K n t ht x) (hu_K t ht)
      (fun n ↦ hU_bv n t ht) (hu_bv t ht) (hU_L1 t ht)
  have hUE_K : ∀ n, ∀ t ∈ Icc 0 T, ∀ y, U_E n t y ∈ K := fun n t ht _ ↦ hU_K n t ht _
  have huE_K : ∀ t ∈ Icc 0 T, ∀ y, u_E t y ∈ K := fun t ht _ ↦ hu_K t ht _
  have hUE_bv : ∀ n, ∀ t ∈ Icc 0 T, BoundedVariationOn (U_E n t) Set.univ :=
    fun n t ht ↦ ne_top_of_le_ne_top ENNReal.coe_ne_top ((hslice t ht).1 n ▸ hU_bv n t ht)
  have huE_bv : ∀ t ∈ Icc 0 T, BoundedVariationOn (u_E t) Set.univ :=
    fun t ht ↦ ne_top_of_le_ne_top ENNReal.coe_ne_top ((hslice t ht).2.1 ▸ hu_bv t ht)
  have hVf : ∀ s ∈ Icc 0 T, eVariationOn ((eulerSpatialLaw H).flux ∘ u_E s) Set.univ ≤
      ((Lf * V : ℝ≥0) : ℝ≥0∞) := fun s hs ↦ by
    rw [ENNReal.coe_mul]
    exact (hLf.comp_eVariationOn_le fun _ _ ↦ huE_K s hs _).trans
      (mul_le_mul_of_nonneg_left ((hslice s hs).2.1 ▸ hu_bv s hs) bot_le)
  have hVq : ∀ t ∈ Icc 0 T, eVariationOn ((eulerSpatialLaw H).conserved ∘ u_E t) Set.univ ≤
      ((Lq * V : ℝ≥0) : ℝ≥0∞) := fun t ht ↦ by
    rw [ENNReal.coe_mul]
    exact (hLq.comp_eVariationOn_le fun _ _ ↦ huE_K t ht _).trans
      (mul_le_mul_of_nonneg_left ((hslice t ht).2.1 ▸ hu_bv t ht) bot_le)
  have hflux_pt : ∀ s ∈ Icc 0 T, ∀ φ : ℝ → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ 1 φ → HasCompactSupport φ →
      Tendsto (fun n ↦ ∫ y, ⟪(eulerSpatialLaw H).flux (U_E n s y), deriv φ y⟫) atTop
        (𝓝 (∫ y, ⟪(eulerSpatialLaw H).flux (u_E s y), deriv φ y⟫)) := fun s hs φ hφ hcφ ↦
    integral_inner_comp_tendsto hLf hBf (fun n y ↦ hUE_K n s hs y) (huE_K s hs)
      (fun n ↦ hUE_bv n s hs) (huE_bv s hs) (hslice s hs).2.2.2.2.2.2
      (hφ.continuous_deriv le_rfl) hcφ.deriv
  have hflux_u_meas : ∀ t ∈ Icc 0 T, ∀ ψ : ℝ → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      AEStronglyMeasurable (fun s ↦ ∫ y, ⟪(eulerSpatialLaw H).flux (u_E s y), deriv ψ y⟫)
        (volume.restrict (Icc 0 t)) := fun t ht ψ hψ hcψ ↦
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ hflux_meas n t ht ψ hψ hcψ) <|
      ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦
        hflux_pt s ⟨hs.1, hs.2.trans ht.2⟩ ψ hψ hcψ
  rw [isBVWeakStarSolution_iff_forall_contDiff_one ⟨Lf * V, hVf⟩ ⟨Lq * V, hVq⟩ huE0
    (fun t ht _ ↦ Icc_subset_Icc_right ht.2)
    (fun t ht ht0 φ hφ hcφ ↦ intervalIntegrable_fluxDerivPair_of_c1_meas hVf hflux_u_meas ht ht0
      hφ hcφ)]
  intro t ht ht0 φ hφ hcφ
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hterm1 : Tendsto
      (fun n ↦ ∫ y, ⟪(eulerSpatialLaw H).conserved (U_E n t y) -
        (eulerSpatialLaw H).conserved (U_E n 0 y), φ y⟫) atTop
      (𝓝 (∫ y, ⟪(eulerSpatialLaw H).conserved (u_E t y) -
        (eulerSpatialLaw H).conserved (uE₀ y), φ y⟫)) := by
    have hq_t := integral_inner_comp_tendsto hLq hBq (fun n y ↦ hUE_K n t ht y) (huE_K t ht)
      (fun n ↦ hUE_bv n t ht) (huE_bv t ht) (hslice t ht).2.2.2.2.2.2 hφ.continuous hcφ
    have hq_0 := integral_inner_comp_tendsto hLq hBq (fun n y ↦ hUE_K n 0 h0T y) (huE_K 0 h0T)
      (fun n ↦ hUE_bv n 0 h0T) (huE_bv 0 h0T) (hslice 0 h0T).2.2.2.2.2.2 hφ.continuous hcφ
    have hsub_n (n : ℕ) :
        (∫ y, (⟪(eulerSpatialLaw H).conserved (U_E n t y), φ y⟫ -
          ⟪(eulerSpatialLaw H).conserved (U_E n 0 y), φ y⟫)) =
        (∫ y, ⟪(eulerSpatialLaw H).conserved (U_E n t y), φ y⟫) -
          ∫ y, ⟪(eulerSpatialLaw H).conserved (U_E n 0 y), φ y⟫ :=
      MeasureTheory.integral_sub
        (integrable_inner_comp_of_bv hLq hBq (hUE_K n t ht) (hUE_bv n t ht) hφ.continuous hcφ)
        (integrable_inner_comp_of_bv hLq hBq (hUE_K n 0 h0T) (hUE_bv n 0 h0T) hφ.continuous hcφ)
    simp_rw [← huE0, inner_sub_left, hsub_n]
    rw [MeasureTheory.integral_sub
        (integrable_inner_comp_of_bv hLq hBq (huE_K t ht) (huE_bv t ht) hφ.continuous hcφ)
        (integrable_inner_comp_of_bv hLq hBq (huE_K 0 h0T) (huE_bv 0 h0T) hφ.continuous hcφ)]
    exact hq_t.sub hq_0
  have hterm2 : Tendsto
      (fun n ↦ ∫ s in (0 : ℝ)..t, ∫ y, ⟪(eulerSpatialLaw H).flux (U_E n s y), deriv φ y⟫) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, ∫ y, ⟪(eulerSpatialLaw H).flux (u_E s y), deriv φ y⟫)) := by
    simp_rw [intervalIntegral.integral_of_le ht0]
    have hd_int : Integrable (fun y ↦ ‖deriv φ y‖) volume :=
      ((hφ.continuous_deriv le_rfl).integrable_of_hasCompactSupport hcφ.deriv).norm
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Bf * ∫ y, ‖deriv φ y‖)
      (fun n ↦ (hflux_meas n t ht φ hφ hcφ).mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
      (integrableOn_const measure_Ioc_lt_top.ne)
      (fun n ↦ ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
        have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
        rw [← MeasureTheory.integral_const_mul]
        exact (MeasureTheory.norm_integral_le_integral_norm _).trans <| integral_mono
          (integrable_inner_comp_of_bv hLf hBf (hUE_K n s hsT) (hUE_bv n s hsT)
            (hφ.continuous_deriv le_rfl) hcφ.deriv).norm (hd_int.const_mul Bf) fun y ↦ by
            rw [Real.norm_eq_abs]
            exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_right (hBf _ (hUE_K n s hsT y)) (norm_nonneg _)))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
        hflux_pt s ⟨hs.1.le, hs.2.trans ht.2⟩ φ hφ hcφ)
  exact tendsto_nhds_unique (hterm1.sub hterm2) (hresE t ht φ hφ hcφ)

end Papers.arxiv_2411_09086
