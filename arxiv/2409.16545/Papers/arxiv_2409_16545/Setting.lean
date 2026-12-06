module
/- Source paper attribution (adapted work):
   Adapted from Toshiaki Fujiwara et al. (arXiv:2409.16545v2, https://arxiv.org/abs/2409.16545);
   copyright (c) 2025 the author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   README.md. -/
public import PaperLib.Dynamics.RigidBody.EulerEquations

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# $N$-Body Problem on $\mathbb{S}^2$: Moving Frame, Euler Equations, and Coefficient Expansion

Formalization of Sections 2, 3, and 4.2 of T. Fujiwara, E. Pérez-Chavela, and S. Q. Zhu,
*Equivalence of Rigid Motions and Relative Equilibria in the $N$-Body Problem on the Two-Sphere*
(`20250309Rigid-motion-revisionEPCTF.tex`):

1. **Partial gradients and $\mathrm{SO}(3)$ potential invariance**: particlewise Fréchet partial
   gradients `partialGrad`, the invariance predicate `IsSO3InvariantOn`, the infinitesimal
   invariance identity $\sum_i Q_i \times \frac{\partial U}{\partial Q_i} = 0$, and equivariance
   of partial gradients under $\mathrm{SO}(3)$.
2. **Spherical $N$-body problem and particle first integrals**: constrained equations of motion
   `IsSphericalNBodySolution`, the curved cotangent domain `curvedCotangentDomain` and potential
   `curvedCotangentPotential`, unconditional conservation of `spatialAngularMomentum`, and
   conservation of `particleKineticEnergy` along rigid motions and rotating frames.
3. **Rotating frame, Euler equations, and principal axes**: body-frame acceleration equations,
   kinetic energy and angular momentum via `Dynamics.inertiaTensor`, derivation of
   `Dynamics.IsMatrixEulerSolution`, principal-axis transformation and non-collinear lift
   `exists_principalFrame_of_noncollinear_sphericalRigidMotion`, constant-$\Omega$ relative
   equilibria, and isotropic rigidity.
4. **Single-particle constant equations and Euler substitution**: `bodyParticleTorque`,
   axisymmetric $z$-component expansion, $\Omega_0^2$/$\Omega_2^2$ elimination, and the explicit
   coefficient vectors `coefXY`, `coefYZ`, `coefZX`, `coefYY`, `coefConst`.
5. **Witnesses**: an active rotating two-body cotangent-potential relative equilibrium, together
   with negative witnesses for $\mathrm{SO}(3)$-invariance and rigidity.

## Main declarations

- **Partial gradients & $\mathrm{SO}(3)$ invariance**: `partialGrad`, `partialGrad_def`,
  `partialGrad_apply`, `fderiv_eq_sum_dotProduct_partialGrad`, `IsSO3InvariantOn`,
  `isSO3InvariantOn_def`, `isSO3InvariantOn_iff`, `IsSO3InvariantOn.mono`,
  `sum_cross_partialGrad_eq_zero`, `partialGrad_comp_specialOrthogonal`,
  `partialGrad_comp_specialOrthogonal_eq` (all in `Papers.arxiv_2409_16545`).
- **Spherical $N$-body system & first integrals**: `IsSphericalNBodySolution`,
  `isSphericalNBodySolution_def`, `isSphericalNBodySolution_iff`, `curvedCotangentDomain`,
  `isOpen_curvedCotangentDomain`, `curvedCotangentDomain_comp_orthogonal`,
  `curvedCotangentPotential`, `isSO3InvariantOn_curvedCotangentPotential`,
  `differentiableAt_curvedCotangentPotential`, `particleKineticEnergy`, `spatialAngularMomentum`,
  `IsSphericalNBodySolution.spatialAngularMomentum_hasDerivAt_zero`,
  `IsSphericalNBodySolution.spatialAngularMomentum_const`,
  `particleKineticEnergy_hasDerivAt_zero_of_spatialVel`,
  `particleKineticEnergy_const_of_spatialVel`, `particleKineticEnergy_hasDerivAt_zero_of_frame`,
  `particleKineticEnergy_const_of_frame`.
- **Rotating frame & Euler equations**: `rotatingFrame_body_accel_eq`,
  `rotatingFrame_cross_body_accel_eq`, `particleKineticEnergy_eq_half_mulVec_inertiaTensor`,
  `spatialAngularMomentum_eq_mulVec_inertiaTensor`,
  `isMatrixEulerSolution_of_sphericalNBodySolution_frame`, `principalFrame_rigidMotion_euler`,
  `exists_principalFrame_of_noncollinear_sphericalRigidMotion`,
  `isRelativeEquilibrium_of_const_bodyAngularVel_frame`,
  `const_bodyAngularVel_of_isotropic_spherical`, `isRelativeEquilibrium_of_isotropic_spherical`.
- **Single-particle equations & coefficients**: `bodyParticleTorque`,
  `bodyParticleTorque_eq_body_accel`, `exists_bodyParticle_const_torque_of_frame`,
  `cross_cross_add_cross_cross_cross_eq`,
  `singleParticle_coord_two_axisymmetric`, `singleParticle_coord_two_eulerField_axisymmetric`,
  `sq_zero_eq_of_rotKineticEnergyTwo_angularMomentumNormSq`,
  `sq_two_eq_of_rotKineticEnergyTwo_angularMomentumNormSq`, `coefXY`, `coefYZ`, `coefZX`,
  `coefYY`, `coefConst`, `bodyParticle_eulerSubst_eq_coef_linearComb`.
- **Witnesses**: `exists_rotating_cotangent_sphericalNBodySolution`, `not_isSO3InvariantOn_coord`,
  `not_isRigidMotion_spherical_nonconst`, `not_isSphericalNBodySolution_radialScaling`.

## Source correspondence

From `20250309Rigid-motion-revisionEPCTF.tex`:
- Section 2, Eqs. (1) and (3): `IsSphericalNBodySolution`.
- Remark 2 (lines 175–179): `curvedCotangentDomain`, `curvedCotangentPotential`,
  `isSO3InvariantOn_curvedCotangentPotential`, `differentiableAt_curvedCotangentPotential`.
- Eq. (2) (lines 182–194): `IsSO3InvariantOn`, `sum_cross_partialGrad_eq_zero`,
  `partialGrad_comp_specialOrthogonal`.
- Conservation of $K$ and $c$ (lines 208–215):
  `IsSphericalNBodySolution.spatialAngularMomentum_const`,
  `particleKineticEnergy_const_of_spatialVel`, `particleKineticEnergy_const_of_frame`.
- Section 2.1, Eqs. (4)–(9): `rotatingFrame_body_accel_eq`, `rotatingFrame_cross_body_accel_eq`
  (with `PaperLib.Dynamics.RigidBody.FrameMotion`).
- Section 3, Eqs. (10)–(16): `particleKineticEnergy_eq_half_mulVec_inertiaTensor`,
  `spatialAngularMomentum_eq_mulVec_inertiaTensor`,
  `isMatrixEulerSolution_of_sphericalNBodySolution_frame`, `principalFrame_rigidMotion_euler`,
  `exists_principalFrame_of_noncollinear_sphericalRigidMotion`.
- Proposition 1: `isRelativeEquilibrium_of_const_bodyAngularVel_frame`.
- Proposition 2: `const_bodyAngularVel_of_isotropic_spherical`,
  `isRelativeEquilibrium_of_isotropic_spherical`.
- Section 4.2, Eqs. (19)–(20): `bodyParticleTorque`, `bodyParticleTorque_eq_body_accel`,
  `cross_cross_add_cross_cross_cross_eq`, `singleParticle_coord_two_axisymmetric`,
  `singleParticle_coord_two_eulerField_axisymmetric`.
- Eqs. (21)–(22): `sq_zero_eq_of_rotKineticEnergyTwo_angularMomentumNormSq`,
  `sq_two_eq_of_rotKineticEnergyTwo_angularMomentumNormSq`, `coefXY`, `coefYZ`, `coefZX`, `coefYY`,
  `coefConst`, `bodyParticle_eulerSubst_eq_coef_linearComb`.

## Formalization notes

- In Proposition 2, the source argues $\Omega$ is constant from Eq. (15) alone when all three
  principal moments coincide. When $I_0 = I_1 = I_2 = 0$, Eq. (15) reduces to $0 = 0$ and does not
  constrain $\Omega$; however, for positive masses $m_i > 0$ vanishing inertia moments force
  $Q_i = 0$ for all $i$ (impossible on $\mathbb{S}^2$ for $N \ge 1$), so `q ≡ 0` is already a
  relative equilibrium. We prove constancy of $\Omega$ under `I 0 ≠ 0`
  (`const_bodyAngularVel_of_isotropic_spherical`) and relative equilibrium unconditionally for
  positive masses (`isRelativeEquilibrium_of_isotropic_spherical`).
- Remark 2 (lines 175–179) omits the explicit non-collision / non-antipodal domain condition
  $|Q_i \cdot Q_j| < 1$ ($i \ne j$), captured explicitly by `curvedCotangentDomain`.
- Section 4.1 (Proposition 3) is already formalized in
  `Dynamics.isRelativeEquilibrium_of_collinear_c1_rigidMotion`.
-/

public section

namespace Papers.arxiv_2409_16545

open Dynamics Matrix
open scoped Matrix

/-! ### 1. Partial gradients and `SO(3)` potential invariance -/

section PotentialInvariance

/-- Partial gradient $\frac{\partial U}{\partial Q_i} \in \mathbb{R}^3$ of a potential
`U : (ι → Fin 3 → ℝ) → ℝ` with respect to the `i`-th particle coordinate at `Q`. -/
@[nolint defsWithUnderscore]
noncomputable def partialGrad {ι : Type*} (U : (ι → Fin 3 → ℝ) → ℝ) (Q : ι → Fin 3 → ℝ)
    (i : ι) : Fin 3 → ℝ :=
  by classical exact fun a ↦ fderiv ℝ U Q (Pi.single i (Pi.single a 1))

/-- Definitional expansion of `partialGrad`. -/
theorem partialGrad_def {ι : Type*} [DecidableEq ι] (U : (ι → Fin 3 → ℝ) → ℝ)
    (Q : ι → Fin 3 → ℝ) (i : ι) :
    partialGrad U Q i = fun a ↦ fderiv ℝ U Q (Pi.single i (Pi.single a 1)) := by
  classical
  ext a
  dsimp [partialGrad]
  congr 1
  ext j b
  by_cases hji : j = i <;> simp [Pi.single_apply, hji]

/-- Evaluation of `partialGrad` at coordinate `a : Fin 3`. -/
@[simp, grind =]
theorem partialGrad_apply {ι : Type*} [DecidableEq ι] (U : (ι → Fin 3 → ℝ) → ℝ)
    (Q : ι → Fin 3 → ℝ) (i : ι) (a : Fin 3) :
    partialGrad U Q i a = fderiv ℝ U Q (Pi.single i (Pi.single a 1)) := by
  rw [partialGrad_def]

private lemma pi_single_single_decomp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : ι → Fin 3 → ℝ) :
    H = ∑ i : ι, ∑ a : Fin 3, H i a • Pi.single i (Pi.single a (1 : ℝ)) := by
  ext j b
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte]
    rw [Finset.sum_eq_single b]
    · simp
    · intro a _ hab; simp [hab.symm]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · intro i _ hij
    exact Finset.sum_eq_zero fun a _ ↦ by simp [hij.symm]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Representation of `fderiv ℝ U Q H` as $\sum_i H_i \cdot \frac{\partial U}{\partial Q_i}(Q)$. -/
theorem fderiv_eq_sum_dotProduct_partialGrad {ι : Type*} [Fintype ι]
    (U : (ι → Fin 3 → ℝ) → ℝ) (Q H : ι → Fin 3 → ℝ) :
    fderiv ℝ U Q H = ∑ i : ι, H i ⬝ᵥ partialGrad U Q i := by
  classical
  conv_lhs => rw [pi_single_single_decomp H]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct, Fin.sum_univ_three, partialGrad_apply]

/-- A potential `U : (ι → Fin 3 → ℝ) → ℝ` is $\mathrm{SO}(3)$-invariant on `D` if
`U (fun i ↦ R *ᵥ Q i) = U Q` whenever `R ∈ SO(3)`, `Q ∈ D`, and `R Q ∈ D`. -/
@[nolint defsWithUnderscore]
def IsSO3InvariantOn {ι : Type*} (D : Set (ι → Fin 3 → ℝ))
    (U : (ι → Fin 3 → ℝ) → ℝ) : Prop :=
  ∀ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ Q ∈ D, (fun i ↦ R *ᵥ Q i) ∈ D →
    U (fun i ↦ R *ᵥ Q i) = U Q

/-- Definitional expansion of `IsSO3InvariantOn`. -/
theorem isSO3InvariantOn_def {ι : Type*} (D : Set (ι → Fin 3 → ℝ)) (U : (ι → Fin 3 → ℝ) → ℝ) :
    IsSO3InvariantOn D U = (∀ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ Q ∈ D,
      (fun i ↦ R *ᵥ Q i) ∈ D → U (fun i ↦ R *ᵥ Q i) = U Q) := by rfl

/-- Characterization of `IsSO3InvariantOn`. -/
@[simp, grind =]
theorem isSO3InvariantOn_iff {ι : Type*} {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ} :
    IsSO3InvariantOn D U ↔ ∀ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ Q ∈ D,
      (fun i ↦ R *ᵥ Q i) ∈ D → U (fun i ↦ R *ᵥ Q i) = U Q := Iff.rfl

/-- Restriction of `IsSO3InvariantOn` to a subset `D' ⊆ D`. -/
theorem IsSO3InvariantOn.mono {ι : Type*} {D D' : Set (ι → Fin 3 → ℝ)}
    {U : (ι → Fin 3 → ℝ) → ℝ} (hU : IsSO3InvariantOn D U) (hsub : D' ⊆ D) :
    IsSO3InvariantOn D' U := fun R hR Q hQ hRQ ↦ hU R hR Q (hsub hQ) (hsub hRQ)

/-- Differential $\mathrm{SO}(3)$-invariance identity:
$\sum_i Q_i \times \frac{\partial U}{\partial Q_i}(Q) = 0$ whenever `U` is
$\mathrm{SO}(3)$-invariant on an open domain `D`, `Q ∈ D`, and `U` is differentiable at `Q`. -/
theorem sum_cross_partialGrad_eq_zero {ι : Type*} [Fintype ι]
    {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (hinv : IsSO3InvariantOn D U)
    {Q : ι → Fin 3 → ℝ} (hQ : Q ∈ D) (hU : DifferentiableAt ℝ U Q) :
    ∑ i : ι, Q i ⨯₃ partialGrad U Q i = 0 := by
  have hdot : ∀ v : Fin 3 → ℝ, v ⬝ᵥ (∑ i : ι, Q i ⨯₃ partialGrad U Q i) = 0 := fun v ↦ by
    let γ : ℝ → ι → Fin 3 → ℝ :=
      fun t i ↦ NormedSpace.exp (t • TauCeti.crossProductMatrix ℝ v) *ᵥ Q i
    have hγ0 : γ 0 = Q := by ext i a; simp [γ]
    have hγ_deriv : HasDerivAt γ (fun i ↦ v ⨯₃ Q i) 0 := by
      rw [hasDerivAt_pi]
      intro i
      simpa only [γ, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec] using
        hasDerivAt_exp_smul_crossProductMatrix_mulVec v (Q i) 0
    have hmem : ∀ᶠ t in nhds (0 : ℝ), γ t ∈ D :=
      hγ_deriv.continuousAt.preimage_mem_nhds (by rw [hγ0]; exact hD.mem_nhds hQ)
    have hU_const : (fun t ↦ U (γ t)) =ᶠ[nhds (0 : ℝ)] fun _ ↦ U Q :=
      hmem.mono fun t ht ↦
        hinv _ (exp_crossProductMatrix_mem_specialOrthogonalGroup t v) Q hQ ht
    have hderiv0 : HasDerivAt (fun t ↦ U (γ t)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (U Q)).congr_of_eventuallyEq hU_const
    have hderiv_chain : HasDerivAt (fun t ↦ U (γ t)) (fderiv ℝ U Q (fun i ↦ v ⨯₃ Q i)) 0 := by
      rw [← hγ0] at hU
      have hcomp := hU.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ_deriv
      simpa only [hγ0, Function.comp_def] using hcomp
    have hfd0 : fderiv ℝ U Q (fun i ↦ v ⨯₃ Q i) = 0 := hderiv_chain.unique hderiv0
    rw [fderiv_eq_sum_dotProduct_partialGrad] at hfd0
    calc v ⬝ᵥ (∑ i : ι, Q i ⨯₃ partialGrad U Q i)
        = ∑ i : ι, v ⬝ᵥ (Q i ⨯₃ partialGrad U Q i) := dotProduct_sum _ _ _
      _ = ∑ i : ι, (v ⨯₃ Q i) ⬝ᵥ partialGrad U Q i :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [triple_product_permutation, triple_product_permutation, dotProduct_comm]
      _ = 0 := hfd0
  exact dotProduct_self_eq_zero.mp (hdot (∑ i : ι, Q i ⨯₃ partialGrad U Q i))

private noncomputable def matActionCLM (ι : Type*) (R : Matrix (Fin 3) (Fin 3) ℝ) :
    (ι → Fin 3 → ℝ) →L[ℝ] (ι → Fin 3 → ℝ) :=
  { toLinearMap :=
      { toFun := fun X i ↦ R *ᵥ X i
        map_add' := fun X Y ↦ funext fun i ↦ Matrix.mulVec_add R (X i) (Y i)
        map_smul' := fun c X ↦ funext fun i ↦ Matrix.mulVec_smul R c (X i) }
    cont := continuous_pi fun i ↦ continuous_pi fun a ↦ by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      fun_prop }

/-- $\mathrm{SO}(3)$-equivariance of partial gradients (pullback form):
$R^\mathsf{T} \frac{\partial U}{\partial Q_i}(R Q) = \frac{\partial U}{\partial Q_i}(Q)$. -/
theorem partialGrad_comp_specialOrthogonal {ι : Type*}
    {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (hinv : IsSO3InvariantOn D U)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {Q : ι → Fin 3 → ℝ} (hQ : Q ∈ D) (hRQ : (fun i ↦ R *ᵥ Q i) ∈ D)
    (hU : DifferentiableAt ℝ U (fun i ↦ R *ᵥ Q i)) (i : ι) :
    Rᵀ *ᵥ partialGrad U (fun j ↦ R *ᵥ Q j) i = partialGrad U Q i := by
  classical
  let L := matActionCLM ι R
  have hD1 : ∀ᶠ X in nhds Q, X ∈ D := hD.mem_nhds hQ
  have hD2 : ∀ᶠ X in nhds Q, L X ∈ D :=
    L.continuous.continuousAt.preimage_mem_nhds (hD.mem_nhds hRQ)
  have hev_eq : (fun X ↦ U (L X)) =ᶠ[nhds Q] U :=
    (hD1.and hD2).mono fun X ⟨hXD, hLXD⟩ ↦ hinv R hR X hXD hLXD
  have h1 : (fun Y ↦ U Y - U (L Q) - fderiv ℝ U (L Q) (Y - L Q)) =o[ℝ; nhds (L Q)]
      (fun Y ↦ Y - L Q) :=
    hasFDerivAt_iff_isLittleOTVS.mp hU.hasFDerivAt
  have h2 : (fun X ↦ U (L X) - U (L Q) - (fderiv ℝ U (L Q)).comp L (X - Q)) =o[ℝ; nhds Q]
      (fun X ↦ L (X - Q)) := by
    simpa only [Function.comp_def, map_sub, ContinuousLinearMap.comp_apply] using
      h1.comp_tendsto L.continuous.continuousAt.tendsto
  have hcomp : HasFDerivAt (fun X ↦ U (L X)) ((fderiv ℝ U (L Q)).comp L) Q :=
    hasFDerivAt_iff_isLittleOTVS.mpr (h2.trans_isBigOTVS L.isBigOTVS_fun_comp)
  ext a
  rw [partialGrad_apply, ← hev_eq.fderiv_eq, hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hsingle : L (Pi.single i (Pi.single a (1 : ℝ))) =
      ∑ b : Fin 3, R b a • Pi.single i (Pi.single b (1 : ℝ)) := by
    ext j c
    simp only [L, matActionCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hji : j = i
    · subst hji
      simp only [Pi.single_eq_same, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      fin_cases c <;> fin_cases a <;> simp
    · simp [Pi.single_eq_of_ne hji]
  rw [hsingle, map_sum]
  simp only [map_smul, smul_eq_mul, Fin.sum_univ_three, ← partialGrad_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rfl

/-- $\mathrm{SO}(3)$-equivariance of partial gradients (pushforward form):
$\frac{\partial U}{\partial Q_i}(R Q) = R \frac{\partial U}{\partial Q_i}(Q)$. -/
theorem partialGrad_comp_specialOrthogonal_eq {ι : Type*}
    {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (hinv : IsSO3InvariantOn D U)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {Q : ι → Fin 3 → ℝ} (hQ : Q ∈ D) (hRQ : (fun i ↦ R *ᵥ Q i) ∈ D)
    (hU : DifferentiableAt ℝ U (fun i ↦ R *ᵥ Q i)) (i : ι) :
    partialGrad U (fun j ↦ R *ᵥ Q j) i = R *ᵥ partialGrad U Q i := by
  have h := congrArg (fun v ↦ R *ᵥ v) (partialGrad_comp_specialOrthogonal hD hinv hR hQ hRQ hU i)
  rwa [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff _ _).mp hR.1,
    Matrix.one_mulVec] at h

end PotentialInvariance

/-! ### 2. Spherical $N$-body problem, cotangent potential, and particle first integrals -/

section SphericalNBody

/-- Predicate asserting that `q : ℝ → ι → Fin 3 → ℝ` is a $C^2$ solution of the spherical
(constrained radius `|q_i| = |r_i|`) $N$-body equations with masses `m`, radii `r`, potential
domain `D`, and potential `U`. -/
@[nolint defsWithUnderscore]
def IsSphericalNBodySolution {ι : Type*} (m r : ι → ℝ)
    (D : Set (ι → Fin 3 → ℝ)) (U : (ι → Fin 3 → ℝ) → ℝ) (q : ℝ → ι → Fin 3 → ℝ) : Prop :=
  ∃ lam : ℝ → ι → ℝ, ∀ t : ℝ,
    q t ∈ D ∧ DifferentiableAt ℝ U (q t) ∧
      ∀ i : ι,
        q t i ⬝ᵥ q t i = r i ^ 2 ∧
        DifferentiableAt ℝ (fun s ↦ q s i) t ∧
        DifferentiableAt ℝ (fun s ↦ deriv (fun u ↦ q u i) s) t ∧
        m i • deriv (fun s ↦ deriv (fun u ↦ q u i) s) t =
          (2 * lam t i) • q t i + partialGrad U (q t) i

/-- Definitional expansion of `IsSphericalNBodySolution`. -/
theorem isSphericalNBodySolution_def {ι : Type*} (m r : ι → ℝ) (D : Set (ι → Fin 3 → ℝ))
    (U : (ι → Fin 3 → ℝ) → ℝ) (q : ℝ → ι → Fin 3 → ℝ) :
    IsSphericalNBodySolution m r D U q = (∃ lam : ℝ → ι → ℝ, ∀ t : ℝ,
      q t ∈ D ∧ DifferentiableAt ℝ U (q t) ∧ ∀ i : ι, q t i ⬝ᵥ q t i = r i ^ 2 ∧
        DifferentiableAt ℝ (fun s ↦ q s i) t ∧
        DifferentiableAt ℝ (fun s ↦ deriv (fun u ↦ q u i) s) t ∧
        m i • deriv (fun s ↦ deriv (fun u ↦ q u i) s) t =
          (2 * lam t i) • q t i + partialGrad U (q t) i) := by rfl

/-- Characterization of `IsSphericalNBodySolution`. -/
@[simp, grind =]
theorem isSphericalNBodySolution_iff {ι : Type*} {m r : ι → ℝ} {D : Set (ι → Fin 3 → ℝ)}
    {U : (ι → Fin 3 → ℝ) → ℝ} {q : ℝ → ι → Fin 3 → ℝ} :
    IsSphericalNBodySolution m r D U q ↔ ∃ lam : ℝ → ι → ℝ, ∀ t : ℝ,
      q t ∈ D ∧ DifferentiableAt ℝ U (q t) ∧ ∀ i : ι, q t i ⬝ᵥ q t i = r i ^ 2 ∧
        DifferentiableAt ℝ (fun s ↦ q s i) t ∧
        DifferentiableAt ℝ (fun s ↦ deriv (fun u ↦ q u i) s) t ∧
        m i • deriv (fun s ↦ deriv (fun u ↦ q u i) s) t =
          (2 * lam t i) • q t i + partialGrad U (q t) i := Iff.rfl

section Projections

variable {ι : Type*} {m r : ι → ℝ} {D : Set (ι → Fin 3 → ℝ)}
  {U : (ι → Fin 3 → ℝ) → ℝ} {q : ℝ → ι → Fin 3 → ℝ}

/-- Configuration `q t` stays inside `D` at all times `t`. -/
theorem IsSphericalNBodySolution.mem_domain (hq : IsSphericalNBodySolution m r D U q)
    (t : ℝ) : q t ∈ D := let ⟨_, h⟩ := hq; (h t).1

/-- Potential `U` is differentiable at `q t` for all `t`. -/
theorem IsSphericalNBodySolution.differentiableAt_potential
    (hq : IsSphericalNBodySolution m r D U q) (t : ℝ) : DifferentiableAt ℝ U (q t) :=
  let ⟨_, h⟩ := hq; (h t).2.1

/-- Spherical constraint `q t i ⬝ᵥ q t i = r i ^ 2` along `q`. -/
theorem IsSphericalNBodySolution.dotProduct_self_eq (hq : IsSphericalNBodySolution m r D U q)
    (t : ℝ) (i : ι) : q t i ⬝ᵥ q t i = r i ^ 2 := let ⟨_, h⟩ := hq; ((h t).2.2 i).1

/-- First-derivative relation for particle `i` at time `t` along `q`. -/
theorem IsSphericalNBodySolution.hasDerivAt_pos (hq : IsSphericalNBodySolution m r D U q)
    (t : ℝ) (i : ι) : HasDerivAt (fun s ↦ q s i) (deriv (fun u ↦ q u i) t) t :=
  let ⟨_, h⟩ := hq; ((h t).2.2 i).2.1.hasDerivAt

/-- Second-derivative relation for particle `i` at time `t` along `q`. -/
theorem IsSphericalNBodySolution.hasDerivAt_vel (hq : IsSphericalNBodySolution m r D U q)
    (t : ℝ) (i : ι) :
    HasDerivAt (fun s ↦ deriv (fun u ↦ q u i) s)
      (deriv (fun s ↦ deriv (fun u ↦ q u i) s) t) t :=
  let ⟨_, h⟩ := hq; ((h t).2.2 i).2.2.1.hasDerivAt

/-- Combined first- and second-derivative `HasDerivAt` relations along `q`. -/
theorem IsSphericalNBodySolution.hasDerivAt_first_second
    (hq : IsSphericalNBodySolution m r D U q) (t : ℝ) (i : ι) :
    HasDerivAt (fun s ↦ q s i) (deriv (fun u ↦ q u i) t) t ∧
      HasDerivAt (fun s ↦ deriv (fun u ↦ q u i) s)
        (deriv (fun s ↦ deriv (fun u ↦ q u i) s) t) t :=
  ⟨hq.hasDerivAt_pos t i, hq.hasDerivAt_vel t i⟩

/-- Existence of Lagrange multipliers satisfying the spherical $N$-body equations along `q`. -/
theorem IsSphericalNBodySolution.mul_smul_accel_eq
    (hq : IsSphericalNBodySolution m r D U q) :
    ∃ lam : ℝ → ι → ℝ, ∀ t i,
      m i • deriv (fun s ↦ deriv (fun u ↦ q u i) s) t =
        (2 * lam t i) • q t i + partialGrad U (q t) i :=
  let ⟨lam, h⟩ := hq; ⟨lam, fun t i ↦ ((h t).2.2 i).2.2.2⟩

/-- Cross product with `q t i` eliminates the constraint multiplier along `q`. -/
theorem IsSphericalNBodySolution.cross_mul_smul_accel_eq
    (hq : IsSphericalNBodySolution m r D U q) (t : ℝ) (i : ι) :
    q t i ⨯₃ (m i • deriv (fun s ↦ deriv (fun u ↦ q u i) s) t) =
      q t i ⨯₃ partialGrad U (q t) i := by
  obtain ⟨lam, hlam⟩ := hq.mul_smul_accel_eq
  rw [hlam t i, map_add, LinearMap.map_smul, cross_self, smul_zero, zero_add]

end Projections

/-! #### Curved cotangent domain and potential on $\mathbb{S}^2$ -/

/-- Non-collision, non-antipodal domain $\{Q \mid \forall i \ne j,\, |Q_i \cdot Q_j| < 1\}$
for the curved cotangent potential on $\mathbb{S}^2$. -/
@[nolint defsWithUnderscore]
def curvedCotangentDomain (ι : Type*) : Set (ι → Fin 3 → ℝ) :=
  {Q | ∀ i j : ι, i ≠ j → |Q i ⬝ᵥ Q j| < 1}

/-- Definitional expansion of `curvedCotangentDomain`. -/
theorem curvedCotangentDomain_def (ι : Type*) :
    curvedCotangentDomain ι = {Q | ∀ i j : ι, i ≠ j → |Q i ⬝ᵥ Q j| < 1} := by rfl

/-- Membership characterization for `curvedCotangentDomain`. -/
@[simp, grind =]
theorem mem_curvedCotangentDomain_iff {ι : Type*} {Q : ι → Fin 3 → ℝ} :
    Q ∈ curvedCotangentDomain ι ↔ ∀ i j : ι, i ≠ j → |Q i ⬝ᵥ Q j| < 1 := Iff.rfl

/-- For finite particle index `ι`, `curvedCotangentDomain ι` is open. -/
theorem isOpen_curvedCotangentDomain (ι : Type*) [Finite ι] :
    IsOpen (curvedCotangentDomain ι) := by
  have heq : curvedCotangentDomain ι =
      ⋂ p : {p : ι × ι // p.1 ≠ p.2}, {Q : ι → Fin 3 → ℝ | |Q p.1.1 ⬝ᵥ Q p.1.2| < 1} := by
    ext Q; simp
  rw [heq]
  refine isOpen_iInter_of_finite fun p ↦ isOpen_lt (Continuous.abs ?_) continuous_const
  simp only [dotProduct, Fin.sum_univ_three]
  fun_prop

/-- Orthogonal transformations preserve `curvedCotangentDomain`. -/
theorem curvedCotangentDomain_comp_orthogonal {ι : Type*}
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (Q : ι → Fin 3 → ℝ) :
    (fun i ↦ R *ᵥ Q i) ∈ curvedCotangentDomain ι ↔ Q ∈ curvedCotangentDomain ι := by
  have hRtR : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hR
  simp only [mem_curvedCotangentDomain_iff]
  refine forall₃_congr fun i j _ ↦ ?_
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hRtR,
    Matrix.one_mulVec]

/-- Curved $N$-body cotangent potential on $\mathbb{S}^2$:
$U(Q) = \sum_{i \ne j} m_i m_j \frac{Q_i \cdot Q_j}{\sqrt{1 - (Q_i \cdot Q_j)^2}}$. -/
@[nolint defsWithUnderscore]
noncomputable def curvedCotangentPotential {ι : Type*} [Fintype ι] (m : ι → ℝ)
    (Q : ι → Fin 3 → ℝ) : ℝ :=
  by
    classical
    exact ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
      (m i * m j) * ((Q i ⬝ᵥ Q j) / Real.sqrt (1 - (Q i ⬝ᵥ Q j) ^ 2))

/-- Definitional expansion of `curvedCotangentPotential`. -/
theorem curvedCotangentPotential_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) (Q : ι → Fin 3 → ℝ) :
    curvedCotangentPotential m Q =
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
        (m i * m j) * ((Q i ⬝ᵥ Q j) / Real.sqrt (1 - (Q i ⬝ᵥ Q j) ^ 2)) := by
  classical
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j; simp

/-- Evaluation of `curvedCotangentPotential`. -/
@[simp, grind =]
theorem curvedCotangentPotential_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) (Q : ι → Fin 3 → ℝ) :
    curvedCotangentPotential m Q =
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
        (m i * m j) * ((Q i ⬝ᵥ Q j) / Real.sqrt (1 - (Q i ⬝ᵥ Q j) ^ 2)) :=
  curvedCotangentPotential_def m Q

/-- `curvedCotangentPotential` is $\mathrm{SO}(3)$-invariant on `curvedCotangentDomain ι`. -/
theorem isSO3InvariantOn_curvedCotangentPotential {ι : Type*} [Fintype ι] (m : ι → ℝ) :
    IsSO3InvariantOn (curvedCotangentDomain ι) (curvedCotangentPotential m) := by
  classical
  intro R hR Q _ _
  have hRtR : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hR.1
  simp only [curvedCotangentPotential_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hdot : (R *ᵥ Q i) ⬝ᵥ (R *ᵥ Q j) = Q i ⬝ᵥ Q j := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hRtR,
      Matrix.one_mulVec]
  rw [hdot]

/-- `curvedCotangentPotential` is differentiable on `curvedCotangentDomain ι`. -/
theorem differentiableAt_curvedCotangentPotential {ι : Type*} [Fintype ι] (m : ι → ℝ)
    {Q : ι → Fin 3 → ℝ} (hQ : Q ∈ curvedCotangentDomain ι) :
    DifferentiableAt ℝ (curvedCotangentPotential m) Q := by
  classical
  have hsum_eq : curvedCotangentPotential m = fun X : ι → Fin 3 → ℝ ↦
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
        (m i * m j) * ((X i ⬝ᵥ X j) / Real.sqrt (1 - (X i ⬝ᵥ X j) ^ 2)) :=
    funext fun X ↦ curvedCotangentPotential_apply m X
  rw [hsum_eq]
  refine DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  have hlt1 : |Q i ⬝ᵥ Q j| < 1 := mem_curvedCotangentDomain_iff.mp hQ i j hij
  have hsq_lt : (Q i ⬝ᵥ Q j) ^ 2 < 1 := by
    nlinarith [abs_nonneg (Q i ⬝ᵥ Q j), sq_abs (Q i ⬝ᵥ Q j)]
  have hrad_pos : 0 < 1 - (Q i ⬝ᵥ Q j) ^ 2 := sub_pos.mpr hsq_lt
  have hcoord : ∀ k (a : Fin 3), DifferentiableAt ℝ (fun X : ι → Fin 3 → ℝ ↦ X k a) Q :=
    fun k a ↦ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) a).differentiableAt.comp
      Q (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ Fin 3 → ℝ) k).differentiableAt)
  have hdot_diff : DifferentiableAt ℝ (fun X : ι → Fin 3 → ℝ ↦ X i ⬝ᵥ X j) Q := by
    change DifferentiableAt ℝ (fun X ↦ ∑ a : Fin 3, X i a * X j a) Q
    exact DifferentiableAt.fun_sum fun a _ ↦ (hcoord i a).mul (hcoord j a)
  have hsqrt_diff : DifferentiableAt ℝ
      (fun X : ι → Fin 3 → ℝ ↦ Real.sqrt (1 - (X i ⬝ᵥ X j) ^ 2)) Q :=
    ((differentiableAt_const (1 : ℝ)).sub (hdot_diff.pow 2)).sqrt hrad_pos.ne'
  simpa only [div_eq_mul_inv] using
    (hdot_diff.fun_mul (hsqrt_diff.fun_inv (Real.sqrt_pos.mpr hrad_pos).ne')).const_mul
      (m i * m j)

/-! #### Particle kinetic energy, spatial angular momentum, and first integrals -/

/-- Total kinetic energy $K = \sum_i \frac{m_i}{2} |v_i|^2$ of a particle system. -/
@[nolint defsWithUnderscore]
noncomputable def particleKineticEnergy {ι : Type*} [Fintype ι] (m : ι → ℝ)
    (v : ι → Fin 3 → ℝ) : ℝ := ∑ i : ι, (m i / 2) * (v i ⬝ᵥ v i)

/-- Definitional expansion of `particleKineticEnergy`. -/
theorem particleKineticEnergy_def {ι : Type*} [Fintype ι] (m : ι → ℝ) (v : ι → Fin 3 → ℝ) :
    particleKineticEnergy m v = ∑ i : ι, (m i / 2) * (v i ⬝ᵥ v i) := by rfl

/-- Evaluation of `particleKineticEnergy`. -/
@[simp, grind =]
theorem particleKineticEnergy_apply {ι : Type*} [Fintype ι] (m : ι → ℝ) (v : ι → Fin 3 → ℝ) :
    particleKineticEnergy m v = ∑ i : ι, (m i / 2) * (v i ⬝ᵥ v i) := by rfl

/-- Total spatial angular momentum $c = \sum_i m_i (q_i \times v_i)$ of a particle system. -/
@[nolint defsWithUnderscore]
noncomputable def spatialAngularMomentum {ι : Type*} [Fintype ι] (m : ι → ℝ)
    (q v : ι → Fin 3 → ℝ) : Fin 3 → ℝ := ∑ i : ι, m i • (q i ⨯₃ v i)

/-- Definitional expansion of `spatialAngularMomentum`. -/
theorem spatialAngularMomentum_def {ι : Type*} [Fintype ι] (m : ι → ℝ) (q v : ι → Fin 3 → ℝ) :
    spatialAngularMomentum m q v = ∑ i : ι, m i • (q i ⨯₃ v i) := by rfl

/-- Evaluation of `spatialAngularMomentum`. -/
@[simp, grind =]
theorem spatialAngularMomentum_apply {ι : Type*} [Fintype ι] (m : ι → ℝ) (q v : ι → Fin 3 → ℝ) :
    spatialAngularMomentum m q v = ∑ i : ι, m i • (q i ⨯₃ v i) := by rfl

/-- Unconditional conservation of spatial angular momentum (derivative vanishes everywhere) along
any solution of `IsSphericalNBodySolution` with $\mathrm{SO}(3)$-invariant potential `U`. -/
theorem IsSphericalNBodySolution.spatialAngularMomentum_hasDerivAt_zero {ι : Type*} [Fintype ι]
    {m r : ι → ℝ} {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (hinv : IsSO3InvariantOn D U)
    {q : ℝ → ι → Fin 3 → ℝ} (hq : IsSphericalNBodySolution m r D U q) (t : ℝ) :
    HasDerivAt (fun s ↦ spatialAngularMomentum m (q s) (fun i ↦ deriv (fun u ↦ q u i) s)) 0 t := by
  have hsum : HasDerivAt
      (fun s ↦ ∑ i : ι, m i • (q s i ⨯₃ deriv (fun u ↦ q u i) s))
      (∑ i : ι, m i • (deriv (fun u ↦ q u i) t ⨯₃ deriv (fun u ↦ q u i) t +
        q t i ⨯₃ deriv (fun s ↦ deriv (fun u ↦ q u i) s) t)) t := by
    rw [hasDerivAt_pi]
    intro a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hcr := hasDerivAt_cross (hq.hasDerivAt_pos t i) (hq.hasDerivAt_vel t i)
    exact ((hasDerivAt_pi.mp hcr a).const_mul (m i)).congr_deriv (by simp)
  refine hsum.congr_deriv ?_
  have htorque : ∑ i : ι, m i • (deriv (fun u ↦ q u i) t ⨯₃ deriv (fun u ↦ q u i) t +
      q t i ⨯₃ deriv (fun s ↦ deriv (fun u ↦ q u i) s) t) =
      ∑ i : ι, q t i ⨯₃ partialGrad U (q t) i :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [cross_self, zero_add, ← LinearMap.map_smul, hq.cross_mul_smul_accel_eq t i]
  rw [htorque, sum_cross_partialGrad_eq_zero hD hinv (hq.mem_domain t)
    (hq.differentiableAt_potential t)]

/-- Unconditional constancy of spatial angular momentum along any solution of
`IsSphericalNBodySolution` with $\mathrm{SO}(3)$-invariant potential `U`. -/
theorem IsSphericalNBodySolution.spatialAngularMomentum_const {ι : Type*} [Fintype ι]
    {m r : ι → ℝ} {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (hinv : IsSO3InvariantOn D U)
    {q : ℝ → ι → Fin 3 → ℝ} (hq : IsSphericalNBodySolution m r D U q) (t₁ t₂ : ℝ) :
    spatialAngularMomentum m (q t₁) (fun i ↦ deriv (fun u ↦ q u i) t₁) =
      spatialAngularMomentum m (q t₂) (fun i ↦ deriv (fun u ↦ q u i) t₂) := by
  ext a
  exact is_const_of_deriv_eq_zero
    (fun s ↦
      (hasDerivAt_pi.mp (hq.spatialAngularMomentum_hasDerivAt_zero hD hinv s) a).differentiableAt)
    (fun s ↦ (hasDerivAt_pi.mp (hq.spatialAngularMomentum_hasDerivAt_zero hD hinv s) a).deriv)
    t₁ t₂

/-- Conservation of particle kinetic energy (zero time derivative) for a solution of
`IsSphericalNBodySolution` whose velocities take the rigid-rotation form `ω t ⨯₃ q t i`. -/
theorem particleKineticEnergy_hasDerivAt_zero_of_spatialVel {ι : Type*} [Fintype ι]
    {m r : ι → ℝ} {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (hinv : IsSO3InvariantOn D U)
    {q : ℝ → ι → Fin 3 → ℝ} (hq : IsSphericalNBodySolution m r D U q)
    {ω : ℝ → Fin 3 → ℝ}
    (hvel : ∀ t i, deriv (fun s ↦ q s i) t = ω t ⨯₃ q t i) (t : ℝ) :
    HasDerivAt (fun s ↦ particleKineticEnergy m (fun i ↦ deriv (fun u ↦ q u i) s)) 0 t := by
  obtain ⟨lam, hlam⟩ := hq.mul_smul_accel_eq
  have hsum : HasDerivAt
      (fun s ↦ ∑ i : ι, (m i / 2) * (deriv (fun u ↦ q u i) s ⬝ᵥ deriv (fun u ↦ q u i) s))
      (∑ i : ι, (m i / 2) * (2 * (deriv (fun u ↦ q u i) t ⬝ᵥ
        deriv (fun s ↦ deriv (fun u ↦ q u i) s) t))) t :=
    HasDerivAt.fun_sum fun i _ ↦
      ((hasDerivAt_dotProduct (hq.hasDerivAt_vel t i) (hq.hasDerivAt_vel t i)).congr_deriv
        (by rw [dotProduct_comm, two_mul])).const_mul (m i / 2)
  refine hsum.congr_deriv ?_
  calc ∑ i : ι, (m i / 2) * (2 * (deriv (fun u ↦ q u i) t ⬝ᵥ
          deriv (fun s ↦ deriv (fun u ↦ q u i) s) t))
      = ∑ i : ι, deriv (fun u ↦ q u i) t ⬝ᵥ
          (m i • deriv (fun s ↦ deriv (fun u ↦ q u i) s) t) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [dotProduct_smul, smul_eq_mul]; ring
    _ = ∑ i : ι, (ω t ⨯₃ q t i) ⬝ᵥ ((2 * lam t i) • q t i + partialGrad U (q t) i) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hvel t i, hlam t i]
    _ = ∑ i : ι, ω t ⬝ᵥ (q t i ⨯₃ partialGrad U (q t) i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm _ (q t i),
          dot_cross_self, mul_zero, zero_add, triple_product_permutation,
          triple_product_permutation, dotProduct_comm]
    _ = ω t ⬝ᵥ (∑ i : ι, q t i ⨯₃ partialGrad U (q t) i) := (dotProduct_sum _ _ _).symm
    _ = 0 := by
        rw [sum_cross_partialGrad_eq_zero hD hinv (hq.mem_domain t)
          (hq.differentiableAt_potential t), dotProduct_zero]

/-- Constancy of particle kinetic energy for a solution of `IsSphericalNBodySolution` with
rigid-rotation velocities `ω t ⨯₃ q t i`. -/
theorem particleKineticEnergy_const_of_spatialVel {ι : Type*} [Fintype ι]
    {m r : ι → ℝ} {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (hinv : IsSO3InvariantOn D U)
    {q : ℝ → ι → Fin 3 → ℝ} (hq : IsSphericalNBodySolution m r D U q)
    {ω : ℝ → Fin 3 → ℝ}
    (hvel : ∀ t i, deriv (fun s ↦ q s i) t = ω t ⨯₃ q t i) (t₁ t₂ : ℝ) :
    particleKineticEnergy m (fun i ↦ deriv (fun u ↦ q u i) t₁) =
      particleKineticEnergy m (fun i ↦ deriv (fun u ↦ q u i) t₂) :=
  is_const_of_deriv_eq_zero
    (fun s ↦
      (particleKineticEnergy_hasDerivAt_zero_of_spatialVel hD hinv hq hvel s).differentiableAt)
    (fun s ↦ (particleKineticEnergy_hasDerivAt_zero_of_spatialVel hD hinv hq hvel s).deriv)
    t₁ t₂

/-- Conservation of particle kinetic energy along a rotating `SO(3)` frame `q t i = R t *ᵥ Q i`. -/
theorem particleKineticEnergy_hasDerivAt_zero_of_frame {ι : Type*} [Fintype ι]
    {m r : ι → ℝ} {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (hinv : IsSO3InvariantOn D U)
    {R R' : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hSO : ∀ t, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRd : ∀ t i j, HasDerivAt (fun s ↦ R s i j) (R' t i j) t)
    {Q : ι → Fin 3 → ℝ} (hq : IsSphericalNBodySolution m r D U (fun t i ↦ R t *ᵥ Q i))
    (t : ℝ) :
    HasDerivAt
      (fun s ↦ particleKineticEnergy m (fun i ↦ R s *ᵥ (bodyAngularVel (R s) (R' s) ⨯₃ Q i)))
      0 t := by
  have hvel : ∀ s i,
      deriv (fun u ↦ R u *ᵥ Q i) s = spatialAngularVel (R s) (R' s) ⨯₃ (R s *ᵥ Q i) :=
    fun s i ↦ (hasDerivAt_rigidBody_vel (Filter.Eventually.of_forall hSO) (hRd s)).2.deriv
  have hbody : ∀ s i, R s *ᵥ (bodyAngularVel (R s) (R' s) ⨯₃ Q i) =
      deriv (fun u ↦ R u *ᵥ Q i) s :=
    fun s i ↦ (hasDerivAt_rigidBody_vel (Filter.Eventually.of_forall hSO) (hRd s)).1.deriv.symm
  simpa only [hbody] using
    particleKineticEnergy_hasDerivAt_zero_of_spatialVel hD hinv hq hvel t

/-- Constancy of particle kinetic energy along a rotating `SO(3)` frame `q t i = R t *ᵥ Q i`. -/
theorem particleKineticEnergy_const_of_frame {ι : Type*} [Fintype ι]
    {m r : ι → ℝ} {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (hinv : IsSO3InvariantOn D U)
    {R R' : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hSO : ∀ t, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRd : ∀ t i j, HasDerivAt (fun s ↦ R s i j) (R' t i j) t)
    {Q : ι → Fin 3 → ℝ} (hq : IsSphericalNBodySolution m r D U (fun t i ↦ R t *ᵥ Q i))
    (t₁ t₂ : ℝ) :
    particleKineticEnergy m (fun i ↦ R t₁ *ᵥ (bodyAngularVel (R t₁) (R' t₁) ⨯₃ Q i)) =
      particleKineticEnergy m (fun i ↦ R t₂ *ᵥ (bodyAngularVel (R t₂) (R' t₂) ⨯₃ Q i)) :=
  is_const_of_deriv_eq_zero
    (fun s ↦ (particleKineticEnergy_hasDerivAt_zero_of_frame hD hinv hSO hRd hq s).differentiableAt)
    (fun s ↦ (particleKineticEnergy_hasDerivAt_zero_of_frame hD hinv hSO hRd hq s).deriv)
    t₁ t₂

end SphericalNBody

/-! ### 3. Rotating frame, Euler equations, and principal axes -/

section RotatingFrameAndEuler

private lemma frame_body_accel_eq_raw {ι : Type*}
    {m r : ι → ℝ} {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    {R R' : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hSO : ∀ t, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRd : ∀ t i j, HasDerivAt (fun s ↦ R s i j) (R' t i j) t)
    {Ω Ω' : ℝ → Fin 3 → ℝ}
    (hΩ : ∀ t, Ω t = bodyAngularVel (R t) (R' t))
    (hΩd : ∀ t, HasDerivAt Ω (Ω' t) t)
    {Q : ι → Fin 3 → ℝ}
    (hq : IsSphericalNBodySolution m r D U (fun t i ↦ R t *ᵥ Q i)) :
    ∃ lam : ℝ → ι → ℝ, ∀ t i,
      m i • (Ω' t ⨯₃ Q i + Ω t ⨯₃ (Ω t ⨯₃ Q i)) =
        (2 * lam t i) • Q i + (R t)ᵀ *ᵥ partialGrad U (fun j ↦ R t *ᵥ Q j) i := by
  obtain ⟨lam, hlam⟩ := hq.mul_smul_accel_eq
  refine ⟨lam, fun t i ↦ ?_⟩
  have hSkew : (R t)ᵀ * R' t = TauCeti.crossProductMatrix ℝ (Ω t) := by
    rw [hΩ t]
    exact (crossProductMatrix_bodyAngularVel
      (Filter.Eventually.of_forall fun s ↦ (Matrix.mem_orthogonalGroup_iff' _ _).mp (hSO s).1)
      (hRd t)).symm
  have haccel : HasDerivAt (fun s ↦ deriv (fun u ↦ R u *ᵥ Q i) s)
      (R t *ᵥ (Ω' t ⨯₃ Q i + Ω t ⨯₃ (Ω t ⨯₃ Q i))) t := by
    have hvel_fun : (fun s ↦ deriv (fun u ↦ R u *ᵥ Q i) s) =
        fun s ↦ R s *ᵥ (Ω s ⨯₃ Q i) := funext fun s ↦ by
      rw [(hasDerivAt_rigidBody_vel (Filter.Eventually.of_forall hSO) (hRd s)).1.deriv, ← hΩ s]
    rw [hvel_fun]
    exact hasDerivAt_rigidBody_accel
      ((Matrix.mem_orthogonalGroup_iff _ _).mp (hSO t).1) hSkew (hRd t) (hΩd t)
  have heq_spatial := hlam t i
  rw [haccel.deriv] at heq_spatial
  have hmul := congrArg (fun v ↦ (R t)ᵀ *ᵥ v) heq_spatial
  have hRtR : (R t)ᵀ * R t = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp (hSO t).1
  rwa [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hRtR, Matrix.one_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hRtR, Matrix.one_mulVec] at hmul

/-- Moving-frame acceleration equations along a $C^2$ rotating frame
`q t i = R t *ᵥ Q i` with `R t ∈ SO(3)` and body angular velocity `Ω`:
$m_i (\dot{\Omega} \times Q_i + \Omega \times (\Omega \times Q_i)) =
2\lambda_i Q_i + \frac{\partial U}{\partial Q_i}(Q)$. -/
theorem rotatingFrame_body_accel_eq {ι : Type*}
    {m r : ι → ℝ} {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (hinv : IsSO3InvariantOn D U)
    {R R' : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hSO : ∀ t, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRd : ∀ t i j, HasDerivAt (fun s ↦ R s i j) (R' t i j) t)
    {Ω Ω' : ℝ → Fin 3 → ℝ}
    (hΩ : ∀ t, Ω t = bodyAngularVel (R t) (R' t))
    (hΩd : ∀ t, HasDerivAt Ω (Ω' t) t)
    {Q : ι → Fin 3 → ℝ} (hQ : Q ∈ D)
    (hq : IsSphericalNBodySolution m r D U (fun t i ↦ R t *ᵥ Q i)) :
    ∃ lam : ℝ → ι → ℝ, ∀ t i,
      m i • (Ω' t ⨯₃ Q i + Ω t ⨯₃ (Ω t ⨯₃ Q i)) =
        (2 * lam t i) • Q i + partialGrad U Q i := by
  obtain ⟨lam, hlam⟩ := frame_body_accel_eq_raw hSO hRd hΩ hΩd hq
  refine ⟨lam, fun t i ↦ ?_⟩
  rw [hlam t i, partialGrad_comp_specialOrthogonal hD hinv (hSO t) hQ (hq.mem_domain t)
    (hq.differentiableAt_potential t) i]

/-- Cross-product moving-frame equation:
$m_i \bigl(Q_i \times (\dot{\Omega} \times Q_i) +
\Omega \times (Q_i \times (\Omega \times Q_i))\bigr) =
Q_i \times \frac{\partial U}{\partial Q_i}(Q)$. -/
theorem rotatingFrame_cross_body_accel_eq {ι : Type*}
    {m r : ι → ℝ} {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (hinv : IsSO3InvariantOn D U)
    {R R' : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hSO : ∀ t, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRd : ∀ t i j, HasDerivAt (fun s ↦ R s i j) (R' t i j) t)
    {Ω Ω' : ℝ → Fin 3 → ℝ}
    (hΩ : ∀ t, Ω t = bodyAngularVel (R t) (R' t))
    (hΩd : ∀ t, HasDerivAt Ω (Ω' t) t)
    {Q : ι → Fin 3 → ℝ} (hQ : Q ∈ D)
    (hq : IsSphericalNBodySolution m r D U (fun t i ↦ R t *ᵥ Q i)) (t : ℝ) (i : ι) :
    m i • (Q i ⨯₃ (Ω' t ⨯₃ Q i) + Ω t ⨯₃ (Q i ⨯₃ (Ω t ⨯₃ Q i))) =
      Q i ⨯₃ partialGrad U Q i := by
  obtain ⟨lam, hlam⟩ := rotatingFrame_body_accel_eq hD hinv hSO hRd hΩ hΩd hQ hq
  have hcross := congrArg (fun v ↦ Q i ⨯₃ v) (hlam t i)
  rwa [LinearMap.map_smul, map_add, cross_cross_cross_eq_cross_cross (Q i) (Ω t),
    map_add, LinearMap.map_smul, cross_self, smul_zero, zero_add] at hcross

/-- Kinetic energy in terms of the body-frame inertia tensor:
$\sum_i \frac{m_i}{2} |R(\Omega \times Q_i)|^2 = \frac{1}{2} \Omega \cdot (I(m, Q) \Omega)$. -/
theorem particleKineticEnergy_eq_half_mulVec_inertiaTensor {ι : Type*} [Fintype ι]
    (m : ι → ℝ) {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (Q : ι → Fin 3 → ℝ) (Ω : Fin 3 → ℝ) :
    particleKineticEnergy m (fun i ↦ R *ᵥ (Ω ⨯₃ Q i)) =
      (1 / 2 : ℝ) * (Ω ⬝ᵥ (inertiaTensor m Q *ᵥ Ω)) := by
  have hRtR : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hR
  rw [particleKineticEnergy_apply, dotProduct_inertiaTensor_mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdot : (R *ᵥ (Ω ⨯₃ Q i)) ⬝ᵥ (R *ᵥ (Ω ⨯₃ Q i)) = (Ω ⨯₃ Q i) ⬝ᵥ (Ω ⨯₃ Q i) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hRtR,
      Matrix.one_mulVec]
  rw [hdot]; ring

/-- Spatial angular momentum in terms of the body-frame inertia tensor:
$c = R (I(m, Q)\Omega)$. -/
theorem spatialAngularMomentum_eq_mulVec_inertiaTensor {ι : Type*} [Fintype ι]
    (m : ι → ℝ) {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (Q : ι → Fin 3 → ℝ) (Ω : Fin 3 → ℝ) :
    spatialAngularMomentum m (fun i ↦ R *ᵥ Q i) (fun i ↦ R *ᵥ (Ω ⨯₃ Q i)) =
      R *ᵥ (inertiaTensor m Q *ᵥ Ω) := by
  rw [spatialAngularMomentum_apply, inertiaTensor_mulVec, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec_smul, Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup hR]

/-- Euler's matrix equation holds for the body angular velocity `Ω` along any rotating `SO(3)`
frame solving `IsSphericalNBodySolution`. -/
theorem isMatrixEulerSolution_of_sphericalNBodySolution_frame {ι : Type*} [Fintype ι]
    {m r : ι → ℝ} {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (hinv : IsSO3InvariantOn D U)
    {R R' : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hSO : ∀ t, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRd : ∀ t i j, HasDerivAt (fun s ↦ R s i j) (R' t i j) t)
    {Ω : ℝ → Fin 3 → ℝ} (hΩ : ∀ t, Ω t = bodyAngularVel (R t) (R' t))
    {Q : ι → Fin 3 → ℝ} (hq : IsSphericalNBodySolution m r D U (fun t i ↦ R t *ᵥ Q i)) :
    IsMatrixEulerSolution (inertiaTensor m Q) Ω := by
  rw [← isMatrixEulerSolution_iff_spatialAngularMomentum_const (fun t ↦ (hSO t).1) hRd hΩ]
  intro t
  have hc := hq.spatialAngularMomentum_hasDerivAt_zero hD hinv t
  have heq : (fun s ↦ spatialAngularMomentum m (fun i ↦ R s *ᵥ Q i)
      (fun i ↦ deriv (fun u ↦ R u *ᵥ Q i) s)) =
      fun s ↦ R s *ᵥ (inertiaTensor m Q *ᵥ Ω s) := by
    ext s a
    have hvel : (fun i ↦ deriv (fun u ↦ R u *ᵥ Q i) s) =
        fun i ↦ R s *ᵥ (Ω s ⨯₃ Q i) := by
      ext i b
      rw [(hasDerivAt_rigidBody_vel (Filter.Eventually.of_forall hSO) (hRd s)).1.deriv, ← hΩ s]
    rw [hvel, spatialAngularMomentum_eq_mulVec_inertiaTensor m (hSO s) Q (Ω s)]
  rwa [heq] at hc

/-- Principal-axis frame transformation: rotating a body frame `R(t)` by a constant
`U ∈ SO(3)` bringing `inertiaTensor m (fun i ↦ Uᵀ *ᵥ Q i)` to `Matrix.diagonal I` transforms
`IsMatrixEulerSolution (inertiaTensor m Q) Ω` to `IsMatrixEulerSolution (Matrix.diagonal I) Ω₁`
(and `IsPrincipalEulerSolution I Ω₁` when `I 0 ≠ 0`, `I 1 ≠ 0`, `I 2 ≠ 0`). -/
theorem principalFrame_rigidMotion_euler {ι : Type*} [Fintype ι]
    {m : ι → ℝ} {Q : ι → Fin 3 → ℝ}
    {R R' : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hSO : ∀ t, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRd : ∀ t i j, HasDerivAt (fun s ↦ R s i j) (R' t i j) t)
    {Ω : ℝ → Fin 3 → ℝ} (hΩ : ∀ t, Ω t = bodyAngularVel (R t) (R' t))
    (hEuler : IsMatrixEulerSolution (inertiaTensor m Q) Ω)
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {I : Fin 3 → ℝ} (hdiag : inertiaTensor m (fun i ↦ Uᵀ *ᵥ Q i) = Matrix.diagonal I) :
    let R₁ : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦ R t * U
    let R₁' : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦ R' t * U
    let Q₁ : ι → Fin 3 → ℝ := fun i ↦ Uᵀ *ᵥ Q i
    let Ω₁ : ℝ → Fin 3 → ℝ := fun t ↦ Uᵀ *ᵥ Ω t
    (∀ t, R₁ t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
      (∀ t i j, HasDerivAt (fun s ↦ R₁ s i j) (R₁' t i j) t) ∧
      (∀ t i, R₁ t *ᵥ Q₁ i = R t *ᵥ Q i) ∧
      (∀ t, bodyAngularVel (R₁ t) (R₁' t) = Ω₁ t) ∧
      IsMatrixEulerSolution (Matrix.diagonal I) Ω₁ ∧
      (I 0 ≠ 0 → I 1 ≠ 0 → I 2 ≠ 0 → IsPrincipalEulerSolution I Ω₁) := by
  intro R₁ R₁' Q₁ Ω₁
  have hUUt : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hU.1
  have hUt_SO : Uᵀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    transpose_mem_specialOrthogonalGroup hU
  have hdiag' : Uᵀ * inertiaTensor m Q * U = Matrix.diagonal I := by
    rw [inertiaTensor_congr_orthogonal hU.1 m Q, hdiag]
  have hR₁_d : ∀ t i j, HasDerivAt (fun s ↦ R₁ s i j) (R₁' t i j) t := fun t i j ↦ by
    simp only [R₁, R₁', Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun k _ ↦ (hRd t i k).mul_const (U k j)
  have hΩ₁_eq : ∀ t, bodyAngularVel (R₁ t) (R₁' t) = Ω₁ t := fun t ↦ by
    have hskew_eq : bodySkewMat (R₁ t) (R₁' t) = Uᵀ * bodySkewMat (R t) (R' t) * U := by
      simp only [bodySkewMat_def, R₁, R₁', Matrix.transpose_mul, Matrix.mul_assoc]
    have hskew_anti : (bodySkewMat (R t) (R' t))ᵀ = -bodySkewMat (R t) (R' t) :=
      transpose_bodySkewMat_eq_neg_of_mem (fun s ↦ (hSO s).1) (hRd t)
    rw [bodyAngularVel_def, hskew_eq,
      skewAxialVec_transpose_conj_of_mem_specialOrthogonalGroup hU hskew_anti,
      ← bodyAngularVel_def, ← hΩ t]
  have hEuler₁ : IsMatrixEulerSolution (Matrix.diagonal I) Ω₁ := fun t ↦ by
    have hfun : (fun s ↦ Matrix.diagonal I *ᵥ Ω₁ s) =
        fun s ↦ Uᵀ *ᵥ (inertiaTensor m Q *ᵥ Ω s) := funext fun s ↦ by
      dsimp only [Ω₁]
      rw [← hdiag', Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
        Matrix.mul_assoc, hUUt, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    have hmul := hasDerivAt_const_mulVec Uᵀ (hEuler t)
    have hcross : Uᵀ *ᵥ (-(Ω t ⨯₃ (inertiaTensor m Q *ᵥ Ω t))) =
        -(Ω₁ t ⨯₃ (Matrix.diagonal I *ᵥ Ω₁ t)) := by
      rw [Matrix.mulVec_neg, ← Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup hUt_SO]
      congr 2
      dsimp only [Ω₁]
      rw [← hdiag', Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
        Matrix.mul_assoc, hUUt, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    rwa [← hfun, hcross] at hmul
  refine ⟨fun t ↦ Submonoid.mul_mem _ (hSO t) hU, hR₁_d, fun t i ↦ ?_, hΩ₁_eq, hEuler₁,
    fun h0 h1 h2 ↦ (isMatrixEulerSolution_diagonal_iff h0 h1 h2 Ω₁).mp hEuler₁⟩
  dsimp only [R₁, Q₁]
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hUUt, Matrix.mul_one]

/-- Global principal-axis frame lift for a non-collinear rigid motion solving
`IsSphericalNBodySolution` with positive masses: produces a $C^2$ rotating frame `R(t) ∈ SO(3)`
and body configuration `Q` diagonalizing `inertiaTensor m Q = Matrix.diagonal I` with
$0 < I_0 \le I_1 \le I_2$, solving both `IsMatrixEulerSolution` and `IsPrincipalEulerSolution`,
together with the time-independent particle torque vectors `v_i`. -/
theorem exists_principalFrame_of_noncollinear_sphericalRigidMotion {ι : Type*} [Fintype ι]
    {m r : ι → ℝ} (hm : ∀ i, 0 < m i)
    {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (hinv : IsSO3InvariantOn D U)
    {q : ℝ → ι → Fin 3 → ℝ} (hq_sol : IsSphericalNBodySolution m r D U q)
    (hq_rigid : IsRigidMotion q) {i₀ i₁ : ι} (hcross : q 0 i₀ ⨯₃ q 0 i₁ ≠ 0) :
    ∃ (R R' : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (Q : ι → Fin 3 → ℝ)
      (Ω Ω' : ℝ → Fin 3 → ℝ) (I : Fin 3 → ℝ) (v : ι → Fin 3 → ℝ),
      (∀ t, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
      (∀ t i j, HasDerivAt (fun s ↦ R s i j) (R' t i j) t) ∧
      (∀ t i, q t i = R t *ᵥ Q i) ∧
      (∀ t, Ω t = bodyAngularVel (R t) (R' t)) ∧
      (∀ t, HasDerivAt Ω (Ω' t) t) ∧
      0 < I 0 ∧ I 0 ≤ I 1 ∧ I 1 ≤ I 2 ∧
      inertiaTensor m Q = Matrix.diagonal I ∧
      IsMatrixEulerSolution (Matrix.diagonal I) Ω ∧
      IsPrincipalEulerSolution I Ω ∧
      (∀ t i, Q i ⨯₃ (Ω' t ⨯₃ Q i) + Ω t ⨯₃ (Q i ⨯₃ (Ω t ⨯₃ Q i)) = v i) := by
  obtain ⟨R₀, R₀', Ω₀, Ω₀', hSO₀, _, hqR₀, hR₀d, hΩ₀, hΩ₀d, _, _⟩ :=
    exists_specialOrthogonal_frame_c2_of_isRigidMotion
      (fun t k ↦ hq_sol.hasDerivAt_pos t k) (fun t k ↦ hq_sol.hasDerivAt_vel t k)
      hq_rigid hcross
  obtain ⟨P, hP, I₀, I₁, I₂, hI₀_nn, h01, h12, hdiagP⟩ :=
    exists_principalAxes_inertiaTensor_nonneg (fun i ↦ (hm i).le) (q 0)
  let I : Fin 3 → ℝ := ![I₀, I₁, I₂]
  have hdiag : inertiaTensor m (fun i ↦ Pᵀ *ᵥ q 0 i) = Matrix.diagonal I := hdiagP
  have hq_frame0 : IsSphericalNBodySolution m r D U (fun t i ↦ R₀ t *ᵥ q 0 i) := by
    have heq : (fun t i ↦ R₀ t *ᵥ q 0 i) = q := funext fun t ↦ funext fun i ↦ (hqR₀ t i).symm
    rwa [heq]
  have hEuler₀ : IsMatrixEulerSolution (inertiaTensor m (q 0)) Ω₀ :=
    isMatrixEulerSolution_of_sphericalNBodySolution_frame hD hinv hSO₀ hR₀d hΩ₀ hq_frame0
  obtain ⟨hSO₁, hR₁d, hq₁, hΩ₁_eq, hEuler₁, hPrinc₁⟩ :=
    principalFrame_rigidMotion_euler hSO₀ hR₀d hΩ₀ hEuler₀ hP hdiag
  let Q : ι → Fin 3 → ℝ := fun i ↦ Pᵀ *ᵥ q 0 i
  let Ω₁ : ℝ → Fin 3 → ℝ := fun t ↦ Pᵀ *ᵥ Ω₀ t
  let Ω₁' : ℝ → Fin 3 → ℝ := fun t ↦ Pᵀ *ᵥ Ω₀' t
  have hPt_SO := transpose_mem_specialOrthogonalGroup hP
  have hI₀_ne : I 0 ≠ 0 := fun h0 ↦ by
    have hQcross : Q i₀ ⨯₃ Q i₁ = 0 :=
      principalMoment_eq_zero_cross_eq_zero hm hdiag (a := 0) h0 i₀ i₁
    have hmul : Pᵀ *ᵥ (q 0 i₀ ⨯₃ q 0 i₁) = 0 := by
      simpa only [Q, Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup hPt_SO] using hQcross
    have hPmul := congrArg (fun u ↦ P *ᵥ u) hmul
    rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff _ _).mp hP.1, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hPmul
    exact hcross hPmul
  have hI₀_pos : 0 < I 0 := lt_of_le_of_ne hI₀_nn (Ne.symm hI₀_ne)
  have hI₁_pos : 0 < I 1 := hI₀_pos.trans_le h01
  have hI₂_pos : 0 < I 2 := hI₁_pos.trans_le h12
  obtain ⟨lam, hlam⟩ := rotatingFrame_body_accel_eq hD hinv hSO₀ hR₀d hΩ₀ hΩ₀d
    (hq_sol.mem_domain 0) hq_frame0
  let v : ι → Fin 3 → ℝ := fun i ↦ Pᵀ *ᵥ ((m i)⁻¹ • (q 0 i ⨯₃ partialGrad U (q 0) i))
  have hv_eq : ∀ t i, Q i ⨯₃ (Ω₁' t ⨯₃ Q i) + Ω₁ t ⨯₃ (Q i ⨯₃ (Ω₁ t ⨯₃ Q i)) = v i := by
    intro t i
    have hcross₀ : m i • (q 0 i ⨯₃ (Ω₀' t ⨯₃ q 0 i) + Ω₀ t ⨯₃ (q 0 i ⨯₃ (Ω₀ t ⨯₃ q 0 i))) =
        q 0 i ⨯₃ partialGrad U (q 0) i := by
      have hc := congrArg (fun u ↦ q 0 i ⨯₃ u) (hlam t i)
      rwa [LinearMap.map_smul, map_add, cross_cross_cross_eq_cross_cross (q 0 i) (Ω₀ t),
        map_add, LinearMap.map_smul, cross_self, smul_zero, zero_add] at hc
    have hdiv := congrArg (fun u ↦ (m i)⁻¹ • u) hcross₀
    rw [smul_smul, inv_mul_cancel₀ (hm i).ne', one_smul] at hdiv
    have hmul := congrArg (fun u ↦ Pᵀ *ᵥ u) hdiv
    simpa only [Q, Ω₁, Ω₁', v, Matrix.mulVec_add,
      Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup hPt_SO] using hmul
  exact ⟨fun t ↦ R₀ t * P, fun t ↦ R₀' t * P, Q, Ω₁, Ω₁', I, v,
    hSO₁, hR₁d, fun t i ↦ (hqR₀ t i).trans (hq₁ t i).symm,
    fun t ↦ (hΩ₁_eq t).symm, fun t ↦ hasDerivAt_const_mulVec Pᵀ (hΩ₀d t),
    hI₀_pos, h01, h12, hdiag, hEuler₁, hPrinc₁ hI₀_pos.ne' hI₁_pos.ne' hI₂_pos.ne', hv_eq⟩

/-- If the body angular velocity `Ω` of a rotating frame `q t i = R t *ᵥ Q i` is constant in time,
then `q` is a relative equilibrium. -/
theorem isRelativeEquilibrium_of_const_bodyAngularVel_frame {ι : Type*}
    {R R' : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hSO : ∀ t, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRd : ∀ t i j, HasDerivAt (fun s ↦ R s i j) (R' t i j) t)
    {Ω : ℝ → Fin 3 → ℝ} (hΩ : ∀ t, Ω t = bodyAngularVel (R t) (R' t))
    {Q : ι → Fin 3 → ℝ} {q : ℝ → ι → Fin 3 → ℝ} (hq : ∀ t i, q t i = R t *ᵥ Q i)
    (hconst : ∀ t, Ω t = Ω 0) :
    IsRelativeEquilibrium q := by
  have hq_fun : q = fun t i ↦ R t *ᵥ Q i := funext fun t ↦ funext fun i ↦ hq t i
  rw [hq_fun]
  exact (isRelativeEquilibrium_of_bodyAngularVel_const hSO hRd
    (fun t ↦ (hΩ t).symm.trans (hconst t)) Q).2

/-- When `I 0 = I 1 = I 2 ≠ 0`, any solution of the diagonal Euler equations has constant body
angular velocity and induces a relative equilibrium. -/
theorem const_bodyAngularVel_of_isotropic_spherical {ι : Type*}
    {R R' : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hSO : ∀ t, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRd : ∀ t i j, HasDerivAt (fun s ↦ R s i j) (R' t i j) t)
    {Ω : ℝ → Fin 3 → ℝ} (hΩ : ∀ t, Ω t = bodyAngularVel (R t) (R' t))
    {Q : ι → Fin 3 → ℝ} {q : ℝ → ι → Fin 3 → ℝ} (hq : ∀ t i, q t i = R t *ᵥ Q i)
    {I : Fin 3 → ℝ} (hEuler : IsMatrixEulerSolution (Matrix.diagonal I) Ω)
    (h01 : I 0 = I 1) (h12 : I 1 = I 2) (hI0 : I 0 ≠ 0) :
    (∀ t, Ω t = Ω 0) ∧ IsRelativeEquilibrium q := by
  have hconst : ∀ t, Ω t = Ω 0 :=
    fun t ↦ const_of_isMatrixEulerSolution_diagonal_isotropic hEuler h01 h12 hI0 t
  exact ⟨hconst, isRelativeEquilibrium_of_const_bodyAngularVel_frame hSO hRd hΩ hq hconst⟩

/-- Full positive-mass isotropic rigidity: for positive masses `m i > 0`, when all three principal
moments coincide (`I 0 = I 1 = I 2`), the motion `q t i = R t *ᵥ Q i` is always a relative
equilibrium (including when `I 0 = I 1 = I 2 = 0`). -/
theorem isRelativeEquilibrium_of_isotropic_spherical {ι : Type*} [Fintype ι]
    {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    {R R' : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hSO : ∀ t, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRd : ∀ t i j, HasDerivAt (fun s ↦ R s i j) (R' t i j) t)
    {Ω : ℝ → Fin 3 → ℝ} (hΩ : ∀ t, Ω t = bodyAngularVel (R t) (R' t))
    {Q : ι → Fin 3 → ℝ} {I : Fin 3 → ℝ} (hdiag : inertiaTensor m Q = Matrix.diagonal I)
    {q : ℝ → ι → Fin 3 → ℝ} (hq : ∀ t i, q t i = R t *ᵥ Q i)
    (hEuler : IsMatrixEulerSolution (Matrix.diagonal I) Ω)
    (h01 : I 0 = I 1) (h12 : I 1 = I 2) :
    IsRelativeEquilibrium q := by
  by_cases hI0 : I 0 = 0
  · have hI2 : I 2 = 0 := h12.symm.trans (h01.symm.trans hI0)
    have h0_imp := (principalMoment_zero_eq_zero_imp hm hdiag hI0).1
    have h2_imp := (principalMoment_two_eq_zero_imp hm hdiag hI2).1
    have hQ0 : ∀ i, Q i = 0 := fun i ↦ by
      ext a; fin_cases a
      · exact (h2_imp i).1
      · exact (h2_imp i).2
      · exact (h0_imp i).2
    refine ⟨0, fun t i ↦ ?_⟩
    simp [hq t i, hq 0 i, hQ0 i]
  · exact (const_bodyAngularVel_of_isotropic_spherical hSO hRd hΩ hq hEuler h01 h12 hI0).2

end RotatingFrameAndEuler

/-! ### 4. Single-particle constant equations and Euler substitution -/

section SingleParticleAndCoefficients

/-- Constant body-frame single-particle torque vector
$v_i = m_i^{-1} Q_i \times \frac{\partial U}{\partial Q_i}(Q)$. -/
@[nolint defsWithUnderscore]
noncomputable def bodyParticleTorque {ι : Type*} (m : ι → ℝ) (U : (ι → Fin 3 → ℝ) → ℝ)
    (Q : ι → Fin 3 → ℝ) (i : ι) : Fin 3 → ℝ := (m i)⁻¹ • (Q i ⨯₃ partialGrad U Q i)

/-- Definitional expansion of `bodyParticleTorque`. -/
theorem bodyParticleTorque_def {ι : Type*} (m : ι → ℝ) (U : (ι → Fin 3 → ℝ) → ℝ)
    (Q : ι → Fin 3 → ℝ) (i : ι) :
    bodyParticleTorque m U Q i = (m i)⁻¹ • (Q i ⨯₃ partialGrad U Q i) := by rfl

/-- Evaluation of `bodyParticleTorque`. -/
@[simp, grind =]
theorem bodyParticleTorque_apply {ι : Type*} (m : ι → ℝ) (U : (ι → Fin 3 → ℝ) → ℝ)
    (Q : ι → Fin 3 → ℝ) (i : ι) (a : Fin 3) :
    bodyParticleTorque m U Q i a = ((m i)⁻¹ • (Q i ⨯₃ partialGrad U Q i)) a := by rfl

/-- Single-particle body-frame equation when `Q ∈ D` and `0 < m i`:
$Q_i \times (\dot{\Omega} \times Q_i) + \Omega \times (Q_i \times (\Omega \times Q_i)) = v_i$. -/
theorem bodyParticleTorque_eq_body_accel {ι : Type*}
    {m r : ι → ℝ} {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (hinv : IsSO3InvariantOn D U)
    {R R' : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hSO : ∀ t, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRd : ∀ t i j, HasDerivAt (fun s ↦ R s i j) (R' t i j) t)
    {Ω Ω' : ℝ → Fin 3 → ℝ}
    (hΩ : ∀ t, Ω t = bodyAngularVel (R t) (R' t))
    (hΩd : ∀ t, HasDerivAt Ω (Ω' t) t)
    {Q : ι → Fin 3 → ℝ} (hQ : Q ∈ D)
    (hq : IsSphericalNBodySolution m r D U (fun t i ↦ R t *ᵥ Q i))
    {i : ι} (hm : 0 < m i) (t : ℝ) :
    Q i ⨯₃ (Ω' t ⨯₃ Q i) + Ω t ⨯₃ (Q i ⨯₃ (Ω t ⨯₃ Q i)) = bodyParticleTorque m U Q i := by
  have hcross := rotatingFrame_cross_body_accel_eq hD hinv hSO hRd hΩ hΩd hQ hq t i
  have hdiv := congrArg (fun u ↦ (m i)⁻¹ • u) hcross
  rwa [smul_smul, inv_mul_cancel₀ hm.ne', one_smul] at hdiv

/-- Time-independent body-frame single-particle torque equations along any rotating `SO(3)` frame
`q t i = R t *ᵥ Q i` solving `IsSphericalNBodySolution`, without assuming `Q ∈ D` or
`SO(3)`-invariance of `D` (by pulling back to `R 0 *ᵥ Q ∈ D`). -/
theorem exists_bodyParticle_const_torque_of_frame {ι : Type*}
    {m r : ι → ℝ} (hm : ∀ i, 0 < m i)
    {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (hinv : IsSO3InvariantOn D U)
    {R R' : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hSO : ∀ t, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRd : ∀ t i j, HasDerivAt (fun s ↦ R s i j) (R' t i j) t)
    {Ω Ω' : ℝ → Fin 3 → ℝ}
    (hΩ : ∀ t, Ω t = bodyAngularVel (R t) (R' t))
    (hΩd : ∀ t, HasDerivAt Ω (Ω' t) t)
    {Q : ι → Fin 3 → ℝ}
    (hq : IsSphericalNBodySolution m r D U (fun t i ↦ R t *ᵥ Q i)) :
    ∃ v : ι → Fin 3 → ℝ, ∀ t i,
      Q i ⨯₃ (Ω' t ⨯₃ Q i) + Ω t ⨯₃ (Q i ⨯₃ (Ω t ⨯₃ Q i)) = v i := by
  obtain ⟨lam, hlam⟩ := frame_body_accel_eq_raw hSO hRd hΩ hΩd hq
  let q₀ : ι → Fin 3 → ℝ := fun j ↦ R 0 *ᵥ Q j
  refine ⟨fun i ↦ (m i)⁻¹ • (Q i ⨯₃ ((R 0)ᵀ *ᵥ partialGrad U q₀ i)), fun t i ↦ ?_⟩
  have hpgrad : (R t)ᵀ *ᵥ partialGrad U (fun j ↦ R t *ᵥ Q j) i =
      (R 0)ᵀ *ᵥ partialGrad U q₀ i := by
    let M : Matrix (Fin 3) (Fin 3) ℝ := R t * (R 0)ᵀ
    have hM : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
      Submonoid.mul_mem _ (hSO t) (transpose_mem_specialOrthogonalGroup (hSO 0))
    have hMq₀ : (fun j ↦ M *ᵥ q₀ j) = fun j ↦ R t *ᵥ Q j := funext fun j ↦ by
      simp only [M, q₀, Matrix.mulVec_mulVec, Matrix.mul_assoc,
        (Matrix.mem_orthogonalGroup_iff' _ _).mp (hSO 0).1, Matrix.mul_one]
    have hpull := partialGrad_comp_specialOrthogonal hD hinv hM (hq.mem_domain 0)
      (hMq₀ ▸ hq.mem_domain t) (hMq₀ ▸ hq.differentiableAt_potential t) i
    rw [hMq₀] at hpull
    have hR0pull := congrArg (fun u ↦ (R 0)ᵀ *ᵥ u) hpull
    have hleft : (R 0)ᵀ * Mᵀ = (R t)ᵀ := by
      simp only [M, Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc,
        (Matrix.mem_orthogonalGroup_iff' _ _).mp (hSO 0).1, Matrix.one_mul]
    rwa [Matrix.mulVec_mulVec, hleft] at hR0pull
  have hbody := hlam t i
  rw [hpgrad] at hbody
  have hcross := congrArg (fun u ↦ Q i ⨯₃ u) hbody
  rw [LinearMap.map_smul, map_add, cross_cross_cross_eq_cross_cross (Q i) (Ω t),
    map_add, LinearMap.map_smul, cross_self, smul_zero, zero_add] at hcross
  have hdiv := congrArg (fun u ↦ (m i)⁻¹ • u) hcross
  rwa [smul_smul, inv_mul_cancel₀ (hm i).ne', one_smul] at hdiv

/-- Matrix form of the single-particle cross-acceleration operator:
$Q \times (\Omega' \times Q) + \Omega \times (Q \times (\Omega \times Q)) =
(|Q|^2 E - Q Q^\mathsf{T})\Omega' + (Q \cdot \Omega)(Q \times \Omega)$. -/
theorem cross_cross_add_cross_cross_cross_eq (Q Ω Ω' : Fin 3 → ℝ) :
    Q ⨯₃ (Ω' ⨯₃ Q) + Ω ⨯₃ (Q ⨯₃ (Ω ⨯₃ Q)) =
      ((Q ⬝ᵥ Q) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - Matrix.vecMulVec Q Q) *ᵥ Ω' +
        (Q ⬝ᵥ Ω) • (Q ⨯₃ Ω) := by
  ext a
  fin_cases a <;>
    simp [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec,
      dotProduct, Fin.sum_univ_three] <;>
    ring

/-- Explicit $z$-component expansion for axisymmetric rotation with
$\dot{\Omega} = (-k\Omega_1, k\Omega_0, 0)^\mathsf{T}$. -/
theorem singleParticle_coord_two_axisymmetric (k : ℝ) (Q Ω : Fin 3 → ℝ) :
    (Q ⨯₃ (![-k * Ω 1, k * Ω 0, 0] ⨯₃ Q) + Ω ⨯₃ (Q ⨯₃ (Ω ⨯₃ Q))) 2 =
      (k * Q 2 * Q 0 + Q 2 * Ω 2 * Q 0) * Ω 1 +
        (-k * Q 2 * Q 1 - Q 2 * Ω 2 * Q 1) * Ω 0 +
        (Q 0 ^ 2 - Q 1 ^ 2) * (Ω 0 * Ω 1) +
        (Q 0 * Q 1) * (Ω 1 ^ 2 - Ω 0 ^ 2) := by
  simp; ring

/-- Axisymmetric $z$-component expansion evaluated on `Dynamics.eulerField I Ω` when `I 0 = I 1`. -/
theorem singleParticle_coord_two_eulerField_axisymmetric {I : Fin 3 → ℝ} (h01 : I 0 = I 1)
    (Q Ω : Fin 3 → ℝ) :
    let k : ℝ := ((I 2 - I 0) / I 0) * Ω 2
    (Q ⨯₃ (eulerField I Ω ⨯₃ Q) + Ω ⨯₃ (Q ⨯₃ (Ω ⨯₃ Q))) 2 =
      (k * Q 2 * Q 0 + Q 2 * Ω 2 * Q 0) * Ω 1 +
        (-k * Q 2 * Q 1 - Q 2 * Ω 2 * Q 1) * Ω 0 +
        (Q 0 ^ 2 - Q 1 ^ 2) * (Ω 0 * Ω 1) +
        (Q 0 * Q 1) * (Ω 1 ^ 2 - Ω 0 ^ 2) := by
  intro k
  have hf : eulerField I Ω = ![-k * Ω 1, k * Ω 0, 0] := by
    have h0 : eulerField I Ω 0 = (-k * Ω 1) := by
      simp only [eulerField_apply_zero, k, ← h01]; ring
    have h1 : eulerField I Ω 1 = k * Ω 0 := by
      simp only [eulerField_apply_one, k, ← h01]; ring
    have h2 : eulerField I Ω 2 = 0 := by simp [h01]
    ext a; fin_cases a <;> simp [h0, h1, h2]
  rw [hf]
  exact singleParticle_coord_two_axisymmetric k Q Ω

/-- Elimination of $\Omega_0^2$ via $2K$, $|C|^2$, and $\Omega_1^2$. -/
theorem sq_zero_eq_of_rotKineticEnergyTwo_angularMomentumNormSq {I Ω : Fin 3 → ℝ}
    {twoK normSqC : ℝ} (h0 : I 0 ≠ 0) (h02 : I 0 ≠ I 2)
    (hK : rotKineticEnergyTwo I Ω = twoK) (hC : angularMomentumNormSq I Ω = normSqC) :
    Ω 0 ^ 2 = (I 2 * twoK - normSqC) / (I 0 * (I 2 - I 0)) -
      (I 1 * (I 2 - I 1)) / (I 0 * (I 2 - I 0)) * Ω 1 ^ 2 := by
  have hsq := sq_zero_eq_of_energy_angularMomentum I Ω
  change _ at hsq
  rw [← rotKineticEnergyTwo_apply, ← angularMomentumNormSq_apply, hK, hC] at hsq
  have h20 : I 2 - I 0 ≠ 0 := sub_ne_zero.mpr h02.symm
  field_simp [h0, h20]; linarith

/-- Elimination of $\Omega_2^2$ via $2K$, $|C|^2$, and $\Omega_1^2$. -/
theorem sq_two_eq_of_rotKineticEnergyTwo_angularMomentumNormSq {I Ω : Fin 3 → ℝ}
    {twoK normSqC : ℝ} (h2 : I 2 ≠ 0) (h02 : I 0 ≠ I 2)
    (hK : rotKineticEnergyTwo I Ω = twoK) (hC : angularMomentumNormSq I Ω = normSqC) :
    Ω 2 ^ 2 = (normSqC - I 0 * twoK) / (I 2 * (I 2 - I 0)) -
      (I 1 * (I 1 - I 0)) / (I 2 * (I 2 - I 0)) * Ω 1 ^ 2 := by
  have hsq := sq_two_eq_of_energy_angularMomentum I Ω
  change _ at hsq
  rw [← rotKineticEnergyTwo_apply, ← angularMomentumNormSq_apply, hK, hC] at hsq
  have h20 : I 2 - I 0 ≠ 0 := sub_ne_zero.mpr h02.symm
  field_simp [h2, h20]; linarith

/-- Coefficient vector $c^i_{xy}$ of $\Omega_0 \Omega_1$ in the Euler-substituted single-particle
torque equation. -/
@[nolint defsWithUnderscore]
noncomputable def coefXY (I Q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-((I 0 - I 1 + I 2) / I 2) * (Q 2 * Q 0), ((-I 0 + I 1 + I 2) / I 2) * (Q 1 * Q 2),
    (Q 0 ^ 2 - Q 1 ^ 2) + ((I 0 - I 1) / I 2) * (Q 0 ^ 2 + Q 1 ^ 2)]

/-- Definitional expansion of `coefXY`. -/
theorem coefXY_def (I Q : Fin 3 → ℝ) : coefXY I Q =
    ![-((I 0 - I 1 + I 2) / I 2) * (Q 2 * Q 0), ((-I 0 + I 1 + I 2) / I 2) * (Q 1 * Q 2),
      (Q 0 ^ 2 - Q 1 ^ 2) + ((I 0 - I 1) / I 2) * (Q 0 ^ 2 + Q 1 ^ 2)] := by rfl

/-- Evaluation of `coefXY`. -/
@[simp, grind =]
theorem coefXY_apply (I Q : Fin 3 → ℝ) (a : Fin 3) : coefXY I Q a =
    (![-((I 0 - I 1 + I 2) / I 2) * (Q 2 * Q 0), ((-I 0 + I 1 + I 2) / I 2) * (Q 1 * Q 2),
      (Q 0 ^ 2 - Q 1 ^ 2) + ((I 0 - I 1) / I 2) * (Q 0 ^ 2 + Q 1 ^ 2)] : Fin 3 → ℝ) a := by rfl

/-- Coefficient vector $c^i_{yz}$ of $\Omega_1 \Omega_2$ in the Euler-substituted single-particle
torque equation. -/
@[nolint defsWithUnderscore]
noncomputable def coefYZ (I Q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(Q 1 ^ 2 - Q 2 ^ 2) + ((I 1 - I 2) / I 0) * (Q 1 ^ 2 + Q 2 ^ 2),
    -((I 0 + I 1 - I 2) / I 0) * (Q 0 * Q 1), ((I 0 - I 1 + I 2) / I 0) * (Q 2 * Q 0)]

/-- Definitional expansion of `coefYZ`. -/
theorem coefYZ_def (I Q : Fin 3 → ℝ) : coefYZ I Q =
    ![(Q 1 ^ 2 - Q 2 ^ 2) + ((I 1 - I 2) / I 0) * (Q 1 ^ 2 + Q 2 ^ 2),
      -((I 0 + I 1 - I 2) / I 0) * (Q 0 * Q 1), ((I 0 - I 1 + I 2) / I 0) * (Q 2 * Q 0)] := by rfl

/-- Evaluation of `coefYZ`. -/
@[simp, grind =]
theorem coefYZ_apply (I Q : Fin 3 → ℝ) (a : Fin 3) : coefYZ I Q a =
    (![(Q 1 ^ 2 - Q 2 ^ 2) + ((I 1 - I 2) / I 0) * (Q 1 ^ 2 + Q 2 ^ 2),
      -((I 0 + I 1 - I 2) / I 0) * (Q 0 * Q 1),
      ((I 0 - I 1 + I 2) / I 0) * (Q 2 * Q 0)] : Fin 3 → ℝ) a := by rfl

/-- Coefficient vector $c^i_{zx}$ of $\Omega_2 \Omega_0$ in the Euler-substituted single-particle
torque equation. -/
@[nolint defsWithUnderscore]
noncomputable def coefZX (I Q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![((I 0 + I 1 - I 2) / I 1) * (Q 0 * Q 1),
    (Q 2 ^ 2 - Q 0 ^ 2) + ((I 2 - I 0) / I 1) * (Q 2 ^ 2 + Q 0 ^ 2),
    ((I 0 - I 1 - I 2) / I 1) * (Q 1 * Q 2)]

/-- Definitional expansion of `coefZX`. -/
theorem coefZX_def (I Q : Fin 3 → ℝ) : coefZX I Q =
    ![((I 0 + I 1 - I 2) / I 1) * (Q 0 * Q 1),
      (Q 2 ^ 2 - Q 0 ^ 2) + ((I 2 - I 0) / I 1) * (Q 2 ^ 2 + Q 0 ^ 2),
      ((I 0 - I 1 - I 2) / I 1) * (Q 1 * Q 2)] := by rfl

/-- Evaluation of `coefZX`. -/
@[simp, grind =]
theorem coefZX_apply (I Q : Fin 3 → ℝ) (a : Fin 3) : coefZX I Q a =
    (![((I 0 + I 1 - I 2) / I 1) * (Q 0 * Q 1),
      (Q 2 ^ 2 - Q 0 ^ 2) + ((I 2 - I 0) / I 1) * (Q 2 ^ 2 + Q 0 ^ 2),
      ((I 0 - I 1 - I 2) / I 1) * (Q 1 * Q 2)] : Fin 3 → ℝ) a := by rfl

/-- Coefficient vector $c^i_{yy}$ of $\Omega_1^2$ in the Euler-substituted single-particle torque
equation. -/
@[nolint defsWithUnderscore]
noncomputable def coefYY (I Q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(-1 - (I 1 * (I 1 - I 0)) / (I 2 * (I 2 - I 0))) * (Q 1 * Q 2),
    (((I 0 ^ 2 + I 2 ^ 2 - I 1 * (I 0 + I 2)) * I 1) / ((I 0 - I 2) * I 2 * I 0)) * (Q 2 * Q 0),
    (1 + (I 1 * (I 1 - I 2)) / (I 0 * (I 0 - I 2))) * (Q 0 * Q 1)]

/-- Definitional expansion of `coefYY`. -/
theorem coefYY_def (I Q : Fin 3 → ℝ) : coefYY I Q =
    ![(-1 - (I 1 * (I 1 - I 0)) / (I 2 * (I 2 - I 0))) * (Q 1 * Q 2),
      (((I 0 ^ 2 + I 2 ^ 2 - I 1 * (I 0 + I 2)) * I 1) / ((I 0 - I 2) * I 2 * I 0)) * (Q 2 * Q 0),
      (1 + (I 1 * (I 1 - I 2)) / (I 0 * (I 0 - I 2))) * (Q 0 * Q 1)] := by rfl

/-- Evaluation of `coefYY`. -/
@[simp, grind =]
theorem coefYY_apply (I Q : Fin 3 → ℝ) (a : Fin 3) : coefYY I Q a =
    (![(-1 - (I 1 * (I 1 - I 0)) / (I 2 * (I 2 - I 0))) * (Q 1 * Q 2),
      (((I 0 ^ 2 + I 2 ^ 2 - I 1 * (I 0 + I 2)) * I 1) / ((I 0 - I 2) * I 2 * I 0)) * (Q 2 * Q 0),
      (1 + (I 1 * (I 1 - I 2)) / (I 0 * (I 0 - I 2))) * (Q 0 * Q 1)] : Fin 3 → ℝ) a := by rfl

/-- Constant term on the left-hand side of the Euler-substituted single-particle torque
equation ($c^i_0 = v_i - \mathrm{coefConst}(I, 2K, |C|^2, Q_i)$). -/
@[nolint defsWithUnderscore]
noncomputable def coefConst (I : Fin 3 → ℝ) (twoK normSqC : ℝ) (Q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![((normSqC - I 0 * twoK) / (I 2 * (I 2 - I 0))) * (Q 1 * Q 2),
    (((I 2 * twoK - normSqC) / (I 0 * (I 2 - I 0))) -
      ((normSqC - I 0 * twoK) / (I 2 * (I 2 - I 0)))) * (Q 2 * Q 0),
    -(((I 2 * twoK - normSqC) / (I 0 * (I 2 - I 0))) * (Q 0 * Q 1))]

/-- Definitional expansion of `coefConst`. -/
theorem coefConst_def (I : Fin 3 → ℝ) (twoK normSqC : ℝ) (Q : Fin 3 → ℝ) :
    coefConst I twoK normSqC Q = ![((normSqC - I 0 * twoK) / (I 2 * (I 2 - I 0))) * (Q 1 * Q 2),
      (((I 2 * twoK - normSqC) / (I 0 * (I 2 - I 0))) -
        ((normSqC - I 0 * twoK) / (I 2 * (I 2 - I 0)))) * (Q 2 * Q 0),
      -(((I 2 * twoK - normSqC) / (I 0 * (I 2 - I 0))) * (Q 0 * Q 1))] := by rfl

/-- Evaluation of `coefConst`. -/
@[simp, grind =]
theorem coefConst_apply (I : Fin 3 → ℝ) (twoK normSqC : ℝ) (Q : Fin 3 → ℝ) (a : Fin 3) :
    coefConst I twoK normSqC Q a = (![((normSqC - I 0 * twoK) / (I 2 * (I 2 - I 0))) * (Q 1 * Q 2),
      (((I 2 * twoK - normSqC) / (I 0 * (I 2 - I 0))) -
        ((normSqC - I 0 * twoK) / (I 2 * (I 2 - I 0)))) * (Q 2 * Q 0),
      -(((I 2 * twoK - normSqC) / (I 0 * (I 2 - I 0))) * (Q 0 * Q 1))] : Fin 3 → ℝ) a := by rfl

/-- Exact expansion of the single-particle Euler-substituted equation as a linear combination of
$\Omega_0 \Omega_1$, $\Omega_1 \Omega_2$, $\Omega_2 \Omega_0$, $\Omega_1^2$, and $1$. -/
theorem bodyParticle_eulerSubst_eq_coef_linearComb {I Ω Q : Fin 3 → ℝ} {twoK normSqC : ℝ}
    (h0 : I 0 ≠ 0) (h1 : I 1 ≠ 0) (h2 : I 2 ≠ 0) (h02 : I 0 ≠ I 2)
    (hK : rotKineticEnergyTwo I Ω = twoK) (hC : angularMomentumNormSq I Ω = normSqC) :
    Q ⨯₃ (eulerField I Ω ⨯₃ Q) + Ω ⨯₃ (Q ⨯₃ (Ω ⨯₃ Q)) =
      (Ω 0 * Ω 1) • coefXY I Q + (Ω 1 * Ω 2) • coefYZ I Q +
        (Ω 2 * Ω 0) • coefZX I Q + Ω 1 ^ 2 • coefYY I Q +
        coefConst I twoK normSqC Q := by
  have hsq0 := sq_zero_eq_of_rotKineticEnergyTwo_angularMomentumNormSq h0 h02 hK hC
  have hsq2 := sq_two_eq_of_rotKineticEnergyTwo_angularMomentumNormSq h2 h02 hK hC
  have h20 : I 2 - I 0 ≠ 0 := sub_ne_zero.mpr h02.symm
  have h02' : I 0 - I 2 ≠ 0 := sub_ne_zero.mpr h02
  have hrow0 : (Q ⨯₃ (eulerField I Ω ⨯₃ Q) + Ω ⨯₃ (Q ⨯₃ (Ω ⨯₃ Q))) 0 =
      ((Ω 0 * Ω 1) • coefXY I Q + (Ω 1 * Ω 2) • coefYZ I Q +
        (Ω 2 * Ω 0) • coefZX I Q + Ω 1 ^ 2 • coefYY I Q + coefConst I twoK normSqC Q) 0 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coefXY_apply, coefYZ_apply,
      coefZX_apply, coefYY_apply, coefConst_apply, PaperLib.Dynamics.crossProduct_apply_zero,
      PaperLib.Dynamics.crossProduct_apply_one, PaperLib.Dynamics.crossProduct_apply_two,
      eulerField_apply_zero, eulerField_apply_one, eulerField_apply_two, Matrix.cons_val_zero]
    conv_lhs => ring_nf
    rw [hsq2]; field_simp [h0, h1, h2, h20]; ring
  have hrow1 : (Q ⨯₃ (eulerField I Ω ⨯₃ Q) + Ω ⨯₃ (Q ⨯₃ (Ω ⨯₃ Q))) 1 =
      ((Ω 0 * Ω 1) • coefXY I Q + (Ω 1 * Ω 2) • coefYZ I Q +
        (Ω 2 * Ω 0) • coefZX I Q + Ω 1 ^ 2 • coefYY I Q + coefConst I twoK normSqC Q) 1 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coefXY_apply, coefYZ_apply,
      coefZX_apply, coefYY_apply, coefConst_apply, PaperLib.Dynamics.crossProduct_apply_zero,
      PaperLib.Dynamics.crossProduct_apply_one, PaperLib.Dynamics.crossProduct_apply_two,
      eulerField_apply_zero, eulerField_apply_one, eulerField_apply_two, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    conv_lhs => ring_nf
    rw [hsq0, hsq2]; field_simp [h0, h1, h2, h20, h02']; ring
  have hrow2 : (Q ⨯₃ (eulerField I Ω ⨯₃ Q) + Ω ⨯₃ (Q ⨯₃ (Ω ⨯₃ Q))) 2 =
      ((Ω 0 * Ω 1) • coefXY I Q + (Ω 1 * Ω 2) • coefYZ I Q +
        (Ω 2 * Ω 0) • coefZX I Q + Ω 1 ^ 2 • coefYY I Q + coefConst I twoK normSqC Q) 2 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coefXY_apply, coefYZ_apply,
      coefZX_apply, coefYY_apply, coefConst_apply, PaperLib.Dynamics.crossProduct_apply_zero,
      PaperLib.Dynamics.crossProduct_apply_one, PaperLib.Dynamics.crossProduct_apply_two,
      eulerField_apply_zero, eulerField_apply_one, eulerField_apply_two, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    conv_lhs => ring_nf
    rw [hsq0]; field_simp [h0, h1, h2, h20, h02']; ring
  ext a; fin_cases a
  · exact hrow0
  · exact hrow1
  · exact hrow2

end SingleParticleAndCoefficients

/-! ### 5. Positive and negative witnesses -/

section Witnesses

private noncomputable def cotangentWitnessCurve (t : ℝ) : Fin 2 → Fin 3 → ℝ :=
  fun i ↦ if i = 0 then
    ![Real.sqrt (1 / 2) * Real.cos (2 * t), Real.sqrt (1 / 2) * Real.sin (2 * t),
      Real.sqrt (1 / 2)]
  else
    ![-Real.sqrt (1 / 2) * Real.cos (2 * t), -Real.sqrt (1 / 2) * Real.sin (2 * t),
      Real.sqrt (1 / 2)]

private lemma cotangentWitness_dot_zero_one (t : ℝ) :
    cotangentWitnessCurve t 0 ⬝ᵥ cotangentWitnessCurve t 1 = 0 := by
  simp only [cotangentWitnessCurve, ↓reduceIte, Fin.isValue, one_ne_zero, dotProduct,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  calc Real.sqrt (1 / 2) * Real.cos (2 * t) * (-Real.sqrt (1 / 2) * Real.cos (2 * t)) +
        Real.sqrt (1 / 2) * Real.sin (2 * t) * (-Real.sqrt (1 / 2) * Real.sin (2 * t)) +
        Real.sqrt (1 / 2) * Real.sqrt (1 / 2)
      = Real.sqrt (1 / 2) ^ 2 * (1 - (Real.cos (2 * t) ^ 2 + Real.sin (2 * t) ^ 2)) := by ring
    _ = 0 := by rw [Real.cos_sq_add_sin_sq]; ring

private lemma cotangentWitness_partialGrad (t : ℝ) (i : Fin 2) :
    partialGrad (curvedCotangentPotential (fun _ ↦ 1)) (cotangentWitnessCurve t) i =
      (2 : ℝ) • cotangentWitnessCurve t (1 - i) := by
  let Q := cotangentWitnessCurve t
  let g : ℝ → ℝ := fun u ↦ u / Real.sqrt (1 - u ^ 2)
  have hg : HasDerivAt g 1 0 := by
    have hrad : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) 0 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub ((hasDerivAt_id (0 : ℝ)).fun_pow 2)
    have hsqrt : HasDerivAt (fun u : ℝ ↦ Real.sqrt (1 - u ^ 2)) 0 0 := by
      simpa using hrad.sqrt (by norm_num)
    simpa [g] using (hasDerivAt_id (0 : ℝ)).fun_div hsqrt (by norm_num)
  let proj : Fin 2 → Fin 3 → (Fin 2 → Fin 3 → ℝ) →L[ℝ] ℝ := fun k a ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) a).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Fin 3 → ℝ) k)
  let L : (Fin 2 → Fin 3 → ℝ) →L[ℝ] ℝ :=
    ∑ a : Fin 3, (Q 1 a • proj 0 a + Q 0 a • proj 1 a)
  have hφ : HasFDerivAt (fun X : Fin 2 → Fin 3 → ℝ ↦ X 0 ⬝ᵥ X 1) L Q := by
    have hterm : ∀ a : Fin 3, HasFDerivAt (fun X : Fin 2 → Fin 3 → ℝ ↦ X 0 a * X 1 a)
        (Q 1 a • proj 0 a + Q 0 a • proj 1 a) Q := fun a ↦ by
      have h0 : HasFDerivAt (fun X : Fin 2 → Fin 3 → ℝ ↦ X 0 a) (proj 0 a) Q :=
        (proj 0 a).hasFDerivAt
      have h1 : HasFDerivAt (fun X : Fin 2 → Fin 3 → ℝ ↦ X 1 a) (proj 1 a) Q :=
        (proj 1 a).hasFDerivAt
      simpa [add_comm] using h0.fun_mul h1
    simpa [dotProduct, L] using HasFDerivAt.fun_sum fun a _ ↦ hterm a
  have hU_eq : curvedCotangentPotential (fun _ ↦ 1) =
      fun X : Fin 2 → Fin 3 → ℝ ↦ 2 * g (X 0 ⬝ᵥ X 1) := by
    ext X
    have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    rw [curvedCotangentPotential_apply, Fin.sum_univ_two, he0, he1]
    simp only [Finset.sum_singleton, one_mul, dotProduct_comm (X 1) (X 0), g]; ring
  have hU_fderiv : HasFDerivAt (curvedCotangentPotential (fun _ ↦ 1)) ((2 : ℝ) • L) Q := by
    rw [hU_eq]
    have hg' : HasDerivAt g 1 (Q 0 ⬝ᵥ Q 1) := (cotangentWitness_dot_zero_one t).symm ▸ hg
    simpa only [Function.comp_def, one_smul] using (hg'.comp_hasFDerivAt Q hφ).const_mul 2
  ext a; rw [partialGrad_apply, hU_fderiv.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, L, FunLike.coe_sum,
    Finset.sum_apply, proj]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, sub_zero]; dsimp only [Q]
    simp [Pi.single_apply]
  · simp only [Fin.mk_one, Fin.isValue, sub_self]; dsimp only [Q]
    simp [Pi.single_apply]

/-- Positive active witness: rotating two-body solution of the curved cotangent $N$-body problem
on $\mathbb{S}^2$ (`curvedCotangentDomain (Fin 2)`), satisfying `IsSphericalNBodySolution`,
`IsRigidMotion`, `IsRelativeEquilibrium`, and non-constancy. -/
theorem exists_rotating_cotangent_sphericalNBodySolution :
    let m : Fin 2 → ℝ := fun _ ↦ 1
    let r : Fin 2 → ℝ := fun _ ↦ 1
    let q : ℝ → Fin 2 → Fin 3 → ℝ := fun t i ↦
      if i = 0 then
        ![Real.sqrt (1 / 2) * Real.cos (2 * t), Real.sqrt (1 / 2) * Real.sin (2 * t),
          Real.sqrt (1 / 2)]
      else
        ![-Real.sqrt (1 / 2) * Real.cos (2 * t), -Real.sqrt (1 / 2) * Real.sin (2 * t),
          Real.sqrt (1 / 2)]
    (∀ t, q t ∈ curvedCotangentDomain (Fin 2)) ∧
      IsSphericalNBodySolution m r (curvedCotangentDomain (Fin 2))
        (curvedCotangentPotential m) q ∧
      IsRigidMotion q ∧ IsRelativeEquilibrium q ∧ q (Real.pi / 4) 0 ≠ q 0 0 := by
  intro m r q
  change (∀ t, cotangentWitnessCurve t ∈ curvedCotangentDomain (Fin 2)) ∧
    IsSphericalNBodySolution m r (curvedCotangentDomain (Fin 2))
      (curvedCotangentPotential m) cotangentWitnessCurve ∧
    IsRigidMotion cotangentWitnessCurve ∧ IsRelativeEquilibrium cotangentWitnessCurve ∧
    cotangentWitnessCurve (Real.pi / 4) 0 ≠ cotangentWitnessCurve 0 0
  have hmem : ∀ t, cotangentWitnessCurve t ∈ curvedCotangentDomain (Fin 2) := fun t i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp
    · exact absurd rfl hij
    · rw [cotangentWitness_dot_zero_one t, abs_zero]; norm_num
    · rw [dotProduct_comm, cotangentWitness_dot_zero_one t, abs_zero]; norm_num
    · exact absurd rfl hij
  have hvel : ∀ t i, HasDerivAt (fun s ↦ cotangentWitnessCurve s i)
      (![0, 0, (2 : ℝ)] ⨯₃ cotangentWitnessCurve t i) t := fun t i ↦ by
    have hmul : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    have hcos := (Real.hasDerivAt_cos (2 * t)).comp t hmul
    have hsin := (Real.hasDerivAt_sin (2 * t)).comp t hmul
    rw [hasDerivAt_pi]; intro a
    fin_cases i <;> fin_cases a
    · exact (hcos.const_mul (Real.sqrt (1 / 2))).congr_deriv (by
        simp [cotangentWitnessCurve]; ring)
    · exact (hsin.const_mul (Real.sqrt (1 / 2))).congr_deriv (by
        simp [cotangentWitnessCurve]; ring)
    · simpa [cotangentWitnessCurve] using hasDerivAt_const t (Real.sqrt (1 / 2))
    · exact (hcos.const_mul (-Real.sqrt (1 / 2))).congr_deriv (by
        simp [cotangentWitnessCurve]; ring)
    · exact (hsin.const_mul (-Real.sqrt (1 / 2))).congr_deriv (by
        simp [cotangentWitnessCurve]; ring)
    · simpa [cotangentWitnessCurve] using hasDerivAt_const t (Real.sqrt (1 / 2))
  have haccel : ∀ t i, HasDerivAt (fun s ↦ deriv (fun u ↦ cotangentWitnessCurve u i) s)
      (![0, 0, (2 : ℝ)] ⨯₃ (![0, 0, (2 : ℝ)] ⨯₃ cotangentWitnessCurve t i)) t := fun t i ↦ by
    have hfn : (fun s ↦ deriv (fun u ↦ cotangentWitnessCurve u i) s) =
        fun s ↦ ![0, 0, (2 : ℝ)] ⨯₃ cotangentWitnessCurve s i :=
      funext fun s ↦ (hvel s i).deriv
    rw [hfn]
    simpa only [map_zero, LinearMap.zero_apply, zero_add] using
      hasDerivAt_cross (hasDerivAt_const t (![0, 0, (2 : ℝ)] : Fin 3 → ℝ)) (hvel t i)
  have hsol : IsSphericalNBodySolution m r (curvedCotangentDomain (Fin 2))
      (curvedCotangentPotential m) cotangentWitnessCurve := by
    refine ⟨fun _ _ ↦ -1, fun t ↦ ⟨hmem t,
      differentiableAt_curvedCotangentPotential m (hmem t), fun i ↦ ?_⟩⟩
    have hsphere : cotangentWitnessCurve t i ⬝ᵥ cotangentWitnessCurve t i = r i ^ 2 := by
      have hsq : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
        rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
      fin_cases i <;>
        · simp [cotangentWitnessCurve, r, dotProduct, Fin.sum_univ_three]
          linear_combination (1 / 2 : ℝ) * Real.cos_sq_add_sin_sq (2 * t) +
            (1 + Real.cos (2 * t) ^ 2 + Real.sin (2 * t) ^ 2) * hsq
    refine ⟨hsphere, (hvel t i).differentiableAt, (haccel t i).differentiableAt, ?_⟩
    rw [show m i = 1 from rfl, one_smul, (haccel t i).deriv, cotangentWitness_partialGrad t i]
    ext a; fin_cases i <;> fin_cases a <;> simp [cotangentWitnessCurve] <;> ring
  have hre : IsRelativeEquilibrium cotangentWitnessCurve :=
    ⟨![0, 0, 2], fun t i ↦ eq_exp_mulVec_of_hasDerivAt_cross (fun s ↦ hvel s i) t⟩
  have hnonconst : cotangentWitnessCurve (Real.pi / 4) 0 ≠ cotangentWitnessCurve 0 0 := by
    intro heq; have h0 := congrFun heq 0
    simp only [cotangentWitnessCurve, ↓reduceIte, Matrix.cons_val_zero, mul_zero, Real.cos_zero,
      mul_one, show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two] at h0
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2)]
  exact ⟨hmem, hsol, isRigidMotion_of_isRelativeEquilibrium hre, hre, hnonconst⟩

/-- Negative witness: the coordinate projection `Q ↦ Q 0 0` is not $\mathrm{SO}(3)$-invariant on
`curvedCotangentDomain (Fin 2)` (nor on `Set.univ`). -/
theorem not_isSO3InvariantOn_coord :
    ¬ IsSO3InvariantOn (curvedCotangentDomain (Fin 2)) (fun Q : Fin 2 → Fin 3 → ℝ ↦ Q 0 0) ∧
      ¬ IsSO3InvariantOn Set.univ (fun Q : Fin 2 → Fin 3 → ℝ ↦ Q 0 0) := by
  let Q : Fin 2 → Fin 3 → ℝ := fun i ↦ if i = 0 then ![1, 0, 0] else ![0, 1, 0]
  let R := (TauCeti.Matrix.SpecialOrthogonalGroup.coordinateRotation
    (R := ℝ) (0 : Fin 3) 1 (by decide) : Matrix (Fin 3) (Fin 3) ℝ)
  have hR_SO : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    (TauCeti.Matrix.SpecialOrthogonalGroup.coordinateRotation (R := ℝ) (0 : Fin 3) 1 (by decide)).2
  have hQ : Q ∈ curvedCotangentDomain (Fin 2) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp
    · exact absurd rfl hij
    · simp [Q, dotProduct, Fin.sum_univ_three]
    · simp [Q, dotProduct, Fin.sum_univ_three]
    · exact absurd rfl hij
  have hRQ : (fun i ↦ R *ᵥ Q i) ∈ curvedCotangentDomain (Fin 2) :=
    (curvedCotangentDomain_comp_orthogonal hR_SO.1 Q).mpr hQ
  have hne : (R *ᵥ Q 0) 0 ≠ Q 0 0 := by
    simp [R, Q, TauCeti.Matrix.SpecialOrthogonalGroup.coordinateRotation_mulVec]
  exact ⟨fun hinv ↦ hne (hinv R hR_SO Q hQ hRQ), fun hinv ↦ hne (hinv R hR_SO Q trivial trivial)⟩

/-- Negative witness on $\mathbb{S}^2$: two particles on the unit sphere where one orbits while
the other stays fixed fail `IsRigidMotion`. -/
theorem not_isRigidMotion_spherical_nonconst :
    let q : ℝ → Fin 2 → Fin 3 → ℝ := fun t i ↦
      if i = 0 then ![Real.cos t, Real.sin t, 0] else ![1, 0, 0]
    (∀ t i, q t i ⬝ᵥ q t i = 1) ∧ ¬ IsRigidMotion q := by
  intro q; refine ⟨fun t i ↦ ?_, fun hrig ↦ ?_⟩
  · fin_cases i <;> dsimp [q]
    · simp [dotProduct, Fin.sum_univ_three, ← sq]
    · simp [dotProduct, Fin.sum_univ_three]
  · have h := isRigidMotion_iff.mp hrig 0 Real.pi 0 1
    simp [q, dotProduct, Fin.sum_univ_three] at h; linarith

/-- Negative witness: radial scaling `q t _ = ![t + 1, 0, 0]` is neither a rigid motion nor a
spherical $N$-body solution. -/
theorem not_isSphericalNBodySolution_radialScaling :
    let q : ℝ → Fin 2 → Fin 3 → ℝ := fun t _ ↦ ![t + 1, 0, 0]
    ¬ IsRigidMotion q ∧
      ¬ IsSphericalNBodySolution (fun _ ↦ 1) (fun _ ↦ 1) Set.univ (fun _ ↦ 0) q := by
  intro q; refine ⟨fun hrig ↦ ?_, fun hsol ↦ ?_⟩
  · have h := isRigidMotion_iff.mp hrig 0 1 0 0
    simp [q, dotProduct, Fin.sum_univ_three] at h; norm_num at h
  · have h := hsol.dotProduct_self_eq 1 0
    simp [q, dotProduct, Fin.sum_univ_three] at h; norm_num at h

end Witnesses

end Papers.arxiv_2409_16545
