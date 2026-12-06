module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toshiaki Fujiwara, Ernesto Pérez-Chavela,
   Shuqiang Zhu, "Equivalence of Rigid Motions and Relative Equilibria in the N-Body Problem on
   the Two-Sphere", arXiv:2409.16545v2, https://arxiv.org/abs/2409.16545. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.RigidBody.EulerAngles
public import Papers.arxiv_2409_16545.Setting

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# $N$-Body Problem on $\mathbb{S}^2$: Symmetrical Case

Formalization of Section 4 of T. Fujiwara, E. Pérez-Chavela, and S. Q. Zhu,
*Equivalence of Rigid Motions and Relative Equilibria in the $N$-Body Problem on the
Two-Sphere* (`20250309Rigid-motion-revisionEPCTF.tex`):

1. **Degenerate / zero-eigenvalue case (Proposition 3)**:
   `isRelativeEquilibrium_of_principalMoment_eq_zero`, its rotating-frame variant
   `isRelativeEquilibrium_of_frame_principalMoment_eq_zero`, the axisymmetric `I 2 = 0`
   specializations `isRelativeEquilibrium_of_axisymmetric_zero_moment` and
   `isRelativeEquilibrium_of_frame_axisymmetric_zero_moment`, and the nonzero-angular-momentum
   Euler-angle kinematic specialization `eulerZXZ_axisymmetric_zero_moment_kinematics`.
2. **Non-degenerate axisymmetric case (Proposition 4)**:
   the core Euler-mode rigidity theorem `const_of_isPrincipalEulerSolution_axisymmetric_zero_one`,
   the rotating-frame theorems `const_bodyAngularVel_of_axisymmetric_zero_one`,
   `const_bodyAngularVel_of_axisymmetric_one_two` (via axis swap `0 ↔ 2`),
   `const_bodyAngularVel_of_axisymmetric_zero_two` (via axis swap `1 ↔ 2`), the sorted unified
   theorem `const_bodyAngularVel_of_symmetric_pos`, and the general unordered formulation
   `const_bodyAngularVel_of_symmetric_ne_zero`.
3. **Witnesses**:
   active rotating and `c = 0` stationary degenerate collinear witnesses
   (`exists_rotating_collinear_zero_moment_witness`, `exists_stationary_collinear_c_zero_witness`),
   an active rotating symmetric-positive curved cotangent witness
   (`exists_rotating_cotangent_symmetric_pos_witness`), and a negative witness showing that
   non-constant axisymmetric Euler precession cannot arise from a positive-mass spherical rigid
   motion (`not_sphericalRigidMotion_axisymmetric_precession`).

## Main declarations

- **Degenerate case**: `isRelativeEquilibrium_of_principalMoment_eq_zero`,
  `isRelativeEquilibrium_of_frame_principalMoment_eq_zero`,
  `isRelativeEquilibrium_of_axisymmetric_zero_moment`,
  `isRelativeEquilibrium_of_frame_axisymmetric_zero_moment`,
  `eulerZXZ_axisymmetric_zero_moment_kinematics` (all in `Papers.arxiv_2409_16545`).
- **Non-degenerate axisymmetric case**:
  `const_of_isPrincipalEulerSolution_axisymmetric_zero_one`,
  `const_bodyAngularVel_of_axisymmetric_zero_one`,
  `const_bodyAngularVel_of_axisymmetric_one_two`,
  `const_bodyAngularVel_of_axisymmetric_zero_two`,
  `const_bodyAngularVel_of_symmetric_pos`,
  `const_bodyAngularVel_of_symmetric_ne_zero`.
- **Witnesses**: `exists_rotating_collinear_zero_moment_witness`,
  `exists_stationary_collinear_c_zero_witness`,
  `exists_rotating_cotangent_symmetric_pos_witness`,
  `not_sphericalRigidMotion_axisymmetric_precession`.

## Source correspondence

From `20250309Rigid-motion-revisionEPCTF.tex` (Section 4):
- Proposition 3 (Section 4.1, lines 434–514):
  `isRelativeEquilibrium_of_principalMoment_eq_zero`,
  `isRelativeEquilibrium_of_frame_principalMoment_eq_zero`,
  `isRelativeEquilibrium_of_axisymmetric_zero_moment`,
  `isRelativeEquilibrium_of_frame_axisymmetric_zero_moment`,
  `eulerZXZ_axisymmetric_zero_moment_kinematics`.
- Proposition 4 (Section 4.3, lines 632–703):
  `const_of_isPrincipalEulerSolution_axisymmetric_zero_one`,
  `const_bodyAngularVel_of_axisymmetric_zero_one`,
  `const_bodyAngularVel_of_axisymmetric_one_two`,
  `const_bodyAngularVel_of_axisymmetric_zero_two`,
  `const_bodyAngularVel_of_symmetric_pos`,
  `const_bodyAngularVel_of_symmetric_ne_zero`.

## Formalization notes

- In the proof of Proposition 3 (lines 476–514), the paper uses Euler-angle angular momentum
  projections Eq. (18) to deduce $\cos\theta = 0$ from $I_z \Omega_z = |c| \cos\theta$ when
  $I_z = 0$, and then writes $\dot{\varphi} = |c| / I_x$. This argument implicitly assumes
  $|c| \ne 0$: when $c = 0$ (e.g., stationary collinear equilibria or pure rotation about the
  collinear symmetry axis), $\theta$ is unconstrained by $I_z \Omega_z = |c| \cos\theta$. Our
  proof routes through `Dynamics.isRelativeEquilibrium_of_collinear_c1_rigidMotion`, which
  establishes relative equilibrium unconditionally across all $c \in \mathbb{R}^3$ (including
  $c = 0$).
- In Proposition 4 (lines 632–703), the paper states the proposition for rigid motions with two
  equal eigenvalues and nonzero third eigenvalue without imposing sorted eigenvalue order, then
  WLOG reorders axes to `I 0 = I 1` and `I 2 ≠ 0`. We avoid assuming `Q ∈ D` or `D` being
  $\mathrm{SO}(3)$-invariant by anchoring the particle torque vectors at `q 0 = R 0 *ᵥ Q ∈ D`,
  allowing direct $\mathrm{SO}(3)$ axis-swap reductions to
  `const_bodyAngularVel_of_axisymmetric_zero_one`.
-/

public section

namespace Papers.arxiv_2409_16545

open Dynamics Matrix
open scoped Matrix

/-! ### 1. Degenerate / zero-eigenvalue case -/

section ZeroMoment

/-- General zero-eigenvalue rigidity: for positive masses `hm : ∀ i, 0 < m i`, an open
$\mathrm{SO}(3)$-invariant potential `(hD, hinv)`, and a spherical $N$-body rigid motion `q` whose
initial configuration `q 0` is related to a principal-axis body configuration `Q` via
`q 0 i = R₀ *ᵥ Q i` (`R₀ ∈ SO(3)`, `inertiaTensor m Q = Matrix.diagonal I`), if some principal
moment vanishes (`∃ a, I a = 0`), then `q` is a relative equilibrium (including when angular
momentum vanishes). -/
theorem isRelativeEquilibrium_of_principalMoment_eq_zero {ι : Type*} [Fintype ι]
    {m r : ι → ℝ} (hm : ∀ i, 0 < m i)
    {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (hinv : IsSO3InvariantOn D U)
    {q : ℝ → ι → Fin 3 → ℝ} (hq_sol : IsSphericalNBodySolution m r D U q)
    (hq_rigid : IsRigidMotion q)
    {R₀ : Matrix (Fin 3) (Fin 3) ℝ} (hR₀ : R₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {Q : ι → Fin 3 → ℝ} (hq₀ : ∀ i, q 0 i = R₀ *ᵥ Q i)
    {I : Fin 3 → ℝ} (hdiag : inertiaTensor m Q = Matrix.diagonal I)
    (hzero : ∃ a : Fin 3, I a = 0) :
    IsRelativeEquilibrium q := by
  obtain ⟨a, ha⟩ := hzero
  have hQcross : ∀ j k : ι, Q j ⨯₃ Q k = 0 :=
    fun j k ↦ principalMoment_eq_zero_cross_eq_zero hm hdiag ha j k
  have hcoll : ∀ j k : ι, q 0 j ⨯₃ q 0 k = 0 := fun j k ↦ by
    rw [hq₀ j, hq₀ k, Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup hR₀, hQcross j k,
      Matrix.mulVec_zero]
  let q' : ℝ → ι → Fin 3 → ℝ := fun t k ↦ deriv (fun s ↦ q s k) t
  have hq_deriv : ∀ t k, HasDerivAt (fun s ↦ q s k) (q' t k) t :=
    fun t k ↦ hq_sol.hasDerivAt_pos t k
  let c : Fin 3 → ℝ := spatialAngularMomentum m (q 0) (q' 0)
  have hc : ∀ t, ∑ i : ι, m i • (q t i ⨯₃ q' t i) = c := fun t ↦ by
    simpa only [c, spatialAngularMomentum_apply] using
      hq_sol.spatialAngularMomentum_const hD hinv t 0
  exact isRelativeEquilibrium_of_collinear_c1_rigidMotion hm hq_deriv hq_rigid hcoll hc

/-- Rotating-frame specialization of `isRelativeEquilibrium_of_principalMoment_eq_zero` when
`q t i = R t *ᵥ Q i` with `R t ∈ SO(3)` for all `t`. -/
theorem isRelativeEquilibrium_of_frame_principalMoment_eq_zero {ι : Type*} [Fintype ι]
    {m r : ι → ℝ} (hm : ∀ i, 0 < m i)
    {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (hinv : IsSO3InvariantOn D U)
    {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hSO : ∀ t, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {Q : ι → Fin 3 → ℝ} {q : ℝ → ι → Fin 3 → ℝ} (hq : ∀ t i, q t i = R t *ᵥ Q i)
    (hq_sol : IsSphericalNBodySolution m r D U q)
    {I : Fin 3 → ℝ} (hdiag : inertiaTensor m Q = Matrix.diagonal I)
    (hzero : ∃ a : Fin 3, I a = 0) :
    IsRelativeEquilibrium q := by
  have hq_rigid : IsRigidMotion q := by
    rw [show q = fun t i ↦ R t *ᵥ Q i from funext fun t ↦ funext fun i ↦ hq t i]
    exact isRigidMotionOn_of_orthogonal (fun t _ ↦ (hSO t).1) Q
  exact isRelativeEquilibrium_of_principalMoment_eq_zero hm hD hinv hq_sol hq_rigid
    (hSO 0) (hq 0) hdiag hzero

/-- Zero-moment rigidity (`I 2 = 0` specialization): when `I 2 = 0` (which automatically forces
`I 0 = I 1` by `Dynamics.principalMoment_two_eq_zero_imp`), the rigid motion `q` is a relative
equilibrium. -/
theorem isRelativeEquilibrium_of_axisymmetric_zero_moment {ι : Type*} [Fintype ι]
    {m r : ι → ℝ} (hm : ∀ i, 0 < m i)
    {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (hinv : IsSO3InvariantOn D U)
    {q : ℝ → ι → Fin 3 → ℝ} (hq_sol : IsSphericalNBodySolution m r D U q)
    (hq_rigid : IsRigidMotion q)
    {R₀ : Matrix (Fin 3) (Fin 3) ℝ} (hR₀ : R₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {Q : ι → Fin 3 → ℝ} (hq₀ : ∀ i, q 0 i = R₀ *ᵥ Q i)
    {I : Fin 3 → ℝ} (hdiag : inertiaTensor m Q = Matrix.diagonal I) (h2 : I 2 = 0) :
    IsRelativeEquilibrium q :=
  isRelativeEquilibrium_of_principalMoment_eq_zero hm hD hinv hq_sol hq_rigid hR₀ hq₀ hdiag ⟨2, h2⟩

/-- Rotating-frame `I 2 = 0` specialization of zero-moment rigidity (with `I 0 = I 1` automatic from
`Dynamics.principalMoment_two_eq_zero_imp`). -/
theorem isRelativeEquilibrium_of_frame_axisymmetric_zero_moment {ι : Type*} [Fintype ι]
    {m r : ι → ℝ} (hm : ∀ i, 0 < m i)
    {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (hinv : IsSO3InvariantOn D U)
    {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hSO : ∀ t, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {Q : ι → Fin 3 → ℝ} {q : ℝ → ι → Fin 3 → ℝ} (hq : ∀ t i, q t i = R t *ᵥ Q i)
    (hq_sol : IsSphericalNBodySolution m r D U q)
    {I : Fin 3 → ℝ} (hdiag : inertiaTensor m Q = Matrix.diagonal I) (h2 : I 2 = 0) :
    IsRelativeEquilibrium q :=
  isRelativeEquilibrium_of_frame_principalMoment_eq_zero hm hD hinv hSO hq hq_sol hdiag ⟨2, h2⟩

/-- Euler-angle kinematic reduction for zero third moment and nonzero angular momentum
$c = n_c e_2$ ($n_c \neq 0$): when $I_2 = 0$ and $I_0 = I_1 \neq 0$, the angular-momentum
projection `Matrix.diagonal I *ᵥ Ω = (eulerZXZ (φ t) (θ t) (ψ t))ᵀ *ᵥ (nc • ![0, 0, 1])`
forces `cos (θ t) = 0`, `sin (θ t) ^ 2 = 1`, constant precession rate `φ' = nc / I 0` (when
`θ' = 0`), and planar equatorial orientation `(eulerZXZ (φ t) (θ t) (ψ t)) *ᵥ ![0, 0, 1] =
![sin (φ t) * sin (θ t), -cos (φ t) * sin (θ t), 0]`. -/
theorem eulerZXZ_axisymmetric_zero_moment_kinematics {I : Fin 3 → ℝ}
    {φ θ ψ : ℝ → ℝ} {φ' ψ' t nc : ℝ} {R' : Matrix (Fin 3) (Fin 3) ℝ}
    (h2 : I 2 = 0) (h01 : I 0 = I 1) (h0_ne : I 0 ≠ 0) (hnc : nc ≠ 0)
    (hφ : HasDerivAt φ φ' t) (hθ : HasDerivAt θ 0 t) (hψ : HasDerivAt ψ ψ' t)
    (hR' : ∀ i j, HasDerivAt (fun s ↦ eulerZXZ (φ s) (θ s) (ψ s) i j) (R' i j) t)
    (hproj : Matrix.diagonal I *ᵥ bodyAngularVel (eulerZXZ (φ t) (θ t) (ψ t)) R' =
      (eulerZXZ (φ t) (θ t) (ψ t))ᵀ *ᵥ (nc • ![0, 0, 1])) :
    Real.cos (θ t) = 0 ∧ Real.sin (θ t) ^ 2 = 1 ∧ φ' = nc / I 0 ∧
      eulerZXZ (φ t) (θ t) (ψ t) *ᵥ ![0, 0, 1] =
        ![Real.sin (φ t) * Real.sin (θ t), -Real.cos (φ t) * Real.sin (θ t), 0] := by
  have hkin := bodyAngularVel_eulerZXZ hφ hθ hψ hR'
  obtain ⟨hp0, hp1, hp2⟩ := diagonal_mulVec_eulerZXZ_eq_of_spatial_e2 hproj
  have hcos : Real.cos (θ t) = 0 := by
    rw [h2, zero_mul] at hp2
    exact (mul_eq_zero.mp hp2.symm).resolve_left hnc
  have hsin2 : Real.sin (θ t) ^ 2 = 1 := by
    have hsc := Real.sin_sq_add_cos_sq (θ t)
    rw [hcos] at hsc
    linarith
  have hsin_ne : Real.sin (θ t) ≠ 0 := fun hs ↦ by
    rw [hs, zero_pow two_ne_zero] at hsin2; norm_num at hsin2
  have hω0 : bodyAngularVel (eulerZXZ (φ t) (θ t) (ψ t)) R' 0 =
      φ' * Real.sin (θ t) * Real.sin (ψ t) := by
    rw [hkin]; simp
  have hω1 : bodyAngularVel (eulerZXZ (φ t) (θ t) (ψ t)) R' 1 =
      φ' * Real.sin (θ t) * Real.cos (ψ t) := by
    rw [hkin]; simp
  rw [hω0] at hp0
  rw [hω1, ← h01] at hp1
  have hcomb : (I 0 * φ' * Real.sin (θ t)) * (Real.sin (ψ t) ^ 2 + Real.cos (ψ t) ^ 2) =
      (nc * Real.sin (θ t)) * (Real.sin (ψ t) ^ 2 + Real.cos (ψ t) ^ 2) := by
    calc (I 0 * φ' * Real.sin (θ t)) * (Real.sin (ψ t) ^ 2 + Real.cos (ψ t) ^ 2)
        = (I 0 * (φ' * Real.sin (θ t) * Real.sin (ψ t))) * Real.sin (ψ t) +
          (I 0 * (φ' * Real.sin (θ t) * Real.cos (ψ t))) * Real.cos (ψ t) := by ring
      _ = (nc * Real.sin (θ t) * Real.sin (ψ t)) * Real.sin (ψ t) +
          (nc * Real.sin (θ t) * Real.cos (ψ t)) * Real.cos (ψ t) := by rw [hp0, hp1]
      _ = (nc * Real.sin (θ t)) * (Real.sin (ψ t) ^ 2 + Real.cos (ψ t) ^ 2) := by ring
  rw [Real.sin_sq_add_cos_sq, mul_one, mul_one] at hcomb
  have hφ' : φ' = nc / I 0 := by
    have hmul : I 0 * φ' = nc := mul_right_cancel₀ hsin_ne (by linarith [hcomb])
    exact eq_div_of_mul_eq h0_ne (by linarith)
  refine ⟨hcos, hsin2, hφ', ?_⟩
  rw [eulerZXZ_mulVec_e2, hcos]

end ZeroMoment

/-! ### 2. Non-degenerate axisymmetric case -/

section SymmetricPositive

/-- Core axisymmetric torque-balance rigidity (`I 0 = I 1` and `0 < I 2`, with `0 ≤ m i`): any
principal-axis Euler solution `Ω` satisfying time-independent single-particle torque equations for
a nonnegative-mass diagonal inertia matrix `inertiaTensor m Q = Matrix.diagonal I` must be
constant. -/
theorem const_of_isPrincipalEulerSolution_axisymmetric_zero_one {ι : Type*} [Fintype ι]
    {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i) {Q : ι → Fin 3 → ℝ} {I : Fin 3 → ℝ} {Ω : ℝ → Fin 3 → ℝ}
    {v : ι → Fin 3 → ℝ} (hdiag : inertiaTensor m Q = Matrix.diagonal I)
    (hPrinc : IsPrincipalEulerSolution I Ω) (h01 : I 0 = I 1) (h2_pos : 0 < I 2)
    (hv : ∀ t i, Q i ⨯₃ (eulerField I (Ω t) ⨯₃ Q i) + Ω t ⨯₃ (Q i ⨯₃ (Ω t ⨯₃ Q i)) = v i)
    (t : ℝ) : Ω t = Ω 0 := by
  have htri2 : 0 ≤ I 0 + I 1 - I 2 := by
    rw [principalMoment_triangle_two hdiag]
    exact mul_nonneg two_pos.le (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hm i) (sq_nonneg _))
  have _h0_pos : 0 < I 0 := by linarith
  by_contra ht
  have hnc : ¬ ∀ s : ℝ, Ω s = Ω 0 := fun hall ↦ ht (hall t)
  have hΩ2 : ∀ s : ℝ, Ω s 2 = Ω 0 2 := fun s ↦ by
    have htrig := congrFun (eq_trig_of_isPrincipalEulerSolution_axisymmetric hPrinc h01 s) 2
    simpa only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using htrig
  let k : ℝ := ((I 2 - I 0) / I 0) * Ω 0 2
  have hcoord01 : ∀ i : ι, Q i 0 ^ 2 + Q i 1 ^ 2 = 0 := fun i ↦ by
    have hlin : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (-k * Q i 2 * Q i 1 - Q i 2 * Ω 0 2 * Q i 1) * Ω s 0 +
          (k * Q i 2 * Q i 0 + Q i 2 * Ω 0 2 * Q i 0) * Ω s 1 +
          (Q i 0 ^ 2 - Q i 1 ^ 2) * (Ω s 0 * Ω s 1) +
          (Q i 0 * Q i 1) * (Ω s 1 ^ 2 - Ω s 0 ^ 2) + (-v i 2) = 0 := fun s _ ↦ by
      have hv2 := congrFun (hv s i) 2
      have hexp := singleParticle_coord_two_eulerField_axisymmetric h01 (Q i) (Ω s)
      dsimp only at hexp
      rw [hΩ2 s] at hexp
      change _ = _ at hexp
      linarith [hv2, hexp]
    obtain ⟨_, _, hc3, hc4, _⟩ := linearIndependent_axisymmetric_euler_modes
      hPrinc h01 hnc (by norm_num : (0 : ℝ) < 1) hlin
    rcases mul_eq_zero.mp hc4 with h0 | h1
    · nlinarith [h0, hc3]
    · nlinarith [h1, hc3]
  have hI2 : I 2 = 0 := by
    rw [principalMoment_eq_diag_two hdiag]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hcoord01 i, mul_zero]
  exact h2_pos.ne' hI2

/-- Axisymmetric rotating-frame rigidity (`I 0 = I 1`, `0 < I 2`): along a rotating `SO(3)` frame
`q t i = R t *ᵥ Q i` solving `IsSphericalNBodySolution` with positive masses and open
$\mathrm{SO}(3)$-invariant potential `U`, if `inertiaTensor m Q = Matrix.diagonal I`,
`I 0 = I 1`, and `0 < I 2`, then `Ω` is constant and `q` is a relative equilibrium. -/
theorem const_bodyAngularVel_of_axisymmetric_zero_one {ι : Type*} [Fintype ι]
    {m r : ι → ℝ} (hm : ∀ i, 0 < m i)
    {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (hinv : IsSO3InvariantOn D U)
    {R R' : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hSO : ∀ t, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRd : ∀ t i j, HasDerivAt (fun s ↦ R s i j) (R' t i j) t)
    {Ω : ℝ → Fin 3 → ℝ} (hΩ : ∀ t, Ω t = bodyAngularVel (R t) (R' t))
    {Q : ι → Fin 3 → ℝ}
    (hq_sol : IsSphericalNBodySolution m r D U (fun t i ↦ R t *ᵥ Q i))
    {I : Fin 3 → ℝ} (hdiag : inertiaTensor m Q = Matrix.diagonal I)
    (h01 : I 0 = I 1) (h2_pos : 0 < I 2) :
    (∀ t, Ω t = Ω 0) ∧ IsRelativeEquilibrium (fun t i ↦ R t *ᵥ Q i) := by
  have hEuler : IsMatrixEulerSolution (Matrix.diagonal I) Ω := by
    rw [← hdiag]
    exact isMatrixEulerSolution_of_sphericalNBodySolution_frame hD hinv hSO hRd hΩ hq_sol
  have htri2 : 0 ≤ I 0 + I 1 - I 2 := by
    rw [principalMoment_triangle_two hdiag]
    exact mul_nonneg two_pos.le (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hm i).le (sq_nonneg _))
  have h0_pos : 0 < I 0 := by linarith
  have h1_pos : 0 < I 1 := h01 ▸ h0_pos
  have hPrinc : IsPrincipalEulerSolution I Ω :=
    (isMatrixEulerSolution_diagonal_iff h0_pos.ne' h1_pos.ne' h2_pos.ne' Ω).mp hEuler
  obtain ⟨v, hv⟩ := exists_bodyParticle_const_torque_of_frame hm hD hinv hSO hRd hΩ hPrinc hq_sol
  have hconst : ∀ t, Ω t = Ω 0 :=
    fun t ↦ const_of_isPrincipalEulerSolution_axisymmetric_zero_one (fun i ↦ (hm i).le)
      hdiag hPrinc h01 h2_pos hv t
  exact ⟨hconst, isRelativeEquilibrium_of_const_bodyAngularVel_frame hSO hRd hΩ
    (fun _ _ ↦ rfl) hconst⟩

private lemma const_bodyAngularVel_of_axisymmetric_swap {ι : Type*} [Fintype ι]
    {m r : ι → ℝ} (hm : ∀ i, 0 < m i)
    {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (hinv : IsSO3InvariantOn D U)
    {R R' : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hSO : ∀ t, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRd : ∀ t i j, HasDerivAt (fun s ↦ R s i j) (R' t i j) t)
    {Ω : ℝ → Fin 3 → ℝ} (hΩ : ∀ t, Ω t = bodyAngularVel (R t) (R' t))
    {Q : ι → Fin 3 → ℝ}
    (hq_sol : IsSphericalNBodySolution m r D U (fun t i ↦ R t *ᵥ Q i))
    {I : Fin 3 → ℝ} (hdiag : inertiaTensor m Q = Matrix.diagonal I)
    {a : Fin 3} (ha2 : a ≠ 2)
    (heq_swap : (I ∘ Equiv.swap a 2) 0 = (I ∘ Equiv.swap a 2) 1)
    (hpos_swap : 0 < (I ∘ Equiv.swap a 2) 2) :
    (∀ t, Ω t = Ω 0) ∧ IsRelativeEquilibrium (fun t i ↦ R t *ᵥ Q i) := by
  let P : Matrix (Fin 3) (Fin 3) ℝ :=
    (TauCeti.Matrix.SpecialOrthogonalGroup.coordinateRotation (R := ℝ) a 2 ha2 :
      Matrix (Fin 3) (Fin 3) ℝ)
  have hP : P ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    (TauCeti.Matrix.SpecialOrthogonalGroup.coordinateRotation (R := ℝ) a 2 ha2).2
  have hEuler : IsMatrixEulerSolution (inertiaTensor m Q) Ω :=
    isMatrixEulerSolution_of_sphericalNBodySolution_frame hD hinv hSO hRd hΩ hq_sol
  have hdiag₁ : inertiaTensor m (fun i ↦ Pᵀ *ᵥ Q i) = Matrix.diagonal (I ∘ Equiv.swap a 2) := by
    rw [← inertiaTensor_congr_orthogonal hP.1 m Q, hdiag,
      diagonal_conj_coordinateRotation (R := ℝ) a 2 ha2 I]
  obtain ⟨hSO₁, hR₁d, hq₁_eq, hΩ₁_eq, _, _⟩ :=
    principalFrame_rigidMotion_euler hSO hRd hΩ hEuler hP hdiag₁
  have hq₁_sol : IsSphericalNBodySolution m r D U
      (fun t i ↦ (R t * P) *ᵥ (Pᵀ *ᵥ Q i)) := by
    have hfun : (fun t i ↦ (R t * P) *ᵥ (Pᵀ *ᵥ Q i)) = fun t i ↦ R t *ᵥ Q i :=
      funext fun t ↦ funext fun i ↦ hq₁_eq t i
    rwa [hfun]
  obtain ⟨hconst₁, hre₁⟩ := const_bodyAngularVel_of_axisymmetric_zero_one hm hD hinv hSO₁ hR₁d
    (fun t ↦ (hΩ₁_eq t).symm) hq₁_sol hdiag₁ heq_swap hpos_swap
  have hPPt : P * Pᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hP.1
  have hconst : ∀ t, Ω t = Ω 0 := fun t ↦ by
    have hmul := congrArg (fun u ↦ P *ᵥ u) (hconst₁ t)
    simpa only [Matrix.mulVec_mulVec, hPPt, Matrix.one_mulVec] using hmul
  have hre : IsRelativeEquilibrium (fun t i ↦ R t *ᵥ Q i) := by
    have hfun : (fun t i ↦ (R t * P) *ᵥ (Pᵀ *ᵥ Q i)) = fun t i ↦ R t *ᵥ Q i :=
      funext fun t ↦ funext fun i ↦ hq₁_eq t i
    rwa [← hfun]
  exact ⟨hconst, hre⟩

/-- Axisymmetric rotating-frame rigidity (`I 1 = I 2`, `0 < I 0`): reduced directly to
`const_bodyAngularVel_of_axisymmetric_zero_one` via the `SO(3)` axis swap `0 ↔ 2`. -/
theorem const_bodyAngularVel_of_axisymmetric_one_two {ι : Type*} [Fintype ι]
    {m r : ι → ℝ} (hm : ∀ i, 0 < m i)
    {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (hinv : IsSO3InvariantOn D U)
    {R R' : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hSO : ∀ t, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRd : ∀ t i j, HasDerivAt (fun s ↦ R s i j) (R' t i j) t)
    {Ω : ℝ → Fin 3 → ℝ} (hΩ : ∀ t, Ω t = bodyAngularVel (R t) (R' t))
    {Q : ι → Fin 3 → ℝ}
    (hq_sol : IsSphericalNBodySolution m r D U (fun t i ↦ R t *ᵥ Q i))
    {I : Fin 3 → ℝ} (hdiag : inertiaTensor m Q = Matrix.diagonal I)
    (h12 : I 1 = I 2) (h0_pos : 0 < I 0) :
    (∀ t, Ω t = Ω 0) ∧ IsRelativeEquilibrium (fun t i ↦ R t *ᵥ Q i) :=
  const_bodyAngularVel_of_axisymmetric_swap hm hD hinv hSO hRd hΩ hq_sol hdiag
    (a := 0) (by decide)
    (by
      have hs0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := by decide
      have hs1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
      simp only [Function.comp_apply, hs0, hs1, h12])
    (by
      have hs2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
      simp only [Function.comp_apply, hs2, h0_pos])

/-- Axisymmetric rotating-frame rigidity (`I 0 = I 2`, `0 < I 1`): reduced directly to
`const_bodyAngularVel_of_axisymmetric_zero_one` via the `SO(3)` axis swap `1 ↔ 2`. -/
theorem const_bodyAngularVel_of_axisymmetric_zero_two {ι : Type*} [Fintype ι]
    {m r : ι → ℝ} (hm : ∀ i, 0 < m i)
    {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (hinv : IsSO3InvariantOn D U)
    {R R' : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hSO : ∀ t, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRd : ∀ t i j, HasDerivAt (fun s ↦ R s i j) (R' t i j) t)
    {Ω : ℝ → Fin 3 → ℝ} (hΩ : ∀ t, Ω t = bodyAngularVel (R t) (R' t))
    {Q : ι → Fin 3 → ℝ}
    (hq_sol : IsSphericalNBodySolution m r D U (fun t i ↦ R t *ᵥ Q i))
    {I : Fin 3 → ℝ} (hdiag : inertiaTensor m Q = Matrix.diagonal I)
    (h02 : I 0 = I 2) (h1_pos : 0 < I 1) :
    (∀ t, Ω t = Ω 0) ∧ IsRelativeEquilibrium (fun t i ↦ R t *ᵥ Q i) :=
  const_bodyAngularVel_of_axisymmetric_swap hm hD hinv hSO hRd hΩ hq_sol hdiag
    (a := 1) (by decide)
    (by
      have hs0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
      have hs1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
      simp only [Function.comp_apply, hs0, hs1, h02])
    (by
      have hs2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
      simp only [Function.comp_apply, hs2, h1_pos])

/-- Unified positive-moment symmetric rigidity in sorted principal moments `0 < I 0 ≤ I 1 ≤ I 2`
with `I 0 = I 1 ∨ I 1 = I 2`: `Ω` is constant and `fun t i ↦ R t *ᵥ Q i` is a relative
equilibrium. -/
theorem const_bodyAngularVel_of_symmetric_pos {ι : Type*} [Fintype ι]
    {m r : ι → ℝ} (hm : ∀ i, 0 < m i)
    {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (hinv : IsSO3InvariantOn D U)
    {R R' : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hSO : ∀ t, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRd : ∀ t i j, HasDerivAt (fun s ↦ R s i j) (R' t i j) t)
    {Ω : ℝ → Fin 3 → ℝ} (hΩ : ∀ t, Ω t = bodyAngularVel (R t) (R' t))
    {Q : ι → Fin 3 → ℝ}
    (hq_sol : IsSphericalNBodySolution m r D U (fun t i ↦ R t *ᵥ Q i))
    {I : Fin 3 → ℝ} (hdiag : inertiaTensor m Q = Matrix.diagonal I)
    (h0_pos : 0 < I 0) (h01_le : I 0 ≤ I 1) (h12_le : I 1 ≤ I 2)
    (hsym : I 0 = I 1 ∨ I 1 = I 2) :
    (∀ t, Ω t = Ω 0) ∧ IsRelativeEquilibrium (fun t i ↦ R t *ᵥ Q i) := by
  rcases hsym with h01 | h12
  · exact const_bodyAngularVel_of_axisymmetric_zero_one hm hD hinv hSO hRd hΩ hq_sol hdiag h01
      (h0_pos.trans_le (h01_le.trans h12_le))
  · exact const_bodyAngularVel_of_axisymmetric_one_two hm hD hinv hSO hRd hΩ hq_sol hdiag h12
      h0_pos

/-- General unordered axisymmetric rigidity: if two eigenvalues of the diagonal inertia tensor
coincide and the third is nonzero, then `Ω` is constant and `fun t i ↦ R t *ᵥ Q i` is a relative
equilibrium. -/
theorem const_bodyAngularVel_of_symmetric_ne_zero {ι : Type*} [Fintype ι]
    {m r : ι → ℝ} (hm : ∀ i, 0 < m i)
    {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (hinv : IsSO3InvariantOn D U)
    {R R' : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hSO : ∀ t, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRd : ∀ t i j, HasDerivAt (fun s ↦ R s i j) (R' t i j) t)
    {Ω : ℝ → Fin 3 → ℝ} (hΩ : ∀ t, Ω t = bodyAngularVel (R t) (R' t))
    {Q : ι → Fin 3 → ℝ}
    (hq_sol : IsSphericalNBodySolution m r D U (fun t i ↦ R t *ᵥ Q i))
    {I : Fin 3 → ℝ} (hdiag : inertiaTensor m Q = Matrix.diagonal I)
    (hsym : (I 0 = I 1 ∧ I 2 ≠ 0) ∨ (I 1 = I 2 ∧ I 0 ≠ 0) ∨ (I 0 = I 2 ∧ I 1 ≠ 0)) :
    (∀ t, Ω t = Ω 0) ∧ IsRelativeEquilibrium (fun t i ↦ R t *ᵥ Q i) := by
  have hnn : ∀ a : Fin 3, 0 ≤ I a :=
    fun a ↦ principalMoment_nonneg (fun i ↦ (hm i).le) hdiag a
  rcases hsym with ⟨h01, h2ne⟩ | ⟨h12, h0ne⟩ | ⟨h02, h1ne⟩
  · exact const_bodyAngularVel_of_axisymmetric_zero_one hm hD hinv hSO hRd hΩ hq_sol hdiag h01
      (lt_of_le_of_ne (hnn 2) h2ne.symm)
  · exact const_bodyAngularVel_of_axisymmetric_one_two hm hD hinv hSO hRd hΩ hq_sol hdiag h12
      (lt_of_le_of_ne (hnn 0) h0ne.symm)
  · exact const_bodyAngularVel_of_axisymmetric_zero_two hm hD hinv hSO hRd hΩ hq_sol hdiag h02
      (lt_of_le_of_ne (hnn 1) h1ne.symm)

end SymmetricPositive

/-! ### 3. Positive and negative witnesses -/

section Witnesses

private lemma isSO3InvariantOn_dot01 :
    IsSO3InvariantOn Set.univ (fun X : Fin 2 → Fin 3 → ℝ ↦ X 0 ⬝ᵥ X 1) :=
  isSO3InvariantOn_iff.mpr fun R hR X _ _ ↦ by
    have hRtR : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hR.1
    simp only [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hRtR,
      Matrix.one_mulVec]

private lemma differentiableAt_and_partialGrad_dot01 (X : Fin 2 → Fin 3 → ℝ) :
    DifferentiableAt ℝ (fun Y : Fin 2 → Fin 3 → ℝ ↦ Y 0 ⬝ᵥ Y 1) X ∧
      ∀ i : Fin 2,
        partialGrad (fun Y : Fin 2 → Fin 3 → ℝ ↦ Y 0 ⬝ᵥ Y 1) X i = X (1 - i) := by
  let proj : Fin 2 → Fin 3 → (Fin 2 → Fin 3 → ℝ) →L[ℝ] ℝ := fun k a ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) a).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Fin 3 → ℝ) k)
  have hU_fderiv : HasFDerivAt (fun Y : Fin 2 → Fin 3 → ℝ ↦ Y 0 ⬝ᵥ Y 1)
      (∑ a : Fin 3, (X 1 a • proj 0 a + X 0 a • proj 1 a)) X := by
    have hterm : ∀ a : Fin 3, HasFDerivAt (fun Y : Fin 2 → Fin 3 → ℝ ↦ Y 0 a * Y 1 a)
        (X 1 a • proj 0 a + X 0 a • proj 1 a) X := fun a ↦ by
      have h0 : HasFDerivAt (fun Y : Fin 2 → Fin 3 → ℝ ↦ Y 0 a) (proj 0 a) X :=
        (proj 0 a).hasFDerivAt
      have h1 : HasFDerivAt (fun Y : Fin 2 → Fin 3 → ℝ ↦ Y 1 a) (proj 1 a) X :=
        (proj 1 a).hasFDerivAt
      simpa [add_comm] using h0.fun_mul h1
    simpa [dotProduct] using HasFDerivAt.fun_sum fun a _ ↦ hterm a
  refine ⟨hU_fderiv.differentiableAt, fun i ↦ ?_⟩
  ext a
  rw [partialGrad_apply, hU_fderiv.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, proj]
  fin_cases i <;> simp [Pi.single_apply]

/-- Active positive witness for zero-moment collinear rigidity: non-constant rotating collinear
two-body solution on $\mathbb{S}^2$ with `I = ![2, 2, 0]`, solving `IsSphericalNBodySolution`
under the $\mathrm{SO}(3)$-invariant potential `U(X) = X 0 ⬝ᵥ X 1`, and verified to be a relative
equilibrium via `isRelativeEquilibrium_of_axisymmetric_zero_moment`. -/
theorem exists_rotating_collinear_zero_moment_witness :
    let m : Fin 2 → ℝ := fun _ ↦ 1
    let r : Fin 2 → ℝ := fun _ ↦ 1
    let U : (Fin 2 → Fin 3 → ℝ) → ℝ := fun X ↦ X 0 ⬝ᵥ X 1
    let Q : Fin 2 → Fin 3 → ℝ := ![ ![0, 0, 1], ![0, 0, -1] ]
    let q : ℝ → Fin 2 → Fin 3 → ℝ := fun t i ↦ rotMatX t *ᵥ Q i
    IsSO3InvariantOn Set.univ U ∧
      IsSphericalNBodySolution m r Set.univ U q ∧
      IsRigidMotion q ∧
      inertiaTensor m Q = Matrix.diagonal ![2, 2, 0] ∧
      IsRelativeEquilibrium q ∧
      q (Real.pi / 2) 0 ≠ q 0 0 := by
  intro m r U Q q
  have hinv : IsSO3InvariantOn Set.univ U := isSO3InvariantOn_dot01
  have hrig : IsRigidMotion q :=
    isRigidMotionOn_of_orthogonal (fun t _ ↦ (rotMatX_mem_specialOrthogonalGroup t).1) Q
  have hq_eq : ∀ t i, q t i = if i = 0 then ![0, -Real.sin t, Real.cos t] else
      ![0, Real.sin t, -Real.cos t] := fun t i ↦ by
    ext a
    fin_cases i <;> fin_cases a <;>
      simp [q, Q, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hvel : ∀ t i, HasDerivAt (fun s ↦ q s i)
      (if i = 0 then ![0, -Real.cos t, -Real.sin t] else ![0, Real.cos t, Real.sin t]) t := by
    intro t i
    have hq_fn : (fun s ↦ q s i) = fun s ↦ if i = 0 then ![0, -Real.sin s, Real.cos s] else
        ![0, Real.sin s, -Real.cos s] := funext fun s ↦ hq_eq s i
    rw [hq_fn, hasDerivAt_pi]
    intro a
    fin_cases i <;> fin_cases a
    · simpa using hasDerivAt_const t (0 : ℝ)
    · simpa using (Real.hasDerivAt_sin t).fun_neg
    · simpa using Real.hasDerivAt_cos t
    · simpa using hasDerivAt_const t (0 : ℝ)
    · simpa using Real.hasDerivAt_sin t
    · simpa using (Real.hasDerivAt_cos t).fun_neg
  have haccel : ∀ t i, HasDerivAt (fun s ↦ deriv (fun u ↦ q u i) s) (-q t i) t := fun t i ↦ by
    have hv_fn : (fun s ↦ deriv (fun u ↦ q u i) s) = fun s ↦
        if i = 0 then ![0, -Real.cos s, -Real.sin s] else ![0, Real.cos s, Real.sin s] :=
      funext fun s ↦ (hvel s i).deriv
    rw [hv_fn, hasDerivAt_pi]
    intro a
    fin_cases i <;> fin_cases a
    · simpa [hq_eq t 0] using hasDerivAt_const t (0 : ℝ)
    · simpa [hq_eq t 0] using (Real.hasDerivAt_cos t).fun_neg
    · simpa [hq_eq t 0] using (Real.hasDerivAt_sin t).fun_neg
    · simpa [hq_eq t 1] using hasDerivAt_const t (0 : ℝ)
    · simpa [hq_eq t 1] using Real.hasDerivAt_cos t
    · simpa [hq_eq t 1] using Real.hasDerivAt_sin t
  have hsol : IsSphericalNBodySolution m r Set.univ U q := by
    refine isSphericalNBodySolution_iff.mpr ⟨fun _ _ ↦ 0, fun t ↦
      ⟨trivial, (differentiableAt_and_partialGrad_dot01 (q t)).1, fun i ↦ ?_⟩⟩
    have hsphere : q t i ⬝ᵥ q t i = r i ^ 2 := by
      fin_cases i <;> simp [hq_eq t, r, dotProduct, Fin.sum_univ_three]
      · linear_combination Real.sin_sq_add_cos_sq t
      · linear_combination Real.sin_sq_add_cos_sq t
    refine ⟨hsphere, (hvel t i).differentiableAt, (haccel t i).differentiableAt, ?_⟩
    rw [show m i = 1 from rfl, one_smul, (haccel t i).deriv,
      (differentiableAt_and_partialGrad_dot01 (q t)).2 i]
    fin_cases i <;> simp [hq_eq t]
  have hdiag : inertiaTensor m Q = Matrix.diagonal ![2, 2, 0] :=
    inertiaTensor_unit_collinear_witness
  have hre : IsRelativeEquilibrium q :=
    isRelativeEquilibrium_of_axisymmetric_zero_moment (fun _ ↦ zero_lt_one) isOpen_univ hinv
      hsol hrig (rotMatX_mem_specialOrthogonalGroup 0)
      (fun _ ↦ by simp only [q, rotMatX_zero, Matrix.one_mulVec]) hdiag rfl
  have hnonconst : q (Real.pi / 2) 0 ≠ q 0 0 := fun h ↦ by
    have h1 := congrFun h 1
    simp [hq_eq] at h1
  exact ⟨hinv, hsol, hrig, hdiag, hre, hnonconst⟩

/-- Active zero-angular-momentum (`c = 0`) collinear witness: stationary antipodal particles at
`(0, 0, ±1)` solve `IsSphericalNBodySolution` with `c = 0`, showing that
`isRelativeEquilibrium_of_axisymmetric_zero_moment` covers the `c = 0` boundary without dividing
by `|c|`. -/
theorem exists_stationary_collinear_c_zero_witness :
    let m : Fin 2 → ℝ := fun _ ↦ 1
    let r : Fin 2 → ℝ := fun _ ↦ 1
    let U : (Fin 2 → Fin 3 → ℝ) → ℝ := fun X ↦ X 0 ⬝ᵥ X 1
    let Q : Fin 2 → Fin 3 → ℝ := ![ ![0, 0, 1], ![0, 0, -1] ]
    let q : ℝ → Fin 2 → Fin 3 → ℝ := fun _ i ↦ Q i
    IsSO3InvariantOn Set.univ U ∧
      IsSphericalNBodySolution m r Set.univ U q ∧
      IsRigidMotion q ∧
      inertiaTensor m Q = Matrix.diagonal ![2, 2, 0] ∧
      spatialAngularMomentum m (q 0) (fun i ↦ deriv (fun s ↦ q s i) 0) = 0 ∧
      IsRelativeEquilibrium q := by
  intro m r U Q q
  have hinv : IsSO3InvariantOn Set.univ U := isSO3InvariantOn_dot01
  have hrig : IsRigidMotion q := fun _ _ _ _ _ _ ↦ rfl
  have hsol : IsSphericalNBodySolution m r Set.univ U q := by
    refine isSphericalNBodySolution_iff.mpr ⟨fun _ _ ↦ 1 / 2, fun t ↦
      ⟨trivial, (differentiableAt_and_partialGrad_dot01 (q t)).1, fun i ↦ ?_⟩⟩
    have hsphere : q t i ⬝ᵥ q t i = r i ^ 2 := by
      fin_cases i <;> simp [q, Q, r, dotProduct, Fin.sum_univ_three]
    have h0 : (fun s ↦ deriv (fun _ : ℝ ↦ Q i) s) = fun _ ↦ (0 : Fin 3 → ℝ) :=
      funext fun s ↦ (hasDerivAt_const s (Q i)).deriv
    refine ⟨hsphere, (hasDerivAt_const t (Q i)).differentiableAt,
      by rw [h0]; exact (hasDerivAt_const t (0 : Fin 3 → ℝ)).differentiableAt, ?_⟩
    rw [h0, (hasDerivAt_const t (0 : Fin 3 → ℝ)).deriv, smul_zero,
      (differentiableAt_and_partialGrad_dot01 (q t)).2 i]
    ext a
    fin_cases i <;> fin_cases a <;> simp [q, Q]
  have hdiag : inertiaTensor m Q = Matrix.diagonal ![2, 2, 0] :=
    inertiaTensor_unit_collinear_witness
  have hc0 : spatialAngularMomentum m (q 0) (fun i ↦ deriv (fun s ↦ q s i) 0) = 0 := by
    have hd : ∀ i, deriv (fun s ↦ q s i) 0 = 0 := fun i ↦ (hasDerivAt_const (0 : ℝ) (Q i)).deriv
    simp [spatialAngularMomentum_apply, hd]
  have hre : IsRelativeEquilibrium q :=
    isRelativeEquilibrium_of_axisymmetric_zero_moment (fun _ ↦ zero_lt_one) isOpen_univ hinv
      hsol hrig (one_mem _) (fun _ ↦ by simp [q]) hdiag rfl
  exact ⟨hinv, hsol, hrig, hdiag, hc0, hre⟩

/-- Active positive witness for symmetric-positive rigidity
(`const_bodyAngularVel_of_symmetric_pos`): the rotating two-body curved cotangent-potential
solution on $\mathbb{S}^2$ written in a principal-axis frame with `I = ![1, 1, 2]`
(`0 < I 0 ≤ I 1 ≤ I 2`, `I 0 = I 1`), yielding constant body angular velocity `Ω t = Ω 0` and
non-constant relative equilibrium. -/
theorem exists_rotating_cotangent_symmetric_pos_witness :
    let m : Fin 2 → ℝ := fun _ ↦ 1
    let r : Fin 2 → ℝ := fun _ ↦ 1
    let U_rot : Matrix (Fin 3) (Fin 3) ℝ :=
      (TauCeti.Matrix.SpecialOrthogonalGroup.coordinateRotation (R := ℝ) (1 : Fin 3) 2
        (by decide) : Matrix (Fin 3) (Fin 3) ℝ)
    let R : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦ rotMatZ (2 * t) * U_rot
    let R' : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
      fun t ↦ (rotMatZ (2 * t) * TauCeti.crossProductMatrix ℝ ![0, 0, 2]) * U_rot
    let Q : Fin 2 → Fin 3 → ℝ :=
      ![ ![Real.sqrt (1 / 2), Real.sqrt (1 / 2), 0],
         ![-Real.sqrt (1 / 2), Real.sqrt (1 / 2), 0] ]
    let Ω : ℝ → Fin 3 → ℝ := fun t ↦ bodyAngularVel (R t) (R' t)
    (∀ t, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
      (∀ t i j, HasDerivAt (fun s ↦ R s i j) (R' t i j) t) ∧
      IsSphericalNBodySolution m r (curvedCotangentDomain (Fin 2))
        (curvedCotangentPotential m) (fun t i ↦ R t *ᵥ Q i) ∧
      inertiaTensor m Q = Matrix.diagonal ![1, 1, 2] ∧
      (∀ t, Ω t = Ω 0) ∧
      IsRelativeEquilibrium (fun t i ↦ R t *ᵥ Q i) ∧
      R (Real.pi / 4) *ᵥ Q 0 ≠ R 0 *ᵥ Q 0 := by
  intro m r U_rot R R' Q Ω
  have hU_SO : U_rot ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    (TauCeti.Matrix.SpecialOrthogonalGroup.coordinateRotation (R := ℝ) (1 : Fin 3) 2
      (by decide)).2
  have hSO : ∀ t, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    fun t ↦ Submonoid.mul_mem _ (rotMatZ_mem_specialOrthogonalGroup (2 * t)) hU_SO
  have hRd : ∀ t i j, HasDerivAt (fun s ↦ R s i j) (R' t i j) t := fun t i j ↦ by
    have hZ : ∀ a b, HasDerivAt (fun s ↦ rotMatZ (2 * s) a b)
        ((rotMatZ (2 * t) * TauCeti.crossProductMatrix ℝ ![0, 0, 2]) a b) t := fun a b ↦ by
      have hmul : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
      have hcomp := (hasDerivAt_rotMatZ (2 * t) a b).comp t hmul
      refine hcomp.congr_deriv ?_
      have hc : (2 : ℝ) • TauCeti.crossProductMatrix ℝ ![0, 0, 1] =
          TauCeti.crossProductMatrix ℝ ![0, 0, 2] := by
        rw [← map_smul]; congr 1; ext k; fin_cases k <;> simp
      simp only [Matrix.mul_apply, Fin.sum_univ_three]
      rw [← hc]
      simp; ring
    simp only [R, R', Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun k _ ↦ (hZ i k).mul_const (U_rot k j)
  obtain ⟨_, hsol_w, _, _, hnonconst_w⟩ := exists_rotating_cotangent_sphericalNBodySolution
  have hq_eq : (fun t i ↦ R t *ᵥ Q i) = fun t i ↦
      if i = 0 then
        ![Real.sqrt (1 / 2) * Real.cos (2 * t), Real.sqrt (1 / 2) * Real.sin (2 * t),
          Real.sqrt (1 / 2)]
      else
        ![-Real.sqrt (1 / 2) * Real.cos (2 * t), -Real.sqrt (1 / 2) * Real.sin (2 * t),
          Real.sqrt (1 / 2)] := by
    ext t i a
    have hU0 : U_rot *ᵥ Q 0 = ![Real.sqrt (1 / 2), 0, Real.sqrt (1 / 2)] := by
      ext b; fin_cases b <;>
        simp [U_rot, Q, TauCeti.Matrix.SpecialOrthogonalGroup.coordinateRotation_mulVec]
    have hU1 : U_rot *ᵥ Q 1 = ![-Real.sqrt (1 / 2), 0, Real.sqrt (1 / 2)] := by
      ext b; fin_cases b <;>
        simp [U_rot, Q, TauCeti.Matrix.SpecialOrthogonalGroup.coordinateRotation_mulVec]
    simp only [R, ← Matrix.mulVec_mulVec]
    rcases (show i = 0 ∨ i = 1 from by fin_cases i <;> decide) with rfl | rfl
    · rw [hU0]
      fin_cases a <;>
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, rotMatZ_apply, Fin.zero_eta,
          Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ite_true] <;>
        ring
    · rw [hU1]
      fin_cases a <;>
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, rotMatZ_apply, Fin.zero_eta,
          Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_ne_zero, ite_false] <;>
        ring
  have hsol : IsSphericalNBodySolution m r (curvedCotangentDomain (Fin 2))
      (curvedCotangentPotential m) (fun t i ↦ R t *ᵥ Q i) := by
    rwa [hq_eq]
  have hdiag : inertiaTensor m Q = Matrix.diagonal ![1, 1, 2] := by
    ext a b
    have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
      norm_num
    fin_cases a <;> fin_cases b <;>
      simp [inertiaTensor_apply, m, Q, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two] <;>
      norm_num [hsq]
  obtain ⟨hconst, hre⟩ := const_bodyAngularVel_of_symmetric_pos (fun _ ↦ zero_lt_one)
    (isOpen_curvedCotangentDomain (Fin 2)) (isSO3InvariantOn_curvedCotangentPotential m)
    hSO hRd (fun _ ↦ rfl) hsol hdiag (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl)
  have hnonconst : R (Real.pi / 4) *ᵥ Q 0 ≠ R 0 *ᵥ Q 0 := by
    rw [congrFun (congrFun hq_eq (Real.pi / 4)) 0, congrFun (congrFun hq_eq 0) 0]
    exact hnonconst_w
  exact ⟨hSO, hRd, hsol, hdiag, hconst, hre, hnonconst⟩

/-- Negative witness for axisymmetric rigidity: the non-constant axisymmetric Euler precession
`t ↦ ![Real.cos t, Real.sin t, 1]` with `I = ![1, 1, 2]` (which satisfies both
`IsPrincipalEulerSolution ![1, 1, 2]` and `IsMatrixEulerSolution (Matrix.diagonal ![1, 1, 2])`)
cannot be realized as the body angular velocity of any positive-mass spherical $N$-body rigid
motion `q t i = R t *ᵥ Q i` with `inertiaTensor m Q = Matrix.diagonal ![1, 1, 2]` and
$\mathrm{SO}(3)$-invariant potential on an open domain `D` (even without assuming `Q ∈ D`). -/
theorem not_sphericalRigidMotion_axisymmetric_precession {ι : Type*} [Fintype ι] :
    let Ω : ℝ → Fin 3 → ℝ := fun t ↦ ![Real.cos t, Real.sin t, 1]
    IsPrincipalEulerSolution ![1, 1, 2] Ω ∧
      IsMatrixEulerSolution (Matrix.diagonal ![1, 1, 2]) Ω ∧
      ¬ ∃ (m r : ι → ℝ) (D : Set (ι → Fin 3 → ℝ)) (U : (ι → Fin 3 → ℝ) → ℝ)
          (R R' : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (Q : ι → Fin 3 → ℝ),
        (∀ i, 0 < m i) ∧ IsOpen D ∧ IsSO3InvariantOn D U ∧
          (∀ t, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
          (∀ t i j, HasDerivAt (fun s ↦ R s i j) (R' t i j) t) ∧
          (∀ t, Ω t = bodyAngularVel (R t) (R' t)) ∧
          IsSphericalNBodySolution m r D U (fun t i ↦ R t *ᵥ Q i) ∧
          inertiaTensor m Q = Matrix.diagonal ![1, 1, 2] := by
  intro Ω
  refine ⟨isPrincipalEulerSolution_axisymmetric_witness.1,
    isPrincipalEulerSolution_axisymmetric_witness.2.1, ?_⟩
  rintro ⟨m, r, D, U, R, R', Q, hm, hD, hinv, hSO, hRd, hΩ, hsol, hdiag⟩
  have hconst := (const_bodyAngularVel_of_axisymmetric_zero_one hm hD hinv hSO hRd hΩ hsol hdiag
    rfl (by norm_num)).1 Real.pi
  exact isPrincipalEulerSolution_axisymmetric_witness.2.2 hconst

end Witnesses

end Papers.arxiv_2409_16545
