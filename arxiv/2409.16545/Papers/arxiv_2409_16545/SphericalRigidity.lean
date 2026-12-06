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

import Mathlib.Analysis.Calculus.Deriv.Mul
import Papers.arxiv_2409_16545.Asymmetrical
import Papers.arxiv_2409_16545.Symmetrical

/-!
# $N$-Body Problem on $\mathbb{S}^2$: Proof of Theorem 1

Formalization of Section 6 and the main spherical theorem (Theorem 1) of T. Fujiwara,
E. Pérez-Chavela, and S. Q. Zhu, *Equivalence of Rigid Motions and Relative Equilibria in the
$N$-Body Problem on the Two-Sphere*
(`20250309Rigid-motion-revisionEPCTF.tex`):

1. **Principal-moment positivity criteria**: non-vanishing of at least two principal moments when
   some particle is nonzero (`not_two_principalMoments_eq_zero_of_exists_ne_zero`,
   `principalMoment_one_two_pos_of_exists_ne_zero`), and strict positivity of all three moments in
   the isotropic $\mathbb{S}^2$ case (`isotropic_principalMoment_pos_of_unitSphere`).
2. **Unified diagonal rotating-frame rigidity (Section 6)**: combining Cases 1 (isotropic), 2
   (`Symmetrical`), and 3 (`Asymmetrical`), any rotating $\mathrm{SO}(3)$ frame solving
   `IsSphericalNBodySolution` has constant body angular velocity (when `I 0 ≠ 0`) and is a relative
   equilibrium (`const_bodyAngularVel_of_diagonal_frame`,
   `isRelativeEquilibrium_of_diagonal_frame`).
3. **Equivalence on $\mathbb{S}^2$ (Theorem 1)**: splitting into collinear and non-collinear rigid
   motions yields `isRelativeEquilibrium_of_sphericalRigidMotion`, the full `iff` equivalence
   `isRigidMotion_iff_isRelativeEquilibrium_of_sphericalNBodySolution`, the unit sphere
   specialization `isRigidMotion_iff_isRelativeEquilibrium_on_sphere`, and the curved cotangent
   specialization `isRigidMotion_iff_isRelativeEquilibrium_cotangent`.
4. **Witnesses and boundary counterexamples**: active non-collinear cotangent-potential witness,
   non-rigid spherical negative witness, and compiling boundary witnesses to Proposition 2 at
   $I = 0$ (`counterexample_isotropic_nonconst_bodyAngularVel`) and the Section 3 line 384 remark
   when $Q \equiv 0$ (`counterexample_all_principalMoments_zero`).

## Main declarations

- **Principal-moment criteria**: `not_two_principalMoments_eq_zero_of_exists_ne_zero`,
  `principalMoment_one_two_pos_of_exists_ne_zero`,
  `not_two_principalMoments_eq_zero_of_unitSphere`,
  `isotropic_principalMoment_pos_of_unitSphere` (all in `Papers.arxiv_2409_16545`).
- **Unified rotating-frame & main theorem**: `const_bodyAngularVel_of_diagonal_frame`,
  `isRelativeEquilibrium_of_diagonal_frame`,
  `isRelativeEquilibrium_of_collinear_sphericalRigidMotion`,
  `isRelativeEquilibrium_of_noncollinear_sphericalRigidMotion`,
  `isRelativeEquilibrium_of_sphericalRigidMotion`,
  `isRigidMotion_iff_isRelativeEquilibrium_of_sphericalNBodySolution`,
  `isRigidMotion_iff_isRelativeEquilibrium_on_sphere`,
  `isRigidMotion_iff_isRelativeEquilibrium_cotangent`.
- **Witnesses & counterexamples**:
  `exists_rotating_cotangent_noncollinear_equivalence_witness`,
  `not_isRelativeEquilibrium_spherical_nonconst`,
  `counterexample_isotropic_nonconst_bodyAngularVel`,
  `counterexample_all_principalMoments_zero`.

## Source correspondence

From `20250309Rigid-motion-revisionEPCTF.tex`:
- Section 3, line 384 ("at most one of them could be zero"):
  `not_two_principalMoments_eq_zero_of_exists_ne_zero`,
  `not_two_principalMoments_eq_zero_of_unitSphere`, `counterexample_all_principalMoments_zero`.
- Proposition 2 (Section 3, lines 414–417): `isotropic_principalMoment_pos_of_unitSphere`,
  `counterexample_isotropic_nonconst_bodyAngularVel`.
- Section 6 (lines 983–1005) and Theorem 1 (Section 1, lines 102–105):
  `const_bodyAngularVel_of_diagonal_frame`, `isRelativeEquilibrium_of_diagonal_frame`,
  `isRelativeEquilibrium_of_collinear_sphericalRigidMotion`,
  `isRelativeEquilibrium_of_noncollinear_sphericalRigidMotion`,
  `isRelativeEquilibrium_of_sphericalRigidMotion`,
  `isRigidMotion_iff_isRelativeEquilibrium_of_sphericalNBodySolution`,
  `isRigidMotion_iff_isRelativeEquilibrium_on_sphere`,
  `isRigidMotion_iff_isRelativeEquilibrium_cotangent`.

## Formalization notes

- Section 3, line 384 asserts that at most one eigenvalue of $I$ can be zero; on $\mathbb{S}^2$
  with `[Nonempty ι]` and positive masses this holds unconditionally
  (`not_two_principalMoments_eq_zero_of_unitSphere`), and more generally whenever `∃ i, Q i ≠ 0`,
  whereas in the extended variable-radius setting (`r ≡ 0`, `Q ≡ 0`) all moments vanish
  (`counterexample_all_principalMoments_zero`).
- Proposition 2 (lines 414–417) holds unconditionally on $\mathbb{S}^2$ with `[Nonempty ι]` and
  positive masses (`isotropic_principalMoment_pos_of_unitSphere` guarantees `∀ k, 0 < I k`). In
  the extended variable-radius setting (`r ≡ 0`, `Q ≡ 0`), `R t = rotMatZ (t ^ 2)` gives a rigid
  `IsSphericalNBodySolution` with `I = ![0, 0, 0]` and non-constant `Ω t = ![0, 0, 2 * t]`
  (`counterexample_isotropic_nonconst_bodyAngularVel`).
-/

public section

namespace Papers.arxiv_2409_16545

open Dynamics Matrix
open scoped Matrix

/-! ### 1. Principal-moment positivity criteria -/

section PrincipalMomentBounds

/-- Two-zero impossibility criterion (positive-mass form): if `m i > 0` for all `i`,
`inertiaTensor m Q = Matrix.diagonal I`, and at least one particle is nonzero (`∃ i, Q i ≠ 0`),
then two distinct principal moments cannot both vanish. -/
theorem not_two_principalMoments_eq_zero_of_exists_ne_zero {ι : Type*} [Fintype ι]
    {m : ι → ℝ} (hm : ∀ i, 0 < m i) {Q : ι → Fin 3 → ℝ} {I : Fin 3 → ℝ}
    (hdiag : inertiaTensor m Q = Matrix.diagonal I) (hex : ∃ i, Q i ≠ 0)
    {a b : Fin 3} (hab : a ≠ b) : ¬ (I a = 0 ∧ I b = 0) := by
  rintro ⟨ha, hb⟩
  obtain ⟨i, hi⟩ := hex
  apply hi
  ext c
  by_cases hca : c = a
  · rw [hca]
    exact (principalMoment_eq_zero_imp hm hdiag hb).1 i a hab
  · exact (principalMoment_eq_zero_imp hm hdiag ha).1 i c hca

/-- For positive masses and sorted principal moments `I 0 ≤ I 1 ≤ I 2`, if `∃ i, Q i ≠ 0`, then
`0 < I 1` and `0 < I 2` (so at most `I 0` can vanish). -/
theorem principalMoment_one_two_pos_of_exists_ne_zero {ι : Type*} [Fintype ι]
    {m : ι → ℝ} (hm : ∀ i, 0 < m i) {Q : ι → Fin 3 → ℝ} {I : Fin 3 → ℝ}
    (hdiag : inertiaTensor m Q = Matrix.diagonal I) (h01 : I 0 ≤ I 1) (h12 : I 1 ≤ I 2)
    (hex : ∃ i, Q i ≠ 0) : 0 < I 1 ∧ 0 < I 2 := by
  have h1_nn : 0 ≤ I 1 := principalMoment_nonneg (fun i ↦ (hm i).le) hdiag 1
  have h1_ne : I 1 ≠ 0 := fun h1 ↦ by
    have h0_nn : 0 ≤ I 0 := principalMoment_nonneg (fun i ↦ (hm i).le) hdiag 0
    have h0 : I 0 = 0 := le_antisymm (h01.trans h1.le) h0_nn
    exact not_two_principalMoments_eq_zero_of_exists_ne_zero hm hdiag hex
      (by decide : (0 : Fin 3) ≠ 1) ⟨h0, h1⟩
  have h1_pos : 0 < I 1 := lt_of_le_of_ne h1_nn h1_ne.symm
  exact ⟨h1_pos, h1_pos.trans_le h12⟩

/-- On the unit sphere (`Q i ⬝ᵥ Q i = 1`) with at least one body (`[Nonempty ι]`) and positive
masses, two distinct principal moments cannot both vanish. -/
theorem not_two_principalMoments_eq_zero_of_unitSphere {ι : Type*} [Fintype ι] [Nonempty ι]
    {m : ι → ℝ} (hm : ∀ i, 0 < m i) {Q : ι → Fin 3 → ℝ} (hsph : ∀ i, Q i ⬝ᵥ Q i = 1)
    {I : Fin 3 → ℝ} (hdiag : inertiaTensor m Q = Matrix.diagonal I)
    {a b : Fin 3} (hab : a ≠ b) : ¬ (I a = 0 ∧ I b = 0) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine not_two_principalMoments_eq_zero_of_exists_ne_zero hm hdiag ⟨i₀, fun h0 ↦ ?_⟩ hab
  have h1 := hsph i₀
  rw [h0, zero_dotProduct] at h1
  exact zero_ne_one h1

/-- On the unit sphere (`Q i ⬝ᵥ Q i = 1`) with at least one body (`[Nonempty ι]`) and positive
masses, equal principal moments `I 0 = I 1 = I 2` must all be strictly positive. -/
theorem isotropic_principalMoment_pos_of_unitSphere {ι : Type*} [Fintype ι] [Nonempty ι]
    {m : ι → ℝ} (hm : ∀ i, 0 < m i) {Q : ι → Fin 3 → ℝ} (hsph : ∀ i, Q i ⬝ᵥ Q i = 1)
    {I : Fin 3 → ℝ} (hdiag : inertiaTensor m Q = Matrix.diagonal I)
    (h01 : I 0 = I 1) (h12 : I 1 = I 2) : ∀ k : Fin 3, 0 < I k := by
  have h0_nn : 0 ≤ I 0 := principalMoment_nonneg (fun i ↦ (hm i).le) hdiag 0
  have h0_pos : 0 < I 0 := lt_of_le_of_ne h0_nn fun h0 ↦
    not_two_principalMoments_eq_zero_of_unitSphere hm hsph hdiag
      (by decide : (0 : Fin 3) ≠ 1) ⟨h0.symm, h01.symm.trans h0.symm⟩
  intro k
  fin_cases k
  · exact h0_pos
  · exact h01 ▸ h0_pos
  · exact (h01.trans h12) ▸ h0_pos

end PrincipalMomentBounds

/-! ### 2. Unified diagonal rotating-frame rigidity (Section 6) -/

section UnifiedFrameRigidity

/-- Unified non-degenerate rotating-frame rigidity (positive principal moments): for positive
masses `hm`, an open $\mathrm{SO}(3)$-invariant potential `(hD, hinv)`, and a rotating frame
`R(t) ∈ SO(3)` solving `IsSphericalNBodySolution` with sorted positive diagonal inertia
`0 < I 0 ≤ I 1 ≤ I 2`, the body angular velocity `Ω` is constant (across isotropic, symmetric, and
asymmetric cases) and `fun t i ↦ R t *ᵥ Q i` is a relative equilibrium. -/
theorem const_bodyAngularVel_of_diagonal_frame {ι : Type*} [Fintype ι]
    {m r : ι → ℝ} (hm : ∀ i, 0 < m i)
    {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (hinv : IsSO3InvariantOn D U)
    {R R' : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hSO : ∀ t, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRd : ∀ t a b, HasDerivAt (fun s ↦ R s a b) (R' t a b) t)
    {Ω : ℝ → Fin 3 → ℝ} (hΩ : ∀ t, Ω t = bodyAngularVel (R t) (R' t))
    {Q : ι → Fin 3 → ℝ}
    (hq_sol : IsSphericalNBodySolution m r D U (fun t i ↦ R t *ᵥ Q i))
    {I : Fin 3 → ℝ} (hdiag : inertiaTensor m Q = Matrix.diagonal I)
    (h0_pos : 0 < I 0) (h01_le : I 0 ≤ I 1) (h12_le : I 1 ≤ I 2) :
    (∀ t : ℝ, Ω t = Ω 0) ∧ IsRelativeEquilibrium (fun t i ↦ R t *ᵥ Q i) := by
  by_cases hsym : I 0 = I 1 ∨ I 1 = I 2
  · rcases hsym with h01 | h12
    · by_cases h12 : I 1 = I 2
      · have hEuler : IsMatrixEulerSolution (Matrix.diagonal I) Ω := by
          rw [← hdiag]
          exact isMatrixEulerSolution_of_sphericalNBodySolution_frame hD hinv hSO hRd hΩ hq_sol
        exact const_bodyAngularVel_of_isotropic_spherical hSO hRd hΩ (fun _ _ ↦ rfl)
          hEuler h01 h12 h0_pos.ne'
      · exact const_bodyAngularVel_of_symmetric_pos hm hD hinv hSO hRd hΩ hq_sol
          hdiag h0_pos h01_le h12_le (Or.inl h01)
    · exact const_bodyAngularVel_of_symmetric_pos hm hD hinv hSO hRd hΩ hq_sol
        hdiag h0_pos h01_le h12_le (Or.inr h12)
  · push Not at hsym
    exact const_bodyAngularVel_of_asymmetric_spherical hm hD hinv hSO hRd hΩ hq_sol hdiag
      (lt_of_le_of_ne h01_le hsym.1) (lt_of_le_of_ne h12_le hsym.2)

/-- Complete diagonal rotating-frame rigidity (including `I 0 = 0`): any rotating frame
`R(t) ∈ SO(3)` solving `IsSphericalNBodySolution` with positive masses, open
$\mathrm{SO}(3)$-invariant potential, and sorted diagonal inertia `I 0 ≤ I 1 ≤ I 2` is a relative
equilibrium. -/
theorem isRelativeEquilibrium_of_diagonal_frame {ι : Type*} [Fintype ι]
    {m r : ι → ℝ} (hm : ∀ i, 0 < m i)
    {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (hinv : IsSO3InvariantOn D U)
    {R R' : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hSO : ∀ t, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRd : ∀ t a b, HasDerivAt (fun s ↦ R s a b) (R' t a b) t)
    {Ω : ℝ → Fin 3 → ℝ} (hΩ : ∀ t, Ω t = bodyAngularVel (R t) (R' t))
    {Q : ι → Fin 3 → ℝ}
    (hq_sol : IsSphericalNBodySolution m r D U (fun t i ↦ R t *ᵥ Q i))
    {I : Fin 3 → ℝ} (hdiag : inertiaTensor m Q = Matrix.diagonal I)
    (h01_le : I 0 ≤ I 1) (h12_le : I 1 ≤ I 2) :
    IsRelativeEquilibrium (fun t i ↦ R t *ᵥ Q i) := by
  by_cases h0 : I 0 = 0
  · exact isRelativeEquilibrium_of_frame_principalMoment_eq_zero hm hD hinv hSO (fun _ _ ↦ rfl)
      hq_sol hdiag ⟨0, h0⟩
  · have h0_pos : 0 < I 0 :=
      lt_of_le_of_ne (principalMoment_nonneg (fun i ↦ (hm i).le) hdiag 0) (Ne.symm h0)
    exact (const_bodyAngularVel_of_diagonal_frame hm hD hinv hSO hRd hΩ hq_sol hdiag
      h0_pos h01_le h12_le).2

end UnifiedFrameRigidity

/-! ### 3. Main spherical theorem (Theorem 1) and $\mathbb{S}^2$ equivalence -/

section MainTheorem

/-- Collinear branch of spherical rigid-motion rigidity: every collinear rigid motion solving
`IsSphericalNBodySolution` with positive masses and open $\mathrm{SO}(3)$-invariant potential is a
relative equilibrium. -/
theorem isRelativeEquilibrium_of_collinear_sphericalRigidMotion {ι : Type*} [Finite ι]
    {m r : ι → ℝ} (hm : ∀ i, 0 < m i)
    {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (hinv : IsSO3InvariantOn D U)
    {q : ℝ → ι → Fin 3 → ℝ} (hq_sol : IsSphericalNBodySolution m r D U q)
    (hq_rigid : IsRigidMotion q) (hcoll : ∀ j k : ι, q 0 j ⨯₃ q 0 k = 0) :
    IsRelativeEquilibrium q := by
  let _ := Fintype.ofFinite ι
  exact isRelativeEquilibrium_of_collinear_c1_rigidMotion hm
    (fun t k ↦ hq_sol.hasDerivAt_pos t k) hq_rigid hcoll
    (fun t ↦ by simpa only [spatialAngularMomentum_apply] using
      hq_sol.spatialAngularMomentum_const hD hinv t 0)

/-- Non-collinear branch of spherical rigid-motion rigidity: every non-collinear rigid motion
solving `IsSphericalNBodySolution` with positive masses and open $\mathrm{SO}(3)$-invariant
potential is a relative equilibrium. -/
theorem isRelativeEquilibrium_of_noncollinear_sphericalRigidMotion {ι : Type*} [Finite ι]
    {m r : ι → ℝ} (hm : ∀ i, 0 < m i)
    {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (hinv : IsSO3InvariantOn D U)
    {q : ℝ → ι → Fin 3 → ℝ} (hq_sol : IsSphericalNBodySolution m r D U q)
    (hq_rigid : IsRigidMotion q) {i₀ i₁ : ι} (hcross : q 0 i₀ ⨯₃ q 0 i₁ ≠ 0) :
    IsRelativeEquilibrium q := by
  let _ := Fintype.ofFinite ι
  obtain ⟨R, R', Q, Ω, _, I, _, hSO, hRd, hqR, hΩ, _, h0_pos, h01, h12, hdiag, _, _, _⟩ :=
    exists_principalFrame_of_noncollinear_sphericalRigidMotion hm hD hinv hq_sol hq_rigid hcross
  have hq_fun : q = fun t i ↦ R t *ᵥ Q i := funext fun t ↦ funext fun i ↦ hqR t i
  have hq_sol' : IsSphericalNBodySolution m r D U (fun t i ↦ R t *ᵥ Q i) := by rwa [← hq_fun]
  have hre := (const_bodyAngularVel_of_diagonal_frame hm hD hinv hSO hRd hΩ hq_sol' hdiag
    h0_pos h01 h12).2
  rwa [← hq_fun] at hre

/-- Spherical rigid-motion rigidity in natural radius generality: any rigid motion solving
`IsSphericalNBodySolution` with positive masses `∀ i, 0 < m i` and open
$\mathrm{SO}(3)$-invariant potential `U` on `D` is a relative equilibrium. -/
theorem isRelativeEquilibrium_of_sphericalRigidMotion {ι : Type*} [Finite ι]
    {m r : ι → ℝ} (hm : ∀ i, 0 < m i)
    {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (hinv : IsSO3InvariantOn D U)
    {q : ℝ → ι → Fin 3 → ℝ} (hq_sol : IsSphericalNBodySolution m r D U q)
    (hq_rigid : IsRigidMotion q) :
    IsRelativeEquilibrium q := by
  by_cases hcoll : ∀ j k : ι, q 0 j ⨯₃ q 0 k = 0
  · exact isRelativeEquilibrium_of_collinear_sphericalRigidMotion hm hD hinv hq_sol hq_rigid hcoll
  · push Not at hcoll
    obtain ⟨i₀, i₁, hcross⟩ := hcoll
    exact isRelativeEquilibrium_of_noncollinear_sphericalRigidMotion hm hD hinv hq_sol hq_rigid
      hcross

/-- Equivalence of rigid motions and relative equilibria for any `IsSphericalNBodySolution` with
positive masses and open $\mathrm{SO}(3)$-invariant potential:
`IsRigidMotion q ↔ IsRelativeEquilibrium q`. -/
theorem isRigidMotion_iff_isRelativeEquilibrium_of_sphericalNBodySolution {ι : Type*} [Finite ι]
    {m r : ι → ℝ} (hm : ∀ i, 0 < m i)
    {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (hinv : IsSO3InvariantOn D U)
    {q : ℝ → ι → Fin 3 → ℝ} (hq_sol : IsSphericalNBodySolution m r D U q) :
    IsRigidMotion q ↔ IsRelativeEquilibrium q :=
  ⟨isRelativeEquilibrium_of_sphericalRigidMotion hm hD hinv hq_sol,
    isRigidMotion_of_isRelativeEquilibrium⟩

/-- Equivalence of rigid motions and relative equilibria on the unit two-sphere $\mathbb{S}^2$
(`r = fun _ ↦ 1`). -/
theorem isRigidMotion_iff_isRelativeEquilibrium_on_sphere {ι : Type*} [Finite ι]
    {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (hinv : IsSO3InvariantOn D U)
    {q : ℝ → ι → Fin 3 → ℝ}
    (hq_sol : IsSphericalNBodySolution m (fun _ ↦ 1) D U q) :
    IsRigidMotion q ↔ IsRelativeEquilibrium q :=
  isRigidMotion_iff_isRelativeEquilibrium_of_sphericalNBodySolution hm hD hinv hq_sol

/-- Equivalence of rigid motions and relative equilibria for the curved cotangent $N$-body problem
on $\mathbb{S}^2$ (`curvedCotangentDomain`, `curvedCotangentPotential`). -/
theorem isRigidMotion_iff_isRelativeEquilibrium_cotangent {ι : Type*} [Fintype ι]
    {m : ι → ℝ} (hm : ∀ i, 0 < m i) {q : ℝ → ι → Fin 3 → ℝ}
    (hq_sol : IsSphericalNBodySolution m (fun _ ↦ 1) (curvedCotangentDomain ι)
      (curvedCotangentPotential m) q) :
    IsRigidMotion q ↔ IsRelativeEquilibrium q :=
  isRigidMotion_iff_isRelativeEquilibrium_on_sphere hm (isOpen_curvedCotangentDomain ι)
    (isSO3InvariantOn_curvedCotangentPotential m) hq_sol

end MainTheorem

/-! ### 4. Witnesses and boundary counterexamples -/

section Witnesses

/-- Active positive non-collinear witness for spherical rigid-motion equivalence: the rotating
two-body curved cotangent solution on $\mathbb{S}^2$ has non-collinear initial positions, satisfies
`IsRigidMotion q ↔ IsRelativeEquilibrium q` via
`isRigidMotion_iff_isRelativeEquilibrium_cotangent`, and evolves non-trivially. -/
theorem exists_rotating_cotangent_noncollinear_equivalence_witness :
    let m : Fin 2 → ℝ := fun _ ↦ 1
    let q : ℝ → Fin 2 → Fin 3 → ℝ := fun t i ↦
      if i = 0 then
        ![Real.sqrt (1 / 2) * Real.cos (2 * t), Real.sqrt (1 / 2) * Real.sin (2 * t),
          Real.sqrt (1 / 2)]
      else
        ![-Real.sqrt (1 / 2) * Real.cos (2 * t), -Real.sqrt (1 / 2) * Real.sin (2 * t),
          Real.sqrt (1 / 2)]
    IsSphericalNBodySolution m (fun _ ↦ 1) (curvedCotangentDomain (Fin 2))
        (curvedCotangentPotential m) q ∧
      q 0 0 ⨯₃ q 0 1 ≠ 0 ∧
      (IsRigidMotion q ↔ IsRelativeEquilibrium q) ∧
      IsRelativeEquilibrium q ∧
      q (Real.pi / 4) 0 ≠ q 0 0 := by
  intro m q
  obtain ⟨_, hsol, hrig, _, hnonconst⟩ := exists_rotating_cotangent_sphericalNBodySolution
  have hcross : q 0 0 ⨯₃ q 0 1 ≠ 0 := by
    intro h0
    have h1 := congrFun h0 1
    have hsq : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = 1 / 2 :=
      Real.mul_self_sqrt (by norm_num)
    simp only [q, ↓reduceIte, Fin.isValue, one_ne_zero, mul_zero, Real.cos_zero, mul_one,
      Real.sin_zero, PaperLib.Dynamics.crossProduct_apply_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_zero, Pi.zero_apply] at h1
    linarith [hsq]
  have hequiv := isRigidMotion_iff_isRelativeEquilibrium_cotangent (m := m) (fun _ ↦ zero_lt_one)
    hsol
  exact ⟨hsol, hcross, hequiv, hequiv.mp hrig, hnonconst⟩

/-- Negative witness on $\mathbb{S}^2$: a non-rigid spherical configuration curve fails
`IsRelativeEquilibrium`. -/
theorem not_isRelativeEquilibrium_spherical_nonconst :
    let q : ℝ → Fin 2 → Fin 3 → ℝ := fun t i ↦
      if i = 0 then ![Real.cos t, Real.sin t, 0] else ![1, 0, 0]
    (∀ t i, q t i ⬝ᵥ q t i = 1) ∧ ¬ IsRigidMotion q ∧ ¬ IsRelativeEquilibrium q := by
  intro q
  obtain ⟨hsph, hnrig⟩ := not_isRigidMotion_spherical_nonconst
  exact ⟨hsph, hnrig, fun hre ↦ hnrig (isRigidMotion_of_isRelativeEquilibrium hre)⟩

/-- Counterexample showing that positive-mass configurations can have all three principal moments
vanishing: with two positive-mass bodies placed at the origin (`Q ≡ 0`), `I 0 = I 1 = I 2 = 0`. -/
theorem counterexample_all_principalMoments_zero :
    let m : Fin 2 → ℝ := fun _ ↦ 1
    let Q : Fin 2 → Fin 3 → ℝ := fun _ ↦ 0
    let I : Fin 3 → ℝ := ![0, 0, 0]
    (∀ i, 0 < m i) ∧ inertiaTensor m Q = Matrix.diagonal I ∧
      I 0 = 0 ∧ I 1 = 0 ∧ I 2 = 0 := by
  intro m Q I
  refine ⟨fun _ ↦ zero_lt_one, ?_, rfl, rfl, rfl⟩
  rw [show (Matrix.diagonal I : Matrix (Fin 3) (Fin 3) ℝ) = 0 by ext a b; fin_cases a <;>
    fin_cases b <;> simp [I]]
  exact inertiaTensor_zero_pos m

/-- Counterexample showing that isotropic Euler equations alone do not force constant angular
velocity when `I 0 = I 1 = I 2 = 0` (`r ≡ 0`, `Q ≡ 0`): the time-dependent rotation
`R t = rotMatZ (t * t)` yields a positive-mass rigid `IsSphericalNBodySolution` satisfying
`IsMatrixEulerSolution` with `I 0 = I 1 = I 2` and non-constant `Ω t = ![0, 0, 2 * t]`. -/
theorem counterexample_isotropic_nonconst_bodyAngularVel :
    let m : Fin 2 → ℝ := fun _ ↦ 1
    let r : Fin 2 → ℝ := fun _ ↦ 0
    let Q : Fin 2 → Fin 3 → ℝ := fun _ ↦ 0
    let I : Fin 3 → ℝ := ![0, 0, 0]
    let R : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦ rotMatZ (t * t)
    let R' : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
      fun t ↦ rotMatZ (t * t) * TauCeti.crossProductMatrix ℝ ![0, 0, 2 * t]
    let Ω : ℝ → Fin 3 → ℝ := fun t ↦ ![0, 0, 2 * t]
    (∀ i, 0 < m i) ∧
      (∀ t, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
      (∀ t a b, HasDerivAt (fun s ↦ R s a b) (R' t a b) t) ∧
      (∀ t, Ω t = bodyAngularVel (R t) (R' t)) ∧
      IsSO3InvariantOn (Set.univ : Set (Fin 2 → Fin 3 → ℝ)) (fun _ ↦ 0) ∧
      IsSphericalNBodySolution m r Set.univ (fun _ ↦ 0) (fun t i ↦ R t *ᵥ Q i) ∧
      IsRigidMotion (fun t i ↦ R t *ᵥ Q i) ∧
      inertiaTensor m Q = Matrix.diagonal I ∧
      I 0 = I 1 ∧ I 1 = I 2 ∧
      IsMatrixEulerSolution (Matrix.diagonal I) Ω ∧
      Ω 1 ≠ Ω 0 := by
  intro m r Q I R R' Ω
  have hSO : ∀ t, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    fun t ↦ rotMatZ_mem_specialOrthogonalGroup (t * t)
  have hRd : ∀ t a b, HasDerivAt (fun s ↦ R s a b) (R' t a b) t := fun t a b ↦ by
    have hsq : HasDerivAt (fun s : ℝ ↦ s * s) (2 * t) t :=
      ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).congr_deriv (by ring)
    have hcomp := (hasDerivAt_rotMatZ (t * t) a b).comp
      (h₂ := fun u : ℝ ↦ rotMatZ u a b) (h := fun s : ℝ ↦ s * s) t hsq
    refine hcomp.congr_deriv ?_
    have hc : (2 * t) • TauCeti.crossProductMatrix ℝ ![0, 0, 1] =
        TauCeti.crossProductMatrix ℝ ![0, 0, 2 * t] := by
      rw [← map_smul]; congr 1; ext k; fin_cases k <;> simp
    dsimp only [R']
    rw [← hc, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]
  have hΩ : ∀ t, Ω t = bodyAngularVel (R t) (R' t) := fun t ↦
    (bodyAngularVel_of_eq_mul_crossProductMatrix (hSO t).1 rfl).symm
  have hq0 : (fun t i ↦ R t *ᵥ Q i) = fun (_ : ℝ) (_ : Fin 2) ↦ (0 : Fin 3 → ℝ) :=
    funext fun t ↦ funext fun i ↦ by simp [Q]
  have hsol : IsSphericalNBodySolution m r Set.univ (fun _ ↦ 0) (fun t i ↦ R t *ᵥ Q i) := by
    rw [hq0, isSphericalNBodySolution_iff]
    refine ⟨fun _ _ ↦ 0, fun t ↦ ⟨trivial, differentiableAt_const (0 : ℝ), fun i ↦ ?_⟩⟩
    have h0 : (fun s : ℝ ↦ deriv (fun _ : ℝ ↦ (0 : Fin 3 → ℝ)) s) = fun _ ↦ 0 :=
      funext fun s ↦ (hasDerivAt_const s (0 : Fin 3 → ℝ)).deriv
    refine ⟨by simp [r], (hasDerivAt_const t (0 : Fin 3 → ℝ)).differentiableAt,
      by rw [h0]; exact (hasDerivAt_const t (0 : Fin 3 → ℝ)).differentiableAt, ?_⟩
    have hp0 : partialGrad (fun _ : Fin 2 → Fin 3 → ℝ ↦ (0 : ℝ)) (fun _ ↦ 0) i = 0 := by
      ext a; simp [partialGrad_apply]
    rw [h0, (hasDerivAt_const t (0 : Fin 3 → ℝ)).deriv, hp0, smul_zero, smul_zero, add_zero]
  have hrig : IsRigidMotion (fun t i ↦ R t *ᵥ Q i) := by
    rw [hq0]; exact fun _ _ _ _ _ _ ↦ rfl
  have hdiag : inertiaTensor m Q = Matrix.diagonal I := by
    rw [show (Matrix.diagonal I : Matrix (Fin 3) (Fin 3) ℝ) = 0 by ext a b; fin_cases a <;>
      fin_cases b <;> simp [I]]
    exact inertiaTensor_zero_pos m
  have hEuler : IsMatrixEulerSolution (Matrix.diagonal I) Ω := fun t ↦ by
    have hzero : (fun s ↦ Matrix.diagonal I *ᵥ Ω s) = fun _ ↦ (0 : Fin 3 → ℝ) := funext fun s ↦ by
      ext a; fin_cases a <;> simp [I, Matrix.mulVec_diagonal]
    rw [hzero]
    have hrhs : -(Ω t ⨯₃ (Matrix.diagonal I *ᵥ Ω t)) = 0 := by
      have hm0 : Matrix.diagonal I *ᵥ Ω t = 0 := by
        ext a; fin_cases a <;> simp [I, Matrix.mulVec_diagonal]
      rw [hm0, map_zero, neg_zero]
    rw [hrhs]
    exact hasDerivAt_const t (0 : Fin 3 → ℝ)
  have hne : Ω 1 ≠ Ω 0 := fun h ↦ by
    have h2 := congrFun h 2
    simp [Ω] at h2
  exact ⟨fun _ ↦ zero_lt_one, hSO, hRd, hΩ, isSO3InvariantOn_iff.mpr fun _ _ _ _ _ ↦ rfl, hsol,
    hrig, hdiag, rfl, rfl, hEuler, hne⟩

end Witnesses

end Papers.arxiv_2409_16545
