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

public import Papers.arxiv_2409_16545.Setting

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Papers.arxiv_2409_16545.SphericalRigidity
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# $N$-Body Problem in $\mathbb{R}^3$: Rigid Motions, Relative Equilibria, and Pizzetti's Method

Formalization of Section 7, Definition 1, and Remark 1 of T. Fujiwara, E. Pérez-Chavela, and
S. Q. Zhu, *Equivalence of Rigid Motions and Relative Equilibria in the $N$-Body Problem on the
Two-Sphere* (`20250309Rigid-motion-revisionEPCTF.tex`, `arXiv:2409.16545v2`):

1. **Euclidean $N$-body system (Eq. (31)) & Pizzetti bridge (Eq. (35))**:
   `IsEuclideanNBodySolution`, angular-momentum conservation, zero-multiplier reduction to
   `IsSphericalNBodySolution` (Eq. (36)), and Pizzetti's homographic equation (Eq. (32)).
2. **$\mathrm{SE}(3)$ invariance & center-of-mass integrals**: `IsTranslationInvariantOn`,
   `IsSE3InvariantOn`, `IsTranslationInvariantDomain`, force cancellation
   `sum_partialGrad_eq_zero`, `totalLinearMomentum`, `centerOfMass`, and barycentric reduction.
3. **Mutual-distance rigidity (Definition 1)**: `IsDistanceRigidMotion`, sphere equivalence with
   `IsRigidMotion`, and `isRigidMotion_sub_centerOfMass_of_isDistanceRigidMotion`.
4. **Main $\mathbb{R}^3$ theorem (Theorem 2)**:
   `isRigidMotion_iff_isRelativeEquilibrium_of_euclideanNBodySolution`,
   `isRelativeEquilibrium_of_euclideanDistanceRigidMotion_of_centerOfMass_zero`,
   `exists_galilean_relativeEquilibrium_of_euclideanDistanceRigidMotion`, and
   `relativeEquilibrium_zAxis_cylindrical`.

## Main declarations

- **Euclidean $N$-body & Pizzetti bridge**: `IsEuclideanNBodySolution`,
  `IsEuclideanNBodySolution.isSphericalNBodySolution`,
  `isSphericalNBodySolution_zero_multiplier_iff`,
  `IsEuclideanNBodySolution.spatialAngularMomentum_const`, `pizzetti_homographic_body_accel`,
  `pizzetti_rigid_body_accel` (all in `Papers.arxiv_2409_16545`).
- **$\mathrm{SE}(3)$ invariance & center of mass**: `IsTranslationInvariantOn`,
  `IsSE3InvariantOn`, `IsTranslationInvariantDomain`, `sum_partialGrad_eq_zero`,
  `partialGrad_comp_add`, `totalLinearMomentum`, `centerOfMass`,
  `IsEuclideanNBodySolution.totalLinearMomentum_const`,
  `IsEuclideanNBodySolution.centerOfMass_eq_add_smul`,
  `IsEuclideanNBodySolution.centerOfMass_frame_isEuclideanNBodySolution`.
- **Mutual-distance rigidity & main theorem**: `IsDistanceRigidMotion`,
  `isDistanceRigidMotion_iff_dist`, `isDistanceRigidMotion_iff_isRigidMotion_of_unitSphere`,
  `isRigidMotion_sub_centerOfMass_of_isDistanceRigidMotion`,
  `isDistanceRigidMotion_iff_isRelativeEquilibrium_on_sphere`,
  `isRelativeEquilibrium_of_euclideanRigidMotion`,
  `isRigidMotion_iff_isRelativeEquilibrium_of_euclideanNBodySolution`,
  `isRelativeEquilibrium_of_euclideanDistanceRigidMotion_of_centerOfMass_zero`,
  `isRelativeEquilibrium_centerOfMass_frame_of_euclideanDistanceRigidMotion`,
  `exists_galilean_relativeEquilibrium_of_euclideanDistanceRigidMotion`,
  `relativeEquilibrium_zAxis_cylindrical`,
  `not_isTranslationInvariantDomain_curvedCotangentDomain`.

## Source correspondence

From `20250309Rigid-motion-revisionEPCTF.tex`:
- Definition 1 (Section 1, lines 74–76): `IsDistanceRigidMotion`,
  `isDistanceRigidMotion_iff_isRigidMotion_of_unitSphere`,
  `isDistanceRigidMotion_iff_isRelativeEquilibrium_on_sphere`.
- Remark 1 (Section 1, lines 94–97): `relativeEquilibrium_zAxis_cylindrical`.
- Section 7, Eqs. (31)–(32) (lines 1008–1048): `IsEuclideanNBodySolution`, `IsSE3InvariantOn`,
  `totalLinearMomentum_const`, `centerOfMass_eq_add_smul`,
  `centerOfMass_frame_isEuclideanNBodySolution`, `pizzetti_homographic_body_accel`.
- Theorem 2 (Section 7, lines 1051–1075): `isRelativeEquilibrium_of_euclideanRigidMotion`,
  `isRigidMotion_iff_isRelativeEquilibrium_of_euclideanNBodySolution`,
  `isRelativeEquilibrium_of_euclideanDistanceRigidMotion_of_centerOfMass_zero`,
  `exists_galilean_relativeEquilibrium_of_euclideanDistanceRigidMotion`.
- Comparison with Pizzetti (Section 7, Eqs. (35)–(37)):
  `IsEuclideanNBodySolution.isSphericalNBodySolution`,
  `isSphericalNBodySolution_zero_multiplier_iff`, `pizzetti_rigid_body_accel`.

## Formalization notes

- Definition 1 equates constancy of $q_i \cdot q_j$ with constancy of mutual distances
  $|q_i - q_j|$. On $\mathbb{S}^2$ (`|q_i| = 1`), the two agree, whereas in $\mathbb{R}^3$ mutual
  distance constancy allows Galilean drift `q₀ + t • v₀ + exp(t • ω^) *ᵥ (q(0) - q₀)`. Following
  Section 7's center-of-mass reduction (lines 1035–1059), `IsRigidMotion` gives unconditional
  `IsRelativeEquilibrium`, `IsDistanceRigidMotion` gives `IsRelativeEquilibrium` when initial
  center of mass and linear momentum vanish, and
  `exists_galilean_relativeEquilibrium_of_euclideanDistanceRigidMotion` holds unconditionally
  (witnessed in `NewtonianR3.lean`).
-/

public section

namespace Papers.arxiv_2409_16545

open Dynamics Matrix
open scoped Matrix

/-! ### 1. Euclidean $N$-body problem (Eq. (31)) and Pizzetti bridge -/

section EuclideanNBody

/-- Predicate asserting that `q : ℝ → ι → Fin 3 → ℝ` is a $C^2$ solution of the unconstrained
Euclidean $N$-body equations $m_i \ddot{q}_i(t) = \frac{\partial U}{\partial q_i}(q(t))$ inside
`D`. -/
@[nolint defsWithUnderscore]
def IsEuclideanNBodySolution {ι : Type*} (m : ι → ℝ)
    (D : Set (ι → Fin 3 → ℝ)) (U : (ι → Fin 3 → ℝ) → ℝ) (q : ℝ → ι → Fin 3 → ℝ) : Prop :=
  ∀ t : ℝ,
    q t ∈ D ∧ DifferentiableAt ℝ U (q t) ∧
      ∀ i : ι,
        DifferentiableAt ℝ (fun s ↦ q s i) t ∧
        DifferentiableAt ℝ (fun s ↦ deriv (fun u ↦ q u i) s) t ∧
        m i • deriv (fun s ↦ deriv (fun u ↦ q u i) s) t = partialGrad U (q t) i

/-- Definitional expansion of `IsEuclideanNBodySolution`. -/
theorem isEuclideanNBodySolution_def {ι : Type*} (m : ι → ℝ) (D : Set (ι → Fin 3 → ℝ))
    (U : (ι → Fin 3 → ℝ) → ℝ) (q : ℝ → ι → Fin 3 → ℝ) :
    IsEuclideanNBodySolution m D U q = (∀ t : ℝ,
      q t ∈ D ∧ DifferentiableAt ℝ U (q t) ∧ ∀ i : ι,
        DifferentiableAt ℝ (fun s ↦ q s i) t ∧
        DifferentiableAt ℝ (fun s ↦ deriv (fun u ↦ q u i) s) t ∧
        m i • deriv (fun s ↦ deriv (fun u ↦ q u i) s) t = partialGrad U (q t) i) := by rfl

/-- Characterization of `IsEuclideanNBodySolution`. -/
@[simp, grind =]
theorem isEuclideanNBodySolution_iff {ι : Type*} {m : ι → ℝ} {D : Set (ι → Fin 3 → ℝ)}
    {U : (ι → Fin 3 → ℝ) → ℝ} {q : ℝ → ι → Fin 3 → ℝ} :
    IsEuclideanNBodySolution m D U q ↔ ∀ t : ℝ,
      q t ∈ D ∧ DifferentiableAt ℝ U (q t) ∧ ∀ i : ι,
        DifferentiableAt ℝ (fun s ↦ q s i) t ∧
        DifferentiableAt ℝ (fun s ↦ deriv (fun u ↦ q u i) s) t ∧
        m i • deriv (fun s ↦ deriv (fun u ↦ q u i) s) t = partialGrad U (q t) i := Iff.rfl

section Projections

variable {ι : Type*} {m : ι → ℝ} {D : Set (ι → Fin 3 → ℝ)}
  {U : (ι → Fin 3 → ℝ) → ℝ} {q : ℝ → ι → Fin 3 → ℝ}

/-- Configuration `q t` stays inside `D` at all times `t`. -/
theorem IsEuclideanNBodySolution.mem_domain (hq : IsEuclideanNBodySolution m D U q)
    (t : ℝ) : q t ∈ D := (hq t).1

/-- Potential `U` is differentiable at `q t` for all `t`. -/
theorem IsEuclideanNBodySolution.differentiableAt_potential
    (hq : IsEuclideanNBodySolution m D U q) (t : ℝ) : DifferentiableAt ℝ U (q t) :=
  (hq t).2.1

/-- First-derivative relation for particle `i` at time `t` along `q`. -/
theorem IsEuclideanNBodySolution.hasDerivAt_pos (hq : IsEuclideanNBodySolution m D U q)
    (t : ℝ) (i : ι) : HasDerivAt (fun s ↦ q s i) (deriv (fun u ↦ q u i) t) t :=
  ((hq t).2.2 i).1.hasDerivAt

/-- Second-derivative relation for particle `i` at time `t` along `q`. -/
theorem IsEuclideanNBodySolution.hasDerivAt_vel (hq : IsEuclideanNBodySolution m D U q)
    (t : ℝ) (i : ι) :
    HasDerivAt (fun s ↦ deriv (fun u ↦ q u i) s)
      (deriv (fun s ↦ deriv (fun u ↦ q u i) s) t) t :=
  ((hq t).2.2 i).2.1.hasDerivAt

/-- Combined first- and second-derivative `HasDerivAt` relations along `q`. -/
theorem IsEuclideanNBodySolution.hasDerivAt_first_second
    (hq : IsEuclideanNBodySolution m D U q) (t : ℝ) (i : ι) :
    HasDerivAt (fun s ↦ q s i) (deriv (fun u ↦ q u i) t) t ∧
      HasDerivAt (fun s ↦ deriv (fun u ↦ q u i) s)
        (deriv (fun s ↦ deriv (fun u ↦ q u i) s) t) t :=
  ⟨hq.hasDerivAt_pos t i, hq.hasDerivAt_vel t i⟩

/-- Euclidean $N$-body force-balance equation
$m_i \ddot{q}_i(t) = \frac{\partial U}{\partial q_i}(q(t))$ along `q`. -/
theorem IsEuclideanNBodySolution.mul_smul_accel_eq (hq : IsEuclideanNBodySolution m D U q)
    (t : ℝ) (i : ι) :
    m i • deriv (fun s ↦ deriv (fun u ↦ q u i) s) t = partialGrad U (q t) i :=
  ((hq t).2.2 i).2.2

/-- **Pizzetti zero-multiplier bridge**: any `IsEuclideanNBodySolution` whose particles maintain
constant radial norms `q t i ⬝ᵥ q t i = r i ^ 2` solves `IsSphericalNBodySolution` with
identically zero Lagrange multipliers `lam ≡ 0`. -/
theorem IsEuclideanNBodySolution.isSphericalNBodySolution
    (hq : IsEuclideanNBodySolution m D U q) {r : ι → ℝ}
    (hsph : ∀ t i, q t i ⬝ᵥ q t i = r i ^ 2) :
    IsSphericalNBodySolution m r D U q :=
  isSphericalNBodySolution_iff.mpr ⟨fun _ _ ↦ 0, fun t ↦
    ⟨hq.mem_domain t, hq.differentiableAt_potential t, fun i ↦
      ⟨hsph t i, ((hq t).2.2 i).1, ((hq t).2.2 i).2.1, by
        simpa only [mul_zero, zero_smul, zero_add] using hq.mul_smul_accel_eq t i⟩⟩⟩

/-- Exact characterization of `IsSphericalNBodySolution` at zero Lagrange multipliers (`lam ≡ 0`):
it coincides with `IsEuclideanNBodySolution m D U q` together with `q t i ⬝ᵥ q t i = r i ^ 2`. -/
theorem isSphericalNBodySolution_zero_multiplier_iff (m r : ι → ℝ) (D : Set (ι → Fin 3 → ℝ))
    (U : (ι → Fin 3 → ℝ) → ℝ) (q : ℝ → ι → Fin 3 → ℝ) :
    (∀ t : ℝ, q t ∈ D ∧ DifferentiableAt ℝ U (q t) ∧ ∀ i : ι,
        q t i ⬝ᵥ q t i = r i ^ 2 ∧
        DifferentiableAt ℝ (fun s ↦ q s i) t ∧
        DifferentiableAt ℝ (fun s ↦ deriv (fun u ↦ q u i) s) t ∧
        m i • deriv (fun s ↦ deriv (fun u ↦ q u i) s) t =
          (2 * (0 : ℝ)) • q t i + partialGrad U (q t) i) ↔
      IsEuclideanNBodySolution m D U q ∧ ∀ t i, q t i ⬝ᵥ q t i = r i ^ 2 := by
  refine ⟨fun h ↦ ⟨fun t ↦ ⟨(h t).1, (h t).2.1, fun i ↦ ?_⟩, fun t i ↦ ((h t).2.2 i).1⟩,
    fun ⟨hq, hsph⟩ t ↦ ⟨hq.mem_domain t, hq.differentiableAt_potential t, fun i ↦
      ⟨hsph t i, ((hq t).2.2 i).1, ((hq t).2.2 i).2.1, by
        simpa only [mul_zero, zero_smul, zero_add] using hq.mul_smul_accel_eq t i⟩⟩⟩
  have hi := (h t).2.2 i
  refine ⟨hi.2.1, hi.2.2.1, ?_⟩
  simpa only [mul_zero, zero_smul, zero_add] using hi.2.2.2

end Projections

/-- Conservation of spatial angular momentum (zero time derivative) along any solution of
`IsEuclideanNBodySolution` with $\mathrm{SO}(3)$-invariant potential `U` on open `D`. -/
theorem IsEuclideanNBodySolution.spatialAngularMomentum_hasDerivAt_zero {ι : Type*} [Fintype ι]
    {m : ι → ℝ} {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (hinv : IsSO3InvariantOn D U)
    {q : ℝ → ι → Fin 3 → ℝ} (hq : IsEuclideanNBodySolution m D U q) (t : ℝ) :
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
  simp only [spatialAngularMomentum_apply]
  refine hsum.congr_deriv ?_
  have htorque : ∑ i : ι, m i • (deriv (fun u ↦ q u i) t ⨯₃ deriv (fun u ↦ q u i) t +
      q t i ⨯₃ deriv (fun s ↦ deriv (fun u ↦ q u i) s) t) =
      ∑ i : ι, q t i ⨯₃ partialGrad U (q t) i :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [cross_self, zero_add, ← LinearMap.map_smul, hq.mul_smul_accel_eq t i]
  rw [htorque, sum_cross_partialGrad_eq_zero hD hinv (hq.mem_domain t)
    (hq.differentiableAt_potential t)]

/-- Constancy of spatial angular momentum along any solution of `IsEuclideanNBodySolution` with
$\mathrm{SO}(3)$-invariant potential `U` on open `D`. -/
theorem IsEuclideanNBodySolution.spatialAngularMomentum_const {ι : Type*} [Fintype ι]
    {m : ι → ℝ} {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (hinv : IsSO3InvariantOn D U)
    {q : ℝ → ι → Fin 3 → ℝ} (hq : IsEuclideanNBodySolution m D U q) (t₁ t₂ : ℝ) :
    spatialAngularMomentum m (q t₁) (fun i ↦ deriv (fun u ↦ q u i) t₁) =
      spatialAngularMomentum m (q t₂) (fun i ↦ deriv (fun u ↦ q u i) t₂) := by
  ext a
  exact is_const_of_deriv_eq_zero
    (fun s ↦
      (hasDerivAt_pi.mp (hq.spatialAngularMomentum_hasDerivAt_zero hD hinv s) a).differentiableAt)
    (fun s ↦ (hasDerivAt_pi.mp (hq.spatialAngularMomentum_hasDerivAt_zero hD hinv s) a).deriv)
    t₁ t₂

/-- **Pizzetti homographic body-frame equation**: along a homographic motion
`q t i = θ t • (R t *ᵥ Q i)` solving `IsEuclideanNBodySolution m D U q` with `θ` twice
differentiable and `R(t) ∈ SO(3)` twice differentiable, pulling back
`m i • q''(t, i) = ∂U/∂q_i(q(t))` by `(R t)ᵀ` yields
$m_i \bigl(\ddot{\theta} Q_i + 2\dot{\theta}(\Omega \times Q_i) +
\theta(\dot{\Omega} \times Q_i + \Omega \times (\Omega \times Q_i))\bigr) =
R^\mathsf{T} \frac{\partial U}{\partial q_i}(q(t))$. -/
theorem pizzetti_homographic_body_accel {ι : Type*}
    {m : ι → ℝ} {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    {θ θ' θ'' : ℝ → ℝ}
    (hθd : ∀ t, HasDerivAt θ (θ' t) t) (hθ'd : ∀ t, HasDerivAt θ' (θ'' t) t)
    {R R' : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hSO : ∀ t, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRd : ∀ t a b, HasDerivAt (fun s ↦ R s a b) (R' t a b) t)
    {Ω Ω' : ℝ → Fin 3 → ℝ} (hΩ : ∀ t, Ω t = bodyAngularVel (R t) (R' t))
    (hΩd : ∀ t, HasDerivAt Ω (Ω' t) t)
    {Q : ι → Fin 3 → ℝ}
    (hq : IsEuclideanNBodySolution m D U (fun t i ↦ θ t • (R t *ᵥ Q i)))
    (t : ℝ) (i : ι) :
    m i • (θ'' t • Q i + (2 * θ' t) • (Ω t ⨯₃ Q i) +
        θ t • (Ω' t ⨯₃ Q i + Ω t ⨯₃ (Ω t ⨯₃ Q i))) =
      (R t)ᵀ *ᵥ partialGrad U (fun j ↦ θ t • (R t *ᵥ Q j)) i := by
  have hSkew : (R t)ᵀ * R' t = TauCeti.crossProductMatrix ℝ (Ω t) := by
    rw [hΩ t]
    exact (crossProductMatrix_bodyAngularVel
      (Filter.Eventually.of_forall fun s ↦ (Matrix.mem_orthogonalGroup_iff' _ _).mp (hSO s).1)
      (hRd t)).symm
  let B : ℝ → Fin 3 → ℝ := fun s ↦ θ s • Q i
  let B' : ℝ → Fin 3 → ℝ := fun s ↦ θ' s • Q i
  let B'' : Fin 3 → ℝ := θ'' t • Q i
  have hB : ∀ s, HasDerivAt B (B' s) s := fun s ↦ (hθd s).smul_const (Q i)
  have hB' : HasDerivAt B' B'' t := (hθ'd t).smul_const (Q i)
  have hq_eq : (fun s ↦ θ s • (R s *ᵥ Q i)) = fun s ↦ R s *ᵥ B s := funext fun s ↦ by
    simp only [B, Matrix.mulVec_smul]
  have hvel_at : ∀ s, HasDerivAt (fun u ↦ θ u • (R u *ᵥ Q i))
      (R s *ᵥ (B' s + Ω s ⨯₃ B s)) s := fun s ↦ by
    rw [hq_eq]
    simpa only [← hΩ s] using hasDerivAt_mulVec_of_bodyAngularVel
      (Filter.Eventually.of_forall fun u ↦ (hSO u).1) (hRd s) (hB s)
  have hvel_fn : (fun s ↦ deriv (fun u ↦ θ u • (R u *ᵥ Q i)) s) =
      fun s ↦ R s *ᵥ (B' s + Ω s ⨯₃ B s) := funext fun s ↦ (hvel_at s).deriv
  have haccel : HasDerivAt (fun s ↦ deriv (fun u ↦ θ u • (R u *ᵥ Q i)) s)
      (R t *ᵥ (B'' + (2 : ℝ) • (Ω t ⨯₃ B' t) + Ω' t ⨯₃ B t + Ω t ⨯₃ (Ω t ⨯₃ B t))) t := by
    rw [hvel_fn]
    exact hasDerivAt_second_mulVec_of_bodyAngularVel
      ((Matrix.mem_orthogonalGroup_iff _ _).mp (hSO t).1) hSkew (hRd t) (hB t) hB' (hΩd t)
  have heq := hq.mul_smul_accel_eq t i
  rw [haccel.deriv] at heq
  have hmul := congrArg (fun v ↦ (R t)ᵀ *ᵥ v) heq
  have hRtR : (R t)ᵀ * R t = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp (hSO t).1
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hRtR, Matrix.one_mulVec] at hmul
  convert hmul using 2
  simp only [B, B', B'', LinearMap.map_smul, smul_smul, smul_add]
  abel

/-- **Pizzetti rigid equation**: specializing `pizzetti_homographic_body_accel` to $\theta \equiv 1$
with an open $\mathrm{SO}(3)$-invariant potential `U` gives both
$m_i(\dot{\Omega} \times Q_i + \Omega \times (\Omega \times Q_i)) =
\frac{\partial U}{\partial Q_i}(Q)$ and its cross-product form
$m_i\bigl(Q_i \times (\dot{\Omega} \times Q_i) +
\Omega \times (Q_i \times (\Omega \times Q_i))\bigr) =
Q_i \times \frac{\partial U}{\partial Q_i}(Q)$. -/
theorem pizzetti_rigid_body_accel {ι : Type*}
    {m : ι → ℝ} {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (hinv : IsSO3InvariantOn D U)
    {R R' : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hSO : ∀ t, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRd : ∀ t a b, HasDerivAt (fun s ↦ R s a b) (R' t a b) t)
    {Ω Ω' : ℝ → Fin 3 → ℝ} (hΩ : ∀ t, Ω t = bodyAngularVel (R t) (R' t))
    (hΩd : ∀ t, HasDerivAt Ω (Ω' t) t)
    {Q : ι → Fin 3 → ℝ} (hQ : Q ∈ D)
    (hq : IsEuclideanNBodySolution m D U (fun t i ↦ R t *ᵥ Q i)) (t : ℝ) (i : ι) :
    m i • (Ω' t ⨯₃ Q i + Ω t ⨯₃ (Ω t ⨯₃ Q i)) = partialGrad U Q i ∧
      m i • (Q i ⨯₃ (Ω' t ⨯₃ Q i) + Ω t ⨯₃ (Q i ⨯₃ (Ω t ⨯₃ Q i))) =
        Q i ⨯₃ partialGrad U Q i := by
  have hq1 : IsEuclideanNBodySolution m D U (fun t j ↦ (1 : ℝ) • (R t *ᵥ Q j)) := by
    simpa only [one_smul] using hq
  have hpiz := pizzetti_homographic_body_accel
    (fun s ↦ hasDerivAt_const s (1 : ℝ)) (fun s ↦ hasDerivAt_const s (0 : ℝ))
    hSO hRd hΩ hΩd hq1 t i
  simp only [zero_smul, zero_add, mul_zero, one_smul] at hpiz
  have hpgrad : (R t)ᵀ *ᵥ partialGrad U (fun j ↦ R t *ᵥ Q j) i = partialGrad U Q i :=
    partialGrad_comp_specialOrthogonal hD hinv (hSO t) hQ (hq.mem_domain t)
      (hq.differentiableAt_potential t) i
  rw [hpgrad] at hpiz
  refine ⟨hpiz, ?_⟩
  have hcross := congrArg (fun v ↦ Q i ⨯₃ v) hpiz
  rwa [LinearMap.map_smul, map_add, cross_cross_cross_eq_cross_cross (Q i) (Ω t)] at hcross

end EuclideanNBody

/-! ### 2. Translation and $\mathrm{SE}(3)$ invariance, linear momentum, and center of mass -/

section SE3InvarianceAndCenterOfMass

/-- A potential `U : (ι → Fin 3 → ℝ) → ℝ` is translation-invariant on `D` if
`U (fun i ↦ Q i + u) = U Q` whenever `Q ∈ D` and `(fun i ↦ Q i + u) ∈ D`. -/
@[nolint defsWithUnderscore]
def IsTranslationInvariantOn {ι : Type*} (D : Set (ι → Fin 3 → ℝ))
    (U : (ι → Fin 3 → ℝ) → ℝ) : Prop :=
  ∀ u : Fin 3 → ℝ, ∀ Q ∈ D, (fun i ↦ Q i + u) ∈ D → U (fun i ↦ Q i + u) = U Q

/-- Definitional expansion of `IsTranslationInvariantOn`. -/
theorem isTranslationInvariantOn_def {ι : Type*} (D : Set (ι → Fin 3 → ℝ))
    (U : (ι → Fin 3 → ℝ) → ℝ) :
    IsTranslationInvariantOn D U = (∀ u : Fin 3 → ℝ, ∀ Q ∈ D, (fun i ↦ Q i + u) ∈ D →
      U (fun i ↦ Q i + u) = U Q) := by rfl

/-- Characterization of `IsTranslationInvariantOn`. -/
@[simp, grind =]
theorem isTranslationInvariantOn_iff {ι : Type*} {D : Set (ι → Fin 3 → ℝ)}
    {U : (ι → Fin 3 → ℝ) → ℝ} :
    IsTranslationInvariantOn D U ↔ ∀ u : Fin 3 → ℝ, ∀ Q ∈ D, (fun i ↦ Q i + u) ∈ D →
      U (fun i ↦ Q i + u) = U Q := Iff.rfl

/-- Restriction of `IsTranslationInvariantOn` to a subset `D' ⊆ D`. -/
theorem IsTranslationInvariantOn.mono {ι : Type*} {D D' : Set (ι → Fin 3 → ℝ)}
    {U : (ι → Fin 3 → ℝ) → ℝ} (hU : IsTranslationInvariantOn D U) (hsub : D' ⊆ D) :
    IsTranslationInvariantOn D' U := fun u Q hQ hQu ↦ hU u Q (hsub hQ) (hsub hQu)

/-- A potential `U : (ι → Fin 3 → ℝ) → ℝ` is $\mathrm{SE}(3)$-invariant (invariant under rotations
and translations) on `D` if `U (fun i ↦ R *ᵥ Q i + u) = U Q` whenever `R ∈ SO(3)`, `Q ∈ D`, and
`(fun i ↦ R *ᵥ Q i + u) ∈ D`. -/
@[nolint defsWithUnderscore]
def IsSE3InvariantOn {ι : Type*} (D : Set (ι → Fin 3 → ℝ))
    (U : (ι → Fin 3 → ℝ) → ℝ) : Prop :=
  ∀ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ u : Fin 3 → ℝ, ∀ Q ∈ D,
    (fun i ↦ R *ᵥ Q i + u) ∈ D → U (fun i ↦ R *ᵥ Q i + u) = U Q

/-- Definitional expansion of `IsSE3InvariantOn`. -/
theorem isSE3InvariantOn_def {ι : Type*} (D : Set (ι → Fin 3 → ℝ))
    (U : (ι → Fin 3 → ℝ) → ℝ) :
    IsSE3InvariantOn D U = (∀ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ u : Fin 3 → ℝ, ∀ Q ∈ D, (fun i ↦ R *ᵥ Q i + u) ∈ D →
        U (fun i ↦ R *ᵥ Q i + u) = U Q) := by rfl

/-- Characterization of `IsSE3InvariantOn`. -/
@[simp, grind =]
theorem isSE3InvariantOn_iff {ι : Type*} {D : Set (ι → Fin 3 → ℝ)}
    {U : (ι → Fin 3 → ℝ) → ℝ} :
    IsSE3InvariantOn D U ↔ ∀ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ u : Fin 3 → ℝ, ∀ Q ∈ D, (fun i ↦ R *ᵥ Q i + u) ∈ D →
        U (fun i ↦ R *ᵥ Q i + u) = U Q := Iff.rfl

/-- Restriction of `IsSE3InvariantOn` to a subset `D' ⊆ D`. -/
theorem IsSE3InvariantOn.mono {ι : Type*} {D D' : Set (ι → Fin 3 → ℝ)}
    {U : (ι → Fin 3 → ℝ) → ℝ} (hU : IsSE3InvariantOn D U) (hsub : D' ⊆ D) :
    IsSE3InvariantOn D' U := fun R hR u Q hQ hRQu ↦ hU R hR u Q (hsub hQ) (hsub hRQu)

/-- Every $\mathrm{SE}(3)$-invariant potential is $\mathrm{SO}(3)$-invariant. -/
theorem IsSE3InvariantOn.isSO3InvariantOn {ι : Type*} {D : Set (ι → Fin 3 → ℝ)}
    {U : (ι → Fin 3 → ℝ) → ℝ} (hU : IsSE3InvariantOn D U) :
    IsSO3InvariantOn D U := by
  rw [isSO3InvariantOn_iff]
  intro R hR Q hQ hRQ
  have heq : (fun i ↦ R *ᵥ Q i + (0 : Fin 3 → ℝ)) = fun i ↦ R *ᵥ Q i :=
    funext fun i ↦ add_zero _
  exact (heq ▸ hU R hR 0 Q hQ (heq.symm ▸ hRQ))

/-- Every $\mathrm{SE}(3)$-invariant potential is translation-invariant. -/
theorem IsSE3InvariantOn.isTranslationInvariantOn {ι : Type*} {D : Set (ι → Fin 3 → ℝ)}
    {U : (ι → Fin 3 → ℝ) → ℝ} (hU : IsSE3InvariantOn D U) :
    IsTranslationInvariantOn D U := fun u Q hQ hQu ↦ by
  have heq : (fun i ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Q i + u) = fun i ↦ Q i + u :=
    funext fun i ↦ by rw [Matrix.one_mulVec]
  exact heq ▸ hU 1 (one_mem _) u Q hQ (heq.symm ▸ hQu)

/-- A configuration domain `D ⊆ (ι → Fin 3 → ℝ)` is translation-invariant if shifting every
particle by a common vector `u` preserves membership in `D`. -/
@[nolint defsWithUnderscore]
def IsTranslationInvariantDomain {ι : Type*} (D : Set (ι → Fin 3 → ℝ)) : Prop :=
  ∀ (u : Fin 3 → ℝ) (Q : ι → Fin 3 → ℝ), Q ∈ D → (fun i ↦ Q i + u) ∈ D

/-- Definitional expansion of `IsTranslationInvariantDomain`. -/
theorem isTranslationInvariantDomain_def {ι : Type*} (D : Set (ι → Fin 3 → ℝ)) :
    IsTranslationInvariantDomain D =
      (∀ (u : Fin 3 → ℝ) (Q : ι → Fin 3 → ℝ), Q ∈ D → (fun i ↦ Q i + u) ∈ D) := by rfl

/-- Characterization of `IsTranslationInvariantDomain`. -/
@[simp, grind =]
theorem isTranslationInvariantDomain_iff {ι : Type*} {D : Set (ι → Fin 3 → ℝ)} :
    IsTranslationInvariantDomain D ↔
      ∀ (u : Fin 3 → ℝ) (Q : ι → Fin 3 → ℝ), Q ∈ D → (fun i ↦ Q i + u) ∈ D := Iff.rfl

/-- On a translation-invariant domain, $\mathrm{SE}(3)$-invariance is equivalent to joint
$\mathrm{SO}(3)$-invariance and translation invariance. -/
theorem isSE3InvariantOn_iff_so3_and_translation {ι : Type*} {D : Set (ι → Fin 3 → ℝ)}
    {U : (ι → Fin 3 → ℝ) → ℝ} (hDt : IsTranslationInvariantDomain D) :
    IsSE3InvariantOn D U ↔ IsSO3InvariantOn D U ∧ IsTranslationInvariantOn D U := by
  refine ⟨fun h ↦ ⟨h.isSO3InvariantOn, h.isTranslationInvariantOn⟩,
    fun ⟨hso, htr⟩ R hR u Q hQ hRQu ↦ ?_⟩
  have hRQ : (fun i ↦ R *ᵥ Q i) ∈ D := by
    have h := hDt (-u) (fun i ↦ R *ᵥ Q i + u) hRQu
    simpa only [add_neg_cancel_right] using h
  exact (htr u (fun i ↦ R *ᵥ Q i) hRQ hRQu).trans (isSO3InvariantOn_iff.mp hso R hR Q hQ hRQ)

/-- Differential translation-invariance identity (Newton's third law):
$\sum_i \frac{\partial U}{\partial Q_i}(Q) = 0$ whenever `U` is translation-invariant on an open
domain `D`, `Q ∈ D`, and `U` is differentiable at `Q`. -/
theorem sum_partialGrad_eq_zero {ι : Type*} [Fintype ι]
    {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (htrans : IsTranslationInvariantOn D U)
    {Q : ι → Fin 3 → ℝ} (hQ : Q ∈ D) (hU : DifferentiableAt ℝ U Q) :
    ∑ i : ι, partialGrad U Q i = 0 := by
  have hdot : ∀ v : Fin 3 → ℝ, v ⬝ᵥ (∑ i : ι, partialGrad U Q i) = 0 := fun v ↦ by
    let γ : ℝ → ι → Fin 3 → ℝ := fun t i ↦ Q i + t • v
    have hγ0 : γ 0 = Q := by ext i a; simp [γ]
    have hγ_deriv : HasDerivAt γ (fun _ ↦ v) 0 := by
      rw [hasDerivAt_pi]
      intro i
      exact ((hasDerivAt_const (0 : ℝ) (Q i)).fun_add
        ((hasDerivAt_id' (0 : ℝ)).smul_const v)).congr_deriv (by simp)
    have hmem : ∀ᶠ t in nhds (0 : ℝ), γ t ∈ D :=
      hγ_deriv.continuousAt.preimage_mem_nhds (by rw [hγ0]; exact hD.mem_nhds hQ)
    have hU_const : (fun t ↦ U (γ t)) =ᶠ[nhds (0 : ℝ)] fun _ ↦ U Q :=
      hmem.mono fun t ht ↦ htrans (t • v) Q hQ ht
    have hderiv0 : HasDerivAt (fun t ↦ U (γ t)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (U Q)).congr_of_eventuallyEq hU_const
    have hderiv_chain : HasDerivAt (fun t ↦ U (γ t)) (fderiv ℝ U Q (fun _ ↦ v)) 0 := by
      rw [← hγ0] at hU
      have hcomp := hU.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ_deriv
      simpa only [hγ0, Function.comp_def] using hcomp
    have hfd0 : fderiv ℝ U Q (fun _ ↦ v) = 0 := hderiv_chain.unique hderiv0
    rw [fderiv_eq_sum_dotProduct_partialGrad] at hfd0
    simpa only [dotProduct_sum] using hfd0
  exact dotProduct_self_eq_zero.mp (hdot (∑ i : ι, partialGrad U Q i))

/-- Translation invariance of `partialGrad`:
$\frac{\partial U}{\partial Q_i}(Q + u) = \frac{\partial U}{\partial Q_i}(Q)$. -/
theorem partialGrad_comp_add {ι : Type*}
    {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (htrans : IsTranslationInvariantOn D U)
    (u : Fin 3 → ℝ) {Q : ι → Fin 3 → ℝ} (hQ : Q ∈ D) (hQu : (fun i ↦ Q i + u) ∈ D)
    (hU : DifferentiableAt ℝ U (fun i ↦ Q i + u)) (i : ι) :
    partialGrad U (fun j ↦ Q j + u) i = partialGrad U Q i := by
  classical
  let T : (ι → Fin 3 → ℝ) → (ι → Fin 3 → ℝ) := fun X j ↦ X j + u
  have hT_cont : Continuous T :=
    continuous_pi fun j ↦ (continuous_apply j).add continuous_const
  have hD1 : ∀ᶠ X in nhds Q, X ∈ D := hD.mem_nhds hQ
  have hD2 : ∀ᶠ X in nhds Q, T X ∈ D := hT_cont.continuousAt.preimage_mem_nhds (hD.mem_nhds hQu)
  have hev_eq : (fun X ↦ U (T X)) =ᶠ[nhds Q] U :=
    (hD1.and hD2).mono fun X ⟨hXD, hTXD⟩ ↦ htrans u X hXD hTXD
  have h1 : (fun Y ↦ U Y - U (T Q) - fderiv ℝ U (T Q) (Y - T Q)) =o[ℝ; nhds (T Q)]
      (fun Y ↦ Y - T Q) := hasFDerivAt_iff_isLittleOTVS.mp hU.hasFDerivAt
  have h2 := h1.comp_tendsto hT_cont.continuousAt.tendsto
  have hT_sub : ∀ X, T X - T Q = X - Q := fun X ↦ by ext j a; simp [T]
  have hcomp : HasFDerivAt (fun X ↦ U (T X)) (fderiv ℝ U (T Q)) Q :=
    hasFDerivAt_iff_isLittleOTVS.mpr (by simpa only [Function.comp_def, hT_sub] using h2)
  ext a
  rw [partialGrad_apply, partialGrad_apply, ← hev_eq.fderiv_eq, hcomp.fderiv]

/-- Translation invariance preserves differentiability on a translation-invariant open domain. -/
theorem differentiableAt_comp_add_of_isTranslationInvariantOn {ι : Type*}
    {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (hDt : IsTranslationInvariantDomain D) (htrans : IsTranslationInvariantOn D U)
    (u : Fin 3 → ℝ) {Q : ι → Fin 3 → ℝ} (hQ : Q ∈ D) (hU : DifferentiableAt ℝ U Q) :
    DifferentiableAt ℝ U (fun i ↦ Q i + u) := by
  let S : (ι → Fin 3 → ℝ) → (ι → Fin 3 → ℝ) := fun X j ↦ X j - u
  have hS_cont : Continuous S :=
    continuous_pi fun j ↦ (continuous_apply j).sub continuous_const
  let Qu : ι → Fin 3 → ℝ := fun j ↦ Q j + u
  have hQu : Qu ∈ D := hDt u Q hQ
  have hSQ : S Qu = Q := by ext j a; simp [S, Qu]
  have hD1 : ∀ᶠ X in nhds Qu, X ∈ D := hD.mem_nhds hQu
  have hD2 : ∀ᶠ X in nhds Qu, S X ∈ D :=
    hS_cont.continuousAt.preimage_mem_nhds (hD.mem_nhds (hSQ ▸ hQ))
  have hev_eq : U =ᶠ[nhds Qu] fun X ↦ U (S X) :=
    (hD1.and hD2).mono fun X ⟨hXD, hSXD⟩ ↦ by
      have heq : (fun i ↦ S X i + u) = X := funext fun i ↦ sub_add_cancel (X i) u
      have h := htrans u (S X) hSXD (heq.symm ▸ hXD)
      rw [heq] at h
      exact h
  have h1 : (fun Y ↦ U Y - U (S Qu) - fderiv ℝ U (S Qu) (Y - S Qu)) =o[ℝ; nhds (S Qu)]
      (fun Y ↦ Y - S Qu) := hasFDerivAt_iff_isLittleOTVS.mp (hSQ ▸ hU).hasFDerivAt
  have h2 := h1.comp_tendsto hS_cont.continuousAt.tendsto
  have hS_sub : ∀ X, S X - S Qu = X - Qu := fun X ↦ by ext j a; simp [S]
  have hcomp : HasFDerivAt (fun X ↦ U (S X)) (fderiv ℝ U (S Qu)) Qu :=
    hasFDerivAt_iff_isLittleOTVS.mpr (by simpa only [Function.comp_def, hS_sub] using h2)
  exact hcomp.differentiableAt.congr_of_eventuallyEq hev_eq

/-- Total linear momentum $P = \sum_i m_i v_i$ of a particle system. -/
@[nolint defsWithUnderscore]
noncomputable def totalLinearMomentum {ι : Type*} [Fintype ι] (m : ι → ℝ)
    (v : ι → Fin 3 → ℝ) : Fin 3 → ℝ := ∑ i : ι, m i • v i

/-- Definitional expansion of `totalLinearMomentum`. -/
theorem totalLinearMomentum_def {ι : Type*} [Fintype ι] (m : ι → ℝ) (v : ι → Fin 3 → ℝ) :
    totalLinearMomentum m v = ∑ i : ι, m i • v i := by rfl

/-- Evaluation of `totalLinearMomentum`. -/
@[simp, grind =]
theorem totalLinearMomentum_apply {ι : Type*} [Fintype ι] (m : ι → ℝ) (v : ι → Fin 3 → ℝ) :
    totalLinearMomentum m v = ∑ i : ι, m i • v i := by rfl

/-- Center of mass (barycenter) $q_{\mathrm{cm}} = (\sum_i m_i)^{-1} \sum_i m_i q_i$ of a
particle system. -/
@[nolint defsWithUnderscore]
noncomputable def centerOfMass {ι : Type*} [Fintype ι] (m : ι → ℝ)
    (q : ι → Fin 3 → ℝ) : Fin 3 → ℝ := (∑ i : ι, m i)⁻¹ • ∑ i : ι, m i • q i

/-- Definitional expansion of `centerOfMass`. -/
theorem centerOfMass_def {ι : Type*} [Fintype ι] (m : ι → ℝ) (q : ι → Fin 3 → ℝ) :
    centerOfMass m q = (∑ i : ι, m i)⁻¹ • ∑ i : ι, m i • q i := by rfl

/-- Evaluation of `centerOfMass`. -/
@[simp, grind =]
theorem centerOfMass_apply {ι : Type*} [Fintype ι] (m : ι → ℝ) (q : ι → Fin 3 → ℝ) :
    centerOfMass m q = (∑ i : ι, m i)⁻¹ • ∑ i : ι, m i • q i := by rfl

/-- Shifting a configuration by a common vector shifts `centerOfMass` by the same vector whenever
the total mass `∑ i, m i ≠ 0`. -/
theorem centerOfMass_add_const {ι : Type*} [Fintype ι] {m : ι → ℝ} (hM : ∑ i : ι, m i ≠ 0)
    (q : ι → Fin 3 → ℝ) (u : Fin 3 → ℝ) :
    centerOfMass m (fun i ↦ q i + u) = centerOfMass m q + u := by
  simp only [centerOfMass_apply, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
    inv_smul_smul₀ hM]

/-- Center-of-mass coordinates `i ↦ q i - centerOfMass m q` have zero center of mass and zero
mass-weighted coordinate sum whenever `∑ i, m i ≠ 0`. -/
theorem centerOfMass_sub_self {ι : Type*} [Fintype ι] {m : ι → ℝ} (hM : ∑ i : ι, m i ≠ 0)
    (q : ι → Fin 3 → ℝ) :
    centerOfMass m (fun i ↦ q i - centerOfMass m q) = 0 ∧
      ∑ i : ι, m i • (q i - centerOfMass m q) = 0 := by
  have hcm : centerOfMass m (fun i ↦ q i - centerOfMass m q) = 0 := by
    simpa only [sub_eq_add_neg, add_neg_cancel] using
      centerOfMass_add_const hM q (-centerOfMass m q)
  refine ⟨hcm, ?_⟩
  have h0 := congrArg (fun v ↦ (∑ i : ι, m i) • v) hcm
  rwa [centerOfMass_apply, smul_inv_smul₀ hM, smul_zero] at h0

/-- Conservation of total linear momentum (zero time derivative) along any solution of
`IsEuclideanNBodySolution` with translation-invariant potential `U` on open `D`. -/
theorem IsEuclideanNBodySolution.totalLinearMomentum_hasDerivAt_zero {ι : Type*} [Fintype ι]
    {m : ι → ℝ} {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (htrans : IsTranslationInvariantOn D U)
    {q : ℝ → ι → Fin 3 → ℝ} (hq : IsEuclideanNBodySolution m D U q) (t : ℝ) :
    HasDerivAt (fun s ↦ totalLinearMomentum m (fun i ↦ deriv (fun u ↦ q u i) s)) 0 t := by
  have hsum : HasDerivAt
      (fun s ↦ ∑ i : ι, m i • deriv (fun u ↦ q u i) s)
      (∑ i : ι, m i • deriv (fun s ↦ deriv (fun u ↦ q u i) s) t) t := by
    rw [hasDerivAt_pi]
    intro a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact HasDerivAt.fun_sum fun i _ ↦
      ((hasDerivAt_pi.mp (hq.hasDerivAt_vel t i) a).const_mul (m i)).congr_deriv (by simp)
  refine hsum.congr_deriv ?_
  calc ∑ i : ι, m i • deriv (fun s ↦ deriv (fun u ↦ q u i) s) t
      = ∑ i : ι, partialGrad U (q t) i :=
        Finset.sum_congr rfl fun i _ ↦ hq.mul_smul_accel_eq t i
    _ = 0 := sum_partialGrad_eq_zero hD htrans (hq.mem_domain t)
        (hq.differentiableAt_potential t)

/-- Constancy of total linear momentum along any solution of `IsEuclideanNBodySolution` with
translation-invariant potential `U` on open `D`. -/
theorem IsEuclideanNBodySolution.totalLinearMomentum_const {ι : Type*} [Fintype ι]
    {m : ι → ℝ} {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (htrans : IsTranslationInvariantOn D U)
    {q : ℝ → ι → Fin 3 → ℝ} (hq : IsEuclideanNBodySolution m D U q) (t₁ t₂ : ℝ) :
    totalLinearMomentum m (fun i ↦ deriv (fun u ↦ q u i) t₁) =
      totalLinearMomentum m (fun i ↦ deriv (fun u ↦ q u i) t₂) := by
  ext a
  exact is_const_of_deriv_eq_zero
    (fun s ↦
      (hasDerivAt_pi.mp (hq.totalLinearMomentum_hasDerivAt_zero hD htrans s) a).differentiableAt)
    (fun s ↦ (hasDerivAt_pi.mp (hq.totalLinearMomentum_hasDerivAt_zero hD htrans s) a).deriv)
    t₁ t₂

/-- Derivative of the center of mass along any solution of `IsEuclideanNBodySolution` with
translation-invariant potential `U` on open `D`. -/
theorem IsEuclideanNBodySolution.hasDerivAt_centerOfMass {ι : Type*} [Fintype ι]
    (m : ι → ℝ) {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (htrans : IsTranslationInvariantOn D U)
    {q : ℝ → ι → Fin 3 → ℝ} (hq : IsEuclideanNBodySolution m D U q) (t : ℝ) :
    HasDerivAt (fun s ↦ centerOfMass m (q s))
      (centerOfMass m (fun i ↦ deriv (fun s ↦ q s i) 0)) t := by
  have hsum : HasDerivAt
      (fun s ↦ ∑ i : ι, m i • q s i)
      (∑ i : ι, m i • deriv (fun u ↦ q u i) t) t := by
    rw [hasDerivAt_pi]
    intro a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact HasDerivAt.fun_sum fun i _ ↦
      ((hasDerivAt_pi.mp (hq.hasDerivAt_pos t i) a).const_mul (m i)).congr_deriv (by simp)
  have hcm := hsum.const_smul (∑ i : ι, m i)⁻¹
  have hP := hq.totalLinearMomentum_const hD htrans t 0
  simp only [totalLinearMomentum_apply] at hP
  rwa [hP] at hcm

/-- Linear motion of the center of mass:
$q_{\mathrm{cm}}(t) = q_{\mathrm{cm}}(0) + t \cdot v_{\mathrm{cm}}$ along any solution of
`IsEuclideanNBodySolution` with translation-invariant potential `U` on open `D`. -/
theorem IsEuclideanNBodySolution.centerOfMass_eq_add_smul {ι : Type*} [Fintype ι]
    (m : ι → ℝ) {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (htrans : IsTranslationInvariantOn D U)
    {q : ℝ → ι → Fin 3 → ℝ} (hq : IsEuclideanNBodySolution m D U q) (t : ℝ) :
    centerOfMass m (q t) =
      centerOfMass m (q 0) + t • centerOfMass m (fun i ↦ deriv (fun s ↦ q s i) 0) := by
  let v₀ := centerOfMass m (fun i ↦ deriv (fun s ↦ q s i) 0)
  have hdiff : ∀ s : ℝ, HasDerivAt (fun u ↦ centerOfMass m (q u) - u • v₀) 0 s := fun s ↦ by
    have hv : HasDerivAt (fun u : ℝ ↦ u • v₀) v₀ s :=
      ((hasDerivAt_id' s).smul_const v₀).congr_deriv (one_smul ℝ v₀)
    exact ((hq.hasDerivAt_centerOfMass m hD htrans s).fun_sub hv).congr_deriv (sub_self v₀)
  have hconst : centerOfMass m (q t) - t • v₀ = centerOfMass m (q 0) - (0 : ℝ) • v₀ := by
    ext a
    exact is_const_of_deriv_eq_zero
      (fun s ↦ (hasDerivAt_pi.mp (hdiff s) a).differentiableAt)
      (fun s ↦ (hasDerivAt_pi.mp (hdiff s) a).deriv) t 0
  rw [zero_smul, sub_zero] at hconst
  exact eq_add_of_sub_eq hconst

/-- **Center-of-mass frame reduction**: shifting any `IsEuclideanNBodySolution` with
translation-invariant potential `U` on a translation-invariant open domain `D` (and `∑ i, m i ≠ 0`)
by its center of mass `q_rel t i = q t i - centerOfMass m (q t)` yields another
`IsEuclideanNBodySolution` with identically vanishing center of mass and total linear momentum. -/
theorem IsEuclideanNBodySolution.centerOfMass_frame_isEuclideanNBodySolution
    {ι : Type*} [Fintype ι] {m : ι → ℝ} (hM : ∑ i : ι, m i ≠ 0)
    {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (hDt : IsTranslationInvariantDomain D) (htrans : IsTranslationInvariantOn D U)
    {q : ℝ → ι → Fin 3 → ℝ} (hq : IsEuclideanNBodySolution m D U q) :
    let q_rel : ℝ → ι → Fin 3 → ℝ := fun t i ↦ q t i - centerOfMass m (q t)
    IsEuclideanNBodySolution m D U q_rel ∧
      (∀ t, centerOfMass m (q_rel t) = 0) ∧
      (∀ t, totalLinearMomentum m (fun i ↦ deriv (fun s ↦ q_rel s i) t) = 0) := by
  intro q_rel
  let v₀ := centerOfMass m (fun i ↦ deriv (fun s ↦ q s i) 0)
  have hcm_d : ∀ s, HasDerivAt (fun u ↦ centerOfMass m (q u)) v₀ s :=
    fun s ↦ hq.hasDerivAt_centerOfMass m hD htrans s
  have hrel_d : ∀ t i,
      HasDerivAt (fun s ↦ q_rel s i) (deriv (fun u ↦ q u i) t - v₀) t := fun t i ↦
    (hq.hasDerivAt_pos t i).fun_sub (hcm_d t)
  have hrel_vel_fn : ∀ i,
      (fun s ↦ deriv (fun u ↦ q_rel u i) s) = fun s ↦ deriv (fun u ↦ q u i) s - v₀ :=
    fun i ↦ funext fun s ↦ (hrel_d s i).deriv
  have hrel_dd : ∀ t i,
      HasDerivAt (fun s ↦ deriv (fun u ↦ q_rel u i) s)
        (deriv (fun s ↦ deriv (fun u ↦ q u i) s) t) t := fun t i ↦ by
    rw [hrel_vel_fn i]
    simpa only [sub_zero] using (hq.hasDerivAt_vel t i).fun_sub (hasDerivAt_const t v₀)
  have hmem : ∀ t, q_rel t ∈ D := fun t ↦ by
    simpa only [q_rel, sub_eq_add_neg] using hDt (-centerOfMass m (q t)) (q t) (hq.mem_domain t)
  have hsol : IsEuclideanNBodySolution m D U q_rel := fun t ↦ by
    have hU_rel : DifferentiableAt ℝ U (q_rel t) := by
      simpa only [q_rel, sub_eq_add_neg] using
        differentiableAt_comp_add_of_isTranslationInvariantOn hD hDt htrans (-centerOfMass m (q t))
          (hq.mem_domain t) (hq.differentiableAt_potential t)
    refine ⟨hmem t, hU_rel, fun i ↦
      ⟨(hrel_d t i).differentiableAt, (hrel_dd t i).differentiableAt, ?_⟩⟩
    rw [(hrel_dd t i).deriv, hq.mul_smul_accel_eq t i]
    have hpgrad : partialGrad U (q_rel t) i = partialGrad U (q t) i := by
      simpa only [q_rel, sub_eq_add_neg] using
        partialGrad_comp_add hD htrans (-centerOfMass m (q t)) (hq.mem_domain t)
          (by simpa only [q_rel, sub_eq_add_neg] using hmem t)
          (by simpa only [q_rel, sub_eq_add_neg] using hU_rel) i
    exact hpgrad.symm
  refine ⟨hsol, fun t ↦ (centerOfMass_sub_self hM (q t)).1, fun t ↦ ?_⟩
  simp only [totalLinearMomentum_apply, hrel_vel_fn, smul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_smul]
  have hP := hq.totalLinearMomentum_const hD htrans t 0
  simp only [totalLinearMomentum_apply] at hP
  rw [hP]
  simp only [v₀, centerOfMass_apply, smul_smul, mul_inv_cancel₀ hM, one_smul, sub_self]

end SE3InvarianceAndCenterOfMass

/-! ### 3. Mutual-distance rigid motions (Definition 1) and Euclidean Gram lift -/

section DistanceRigidMotion

/-- A configuration curve `q : ℝ → ι → Fin 3 → ℝ` is a **mutual-distance rigid motion** if all
squared pairwise distances `|(q s i - q s j)|^2` remain constant in time. -/
@[nolint defsWithUnderscore]
def IsDistanceRigidMotion {ι : Type*} (q : ℝ → ι → Fin 3 → ℝ) : Prop :=
  ∀ s t : ℝ, ∀ i j : ι, (q s i - q s j) ⬝ᵥ (q s i - q s j) = (q t i - q t j) ⬝ᵥ (q t i - q t j)

/-- Definitional expansion of `IsDistanceRigidMotion`. -/
theorem isDistanceRigidMotion_def {ι : Type*} (q : ℝ → ι → Fin 3 → ℝ) :
    IsDistanceRigidMotion q = (∀ s t : ℝ, ∀ i j : ι,
      (q s i - q s j) ⬝ᵥ (q s i - q s j) = (q t i - q t j) ⬝ᵥ (q t i - q t j)) := by rfl

/-- Characterization of `IsDistanceRigidMotion`. -/
@[simp, grind =]
theorem isDistanceRigidMotion_iff {ι : Type*} {q : ℝ → ι → Fin 3 → ℝ} :
    IsDistanceRigidMotion q ↔ ∀ s t : ℝ, ∀ i j : ι,
      (q s i - q s j) ⬝ᵥ (q s i - q s j) = (q t i - q t j) ⬝ᵥ (q t i - q t j) := Iff.rfl

/-- Characterization of `IsDistanceRigidMotion` via Euclidean distances
`Real.sqrt ((q t i - q t j) ⬝ᵥ (q t i - q t j))`. -/
theorem isDistanceRigidMotion_iff_dist {ι : Type*} {q : ℝ → ι → Fin 3 → ℝ} :
    IsDistanceRigidMotion q ↔ ∀ s t : ℝ, ∀ i j : ι,
      Real.sqrt ((q s i - q s j) ⬝ᵥ (q s i - q s j)) =
        Real.sqrt ((q t i - q t j) ⬝ᵥ (q t i - q t j)) := by
  refine ⟨fun h s t i j ↦ congrArg Real.sqrt (h s t i j), fun h s t i j ↦ ?_⟩
  have hsq := congrArg (· ^ 2) (h s t i j)
  rwa [Real.sq_sqrt (Matrix.dotProduct_self_nonneg _),
    Real.sq_sqrt (Matrix.dotProduct_self_nonneg _)] at hsq

/-- Every Gram rigid motion (`IsRigidMotion`) preserves all mutual distances. -/
theorem IsRigidMotion.isDistanceRigidMotion {ι : Type*} {q : ℝ → ι → Fin 3 → ℝ}
    (hq : IsRigidMotion q) : IsDistanceRigidMotion q := fun s t i j ↦ by
  simp only [sub_dotProduct, dotProduct_sub, isRigidMotion_iff.mp hq s t]

/-- On configurations with constant individual norms (`∀ t i, q t i ⬝ᵥ q t i = q 0 i ⬝ᵥ q 0 i`),
`IsDistanceRigidMotion q` is equivalent to `IsRigidMotion q`. -/
theorem isDistanceRigidMotion_iff_isRigidMotion_of_dotProduct_self_const {ι : Type*}
    {q : ℝ → ι → Fin 3 → ℝ} (hnorm : ∀ t i, q t i ⬝ᵥ q t i = q 0 i ⬝ᵥ q 0 i) :
    IsDistanceRigidMotion q ↔ IsRigidMotion q := by
  refine ⟨fun hdist ↦ ?_, fun hq ↦ IsRigidMotion.isDistanceRigidMotion hq⟩
  rw [isRigidMotion_iff]
  intro s t i j
  have hd := hdist s t i j
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm (q s j) (q s i),
    dotProduct_comm (q t j) (q t i), hnorm s i, hnorm s j, hnorm t i, hnorm t j] at hd
  linarith

/-- On the unit sphere $\mathbb{S}^2$, mutual-distance constancy (`IsDistanceRigidMotion`) is
equivalent to inner-product constancy (`IsRigidMotion`). -/
theorem isDistanceRigidMotion_iff_isRigidMotion_of_unitSphere {ι : Type*}
    {q : ℝ → ι → Fin 3 → ℝ} (hsph : ∀ t i, q t i ⬝ᵥ q t i = 1) :
    IsDistanceRigidMotion q ↔ IsRigidMotion q :=
  isDistanceRigidMotion_iff_isRigidMotion_of_dotProduct_self_const fun t i ↦
    (hsph t i).trans (hsph 0 i).symm

/-- Adding any time-dependent translation `r t` preserves `IsDistanceRigidMotion`. -/
theorem isDistanceRigidMotion_add_const {ι : Type*} {q : ℝ → ι → Fin 3 → ℝ} (r : ℝ → Fin 3 → ℝ)
    (hq : IsDistanceRigidMotion q) :
    IsDistanceRigidMotion (fun t i ↦ q t i + r t) := fun s t i j ↦ by
  simpa only [add_sub_add_right_eq_sub] using hq s t i j

/-- **Center-of-mass Gram rigidity**: if `q` preserves all mutual distances
(`IsDistanceRigidMotion q`) and the total mass `∑ i, m i ≠ 0`, then the center-of-mass trajectory
`fun t i ↦ q t i - centerOfMass m (q t)` is a Gram rigid motion (`IsRigidMotion`). -/
theorem isRigidMotion_sub_centerOfMass_of_isDistanceRigidMotion {ι : Type*} [Fintype ι]
    {m : ι → ℝ} (hM : ∑ i : ι, m i ≠ 0) {q : ℝ → ι → Fin 3 → ℝ}
    (hq : IsDistanceRigidMotion q) :
    IsRigidMotion (fun t i ↦ q t i - centerOfMass m (q t)) := by
  let q_rel : ℝ → ι → Fin 3 → ℝ := fun t i ↦ q t i - centerOfMass m (q t)
  have hsum0 : ∀ t : ℝ, ∑ j : ι, m j • q_rel t j = 0 :=
    fun t ↦ (centerOfMass_sub_self hM (q t)).2
  have hdist_rel : IsDistanceRigidMotion q_rel := fun s t i j ↦ by
    simpa only [q_rel, sub_sub_sub_cancel_right] using hq s t i j
  have hid1 : ∀ t i,
      ∑ j : ι, m j * ((q_rel t i - q_rel t j) ⬝ᵥ (q_rel t i - q_rel t j)) =
        (∑ j : ι, m j) * (q_rel t i ⬝ᵥ q_rel t i) +
          ∑ j : ι, m j * (q_rel t j ⬝ᵥ q_rel t j) := fun t i ↦ by
    have hdot0 : (q_rel t i ⬝ᵥ ∑ j : ι, m j • q_rel t j) = 0 := by
      rw [hsum0 t, dotProduct_zero]
    calc ∑ j : ι, m j * ((q_rel t i - q_rel t j) ⬝ᵥ (q_rel t i - q_rel t j))
        = ∑ j : ι, (m j * (q_rel t i ⬝ᵥ q_rel t i) -
            2 * (m j * (q_rel t i ⬝ᵥ q_rel t j)) + m j * (q_rel t j ⬝ᵥ q_rel t j)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm (q_rel t j) (q_rel t i)]
          ring
      _ = (∑ j : ι, m j) * (q_rel t i ⬝ᵥ q_rel t i) -
            2 * (q_rel t i ⬝ᵥ ∑ j : ι, m j • q_rel t j) +
            ∑ j : ι, m j * (q_rel t j ⬝ᵥ q_rel t j) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
            ← Finset.mul_sum, dotProduct_sum, dotProduct_smul, smul_eq_mul]
      _ = (∑ j : ι, m j) * (q_rel t i ⬝ᵥ q_rel t i) +
            ∑ j : ι, m j * (q_rel t j ⬝ᵥ q_rel t j) := by rw [hdot0, mul_zero, sub_zero]
  have hid2 : ∀ t,
      ∑ i : ι, ∑ j : ι, m i * m j * ((q_rel t i - q_rel t j) ⬝ᵥ (q_rel t i - q_rel t j)) =
        2 * (∑ i : ι, m i) * ∑ i : ι, m i * (q_rel t i ⬝ᵥ q_rel t i) := fun t ↦ by
    calc ∑ i : ι, ∑ j : ι, m i * m j * ((q_rel t i - q_rel t j) ⬝ᵥ (q_rel t i - q_rel t j))
        = ∑ i : ι, m i * ∑ j : ι, m j * ((q_rel t i - q_rel t j) ⬝ᵥ (q_rel t i - q_rel t j)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ i : ι, m i * ((∑ j : ι, m j) * (q_rel t i ⬝ᵥ q_rel t i) +
            ∑ j : ι, m j * (q_rel t j ⬝ᵥ q_rel t j)) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hid1 t i]
      _ = 2 * (∑ i : ι, m i) * ∑ i : ι, m i * (q_rel t i ⬝ᵥ q_rel t i) := by
          have hsum2 : ∑ i : ι, m i * ∑ j : ι, m j * (q_rel t j ⬝ᵥ q_rel t j) =
              (∑ i : ι, m i) * ∑ j : ι, m j * (q_rel t j ⬝ᵥ q_rel t j) :=
            (Finset.sum_mul _ _ _).symm
          simp only [mul_add, Finset.sum_add_distrib, hsum2]
          have hsum1 : ∑ i : ι, m i * ((∑ j : ι, m j) * (q_rel t i ⬝ᵥ q_rel t i)) =
              (∑ j : ι, m j) * ∑ i : ι, m i * (q_rel t i ⬝ᵥ q_rel t i) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hsum1]; ring
  have hsum_norm : ∀ s t,
      ∑ i : ι, m i * (q_rel s i ⬝ᵥ q_rel s i) = ∑ i : ι, m i * (q_rel t i ⬝ᵥ q_rel t i) :=
    fun s t ↦ by
      have h2M : 2 * (∑ i : ι, m i) ≠ 0 := mul_ne_zero two_ne_zero hM
      have hdouble : 2 * (∑ i : ι, m i) * ∑ i : ι, m i * (q_rel s i ⬝ᵥ q_rel s i) =
          2 * (∑ i : ι, m i) * ∑ i : ι, m i * (q_rel t i ⬝ᵥ q_rel t i) := by
        rw [← hid2 s, ← hid2 t]
        exact Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun j _ ↦ by rw [hdist_rel s t i j]
      exact mul_left_cancel₀ h2M hdouble
  have hnorm_const : ∀ t i, q_rel t i ⬝ᵥ q_rel t i = q_rel 0 i ⬝ᵥ q_rel 0 i := fun t i ↦ by
    have hmul : (∑ j : ι, m j) * (q_rel t i ⬝ᵥ q_rel t i) =
        (∑ j : ι, m j) * (q_rel 0 i ⬝ᵥ q_rel 0 i) := by
      have h1 : (∑ j : ι, m j) * (q_rel t i ⬝ᵥ q_rel t i) +
            ∑ j : ι, m j * (q_rel t j ⬝ᵥ q_rel t j) =
          (∑ j : ι, m j) * (q_rel 0 i ⬝ᵥ q_rel 0 i) +
            ∑ j : ι, m j * (q_rel 0 j ⬝ᵥ q_rel 0 j) := by
        rw [← hid1 t i, ← hid1 0 i]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hdist_rel t 0 i j]
      linarith [hsum_norm t 0]
    exact mul_left_cancel₀ hM hmul
  exact (isDistanceRigidMotion_iff_isRigidMotion_of_dotProduct_self_const hnorm_const).mp hdist_rel

end DistanceRigidMotion

/-! ### 4. Main $\mathbb{R}^3$ theorem (Theorem 2) and spherical-coordinate remark -/

section MainEuclideanTheorem

/-- **Euclidean Gram rigid-motion rigidity**: any Gram rigid motion (`IsRigidMotion q`) solving
`IsEuclideanNBodySolution m D U q` with positive masses `∀ i, 0 < m i` and open
$\mathrm{SO}(3)$-invariant potential `U` on `D` is a relative equilibrium
(`IsRelativeEquilibrium q`). -/
theorem isRelativeEquilibrium_of_euclideanRigidMotion {ι : Type*} [Finite ι]
    {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (hinv : IsSO3InvariantOn D U)
    {q : ℝ → ι → Fin 3 → ℝ} (hq_sol : IsEuclideanNBodySolution m D U q)
    (hq_rigid : IsRigidMotion q) :
    IsRelativeEquilibrium q := by
  let r : ι → ℝ := fun i ↦ Real.sqrt (q 0 i ⬝ᵥ q 0 i)
  have hsph : ∀ t i, q t i ⬝ᵥ q t i = r i ^ 2 := fun t i ↦ by
    rw [isRigidMotion_iff.mp hq_rigid t 0 i i, Real.sq_sqrt (Matrix.dotProduct_self_nonneg _)]
  exact isRelativeEquilibrium_of_sphericalRigidMotion hm hD hinv
    (hq_sol.isSphericalNBodySolution hsph) hq_rigid

/-- **Equivalence of rigid motions and relative equilibria in $\mathbb{R}^3$**: for any
`IsEuclideanNBodySolution` with positive masses and open $\mathrm{SO}(3)$-invariant potential,
`IsRigidMotion q ↔ IsRelativeEquilibrium q`. -/
theorem isRigidMotion_iff_isRelativeEquilibrium_of_euclideanNBodySolution {ι : Type*} [Finite ι]
    {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (hinv : IsSO3InvariantOn D U)
    {q : ℝ → ι → Fin 3 → ℝ} (hq_sol : IsEuclideanNBodySolution m D U q) :
    IsRigidMotion q ↔ IsRelativeEquilibrium q :=
  ⟨isRelativeEquilibrium_of_euclideanRigidMotion hm hD hinv hq_sol,
    isRigidMotion_of_isRelativeEquilibrium⟩

/-- **Center-of-mass frame relative equilibrium in $\mathbb{R}^3$**: for any mutual-distance
rigid motion (`IsDistanceRigidMotion q`) solving `IsEuclideanNBodySolution m D U q` with positive
masses (`[Nonempty ι]`), translation-invariant open domain `D`, and $\mathrm{SE}(3)$-invariant
potential `U`, the center-of-mass trajectory `fun t i ↦ q t i - centerOfMass m (q t)` is a
relative equilibrium. -/
theorem isRelativeEquilibrium_centerOfMass_frame_of_euclideanDistanceRigidMotion
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (hDt : IsTranslationInvariantDomain D) (hinv : IsSE3InvariantOn D U)
    {q : ℝ → ι → Fin 3 → ℝ} (hq_sol : IsEuclideanNBodySolution m D U q)
    (hq_dist : IsDistanceRigidMotion q) :
    IsRelativeEquilibrium (fun t i ↦ q t i - centerOfMass m (q t)) := by
  have hM_pos : 0 < ∑ i : ι, m i := Finset.sum_pos (fun i _ ↦ hm i) Finset.univ_nonempty
  have hsol_rel := (hq_sol.centerOfMass_frame_isEuclideanNBodySolution hM_pos.ne' hD hDt
    hinv.isTranslationInvariantOn).1
  have hrig_rel := isRigidMotion_sub_centerOfMass_of_isDistanceRigidMotion hM_pos.ne' hq_dist
  exact isRelativeEquilibrium_of_euclideanRigidMotion hm hD hinv.isSO3InvariantOn hsol_rel hrig_rel

/-- **Fixed-barycenter $\mathbb{R}^3$ rigidity via mutual distances**: if `q` solves
`IsEuclideanNBodySolution` with positive masses (`[Nonempty ι]`), translation-invariant open
domain `D`, $\mathrm{SE}(3)$-invariant potential `U`, constant mutual distances
`IsDistanceRigidMotion q`, and initial zero center of mass and total linear momentum, then
`IsRelativeEquilibrium q`. -/
theorem isRelativeEquilibrium_of_euclideanDistanceRigidMotion_of_centerOfMass_zero
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (hDt : IsTranslationInvariantDomain D) (hinv : IsSE3InvariantOn D U)
    {q : ℝ → ι → Fin 3 → ℝ} (hq_sol : IsEuclideanNBodySolution m D U q)
    (hq_dist : IsDistanceRigidMotion q)
    (hcm0 : centerOfMass m (q 0) = 0)
    (hP0 : totalLinearMomentum m (fun i ↦ deriv (fun s ↦ q s i) 0) = 0) :
    IsRelativeEquilibrium q := by
  have hcm_t : ∀ t, centerOfMass m (q t) = 0 := fun t ↦ by
    rw [hq_sol.centerOfMass_eq_add_smul m hD hinv.isTranslationInvariantOn t, hcm0,
      zero_add, centerOfMass_apply, show ∑ i : ι, m i • deriv (fun s ↦ q s i) 0 = 0 from hP0,
      smul_zero, smul_zero]
  have hrel := isRelativeEquilibrium_centerOfMass_frame_of_euclideanDistanceRigidMotion
    hm hD hDt hinv hq_sol hq_dist
  simpa only [hcm_t, sub_zero] using hrel

/-- **General Galilean relative equilibrium in $\mathbb{R}^3$ (unconstrained barycenter)**:
every mutual-distance rigid motion (`IsDistanceRigidMotion q`) solving `IsEuclideanNBodySolution`
with positive masses (`[Nonempty ι]`), translation-invariant open domain `D`, and
$\mathrm{SE}(3)$-invariant potential `U` evolves as a uniform rotation about its linearly moving
center of mass:
$q_i(t) = q_{\mathrm{cm}}(0) + t\,v_{\mathrm{cm}} + \exp(t\,\widehat{\omega})(q_i(0) -
q_{\mathrm{cm}}(0))$. -/
theorem exists_galilean_relativeEquilibrium_of_euclideanDistanceRigidMotion
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (hDt : IsTranslationInvariantDomain D) (hinv : IsSE3InvariantOn D U)
    {q : ℝ → ι → Fin 3 → ℝ} (hq_sol : IsEuclideanNBodySolution m D U q)
    (hq_dist : IsDistanceRigidMotion q) :
    ∃ ω : Fin 3 → ℝ,
      let q₀ := centerOfMass m (q 0)
      let v₀ := centerOfMass m (fun i ↦ deriv (fun s ↦ q s i) 0)
      ∀ t i, q t i =
        q₀ + t • v₀ + NormedSpace.exp (t • TauCeti.crossProductMatrix ℝ ω) *ᵥ (q 0 i - q₀) := by
  obtain ⟨ω, hω⟩ := isRelativeEquilibrium_centerOfMass_frame_of_euclideanDistanceRigidMotion
    hm hD hDt hinv hq_sol hq_dist
  refine ⟨ω, fun t i ↦ ?_⟩
  have hcm := hq_sol.centerOfMass_eq_add_smul m hD hinv.isTranslationInvariantOn t
  have hrel := hω t i
  dsimp only at hrel
  rw [← hrel, hcm]
  abel

/-- **Spherical / cylindrical coordinate description**: if a relative equilibrium has constant
angular velocity aligned with the $z$-axis `ω = ![0, 0, ωz]` and initial cylindrical coordinates
`q 0 i = ![ρ i * cos (φ₀ i), ρ i * sin (φ₀ i), z₀ i]`, then
`q t i = ![ρ i * cos (φ₀ i + ωz * t), ρ i * sin (φ₀ i + ωz * t), z₀ i]` (constant radial distance
and polar angle, constant azimuthal angular speed $\dot{\varphi}_i = \omega_z$). -/
theorem relativeEquilibrium_zAxis_cylindrical {ι : Type*} {q : ℝ → ι → Fin 3 → ℝ}
    {ωz : ℝ} (hq : ∀ t i,
      q t i = NormedSpace.exp (t • TauCeti.crossProductMatrix ℝ ![0, 0, ωz]) *ᵥ q 0 i)
    {ρ φ₀ z₀ : ι → ℝ}
    (hq0 : ∀ i, q 0 i = ![ρ i * Real.cos (φ₀ i), ρ i * Real.sin (φ₀ i), z₀ i])
    (t : ℝ) (i : ι) :
    q t i = ![ρ i * Real.cos (φ₀ i + ωz * t), ρ i * Real.sin (φ₀ i + ωz * t), z₀ i] := by
  have hsmul : t • TauCeti.crossProductMatrix ℝ ![0, 0, ωz] =
      (ωz * t) • TauCeti.crossProductMatrix ℝ ![0, 0, 1] := by
    rw [← map_smul, ← map_smul]
    congr 1
    ext k; fin_cases k <;> simp [mul_comm]
  rw [hq t i, hsmul, ← rotMatZ_eq_exp, hq0 i]
  ext a
  fin_cases a <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, rotMatZ_apply, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.cos_add, Real.sin_add] <;>
    ring

/-- Mutual-distance equivalence on $\mathbb{S}^2$: for any `IsSphericalNBodySolution` on the unit
sphere `r = fun _ ↦ 1` with positive masses and open $\mathrm{SO}(3)$-invariant potential `U`,
`IsDistanceRigidMotion q ↔ IsRelativeEquilibrium q`. -/
theorem isDistanceRigidMotion_iff_isRelativeEquilibrium_on_sphere {ι : Type*} [Finite ι]
    {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    {D : Set (ι → Fin 3 → ℝ)} {U : (ι → Fin 3 → ℝ) → ℝ}
    (hD : IsOpen D) (hinv : IsSO3InvariantOn D U)
    {q : ℝ → ι → Fin 3 → ℝ}
    (hq_sol : IsSphericalNBodySolution m (fun _ ↦ 1) D U q) :
    IsDistanceRigidMotion q ↔ IsRelativeEquilibrium q := by
  have hsph : ∀ t i, q t i ⬝ᵥ q t i = 1 := fun t i ↦ by
    simpa only [one_pow] using hq_sol.dotProduct_self_eq t i
  exact (isDistanceRigidMotion_iff_isRigidMotion_of_unitSphere hsph).trans
    (isRigidMotion_iff_isRelativeEquilibrium_on_sphere hm hD hinv hq_sol)

/-- Negative witness: `curvedCotangentDomain (Fin 2)` is not translation-invariant. -/
theorem not_isTranslationInvariantDomain_curvedCotangentDomain :
    ¬ IsTranslationInvariantDomain (curvedCotangentDomain (Fin 2)) := by
  intro h
  let Q : Fin 2 → Fin 3 → ℝ := ![ ![1, 0, 0], ![0, 1, 0] ]
  have hQ : Q ∈ curvedCotangentDomain (Fin 2) := by
    rw [mem_curvedCotangentDomain_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Q, dotProduct, Fin.sum_univ_three]
  have hQu := mem_curvedCotangentDomain_iff.mp (h ![1, 0, 0] Q hQ) (0 : Fin 2) 1 (by decide)
  simp [Q, dotProduct, Fin.sum_univ_three] at hQu
  norm_num at hQu

end MainEuclideanTheorem

end Papers.arxiv_2409_16545
