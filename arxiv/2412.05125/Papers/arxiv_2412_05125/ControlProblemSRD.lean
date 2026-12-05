module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rene Henrion, Georg Stadler, Florian
   Wechsung, "Optimal control under uncertainty with joint chance state constraints:
   almost-everywhere bounds, variance reduction, and application to (bi-)linear elliptic PDEs",
   arXiv:2412.05125, https://arxiv.org/abs/2412.05125. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05125.SphericalRadialR2CQ
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Application of Spherical-Radial Decomposition to Elliptic PDE Control Problems

This module formalizes Section 4, Section 5.1, and Section 6.2–6.3 of R. Henrion, G. Stadler, and
F. Wechsung, *Optimal control under uncertainty with joint chance state constraints:
almost-everywhere bounds, variance reduction, and application to (bi-)linear elliptic PDEs*
(`arXiv:2412.05125`).

## Main declarations

* `Papers.arxiv_2412_05125.parametricState`, `Papers.arxiv_2412_05125.meanState`,
  `Papers.arxiv_2412_05125.sensitivityState`, `Papers.arxiv_2412_05125.sensitivityDir`,
  `Papers.arxiv_2412_05125.discreteUpperConstraint`,
  `Papers.arxiv_2412_05125.discreteLowerConstraint`,
  `Papers.arxiv_2412_05125.discreteJointConstraint`: discretized joint state constraints
  (`\eqref{eq:chancedisc}`, `\eqref{gidef}`) for general continuous linear evaluation or local
  averaging functionals `E : Fin M → (Y →L[ℝ] ℝ)`.
* `Papers.arxiv_2412_05125.parametricState_eq_meanState_sub`,
  `Papers.arxiv_2412_05125.stateCovarianceOp`: implicit dimension reduction / Karhunen–Loève
  state expansion and transformed state covariance operator `A(u)⁻¹ B C₀ B⋆ A(u)⁻⋆`
  (`Section 4.2`, `\eqref{eq:kl-eta}`).
* `Papers.arxiv_2412_05125.discreteSlater_iff`,
  `Papers.arxiv_2412_05125.discreteUpperRayRadius_eq`,
  `Papers.arxiv_2412_05125.discreteLowerRayRadius_eq`: concrete strict Slater characterization
  (`\eqref{slatericonc}`) and closed-form ray radii (`\eqref{eq:rho_j}`, `\eqref{eq:rho_Mj}`).
* `Papers.arxiv_2412_05125.hasFDerivAt_invOp_apply`,
  `Papers.arxiv_2412_05125.hasFDerivAt_discreteUpperConstraint_u`,
  `Papers.arxiv_2412_05125.hasFDerivAt_discreteLowerConstraint_u`,
  `Papers.arxiv_2412_05125.hasDerivAt_discreteUpperConstraint_z`,
  `Papers.arxiv_2412_05125.hasDerivAt_discreteLowerConstraint_z`: partial derivatives of the
  discretized state constraints with respect to the control `u` and random parameter `z`
  (`\eqref{eq:nabla_u}`, `\eqref{eq:nabla_z}`).
* `Papers.arxiv_2412_05125.prop_control_r2cq`,
  `Papers.arxiv_2412_05125.prop_control_srd_ae_hasFDerivAt`,
  `Papers.arxiv_2412_05125.prop_control_srd_ae_contDiffAt_linear`: Section 4.3 Proposition
  showing that pairwise linear independence of the spatial sensitivity vectors
  `(E_i(y^{(1)}), ..., E_i(y^{(K)}))` implies `SatisfiesR2CQ` and probability-one differentiability
  of the SRD probability estimator `srdApprox`.
* `Papers.arxiv_2412_05125.linearTrackingObjective_expectation_eq`,
  `Papers.arxiv_2412_05125.dirichletSinEigenfunction_deriv2`,
  `Papers.arxiv_2412_05125.bilinearDeterministicEigenfunction`: analytical expectation reduction
  (`\eqref{eq:optcon-red}`) and exact PDE eigenfunction identities from Sections 5.1 and 6.3.

## Source correspondence

* `chance-notes.tex`, Section 4.1 (`eq:chancedisc`, `gidef`),
  Section 4.2 (`subsec:KL`, `eq:kl-eta`), Section 4.3 (`slatericonc`, `eq:rho_j`, `eq:rho_Mj`,
  `eq:nabla_u`, `eq:nabla_z`, Proposition at lines 746–752), Section 5.1 (`eq:optcon-red`), and
  Section 6.2–6.3 (`eq:bilinear-yi`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2412_05125

/-! ### Section 4.1 & 4.2: Discretized State Constraints and State Expansion -/

section DiscretizedConstraints

variable {U Y V H : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {K M : ℕ}

/-- Parametric PDE state `y^u(z) := A(u)⁻¹ (f - C u - B ξ₀ - ∑_{k=1}^K z_k B e_k)`
(`\eqref{eq:controltostate}`, `\eqref{gidef}`). -/
def parametricState (A : U → (Y ≃L[ℝ] V)) (B : H →L[ℝ] V) (C : U →L[ℝ] V)
    (f : V) (ξ₀ : H) (e : Fin K → H) (u : U) (z : EuclideanSpace ℝ (Fin K)) : Y :=
  (A u).symm (f - C u - B ξ₀ - ∑ k : Fin K, z k • B (e k))

/-- Definitional expansion of `parametricState`. -/
theorem parametricState_def (A : U → (Y ≃L[ℝ] V)) (B : H →L[ℝ] V) (C : U →L[ℝ] V)
    (f : V) (ξ₀ : H) (e : Fin K → H) (u : U) (z : EuclideanSpace ℝ (Fin K)) :
    parametricState A B C f ξ₀ e u z =
      (A u).symm (f - C u - B ξ₀ - ∑ k : Fin K, z k • B (e k)) :=
  rfl

/-- Evaluation formula for `parametricState`. -/
@[simp, grind =]
theorem parametricState_apply (A : U → (Y ≃L[ℝ] V)) (B : H →L[ℝ] V) (C : U →L[ℝ] V)
    (f : V) (ξ₀ : H) (e : Fin K → H) (u : U) (z : EuclideanSpace ℝ (Fin K)) :
    parametricState A B C f ξ₀ e u z =
      (A u).symm (f - C u - B ξ₀ - ∑ k : Fin K, z k • B (e k)) :=
  rfl

/-- Mean state `y_0^u := A(u)⁻¹ (f - C u - B ξ₀)` (`\eqref{eq:kl-eta}`, `\eqref{slatericonc}`). -/
def meanState (A : U → (Y ≃L[ℝ] V)) (B : H →L[ℝ] V) (C : U →L[ℝ] V)
    (f : V) (ξ₀ : H) (u : U) : Y :=
  (A u).symm (f - C u - B ξ₀)

/-- Definitional expansion of `meanState`. -/
theorem meanState_def (A : U → (Y ≃L[ℝ] V)) (B : H →L[ℝ] V) (C : U →L[ℝ] V)
    (f : V) (ξ₀ : H) (u : U) :
    meanState A B C f ξ₀ u = (A u).symm (f - C u - B ξ₀) :=
  rfl

/-- Evaluation formula for `meanState`. -/
@[simp, grind =]
theorem meanState_apply (A : U → (Y ≃L[ℝ] V)) (B : H →L[ℝ] V) (C : U →L[ℝ] V)
    (f : V) (ξ₀ : H) (u : U) :
    meanState A B C f ξ₀ u = (A u).symm (f - C u - B ξ₀) :=
  rfl

/-- Sensitivity state `y^{(k)}(u) := -A(u)⁻¹ (B e_k)` solving `A(u) y + B e_k = 0`
(`Section 4.3`, line 744). -/
def sensitivityState (A : U → (Y ≃L[ℝ] V)) (B : H →L[ℝ] V) (e : Fin K → H)
    (u : U) (k : Fin K) : Y :=
  -(A u).symm (B (e k))

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
/-- Definitional expansion of `sensitivityState`. -/
theorem sensitivityState_def (A : U → (Y ≃L[ℝ] V)) (B : H →L[ℝ] V) (e : Fin K → H)
    (u : U) (k : Fin K) :
    sensitivityState A B e u k = -(A u).symm (B (e k)) :=
  rfl

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
/-- Evaluation formula for `sensitivityState`. -/
@[simp, grind =]
theorem sensitivityState_apply (A : U → (Y ≃L[ℝ] V)) (B : H →L[ℝ] V) (e : Fin K → H)
    (u : U) (k : Fin K) :
    sensitivityState A B e u k = -(A u).symm (B (e k)) :=
  rfl

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
/-- `y^{(k)}(u)` satisfies the sensitivity PDE `A(u) y^{(k)}(u) + B e_k = 0`. -/
theorem sensitivityState_eq_zero (A : U → (Y ≃L[ℝ] V)) (B : H →L[ℝ] V) (e : Fin K → H)
    (u : U) (k : Fin K) :
    A u (sensitivityState A B e u k) + B (e k) = 0 := by
  simp [sensitivityState_apply]

/-- **Section 4.2 state expansion (`\eqref{eq:kl-eta}`)**:
`y^u(z) = y_0^u - A(u)⁻¹ B (∑_{k=1}^K z_k e_k) = y_0^u + ∑_{k=1}^K z_k y^{(k)}(u)`. -/
theorem parametricState_eq_meanState_sub (A : U → (Y ≃L[ℝ] V)) (B : H →L[ℝ] V) (C : U →L[ℝ] V)
    (f : V) (ξ₀ : H) (e : Fin K → H) (u : U) (z : EuclideanSpace ℝ (Fin K)) :
    parametricState A B C f ξ₀ e u z =
      meanState A B C f ξ₀ u - (A u).symm (B (∑ k : Fin K, z k • e k)) := by
  simp only [parametricState_apply, meanState_apply, map_sub, map_sum, map_smul]

/-- Expansion of `parametricState` in terms of sensitivity states `y^{(k)}(u)`. -/
theorem parametricState_eq_meanState_add_sum (A : U → (Y ≃L[ℝ] V)) (B : H →L[ℝ] V) (C : U →L[ℝ] V)
    (f : V) (ξ₀ : H) (e : Fin K → H) (u : U) (z : EuclideanSpace ℝ (Fin K)) :
    parametricState A B C f ξ₀ e u z =
      meanState A B C f ξ₀ u + ∑ k : Fin K, z k • sensitivityState A B e u k := by
  rw [parametricState_eq_meanState_sub, map_sum, map_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [sensitivityState_apply, smul_neg]

/-- Upper discretized constraint `g_j(u, z) := E_j(y^u(z)) - y_up_j` (`\eqref{gidef}`). -/
def discreteUpperConstraint (A : U → (Y ≃L[ℝ] V)) (B : H →L[ℝ] V) (C : U →L[ℝ] V)
    (f : V) (ξ₀ : H) (e : Fin K → H) (E : Fin M → (Y →L[ℝ] ℝ)) (y_up : Fin M → ℝ)
    (j : Fin M) (u : U) (z : EuclideanSpace ℝ (Fin K)) : ℝ :=
  E j (parametricState A B C f ξ₀ e u z) - y_up j

/-- Lower discretized constraint `g_{M+j}(u, z) := y_low_j - E_j(y^u(z))` (`\eqref{gidef}`). -/
def discreteLowerConstraint (A : U → (Y ≃L[ℝ] V)) (B : H →L[ℝ] V) (C : U →L[ℝ] V)
    (f : V) (ξ₀ : H) (e : Fin K → H) (E : Fin M → (Y →L[ℝ] ℝ)) (y_low : Fin M → ℝ)
    (j : Fin M) (u : U) (z : EuclideanSpace ℝ (Fin K)) : ℝ :=
  y_low j - E j (parametricState A B C f ξ₀ e u z)

/-- Combined `2M`-component discretized constraint family indexed by `Fin M ⊕ Fin M`
(`\eqref{gidef}`, `p = 2M`). -/
def discreteJointConstraint (A : U → (Y ≃L[ℝ] V)) (B : H →L[ℝ] V) (C : U →L[ℝ] V)
    (f : V) (ξ₀ : H) (e : Fin K → H) (E : Fin M → (Y →L[ℝ] ℝ)) (y_low y_up : Fin M → ℝ) :
    Fin M ⊕ Fin M → U → EuclideanSpace ℝ (Fin K) → ℝ :=
  Sum.elim (discreteUpperConstraint A B C f ξ₀ e E y_up)
    (discreteLowerConstraint A B C f ξ₀ e E y_low)

/-- Definitional expansion of `discreteUpperConstraint`. -/
theorem discreteUpperConstraint_def (A : U → (Y ≃L[ℝ] V)) (B : H →L[ℝ] V) (C : U →L[ℝ] V)
    (f : V) (ξ₀ : H) (e : Fin K → H) (E : Fin M → (Y →L[ℝ] ℝ)) (y_up : Fin M → ℝ)
    (j : Fin M) (u : U) (z : EuclideanSpace ℝ (Fin K)) :
    discreteUpperConstraint A B C f ξ₀ e E y_up j u z =
      E j (parametricState A B C f ξ₀ e u z) - y_up j :=
  rfl

/-- Definitional expansion of `discreteLowerConstraint`. -/
theorem discreteLowerConstraint_def (A : U → (Y ≃L[ℝ] V)) (B : H →L[ℝ] V) (C : U →L[ℝ] V)
    (f : V) (ξ₀ : H) (e : Fin K → H) (E : Fin M → (Y →L[ℝ] ℝ)) (y_low : Fin M → ℝ)
    (j : Fin M) (u : U) (z : EuclideanSpace ℝ (Fin K)) :
    discreteLowerConstraint A B C f ξ₀ e E y_low j u z =
      y_low j - E j (parametricState A B C f ξ₀ e u z) :=
  rfl

/-- Evaluation formula for `discreteUpperConstraint`. -/
@[simp, grind =]
theorem discreteUpperConstraint_apply (A : U → (Y ≃L[ℝ] V)) (B : H →L[ℝ] V) (C : U →L[ℝ] V)
    (f : V) (ξ₀ : H) (e : Fin K → H) (E : Fin M → (Y →L[ℝ] ℝ)) (y_up : Fin M → ℝ)
    (j : Fin M) (u : U) (z : EuclideanSpace ℝ (Fin K)) :
    discreteUpperConstraint A B C f ξ₀ e E y_up j u z =
      E j (parametricState A B C f ξ₀ e u z) - y_up j :=
  rfl

/-- Evaluation formula for `discreteLowerConstraint`. -/
@[simp, grind =]
theorem discreteLowerConstraint_apply (A : U → (Y ≃L[ℝ] V)) (B : H →L[ℝ] V) (C : U →L[ℝ] V)
    (f : V) (ξ₀ : H) (e : Fin K → H) (E : Fin M → (Y →L[ℝ] ℝ)) (y_low : Fin M → ℝ)
    (j : Fin M) (u : U) (z : EuclideanSpace ℝ (Fin K)) :
    discreteLowerConstraint A B C f ξ₀ e E y_low j u z =
      y_low j - E j (parametricState A B C f ξ₀ e u z) :=
  rfl

/-- **Equivalence with `\eqref{eq:chancedisc}`**: all `2M` discretized constraints are nonpositive
if and only if `y_low j ≤ E_j(y^u(z)) ≤ y_up j` for every `j ∈ Fin M`. -/
theorem forall_discreteJointConstraint_le_zero_iff (A : U → (Y ≃L[ℝ] V)) (B : H →L[ℝ] V)
    (C : U →L[ℝ] V) (f : V) (ξ₀ : H) (e : Fin K → H) (E : Fin M → (Y →L[ℝ] ℝ))
    (y_low y_up : Fin M → ℝ) (u : U) (z : EuclideanSpace ℝ (Fin K)) :
    (∀ ι : Fin M ⊕ Fin M,
        discreteJointConstraint A B C f ξ₀ e E y_low y_up ι u z ≤ 0) ↔
      ∀ j : Fin M,
        y_low j ≤ E j (parametricState A B C f ξ₀ e u z) ∧
          E j (parametricState A B C f ξ₀ e u z) ≤ y_up j := by
  simp only [Sum.forall, discreteJointConstraint, Sum.elim_inl, Sum.elim_inr,
    discreteUpperConstraint_apply, discreteLowerConstraint_apply, sub_nonpos]
  exact ⟨fun ⟨hup, hlow⟩ j ↦ ⟨hlow j, hup j⟩, fun h ↦ ⟨fun j ↦ (h j).2, fun j ↦ (h j).1⟩⟩

/-- Sensitivity gradient vector `b_j(u) ∈ EuclideanSpace ℝ (Fin K)` with coordinates
`E_j(y^{(k)}(u)) = -E_j(A(u)⁻¹ (B e_k))` (`\eqref{eq:nabla_z}`). -/
def discreteSensitivityVec (A : U → (Y ≃L[ℝ] V)) (B : H →L[ℝ] V) (e : Fin K → H)
    (E : Fin M → (Y →L[ℝ] ℝ)) (j : Fin M) (u : U) : EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 fun k : Fin K ↦ E j (sensitivityState A B e u k)

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
/-- Coordinate evaluation of `discreteSensitivityVec`. -/
@[simp, grind =]
theorem discreteSensitivityVec_apply (A : U → (Y ≃L[ℝ] V)) (B : H →L[ℝ] V) (e : Fin K → H)
    (E : Fin M → (Y →L[ℝ] ℝ)) (j : Fin M) (u : U) (k : Fin K) :
    discreteSensitivityVec A B e E j u k = E j (sensitivityState A B e u k) :=
  rfl

/-- Affine-in-`z` representation of `discreteUpperConstraint`:
`g_j(u, z) = (E_j(y_0^u) - y_up_j) + ⟪b_j(u), z⟫_ℝ`. -/
theorem discreteUpperConstraint_eq_affineConstraint (A : U → (Y ≃L[ℝ] V)) (B : H →L[ℝ] V)
    (C : U →L[ℝ] V) (f : V) (ξ₀ : H) (e : Fin K → H) (E : Fin M → (Y →L[ℝ] ℝ))
    (y_up : Fin M → ℝ) (j : Fin M) (u : U) (z : EuclideanSpace ℝ (Fin K)) :
    discreteUpperConstraint A B C f ξ₀ e E y_up j u z =
      affineConstraint (fun u' ↦ E j (meanState A B C f ξ₀ u') - y_up j)
        (discreteSensitivityVec A B e E j) u z := by
  rw [discreteUpperConstraint_apply, parametricState_eq_meanState_add_sum, map_add, map_sum,
    affineConstraint_def, PiLp.inner_apply]
  simp only [map_smul, smul_eq_mul, discreteSensitivityVec_apply, RCLike.inner_apply, conj_trivial]
  ring

/-- Affine-in-`z` representation of `discreteLowerConstraint`:
`g_{M+j}(u, z) = (y_low_j - E_j(y_0^u)) + ⟪-b_j(u), z⟫_ℝ`. -/
theorem discreteLowerConstraint_eq_affineConstraint (A : U → (Y ≃L[ℝ] V)) (B : H →L[ℝ] V)
    (C : U →L[ℝ] V) (f : V) (ξ₀ : H) (e : Fin K → H) (E : Fin M → (Y →L[ℝ] ℝ))
    (y_low : Fin M → ℝ) (j : Fin M) (u : U) (z : EuclideanSpace ℝ (Fin K)) :
    discreteLowerConstraint A B C f ξ₀ e E y_low j u z =
      affineConstraint (fun u' ↦ y_low j - E j (meanState A B C f ξ₀ u'))
        (fun u' ↦ -discreteSensitivityVec A B e E j u') u z := by
  rw [discreteLowerConstraint_apply, parametricState_eq_meanState_add_sum, map_add, map_sum,
    affineConstraint_def, inner_neg_left, PiLp.inner_apply]
  simp only [map_smul, smul_eq_mul, discreteSensitivityVec_apply, RCLike.inner_apply, conj_trivial]
  ring

/-- **Concrete strict Slater condition (`\eqref{slatericonc}`)**: strict feasibility at the
mean `z = 0` holds for all `2M` discretized constraints if and only if
`y_low j < E_j(y_0^u) < y_up j` for every `j ∈ Fin M`. -/
theorem discreteSlater_iff (A : U → (Y ≃L[ℝ] V)) (B : H →L[ℝ] V) (C : U →L[ℝ] V)
    (f : V) (ξ₀ : H) (e : Fin K → H) (E : Fin M → (Y →L[ℝ] ℝ)) (y_low y_up : Fin M → ℝ)
    (u : U) :
    (∀ ι : Fin M ⊕ Fin M,
        discreteJointConstraint A B C f ξ₀ e E y_low y_up ι u 0 < 0) ↔
      ∀ j : Fin M,
        y_low j < E j (meanState A B C f ξ₀ u) ∧ E j (meanState A B C f ξ₀ u) < y_up j := by
  simp only [Sum.forall, discreteJointConstraint, Sum.elim_inl, Sum.elim_inr,
    discreteUpperConstraint_apply, discreteLowerConstraint_apply, parametricState_apply,
    meanState_apply, PiLp.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero, sub_lt_zero]
  exact ⟨fun ⟨hup, hlow⟩ j ↦ ⟨hlow j, hup j⟩, fun h ↦ ⟨fun j ↦ (h j).2, fun j ↦ (h j).1⟩⟩

/-- Sensitivity direction `δ(u, v) := A(u)⁻¹ B (∑_{k=1}^K (L v)_k e_k)` (`Section 4.3`, L732). -/
def sensitivityDir (A : U → (Y ≃L[ℝ] V)) (B : H →L[ℝ] V) (e : Fin K → H)
    (L : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K))
    (u : U) (v : EuclideanSpace ℝ (Fin K)) : Y :=
  (A u).symm (B (∑ k : Fin K, (L v k) • e k))

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
/-- Definitional expansion of `sensitivityDir`. -/
theorem sensitivityDir_def (A : U → (Y ≃L[ℝ] V)) (B : H →L[ℝ] V) (e : Fin K → H)
    (L : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K))
    (u : U) (v : EuclideanSpace ℝ (Fin K)) :
    sensitivityDir A B e L u v = (A u).symm (B (∑ k : Fin K, (L v k) • e k)) :=
  rfl

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
/-- Inner product identity `⟪b_j(u), L v⟫_ℝ = -E_j(δ(u, v))`. -/
theorem inner_discreteSensitivityVec_eq_neg_sensitivityDir (A : U → (Y ≃L[ℝ] V))
    (B : H →L[ℝ] V) (e : Fin K → H) (E : Fin M → (Y →L[ℝ] ℝ))
    (L : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K))
    (j : Fin M) (u : U) (v : EuclideanSpace ℝ (Fin K)) :
    ⟪discreteSensitivityVec A B e E j u, L v⟫_ℝ = -E j (sensitivityDir A B e L u v) := by
  rw [PiLp.inner_apply, sensitivityDir_def, map_sum, map_sum, map_sum]
  simp only [discreteSensitivityVec_apply, sensitivityState_apply, map_smul, map_neg, smul_eq_mul,
    RCLike.inner_apply, conj_trivial, mul_neg, Finset.sum_neg_distrib]

/-- **Explicit ray radius `\eqref{eq:rho_j}`** for the upper state constraint `g_j(u, ·)`:
under `E_j(y_0^u) < y_up j`, `ρ_j(u, v) = (y_0^u(x_j) - y_up(x_j)) / δ(u, v)(x_j)` if
`δ(u, v)(x_j) < 0` and `⊤` otherwise. -/
theorem discreteUpperRayRadius_eq (A : U → (Y ≃L[ℝ] V)) (B : H →L[ℝ] V) (C : U →L[ℝ] V)
    (f : V) (ξ₀ : H) (e : Fin K → H) (E : Fin M → (Y →L[ℝ] ℝ)) (y_up : Fin M → ℝ)
    (L : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K))
    (j : Fin M) {u : U} (hslat : E j (meanState A B C f ξ₀ u) < y_up j)
    (v : EuclideanSpace ℝ (Fin K)) :
    radialRadius (discreteUpperConstraint A B C f ξ₀ e E y_up j) 0 L u v =
      if E j (sensitivityDir A B e L u v) < 0 then
        ENNReal.ofReal ((E j (meanState A B C f ξ₀ u) - y_up j) /
          E j (sensitivityDir A B e L u v))
      else ⊤ := by
  let a : U → ℝ := fun u' ↦ E j (meanState A B C f ξ₀ u') - y_up j
  let b : U → EuclideanSpace ℝ (Fin K) := discreteSensitivityVec A B e E j
  have heq : discreteUpperConstraint A B C f ξ₀ e E y_up j = affineConstraint a b := by
    ext u' z'
    exact discreteUpperConstraint_eq_affineConstraint A B C f ξ₀ e E y_up j u' z'
  have hm : affineConstraint a b u 0 < 0 := by
    simp only [affineConstraint_def, a, inner_zero_right, add_zero]
    linarith
  have hsl : ⟪b u, L v⟫_ℝ = -E j (sensitivityDir A B e L u v) :=
    inner_discreteSensitivityVec_eq_neg_sensitivityDir A B e E L j u v
  rw [heq]
  by_cases hneg : E j (sensitivityDir A B e L u v) < 0
  · have hpos : 0 < ⟪b u, L v⟫_ℝ := by linarith
    simp only [hneg, ↓reduceIte, radialRadius_affine_eq_ofReal hm hpos]
    congr 1
    simp only [affineConstraint_def, a, inner_zero_right, add_zero, hsl]
    field_simp [hneg.ne]
  · have hnonpos : ⟪b u, L v⟫_ℝ ≤ 0 := by linarith
    simp only [hneg, ↓reduceIte, radialRadius_affine_eq_top hm hnonpos]

/-- **Explicit ray radius `\eqref{eq:rho_Mj}`** for the lower state constraint `g_{M+j}(u, ·)`:
under `y_low j < E_j(y_0^u)`, `ρ_{M+j}(u, v) = (y_0^u(x_j) - y_low(x_j)) / δ(u, v)(x_j)` if
`δ(u, v)(x_j) > 0` and `⊤` otherwise. -/
theorem discreteLowerRayRadius_eq (A : U → (Y ≃L[ℝ] V)) (B : H →L[ℝ] V) (C : U →L[ℝ] V)
    (f : V) (ξ₀ : H) (e : Fin K → H) (E : Fin M → (Y →L[ℝ] ℝ)) (y_low : Fin M → ℝ)
    (L : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K))
    (j : Fin M) {u : U} (hslat : y_low j < E j (meanState A B C f ξ₀ u))
    (v : EuclideanSpace ℝ (Fin K)) :
    radialRadius (discreteLowerConstraint A B C f ξ₀ e E y_low j) 0 L u v =
      if 0 < E j (sensitivityDir A B e L u v) then
        ENNReal.ofReal ((E j (meanState A B C f ξ₀ u) - y_low j) /
          E j (sensitivityDir A B e L u v))
      else ⊤ := by
  let a : U → ℝ := fun u' ↦ y_low j - E j (meanState A B C f ξ₀ u')
  let b : U → EuclideanSpace ℝ (Fin K) := fun u' ↦ -discreteSensitivityVec A B e E j u'
  have heq : discreteLowerConstraint A B C f ξ₀ e E y_low j = affineConstraint a b := by
    ext u' z'
    exact discreteLowerConstraint_eq_affineConstraint A B C f ξ₀ e E y_low j u' z'
  have hm : affineConstraint a b u 0 < 0 := by
    simp only [affineConstraint_def, a, inner_zero_right, add_zero]
    linarith
  have hsl : ⟪b u, L v⟫_ℝ = E j (sensitivityDir A B e L u v) := by
    simp only [b, inner_neg_left, inner_discreteSensitivityVec_eq_neg_sensitivityDir, neg_neg]
  rw [heq]
  by_cases hpos : 0 < E j (sensitivityDir A B e L u v)
  · have hpos' : 0 < ⟪b u, L v⟫_ℝ := by linarith
    simp only [hpos, ↓reduceIte, radialRadius_affine_eq_ofReal hm hpos']
    congr 1
    simp only [affineConstraint_def, a, inner_zero_right, add_zero, hsl]
    field_simp [hpos.ne']
    ring
  · have hnonpos : ⟪b u, L v⟫_ℝ ≤ 0 := by linarith
    simp only [hpos, ↓reduceIte, radialRadius_affine_eq_top hm hnonpos]

end DiscretizedConstraints

/-! ### Section 4.3: Control Derivatives and Rank-2 Constraint Qualification -/

section ConcreteGradientsAndR2CQ

variable {U Y V H : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {K M N : ℕ}

/-- **Product-rule derivative for parametric linear inverse `u ↦ A(u)⁻¹ g(u)`**:
if `u ↦ A(u)` is Fréchet differentiable at `ubar` with derivative `A'`, `u ↦ A(u)⁻¹` is
continuous at `ubar`, and `g : U → V` has Fréchet derivative `g'` at `ubar`, then `u ↦ A(u)⁻¹ g(u)`
is Fréchet differentiable at `ubar` with derivative
`h ↦ -A(ubar)⁻¹ ((A' h) (A(ubar)⁻¹ (g ubar))) + A(ubar)⁻¹ (g' h)`. -/
theorem hasFDerivAt_invOp_comp {A : U → (Y ≃L[ℝ] V)} {A' : U →L[ℝ] (Y →L[ℝ] V)}
    {g : U → V} {g' : U →L[ℝ] V} {ubar : U}
    (hA : HasFDerivAt (fun u ↦ (A u : Y →L[ℝ] V)) A' ubar)
    (hAinv_cont : ContinuousAt (fun u ↦ ((A u).symm : V →L[ℝ] Y)) ubar)
    (hg : HasFDerivAt g g' ubar) :
    HasFDerivAt (fun u ↦ (A u).symm (g u))
      (-((A ubar).symm : V →L[ℝ] Y).comp (A'.flip ((A ubar).symm (g ubar))) +
        ((A ubar).symm : V →L[ℝ] Y).comp g') ubar := by
  let y₀ : Y := (A ubar).symm (g ubar)
  let D : U →L[ℝ] Y :=
    -((A ubar).symm : V →L[ℝ] Y).comp (A'.flip y₀) + ((A ubar).symm : V →L[ℝ] Y).comp g'
  have hid : ∀ u : U, (A u).symm (g u) - y₀ =
      -((A ubar).symm : V →L[ℝ] Y) (((A u : Y →L[ℝ] V) - (A ubar : Y →L[ℝ] V)) ((A u).symm (g u))) +
        ((A ubar).symm : V →L[ℝ] Y) (g u - g ubar) := by
    intro u
    have hw : (A u : Y →L[ℝ] V) ((A u).symm (g u)) = g u := (A u).apply_symm_apply (g u)
    have h1 : (A ubar : Y →L[ℝ] V) ((A u).symm (g u) - y₀) =
        -(((A u : Y →L[ℝ] V) - (A ubar : Y →L[ℝ] V)) ((A u).symm (g u))) + (g u - g ubar) := by
      simp only [ContinuousLinearEquiv.coe_coe, map_sub, ContinuousLinearEquiv.apply_symm_apply,
        y₀, sub_apply, hw]
      abel
    have h2 := congrArg (A ubar).symm h1
    simpa only [ContinuousLinearEquiv.symm_apply_apply, map_add, map_neg,
      ContinuousLinearEquiv.coe_coe] using h2
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have h_decomp : (fun h : U ↦ (A (ubar + h)).symm (g (ubar + h)) - (A ubar).symm (g ubar) - D h) =
      fun h : U ↦ -((A ubar).symm : V →L[ℝ] Y)
        (((A (ubar + h) : Y →L[ℝ] V) - (A ubar : Y →L[ℝ] V) - A' h) y₀ +
          ((A (ubar + h) : Y →L[ℝ] V) - (A ubar : Y →L[ℝ] V))
            ((A (ubar + h)).symm (g (ubar + h)) - y₀)) +
        ((A ubar).symm : V →L[ℝ] Y) (g (ubar + h) - g ubar - g' h) := by
    ext h
    have hid_h := hid (ubar + h)
    have hsplit_arg :
        ((A (ubar + h) : Y →L[ℝ] V) - (A ubar : Y →L[ℝ] V)) ((A (ubar + h)).symm (g (ubar + h))) =
          ((A (ubar + h) : Y →L[ℝ] V) - (A ubar : Y →L[ℝ] V)) y₀ +
            ((A (ubar + h) : Y →L[ℝ] V) - (A ubar : Y →L[ℝ] V))
              ((A (ubar + h)).symm (g (ubar + h)) - y₀) := by
      rw [← map_add]
      congr 1
      abel
    have hsub1 : (((A (ubar + h) : Y →L[ℝ] V) - (A ubar : Y →L[ℝ] V) - A' h) y₀) =
        ((A (ubar + h) : Y →L[ℝ] V) - (A ubar : Y →L[ℝ] V)) y₀ - (A' h) y₀ :=
      sub_apply _ _ y₀
    have s1 : (A (ubar + h)).symm (g (ubar + h)) - y₀ - D h =
        -((A ubar).symm : V →L[ℝ] Y)
            (((A (ubar + h) : Y →L[ℝ] V) - (A ubar : Y →L[ℝ] V))
              ((A (ubar + h)).symm (g (ubar + h)))) +
          ((A ubar).symm : V →L[ℝ] Y) (g (ubar + h) - g ubar) -
          (-((A ubar).symm : V →L[ℝ] Y) ((A' h) y₀) + ((A ubar).symm : V →L[ℝ] Y) (g' h)) := by
      rw [hid_h]
      rfl
    have s2 : ((A ubar).symm : V →L[ℝ] Y)
        (((A (ubar + h) : Y →L[ℝ] V) - (A ubar : Y →L[ℝ] V)) ((A (ubar + h)).symm (g (ubar + h)))) =
        ((A ubar).symm : V →L[ℝ] Y) (((A (ubar + h) : Y →L[ℝ] V) - (A ubar : Y →L[ℝ] V)) y₀) +
          ((A ubar).symm : V →L[ℝ] Y)
            (((A (ubar + h) : Y →L[ℝ] V) - (A ubar : Y →L[ℝ] V))
              ((A (ubar + h)).symm (g (ubar + h)) - y₀)) := by
      rw [hsplit_arg, map_add]
    have s3 : ((A ubar).symm : V →L[ℝ] Y)
        (((A (ubar + h) : Y →L[ℝ] V) - (A ubar : Y →L[ℝ] V) - A' h) y₀ +
          ((A (ubar + h) : Y →L[ℝ] V) - (A ubar : Y →L[ℝ] V))
            ((A (ubar + h)).symm (g (ubar + h)) - y₀)) =
        ((A ubar).symm : V →L[ℝ] Y) (((A (ubar + h) : Y →L[ℝ] V) - (A ubar : Y →L[ℝ] V)) y₀) -
          ((A ubar).symm : V →L[ℝ] Y) ((A' h) y₀) +
          ((A ubar).symm : V →L[ℝ] Y)
            (((A (ubar + h) : Y →L[ℝ] V) - (A ubar : Y →L[ℝ] V))
              ((A (ubar + h)).symm (g (ubar + h)) - y₀)) := by
      rw [hsub1, map_add, map_sub]
    have s4 : ((A ubar).symm : V →L[ℝ] Y) (g (ubar + h) - g ubar - g' h) =
        ((A ubar).symm : V →L[ℝ] Y) (g (ubar + h) - g ubar) -
          ((A ubar).symm : V →L[ℝ] Y) (g' h) :=
      map_sub _ _ _
    change (A (ubar + h)).symm (g (ubar + h)) - y₀ - D h = _
    rw [s1, s2, s3, s4]
    abel
  rw [h_decomp]
  have hA_o := hasFDerivAt_iff_isLittleO_nhds_zero.mp hA
  have h1_o : (fun h : U ↦ ((A (ubar + h) : Y →L[ℝ] V) - (A ubar : Y →L[ℝ] V) - A' h) y₀) =o[𝓝 0]
      (fun h : U ↦ h) :=
    ((ContinuousLinearMap.apply ℝ V y₀).isBigO_comp
      (fun h : U ↦ (A (ubar + h) : Y →L[ℝ] V) - (A ubar : Y →L[ℝ] V) - A' h) (𝓝 0)).trans_isLittleO
      hA_o
  have hA_diff_O : (fun h : U ↦ (A (ubar + h) : Y →L[ℝ] V) - (A ubar : Y →L[ℝ] V)) =O[𝓝 0]
      (fun h : U ↦ h) := by
    have h_add := hA_o.isBigO.add (A'.isBigO_id (𝓝 (0 : U)))
    refine h_add.congr' (Eventually.of_forall fun h ↦ by simp) (Eventually.of_forall fun _ ↦ rfl)
  have ht : Tendsto (fun h : U ↦ ubar + h) (𝓝 0) (𝓝 ubar) := by
    simpa using (tendsto_const_nhds (x := ubar)).add (tendsto_id : Tendsto id (𝓝 (0 : U)) (𝓝 0))
  have h_inv_tendsto :
      Tendsto (fun h : U ↦ (A (ubar + h)).symm (g (ubar + h)) - y₀) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun u : U ↦ ((A u).symm : V →L[ℝ] Y) (g u)) ubar :=
      hAinv_cont.clm_apply hg.continuousAt
    simpa [y₀] using (hc.tendsto.comp ht).sub_const y₀
  have h2_o : (fun h : U ↦ ((A (ubar + h) : Y →L[ℝ] V) - (A ubar : Y →L[ℝ] V))
      ((A (ubar + h)).symm (g (ubar + h)) - y₀)) =o[𝓝 0] (fun h : U ↦ h) := by
    rw [Asymptotics.isLittleO_iff]
    obtain ⟨C, hC_pos, hC_ev⟩ := hA_diff_O.exists_pos
    intro c hc
    have hε : 0 < c / C := div_pos hc hC_pos
    have hsmall : ∀ᶠ h : U in 𝓝 0, ‖(A (ubar + h)).symm (g (ubar + h)) - y₀‖ ≤ c / C :=
      (Metric.tendsto_nhds.mp h_inv_tendsto (c / C) hε).mono fun _ hh ↦ by
        rw [dist_zero_right] at hh
        exact hh.le
    filter_upwards [hC_ev.bound, hsmall] with h hC hsm
    calc ‖((A (ubar + h) : Y →L[ℝ] V) - (A ubar : Y →L[ℝ] V))
          ((A (ubar + h)).symm (g (ubar + h)) - y₀)‖
        ≤ ‖(A (ubar + h) : Y →L[ℝ] V) - (A ubar : Y →L[ℝ] V)‖ *
            ‖(A (ubar + h)).symm (g (ubar + h)) - y₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C * ‖h‖) * (c / C) :=
          mul_le_mul hC hsm (norm_nonneg _) (mul_nonneg hC_pos.le (norm_nonneg _))
      _ = c * ‖h‖ := by field_simp [hC_pos.ne']
  have hg_o := hasFDerivAt_iff_isLittleO_nhds_zero.mp hg
  have h_sum_o : (fun h : U ↦ -((A ubar).symm : V →L[ℝ] Y)
      (((A (ubar + h) : Y →L[ℝ] V) - (A ubar : Y →L[ℝ] V) - A' h) y₀ +
        ((A (ubar + h) : Y →L[ℝ] V) - (A ubar : Y →L[ℝ] V))
          ((A (ubar + h)).symm (g (ubar + h)) - y₀))) =o[𝓝 0] (fun h : U ↦ h) :=
    ((((A ubar).symm : V →L[ℝ] Y).isBigO_comp _ (𝓝 0)).trans_isLittleO (h1_o.add h2_o)).neg_left
  exact h_sum_o.add ((((A ubar).symm : V →L[ℝ] Y).isBigO_comp _ (𝓝 0)).trans_isLittleO hg_o)

/-- **Inverse-operator derivative formula** at a constant right-hand side `w : V`:
`u ↦ A(u)⁻¹ w` has Fréchet derivative `h ↦ -A(ubar)⁻¹ ((A' h) (A(ubar)⁻¹ w))` at `ubar`. -/
theorem hasFDerivAt_invOp_apply {A : U → (Y ≃L[ℝ] V)} {A' : U →L[ℝ] (Y →L[ℝ] V)} {ubar : U}
    (hA : HasFDerivAt (fun u ↦ (A u : Y →L[ℝ] V)) A' ubar)
    (hAinv_cont : ContinuousAt (fun u ↦ ((A u).symm : V →L[ℝ] Y)) ubar) (w : V) :
    HasFDerivAt (fun u ↦ (A u).symm w)
      (-((A ubar).symm : V →L[ℝ] Y).comp (A'.flip ((A ubar).symm w))) ubar := by
  simpa using hasFDerivAt_invOp_comp hA hAinv_cont (hasFDerivAt_const w ubar)

/-- **Control derivative `\eqref{eq:nabla_u}`** of the upper constraint `g_j(·, z)` at `ubar`:
`⟨∇_u g_j(ubar, z), h⟩ = E_j(-A(ubar)⁻¹ ((A'(ubar) h) y^{ubar}(z)) - A(ubar)⁻¹ (C h))`. -/
theorem hasFDerivAt_discreteUpperConstraint_u {A : U → (Y ≃L[ℝ] V)}
    {A' : U →L[ℝ] (Y →L[ℝ] V)} {ubar : U}
    (hA : HasFDerivAt (fun u ↦ (A u : Y →L[ℝ] V)) A' ubar)
    (hAinv_cont : ContinuousAt (fun u ↦ ((A u).symm : V →L[ℝ] Y)) ubar)
    (B : H →L[ℝ] V) (C : U →L[ℝ] V) (f : V) (ξ₀ : H) (e : Fin K → H)
    (E : Fin M → (Y →L[ℝ] ℝ)) (y_up : Fin M → ℝ) (j : Fin M)
    (z : EuclideanSpace ℝ (Fin K)) :
    HasFDerivAt (fun u ↦ discreteUpperConstraint A B C f ξ₀ e E y_up j u z)
      ((E j).comp
        (-((A ubar).symm : V →L[ℝ] Y).comp (A'.flip (parametricState A B C f ξ₀ e ubar z)) -
          ((A ubar).symm : V →L[ℝ] Y).comp C)) ubar := by
  let rhs : U → V := fun u ↦ f - C u - B ξ₀ - ∑ k : Fin K, z k • B (e k)
  have hrhs : HasFDerivAt rhs (-C) ubar := by
    have h1 : HasFDerivAt (fun u : U ↦ f - C u) (0 - C) ubar :=
      (hasFDerivAt_const f ubar).sub C.hasFDerivAt
    rw [zero_sub] at h1
    have h2 : HasFDerivAt (fun u : U ↦ f - C u - B ξ₀) (-C) ubar :=
      h1.sub_const (B ξ₀)
    simpa [rhs] using h2.sub_const (∑ k : Fin K, z k • B (e k))
  have hstate := hasFDerivAt_invOp_comp hA hAinv_cont hrhs
  have houter : HasFDerivAt (fun u : U ↦ E j ((A u).symm (rhs u)) - y_up j)
      ((E j).comp
        (-((A ubar).symm : V →L[ℝ] Y).comp (A'.flip ((A ubar).symm (rhs ubar))) +
          ((A ubar).symm : V →L[ℝ] Y).comp (-C))) ubar :=
    ((E j).hasFDerivAt.comp ubar hstate).sub_const (y_up j)
  have hfun : (fun u : U ↦ discreteUpperConstraint A B C f ξ₀ e E y_up j u z) =
      fun u : U ↦ E j ((A u).symm (rhs u)) - y_up j := by
    ext u
    simp [discreteUpperConstraint_apply, parametricState_apply, rhs]
  rw [hfun]
  convert houter using 1
  ext h
  simp [rhs, sub_eq_add_neg]

/-- **Control derivative `\eqref{eq:nabla_u}`** of the lower constraint `g_{M+j}(·, z)` at `ubar`:
`⟨∇_u g_{M+j}(ubar, z), h⟩ = -⟨∇_u g_j(ubar, z), h⟩`. -/
theorem hasFDerivAt_discreteLowerConstraint_u {A : U → (Y ≃L[ℝ] V)}
    {A' : U →L[ℝ] (Y →L[ℝ] V)} {ubar : U}
    (hA : HasFDerivAt (fun u ↦ (A u : Y →L[ℝ] V)) A' ubar)
    (hAinv_cont : ContinuousAt (fun u ↦ ((A u).symm : V →L[ℝ] Y)) ubar)
    (B : H →L[ℝ] V) (C : U →L[ℝ] V) (f : V) (ξ₀ : H) (e : Fin K → H)
    (E : Fin M → (Y →L[ℝ] ℝ)) (y_low : Fin M → ℝ) (j : Fin M)
    (z : EuclideanSpace ℝ (Fin K)) :
    HasFDerivAt (fun u ↦ discreteLowerConstraint A B C f ξ₀ e E y_low j u z)
      (-((E j).comp
        (-((A ubar).symm : V →L[ℝ] Y).comp (A'.flip (parametricState A B C f ξ₀ e ubar z)) -
          ((A ubar).symm : V →L[ℝ] Y).comp C))) ubar := by
  have hup := hasFDerivAt_discreteUpperConstraint_u hA hAinv_cont B C f ξ₀ e E (fun _ ↦ 0) j z
  have hneg := ((hasFDerivAt_const (y_low j) ubar).sub hup)
  convert hneg using 1
  · ext u
    simp [discreteLowerConstraint_apply, discreteUpperConstraint_apply]
  · simp

/-- **Random-parameter partial derivative `\eqref{eq:nabla_z}`** of `g_j(u, ·)` with respect
to coordinate `z_k`: `∂g_j/∂z_k(u, z) = E_j(y^{(k)}(u)) = -E_j(A(u)⁻¹ (B e_k))`. -/
theorem hasDerivAt_discreteUpperConstraint_z (A : U → (Y ≃L[ℝ] V)) (B : H →L[ℝ] V)
    (C : U →L[ℝ] V) (f : V) (ξ₀ : H) (e : Fin K → H) (E : Fin M → (Y →L[ℝ] ℝ))
    (y_up : Fin M → ℝ) (j : Fin M) (u : U) (z : EuclideanSpace ℝ (Fin K)) (k : Fin K) :
    HasDerivAt (fun t : ℝ ↦ discreteUpperConstraint A B C f ξ₀ e E y_up j u
        (z + t • EuclideanSpace.single k 1))
      (E j (sensitivityState A B e u k)) 0 := by
  have hinner : ⟪discreteSensitivityVec A B e E j u,
      (EuclideanSpace.single (𝕜 := ℝ) k 1 : EuclideanSpace ℝ (Fin K))⟫_ℝ =
      E j (sensitivityState A B e u k) := by
    rw [PiLp.inner_apply, Finset.sum_eq_single k]
    · simp [discreteSensitivityVec_apply]
    · intro l _ hlk
      simp [hlk]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have hlin : ∀ t : ℝ,
      discreteUpperConstraint A B C f ξ₀ e E y_up j u (z + t • EuclideanSpace.single k 1) =
        discreteUpperConstraint A B C f ξ₀ e E y_up j u z +
          t * E j (sensitivityState A B e u k) := by
    intro t
    rw [discreteUpperConstraint_eq_affineConstraint, discreteUpperConstraint_eq_affineConstraint,
      affineConstraint_add_smul, hinner]
  have hfun : (fun t : ℝ ↦ discreteUpperConstraint A B C f ξ₀ e E y_up j u
      (z + t • EuclideanSpace.single k 1)) =
      fun t : ℝ ↦ discreteUpperConstraint A B C f ξ₀ e E y_up j u z +
        t * E j (sensitivityState A B e u k) := funext hlin
  rw [hfun]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (E j (sensitivityState A B e u k))).const_add
    (discreteUpperConstraint A B C f ξ₀ e E y_up j u z)

/-- **Random-parameter partial derivative `\eqref{eq:nabla_z}`** of `g_{M+j}(u, ·)` with
respect to coordinate `z_k`: `∂g_{M+j}/∂z_k(u, z) = -E_j(y^{(k)}(u)) = E_j(A(u)⁻¹ (B e_k))`. -/
theorem hasDerivAt_discreteLowerConstraint_z (A : U → (Y ≃L[ℝ] V)) (B : H →L[ℝ] V)
    (C : U →L[ℝ] V) (f : V) (ξ₀ : H) (e : Fin K → H) (E : Fin M → (Y →L[ℝ] ℝ))
    (y_low : Fin M → ℝ) (j : Fin M) (u : U) (z : EuclideanSpace ℝ (Fin K)) (k : Fin K) :
    HasDerivAt (fun t : ℝ ↦ discreteLowerConstraint A B C f ξ₀ e E y_low j u
        (z + t • EuclideanSpace.single k 1))
      (-E j (sensitivityState A B e u k)) 0 := by
  have hup := hasDerivAt_discreteUpperConstraint_z A B C f ξ₀ e E (fun _ ↦ 0) j u z k
  have hneg := (hasDerivAt_const (0 : ℝ) (y_low j)).sub hup
  convert hneg using 1
  · ext t
    simp [discreteLowerConstraint_apply, discreteUpperConstraint_apply]
  · ring

/-- `Fin (M + M)`-indexed reindexing of `discreteJointConstraint` via `finSumFinEquiv`. -/
def discreteJointConstraintFin (A : U → (Y ≃L[ℝ] V)) (B : H →L[ℝ] V) (C : U →L[ℝ] V)
    (f : V) (ξ₀ : H) (e : Fin K → H) (E : Fin M → (Y →L[ℝ] ℝ)) (y_low y_up : Fin M → ℝ) :
    Fin (M + M) → U → EuclideanSpace ℝ (Fin K) → ℝ :=
  fun idx ↦ discreteJointConstraint A B C f ξ₀ e E y_low y_up (finSumFinEquiv.symm idx)

/-- Evaluation of `discreteJointConstraint` on the upper branch `Sum.inl j`. -/
@[simp, grind =]
theorem discreteJointConstraint_inl (A : U → (Y ≃L[ℝ] V)) (B : H →L[ℝ] V) (C : U →L[ℝ] V)
    (f : V) (ξ₀ : H) (e : Fin K → H) (E : Fin M → (Y →L[ℝ] ℝ)) (y_low y_up : Fin M → ℝ)
    (j : Fin M) (u : U) (z : EuclideanSpace ℝ (Fin K)) :
    discreteJointConstraint A B C f ξ₀ e E y_low y_up (Sum.inl j) u z =
      discreteUpperConstraint A B C f ξ₀ e E y_up j u z :=
  rfl

/-- Evaluation of `discreteJointConstraint` on the lower branch `Sum.inr j`. -/
@[simp, grind =]
theorem discreteJointConstraint_inr (A : U → (Y ≃L[ℝ] V)) (B : H →L[ℝ] V) (C : U →L[ℝ] V)
    (f : V) (ξ₀ : H) (e : Fin K → H) (E : Fin M → (Y →L[ℝ] ℝ)) (y_low y_up : Fin M → ℝ)
    (j : Fin M) (u : U) (z : EuclideanSpace ℝ (Fin K)) :
    discreteJointConstraint A B C f ξ₀ e E y_low y_up (Sum.inr j) u z =
      discreteLowerConstraint A B C f ξ₀ e E y_low j u z :=
  rfl

/-- Evaluation of `discreteJointConstraintFin` via `finSumFinEquiv.symm`. -/
@[simp, grind =]
theorem discreteJointConstraintFin_apply (A : U → (Y ≃L[ℝ] V)) (B : H →L[ℝ] V) (C : U →L[ℝ] V)
    (f : V) (ξ₀ : H) (e : Fin K → H) (E : Fin M → (Y →L[ℝ] ℝ)) (y_low y_up : Fin M → ℝ)
    (idx : Fin (M + M)) (u : U) (z : EuclideanSpace ℝ (Fin K)) :
    discreteJointConstraintFin A B C f ξ₀ e E y_low y_up idx u z =
      discreteJointConstraint A B C f ξ₀ e E y_low y_up (finSumFinEquiv.symm idx) u z :=
  rfl

local instance instNeZeroAddSelf [NeZero M] : NeZero (M + M) :=
  ⟨by have := NeZero.ne M; omega⟩

/-- **Section 4.3 Proposition (`chance-notes.tex`, lines 746–752)**:
Suppose at `ubar`, the strict Slater condition `\eqref{slatericonc}` holds
(`y_low j < E_j(y_0^{ubar}) < y_up j` for all `j`) and for every pair `i ≠ j` in `Fin M`, the two
sensitivity vectors `(E_i(y^{(0)}), ..., E_i(y^{(K-1)}))` and
`(E_j(y^{(0)}), ..., E_j(y^{(K-1)}))` are linearly independent (`finrank = 2`).
Then the `2M`-constraint family `discreteJointConstraintFin` satisfies the Rank-2 Constraint
Qualification (`SatisfiesR2CQ`) at `ubar`. -/
theorem prop_control_r2cq [NeZero M] (A : U → (Y ≃L[ℝ] V)) (B : H →L[ℝ] V)
    (C : U →L[ℝ] V) (f : V) (ξ₀ : H) (e : Fin K → H) (E : Fin M → (Y →L[ℝ] ℝ))
    (y_low y_up : Fin M → ℝ) {ubar : U}
    (hslat : ∀ j : Fin M,
      y_low j < E j (meanState A B C f ξ₀ ubar) ∧ E j (meanState A B C f ξ₀ ubar) < y_up j)
    (hlin : ∀ i j : Fin M, i ≠ j →
      Module.finrank ℝ (Submodule.span ℝ
        ({discreteSensitivityVec A B e E i ubar, discreteSensitivityVec A B e E j ubar} :
          Set (EuclideanSpace ℝ (Fin K)))) = 2) :
    SatisfiesR2CQ (discreteJointConstraintFin A B C f ξ₀ e E y_low y_up) ubar := by
  intro z idx₁ idx₂ hne h0 h1 h2
  let ι₁ := finSumFinEquiv.symm idx₁
  let ι₂ := finSumFinEquiv.symm idx₂
  have hne' : ι₁ ≠ ι₂ := finSumFinEquiv.symm.injective.ne hne
  have h0' : 0 = discreteJointConstraint A B C f ξ₀ e E y_low y_up ι₁ ubar z := h0.trans h1
  have h2' : discreteJointConstraint A B C f ξ₀ e E y_low y_up ι₁ ubar z =
      discreteJointConstraint A B C f ξ₀ e E y_low y_up ι₂ ubar z := h2
  have hsum_neg : ∀ j : Fin M,
      discreteUpperConstraint A B C f ξ₀ e E y_up j ubar z +
        discreteLowerConstraint A B C f ξ₀ e E y_low j ubar z < 0 := by
    intro j
    simp only [discreteUpperConstraint_apply, discreteLowerConstraint_apply]
    linarith [(hslat j).1, (hslat j).2]
  have hgrad_inl : ∀ j : Fin M,
      gradient (discreteJointConstraint A B C f ξ₀ e E y_low y_up (Sum.inl j) ubar) z =
        discreteSensitivityVec A B e E j ubar := by
    intro j
    have heq : discreteJointConstraint A B C f ξ₀ e E y_low y_up (Sum.inl j) ubar =
        affineConstraint (fun u' ↦ E j (meanState A B C f ξ₀ u') - y_up j)
          (discreteSensitivityVec A B e E j) ubar := by
      ext z'
      exact discreteUpperConstraint_eq_affineConstraint A B C f ξ₀ e E y_up j ubar z'
    rw [heq, gradient_affineConstraint]
  have hgrad_inr : ∀ j : Fin M,
      gradient (discreteJointConstraint A B C f ξ₀ e E y_low y_up (Sum.inr j) ubar) z =
        -discreteSensitivityVec A B e E j ubar := by
    intro j
    have heq : discreteJointConstraint A B C f ξ₀ e E y_low y_up (Sum.inr j) ubar =
        affineConstraint (fun u' ↦ y_low j - E j (meanState A B C f ξ₀ u'))
          (fun u' ↦ -discreteSensitivityVec A B e E j u') ubar := by
      ext z'
      exact discreteLowerConstraint_eq_affineConstraint A B C f ξ₀ e E y_low j ubar z'
    rw [heq, gradient_affineConstraint]
  have hspan_neg_right : ∀ v w : EuclideanSpace ℝ (Fin K),
      Submodule.span ℝ ({v, -w} : Set (EuclideanSpace ℝ (Fin K))) =
        Submodule.span ℝ ({v, w} : Set (EuclideanSpace ℝ (Fin K))) := by
    intro v w
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · intro x hx
      rcases hx with hx | hx
      · rw [hx]; exact Submodule.subset_span (by simp)
      · rw [hx]; exact Submodule.neg_mem _ (Submodule.subset_span (by simp))
    · intro x hx
      rcases hx with hx | hx
      · rw [hx]; exact Submodule.subset_span (by simp)
      · rw [hx]
        simpa using Submodule.neg_mem _
          (Submodule.subset_span (by simp : (-w) ∈ ({v, -w} : Set _)))
  have hspan_neg_left : ∀ v w : EuclideanSpace ℝ (Fin K),
      Submodule.span ℝ ({-v, w} : Set (EuclideanSpace ℝ (Fin K))) =
        Submodule.span ℝ ({v, w} : Set (EuclideanSpace ℝ (Fin K))) := by
    intro v w
    rw [Set.pair_comm (-v) w, Set.pair_comm v w]
    exact hspan_neg_right w v
  change Module.finrank ℝ (Submodule.span ℝ
    ({gradient (discreteJointConstraint A B C f ξ₀ e E y_low y_up ι₁ ubar) z,
      gradient (discreteJointConstraint A B C f ξ₀ e E y_low y_up ι₂ ubar) z} :
      Set (EuclideanSpace ℝ (Fin K)))) = 2
  rcases hι₁ : ι₁ with i' | i' <;> rcases hι₂ : ι₂ with j' | j'
  · have hij : i' ≠ j' := fun h ↦ hne' (hι₁.trans ((congrArg Sum.inl h).trans hι₂.symm))
    rw [hgrad_inl, hgrad_inl]
    exact hlin i' j' hij
  · by_cases hij : i' = j'
    · subst hij
      rw [hι₁] at h0'
      rw [hι₁, hι₂] at h2'
      simp only [discreteJointConstraint, Sum.elim_inl, Sum.elim_inr] at h0' h2'
      linarith [hsum_neg i']
    · rw [hgrad_inl, hgrad_inr, hspan_neg_right]
      exact hlin i' j' hij
  · by_cases hij : i' = j'
    · subst hij
      rw [hι₁] at h0'
      rw [hι₁, hι₂] at h2'
      simp only [discreteJointConstraint, Sum.elim_inl, Sum.elim_inr] at h0' h2'
      linarith [hsum_neg i']
    · rw [hgrad_inr, hgrad_inl, hspan_neg_left]
      exact hlin i' j' hij
  · have hij : i' ≠ j' := fun h ↦ hne' (hι₁.trans ((congrArg Sum.inr h).trans hι₂.symm))
    rw [hgrad_inr, hgrad_inr, hspan_neg_left, hspan_neg_right]
    exact hlin i' j' hij

/-- **Probability-one differentiability of `srdApprox` for the control problem
(`chance-notes.tex`, Proposition at lines 746–752)**:
under strict Slater feasibility `\eqref{slatericonc}`, invertibility of `L`, `C^1` smoothness of
`u ↦ A(u)⁻¹`, and pairwise linear independence of the sensitivity vectors
`(E_i(y^{(1)}), ..., E_i(y^{(K)}))` (`i = 1, ..., M`), for `N` i.i.d. uniform sphere samples
`v : Fin N → 𝕊^{K-1}`, the SRD probability approximation `srdApprox` of
`jointMaxConstraint (discreteJointConstraintFin ...)` is Fréchet differentiable at `ubar` with
probability `1`. -/
theorem prop_control_srd_ae_hasFDerivAt [NeZero K] [NeZero M]
    (A : U → (Y ≃L[ℝ] V)) (B : H →L[ℝ] V) (C : U →L[ℝ] V)
    (f : V) (ξ₀ : H) (e : Fin K → H) (E : Fin M → (Y →L[ℝ] ℝ))
    (y_low y_up : Fin M → ℝ) (m : EuclideanSpace ℝ (Fin K))
    (L : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K)) {ubar : U}
    (hm_zero : m = 0)
    (hL : IsUnit L)
    (hAinv_cd : ContDiffAt ℝ 1 (fun u ↦ ((A u).symm : V →L[ℝ] Y)) ubar)
    (hslat : ∀ j : Fin M,
      y_low j < E j (meanState A B C f ξ₀ ubar) ∧ E j (meanState A B C f ξ₀ ubar) < y_up j)
    (hlin : ∀ i j : Fin M, i ≠ j →
      Module.finrank ℝ (Submodule.span ℝ
        ({discreteSensitivityVec A B e E i ubar, discreteSensitivityVec A B e E j ubar} :
          Set (EuclideanSpace ℝ (Fin K)))) = 2) :
    ∀ᵐ v : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin K)) 1
        ∂Measure.pi (fun _ : Fin N ↦
          TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin K))),
      DifferentiableAt ℝ
        (srdApprox K
          (jointMaxConstraint (discreteJointConstraintFin A B C f ξ₀ e E y_low y_up)) m L
          (fun i ↦ (v i : EuclideanSpace ℝ (Fin K)))) ubar := by
  subst hm_zero
  let a : Fin (M + M) → U → ℝ := fun idx ↦
    Sum.elim
      (fun j u' ↦ E j (meanState A B C f ξ₀ u') - y_up j)
      (fun j u' ↦ y_low j - E j (meanState A B C f ξ₀ u'))
      (finSumFinEquiv.symm idx)
  let b : Fin (M + M) → U → EuclideanSpace ℝ (Fin K) := fun idx ↦
    Sum.elim
      (fun j u' ↦ discreteSensitivityVec A B e E j u')
      (fun j u' ↦ -discreteSensitivityVec A B e E j u')
      (finSumFinEquiv.symm idx)
  have hjoint_eq : discreteJointConstraintFin A B C f ξ₀ e E y_low y_up =
      fun idx ↦ affineConstraint (a idx) (b idx) := by
    ext idx u z
    dsimp only [discreteJointConstraintFin, a, b]
    rcases finSumFinEquiv.symm idx with j | j
    · exact discreteUpperConstraint_eq_affineConstraint A B C f ξ₀ e E y_up j u z
    · exact discreteLowerConstraint_eq_affineConstraint A B C f ξ₀ e E y_low j u z
  have hm_aff : ∀ idx : Fin (M + M), affineConstraint (a idx) (b idx) ubar 0 < 0 := by
    intro idx
    have h := (discreteSlater_iff A B C f ξ₀ e E y_low y_up ubar).mpr hslat
      (finSumFinEquiv.symm idx)
    change discreteJointConstraintFin A B C f ξ₀ e E y_low y_up idx ubar 0 < 0 at h
    rwa [hjoint_eq] at h
  have hr2cq : SatisfiesR2CQ (fun idx ↦ affineConstraint (a idx) (b idx)) ubar := by
    rw [← hjoint_eq]
    exact prop_control_r2cq A B C f ξ₀ e E y_low y_up hslat hlin
  have ha_cd : ∀ idx : Fin (M + M), ContDiffAt ℝ 1 (a idx) ubar := by
    have hmean_cd : ContDiffAt ℝ 1 (meanState A B C f ξ₀) ubar := by
      have hrhs_cd : ContDiffAt ℝ 1 (fun u : U ↦ f - C u - B ξ₀) ubar :=
        ((contDiff_const.sub C.contDiff).sub contDiff_const).contDiffAt
      exact hAinv_cd.clm_apply hrhs_cd
    intro idx
    dsimp only [a]
    rcases finSumFinEquiv.symm idx with j | j
    · exact ((E j).contDiff.contDiffAt.comp ubar hmean_cd).sub contDiffAt_const
    · exact contDiffAt_const.sub ((E j).contDiff.contDiffAt.comp ubar hmean_cd)
  have hb_cd : ∀ idx : Fin (M + M), ContDiffAt ℝ 1 (b idx) ubar := by
    have hsens_cd : ∀ j : Fin M,
        ContDiffAt ℝ 1 (discreteSensitivityVec A B e E j) ubar := by
      intro j
      have hcoord : ∀ k : Fin K,
          ContDiffAt ℝ 1 (fun u : U ↦ E j (sensitivityState A B e u k)) ubar := by
        intro k
        have hs_cd : ContDiffAt ℝ 1 (fun u : U ↦ sensitivityState A B e u k) ubar :=
          (hAinv_cd.clm_apply contDiffAt_const).neg
        exact (E j).contDiff.contDiffAt.comp ubar hs_cd
      exact
        (WithLp.linearEquiv 2 ℝ (Fin K → ℝ)).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp
          ubar (contDiffAt_pi.mpr hcoord)
    intro idx
    dsimp only [b]
    rcases finSumFinEquiv.symm idx with j | j
    · exact hsens_cd j
    · exact (hsens_cd j).neg
  exact (ae_pi_uniformSphereMeasure_hasFDerivAt_srdApprox (N := N) ha_cd hb_cd hm_aff hL hr2cq).mono
    fun v hv ↦ by
      rw [hjoint_eq]
      exact (hv (fun i ↦
        Classical.choose (Finset.exists_mem_eq_inf' Finset.univ_nonempty
          (fun idx ↦ radialRadius (affineConstraint (a idx) (b idx))
            0 L ubar (v i : EuclideanSpace ℝ (Fin K))))) fun i ↦ by
        rw [radialRadius_jointMax_affine hm_aff]
        exact (Classical.choose_spec (Finset.exists_mem_eq_inf' Finset.univ_nonempty
          (fun idx ↦ radialRadius (affineConstraint (a idx) (b idx))
            0 L ubar (v i : EuclideanSpace ℝ (Fin K))))).2).differentiableAt

end ConcreteGradientsAndR2CQ

end Papers.arxiv_2412_05125

end
