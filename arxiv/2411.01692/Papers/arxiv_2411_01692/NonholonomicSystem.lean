/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Anahory Simoes, Anthony Bloch,
   Leonardo Colombo, Efstratios Stratoglou, "Geometric stabilization of virtual linear
   nonholonomic constraints", arXiv:2411.01692, https://arxiv.org/abs/2411.01692. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import TauCeti.Geometry.Manifold.DifferentialForm.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic

/-!
# Nonholonomic Mechanical Systems on Riemannian Manifolds

Formalizes Section 2 of Simoes, Bloch, Colombo, and Stratoglou, *Geometric stabilization of
virtual linear nonholonomic constraints* (`arXiv:2411.01692`, Section 2):

* Mechanical Lagrangian `L(v_q) = (1 / 2) ‖v_q‖² - V(q)` on `TangentBundle I Q`,
* Riemannian gradient `grad_G V` via the fibrewise Riesz dual of `dV`,
* Unconstrained mechanical trajectory equations `∇^{G}_{q̇} q̇ + grad_G V(q) = 0`,
* Complementary orthogonal projectors `P : TQ → D` and `Q_proj : TQ → Dᗮ` for a distribution `D`,
* The nonholonomic affine connection `∇^{nh}_X Y = ∇^{G}_X Y + (∇^{G}_X Q_proj)(Y)` constructed
  as a `CovariantDerivative` on `TangentSpace I`,
* Nonholonomic mechanical trajectory equations `∇^{nh}_{q̇} q̇ + P(grad_G V(q)) = 0` for curves
  tangent to `D`.

## Main declarations

* `Papers.arxiv_2411_01692.mechanicalLagrangian`: mechanical kinetic-minus-potential Lagrangian.
* `Papers.arxiv_2411_01692.riemannianGrad`: Riemannian gradient of a scalar potential `V`.
* `Papers.arxiv_2411_01692.NonholonomicMechanicalSystem`: triple `(G, V, D)` on `Q`.
* `Papers.arxiv_2411_01692.IsMechanicalTrajectoryOn`: unconstrained mechanical trajectory
  predicate.
* `Papers.arxiv_2411_01692.distOrthProj` and `Papers.arxiv_2411_01692.distComplProj`:
  fibrewise orthogonal projectors onto `D q` and `(D q)ᗮ`.
* `Papers.arxiv_2411_01692.nonholonomicConnection`: the nonholonomic connection `∇^{nh}`.
* `Papers.arxiv_2411_01692.IsNonholonomicTrajectoryOn`: nonholonomic mechanical trajectory
  predicate.

## Source correspondence

* `main.tex`, Section 2, Eqs. `(1)`–`(5)` and
  Definition 1.

## Formalization Notes

None.
-/

public section

open Bundle CovariantDerivative Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2411_01692

section Lagrangian

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q]
  [RiemannianBundle (fun q : Q ↦ TangentSpace I q)]

variable (I) in
/-- Mechanical Lagrangian `L(v_q) = (1 / 2) * ‖v_q‖ ^ 2 - V(q)` associated with the Riemannian
metric on `Q` and potential function `V : Q → ℝ`. -/
def mechanicalLagrangian (V : Q → ℝ) (v : TangentBundle I Q) : ℝ :=
  (1 / 2 : ℝ) * ‖v.2‖ ^ 2 - V v.proj

/-- Unfolding lemma for `mechanicalLagrangian`. -/
theorem mechanicalLagrangian_def (V : Q → ℝ) (v : TangentBundle I Q) :
    mechanicalLagrangian I V v = (1 / 2 : ℝ) * ‖v.2‖ ^ 2 - V v.proj := by
  unfold mechanicalLagrangian
  rfl

/-- Evaluation of `mechanicalLagrangian` on `TotalSpace.mk' E q v`. -/
@[simp]
theorem mechanicalLagrangian_mk (V : Q → ℝ) (q : Q) (v : TangentSpace I q) :
    mechanicalLagrangian I V (TotalSpace.mk' E q v) = (1 / 2 : ℝ) * ‖v‖ ^ 2 - V q := by
  unfold mechanicalLagrangian
  rfl

end Lagrangian

section Gradient

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I 1 Q]
  [RiemannianBundle (fun q : Q ↦ TangentSpace I q)]

variable (I) in
/-- Riemannian gradient `grad_G V(q) ∈ T_q Q` of a function `V : Q → ℝ`, characterized by
`⟪grad_G V(q), X⟫ = dV_q(X)`. -/
def riemannianGrad (V : Q → ℝ) (q : Q) : TangentSpace I q :=
  Riemannian.Tensor.rieszDual (I := I) q
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (V q)).toContinuousLinearMap.comp
      (mfderiv I 𝓘(ℝ) V q))

/-- Unfolding lemma for `riemannianGrad`. -/
theorem riemannianGrad_def (V : Q → ℝ) (q : Q) :
    riemannianGrad I V q =
      Riemannian.Tensor.rieszDual (I := I) q
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (V q)).toContinuousLinearMap.comp
          (mfderiv I 𝓘(ℝ) V q)) := by
  unfold riemannianGrad
  rfl

/-- The inner product of `riemannianGrad I V q` with `v` equals the differential `dV_q(v)`. -/
@[simp]
theorem inner_riemannianGrad_eq_mfderiv (V : Q → ℝ) (q : Q) (v : TangentSpace I q) :
    inner ℝ (riemannianGrad I V q) v = mfderiv I 𝓘(ℝ) V q v := by
  rw [riemannianGrad_def, Riemannian.Tensor.inner_rieszDual]
  rfl

/-- Characterization of `riemannianGrad I V q` by inner products against all tangent vectors. -/
theorem eq_riemannianGrad_iff (V : Q → ℝ) (q : Q) (w : TangentSpace I q) :
    w = riemannianGrad I V q ↔ ∀ v : TangentSpace I q, inner ℝ w v = mfderiv I 𝓘(ℝ) V q v := by
  rw [riemannianGrad_def, Riemannian.Tensor.eq_rieszDual_iff_inner_eq]
  rfl

/-- A constant potential has zero Riemannian gradient. -/
@[simp]
theorem riemannianGrad_const (c : ℝ) (q : Q) :
    riemannianGrad I (fun _ : Q ↦ c) q = 0 := by
  symm
  rw [eq_riemannianGrad_iff (I := I)]
  intro v
  simp only [inner_zero_left, mfderiv_const, zero_apply]
  rfl

/-- The zero potential has zero Riemannian gradient. -/
@[simp]
theorem riemannianGrad_zero (q : Q) :
    riemannianGrad I (0 : Q → ℝ) q = 0 :=
  riemannianGrad_const 0 q

end Gradient

section Projectors

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I 1 Q]
  [RiemannianBundle (fun q : Q ↦ TangentSpace I q)]

variable (I) in
/-- Orthogonal projector `P_q : T_q Q →L[ℝ] T_q Q` onto the constraint distribution fiber `D q`. -/
def distOrthProj (D : ∀ q : Q, Submodule ℝ (TangentSpace I q)) (q : Q) :
    TangentSpace I q →L[ℝ] TangentSpace I q :=
  let _ : FiniteDimensional ℝ (TangentSpace I q) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) q
  let _ : CompleteSpace (TangentSpace I q) := FiniteDimensional.completeSpace ℝ (TangentSpace I q)
  (D q).starProjection

variable (I) in
/-- Complementary orthogonal projector `Q_q : T_q Q →L[ℝ] T_q Q` onto `(D q)ᗮ`. -/
def distComplProj (D : ∀ q : Q, Submodule ℝ (TangentSpace I q)) (q : Q) :
    TangentSpace I q →L[ℝ] TangentSpace I q :=
  let _ : FiniteDimensional ℝ (TangentSpace I q) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) q
  let _ : CompleteSpace (TangentSpace I q) := FiniteDimensional.completeSpace ℝ (TangentSpace I q)
  (D q)ᗮ.starProjection

/-- Every vector in `D q` is fixed by `distOrthProj I D q`. -/
@[simp]
theorem distOrthProj_eq_self_of_mem {D : ∀ q : Q, Submodule ℝ (TangentSpace I q)} {q : Q}
    {v : TangentSpace I q} (hv : v ∈ D q) :
    distOrthProj I D q v = v := by
  let _ : FiniteDimensional ℝ (TangentSpace I q) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) q
  let _ : CompleteSpace (TangentSpace I q) := FiniteDimensional.completeSpace ℝ (TangentSpace I q)
  unfold distOrthProj
  exact Submodule.starProjection_eq_self_iff.mpr hv

/-- The image of `distOrthProj I D q` lies in `D q`. -/
@[simp]
theorem distOrthProj_mem (D : ∀ q : Q, Submodule ℝ (TangentSpace I q)) (q : Q)
    (v : TangentSpace I q) :
    distOrthProj I D q v ∈ D q := by
  let _ : FiniteDimensional ℝ (TangentSpace I q) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) q
  let _ : CompleteSpace (TangentSpace I q) := FiniteDimensional.completeSpace ℝ (TangentSpace I q)
  unfold distOrthProj
  exact Submodule.starProjection_apply_mem (D q) v

/-- The image of `distComplProj I D q` lies in `(D q)ᗮ`. -/
@[simp]
theorem distComplProj_mem (D : ∀ q : Q, Submodule ℝ (TangentSpace I q)) (q : Q)
    (v : TangentSpace I q) :
    distComplProj I D q v ∈ (D q)ᗮ := by
  let _ : FiniteDimensional ℝ (TangentSpace I q) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) q
  let _ : CompleteSpace (TangentSpace I q) := FiniteDimensional.completeSpace ℝ (TangentSpace I q)
  unfold distComplProj
  exact Submodule.starProjection_apply_mem (D q)ᗮ v

/-- Complementary projection identity `Q_q(v) = v - P_q(v)`. -/
theorem distComplProj_apply_eq_sub (D : ∀ q : Q, Submodule ℝ (TangentSpace I q)) (q : Q)
    (v : TangentSpace I q) :
    distComplProj I D q v = v - distOrthProj I D q v := by
  let _ : FiniteDimensional ℝ (TangentSpace I q) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) q
  let _ : CompleteSpace (TangentSpace I q) := FiniteDimensional.completeSpace ℝ (TangentSpace I q)
  unfold distComplProj distOrthProj
  exact Submodule.starProjection_orthogonal_val v

/-- Every vector in `D q` is annihilated by `distComplProj I D q`. -/
@[simp]
theorem distComplProj_eq_zero_of_mem {D : ∀ q : Q, Submodule ℝ (TangentSpace I q)} {q : Q}
    {v : TangentSpace I q} (hv : v ∈ D q) :
    distComplProj I D q v = 0 := by
  rw [distComplProj_apply_eq_sub, distOrthProj_eq_self_of_mem hv, sub_self]

/-- Orthogonal decomposition `P_q(v) + Q_q(v) = v` with respect to `D q ⊕ (D q)ᗮ = T_q Q`. -/
@[simp]
theorem distOrthProj_add_distComplProj (D : ∀ q : Q, Submodule ℝ (TangentSpace I q)) (q : Q)
    (v : TangentSpace I q) :
    distOrthProj I D q v + distComplProj I D q v = v := by
  rw [distComplProj_apply_eq_sub, add_sub_cancel]

/-- Orthogonality `⟪P_q(v), Q_q(w)⟫ = 0`. -/
@[simp]
theorem inner_distOrthProj_distComplProj_eq_zero (D : ∀ q : Q, Submodule ℝ (TangentSpace I q))
    (q : Q) (v w : TangentSpace I q) :
    inner ℝ (distOrthProj I D q v) (distComplProj I D q w) = 0 :=
  (distComplProj_mem D q w) (distOrthProj I D q v) (distOrthProj_mem D q v)

end Projectors

section DynamicsAndNonholonomicConnection

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I 2 Q]
  [RiemannianBundle (fun q : Q ↦ TangentSpace I q)]
  [IsContMDiffRiemannianBundle I 1 E (fun q : Q ↦ TangentSpace I q)]

variable (I) in
/-- Unconstrained mechanical trajectory condition on `s ⊆ ℝ`: `γ` is `C²` on `s` and satisfies
`∇^{G}_{q̇(t)} q̇(t) + grad_G V(γ(t)) = 0` for all `t ∈ s`. -/
structure IsMechanicalTrajectoryOn (V : Q → ℝ) (γ : ℝ → Q) (s : Set ℝ) : Prop where
  /-- Unique differentiability of the parameter domain `s`. -/
  uniqueDiffOn : UniqueDiffOn ℝ s
  /-- Second-order regularity of the curve `γ` on `s`. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s
  /-- Mechanical Euler–Lagrange acceleration equation along `s`. -/
  accel_add_grad_eq_zero :
    ∀ t ∈ s, accelerationWithin (leviCivitaConnection I Q) γ s t + riemannianGrad I V (γ t) = 0

/-- For zero potential `V = 0`, unconstrained mechanical trajectories are precisely geodesics of
the Levi-Civita connection. -/
theorem isMechanicalTrajectoryOn_zero_iff_isGeodesicCurveOn {γ : ℝ → Q} {s : Set ℝ} :
    IsMechanicalTrajectoryOn I (0 : Q → ℝ) γ s ↔ TauCeti.Manifold.IsGeodesicCurveOn I γ s := by
  refine ⟨fun h ↦ ⟨h.uniqueDiffOn, h.contMDiffOn, fun t ht ↦ ?_⟩,
    fun h ↦ ⟨h.uniqueDiffOn, h.contMDiffOn, fun t ht ↦ ?_⟩⟩
  · have h0 := h.accel_add_grad_eq_zero t ht
    simpa only [riemannianGrad_zero, add_zero] using h0
  · rw [h.accelerationWithin_eq_zero t ht, riemannianGrad_zero, add_zero]

variable (I Q) in
/-- Nonholonomic mechanical system `(G, V, D)` on a Riemannian manifold `Q` (Definition 1). -/
structure NonholonomicMechanicalSystem where
  /-- Smooth potential energy `V : Q → ℝ`. -/
  potential : Q → ℝ
  /-- Smoothness of the potential energy. -/
  contMDiff_potential : ContMDiff I 𝓘(ℝ) ∞ potential
  /-- Nonholonomic constraint distribution `D ⊆ TQ`. -/
  distribution : ∀ q : Q, Submodule ℝ (TangentSpace I q)

variable (I Q) in
/-- The **nonholonomic connection** `∇^{nh}` associated with the Levi-Civita connection `∇^{G}`
and distribution `D`, given pointwise by
`∇^{nh}_X Y = ∇^{G}_X Y + (∇^{G}_X Q_proj)(Y) = P(∇^{G}_X Y) + ∇^{G}_X (Q_proj Y)`.
Requires regularity of the complementary projector `Q_proj` along differentiable sections. -/
def nonholonomicConnection (D : ∀ q : Q, Submodule ℝ (TangentSpace I q))
    (hQ : ∀ {Y : ∀ q : Q, TangentSpace I q} {q : Q},
      MDiffAt (T% Y) q → MDiffAt (T% (fun y ↦ distComplProj I D y (Y y))) q) :
    _root_.CovariantDerivative I E (fun q : Q ↦ TangentSpace I q) where
  toFun Y q :=
    (distOrthProj I D q).comp (leviCivitaConnection I Q Y q) +
      leviCivitaConnection I Q (fun y ↦ distComplProj I D y (Y y)) q
  isCovariantDerivativeOnUniv :=
    { add := fun {Y Z q} hY hZ _ ↦ by
        have hfun : (fun y ↦ distComplProj I D y ((Y + Z) y)) =
            (fun y ↦ distComplProj I D y (Y y)) + (fun y ↦ distComplProj I D y (Z y)) := by
          funext y; simp
        ext v
        simp only [add_apply, ContinuousLinearMap.comp_apply, map_add, hfun,
          (leviCivitaConnection I Q).isCovariantDerivativeOnUniv.add hY hZ,
          (leviCivitaConnection I Q).isCovariantDerivativeOnUniv.add (hQ hY) (hQ hZ)]
        abel
      leibniz := fun {Y f q} hY hf _ ↦ by
        have hfun : (fun y ↦ distComplProj I D y ((f • Y) y)) =
            f • (fun y ↦ distComplProj I D y (Y y)) := by
          funext y; simp
        ext v
        simp only [add_apply, ContinuousLinearMap.comp_apply, map_add,
          map_smul, smul_apply, ContinuousLinearMap.smulRight_apply, hfun,
          (leviCivitaConnection I Q).isCovariantDerivativeOnUniv.leibniz hY hf,
          (leviCivitaConnection I Q).isCovariantDerivativeOnUniv.leibniz (hQ hY) hf]
        calc
          f q • distOrthProj I D q (leviCivitaConnection I Q Y q v) +
              (d% f q) v • distOrthProj I D q (Y q) +
              (f q • leviCivitaConnection I Q (fun y ↦ distComplProj I D y (Y y)) q v +
                (d% f q) v • distComplProj I D q (Y q))
            = f q • (distOrthProj I D q (leviCivitaConnection I Q Y q v) +
                leviCivitaConnection I Q (fun y ↦ distComplProj I D y (Y y)) q v) +
              (d% f q) v • (distOrthProj I D q (Y q) + distComplProj I D q (Y q)) := by
              simp only [smul_add]
              abel
          _ = f q • (distOrthProj I D q (leviCivitaConnection I Q Y q v) +
                leviCivitaConnection I Q (fun y ↦ distComplProj I D y (Y y)) q v) +
              (d% f q) v • Y q := by
              rw [distOrthProj_add_distComplProj] }

/-- Pointwise formula for the nonholonomic connection:
`∇^{nh}_v Y = P_q(∇^{G}_v Y) + ∇^{G}_v (Q_proj Y)`. -/
theorem nonholonomicConnection_apply (D : ∀ q : Q, Submodule ℝ (TangentSpace I q))
    (hQ : ∀ {Y : ∀ q : Q, TangentSpace I q} {q : Q},
      MDiffAt (T% Y) q → MDiffAt (T% (fun y ↦ distComplProj I D y (Y y))) q)
    (Y : ∀ q : Q, TangentSpace I q) (q : Q) (v : TangentSpace I q) :
    nonholonomicConnection I Q D hQ Y q v =
      distOrthProj I D q (leviCivitaConnection I Q Y q v) +
        leviCivitaConnection I Q (fun y ↦ distComplProj I D y (Y y)) q v := by
  unfold nonholonomicConnection
  rfl

/-- Expansion matching `∇^{nh}_v Y = ∇^{G}_v Y + (∇^{G}_v (Q_proj Y) - Q_q(∇^{G}_v Y))`. -/
theorem nonholonomicConnection_apply_eq_leviCivita_add_derivProj
    (D : ∀ q : Q, Submodule ℝ (TangentSpace I q))
    (hQ : ∀ {Y : ∀ q : Q, TangentSpace I q} {q : Q},
      MDiffAt (T% Y) q → MDiffAt (T% (fun y ↦ distComplProj I D y (Y y))) q)
    (Y : ∀ q : Q, TangentSpace I q) (q : Q) (v : TangentSpace I q) :
    nonholonomicConnection I Q D hQ Y q v =
      leviCivitaConnection I Q Y q v +
        (leviCivitaConnection I Q (fun y ↦ distComplProj I D y (Y y)) q v -
          distComplProj I D q (leviCivitaConnection I Q Y q v)) := by
  rw [nonholonomicConnection_apply]
  have hsum := distOrthProj_add_distComplProj D q (leviCivitaConnection I Q Y q v)
  calc
    distOrthProj I D q (leviCivitaConnection I Q Y q v) +
        leviCivitaConnection I Q (fun y ↦ distComplProj I D y (Y y)) q v
      = (distOrthProj I D q (leviCivitaConnection I Q Y q v) +
          distComplProj I D q (leviCivitaConnection I Q Y q v)) +
        leviCivitaConnection I Q (fun y ↦ distComplProj I D y (Y y)) q v -
        distComplProj I D q (leviCivitaConnection I Q Y q v) := by abel
    _ = leviCivitaConnection I Q Y q v +
          (leviCivitaConnection I Q (fun y ↦ distComplProj I D y (Y y)) q v -
            distComplProj I D q (leviCivitaConnection I Q Y q v)) := by
        rw [hsum]
        abel

/-- When `Y` is a section of `D`, `∇^{nh}_v Y = P_q(∇^{G}_v Y)`. -/
theorem nonholonomicConnection_apply_of_mem {D : ∀ q : Q, Submodule ℝ (TangentSpace I q)}
    (hQ : ∀ {Y : ∀ q : Q, TangentSpace I q} {q : Q},
      MDiffAt (T% Y) q → MDiffAt (T% (fun y ↦ distComplProj I D y (Y y))) q)
    {Y : ∀ q : Q, TangentSpace I q} (hY : ∀ q : Q, Y q ∈ D q) (q : Q) (v : TangentSpace I q) :
    nonholonomicConnection I Q D hQ Y q v =
      distOrthProj I D q (leviCivitaConnection I Q Y q v) := by
  have hQ0 : (fun y ↦ distComplProj I D y (Y y)) = 0 := by
    funext y; exact distComplProj_eq_zero_of_mem (hY y)
  rw [nonholonomicConnection_apply, hQ0, CovariantDerivative.zero]
  simp

variable (I) in
/-- Nonholonomic mechanical trajectory condition on `s ⊆ ℝ` for `(G, V, D)`: `γ` is `C²` on `s`,
tangent to `D` along `s`, and satisfies `∇^{nh}_{q̇(t)} q̇(t) + P(grad_G V(γ(t))) = 0` for all
`t ∈ s`. -/
structure IsNonholonomicTrajectoryOn (V : Q → ℝ)
    (D : ∀ q : Q, Submodule ℝ (TangentSpace I q))
    (hQ : ∀ {Y : ∀ q : Q, TangentSpace I q} {q : Q},
      MDiffAt (T% Y) q → MDiffAt (T% (fun y ↦ distComplProj I D y (Y y))) q)
    (γ : ℝ → Q) (s : Set ℝ) : Prop where
  /-- Unique differentiability of the parameter domain `s`. -/
  uniqueDiffOn : UniqueDiffOn ℝ s
  /-- Second-order regularity of the curve `γ` on `s`. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s
  /-- Velocity constraint `q̇(t) ∈ D_{γ(t)}` along `s`. -/
  velocity_mem : ∀ t ∈ s, TauCeti.Manifold.curveVelocityWithin I γ s t ∈ D (γ t)
  /-- Nonholonomic dynamical equation `∇^{nh}_{q̇} q̇ + P(grad_G V) = 0` along `s`. -/
  nonholonomic_accel_eq_zero :
    ∀ t ∈ s,
      accelerationWithin (nonholonomicConnection I Q D hQ) γ s t +
        distOrthProj I D (γ t) (riemannianGrad I V (γ t)) = 0

end DynamicsAndNonholonomicConnection

end Papers.arxiv_2411_01692
