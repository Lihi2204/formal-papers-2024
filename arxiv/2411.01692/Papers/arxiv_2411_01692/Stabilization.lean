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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2411_01692.VirtualConstraints
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Stabilization of Virtual Linear Nonholonomic Constraints

Formalizes Section 4 and Theorem 1 of Simoes, Bloch, Colombo, and Stratoglou, *Geometric
stabilization of virtual linear nonholonomic constraints* (`arXiv:2411.01692`, Section 3–4):

* Vertical derivative identity `(η)^V_z(μ̂^b) = μ^b_{z.proj}(η)` and the control-constraint
  pairing matrix `C^{ab}(q) = μ^b_q(Y^a(q))`,
* Lemma 1: invertibility and `C^∞` smoothness of `(C^{ab})⁻¹`
  under transversality `D ∩ span{Y^a} = {0}` and linear independence of `{Y^a}`,
* Stabilizing feedback control law `u^*_a(z) = C_{ab}(z.proj) (-μ̂^b(z) - G(μ̂^b)(z))`,
* Theorem 1: existence and uniqueness of the feedback control law
  on `D` making `D` controlled invariant,
* Theorem 2: closed-loop identity `Γ(μ̂^b) = -μ̂^b`, coincidence of
  `u^*|_D` with the unique invariant control of Theorem 1, and exponential convergence
  `μ̂^b(z(t)) = μ̂^b(z(t₀)) e^{-(t - t₀)}` along integral curves (and `e^{-t}` along lifted base
  trajectories),
* Remarks 2 and 3: rank-1 (`m = 1`) specialization and local coordinate formula for
  1-dimensional virtual holonomic curve constraints `γ(q_n) = (φ_1(q_n), ..., φ_n(q_n), q_n)`.

## Main declarations

* `Papers.arxiv_2411_01692.mvfderiv_verticalLift_fiberLinearForm`: vertical directional
  derivative of `fiberLinearForm μ b`.
* `Papers.arxiv_2411_01692.constraintControlMatrix`: the `m × m` pairing matrix
  `C^{ab}(q) = μ^b_q(Y^a(q))`.
* `Papers.arxiv_2411_01692.invertibility_of_transversal_pairing`: Lemma 1 establishing the
  vertical-lift formula, invertibility, and smoothness of `(constraintControlMatrix μ Y)⁻¹`.
* `Papers.arxiv_2411_01692.stabilizingControlLaw`: stabilizing feedback control law `u^*`.
* `Papers.arxiv_2411_01692.existence_uniqueness_virtual_constraint_control`: Theorem 1 on
  uniqueness on `D` and controlled invariance of `distributionSubbundle D`.
* `Papers.arxiv_2411_01692.stabilizing_control_law_main` and
  `Papers.arxiv_2411_01692.stabilizing_control_law_trajectory_decay`: Theorem 2 on closed-loop
  decay `Γ(μ̂^b) = -μ̂^b`, restriction to `D`, and exponential convergence `e^{-(t - t₀)}`.
* `Papers.arxiv_2411_01692.stabilizingControlLaw_rankOne` and
  `Papers.arxiv_2411_01692.holonomicCurveConstraint_controlLaw`: Remarks 2 and 3.

## Source correspondence

* `main.tex`, Section 3 Theorem 1
  and Section 4 Lemma 1, Theorem 2,
  and Remarks 2–3 (`L407`–`L431`).

## Formalization Notes

None.
-/

public section

open Bundle FiberBundle Filter Matrix Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2411_01692

section ControlMatrix

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I 1 Q]

/-- Differentiating the fiberwise linear function `μ̂^b` along the vertical lift `(η)^V_z`
evaluates `μ^b_{z.proj}(η)` (Section 4, Lemma 1). -/
theorem mvfderiv_verticalLift_fiberLinearForm {m : ℕ}
    (μ : Fin m → RoughForm I Q ℝ 1) (b : Fin m)
    (z : TangentBundle I Q)
    (hf : MDifferentiableAt I.tangent 𝓘(ℝ) (fiberLinearForm μ b) z)
    (η : TangentSpace I z.proj) :
    mvfderiv I.tangent (fiberLinearForm μ b) z (PaperLib.Metriplectic.verticalLift I z η) =
      (μ b).eval z.proj η := by
  rw [PaperLib.Metriplectic.mvfderiv_verticalLift_eq_fiberDeriv hf η,
    PaperLib.Metriplectic.fiberDeriv_apply_eq_deriv
      (PaperLib.Metriplectic.differentiableAt_fiber_of_mdifferentiableAt hf) η]
  have hline : (fun s : ℝ ↦ fiberLinearForm μ b ⟨z.proj, z.2 + s • η⟩) =
      fun s : ℝ ↦ (μ b).eval z.proj z.2 + s * (μ b).eval z.proj η := by
    funext s
    change fiberLinearForm μ b (TotalSpace.mk' E z.proj (z.2 + s • η)) = _
    rw [fiberLinearForm_mk, map_add, map_smul, smul_eq_mul]
  rw [hline]
  have hd : HasDerivAt (fun s : ℝ ↦ (μ b).eval z.proj z.2 + s * (μ b).eval z.proj η)
      ((μ b).eval z.proj η) 0 := by
    simpa only [one_mul] using
      ((hasDerivAt_id' (0 : ℝ)).mul_const ((μ b).eval z.proj η)).const_add ((μ b).eval z.proj z.2)
  exact hd.deriv

/-- The `m × m` control-constraint pairing matrix `C^{ab}(q) = μ^b_q(Y^a(q))`
(Section 4, Lemma 1). -/
def constraintControlMatrix {m : ℕ} (μ : Fin m → RoughForm I Q ℝ 1)
    (Y : Fin m → ∀ q : Q, TangentSpace I q) (q : Q) : Matrix (Fin m) (Fin m) ℝ :=
  fun b a ↦ (μ b).eval q (Y a q)

omit [IsManifold I 1 Q] in
/-- Unfolding lemma for `constraintControlMatrix`. -/
theorem constraintControlMatrix_def {m : ℕ} (μ : Fin m → RoughForm I Q ℝ 1)
    (Y : Fin m → ∀ q : Q, TangentSpace I q) (q : Q) :
    constraintControlMatrix μ Y q = fun b a ↦ (μ b).eval q (Y a q) := by
  unfold constraintControlMatrix
  rfl

omit [IsManifold I 1 Q] in
/-- Entrywise evaluation of `constraintControlMatrix`. -/
@[simp]
theorem constraintControlMatrix_apply {m : ℕ} (μ : Fin m → RoughForm I Q ℝ 1)
    (Y : Fin m → ∀ q : Q, TangentSpace I q) (q : Q) (b a : Fin m) :
    constraintControlMatrix μ Y q b a = (μ b).eval q (Y a q) := by
  unfold constraintControlMatrix
  rfl

/-- Vertical-lift formula `(Y^a)^V_z(μ̂^b) = μ^b_{z.proj}(Y^a(z.proj))` for the entries of
`constraintControlMatrix` (Section 4, Lemma 1). -/
theorem constraintControlMatrix_eq_mvfderiv_verticalLift {m : ℕ}
    (μ : Fin m → RoughForm I Q ℝ 1)
    (Y : Fin m → ∀ q : Q, TangentSpace I q)
    (z : TangentBundle I Q) (b a : Fin m)
    (hf : MDifferentiableAt I.tangent 𝓘(ℝ) (fiberLinearForm μ b) z) :
    constraintControlMatrix μ Y z.proj b a =
      mvfderiv I.tangent (fiberLinearForm μ b) z
        (PaperLib.Metriplectic.verticalLift I z (Y a z.proj)) := by
  rw [constraintControlMatrix_apply, mvfderiv_verticalLift_fiberLinearForm μ b z hf]

omit [IsManifold I 1 Q] in
/-- Invertibility of `constraintControlMatrix μ Y q` when `D_q = ⋂_b ker(μ^b_q)` is transversal to
`span{Y^a(q)}` and `{Y^a(q)}` is linearly independent (Section 4, Lemma 1). -/
theorem isUnit_constraintControlMatrix {m : ℕ}
    (μ : Fin m → RoughForm I Q ℝ 1)
    (Y : Fin m → ∀ q : Q, TangentSpace I q)
    {D : ∀ q : Q, Submodule ℝ (TangentSpace I q)}
    (hD : ∀ q, D q = distributionOfOneForms μ q)
    (htrans : ∀ q, Disjoint (D q) (Submodule.span ℝ (Set.range (fun a ↦ Y a q))))
    (hind : ∀ q, LinearIndependent ℝ (fun a ↦ Y a q))
    (q : Q) :
    IsUnit (constraintControlMatrix μ Y q) := by
  refine (Matrix.mulVec_injective_iff_isUnit (A := constraintControlMatrix μ Y q)).mp ?_
  refine (injective_iff_map_eq_zero (constraintControlMatrix μ Y q).mulVecLin).mpr fun c hc ↦ ?_
  have hmemD : ∑ a : Fin m, c a • Y a q ∈ D q := by
    rw [hD q, mem_distributionOfOneForms_iff]
    intro b
    have hcb : ((constraintControlMatrix μ Y q).mulVec c) b = 0 := congrFun hc b
    rw [map_sum]
    simpa only [Matrix.mulVec, dotProduct, constraintControlMatrix_apply, map_smul,
      smul_eq_mul, mul_comm] using hcb
  have hmemF : ∑ a : Fin m, c a • Y a q ∈ Submodule.span ℝ (Set.range (fun a ↦ Y a q)) :=
    Submodule.sum_mem _ fun a _ ↦
      Submodule.smul_mem _ (c a) (Submodule.subset_span (Set.mem_range_self a))
  have hzero : ∑ a : Fin m, c a • Y a q = 0 :=
    Submodule.disjoint_def.mp (htrans q) _ hmemD hmemF
  funext a
  exact Fintype.linearIndependent_iff.mp (hind q) c hzero a

omit [IsManifold I 1 Q] in
private lemma contMDiff_det_of_contMDiff_entries {m : ℕ}
    {A : Q → Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ (fun q ↦ A q i j)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun q ↦ (A q).det) := by
  have hdet : (fun q ↦ (A q).det) =
      fun q ↦ ∑ σ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ k : Fin m, A q (σ k) k := by
    funext q
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, smul_eq_mul]
  rw [hdet]
  refine ContMDiff.sum fun σ _ ↦
    contMDiff_const.mul (ContMDiff.prod fun k _ ↦ hA (σ k) k)

omit [IsManifold I 1 Q] in
/-- Smoothness of `q ↦ (constraintControlMatrix μ Y q)⁻¹` when `constraintControlMatrix μ Y` is
`C^∞` and pointwise invertible (Section 4, Lemma 1). -/
theorem contMDiff_constraintControlMatrix_inv {m : ℕ}
    (μ : Fin m → RoughForm I Q ℝ 1)
    (Y : Fin m → ∀ q : Q, TangentSpace I q)
    (hunit : ∀ q, IsUnit (constraintControlMatrix μ Y q))
    (hC : ContMDiff I 𝓘(ℝ, Fin m → Fin m → ℝ) ∞
      (fun q b a ↦ constraintControlMatrix μ Y q b a)) :
    ContMDiff I 𝓘(ℝ, Fin m → Fin m → ℝ) ∞
      (fun q b a ↦ (constraintControlMatrix μ Y q)⁻¹ b a) := by
  have hentry : ∀ r c, ContMDiff I 𝓘(ℝ) ∞ (fun q ↦ constraintControlMatrix μ Y q r c) :=
    fun r c ↦ (contMDiff_pi_module_iff.mp ((contMDiff_pi_module_iff.mp hC) r)) c
  have hdet : ContMDiff I 𝓘(ℝ) ∞ (fun q ↦ (constraintControlMatrix μ Y q).det) :=
    contMDiff_det_of_contMDiff_entries hentry
  have hdetNe : ∀ q, (constraintControlMatrix μ Y q).det ≠ 0 :=
    fun q ↦ ((Matrix.isUnit_iff_isUnit_det (A := constraintControlMatrix μ Y q)).mp
      (hunit q)).ne_zero
  refine contMDiff_pi_module_iff.mpr fun i ↦ contMDiff_pi_module_iff.mpr fun j ↦ ?_
  have hadj : ContMDiff I 𝓘(ℝ) ∞ (fun q ↦ (constraintControlMatrix μ Y q).adjugate i j) := by
    have hadjEq : (fun q ↦ (constraintControlMatrix μ Y q).adjugate i j) =
        fun q ↦ ((constraintControlMatrix μ Y q).updateRow j (Pi.single i 1)).det := by
      funext q
      exact Matrix.adjugate_apply (constraintControlMatrix μ Y q) i j
    rw [hadjEq]
    refine contMDiff_det_of_contMDiff_entries fun r c ↦ ?_
    by_cases hr : r = j
    · subst hr
      have hconst : (fun q ↦ (constraintControlMatrix μ Y q).updateRow r (Pi.single i 1) r c) =
          fun _ : Q ↦ (Pi.single i (1 : ℝ) : Fin m → ℝ) c := by
        funext q
        simp
      rw [hconst]
      exact contMDiff_const
    · have hrow : (fun q ↦ (constraintControlMatrix μ Y q).updateRow j (Pi.single i 1) r c) =
          fun q ↦ constraintControlMatrix μ Y q r c := by
        funext q
        simp [Matrix.updateRow_ne hr]
      rw [hrow]
      exact hentry r c
  have hinvEntry : (fun q ↦ (constraintControlMatrix μ Y q)⁻¹ i j) =
      fun q ↦ ((constraintControlMatrix μ Y q).det)⁻¹ *
        (constraintControlMatrix μ Y q).adjugate i j := by
    funext q
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [hinvEntry]
  exact (hdet.inv₀ hdetNe).mul hadj

/-- **Lemma 1**: under transversality of `D = ⋂_b ker(μ^b)` and
`F = span{Y^a}` together with linear independence of `{Y^a}`, the matrix
`C^{ab}(q) = (Y^a)^V(μ̂^b)(q) = μ^b_q(Y^a(q))` is invertible everywhere, and if `C` is `C^∞` then
`q ↦ C(q)⁻¹` is `C^∞`. -/
theorem invertibility_of_transversal_pairing {m : ℕ}
    (μ : Fin m → RoughForm I Q ℝ 1)
    (Y : Fin m → ∀ q : Q, TangentSpace I q)
    {D : ∀ q : Q, Submodule ℝ (TangentSpace I q)}
    (hD : ∀ q, D q = distributionOfOneForms μ q)
    (htrans : ∀ q, Disjoint (D q) (Submodule.span ℝ (Set.range (fun a ↦ Y a q))))
    (hind : ∀ q, LinearIndependent ℝ (fun a ↦ Y a q)) :
    (∀ (z : TangentBundle I Q) (b a : Fin m),
        MDifferentiableAt I.tangent 𝓘(ℝ) (fiberLinearForm μ b) z →
        constraintControlMatrix μ Y z.proj b a =
          mvfderiv I.tangent (fiberLinearForm μ b) z
            (PaperLib.Metriplectic.verticalLift I z (Y a z.proj))) ∧
      (∀ q : Q, IsUnit (constraintControlMatrix μ Y q)) ∧
      (ContMDiff I 𝓘(ℝ, Fin m → Fin m → ℝ) ∞
          (fun q b a ↦ constraintControlMatrix μ Y q b a) →
        ContMDiff I 𝓘(ℝ, Fin m → Fin m → ℝ) ∞
          (fun q b a ↦ (constraintControlMatrix μ Y q)⁻¹ b a)) :=
  ⟨fun z b a hf ↦ constraintControlMatrix_eq_mvfderiv_verticalLift μ Y z b a hf,
   isUnit_constraintControlMatrix μ Y hD htrans hind,
   contMDiff_constraintControlMatrix_inv μ Y
     (isUnit_constraintControlMatrix μ Y hD htrans hind)⟩

end ControlMatrix

section Stabilization

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I 2 Q]
  [RiemannianBundle (fun q : Q ↦ TangentSpace I q)]
  [IsContMDiffRiemannianBundle I 1 E (fun q : Q ↦ TangentSpace I q)]

variable (I Q) in
/-- Feedback control law `u^*_a(z) = C_{ab}(z.proj) (-μ̂^b(z) - G(μ̂^b)(z))` stabilizing the
distribution `D = ⋂_b ker(μ^b)` (Section 4, Theorem 2). -/
def stabilizingControlLaw {m : ℕ}
    (Y₀ : ∀ z : TangentBundle I Q, TangentSpace I z.proj)
    (μ : Fin m → RoughForm I Q ℝ 1)
    (Y : Fin m → ∀ q : Q, TangentSpace I q)
    (z : TangentBundle I Q) : Fin m → ℝ :=
  (constraintControlMatrix μ Y z.proj)⁻¹ *ᵥ
    (fun b ↦ -fiberLinearForm μ b z -
      mvfderiv I.tangent (fiberLinearForm μ b) z (unactuatedSecondOrderField I Q Y₀ z))

/-- Unfolding lemma for `stabilizingControlLaw`. -/
theorem stabilizingControlLaw_def {m : ℕ}
    (Y₀ : ∀ z : TangentBundle I Q, TangentSpace I z.proj)
    (μ : Fin m → RoughForm I Q ℝ 1)
    (Y : Fin m → ∀ q : Q, TangentSpace I q)
    (z : TangentBundle I Q) :
    stabilizingControlLaw I Q Y₀ μ Y z =
      (constraintControlMatrix μ Y z.proj)⁻¹ *ᵥ
        (fun b ↦ -fiberLinearForm μ b z -
          mvfderiv I.tangent (fiberLinearForm μ b) z (unactuatedSecondOrderField I Q Y₀ z)) := by
  unfold stabilizingControlLaw
  rfl

/-- Directional derivative of `fiberLinearForm μ b` along `controlledSecondOrderField I Q Y₀ Y u`:
`Γ(μ̂^b)(z) = G(μ̂^b)(z) + (C(z.proj) u(z))_b`. -/
theorem mvfderiv_controlledSecondOrderField_fiberLinearForm {m : ℕ}
    (Y₀ : ∀ z : TangentBundle I Q, TangentSpace I z.proj)
    (μ : Fin m → RoughForm I Q ℝ 1)
    (Y : Fin m → ∀ q : Q, TangentSpace I q)
    (u : TangentBundle I Q → (Fin m → ℝ))
    (b : Fin m) (z : TangentBundle I Q)
    (hf : MDifferentiableAt I.tangent 𝓘(ℝ) (fiberLinearForm μ b) z) :
    mvfderiv I.tangent (fiberLinearForm μ b) z
        (controlledSecondOrderField I Q Y₀ Y u z) =
      mvfderiv I.tangent (fiberLinearForm μ b) z
        (unactuatedSecondOrderField I Q Y₀ z) +
      ((constraintControlMatrix μ Y z.proj).mulVec (u z)) b := by
  rw [controlledSecondOrderField_def, map_add, map_sum]
  congr 1
  simp only [map_smul, smul_eq_mul, mvfderiv_verticalLift_fiberLinearForm μ b z hf,
    Matrix.mulVec, dotProduct, constraintControlMatrix_apply, mul_comm]

/-- **Theorem 2**: under transversality of `D = ⋂_b ker(μ^b)` and
`F = span{Y^a}` with linearly independent `{Y^a}`, the feedback control law
`u^* = stabilizingControlLaw I Q Y₀ μ Y` satisfies:
1. `Γ(μ̂^b)(z) = -μ̂^b(z)` identically on `TQ`;
2. On `D`, `u^*` is the unique control law making the closed-loop vector field `Γ` tangent to `D`;
3. Along any `C¹` integral curve `z` of `Γ` on a convex set `s` with `t₀ ∈ s`,
   `μ̂^b(z(t)) = μ̂^b(z(t₀)) e^{-(t - t₀)}` for all `t ∈ s`. -/
theorem stabilizing_control_law_main {m : ℕ}
    (Y₀ : ∀ z : TangentBundle I Q, TangentSpace I z.proj)
    (μ : Fin m → RoughForm I Q ℝ 1)
    (Y : Fin m → ∀ q : Q, TangentSpace I q)
    {D : ∀ q : Q, Submodule ℝ (TangentSpace I q)}
    (hD : ∀ q, D q = distributionOfOneForms μ q)
    (htrans : ∀ q, Disjoint (D q) (Submodule.span ℝ (Set.range (fun a ↦ Y a q))))
    (hind : ∀ q, LinearIndependent ℝ (fun a ↦ Y a q))
    (hf : ∀ b, MDifferentiable I.tangent 𝓘(ℝ) (fiberLinearForm μ b)) :
    (∀ (z : TangentBundle I Q) (b : Fin m),
        mvfderiv I.tangent (fiberLinearForm μ b) z
          (controlledSecondOrderField I Q Y₀ Y (stabilizingControlLaw I Q Y₀ μ Y) z) =
        -fiberLinearForm μ b z) ∧
      (∀ z ∈ distributionSubbundle D, ∀ u : TangentBundle I Q → (Fin m → ℝ),
        (∀ b : Fin m,
          mvfderiv I.tangent (fiberLinearForm μ b) z
            (controlledSecondOrderField I Q Y₀ Y u z) = 0) ↔
          u z = stabilizingControlLaw I Q Y₀ μ Y z) ∧
      (∀ (z : ℝ → TangentBundle I Q) (s : Set ℝ) (t₀ : ℝ),
        Convex ℝ s → t₀ ∈ s →
        IsMIntegralCurveOn z
          (controlledSecondOrderField I Q Y₀ Y (stabilizingControlLaw I Q Y₀ μ Y)) s →
        ∀ t ∈ s, ∀ b : Fin m,
          fiberLinearForm μ b (z t) =
            fiberLinearForm μ b (z t₀) * Real.exp (-(t - t₀))) := by
  have hunit := isUnit_constraintControlMatrix μ Y hD htrans hind
  have hdet : ∀ q, IsUnit (constraintControlMatrix μ Y q).det :=
    fun q ↦ (Matrix.isUnit_iff_isUnit_det (A := constraintControlMatrix μ Y q)).mp (hunit q)
  have hGamma : ∀ (z : TangentBundle I Q) (b : Fin m),
      mvfderiv I.tangent (fiberLinearForm μ b) z
        (controlledSecondOrderField I Q Y₀ Y (stabilizingControlLaw I Q Y₀ μ Y) z) =
      -fiberLinearForm μ b z := by
    intro z b
    rw [mvfderiv_controlledSecondOrderField_fiberLinearForm Y₀ μ Y _ b z (hf b z),
      stabilizingControlLaw_def, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (hdet z.proj), Matrix.one_mulVec]
    abel
  refine ⟨hGamma, ?_, ?_⟩
  · intro z hz u
    have hz0 : ∀ b : Fin m, fiberLinearForm μ b z = 0 := by
      have hz' : z ∈ distributionSubbundle (distributionOfOneForms μ) := by
        simpa only [mem_distributionSubbundle_iff, hD z.proj] using hz
      exact (mem_distributionSubbundle_ofOneForms_iff μ z).mp hz'
    let w : Fin m → ℝ := fun b ↦
      -fiberLinearForm μ b z -
        mvfderiv I.tangent (fiberLinearForm μ b) z (unactuatedSecondOrderField I Q Y₀ z)
    constructor
    · intro htan
      have hCw : (constraintControlMatrix μ Y z.proj).mulVec (u z) = w := by
        funext b
        have hb := htan b
        rw [mvfderiv_controlledSecondOrderField_fiberLinearForm Y₀ μ Y u b z (hf b z)] at hb
        dsimp only [w]
        rw [hz0 b]
        linarith
      rw [stabilizingControlLaw_def]
      calc
        u z = (1 : Matrix (Fin m) (Fin m) ℝ).mulVec (u z) := (Matrix.one_mulVec (u z)).symm
        _ = ((constraintControlMatrix μ Y z.proj)⁻¹ *
              constraintControlMatrix μ Y z.proj).mulVec (u z) := by
            rw [Matrix.nonsing_inv_mul _ (hdet z.proj)]
        _ = (constraintControlMatrix μ Y z.proj)⁻¹.mulVec
              ((constraintControlMatrix μ Y z.proj).mulVec (u z)) :=
            (Matrix.mulVec_mulVec _ _ _).symm
        _ = (constraintControlMatrix μ Y z.proj)⁻¹.mulVec w := by rw [hCw]
    · intro hu b
      rw [mvfderiv_controlledSecondOrderField_fiberLinearForm Y₀ μ Y u b z (hf b z), hu,
        stabilizingControlLaw_def, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (hdet z.proj), Matrix.one_mulVec, hz0 b]
      abel
  · intro z s t₀ hs ht₀ hz t ht b
    let h : ℝ → ℝ := fun r ↦ fiberLinearForm μ b (z r)
    let g : ℝ → ℝ := fun r ↦ h r * Real.exp (r - t₀)
    have hg_deriv : ∀ r ∈ s, HasDerivWithinAt g 0 s r := by
      intro r hr
      have hh : HasDerivWithinAt h (-h r) s r := by
        have hcomp := TauCeti.Manifold.hasDerivWithinAt_comp_curve (hf b (z r)) (hz r hr)
        rwa [Function.comp_def, hGamma (z r) b] at hcomp
      have hexp : HasDerivWithinAt (fun x : ℝ ↦ Real.exp (x - t₀)) (Real.exp (r - t₀)) s r := by
        have hsub : HasDerivAt (fun x : ℝ ↦ x - t₀) 1 r := (hasDerivAt_id r).sub_const t₀
        change HasDerivWithinAt (Real.exp ∘ fun x : ℝ ↦ x - t₀) (Real.exp (r - t₀)) s r
        simpa only [mul_one] using ((Real.hasDerivAt_exp (r - t₀)).comp r hsub).hasDerivWithinAt
      have hmul := hh.mul hexp
      have hzero : (-h r) * Real.exp (r - t₀) + h r * Real.exp (r - t₀) = 0 := by ring
      rwa [hzero] at hmul
    have hconst : ‖g t - g t₀‖ ≤ 0 * ‖t - t₀‖ :=
      hs.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun r hr ↦ by
          simpa only [ContinuousLinearMap.smulRight_zero] using (hg_deriv r hr).hasFDerivWithinAt)
        (fun _ _ ↦ by simp) ht₀ ht
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hconst
    have hgt₀ : g t₀ = h t₀ := by simp [g]
    rw [hgt₀] at hconst
    calc
      h t = g t * Real.exp (-(t - t₀)) := by
        dsimp only [g]
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ = h t₀ * Real.exp (-(t - t₀)) := by rw [hconst]

/-- **Theorem 1**: if `D = ⋂_b ker(μ^b)` and the input distribution
`F = span{Y^a}` are transversal with `{Y^a}` linearly independent, then there exists a unique
control law on `D` (given by `stabilizingControlLaw I Q Y₀ μ Y`) making `D` invariant along
closed-loop integral curves. -/
theorem existence_uniqueness_virtual_constraint_control {m : ℕ}
    (Y₀ : ∀ z : TangentBundle I Q, TangentSpace I z.proj)
    (μ : Fin m → RoughForm I Q ℝ 1)
    (Y : Fin m → ∀ q : Q, TangentSpace I q)
    {D : ∀ q : Q, Submodule ℝ (TangentSpace I q)}
    (hD : ∀ q, D q = distributionOfOneForms μ q)
    (htrans : ∀ q, Disjoint (D q) (Submodule.span ℝ (Set.range (fun a ↦ Y a q))))
    (hind : ∀ q, LinearIndependent ℝ (fun a ↦ Y a q))
    (hf : ∀ b, MDifferentiable I.tangent 𝓘(ℝ) (fiberLinearForm μ b)) :
    (∀ z ∈ distributionSubbundle D, ∀ u : TangentBundle I Q → (Fin m → ℝ),
      (∀ b : Fin m,
        mvfderiv I.tangent (fiberLinearForm μ b) z
          (controlledSecondOrderField I Q Y₀ Y u z) = 0) ↔
        u z = stabilizingControlLaw I Q Y₀ μ Y z) ∧
      ∃ u : TangentBundle I Q → (Fin m → ℝ),
        ∀ (z : ℝ → TangentBundle I Q) (s : Set ℝ) (t₀ : ℝ),
          Convex ℝ s → t₀ ∈ s →
          IsMIntegralCurveOn z (controlledSecondOrderField I Q Y₀ Y u) s →
          z t₀ ∈ distributionSubbundle D → ∀ t ∈ s, z t ∈ distributionSubbundle D := by
  obtain ⟨_, huniq, hdecay⟩ :=
    stabilizing_control_law_main Y₀ μ Y hD htrans hind hf
  refine ⟨huniq, stabilizingControlLaw I Q Y₀ μ Y, ?_⟩
  intro z s t₀ hs ht₀ hz hz₀ t ht
  rw [mem_distributionSubbundle_iff, hD (z t).proj, mem_distributionOfOneForms_iff]
  intro b
  have h0 : fiberLinearForm μ b (z t₀) = 0 := by
    have hz₀' : z t₀ ∈ distributionSubbundle (distributionOfOneForms μ) := by
      simpa only [mem_distributionSubbundle_iff, hD (z t₀).proj] using hz₀
    exact (mem_distributionSubbundle_ofOneForms_iff μ (z t₀)).mp hz₀' b
  have hdec := hdecay z s t₀ hs ht₀ hz t ht b
  rw [fiberLinearForm_def] at hdec
  rw [hdec, h0, zero_mul]

/-- Exponential convergence `μ̂^b(c(t), ċ(t)) = μ̂^b(c(0), ċ(0)) e^{-t}` along closed-loop base
trajectories `c : ℝ → Q` on convex intervals `s` containing `0` (Section 4, Theorem 2). -/
theorem stabilizing_control_law_trajectory_decay {m : ℕ}
    (Y₀ : ∀ z : TangentBundle I Q, TangentSpace I z.proj)
    (μ : Fin m → RoughForm I Q ℝ 1)
    (Y : Fin m → ∀ q : Q, TangentSpace I q)
    {D : ∀ q : Q, Submodule ℝ (TangentSpace I q)}
    (hD : ∀ q, D q = distributionOfOneForms μ q)
    (htrans : ∀ q, Disjoint (D q) (Submodule.span ℝ (Set.range (fun a ↦ Y a q))))
    (hind : ∀ q, LinearIndependent ℝ (fun a ↦ Y a q))
    (hf : ∀ b, MDifferentiable I.tangent 𝓘(ℝ) (fiberLinearForm μ b))
    {c : ℝ → Q} {s : Set ℝ}
    (hs : Convex ℝ s) (h0 : (0 : ℝ) ∈ s)
    (htraj : IsControlledMechanicalTrajectoryOn I Y₀ Y (stabilizingControlLaw I Q Y₀ μ Y) c s)
    {t : ℝ} (ht : t ∈ s) (b : Fin m) :
    fiberLinearForm μ b (curveVelocityLiftWithin I c s t) =
      fiberLinearForm μ b (curveVelocityLiftWithin I c s 0) * Real.exp (-t) := by
  obtain ⟨_, _, hdecay⟩ := stabilizing_control_law_main Y₀ μ Y hD htrans hind hf
  have hint :=
    (isMIntegralCurveOn_controlledSecondOrderField_iff Y₀ Y
      (stabilizingControlLaw I Q Y₀ μ Y) htraj.uniqueDiffOn htraj.contMDiffOn).mpr htraj
  simpa only [sub_zero] using hdecay (curveVelocityLiftWithin I c s) s 0 hs h0 hint t ht b

/-- **Remark 2 (`L407`–`L411`)**: in the single-input (`m = 1`) case with `μ(Y) ≠ 0`, the
stabilizing control law simplifies to `u^*(z) = -μ̂(z)/μ(Y) - G(μ̂)(z)/μ(Y)`. -/
theorem stabilizingControlLaw_rankOne
    (Y₀ : ∀ z : TangentBundle I Q, TangentSpace I z.proj)
    (μ : Fin 1 → RoughForm I Q ℝ 1)
    (Y : Fin 1 → ∀ q : Q, TangentSpace I q)
    (z : TangentBundle I Q)
    (h0 : (μ 0).eval z.proj (Y 0 z.proj) ≠ 0) :
    stabilizingControlLaw I Q Y₀ μ Y z 0 =
      -fiberLinearForm μ 0 z / ((μ 0).eval z.proj (Y 0 z.proj)) -
        mvfderiv I.tangent (fiberLinearForm μ 0) z (unactuatedSecondOrderField I Q Y₀ z) /
          ((μ 0).eval z.proj (Y 0 z.proj)) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := constraintControlMatrix μ Y z.proj
  have hdet : IsUnit A.det := by
    rw [Matrix.det_fin_one]
    exact h0.isUnit
  have hmul1 : (A * A⁻¹) 0 0 = 1 := by
    rw [Matrix.mul_nonsing_inv A hdet, Matrix.one_apply_eq]
  rw [Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton] at hmul1
  rw [Subsingleton.elim default (0 : Fin 1)] at hmul1
  have hinv0 : A⁻¹ 0 0 = ((μ 0).eval z.proj (Y 0 z.proj))⁻¹ :=
    eq_inv_of_mul_eq_one_right hmul1
  rw [stabilizingControlLaw_def, Matrix.mulVec, dotProduct, Finset.univ_unique,
    Finset.sum_singleton, Subsingleton.elim default (0 : Fin 1)]
  change A⁻¹ 0 0 * _ = _
  rw [hinv0]
  ring

end Stabilization

section HolonomicCurveConstraint

variable {n : ℕ}

/-- Parameterization `γ(q_n) = (φ_0(q_n), ..., φ_{n-1}(q_n), q_n)` of a 1-dimensional virtual
holonomic constraint curve on `EuclideanSpace ℝ (Fin (n + 1))` (Section 4, Remark 3). -/
def holonomicCurve (φ : Fin n → ℝ → ℝ) (s : ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.lastCases s (fun b ↦ φ b s))

/-- Tangent generator `(φ'_0(q_n), ..., φ'_{n-1}(q_n), 1)` along `holonomicCurve φ`
(Section 4, Remark 3). -/
def holonomicCurveTangent (φ : Fin n → ℝ → ℝ) (s : ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.lastCases (1 : ℝ) (fun b ↦ deriv (φ b) s))

/-- Constraint 1-forms `μ^b = φ'_b(q_n) dq^n - dq^b` (`b : Fin n`) annihilating the tangent
distribution of `holonomicCurve φ` on `EuclideanSpace ℝ (Fin (n + 1))` (Section 4, Remark 3). -/
def holonomicCurveOneForms (φ : Fin n → ℝ → ℝ) :
    Fin n → RoughForm 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (EuclideanSpace ℝ (Fin (n + 1))) ℝ 1 :=
  fun b q ↦
    ContinuousAlternatingMap.ofSubsingleton ℝ
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) q) ℝ (0 : Fin 1)
      ((deriv (φ b) (q (Fin.last n)) • EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n) -
        EuclideanSpace.proj (𝕜 := ℝ) (Fin.castSucc b)).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) q).toContinuousLinearMap)

/-- Evaluation of `holonomicCurveOneForms φ b` at `q` on `v` equals
`φ'_b(q_n) v_n - v_b`. -/
theorem holonomicCurveOneForms_eval (φ : Fin n → ℝ → ℝ) (b : Fin n)
    (q : EuclideanSpace ℝ (Fin (n + 1)))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) q) :
    (holonomicCurveOneForms φ b).eval q v =
      deriv (φ b) (q (Fin.last n)) *
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) q v) (Fin.last n) -
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) q v) (Fin.castSucc b) := by
  rw [RoughForm.eval_apply]
  simp [holonomicCurveOneForms]

/-- Along `q = holonomicCurve φ s`, the joint kernel `⋂_b ker(μ^b)` of `holonomicCurveOneForms φ`
equals `span{(φ'_0(s), ..., φ'_{n-1}(s), 1)}` (Section 4, Remark 3). -/
theorem mem_distributionOfOneForms_holonomicCurve_iff_mem_span (φ : Fin n → ℝ → ℝ) (s : ℝ)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (holonomicCurve φ s)) :
    v ∈ distributionOfOneForms (holonomicCurveOneForms φ) (holonomicCurve φ s) ↔
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (holonomicCurve φ s) v ∈
        Submodule.span ℝ ({holonomicCurveTangent φ s} :
          Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  rw [mem_distributionOfOneForms_iff, Submodule.mem_span_singleton]
  have hlast : holonomicCurve φ s (Fin.last n) = s := by
    simp [holonomicCurve]
  set w : EuclideanSpace ℝ (Fin (n + 1)) :=
    NormedSpace.fromTangentSpace (𝕜 := ℝ) (holonomicCurve φ s) v
  constructor
  · intro hv
    refine ⟨w (Fin.last n), ?_⟩
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp [holonomicCurveTangent]
    · intro b
      have hb := hv b
      rw [holonomicCurveOneForms_eval, hlast, sub_eq_zero] at hb
      change deriv (φ b) s * w (Fin.last n) = w (Fin.castSucc b) at hb
      simp [holonomicCurveTangent, hb, mul_comm]
  · rintro ⟨c, hcw⟩ b
    rw [holonomicCurveOneForms_eval, hlast]
    change deriv (φ b) s * w (Fin.last n) - w (Fin.castSucc b) = 0
    rw [← hcw]
    simp [holonomicCurveTangent, mul_comm]

/-- Entries `C^{ab}(q) = φ'_b(q_n) Y^a_n(q) - Y^a_b(q)` of the control-constraint pairing matrix
for `holonomicCurveOneForms φ` (Section 4, Remark 3). -/
theorem constraintControlMatrix_holonomicCurve (φ : Fin n → ℝ → ℝ)
    (Y : Fin n → ∀ q : EuclideanSpace ℝ (Fin (n + 1)),
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) q)
    (q : EuclideanSpace ℝ (Fin (n + 1))) (b a : Fin n) :
    constraintControlMatrix (holonomicCurveOneForms φ) Y q b a =
      deriv (φ b) (q (Fin.last n)) *
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) q (Y a q)) (Fin.last n) -
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) q (Y a q)) (Fin.castSucc b) := by
  rw [constraintControlMatrix_apply, holonomicCurveOneForms_eval]

/-- **Remark 3 (`L413`–`L431`)**: coordinate formula for `stabilizingControlLaw` on
`EuclideanSpace ℝ (Fin (n + 1))` for a 1-dimensional virtual holonomic curve constraint
`γ(q_n) = (φ_0(q_n), ..., φ_{n-1}(q_n), q_n)`:
`u^*_a(z) = ((φ'_b(q_n) Y^a_n - Y^a_b)⁻¹ (-φ'_b(q_n) q̇^n + q̇^b - G(φ'_b(q_n) q̇^n - q̇^b)))_a`. -/
theorem holonomicCurveConstraint_controlLaw (φ : Fin n → ℝ → ℝ)
    (Y₀ : ∀ z : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (EuclideanSpace ℝ (Fin (n + 1))),
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) z.proj)
    (Y : Fin n → ∀ q : EuclideanSpace ℝ (Fin (n + 1)),
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) q)
    (z : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin (n + 1))))
    (a : Fin n) :
    stabilizingControlLaw 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin (n + 1)))
        Y₀ (holonomicCurveOneForms φ) Y z a =
      ((fun b a' ↦
          deriv (φ b) (z.proj (Fin.last n)) *
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.proj (Y a' z.proj)) (Fin.last n) -
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.proj (Y a' z.proj)) (Fin.castSucc b))⁻¹ *ᵥ
        (fun b ↦
          -(deriv (φ b) (z.proj (Fin.last n)) *
              (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.proj z.2) (Fin.last n) -
              (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.proj z.2) (Fin.castSucc b)) -
            mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))).tangent
              (fiberLinearForm (holonomicCurveOneForms φ) b) z
              (unactuatedSecondOrderField 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
                (EuclideanSpace ℝ (Fin (n + 1))) Y₀ z))) a := by
  rw [stabilizingControlLaw_def]
  have hmat : constraintControlMatrix (holonomicCurveOneForms φ) Y z.proj =
      fun b a' ↦
        deriv (φ b) (z.proj (Fin.last n)) *
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.proj (Y a' z.proj)) (Fin.last n) -
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.proj (Y a' z.proj)) (Fin.castSucc b) := by
    funext b a'
    exact constraintControlMatrix_holonomicCurve φ Y z.proj b a'
  have hrhs : (fun b ↦ -fiberLinearForm (holonomicCurveOneForms φ) b z -
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))).tangent
        (fiberLinearForm (holonomicCurveOneForms φ) b) z
        (unactuatedSecondOrderField 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
          (EuclideanSpace ℝ (Fin (n + 1))) Y₀ z)) =
      fun b ↦
        -(deriv (φ b) (z.proj (Fin.last n)) *
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.proj z.2) (Fin.last n) -
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.proj z.2) (Fin.castSucc b)) -
          mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))).tangent
            (fiberLinearForm (holonomicCurveOneForms φ) b) z
            (unactuatedSecondOrderField 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
              (EuclideanSpace ℝ (Fin (n + 1))) Y₀ z) := by
    funext b
    rw [fiberLinearForm_def, holonomicCurveOneForms_eval]
  rw [hmat, hrhs]

end HolonomicCurveConstraint

end Papers.arxiv_2411_01692
