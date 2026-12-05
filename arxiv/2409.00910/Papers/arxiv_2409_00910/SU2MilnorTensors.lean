module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Bahuaud, Sharmila Gunasekaran, Hari K
   Kunduri, Eric Woolgar, "Extreme 5-dimensional black holes with SU(2)-symmetric horizons",
   arXiv:2409.00910 (v1), https://arxiv.org/abs/2409.00910. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_00910.SU2Berger

/-!
# Left-Invariant $(0,2)$-Tensors and Algebraic Milnor-Basis Calculus on $\mathrm{SU}(2)$

This module defines Milnor-diagonal, Milnor-off-diagonal, and left-invariant $(0,2)$-tensor fields
on `TauCeti.SU2`, together with universe-abstract metric Lie algebra lemmas (separated from
`su2ModelSpace` typeclass elaboration) used in `SU2KillingRigidity.lean`, `Theorem12.lean`,
`AppendixA.lean`, and `ErrataSec32.lean`.

## Main declarations

* `Papers.arxiv_2409_00910.su2MilnorDiagBilin`,
  `Papers.arxiv_2409_00910.su2MilnorOffDiagBilin`,
  `Papers.arxiv_2409_00910.su2LeftInvariantTensor`: diagonal, off-diagonal, and left-invariant
  $(0,2)$-tensors on `TauCeti.SU2`.
* `Papers.arxiv_2409_00910.algLieDerivMetric_milnor`: explicit evaluation of
  `algLieDerivMetric` on a 3D metric Lie algebra with `su2ParamMetric` Milnor structure constants.
* `Papers.arxiv_2409_00910.algLieDerivMetric_eq_zero_of_milnor`: vanishing criterion for
  `algLieDerivMetric`.
* `Papers.arxiv_2409_00910.isAlgebraicNearHorizon_of_orthonormalBasis`: basis characterization
  of `IsAlgebraicNearHorizon`.
* `Papers.arxiv_2409_00910.innerAlgDivergence_eq_zero_of_orth_scalar`: vanishing of
  $\langle \xi, \mathrm{div}_\gamma B_0\rangle$ on a unimodular Lie algebra when $B_0|_{\xi^\perp}$
  is scalar.

## Source correspondence

In `main.tex` (`arXiv:2409.00910v1`):
* Section 2.1 and Section 3.2 (`\label{eq3.11}`–`\label{eq3.12}`): left-invariant
  bilinear forms and algebraic divergence/Lie-derivative helpers.

## Formalization Notes

None.
-/

public section

open Bundle Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold Matrix.Norms.Operator RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2409_00910

section TensorHelpers

attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
  ContMDiffMul.boundarylessManifold LieGroup.minSmoothness_of_isRCLikeNormedField
  su2ChartedSpace su2LieGroup

/-- Bilinear form on $T_1\mathrm{SU}(2)$ diagonal in `su2ParamMilnorBasis hε hβ` with
diagonal entries $(b_1, b_2, b_3)$. -/
@[expose]
def su2MilnorDiagBilin {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β) (b₁ b₂ b₃ : ℝ) :
    let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
      ⟨(su2ParamMetric hε.ne' hβ.ne').toRiemannianMetric⟩
    TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) →ₗ[ℝ] ℝ := by
  let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
    ⟨(su2ParamMetric hε.ne' hβ.ne').toRiemannianMetric⟩
  let E := su2ParamMilnorBasis hε hβ
  exact LinearMap.mk₂ ℝ
    (fun u v ↦
      b₁ * (⟪E 0, u⟫ * ⟪E 0, v⟫) + b₂ * (⟪E 1, u⟫ * ⟪E 1, v⟫) +
        b₃ * (⟪E 2, u⟫ * ⟪E 2, v⟫))
    (fun u₁ u₂ v ↦ by simp only [inner_add_right]; ring)
    (fun c u v ↦ by simp only [real_inner_smul_right]; ring)
    (fun u v₁ v₂ ↦ by simp only [inner_add_right]; ring)
    (fun c u v ↦ by simp only [real_inner_smul_right]; ring)

theorem su2MilnorDiagBilin_apply {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β) (b₁ b₂ b₃ : ℝ)
    (u v : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)) :
    let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
      ⟨(su2ParamMetric hε.ne' hβ.ne').toRiemannianMetric⟩
    su2MilnorDiagBilin hε hβ b₁ b₂ b₃ u v =
      b₁ * (⟪su2ParamMilnorBasis hε hβ 0, u⟫ * ⟪su2ParamMilnorBasis hε hβ 0, v⟫) +
        b₂ * (⟪su2ParamMilnorBasis hε hβ 1, u⟫ * ⟪su2ParamMilnorBasis hε hβ 1, v⟫) +
        b₃ * (⟪su2ParamMilnorBasis hε hβ 2, u⟫ * ⟪su2ParamMilnorBasis hε hβ 2, v⟫) :=
  rfl

theorem su2MilnorDiagBilin_symm {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β) (b₁ b₂ b₃ : ℝ)
    (u v : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)) :
    su2MilnorDiagBilin hε hβ b₁ b₂ b₃ u v = su2MilnorDiagBilin hε hβ b₁ b₂ b₃ v u := by
  simp only [su2MilnorDiagBilin_apply]
  ring

/-- Symmetric off-diagonal bilinear form $(u, v) \mapsto c(\langle E_i, u\rangle\langle E_j,
v\rangle + \langle E_j, u\rangle\langle E_i, v\rangle)$ on $T_1\mathrm{SU}(2)$. -/
@[expose]
def su2MilnorOffDiagBilin {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β) (i j : Fin 3) (c : ℝ) :
    let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
      ⟨(su2ParamMetric hε.ne' hβ.ne').toRiemannianMetric⟩
    TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) →ₗ[ℝ] ℝ := by
  let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
    ⟨(su2ParamMetric hε.ne' hβ.ne').toRiemannianMetric⟩
  let E := su2ParamMilnorBasis hε hβ
  exact LinearMap.mk₂ ℝ
    (fun u v ↦ c * (⟪E i, u⟫ * ⟪E j, v⟫ + ⟪E j, u⟫ * ⟪E i, v⟫))
    (fun u₁ u₂ v ↦ by simp only [inner_add_right]; ring)
    (fun r u v ↦ by simp only [real_inner_smul_right]; ring)
    (fun u v₁ v₂ ↦ by simp only [inner_add_right]; ring)
    (fun r u v ↦ by simp only [real_inner_smul_right]; ring)

theorem su2MilnorOffDiagBilin_apply {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β) (i j : Fin 3) (c : ℝ)
    (u v : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)) :
    let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
      ⟨(su2ParamMetric hε.ne' hβ.ne').toRiemannianMetric⟩
    su2MilnorOffDiagBilin hε hβ i j c u v =
      c * (⟪su2ParamMilnorBasis hε hβ i, u⟫ * ⟪su2ParamMilnorBasis hε hβ j, v⟫ +
        ⟪su2ParamMilnorBasis hε hβ j, u⟫ * ⟪su2ParamMilnorBasis hε hβ i, v⟫) :=
  rfl

/-- Left-invariant extension of a bilinear form $B_0$ on $T_1\mathrm{SU}(2)$. -/
@[expose]
def su2LeftInvariantTensor
    (B₀ : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) →ₗ[ℝ] ℝ)
    (g : TauCeti.SU2) :
    TangentSpace 𝓘(ℝ, su2ModelSpace) g →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, su2ModelSpace) g →ₗ[ℝ] ℝ :=
  let T : TangentSpace 𝓘(ℝ, su2ModelSpace) g →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) :=
    (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (g⁻¹ * ·) g).toLinearMap
  LinearMap.mk₂ ℝ
    (fun u v ↦ B₀ (T u) (T v))
    (fun u₁ u₂ v ↦ by simp only [map_add, LinearMap.add_apply])
    (fun c u v ↦ by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul])
    (fun u v₁ v₂ ↦ by simp only [map_add])
    (fun c u v ↦ by simp only [map_smul, smul_eq_mul])

@[simp]
theorem su2LeftInvariantTensor_apply
    (B₀ : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) →ₗ[ℝ] ℝ)
    (g : TauCeti.SU2) (u v : TangentSpace 𝓘(ℝ, su2ModelSpace) g) :
    su2LeftInvariantTensor B₀ g u v =
      B₀ (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (g⁻¹ * ·) g u)
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (g⁻¹ * ·) g v) :=
  rfl

theorem su2LeftInvariantTensor_one
    (B₀ : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) →ₗ[ℝ] ℝ)
    (a c : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)) :
    su2LeftInvariantTensor B₀ 1 a c = B₀ a c := by
  have hid (v : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)) :
      (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace)
          (fun x : TauCeti.SU2 ↦ (1 : TauCeti.SU2)⁻¹ * x) 1 v :
        TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)) = v := by
    have hmf := TauCeti.mfderiv_inv_mul_mulInvariantVectorField (I := 𝓘(ℝ, su2ModelSpace))
      (G := TauCeti.SU2) v (1 : TauCeti.SU2)
    simpa only [mulInvariantVectorField_one] using hmf
  rw [su2LeftInvariantTensor_apply, hid a, hid c]

@[simp]
theorem su2LeftInvariantTensor_at_one
    (B₀ : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) →ₗ[ℝ] ℝ) :
    su2LeftInvariantTensor B₀ 1 = B₀ := by
  ext a c
  exact su2LeftInvariantTensor_one B₀ a c

theorem su2LeftInvariantTensor_apply_mulInvariant
    (B₀ : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) →ₗ[ℝ] ℝ)
    (g : TauCeti.SU2) (a c : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)) :
    su2LeftInvariantTensor B₀ g (mulInvariantVectorField a g) (mulInvariantVectorField c g) =
      B₀ a c := by
  simp only [su2LeftInvariantTensor_apply, TauCeti.mfderiv_inv_mul_mulInvariantVectorField]

theorem su2LeftInvariantTensor_leftInv
    (B₀ : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) →ₗ[ℝ] ℝ)
    (g : TauCeti.SU2) (a c : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)) :
    su2LeftInvariantTensor B₀ g (mulInvariantVectorField a g) (mulInvariantVectorField c g) =
      su2LeftInvariantTensor B₀ 1 a c :=
  (su2LeftInvariantTensor_apply_mulInvariant B₀ g a c).trans
    (su2LeftInvariantTensor_one B₀ a c).symm

end TensorHelpers

section AbstractLieHelpers

theorem orthonormalBasis_ne_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (E : OrthonormalBasis (Fin 3) ℝ H) (i : Fin 3) : E i ≠ 0 := by
  intro h
  have h1 := E.inner_eq_one i
  rw [h, inner_zero_left] at h1
  norm_num at h1

theorem eq_zero_of_inner_orthonormalBasis {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (E : OrthonormalBasis (Fin 3) ℝ H) {ξ : H}
    (h0 : ⟪ξ, E 0⟫ = 0) (h1 : ⟪ξ, E 1⟫ = 0) (h2 : ⟪ξ, E 2⟫ = 0) : ξ = 0 := by
  rw [real_inner_comm] at h0 h1 h2
  rw [← E.sum_repr' ξ, Fin.sum_univ_three, h0, h1, h2]
  simp

theorem algLieDerivMetric_milnor
    {L : Type*} [PaperLib.NormedLieRing L] [LieAlgebra.InnerProductLieAlgebra ℝ L]
    [FiniteDimensional ℝ L] (E : OrthonormalBasis (Fin 3) ℝ L) {ε β : ℝ} (hε : 0 < ε)
    (hβ : 0 < β) (hm : LieAlgebra.IsMilnorBasis E (2 * ε / β) (2 * β / ε) (2 / (ε * β)))
    (ξ : L) :
    (∀ i : Fin 3, algLieDerivMetric ξ (E i) (E i) = 0) ∧
      algLieDerivMetric ξ (E 1) (E 2) = -(2 * (1 - β ^ 2) / (ε * β)) * ⟪ξ, E 0⟫ ∧
      algLieDerivMetric ξ (E 2) (E 0) = -(2 * (ε ^ 2 - 1) / (ε * β)) * ⟪ξ, E 1⟫ ∧
      algLieDerivMetric ξ (E 0) (E 1) = -(2 * (β ^ 2 - ε ^ 2) / (ε * β)) * ⟪ξ, E 2⟫ := by
  have hrepr : ξ = ⟪E 0, ξ⟫ • E 0 + ⟪E 1, ξ⟫ • E 1 + ⟪E 2, ξ⟫ • E 2 := by
    simpa only [Fin.sum_univ_three] using (E.sum_repr' ξ).symm
  have hcomp (i j : Fin 3) :
      algLieDerivMetric ξ (E i) (E j) =
        -(⟪E 0, ξ⟫ * (⟪⁅E 0, E i⁆, E j⟫ + ⟪E i, ⁅E 0, E j⁆⟫) +
          ⟪E 1, ξ⟫ * (⟪⁅E 1, E i⁆, E j⟫ + ⟪E i, ⁅E 1, E j⁆⟫) +
          ⟪E 2, ξ⟫ * (⟪⁅E 2, E i⁆, E j⟫ + ⟪E i, ⁅E 2, E j⁆⟫)) := by
    rw [algLieDerivMetric_eq_neg_inner_lie]
    conv_lhs => rw [hrepr]
    simp only [add_lie, smul_lie, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]
    ring
  refine ⟨fun i ↦ ?_, ?_, ?_, ?_⟩
  · rw [hcomp i i]
    fin_cases i <;>
      simp [lie_self, hm.lie_zero_one, hm.lie_zero_two, hm.lie_one_zero,
        hm.lie_one_two, hm.lie_two_zero, hm.lie_two_one, E.inner_eq_ite,
        real_inner_smul_left, real_inner_smul_right]
  · rw [hcomp 1 2, real_inner_comm (E 0) ξ]
    simp [lie_self, hm.lie_zero_one, hm.lie_zero_two, hm.lie_one_two, hm.lie_two_one,
      E.inner_eq_ite, real_inner_smul_left, real_inner_smul_right]
    field_simp [hε.ne', hβ.ne']
    ring
  · rw [hcomp 2 0, real_inner_comm (E 1) ξ]
    simp [lie_self, hm.lie_zero_two, hm.lie_one_zero, hm.lie_one_two, hm.lie_two_zero,
      E.inner_eq_ite, real_inner_smul_left, real_inner_smul_right]
    field_simp [hε.ne', hβ.ne']
    ring
  · rw [hcomp 0 1, real_inner_comm (E 2) ξ]
    simp [lie_self, hm.lie_zero_one, hm.lie_one_zero, hm.lie_two_zero, hm.lie_two_one,
      E.inner_eq_ite, real_inner_smul_left, real_inner_smul_right]
    field_simp [hε.ne', hβ.ne']
    ring

theorem algLieDerivMetric_eq_zero_of_milnor
    {L : Type*} [PaperLib.NormedLieRing L] [LieAlgebra.InnerProductLieAlgebra ℝ L]
    [FiniteDimensional ℝ L] (E : OrthonormalBasis (Fin 3) ℝ L) {ε β : ℝ} (hε : 0 < ε)
    (hβ : 0 < β) (hm : LieAlgebra.IsMilnorBasis E (2 * ε / β) (2 * β / ε) (2 / (ε * β)))
    (ξ : L) (hx0 : ⟪ξ, E 0⟫ * (1 - β ^ 2) = 0) (hx1 : ⟪ξ, E 1⟫ * (1 - ε ^ 2) = 0)
    (hx2 : ⟪ξ, E 2⟫ * (ε ^ 2 - β ^ 2) = 0) (a c : L) :
    algLieDerivMetric ξ a c = 0 := by
  obtain ⟨hdiag, h12, h20, h01⟩ := algLieDerivMetric_milnor E hε hβ hm ξ
  have hbasis (i j : Fin 3) : algLieDerivMetric ξ (E i) (E j) = 0 := by
    fin_cases i <;> fin_cases j <;> dsimp
    · exact hdiag 0
    · rw [h01]
      have h : -(2 * (β ^ 2 - ε ^ 2) / (ε * β)) * ⟪ξ, E 2⟫ =
          (2 / (ε * β)) * (⟪ξ, E 2⟫ * (ε ^ 2 - β ^ 2)) := by ring
      rw [h, hx2, mul_zero]
    · rw [algLieDerivMetric_comm, h20]
      have h : -(2 * (ε ^ 2 - 1) / (ε * β)) * ⟪ξ, E 1⟫ =
          (2 / (ε * β)) * (⟪ξ, E 1⟫ * (1 - ε ^ 2)) := by ring
      rw [h, hx1, mul_zero]
    · rw [algLieDerivMetric_comm, h01]
      have h : -(2 * (β ^ 2 - ε ^ 2) / (ε * β)) * ⟪ξ, E 2⟫ =
          (2 / (ε * β)) * (⟪ξ, E 2⟫ * (ε ^ 2 - β ^ 2)) := by ring
      rw [h, hx2, mul_zero]
    · exact hdiag 1
    · rw [h12]
      have h : -(2 * (1 - β ^ 2) / (ε * β)) * ⟪ξ, E 0⟫ =
          -(2 / (ε * β)) * (⟪ξ, E 0⟫ * (1 - β ^ 2)) := by ring
      rw [h, hx0, mul_zero]
    · rw [h20]
      have h : -(2 * (ε ^ 2 - 1) / (ε * β)) * ⟪ξ, E 1⟫ =
          (2 / (ε * β)) * (⟪ξ, E 1⟫ * (1 - ε ^ 2)) := by ring
      rw [h, hx1, mul_zero]
    · rw [algLieDerivMetric_comm, h12]
      have h : -(2 * (1 - β ^ 2) / (ε * β)) * ⟪ξ, E 0⟫ =
          -(2 / (ε * β)) * (⟪ξ, E 0⟫ * (1 - β ^ 2)) := by ring
      rw [h, hx0, mul_zero]
    · exact hdiag 2
  have ha : a = ∑ i : Fin 3, ⟪E i, a⟫ • E i := (E.sum_repr' a).symm
  have hc : c = ∑ j : Fin 3, ⟪E j, c⟫ • E j := (E.sum_repr' c).symm
  rw [← algLieDerivMetricBilin_apply ξ a c, ha, hc]
  simp only [Fin.sum_univ_three, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, algLieDerivMetricBilin_apply, hbasis, mul_zero, add_zero]

theorem isAlgebraicNearHorizon_of_orthonormalBasis
    {L : Type*} [PaperLib.NormedLieRing L] [LieAlgebra.InnerProductLieAlgebra ℝ L]
    [FiniteDimensional ℝ L] (E : OrthonormalBasis (Fin 3) ℝ L) (ξ : L) (m Λ κ : ℝ)
    (B₀ : L →ₗ[ℝ] L →ₗ[ℝ] ℝ) (hm : m ≠ 0) (hsymm : ∀ u v : L, B₀ u v = B₀ v u)
    (hbasis : ∀ i j : Fin 3,
      LieAlgebra.metricRicci (E i) (E j) +
        (1 / 2 : ℝ) * algLieDerivMetric ξ (E i) (E j) -
        (1 / m : ℝ) * (⟪ξ, E i⟫ * ⟪ξ, E j⟫) =
      Λ * ⟪E i, E j⟫ + κ * B₀ (E i) (E j)) :
    IsAlgebraicNearHorizon ξ m Λ κ B₀ := by
  refine ⟨hm, hsymm, fun u v ↦ ?_⟩
  rw [← E.sum_repr' u, ← E.sum_repr' v]
  simp only [Fin.sum_univ_three, LieAlgebra.metricRicci_add_left,
    LieAlgebra.metricRicci_add_right, LieAlgebra.metricRicci_smul_left,
    LieAlgebra.metricRicci_smul_right, LieAlgebra.metricLeviCivita_add_left,
    LieAlgebra.metricLeviCivita_smul_left, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, map_add, LinearMap.add_apply,
    map_smul, LinearMap.smul_apply, smul_eq_mul]
  have h00 := hbasis 0 0; have h01 := hbasis 0 1; have h02 := hbasis 0 2
  have h10 := hbasis 1 0; have h11 := hbasis 1 1; have h12 := hbasis 1 2
  have h20 := hbasis 2 0; have h21 := hbasis 2 1; have h22 := hbasis 2 2
  rw [algLieDerivMetric_def] at h00 h01 h02 h10 h11 h12 h20 h21 h22
  linear_combination
    (⟪E 0, u⟫ * ⟪E 0, v⟫) * h00 + (⟪E 0, u⟫ * ⟪E 1, v⟫) * h01 +
    (⟪E 0, u⟫ * ⟪E 2, v⟫) * h02 + (⟪E 1, u⟫ * ⟪E 0, v⟫) * h10 +
    (⟪E 1, u⟫ * ⟪E 1, v⟫) * h11 + (⟪E 1, u⟫ * ⟪E 2, v⟫) * h12 +
    (⟪E 2, u⟫ * ⟪E 0, v⟫) * h20 + (⟪E 2, u⟫ * ⟪E 1, v⟫) * h21 +
    (⟪E 2, u⟫ * ⟪E 2, v⟫) * h22

theorem innerAlgDivergence_eq_zero_of_orth_scalar
    {L : Type*} [PaperLib.NormedLieRing L] [LieAlgebra.InnerProductLieAlgebra ℝ L]
    [FiniteDimensional ℝ L] [LieAlgebra.IsUnimodular ℝ L]
    (ξ : L) (hξ : ξ ≠ 0) (B₀ : L →ₗ[ℝ] L →ₗ[ℝ] ℝ)
    (hB_symm : ∀ u v : L, B₀ u v = B₀ v u)
    (b₀ : ℝ) (hb₀ : ∀ u : L, ⟪ξ, u⟫ = 0 → ∀ v : L, B₀ u v = b₀ * ⟪u, v⟫) :
    innerAlgDivergence B₀ ξ = 0 := by
  have hn_sq : ⟪ξ, ξ⟫ ≠ 0 := inner_self_ne_zero.mpr hξ
  let α : ℝ := (B₀ ξ ξ - b₀ * ⟪ξ, ξ⟫) / ⟪ξ, ξ⟫ ^ 2
  let R₁ : L →ₗ[ℝ] L →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u v ↦ ⟪ξ, u⟫ * ⟪ξ, v⟫)
      (fun u₁ u₂ v ↦ by simp only [inner_add_right]; ring)
      (fun c u v ↦ by simp only [real_inner_smul_right]; ring)
      (fun u v₁ v₂ ↦ by simp only [inner_add_right]; ring)
      (fun c u v ↦ by simp only [real_inner_smul_right]; ring)
  have hB_decomp : B₀ = b₀ • innerₗ L + α • R₁ := by
    ext u v
    let tu : ℝ := ⟪ξ, u⟫ / ⟪ξ, ξ⟫
    let tv : ℝ := ⟪ξ, v⟫ / ⟪ξ, ξ⟫
    let u_perp := u - tu • ξ
    let v_perp := v - tv • ξ
    have hu_orth : ⟪ξ, u_perp⟫ = 0 := by
      dsimp only [u_perp, tu]
      rw [inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ hn_sq, sub_self]
    have hv_orth : ⟪ξ, v_perp⟫ = 0 := by
      dsimp only [v_perp, tv]
      rw [inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ hn_sq, sub_self]
    have hu_eq : u = tu • ξ + u_perp := (add_sub_cancel (tu • ξ) u).symm
    have hv_eq : v = tv • ξ + v_perp := (add_sub_cancel (tv • ξ) v).symm
    have huv_perp : B₀ u_perp v_perp = b₀ * ⟪u_perp, v_perp⟫ := hb₀ u_perp hu_orth v_perp
    have hu_perp_ξ : B₀ u_perp ξ = 0 := by
      rw [hb₀ u_perp hu_orth ξ, real_inner_comm, hu_orth, mul_zero]
    have hv_perp_ξ : B₀ ξ v_perp = 0 := by
      rw [hB_symm, hb₀ v_perp hv_orth ξ, real_inner_comm, hv_orth, mul_zero]
    have hinner_uv : ⟪u, v⟫ = tu * tv * ⟪ξ, ξ⟫ + ⟪u_perp, v_perp⟫ := by
      have hu_perp' : ⟪u_perp, ξ⟫ = 0 := (real_inner_comm _ _).trans hu_orth
      conv_lhs => rw [hu_eq, hv_eq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hv_orth, hu_perp']
      ring
    conv_lhs => rw [hu_eq, hv_eq]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hu_perp_ξ, hv_perp_ξ, huv_perp, innerₗ_apply_apply, R₁, LinearMap.mk₂_apply]
    rw [hinner_uv]
    dsimp only [tu, tv, α]
    field_simp [hn_sq]
    ring
  let b := stdOrthonormalBasis ℝ L
  have hR1_div : innerAlgDivergence R₁ ξ = 0 := by
    rw [← lemma2_4 (fun u v ↦ by simp only [R₁, LinearMap.mk₂_apply]; ring) ξ,
      algTraceCompAd_eq_sum b]
    simp only [R₁, LinearMap.mk₂_apply]
    have hexp : ∑ i, ⟪ξ, b i⟫ • b i = ξ := by
      simpa only [real_inner_comm (b _) ξ] using b.sum_repr' ξ
    have hlin : ∀ s : Finset (Fin (Module.finrank ℝ L)),
        ∑ i ∈ s, ⟪ξ, ⁅ξ, b i⁆⟫ * ⟪ξ, b i⟫ = ⟪ξ, ⁅ξ, (∑ i ∈ s, ⟪ξ, b i⟫ • b i)⁆⟫ := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, lie_add, lie_smul, inner_add_right,
            real_inner_smul_right, ih]; ring
    rw [hlin, hexp, lie_self, inner_zero_right]
  have hlin : innerAlgDivergence B₀ ξ =
      innerAlgDivergence (b₀ • innerₗ L) ξ + α * innerAlgDivergence R₁ ξ := by
    rw [hB_decomp, innerAlgDivergence_eq_sum b, innerAlgDivergence_eq_sum b,
      innerAlgDivergence_eq_sum b, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [algCovDerivBilin_def, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [hlin, innerAlgDivergence_innerSL_eq_zero b₀ ξ, hR1_div, mul_zero, add_zero]

theorem isAlgebraicNearHorizon_su2Param_diag
    {L : Type*} [PaperLib.NormedLieRing L] [LieAlgebra.InnerProductLieAlgebra ℝ L]
    [FiniteDimensional ℝ L] (E : OrthonormalBasis (Fin 3) ℝ L) {ε β m Λ κ k : ℝ}
    (hm : m ≠ 0) (hκ : κ ≠ 0) (i₀ : Fin 3)
    (hm_mil : LieAlgebra.IsMilnorBasis E (2 * ε / β) (2 * β / ε) (2 / (ε * β)))
    (hric : LieAlgebra.metricRicci (E 0) (E 0) = ricciEigenvalue₁ ε β ∧
      LieAlgebra.metricRicci (E 1) (E 1) = ricciEigenvalue₂ ε β ∧
      LieAlgebra.metricRicci (E 2) (E 2) = ricciEigenvalue₃ ε β)
    (hlie0 : ∀ u v : L, algLieDerivMetric (k • E i₀) u v = 0)
    (b : Fin 3 → ℝ)
    (hb : ∀ i : Fin 3, b i =
      ((match i with
        | 0 => ricciEigenvalue₁ ε β
        | 1 => ricciEigenvalue₂ ε β
        | 2 => ricciEigenvalue₃ ε β) - Λ - if i = i₀ then k ^ 2 / m else 0) / κ)
    (B₀ : L →ₗ[ℝ] L →ₗ[ℝ] ℝ) (hB_symm : ∀ u v : L, B₀ u v = B₀ v u)
    (hB_eval : ∀ i j : Fin 3,
      B₀ (E i) (E j) = if i = j then b i else 0) :
    IsAlgebraicNearHorizon (k • E i₀) m Λ κ B₀ := by
  refine isAlgebraicNearHorizon_of_orthonormalBasis E (k • E i₀) m Λ κ B₀ hm hB_symm fun i j ↦ ?_
  rw [hlie0 (E i) (E j), mul_zero, add_zero, hB_eval i j]
  by_cases hij : i = j
  · subst hij
    rw [E.inner_eq_one, real_inner_smul_left, E.inner_eq_ite]
    fin_cases i <;> fin_cases i₀ <;>
      simp [hric.1, hric.2.1, hric.2.2, hb] <;> field_simp [hκ, hm] <;> ring
  · rw [hm_mil.metricRicci_eq_zero_of_ne hij, E.inner_eq_zero hij,
      real_inner_smul_left, real_inner_smul_left, E.inner_eq_ite, E.inner_eq_ite]
    by_cases hii₀ : i₀ = i <;> by_cases hij₀ : i₀ = j <;> simp_all

end AbstractLieHelpers

end Papers.arxiv_2409_00910
