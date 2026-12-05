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

public import Papers.arxiv_2409_00910.SU2MilnorTensors

import Papers.arxiv_2409_00910.HomothetyTransfer
import Papers.arxiv_2409_00910.Theorem11
import TauCeti.Geometry.Manifold.Riemannian.Isometry.LeviCivita

/-!
# Left-Invariant Killing Rigidity on $\mathrm{SU}(2)$

This module classifies nonzero left-invariant Killing vector fields on `TauCeti.SU2` for both
normalized two-parameter metrics `su2ParamMetric ε β` and
arbitrary smooth left-invariant Riemannian metrics, proving that every such metric is a Berger
sphere (`IsBergerSphereParams` / `IsBergerSphereMetric`) with commuting faithful
$\mathrm{SU}(2)$ and $\mathrm{U}(1)$ isometry subgroups.

## Main declarations

* `Papers.arxiv_2409_00910.su2Param_algLieDerivMetric_milnor`: Milnor-basis evaluation of
  `algLieDerivMetric` for `su2ParamMetric`.
* `Papers.arxiv_2409_00910.su2ParamMetric_isKillingField_mulInvariant_iff`: explicit Milnor-frame
  characterization of left-invariant Killing fields on `su2ParamMetric ε β`.
* `Papers.arxiv_2409_00910.isBergerSphereParams_of_nonzero_leftInvariant_killing`: nonzero
  left-invariant Killing field on `su2ParamMetric ε β` forces `IsBergerSphereParams ε β`.
* `Papers.arxiv_2409_00910.isBergerSphereMetric_of_nonzero_leftInvariant_killing`: arbitrary
  left-invariant Riemannian metric on `TauCeti.SU2` admitting a nonzero left-invariant Killing
  field is a Berger sphere metric with $\mathrm{SU}(2) \times \mathrm{U}(1)$ symmetry.

## Source correspondence

In `main.tex` (`arXiv:2409.00910v1`):
* Section 2.1 and Section 3.2 (`\label{theorem1.2}`, lines
  513–530): Killing rigidity for left-invariant metrics on $\mathrm{SU}(2)$.

## Formalization Notes

None (used in `ErrataSec32.lean` to disprove the false non-Berger Killing claim in Section
3.2, lines 513–530).
-/

public section

open Bundle CovariantDerivative Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold Matrix.Norms.Operator RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2409_00910

section KillingRigidity

attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
  ContMDiffMul.boundarylessManifold LieGroup.minSmoothness_of_isRCLikeNormedField
  su2ChartedSpace su2LieGroup

/-- Explicit Milnor-basis values of `algLieDerivMetric` on `su2ParamMetric hε hβ`. -/
theorem su2Param_algLieDerivMetric_milnor {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β)
    (ξ : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)) :
    let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
      ⟨(su2ParamMetric hε.ne' hβ.ne').toRiemannianMetric⟩
    let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
    let _ :=
      LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
    have _ :=
      LieAlgebra.finiteDimensionalTangentSpaceOne (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
    let E := su2ParamMilnorBasis hε hβ
    (∀ i : Fin 3, algLieDerivMetric ξ (E i) (E i) = 0) ∧
      algLieDerivMetric ξ (E 1) (E 2) = -(2 * (1 - β ^ 2) / (ε * β)) * ⟪ξ, E 0⟫ ∧
      algLieDerivMetric ξ (E 2) (E 0) = -(2 * (ε ^ 2 - 1) / (ε * β)) * ⟪ξ, E 1⟫ ∧
      algLieDerivMetric ξ (E 0) (E 1) = -(2 * (β ^ 2 - ε ^ 2) / (ε * β)) * ⟪ξ, E 2⟫ := by
  intro _ _ _ _ E
  have hhm := su2ParamMilnorBasis_isMilnor hε hβ
  dsimp only at hhm
  exact algLieDerivMetric_milnor E hε hβ hhm ξ

private theorem su2Param_algLieDerivMetric_eq_zero {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β)
    (ξ : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2))
    (hL :
      let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
        ⟨(su2ParamMetric hε.ne' hβ.ne').toRiemannianMetric⟩
      ∀ (g : TauCeti.SU2) (a c : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)),
        ⟪mulInvariantVectorField a g, mulInvariantVectorField c g⟫ = ⟪a, c⟫)
    (hx0 :
      let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
        ⟨(su2ParamMetric hε.ne' hβ.ne').toRiemannianMetric⟩
      ⟪ξ, su2ParamMilnorBasis hε hβ 0⟫ * (1 - β ^ 2) = 0)
    (hx1 :
      let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
        ⟨(su2ParamMetric hε.ne' hβ.ne').toRiemannianMetric⟩
      ⟪ξ, su2ParamMilnorBasis hε hβ 1⟫ * (1 - ε ^ 2) = 0)
    (hx2 :
      let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
        ⟨(su2ParamMetric hε.ne' hβ.ne').toRiemannianMetric⟩
      ⟪ξ, su2ParamMilnorBasis hε hβ 2⟫ * (ε ^ 2 - β ^ 2) = 0) :
    let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
      ⟨(su2ParamMetric hε.ne' hβ.ne').toRiemannianMetric⟩
    ∀ (g : TauCeti.SU2) (a c : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)),
      TauCeti.Manifold.lieDerivMetric 𝓘(ℝ, su2ModelSpace) (mulInvariantVectorField ξ) g
        (mulInvariantVectorField a g) (mulInvariantVectorField c g) = 0 := by
  intro _ g a c
  have _ := Bundle.instIsContMDiffRiemannianBundle (su2ParamMetric hε.ne' hβ.ne')
  dsimp only at hL hx0 hx1 hx2
  let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
  let _ :=
    LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
  have _ :=
    LieAlgebra.finiteDimensionalTangentSpaceOne (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
  have hhm := su2ParamMilnorBasis_isMilnor hε hβ
  dsimp only at hhm
  have hld := lieDerivMetric_mulInvariantVectorField_eq_algLieDerivMetric hL ξ a c g
  dsimp only at hld
  exact hld.trans (algLieDerivMetric_eq_zero_of_milnor (su2ParamMilnorBasis hε hβ)
    hε hβ hhm ξ hx0 hx1 hx2 a c)

/-- Explicit Milnor-basis characterization of left-invariant Killing fields for
`su2ParamMetric hε hβ`. -/
theorem su2ParamMetric_isKillingField_mulInvariant_iff {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β)
    (ξ : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)) :
    let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
      ⟨(su2ParamMetric hε.ne' hβ.ne').toRiemannianMetric⟩
    TauCeti.Manifold.IsKillingField 𝓘(ℝ, su2ModelSpace) (mulInvariantVectorField ξ) ↔
      ⟪ξ, su2ParamMilnorBasis hε hβ 0⟫ * (1 - β ^ 2) = 0 ∧
        ⟪ξ, su2ParamMilnorBasis hε hβ 1⟫ * (1 - ε ^ 2) = 0 ∧
        ⟪ξ, su2ParamMilnorBasis hε hβ 2⟫ * (ε ^ 2 - β ^ 2) = 0 := by
  intro _
  have _ := Bundle.instIsContMDiffRiemannianBundle (su2ParamMetric hε.ne' hβ.ne')
  have hL : ∀ (g : TauCeti.SU2)
      (a c : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)),
      ⟪mulInvariantVectorField a g, mulInvariantVectorField c g⟫ = ⟪a, c⟫ :=
    su2ParamMetric_inner_mulInvariant_bundle hε.ne' hβ.ne'
  constructor
  · intro hk
    let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
    let _ :=
      LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
    have _ :=
      LieAlgebra.finiteDimensionalTangentSpaceOne (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
    let E := su2ParamMilnorBasis hε hβ
    have hmil := su2Param_algLieDerivMetric_milnor hε hβ ξ
    dsimp only at hmil
    obtain ⟨_, h12, h20, h01⟩ := hmil
    have hεβ : ε * β ≠ 0 := mul_ne_zero hε.ne' hβ.ne'
    have h2εβ : (2 : ℝ) / (ε * β) ≠ 0 := div_ne_zero two_ne_zero hεβ
    have hkill (i j : Fin 3) : algLieDerivMetric ξ (E i) (E j) = 0 := by
      have hld := lieDerivMetric_mulInvariantVectorField_eq_algLieDerivMetric hL ξ (E i) (E j) 1
      dsimp only at hld
      rw [← hld]
      have h0 := (TauCeti.Manifold.isKillingField_iff_lieDerivMetric_eq_zero.mp hk).2 1
      rw [h0]; rfl
    have c12 := hkill 1 2
    have c20 := hkill 2 0
    have c01 := hkill 0 1
    rw [h12] at c12
    rw [h20] at c20
    rw [h01] at c01
    refine ⟨?_, ?_, ?_⟩
    · have hc : (2 / (ε * β)) * (⟪ξ, E 0⟫ * (1 - β ^ 2)) = 0 := by
        linear_combination -c12
      exact (mul_eq_zero.mp hc).resolve_left h2εβ
    · have hc : (2 / (ε * β)) * (⟪ξ, E 1⟫ * (1 - ε ^ 2)) = 0 := by
        linear_combination c20
      exact (mul_eq_zero.mp hc).resolve_left h2εβ
    · have hc : (2 / (ε * β)) * (⟪ξ, E 2⟫ * (ε ^ 2 - β ^ 2)) = 0 := by
        linear_combination c01
      exact (mul_eq_zero.mp hc).resolve_left h2εβ
  · rintro ⟨hx0, hx1, hx2⟩
    have hzero := su2Param_algLieDerivMetric_eq_zero hε hβ ξ hL hx0 hx1 hx2
    dsimp only at hzero
    rw [TauCeti.Manifold.isKillingField_iff_lieDerivMetric_eq_zero]
    refine ⟨contMDiff_mulInvariantVectorField_infty _, fun g ↦ ?_⟩
    ext u v
    let a : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) :=
      mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (g⁻¹ * ·) g u
    let c : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) :=
      mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (g⁻¹ * ·) g v
    have ha : mulInvariantVectorField a g = u := TauCeti.mulInvariantVectorField_mfderiv_inv_mul u
    have hc : mulInvariantVectorField c g = v := TauCeti.mulInvariantVectorField_mfderiv_inv_mul v
    rw [← ha, ← hc]
    exact hzero g a c

/-- On `su2ParamMetric hε hβ` ($\varepsilon, \beta > 0$), any nonzero left-invariant Killing field
forces `IsBergerSphereParams ε β`. -/
theorem isBergerSphereParams_of_nonzero_leftInvariant_killing {ε β : ℝ}
    (hε : 0 < ε) (hβ : 0 < β)
    (ξ : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)) (hξ : ξ ≠ 0)
    (hk :
      let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
        ⟨(su2ParamMetric hε.ne' hβ.ne').toRiemannianMetric⟩
      TauCeti.Manifold.IsKillingField 𝓘(ℝ, su2ModelSpace) (mulInvariantVectorField ξ)) :
    IsBergerSphereParams ε β := by
  let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
    ⟨(su2ParamMetric hε.ne' hβ.ne').toRiemannianMetric⟩
  dsimp only at hk
  obtain ⟨hx0, hx1, hx2⟩ :=
    (su2ParamMetric_isKillingField_mulInvariant_iff hε hβ ξ).mp hk
  let E := su2ParamMilnorBasis hε hβ
  have hne : ⟪ξ, E 0⟫ ≠ 0 ∨ ⟪ξ, E 1⟫ ≠ 0 ∨ ⟪ξ, E 2⟫ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hξ (eq_zero_of_inner_orthonormalBasis E hall.1 hall.2.1 hall.2.2)
  rw [isBergerSphereParams_iff]
  rcases hne with c0 | c1 | c2
  · left
    have hsq : β ^ 2 = 1 ^ 2 := by
      have h := (mul_eq_zero.mp hx0).resolve_left c0
      linarith
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_right (by linarith)
  · right; left
    have hsq : ε ^ 2 = 1 ^ 2 := by
      have h := (mul_eq_zero.mp hx1).resolve_left c1
      linarith
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_right (by linarith)
  · right; right
    have hsq : ε ^ 2 = β ^ 2 := sub_eq_zero.mp ((mul_eq_zero.mp hx2).resolve_left c2)
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_right (by linarith)

private theorem su2_tangent_vec_eq_of_eq_kr
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ F' H''}
    {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]
    (V : Π x : P, TangentSpace K x) {x y : P} (h : x = y) :
    V x = V y := by
  subst h; rfl

private theorem conj_isom_factor_inj_kr
    {K P : Type*} [Group P] (ι : K → P)
    (g₀ g₁ : ContMDiffRiemannianMetric 𝓘(ℝ, su2ModelSpace) ∞ su2ModelSpace
      (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x))
    (Φ : Diffeomorph 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) TauCeti.SU2 TauCeti.SU2 ∞)
    (Ψ₀ :
      let _ : RiemannianBundle (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x) :=
        ⟨g₀.toRiemannianMetric⟩
      P →* TauCeti.Isom 𝓘(ℝ, su2ModelSpace) TauCeti.SU2)
    (Ψ :
      let _ : RiemannianBundle (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x) :=
        ⟨g₁.toRiemannianMetric⟩
      P →* TauCeti.Isom 𝓘(ℝ, su2ModelSpace) TauCeti.SU2)
    (hΨ_apply : ∀ (p : P) (x : TauCeti.SU2),
      (let _ : RiemannianBundle (fun z : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) z) :=
         ⟨g₁.toRiemannianMetric⟩
       Ψ p x) =
      Φ.symm
        ((let _ : RiemannianBundle (fun z : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) z) :=
            ⟨g₀.toRiemannianMetric⟩
          Ψ₀ p (Φ x))))
    (hinj :
      let _ : RiemannianBundle (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x) :=
        ⟨g₀.toRiemannianMetric⟩
      Function.Injective (fun k ↦ Ψ₀ (ι k))) :
    let _ : RiemannianBundle (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x) :=
      ⟨g₁.toRiemannianMetric⟩
    Function.Injective (fun k ↦ Ψ (ι k)) := by
  intro _ k₁ k₂ hk
  apply hinj
  let instRB0 : RiemannianBundle (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x) :=
    ⟨g₀.toRiemannianMetric⟩
  let _ := instRB0
  refine TauCeti.RiemannianIsometry.ext fun y ↦ Φ.symm.injective ?_
  have h1 :
      (let _ : RiemannianBundle (fun z : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) z) :=
         ⟨g₁.toRiemannianMetric⟩
       Ψ (ι k₁) (Φ.symm y)) =
      (let _ : RiemannianBundle (fun z : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) z) :=
         ⟨g₁.toRiemannianMetric⟩
       Ψ (ι k₂) (Φ.symm y)) :=
    let _ : RiemannianBundle (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x) :=
      ⟨g₁.toRiemannianMetric⟩
    DFunLike.congr_fun hk (Φ.symm y)
  have ha1 := hΨ_apply (ι k₁) (Φ.symm y)
  have ha2 := hΨ_apply (ι k₂) (Φ.symm y)
  have hc1 : Φ.symm (Ψ₀ (ι k₁) (Φ (Φ.symm y))) = Φ.symm (Ψ₀ (ι k₁) y) :=
    congrArg (fun z ↦ Φ.symm (Ψ₀ (ι k₁) z)) (Φ.apply_symm_apply y)
  have hc2 : Φ.symm (Ψ₀ (ι k₂) (Φ (Φ.symm y))) = Φ.symm (Ψ₀ (ι k₂) y) :=
    congrArg (fun z ↦ Φ.symm (Ψ₀ (ι k₂) z)) (Φ.apply_symm_apply y)
  exact hc1.symm.trans (ha1.symm.trans (h1.trans (ha2.trans hc2)))

/-- Any smooth left-invariant metric $g$ on `TauCeti.SU2` admitting a nonzero left-invariant
Killing field is a Berger sphere metric (`IsBergerSphereMetric g`) with commuting faithful
$\mathrm{SU}(2)$ and $\mathrm{U}(1)$ isometry subgroups. -/
theorem isBergerSphereMetric_of_nonzero_leftInvariant_killing
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, su2ModelSpace) ∞ su2ModelSpace
      (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x))
    (hleft : ∀ (L x : TauCeti.SU2) (v w : TangentSpace 𝓘(ℝ, su2ModelSpace) x),
      g.inner (L * x) (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (L * ·) x v)
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (L * ·) x w) = g.inner x v w)
    (X : Π x : TauCeti.SU2, TangentSpace 𝓘(ℝ, su2ModelSpace) x)
    (hX : ∀ x : TauCeti.SU2, X x = mulInvariantVectorField (X 1) x) (hX_ne : X 1 ≠ 0)
    (hkilling :
      let _ : RiemannianBundle (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x) :=
        ⟨g.toRiemannianMetric⟩
      TauCeti.Manifold.IsKillingField 𝓘(ℝ, su2ModelSpace) X) :
    IsBergerSphereMetric g ∧
      let _ : RiemannianBundle (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x) :=
        ⟨g.toRiemannianMetric⟩
      ∃ Φ : TauCeti.SU2 × Circle →* TauCeti.Isom 𝓘(ℝ, su2ModelSpace) TauCeti.SU2,
        Function.Injective (fun s : TauCeti.SU2 ↦ Φ (s, 1)) ∧
          Function.Injective (fun z : Circle ↦ Φ (1, z)) ∧
          ∀ (s : TauCeti.SU2) (z : Circle), Commute (Φ (s, 1)) (Φ (1, z)) := by
  refine Exists.elim (exists_normalForm_metric_su2 g hleft) fun ε h1 ↦
    Exists.elim h1 fun β h2 ↦ Exists.elim h2 fun c h3 ↦ Exists.elim h3 fun g₀ h4 ↦
    Exists.elim h4 fun hε0 h5 ↦ Exists.elim h5 fun hβ0 h6 ↦ ?_
  have hεβ : ε ≤ β := h6.1
  have hβ1 : β ≤ 1 := h6.2.1
  have hc0 : 0 < c := h6.2.2.1
  have hg := h6.2.2.2
  have hε1 : ε ≤ 1 := le_trans hεβ hβ1
  let Φ := TauCeti.Lie.conjDiffeomorph (I := 𝓘(ℝ, su2ModelSpace)) (n := ∞) g₀⁻¹
  let g₀M := su2ParamMetric hε0.ne' hβ0.ne'
  let Y := VectorField.mpullback 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ.symm (c • X)
  let ξ₀ : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) :=
    TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace)) g₀⁻¹ (c • X 1)
  have hY_at_phi (x : TauCeti.SU2) : Y (Φ x) = mulInvariantVectorField ξ₀ (Φ x) := by
    have hinv : mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ.symm (Φ x) (Y (Φ x)) =
        (c • X) x :=
      (Diffeomorph.mfderiv_apply_mpullback Φ.symm (by simp) (c • X) (Φ x)).trans
        (su2_tangent_vec_eq_of_eq_kr (c • X) (Φ.symm_apply_apply x))
    have hΦ_lhs : mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x ((c • X) x) = Y (Φ x) :=
      (mfderiv_diffeomorph_bijective Φ.symm (Φ x)).1
        ((Φ.mfderiv_symm_apply_mfderiv_apply (by simp) x ((c • X) x)).trans hinv.symm)
    have hcX : (c • X) x = mulInvariantVectorField (c • X 1) x := by
      have h1 : (c • X) x = c • mulInvariantVectorField (X 1) x := congrArg (c • ·) (hX x)
      exact h1.trans (congrFun (mulInvariantVectorField_smul c (X 1)) x).symm
    have hΦ_rhs : mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x ((c • X) x) =
        mulInvariantVectorField ξ₀ (Φ x) := by
      rw [hcX]
      exact su2_mfderiv_conjDiffeomorph_mulInvariant g₀⁻¹ x (c • X 1)
    exact hΦ_lhs.symm.trans hΦ_rhs
  have hY_eq : Y = mulInvariantVectorField ξ₀ := by
    ext y
    have hy := hY_at_phi (Φ.symm y)
    exact (su2_tangent_vec_eq_of_eq_kr Y (Φ.apply_symm_apply y)).symm.trans
      (hy.trans (su2_tangent_vec_eq_of_eq_kr (mulInvariantVectorField ξ₀) (Φ.apply_symm_apply y)))
  have hY_kill :
      let _ : RiemannianBundle (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x) :=
        ⟨g₀M.toRiemannianMetric⟩
      TauCeti.Manifold.IsKillingField 𝓘(ℝ, su2ModelSpace) (mulInvariantVectorField ξ₀) := by
    have hk := (isKillingField_pullback_iff g₀M g hc0 Φ hg X).mp hkilling
    simpa only [Y, hY_eq] using hk
  have hξ₀_ne : ξ₀ ≠ 0 := by
    intro h0
    have hcX0 : c • X 1 = 0 := by
      have hid := TauCeti.Lie.adjointContinuousLinearMap_mul
        (I := 𝓘(ℝ, su2ModelSpace)) g₀ g₀⁻¹
      have h1 := congrArg
        (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace)) g₀) h0
      rw [map_zero, ← ContinuousLinearMap.comp_apply, ← hid, mul_inv_cancel,
        TauCeti.Lie.adjointContinuousLinearMap_one, ContinuousLinearMap.id_apply] at h1
      exact h1
    exact hX_ne ((smul_eq_zero.mp hcX0).resolve_left hc0.ne')
  have hberger := isBergerSphereParams_of_nonzero_leftInvariant_killing hε0 hβ0 ξ₀ hξ₀_ne hY_kill
  refine ⟨IsBergerSphereMetric.of_inner_eq_const_mul_pullback hc0 Φ hg
    (IsBergerSphereMetric.of_params hε0 hε1 hβ0 hβ1 hberger), ?_⟩
  obtain ⟨Ψ₀, hΨ₀_su2, hΨ₀_u1, _⟩ := exists_su2U1Isom_of_isBergerSphereParams hε0 hβ0 hberger
  obtain ⟨Ψ, hΨ_apply, _⟩ :=
    (let _ : RiemannianBundle (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x) :=
       ⟨g₀M.toRiemannianMetric⟩
     exists_isomGroup_conj_of_homothety_pullback g₀M g Φ hg Ψ₀)
  refine ⟨Ψ,
    conj_isom_factor_inj_kr (fun s : TauCeti.SU2 ↦ (s, 1)) g₀M g Φ Ψ₀ Ψ hΨ_apply hΨ₀_su2,
    conj_isom_factor_inj_kr (fun z : Circle ↦ (1, z)) g₀M g Φ Ψ₀ Ψ hΨ_apply hΨ₀_u1,
    fun s z ↦ (by simp [Commute, SemiconjBy] : Commute (s, (1 : Circle)) (1, z)).map Ψ⟩

end KillingRigidity

end Papers.arxiv_2409_00910
