module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Bahuaud, Sharmila Gunasekaran, Hari K
   Kunduri, Eric Woolgar, "Extreme 5-dimensional black holes with SU(2)-symmetric horizons",
   arXiv:2409.00910 (v2), https://arxiv.org/abs/2409.00910. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import TauCeti.Geometry.Lie.Subgroup.Differential
public import TauCeti.Geometry.Lie.Subgroup.SpecialUnitary
public import TauCeti.Geometry.Manifold.Algebra.LieGroup
public import TauCeti.Geometry.Manifold.Riemannian.LieGroup.LeftInvariant
public import TauCeti.RepresentationTheory.SU2.ConjugacyClasses
public import TauCeti.RepresentationTheory.SU2.LieAlgebra

/-!
# Smooth Lie Group Structure, Pauli Frame, and Two-Parameter Metric on $\mathrm{SU}(2)$

This module equips `TauCeti.SU2` with its smooth Lie group structure, constructs the canonical
Pauli left-invariant frame $\{\sigma_1, \sigma_2, \sigma_3\}$ obeying $[\sigma_i, \sigma_{i+1}] =
2\sigma_{i+2}$, and defines the normalized two-parameter left-invariant metric family
`\label{eq2.1}`.

## Main declarations

* `Papers.arxiv_2409_00910.su2ChartedSpace`, `Papers.arxiv_2409_00910.su2LieGroup`,
  `Papers.arxiv_2409_00910.su2_connectedSpace`: smooth Lie group and connectedness structure on
  `TauCeti.SU2`.
* `Papers.arxiv_2409_00910.su2PauliTangentEquiv`, `Papers.arxiv_2409_00910.su2PauliBasis`:
  canonical linear equivalence $\mathbb{R}^3 \simeq T_1\mathrm{SU}(2)$ satisfying
  $[\sigma_i, \sigma_{i+1}] = 2\sigma_{i+2}$ and intertwining $\mathrm{Ad}_g$ with
  `TauCeti.SU2.toSO3 g`.
* `Papers.arxiv_2409_00910.su2ParamBilin`, `Papers.arxiv_2409_00910.su2ParamMetric`:
  normalized left-invariant metric $\gamma = \varepsilon^2 \sigma^1 \otimes \sigma^1 +
  \beta^2 \sigma^2 \otimes \sigma^2 + \sigma^3 \otimes \sigma^3$.

## Source correspondence

In `main.tex` (`arXiv:2409.00910v2`):
* Section 2.1 (`\label{eq2.1}`, lines 147–153): `su2PauliTangentEquiv`, `su2PauliBasis`,
  `su2ParamBilin`, `su2ParamMetric`.

## Formalization Notes

None.
-/

public section

open Bundle Manifold Matrix VectorField
open scoped ContDiff InnerProductSpace Manifold Matrix.Norms.Operator RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2409_00910

section SU2SmoothStructure

attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedAlgebra Matrix.linftyOpContinuousStar
  ContMDiffMul.boundarylessManifold LieGroup.minSmoothness_of_isRCLikeNormedField

private abbrev AmbientGL2 := (Matrix (Fin 2) (Fin 2) ℂ)ˣ

/-- Ambient model space for `TauCeti.SU2`: the Lie subalgebra $\mathfrak{su}(2)$ inside the
left-invariant derivations of $\mathrm{GL}_2(\mathbb{C})$. -/
abbrev su2ModelSpace : Type :=
  (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ))
    (TauCeti.GLSpecialUnitary (Fin 2) ℂ : Subgroup (Matrix (Fin 2) (Fin 2) ℂ)ˣ)).toSubmodule

/-- Continuous group isomorphism identifying `TauCeti.SU2` with
`TauCeti.GLSpecialUnitary (Fin 2) ℂ`. -/
def su2GLEquiv :
    TauCeti.SU2 ≃ₜ*
      (TauCeti.GLSpecialUnitary (Fin 2) ℂ : Subgroup (Matrix (Fin 2) (Fin 2) ℂ)ˣ) where
  toFun g :=
    ⟨Unitary.toUnits (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup g),
      TauCeti.GLSpecialUnitary.mem_iff_mem_specialUnitaryGroup.mpr g.2⟩
  invFun u :=
    ⟨(u.1 : Matrix (Fin 2) (Fin 2) ℂ),
      TauCeti.GLSpecialUnitary.mem_iff_mem_specialUnitaryGroup.mp u.2⟩
  left_inv g := Subtype.ext rfl
  right_inv u := Subtype.ext (Units.ext rfl)
  map_mul' g₁ g₂ := Subtype.ext (Units.ext rfl)
  continuous_toFun := by
    refine continuous_induced_rng.mpr ?_
    exact Unitary.continuous_toUnits.comp
      (continuous_inclusion Matrix.specialUnitaryGroup_le_unitaryGroup)
  continuous_invFun := by
    refine continuous_induced_rng.mpr ?_
    exact Units.continuous_val.comp continuous_subtype_val

/-- Embedded Lie subgroup structure on `TauCeti.GLSpecialUnitary (Fin 2) ℂ` from Cartan's closed
subgroup theorem. -/
def su2EmbeddedData :
    TauCeti.Lie.EmbeddedLieSubgroupData 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
      (TauCeti.GLSpecialUnitary (Fin 2) ℂ : Subgroup (Matrix (Fin 2) (Fin 2) ℂ)ˣ)
      su2ModelSpace :=
  TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed
    (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)) (TauCeti.isClosed_GLSpecialUnitary (Fin 2) ℂ)

/-- Smooth manifold charts on `TauCeti.SU2` pulled back from
`TauCeti.GLSpecialUnitary (Fin 2) ℂ`. -/
@[expose, instance_reducible]
def su2ChartedSpace : ChartedSpace su2ModelSpace TauCeti.SU2 :=
  let _ : ChartedSpace su2ModelSpace
      (TauCeti.GLSpecialUnitary (Fin 2) ℂ : Subgroup (Matrix (Fin 2) (Fin 2) ℂ)ˣ) :=
    su2EmbeddedData.chartedSpace
  su2GLEquiv.toHomeomorph.pullbackChartedSpace

/-- Smooth Lie group structure on `TauCeti.SU2`. -/
theorem su2LieGroup :
    let _ := su2ChartedSpace
    LieGroup 𝓘(ℝ, su2ModelSpace) ∞ TauCeti.SU2 := by
  let _ : ChartedSpace su2ModelSpace
      (TauCeti.GLSpecialUnitary (Fin 2) ℂ : Subgroup (Matrix (Fin 2) (Fin 2) ℂ)ˣ) :=
    su2EmbeddedData.chartedSpace
  let _ : LieGroup 𝓘(ℝ, su2ModelSpace) ∞
      (TauCeti.GLSpecialUnitary (Fin 2) ℂ : Subgroup (Matrix (Fin 2) (Fin 2) ℂ)ˣ) :=
    su2EmbeddedData.lieGroup
  exact su2GLEquiv.lieGroup_pullbackChartedSpace

/-- `TauCeti.SU2` is path-connected: every $g \in \mathrm{SU}(2)$ is conjugate to
$\mathrm{diag}(e^{i\theta}, e^{-i\theta})$, which connects to $1$ via
$t \mapsto u^{-1}\,\mathrm{diag}(e^{it\theta}, e^{-it\theta})\,u$. -/
theorem su2_pathConnectedSpace : PathConnectedSpace TauCeti.SU2 := by
  refine pathConnectedSpace_iff_univ.mpr ⟨1, Set.mem_univ _, fun g _ ↦ ?_⟩
  obtain ⟨θ, u, hu⟩ := TauCeti.SU2.exists_isConj_torusExp g
  refine ⟨{ toFun := fun t : unitInterval ↦
              (u : TauCeti.SU2)⁻¹ * TauCeti.SU2.torusExp ((t : ℝ) * θ) * u
            continuous_toFun :=
              (continuous_const.mul
                (TauCeti.SU2.continuous_torusExp.comp
                  (continuous_subtype_val.mul continuous_const))).mul continuous_const
            source' := by simp [TauCeti.SU2.torusExp_zero]
            target' := by
              have h1 : TauCeti.SU2.torusExp θ * (u : TauCeti.SU2) = u * g :=
                (SemiconjBy.eq hu).symm
              calc
                (u : TauCeti.SU2)⁻¹ * TauCeti.SU2.torusExp (((1 : unitInterval) : ℝ) * θ) * u
                  = (u : TauCeti.SU2)⁻¹ * (TauCeti.SU2.torusExp θ * u) := by
                      rw [Set.Icc.coe_one, one_mul, mul_assoc]
                _ = (u : TauCeti.SU2)⁻¹ * (u * g) := by rw [h1]
                _ = g := inv_mul_cancel_left (u : TauCeti.SU2) g },
    fun _ ↦ Set.mem_univ _⟩

/-- `TauCeti.SU2` is connected. -/
theorem su2_connectedSpace : ConnectedSpace TauCeti.SU2 :=
  su2_pathConnectedSpace.connectedSpace

attribute [local instance] su2ChartedSpace su2LieGroup

private abbrev glSubSU2ChartedSpace :
    ChartedSpace su2ModelSpace
      (TauCeti.GLSpecialUnitary (Fin 2) ℂ : Subgroup (Matrix (Fin 2) (Fin 2) ℂ)ˣ) :=
  su2EmbeddedData.chartedSpace

private theorem glSubSU2LieGroup :
    let _ := glSubSU2ChartedSpace
    LieGroup 𝓘(ℝ, su2ModelSpace) ∞
      (TauCeti.GLSpecialUnitary (Fin 2) ℂ : Subgroup (Matrix (Fin 2) (Fin 2) ℂ)ˣ) :=
  su2EmbeddedData.lieGroup

attribute [local instance] glSubSU2ChartedSpace glSubSU2LieGroup

private def su2GLDiffeomorph :
    Diffeomorph 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) TauCeti.SU2
      (TauCeti.GLSpecialUnitary (Fin 2) ℂ : Subgroup (Matrix (Fin 2) (Fin 2) ℂ)ˣ) ∞ :=
  su2GLEquiv.toHomeomorph.pullbackDiffeomorph 𝓘(ℝ, su2ModelSpace) ∞

private def su2GLMorph :
    ContMDiffMonoidMorphism 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) ∞ TauCeti.SU2
      (TauCeti.GLSpecialUnitary (Fin 2) ℂ : Subgroup (Matrix (Fin 2) (Fin 2) ℂ)ˣ) where
  toMonoidHom := su2GLEquiv.toMulEquiv.toMonoidHom
  contMDiff_toFun := by
    have hcoe : (su2GLDiffeomorph : TauCeti.SU2 → _) = fun x ↦ su2GLEquiv x := by
      dsimp only [su2GLDiffeomorph]
      rw [Homeomorph.coe_pullbackDiffeomorph]
      rfl
    change ContMDiff 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) ∞
      (fun x : TauCeti.SU2 ↦ su2GLEquiv x)
    rw [← hcoe]
    exact su2GLDiffeomorph.contMDiff

private theorem su2GLMorph_isLocalDiffeomorphAt_one :
    IsLocalDiffeomorphAt 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) ∞ su2GLMorph 1 := by
  have h : (su2GLMorph : TauCeti.SU2 → _) = su2GLDiffeomorph := by
    dsimp only [su2GLDiffeomorph]
    rw [Homeomorph.coe_pullbackDiffeomorph]
    rfl
  rw [h]
  exact su2GLDiffeomorph.isLocalDiffeomorph 1

/-- Canonical Lie algebra equivalence between the native tangent Lie algebra $T_1\mathrm{SU}(2)$
and the ambient special unitary Lie subalgebra $\mathfrak{su}(2)$. -/
def su2TangentLieEquiv :
    GroupLieAlgebra 𝓘(ℝ, su2ModelSpace) TauCeti.SU2 ≃ₗ⁅ℝ⁆
      TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ))
        (TauCeti.GLSpecialUnitary (Fin 2) ℂ : Subgroup (Matrix (Fin 2) (Fin 2) ℂ)ˣ) :=
  ((leftInvariantDerivationLieEquivGroupLieAlgebra
      (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
      (ContMDiffMul.isInteriorPoint (n := ∞) (by simp) 1)).symm.trans
    (TauCeti.Lie.lieEquivOfIsLocalDiffeomorphAt su2GLMorph
      su2GLMorph_isLocalDiffeomorphAt_one)).trans
    su2EmbeddedData.lieEquivLieSubalgebraOfSubgroup

/-- Canonical Pauli coordinate isomorphism $\mathbb{R}^3 \simeq T_1\mathrm{SU}(2)$, sending
the standard basis vectors to $\{\sigma_1, \sigma_2, \sigma_3\}$ obeying
$[\sigma_i, \sigma_{i+1}] = 2\sigma_{i+2}$. -/
def su2PauliTangentEquiv :
    (Fin 3 → ℝ) ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) :=
  (LinearEquiv.neg ℝ).trans
    ((TauCeti.SU2.pauliLieAlgebraEquiv).trans su2TangentLieEquiv.symm.toLinearEquiv)

/-- In Pauli coordinates on $T_1\mathrm{SU}(2)$, the Lie bracket is $+2$ times the cross product
in $\mathbb{R}^3$, matching $[\sigma_i, \sigma_{i+1}] = 2\sigma_{i+2}$. -/
theorem su2PauliTangentEquiv_bracket (x y : Fin 3 → ℝ) :
    ⁅su2PauliTangentEquiv x, su2PauliTangentEquiv y⁆ =
      su2PauliTangentEquiv ((2 : ℝ) • (x ⨯₃ y)) := by
  have h1 :
      su2TangentLieEquiv ⁅su2PauliTangentEquiv x, su2PauliTangentEquiv y⁆ =
        su2TangentLieEquiv (su2PauliTangentEquiv ((2 : ℝ) • (x ⨯₃ y))) := by
    rw [LieEquiv.map_lie]
    dsimp only [su2PauliTangentEquiv, LinearEquiv.trans_apply, LinearEquiv.neg_apply,
      LieEquiv.coe_toLinearEquiv]
    rw [su2TangentLieEquiv.apply_symm_apply, su2TangentLieEquiv.apply_symm_apply,
      su2TangentLieEquiv.apply_symm_apply, TauCeti.SU2.lie_pauliLieAlgebraEquiv]
    congr 1
    ext i
    fin_cases i <;> (simp [cross_apply]; ring)
  exact su2TangentLieEquiv.injective h1

private theorem su2GLMorph_lieMap_eq (ξ : GroupLieAlgebra 𝓘(ℝ, su2ModelSpace) TauCeti.SU2) :
    lieMap su2GLMorph
        ((leftInvariantDerivationLieEquivGroupLieAlgebra
          (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
          (ContMDiffMul.isInteriorPoint (n := ∞) (by simp) 1)).symm ξ) =
      (leftInvariantDerivationLieEquivGroupLieAlgebra
        (I := 𝓘(ℝ, su2ModelSpace))
        (G := (TauCeti.GLSpecialUnitary (Fin 2) ℂ : Subgroup (Matrix (Fin 2) (Fin 2) ℂ)ˣ))
        (ContMDiffMul.isInteriorPoint (n := ∞) (by simp) 1)).symm
        (su2GLMorph.toMonoidHom.groupLieAlgebraMap
          𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) ξ) := by
  let eGL := leftInvariantDerivationLieEquivGroupLieAlgebra
    (I := 𝓘(ℝ, su2ModelSpace))
    (G := (TauCeti.GLSpecialUnitary (Fin 2) ℂ : Subgroup (Matrix (Fin 2) (Fin 2) ℂ)ˣ))
    (ContMDiffMul.isInteriorPoint (n := ∞) (by simp) 1)
  apply eGL.injective
  change eGL (lieMap su2GLMorph _) = eGL (eGL.symm _)
  rw [leftInvariantDerivationLieEquivGroupLieAlgebra_lieMap, LieEquiv.apply_symm_apply,
    LieEquiv.apply_symm_apply, MonoidHom.groupLieAlgebraMap_apply]
  have hmf :
      mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (su2GLMorph : TauCeti.SU2 → _) 1 =
        mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace)
          (su2GLMorph.toMonoidHom : TauCeti.SU2 → _) 1 :=
    mfderiv_congr (funext fun _ ↦ rfl)
  exact DFunLike.congr_fun hmf ξ

private theorem su2TangentLieEquiv_coe (ξ : GroupLieAlgebra 𝓘(ℝ, su2ModelSpace) TauCeti.SU2) :
    (su2TangentLieEquiv ξ : LeftInvariantDerivation 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) AmbientGL2) =
      lieMap su2EmbeddedData.subtypeVal
        ((leftInvariantDerivationLieEquivGroupLieAlgebra
          (I := 𝓘(ℝ, su2ModelSpace))
          (G := (TauCeti.GLSpecialUnitary (Fin 2) ℂ : Subgroup (Matrix (Fin 2) (Fin 2) ℂ)ˣ))
          (ContMDiffMul.isInteriorPoint (n := ∞) (by simp) 1)).symm
          (su2GLMorph.toMonoidHom.groupLieAlgebraMap
            𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) ξ)) := by
  dsimp only [su2TangentLieEquiv, LieEquiv.trans_apply]
  rw [su2EmbeddedData.lieEquivLieSubalgebraOfSubgroup_apply,
    TauCeti.Lie.EmbeddedLieSubgroupData.lieMapSubtypeVal_apply,
    TauCeti.Lie.lieEquivOfIsLocalDiffeomorphAt_apply, su2GLMorph_lieMap_eq]

private theorem su2TangentLieEquiv_eAmb (ξ : GroupLieAlgebra 𝓘(ℝ, su2ModelSpace) TauCeti.SU2) :
    leftInvariantDerivationLieEquivGroupLieAlgebra
        (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)) (G := AmbientGL2)
        (ContMDiffMul.isInteriorPoint (n := ∞) (by simp) (1 : AmbientGL2))
        (su2TangentLieEquiv ξ :
          LeftInvariantDerivation 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) AmbientGL2) =
      su2EmbeddedData.subtypeVal.toMonoidHom.groupLieAlgebraMap
        𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
        (su2GLMorph.toMonoidHom.groupLieAlgebraMap
          𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) ξ) := by
  rw [su2TangentLieEquiv_coe, leftInvariantDerivationLieEquivGroupLieAlgebra_lieMap,
    LieEquiv.apply_symm_apply]
  have hmf :
      mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
        (su2EmbeddedData.subtypeVal :
          (TauCeti.GLSpecialUnitary (Fin 2) ℂ : Subgroup (Matrix (Fin 2) (Fin 2) ℂ)ˣ) →
            AmbientGL2) 1 =
      mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
        (su2EmbeddedData.subtypeVal.toMonoidHom :
          (TauCeti.GLSpecialUnitary (Fin 2) ℂ : Subgroup (Matrix (Fin 2) (Fin 2) ℂ)ˣ) →
            AmbientGL2) 1 :=
    mfderiv_congr (funext fun _ ↦ rfl)
  exact (DFunLike.congr_fun hmf _).trans (MonoidHom.groupLieAlgebraMap_apply
    (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)) su2EmbeddedData.subtypeVal.toMonoidHom
    𝓘(ℝ, su2ModelSpace) _).symm

private theorem su2AmbMap_adjoint (g : TauCeti.SU2)
    (ξ : GroupLieAlgebra 𝓘(ℝ, su2ModelSpace) TauCeti.SU2) :
    su2EmbeddedData.subtypeVal.toMonoidHom.groupLieAlgebraMap
        𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
        (su2GLMorph.toMonoidHom.groupLieAlgebraMap 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace)
          (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace)) g ξ)) =
      TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ))
          (Unitary.toUnits (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup g))
        (su2EmbeddedData.subtypeVal.toMonoidHom.groupLieAlgebraMap
          𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
          (su2GLMorph.toMonoidHom.groupLieAlgebraMap
            𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) ξ)) := by
  rw [MonoidHom.groupLieAlgebraMap_adjointContinuousLinearMap
    (I := 𝓘(ℝ, su2ModelSpace)) (J := 𝓘(ℝ, su2ModelSpace)) su2GLMorph.toMonoidHom g ξ]
  have hsub : su2EmbeddedData.subtypeVal (su2GLEquiv g) =
      Unitary.toUnits (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup g) := by
    rw [su2EmbeddedData.subtypeVal_apply]
    rfl
  rw [← hsub]
  exact MonoidHom.groupLieAlgebraMap_adjointContinuousLinearMap
    (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)) (J := 𝓘(ℝ, su2ModelSpace))
    su2EmbeddedData.subtypeVal.toMonoidHom (su2GLEquiv g) _

/-- The adjoint action $\mathrm{Ad}_g$ on $T_1\mathrm{SU}(2)$ corresponds in Pauli coordinates to
the rotation `TauCeti.SU2.toSO3 g` on $\mathbb{R}^3$. -/
theorem su2PauliTangentEquiv_adjoint (g : TauCeti.SU2) (x : Fin 3 → ℝ) :
    TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace)) g
        (su2PauliTangentEquiv x) =
      su2PauliTangentEquiv ((TauCeti.SU2.toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) := by
  let eAmb := leftInvariantDerivationLieEquivGroupLieAlgebra
    (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)) (G := AmbientGL2)
    (ContMDiffMul.isInteriorPoint (n := ∞) (by simp) (1 : AmbientGL2))
  have hpauli (z : Fin 3 → ℝ) :
      (su2TangentLieEquiv (su2PauliTangentEquiv z) :
        LeftInvariantDerivation 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) AmbientGL2) =
        (TauCeti.SU2.pauliLieAlgebraEquiv (-z)).1 := by
    dsimp only [su2PauliTangentEquiv, LinearEquiv.trans_apply, LinearEquiv.neg_apply,
      LieEquiv.coe_toLinearEquiv]
    rw [su2TangentLieEquiv.apply_symm_apply]
    rfl
  apply su2TangentLieEquiv.injective
  apply Subtype.ext
  apply eAmb.injective
  change eAmb (su2TangentLieEquiv _).1 = eAmb (su2TangentLieEquiv _).1
  rw [su2TangentLieEquiv_eAmb, su2AmbMap_adjoint, ← su2TangentLieEquiv_eAmb,
    hpauli x, hpauli ((TauCeti.SU2.toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x),
    ← TauCeti.Lie.tangentAd_apply, ← TauCeti.Lie.leftInvariantDerivationLieEquivGroupLieAlgebra_Ad,
    TauCeti.SU2.Ad_pauliLieAlgebraEquiv, Matrix.mulVec_neg]

/-- The Pauli basis $\{\sigma_1, \sigma_2, \sigma_3\}$ of $T_1\mathrm{SU}(2)$. -/
def su2PauliBasis :
    Module.Basis (Fin 3) ℝ (TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)) :=
  (Pi.basisFun ℝ (Fin 3)).map su2PauliTangentEquiv

@[simp]
theorem su2PauliBasis_apply (i : Fin 3) :
    su2PauliBasis i = su2PauliTangentEquiv (Pi.single i 1) := by
  simp [su2PauliBasis, Pi.basisFun_apply]

theorem su2PauliBasis_lie_zero_one :
    ⁅su2PauliBasis 0, su2PauliBasis 1⁆ = (2 : ℝ) • su2PauliBasis 2 := by
  rw [su2PauliBasis_apply, su2PauliBasis_apply, su2PauliBasis_apply, su2PauliTangentEquiv_bracket,
    ← su2PauliTangentEquiv.map_smul]
  refine congrArg su2PauliTangentEquiv ?_
  ext i
  fin_cases i <;> simp [cross_apply]

theorem su2PauliBasis_lie_one_two :
    ⁅su2PauliBasis 1, su2PauliBasis 2⁆ = (2 : ℝ) • su2PauliBasis 0 := by
  rw [su2PauliBasis_apply, su2PauliBasis_apply, su2PauliBasis_apply, su2PauliTangentEquiv_bracket,
    ← su2PauliTangentEquiv.map_smul]
  refine congrArg su2PauliTangentEquiv ?_
  ext i
  fin_cases i <;> simp [cross_apply]

theorem su2PauliBasis_lie_two_zero :
    ⁅su2PauliBasis 2, su2PauliBasis 0⁆ = (2 : ℝ) • su2PauliBasis 1 := by
  rw [su2PauliBasis_apply, su2PauliBasis_apply, su2PauliBasis_apply, su2PauliTangentEquiv_bracket,
    ← su2PauliTangentEquiv.map_smul]
  refine congrArg su2PauliTangentEquiv ?_
  ext i
  fin_cases i <;> simp [cross_apply]

/-- Dimension of `TauCeti.SU2`: `finrank ℝ (T_1 SU(2)) = 3`. -/
theorem su2_finrank :
    Module.finrank ℝ (TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)) = 3 :=
  su2PauliTangentEquiv.symm.finrank_eq.trans (Module.finrank_fin_fun ℝ)

end SU2SmoothStructure

section ParamMetric

attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedAlgebra Matrix.linftyOpContinuousStar
  ContMDiffMul.boundarylessManifold LieGroup.minSmoothness_of_isRCLikeNormedField
  su2ChartedSpace su2LieGroup

/-- Normalized inner product on $T_1\mathrm{SU}(2)$ corresponding to
$\gamma = \varepsilon^2 \sigma^1 \otimes \sigma^1 + \beta^2 \sigma^2 \otimes \sigma^2 +
\sigma^3 \otimes \sigma^3$. -/
def su2ParamBilin (ε β : ℝ) :
    TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) →L[ℝ]
      TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) →L[ℝ] ℝ :=
  let B := LinearMap.mk₂ ℝ
    (fun u v ↦
      let x := su2PauliTangentEquiv.symm u
      let y := su2PauliTangentEquiv.symm v
      ε ^ 2 * (x 0 * y 0) + β ^ 2 * (x 1 * y 1) + x 2 * y 2)
    (fun u₁ u₂ v ↦ by simp only [map_add, Pi.add_apply]; ring)
    (fun c u v ↦ by simp only [map_smul, Pi.smul_apply, smul_eq_mul]; ring)
    (fun u v₁ v₂ ↦ by simp only [map_add, Pi.add_apply]; ring)
    (fun c u v ↦ by simp only [map_smul, Pi.smul_apply, smul_eq_mul]; ring)
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ (B u).toContinuousLinearMap
      map_add' := fun u₁ u₂ ↦ ContinuousLinearMap.ext fun v ↦ by
        simp [LinearMap.coe_toContinuousLinearMap']
      map_smul' := fun c u ↦ ContinuousLinearMap.ext fun v ↦ by
        simp [LinearMap.coe_toContinuousLinearMap'] }

@[simp]
theorem su2ParamBilin_apply (ε β : ℝ)
    (u v : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)) :
    su2ParamBilin ε β u v =
      ε ^ 2 * (su2PauliTangentEquiv.symm u 0 * su2PauliTangentEquiv.symm v 0) +
        β ^ 2 * (su2PauliTangentEquiv.symm u 1 * su2PauliTangentEquiv.symm v 1) +
        su2PauliTangentEquiv.symm u 2 * su2PauliTangentEquiv.symm v 2 :=
  (rfl)

theorem su2ParamBilin_symm (ε β : ℝ)
    (u v : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)) :
    su2ParamBilin ε β u v = su2ParamBilin ε β v u := by
  simp only [su2ParamBilin_apply]
  ring

theorem su2ParamBilin_pos {ε β : ℝ} (hε : ε ≠ 0) (hβ : β ≠ 0)
    (u : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)) (hu : u ≠ 0) :
    0 < su2ParamBilin ε β u u := by
  rw [su2ParamBilin_apply]
  set x := su2PauliTangentEquiv.symm u
  have hx : x ≠ 0 := (map_ne_zero_iff _ su2PauliTangentEquiv.symm.injective).mpr hu
  have h0 : 0 ≤ ε ^ 2 * (x 0 * x 0) := mul_nonneg (sq_nonneg ε) (mul_self_nonneg (x 0))
  have h1 : 0 ≤ β ^ 2 * (x 1 * x 1) := mul_nonneg (sq_nonneg β) (mul_self_nonneg (x 1))
  have h2 : 0 ≤ x 2 * x 2 := mul_self_nonneg (x 2)
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hx
    ext i
    fin_cases i <;> simp [hall]
  rcases hne with hx0 | hx1 | hx2
  · have hp : 0 < ε ^ 2 * (x 0 * x 0) :=
      mul_pos (sq_pos_of_ne_zero hε) (mul_self_pos.mpr hx0)
    linarith
  · have hp : 0 < β ^ 2 * (x 1 * x 1) :=
      mul_pos (sq_pos_of_ne_zero hβ) (mul_self_pos.mpr hx1)
    linarith
  · have hp : 0 < x 2 * x 2 := mul_self_pos.mpr hx2
    linarith

/-- Normalized two-parameter left-invariant Riemannian metric on `TauCeti.SU2`:
$\gamma = \varepsilon^2 \sigma^1 \otimes \sigma^1 + \beta^2 \sigma^2 \otimes \sigma^2 +
\sigma^3 \otimes \sigma^3$. -/
def su2ParamMetric {ε β : ℝ} (hε : ε ≠ 0) (hβ : β ≠ 0) :
    ContMDiffRiemannianMetric 𝓘(ℝ, su2ModelSpace) ∞ su2ModelSpace
      (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
  TauCeti.leftInvariantMetric (n := ∞) (m := ∞) le_rfl (su2ParamBilin ε β)
    (su2ParamBilin_symm ε β) (su2ParamBilin_pos hε hβ)

theorem su2ParamMetric_inner_one {ε β : ℝ} (hε : ε ≠ 0) (hβ : β ≠ 0) :
    (su2ParamMetric hε hβ).inner 1 = su2ParamBilin ε β :=
  TauCeti.leftInvariantMetric_inner_one (n := ∞) (m := ∞) le_rfl (su2ParamBilin ε β)
    (su2ParamBilin_symm ε β) (su2ParamBilin_pos hε hβ)

theorem su2ParamMetric_inner_mulInvariant {ε β : ℝ} (hε : ε ≠ 0) (hβ : β ≠ 0)
    (g : TauCeti.SU2)
    (a c : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)) :
    (su2ParamMetric hε hβ).inner g (mulInvariantVectorField a g) (mulInvariantVectorField c g) =
      su2ParamBilin ε β a c :=
  TauCeti.leftInvariantMetric_inner_mulInvariantVectorField (n := ∞) (m := ∞) le_rfl
    (su2ParamBilin ε β) (su2ParamBilin_symm ε β) (su2ParamBilin_pos hε hβ) g a c

theorem su2ParamMetric_inner_mfderiv_mul_left {ε β : ℝ} (hε : ε ≠ 0) (hβ : β ≠ 0)
    (g x : TauCeti.SU2) (v w : TangentSpace 𝓘(ℝ, su2ModelSpace) x) :
    (su2ParamMetric hε hβ).inner (g * x)
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (g * ·) x v)
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (g * ·) x w) =
      (su2ParamMetric hε hβ).inner x v w :=
  TauCeti.leftInvariantMetric_inner_mfderiv_mul_left (n := ∞) (m := ∞) le_rfl (su2ParamBilin ε β)
    (su2ParamBilin_symm ε β) (su2ParamBilin_pos hε hβ) g x v w

theorem su2ParamMetric_inner_mfderiv_mul_right {ε β : ℝ} (hε : ε ≠ 0) (hβ : β ≠ 0)
    (had : ∀ (g : TauCeti.SU2) (a c : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)),
      su2ParamBilin ε β (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace)) g a)
        (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, su2ModelSpace)) g c) =
      su2ParamBilin ε β a c)
    (g x : TauCeti.SU2) (v w : TangentSpace 𝓘(ℝ, su2ModelSpace) x) :
    (su2ParamMetric hε hβ).inner (x * g)
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (· * g) x v)
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (· * g) x w) =
      (su2ParamMetric hε hβ).inner x v w :=
  TauCeti.leftInvariantMetric_inner_mfderiv_mul_right (n := ∞) (m := ∞) le_rfl
    (su2ParamBilin ε β) (su2ParamBilin_symm ε β) (su2ParamBilin_pos hε hβ) had g x v w

theorem su2ParamMetric_inner_mulInvariant_bundle {ε β : ℝ} (hε : ε ≠ 0) (hβ : β ≠ 0) :
    let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
      ⟨(su2ParamMetric hε hβ).toRiemannianMetric⟩
    ∀ (g : TauCeti.SU2) (a c : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)),
      ⟪mulInvariantVectorField a g, mulInvariantVectorField c g⟫ = ⟪a, c⟫ :=
  TauCeti.inner_mulInvariantVectorField_leftInvariantMetric (n := ∞) (m := ∞) le_rfl
    (su2ParamBilin ε β) (su2ParamBilin_symm ε β) (su2ParamBilin_pos hε hβ)

end ParamMetric

end Papers.arxiv_2409_00910
