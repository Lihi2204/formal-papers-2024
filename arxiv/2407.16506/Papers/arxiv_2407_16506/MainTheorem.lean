module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Boucetta, "Kenmotsu Lie groups",
   arXiv:2407.16506, https://arxiv.org/abs/2407.16506. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Contact.AlmostContactMetric
public import PaperLib.Geometry.MetricLieGroup.Milnor
public import PaperLib.Geometry.Riemannian.CurvatureDecomposition
public import Papers.arxiv_2407_16506.Defs
public import Papers.arxiv_2407_16506.ModelGroup

import PaperLib.Geometry.MetricLieGroup.SolvableIntegration
import Papers.arxiv_2407_16506.KenmotsuAlgebra
import TauCeti.Geometry.Lie.Functor
import TauCeti.Geometry.Manifold.Riemannian.LieGroup.LeftInvariant
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity

/-!
# Classification and Einstein Property of Kenmotsu Lie Groups

Formalizes the main theorem of Mohamed Boucetta, *"Kenmotsu Lie groups"* (`arXiv:2407.16506`):
every connected, simply-connected Kenmotsu Lie group `(G, h, φ, ξ)` of dimension `2n + 1` is
isomorphic as a Kenmotsu Lie group to a model group `(G_λ, h₀, φ₀, ξ₀)` for some `λ : Fin n → ℝ`,
and every Kenmotsu Lie group of dimension `2n + 1` is Einstein with Ricci curvature `Ric = -2n h`
— proved 100% under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
- `exists_finrank_eq_two_mul_add_one_of_isKenmotsuLieGroup`: every finite-dimensional Kenmotsu
  Lie group has odd dimension `2n + 1`.
- `kenmotsuLieGroup_ricciTensor_eq`: the Levi-Civita Ricci tensor of any `(2n + 1)`-dimensional
  Kenmotsu Lie group satisfies `Ric_g(u, v) = (-2n) ⟪u, v⟫`.
- `kenmotsuLieGroup_isEinstein`: every finite-dimensional Kenmotsu Lie group is Einstein.
- `exists_isKenmotsuLieGroupIso_model`: classification of connected, simply-connected
  `(2n + 1)`-dimensional Kenmotsu Lie groups via global integration into `G_λ`.
- `main_theorem`: the full statement of Theorem `\label{main}` combining the isomorphism to
  `KenmotsuModelGroup lam` with the Einstein identity `Ric = -2n h`.
- `nonempty_witness_main_theorem`: joint non-vacuity witness showing all hypotheses of
  `main_theorem` hold on the non-abelian `3`-dimensional model `KenmotsuModelGroup (fun _ ↦ 1)`.

## Source correspondence
Formalizes Theorem `\label{main}` (`main.tex`, lines 270–275 and
proof at lines 392–398):
- `exists_isKenmotsuLieGroupIso_model`, `kenmotsuLieGroup_ricciTensor_eq`,
  `kenmotsuLieGroup_isEinstein`, and `main_theorem`.

## Formalization Notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_16506

open Bundle CovariantDerivative Manifold VectorField
open scoped ContDiff Manifold RealInnerProductSpace

section PrivateHelpers

private def kenmotsuIdxEquiv (n : ℕ) : Option (Fin n × Fin 2) ≃ Unit ⊕ Fin n ⊕ Fin n where
  toFun
    | none => Sum.inl ()
    | some (j, k) => if k = 0 then Sum.inr (Sum.inl j) else Sum.inr (Sum.inr j)
  invFun
    | Sum.inl () => none
    | Sum.inr (Sum.inl j) => some (j, 0)
    | Sum.inr (Sum.inr j) => some (j, 1)
  left_inv i := by
    rcases i with _ | ⟨j, k⟩
    · rfl
    · fin_cases k <;> rfl
  right_inv s := by
    rcases s with ⟨⟩ | j | j <;> rfl

@[simp]
private theorem kenmotsuIdxEquiv_none (n : ℕ) :
    kenmotsuIdxEquiv n none = Sum.inl () := rfl

@[simp]
private theorem kenmotsuIdxEquiv_zero {n : ℕ} (j : Fin n) :
    kenmotsuIdxEquiv n (some (j, 0)) = Sum.inr (Sum.inl j) := rfl

@[simp]
private theorem kenmotsuIdxEquiv_one {n : ℕ} (j : Fin n) :
    kenmotsuIdxEquiv n (some (j, 1)) = Sum.inr (Sum.inr j) := rfl

@[simp]
private theorem kenmotsuIdxEquiv_symm_inl (n : ℕ) :
    (kenmotsuIdxEquiv n).symm (Sum.inl ()) = none := rfl

@[simp]
private theorem kenmotsuIdxEquiv_symm_inr_inl {n : ℕ} (j : Fin n) :
    (kenmotsuIdxEquiv n).symm (Sum.inr (Sum.inl j)) = some (j, 0) := rfl

@[simp]
private theorem kenmotsuIdxEquiv_symm_inr_inr {n : ℕ} (j : Fin n) :
    (kenmotsuIdxEquiv n).symm (Sum.inr (Sum.inr j)) = some (j, 1) := rfl

private def tangentSpaceLinearEquivModel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (x : M) :
    TangentSpace I x ≃ₗ[ℝ] E where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end PrivateHelpers

/-! ### Odd Dimension, Ricci Tensor, and Einstein Property -/

section RicciAndEinstein

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [RiemannianBundle (fun g : G ↦ TangentSpace I g)]
  [IsContMDiffRiemannianBundle I ∞ E (fun g : G ↦ TangentSpace I g)]

/-- Every finite-dimensional Kenmotsu Lie group has odd dimension `2 * n + 1`. -/
theorem exists_finrank_eq_two_mul_add_one_of_isKenmotsuLieGroup
    {S : TauCeti.Manifold.AlmostContactMetricStructure I G} (hK : IsKenmotsuLieGroup S) :
    ∃ n : ℕ, Module.finrank ℝ E = 2 * n + 1 := by
  let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
  let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
  have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := I) (G := G)
  obtain ⟨n, hn⟩ := exists_finrank_eq_two_mul_add_one hK.isKenmotsuLieAlgebra
  refine ⟨n, ?_⟩
  exact ((tangentSpaceLinearEquivModel I (1 : G)).finrank_eq).symm.trans hn

variable [T2Space G]

/-- Every `(2n + 1)`-dimensional Kenmotsu Lie group has Ricci curvature `Ric = (-2n) h`. -/
theorem kenmotsuLieGroup_ricciTensor_eq
    {n : ℕ} {S : TauCeti.Manifold.AlmostContactMetricStructure I G}
    (hK : IsKenmotsuLieGroup S) (hdim : Module.finrank ℝ E = 2 * n + 1)
    (g : G) (u v : TangentSpace I g) :
    (CovariantDerivative.leviCivitaConnection I G).ricciTensor g u v =
      (-2 * (n : ℝ)) * ⟪u, v⟫ := by
  let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
  let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
  have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := I) (G := G)
  obtain ⟨a, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq u
  obtain ⟨b, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq v
  have hcov : (CovariantDerivative.leviCivitaConnection I G).IsLeviCivitaConnection :=
    isLeviCivitaConnection_leviCivitaConnection I (M := G)
  have hdim1 : Module.finrank ℝ (TangentSpace I (1 : G)) = 2 * n + 1 :=
    (tangentSpaceLinearEquivModel I (1 : G)).finrank_eq.trans hdim
  rw [hcov.ricciTensor_mulInvariantVectorField_eq_metricRicci
      hK.leftInvariant.metric_leftInvariant.inner_mulInvariantVectorField a b g,
    metricRicci_eq_neg_two_mul_finrank hK.isKenmotsuLieAlgebra hdim1 a b,
    hK.leftInvariant.metric_leftInvariant.inner_mulInvariantVectorField g a b]

/-- Every finite-dimensional Kenmotsu Lie group is an Einstein Riemannian manifold. -/
theorem kenmotsuLieGroup_isEinstein
    {S : TauCeti.Manifold.AlmostContactMetricStructure I G} (hK : IsKenmotsuLieGroup S) :
    (CovariantDerivative.leviCivitaConnection I G).IsEinstein := by
  obtain ⟨n, hdim⟩ := exists_finrank_eq_two_mul_add_one_of_isKenmotsuLieGroup hK
  rw [CovariantDerivative.isEinstein_iff]
  intro g
  have hdim_g : 1 ≤ Module.finrank ℝ (TangentSpace I g) := by
    rw [(tangentSpaceLinearEquivModel I g).finrank_eq, hdim]
    omega
  rw [CovariantDerivative.isEinsteinAt_iff_exists_ricciTensor_eq_smul _ g hdim_g]
  refine ⟨-2 * (n : ℝ), ?_⟩
  ext u v
  simp only [LinearMap.smul_apply, smul_eq_mul, innerₗ_apply_apply]
  exact kenmotsuLieGroup_ricciTensor_eq hK hdim g u v

end RicciAndEinstein

/-! ### Global Classification via Integration into `KenmotsuModelGroup` -/

section Classification

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [SimplyConnectedSpace G]
  [RiemannianBundle (fun g : G ↦ TangentSpace I g)]
  [IsContMDiffRiemannianBundle I ∞ E (fun g : G ↦ TangentSpace I g)]

private def modelSemidirectLieHom {n : ℕ} (lam : Fin n → ℝ) :
    GroupLieAlgebra 𝓘(ℝ, ModelSpace n) (KenmotsuModelGroup lam) →ₗ⁅ℝ⁆
      GroupLieAlgebra 𝓘(ℝ, EuclideanSpace ℂ (Fin n) × ℝ)
        (TauCeti.SemidirectProdR (modelDerivCLM lam)) :=
  { toLinearMap :=
      ((modelToSemidirectMonoidMorphism lam).toMonoidHom.groupLieAlgebraMap
        𝓘(ℝ, ModelSpace n) 𝓘(ℝ, EuclideanSpace ℂ (Fin n) × ℝ)).toLinearMap
    map_lie' := fun {x y} ↦
      (modelToSemidirectMonoidMorphism lam).groupLieAlgebraMap_lie x y }

private theorem modelSemidirectLieHom_apply {n : ℕ} (lam : Fin n → ℝ)
    (v : GroupLieAlgebra 𝓘(ℝ, ModelSpace n) (KenmotsuModelGroup lam)) :
    modelSemidirectLieHom lam v =
      mfderiv 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, EuclideanSpace ℂ (Fin n) × ℝ)
        (modelToSemidirectDiffeomorph lam) 1 v := by
  let f := modelToSemidirectDiffeomorph lam
  have hmap : modelSemidirectLieHom lam v =
      ((modelToSemidirectMonoidMorphism lam).toMonoidHom.groupLieAlgebraMap
        𝓘(ℝ, ModelSpace n) 𝓘(ℝ, EuclideanSpace ℂ (Fin n) × ℝ)) v := rfl
  rw [hmap, MonoidHom.groupLieAlgebraMap_apply]
  have hcoe : ⇑(modelToSemidirectMonoidMorphism lam).toMonoidHom = ⇑f :=
    coe_modelToSemidirectMonoidMorphism lam
  have hcongr : ∀ (φ : KenmotsuModelGroup lam → TauCeti.SemidirectProdR (modelDerivCLM lam)),
      φ = ⇑f →
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℂ (Fin n) × ℝ) (φ 1)
          (mfderiv 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, EuclideanSpace ℂ (Fin n) × ℝ) φ 1 v) :
          GroupLieAlgebra 𝓘(ℝ, EuclideanSpace ℂ (Fin n) × ℝ)
            (TauCeti.SemidirectProdR (modelDerivCLM lam))) =
        mfderiv 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, EuclideanSpace ℂ (Fin n) × ℝ) f 1 v := by
    rintro _ rfl
    rfl
  exact hcongr (⇑(modelToSemidirectMonoidMorphism lam).toMonoidHom) hcoe

private theorem modelSemidirectLieHom_bijective {n : ℕ} (lam : Fin n → ℝ) :
    Function.Bijective (modelSemidirectLieHom lam) := by
  let f := modelToSemidirectDiffeomorph lam
  have h1 : f (1 : KenmotsuModelGroup lam) = 1 := by
    rw [← coe_modelToSemidirectMonoidMorphism lam]
    exact (modelToSemidirectMonoidMorphism lam).map_one'
  let inv : GroupLieAlgebra 𝓘(ℝ, EuclideanSpace ℂ (Fin n) × ℝ)
      (TauCeti.SemidirectProdR (modelDerivCLM lam)) →
      GroupLieAlgebra 𝓘(ℝ, ModelSpace n) (KenmotsuModelGroup lam) :=
    fun w ↦ mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin n) × ℝ) 𝓘(ℝ, ModelSpace n) f.symm 1 w
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, fun v ↦ ?_, fun w ↦ ?_⟩
  · rw [modelSemidirectLieHom_apply lam v]
    have hcomp : (f.symm : _ → _) ∘ (f : _ → _) = id := funext f.symm_apply_apply
    have hderiv := mfderiv_comp_apply_of_eq
      (I := 𝓘(ℝ, ModelSpace n)) (I' := 𝓘(ℝ, EuclideanSpace ℂ (Fin n) × ℝ))
      (I'' := 𝓘(ℝ, ModelSpace n)) (1 : KenmotsuModelGroup lam)
      (f.symm.mdifferentiable (by simp) 1) (f.mdifferentiable (by simp) 1) h1 v
    rw [hcomp, mfderiv_id] at hderiv
    exact hderiv.symm
  · rw [modelSemidirectLieHom_apply lam (inv w)]
    have hcomp : (f : _ → _) ∘ (f.symm : _ → _) = id := funext f.apply_symm_apply
    have h1s : f.symm (1 : TauCeti.SemidirectProdR (modelDerivCLM lam)) = 1 := by
      apply f.injective
      change f (f.symm 1) = f 1
      rw [f.apply_symm_apply, h1]
    have hderiv := mfderiv_comp_apply_of_eq
      (I := 𝓘(ℝ, EuclideanSpace ℂ (Fin n) × ℝ)) (I' := 𝓘(ℝ, ModelSpace n))
      (I'' := 𝓘(ℝ, EuclideanSpace ℂ (Fin n) × ℝ))
      (1 : TauCeti.SemidirectProdR (modelDerivCLM lam))
      (f.mdifferentiable (by simp) 1) (f.symm.mdifferentiable (by simp) 1) h1s w
    rw [hcomp, mfderiv_id] at hderiv
    exact hderiv.symm

/-- Any connected and simply-connected `(2n + 1)`-dimensional Kenmotsu Lie group `(G, S)` is
isomorphic as a Kenmotsu Lie group to `(KenmotsuModelGroup lam, modelAlmostContactMetric lam)`
for some parameter vector `lam : Fin n → ℝ`. -/
theorem exists_isKenmotsuLieGroupIso_model
    {n : ℕ} {S : TauCeti.Manifold.AlmostContactMetricStructure I G}
    (hK : IsKenmotsuLieGroup S) (hdim : Module.finrank ℝ E = 2 * n + 1) :
    ∃ (lam : Fin n → ℝ) (Φ : Diffeomorph I 𝓘(ℝ, ModelSpace n) G (KenmotsuModelGroup lam) ∞),
      IsKenmotsuLieGroupIso S (modelAlmostContactMetric lam) Φ := by
  let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
  let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
  have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := I) (G := G)
  have hdim1 : Module.finrank ℝ (TangentSpace I (1 : G)) = 2 * n + 1 :=
    (tangentSpaceLinearEquivModel I (1 : G)).finrank_eq.trans hdim
  obtain ⟨lam, b, hb_none, hb_phi, hb_horiz, hb_xi_e, hb_xi_f⟩ :=
    exists_kenmotsu_basis hK.isKenmotsuLieAlgebra hdim1
  let b' : OrthonormalBasis (Unit ⊕ Fin n ⊕ Fin n) ℝ (TangentSpace I (1 : G)) :=
    b.reindex (kenmotsuIdxEquiv n)
  let bM := modelOrthonormalBasis lam
  let ψIso : TangentSpace I (1 : G) ≃ₗᵢ[ℝ]
      TangentSpace 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam) :=
    b'.equiv bM (Equiv.refl _)
  have hψ_b' (s : Unit ⊕ Fin n ⊕ Fin n) : ψIso (b' s) = bM s := by
    simp [ψIso]
  have hb'_e0 (u : Unit) : b' (Sum.inl u) = S.ξ 1 := by
    cases u
    simp only [b', OrthonormalBasis.reindex_apply, kenmotsuIdxEquiv_symm_inl, hb_none]
  have hb'_ej (j : Fin n) : b' (Sum.inr (Sum.inl j)) = b (some (j, 0)) := by
    simp only [b', OrthonormalBasis.reindex_apply, kenmotsuIdxEquiv_symm_inr_inl]
  have hb'_fj (j : Fin n) : b' (Sum.inr (Sum.inr j)) = b (some (j, 1)) := by
    simp only [b', OrthonormalBasis.reindex_apply, kenmotsuIdxEquiv_symm_inr_inr]
  have hψ_e0 : ψIso (S.ξ 1) = modelE0 lam := by
    rw [← hb'_e0 (), hψ_b']
    exact modelOrthonormalBasis_e0 lam
  have hψ_ej (j : Fin n) : ψIso (b (some (j, 0))) = modelEj lam j := by
    rw [← hb'_ej j, hψ_b']
    exact modelOrthonormalBasis_ej lam j
  have hψ_fj (j : Fin n) : ψIso (b (some (j, 1))) = modelFj lam j := by
    rw [← hb'_fj j, hψ_b']
    exact modelOrthonormalBasis_fj lam j
  have hψ_phi_basis (s : Unit ⊕ Fin n ⊕ Fin n) :
      ψIso (S.φ 1 (b' s)) = (modelAlmostContactMetric lam).φ 1 (ψIso (b' s)) := by
    rcases s with u | j | j
    · rw [hb'_e0 u, S.φ_ξ, map_zero, hψ_e0, modelAlmostContactMetric_φ_modelE0]
    · rw [hb'_ej j, ← (hb_phi j).1, hψ_fj, hψ_ej, modelAlmostContactMetric_φ_modelEj]
    · rw [hb'_fj j, (hb_phi j).2, map_neg, hψ_ej, hψ_fj, modelAlmostContactMetric_φ_modelFj]
  have hψ_phi (u : TangentSpace I (1 : G)) :
      ψIso (S.φ 1 u) = (modelAlmostContactMetric lam).φ 1 (ψIso u) := by
    rw [← b'.sum_repr' u]
    simp only [map_sum, map_smul, hψ_phi_basis]
  have hψ_lie_basis (s t : Unit ⊕ Fin n ⊕ Fin n) :
      ψIso ⁅(b' s : GroupLieAlgebra I G), (b' t : GroupLieAlgebra I G)⁆ =
        ⁅(ψIso (b' s) : GroupLieAlgebra 𝓘(ℝ, ModelSpace n) (KenmotsuModelGroup lam)),
          ψIso (b' t)⁆ := by
    rcases s with u | j | j <;> rcases t with v | k | k
    · rw [hb'_e0 u, lie_self, lie_self, map_zero]
    · rw [hb'_e0 u, hb'_ej k, hb_xi_e k, map_sub, map_neg, map_smul, hψ_e0, hψ_ej, hψ_fj,
        bracket_modelE0_modelEj]
    · rw [hb'_e0 u, hb'_fj k, hb_xi_f k, map_add, map_neg, map_smul, hψ_e0, hψ_ej, hψ_fj,
        bracket_modelE0_modelFj]
    · rw [hb'_ej j, hb'_e0 v, ← lie_skew (b (some (j, 0))) (S.ξ 1),
        ← lie_skew (ψIso (b (some (j, 0)))) (ψIso (S.ξ 1)), map_neg, hb_xi_e j, map_sub,
        map_neg, map_smul, hψ_e0, hψ_ej, hψ_fj, bracket_modelE0_modelEj]
    · rw [hb'_ej j, hb'_ej k, (hb_horiz j k).1, map_zero, hψ_ej, hψ_ej, bracket_modelEj_modelEj]
    · rw [hb'_ej j, hb'_fj k, (hb_horiz j k).2.2, map_zero, hψ_ej, hψ_fj,
        bracket_modelEj_modelFj]
    · rw [hb'_fj j, hb'_e0 v, ← lie_skew (b (some (j, 1))) (S.ξ 1),
        ← lie_skew (ψIso (b (some (j, 1)))) (ψIso (S.ξ 1)), map_neg, hb_xi_f j, map_add,
        map_neg, map_smul, hψ_e0, hψ_ej, hψ_fj, bracket_modelE0_modelFj]
    · rw [hb'_fj j, hb'_ej k, ← lie_skew (b (some (j, 1))) (b (some (k, 0))),
        (hb_horiz k j).2.2, neg_zero, map_zero, hψ_fj, hψ_ej,
        ← lie_skew (modelFj lam j) (modelEj lam k), bracket_modelEj_modelFj, neg_zero]
    · rw [hb'_fj j, hb'_fj k, (hb_horiz j k).2.1, map_zero, hψ_fj, hψ_fj,
        bracket_modelFj_modelFj]
  let ψLie : GroupLieAlgebra I G →ₗ⁅ℝ⁆
      GroupLieAlgebra 𝓘(ℝ, ModelSpace n) (KenmotsuModelGroup lam) :=
    { toLinearMap := ψIso.toLinearEquiv.toLinearMap
      map_lie' := fun {u v} ↦ by
        change ψIso ⁅u, v⁆ = ⁅ψIso u, ψIso v⁆
        conv_lhs => rw [← b'.sum_repr' u, ← b'.sum_repr' v]
        conv_rhs => rw [← b'.sum_repr' u, ← b'.sum_repr' v]
        simp only [sum_lie, lie_sum, smul_lie, lie_smul, map_sum, map_smul, hψ_lie_basis] }
  let Ψ : GroupLieAlgebra I G →ₗ⁅ℝ⁆
      GroupLieAlgebra 𝓘(ℝ, EuclideanSpace ℂ (Fin n) × ℝ)
        (TauCeti.SemidirectProdR (modelDerivCLM lam)) :=
    (modelSemidirectLieHom lam).comp ψLie
  have hΨ_bij : Function.Bijective Ψ :=
    (modelSemidirectLieHom_bijective lam).comp ψIso.bijective
  obtain ⟨Φ₀, hΦ₀_mul, hΦ₀_deriv, _⟩ :=
    LieGroup.existsUnique_diffeomorph_semidirectProdR (I := I) (G := G) Ψ hΨ_bij
  let f := modelToSemidirectDiffeomorph lam
  let Φ : Diffeomorph I 𝓘(ℝ, ModelSpace n) G (KenmotsuModelGroup lam) ∞ := Φ₀.trans f.symm
  have hΦ_mul (g h : G) : Φ (g * h) = Φ g * Φ h := by
    change f.symm (Φ₀ (g * h)) = f.symm (Φ₀ g) * f.symm (Φ₀ h)
    apply f.injective
    change f (f.symm (Φ₀ (g * h))) = f (f.symm (Φ₀ g) * f.symm (Φ₀ h))
    rw [f.apply_symm_apply, modelToSemidirectDiffeomorph_mul, f.apply_symm_apply,
      f.apply_symm_apply, hΦ₀_mul g h]
  have hΦ₀_one : Φ₀ 1 = 1 :=
    mul_left_cancel (a := Φ₀ 1) (by rw [← hΦ₀_mul 1 1, mul_one, mul_one])
  have hf_one : f (1 : KenmotsuModelGroup lam) = 1 := by
    rw [← coe_modelToSemidirectMonoidMorphism lam]
    exact (modelToSemidirectMonoidMorphism lam).map_one'
  have hΦ_one : Φ (1 : G) = 1 :=
    mul_left_cancel (a := Φ 1) (by rw [← hΦ_mul 1 1, mul_one, mul_one])
  have hΦ_deriv (v : TangentSpace I (1 : G)) :
      mfderiv I 𝓘(ℝ, ModelSpace n) Φ 1 v = ψIso v := by
    have hcomp :
        mfderiv I 𝓘(ℝ, ModelSpace n) Φ 1 v =
          mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin n) × ℝ) 𝓘(ℝ, ModelSpace n) f.symm (Φ₀ 1)
            (mfderiv I 𝓘(ℝ, EuclideanSpace ℂ (Fin n) × ℝ) Φ₀ 1 v) := by
      rw [Diffeomorph.coe_trans, mfderiv_comp (1 : G)
        (f.symm.mdifferentiable (by simp) (Φ₀ 1)) (Φ₀.mdifferentiable (by simp) 1)]
      rfl
    have hψ_eq : (Ψ v : GroupLieAlgebra 𝓘(ℝ, EuclideanSpace ℂ (Fin n) × ℝ)
          (TauCeti.SemidirectProdR (modelDerivCLM lam))) =
        mfderiv 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, EuclideanSpace ℂ (Fin n) × ℝ) f 1 (ψIso v) := by
      change modelSemidirectLieHom lam (ψLie v) = _
      exact modelSemidirectLieHom_apply lam (ψIso v)
    rw [hcomp, hΦ₀_deriv v, hψ_eq]
    have hleft :
        mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin n) × ℝ) 𝓘(ℝ, ModelSpace n) f.symm 1
          (mfderiv 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, EuclideanSpace ℂ (Fin n) × ℝ) f 1 (ψIso v)) =
          ψIso v := by
      have hid : (f.symm : _ → _) ∘ (f : _ → _) = id := funext f.symm_apply_apply
      have hderiv := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, ModelSpace n))
        (I' := 𝓘(ℝ, EuclideanSpace ℂ (Fin n) × ℝ)) (I'' := 𝓘(ℝ, ModelSpace n))
        (1 : KenmotsuModelGroup lam)
        (f.symm.mdifferentiable (by simp) 1) (f.mdifferentiable (by simp) 1) hf_one (ψIso v)
      rw [hid, mfderiv_id] at hderiv
      exact hderiv.symm
    have hcongr : ∀ p : TauCeti.SemidirectProdR (modelDerivCLM lam), p = 1 →
        mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin n) × ℝ) 𝓘(ℝ, ModelSpace n) f.symm p
          (mfderiv 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, EuclideanSpace ℂ (Fin n) × ℝ) f 1 (ψIso v)) =
          ψIso v := by
      rintro _ rfl
      exact hleft
    exact hcongr (Φ₀ 1) hΦ₀_one
  refine ⟨lam, Φ, isKenmotsuLieGroupIso_of_one hK.leftInvariant
    (isLeftInvariantAlmostContactMetric_model lam) Φ hΦ_mul ?_ ?_ ?_⟩
  · intro u v
    have hinner_eq : ∀ {x y : KenmotsuModelGroup lam} (hxy : x = y)
        (a a' b b' : ModelSpace n), a = a' → b = b' →
        @inner ℝ (TangentSpace 𝓘(ℝ, ModelSpace n) x) _ a b =
          @inner ℝ (TangentSpace 𝓘(ℝ, ModelSpace n) y) _ a' b' := by
      rintro x y rfl a a' b b' rfl rfl
      rfl
    exact (hinner_eq hΦ_one _ _ _ _ (hΦ_deriv u) (hΦ_deriv v)).trans (ψIso.inner_map_map u v)
  · rw [hΦ_deriv (S.ξ 1), hψ_e0, modelAlmostContactMetric_ξ, mulInvariantVectorField_one]
  · intro u
    rw [hΦ_deriv (S.φ 1 u), hΦ_deriv u, hψ_phi u]

/-- **Main Theorem** (Theorem `\label{main}`): Every connected and simply-connected Kenmotsu Lie
group `(G, h, φ, ξ)` of dimension `2n + 1` is isomorphic as a Kenmotsu Lie group to the model
`(KenmotsuModelGroup lam, modelAlmostContactMetric lam)` for some `lam : Fin n → ℝ`. Moreover,
`(G, h)` is Einstein and its Ricci curvature satisfies `Ric = -2n h`. -/
theorem main_theorem
    {n : ℕ} {S : TauCeti.Manifold.AlmostContactMetricStructure I G}
    (hK : IsKenmotsuLieGroup S) (hdim : Module.finrank ℝ E = 2 * n + 1) :
    (∃ (lam : Fin n → ℝ) (Φ : Diffeomorph I 𝓘(ℝ, ModelSpace n) G (KenmotsuModelGroup lam) ∞),
        IsKenmotsuLieGroupIso S (modelAlmostContactMetric lam) Φ) ∧
      (CovariantDerivative.leviCivitaConnection I G).IsEinstein ∧
      (∀ (g : G) (u v : TangentSpace I g),
        (CovariantDerivative.leviCivitaConnection I G).ricciTensor g u v =
          (-2 * (n : ℝ)) * ⟪u, v⟫) :=
  ⟨exists_isKenmotsuLieGroupIso_model hK hdim, kenmotsuLieGroup_isEinstein hK,
    kenmotsuLieGroup_ricciTensor_eq hK hdim⟩

end Classification

/-! ### Joint Non-Vacuity Witness on a Non-Abelian 3D Kenmotsu Lie Group -/

section NonVacuity

/-- Joint non-vacuity witness for `main_theorem`: the `3`-dimensional model Lie group
`KenmotsuModelGroup (fun _ : Fin 1 ↦ (1 : ℝ))` is connected, simply connected, non-abelian, and
carries the canonical left-invariant Kenmotsu structure `modelAlmostContactMetric`, which
satisfies all hypotheses of `main_theorem`, is Einstein, and has negative Ricci curvature
`Ric = -2 h₀` on unit tangent vectors. -/
theorem nonempty_witness_main_theorem :
    let lam : Fin 1 → ℝ := fun _ ↦ 1
    let G := KenmotsuModelGroup lam
    let S := modelAlmostContactMetric lam
    IsKenmotsuLieGroup S ∧
      Module.finrank ℝ (ModelSpace 1) = 2 * 1 + 1 ∧
      (∃ x y : G, x * y ≠ y * x) ∧
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ModelSpace 1) G).IsEinstein ∧
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ModelSpace 1) G).ricciTensor
        (1 : G) (modelE0 lam) (modelE0 lam) = -2 := by
  intro lam G S
  refine ⟨isKenmotsuLieGroup_model lam, finrank_modelSpace 1, ?_,
    kenmotsuLieGroup_isEinstein (isKenmotsuLieGroup_model lam), ?_⟩
  · refine ⟨KenmotsuModelGroup.mk 1 0, KenmotsuModelGroup.mk 0 (EuclideanSpace.single 0 1), ?_⟩
    intro heq
    have hz := congrArg (fun p : G ↦ (p.coordZ 0).re) heq
    dsimp only at hz
    rw [KenmotsuModelGroup.coordZ_mul, KenmotsuModelGroup.coordZ_mul, KenmotsuModelGroup.coordT_mk,
      KenmotsuModelGroup.coordT_mk, KenmotsuModelGroup.coordZ_mk, KenmotsuModelGroup.coordZ_mk]
      at hz
    simp only [PiLp.zero_apply, zero_add, add_zero, PiLp.single_apply, ↓reduceIte,
      Complex.ofReal_one, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero,
      mul_one, one_mul, Complex.one_re] at hz
    have hexp :
        (Complex.exp (-(1 : ℂ) * (1 + Complex.I * ((lam 0 : ℝ) : ℂ)))).re =
          Real.exp (-1) * Real.cos 1 := by
      have hlam0 : lam 0 = 1 := rfl
      have h : -(1 : ℂ) * (1 + Complex.I * ((lam 0 : ℝ) : ℂ)) =
          ((-1 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I := by
        rw [hlam0]
        push_cast
        ring
      rw [h, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin]
      simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero, Real.cos_neg]
    rw [hexp] at hz
    have hlt : Real.exp (-1) * Real.cos 1 < 1 := by
      have hexp1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      have hcos1 : Real.cos 1 ≤ 1 := Real.cos_le_one 1
      nlinarith [Real.exp_pos (-1 : ℝ)]
    linarith
  · rw [kenmotsuLieGroup_ricciTensor_eq (isKenmotsuLieGroup_model lam) (finrank_modelSpace 1)
      (1 : G) (modelE0 lam) (modelE0 lam), inner_modelE0_modelE0 lam]
    ring

end NonVacuity

end Papers.arxiv_2407_16506
