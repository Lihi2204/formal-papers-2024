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

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2409_00910.SU2Berger

import Papers.arxiv_2409_00910.HomothetyTransfer
import TauCeti.Geometry.Manifold.Riemannian.Isometry.LeviCivita

/-!
# Non-Berger and Non-Isometry Obstructions on $\mathrm{SU}(2)$

This module formalizes the geometric non-isometry and non-Berger theorems of Section 2.1
(`main.tex:201`) and Section 3.2 (`main.tex:530`) of `arXiv:2409.00910v2`:
1. `not_isBergerSphereMetric_of_pairwise_distinct_ricci`: left-invariant metrics with pairwise
   distinct Ricci eigenvalues cannot be homothetically isometric to any Berger sphere metric.
2. `ricciEigenvalues_of_sum_sq_eq_one`, `not_isBergerSphereMetric_of_sum_sq_eq_one_ne`, and
   `not_isometric_half_berger_of_sum_sq_eq_one_ne` (`main.tex:201`): metrics in the
   $\beta^2 = 1 - \varepsilon^2$ family all share Ricci eigenvalues $(0, 0, 8)$, yet when
   $\varepsilon \ne \beta$ they are not Berger spheres and are not isometric to the Berger sphere
   $\varepsilon^2 = \beta^2 = 1/2$.

## Main declarations

* `Papers.arxiv_2409_00910.not_isBergerSphereMetric_of_pairwise_distinct_ricci`
* `Papers.arxiv_2409_00910.ricciEigenvalues_of_sum_sq_eq_one`
* `Papers.arxiv_2409_00910.not_isBergerSphereMetric_of_sum_sq_eq_one_ne`
* `Papers.arxiv_2409_00910.not_isometric_half_berger_of_sum_sq_eq_one_ne`

## Source correspondence

In `main.tex` (`arXiv:2409.00910v2`):
* Section 2.1 (`line 201`): `ricciEigenvalues_of_sum_sq_eq_one`,
  `not_isBergerSphereMetric_of_sum_sq_eq_one_ne`,
  `not_isometric_half_berger_of_sum_sq_eq_one_ne`.
* Section 3.2 (`line 530`): `not_isBergerSphereMetric_of_pairwise_distinct_ricci`.

## Formalization Notes

None.
-/

public section

open Bundle CovariantDerivative Manifold Matrix VectorField
open scoped ContDiff InnerProductSpace Manifold Matrix.Norms.Operator RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2409_00910

section NonBergerObstructions

attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedAlgebra Matrix.linftyOpContinuousStar
  ContMDiffMul.boundarylessManifold LieGroup.minSmoothness_of_isRCLikeNormedField
  su2ChartedSpace su2LieGroup

private theorem su2_tangent_bin_eq
    (f : ∀ x : TauCeti.SU2, TangentSpace 𝓘(ℝ, su2ModelSpace) x →
      TangentSpace 𝓘(ℝ, su2ModelSpace) x → ℝ)
    {x₁ x₂ : TauCeti.SU2} (hx : x₁ = x₂)
    {a₁ : TangentSpace 𝓘(ℝ, su2ModelSpace) x₁} {a₂ : TangentSpace 𝓘(ℝ, su2ModelSpace) x₂}
    (ha : HEq a₁ a₂)
    {b₁ : TangentSpace 𝓘(ℝ, su2ModelSpace) x₁} {b₂ : TangentSpace 𝓘(ℝ, su2ModelSpace) x₂}
    (hb : HEq b₁ b₂) :
    f x₁ a₁ b₁ = f x₂ a₂ b₂ := by
  subst hx
  rw [eq_of_heq ha, eq_of_heq hb]

private theorem su2_tangent_vec_eq_of_eq
    (V : Π x : TauCeti.SU2, TangentSpace 𝓘(ℝ, su2ModelSpace) x)
    {x y : TauCeti.SU2} (h : x = y) :
    V x = V y := by
  subst h; rfl

private noncomputable def ricciOf
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, su2ModelSpace) ∞ su2ModelSpace
      (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x))
    (x : TauCeti.SU2) (u v : TangentSpace 𝓘(ℝ, su2ModelSpace) x) : ℝ :=
  let _ : RiemannianBundle (fun z : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) z) :=
    ⟨g.toRiemannianMetric⟩
  have _ := Bundle.instIsContMDiffRiemannianBundle g
  (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, su2ModelSpace) TauCeti.SU2).ricciTensor x u v

private theorem ricciTensor_eq_of_inner_eq_const_mul_pullback
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace H' N] [IsManifold J ∞ N]
    (g₀ : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y))
    (g₁ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (Φ : M ≃ₘ^∞⟮I, J⟯ N)
    (hg : ∀ (x : M) (u v : TangentSpace I x),
      g₁.inner x u v = c * g₀.inner (Φ x) (mfderiv I J Φ x u) (mfderiv I J Φ x v))
    (x : M) (u v : TangentSpace I x) :
    (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₁.toRiemannianMetric⟩
     have _ := Bundle.instIsContMDiffRiemannianBundle g₁
     (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v) =
    (let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g₀.toRiemannianMetric⟩
     have _ := Bundle.instIsContMDiffRiemannianBundle g₀
     (CovariantDerivative.leviCivitaConnection J N).ricciTensor (Φ x)
       (mfderiv I J Φ x u) (mfderiv I J Φ x v)) := by
  have hinv : ∀ z : M, (mfderiv I J Φ z).IsInvertible := fun _ ↦ Φ.isInvertible_mfderiv (by simp)
  let gpull := g₀.pullback Φ (Φ.contMDiff.of_le (by simp)) (fun z ↦ (hinv z).injective)
  have hgp_eq : ∀ (z : M) (a b : TangentSpace I z), g₁.inner z a b = c * gpull.inner z a b :=
    fun z a b ↦ by
      rw [hg z a b, g₀.pullback_inner Φ (Φ.contMDiff.of_le (by simp))
        (fun w ↦ (hinv w).injective) z a b]
  let instRBpull : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨gpull.toRiemannianMetric⟩
  let instCBpull := Bundle.instIsContMDiffRiemannianBundle gpull
  let instRBN : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g₀.toRiemannianMetric⟩
  let instCBN := Bundle.instIsContMDiffRiemannianBundle g₀
  have hΦ_iso :
      let _ := instRBpull
      let _ := instRBN
      TauCeti.IsLocalRiemannianIsometry I J (Φ : M → N) :=
    let _ := instRBpull
    let _ := instRBN
    Bundle.ContMDiffRiemannianMetric.isLocalRiemannianIsometry_pullback_of_isInvertible g₀
      (Φ.contMDiff.of_le (by simp)) hinv
  have h1 := ricciTensor_eq_of_inner_eq_const_mul gpull g₁ hc hgp_eq x u v
  have h2 :=
    (let _ := instRBpull; let _ := instCBpull; let _ := instRBN; let _ := instCBN
     hΦ_iso.ricciTensor_mfderiv x u v)
  dsimp only at h1 h2 ⊢
  exact h1.trans h2.symm

private theorem ricciOf_eq_of_inner_eq_const_mul_pullback
    (g₀ g₁ : ContMDiffRiemannianMetric 𝓘(ℝ, su2ModelSpace) ∞ su2ModelSpace
      (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x))
    {c : ℝ} (hc : 0 < c)
    (Φ : Diffeomorph 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) TauCeti.SU2 TauCeti.SU2 ∞)
    (hg : ∀ (x : TauCeti.SU2) (u v : TangentSpace 𝓘(ℝ, su2ModelSpace) x),
      g₁.inner x u v =
        c * g₀.inner (Φ x)
          (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x u)
          (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x v))
    (x : TauCeti.SU2) (u v : TangentSpace 𝓘(ℝ, su2ModelSpace) x) :
    ricciOf g₁ x u v =
      ricciOf g₀ (Φ x)
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x u)
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x v) :=
  ricciTensor_eq_of_inner_eq_const_mul_pullback g₀ g₁ hc Φ hg x u v

private def su2LeftMulDiffeomorph (y : TauCeti.SU2) :
    Diffeomorph 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) TauCeti.SU2 TauCeti.SU2 ∞ where
  toFun x := y * x
  invFun x := y⁻¹ * x
  left_inv x := inv_mul_cancel_left y x
  right_inv x := mul_inv_cancel_left y x
  contMDiff_toFun := contMDiff_const.mul contMDiff_id
  contMDiff_invFun := contMDiff_const.mul contMDiff_id

private theorem ricciOf_congr
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, su2ModelSpace) ∞ su2ModelSpace
      (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x))
    {x₁ x₂ : TauCeti.SU2} (hx : x₁ = x₂)
    {u₁ : TangentSpace 𝓘(ℝ, su2ModelSpace) x₁} {u₂ : TangentSpace 𝓘(ℝ, su2ModelSpace) x₂}
    (hu : HEq u₁ u₂)
    {v₁ : TangentSpace 𝓘(ℝ, su2ModelSpace) x₁} {v₂ : TangentSpace 𝓘(ℝ, su2ModelSpace) x₂}
    (hv : HEq v₁ v₂) :
    ricciOf g x₁ u₁ v₁ = ricciOf g x₂ u₂ v₂ := by
  subst hx
  rw [eq_of_heq hu, eq_of_heq hv]

private theorem ricciOf_eq_metricRicci_of_leftInv
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, su2ModelSpace) ∞ su2ModelSpace
      (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x))
    (hL :
      let _ : RiemannianBundle (fun z : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) z) :=
        ⟨g.toRiemannianMetric⟩
      ∀ (x : TauCeti.SU2) (a b : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)),
        ⟪mulInvariantVectorField a x, mulInvariantVectorField b x⟫ = ⟪a, b⟫)
    (a b : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)) :
    let _ : RiemannianBundle (fun z : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) z) :=
      ⟨g.toRiemannianMetric⟩
    let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
    let _ :=
      LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
    have _ := LieAlgebra.finiteDimensionalTangentSpaceOne
      (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
    ricciOf g 1 a b = LieAlgebra.metricRicci a b := by
  intro _ _ _ _
  have _ := Bundle.instIsContMDiffRiemannianBundle g
  have hcov := CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (M := TauCeti.SU2)
    𝓘(ℝ, su2ModelSpace)
  have hrt := hcov.ricciTensor_mulInvariantVectorField_eq_metricRicci hL a b 1
  dsimp only at hrt
  dsimp only [ricciOf]
  have ha1 : mulInvariantVectorField a (1 : TauCeti.SU2) = a := mulInvariantVectorField_one a
  have hb1 : mulInvariantVectorField b (1 : TauCeti.SU2) = b := mulInvariantVectorField_one b
  exact (congrArg₂ (fun p q ↦
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, su2ModelSpace) TauCeti.SU2).ricciTensor
      1 p q) ha1 hb1).symm.trans hrt

private theorem metricRicci_sub_lam_inner_eq_rank1
    {L : Type*} [PaperLib.NormedLieRing L] [LieAlgebra.InnerProductLieAlgebra ℝ L]
    [FiniteDimensional ℝ L] (E : OrthonormalBasis (Fin 3) ℝ L)
    {c₁ c₂ c₃ : ℝ} (hm : LieAlgebra.IsMilnorBasis E c₁ c₂ c₃)
    (lam α : ℝ) (k₀ : Fin 3)
    (hdiag : ∀ i : Fin 3, LieAlgebra.metricRicci (E i) (E i) = lam + if i = k₀ then α else 0)
    (a b : L) :
    LieAlgebra.metricRicci a b - lam * ⟪a, b⟫ = α * (⟪E k₀, a⟫ * ⟪E k₀, b⟫) := by
  have ha : a = ∑ i : Fin 3, ⟪E i, a⟫ • E i := (E.sum_repr' a).symm
  have hb : b = ∑ j : Fin 3, ⟪E j, b⟫ • E j := (E.sum_repr' b).symm
  have hbasis (i j : Fin 3) :
      LieAlgebra.metricRicci (E i) (E j) - lam * ⟪E i, E j⟫ =
        α * (⟪E k₀, E i⟫ * ⟪E k₀, E j⟫) := by
    by_cases hij : i = j
    · subst hij
      rw [E.inner_eq_one, hdiag i, E.inner_eq_ite]
      by_cases hik : k₀ = i
      · subst hik; simp
      · simp [hik, Ne.symm hik]
    · rw [hm.metricRicci_eq_zero_of_ne hij, E.inner_eq_zero hij, mul_zero, sub_zero]
      by_cases hik : k₀ = i
      · subst hik; rw [E.inner_eq_zero hij]; ring
      · rw [E.inner_eq_zero hik]; ring
  conv_lhs => rw [ha, hb]
  simp only [Fin.sum_univ_three, LieAlgebra.metricRicci_add_left,
    LieAlgebra.metricRicci_add_right, LieAlgebra.metricRicci_smul_left,
    LieAlgebra.metricRicci_smul_right, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  have ha_k : ⟪E k₀, a⟫ = ∑ i : Fin 3, ⟪E i, a⟫ * ⟪E k₀, E i⟫ := by
    conv_lhs => rw [ha]
    simp only [Fin.sum_univ_three, inner_add_right, real_inner_smul_right]
  have hb_k : ⟪E k₀, b⟫ = ∑ j : Fin 3, ⟪E j, b⟫ * ⟪E k₀, E j⟫ := by
    conv_lhs => rw [hb]
    simp only [Fin.sum_univ_three, inner_add_right, real_inner_smul_right]
  rw [ha_k, hb_k, Fin.sum_univ_three, Fin.sum_univ_three]
  linear_combination
    (⟪E 0, a⟫ * ⟪E 0, b⟫) * hbasis 0 0 + (⟪E 0, a⟫ * ⟪E 1, b⟫) * hbasis 0 1 +
    (⟪E 0, a⟫ * ⟪E 2, b⟫) * hbasis 0 2 + (⟪E 1, a⟫ * ⟪E 0, b⟫) * hbasis 1 0 +
    (⟪E 1, a⟫ * ⟪E 1, b⟫) * hbasis 1 1 + (⟪E 1, a⟫ * ⟪E 2, b⟫) * hbasis 1 2 +
    (⟪E 2, a⟫ * ⟪E 0, b⟫) * hbasis 2 0 + (⟪E 2, a⟫ * ⟪E 1, b⟫) * hbasis 2 1 +
    (⟪E 2, a⟫ * ⟪E 2, b⟫) * hbasis 2 2

private theorem forall_fin3 (P : Fin 3 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨_ + 3, h⟩ => absurd h (by omega)

private theorem exists_rankOne_ricci_su2Param {ε' β' : ℝ}
    (hε' : 0 < ε') (hβ' : 0 < β') (hp : IsBergerSphereParams ε' β') :
    ∃ (lam α : ℝ) (w : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)),
      ∀ u v : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2),
        ricciOf (su2ParamMetric hε'.ne' hβ'.ne') 1 u v -
            lam * (su2ParamMetric hε'.ne' hβ'.ne').inner 1 u v =
          α * ((su2ParamMetric hε'.ne' hβ'.ne').inner 1 w u *
            (su2ParamMetric hε'.ne' hβ'.ne').inner 1 w v) := by
  let _ : RiemannianBundle (fun z : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) z) :=
    ⟨(su2ParamMetric hε'.ne' hβ'.ne').toRiemannianMetric⟩
  let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
  let _ :=
    LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
  have _ := LieAlgebra.finiteDimensionalTangentSpaceOne
    (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
  let E' := su2ParamMilnorBasis hε' hβ'
  have hm' := su2ParamMilnorBasis_isMilnor hε' hβ'
  have hric' := su2ParamMilnorBasis_metricRicci hε' hβ'
  have hL := su2ParamMetric_inner_mulInvariant_bundle hε'.ne' hβ'.ne'
  have hric_eq (a b : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)) :
      ricciOf (su2ParamMetric hε'.ne' hβ'.ne') 1 a b = LieAlgebra.metricRicci a b :=
    ricciOf_eq_metricRicci_of_leftInv (su2ParamMetric hε'.ne' hβ'.ne') hL a b
  have hin_eq (a b : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)) :
      (su2ParamMetric hε'.ne' hβ'.ne').inner 1 a b = ⟪a, b⟫ :=
    (Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle
      (su2ParamMetric hε'.ne' hβ'.ne') 1 a b).symm
  have hwrap (lam α : ℝ) (k₀ : Fin 3)
      (hdiag : ∀ i : Fin 3, LieAlgebra.metricRicci (E' i) (E' i) =
        lam + if i = k₀ then α else 0) :
      ∃ (lam' α' : ℝ) (w : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)),
        ∀ u v : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2),
          ricciOf (su2ParamMetric hε'.ne' hβ'.ne') 1 u v -
              lam' * (su2ParamMetric hε'.ne' hβ'.ne').inner 1 u v =
            α' * ((su2ParamMetric hε'.ne' hβ'.ne').inner 1 w u *
              (su2ParamMetric hε'.ne' hβ'.ne').inner 1 w v) :=
    ⟨lam, α, E' k₀, fun u v ↦
      calc
        ricciOf (su2ParamMetric hε'.ne' hβ'.ne') 1 u v -
            lam * (su2ParamMetric hε'.ne' hβ'.ne').inner 1 u v
          = LieAlgebra.metricRicci u v - lam * ⟪u, v⟫ :=
              congrArg₂ (fun p q ↦ p - lam * q) (hric_eq u v) (hin_eq u v)
        _ = α * (⟪E' k₀, u⟫ * ⟪E' k₀, v⟫) :=
              metricRicci_sub_lam_inner_eq_rank1 E' hm' lam α k₀ hdiag u v
        _ = α * ((su2ParamMetric hε'.ne' hβ'.ne').inner 1 (E' k₀) u *
              (su2ParamMetric hε'.ne' hβ'.ne').inner 1 (E' k₀) v) :=
              congrArg (α * ·) (congrArg₂ (· * ·) (hin_eq (E' k₀) u).symm (hin_eq (E' k₀) v).symm)⟩
  rcases (isBergerSphereParams_iff ε' β').mp hp with hβ1 | hε1 | hεβ
  · refine hwrap (ricciEigenvalue₃ ε' β') (ricciEigenvalue₁ ε' β' - ricciEigenvalue₃ ε' β') 0
      (forall_fin3 _ ?_ ?_ ?_)
    · refine hric'.1.trans ?_
      simp only [↓reduceIte]
      ring
    · refine hric'.2.1.trans ?_
      simp only [Fin.reduceEq, ↓reduceIte, add_zero, ricciEigenvalue₂_def,
        ricciEigenvalue₃_def, hβ1]
      field_simp [hε'.ne']; ring
    · refine hric'.2.2.trans ?_
      simp only [Fin.reduceEq, ↓reduceIte, add_zero]
  · refine hwrap (ricciEigenvalue₃ ε' β') (ricciEigenvalue₂ ε' β' - ricciEigenvalue₃ ε' β') 1
      (forall_fin3 _ ?_ ?_ ?_)
    · refine hric'.1.trans ?_
      simp only [Fin.reduceEq, ↓reduceIte, add_zero, ricciEigenvalue₁_def,
        ricciEigenvalue₃_def, hε1]
      field_simp [hβ'.ne']
    · refine hric'.2.1.trans ?_
      simp only [↓reduceIte]
      ring
    · refine hric'.2.2.trans ?_
      simp only [Fin.reduceEq, ↓reduceIte, add_zero]
  · refine hwrap (ricciEigenvalue₁ ε' β') (ricciEigenvalue₃ ε' β' - ricciEigenvalue₁ ε' β') 2
      (forall_fin3 _ ?_ ?_ ?_)
    · refine hric'.1.trans ?_
      simp only [Fin.reduceEq, ↓reduceIte, add_zero]
    · refine hric'.2.1.trans ?_
      simp only [Fin.reduceEq, ↓reduceIte, add_zero, ricciEigenvalue₁_def,
        ricciEigenvalue₂_def, hεβ]
    · refine hric'.2.2.trans ?_
      simp only [↓reduceIte]
      ring

private theorem su2Param_metricRicci_rankOne {ε' β' : ℝ}
    (hε' : 0 < ε') (hβ' : 0 < β') (lam α : ℝ) (k₀ : Fin 3)
    (h0 : ricciEigenvalue₁ ε' β' = lam + if (0 : Fin 3) = k₀ then α else 0)
    (h1 : ricciEigenvalue₂ ε' β' = lam + if (1 : Fin 3) = k₀ then α else 0)
    (h2 : ricciEigenvalue₃ ε' β' = lam + if (2 : Fin 3) = k₀ then α else 0) :
    ∃ w : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2),
      (su2ParamMetric hε'.ne' hβ'.ne').inner 1 w w = 1 ∧
      ∀ u v : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2),
        ricciOf (su2ParamMetric hε'.ne' hβ'.ne') 1 u v -
            lam * (su2ParamMetric hε'.ne' hβ'.ne').inner 1 u v =
          α * ((su2ParamMetric hε'.ne' hβ'.ne').inner 1 w u *
            (su2ParamMetric hε'.ne' hβ'.ne').inner 1 w v) := by
  let _ : RiemannianBundle (fun z : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) z) :=
    ⟨(su2ParamMetric hε'.ne' hβ'.ne').toRiemannianMetric⟩
  let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
  let _ :=
    LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
  have _ := LieAlgebra.finiteDimensionalTangentSpaceOne
    (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
  let E' := su2ParamMilnorBasis hε' hβ'
  have hm' := su2ParamMilnorBasis_isMilnor hε' hβ'
  have hric' := su2ParamMilnorBasis_metricRicci hε' hβ'
  have hL := su2ParamMetric_inner_mulInvariant_bundle hε'.ne' hβ'.ne'
  have hric_eq (a b : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)) :
      ricciOf (su2ParamMetric hε'.ne' hβ'.ne') 1 a b = LieAlgebra.metricRicci a b :=
    ricciOf_eq_metricRicci_of_leftInv (su2ParamMetric hε'.ne' hβ'.ne') hL a b
  have hin_eq (a b : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)) :
      (su2ParamMetric hε'.ne' hβ'.ne').inner 1 a b = ⟪a, b⟫ :=
    (Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle
      (su2ParamMetric hε'.ne' hβ'.ne') 1 a b).symm
  have hdiag : ∀ i : Fin 3,
      LieAlgebra.metricRicci (E' i) (E' i) = lam + if i = k₀ then α else 0 :=
    forall_fin3 _ (hric'.1.trans h0) (hric'.2.1.trans h1) (hric'.2.2.trans h2)
  refine ⟨E' k₀, (hin_eq (E' k₀) (E' k₀)).trans (E'.inner_eq_one k₀), fun u v ↦ ?_⟩
  calc
    ricciOf (su2ParamMetric hε'.ne' hβ'.ne') 1 u v -
        lam * (su2ParamMetric hε'.ne' hβ'.ne').inner 1 u v
      = LieAlgebra.metricRicci u v - lam * ⟪u, v⟫ :=
          congrArg₂ (fun p q ↦ p - lam * q) (hric_eq u v) (hin_eq u v)
    _ = α * (⟪E' k₀, u⟫ * ⟪E' k₀, v⟫) :=
          metricRicci_sub_lam_inner_eq_rank1 E' hm' lam α k₀ hdiag u v
    _ = α * ((su2ParamMetric hε'.ne' hβ'.ne').inner 1 (E' k₀) u *
          (su2ParamMetric hε'.ne' hβ'.ne').inner 1 (E' k₀) v) :=
          congrArg (α * ·) (congrArg₂ (· * ·) (hin_eq (E' k₀) u).symm (hin_eq (E' k₀) v).symm)

private def su2MilnorVec (ε β : ℝ) :
    Fin 3 → TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)
  | 0 => (1 / ε) • su2PauliBasis 0
  | 1 => (1 / β) • su2PauliBasis 1
  | 2 => su2PauliBasis 2

private theorem su2Param_inner_one_milnor {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β) (i j : Fin 3) :
    (su2ParamMetric hε.ne' hβ.ne').inner 1 (su2MilnorVec ε β i) (su2MilnorVec ε β j) =
      if i = j then 1 else 0 := by
  have h1 := su2ParamMetric_inner_one hε.ne' hβ.ne'
  rw [DFunLike.congr_fun (DFunLike.congr_fun h1 _) _]
  fin_cases i <;> fin_cases j <;>
    simp [su2MilnorVec, su2ParamBilin_apply] <;>
    field_simp [hε.ne', hβ.ne']

private theorem su2Param_ricciOf_one_milnor {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β)
    (i j : Fin 3) :
    ricciOf (su2ParamMetric hε.ne' hβ.ne') 1 (su2MilnorVec ε β i) (su2MilnorVec ε β j) =
      if i = j then
        match i with
        | 0 => ricciEigenvalue₁ ε β
        | 1 => ricciEigenvalue₂ ε β
        | 2 => ricciEigenvalue₃ ε β
      else 0 := by
  let _ : RiemannianBundle (fun z : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) z) :=
    ⟨(su2ParamMetric hε.ne' hβ.ne').toRiemannianMetric⟩
  let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
  let _ :=
    LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
  have _ :=
    LieAlgebra.finiteDimensionalTangentSpaceOne (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
  have hL := su2ParamMetric_inner_mulInvariant_bundle hε.ne' hβ.ne'
  have hm := su2ParamMilnorBasis_isMilnor hε hβ
  have hric := su2ParamMilnorBasis_metricRicci hε hβ
  have ha := su2ParamMilnorBasis_apply hε hβ
  have heq (k : Fin 3) : su2MilnorVec ε β k = su2ParamMilnorBasis hε hβ k := by
    fin_cases k
    · exact ha.1.symm
    · exact ha.2.1.symm
    · exact ha.2.2.symm
  have hric_eq :
      ricciOf (su2ParamMetric hε.ne' hβ.ne') 1 (su2MilnorVec ε β i) (su2MilnorVec ε β j) =
        LieAlgebra.metricRicci (su2ParamMilnorBasis hε hβ i) (su2ParamMilnorBasis hε hβ j) :=
    (ricciOf_eq_metricRicci_of_leftInv (su2ParamMetric hε.ne' hβ.ne') hL
      (su2MilnorVec ε β i) (su2MilnorVec ε β j)).trans
      (congrArg₂ LieAlgebra.metricRicci (heq i) (heq j))
  rw [hric_eq]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    match i with
    | 0 => exact hric.1
    | 1 => exact hric.2.1
    | 2 => exact hric.2.2
  · simp only [hij, ↓reduceIte]
    exact LieAlgebra.IsMilnorBasis.metricRicci_eq_zero_of_ne hm hij

private def tangentCastLM {x y : TauCeti.SU2} (h : x = y) :
    TangentSpace 𝓘(ℝ, su2ModelSpace) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, su2ModelSpace) y := by
  subst h
  exact LinearMap.id

private theorem tangentCastLM_heq {x y : TauCeti.SU2} (h : x = y)
    (u : TangentSpace 𝓘(ℝ, su2ModelSpace) x) :
    HEq (tangentCastLM h u) u := by
  subst h
  rfl

private theorem ricciOf_and_inner_one_pullback
    (g₀ g₁ : ContMDiffRiemannianMetric 𝓘(ℝ, su2ModelSpace) ∞ su2ModelSpace
      (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x))
    {c' : ℝ} (hc' : 0 < c')
    (Φ : Diffeomorph 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) TauCeti.SU2 TauCeti.SU2 ∞)
    (hpull : ∀ (x : TauCeti.SU2) (u v : TangentSpace 𝓘(ℝ, su2ModelSpace) x),
      g₁.inner x u v =
        c' * g₀.inner (Φ x)
          (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x u)
          (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x v))
    (hg₀_left : ∀ (y x : TauCeti.SU2) (a b : TangentSpace 𝓘(ℝ, su2ModelSpace) x),
      g₀.inner (y * x)
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (y * ·) x a)
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (y * ·) x b) = g₀.inner x a b) :
    ∃ T : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) →ₗ[ℝ]
        TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2),
      ∀ u v : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2),
        g₁.inner 1 u v = c' * g₀.inner 1 (T u) (T v) ∧
          ricciOf g₁ 1 u v = ricciOf g₀ 1 (T u) (T v) := by
  let Ψ := su2LeftMulDiffeomorph (Φ 1)⁻¹
  have hΨ_pt : Ψ (Φ 1) = (1 : TauCeti.SU2) := inv_mul_cancel (Φ 1)
  let T : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) :=
    (tangentCastLM hΨ_pt).comp
      ((mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Ψ (Φ 1)).toLinearMap.comp
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ 1).toLinearMap)
  have hΨ_inner (x : TauCeti.SU2) (a b : TangentSpace 𝓘(ℝ, su2ModelSpace) x) :
      g₀.inner x a b =
        1 * g₀.inner (Ψ x)
          (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Ψ x a)
          (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Ψ x b) := by
    rw [one_mul]
    exact (hg₀_left (Φ 1)⁻¹ x a b).symm
  refine ⟨T, fun u v ↦ ?_⟩
  have hTu :
      HEq (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Ψ (Φ 1)
          (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ 1 u))
        (T u) :=
    (tangentCastLM_heq hΨ_pt _).symm
  have hTv :
      HEq (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Ψ (Φ 1)
          (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ 1 v))
        (T v) :=
    (tangentCastLM_heq hΨ_pt _).symm
  refine ⟨?_, ?_⟩
  · have hstep1 := hpull 1 u v
    have hstep2 :
        g₀.inner (Φ 1)
            (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ 1 u)
            (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ 1 v) =
          g₀.inner (Ψ (Φ 1))
            (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Ψ (Φ 1)
              (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ 1 u))
            (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Ψ (Φ 1)
              (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ 1 v)) :=
      (hg₀_left (Φ 1)⁻¹ (Φ 1)
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ 1 u)
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ 1 v)).symm
    have hpt := su2_tangent_bin_eq (fun z a b ↦ g₀.inner z a b) hΨ_pt hTu hTv
    exact hstep1.trans (congrArg (c' * ·) (hstep2.trans hpt))
  · have hr1 := ricciOf_eq_of_inner_eq_const_mul_pullback g₀ g₁ hc' Φ hpull 1 u v
    have hr2 := ricciOf_eq_of_inner_eq_const_mul_pullback g₀ g₀ one_pos Ψ hΨ_inner (Φ 1)
      (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ 1 u)
      (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ 1 v)
    have hr3 := ricciOf_congr g₀ hΨ_pt hTu hTv
    exact hr1.trans (hr2.trans hr3)

private theorem rank1_contradicts_distinct_diag {r₀ r₁ r₂ lam c' α : ℝ} {φ : Fin 3 → ℝ}
    (h12 : r₀ ≠ r₁) (h23 : r₁ ≠ r₂) (h13 : r₀ ≠ r₂)
    (hoff : ∀ i j : Fin 3, i ≠ j → α * (φ i * φ j) = 0)
    (hdiag0 : r₀ - lam / c' = α * (φ 0 * φ 0))
    (hdiag1 : r₁ - lam / c' = α * (φ 1 * φ 1))
    (hdiag2 : r₂ - lam / c' = α * (φ 2 * φ 2)) :
    False := by
  have hcontra {a b : Fin 3} (hab : a ≠ b) (ha : α * (φ a * φ a) ≠ 0)
      (hb : α * (φ b * φ b) ≠ 0) : False := by
    have hα : α ≠ 0 := left_ne_zero_of_mul ha
    have hφa : φ a ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul ha)
    have hφb : φ b ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hb)
    exact mul_ne_zero hα (mul_ne_zero hφa hφb) (hoff a b hab)
  by_cases h0 : r₀ - lam / c' = 0
  · have h1 : r₁ - lam / c' ≠ 0 := fun h ↦ h12 (by linarith only [h0, h])
    have h2 : r₂ - lam / c' ≠ 0 := fun h ↦ h13 (by linarith only [h0, h])
    exact hcontra (by decide) (hdiag1 ▸ h1) (hdiag2 ▸ h2)
  · by_cases h1 : r₁ - lam / c' = 0
    · have h2 : r₂ - lam / c' ≠ 0 := fun h ↦ h23 (by linarith only [h1, h])
      exact hcontra (by decide) (hdiag0 ▸ h0) (hdiag2 ▸ h2)
    · exact hcontra (by decide) (hdiag0 ▸ h0) (hdiag1 ▸ h1)

/-- Non-Berger obstruction (`\label{theorem1.2}`, line 530): if `su2ParamMetric hε hβ` has
pairwise distinct Ricci eigenvalues, then it is not a Berger sphere metric (not homothetically
isometric to any `su2ParamMetric ε' β'` with `IsBergerSphereParams ε' β'`). -/
theorem not_isBergerSphereMetric_of_pairwise_distinct_ricci {ε β : ℝ}
    (hε : 0 < ε) (hβ : 0 < β)
    (h12 : ricciEigenvalue₁ ε β ≠ ricciEigenvalue₂ ε β)
    (h23 : ricciEigenvalue₂ ε β ≠ ricciEigenvalue₃ ε β)
    (h13 : ricciEigenvalue₁ ε β ≠ ricciEigenvalue₃ ε β) :
    ¬IsBergerSphereMetric (su2ParamMetric hε.ne' hβ.ne') := by
  intro hg
  obtain ⟨ε', β', c', hε'0, _, hβ'0, _, hc'0, hparams, Φ, hpull⟩ :=
    (isBergerSphereMetric_def _).mp hg
  obtain ⟨lam, α, w, hrank⟩ := exists_rankOne_ricci_su2Param hε'0 hβ'0 hparams
  obtain ⟨T, hT⟩ := ricciOf_and_inner_one_pullback
    (su2ParamMetric hε'0.ne' hβ'0.ne') (su2ParamMetric hε.ne' hβ.ne') hc'0 Φ hpull
    (su2ParamMetric_inner_mfderiv_mul_left hε'0.ne' hβ'0.ne')
  obtain ⟨φ, hφ_eq⟩ : ∃ φ : Fin 3 → ℝ, ∀ i : Fin 3,
      φ i = (su2ParamMetric hε'0.ne' hβ'0.ne').inner 1 w (T (su2MilnorVec ε β i)) :=
    ⟨_, fun _ ↦ rfl⟩
  have hquad (i j : Fin 3) :
      (if i = j then
          match i with
          | 0 => ricciEigenvalue₁ ε β
          | 1 => ricciEigenvalue₂ ε β
          | 2 => ricciEigenvalue₃ ε β
        else 0) - (lam / c') * (if i = j then 1 else 0) = α * (φ i * φ j) := by
    have ⟨hin, hrt⟩ := hT (su2MilnorVec ε β i) (su2MilnorVec ε β j)
    have hric_g := su2Param_ricciOf_one_milnor hε hβ i j
    have hin_g := su2Param_inner_one_milnor hε hβ i j
    have hr := hrank (T (su2MilnorVec ε β i)) (T (su2MilnorVec ε β j))
    have hc_eq : (lam / c') * (c' * (su2ParamMetric hε'0.ne' hβ'0.ne').inner 1
        (T (su2MilnorVec ε β i)) (T (su2MilnorVec ε β j))) =
        lam * (su2ParamMetric hε'0.ne' hβ'0.ne').inner 1
          (T (su2MilnorVec ε β i)) (T (su2MilnorVec ε β j)) := by
      field_simp [hc'0.ne']
    exact (congrArg₂ (fun p q ↦ p - (lam / c') * q) hric_g hin_g).symm.trans
      ((congrArg₂ (· - ·) hrt ((congrArg (lam / c' * ·) hin).trans hc_eq)).trans
        (hr.trans (congrArg (α * ·) (congrArg₂ (· * ·) (hφ_eq i).symm (hφ_eq j).symm))))
  have hoff (i j : Fin 3) (hij : i ≠ j) : α * (φ i * φ j) = 0 := by
    have hq := hquad i j
    simp only [hij, ↓reduceIte, mul_zero, sub_zero] at hq
    exact hq.symm
  exact rank1_contradicts_distinct_diag h12 h23 h13 hoff
    (by simpa only [↓reduceIte, mul_one] using hquad 0 0)
    (by simpa only [↓reduceIte, mul_one] using hquad 1 1)
    (by simpa only [↓reduceIte, mul_one] using hquad 2 2)

/-- Section 2.1 (`main.tex:183, 201`): every member of the family $\beta^2 = 1 - \varepsilon^2$
($\varepsilon, \beta > 0$) has Ricci eigenvalues $(0, 0, 8)$. -/
theorem ricciEigenvalues_of_sum_sq_eq_one {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β)
    (hsum : β ^ 2 = 1 - ε ^ 2) :
    ricciEigenvalue₁ ε β = 0 ∧ ricciEigenvalue₂ ε β = 0 ∧ ricciEigenvalue₃ ε β = 8 := by
  have h1mε : 1 - ε ^ 2 ≠ 0 := by linarith [sq_pos_of_pos hβ]
  refine ⟨?_, ?_, ?_⟩
  · rw [ricciEigenvalue₁_def, hsum]; field_simp [hε.ne', h1mε]; ring
  · rw [ricciEigenvalue₂_def, hsum]; field_simp [hε.ne', h1mε]
    linear_combination 2 * (β ^ 2 + 1 - ε ^ 2) * hsum
  · rw [ricciEigenvalue₃_def, hsum]; field_simp [hε.ne', h1mε]; ring

private theorem su2Param_e3_isKilling_of_eq {ε : ℝ} (hε : 0 < ε) :
    let _ : RiemannianBundle (fun g : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) g) :=
      ⟨(su2ParamMetric hε.ne' hε.ne').toRiemannianMetric⟩
    TauCeti.Manifold.IsKillingField 𝓘(ℝ, su2ModelSpace)
      (mulInvariantVectorField (su2PauliBasis 2)) := by
  intro _
  have _ := Bundle.instIsContMDiffRiemannianBundle (su2ParamMetric hε.ne' hε.ne')
  have hL : ∀ (g : TauCeti.SU2)
      (a c : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)),
      ⟪mulInvariantVectorField a g, mulInvariantVectorField c g⟫ = ⟪a, c⟫ :=
    su2ParamMetric_inner_mulInvariant_bundle hε.ne' hε.ne'
  let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
  let _ :=
    LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
  have _ :=
    LieAlgebra.finiteDimensionalTangentSpaceOne (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
  have hinner (u v : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)) :
      ⟪u, v⟫ = su2ParamBilin ε ε u v :=
    (DFunLike.congr_fun
      (DFunLike.congr_fun (su2ParamMetric_inner_one hε.ne' hε.ne') u) v).symm ▸
      Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle
        (su2ParamMetric hε.ne' hε.ne') 1 u v
  have h20 : ⁅su2PauliBasis 2, su2PauliBasis 0⁆ = (2 : ℝ) • su2PauliBasis 1 :=
    su2PauliBasis_lie_two_zero
  have h21 : ⁅su2PauliBasis 2, su2PauliBasis 1⁆ = -((2 : ℝ) • su2PauliBasis 0) :=
    (_root_.lie_skew (su2PauliBasis 2) (su2PauliBasis 1)).symm.trans
      (congrArg Neg.neg su2PauliBasis_lie_one_two)
  have h22 : ⁅su2PauliBasis 2, su2PauliBasis 2⁆ = 0 := lie_self _
  have h_pb (i j : Fin 3) :
      ⟪su2PauliBasis i, su2PauliBasis j⟫ =
        if i = j then (if i = 2 then (1 : ℝ) else ε ^ 2) else 0 := by
    rw [hinner, su2ParamBilin_apply]
    fin_cases i <;> fin_cases j <;>
      simp [su2PauliBasis_apply, LinearEquiv.symm_apply_apply]
  have hbasis_ij : ∀ i j : Fin 3,
      algLieDerivMetric (su2PauliBasis 2) (su2PauliBasis i) (su2PauliBasis j) = 0 := by
    simp only [algLieDerivMetric_eq_neg_inner_lie]
    refine forall_fin3 _ (forall_fin3 _ ?_ ?_ ?_) (forall_fin3 _ ?_ ?_ ?_)
      (forall_fin3 _ ?_ ?_ ?_)
    · simp only [h20, real_inner_smul_left, real_inner_smul_right, h_pb,
        Fin.reduceEq, ↓reduceIte]; ring
    · simp only [h20, h21, real_inner_smul_left, real_inner_smul_right, inner_neg_right, h_pb,
        Fin.reduceEq, ↓reduceIte]; ring
    · simp only [h20, h22, inner_zero_right, add_zero, real_inner_smul_left, h_pb,
        Fin.reduceEq, ↓reduceIte]; ring
    · simp only [h21, h20, inner_neg_left, real_inner_smul_left, real_inner_smul_right, h_pb,
        Fin.reduceEq, ↓reduceIte]; ring
    · simp only [h21, inner_neg_left, inner_neg_right, real_inner_smul_left,
        real_inner_smul_right, h_pb, Fin.reduceEq, ↓reduceIte]; ring
    · simp only [h21, h22, inner_zero_right, add_zero, inner_neg_left, real_inner_smul_left,
        h_pb, Fin.reduceEq, ↓reduceIte]; ring
    · simp only [h22, h20, inner_zero_left, zero_add, real_inner_smul_right, h_pb,
        Fin.reduceEq, ↓reduceIte]; ring
    · simp only [h22, h21, inner_zero_left, zero_add, inner_neg_right, real_inner_smul_right,
        h_pb, Fin.reduceEq, ↓reduceIte]; ring
    · simp only [h22, inner_zero_left, inner_zero_right, add_zero, neg_zero]
  have halg (a c : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)) :
      algLieDerivMetric (su2PauliBasis 2) a c = 0 := by
    have ha : a = ∑ i : Fin 3, su2PauliBasis.repr a i • su2PauliBasis i :=
      (su2PauliBasis.sum_repr a).symm
    have hc : c = ∑ j : Fin 3, su2PauliBasis.repr c j • su2PauliBasis j :=
      (su2PauliBasis.sum_repr c).symm
    rw [← algLieDerivMetricBilin_apply (su2PauliBasis 2) a c, ha, hc]
    simp only [Fin.sum_univ_three, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, algLieDerivMetricBilin_apply, hbasis_ij, mul_zero, add_zero]
  rw [TauCeti.Manifold.isKillingField_iff_lieDerivMetric_eq_zero]
  refine ⟨contMDiff_mulInvariantVectorField_infty _, fun g ↦ ?_⟩
  ext u v
  obtain ⟨a, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq u
  obtain ⟨c, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq v
  have hld := lieDerivMetric_mulInvariantVectorField_eq_algLieDerivMetric hL (su2PauliBasis 2) a c g
  dsimp only at hld
  exact hld.trans (halg a c)

private theorem isKillingField_smul_generic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {s : ℝ} {X : Π x : M, TangentSpace I x}
    (hkill :
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      TauCeti.Manifold.IsKillingField I X) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    TauCeti.Manifold.IsKillingField I (s • X) := by
  intro _
  have _ := Bundle.instIsContMDiffRiemannianBundle g
  rw [TauCeti.Manifold.isKillingField_iff_lieDerivMetric_eq_zero] at hkill ⊢
  refine ⟨contMDiff_const.smul_section hkill.1, fun x ↦ ?_⟩
  ext u v
  let cov := CovariantDerivative.leviCivitaConnection I M
  have hld := TauCeti.Manifold.lieDerivMetric_apply (s • X) x u v
  have hldX := TauCeti.Manifold.lieDerivMetric_apply X x u v
  have hz := DFunLike.congr_fun (DFunLike.congr_fun (hkill.2 x) u) v
  have hsm := CovariantDerivative.covariantDerivative_smul_section_apply cov
    (f := fun _ : M ↦ s) (σ := X) (x := x) mdifferentiableAt_const
    (hkill.1.mdifferentiableAt (by simp))
  have hf : (fun _ : M ↦ s) • X = s • X := by ext y; rfl
  have hcov (w : TangentSpace I x) : cov (s • X) x w = s • cov X x w := by
    have hsm_w := hsm w
    have hmf0 : d% (fun _ : M ↦ s) x = 0 := mfderiv_const
    rw [hmf0, zero_apply, zero_smul, add_zero] at hsm_w
    simpa only [← hf, smul_apply] using hsm_w
  change TauCeti.Manifold.lieDerivMetric I (s • X) x u v = 0
  have hz0 : inner ℝ (cov X x u) v + inner ℝ u (cov X x v) = 0 := by
    change TauCeti.Manifold.lieDerivMetric I X x u v = 0 at hz
    exact hldX ▸ hz
  rw [hld, hcov u, hcov v]
  simp only [real_inner_smul_left, real_inner_smul_right, ← mul_add, hz0, mul_zero]

private theorem su2_isKillingField_neg_smul
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, su2ModelSpace) ∞ su2ModelSpace
      (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x))
    {s : ℝ} {X : Π x : TauCeti.SU2, TangentSpace 𝓘(ℝ, su2ModelSpace) x}
    (hkill :
      let _ : RiemannianBundle (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x) :=
        ⟨g.toRiemannianMetric⟩
      TauCeti.Manifold.IsKillingField 𝓘(ℝ, su2ModelSpace) X) :
    let _ : RiemannianBundle (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x) :=
      ⟨g.toRiemannianMetric⟩
    TauCeti.Manifold.IsKillingField 𝓘(ℝ, su2ModelSpace) (s • X) :=
  isKillingField_smul_generic g hkill

private theorem continuous_inner_of_contMDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {Y Z : Π x : M, TangentSpace I x}
    (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) :
    Continuous (fun x ↦ g.inner x (Y x) (Z x)) := by
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  have _ := Bundle.instIsContMDiffRiemannianBundle g
  refine Continuous.congr ?_
    (fun x ↦ Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle g x (Y x) (Z x))
  rw [continuous_iff_continuousAt]
  intro x
  exact (TauCeti.Manifold.mdifferentiableAt_inner
    (hY.mdifferentiableAt (by simp)) (hZ.mdifferentiableAt (by simp))).continuousAt

private theorem section_eq_smul_of_inner_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (x : M) (u v : TangentSpace I x) (s : ℝ)
    (hu : g.inner x u u = 1) (hv : g.inner x v v = 1) (huv : g.inner x u v = s)
    (hs : s = 1 ∨ s = -1) :
    u = s • v := by
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  have hi (a b : TangentSpace I x) : g.inner x a b = ⟪a, b⟫ :=
    (Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle g x a b).symm
  have hvu : ⟪v, u⟫ = s := by rw [real_inner_comm, ← hi u v, huv]
  have huv' : ⟪u, v⟫ = s := by rw [← hi u v, huv]
  have hu' : ⟪u, u⟫ = 1 := by rw [← hi u u, hu]
  have hv' : ⟪v, v⟫ = 1 := by rw [← hi v v, hv]
  have hdiff : ⟪u - s • v, u - s • v⟫ = 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      hu', hv', huv', hvu]
    rcases hs with rfl | rfl <;> ring
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hdiff)

private theorem su2Param_e3_isKilling_of_eq_params {ε' β' : ℝ}
    (hε' : 0 < ε') (hβ' : 0 < β') (hεβ : ε' = β') :
    let _ : RiemannianBundle (fun z : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) z) :=
      ⟨(su2ParamMetric hε'.ne' hβ'.ne').toRiemannianMetric⟩
    TauCeti.Manifold.IsKillingField 𝓘(ℝ, su2ModelSpace)
      (mulInvariantVectorField (su2PauliBasis 2)) := by
  subst hεβ
  exact su2Param_e3_isKilling_of_eq hε'

private theorem su2ParamMetric_e3_norm {ε β : ℝ} (hε : ε ≠ 0) (hβ : β ≠ 0) (x : TauCeti.SU2) :
    (su2ParamMetric hε hβ).inner x (mulInvariantVectorField (su2PauliBasis 2) x)
      (mulInvariantVectorField (su2PauliBasis 2) x) = 1 := by
  have hli := su2ParamMetric_inner_mulInvariant hε hβ x (su2PauliBasis 2) (su2PauliBasis 2)
  rw [hli, su2ParamBilin_apply]
  simp [su2PauliBasis_apply, LinearEquiv.symm_apply_apply]

private theorem isKillingField_of_rankOne_ricci_pullback
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    (g₀ g₁ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (Φ : Diffeomorph I I M M ∞)
    (hpull1 : ∀ (x : M) (u v : TangentSpace I x),
      g₁.inner x u v =
        1 * g₀.inner (Φ x) (mfderiv I I Φ x u) (mfderiv I I Φ x v))
    (E₂ : Π x : M, TangentSpace I x)
    (hE₂_smooth : CMDiff ∞ (T% E₂))
    (hE₂_kill0 :
      let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₀.toRiemannianMetric⟩
      TauCeti.Manifold.IsKillingField I E₂)
    (hric_g0_E2 : ∀ y : M,
      (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₀.toRiemannianMetric⟩
       have _ := Bundle.instIsContMDiffRiemannianBundle g₀
       (CovariantDerivative.leviCivitaConnection I M).ricciTensor y (E₂ y) (E₂ y)) = 8)
    (hric_g1_pt : ∀ (x : M) (u v : TangentSpace I x),
      (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₁.toRiemannianMetric⟩
       have _ := Bundle.instIsContMDiffRiemannianBundle g₁
       (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v) =
        8 * (g₁.inner x (E₂ x) u * g₁.inner x (E₂ x) v))
    (hg0_norm : ∀ y : M, g₀.inner y (E₂ y) (E₂ y) = 1)
    (hg1_norm : ∀ x : M, g₁.inner x (E₂ x) (E₂ x) = 1) :
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₁.toRiemannianMetric⟩
    TauCeti.Manifold.IsKillingField I E₂ := by
  let X : Π x : M, TangentSpace I x := VectorField.mpullback I I Φ E₂
  have hXY : VectorField.mpullback I I Φ.symm ((1 : ℝ) • X) = E₂ := by
    have h1s : (1 : ℝ) • X = X := funext fun y ↦ one_smul ℝ (X y)
    rw [h1s]
    ext y
    obtain ⟨x, rfl⟩ := Φ.surjective y
    have h1 := Diffeomorph.mfderiv_apply_mpullback Φ.symm (by simp) X (Φ x)
    have h2 := Diffeomorph.mfderiv_apply_mpullback Φ (by simp) E₂ x
    have h3 := Φ.mfderiv_symm_apply_mfderiv_apply (by simp) x (X x)
    have h4 : mfderiv I I Φ.symm (Φ x) (E₂ (Φ x)) = X x :=
      (congrArg (mfderiv I I Φ.symm (Φ x)) h2).symm.trans h3
    have hvec : X (Φ.symm (Φ x)) = X x := by
      rw [Φ.symm_apply_apply x]
    exact (mfderiv_diffeomorph_bijective Φ.symm (Φ x)).1 (h1.trans (hvec.trans h4.symm))
  have hX_kill :
      let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₁.toRiemannianMetric⟩
      TauCeti.Manifold.IsKillingField I X := by
    rw [isKillingField_pullback_iff g₀ g₁ one_pos Φ hpull1 X, hXY]
    exact hE₂_kill0
  have hX_smooth : CMDiff ∞ (T% X) := by
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₁.toRiemannianMetric⟩
    exact (TauCeti.Manifold.isKillingField_iff_lieDerivMetric_eq_zero.mp hX_kill).1
  have hX_norm (x : M) : g₁.inner x (X x) (X x) = 1 := by
    have hmx : mfderiv I I Φ x (X x) = E₂ (Φ x) :=
      Diffeomorph.mfderiv_apply_mpullback Φ (by simp) E₂ x
    rw [hpull1 x (X x) (X x), one_mul, hmx, hg0_norm (Φ x)]
  let f : M → ℝ := fun x ↦ g₁.inner x (E₂ x) (X x)
  have hf_sq (x : M) : f x ^ 2 = 1 := by
    have h1 := ricciTensor_eq_of_inner_eq_const_mul_pullback g₀ g₁ one_pos Φ hpull1 x (X x) (X x)
    have hmx : mfderiv I I Φ x (X x) = E₂ (Φ x) :=
      Diffeomorph.mfderiv_apply_mpullback Φ (by simp) E₂ x
    rw [hmx, hric_g0_E2 (Φ x), hric_g1_pt x (X x) (X x)] at h1
    change 8 * (f x * f x) = 8 at h1
    linarith [sq (f x)]
  have hf_cont : Continuous f := continuous_inner_of_contMDiff g₁ hE₂_smooth hX_smooth
  have hf_pm (x : M) : f x = 1 ∨ f x = -1 := sq_eq_one_iff.mp (hf_sq x)
  have hs : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ x : M, f x = s := by
    let S : Set M := f ⁻¹' Set.Ioi 0
    have hS_open : IsOpen S := isOpen_Ioi.preimage hf_cont
    have hS_compl : Sᶜ = f ⁻¹' Set.Iio 0 := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio, S, not_lt]
      constructor
      · intro hle
        rcases hf_pm x with h1 | hm1
        · linarith
        · linarith
      · intro hlt
        linarith
    have hS_closed : IsClosed S := isOpen_compl_iff.mp (hS_compl ▸ isOpen_Iio.preimage hf_cont)
    rcases isClopen_iff.mp ⟨hS_closed, hS_open⟩ with hEmpty | hUniv
    · refine ⟨-1, Or.inr rfl, fun x ↦ ?_⟩
      have hx : x ∉ S := by rw [hEmpty]; exact Set.notMem_empty x
      simp only [Set.mem_preimage, Set.mem_Ioi, S, not_lt] at hx
      rcases hf_pm x with h1 | hm1
      · linarith
      · exact hm1
    · refine ⟨1, Or.inl rfl, fun x ↦ ?_⟩
      have hx : x ∈ S := by rw [hUniv]; exact Set.mem_univ x
      simp only [Set.mem_preimage, Set.mem_Ioi, S] at hx
      rcases hf_pm x with h1 | hm1
      · exact h1
      · linarith
  obtain ⟨s, hs_pm, hfx⟩ := hs
  have hE2_eq : E₂ = s • X := by
    ext x
    exact section_eq_smul_of_inner_eq g₁ x (E₂ x) (X x) s
      (hg1_norm x) (hX_norm x) (hfx x) hs_pm
  rw [hE2_eq]
  exact isKillingField_smul_generic g₁ hX_kill

private theorem ricciOf_mulInvariant_eq
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, su2ModelSpace) ∞ su2ModelSpace
      (fun x : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) x))
    (hg_left : ∀ (y x : TauCeti.SU2) (a b : TangentSpace 𝓘(ℝ, su2ModelSpace) x),
      g.inner (y * x)
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (y * ·) x a)
        (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (y * ·) x b) = g.inner x a b)
    (y : TauCeti.SU2) (a b : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)) :
    ricciOf g y (mulInvariantVectorField a y) (mulInvariantVectorField b y) = ricciOf g 1 a b := by
  let Ψ := su2LeftMulDiffeomorph y
  have hΨ_inner (x : TauCeti.SU2) (u v : TangentSpace 𝓘(ℝ, su2ModelSpace) x) :
      g.inner x u v =
        1 * g.inner (Ψ x)
          (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Ψ x u)
          (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Ψ x v) := by
    rw [one_mul]
    exact (hg_left y x u v).symm
  have hr := ricciOf_eq_of_inner_eq_const_mul_pullback g g one_pos Ψ hΨ_inner 1 a b
  have hcon := ricciOf_congr g (mul_one y)
    (heq_of_eq (GroupLieAlgebra.mulInvariantVectorField_apply a y).symm)
    (heq_of_eq (GroupLieAlgebra.mulInvariantVectorField_apply b y).symm)
  exact (hr.trans hcon).symm

private theorem rank1_params_of_basis
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (B₁ B₀ : V → V → ℝ)
    (R₀ : V → V → ℝ)
    (E₁ : Fin 3 → V)
    (hB₁_pos : ∀ a : V, a ≠ 0 → 0 < B₁ a a)
    (hB₀_pos : ∀ z : V, z ≠ 0 → 0 < B₀ z z)
    (hB₀_zero_left : ∀ v : V, B₀ 0 v = 0)
    (hB₀_sub_left : ∀ u v w : V, B₀ (u - v) w = B₀ u w - B₀ v w)
    (hB₀_smul_left : ∀ (r : ℝ) (u v : V), B₀ (r • u) v = r * B₀ u v)
    (hB₀_add_right : ∀ u v w : V, B₀ u (v + w) = B₀ u v + B₀ u w)
    (hB₀_smul_right : ∀ (r : ℝ) (u v : V), B₀ u (r • v) = r * B₀ u v)
    (hE₁_inner : ∀ i j : Fin 3, B₁ (E₁ i) (E₁ j) = if i = j then 1 else 0)
    (hE₁_repr : ∀ a : V, a = ∑ i : Fin 3, B₁ (E₁ i) a • E₁ i)
    {c' lam α : ℝ} (hc'0 : 0 < c')
    (T : V →ₗ[ℝ] V) (w : V) (hw : B₀ w w = 1)
    (hT_B : ∀ u v : V, B₁ u v = c' * B₀ (T u) (T v))
    (hR_diag : ∀ i j : Fin 3, R₀ (T (E₁ i)) (T (E₁ j)) =
      if i = j then (if i = 2 then (8 : ℝ) else 0) else 0)
    (hrank : ∀ u v : V, R₀ u v - lam * B₀ u v = α * (B₀ w u * B₀ w v)) :
    lam = 0 ∧ α = 8 * c' := by
  have hT_inj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).mpr fun a ha ↦ ?_
    have hgaa := hT_B a a
    rw [ha, hB₀_zero_left 0, mul_zero] at hgaa
    by_contra ha0
    exact (hB₁_pos a ha0).ne' hgaa
  obtain ⟨φ, hφ_eq⟩ : ∃ φ : Fin 3 → ℝ, ∀ i : Fin 3, φ i = B₀ w (T (E₁ i)) :=
    ⟨_, fun _ ↦ rfl⟩
  have hquad (i j : Fin 3) :
      (if i = j then (if i = 2 then (8 : ℝ) else 0) else 0) -
        (lam / c') * (if i = j then 1 else 0) = α * (φ i * φ j) := by
    have hin := hT_B (E₁ i) (E₁ j)
    have hE := hE₁_inner i j
    have hR := hR_diag i j
    have hr := hrank (T (E₁ i)) (T (E₁ j))
    have hc_eq : (lam / c') * B₁ (E₁ i) (E₁ j) = lam * B₀ (T (E₁ i)) (T (E₁ j)) := by
      rw [hin]; field_simp [hc'0.ne']
    rw [hE] at hc_eq
    rw [← hR, hc_eq, hr, hφ_eq i, hφ_eq j]
  have h00 : -lam / c' = α * (φ 0 * φ 0) := by
    have hq := hquad 0 0
    simp only [↓reduceIte, Fin.reduceEq, zero_sub, mul_one, ← neg_div] at hq
    exact hq
  have h11 : -lam / c' = α * (φ 1 * φ 1) := by
    have hq := hquad 1 1
    simp only [↓reduceIte, Fin.reduceEq, zero_sub, mul_one, ← neg_div] at hq
    exact hq
  have h01 : α * (φ 0 * φ 1) = 0 := by
    have hq := hquad 0 1
    simp only [Fin.reduceEq, ↓reduceIte, mul_zero, sub_zero] at hq
    exact hq.symm
  have hlam : lam = 0 := by
    by_contra hne_lam
    have hneg : -lam / c' ≠ 0 := div_ne_zero (neg_ne_zero.mpr hne_lam) hc'0.ne'
    have ha0 : α * (φ 0 * φ 0) ≠ 0 := h00 ▸ hneg
    have ha1 : α * (φ 1 * φ 1) ≠ 0 := h11 ▸ hneg
    exact mul_ne_zero (left_ne_zero_of_mul ha0)
      (mul_ne_zero (left_ne_zero_of_mul (right_ne_zero_of_mul ha0))
        (left_ne_zero_of_mul (right_ne_zero_of_mul ha1))) h01
  have h22 : 8 = α * (φ 2 * φ 2) := by
    have hq := hquad 2 2
    simp only [↓reduceIte, hlam, zero_div, mul_one, sub_zero] at hq
    exact hq
  have h02 : α * (φ 0 * φ 2) = 0 := by
    have hq := hquad 0 2
    simp only [Fin.reduceEq, ↓reduceIte, mul_zero, sub_zero] at hq
    exact hq.symm
  have h12 : α * (φ 1 * φ 2) = 0 := by
    have hq := hquad 1 2
    simp only [Fin.reduceEq, ↓reduceIte, mul_zero, sub_zero] at hq
    exact hq.symm
  have hα_ne : α ≠ 0 := fun h ↦ by rw [h, zero_mul] at h22; norm_num at h22
  have hφ2_ne : φ 2 ≠ 0 := fun h ↦ by rw [h, mul_zero, mul_zero] at h22; norm_num at h22
  have hφ0 : φ 0 = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp h02).resolve_left hα_ne)).resolve_right hφ2_ne
  have hφ1 : φ 1 = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp h12).resolve_left hα_ne)).resolve_right hφ2_ne
  have hT_surj : Function.Surjective T := LinearMap.injective_iff_surjective.mp hT_inj
  let z := w - (c' * φ 2) • T (E₁ 2)
  obtain ⟨a, ha⟩ := hT_surj z
  have h_orth (i : Fin 3) : B₀ (T (E₁ 2)) (T (E₁ i)) = if (2 : Fin 3) = i then 1 / c' else 0 := by
    have hin2 := hT_B (E₁ 2) (E₁ i)
    rw [hE₁_inner 2 i] at hin2
    by_cases hi2 : (2 : Fin 3) = i
    · simp only [hi2, ↓reduceIte] at hin2 ⊢
      field_simp [hc'0.ne']; linarith
    · simp only [hi2, ↓reduceIte] at hin2 ⊢
      exact (mul_eq_zero.mp hin2.symm).resolve_left hc'0.ne'
  have h_inner_z (i : Fin 3) : B₀ z (T (E₁ i)) = 0 := by
    dsimp only [z]
    rw [hB₀_sub_left, hB₀_smul_left, ← hφ_eq i, h_orth i]
    fin_cases i
    · change φ 0 - c' * φ 2 * (if (2 : Fin 3) = 0 then 1 / c' else 0) = 0
      simp only [Fin.reduceEq, ↓reduceIte, mul_zero, sub_zero]
      exact hφ0
    · change φ 1 - c' * φ 2 * (if (2 : Fin 3) = 1 then 1 / c' else 0) = 0
      simp only [Fin.reduceEq, ↓reduceIte, mul_zero, sub_zero]
      exact hφ1
    · change φ 2 - c' * φ 2 * (if (2 : Fin 3) = 2 then 1 / c' else 0) = 0
      simp only [↓reduceIte]
      rw [mul_right_comm, mul_one_div, div_self hc'0.ne', one_mul, sub_self]
  have hz_exp : z = ∑ i : Fin 3, B₁ (E₁ i) a • T (E₁ i) := by
    rw [← ha]
    conv_lhs => rw [hE₁_repr a]
    simp only [Fin.sum_univ_three, map_add, map_smul]
  have hz_zz : B₀ z z = 0 := by
    calc B₀ z z
        = B₀ z (∑ i : Fin 3, B₁ (E₁ i) a • T (E₁ i)) := congrArg (B₀ z) hz_exp
      _ = 0 := by
          simp only [Fin.sum_univ_three, hB₀_add_right, hB₀_smul_right, h_inner_z,
            mul_zero, add_zero]
  have hz0 : z = 0 := by
    by_contra h
    exact (hB₀_pos z h).ne' hz_zz
  have hE_eq : w = (c' * φ 2) • T (E₁ 2) := sub_eq_zero.mp hz0
  have hnorm : (1 : ℝ) = c' * (φ 2 * φ 2) := by
    have h1 := hw
    have h22_in := h_orth 2
    simp only [↓reduceIte] at h22_in
    conv_lhs at h1 => rw [hE_eq]
    rw [hB₀_smul_left, hB₀_smul_right, h22_in] at h1
    have h1' : (c' * φ 2) * ((c' * φ 2) * (1 / c')) = c' * (φ 2 * φ 2) := by
      calc (c' * φ 2) * ((c' * φ 2) * (1 / c'))
          = c' * (φ 2 * φ 2) * (c' / c') := by ring
        _ = c' * (φ 2 * φ 2) := by rw [div_self hc'0.ne', mul_one]
    rw [h1'] at h1
    exact h1.symm
  have hα_eq : α = 8 * c' := by
    calc α = 1 * α := (one_mul α).symm
      _ = (c' * (φ 2 * φ 2)) * α := by rw [hnorm]
      _ = c' * (α * (φ 2 * φ 2)) := by ring
      _ = c' * 8 := by rw [← h22]
      _ = 8 * c' := by ring
  exact ⟨hlam, hα_eq⟩

private theorem su2MilnorVec_repr {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β)
    (a : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)) :
    a = ∑ i : Fin 3, su2ParamBilin ε β (su2MilnorVec ε β i) a • su2MilnorVec ε β i := by
  apply su2PauliTangentEquiv.symm.injective
  ext k
  fin_cases k <;>
    simp [Fin.sum_univ_three, su2MilnorVec, su2ParamBilin_apply, su2PauliBasis_apply,
      LinearEquiv.symm_apply_apply] <;>
    field_simp [hε.ne', hβ.ne']

private theorem sum_sq_eq_one_rank1_params {ε β ε' β' c' : ℝ}
    (hε0 : 0 < ε) (hβ0 : 0 < β) (hsum : β ^ 2 = 1 - ε ^ 2)
    (hε'0 : 0 < ε') (hβ'0 : 0 < β') (hc'0 : 0 < c')
    (T : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) →ₗ[ℝ]
        TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2))
    (hT : ∀ u v : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2),
      (su2ParamMetric hε0.ne' hβ0.ne').inner 1 u v =
          c' * (su2ParamMetric hε'0.ne' hβ'0.ne').inner 1 (T u) (T v) ∧
        ricciOf (su2ParamMetric hε0.ne' hβ0.ne') 1 u v =
          ricciOf (su2ParamMetric hε'0.ne' hβ'0.ne') 1 (T u) (T v))
    (lam α : ℝ) (w : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2))
    (hw : (su2ParamMetric hε'0.ne' hβ'0.ne').inner 1 w w = 1)
    (hrank : ∀ u v : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2),
      ricciOf (su2ParamMetric hε'0.ne' hβ'0.ne') 1 u v -
          lam * (su2ParamMetric hε'0.ne' hβ'0.ne').inner 1 u v =
        α * ((su2ParamMetric hε'0.ne' hβ'0.ne').inner 1 w u *
          (su2ParamMetric hε'0.ne' hβ'0.ne').inner 1 w v)) :
    lam = 0 ∧ α = 8 * c' := by
  have hric_vals := ricciEigenvalues_of_sum_sq_eq_one hε0 hβ0 hsum
  have hin₁ := su2ParamMetric_inner_one hε0.ne' hβ0.ne'
  have hin₀ := su2ParamMetric_inner_one hε'0.ne' hβ'0.ne'
  have hw' : su2ParamBilin ε' β' w w = 1 :=
    (DFunLike.congr_fun (DFunLike.congr_fun hin₀ w) w).symm.trans hw
  have hT' : ∀ u v, su2ParamBilin ε β u v = c' * su2ParamBilin ε' β' (T u) (T v) := fun u v ↦
    (DFunLike.congr_fun (DFunLike.congr_fun hin₁ u) v).symm.trans
      ((hT u v).1.trans (congrArg (c' * ·)
        (DFunLike.congr_fun (DFunLike.congr_fun hin₀ (T u)) (T v))))
  have hrank' : ∀ u v, ricciOf (su2ParamMetric hε'0.ne' hβ'0.ne') 1 u v -
      lam * su2ParamBilin ε' β' u v =
      α * (su2ParamBilin ε' β' w u * su2ParamBilin ε' β' w v) := fun u v ↦ by
    have h := hrank u v
    rw [DFunLike.congr_fun (DFunLike.congr_fun hin₀ u) v,
      DFunLike.congr_fun (DFunLike.congr_fun hin₀ w) u,
      DFunLike.congr_fun (DFunLike.congr_fun hin₀ w) v] at h
    exact h
  have hE1_in : ∀ i j : Fin 3,
      su2ParamBilin ε β (su2MilnorVec ε β i) (su2MilnorVec ε β j) =
        if i = j then 1 else 0 := fun i j ↦
    (DFunLike.congr_fun (DFunLike.congr_fun hin₁ (su2MilnorVec ε β i))
      (su2MilnorVec ε β j)).symm.trans (su2Param_inner_one_milnor hε0 hβ0 i j)
  have hR_diag : ∀ i j : Fin 3,
      ricciOf (su2ParamMetric hε'0.ne' hβ'0.ne') 1
        (T (su2MilnorVec ε β i)) (T (su2MilnorVec ε β j)) =
      if i = j then (if i = 2 then (8 : ℝ) else 0) else 0 := fun i j ↦ by
    rw [← (hT (su2MilnorVec ε β i) (su2MilnorVec ε β j)).2,
      su2Param_ricciOf_one_milnor hε0 hβ0 i j]
    by_cases hij : i = j
    · subst hij; fin_cases i <;> simp [hric_vals.1, hric_vals.2.1, hric_vals.2.2]
    · simp [hij]
  exact rank1_params_of_basis
    (fun u v ↦ su2ParamBilin ε β u v)
    (fun u v ↦ su2ParamBilin ε' β' u v)
    (ricciOf (su2ParamMetric hε'0.ne' hβ'0.ne') 1)
    (su2MilnorVec ε β)
    (su2ParamBilin_pos hε0.ne' hβ0.ne')
    (su2ParamBilin_pos hε'0.ne' hβ'0.ne')
    (fun v ↦ by simp)
    (fun u v x ↦ by simp)
    (fun r u v ↦ by simp)
    (fun u v x ↦ map_add (su2ParamBilin ε' β' u) v x)
    (fun r u v ↦ by simp)
    hE1_in
    (su2MilnorVec_repr hε0 hβ0)
    hc'0 T w hw' hT' hR_diag hrank'

private theorem berger_case1_absurd {ε' : ℝ} (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1)
    (hlam : ricciEigenvalue₃ ε' 1 = 0) : False := by
  rw [ricciEigenvalue₃_def] at hlam
  simp only [one_pow] at hlam
  have hnum : 0 < 2 * (1 - (ε' ^ 2 - 1) ^ 2) := by
    have : 0 < ε' ^ 2 := sq_pos_of_pos hε'0
    have : ε' ^ 2 ≤ 1 := by nlinarith
    have hfac : 2 * (1 - (ε' ^ 2 - 1) ^ 2) = 2 * ε' ^ 2 * (2 - ε' ^ 2) := by ring
    rw [hfac]
    nlinarith
  have hden : 0 < ε' ^ 2 * 1 := by positivity
  exact absurd hlam (div_pos hnum hden).ne'

private theorem berger_case2_absurd {β' : ℝ} (hβ'0 : 0 < β') (hβ'1 : β' ≤ 1)
    (hlam : ricciEigenvalue₃ 1 β' = 0) : False := by
  rw [ricciEigenvalue₃_def] at hlam
  simp only [one_pow] at hlam
  have hnum : 0 < 2 * (1 - (1 - β' ^ 2) ^ 2) := by
    have : 0 < β' ^ 2 := sq_pos_of_pos hβ'0
    have : β' ^ 2 ≤ 1 := by nlinarith
    have hfac : 2 * (1 - (1 - β' ^ 2) ^ 2) = 2 * β' ^ 2 * (2 - β' ^ 2) := by ring
    rw [hfac]
    nlinarith
  have hden : 0 < 1 * β' ^ 2 := by positivity
  exact absurd hlam (div_pos hnum hden).ne'

private theorem berger_case3_params {β' c' : ℝ} (hβ'0 : 0 < β')
    (hlam : ricciEigenvalue₁ β' β' = 0)
    (hα : ricciEigenvalue₃ β' β' - ricciEigenvalue₁ β' β' = 8 * c') :
    β' ^ 2 = 1 / 2 ∧ c' = 1 := by
  rw [ricciEigenvalue₁_def] at hlam
  have hden4 : β' ^ 2 * β' ^ 2 ≠ 0 := by positivity
  have hnum0 : 2 * (β' ^ 4 - (1 - β' ^ 2) ^ 2) = 0 :=
    (div_eq_zero_iff.mp hlam).resolve_right hden4
  have hβsq : β' ^ 2 = 1 / 2 := by linarith
  rw [ricciEigenvalue₁_def, ricciEigenvalue₃_def, hlam, sub_zero] at hα
  have hr3 : 2 * (1 - (β' ^ 2 - β' ^ 2) ^ 2) / (β' ^ 2 * β' ^ 2) = 8 := by
    rw [hβsq]; norm_num
  rw [hr3] at hα
  exact ⟨hβsq, by linarith⟩

private theorem sum_sq_eq_one_berger_params {ε β ε' β' c' : ℝ}
    (hε0 : 0 < ε) (hβ0 : 0 < β) (hsum : β ^ 2 = 1 - ε ^ 2)
    (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1) (hβ'0 : 0 < β') (hβ'1 : β' ≤ 1) (hc'0 : 0 < c')
    (hparams : IsBergerSphereParams ε' β')
    (T : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) →ₗ[ℝ]
        TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2))
    (hT : ∀ u v : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2),
      (su2ParamMetric hε0.ne' hβ0.ne').inner 1 u v =
          c' * (su2ParamMetric hε'0.ne' hβ'0.ne').inner 1 (T u) (T v) ∧
        ricciOf (su2ParamMetric hε0.ne' hβ0.ne') 1 u v =
          ricciOf (su2ParamMetric hε'0.ne' hβ'0.ne') 1 (T u) (T v)) :
    ε' ^ 2 = 1 / 2 ∧ β' ^ 2 = 1 / 2 ∧ ε' = β' ∧ c' = 1 := by
  rcases (isBergerSphereParams_iff ε' β').mp hparams with hβ1 | hε1 | hεβ
  · obtain ⟨w, hw, hrank⟩ := su2Param_metricRicci_rankOne hε'0 hβ'0
      (ricciEigenvalue₃ ε' β') (ricciEigenvalue₁ ε' β' - ricciEigenvalue₃ ε' β') 0
      (by simp only [↓reduceIte]; ring)
      (by simp only [Fin.reduceEq, ↓reduceIte, add_zero, ricciEigenvalue₂_def,
        ricciEigenvalue₃_def, hβ1]; field_simp [hε'0.ne']; ring)
      (by simp only [Fin.reduceEq, ↓reduceIte, add_zero])
    obtain ⟨hlam, _⟩ := sum_sq_eq_one_rank1_params hε0 hβ0 hsum hε'0 hβ'0 hc'0 T hT
      (ricciEigenvalue₃ ε' β') (ricciEigenvalue₁ ε' β' - ricciEigenvalue₃ ε' β') w hw hrank
    exact absurd (hβ1 ▸ hlam) (berger_case1_absurd hε'0 hε'1 · |>.elim)
  · obtain ⟨w, hw, hrank⟩ := su2Param_metricRicci_rankOne hε'0 hβ'0
      (ricciEigenvalue₃ ε' β') (ricciEigenvalue₂ ε' β' - ricciEigenvalue₃ ε' β') 1
      (by simp only [Fin.reduceEq, ↓reduceIte, add_zero, ricciEigenvalue₁_def,
        ricciEigenvalue₃_def, hε1]; field_simp [hβ'0.ne'])
      (by simp only [↓reduceIte]; ring)
      (by simp only [Fin.reduceEq, ↓reduceIte, add_zero])
    obtain ⟨hlam, _⟩ := sum_sq_eq_one_rank1_params hε0 hβ0 hsum hε'0 hβ'0 hc'0 T hT
      (ricciEigenvalue₃ ε' β') (ricciEigenvalue₂ ε' β' - ricciEigenvalue₃ ε' β') w hw hrank
    exact absurd (hε1 ▸ hlam) (berger_case2_absurd hβ'0 hβ'1 · |>.elim)
  · obtain ⟨w, hw, hrank⟩ := su2Param_metricRicci_rankOne hε'0 hβ'0
      (ricciEigenvalue₁ ε' β') (ricciEigenvalue₃ ε' β' - ricciEigenvalue₁ ε' β') 2
      (by simp only [Fin.reduceEq, ↓reduceIte, add_zero])
      (by simp only [Fin.reduceEq, ↓reduceIte, add_zero, ricciEigenvalue₁_def,
        ricciEigenvalue₂_def, hεβ])
      (by simp only [↓reduceIte]; ring)
    obtain ⟨hlam, hα⟩ := sum_sq_eq_one_rank1_params hε0 hβ0 hsum hε'0 hβ'0 hc'0 T hT
      (ricciEigenvalue₁ ε' β') (ricciEigenvalue₃ ε' β' - ricciEigenvalue₁ ε' β') w hw hrank
    rw [hεβ] at hlam hα
    obtain ⟨hβsq, hc1⟩ := berger_case3_params hβ'0 hlam hα
    exact ⟨by rw [hεβ, hβsq], hβsq, hεβ, hc1⟩

private theorem su2Param_sum_sq_eq_one_ricciOf_eq {ε β : ℝ}
    (hε0 : 0 < ε) (hβ0 : 0 < β) (hsum : β ^ 2 = 1 - ε ^ 2)
    (x : TauCeti.SU2) (u v : TangentSpace 𝓘(ℝ, su2ModelSpace) x) :
    let g₁ := su2ParamMetric hε0.ne' hβ0.ne'
    let E₂ : Π z : TauCeti.SU2, TangentSpace 𝓘(ℝ, su2ModelSpace) z :=
      mulInvariantVectorField (su2PauliBasis 2)
    ricciOf g₁ x u v = 8 * (g₁.inner x (E₂ x) u * g₁.inner x (E₂ x) v) := by
  intro g₁ E₂
  have hric_vals := ricciEigenvalues_of_sum_sq_eq_one hε0 hβ0 hsum
  let a : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) :=
    mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (x⁻¹ * ·) x u
  let b : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2) :=
    mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) (x⁻¹ * ·) x v
  have ha : mulInvariantVectorField a x = u := TauCeti.mulInvariantVectorField_mfderiv_inv_mul u
  have hb : mulInvariantVectorField b x = v := TauCeti.mulInvariantVectorField_mfderiv_inv_mul v
  have hric_li : ricciOf g₁ x u v = ricciOf g₁ 1 a b := by
    conv_lhs => rw [← ha, ← hb]
    exact ricciOf_mulInvariant_eq g₁ (su2ParamMetric_inner_mfderiv_mul_left hε0.ne' hβ0.ne') x a b
  have hin_u : g₁.inner x (E₂ x) u = g₁.inner 1 (su2PauliBasis 2) a := by
    calc g₁.inner x (E₂ x) u
        = (su2ParamMetric hε0.ne' hβ0.ne').inner x
            (mulInvariantVectorField (su2PauliBasis 2) x)
            (mulInvariantVectorField a x) := by rw [← ha]
      _ = su2ParamBilin ε β (su2PauliBasis 2) a :=
            su2ParamMetric_inner_mulInvariant hε0.ne' hβ0.ne' x (su2PauliBasis 2) a
      _ = g₁.inner 1 (su2PauliBasis 2) a :=
            (DFunLike.congr_fun (DFunLike.congr_fun
              (su2ParamMetric_inner_one hε0.ne' hβ0.ne') (su2PauliBasis 2)) a).symm
  have hin_v : g₁.inner x (E₂ x) v = g₁.inner 1 (su2PauliBasis 2) b := by
    calc g₁.inner x (E₂ x) v
        = (su2ParamMetric hε0.ne' hβ0.ne').inner x
            (mulInvariantVectorField (su2PauliBasis 2) x)
            (mulInvariantVectorField b x) := by rw [← hb]
      _ = su2ParamBilin ε β (su2PauliBasis 2) b :=
            su2ParamMetric_inner_mulInvariant hε0.ne' hβ0.ne' x (su2PauliBasis 2) b
      _ = g₁.inner 1 (su2PauliBasis 2) b :=
            (DFunLike.congr_fun (DFunLike.congr_fun
              (su2ParamMetric_inner_one hε0.ne' hβ0.ne') (su2PauliBasis 2)) b).symm
  have hric_1 : ricciOf g₁ 1 a b =
      8 * (g₁.inner 1 (su2PauliBasis 2) a * g₁.inner 1 (su2PauliBasis 2) b) := by
    let _ : RiemannianBundle (fun z : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) z) :=
      ⟨g₁.toRiemannianMetric⟩
    let _ := LieAlgebra.normedLieRingTangentSpaceOne
      (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
    let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne
      (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
    have _ := LieAlgebra.finiteDimensionalTangentSpaceOne
      (I := 𝓘(ℝ, su2ModelSpace)) (G := TauCeti.SU2)
    let E₁ := su2ParamMilnorBasis hε0 hβ0
    have hm₁ := su2ParamMilnorBasis_isMilnor hε0 hβ0
    have hric₁ := su2ParamMilnorBasis_metricRicci hε0 hβ0
    have hL₁ := su2ParamMetric_inner_mulInvariant_bundle hε0.ne' hβ0.ne'
    have heq_ric := ricciOf_eq_metricRicci_of_leftInv g₁ hL₁ a b
    have hin₁ (p q : TangentSpace 𝓘(ℝ, su2ModelSpace) (1 : TauCeti.SU2)) :
        g₁.inner 1 p q = ⟪p, q⟫ :=
      (Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle g₁ 1 p q).symm
    have hE2_1 : E₁ 2 = su2PauliBasis 2 := (su2ParamMilnorBasis_apply hε0 hβ0).2.2
    have hr := metricRicci_sub_lam_inner_eq_rank1 E₁ hm₁ 0 8 2 (forall_fin3 _
      (hric₁.1.trans (by simp [hric_vals.1]))
      (hric₁.2.1.trans (by simp [hric_vals.2.1]))
      (hric₁.2.2.trans (by simp [hric_vals.2.2]))) a b
    rw [zero_mul, sub_zero, hE2_1] at hr
    calc ricciOf g₁ 1 a b
        = LieAlgebra.metricRicci a b := heq_ric
      _ = 8 * (⟪su2PauliBasis 2, a⟫ * ⟪su2PauliBasis 2, b⟫) := hr
      _ = 8 * (g₁.inner 1 (su2PauliBasis 2) a * g₁.inner 1 (su2PauliBasis 2) b) := by
          rw [hin₁ (su2PauliBasis 2) a, hin₁ (su2PauliBasis 2) b]
  exact hric_li.trans (hric_1.trans (congrArg (8 * ·) (congrArg₂ (· * ·) hin_u.symm hin_v.symm)))

/-- Section 2.1 (`main.tex:201`): every member of the family $\beta^2 = 1 - \varepsilon^2$
($\varepsilon, \beta > 0$) with $\varepsilon \ne \beta$ is **not** a Berger sphere metric (not
homothetically isometric to any Berger sphere `su2ParamMetric ε' β'`, despite sharing Ricci
eigenvalues $(0, 0, 8)$ with $\varepsilon' = \beta' = 1/\sqrt{2}$). -/
theorem not_isBergerSphereMetric_of_sum_sq_eq_one_ne {ε β : ℝ}
    (hε0 : 0 < ε) (hβ0 : 0 < β) (hsum : β ^ 2 = 1 - ε ^ 2) (hne : ε ≠ β) :
    ¬IsBergerSphereMetric (su2ParamMetric hε0.ne' hβ0.ne') := by
  intro hg
  obtain ⟨ε', β', c', hε'0, hε'1, hβ'0, hβ'1, hc'0, hparams, Φ, hpull⟩ :=
    (isBergerSphereMetric_def _).mp hg
  obtain ⟨T, hT⟩ := ricciOf_and_inner_one_pullback
    (su2ParamMetric hε'0.ne' hβ'0.ne') (su2ParamMetric hε0.ne' hβ0.ne') hc'0 Φ hpull
    (su2ParamMetric_inner_mfderiv_mul_left hε'0.ne' hβ'0.ne')
  obtain ⟨hε'sq, hβ'sq, hεβ, hc1⟩ :=
    sum_sq_eq_one_berger_params hε0 hβ0 hsum hε'0 hε'1 hβ'0 hβ'1 hc'0 hparams T hT
  let g₁ := su2ParamMetric hε0.ne' hβ0.ne'
  let g₀ := su2ParamMetric hε'0.ne' hβ'0.ne'
  have hpull1 : ∀ (x : TauCeti.SU2) (u v : TangentSpace 𝓘(ℝ, su2ModelSpace) x),
      g₁.inner x u v =
        1 * g₀.inner (Φ x)
          (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x u)
          (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x v) := by
    intro x u v
    calc
      (su2ParamMetric hε0.ne' hβ0.ne').inner x u v
        = c' * (su2ParamMetric hε'0.ne' hβ'0.ne').inner (Φ x)
            (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x u)
            (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x v) := hpull x u v
      _ = 1 * (su2ParamMetric hε'0.ne' hβ'0.ne').inner (Φ x)
            (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x u)
            (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x v) := by rw [hc1]
  let E₂ : Π x : TauCeti.SU2, TangentSpace 𝓘(ℝ, su2ModelSpace) x :=
    mulInvariantVectorField (su2PauliBasis 2)
  have hE₂_kill1 :
      let _ : RiemannianBundle (fun z : TauCeti.SU2 ↦ TangentSpace 𝓘(ℝ, su2ModelSpace) z) :=
        ⟨g₁.toRiemannianMetric⟩
      TauCeti.Manifold.IsKillingField 𝓘(ℝ, su2ModelSpace) E₂ := by
    have _ : ConnectedSpace TauCeti.SU2 := su2_connectedSpace
    refine isKillingField_of_rankOne_ricci_pullback g₀ g₁ Φ hpull1 E₂
      (contMDiff_mulInvariantVectorField_infty (su2PauliBasis 2))
      (su2Param_e3_isKilling_of_eq_params hε'0 hβ'0 hεβ)
      (fun y ↦ by
        have hli := ricciOf_mulInvariant_eq g₀
          (su2ParamMetric_inner_mfderiv_mul_left hε'0.ne' hβ'0.ne')
          y (su2PauliBasis 2) (su2PauliBasis 2)
        have hr := su2Param_ricciOf_one_milnor hε'0 hβ'0 2 2
        have hm2 : su2MilnorVec ε' β' 2 = su2PauliBasis 2 := rfl
        simp only [↓reduceIte, hm2] at hr
        have h3_8 : ricciEigenvalue₃ ε' β' = 8 := by
          rw [ricciEigenvalue₃_def, hε'sq, hβ'sq]
          norm_num
        exact hli.trans (hr.trans h3_8))
      (fun x u v ↦ su2Param_sum_sq_eq_one_ricciOf_eq hε0 hβ0 hsum x u v)
      (su2ParamMetric_e3_norm hε'0.ne' hβ'0.ne')
      (su2ParamMetric_e3_norm hε0.ne' hβ0.ne')
  obtain ⟨hε_half, hβ_half, _⟩ := lemma2_3 hε0 hβ0 hsum hE₂_kill1
  have hsq : ε ^ 2 = β ^ 2 := hε_half.trans hβ_half.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact hne h
  · linarith

/-- Section 2.1 (`main.tex:201`): no member of the family $\beta^2 = 1 - \varepsilon^2$
($\varepsilon, \beta > 0$) with $\varepsilon \ne \beta$ is isometric to the Berger sphere
$\varepsilon' = \beta' = 1/\sqrt{2}$. -/
theorem not_isometric_half_berger_of_sum_sq_eq_one_ne {ε β : ℝ}
    (hε0 : 0 < ε) (hβ0 : 0 < β) (hsum : β ^ 2 = 1 - ε ^ 2) (hne : ε ≠ β) :
    ¬∃ Φ : Diffeomorph 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) TauCeti.SU2 TauCeti.SU2 ∞,
      ∀ (x : TauCeti.SU2) (u v : TangentSpace 𝓘(ℝ, su2ModelSpace) x),
        (su2ParamMetric hε0.ne' hβ0.ne').inner x u v =
          (su2ParamMetric (one_div_ne_zero (Real.sqrt_ne_zero'.mpr zero_lt_two))
            (one_div_ne_zero (Real.sqrt_ne_zero'.mpr zero_lt_two))).inner (Φ x)
            (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x u)
            (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x v) := by
  intro h
  cases h with
  | intro Φ hΦ =>
    have hhalf_pos : 0 < 1 / Real.sqrt 2 := by positivity
    have hle1 : 1 / Real.sqrt 2 ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr zero_lt_two)]
      exact Real.one_le_sqrt.mpr one_le_two
    have hberg0 : IsBergerSphereMetric (su2ParamMetric hhalf_pos.ne' hhalf_pos.ne') :=
      IsBergerSphereMetric.of_params hhalf_pos hle1 hhalf_pos hle1
        ((isBergerSphereParams_iff _ _).mpr (Or.inr (Or.inr rfl)))
    have hpull1 : ∀ (x : TauCeti.SU2) (u v : TangentSpace 𝓘(ℝ, su2ModelSpace) x),
        (su2ParamMetric hε0.ne' hβ0.ne').inner x u v =
          1 * (su2ParamMetric hhalf_pos.ne' hhalf_pos.ne').inner (Φ x)
            (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x u)
            (mfderiv 𝓘(ℝ, su2ModelSpace) 𝓘(ℝ, su2ModelSpace) Φ x v) :=
      fun x u v ↦ by rw [one_mul]; exact hΦ x u v
    exact not_isBergerSphereMetric_of_sum_sq_eq_one_ne hε0 hβ0 hsum hne
      (IsBergerSphereMetric.of_inner_eq_const_mul_pullback one_pos Φ hpull1 hberg0)

end NonBergerObstructions

end Papers.arxiv_2409_00910
