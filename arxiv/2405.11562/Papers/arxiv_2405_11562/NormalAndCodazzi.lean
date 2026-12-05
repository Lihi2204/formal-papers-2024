module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jukka Tuomela, "On the restriction of
   various Laplace operators on submanifolds", arXiv:2405.11562v1,
   https://arxiv.org/abs/2405.11562v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11562.SecondFundamentalForm

import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorField.Prod
import TauCeti.Geometry.Manifold.VectorField.Related

/-!
# Normal Covariant Derivative Expansion, Codazzi Equations, and Curved-Ambient Counterexample

Formalization (in Lean under standard Lean axioms) of the normal-acceleration vector field
`X₃ = \overline{\nabla}_{b^3} b^3`, normal derivative `q` of tangential components, compatibility
defect `ρ`, normal covariant derivative expansion (`\label{dub3}`), ambient frame bracket along
`M`, Codazzi equations (`\label{t-der}`), and the curved-ambient counterexample `S² ↪ S² × ℝ`
witnessing the Gauss equation adjustment on `\label{kaarevuudet}`, from Sections 2.1 and 4 of
Jukka Tuomela, *"On the restriction of various Laplace operators on submanifolds"*
(`arXiv:2405.11562v1`).

## Main declarations

- `Papers.«arxiv-2405.11562».AdaptedOrthonormalFrameOn.X₃`,
  `Papers.«arxiv-2405.11562».AdaptedOrthonormalFrameOn.X₃_eq`,
  `Papers.«arxiv-2405.11562».AdaptedOrthonormalFrameOn.contMDiffOn_X₃`: normal-acceleration
  vector field `X₃ = \overline{\nabla}_{b^3} b^3 = α₁ b^1 + α₂ b^2` and its smoothness on `U₀`.
- `Papers.«arxiv-2405.11562».AdaptedOrthonormalFrameOn.q`,
  `Papers.«arxiv-2405.11562».AdaptedOrthonormalFrameOn.rho`,
  `Papers.«arxiv-2405.11562».AdaptedOrthonormalFrameOn.ambientCov_b2_eq`: normal covariant
  derivative expansion (`\label{dub3}`).
- `Papers.«arxiv-2405.11562».AdaptedOrthonormalFrameOn.mlieBracket_b0_b1_on`,
  `Papers.«arxiv-2405.11562».AdaptedOrthonormalFrameOn.codazzi_b0_t₁₂`,
  `Papers.«arxiv-2405.11562».AdaptedOrthonormalFrameOn.codazzi_b1_t₁₂`: ambient frame bracket
  along `M` and Codazzi equations (`\label{t-der}`).
- `Papers.«arxiv-2405.11562».isIsometricEmbedding_sphereTwo_prod_zero`,
  `Papers.«arxiv-2405.11562».sphere_prod_real_adaptedFrame_and_extrinsic_ne_gaussianCurvature`:
  totally geodesic isometric embedding `S² ↪ S² × ℝ` with `t₁₁ = t₁₂ = t₂₂ = 0`,
  `extrinsicGaussianCurvature = 0`, and `gaussianCurvature = 1`.

## Source correspondence

- `laplace.tex`, Section 4 (`X₃`, `q`, `ρ`, `\label{dub3}`,
  `\label{t-der}`) and Section 2.1 (`\label{kaarevuudet}`).

## Formalization notes

- Section 2.1 (`laplace.tex`, line 201, `\label{kaarevuudet}`, `arXiv:2405.11562v1`): writes
  `κ = t₁₁ t₂₂ - t₁₂²` without assuming ambient flatness. On the totally geodesic surface
  `S² ↪ S² × ℝ` (`sphere_prod_real_adaptedFrame_and_extrinsic_ne_gaussianCurvature`),
  `t₁₁ = t₁₂ = t₂₂ = 0` so `t₁₁ t₂₂ - t₁₂² = 0`, whereas `κ = 1` from `Ω₁₂(b^1, b^2) = 1`.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Metric Module Set TauCeti
  TauCeti.Manifold VectorField
open PaperLib.Geometry.Riemannian
open scoped ContDiff InnerProductSpace Manifold Matrix TauCeti Topology

noncomputable section

namespace Papers.arxiv_2405_11562

namespace AdaptedOrthonormalFrameOn

/-! ### 1. Normal Covariant Derivative Expansion and Codazzi Equations -/

section NormalAndCodazzi

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀]
  [RiemannianBundle (fun y : M₀ ↦ TangentSpace I₀ y)]
  {f : M → M₀} {U : Set M} {U₀ : Set M₀}
  (F : AdaptedOrthonormalFrameOn I I₀ f U U₀)

section NormalAcceleration

variable [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun y : M₀ ↦ TangentSpace I₀ y)]

/-- The normal-acceleration vector field `X₃ = \overline{\nabla}_{b^3} b^3` in `U₀`. -/
def X₃ (y : M₀) : TangentSpace I₀ y :=
  leviCivitaConnection I₀ M₀ (F.b 2) y (F.b 2 y)

theorem X₃_def (y : M₀) :
    F.X₃ y = leviCivitaConnection I₀ M₀ (F.b 2) y (F.b 2 y) := (rfl)

/-- `X₃ = α₁ b^1 + α₂ b^2` on `U₀`. -/
theorem X₃_eq {y : M₀} (hy : y ∈ U₀) :
    F.X₃ y = F.alpha 0 y • F.b 0 y + F.alpha 1 y • F.b 1 y := by
  rw [X₃_def, F.ambientCov_b_eq_sum hy 2 (F.b 2 y), Fin.sum_univ_three]
  have h22 : F.omega 2 2 y ![F.b 2 y] = 0 := by
    rw [F.omega_diag hy 2, ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  rw [h22, zero_smul, add_zero, F.alpha_def 0 y, F.alpha_def 1 y]
  rfl

/-- Smoothness of `X₃ = \overline{\nabla}_{b^3} b^3` on the ambient open neighborhood `U₀`. -/
theorem contMDiffOn_X₃ : CMDiff[U₀] ∞ (T% F.X₃) :=
  (CovariantDerivative.contMDiffOn_leviCivitaConnection (m := ∞) (k := ∞) F.isOpen_cod
    (by norm_num) (by norm_num)
    (by simpa using F.isLocalFrameOn_b.contMDiffOn 2)).clm_bundle_apply
    (F.isLocalFrameOn_b.contMDiffOn 2)

end NormalAcceleration

/-- Normal derivative of tangential components: `q(u) = b^3(u^1) b^1 + b^3(u^2) b^2`. -/
def q (u : Π y : M₀, TangentSpace I₀ y) (y : M₀) : TangentSpace I₀ y :=
  mvfderiv I₀ (fun z ↦ inner ℝ (F.b 0 z) (u z)) y (F.b 2 y) • F.b 0 y +
    mvfderiv I₀ (fun z ↦ inner ℝ (F.b 1 z) (u z)) y (F.b 2 y) • F.b 1 y

theorem q_def (u : Π y : M₀, TangentSpace I₀ y) (y : M₀) :
    F.q u y = mvfderiv I₀ (fun z ↦ inner ℝ (F.b 0 z) (u z)) y (F.b 2 y) • F.b 0 y +
      mvfderiv I₀ (fun z ↦ inner ℝ (F.b 1 z) (u z)) y (F.b 2 y) • F.b 1 y := (rfl)

section NormalCovariantAndCodazzi

variable [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun y : M₀ ↦ TangentSpace I₀ y)]

/-- Compatibility defect `ρ(u) = b^3(u^3) - g₀(X₃, u)`. -/
def rho (u : Π y : M₀, TangentSpace I₀ y) (y : M₀) : ℝ :=
  mvfderiv I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) y (F.b 2 y) - inner ℝ (F.X₃ y) (u y)

theorem rho_def (u : Π y : M₀, TangentSpace I₀ y) (y : M₀) :
    F.rho u y =
      mvfderiv I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) y (F.b 2 y) -
        inner ℝ (F.X₃ y) (u y) := (rfl)

/-- Coordinate expansion `ρ(u) = b^3(u^3) - α₁ u^1 - α₂ u^2` on `U₀`. -/
theorem rho_eq {u : Π y : M₀, TangentSpace I₀ y} {y : M₀} (hy : y ∈ U₀) :
    F.rho u y =
      mvfderiv I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) y (F.b 2 y) -
        F.alpha 0 y * inner ℝ (F.b 0 y) (u y) -
        F.alpha 1 y * inner ℝ (F.b 1 y) (u y) := by
  rw [rho_def, F.X₃_eq hy, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  ring

/-- Normal covariant derivative expansion (`\label{dub3}`):
`\overline{\nabla}_{b^3} u = q + u^3 X₃ + γ₃ (u^2 b^1 - u^1 b^2) + ρ b^3` on `U₀`. -/
theorem ambientCov_b2_eq {u : Π y : M₀, TangentSpace I₀ y} {y : M₀} (hy : y ∈ U₀)
    (hu : MDiffAt (T% u) y) :
    leviCivitaConnection I₀ M₀ u y (F.b 2 y) =
      F.q u y + inner ℝ (F.b 2 y) (u y) • F.X₃ y +
        F.gamma 2 y • (inner ℝ (F.b 1 y) (u y) • F.b 0 y -
          inner ℝ (F.b 0 y) (u y) • F.b 1 y) +
        F.rho u y • F.b 2 y := by
  have hmetric (k : Fin 3) :
      mvfderiv I₀ (fun z ↦ inner ℝ (F.b k z) (u z)) y (F.b 2 y) =
        inner ℝ (leviCivitaConnection I₀ M₀ (F.b k) y (F.b 2 y)) (u y) +
          inner ℝ (F.b k y) (leviCivitaConnection I₀ M₀ u y (F.b 2 y)) :=
    (isMetricCompatible_leviCivitaConnection I₀).mvfderiv_inner_eq (F.b 2)
      (F.b_mdifferentiableAt hy k) hu
  have hcomp0 : inner ℝ (F.b 0 y) (leviCivitaConnection I₀ M₀ u y (F.b 2 y)) =
      mvfderiv I₀ (fun z ↦ inner ℝ (F.b 0 z) (u z)) y (F.b 2 y) +
        F.gamma 2 y * inner ℝ (F.b 1 y) (u y) +
        F.alpha 0 y * inner ℝ (F.b 2 y) (u y) := by
    have hm := hmetric 0
    rw [F.ambientCov_b_eq_sum hy 0 (F.b 2 y), Fin.sum_univ_three] at hm
    have h00 : F.omega 0 0 y ![F.b 2 y] = 0 := by
      rw [F.omega_diag hy 0, ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
    have h10 : F.omega 1 0 y ![F.b 2 y] = -F.gamma 2 y := by
      rw [F.omega_skew hy 1 0, ContinuousAlternatingMap.neg_apply, F.gamma_def]
    have h20 : F.omega 2 0 y ![F.b 2 y] = -F.alpha 0 y := by
      rw [F.omega_skew hy 2 0, ContinuousAlternatingMap.neg_apply, F.alpha_def 0]; rfl
    rw [h00, h10, h20] at hm
    simp only [zero_smul, zero_add, neg_smul, inner_add_left, inner_neg_left,
      real_inner_smul_left] at hm
    linarith
  have hcomp1 : inner ℝ (F.b 1 y) (leviCivitaConnection I₀ M₀ u y (F.b 2 y)) =
      mvfderiv I₀ (fun z ↦ inner ℝ (F.b 1 z) (u z)) y (F.b 2 y) -
        F.gamma 2 y * inner ℝ (F.b 0 y) (u y) +
        F.alpha 1 y * inner ℝ (F.b 2 y) (u y) := by
    have hm := hmetric 1
    rw [F.ambientCov_b_eq_sum hy 1 (F.b 2 y), Fin.sum_univ_three] at hm
    have h01 : F.omega 0 1 y ![F.b 2 y] = F.gamma 2 y := (F.gamma_def 2 y).symm
    have h11 : F.omega 1 1 y ![F.b 2 y] = 0 := by
      rw [F.omega_diag hy 1, ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
    have h21 : F.omega 2 1 y ![F.b 2 y] = -F.alpha 1 y := by
      rw [F.omega_skew hy 2 1, ContinuousAlternatingMap.neg_apply, F.alpha_def 1]; rfl
    rw [h01, h11, h21] at hm
    simp only [zero_smul, add_zero, neg_smul, inner_add_left, inner_neg_left,
      real_inner_smul_left] at hm
    linarith
  have hcomp2 : inner ℝ (F.b 2 y) (leviCivitaConnection I₀ M₀ u y (F.b 2 y)) = F.rho u y := by
    have hm := hmetric 2
    rw [← F.X₃_def] at hm
    rw [rho_def]
    linarith
  rw [F.b_repr hy (leviCivitaConnection I₀ M₀ u y (F.b 2 y)), Fin.sum_univ_three,
    hcomp0, hcomp1, hcomp2, q_def, F.X₃_eq hy]
  module

section SurfaceIdentities

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [I.Boundaryless] [T2Space M]

/-- Ambient Lie bracket `[b^1, b^2]` along `M`:
`[b^1, b^2](f x) = γ₁(f x) b^1(f x) + γ₂(f x) b^2(f x)` for `x ∈ U`. -/
theorem mlieBracket_b0_b1_on {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) :
    mlieBracket I₀ (F.b 0) (F.b 1) (f x) =
      F.gamma 0 (f x) • F.b 0 (f x) + F.gamma 1 (f x) • F.b 1 (f x) := by
  let _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I₀ (minSmoothness ℝ 2) M₀ := IsManifold.of_le (n := ∞) (by simp)
  have hy := F.mapsTo hx
  have htan0 : ∀ᶠ y in 𝓝 x, mfderiv I I₀ f y (F.bz 0 y) = F.b 0 (f y) := by
    filter_upwards [F.isOpen_dom.mem_nhds hx] with y hy'
    exact F.tangent_adapted y hy' 0
  have htan1 : ∀ᶠ y in 𝓝 x, mfderiv I I₀ f y (F.bz 1 y) = F.b 1 (f y) := by
    filter_upwards [F.isOpen_dom.mem_nhds hx] with y hy'
    exact F.tangent_adapted y hy' 1
  have hnat := TauCeti.mfderiv_mlieBracket_of_eventually_related
    (hf.contMDiff x) (by simp)
    (F.bz_mdifferentiableAt hx 0) (F.bz_mdifferentiableAt hx 1)
    (F.b_mdifferentiableAt hy 0) (F.b_mdifferentiableAt hy 1) htan0 htan1
  rw [← hnat, F.mlieBracket_bz0_bz1 hx hf, map_add, map_smul, map_smul,
    F.tangent_adapted x hx 0, F.tangent_adapted x hx 1]
  rfl

section Codazzi

variable [T2Space M₀]

/-- **Codazzi equation** (`\label{t-der}`, first equation):
`b^1(t₁₂) = b^2(t₁₁) - Ω₁₃(b^1, b^2) + (t₁₁ - t₂₂) γ₁ + 2 t₁₂ γ₂` on `M`. -/
theorem codazzi_b0_t₁₂ {x : M} (hx : x ∈ U) (hf : IsIsometricImmersion I I₀ ∞ f) :
    mvfderiv I₀ F.t₁₂ (f x) (F.b 0 (f x)) =
      mvfderiv I₀ F.t₁₁ (f x) (F.b 1 (f x)) -
        F.curvatureForm 0 2 (f x) ![F.b 0 (f x), F.b 1 (f x)] +
        (F.t₁₁ (f x) - F.t₂₂ (f x)) * F.gamma 0 (f x) +
        2 * F.t₁₂ (f x) * F.gamma 1 (f x) := by
  let _ : IsManifold I₀ 2 M₀ := IsManifold.of_le (n := ∞) (by norm_num)
  have hy := F.mapsTo hx
  have hω02 : MDifferentiableAt I₀ (I₀.prod 𝓘(ℝ, E₀ [⋀^Fin 1]→L[ℝ] ℝ))
      (fun p ↦ TotalSpace.mk' (E₀ [⋀^Fin 1]→L[ℝ] ℝ) p (F.omega 0 2 p)) (f x) :=
    (F.contMDiffAt_omega_one hy 0 2).mdifferentiableAt one_ne_zero
  have hd1 := mextDeriv_oneForm_apply hω02
    (F.b_mdifferentiableAt hy 0) (F.b_mdifferentiableAt hy 1)
  have hd2 := congrArg (fun φ ↦ φ ![F.b 0 (f x), F.b 1 (f x)]) (F.mextDeriv_omega hy 0 2)
  have ht1 : (fun p ↦ F.omega 0 2 p ![F.b 1 p]) = -F.t₁₂ := funext fun p ↦ by
    simp [F.t₁₂_def]
  have ht2 : (fun p ↦ F.omega 0 2 p ![F.b 0 p]) = -F.t₁₁ := funext fun p ↦ by
    simp [F.t₁₁_def]
  have hbr_eval : F.omega 0 2 (f x)
      ![F.gamma 0 (f x) • F.b 0 (f x) + F.gamma 1 (f x) • F.b 1 (f x)] =
      -(F.gamma 0 (f x) * F.t₁₁ (f x) + F.gamma 1 (f x) * F.t₁₂ (f x)) := by
    rw [F.t₁₁_def, F.t₁₂_def]
    simp only [F.omega_apply hy, Matrix.cons_val_zero, map_add, map_smul,
      inner_add_right, real_inner_smul_right]
    ring
  rw [ht1, ht2, mvfderiv_neg, mvfderiv_neg, neg_apply, neg_apply,
    F.mlieBracket_b0_b1_on hx hf, hbr_eval] at hd1
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply,
    Fin.sum_univ_three, RoughForm.wedge_apply_one_one,
    F.omega_diag hy 0, F.omega_diag hy 2, ContinuousAlternatingMap.coe_zero, Pi.zero_apply,
    zero_mul, mul_zero, sub_self, zero_add, add_zero] at hd2
  have hg0 : F.omega 0 1 (f x) ![F.b 0 (f x)] = F.gamma 0 (f x) := (F.gamma_def 0 (f x)).symm
  have hg1 : F.omega 0 1 (f x) ![F.b 1 (f x)] = F.gamma 1 (f x) := (F.gamma_def 1 (f x)).symm
  have ht22 : F.omega 1 2 (f x) ![F.b 1 (f x)] = -F.t₂₂ (f x) := by rw [F.t₂₂_def, neg_neg]
  have ht21 : F.omega 1 2 (f x) ![F.b 0 (f x)] = -F.t₁₂ (f x) := by
    rw [F.t₁₂_eq_t₂₁ hx hf, F.t₂₁_def, neg_neg]
  rw [hg0, hg1, ht22, ht21] at hd2
  linarith

/-- **Codazzi equation** (`\label{t-der}`, second equation):
`b^2(t₁₂) = b^1(t₂₂) + Ω₂₃(b^1, b^2) - 2 t₁₂ γ₁ + (t₁₁ - t₂₂) γ₂` on `M`. -/
theorem codazzi_b1_t₁₂ {x : M} (hx : x ∈ U) (hf : IsIsometricImmersion I I₀ ∞ f) :
    mvfderiv I₀ F.t₁₂ (f x) (F.b 1 (f x)) =
      mvfderiv I₀ F.t₂₂ (f x) (F.b 0 (f x)) +
        F.curvatureForm 1 2 (f x) ![F.b 0 (f x), F.b 1 (f x)] -
        2 * F.t₁₂ (f x) * F.gamma 0 (f x) +
        (F.t₁₁ (f x) - F.t₂₂ (f x)) * F.gamma 1 (f x) := by
  let _ : IsManifold I₀ 2 M₀ := IsManifold.of_le (n := ∞) (by norm_num)
  have hy := F.mapsTo hx
  have hω12 : MDifferentiableAt I₀ (I₀.prod 𝓘(ℝ, E₀ [⋀^Fin 1]→L[ℝ] ℝ))
      (fun p ↦ TotalSpace.mk' (E₀ [⋀^Fin 1]→L[ℝ] ℝ) p (F.omega 1 2 p)) (f x) :=
    (F.contMDiffAt_omega_one hy 1 2).mdifferentiableAt one_ne_zero
  have hd1 := mextDeriv_oneForm_apply hω12
    (F.b_mdifferentiableAt hy 0) (F.b_mdifferentiableAt hy 1)
  have hd2 := congrArg (fun φ ↦ φ ![F.b 0 (f x), F.b 1 (f x)]) (F.mextDeriv_omega hy 1 2)
  have ht22 : (fun p ↦ F.omega 1 2 p ![F.b 1 p]) = -F.t₂₂ := funext fun p ↦ by
    simp [F.t₂₂_def]
  have ht21 : (fun p ↦ F.omega 1 2 p ![F.b 0 p]) = -F.t₂₁ := funext fun p ↦ by
    simp [F.t₂₁_def]
  have hb1 : F.b 1 (f x) = mfderiv I I₀ f x (F.bz 1 x) := (F.tangent_adapted x hx 1).symm
  have ht_eq : mvfderiv I₀ F.t₂₁ (f x) (F.b 1 (f x)) =
      mvfderiv I₀ F.t₁₂ (f x) (F.b 1 (f x)) := by
    have hcomp1 : mvfderiv I₀ F.t₂₁ (f x) (F.b 1 (f x)) =
        mvfderiv I (F.t₂₁ ∘ f) x (F.bz 1 x) := by
      rw [hb1]
      exact (mvfderiv_comp_apply x
        ((F.contMDiffOn_t₂₁.contMDiffAt (F.isOpen_cod.mem_nhds hy)).mdifferentiableAt
          (by simp))
        (hf.mdifferentiableAt (by simp) x) (F.bz 1 x)).symm
    have hcomp2 : mvfderiv I₀ F.t₁₂ (f x) (F.b 1 (f x)) =
        mvfderiv I (F.t₁₂ ∘ f) x (F.bz 1 x) := by
      rw [hb1]
      exact (mvfderiv_comp_apply x
        ((F.contMDiffOn_t₁₂.contMDiffAt (F.isOpen_cod.mem_nhds hy)).mdifferentiableAt
          (by simp))
        (hf.mdifferentiableAt (by simp) x) (F.bz 1 x)).symm
    have hev : (F.t₂₁ ∘ f) =ᶠ[𝓝 x] (F.t₁₂ ∘ f) := by
      filter_upwards [F.isOpen_dom.mem_nhds hx] with z hz
      exact (F.t₁₂_eq_t₂₁ hz hf).symm
    rw [hcomp1, hcomp2, hev.mvfderiv_eq]
  have hbr_eval : F.omega 1 2 (f x)
      ![F.gamma 0 (f x) • F.b 0 (f x) + F.gamma 1 (f x) • F.b 1 (f x)] =
      -(F.gamma 0 (f x) * F.t₁₂ (f x) + F.gamma 1 (f x) * F.t₂₂ (f x)) := by
    rw [F.t₁₂_eq_t₂₁ hx hf, F.t₂₁_def, F.t₂₂_def]
    simp only [F.omega_apply hy, Matrix.cons_val_zero, map_add, map_smul,
      inner_add_right, real_inner_smul_right]
    ring
  rw [ht22, ht21, mvfderiv_neg, mvfderiv_neg, neg_apply, neg_apply,
    ht_eq, F.mlieBracket_b0_b1_on hx hf, hbr_eval] at hd1
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply,
    Fin.sum_univ_three, RoughForm.wedge_apply_one_one,
    F.omega_diag hy 1, F.omega_diag hy 2, ContinuousAlternatingMap.coe_zero, Pi.zero_apply,
    zero_mul, mul_zero, sub_self, add_zero] at hd2
  have h10_0 : F.omega 1 0 (f x) ![F.b 0 (f x)] = -F.gamma 0 (f x) := by
    rw [F.omega_skew hy 1 0, ContinuousAlternatingMap.neg_apply, F.gamma_def]
  have h10_1 : F.omega 1 0 (f x) ![F.b 1 (f x)] = -F.gamma 1 (f x) := by
    rw [F.omega_skew hy 1 0, ContinuousAlternatingMap.neg_apply, F.gamma_def]
  have ht01 : F.omega 0 2 (f x) ![F.b 1 (f x)] = -F.t₁₂ (f x) := by rw [F.t₁₂_def, neg_neg]
  have ht00 : F.omega 0 2 (f x) ![F.b 0 (f x)] = -F.t₁₁ (f x) := by rw [F.t₁₁_def, neg_neg]
  rw [h10_0, h10_1, ht01, ht00] at hd2
  linarith

end Codazzi

end SurfaceIdentities

end NormalCovariantAndCodazzi

end NormalAndCodazzi

end AdaptedOrthonormalFrameOn

/-! ### 2. Curved-Ambient Counterexample (`S² ↪ S² × ℝ`) -/

section CurvedAmbientCounterexample

local instance instFactFinrankThree :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

private lemma mfderiv_sphere_prod_zero_apply
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (u : TangentSpace (𝓡 2) p) :
    mfderiv (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (q, (0 : ℝ))) p u =
      (tangentSpaceProdEquiv (p, (0 : ℝ))).symm (u, 0) := by
  change mfderiv (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℝ))
    (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (id q, (0 : ℝ))) p u = _
  rw [mfderiv_prodMk (I := 𝓡 2) (I' := 𝓡 2) (I'' := 𝓘(ℝ, ℝ))
      mdifferentiableAt_id (mdifferentiableAt_const (I' := 𝓘(ℝ, ℝ)) (c := (0 : ℝ))),
    mfderiv_id, mfderiv_const, tangentSpaceProdEquiv_symm_apply]
  rfl

/-- The canonical totally geodesic embedding `p ↦ (p, 0)` of `S²` into `S² × ℝ` is a smooth
isometric embedding. -/
theorem isIsometricEmbedding_sphereTwo_prod_zero :
    IsIsometricEmbedding (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (p, (0 : ℝ))) := by
  rw [isIsometricEmbedding_iff_isIsometricImmersion_and_isEmbedding,
    isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)]
  refine ⟨⟨contMDiff_id.prodMk contMDiff_const, fun p u v ↦ ?_⟩,
    Topology.IsEmbedding.of_comp (continuous_id.prodMk continuous_const)
      continuous_fst Topology.IsEmbedding.id⟩
  rw [inner_tangentSpace_prod, mfderiv_sphere_prod_zero_apply, mfderiv_sphere_prod_zero_apply]
  simp

private def oneRSection : Π y : ℝ, TangentSpace 𝓘(ℝ, ℝ) y := fun _ ↦ (1 : ℝ)

private lemma contMDiff_oneRSection :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞ (T% oneRSection) := by
  intro y
  rw [contMDiffAt_section_iff]
  simpa [oneRSection] using contMDiffAt_const (c := (1 : ℝ))

private lemma leviCivitaConnection_oneRSection (t : ℝ) (v : TangentSpace 𝓘(ℝ, ℝ) t) :
    leviCivitaConnection 𝓘(ℝ, ℝ) ℝ oneRSection t v = 0 := by
  have h1d : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent (T% oneRSection) t :=
    (contMDiff_oneRSection t).mdifferentiableAt (by simp)
  have hm := (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ℝ)).mvfderiv_inner_eq
    (FiberBundle.extend ℝ v) h1d h1d
  have hconst : (fun s : ℝ ↦ inner ℝ (oneRSection s) (oneRSection s)) = fun _ ↦ (1 : ℝ) :=
    funext fun s ↦ by
      change inner ℝ (1 : ℝ) (1 : ℝ) = 1
      simp
  dsimp only at hm
  rw [hconst, mvfderiv_const, zero_apply, FiberBundle.extend_apply_self,
    real_inner_comm (oneRSection t) (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ oneRSection t v)] at hm
  have hval : inner ℝ (oneRSection t) (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ oneRSection t v) = 0 := by
    linarith
  let w : ℝ := leviCivitaConnection 𝓘(ℝ, ℝ) ℝ oneRSection t v
  have hw : inner ℝ (1 : ℝ) w = 0 := hval
  rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, mul_one] at hw
  exact hw

private lemma exists_sphere_prod_adaptedFrame
    (p₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      (U₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ))
      (F : AdaptedOrthonormalFrameOn (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (p, (0 : ℝ))) U U₀),
      p₀ ∈ U ∧
      F.b 2 = prodVectorField
        (0 : Π p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, TangentSpace (𝓡 2) p)
        oneRSection := by
  obtain ⟨U, hU, hp₀U, bz, hbz_frame, hbz_orth⟩ :=
    TauCeti.exists_isLocalFrameOn_orthonormal (I := 𝓡 2) (n := ∞)
      (F := EuclideanSpace ℝ (Fin 2))
      (V := fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ TangentSpace (𝓡 2) p) p₀
  have hdim2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hdim3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by
    rw [Module.finrank_prod, hdim2, Module.finrank_self]
  let bz' : Fin 2 → Π p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, TangentSpace (𝓡 2) p :=
    fun i ↦ bz (finCongr hdim2.symm i)
  have hbz'_cmd (i : Fin 2) : ContMDiffOn (𝓡 2) (𝓡 2).tangent ∞ (T% (bz' i)) U :=
    hbz_frame.contMDiffOn (finCongr hdim2.symm i)
  have hbz'_orth (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hp : p ∈ U) :
      Orthonormal ℝ (fun i ↦ bz' i p) := by
    refine orthonormal_iff_ite.mpr fun i j ↦ ?_
    simpa [bz'] using (orthonormal_iff_ite.mp (hbz_orth p hp))
      (finCongr hdim2.symm i) (finCongr hdim2.symm j)
  let U₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) := U ×ˢ Set.univ
  have hU₀ : IsOpen U₀ := hU.prod isOpen_univ
  have hfU :
      Set.MapsTo (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (p, (0 : ℝ))) U U₀ :=
    fun p hp ↦ ⟨hp, trivial⟩
  let zeroS : Π p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, TangentSpace (𝓡 2) p := 0
  let zeroR : Π y : ℝ, TangentSpace 𝓘(ℝ, ℝ) y := 0
  have h0S : ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (T% zeroS) :=
    contMDiff_zeroSection ℝ (TangentSpace (𝓡 2))
  have h0R : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞ (T% zeroR) :=
    contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ))
  let e1 : Π q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ,
      TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℝ)) q := prodVectorField (bz' 0) zeroR
  let e2 : Π q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ,
      TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℝ)) q := prodVectorField (bz' 1) zeroR
  let e3 : Π q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ,
      TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℝ)) q := prodVectorField zeroS oneRSection
  let b : Fin 3 → Π q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ,
      TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℝ)) q := ![e1, e2, e3]
  have hb_cmd (i : Fin 3) :
      ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)).tangent ∞ (T% (b i)) U₀ := by
    intro q hq
    fin_cases i
    · exact (contMDiffAt_prodVectorField
        ((hbz'_cmd 0).contMDiffAt (hU.mem_nhds hq.1)) (h0R q.2)).contMDiffWithinAt
    · exact (contMDiffAt_prodVectorField
        ((hbz'_cmd 1).contMDiffAt (hU.mem_nhds hq.1)) (h0R q.2)).contMDiffWithinAt
    · exact (contMDiffAt_prodVectorField
        (h0S q.1) (contMDiff_oneRSection q.2)).contMDiffWithinAt
  have hb_orth (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) (hq : q ∈ U₀) :
      Orthonormal ℝ (fun i ↦ b i q) := by
    have hzz (a c : Fin 2) : inner ℝ (bz' a q.1) (bz' c q.1) = if a = c then 1 else 0 :=
      (orthonormal_iff_ite.mp (hbz'_orth q.1 hq.1)) a c
    have h11 : inner ℝ (oneRSection q.2) (oneRSection q.2) = 1 := by
      change inner ℝ (1 : ℝ) (1 : ℝ) = 1
      simp
    refine orthonormal_iff_ite.mpr fun i j ↦ ?_
    rw [inner_tangentSpace_prod]
    fin_cases i <;> fin_cases j
    · simpa [b, e1, zeroR] using hzz 0 0
    · simpa [b, e1, e2, zeroR] using hzz 0 1
    · simp [b, e1, e3, zeroS, zeroR]
    · simpa [b, e1, e2, zeroR] using hzz 1 0
    · simpa [b, e2, zeroR] using hzz 1 1
    · simp [b, e2, e3, zeroS, zeroR]
    · simp [b, e1, e3, zeroS, zeroR]
    · simp [b, e2, e3, zeroS, zeroR]
    · simpa [b, e3, zeroS] using h11
  have hadapt (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (_ : p ∈ U) (i : Fin 2) :
      mfderiv (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (q, (0 : ℝ))) p (bz' i p) =
        b i.castSucc (p, (0 : ℝ)) := by
    apply (tangentSpaceProdEquiv (p, (0 : ℝ))).injective
    rw [mfderiv_sphere_prod_zero_apply, ContinuousLinearEquiv.apply_symm_apply]
    fin_cases i
    · change (bz' 0 p, 0) =
        tangentSpaceProdEquiv (p, (0 : ℝ)) (prodVectorField (bz' 0) zeroR (p, (0 : ℝ)))
      rw [tangentSpaceProdEquiv_prodVectorField]
      rfl
    · change (bz' 1 p, 0) =
        tangentSpaceProdEquiv (p, (0 : ℝ)) (prodVectorField (bz' 1) zeroR (p, (0 : ℝ)))
      rw [tangentSpaceProdEquiv_prodVectorField]
      rfl
  exact ⟨U, U₀,
    { dim_eq := hdim2
      dim₀_eq := hdim3
      isOpen_dom := hU
      isOpen_cod := hU₀
      mapsTo := hfU
      b := b
      isLocalFrameOn_b :=
        { linearIndependent := fun {y} hy ↦ (hb_orth y hy).linearIndependent
          generating := fun {y} hy ↦ by
            have hcard : Fintype.card (Fin 3) =
                Module.finrank ℝ (TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℝ)) y) := by
              rw [Fintype.card_fin]
              exact hdim3.symm
            have hspan := (basisOfOrthonormalOfCardEqFinrank (hb_orth y hy) hcard).span_eq
            rw [coe_basisOfOrthonormalOfCardEqFinrank] at hspan
            exact hspan.ge
          contMDiffOn := hb_cmd }
      orthonormal_b := hb_orth
      bz := bz'
      isLocalFrameOn_bz :=
        { linearIndependent := fun {x} hx ↦ (hbz'_orth x hx).linearIndependent
          generating := fun {x} hx ↦ by
            have hcard : Fintype.card (Fin 2) = Module.finrank ℝ (TangentSpace (𝓡 2) x) := by
              rw [Fintype.card_fin]
              exact hdim2.symm
            have hspan := (basisOfOrthonormalOfCardEqFinrank (hbz'_orth x hx) hcard).span_eq
            rw [coe_basisOfOrthonormalOfCardEqFinrank] at hspan
            exact hspan.ge
          contMDiffOn := hbz'_cmd }
      orthonormal_bz := hbz'_orth
      tangent_adapted := hadapt }, hp₀U, rfl⟩

/-- Near any point `p₀ ∈ S²`, the totally geodesic surface `S² ↪ S² × ℝ` admits an
`AdaptedOrthonormalFrameOn` whose ambient normal `b² = (0, 1)` is parallel, so
`t₁₁ = t₁₂ = t₂₂ = 0` and `extrinsicGaussianCurvature = 0` whereas `gaussianCurvature = 1`. -/
theorem sphere_prod_real_adaptedFrame_and_extrinsic_ne_gaussianCurvature
    (p₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      (U₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ))
      (F : AdaptedOrthonormalFrameOn (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (p, (0 : ℝ))) U U₀),
      p₀ ∈ U ∧
      F.t₁₁ (p₀, (0 : ℝ)) = 0 ∧
      F.t₁₂ (p₀, (0 : ℝ)) = 0 ∧
      F.t₂₂ (p₀, (0 : ℝ)) = 0 ∧
      F.extrinsicGaussianCurvature p₀ = 0 ∧
      gaussianCurvature (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) p₀ = 1 ∧
      F.extrinsicGaussianCurvature p₀ ≠
        gaussianCurvature (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) p₀ := by
  obtain ⟨U, U₀, F, hp₀U, hFb2⟩ := exists_sphere_prod_adaptedFrame p₀
  have h0S : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (T% (0 : Π p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, TangentSpace (𝓡 2) p)) :=
    contMDiff_zeroSection ℝ (TangentSpace (𝓡 2))
  have he3_par (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ)
      (w : TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℝ)) q) :
      leviCivitaConnection ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) (F.b 2) q w = 0 := by
    have h0 : MDifferentiableAt (𝓡 2) (𝓡 2).tangent
        (T% (0 : Π p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, TangentSpace (𝓡 2) p))
        q.1 := (h0S q.1).mdifferentiableAt (by simp)
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent (T% oneRSection) q.2 :=
      (contMDiff_oneRSection q.2).mdifferentiableAt (by simp)
    rw [hFb2]
    apply (tangentSpaceProdEquiv q).injective
    rw [tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField h0 h1 w,
      (leviCivitaConnection (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).zero,
      Pi.zero_apply, zero_apply, leviCivitaConnection_oneRSection, map_zero]
    rfl
  have hy₀ : (p₀, (0 : ℝ)) ∈ U₀ := F.mapsTo hp₀U
  have ht11 : F.t₁₁ (p₀, (0 : ℝ)) = 0 := by
    rw [F.t₁₁_def, F.omega_apply hy₀, Matrix.cons_val_zero,
      he3_par (p₀, 0) (F.b 0 (p₀, 0)), inner_zero_right, neg_zero]
  have ht12 : F.t₁₂ (p₀, (0 : ℝ)) = 0 := by
    rw [F.t₁₂_def, F.omega_apply hy₀, Matrix.cons_val_zero,
      he3_par (p₀, 0) (F.b 1 (p₀, 0)), inner_zero_right, neg_zero]
  have ht22 : F.t₂₂ (p₀, (0 : ℝ)) = 0 := by
    rw [F.t₂₂_def, F.omega_apply hy₀, Matrix.cons_val_zero,
      he3_par (p₀, 0) (F.b 1 (p₀, 0)), inner_zero_right, neg_zero]
  have hext : F.extrinsicGaussianCurvature p₀ = 0 := by
    rw [F.extrinsicGaussianCurvature_def, ht11, ht12, ht22]
    norm_num
  have hK : gaussianCurvature (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) p₀ = 1 := by
    rw [gaussianCurvature_def, TauCeti.scalarCurvature_sphere (E := EuclideanSpace ℝ (Fin 3))
      (n := 2) p₀]
    norm_num
  exact ⟨U, U₀, F, hp₀U, ht11, ht12, ht22, hext, hK, by rw [hext, hK]; norm_num⟩

end CurvedAmbientCounterexample

end Papers.arxiv_2405_11562
