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

public import Papers.arxiv_2405_11562.TangentialBochner

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Normal Second Covariant Derivative of Ambient Vector Fields Along a Surface

Formalization (in Lean under standard Lean axioms) of the normal second covariant derivative
decomposition (`\overline{\nabla}^2 u(b^3, b^3)`), the auxiliary tensors `T₁`, `T₂`, `E₀`, `E₁`,
`E₂`, the iterated normal covariant derivative formula (including `\label{tekn-kaava}`), and the
normal second covariant derivative formula (`\label{normaali-lemma}`) from Section 5 of Jukka
Tuomela, *"On the restriction of various Laplace operators on submanifolds"* (`arXiv:2405.11562v1`).

## Main declarations

- `Papers.«arxiv-2405.11562».AdaptedOrthonormalFrameOn.X₃_tan`,
  `Papers.«arxiv-2405.11562».AdaptedOrthonormalFrameOn.mfderiv_X₃_tan`: intrinsic tangential vector
  field `X₃_tan = α₁ b_z^1 + α₂ b_z^2` pushing forward to `X₃ = \overline{\nabla}_{b^3} b^3` on `U`.
- `Papers.«arxiv-2405.11562».AdaptedOrthonormalFrameOn.secondCovDeriv_b2_b2_decomp`: decomposition
  of `\overline{\nabla}^2 u(b^3, b^3)` into `\overline{\nabla}_{b^3}\overline{\nabla}_{b^3} u`,
  `-df_x(\nabla_{X₃_tan} v)`, and `-S(X₃_tan, v) b^3` (lines 718–721).
- `Papers.«arxiv-2405.11562».AdaptedOrthonormalFrameOn.T₁_form`, `T₂_form`, `E₀_op`, `E₁_op`,
  `E₂_op`: auxiliary `1`-forms and endomorphisms on `T_x M` (lines 725–730, 783).
- `Papers.«arxiv-2405.11562».AdaptedOrthonormalFrameOn.mvfderiv_b2_rho_eq`,
  `Papers.«arxiv-2405.11562».AdaptedOrthonormalFrameOn.ambientCov_b2_rho_b2_eq`,
  `Papers.«arxiv-2405.11562».AdaptedOrthonormalFrameOn.ambientCov_b2_b2_eq`: equation
  `\label{tekn-kaava}` and Lemma 5.3 (lines 733–777).
- `Papers.«arxiv-2405.11562».AdaptedOrthonormalFrameOn.X₃_tan_coord_sub_intrinsicCov_eq`,
  `Papers.«arxiv-2405.11562».AdaptedOrthonormalFrameOn.secondCovDeriv_b2_b2_eq`: Lemma 5.4
  (`\label{normaali-lemma}`, lines 780–800).

## Source correspondence

- `laplace.tex`, Section 5 (lines 716–800, `\label{tekn-kaava}`,
  `\label{normaali-lemma}`).

## Formalization notes

None in this module.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Metric Module Set TauCeti
  TauCeti.Manifold VectorField
open PaperLib.Geometry.Riemannian
open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace TauCeti Topology

noncomputable section

namespace Papers.arxiv_2405_11562

namespace AdaptedOrthonormalFrameOn

/-! ### 1. Intrinsic Normal Acceleration, Ambient Frame Derivatives Along `b^3`, and Hessians -/

section NormalAccelerationAndHessian

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀]
  [RiemannianBundle (fun y : M₀ ↦ TangentSpace I₀ y)]
  [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun y : M₀ ↦ TangentSpace I₀ y)]
  {f : M → M₀} {U : Set M} {U₀ : Set M₀}
  (F : AdaptedOrthonormalFrameOn I I₀ f U U₀)

/-- Intrinsic tangential vector field `X₃_tan = α₁(f x) b_z^1 + α₂(f x) b_z^2` on `M` whose
pushforward along `f` equals the ambient normal acceleration `X₃ = \overline{\nabla}_{b^3} b^3`. -/
def X₃_tan (x : M) : TangentSpace I x :=
  F.alpha 0 (f x) • F.bz 0 x + F.alpha 1 (f x) • F.bz 1 x

theorem X₃_tan_def (x : M) :
    F.X₃_tan x = F.alpha 0 (f x) • F.bz 0 x + F.alpha 1 (f x) • F.bz 1 x := (rfl)

/-- Pushforward of `X₃_tan` along `f` equals `X₃(f x)` for `x ∈ U`. -/
theorem mfderiv_X₃_tan {x : M} (hx : x ∈ U) :
    mfderiv I I₀ f x (F.X₃_tan x) = F.X₃ (f x) := by
  rw [X₃_tan_def, F.X₃_eq (F.mapsTo hx), map_add, map_smul, map_smul, F.tangent_adapted x hx 0,
    F.tangent_adapted x hx 1]
  rfl

/-- Quarter-turn rotation of `X₃_tan`: `K(X₃_tan) = α₂ b_z^1 - α₁ b_z^2` on `U`. -/
theorem K_rot_X₃_tan {x : M} (hx : x ∈ U) :
    F.K_rot x (F.X₃_tan x) = F.alpha 1 (f x) • F.bz 0 x - F.alpha 0 (f x) • F.bz 1 x := by
  rw [X₃_tan_def, F.K_rot_add, F.K_rot_smul, F.K_rot_smul, F.K_rot_bz0 hx, F.K_rot_bz1 hx]
  module

theorem inner_X₃_tan_left (x : M) (w : TangentSpace I x) :
    inner ℝ (F.X₃_tan x) w =
      F.alpha 0 (f x) * inner ℝ (F.bz 0 x) w + F.alpha 1 (f x) * inner ℝ (F.bz 1 x) w := by
  rw [X₃_tan_def, inner_add_left, real_inner_smul_left, real_inner_smul_left]

/-- Along an isometric immersion, pairing ambient `X₃(f x)` with `df_x(w)` agrees with the
intrinsic pairing `⟪X₃_tan x, w⟫`. -/
theorem inner_X₃_mfderiv {x : M} (hx : x ∈ U) (hf : IsIsometricImmersion I I₀ ∞ f)
    (w : TangentSpace I x) :
    inner ℝ (F.X₃ (f x)) (mfderiv I I₀ f x w) = inner ℝ (F.X₃_tan x) w := by
  rw [← F.mfderiv_X₃_tan hx, hf.inner_mfderiv]

/-- Along an isometric immersion, `g₀(X₃, q)` agrees with `g(X₃_tan, q_tan)` at `x ∈ U`. -/
theorem inner_X₃_q (u : Π y : M₀, TangentSpace I₀ y) {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) :
    inner ℝ (F.X₃ (f x)) (F.q u (f x)) = inner ℝ (F.X₃_tan x) (F.q_tan u x) := by
  rw [← F.mfderiv_q_tan u hx, F.inner_X₃_mfderiv hx hf]

/-- Ambient covariant derivative of `b^1` in the normal direction `b^3`:
`\overline{\nabla}_{b^3} b^1 = -γ₃ b^2 - α₁ b^3` on `U₀`. -/
theorem ambientCov_b0_b2 {y : M₀} (hy : y ∈ U₀) :
    leviCivitaConnection I₀ M₀ (F.b 0) y (F.b 2 y) =
      (-F.gamma 2 y) • F.b 1 y - F.alpha 0 y • F.b 2 y := by
  rw [F.ambientCov_b_eq_sum hy 0 (F.b 2 y), Fin.sum_univ_three]
  have h00 : F.omega 0 0 y ![F.b 2 y] = 0 := by
    rw [F.omega_diag hy 0, ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  have h10 : F.omega 1 0 y ![F.b 2 y] = -F.gamma 2 y := by
    rw [F.omega_skew hy 1 0, ContinuousAlternatingMap.neg_apply, F.gamma_def]
  have h20 : F.omega 2 0 y ![F.b 2 y] = -F.alpha 0 y := by
    rw [F.omega_skew hy 2 0, ContinuousAlternatingMap.neg_apply, F.alpha_def 0]; rfl
  rw [h00, h10, h20]
  module

/-- Ambient covariant derivative of `b^2` in the normal direction `b^3`:
`\overline{\nabla}_{b^3} b^2 = γ₃ b^1 - α₂ b^3` on `U₀`. -/
theorem ambientCov_b1_b2 {y : M₀} (hy : y ∈ U₀) :
    leviCivitaConnection I₀ M₀ (F.b 1) y (F.b 2 y) =
      F.gamma 2 y • F.b 0 y - F.alpha 1 y • F.b 2 y := by
  rw [F.ambientCov_b_eq_sum hy 1 (F.b 2 y), Fin.sum_univ_three]
  have h01 : F.omega 0 1 y ![F.b 2 y] = F.gamma 2 y := (F.gamma_def 2 y).symm
  have h11 : F.omega 1 1 y ![F.b 2 y] = 0 := by
    rw [F.omega_diag hy 1, ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  have h21 : F.omega 2 1 y ![F.b 2 y] = -F.alpha 1 y := by
    rw [F.omega_skew hy 2 1, ContinuousAlternatingMap.neg_apply, F.alpha_def 1]; rfl
  rw [h01, h11, h21]
  module

/-- Iterated normal directional derivative `b^3(b^3(φ))` in terms of the Riemannian Hessian and
the normal acceleration `X₃`: `b^3(b^3(φ)) = (∇² φ)(b^3, b^3) + X₃(φ)` on `U₀`. -/
theorem mvfderiv_b2_b2_eq_hessian_add_X₃ {φ : M₀ → ℝ} {y : M₀} (hy : y ∈ U₀)
    (hφ : ContMDiffAt I₀ 𝓘(ℝ) 2 φ y) :
    mvfderiv I₀ (fun z ↦ mvfderiv I₀ φ z (F.b 2 z)) y (F.b 2 y) =
      hessian I₀ φ y (F.b 2 y) (F.b 2 y) + mvfderiv I₀ φ y (F.X₃ y) := by
  have hh := hessian_apply_eq_mvfderiv_sub y hφ (F.b 2) (F.b 2) (F.b_mdifferentiableAt hy 2)
  rw [← F.X₃_def y] at hh
  linarith

/-- Mixed directional derivative `b^3(b^j(φ))` in terms of the symmetric Riemannian Hessian:
`b^3(b^j(φ)) = (∇² φ)(b^j, b^3) + (\overline{\nabla}_{b^3} b^j)(φ)` on `U₀`. -/
theorem mvfderiv_b2_b_eq_hessian_add {φ : M₀ → ℝ} {y : M₀} (hy : y ∈ U₀) (j : Fin 3)
    (hφ : ContMDiffAt I₀ 𝓘(ℝ) 2 φ y) :
    mvfderiv I₀ (fun z ↦ mvfderiv I₀ φ z (F.b j z)) y (F.b 2 y) =
      hessian I₀ φ y (F.b j y) (F.b 2 y) +
        mvfderiv I₀ φ y (leviCivitaConnection I₀ M₀ (F.b j) y (F.b 2 y)) := by
  have hh := hessian_apply_eq_mvfderiv_sub y hφ (F.b 2) (F.b j) (F.b_mdifferentiableAt hy j)
  rw [hessian_symm y hφ (F.b 2 y) (F.b j y)] at hh
  linarith

theorem contMDiffOn_inner_b {u : Π y : M₀, TangentSpace I₀ y} (hu : CMDiff ∞ (T% u)) (j : Fin 3) :
    ContMDiffOn I₀ 𝓘(ℝ) ∞ (fun y ↦ inner ℝ (F.b j y) (u y)) U₀ :=
  fun y hy ↦ ContMDiffWithinAt.inner_bundle (IB := I₀)
    (F.isLocalFrameOn_b.contMDiffOn j y hy) (hu.contMDiffOn y hy)

theorem contMDiffOn_mvfderiv_inner_b {u : Π y : M₀, TangentSpace I₀ y} (hu : CMDiff ∞ (T% u))
    (j k : Fin 3) :
    ContMDiffOn I₀ 𝓘(ℝ) ∞
      (fun y ↦ mvfderiv I₀ (fun z ↦ inner ℝ (F.b j z) (u z)) y (F.b k y)) U₀ :=
  (F.contMDiffOn_inner_b hu j).contMDiffOn_mvfderiv_apply F.isOpen_cod
    (F.isLocalFrameOn_b.contMDiffOn k) (by simp)

/-- Along an isometric immersion where `u` restricts to `v` near `x ∈ U`, any tangential
directional derivative `df_x(w)` of `u^j = ⟪b^j, u⟫` (`j = 0, 1`) equals `w(v^j)`. -/
theorem mvfderiv_inner_b_castSucc_apply_mfderiv {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) {u : Π y : M₀, TangentSpace I₀ y}
    (hu : MDiffAt (T% u) (f x)) {v : Π z : M, TangentSpace I z}
    (huv : ∀ᶠ z in 𝓝 x, u (f z) = mfderiv I I₀ f z (v z)) (j : Fin 2) (w : TangentSpace I x) :
    mvfderiv I₀ (fun y ↦ inner ℝ (F.b j.castSucc y) (u y)) (f x) (mfderiv I I₀ f x w) =
      mvfderiv I (fun z ↦ inner ℝ (F.bz j z) (v z)) x w := by
  have hy := F.mapsTo hx
  have hmd : MDiffAt (fun y ↦ inner ℝ (F.b j.castSucc y) (u y)) (f x) :=
    MDifferentiableAt.inner_bundle (IB := I₀) (F.b_mdifferentiableAt hy j.castSucc) hu
  have hev : ((fun y ↦ inner ℝ (F.b j.castSucc y) (u y)) ∘ f) =ᶠ[𝓝 x]
      fun z ↦ inner ℝ (F.bz j z) (v z) := by
    filter_upwards [huv, F.isOpen_dom.mem_nhds hx] with z hz hzU
    simp only [Function.comp_apply, hz, ← F.tangent_adapted z hzU j, hf.inner_mfderiv]
  rw [← mvfderiv_comp_apply x hmd (hf.mdifferentiableAt (by simp) x) w, hev.mvfderiv_eq]

/-- Along an isometric immersion where `u` is tangent to `M` near `x ∈ U`, any tangential
directional derivative `df_x(w)` of the normal component `u^3 = ⟪b^3, u⟫` vanishes. -/
theorem mvfderiv_inner_b2_apply_mfderiv {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) {u : Π y : M₀, TangentSpace I₀ y}
    (hu : MDiffAt (T% u) (f x)) {v : Π z : M, TangentSpace I z}
    (huv : ∀ᶠ z in 𝓝 x, u (f z) = mfderiv I I₀ f z (v z)) (w : TangentSpace I x) :
    mvfderiv I₀ (fun y ↦ inner ℝ (F.b 2 y) (u y)) (f x) (mfderiv I I₀ f x w) = 0 := by
  have hy := F.mapsTo hx
  have hmd : MDiffAt (fun y ↦ inner ℝ (F.b 2 y) (u y)) (f x) :=
    MDifferentiableAt.inner_bundle (IB := I₀) (F.b_mdifferentiableAt hy 2) hu
  have hev : ((fun y ↦ inner ℝ (F.b 2 y) (u y)) ∘ f) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [huv, F.isOpen_dom.mem_nhds hx] with z hz hzU
    simp only [Function.comp_apply, hz, F.b2_inner_mfderiv hzU]
  rw [← mvfderiv_comp_apply x hmd (hf.mdifferentiableAt (by simp) x) w, hev.mvfderiv_eq,
    mvfderiv_const, zero_apply]

section GaussDecomp

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [I.Boundaryless] [T2Space M] [T2Space M₀]

/-- Decomposition of `(∇² u)(b^3, b^3)` along `M` into `\overline{\nabla}_{b^3}
\overline{\nabla}_{b^3} u`, `-df_x(\nabla_{X₃_tan} v)`, and `-S(X₃_tan, v) b^3`. -/
theorem secondCovDeriv_b2_b2_decomp {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) {u : Π y : M₀, TangentSpace I₀ y} (hu : CMDiff ∞ (T% u))
    {v : Π z : M, TangentSpace I z} (hv : MDiffAt (T% v) x)
    (huv : ∀ᶠ z in 𝓝 x, u (f z) = mfderiv I I₀ f z (v z)) :
    (leviCivitaConnection I₀ M₀).secondCovariantDerivative
        (leviCivitaConnection I₀ M₀) u (f x) (F.b 2 (f x)) (F.b 2 (f x)) =
      leviCivitaConnection I₀ M₀
          (fun y ↦ leviCivitaConnection I₀ M₀ u y (F.b 2 y)) (f x) (F.b 2 (f x)) -
        mfderiv I I₀ f x (leviCivitaConnection I M v x (F.X₃_tan x)) -
        F.secondFundForm x (F.X₃_tan x) (v x) • F.b 2 (f x) := by
  have hy := F.mapsTo hx
  rw [F.secondCovDeriv_b_eq hu hy 2 (F.b 2 (f x)), ← F.X₃_def, ← F.mfderiv_X₃_tan hx,
    F.ambientCov_eq_mfderiv_add_secondFundForm hx hf ((hu (f x)).mdifferentiableAt (by simp)) hv
      huv (F.X₃_tan x)]
  abel

end GaussDecomp

end NormalAccelerationAndHessian

/-! ### 2. Normal-Direction Auxiliary Tensors `T₁`, `T₂`, `E₀`, `E₁`, `E₂` -/

section NormalAuxiliaryTensors

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀]
  [RiemannianBundle (fun y : M₀ ↦ TangentSpace I₀ y)]
  [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun y : M₀ ↦ TangentSpace I₀ y)]
  {f : M → M₀} {U : Set M} {U₀ : Set M₀}
  (F : AdaptedOrthonormalFrameOn I I₀ f U U₀)

/-- Auxiliary `1`-form `T₁ = b^3(α₁) θ_z^1 + b^3(α₂) θ_z^2` on `T_x M`. -/
def T₁_form (x : M) (v : TangentSpace I x) : ℝ :=
  mvfderiv I₀ (F.alpha 0) (f x) (F.b 2 (f x)) * inner ℝ (F.bz 0 x) v +
    mvfderiv I₀ (F.alpha 1) (f x) (F.b 2 (f x)) * inner ℝ (F.bz 1 x) v

theorem T₁_form_def (x : M) (v : TangentSpace I x) :
    F.T₁_form x v =
      mvfderiv I₀ (F.alpha 0) (f x) (F.b 2 (f x)) * inner ℝ (F.bz 0 x) v +
        mvfderiv I₀ (F.alpha 1) (f x) (F.b 2 (f x)) * inner ℝ (F.bz 1 x) v := (rfl)

/-- Auxiliary `1`-form `T₂ = γ₃ ♭(K X₃_tan) - T₁` on `T_x M`. -/
def T₂_form (x : M) (v : TangentSpace I x) : ℝ :=
  F.gamma 2 (f x) * inner ℝ (F.K_rot x (F.X₃_tan x)) v - F.T₁_form x v

theorem T₂_form_def (x : M) (v : TangentSpace I x) :
    F.T₂_form x v =
      F.gamma 2 (f x) * inner ℝ (F.K_rot x (F.X₃_tan x)) v - F.T₁_form x v := (rfl)

/-- Rank-one symmetric endomorphism `E₀(v) = ⟪X₃_tan, v⟫ X₃_tan` (`♭ X₃ ⊗ ♭ X₃`) on `T_x M`. -/
def E₀_op (x : M) (v : TangentSpace I x) : TangentSpace I x :=
  inner ℝ (F.X₃_tan x) v • F.X₃_tan x

theorem E₀_op_def (x : M) (v : TangentSpace I x) :
    F.E₀_op x v = inner ℝ (F.X₃_tan x) v • F.X₃_tan x := (rfl)

/-- Endomorphism `E₁(v) = E₀(v) + b^3(γ₃) K(v) - γ₃² v` on `T_x M`. -/
def E₁_op (x : M) (v : TangentSpace I x) : TangentSpace I x :=
  F.E₀_op x v + mvfderiv I₀ (F.gamma 2) (f x) (F.b 2 (f x)) • F.K_rot x v -
    (F.gamma 2 (f x) ^ 2) • v

theorem E₁_op_def (x : M) (v : TangentSpace I x) :
    F.E₁_op x v =
      F.E₀_op x v + mvfderiv I₀ (F.gamma 2) (f x) (F.b 2 (f x)) • F.K_rot x v -
        (F.gamma 2 (f x) ^ 2) • v := (rfl)

/-- Endomorphism `E₂(v) = E₁(v) - ⟪X₃_tan, w⟫ K(v)` on `T_x M`. -/
def E₂_op (x : M) (v : TangentSpace I x) : TangentSpace I x :=
  F.E₁_op x v - inner ℝ (F.X₃_tan x) (F.w_vec x) • F.K_rot x v

theorem E₂_op_def (x : M) (v : TangentSpace I x) :
    F.E₂_op x v = F.E₁_op x v - inner ℝ (F.X₃_tan x) (F.w_vec x) • F.K_rot x v := (rfl)

end NormalAuxiliaryTensors

/-! ### 3. Iterated Normal Covariant Derivative Formula -/

section NormalIteratedCovariantDerivative

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀]
  [RiemannianBundle (fun y : M₀ ↦ TangentSpace I₀ y)]
  [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun y : M₀ ↦ TangentSpace I₀ y)]
  {f : M → M₀} {U : Set M} {U₀ : Set M₀}
  (F : AdaptedOrthonormalFrameOn I I₀ f U U₀)

/-- Normal covariant derivative of `q(u) = b^3(u^1) b^1 + b^3(u^2) b^2` evaluated along `M`:
`\overline{\nabla}_{b^3} q = ((∇² u^1)(b^3, b^3) + X₃_tan(v^1)) b^1 +
((∇² u^2)(b^3, b^3) + X₃_tan(v^2)) b^2 + γ₃ K q - g(X₃, q) b^3`. -/
theorem ambientCov_b2_q_eq {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) {u : Π y : M₀, TangentSpace I₀ y} (hu : CMDiff ∞ (T% u))
    {v : Π z : M, TangentSpace I z}
    (huv : ∀ᶠ z in 𝓝 x, u (f z) = mfderiv I I₀ f z (v z)) :
    leviCivitaConnection I₀ M₀ (F.q u) (f x) (F.b 2 (f x)) =
      mfderiv I I₀ f x
          ((hessian I₀ (fun z ↦ inner ℝ (F.b 0 z) (u z)) (f x) (F.b 2 (f x)) (F.b 2 (f x)) +
              mvfderiv I (fun z ↦ inner ℝ (F.bz 0 z) (v z)) x (F.X₃_tan x)) • F.bz 0 x +
            (hessian I₀ (fun z ↦ inner ℝ (F.b 1 z) (u z)) (f x) (F.b 2 (f x)) (F.b 2 (f x)) +
              mvfderiv I (fun z ↦ inner ℝ (F.bz 1 z) (v z)) x (F.X₃_tan x)) • F.bz 1 x +
            F.gamma 2 (f x) • F.K_rot x (F.q_tan u x)) -
        inner ℝ (F.X₃_tan x) (F.q_tan u x) • F.b 2 (f x) := by
  have hy := F.mapsTo hx
  let c0 : M₀ → ℝ := fun y ↦ mvfderiv I₀ (fun z ↦ inner ℝ (F.b 0 z) (u z)) y (F.b 2 y)
  let c1 : M₀ → ℝ := fun y ↦ mvfderiv I₀ (fun z ↦ inner ℝ (F.b 1 z) (u z)) y (F.b 2 y)
  have hc0_md : MDiffAt c0 (f x) :=
    ((F.contMDiffOn_mvfderiv_inner_b hu 0 2).contMDiffAt
      (F.isOpen_cod.mem_nhds hy)).mdifferentiableAt (by simp)
  have hc1_md : MDiffAt c1 (f x) :=
    ((F.contMDiffOn_mvfderiv_inner_b hu 1 2).contMDiffAt
      (F.isOpen_cod.mem_nhds hy)).mdifferentiableAt (by simp)
  have hq_eq : F.q u = c0 • F.b 0 + c1 • F.b 1 := funext fun y ↦ F.q_def u y
  rw [hq_eq, (leviCivitaConnection I₀ M₀).isCovariantDerivativeOnUniv.add
      (hc0_md.smul_section (F.b_mdifferentiableAt hy 0))
      (hc1_md.smul_section (F.b_mdifferentiableAt hy 1)),
    add_apply,
    (leviCivitaConnection I₀ M₀).covariantDerivative_smul_section_apply hc0_md
      (F.b_mdifferentiableAt hy 0),
    (leviCivitaConnection I₀ M₀).covariantDerivative_smul_section_apply hc1_md
      (F.b_mdifferentiableAt hy 1)]
  have hu0_2 : ContMDiffAt I₀ 𝓘(ℝ) 2 (fun z ↦ inner ℝ (F.b 0 z) (u z)) (f x) :=
    ((F.contMDiffOn_inner_b hu 0).contMDiffAt (F.isOpen_cod.mem_nhds hy)).of_le (by simp)
  have hu1_2 : ContMDiffAt I₀ 𝓘(ℝ) 2 (fun z ↦ inner ℝ (F.b 1 z) (u z)) (f x) :=
    ((F.contMDiffOn_inner_b hu 1).contMDiffAt (F.isOpen_cod.mem_nhds hy)).of_le (by simp)
  have hdc0 : mvfderiv I₀ c0 (f x) (F.b 2 (f x)) =
      hessian I₀ (fun z ↦ inner ℝ (F.b 0 z) (u z)) (f x) (F.b 2 (f x)) (F.b 2 (f x)) +
        mvfderiv I (fun z ↦ inner ℝ (F.bz 0 z) (v z)) x (F.X₃_tan x) := by
    rw [F.mvfderiv_b2_b2_eq_hessian_add_X₃ hy hu0_2, ← F.mfderiv_X₃_tan hx]
    have hx3 := F.mvfderiv_inner_b_castSucc_apply_mfderiv hx hf
      ((hu (f x)).mdifferentiableAt (by simp)) huv 0 (F.X₃_tan x)
    have h0 : (0 : Fin 2).castSucc = (0 : Fin 3) := (rfl)
    rw [h0] at hx3
    rw [hx3]
  have hdc1 : mvfderiv I₀ c1 (f x) (F.b 2 (f x)) =
      hessian I₀ (fun z ↦ inner ℝ (F.b 1 z) (u z)) (f x) (F.b 2 (f x)) (F.b 2 (f x)) +
        mvfderiv I (fun z ↦ inner ℝ (F.bz 1 z) (v z)) x (F.X₃_tan x) := by
    rw [F.mvfderiv_b2_b2_eq_hessian_add_X₃ hy hu1_2, ← F.mfderiv_X₃_tan hx]
    have hx3 := F.mvfderiv_inner_b_castSucc_apply_mfderiv hx hf
      ((hu (f x)).mdifferentiableAt (by simp)) huv 1 (F.X₃_tan x)
    have h1 : (1 : Fin 2).castSucc = (1 : Fin 3) := (rfl)
    rw [h1] at hx3
    rw [hx3]
  have hKq : F.K_rot x (F.q_tan u x) = c1 (f x) • F.bz 0 x - c0 (f x) • F.bz 1 x := by
    rw [q_tan_def, F.K_rot_add, F.K_rot_smul, F.K_rot_smul, F.K_rot_bz0 hx, F.K_rot_bz1 hx]
    dsimp only [c0, c1]
    module
  have hXq : inner ℝ (F.X₃_tan x) (F.q_tan u x) =
      F.alpha 0 (f x) * c0 (f x) + F.alpha 1 (f x) * c1 (f x) := by
    rw [F.inner_X₃_tan_left, q_tan_def]
    have hb00 : inner ℝ (F.bz 0 x) (F.bz 0 x) = 1 := by simpa using F.bz_inner hx 0 0
    have hb01 : inner ℝ (F.bz 0 x) (F.bz 1 x) = 0 := by simpa using F.bz_inner hx 0 1
    have hb10 : inner ℝ (F.bz 1 x) (F.bz 0 x) = 0 := by simpa using F.bz_inner hx 1 0
    have hb11 : inner ℝ (F.bz 1 x) (F.bz 1 x) = 1 := by simpa using F.bz_inner hx 1 1
    simp only [inner_add_right, real_inner_smul_right, hb00, hb01, hb10, hb11]
    dsimp only [c0, c1]
    ring
  have hb0 : F.b 0 (f x) = mfderiv I I₀ f x (F.bz 0 x) := (F.tangent_adapted x hx 0).symm
  have hb1 : F.b 1 (f x) = mfderiv I I₀ f x (F.bz 1 x) := (F.tangent_adapted x hx 1).symm
  rw [hdc0, hdc1, F.ambientCov_b0_b2 hy, F.ambientCov_b1_b2 hy, hKq, hXq, hb0, hb1]
  simp only [map_add, map_sub, map_smul, smul_sub, smul_smul, add_smul]
  module

/-- Normal covariant derivative of `u^3 X₃` evaluated along `M`:
`\overline{\nabla}_{b^3}(u^3 X₃) = df_x(ρ X₃_tan + E₀ v)`. -/
theorem ambientCov_b2_u3_X₃_eq {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) {u : Π y : M₀, TangentSpace I₀ y}
    (hu : MDiffAt (T% u) (f x)) {v : Π z : M, TangentSpace I z}
    (hux : u (f x) = mfderiv I I₀ f x (v x)) :
    leviCivitaConnection I₀ M₀ (fun y ↦ inner ℝ (F.b 2 y) (u y) • F.X₃ y) (f x) (F.b 2 (f x)) =
      mfderiv I I₀ f x (F.rho u (f x) • F.X₃_tan x + F.E₀_op x (v x)) := by
  have hy := F.mapsTo hx
  have hu3_md : MDiffAt (fun y ↦ inner ℝ (F.b 2 y) (u y)) (f x) :=
    MDifferentiableAt.inner_bundle (IB := I₀) (F.b_mdifferentiableAt hy 2) hu
  have hX₃_md : MDiffAt (T% F.X₃) (f x) :=
    (F.contMDiffOn_X₃.contMDiffAt (F.isOpen_cod.mem_nhds hy)).mdifferentiableAt (by simp)
  have hu3_zero : inner ℝ (F.b 2 (f x)) (u (f x)) = 0 := by
    rw [hux]
    exact F.b2_inner_mfderiv hx (v x)
  have hdu3 : mvfderiv I₀ (fun y ↦ inner ℝ (F.b 2 y) (u y)) (f x) (F.b 2 (f x)) =
      F.rho u (f x) + inner ℝ (F.X₃_tan x) (v x) := by
    have hr := F.rho_def u (f x)
    rw [hux, F.inner_X₃_mfderiv hx hf] at hr
    linarith
  change leviCivitaConnection I₀ M₀ ((fun y ↦ inner ℝ (F.b 2 y) (u y)) • F.X₃) (f x)
      (F.b 2 (f x)) = _
  rw [(leviCivitaConnection I₀ M₀).covariantDerivative_smul_section_apply hu3_md hX₃_md,
    hu3_zero, zero_smul, zero_add, hdu3, ← F.mfderiv_X₃_tan hx, E₀_op_def, map_add, map_smul,
    map_smul, add_smul]

/-- Normal covariant derivative of `γ₃(u^2 b^1 - u^1 b^2)` evaluated along `M`:
`\overline{\nabla}_{b^3}(γ₃(u^2 b^1 - u^1 b^2)) = df_x(γ₃ K q + b^3(γ₃) K v - γ₃² v) +
γ₃ ⟪K X₃_tan, v⟫ b^3`. -/
theorem ambientCov_b2_gamma2_K_eq {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) {u : Π y : M₀, TangentSpace I₀ y}
    (hu : MDiffAt (T% u) (f x)) {v : Π z : M, TangentSpace I z}
    (hux : u (f x) = mfderiv I I₀ f x (v x)) :
    leviCivitaConnection I₀ M₀
        (fun y ↦ F.gamma 2 y •
          (inner ℝ (F.b 1 y) (u y) • F.b 0 y - inner ℝ (F.b 0 y) (u y) • F.b 1 y))
        (f x) (F.b 2 (f x)) =
      mfderiv I I₀ f x (F.gamma 2 (f x) • F.K_rot x (F.q_tan u x) +
          mvfderiv I₀ (F.gamma 2) (f x) (F.b 2 (f x)) • F.K_rot x (v x) -
          (F.gamma 2 (f x) ^ 2) • v x) +
        (F.gamma 2 (f x) * inner ℝ (F.K_rot x (F.X₃_tan x)) (v x)) • F.b 2 (f x) := by
  have hy := F.mapsTo hx
  let u0 : M₀ → ℝ := fun y ↦ inner ℝ (F.b 0 y) (u y)
  let u1 : M₀ → ℝ := fun y ↦ inner ℝ (F.b 1 y) (u y)
  let WK : Π y : M₀, TangentSpace I₀ y := u1 • F.b 0 - u0 • F.b 1
  have hu0_md : MDiffAt u0 (f x) :=
    MDifferentiableAt.inner_bundle (IB := I₀) (F.b_mdifferentiableAt hy 0) hu
  have hu1_md : MDiffAt u1 (f x) :=
    MDifferentiableAt.inner_bundle (IB := I₀) (F.b_mdifferentiableAt hy 1) hu
  have hg2_md : MDiffAt (F.gamma 2) (f x) :=
    (F.contMDiffOn_gamma 2 |>.contMDiffAt (F.isOpen_cod.mem_nhds hy)).mdifferentiableAt (by simp)
  have hWK_md : MDiffAt (T% WK) (f x) :=
    mdifferentiableAt_sub_section
      (hu1_md.smul_section (F.b_mdifferentiableAt hy 0))
      (hu0_md.smul_section (F.b_mdifferentiableAt hy 1))
  have hb0 : F.b 0 (f x) = mfderiv I I₀ f x (F.bz 0 x) := (F.tangent_adapted x hx 0).symm
  have hb1 : F.b 1 (f x) = mfderiv I I₀ f x (F.bz 1 x) := (F.tangent_adapted x hx 1).symm
  have hu0_val : u0 (f x) = inner ℝ (F.bz 0 x) (v x) := by
    dsimp only [u0]
    rw [hux, hb0, hf.inner_mfderiv]
  have hu1_val : u1 (f x) = inner ℝ (F.bz 1 x) (v x) := by
    dsimp only [u1]
    rw [hux, hb1, hf.inner_mfderiv]
  have hWK_val : WK (f x) = mfderiv I I₀ f x (F.K_rot x (v x)) := by
    change u1 (f x) • F.b 0 (f x) - u0 (f x) • F.b 1 (f x) = _
    rw [hu0_val, hu1_val, K_rot_def, map_sub, map_smul, map_smul, ← hb0, ← hb1]
  have hWK_cov : leviCivitaConnection I₀ M₀ WK (f x) (F.b 2 (f x)) =
      mfderiv I I₀ f x (F.K_rot x (F.q_tan u x) - F.gamma 2 (f x) • v x) +
        inner ℝ (F.K_rot x (F.X₃_tan x)) (v x) • F.b 2 (f x) := by
    dsimp only [WK]
    rw [(leviCivitaConnection I₀ M₀).isCovariantDerivativeOnUniv.sub
        (hu1_md.smul_section (F.b_mdifferentiableAt hy 0))
        (hu0_md.smul_section (F.b_mdifferentiableAt hy 1)),
      sub_apply,
      (leviCivitaConnection I₀ M₀).covariantDerivative_smul_section_apply hu1_md
        (F.b_mdifferentiableAt hy 0),
      (leviCivitaConnection I₀ M₀).covariantDerivative_smul_section_apply hu0_md
        (F.b_mdifferentiableAt hy 1),
      F.ambientCov_b0_b2 hy, F.ambientCov_b1_b2 hy, hu0_val, hu1_val, hb0, hb1]
    have hKq : F.K_rot x (F.q_tan u x) =
        mvfderiv I₀ u1 (f x) (F.b 2 (f x)) • F.bz 0 x -
          mvfderiv I₀ u0 (f x) (F.b 2 (f x)) • F.bz 1 x := by
      rw [q_tan_def, F.K_rot_add, F.K_rot_smul, F.K_rot_smul, F.K_rot_bz0 hx, F.K_rot_bz1 hx]
      dsimp only [u0, u1]
      module
    have hv_smul : F.gamma 2 (f x) • v x =
        (F.gamma 2 (f x) * inner ℝ (F.bz 0 x) (v x)) • F.bz 0 x +
          (F.gamma 2 (f x) * inner ℝ (F.bz 1 x) (v x)) • F.bz 1 x := by
      have hv_repr := F.bz_repr hx (v x)
      rw [Fin.sum_univ_two] at hv_repr
      conv_lhs => rw [hv_repr]
      module
    have hKX : inner ℝ (F.K_rot x (F.X₃_tan x)) (v x) =
        F.alpha 1 (f x) * inner ℝ (F.bz 0 x) (v x) -
          F.alpha 0 (f x) * inner ℝ (F.bz 1 x) (v x) := by
      rw [F.K_rot_X₃_tan hx, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    rw [hKq, hv_smul, hKX]
    simp only [map_add, map_sub, map_smul, smul_sub, smul_smul, sub_smul]
    module
  change leviCivitaConnection I₀ M₀ (F.gamma 2 • WK) (f x) (F.b 2 (f x)) = _
  rw [(leviCivitaConnection I₀ M₀).covariantDerivative_smul_section_apply hg2_md hWK_md,
    hWK_val, hWK_cov]
  simp only [map_add, map_sub, map_smul, smul_add, smul_sub, smul_smul]
  module

/-- Normal directional derivative of `α₁ u^1 + α₂ u^2` evaluated along `M`:
`b^3(α₁ u^1 + α₂ u^2) = g(X₃_tan, q_tan) + T₁ v`. -/
theorem mvfderiv_b2_alpha_u_eq {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) {u : Π y : M₀, TangentSpace I₀ y}
    (hu : MDiffAt (T% u) (f x)) {v : Π z : M, TangentSpace I z}
    (hux : u (f x) = mfderiv I I₀ f x (v x)) :
    mvfderiv I₀
        (fun y ↦ F.alpha 0 y * inner ℝ (F.b 0 y) (u y) +
          F.alpha 1 y * inner ℝ (F.b 1 y) (u y))
        (f x) (F.b 2 (f x)) =
      inner ℝ (F.X₃_tan x) (F.q_tan u x) + F.T₁_form x (v x) := by
  have hy := F.mapsTo hx
  let u0 : M₀ → ℝ := fun y ↦ inner ℝ (F.b 0 y) (u y)
  let u1 : M₀ → ℝ := fun y ↦ inner ℝ (F.b 1 y) (u y)
  have ha0_md : MDiffAt (F.alpha 0) (f x) :=
    ((F.contMDiffOn_alpha 0).contMDiffAt (F.isOpen_cod.mem_nhds hy)).mdifferentiableAt (by simp)
  have ha1_md : MDiffAt (F.alpha 1) (f x) :=
    ((F.contMDiffOn_alpha 1).contMDiffAt (F.isOpen_cod.mem_nhds hy)).mdifferentiableAt (by simp)
  have hu0_md : MDiffAt u0 (f x) :=
    MDifferentiableAt.inner_bundle (IB := I₀) (F.b_mdifferentiableAt hy 0) hu
  have hu1_md : MDiffAt u1 (f x) :=
    MDifferentiableAt.inner_bundle (IB := I₀) (F.b_mdifferentiableAt hy 1) hu
  have hb0 : F.b 0 (f x) = mfderiv I I₀ f x (F.bz 0 x) := (F.tangent_adapted x hx 0).symm
  have hb1 : F.b 1 (f x) = mfderiv I I₀ f x (F.bz 1 x) := (F.tangent_adapted x hx 1).symm
  have hu0_val : u0 (f x) = inner ℝ (F.bz 0 x) (v x) := by
    dsimp only [u0]
    rw [hux, hb0, hf.inner_mfderiv]
  have hu1_val : u1 (f x) = inner ℝ (F.bz 1 x) (v x) := by
    dsimp only [u1]
    rw [hux, hb1, hf.inner_mfderiv]
  have hXq : inner ℝ (F.X₃_tan x) (F.q_tan u x) =
      F.alpha 0 (f x) * mvfderiv I₀ u0 (f x) (F.b 2 (f x)) +
        F.alpha 1 (f x) * mvfderiv I₀ u1 (f x) (F.b 2 (f x)) := by
    rw [F.inner_X₃_tan_left, q_tan_def]
    have hb00 : inner ℝ (F.bz 0 x) (F.bz 0 x) = 1 := by simpa using F.bz_inner hx 0 0
    have hb01 : inner ℝ (F.bz 0 x) (F.bz 1 x) = 0 := by simpa using F.bz_inner hx 0 1
    have hb10 : inner ℝ (F.bz 1 x) (F.bz 0 x) = 0 := by simpa using F.bz_inner hx 1 0
    have hb11 : inner ℝ (F.bz 1 x) (F.bz 1 x) = 1 := by simpa using F.bz_inner hx 1 1
    simp only [inner_add_right, real_inner_smul_right, hb00, hb01, hb10, hb11]
    dsimp only [u0, u1]
    ring
  change mvfderiv I₀ (F.alpha 0 * u0 + F.alpha 1 * u1) (f x) (F.b 2 (f x)) = _
  rw [mvfderiv_add (ha0_md.mul hu0_md) (ha1_md.mul hu1_md), add_apply,
    mvfderiv_mul ha0_md hu0_md, mvfderiv_mul ha1_md hu1_md, add_apply, add_apply,
    smul_apply, smul_apply, smul_apply, smul_apply, hu0_val, hu1_val, hXq, T₁_form_def]
  simp only [smul_eq_mul]
  ring

private theorem contMDiffOn_rho {u : Π y : M₀, TangentSpace I₀ y} (hu : CMDiff ∞ (T% u)) :
    ContMDiffOn I₀ 𝓘(ℝ) ∞ (F.rho u) U₀ := by
  refine (((F.contMDiffOn_mvfderiv_inner_b hu 2 2).sub
      ((F.contMDiffOn_alpha 0).mul (F.contMDiffOn_inner_b hu 0))).sub
      ((F.contMDiffOn_alpha 1).mul (F.contMDiffOn_inner_b hu 1))).congr fun y hy ↦ ?_
  exact F.rho_eq hy

/-- Normal directional derivative of the compatibility defect `ρ(u)` evaluated along `M`:
`b^3(ρ) = (∇² u^3)(b^3, b^3) - T₁ v - g(X₃_tan, q_tan)`. -/
theorem mvfderiv_b2_rho_eq {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) {u : Π y : M₀, TangentSpace I₀ y} (hu : CMDiff ∞ (T% u))
    {v : Π z : M, TangentSpace I z}
    (huv : ∀ᶠ z in 𝓝 x, u (f z) = mfderiv I I₀ f z (v z)) :
    mvfderiv I₀ (F.rho u) (f x) (F.b 2 (f x)) =
      hessian I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) (f x) (F.b 2 (f x)) (F.b 2 (f x)) -
        F.T₁_form x (v x) - inner ℝ (F.X₃_tan x) (F.q_tan u x) := by
  have hy := F.mapsTo hx
  let du2 : M₀ → ℝ := fun y ↦ mvfderiv I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) y (F.b 2 y)
  let au : M₀ → ℝ := fun y ↦
    F.alpha 0 y * inner ℝ (F.b 0 y) (u y) + F.alpha 1 y * inner ℝ (F.b 1 y) (u y)
  have hrho_ev : F.rho u =ᶠ[𝓝 (f x)] (du2 - au) := by
    filter_upwards [F.isOpen_cod.mem_nhds hy] with y hy'
    simp only [Pi.sub_apply, F.rho_eq hy', du2, au]
    ring
  have hdu2_md : MDiffAt du2 (f x) :=
    ((F.contMDiffOn_mvfderiv_inner_b hu 2 2).contMDiffAt
      (F.isOpen_cod.mem_nhds hy)).mdifferentiableAt (by simp)
  have hau_md : MDiffAt au (f x) := by
    have ha0 : MDiffAt (F.alpha 0) (f x) :=
      ((F.contMDiffOn_alpha 0).contMDiffAt (F.isOpen_cod.mem_nhds hy)).mdifferentiableAt (by simp)
    have ha1 : MDiffAt (F.alpha 1) (f x) :=
      ((F.contMDiffOn_alpha 1).contMDiffAt (F.isOpen_cod.mem_nhds hy)).mdifferentiableAt (by simp)
    have hu0 : MDiffAt (fun y ↦ inner ℝ (F.b 0 y) (u y)) (f x) :=
      MDifferentiableAt.inner_bundle (IB := I₀) (F.b_mdifferentiableAt hy 0)
        ((hu (f x)).mdifferentiableAt (by simp))
    have hu1 : MDiffAt (fun y ↦ inner ℝ (F.b 1 y) (u y)) (f x) :=
      MDifferentiableAt.inner_bundle (IB := I₀) (F.b_mdifferentiableAt hy 1)
        ((hu (f x)).mdifferentiableAt (by simp))
    exact (ha0.mul hu0).add (ha1.mul hu1)
  have hu2_2 : ContMDiffAt I₀ 𝓘(ℝ) 2 (fun z ↦ inner ℝ (F.b 2 z) (u z)) (f x) :=
    ((F.contMDiffOn_inner_b hu 2).contMDiffAt (F.isOpen_cod.mem_nhds hy)).of_le (by simp)
  have hd_du2 : mvfderiv I₀ du2 (f x) (F.b 2 (f x)) =
      hessian I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) (f x) (F.b 2 (f x)) (F.b 2 (f x)) := by
    rw [F.mvfderiv_b2_b2_eq_hessian_add_X₃ hy hu2_2, ← F.mfderiv_X₃_tan hx,
      F.mvfderiv_inner_b2_apply_mfderiv hx hf ((hu (f x)).mdifferentiableAt (by simp)) huv,
      add_zero]
  rw [hrho_ev.mvfderiv_eq, mvfderiv_sub hdu2_md hau_md, sub_apply, hd_du2,
    F.mvfderiv_b2_alpha_u_eq hx hf ((hu (f x)).mdifferentiableAt (by simp)) huv.self_of_nhds]
  ring

/-- Normal covariant derivative of `ρ b^3` evaluated along `M`:
`\overline{\nabla}_{b^3}(ρ b^3) = df_x(ρ X₃_tan) + ((∇² u^3)(b^3, b^3) - T₁ v - g(X₃, q)) b^3`. -/
theorem ambientCov_b2_rho_b2_eq {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) {u : Π y : M₀, TangentSpace I₀ y} (hu : CMDiff ∞ (T% u))
    {v : Π z : M, TangentSpace I z}
    (huv : ∀ᶠ z in 𝓝 x, u (f z) = mfderiv I I₀ f z (v z)) :
    leviCivitaConnection I₀ M₀ (fun y ↦ F.rho u y • F.b 2 y) (f x) (F.b 2 (f x)) =
      mfderiv I I₀ f x (F.rho u (f x) • F.X₃_tan x) +
        (hessian I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) (f x) (F.b 2 (f x)) (F.b 2 (f x)) -
          F.T₁_form x (v x) - inner ℝ (F.X₃_tan x) (F.q_tan u x)) • F.b 2 (f x) := by
  have hy := F.mapsTo hx
  have hrho_md : MDiffAt (F.rho u) (f x) :=
    ((F.contMDiffOn_rho hu).contMDiffAt (F.isOpen_cod.mem_nhds hy)).mdifferentiableAt (by simp)
  change leviCivitaConnection I₀ M₀ (F.rho u • F.b 2) (f x) (F.b 2 (f x)) = _
  rw [(leviCivitaConnection I₀ M₀).covariantDerivative_smul_section_apply hrho_md
      (F.b_mdifferentiableAt hy 2),
    ← F.X₃_def, ← F.mfderiv_X₃_tan hx, map_smul, F.mvfderiv_b2_rho_eq hx hf hu huv, add_comm]

/-- Iterated normal covariant derivative `\overline{\nabla}_{b^3}\overline{\nabla}_{b^3} u`
evaluated along `M`:
`\overline{\nabla}_{b^3}\overline{\nabla}_{b^3} u =
df_x(((∇² u^1)(b^3, b^3) + X₃_tan(v^1)) b_z^1 + ((∇² u^2)(b^3, b^3) + X₃_tan(v^2)) b_z^2 +
2 γ₃ K q_tan + 2 ρ X₃_tan + E₁ v) + ((∇² u^3)(b^3, b^3) + T₂ v - 2 g(X₃_tan, q_tan)) b^3`. -/
theorem ambientCov_b2_b2_eq {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) {u : Π y : M₀, TangentSpace I₀ y} (hu : CMDiff ∞ (T% u))
    {v : Π z : M, TangentSpace I z}
    (huv : ∀ᶠ z in 𝓝 x, u (f z) = mfderiv I I₀ f z (v z)) :
    leviCivitaConnection I₀ M₀
        (fun y ↦ leviCivitaConnection I₀ M₀ u y (F.b 2 y)) (f x) (F.b 2 (f x)) =
      mfderiv I I₀ f x
          ((hessian I₀ (fun z ↦ inner ℝ (F.b 0 z) (u z)) (f x) (F.b 2 (f x)) (F.b 2 (f x)) +
              mvfderiv I (fun z ↦ inner ℝ (F.bz 0 z) (v z)) x (F.X₃_tan x)) • F.bz 0 x +
            (hessian I₀ (fun z ↦ inner ℝ (F.b 1 z) (u z)) (f x) (F.b 2 (f x)) (F.b 2 (f x)) +
              mvfderiv I (fun z ↦ inner ℝ (F.bz 1 z) (v z)) x (F.X₃_tan x)) • F.bz 1 x +
            (2 * F.gamma 2 (f x)) • F.K_rot x (F.q_tan u x) +
            (2 * F.rho u (f x)) • F.X₃_tan x +
            F.E₁_op x (v x)) +
        (hessian I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) (f x) (F.b 2 (f x)) (F.b 2 (f x)) +
          F.T₂_form x (v x) -
          2 * inner ℝ (F.X₃_tan x) (F.q_tan u x)) • F.b 2 (f x) := by
  have hy := F.mapsTo hx
  let W : Π y : M₀, TangentSpace I₀ y := fun y ↦ leviCivitaConnection I₀ M₀ u y (F.b 2 y)
  let s1 : Π y : M₀, TangentSpace I₀ y :=
    (fun y ↦ mvfderiv I₀ (fun z ↦ inner ℝ (F.b 0 z) (u z)) y (F.b 2 y)) • F.b 0 +
      (fun y ↦ mvfderiv I₀ (fun z ↦ inner ℝ (F.b 1 z) (u z)) y (F.b 2 y)) • F.b 1
  let s2 : Π y : M₀, TangentSpace I₀ y := (fun y ↦ inner ℝ (F.b 2 y) (u y)) • F.X₃
  let s3 : Π y : M₀, TangentSpace I₀ y :=
    F.gamma 2 • ((fun y ↦ inner ℝ (F.b 1 y) (u y)) • F.b 0 -
      (fun y ↦ inner ℝ (F.b 0 y) (u y)) • F.b 1)
  let s4 : Π y : M₀, TangentSpace I₀ y := F.rho u • F.b 2
  have hW_cmd : CMDiff[U₀] ∞ (T% W) :=
    (CovariantDerivative.contMDiffOn_leviCivitaConnection (m := ∞) (k := ∞) F.isOpen_cod
      (by norm_num) (by norm_num) (by simpa using hu.contMDiffOn)).clm_bundle_apply
      (F.isLocalFrameOn_b.contMDiffOn 2)
  have hs1_cmd : CMDiff[U₀] ∞ (T% s1) :=
    ((F.contMDiffOn_mvfderiv_inner_b hu 0 2).smul_section (F.isLocalFrameOn_b.contMDiffOn 0))
      |>.add_section
      ((F.contMDiffOn_mvfderiv_inner_b hu 1 2).smul_section (F.isLocalFrameOn_b.contMDiffOn 1))
  have hs2_cmd : CMDiff[U₀] ∞ (T% s2) :=
    (F.contMDiffOn_inner_b hu 2).smul_section F.contMDiffOn_X₃
  have hs3_cmd : CMDiff[U₀] ∞ (T% s3) :=
    (F.contMDiffOn_gamma 2).smul_section
      (((F.contMDiffOn_inner_b hu 1).smul_section (F.isLocalFrameOn_b.contMDiffOn 0)).sub_section
        ((F.contMDiffOn_inner_b hu 0).smul_section (F.isLocalFrameOn_b.contMDiffOn 1)))
  have hs4_cmd : CMDiff[U₀] ∞ (T% s4) :=
    (F.contMDiffOn_rho hu).smul_section (F.isLocalFrameOn_b.contMDiffOn 2)
  have hW_md : MDiffAt (T% W) (f x) :=
    (hW_cmd.contMDiffAt (F.isOpen_cod.mem_nhds hy)).mdifferentiableAt (by simp)
  have hs1_md : MDiffAt (T% s1) (f x) :=
    (hs1_cmd.contMDiffAt (F.isOpen_cod.mem_nhds hy)).mdifferentiableAt (by simp)
  have hs2_md : MDiffAt (T% s2) (f x) :=
    (hs2_cmd.contMDiffAt (F.isOpen_cod.mem_nhds hy)).mdifferentiableAt (by simp)
  have hs3_md : MDiffAt (T% s3) (f x) :=
    (hs3_cmd.contMDiffAt (F.isOpen_cod.mem_nhds hy)).mdifferentiableAt (by simp)
  have hs4_md : MDiffAt (T% s4) (f x) :=
    (hs4_cmd.contMDiffAt (F.isOpen_cod.mem_nhds hy)).mdifferentiableAt (by simp)
  have hsum_md : MDiffAt (T% (s1 + s2 + s3 + s4)) (f x) :=
    (((hs1_cmd.add_section hs2_cmd).add_section hs3_cmd).add_section hs4_cmd).contMDiffAt
      (F.isOpen_cod.mem_nhds hy) |>.mdifferentiableAt (by simp)
  have hev : ∀ᶠ y in 𝓝 (f x), W y = (s1 + s2 + s3 + s4) y := by
    filter_upwards [F.isOpen_cod.mem_nhds hy] with y hy'
    dsimp only [W]
    rw [F.ambientCov_b2_eq hy' ((hu y).mdifferentiableAt (by simp)), F.q_def]
    rfl
  have hcongr := congrArg (fun L ↦ L (F.b 2 (f x)))
    ((leviCivitaConnection I₀ M₀).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      hW_md hsum_md Filter.univ_mem hev)
  have hs12_md : MDiffAt (T% (s1 + s2)) (f x) :=
    ((hs1_cmd.add_section hs2_cmd).contMDiffAt (F.isOpen_cod.mem_nhds hy)).mdifferentiableAt
      (by simp)
  have hs123_md : MDiffAt (T% (s1 + s2 + s3)) (f x) :=
    (((hs1_cmd.add_section hs2_cmd).add_section hs3_cmd).contMDiffAt
      (F.isOpen_cod.mem_nhds hy)).mdifferentiableAt (by simp)
  rw [(leviCivitaConnection I₀ M₀).isCovariantDerivativeOnUniv.add hs123_md hs4_md,
    add_apply,
    (leviCivitaConnection I₀ M₀).isCovariantDerivativeOnUniv.add hs12_md hs3_md,
    add_apply,
    (leviCivitaConnection I₀ M₀).isCovariantDerivativeOnUniv.add hs1_md hs2_md,
    add_apply] at hcongr
  have hs1_eq : s1 = F.q u := funext fun y ↦ (F.q_def u y).symm
  dsimp only [W, s2, s3, s4] at hcongr
  rw [hs1_eq] at hcongr
  have hu_md : MDiffAt (T% u) (f x) := (hu (f x)).mdifferentiableAt (by simp)
  have h2 := F.ambientCov_b2_u3_X₃_eq hx hf hu_md huv.self_of_nhds
  have h3 := F.ambientCov_b2_gamma2_K_eq hx hf hu_md huv.self_of_nhds
  have h4 := F.ambientCov_b2_rho_b2_eq hx hf hu huv
  change leviCivitaConnection I₀ M₀ ((fun y ↦ inner ℝ (F.b 2 y) (u y)) • F.X₃) (f x)
      (F.b 2 (f x)) = _ at h2
  change leviCivitaConnection I₀ M₀
      (F.gamma 2 • ((fun y ↦ inner ℝ (F.b 1 y) (u y)) • F.b 0 -
        (fun y ↦ inner ℝ (F.b 0 y) (u y)) • F.b 1)) (f x) (F.b 2 (f x)) = _ at h3
  change leviCivitaConnection I₀ M₀ (F.rho u • F.b 2) (f x) (F.b 2 (f x)) = _ at h4
  rw [hcongr, F.ambientCov_b2_q_eq hx hf hu huv, h2, h3, h4, E₁_op_def, T₂_form_def]
  simp only [map_add, map_sub, map_smul, add_smul, sub_smul]
  module

end NormalIteratedCovariantDerivative

/-! ### 4. Normal Second Covariant Derivative Formula (`\label{normaali-lemma}`) -/

section NormalSecondCovariantDerivative

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [I.Boundaryless] [T2Space M]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀]
  [RiemannianBundle (fun y : M₀ ↦ TangentSpace I₀ y)]
  [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun y : M₀ ↦ TangentSpace I₀ y)]
  [T2Space M₀]
  {f : M → M₀} {U : Set M} {U₀ : Set M₀}
  (F : AdaptedOrthonormalFrameOn I I₀ f U U₀)

omit [T2Space M₀] in
/-- Difference between coordinate directional derivatives `ξ(v^1) b_z^1 + ξ(v^2) b_z^2` and the
intrinsic covariant derivative `∇_ξ v` on `U`:
`ξ(v^1) b_z^1 + ξ(v^2) b_z^2 - ∇_ξ v = -⟪ξ, w⟫ K(v)`. -/
theorem coord_deriv_sub_intrinsicCov_eq {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) {v : Π z : M, TangentSpace I z} (hv : MDiffAt (T% v) x)
    (ξ : TangentSpace I x) :
    mvfderiv I (fun z ↦ inner ℝ (F.bz 0 z) (v z)) x ξ • F.bz 0 x +
        mvfderiv I (fun z ↦ inner ℝ (F.bz 1 z) (v z)) x ξ • F.bz 1 x -
        leviCivitaConnection I M v x ξ =
      (-inner ℝ ξ (F.w_vec x)) • F.K_rot x (v x) := by
  have hmet (k : Fin 2) :
      mvfderiv I (fun z ↦ inner ℝ (F.bz k z) (v z)) x ξ =
        inner ℝ (leviCivitaConnection I M (F.bz k) x ξ) (v x) +
          inner ℝ (F.bz k x) (leviCivitaConnection I M v x ξ) := by
    simpa only [FiberBundle.extend_apply_self] using
      (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq (FiberBundle.extend E ξ)
        (F.bz_mdifferentiableAt hx k) hv
  have homega : F.omegaz 0 1 x ![ξ] = inner ℝ ξ (F.w_vec x) := by
    have hξ := F.bz_repr hx ξ
    rw [Fin.sum_univ_two] at hξ
    rw [F.omegaz_apply hx, Matrix.cons_val_zero]
    conv_lhs => rw [hξ]
    rw [map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right,
      real_inner_smul_right]
    have hg0 : inner ℝ (F.bz 0 x) (leviCivitaConnection I M (F.bz 1) x (F.bz 0 x)) =
        F.gamma 0 (f x) := by
      have h := F.gamma_castSucc_eq_omegaz hx hf 0
      rw [F.omegaz_apply hx, Matrix.cons_val_zero] at h
      exact h.symm
    have hg1 : inner ℝ (F.bz 0 x) (leviCivitaConnection I M (F.bz 1) x (F.bz 1 x)) =
        F.gamma 1 (f x) := by
      have h := F.gamma_castSucc_eq_omegaz hx hf 1
      rw [F.omegaz_apply hx, Matrix.cons_val_zero] at h
      exact h.symm
    rw [hg0, hg1, w_vec_def, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm ξ (F.bz 0 x), real_inner_comm ξ (F.bz 1 x)]
    ring
  have hcov0 : leviCivitaConnection I M (F.bz 0) x ξ = (-inner ℝ ξ (F.w_vec x)) • F.bz 1 x := by
    rw [F.intrinsicCov_bz_eq_sum hx 0 ξ, Fin.sum_univ_two, F.omegaz_diag hx 0,
      F.omegaz_skew hx 1 0, ContinuousAlternatingMap.coe_zero, Pi.zero_apply, zero_smul, zero_add,
      ContinuousAlternatingMap.neg_apply, homega]
  have hcov1 : leviCivitaConnection I M (F.bz 1) x ξ = inner ℝ ξ (F.w_vec x) • F.bz 0 x := by
    rw [F.intrinsicCov_bz_eq_sum hx 1 ξ, Fin.sum_univ_two, F.omegaz_diag hx 1,
      ContinuousAlternatingMap.coe_zero, Pi.zero_apply, zero_smul, add_zero, homega]
  have hrepr := F.bz_repr hx (leviCivitaConnection I M v x ξ)
  rw [Fin.sum_univ_two] at hrepr
  conv_lhs => rw [hrepr, hmet 0, hmet 1, hcov0, hcov1]
  rw [K_rot_def]
  simp only [real_inner_smul_left, add_smul, smul_sub, smul_smul]
  module

omit [T2Space M₀] in
/-- Specialization of `coord_deriv_sub_intrinsicCov_eq` to `ξ = X₃_tan`:
`X₃_tan(v^1) b_z^1 + X₃_tan(v^2) b_z^2 - ∇_{X₃_tan} v = -⟪X₃_tan, w⟫ K(v)`. -/
theorem X₃_tan_coord_sub_intrinsicCov_eq {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) {v : Π z : M, TangentSpace I z} (hv : MDiffAt (T% v) x) :
    mvfderiv I (fun z ↦ inner ℝ (F.bz 0 z) (v z)) x (F.X₃_tan x) • F.bz 0 x +
        mvfderiv I (fun z ↦ inner ℝ (F.bz 1 z) (v z)) x (F.X₃_tan x) • F.bz 1 x -
        leviCivitaConnection I M v x (F.X₃_tan x) =
      (-inner ℝ (F.X₃_tan x) (F.w_vec x)) • F.K_rot x (v x) :=
  F.coord_deriv_sub_intrinsicCov_eq hx hf hv (F.X₃_tan x)

/-- Normal second covariant derivative formula (`\label{normaali-lemma}`):
`(∇² u)(b^3, b^3) = df_x((∇² u^1)(b^3, b^3) b_z^1 + (∇² u^2)(b^3, b^3) b_z^2 +
2 γ₃ K q_tan + 2 ρ X₃_tan + E₂ v) +
((∇² u^3)(b^3, b^3) + T₂ v - 2 g(X₃_tan, q_tan) - S(X₃_tan, v)) b^3`. -/
theorem secondCovDeriv_b2_b2_eq {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) {u : Π y : M₀, TangentSpace I₀ y} (hu : CMDiff ∞ (T% u))
    {v : Π z : M, TangentSpace I z} (hv : MDiffAt (T% v) x)
    (huv : ∀ᶠ z in 𝓝 x, u (f z) = mfderiv I I₀ f z (v z)) :
    (leviCivitaConnection I₀ M₀).secondCovariantDerivative
        (leviCivitaConnection I₀ M₀) u (f x) (F.b 2 (f x)) (F.b 2 (f x)) =
      mfderiv I I₀ f x
          (hessian I₀ (fun z ↦ inner ℝ (F.b 0 z) (u z)) (f x) (F.b 2 (f x)) (F.b 2 (f x)) •
              F.bz 0 x +
            hessian I₀ (fun z ↦ inner ℝ (F.b 1 z) (u z)) (f x) (F.b 2 (f x)) (F.b 2 (f x)) •
              F.bz 1 x +
            (2 * F.gamma 2 (f x)) • F.K_rot x (F.q_tan u x) +
            (2 * F.rho u (f x)) • F.X₃_tan x +
            F.E₂_op x (v x)) +
        (hessian I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) (f x) (F.b 2 (f x)) (F.b 2 (f x)) +
          F.T₂_form x (v x) -
          2 * inner ℝ (F.X₃_tan x) (F.q_tan u x) -
          F.secondFundForm x (F.X₃_tan x) (v x)) • F.b 2 (f x) := by
  have hdiff := F.X₃_tan_coord_sub_intrinsicCov_eq hx hf hv
  have hcov : leviCivitaConnection I M v x (F.X₃_tan x) =
      (mvfderiv I (fun z ↦ inner ℝ (F.bz 0 z) (v z)) x (F.X₃_tan x) • F.bz 0 x +
        mvfderiv I (fun z ↦ inner ℝ (F.bz 1 z) (v z)) x (F.X₃_tan x) • F.bz 1 x) -
        (-inner ℝ (F.X₃_tan x) (F.w_vec x)) • F.K_rot x (v x) := by
    rw [← hdiff]
    abel
  rw [F.secondCovDeriv_b2_b2_decomp hx hf hu hv huv, F.ambientCov_b2_b2_eq hx hf hu huv, hcov,
    E₂_op_def]
  simp only [map_add, map_sub, map_smul, add_smul, sub_smul]
  module

end NormalSecondCovariantDerivative

end AdaptedOrthonormalFrameOn

end Papers.arxiv_2405_11562
