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

public import Papers.arxiv_2405_11562.BochnerDecomposition

import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Divergence-Free Restriction of the Bochner Laplacian

Formalization (in Lean under standard Lean axioms) of the divergence-free restriction decomposition
of the ambient Bochner Laplacian (`\label{lause-div0}`, `\label{div0-deko}`, lines 831–922) and its
compatible incompressible specialization from Section 5 of Jukka Tuomela, *"On the restriction of
various Laplace operators on submanifolds"* (`arXiv:2405.11562v1`).

## Main declarations

- `Papers.arxiv_2405_11562.AdaptedOrthonormalFrameOn.ell_vec`, `T_div_form`, `sigma_hat_coeff`,
  `T_div_c_form`: auxiliary tangential vector `ℓ`, divergence-free normal `1`-form `T_div`,
  reduced contraction `σ̂`, and compatible divergence-free `1`-form `T_{div,c}` (lines 832–865).
- `Papers.arxiv_2405_11562.AdaptedOrthonormalFrameOn.bochnerLaplacian_of_divergence_eq_zero`,
  `bochnerLaplacian_of_divergence_eq_zero_of_curvatureForm_zero`: **Theorem 5.6**
  (Eq. (22), lines 831–911).
- `Papers.arxiv_2405_11562.AdaptedOrthonormalFrameOn.sigma_coeff_of_divergence_eq_zero`,
  `bochnerLaplacian_of_divergence_eq_zero_compatible`,
  `bochnerLaplacian_of_divergence_eq_zero_compatible_of_curvatureForm_zero`: compatible
  incompressible specialization (`div(v) = 0`, lines 852–868 and 912–922).

## Source correspondence

- `laplace.tex`, Section 5 (lines 831–922, Theorem 5.6, Eq. (22)). See
  `README.md ## Formalization Notes` for the curved-ambient Gauss equation note.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Metric Module Set TauCeti
  TauCeti.Manifold VectorField
open PaperLib.Geometry.Riemannian
open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace TauCeti Topology

noncomputable section

namespace Papers.arxiv_2405_11562

namespace AdaptedOrthonormalFrameOn

/-! ### Divergence-Free Restriction (`\label{lause-div0}`, `\label{div0-deko}`) -/

section DivergenceFreeBochnerDecomposition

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

/-- Auxiliary tangential vector `ℓ = b^3(γ₁) b_z^1 + b^3(γ₂) b_z^2` on `T_x M`. -/
def ell_vec (x : M) : TangentSpace I x :=
  mvfderiv I₀ (F.gamma 0) (f x) (F.b 2 (f x)) • F.bz 0 x +
    mvfderiv I₀ (F.gamma 1) (f x) (F.b 2 (f x)) • F.bz 1 x

theorem ell_vec_def (x : M) :
    F.ell_vec x =
      mvfderiv I₀ (F.gamma 0) (f x) (F.b 2 (f x)) • F.bz 0 x +
        mvfderiv I₀ (F.gamma 1) (f x) (F.b 2 (f x)) • F.bz 1 x := (rfl)

/-- Divergence-free normal `1`-form `T_div(v) = T₀(v) + ⟪K(ℓ + γ₃ X₃_tan), v⟫` on `T_x M`. -/
def T_div_form [T2Space M₀] (x : M) (v : TangentSpace I x) : ℝ :=
  F.T₀_form x v + inner ℝ (F.K_rot x (F.ell_vec x + F.gamma 2 (f x) • F.X₃_tan x)) v

theorem T_div_form_def [T2Space M₀] (x : M) (v : TangentSpace I x) :
    F.T_div_form x v =
      F.T₀_form x v + inner ℝ (F.K_rot x (F.ell_vec x + F.gamma 2 (f x) • F.X₃_tan x)) v := (rfl)

/-- Reduced contraction `σ̂(v) = (t₂₂ - t₁₁) b_z^2(v^2) + t₁₂(b_z^2(v^1) + b_z^1(v^2))` for
divergence-free intrinsic fields `v`. -/
def sigma_hat_coeff (v : Π z : M, TangentSpace I z) (x : M) : ℝ :=
  (F.t₂₂ (f x) - F.t₁₁ (f x)) * mvfderiv I (fun z ↦ inner ℝ (F.bz 1 z) (v z)) x (F.bz 1 x) +
    F.t₁₂ (f x) * (mvfderiv I (fun z ↦ inner ℝ (F.bz 0 z) (v z)) x (F.bz 1 x) +
      mvfderiv I (fun z ↦ inner ℝ (F.bz 1 z) (v z)) x (F.bz 0 x))

theorem sigma_hat_coeff_def (v : Π z : M, TangentSpace I z) (x : M) :
    F.sigma_hat_coeff v x =
      (F.t₂₂ (f x) - F.t₁₁ (f x)) * mvfderiv I (fun z ↦ inner ℝ (F.bz 1 z) (v z)) x (F.bz 1 x) +
        F.t₁₂ (f x) * (mvfderiv I (fun z ↦ inner ℝ (F.bz 0 z) (v z)) x (F.bz 1 x) +
          mvfderiv I (fun z ↦ inner ℝ (F.bz 1 z) (v z)) x (F.bz 0 x)) := (rfl)

/-- Compatible divergence-free normal `1`-form
`T_{div,c}(v) = T₀(v) + ⟪K(ℓ + γ₃ X₃_tan + 2 t₁₁ w), v⟫` on `T_x M`. -/
def T_div_c_form [T2Space M₀] (x : M) (v : TangentSpace I x) : ℝ :=
  F.T₀_form x v +
    inner ℝ (F.K_rot x (F.ell_vec x + F.gamma 2 (f x) • F.X₃_tan x +
      (2 * F.t₁₁ (f x)) • F.w_vec x)) v

theorem T_div_c_form_def [T2Space M₀] (x : M) (v : TangentSpace I x) :
    F.T_div_c_form x v =
      F.T₀_form x v +
        inner ℝ (F.K_rot x (F.ell_vec x + F.gamma 2 (f x) • F.X₃_tan x +
          (2 * F.t₁₁ (f x)) • F.w_vec x)) v := (rfl)

section DivFreeTheorems

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [I.Boundaryless] [T2Space M] [T2Space M₀]

omit [T2Space M₀] in
/-- Local germ form of `divergence_sub_intrinsic_eq_rho`: if `u ∘ f` agrees with `df(v)` near
`x ∈ U`, then `div(u)(f x) - div(v)(x) = ρ(u)(f x)`. -/
theorem divergence_sub_intrinsic_eq_rho_of_eventuallyEq {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) {u : Π y : M₀, TangentSpace I₀ y}
    (hu : MDiffAt (T% u) (f x)) {v : Π z : M, TangentSpace I z} (hv : MDiffAt (T% v) x)
    (huv : ∀ᶠ z in 𝓝 x, u (f z) = mfderiv I I₀ f z (v z)) :
    divergence I₀ u (f x) - divergence I v x = F.rho u (f x) := by
  obtain ⟨O, hO_sub, hO_open, hxO⟩ :=
    mem_nhds_iff.mp (Filter.inter_mem huv (F.isOpen_dom.mem_nhds hx))
  let FO : AdaptedOrthonormalFrameOn I I₀ f O U₀ :=
    { dim_eq := F.dim_eq
      dim₀_eq := F.dim₀_eq
      isOpen_dom := hO_open
      isOpen_cod := F.isOpen_cod
      mapsTo := fun z hz ↦ F.mapsTo (hO_sub hz).2
      b := F.b
      isLocalFrameOn_b := F.isLocalFrameOn_b
      orthonormal_b := F.orthonormal_b
      bz := F.bz
      isLocalFrameOn_bz :=
        { linearIndependent := fun {z} hz ↦ F.isLocalFrameOn_bz.linearIndependent (hO_sub hz).2
          generating := fun {z} hz ↦ F.isLocalFrameOn_bz.generating (hO_sub hz).2
          contMDiffOn := fun i ↦
            (F.isLocalFrameOn_bz.contMDiffOn i).mono fun z hz ↦ (hO_sub hz).2 }
      orthonormal_bz := fun z hz ↦ F.orthonormal_bz z (hO_sub hz).2
      tangent_adapted := fun z hz i ↦ F.tangent_adapted z (hO_sub hz).2 i }
  have hrho : FO.rho u (f x) = F.rho u (f x) := by
    rw [rho_def, rho_def, X₃_def, X₃_def]
  rw [← hrho]
  exact FO.divergence_sub_intrinsic_eq_rho hxO hf hu hv fun z hz ↦ ((hO_sub hz).1).symm

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [I.Boundaryless] [T2Space M] [T2Space M₀] in
private theorem neg_mvfderiv_b2_b0_u0_add_b1_u1_eq {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) {u : Π y : M₀, TangentSpace I₀ y} (hu : CMDiff ∞ (T% u))
    {v : Π z : M, TangentSpace I z}
    (huv : ∀ᶠ z in 𝓝 x, u (f z) = mfderiv I I₀ f z (v z)) :
    -mvfderiv I₀
        (fun y ↦ mvfderiv I₀ (fun z ↦ inner ℝ (F.b 0 z) (u z)) y (F.b 0 y) +
          mvfderiv I₀ (fun z ↦ inner ℝ (F.b 1 z) (u z)) y (F.b 1 y))
        (f x) (F.b 2 (f x)) =
      -hessian I₀ (fun z ↦ inner ℝ (F.b 0 z) (u z)) (f x) (F.b 0 (f x)) (F.b 2 (f x)) -
        hessian I₀ (fun z ↦ inner ℝ (F.b 1 z) (u z)) (f x) (F.b 1 (f x)) (F.b 2 (f x)) +
        F.gamma 2 (f x) *
          (mvfderiv I (fun z ↦ inner ℝ (F.bz 0 z) (v z)) x (F.bz 1 x) -
            mvfderiv I (fun z ↦ inner ℝ (F.bz 1 z) (v z)) x (F.bz 0 x)) +
        inner ℝ (F.X₃_tan x) (F.q_tan u x) := by
  have hy := F.mapsTo hx
  let u0 : M₀ → ℝ := fun z ↦ inner ℝ (F.b 0 z) (u z)
  let u1 : M₀ → ℝ := fun z ↦ inner ℝ (F.b 1 z) (u z)
  let d0 : M₀ → ℝ := fun y ↦ mvfderiv I₀ u0 y (F.b 0 y)
  let d1 : M₀ → ℝ := fun y ↦ mvfderiv I₀ u1 y (F.b 1 y)
  have hd0_md : MDiffAt d0 (f x) :=
    ((F.contMDiffOn_mvfderiv_inner_b hu 0 0).contMDiffAt
      (F.isOpen_cod.mem_nhds hy)).mdifferentiableAt (by simp)
  have hd1_md : MDiffAt d1 (f x) :=
    ((F.contMDiffOn_mvfderiv_inner_b hu 1 1).contMDiffAt
      (F.isOpen_cod.mem_nhds hy)).mdifferentiableAt (by simp)
  have hu0_2 : ContMDiffAt I₀ 𝓘(ℝ) 2 u0 (f x) :=
    ((F.contMDiffOn_inner_b hu 0).contMDiffAt (F.isOpen_cod.mem_nhds hy)).of_le (by simp)
  have hu1_2 : ContMDiffAt I₀ 𝓘(ℝ) 2 u1 (f x) :=
    ((F.contMDiffOn_inner_b hu 1).contMDiffAt (F.isOpen_cod.mem_nhds hy)).of_le (by simp)
  have hu_md : MDiffAt (T% u) (f x) := (hu (f x)).mdifferentiableAt (by simp)
  have hb0 : F.b 0 (f x) = mfderiv I I₀ f x (F.bz 0 x) := (F.tangent_adapted x hx 0).symm
  have hb1 : F.b 1 (f x) = mfderiv I I₀ f x (F.bz 1 x) := (F.tangent_adapted x hx 1).symm
  have hc01 : mvfderiv I₀ u0 (f x) (F.b 1 (f x)) =
      mvfderiv I (fun z ↦ inner ℝ (F.bz 0 z) (v z)) x (F.bz 1 x) := by
    dsimp only [u0]
    rw [hb1]
    exact F.mvfderiv_inner_b_castSucc_apply_mfderiv hx hf hu_md huv 0 (F.bz 1 x)
  have hc10 : mvfderiv I₀ u1 (f x) (F.b 0 (f x)) =
      mvfderiv I (fun z ↦ inner ℝ (F.bz 1 z) (v z)) x (F.bz 0 x) := by
    dsimp only [u1]
    rw [hb0]
    exact F.mvfderiv_inner_b_castSucc_apply_mfderiv hx hf hu_md huv 1 (F.bz 0 x)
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
  change -mvfderiv I₀ (d0 + d1) (f x) (F.b 2 (f x)) = _
  rw [mvfderiv_add hd0_md hd1_md, add_apply, F.mvfderiv_b2_b_eq_hessian_add hy 0 hu0_2,
    F.mvfderiv_b2_b_eq_hessian_add hy 1 hu1_2, F.ambientCov_b0_b2 hy, F.ambientCov_b1_b2 hy,
    map_sub, map_sub, map_smul, map_smul, map_smul, map_smul, hc01, hc10, hXq]
  simp only [smul_eq_mul, u0, u1]
  ring

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [I.Boundaryless] [T2Space M] [T2Space M₀] in
private theorem mvfderiv_b2_trace_u2_eq {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) {u : Π y : M₀, TangentSpace I₀ y}
    (hu : MDiffAt (T% u) (f x)) {v : Π z : M, TangentSpace I z}
    (hux : u (f x) = mfderiv I I₀ f x (v x)) :
    mvfderiv I₀ (fun y ↦ (F.t₁₁ y + F.t₂₂ y) * inner ℝ (F.b 2 y) (u y)) (f x) (F.b 2 (f x)) =
      2 * F.meanCurvature x * (F.rho u (f x) + inner ℝ (F.X₃_tan x) (v x)) := by
  have hy := F.mapsTo hx
  let tr : M₀ → ℝ := F.t₁₁ + F.t₂₂
  let u2 : M₀ → ℝ := fun y ↦ inner ℝ (F.b 2 y) (u y)
  have htr_md : MDiffAt tr (f x) :=
    (((F.contMDiffOn_t₁₁.add F.contMDiffOn_t₂₂).contMDiffAt
      (F.isOpen_cod.mem_nhds hy)).mdifferentiableAt (by simp))
  have hu2_md : MDiffAt u2 (f x) :=
    MDifferentiableAt.inner_bundle (IB := I₀) (F.b_mdifferentiableAt hy 2) hu
  have hu2_zero : u2 (f x) = 0 := by
    dsimp only [u2]
    rw [hux]
    exact F.b2_inner_mfderiv hx (v x)
  have hdu2 : mvfderiv I₀ u2 (f x) (F.b 2 (f x)) = F.rho u (f x) + inner ℝ (F.X₃_tan x) (v x) := by
    have hr := F.rho_def u (f x)
    rw [hux, F.inner_X₃_mfderiv hx hf] at hr
    dsimp only [u2]
    linarith
  change mvfderiv I₀ (tr * u2) (f x) (F.b 2 (f x)) = _
  rw [mvfderiv_mul htr_md hu2_md, add_apply, smul_apply, smul_apply, hu2_zero, hdu2,
    meanCurvature_def]
  simp only [smul_eq_mul, Pi.add_apply, tr]
  ring

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [I.Boundaryless] [T2Space M] [T2Space M₀] in
private theorem mvfderiv_b2_gamma_u_eq {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) {u : Π y : M₀, TangentSpace I₀ y}
    (hu : MDiffAt (T% u) (f x)) {v : Π z : M, TangentSpace I z}
    (hux : u (f x) = mfderiv I I₀ f x (v x)) :
    mvfderiv I₀
        (fun y ↦ F.gamma 1 y * inner ℝ (F.b 0 y) (u y) -
          F.gamma 0 y * inner ℝ (F.b 1 y) (u y))
        (f x) (F.b 2 (f x)) =
      inner ℝ (F.K_rot x (F.w_vec x)) (F.q_tan u x) +
        inner ℝ (F.K_rot x (F.ell_vec x)) (v x) := by
  have hy := F.mapsTo hx
  let u0 : M₀ → ℝ := fun y ↦ inner ℝ (F.b 0 y) (u y)
  let u1 : M₀ → ℝ := fun y ↦ inner ℝ (F.b 1 y) (u y)
  have hg0_md : MDiffAt (F.gamma 0) (f x) :=
    ((F.contMDiffOn_gamma 0).contMDiffAt (F.isOpen_cod.mem_nhds hy)).mdifferentiableAt (by simp)
  have hg1_md : MDiffAt (F.gamma 1) (f x) :=
    ((F.contMDiffOn_gamma 1).contMDiffAt (F.isOpen_cod.mem_nhds hy)).mdifferentiableAt (by simp)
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
  have hb00 : inner ℝ (F.bz 0 x) (F.bz 0 x) = 1 := by simpa using F.bz_inner hx 0 0
  have hb01 : inner ℝ (F.bz 0 x) (F.bz 1 x) = 0 := by simpa using F.bz_inner hx 0 1
  have hb10 : inner ℝ (F.bz 1 x) (F.bz 0 x) = 0 := by simpa using F.bz_inner hx 1 0
  have hb11 : inner ℝ (F.bz 1 x) (F.bz 1 x) = 1 := by simpa using F.bz_inner hx 1 1
  have hKwq : inner ℝ (F.K_rot x (F.w_vec x)) (F.q_tan u x) =
      F.gamma 1 (f x) * mvfderiv I₀ u0 (f x) (F.b 2 (f x)) -
        F.gamma 0 (f x) * mvfderiv I₀ u1 (f x) (F.b 2 (f x)) := by
    rw [F.K_rot_w_vec hx, q_tan_def]
    simp only [inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hb00, hb01, hb10, hb11]
    dsimp only [u0, u1]
    ring
  have hKell : inner ℝ (F.K_rot x (F.ell_vec x)) (v x) =
      mvfderiv I₀ (F.gamma 1) (f x) (F.b 2 (f x)) * inner ℝ (F.bz 0 x) (v x) -
        mvfderiv I₀ (F.gamma 0) (f x) (F.b 2 (f x)) * inner ℝ (F.bz 1 x) (v x) := by
    rw [ell_vec_def, F.K_rot_add, F.K_rot_smul, F.K_rot_smul, F.K_rot_bz0 hx, F.K_rot_bz1 hx]
    simp only [inner_add_left, inner_neg_left, real_inner_smul_left]
    ring
  change mvfderiv I₀ (F.gamma 1 * u0 - F.gamma 0 * u1) (f x) (F.b 2 (f x)) = _
  rw [mvfderiv_sub (hg1_md.mul hu0_md) (hg0_md.mul hu1_md), sub_apply,
    mvfderiv_mul hg1_md hu0_md, mvfderiv_mul hg0_md hu1_md, add_apply, add_apply,
    smul_apply, smul_apply, smul_apply, smul_apply, hu0_val, hu1_val, hKwq, hKell]
  simp only [smul_eq_mul]
  ring

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [I.Boundaryless] [T2Space M] [T2Space M₀] in
private theorem hessian_u2_b2_b2_of_divergence_eq_zero {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) {u : Π y : M₀, TangentSpace I₀ y} (hu : CMDiff ∞ (T% u))
    {v : Π z : M, TangentSpace I z}
    (huv : ∀ᶠ z in 𝓝 x, u (f z) = mfderiv I I₀ f z (v z))
    (hdiv : ∀ᶠ y in 𝓝 (f x), divergence I₀ u y = 0) :
    hessian I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) (f x) (F.b 2 (f x)) (F.b 2 (f x)) =
      -hessian I₀ (fun z ↦ inner ℝ (F.b 0 z) (u z)) (f x) (F.b 0 (f x)) (F.b 2 (f x)) -
        hessian I₀ (fun z ↦ inner ℝ (F.b 1 z) (u z)) (f x) (F.b 1 (f x)) (F.b 2 (f x)) +
        F.gamma 2 (f x) *
          (mvfderiv I (fun z ↦ inner ℝ (F.bz 0 z) (v z)) x (F.bz 1 x) -
            mvfderiv I (fun z ↦ inner ℝ (F.bz 1 z) (v z)) x (F.bz 0 x)) +
        2 * F.meanCurvature x * (F.rho u (f x) + inner ℝ (F.X₃_tan x) (v x)) +
        2 * inner ℝ (F.X₃_tan x) (F.q_tan u x) +
        F.T₁_form x (v x) +
        inner ℝ (F.K_rot x (F.w_vec x)) (F.q_tan u x) +
        inner ℝ (F.K_rot x (F.ell_vec x)) (v x) := by
  have hy := F.mapsTo hx
  let f1 : M₀ → ℝ := fun y ↦
    mvfderiv I₀ (fun z ↦ inner ℝ (F.b 0 z) (u z)) y (F.b 0 y) +
      mvfderiv I₀ (fun z ↦ inner ℝ (F.b 1 z) (u z)) y (F.b 1 y)
  let f2 : M₀ → ℝ := fun y ↦ (F.t₁₁ y + F.t₂₂ y) * inner ℝ (F.b 2 y) (u y)
  let f3 : M₀ → ℝ := fun y ↦
    F.alpha 0 y * inner ℝ (F.b 0 y) (u y) + F.alpha 1 y * inner ℝ (F.b 1 y) (u y)
  let f4 : M₀ → ℝ := fun y ↦
    F.gamma 1 y * inner ℝ (F.b 0 y) (u y) - F.gamma 0 y * inner ℝ (F.b 1 y) (u y)
  let du2 : M₀ → ℝ := fun y ↦ mvfderiv I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) y (F.b 2 y)
  have hev : du2 =ᶠ[𝓝 (f x)] (-f1 + f2 + f3 + f4) := by
    filter_upwards [hdiv, F.isOpen_cod.mem_nhds hy] with y hy_div hyU
    have hexp := F.divergence_frame_expansion hyU ((hu y).mdifferentiableAt (by simp))
    rw [hy_div, Fin.sum_univ_three] at hexp
    simp only [Pi.add_apply, Pi.neg_apply, du2, f1, f2, f3, f4]
    linarith
  have hu2_2 : ContMDiffAt I₀ 𝓘(ℝ) 2 (fun z ↦ inner ℝ (F.b 2 z) (u z)) (f x) :=
    ((F.contMDiffOn_inner_b hu 2).contMDiffAt (F.isOpen_cod.mem_nhds hy)).of_le (by simp)
  have hu_md : MDiffAt (T% u) (f x) := (hu (f x)).mdifferentiableAt (by simp)
  have hhess : hessian I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) (f x) (F.b 2 (f x)) (F.b 2 (f x)) =
      mvfderiv I₀ du2 (f x) (F.b 2 (f x)) := by
    rw [F.mvfderiv_b2_b2_eq_hessian_add_X₃ hy hu2_2, ← F.mfderiv_X₃_tan hx,
      F.mvfderiv_inner_b2_apply_mfderiv hx hf hu_md huv, add_zero]
  have hf1_md : MDiffAt f1 (f x) :=
    (((F.contMDiffOn_mvfderiv_inner_b hu 0 0).add
      (F.contMDiffOn_mvfderiv_inner_b hu 1 1)).contMDiffAt
      (F.isOpen_cod.mem_nhds hy)).mdifferentiableAt (by simp)
  have hf2_md : MDiffAt f2 (f x) :=
    ((((F.contMDiffOn_t₁₁.add F.contMDiffOn_t₂₂).mul
      (F.contMDiffOn_inner_b hu 2)).contMDiffAt
      (F.isOpen_cod.mem_nhds hy)).mdifferentiableAt (by simp))
  have hf3_md : MDiffAt f3 (f x) :=
    (((((F.contMDiffOn_alpha 0).mul (F.contMDiffOn_inner_b hu 0)).add
      ((F.contMDiffOn_alpha 1).mul (F.contMDiffOn_inner_b hu 1))).contMDiffAt
      (F.isOpen_cod.mem_nhds hy)).mdifferentiableAt (by simp))
  have hf4_md : MDiffAt f4 (f x) :=
    (((((F.contMDiffOn_gamma 1).mul (F.contMDiffOn_inner_b hu 0)).sub
      ((F.contMDiffOn_gamma 0).mul (F.contMDiffOn_inner_b hu 1))).contMDiffAt
      (F.isOpen_cod.mem_nhds hy)).mdifferentiableAt (by simp))
  rw [hhess, hev.mvfderiv_eq, mvfderiv_add ((hf1_md.neg.add hf2_md).add hf3_md) hf4_md, add_apply,
    mvfderiv_add (hf1_md.neg.add hf2_md) hf3_md, add_apply, mvfderiv_add hf1_md.neg hf2_md,
    add_apply, mvfderiv_neg, neg_apply]
  have h1 := F.neg_mvfderiv_b2_b0_u0_add_b1_u1_eq hx hf hu huv
  have h2 := F.mvfderiv_b2_trace_u2_eq hx hf hu_md huv.self_of_nhds
  have h3 := F.mvfderiv_b2_alpha_u_eq hx hf hu_md huv.self_of_nhds
  have h4 := F.mvfderiv_b2_gamma_u_eq hx hf hu_md huv.self_of_nhds
  dsimp only [f1, f2, f3, f4]
  linarith

/-- Tangential and normal components `B_t` and `B_n` of `Δ_B u` when `div(u) = 0` in a
neighborhood of `f x` (`\label{div0-deko}`), on a general curved ambient `3`-manifold `M₀`. -/
theorem bochnerLaplacian_of_divergence_eq_zero {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) {u : Π y : M₀, TangentSpace I₀ y} (hu : CMDiff ∞ (T% u))
    {v : Π z : M, TangentSpace I z} (hv : CMDiff ∞ (T% v))
    (huv : ∀ᶠ z in 𝓝 x, u (f z) = mfderiv I I₀ f z (v z))
    (hdiv : ∀ᶠ y in 𝓝 (f x), divergence I₀ u y = 0) :
    F.bochnerTanComp u x =
        bochnerLaplacian I v x + F.extrinsicGaussianCurvature x • v x -
          (2 * F.meanCurvature x) • F.shapeOp ((hf.contMDiff.of_le (by simp)) x) (v x) +
          F.E_op x (v x) - (2 * divergence I v x) • F.X₃_tan x +
          hessian I₀ (fun z ↦ inner ℝ (F.b 0 z) (u z)) (f x) (F.b 2 (f x)) (F.b 2 (f x)) •
            F.bz 0 x +
          hessian I₀ (fun z ↦ inner ℝ (F.b 1 z) (u z)) (f x) (F.b 2 (f x)) (F.b 2 (f x)) •
            F.bz 1 x +
          F.N_op x (F.q_tan u x) ∧
      F.bochnerNormComp u x =
        2 * F.sigma_coeff v x +
          F.gamma 2 (f x) *
            (mvfderiv I (fun z ↦ inner ℝ (F.bz 0 z) (v z)) x (F.bz 1 x) -
              mvfderiv I (fun z ↦ inner ℝ (F.bz 1 z) (v z)) x (F.bz 0 x)) +
          2 * F.secondFundForm x (F.w_vec x) (F.K_rot x (v x)) +
          F.secondFundFormAdj x (F.X₃_tan x) (v x) +
          F.T_div_form x (v x) -
          hessian I₀ (fun z ↦ inner ℝ (F.b 0 z) (u z)) (f x) (F.b 0 (f x)) (F.b 2 (f x)) -
          hessian I₀ (fun z ↦ inner ℝ (F.b 1 z) (u z)) (f x) (F.b 1 (f x)) (F.b 2 (f x)) +
          inner ℝ (F.K_rot x (F.w_vec x)) (F.q_tan u x) := by
  rcases F.bochnerLaplacian_tangential_and_normal_eq hx hf hu hv huv with ⟨ht, hn⟩
  have hrho : F.rho u (f x) = -divergence I v x := by
    have hsub := F.divergence_sub_intrinsic_eq_rho_of_eventuallyEq hx hf
      ((hu (f x)).mdifferentiableAt (by simp)) ((hv x).mdifferentiableAt (by simp)) huv
    rw [hdiv.self_of_nhds, zero_sub] at hsub
    exact hsub.symm
  refine ⟨?_, ?_⟩
  · rw [ht, hrho]
    module
  · have hh3 := F.hessian_u2_b2_b2_of_divergence_eq_zero hx hf hu huv hdiv
    have hadj := F.secondFundFormAdj_eq_two_mul_meanCurvature_sub hx hf (F.X₃_tan x) (v x)
    have hTdiv : F.T_div_form x (v x) =
        F.T₀_form x (v x) + inner ℝ (F.K_rot x (F.ell_vec x)) (v x) +
          F.gamma 2 (f x) * inner ℝ (F.K_rot x (F.X₃_tan x)) (v x) := by
      rw [T_div_form_def, F.K_rot_add, F.K_rot_smul, inner_add_left, real_inner_smul_left]
      ring
    rw [hn, hh3, T_form_def, T₂_form_def, hTdiv]
    linarith

/-- Divergence-free Bochner Laplacian decomposition when `Ω₁₂(b¹, b²) = 0`, matching `κ v`
verbatim. -/
theorem bochnerLaplacian_of_divergence_eq_zero_of_curvatureForm_zero {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f)
    (hcurv : F.curvatureForm 0 1 (f x) ![F.b 0 (f x), F.b 1 (f x)] = 0)
    {u : Π y : M₀, TangentSpace I₀ y} (hu : CMDiff ∞ (T% u))
    {v : Π z : M, TangentSpace I z} (hv : CMDiff ∞ (T% v))
    (huv : ∀ᶠ z in 𝓝 x, u (f z) = mfderiv I I₀ f z (v z))
    (hdiv : ∀ᶠ y in 𝓝 (f x), divergence I₀ u y = 0) :
    F.bochnerTanComp u x =
        bochnerLaplacian I v x + gaussianCurvature I M x • v x -
          (2 * F.meanCurvature x) • F.shapeOp ((hf.contMDiff.of_le (by simp)) x) (v x) +
          F.E_op x (v x) - (2 * divergence I v x) • F.X₃_tan x +
          hessian I₀ (fun z ↦ inner ℝ (F.b 0 z) (u z)) (f x) (F.b 2 (f x)) (F.b 2 (f x)) •
            F.bz 0 x +
          hessian I₀ (fun z ↦ inner ℝ (F.b 1 z) (u z)) (f x) (F.b 2 (f x)) (F.b 2 (f x)) •
            F.bz 1 x +
          F.N_op x (F.q_tan u x) ∧
      F.bochnerNormComp u x =
        2 * F.sigma_coeff v x +
          F.gamma 2 (f x) *
            (mvfderiv I (fun z ↦ inner ℝ (F.bz 0 z) (v z)) x (F.bz 1 x) -
              mvfderiv I (fun z ↦ inner ℝ (F.bz 1 z) (v z)) x (F.bz 0 x)) +
          2 * F.secondFundForm x (F.w_vec x) (F.K_rot x (v x)) +
          F.secondFundFormAdj x (F.X₃_tan x) (v x) +
          F.T_div_form x (v x) -
          hessian I₀ (fun z ↦ inner ℝ (F.b 0 z) (u z)) (f x) (F.b 0 (f x)) (F.b 2 (f x)) -
          hessian I₀ (fun z ↦ inner ℝ (F.b 1 z) (u z)) (f x) (F.b 1 (f x)) (F.b 2 (f x)) +
          inner ℝ (F.K_rot x (F.w_vec x)) (F.q_tan u x) := by
  have hK : gaussianCurvature I M x = F.extrinsicGaussianCurvature x := by
    rw [F.gaussianCurvature_eq_curvatureForm_add_extrinsic hx hf, hcurv, zero_add]
  rw [hK]
  exact F.bochnerLaplacian_of_divergence_eq_zero hx hf hu hv huv hdiv

omit [T2Space M₀] in
/-- When `div(v)(x) = 0`, `b_z^1(v^1) = ⟪K w, v⟫ - b_z^2(v^2)`, so `σ = σ̂ + t₁₁ ⟪K w, v⟫`. -/
theorem sigma_coeff_of_divergence_eq_zero {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) {v : Π z : M, TangentSpace I z} (hv : MDiffAt (T% v) x)
    (hdiv_v : divergence I v x = 0) :
    F.sigma_coeff v x =
      F.sigma_hat_coeff v x + F.t₁₁ (f x) * inner ℝ (F.K_rot x (F.w_vec x)) (v x) := by
  have hexp := F.divergence_intrinsic_frame_expansion hx hf hv
  rw [hdiv_v, Fin.sum_univ_two] at hexp
  have hKw : inner ℝ (F.K_rot x (F.w_vec x)) (v x) =
      F.gamma 1 (f x) * inner ℝ (F.bz 0 x) (v x) -
        F.gamma 0 (f x) * inner ℝ (F.bz 1 x) (v x) := by
    rw [F.K_rot_w_vec hx, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  rw [sigma_coeff_def, sigma_hat_coeff_def, hKw]
  linear_combination F.t₁₁ (f x) * hexp.symm

/-- Compatible divergence-free decomposition (`div(u) = 0` near `f x` and `div(v)(x) = 0`),
replacing `2 σ + T_div v` by `2 σ̂ + T_{div,c} v` and eliminating `-2 div(v) X₃_tan`. -/
theorem bochnerLaplacian_of_divergence_eq_zero_compatible {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) {u : Π y : M₀, TangentSpace I₀ y} (hu : CMDiff ∞ (T% u))
    {v : Π z : M, TangentSpace I z} (hv : CMDiff ∞ (T% v))
    (huv : ∀ᶠ z in 𝓝 x, u (f z) = mfderiv I I₀ f z (v z))
    (hdiv : ∀ᶠ y in 𝓝 (f x), divergence I₀ u y = 0)
    (hdiv_v : divergence I v x = 0) :
    F.bochnerTanComp u x =
        bochnerLaplacian I v x + F.extrinsicGaussianCurvature x • v x -
          (2 * F.meanCurvature x) • F.shapeOp ((hf.contMDiff.of_le (by simp)) x) (v x) +
          F.E_op x (v x) +
          hessian I₀ (fun z ↦ inner ℝ (F.b 0 z) (u z)) (f x) (F.b 2 (f x)) (F.b 2 (f x)) •
            F.bz 0 x +
          hessian I₀ (fun z ↦ inner ℝ (F.b 1 z) (u z)) (f x) (F.b 2 (f x)) (F.b 2 (f x)) •
            F.bz 1 x +
          F.N_op x (F.q_tan u x) ∧
      F.bochnerNormComp u x =
        2 * F.sigma_hat_coeff v x +
          F.gamma 2 (f x) *
            (mvfderiv I (fun z ↦ inner ℝ (F.bz 0 z) (v z)) x (F.bz 1 x) -
              mvfderiv I (fun z ↦ inner ℝ (F.bz 1 z) (v z)) x (F.bz 0 x)) +
          2 * F.secondFundForm x (F.w_vec x) (F.K_rot x (v x)) +
          F.secondFundFormAdj x (F.X₃_tan x) (v x) +
          F.T_div_c_form x (v x) -
          hessian I₀ (fun z ↦ inner ℝ (F.b 0 z) (u z)) (f x) (F.b 0 (f x)) (F.b 2 (f x)) -
          hessian I₀ (fun z ↦ inner ℝ (F.b 1 z) (u z)) (f x) (F.b 1 (f x)) (F.b 2 (f x)) +
          inner ℝ (F.K_rot x (F.w_vec x)) (F.q_tan u x) := by
  rcases F.bochnerLaplacian_of_divergence_eq_zero hx hf hu hv huv hdiv with ⟨ht, hn⟩
  refine ⟨?_, ?_⟩
  · rw [ht, hdiv_v, mul_zero, zero_smul, sub_zero]
  · have hsig := F.sigma_coeff_of_divergence_eq_zero hx hf ((hv x).mdifferentiableAt (by simp))
      hdiv_v
    have hTc : F.T_div_c_form x (v x) =
        F.T_div_form x (v x) + 2 * F.t₁₁ (f x) * inner ℝ (F.K_rot x (F.w_vec x)) (v x) := by
      rw [T_div_c_form_def, T_div_form_def, F.K_rot_add, F.K_rot_smul, inner_add_left,
        real_inner_smul_left]
      ring
    rw [hn, hsig, hTc]
    ring

/-- Compatible divergence-free decomposition when `Ω₁₂(b¹, b²) = 0`, matching `κ v` verbatim. -/
theorem bochnerLaplacian_of_divergence_eq_zero_compatible_of_curvatureForm_zero {x : M}
    (hx : x ∈ U) (hf : IsIsometricImmersion I I₀ ∞ f)
    (hcurv : F.curvatureForm 0 1 (f x) ![F.b 0 (f x), F.b 1 (f x)] = 0)
    {u : Π y : M₀, TangentSpace I₀ y} (hu : CMDiff ∞ (T% u))
    {v : Π z : M, TangentSpace I z} (hv : CMDiff ∞ (T% v))
    (huv : ∀ᶠ z in 𝓝 x, u (f z) = mfderiv I I₀ f z (v z))
    (hdiv : ∀ᶠ y in 𝓝 (f x), divergence I₀ u y = 0)
    (hdiv_v : divergence I v x = 0) :
    F.bochnerTanComp u x =
        bochnerLaplacian I v x + gaussianCurvature I M x • v x -
          (2 * F.meanCurvature x) • F.shapeOp ((hf.contMDiff.of_le (by simp)) x) (v x) +
          F.E_op x (v x) +
          hessian I₀ (fun z ↦ inner ℝ (F.b 0 z) (u z)) (f x) (F.b 2 (f x)) (F.b 2 (f x)) •
            F.bz 0 x +
          hessian I₀ (fun z ↦ inner ℝ (F.b 1 z) (u z)) (f x) (F.b 2 (f x)) (F.b 2 (f x)) •
            F.bz 1 x +
          F.N_op x (F.q_tan u x) ∧
      F.bochnerNormComp u x =
        2 * F.sigma_hat_coeff v x +
          F.gamma 2 (f x) *
            (mvfderiv I (fun z ↦ inner ℝ (F.bz 0 z) (v z)) x (F.bz 1 x) -
              mvfderiv I (fun z ↦ inner ℝ (F.bz 1 z) (v z)) x (F.bz 0 x)) +
          2 * F.secondFundForm x (F.w_vec x) (F.K_rot x (v x)) +
          F.secondFundFormAdj x (F.X₃_tan x) (v x) +
          F.T_div_c_form x (v x) -
          hessian I₀ (fun z ↦ inner ℝ (F.b 0 z) (u z)) (f x) (F.b 0 (f x)) (F.b 2 (f x)) -
          hessian I₀ (fun z ↦ inner ℝ (F.b 1 z) (u z)) (f x) (F.b 1 (f x)) (F.b 2 (f x)) +
          inner ℝ (F.K_rot x (F.w_vec x)) (F.q_tan u x) := by
  have hK : gaussianCurvature I M x = F.extrinsicGaussianCurvature x := by
    rw [F.gaussianCurvature_eq_curvatureForm_add_extrinsic hx hf, hcurv, zero_add]
  rw [hK]
  exact F.bochnerLaplacian_of_divergence_eq_zero_compatible hx hf hu hv huv hdiv hdiv_v

end DivFreeTheorems

end DivergenceFreeBochnerDecomposition

end AdaptedOrthonormalFrameOn

end Papers.arxiv_2405_11562
