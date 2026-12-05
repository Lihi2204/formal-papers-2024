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

public import Papers.arxiv_2405_11562.NormalBochner
public import Papers.arxiv_2405_11562.VorticityAndDivergence

/-!
# General Tangential and Normal Decomposition of the Bochner Laplacian

Formalization (in Lean under standard Lean axioms) of the combined operators `T`, `N`, `E`
(including the explicit expansion of `E`), the tangential and normal components `B_t` and `B_n`
of the ambient Bochner Laplacian `Δ_B u = B_t + B_n b^3`, orientation invariance of `B_n b^3`, and
the general restriction decomposition (Theorem 5.5, Eq. (21)) from
Section 5 of Jukka Tuomela, *"On the restriction of various Laplace operators on submanifolds"*
(`arXiv:2405.11562v1`). The divergence-free specialization (Theorem 5.6) is formalized in
`Papers.arxiv_2405_11562.BochnerDecomposition.DivFree`.

## Main declarations

- `Papers.arxiv_2405_11562.AdaptedOrthonormalFrameOn.T_form`, `N_op`, `E_op`,
  `E_op_explicit_eq`: combined `1`-form `T = T₀ + T₂`, normal-coupling operator
  `N = 2 γ₃ K - 2 H g`, and frame-dependent tensor `E = E₂ - 2 H γ₃ K` with its explicit expansion
  (lines 805–810, 964–968).
- `Papers.arxiv_2405_11562.AdaptedOrthonormalFrameOn.bochnerTanComp`,
  `Papers.arxiv_2405_11562.AdaptedOrthonormalFrameOn.bochnerNormComp`,
  `Papers.arxiv_2405_11562.AdaptedOrthonormalFrameOn.bochnerLaplacian_eq_tan_add_norm`:
  tangential component `B_t` and normal component `B_n` of `Δ_B u` along `M`.
- `Papers.arxiv_2405_11562.AdaptedOrthonormalFrameOn.flipNormal`,
  `flipNormal_bochnerNormComp_smul_b2`, `flipNormal_secondFundForm_eq_neg`,
  `flipNormal_meanCurvature_eq_neg`: orientation invariance of `B_n b^3` under `b^3 ↦ -b^3`
  (line 824).
- `Papers.arxiv_2405_11562.AdaptedOrthonormalFrameOn.bochnerLaplacian_tangential_and_normal_eq`,
  `bochnerLaplacian_tangential_and_normal_eq_of_curvatureForm_zero`,
  `bochnerLaplacian_tangential_and_normal_compatible_eq`: **Theorem 5.5** (Eq. (21),
  lines 804–828).

## Source correspondence

- `laplace.tex`, Section 5 (lines 803–828 and 964–968, Theorem 5.5, Eq. (21)). See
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

/-! ### 1. Combined Operators `T`, `N`, `E`, Components `B_t`, `B_n`, and Normal Orientation -/

section BochnerOperatorsAndComponents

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

/-- Combined `1`-form `T = T₀ + T₂` on `T_x M`. -/
def T_form [T2Space M₀] (x : M) (v : TangentSpace I x) : ℝ :=
  F.T₀_form x v + F.T₂_form x v

theorem T_form_def [T2Space M₀] (x : M) (v : TangentSpace I x) :
    F.T_form x v = F.T₀_form x v + F.T₂_form x v := (rfl)

/-- Normal-derivative coupling operator `N(w) = 2 γ₃ K(w) - 2 H w` on `T_x M`. -/
def N_op (x : M) (w : TangentSpace I x) : TangentSpace I x :=
  (2 * F.gamma 2 (f x)) • F.K_rot x w - (2 * F.meanCurvature x) • w

theorem N_op_def (x : M) (w : TangentSpace I x) :
    F.N_op x w = (2 * F.gamma 2 (f x)) • F.K_rot x w - (2 * F.meanCurvature x) • w := (rfl)

/-- Combined tangential endomorphism `E(v) = E₂(v) - 2 H γ₃ K(v)` on `T_x M`. -/
def E_op (x : M) (v : TangentSpace I x) : TangentSpace I x :=
  F.E₂_op x v - (2 * F.meanCurvature x * F.gamma 2 (f x)) • F.K_rot x v

theorem E_op_def (x : M) (v : TangentSpace I x) :
    F.E_op x v = F.E₂_op x v - (2 * F.meanCurvature x * F.gamma 2 (f x)) • F.K_rot x v := (rfl)

/-- Explicit expansion of the frame-dependent operator `E`:
`E(v) = ⟪X₃_tan, v⟫ X₃_tan - γ₃² v + (b^3(γ₃) - 2 H γ₃ - ⟪X₃_tan, w⟫) K(v)`. -/
theorem E_op_explicit_eq (x : M) (v : TangentSpace I x) :
    F.E_op x v =
      inner ℝ (F.X₃_tan x) v • F.X₃_tan x - (F.gamma 2 (f x) ^ 2) • v +
        (mvfderiv I₀ (F.gamma 2) (f x) (F.b 2 (f x)) -
          2 * F.meanCurvature x * F.gamma 2 (f x) -
          inner ℝ (F.X₃_tan x) (F.w_vec x)) • F.K_rot x v := by
  rw [E_op_def, E₂_op_def, E₁_op_def, E₀_op_def]
  module

section BochnerComponents

variable [T2Space M₀]

/-- Intrinsic tangential component `B_t(x) ∈ T_x M` of the ambient Bochner Laplacian `Δ_B u(f x)`,
defined via the orthogonal tangential projection `π(Δ_B u(f x))`. -/
def bochnerTanComp (u : Π y : M₀, TangentSpace I₀ y) (x : M) : TangentSpace I x :=
  F.tangentProj x (bochnerLaplacian I₀ u (f x))

theorem bochnerTanComp_def (u : Π y : M₀, TangentSpace I₀ y) (x : M) :
    F.bochnerTanComp u x = F.tangentProj x (bochnerLaplacian I₀ u (f x)) := (rfl)

/-- Scalar normal component `B_n(x) = ⟪b^3(f x), Δ_B u(f x)⟫` of `Δ_B u(f x)` along `b^3`. -/
def bochnerNormComp (u : Π y : M₀, TangentSpace I₀ y) (x : M) : ℝ :=
  inner ℝ (F.b 2 (f x)) (bochnerLaplacian I₀ u (f x))

theorem bochnerNormComp_def (u : Π y : M₀, TangentSpace I₀ y) (x : M) :
    F.bochnerNormComp u x = inner ℝ (F.b 2 (f x)) (bochnerLaplacian I₀ u (f x)) := (rfl)

/-- Orthogonal decomposition `Δ_B u(f x) = df_x(B_t) + B_n b^3(f x)` for `x ∈ U`. -/
theorem bochnerLaplacian_eq_tan_add_norm (u : Π y : M₀, TangentSpace I₀ y) {x : M} (hx : x ∈ U) :
    bochnerLaplacian I₀ u (f x) =
      mfderiv I I₀ f x (F.bochnerTanComp u x) + F.bochnerNormComp u x • F.b 2 (f x) := by
  rw [bochnerTanComp_def, bochnerNormComp_def, F.mfderiv_tangentProj hx, sub_add_cancel]

/-- Pushforward of `bochnerTanComp` equals the orthogonal projection onto `df_x(T_x M)`. -/
theorem mfderiv_bochnerTanComp_eq_starProjection (u : Π y : M₀, TangentSpace I₀ y)
    {x : M} (hx : x ∈ U) :
    mfderiv I I₀ f x (F.bochnerTanComp u x) =
      (LinearMap.range (mfderiv I I₀ f x).toLinearMap).starProjection
        (bochnerLaplacian I₀ u (f x)) := by
  rw [bochnerTanComp_def, tangentProj_def, ← F.starProjection_tangent_eq hx]

/-- The normal vector `B_n b^3` equals `Δ_B u(f x) - π(Δ_B u(f x))`, so it depends only on the
submanifold `M` and not on the choice of unit normal orientation `±b^3`. -/
theorem bochnerNormComp_smul_b2_eq_sub_starProjection (u : Π y : M₀, TangentSpace I₀ y)
    {x : M} (hx : x ∈ U) :
    F.bochnerNormComp u x • F.b 2 (f x) =
      bochnerLaplacian I₀ u (f x) -
        (LinearMap.range (mfderiv I I₀ f x).toLinearMap).starProjection
          (bochnerLaplacian I₀ u (f x)) := by
  rw [← F.mfderiv_bochnerTanComp_eq_starProjection u hx]
  exact eq_sub_of_add_eq' (F.bochnerLaplacian_eq_tan_add_norm u hx).symm

private theorem bochnerTanComp_and_norm_eq_of_eq {u : Π y : M₀, TangentSpace I₀ y}
    {x : M} (hx : x ∈ U) (hf : IsIsometricImmersion I I₀ ∞ f)
    {B_t : TangentSpace I x} {B_n : ℝ}
    (h : bochnerLaplacian I₀ u (f x) = mfderiv I I₀ f x B_t + B_n • F.b 2 (f x)) :
    F.bochnerTanComp u x = B_t ∧ F.bochnerNormComp u x = B_n := by
  have hy := F.mapsTo hx
  have hb0 : F.b 0 (f x) = mfderiv I I₀ f x (F.bz 0 x) := (F.tangent_adapted x hx 0).symm
  have hb1 : F.b 1 (f x) = mfderiv I I₀ f x (F.bz 1 x) := (F.tangent_adapted x hx 1).symm
  have h0 : inner ℝ (F.b 0 (f x)) (bochnerLaplacian I₀ u (f x)) = inner ℝ (F.bz 0 x) B_t := by
    rw [h, inner_add_right, real_inner_smul_right, F.b_inner hy 0 2, hb0, hf.inner_mfderiv]
    simp
  have h1 : inner ℝ (F.b 1 (f x)) (bochnerLaplacian I₀ u (f x)) = inner ℝ (F.bz 1 x) B_t := by
    rw [h, inner_add_right, real_inner_smul_right, F.b_inner hy 1 2, hb1, hf.inner_mfderiv]
    simp
  have h2 : inner ℝ (F.b 2 (f x)) (bochnerLaplacian I₀ u (f x)) = B_n := by
    rw [h, inner_add_right, F.b2_inner_mfderiv hx, zero_add, real_inner_smul_right,
      F.b_inner hy 2 2]
    simp
  have hrepr := F.bz_repr hx B_t
  rw [Fin.sum_univ_two] at hrepr
  refine ⟨?_, by rw [bochnerNormComp_def, h2]⟩
  rw [bochnerTanComp_def, tangentProj_def, h0, h1, ← hrepr]

end BochnerComponents

omit [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun y : M₀ ↦ TangentSpace I₀ y)] in
/-- Adapted orthonormal frame obtained from `F` by reversing the unit normal orientation
`b^3 ↦ -b^3` while keeping `b^1`, `b^2`, and `b_z^j` unchanged. -/
def flipNormal : AdaptedOrthonormalFrameOn I I₀ f U U₀ :=
  let b' : Fin 3 → Π y : M₀, TangentSpace I₀ y := ![F.b 0, F.b 1, fun y ↦ -F.b 2 y]
  have hb'_orth : ∀ y ∈ U₀, Orthonormal ℝ (fun i ↦ b' i y) := fun y hy ↦ by
    have hb'_eq : ∀ i : Fin 3, b' i y = (if i = 2 then (-1 : ℝ) else 1) • F.b i y := by
      rintro ⟨_ | _ | _ | n, hi⟩
      · exact (one_smul ℝ _).symm
      · exact (one_smul ℝ _).symm
      · exact (neg_one_smul ℝ _).symm
      · omega
    refine ⟨fun i ↦ ?_, fun {i j} hij ↦ ?_⟩
    · dsimp only
      rw [hb'_eq i, norm_smul, (F.orthonormal_b y hy).1 i]
      split_ifs <;> norm_num
    · dsimp only
      rw [hb'_eq i, hb'_eq j, real_inner_smul_left, real_inner_smul_right,
        (F.orthonormal_b y hy).2 hij, mul_zero, mul_zero]
  { dim_eq := F.dim_eq
    dim₀_eq := F.dim₀_eq
    isOpen_dom := F.isOpen_dom
    isOpen_cod := F.isOpen_cod
    mapsTo := F.mapsTo
    b := b'
    isLocalFrameOn_b :=
      { linearIndependent := fun {y} hy ↦ (hb'_orth y hy).linearIndependent
        generating := fun {y} hy ↦ by
          have hcard : Fintype.card (Fin 3) = Module.finrank ℝ (TangentSpace I₀ y) := by
            rw [Fintype.card_fin]
            change 3 = Module.finrank ℝ E₀
            exact F.dim₀_eq.symm
          have hspan := (basisOfOrthonormalOfCardEqFinrank (hb'_orth y hy) hcard).span_eq
          rw [coe_basisOfOrthonormalOfCardEqFinrank] at hspan
          exact hspan.ge
        contMDiffOn := by
          rintro ⟨_ | _ | _ | n, hi⟩
          · exact F.isLocalFrameOn_b.contMDiffOn 0
          · exact F.isLocalFrameOn_b.contMDiffOn 1
          · exact ((contMDiffOn_const (c := (-1 : ℝ))).smul_section
              (F.isLocalFrameOn_b.contMDiffOn 2)).congr fun y _ ↦
                congrArg _ (neg_one_smul ℝ (F.b 2 y)).symm
          · omega }
    orthonormal_b := hb'_orth
    bz := F.bz
    isLocalFrameOn_bz := F.isLocalFrameOn_bz
    orthonormal_bz := F.orthonormal_bz
    tangent_adapted := by
      rintro x hx ⟨_ | _ | n, hi⟩
      · exact F.tangent_adapted x hx 0
      · exact F.tangent_adapted x hx 1
      · omega }

omit [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun y : M₀ ↦ TangentSpace I₀ y)] in
@[simp]
theorem flipNormal_b0 : F.flipNormal.b 0 = F.b 0 := (rfl)

omit [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun y : M₀ ↦ TangentSpace I₀ y)] in
@[simp]
theorem flipNormal_b1 : F.flipNormal.b 1 = F.b 1 := (rfl)

omit [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun y : M₀ ↦ TangentSpace I₀ y)] in
@[simp]
theorem flipNormal_b2 : F.flipNormal.b 2 = -F.b 2 := (rfl)

omit [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun y : M₀ ↦ TangentSpace I₀ y)] in
@[simp]
theorem flipNormal_bz : F.flipNormal.bz = F.bz := (rfl)

/-- Reversing the normal orientation `b^3 ↦ -b^3` leaves the normal vector `B_n b^3` unchanged. -/
theorem flipNormal_bochnerNormComp_smul_b2 [T2Space M₀] (u : Π y : M₀, TangentSpace I₀ y)
    {x : M} (hx : x ∈ U) :
    F.flipNormal.bochnerNormComp u x • F.flipNormal.b 2 (f x) =
      F.bochnerNormComp u x • F.b 2 (f x) := by
  rw [F.flipNormal.bochnerNormComp_smul_b2_eq_sub_starProjection u hx,
    F.bochnerNormComp_smul_b2_eq_sub_starProjection u hx]

section FlipNormalCurvature

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Reversing `b^3 ↦ -b^3` negates the scalar second fundamental form `S`. -/
theorem flipNormal_secondFundForm_eq_neg (x : M) (v₁ v₂ : TangentSpace I x) :
    F.flipNormal.secondFundForm x v₁ v₂ = -F.secondFundForm x v₁ v₂ := by
  rw [secondFundForm_def, secondFundForm_def, flipNormal_b2, Pi.neg_apply, inner_neg_right]

/-- Reversing `b^3 ↦ -b^3` negates the mean curvature `H` on `U`. -/
theorem flipNormal_meanCurvature_eq_neg [I.Boundaryless] [T2Space M] {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) :
    F.flipNormal.meanCurvature x = -F.meanCurvature x := by
  rw [meanCurvature_def, meanCurvature_def, F.flipNormal.t₁₁_apply_f hx hf,
    F.flipNormal.t₂₂_apply_f hx hf, F.t₁₁_apply_f hx hf, F.t₂₂_apply_f hx hf, flipNormal_bz,
    F.flipNormal_secondFundForm_eq_neg, F.flipNormal_secondFundForm_eq_neg]
  ring

end FlipNormalCurvature

end BochnerOperatorsAndComponents

/-! ### 2. General Restriction of the Bochner Laplacian (`\label{lause}`, `\label{yl-kaavat}`) -/

section GeneralBochnerDecomposition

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

/-- Full ambient decomposition `Δ_B u(f x) = df_x(B_t) + B_n b^3(f x)` on a general curved ambient
`3`-manifold `M₀` for any smooth `u` restricting to smooth `v` near `x ∈ U`. -/
theorem bochnerLaplacian_decomp_eq {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) {u : Π y : M₀, TangentSpace I₀ y} (hu : CMDiff ∞ (T% u))
    {v : Π z : M, TangentSpace I z} (hv : CMDiff ∞ (T% v))
    (huv : ∀ᶠ z in 𝓝 x, u (f z) = mfderiv I I₀ f z (v z)) :
    bochnerLaplacian I₀ u (f x) =
      mfderiv I I₀ f x
          (bochnerLaplacian I v x + F.extrinsicGaussianCurvature x • v x -
            (2 * F.meanCurvature x) • F.shapeOp ((hf.contMDiff.of_le (by simp)) x) (v x) +
            F.E_op x (v x) + (2 * F.rho u (f x)) • F.X₃_tan x +
            hessian I₀ (fun z ↦ inner ℝ (F.b 0 z) (u z)) (f x) (F.b 2 (f x)) (F.b 2 (f x)) •
              F.bz 0 x +
            hessian I₀ (fun z ↦ inner ℝ (F.b 1 z) (u z)) (f x) (F.b 2 (f x)) (F.b 2 (f x)) •
              F.bz 1 x +
            F.N_op x (F.q_tan u x)) +
        (2 * F.sigma_coeff v x +
          2 * F.secondFundForm x (F.w_vec x) (F.K_rot x (v x)) -
          F.secondFundForm x (F.X₃_tan x) (v x) +
          F.T_form x (v x) +
          hessian I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) (f x) (F.b 2 (f x)) (F.b 2 (f x)) -
          2 * inner ℝ (F.X₃_tan x) (F.q_tan u x) -
          2 * F.meanCurvature x * F.rho u (f x)) • F.b 2 (f x) := by
  rw [F.bochnerLaplacian_eq_frame_sum u (F.mapsTo hx), F.secondCovDeriv_b0_add_b1_eq hx hf hu hv
    huv, F.secondCovDeriv_b2_b2_eq hx hf hu ((hv x).mdifferentiableAt (by simp)) huv, E_op_def,
    N_op_def, T_form_def]
  simp only [map_add, map_sub, map_smul, smul_add, smul_smul, add_smul, sub_smul]
  module

/-- Tangential and normal components `B_t` and `B_n` of `Δ_B u` along `M` on a general curved
ambient `3`-manifold `M₀`. -/
theorem bochnerLaplacian_tangential_and_normal_eq {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) {u : Π y : M₀, TangentSpace I₀ y} (hu : CMDiff ∞ (T% u))
    {v : Π z : M, TangentSpace I z} (hv : CMDiff ∞ (T% v))
    (huv : ∀ᶠ z in 𝓝 x, u (f z) = mfderiv I I₀ f z (v z)) :
    F.bochnerTanComp u x =
        bochnerLaplacian I v x + F.extrinsicGaussianCurvature x • v x -
          (2 * F.meanCurvature x) • F.shapeOp ((hf.contMDiff.of_le (by simp)) x) (v x) +
          F.E_op x (v x) + (2 * F.rho u (f x)) • F.X₃_tan x +
          hessian I₀ (fun z ↦ inner ℝ (F.b 0 z) (u z)) (f x) (F.b 2 (f x)) (F.b 2 (f x)) •
            F.bz 0 x +
          hessian I₀ (fun z ↦ inner ℝ (F.b 1 z) (u z)) (f x) (F.b 2 (f x)) (F.b 2 (f x)) •
            F.bz 1 x +
          F.N_op x (F.q_tan u x) ∧
      F.bochnerNormComp u x =
        2 * F.sigma_coeff v x +
          2 * F.secondFundForm x (F.w_vec x) (F.K_rot x (v x)) -
          F.secondFundForm x (F.X₃_tan x) (v x) +
          F.T_form x (v x) +
          hessian I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) (f x) (F.b 2 (f x)) (F.b 2 (f x)) -
          2 * inner ℝ (F.X₃_tan x) (F.q_tan u x) -
          2 * F.meanCurvature x * F.rho u (f x) :=
  F.bochnerTanComp_and_norm_eq_of_eq hx hf (F.bochnerLaplacian_decomp_eq hx hf hu hv huv)

/-- Tangential and normal components `B_t` and `B_n` of `Δ_B u` when `Ω₁₂(b¹, b²) = 0` (including
flat ambient `3`-manifolds), matching the intrinsic Gaussian curvature `κ v` verbatim. -/
theorem bochnerLaplacian_tangential_and_normal_eq_of_curvatureForm_zero {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f)
    (hcurv : F.curvatureForm 0 1 (f x) ![F.b 0 (f x), F.b 1 (f x)] = 0)
    {u : Π y : M₀, TangentSpace I₀ y} (hu : CMDiff ∞ (T% u))
    {v : Π z : M, TangentSpace I z} (hv : CMDiff ∞ (T% v))
    (huv : ∀ᶠ z in 𝓝 x, u (f z) = mfderiv I I₀ f z (v z)) :
    F.bochnerTanComp u x =
        bochnerLaplacian I v x + gaussianCurvature I M x • v x -
          (2 * F.meanCurvature x) • F.shapeOp ((hf.contMDiff.of_le (by simp)) x) (v x) +
          F.E_op x (v x) + (2 * F.rho u (f x)) • F.X₃_tan x +
          hessian I₀ (fun z ↦ inner ℝ (F.b 0 z) (u z)) (f x) (F.b 2 (f x)) (F.b 2 (f x)) •
            F.bz 0 x +
          hessian I₀ (fun z ↦ inner ℝ (F.b 1 z) (u z)) (f x) (F.b 2 (f x)) (F.b 2 (f x)) •
            F.bz 1 x +
          F.N_op x (F.q_tan u x) ∧
      F.bochnerNormComp u x =
        2 * F.sigma_coeff v x +
          2 * F.secondFundForm x (F.w_vec x) (F.K_rot x (v x)) -
          F.secondFundForm x (F.X₃_tan x) (v x) +
          F.T_form x (v x) +
          hessian I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) (f x) (F.b 2 (f x)) (F.b 2 (f x)) -
          2 * inner ℝ (F.X₃_tan x) (F.q_tan u x) -
          2 * F.meanCurvature x * F.rho u (f x) := by
  have hK : gaussianCurvature I M x = F.extrinsicGaussianCurvature x := by
    rw [F.gaussianCurvature_eq_curvatureForm_add_extrinsic hx hf, hcurv, zero_add]
  rw [hK]
  exact F.bochnerLaplacian_tangential_and_normal_eq hx hf hu hv huv

/-- Specialization of `bochnerLaplacian_tangential_and_normal_eq` to a compatible extension
(`ρ(u)(f x) = 0`), eliminating the `2 ρ X₃_tan` and `-2 H ρ` defect terms. -/
theorem bochnerLaplacian_tangential_and_normal_compatible_eq {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) {u : Π y : M₀, TangentSpace I₀ y} (hu : CMDiff ∞ (T% u))
    {v : Π z : M, TangentSpace I z} (hv : CMDiff ∞ (T% v))
    (huv : ∀ᶠ z in 𝓝 x, u (f z) = mfderiv I I₀ f z (v z))
    (hcompat : F.rho u (f x) = 0) :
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
        2 * F.sigma_coeff v x +
          2 * F.secondFundForm x (F.w_vec x) (F.K_rot x (v x)) -
          F.secondFundForm x (F.X₃_tan x) (v x) +
          F.T_form x (v x) +
          hessian I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) (f x) (F.b 2 (f x)) (F.b 2 (f x)) -
          2 * inner ℝ (F.X₃_tan x) (F.q_tan u x) := by
  rcases F.bochnerLaplacian_tangential_and_normal_eq hx hf hu hv huv with ⟨ht, hn⟩
  rw [hcompat, mul_zero, zero_smul, add_zero] at ht
  rw [hcompat, mul_zero, sub_zero] at hn
  exact ⟨ht, hn⟩

end GeneralBochnerDecomposition

end AdaptedOrthonormalFrameOn

end Papers.arxiv_2405_11562
