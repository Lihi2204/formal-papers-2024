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

public import Papers.arxiv_2405_11562.DiffusionOperators.Operators
public import Papers.arxiv_2405_11562.NormalAndCodazzi
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SecondCovariantDerivative

import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

/-!
# Auxiliary Tensors and Frame Split for the Tangential Bochner Laplacian

Formalization (in Lean under standard Lean axioms) of the local-frame Bochner Laplacian split
(`laplace.tex`, lines 601–608) and the Section 5 auxiliary tensors `K`, `w = [b_z¹, b_z²]`, `T₀`,
`Q`, `σ = S_{ij} Q^{ij}`, and `-P` (`thirdFundForm`, lines 614–662) from Jukka Tuomela, *"On the
restriction of various Laplace operators on submanifolds"* (`arXiv:2405.11562v1`).

## Main declarations

- `Papers.arxiv_2405_11562.AdaptedOrthonormalFrameOn.X₁`, `X₂`, `secondCovDeriv_b_eq`,
  `bochnerLaplacian_eq_frame_sum`, `bochnerLaplacian_eq_iterated_sub_X_add_b2`,
  `secondCovDeriv_bz_eq`, `bochnerLaplacian_intrinsic_eq_frame_sum`: frame expansion of `Δ_B u`
  and `Δ_B v`.
- `Papers.arxiv_2405_11562.AdaptedOrthonormalFrameOn.K_rot`, `K_amb`, `q_tan`, `Q_mat`,
  `w_vec`, `sigma_coeff`, `T₀_form`, `thirdFundForm`: Section 5 auxiliary operators and tensors,
  Cayley-Hamilton identity `neg_shapeOp_comp_shapeOp`, and negative semidefiniteness / strict
  negative definiteness (`neg_thirdFundForm_self_nonpos`, `neg_thirdFundForm_self_neg`).
- `Papers.arxiv_2405_11562.sphere_prod_real_neg_thirdFundForm_pos`,
  `Papers.arxiv_2405_11562.flatPlane_neg_thirdFundForm_eq_zero`: counterexamples to the remark
  `"Note that P is negative definite"` (`laplace.tex`, line 654).

## Source correspondence

- `laplace.tex`, Section 5 (lines 599–662). See `README.md ## Formalization Notes` for the
  definiteness note on `P = κ g - 2 H S`.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Metric Module Set TauCeti
  TauCeti.Manifold VectorField
open PaperLib.Geometry.Riemannian
open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace TauCeti Topology

noncomputable section

namespace Papers.arxiv_2405_11562

namespace AdaptedOrthonormalFrameOn

/-! ### 1. Second Covariant Derivative on Local Frames and Bochner Laplacian Split -/

section FrameBochnerSplit

private theorem secondCovariantDerivative_apply_of_isOpen
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [T2Space M'] [IsManifold I' ∞ M']
    [RiemannianBundle (fun z : M' ↦ TangentSpace I' z)]
    [IsContMDiffRiemannianBundle I' ∞ E' (fun z : M' ↦ TangentSpace I' z)]
    {u : Π z : M', TangentSpace I' z} (hu : CMDiff ∞ (T% u))
    {W : Set M'} (hW : IsOpen W) {y : M'} (hy : y ∈ W)
    {Y : Π z : M', TangentSpace I' z} (hY : CMDiff[W] ∞ (T% Y))
    (w : TangentSpace I' y) :
    (leviCivitaConnection I' M').secondCovariantDerivative
        (leviCivitaConnection I' M') u y w (Y y) =
      leviCivitaConnection I' M' (fun z ↦ leviCivitaConnection I' M' u z (Y z)) y w -
        leviCivitaConnection I' M' u y (leviCivitaConnection I' M' Y y w) := by
  let cov := leviCivitaConnection I' M'
  obtain ⟨ρ, -, hρ⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I') y).mem_iff.mp (hW.mem_nhds hy)
  let Y' : Π z : M', TangentSpace I' z := (ρ : M' → ℝ) • Y
  have hY' : CMDiff ∞ (T% Y') :=
    (ρ.contMDiff.of_le (mod_cast le_top)).contMDiffOn.smul_section_of_tsupport hW hρ hY
  have hy_eq : Y' y = Y y := by simp [Y']
  have hevY : ∀ᶠ z in 𝓝 y, Y' z = Y z := by
    filter_upwards [ρ.eventuallyEq_one] with z hz
    change ρ z = 1 at hz
    simp [Y', hz]
  have hcovY : cov Y' y w = cov Y y w := by
    have h := cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((hY' y).mdifferentiableAt (by simp))
      (((hY y hy).contMDiffAt (hW.mem_nhds hy)).mdifferentiableAt (by simp))
      Filter.univ_mem hevY
    exact congrArg (fun L ↦ L w) h
  have hev_uY : ∀ᶠ z in 𝓝 y, cov u z (Y' z) = cov u z (Y z) :=
    hevY.mono fun z hz ↦ by rw [hz]
  have hmd_uY' : MDiffAt (T% (fun z ↦ cov u z (Y' z))) y :=
    ((cov.contMDiff_apply hY' (by simpa using hu)) y).mdifferentiableAt (by simp)
  have hmd_uY : MDiffAt (T% (fun z ↦ cov u z (Y z))) y :=
    hmd_uY'.congr_of_eventuallyEq (hev_uY.mono fun z hz ↦ by simp only [hz])
  have hcov_uY : cov (fun z ↦ cov u z (Y' z)) y w = cov (fun z ↦ cov u z (Y z)) y w := by
    have h := cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      hmd_uY' hmd_uY Filter.univ_mem hev_uY
    exact congrArg (fun L ↦ L w) h
  have h2 := cov.secondCovariantDerivative_apply cov hu y hY' w
  rw [hy_eq, hcov_uY, hcovY] at h2
  exact h2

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

section AmbientSplit

variable [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun y : M₀ ↦ TangentSpace I₀ y)]

/-- Ambient frame self-acceleration `X₁ = \overline{\nabla}_{b¹} b¹`. -/
def X₁ (y : M₀) : TangentSpace I₀ y :=
  leviCivitaConnection I₀ M₀ (F.b 0) y (F.b 0 y)

/-- Ambient frame self-acceleration `X₂ = \overline{\nabla}_{b²} b²`. -/
def X₂ (y : M₀) : TangentSpace I₀ y :=
  leviCivitaConnection I₀ M₀ (F.b 1) y (F.b 1 y)

theorem X₁_def (y : M₀) : F.X₁ y = leviCivitaConnection I₀ M₀ (F.b 0) y (F.b 0 y) := (rfl)

theorem X₂_def (y : M₀) : F.X₂ y = leviCivitaConnection I₀ M₀ (F.b 1) y (F.b 1 y) := (rfl)

variable [T2Space M₀]

/-- Second covariant derivative of a smooth ambient vector field `u` evaluated on an adapted frame
member `F.b j` at `y ∈ U₀`. -/
theorem secondCovDeriv_b_eq {u : Π z : M₀, TangentSpace I₀ z} (hu : CMDiff ∞ (T% u))
    {y : M₀} (hy : y ∈ U₀) (j : Fin 3) (w : TangentSpace I₀ y) :
    (leviCivitaConnection I₀ M₀).secondCovariantDerivative
        (leviCivitaConnection I₀ M₀) u y w (F.b j y) =
      leviCivitaConnection I₀ M₀ (fun z ↦ leviCivitaConnection I₀ M₀ u z (F.b j z)) y w -
        leviCivitaConnection I₀ M₀ u y (leviCivitaConnection I₀ M₀ (F.b j) y w) :=
  secondCovariantDerivative_apply_of_isOpen hu F.isOpen_cod hy
    (F.isLocalFrameOn_b.contMDiffOn j) w

/-- Frame trace identity for the ambient Bochner Laplacian (`laplace.tex`, lines 601–603):
`Δ_B u(y) = (∇² u)(b¹, b¹) + (∇² u)(b², b²) + (∇² u)(b³, b³)` for `y ∈ U₀`. -/
theorem bochnerLaplacian_eq_frame_sum (u : Π z : M₀, TangentSpace I₀ z)
    {y : M₀} (hy : y ∈ U₀) :
    bochnerLaplacian I₀ u y =
      (leviCivitaConnection I₀ M₀).secondCovariantDerivative
          (leviCivitaConnection I₀ M₀) u y (F.b 0 y) (F.b 0 y) +
        (leviCivitaConnection I₀ M₀).secondCovariantDerivative
          (leviCivitaConnection I₀ M₀) u y (F.b 1 y) (F.b 1 y) +
        (leviCivitaConnection I₀ M₀).secondCovariantDerivative
          (leviCivitaConnection I₀ M₀) u y (F.b 2 y) (F.b 2 y) := by
  let e : OrthonormalBasis (Fin 3) ℝ (TangentSpace I₀ y) :=
    (F.isLocalFrameOn_b.toBasisAt hy).toOrthonormalBasis (by
      rw [orthonormal_iff_ite]
      intro i j
      simpa using F.b_inner hy i j)
  have he (i : Fin 3) : e i = F.b i y := by simp [e]
  rw [bochnerLaplacian_eq_sum u y e, Fin.sum_univ_three, he 0, he 1, he 2]

/-- Expanded tangential/normal Bochner Laplacian decomposition (`laplace.tex`, lines 603–608):
`Δ_B u = \overline{\nabla}_{b¹}\overline{\nabla}_{b¹} u +
\overline{\nabla}_{b²}\overline{\nabla}_{b²} u - \overline{\nabla}_{X₁ + X₂} u +
(∇² u)(b³, b³)` on `U₀`. -/
theorem bochnerLaplacian_eq_iterated_sub_X_add_b2 {u : Π z : M₀, TangentSpace I₀ z}
    (hu : CMDiff ∞ (T% u)) {y : M₀} (hy : y ∈ U₀) :
    bochnerLaplacian I₀ u y =
      leviCivitaConnection I₀ M₀
          (fun z ↦ leviCivitaConnection I₀ M₀ u z (F.b 0 z)) y (F.b 0 y) +
        leviCivitaConnection I₀ M₀
          (fun z ↦ leviCivitaConnection I₀ M₀ u z (F.b 1 z)) y (F.b 1 y) -
        leviCivitaConnection I₀ M₀ u y (F.X₁ y + F.X₂ y) +
        (leviCivitaConnection I₀ M₀).secondCovariantDerivative
          (leviCivitaConnection I₀ M₀) u y (F.b 2 y) (F.b 2 y) := by
  rw [F.bochnerLaplacian_eq_frame_sum u hy, F.secondCovDeriv_b_eq hu hy 0 (F.b 0 y),
    F.secondCovDeriv_b_eq hu hy 1 (F.b 1 y), ← F.X₁_def, ← F.X₂_def, map_add]
  abel

end AmbientSplit

section IntrinsicSplit

variable [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Second covariant derivative of a smooth intrinsic vector field `v` evaluated on `F.bz j` at
`x ∈ U`. -/
theorem secondCovDeriv_bz_eq {v : Π z : M, TangentSpace I z} (hv : CMDiff ∞ (T% v))
    {x : M} (hx : x ∈ U) (j : Fin 2) (w : TangentSpace I x) :
    (leviCivitaConnection I M).secondCovariantDerivative
        (leviCivitaConnection I M) v x w (F.bz j x) =
      leviCivitaConnection I M (fun z ↦ leviCivitaConnection I M v z (F.bz j z)) x w -
        leviCivitaConnection I M v x (leviCivitaConnection I M (F.bz j) x w) :=
  secondCovariantDerivative_apply_of_isOpen hv F.isOpen_dom hx
    (F.isLocalFrameOn_bz.contMDiffOn j) w

/-- Frame trace identity for the intrinsic Bochner Laplacian on `M`:
`Δ_B v(x) = (∇² v)(b_z¹, b_z¹) + (∇² v)(b_z², b_z²)` for `x ∈ U`. -/
theorem bochnerLaplacian_eq_bz_sum (v : Π z : M, TangentSpace I z) {x : M} (hx : x ∈ U) :
    bochnerLaplacian I v x =
      (leviCivitaConnection I M).secondCovariantDerivative
          (leviCivitaConnection I M) v x (F.bz 0 x) (F.bz 0 x) +
        (leviCivitaConnection I M).secondCovariantDerivative
          (leviCivitaConnection I M) v x (F.bz 1 x) (F.bz 1 x) := by
  let e : OrthonormalBasis (Fin 2) ℝ (TangentSpace I x) :=
    (F.isLocalFrameOn_bz.toBasisAt hx).toOrthonormalBasis (by
      rw [orthonormal_iff_ite]
      intro i j
      simpa using F.bz_inner hx i j)
  have he (i : Fin 2) : e i = F.bz i x := by simp [e]
  rw [bochnerLaplacian_eq_sum v x e, Fin.sum_univ_two, he 0, he 1]

end IntrinsicSplit

end FrameBochnerSplit

/-! ### 2. Section 5 Auxiliary Tensors and Third Fundamental Form -/

section AuxiliaryTensors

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

/-- Quarter-turn skew-symmetric operator `K = θ_z¹ ⊗ θ_z² - θ_z² ⊗ θ_z¹` on `T_x M`
(`laplace.tex`, line 618): `K(v¹ b_z¹ + v² b_z²) = v² b_z¹ - v¹ b_z²`, so `K(b_z¹) = -b_z²` and
`K(b_z²) = b_z¹`. -/
def K_rot (x : M) (v : TangentSpace I x) : TangentSpace I x :=
  inner ℝ (F.bz 1 x) v • F.bz 0 x - inner ℝ (F.bz 0 x) v • F.bz 1 x

theorem K_rot_def (x : M) (v : TangentSpace I x) :
    F.K_rot x v = inner ℝ (F.bz 1 x) v • F.bz 0 x - inner ℝ (F.bz 0 x) v • F.bz 1 x := (rfl)

@[simp]
theorem K_rot_zero (x : M) : F.K_rot x 0 = 0 := by simp [K_rot_def]

theorem K_rot_add (x : M) (u v : TangentSpace I x) :
    F.K_rot x (u + v) = F.K_rot x u + F.K_rot x v := by
  simp only [K_rot_def, inner_add_right]
  module

theorem K_rot_smul (x : M) (c : ℝ) (v : TangentSpace I x) :
    F.K_rot x (c • v) = c • F.K_rot x v := by
  simp only [K_rot_def, real_inner_smul_right]
  module

theorem K_rot_neg (x : M) (v : TangentSpace I x) :
    F.K_rot x (-v) = -F.K_rot x v := by
  simpa using F.K_rot_smul x (-1) v

theorem K_rot_bz0 {x : M} (hx : x ∈ U) : F.K_rot x (F.bz 0 x) = -F.bz 1 x := by
  rw [K_rot_def, F.bz_inner hx 1 0, F.bz_inner hx 0 0]
  simp

theorem K_rot_bz1 {x : M} (hx : x ∈ U) : F.K_rot x (F.bz 1 x) = F.bz 0 x := by
  rw [K_rot_def, F.bz_inner hx 1 1, F.bz_inner hx 0 1]
  simp

theorem inner_K_rot_left {x : M} (hx : x ∈ U) (u v : TangentSpace I x) :
    inner ℝ (F.K_rot x u) v = -inner ℝ u (F.K_rot x v) := by
  have hu := F.bz_repr hx u
  have hv := F.bz_repr hx v
  rw [Fin.sum_univ_two] at hu hv
  have hb00 : inner ℝ (F.bz 0 x) (F.bz 0 x) = 1 := by simpa using F.bz_inner hx 0 0
  have hb01 : inner ℝ (F.bz 0 x) (F.bz 1 x) = 0 := by simpa using F.bz_inner hx 0 1
  have hb10 : inner ℝ (F.bz 1 x) (F.bz 0 x) = 0 := by simpa using F.bz_inner hx 1 0
  have hb11 : inner ℝ (F.bz 1 x) (F.bz 1 x) = 1 := by simpa using F.bz_inner hx 1 1
  rw [K_rot_def, K_rot_def]
  conv_lhs => rw [hv]
  conv_rhs => rw [hu]
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, hb00, hb01, hb10, hb11]
  ring

@[simp]
theorem inner_K_rot_self {x : M} (hx : x ∈ U) (v : TangentSpace I x) :
    inner ℝ (F.K_rot x v) v = 0 := by
  linarith [F.inner_K_rot_left hx v v, real_inner_comm v (F.K_rot x v)]

theorem K_rot_K_rot {x : M} (hx : x ∈ U) (v : TangentSpace I x) :
    F.K_rot x (F.K_rot x v) = -v := by
  have hv := F.bz_repr hx v
  rw [Fin.sum_univ_two] at hv
  conv_lhs => rw [hv]
  rw [F.K_rot_add, F.K_rot_smul, F.K_rot_smul, F.K_rot_bz0 hx, F.K_rot_bz1 hx,
    F.K_rot_add, F.K_rot_smul, F.K_rot_smul, F.K_rot_neg, F.K_rot_bz1 hx, F.K_rot_bz0 hx]
  conv_rhs => rw [hv]
  module

/-- Ambient tangential quarter-turn operator `K_amb(u) = ⟪b², u⟫ b¹ - ⟪b¹, u⟫ b²` on `T_y M₀`. -/
def K_amb (y : M₀) (u : TangentSpace I₀ y) : TangentSpace I₀ y :=
  inner ℝ (F.b 1 y) u • F.b 0 y - inner ℝ (F.b 0 y) u • F.b 1 y

theorem K_amb_def (y : M₀) (u : TangentSpace I₀ y) :
    F.K_amb y u = inner ℝ (F.b 1 y) u • F.b 0 y - inner ℝ (F.b 0 y) u • F.b 1 y := (rfl)

theorem mfderiv_K_rot {x : M} (hx : x ∈ U) (hf : IsIsometricImmersion I I₀ ∞ f)
    (v : TangentSpace I x) :
    mfderiv I I₀ f x (F.K_rot x v) = F.K_amb (f x) (mfderiv I I₀ f x v) := by
  have hi (i : Fin 2) :
      inner ℝ (F.bz i x) v = inner ℝ (F.b i.castSucc (f x)) (mfderiv I I₀ f x v) := by
    rw [← F.tangent_adapted x hx i, hf.inner_mfderiv]
  rw [K_rot_def, K_amb_def, map_sub, map_smul, map_smul, F.tangent_adapted x hx 0,
    F.tangent_adapted x hx 1, hi 0, hi 1]
  rfl

/-- Intrinsic tangential normal-derivative vector `q_tan(u)(x) = b³(u¹) b_z¹ + b³(u²) b_z²` on
`T_x M`, whose pushforward under `df_x` is `F.q u (f x)`. -/
def q_tan (u : Π y : M₀, TangentSpace I₀ y) (x : M) : TangentSpace I x :=
  mvfderiv I₀ (fun z ↦ inner ℝ (F.b 0 z) (u z)) (f x) (F.b 2 (f x)) • F.bz 0 x +
    mvfderiv I₀ (fun z ↦ inner ℝ (F.b 1 z) (u z)) (f x) (F.b 2 (f x)) • F.bz 1 x

theorem q_tan_def (u : Π y : M₀, TangentSpace I₀ y) (x : M) :
    F.q_tan u x =
      mvfderiv I₀ (fun z ↦ inner ℝ (F.b 0 z) (u z)) (f x) (F.b 2 (f x)) • F.bz 0 x +
        mvfderiv I₀ (fun z ↦ inner ℝ (F.b 1 z) (u z)) (f x) (F.b 2 (f x)) • F.bz 1 x := (rfl)

theorem mfderiv_q_tan (u : Π y : M₀, TangentSpace I₀ y) {x : M} (hx : x ∈ U) :
    mfderiv I I₀ f x (F.q_tan u x) = F.q u (f x) := by
  rw [q_tan_def, q_def, map_add, map_smul, map_smul, F.tangent_adapted x hx 0,
    F.tangent_adapted x hx 1]
  rfl

/-- Intrinsic `Q`-matrix `Q^{ij}(v) = b_z^i(v^j)` (`laplace.tex`, lines 637–640). -/
def Q_mat (v : Π z : M, TangentSpace I z) (x : M) (i j : Fin 2) : ℝ :=
  mvfderiv I (fun z ↦ inner ℝ (F.bz j z) (v z)) x (F.bz i x)

theorem Q_mat_def (v : Π z : M, TangentSpace I z) (x : M) (i j : Fin 2) :
    F.Q_mat v x i j = mvfderiv I (fun z ↦ inner ℝ (F.bz j z) (v z)) x (F.bz i x) := (rfl)

section WithAmbientConnection

variable [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun y : M₀ ↦ TangentSpace I₀ y)]

/-- Intrinsic frame-bracket vector field `w = γ₁ b_z¹ + γ₂ b_z²` on `M`
(`laplace.tex`, line 618). -/
def w_vec (x : M) : TangentSpace I x :=
  F.gamma 0 (f x) • F.bz 0 x + F.gamma 1 (f x) • F.bz 1 x

theorem w_vec_def (x : M) :
    F.w_vec x = F.gamma 0 (f x) • F.bz 0 x + F.gamma 1 (f x) • F.bz 1 x := (rfl)

theorem K_rot_w_vec {x : M} (hx : x ∈ U) :
    F.K_rot x (F.w_vec x) = F.gamma 1 (f x) • F.bz 0 x - F.gamma 0 (f x) • F.bz 1 x := by
  rw [w_vec_def, F.K_rot_add, F.K_rot_smul, F.K_rot_smul, F.K_rot_bz0 hx, F.K_rot_bz1 hx]
  module

/-- Contraction `σ = S_{ij} Q^{ij} = t₁₁ b_z¹(v¹) + t₁₂(b_z¹(v²) + b_z²(v¹)) + t₂₂ b_z²(v²)`
(`laplace.tex`, line 644). -/
def sigma_coeff (v : Π z : M, TangentSpace I z) (x : M) : ℝ :=
  F.t₁₁ (f x) * mvfderiv I (fun z ↦ inner ℝ (F.bz 0 z) (v z)) x (F.bz 0 x) +
    F.t₁₂ (f x) * (mvfderiv I (fun z ↦ inner ℝ (F.bz 1 z) (v z)) x (F.bz 0 x) +
      mvfderiv I (fun z ↦ inner ℝ (F.bz 0 z) (v z)) x (F.bz 1 x)) +
    F.t₂₂ (f x) * mvfderiv I (fun z ↦ inner ℝ (F.bz 1 z) (v z)) x (F.bz 1 x)

theorem sigma_coeff_def (v : Π z : M, TangentSpace I z) (x : M) :
    F.sigma_coeff v x =
      F.t₁₁ (f x) * mvfderiv I (fun z ↦ inner ℝ (F.bz 0 z) (v z)) x (F.bz 0 x) +
        F.t₁₂ (f x) * (mvfderiv I (fun z ↦ inner ℝ (F.bz 1 z) (v z)) x (F.bz 0 x) +
          mvfderiv I (fun z ↦ inner ℝ (F.bz 0 z) (v z)) x (F.bz 1 x)) +
        F.t₂₂ (f x) * mvfderiv I (fun z ↦ inner ℝ (F.bz 1 z) (v z)) x (F.bz 1 x) := (rfl)

/-- The `1`-form `T₀` along `M` (`laplace.tex`, lines 634–636):
`T₀ = (2 b_z¹(H) + Ω₂₃(b¹, b²)) θ_z¹ + (2 b_z²(H) - Ω₁₃(b¹, b²)) θ_z²`. -/
def T₀_form [T2Space M₀] (x : M) (v : TangentSpace I x) : ℝ :=
  (2 * mvfderiv I₀ F.meanCurvatureAmb (f x) (F.b 0 (f x)) +
      F.curvatureForm 1 2 (f x) ![F.b 0 (f x), F.b 1 (f x)]) * inner ℝ (F.bz 0 x) v +
    (2 * mvfderiv I₀ F.meanCurvatureAmb (f x) (F.b 1 (f x)) -
      F.curvatureForm 0 2 (f x) ![F.b 0 (f x), F.b 1 (f x)]) * inner ℝ (F.bz 1 x) v

theorem T₀_form_def [T2Space M₀] (x : M) (v : TangentSpace I x) :
    F.T₀_form x v =
      (2 * mvfderiv I₀ F.meanCurvatureAmb (f x) (F.b 0 (f x)) +
          F.curvatureForm 1 2 (f x) ![F.b 0 (f x), F.b 1 (f x)]) * inner ℝ (F.bz 0 x) v +
        (2 * mvfderiv I₀ F.meanCurvatureAmb (f x) (F.b 1 (f x)) -
          F.curvatureForm 0 2 (f x) ![F.b 0 (f x), F.b 1 (f x)]) * inner ℝ (F.bz 1 x) v := (rfl)

/-- On a flat ambient `3`-manifold, `Ω₁₃ = Ω₂₃ = 0`, so
`T₀ v = 2 b¹(H) ⟪b_z¹, v⟫ + 2 b²(H) ⟪b_z², v⟫` (`laplace.tex`, line 642). -/
theorem T₀_form_of_flat [T2Space M₀] {x : M}
    (hflat : (leviCivitaConnection I₀ M₀).curvatureTensor (f x) = 0) (v : TangentSpace I x) :
    F.T₀_form x v =
      2 * mvfderiv I₀ F.meanCurvatureAmb (f x) (F.b 0 (f x)) * inner ℝ (F.bz 0 x) v +
        2 * mvfderiv I₀ F.meanCurvatureAmb (f x) (F.b 1 (f x)) * inner ℝ (F.bz 1 x) v := by
  rw [T₀_form_def, F.curvatureForm_eq_zero_of_flat hflat 1 2,
    F.curvatureForm_eq_zero_of_flat hflat 0 2]
  simp

section SurfaceTensorProperties

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [T2Space M]

/-- The tensor `-P = 2 H S - κ g` (`laplace.tex`, line 654), coinciding with the classical third
fundamental form `⟪S u, S v⟫` whenever `Ω₁₂(b¹, b²) = 0`. -/
def thirdFundForm (x : M) (u v : TangentSpace I x) : ℝ :=
  2 * F.meanCurvature x * F.secondFundForm x u v - gaussianCurvature I M x * inner ℝ u v

theorem thirdFundForm_def (x : M) (u v : TangentSpace I x) :
    F.thirdFundForm x u v =
      2 * F.meanCurvature x * F.secondFundForm x u v - gaussianCurvature I M x * inner ℝ u v :=
  (rfl)

variable [I.Boundaryless]

/-- `w` is intrinsically well-defined as `[b_z¹, b_z²]` (`laplace.tex`, line 970). -/
theorem w_vec_eq_mlieBracket {x : M} (hx : x ∈ U) (hf : IsIsometricImmersion I I₀ ∞ f) :
    F.w_vec x = mlieBracket I (F.bz 0) (F.bz 1) x :=
  (F.mlieBracket_bz0_bz1 hx hf).symm

/-- `∇_{b_z¹} b_z¹ + ∇_{b_z²} b_z² = K w` (`Y₁ + Y₂ = K w` in `laplace.tex`, line 629). -/
theorem intrinsicCov_bz0_add_bz1_eq_K_rot_w_vec {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) :
    leviCivitaConnection I M (F.bz 0) x (F.bz 0 x) +
        leviCivitaConnection I M (F.bz 1) x (F.bz 1 x) =
      F.K_rot x (F.w_vec x) := by
  rw [F.intrinsicCov_bz_eq_sum hx 0 (F.bz 0 x), F.intrinsicCov_bz_eq_sum hx 1 (F.bz 1 x),
    Fin.sum_univ_two, Fin.sum_univ_two]
  have h00 : F.omegaz 0 0 x ![F.bz 0 x] = 0 := by rw [F.omegaz_diag hx 0]; rfl
  have h11 : F.omegaz 1 1 x ![F.bz 1 x] = 0 := by rw [F.omegaz_diag hx 1]; rfl
  have h10 : F.omegaz 1 0 x ![F.bz 0 x] = -F.gamma 0 (f x) := by
    rw [F.omegaz_skew hx 1 0, ContinuousAlternatingMap.neg_apply,
      ← F.gamma_castSucc_eq_omegaz hx hf 0]
    rfl
  have h01 : F.omegaz 0 1 x ![F.bz 1 x] = F.gamma 1 (f x) :=
    (F.gamma_castSucc_eq_omegaz hx hf 1).symm
  rw [h00, h11, h10, h01, F.K_rot_w_vec hx]
  module

/-- Contraction identity `σ = ∑_{i, j} S(b_z^i, b_z^j) Q^{ij}` on `U` (`laplace.tex`, line 644). -/
theorem sigma_coeff_eq_sum_secondFundForm_mul_Q_mat (v : Π z : M, TangentSpace I z)
    {x : M} (hx : x ∈ U) (hf : IsIsometricImmersion I I₀ ∞ f) :
    F.sigma_coeff v x =
      ∑ i : Fin 2, ∑ j : Fin 2, F.secondFundForm x (F.bz i x) (F.bz j x) * F.Q_mat v x i j := by
  have hf2 : ContMDiffAt I I₀ 2 f x := (hf.contMDiff.of_le (by simp)) x
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, sigma_coeff_def, Q_mat_def, Q_mat_def,
    Q_mat_def, Q_mat_def, ← F.t₁₁_apply_f hx hf, ← F.t₁₂_apply_f hx hf, ← F.t₂₂_apply_f hx hf,
    F.secondFundForm_symm hf2 (F.bz 1 x) (F.bz 0 x), ← F.t₁₂_apply_f hx hf]
  ring

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [T2Space M] [I.Boundaryless] in
/-- Expression of `T₀` in terms of intrinsic directional derivatives `b_z^j(H)` along `M`. -/
theorem T₀_form_eq_intrinsic [T2Space M₀] {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) (v : TangentSpace I x) :
    F.T₀_form x v =
      (2 * mvfderiv I F.meanCurvature x (F.bz 0 x) +
          F.curvatureForm 1 2 (f x) ![F.b 0 (f x), F.b 1 (f x)]) * inner ℝ (F.bz 0 x) v +
        (2 * mvfderiv I F.meanCurvature x (F.bz 1 x) -
          F.curvatureForm 0 2 (f x) ![F.b 0 (f x), F.b 1 (f x)]) * inner ℝ (F.bz 1 x) v := by
  have hy := F.mapsTo hx
  have hH : MDiffAt F.meanCurvatureAmb (f x) :=
    (F.contMDiffOn_meanCurvatureAmb.contMDiffAt (F.isOpen_cod.mem_nhds hy)).mdifferentiableAt
      (by simp)
  have hf_md : MDifferentiableAt I I₀ f x := hf.mdifferentiableAt (by simp) x
  have hH_comp : F.meanCurvature = F.meanCurvatureAmb ∘ f :=
    funext fun z ↦ by rw [F.meanCurvature_def, Function.comp_apply, F.meanCurvatureAmb_def]
  have hc (j : Fin 2) : mvfderiv I₀ F.meanCurvatureAmb (f x) (F.b j.castSucc (f x)) =
      mvfderiv I F.meanCurvature x (F.bz j x) := by
    rw [hH_comp, ← F.tangent_adapted x hx j]
    exact (mvfderiv_comp_apply x hH hf_md (F.bz j x)).symm
  rw [T₀_form_def, ← hc 0, ← hc 1]
  rfl

/-- Cayley-Hamilton identity for the shape operator on `T_x M` (`laplace.tex`, lines 691–696):
`-S(S v) = (t₁₁ t₂₂ - t₁₂²) v - 2 H S v`. -/
theorem neg_shapeOp_comp_shapeOp {x : M} (hx : x ∈ U) (hf : IsIsometricImmersion I I₀ ∞ f)
    (v : TangentSpace I x) :
    -F.shapeOp ((hf.contMDiff.of_le (by simp)) x)
        (F.shapeOp ((hf.contMDiff.of_le (by simp)) x) v) =
      F.extrinsicGaussianCurvature x • v -
        (2 * F.meanCurvature x) • F.shapeOp ((hf.contMDiff.of_le (by simp)) x) v := by
  set hf2 : ContMDiffAt I I₀ 2 f x := (hf.contMDiff.of_le (by simp)) x
  have hv := F.bz_repr hx v
  rw [Fin.sum_univ_two] at hv
  have hs0 : F.shapeOp hf2 (F.bz 0 x) = F.t₁₁ (f x) • F.bz 0 x + F.t₁₂ (f x) • F.bz 1 x := by
    rw [shapeOp_apply, ← F.t₁₁_apply_f hx hf, ← F.t₁₂_apply_f hx hf]
  have hs1 : F.shapeOp hf2 (F.bz 1 x) = F.t₁₂ (f x) • F.bz 0 x + F.t₂₂ (f x) • F.bz 1 x := by
    rw [shapeOp_apply, F.secondFundForm_symm hf2 (F.bz 1 x) (F.bz 0 x),
      ← F.t₁₂_apply_f hx hf, ← F.t₂₂_apply_f hx hf]
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  simp only [map_add, map_smul, hs0, hs1, extrinsicGaussianCurvature_def, meanCurvature_def,
    smul_add, smul_smul]
  module

/-- Inner-product Cayley-Hamilton identity:
`⟪S u, S v⟫ = 2 H S(u, v) - (t₁₁ t₂₂ - t₁₂²) ⟪u, v⟫`. -/
theorem inner_shapeOp_self_eq {x : M} (hx : x ∈ U) (hf : IsIsometricImmersion I I₀ ∞ f)
    (u v : TangentSpace I x) :
    inner ℝ (F.shapeOp ((hf.contMDiff.of_le (by simp)) x) u)
        (F.shapeOp ((hf.contMDiff.of_le (by simp)) x) v) =
      2 * F.meanCurvature x * F.secondFundForm x u v -
        F.extrinsicGaussianCurvature x * inner ℝ u v := by
  set hf2 : ContMDiffAt I I₀ 2 f x := (hf.contMDiff.of_le (by simp)) x
  have hch := congrArg (fun w ↦ inner ℝ w v) (F.neg_shapeOp_comp_shapeOp hx hf u)
  rw [inner_neg_left, F.shapeOp_selfAdjoint hx hf2 (F.shapeOp hf2 u) v,
    inner_sub_left, real_inner_smul_left, real_inner_smul_left, F.inner_shapeOp hx hf2 u v] at hch
  linarith

/-- General curved-ambient relation between `thirdFundForm` (`-P`) and `⟪S u, S v⟫`:
`-P(u, v) = ⟪S u, S v⟫ - Ω₁₂(b¹, b²) ⟪u, v⟫`. -/
theorem thirdFundForm_eq_inner_shapeOp_sub_curvatureForm [T2Space M₀] {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) (u v : TangentSpace I x) :
    F.thirdFundForm x u v =
      inner ℝ (F.shapeOp ((hf.contMDiff.of_le (by simp)) x) u)
          (F.shapeOp ((hf.contMDiff.of_le (by simp)) x) v) -
        F.curvatureForm 0 1 (f x) ![F.b 0 (f x), F.b 1 (f x)] * inner ℝ u v := by
  rw [thirdFundForm_def, F.inner_shapeOp_self_eq hx hf u v,
    F.gaussianCurvature_eq_curvatureForm_add_extrinsic hx hf]
  ring

/-- When `Ω₁₂(b¹, b²) = 0` (in particular on a flat ambient `3`-manifold), `-P` equals the classical
third fundamental form `⟪S u, S v⟫` (`laplace.tex`, line 654). -/
theorem thirdFundForm_eq_inner_shapeOp_sq [T2Space M₀] {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f)
    (hcurv : F.curvatureForm 0 1 (f x) ![F.b 0 (f x), F.b 1 (f x)] = 0)
    (u v : TangentSpace I x) :
    F.thirdFundForm x u v =
      inner ℝ (F.shapeOp ((hf.contMDiff.of_le (by simp)) x) u)
        (F.shapeOp ((hf.contMDiff.of_le (by simp)) x) v) := by
  rw [F.thirdFundForm_eq_inner_shapeOp_sub_curvatureForm hx hf u v, hcurv, zero_mul, sub_zero]

/-- Negative semidefiniteness of `P = -thirdFundForm` when `Ω₁₂(b¹, b²) = 0`:
`P(u, u) = -‖S u‖² ≤ 0`. -/
theorem neg_thirdFundForm_self_nonpos [T2Space M₀] {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f)
    (hcurv : F.curvatureForm 0 1 (f x) ![F.b 0 (f x), F.b 1 (f x)] = 0)
    (u : TangentSpace I x) :
    -F.thirdFundForm x u u ≤ 0 := by
  rw [F.thirdFundForm_eq_inner_shapeOp_sq hx hf hcurv u u, real_inner_self_eq_norm_sq]
  linarith [sq_nonneg ‖F.shapeOp ((hf.contMDiff.of_le (by simp)) x) u‖]

/-- Strict negative definiteness of `P = -thirdFundForm` when `Ω₁₂(b¹, b²) = 0` and `S` is
nonsingular (`extrinsicGaussianCurvature ≠ 0`): `P(u, u) < 0` for `u ≠ 0`. -/
theorem neg_thirdFundForm_self_neg [T2Space M₀] {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f)
    (hcurv : F.curvatureForm 0 1 (f x) ![F.b 0 (f x), F.b 1 (f x)] = 0)
    (hdet : F.extrinsicGaussianCurvature x ≠ 0) {u : TangentSpace I x} (hu : u ≠ 0) :
    -F.thirdFundForm x u u < 0 := by
  set hf2 : ContMDiffAt I I₀ 2 f x := (hf.contMDiff.of_le (by simp)) x
  rw [F.thirdFundForm_eq_inner_shapeOp_sq hx hf hcurv u u, real_inner_self_eq_norm_sq]
  have hSu : F.shapeOp hf2 u ≠ 0 := by
    intro h0
    have hch := F.neg_shapeOp_comp_shapeOp hx hf u
    rw [h0, map_zero, neg_zero, smul_zero, sub_zero, eq_comm, smul_eq_zero] at hch
    exact hch.elim hdet hu
  linarith [norm_pos_iff.mpr hSu, sq_pos_of_pos (norm_pos_iff.mpr hSu)]

end SurfaceTensorProperties

end WithAmbientConnection

end AuxiliaryTensors

end AdaptedOrthonormalFrameOn

/-! ### 3. Counterexamples to Negative Definiteness of `P` (`laplace.tex`, line 654) -/

section ThirdFundFormCounterexamples

/-- Curved-ambient counterexample to `"P is negative definite"` (`laplace.tex`, line 654):
near any `p₀ ∈ S²`, the totally geodesic surface `S² ↪ S² × ℝ` has `t₁₁ = t₁₂ = t₂₂ = 0`,
`meanCurvature = 0`, and `gaussianCurvature = 1`, so `P = -thirdFundForm` is strictly positive
definite: `P(u, u) = ‖u‖² > 0` for every nonzero `u : TangentSpace (𝓡 2) p₀`. -/
theorem sphere_prod_real_neg_thirdFundForm_pos
    (p₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      (U₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ))
      (F : AdaptedOrthonormalFrameOn (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (p, (0 : ℝ))) U U₀),
      p₀ ∈ U ∧
      F.meanCurvature p₀ = 0 ∧
      gaussianCurvature (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) p₀ = 1 ∧
      (∀ u : TangentSpace (𝓡 2) p₀, -F.thirdFundForm p₀ u u = ‖u‖ ^ 2) ∧
      (∀ u : TangentSpace (𝓡 2) p₀, u ≠ 0 → 0 < -F.thirdFundForm p₀ u u) ∧
      (∃ u : TangentSpace (𝓡 2) p₀, u ≠ 0 ∧ 0 < -F.thirdFundForm p₀ u u) := by
  obtain ⟨U, U₀, F, hp₀U, ht11, -, ht22, -, hK, -⟩ :=
    sphere_prod_real_adaptedFrame_and_extrinsic_ne_gaussianCurvature p₀
  have hH : F.meanCurvature p₀ = 0 := by
    rw [F.meanCurvature_def, ht11, ht22]
    norm_num
  have hP (u : TangentSpace (𝓡 2) p₀) : -F.thirdFundForm p₀ u u = ‖u‖ ^ 2 := by
    rw [F.thirdFundForm_def, hH, hK, real_inner_self_eq_norm_sq]
    ring
  have hpos (u : TangentSpace (𝓡 2) p₀) (hu : u ≠ 0) : 0 < -F.thirdFundForm p₀ u u := by
    rw [hP u]
    exact sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hb0_ne : F.bz 0 p₀ ≠ 0 := by
    intro h0
    have h1 := F.bz_inner hp₀U 0 0
    rw [h0, inner_zero_left] at h1
    norm_num at h1
  exact ⟨U, U₀, F, hp₀U, hH, hK, hP, hpos, ⟨F.bz 0 p₀, hb0_ne, hpos _ hb0_ne⟩⟩

private def flatPlaneInclCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := euclideanSpaceIncl 2 3
      map_add' := fun x y ↦ by
        ext i
        simp only [euclideanSpaceIncl_apply, PiLp.add_apply]
        split_ifs <;> simp
      map_smul' := fun c x ↦ by
        ext i
        simp only [euclideanSpaceIncl_apply, PiLp.smul_apply, RingHom.id_apply]
        split_ifs <;> simp }

private lemma contMDiff_const_model {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (v : F) :
    CMDiff ∞ (T% (fun x : F ↦ (tangentSpaceCastModel 𝓘(ℝ, F) x).symm v)) := by
  have hpair : ContMDiff 𝓘(ℝ, F) (𝓘(ℝ, F).prod 𝓘(ℝ, F)) ∞ (fun x : F ↦ (x, v)) :=
    contMDiff_id.prodMk contDiff_const.contMDiff
  rw [chartedSpaceSelf_prod] at hpair
  exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp hpair).congr fun x ↦ by
    simp only [tangentBundleModelSpaceHomeomorph_coe_symm, TotalSpace.toProd]; rfl

private def stdPlaneAmbFrame (j : Fin 3) (y : EuclideanSpace ℝ (Fin 3)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y :=
  (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y).symm
    (EuclideanSpace.basisFun (Fin 3) ℝ j)

private def stdPlaneSurfFrame (i : Fin 2) (z : EuclideanSpace ℝ (Fin 2)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) z :=
  (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) z).symm
    (EuclideanSpace.basisFun (Fin 2) ℝ i)

private lemma orthonormal_stdPlaneAmb (y : EuclideanSpace ℝ (Fin 3)) :
    Orthonormal ℝ (fun j ↦ stdPlaneAmbFrame j y) := by
  refine orthonormal_iff_ite.mpr fun i j ↦ ?_
  rw [TauCeti.Manifold.inner_tangentSpace_vectorSpace]
  exact (orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal) i j

private lemma orthonormal_stdPlaneSurf (z : EuclideanSpace ℝ (Fin 2)) :
    Orthonormal ℝ (fun i ↦ stdPlaneSurfFrame i z) := by
  refine orthonormal_iff_ite.mpr fun i j ↦ ?_
  rw [TauCeti.Manifold.inner_tangentSpace_vectorSpace]
  exact (orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal) i j

private def stdPlaneAdaptedFrame :
    AdaptedOrthonormalFrameOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (euclideanSpaceIncl 2 3) Set.univ Set.univ where
  dim_eq := finrank_euclideanSpace_fin
  dim₀_eq := finrank_euclideanSpace_fin
  isOpen_dom := isOpen_univ
  isOpen_cod := isOpen_univ
  mapsTo := mapsTo_univ _ _
  b := stdPlaneAmbFrame
  isLocalFrameOn_b :=
    { linearIndependent := fun {y} _ ↦ (orthonormal_stdPlaneAmb y).linearIndependent
      generating := fun {y} _ ↦ by
        have hcard : Fintype.card (Fin 3) =
            Module.finrank ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y) := by
          rw [Fintype.card_fin]
          change 3 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))
          exact finrank_euclideanSpace_fin.symm
        have hspan := (basisOfOrthonormalOfCardEqFinrank (orthonormal_stdPlaneAmb y) hcard).span_eq
        rw [coe_basisOfOrthonormalOfCardEqFinrank] at hspan
        exact hspan.ge
      contMDiffOn := fun j ↦
        (contMDiff_const_model (EuclideanSpace.basisFun (Fin 3) ℝ j)).contMDiffOn }
  orthonormal_b := fun y _ ↦ orthonormal_stdPlaneAmb y
  bz := stdPlaneSurfFrame
  isLocalFrameOn_bz :=
    { linearIndependent := fun {z} _ ↦ (orthonormal_stdPlaneSurf z).linearIndependent
      generating := fun {z} _ ↦ by
        have hcard : Fintype.card (Fin 2) =
            Module.finrank ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) z) := by
          rw [Fintype.card_fin]
          change 2 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))
          exact finrank_euclideanSpace_fin.symm
        have hspan :=
          (basisOfOrthonormalOfCardEqFinrank (orthonormal_stdPlaneSurf z) hcard).span_eq
        rw [coe_basisOfOrthonormalOfCardEqFinrank] at hspan
        exact hspan.ge
      contMDiffOn := fun i ↦
        (contMDiff_const_model (EuclideanSpace.basisFun (Fin 2) ℝ i)).contMDiffOn }
  orthonormal_bz := fun z _ ↦ orthonormal_stdPlaneSurf z
  tangent_adapted := fun z _ i ↦ by
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (euclideanSpaceIncl 2 3 z)).symm
      (fderiv ℝ (fun y ↦ flatPlaneInclCLM y) z
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) z (stdPlaneSurfFrame i z))) =
      stdPlaneAmbFrame i.castSucc (euclideanSpaceIncl 2 3 z)
    rw [flatPlaneInclCLM.hasFDerivAt.fderiv, stdPlaneSurfFrame, stdPlaneAmbFrame,
      ContinuousLinearEquiv.apply_symm_apply]
    congr 1
    change euclideanSpaceIncl 2 3 (EuclideanSpace.basisFun (Fin 2) ℝ i) =
      EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc
    ext k
    fin_cases i <;> fin_cases k <;>
      simp [euclideanSpaceIncl_apply, EuclideanSpace.basisFun_apply]

/-- Flat-ambient counterexample to `"P is negative definite"` (`laplace.tex`, line 654):
even when the ambient `3`-manifold is flat (`ℝ³`, so `Ω₁₂(b¹, b²) = 0`), the flat plane
`ℝ² ↪ ℝ³` (`euclideanSpaceIncl 2 3`) admits an `AdaptedOrthonormalFrameOn` with
`t₁₁ = t₁₂ = t₂₂ = 0`, `meanCurvature = 0`, and `gaussianCurvature = 0`, so `P = -thirdFundForm`
vanishes identically (`P(u, u) = 0`) and is not strictly negative definite. -/
theorem flatPlane_neg_thirdFundForm_eq_zero :
    ∃ (F : AdaptedOrthonormalFrameOn
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (euclideanSpaceIncl 2 3) Set.univ Set.univ),
      (∀ y, F.curvatureForm 0 1 y ![F.b 0 y, F.b 1 y] = 0) ∧
      (∀ y, F.t₁₁ y = 0 ∧ F.t₁₂ y = 0 ∧ F.t₂₂ y = 0) ∧
      (∀ x, F.meanCurvature x = 0 ∧
        gaussianCurvature 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) x = 0) ∧
      (∀ x (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x), -F.thirdFundForm x u u = 0) ∧
      (∀ x, ∃ u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x,
        u ≠ 0 ∧ ¬ (-F.thirdFundForm x u u < 0)) := by
  let F := stdPlaneAdaptedFrame
  have hcurv (y : EuclideanSpace ℝ (Fin 3)) :
      F.curvatureForm 0 1 y ![F.b 0 y, F.b 1 y] = 0 := by
    rw [F.curvatureForm_eq_zero_of_flat
      (TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space y) 0 1]
    simp
  have hb2_cov (y : EuclideanSpace ℝ (Fin 3))
      (w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y) :
      leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
        (F.b 2) y w = 0 := by
    have hV : (fun q ↦ (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) q).symm
        (EuclideanSpace.basisFun (Fin 3) ℝ 2)) = F.b 2 := rfl
    have h := TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space
      (F := EuclideanSpace ℝ (Fin 3))
      (V := fun q ↦ (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) q).symm
        (EuclideanSpace.basisFun (Fin 3) ℝ 2))
      (x := y) (differentiableAt_const (EuclideanSpace.basisFun (Fin 3) ℝ 2))
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y w)
    have h' := congrArg (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y).symm h
    rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply] at h'
    change leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
        _ y w =
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y).symm
        ((fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 3) ↦
          EuclideanSpace.basisFun (Fin 3) ℝ 2) y) _) at h'
    rw [(hasFDerivAt_const _ y).fderiv, hV] at h'
    simpa using h'
  have ht (y : EuclideanSpace ℝ (Fin 3)) : F.t₁₁ y = 0 ∧ F.t₁₂ y = 0 ∧ F.t₂₂ y = 0 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [F.t₁₁_def, F.omega_apply (mem_univ y), Matrix.cons_val_zero, hb2_cov,
        inner_zero_right, neg_zero]
    · rw [F.t₁₂_def, F.omega_apply (mem_univ y), Matrix.cons_val_zero, hb2_cov,
        inner_zero_right, neg_zero]
    · rw [F.t₂₂_def, F.omega_apply (mem_univ y), Matrix.cons_val_zero, hb2_cov,
        inner_zero_right, neg_zero]
  have hHK (x : EuclideanSpace ℝ (Fin 2)) :
      F.meanCurvature x = 0 ∧
        gaussianCurvature 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) x = 0 := by
    refine ⟨?_, ?_⟩
    · rw [F.meanCurvature_def, (ht (euclideanSpaceIncl 2 3 x)).1,
        (ht (euclideanSpaceIncl 2 3 x)).2.2]
      norm_num
    · rw [gaussianCurvature_def,
        TauCeti.Manifold.scalarCurvature_leviCivitaConnection_model_space x, mul_zero]
  have hP (x : EuclideanSpace ℝ (Fin 2))
      (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) : -F.thirdFundForm x u u = 0 := by
    rw [F.thirdFundForm_def, (hHK x).1, (hHK x).2]
    ring
  refine ⟨F, hcurv, ht, hHK, hP, fun x ↦ ⟨F.bz 0 x, ?_, ?_⟩⟩
  · intro h0
    have h1 := F.bz_inner (mem_univ x) 0 0
    rw [h0, inner_zero_left] at h1
    norm_num at h1
  · rw [hP x (F.bz 0 x)]
    exact lt_irrefl 0

end ThirdFundFormCounterexamples

end Papers.arxiv_2405_11562
