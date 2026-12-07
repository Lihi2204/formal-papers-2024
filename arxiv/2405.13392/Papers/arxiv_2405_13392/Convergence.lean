module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sixin Zhang, "Local convergence of
   simultaneous min-max algorithms to differential equilibrium on Riemannian manifold",
   arXiv:2405.13392 (v3), https://arxiv.org/abs/2405.13392v3. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.RayleighBound
public import Papers.arxiv_2405_13392.Algorithms
public import Papers.arxiv_2405_13392.Examples
public import Papers.arxiv_2405_13392.SpectralSGA

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.VariableBase
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

/-!
# Local Convergence Theorems for `τ`-GDA and Asymptotic `τ`-SGA on Riemannian Manifolds

Formalizes the main convergence theorems of Sections 3.2–3.3 and Appendices H, J, and K of
`arXiv:2405.13392v3`:

* Intrinsic Rayleigh-quotient spectral extrema (`intrinsicLambdaMin`, `intrinsicLambdaMax`),
  intrinsic `gammaDot` (`intrinsicGammaDot`), intrinsic Schur operator (`intrinsicSchurOp`), and
  intrinsic Lipschitz and strong-monotonicity constants (`intrinsicLg`, `intrinsicMug`,
  `intrinsicMubarG`, `intrinsicLs`, `intrinsicMus`), together with their orthonormal-basis bridges
  to `orthAMatrix`, `orthBMatrix`, `orthCMatrix`.
* **`thm_gdaloccvg`** (`Theorem thm:gdaloccvg`, lines 615–624): local linear convergence of `τ`-GDA
  to a DSE for `τ > ‖Hess_x f‖ / λ_min(-Hess_y f)` and `γ ∈ (0, γ̇(M_g))`, and the explicit
  rate `1 - μ_g / (16 τ L_g)` for `τ ≥ 2 L_g / λ_min(-Hess_y f)`, `γ = 1 / (4 τ L_g)`.
* **`thm_gdaloccvgDNE`** (`Theorem thm:gdaloccvgDNE`, lines 648–658): local linear convergence of
  `τ`-GDA to a DNE for any `τ > 0` and `γ ∈ (0, γ̇(M_g))`, and the explicit `τ = 1` rate
  `1 - μ̄_g² / (4 L_g²)`.
* **`thm_gdaloccvgSGA`** (`Theorem thm:gdaloccvgSGA`, lines 774–785): local linear convergence of
  Asymptotic `τ`-SGA to a DSE for `τ > min(‖C‖, ‖C + θ B Bᵀ‖) / λ_min(A)`,
  `0 ≤ θ ≤ 1 / λ_max(A)`, `μ = θ * 2 / (τ (τ + 1))`, `γ ∈ (0, γ̇(M_s))`, and the explicit rate
  `1 - μ_s / (16 τ L_s)`.
* Concrete non-vacuity instantiations of `thm_gdaloccvg`, `thm_gdaloccvgDNE`, and
  `thm_gdaloccvgSGA` on the paper's `ℝ^{d₁} × S^{d₂}` equilibrium families from `Examples.lean`.

## Formalization Notes

None.
-/

noncomputable section

open Bundle FiberBundle Filter LinearMap Manifold Matrix Metric Module
open Optimization.RiemannianNewton Riemannian.Tensor Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Matrix Matrix.Norms.L2Operator
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2405_13392

/-! ### 1. Intrinsic Rayleigh Extrema, Operator Norms, and Orthonormal Bridges -/

section IntrinsicRayleigh

public section

/-- Intrinsic minimum Rayleigh quotient `λ_min(T) = inf_{‖v‖ = 1} ⟪v, T v⟫_ℝ` of a continuous
linear endomorphism `T` on a real inner product space. -/
@[expose] def intrinsicLambdaMin {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (T : V →L[ℝ] V) : ℝ :=
  sInf ((fun v : V ↦ ⟪v, T v⟫_ℝ) '' Metric.sphere (0 : V) 1)

theorem intrinsicLambdaMin_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (T : V →L[ℝ] V) :
    intrinsicLambdaMin T = sInf ((fun v : V ↦ ⟪v, T v⟫_ℝ) '' Metric.sphere (0 : V) 1) := rfl

/-- Intrinsic maximum Rayleigh quotient `λ_max(T) = sup_{‖v‖ = 1} ⟪v, T v⟫_ℝ` of a continuous
linear endomorphism `T` on a real inner product space. -/
@[expose] def intrinsicLambdaMax {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (T : V →L[ℝ] V) : ℝ :=
  sSup ((fun v : V ↦ ⟪v, T v⟫_ℝ) '' Metric.sphere (0 : V) 1)

theorem intrinsicLambdaMax_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (T : V →L[ℝ] V) :
    intrinsicLambdaMax T = sSup ((fun v : V ↦ ⟪v, T v⟫_ℝ) '' Metric.sphere (0 : V) 1) := rfl

/-- Intrinsic step-size threshold `γ̇(T) = -2 * max_k Re(λ_k(T)) / |λ_k(T)|²` for a continuous
linear endomorphism on a finite-dimensional real normed space (`line 610`). -/
def intrinsicGammaDot {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (T : V →L[ℝ] V) : ℝ :=
  gammaDot (LinearMap.toMatrix (Module.finBasis ℝ V) (Module.finBasis ℝ V) T.toLinearMap)

end

private lemma repr_symm_toEuclideanLin_eq {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] {d₁ d₂ : ℕ}
    (b₁ : OrthonormalBasis (Fin d₁) ℝ V) (b₂ : OrthonormalBasis (Fin d₂) ℝ W)
    (L : V →L[ℝ] W) (x : EuclideanSpace ℝ (Fin d₁)) :
    b₂.repr (L (b₁.repr.symm x)) =
      (LinearMap.toMatrix b₁.toBasis b₂.toBasis L.toLinearMap).toEuclideanLin x := by
  ext i
  rw [b₂.repr_apply_apply, show b₁.repr.symm x = ∑ j : Fin d₁, x j • b₁ j from
    (b₁.sum_repr_symm x).symm, map_sum, inner_sum]
  simp only [map_smul, real_inner_smul_right, toEuclideanLin, toLpLin_apply, PiLp.toLp_apply,
    mulVec, dotProduct, toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, b₂.repr_apply_apply]
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- For orthonormal bases `b₁` of `V` and `b₂` of `W`, the continuous linear operator norm `‖L‖`
equals the `ℓ²` matrix operator norm `‖toMatrix b₁ b₂ L‖`. -/
public theorem opNorm_eq_l2_opNorm_toMatrix {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] {d₁ d₂ : ℕ}
    (b₁ : OrthonormalBasis (Fin d₁) ℝ V) (b₂ : OrthonormalBasis (Fin d₂) ℝ W)
    (L : V →L[ℝ] W) :
    ‖L‖ = ‖LinearMap.toMatrix b₁.toBasis b₂.toBasis L.toLinearMap‖ := by
  set M := LinearMap.toMatrix b₁.toBasis b₂.toBasis L.toLinearMap
  let T : EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₂) :=
    (toEuclideanLin (𝕜 := ℝ) (m := Fin d₂) (n := Fin d₁)).trans
      LinearMap.toContinuousLinearMap M
  have hMT : ‖M‖ = ‖T‖ := Matrix.l2_opNorm_def M
  have hT_apply (x : EuclideanSpace ℝ (Fin d₁)) : T x = M.toEuclideanLin x := rfl
  have hle : ‖L‖ ≤ ‖T‖ := ContinuousLinearMap.opNorm_le_bound L (norm_nonneg T) fun v ↦ by
    have hnorm : ‖L v‖ = ‖T (b₁.repr v)‖ := by
      have hv : L v = L (b₁.repr.symm (b₁.repr v)) := by rw [b₁.repr.symm_apply_apply]
      rw [hv, ← b₂.repr.norm_map, repr_symm_toEuclideanLin_eq, hT_apply]
    rw [hnorm, ← b₁.repr.norm_map v]
    exact T.le_opNorm (b₁.repr v)
  have hge : ‖T‖ ≤ ‖L‖ := T.opNorm_le_bound (norm_nonneg L) fun x ↦ by
    rw [hT_apply, ← repr_symm_toEuclideanLin_eq b₁ b₂ L x, b₂.repr.norm_map,
      ← b₁.repr.symm.norm_map x]
    exact L.le_opNorm (b₁.repr.symm x)
  rw [hMT]
  exact le_antisymm hle hge

private lemma inner_eq_inner_toEuclideanLin_orth {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ V) (T : V →L[ℝ] V) (v : V) :
    ⟪v, T v⟫_ℝ =
      ⟪b.repr v,
        (LinearMap.toMatrix b.toBasis b.toBasis T.toLinearMap).toEuclideanLin (b.repr v)⟫_ℝ := by
  have hv : v = b.repr.symm (b.repr v) := (b.repr.symm_apply_apply v).symm
  conv_lhs => rw [hv]
  rw [← b.repr.inner_map_map (b.repr.symm (b.repr v)) (T _),
    b.repr.apply_symm_apply, repr_symm_toEuclideanLin_eq b b T (b.repr v)]

/-- For a symmetric endomorphism `T` on a nontrivial finite-dimensional inner product space `V`
and any orthonormal basis `b`, `intrinsicLambdaMin T` equals the smallest eigenvalue
`λ_min(toMatrix b b T)`. -/
public theorem intrinsicLambdaMin_eq_eigenvalues₀_last {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V] {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ V) {T : V →L[ℝ] V}
    (hT : T.toLinearMap.IsSymmetric) :
    let _ : Nonempty (Fin d) :=
      Fintype.card_pos_iff.mp (by rw [← Module.finrank_eq_card_basis b.toBasis]; exact finrank_pos)
    let hM : (LinearMap.toMatrix b.toBasis b.toBasis T.toLinearMap).IsHermitian :=
      (isHermitian_toMatrix_iff b).mpr hT
    intrinsicLambdaMin T =
      hM.eigenvalues₀ ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  have hd : 0 < d := by
    rw [← Fintype.card_fin d, ← Module.finrank_eq_card_basis b.toBasis]; exact finrank_pos
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let M := LinearMap.toMatrix b.toBasis b.toBasis T.toLinearMap
  have hM : M.IsHermitian := (isHermitian_toMatrix_iff b).mpr hT
  let idx : Fin (Fintype.card (Fin d)) :=
    ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let lam := hM.eigenvalues₀ idx
  have hTs := isSymmetric_toEuclideanLin_iff.mpr hM
  let e₀ := hTs.eigenvectorBasis finrank_euclideanSpace idx
  let v₀ : V := b.repr.symm e₀
  have hv₀_sphere : v₀ ∈ Metric.sphere (0 : V) 1 := by
    rw [mem_sphere_zero_iff_norm]
    exact (b.repr.symm.norm_map e₀).trans
      ((hTs.eigenvectorBasis finrank_euclideanSpace).orthonormal.1 idx)
  have hv₀_val : ⟪v₀, T v₀⟫_ℝ = lam := by
    rw [inner_eq_inner_toEuclideanLin_orth b T v₀]
    simp only [v₀, b.repr.apply_symm_apply]
    have heig : M.toEuclideanLin e₀ = lam • e₀ := by
      simpa only [lam, IsHermitian.eigenvalues₀, RCLike.ofReal_real_eq_id, id_eq] using
        hTs.apply_eigenvectorBasis finrank_euclideanSpace idx
    rw [heig, real_inner_smul_right, real_inner_self_eq_norm_sq,
      (hTs.eigenvectorBasis finrank_euclideanSpace).orthonormal.1 idx, one_pow, mul_one]
  have hbound (v : V) (hv : v ∈ Metric.sphere (0 : V) 1) : lam ≤ ⟪v, T v⟫_ℝ := by
    rw [inner_eq_inner_toEuclideanLin_orth b T v]
    have h1 := hM.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin (b.repr v)
    rw [b.repr.norm_map, mem_sphere_zero_iff_norm.mp hv, one_pow, mul_one] at h1
    simpa only [lam, idx, M, Fintype.card_fin] using h1
  rw [intrinsicLambdaMin_def]
  exact le_antisymm
    (csInf_le ⟨lam, fun _ ⟨v, hv, hy⟩ ↦ hy ▸ hbound v hv⟩ ⟨v₀, hv₀_sphere, hv₀_val⟩)
    (le_csInf ⟨⟪v₀, T v₀⟫_ℝ, v₀, hv₀_sphere, rfl⟩ fun _ ⟨v, hv, hy⟩ ↦ hy ▸ hbound v hv)

/-- For a symmetric endomorphism `T` on a nontrivial finite-dimensional inner product space `V`
and any orthonormal basis `b`, `intrinsicLambdaMax T` equals the largest eigenvalue
`λ_max(toMatrix b b T)`. -/
public theorem intrinsicLambdaMax_eq_eigenvalues₀_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V] {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ V) {T : V →L[ℝ] V}
    (hT : T.toLinearMap.IsSymmetric) :
    let _ : Nonempty (Fin d) :=
      Fintype.card_pos_iff.mp (by rw [← Module.finrank_eq_card_basis b.toBasis]; exact finrank_pos)
    let hM : (LinearMap.toMatrix b.toBasis b.toBasis T.toLinearMap).IsHermitian :=
      (isHermitian_toMatrix_iff b).mpr hT
    intrinsicLambdaMax T = hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  have hd : 0 < d := by
    rw [← Fintype.card_fin d, ← Module.finrank_eq_card_basis b.toBasis]; exact finrank_pos
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let M := LinearMap.toMatrix b.toBasis b.toBasis T.toLinearMap
  have hM : M.IsHermitian := (isHermitian_toMatrix_iff b).mpr hT
  let idx : Fin (Fintype.card (Fin d)) := ⟨0, Fintype.card_pos⟩
  let lam := hM.eigenvalues₀ idx
  have hTs := isSymmetric_toEuclideanLin_iff.mpr hM
  let e₀ := hTs.eigenvectorBasis finrank_euclideanSpace idx
  let v₀ : V := b.repr.symm e₀
  have hv₀_sphere : v₀ ∈ Metric.sphere (0 : V) 1 := by
    rw [mem_sphere_zero_iff_norm]
    exact (b.repr.symm.norm_map e₀).trans
      ((hTs.eigenvectorBasis finrank_euclideanSpace).orthonormal.1 idx)
  have hv₀_val : ⟪v₀, T v₀⟫_ℝ = lam := by
    rw [inner_eq_inner_toEuclideanLin_orth b T v₀]
    simp only [v₀, b.repr.apply_symm_apply]
    have heig : M.toEuclideanLin e₀ = lam • e₀ := by
      simpa only [lam, IsHermitian.eigenvalues₀, RCLike.ofReal_real_eq_id, id_eq] using
        hTs.apply_eigenvectorBasis finrank_euclideanSpace idx
    rw [heig, real_inner_smul_right, real_inner_self_eq_norm_sq,
      (hTs.eigenvectorBasis finrank_euclideanSpace).orthonormal.1 idx, one_pow, mul_one]
  have hbound (v : V) (hv : v ∈ Metric.sphere (0 : V) 1) : ⟪v, T v⟫_ℝ ≤ lam := by
    rw [inner_eq_inner_toEuclideanLin_orth b T v]
    have h1 := hM.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq (b.repr v)
    rw [b.repr.norm_map, mem_sphere_zero_iff_norm.mp hv, one_pow, mul_one] at h1
    simpa only [lam, idx, M, Fintype.card_fin] using h1
  rw [intrinsicLambdaMax_def]
  exact le_antisymm
    (csSup_le ⟨⟪v₀, T v₀⟫_ℝ, v₀, hv₀_sphere, rfl⟩ fun _ ⟨v, hv, hy⟩ ↦ hy ▸ hbound v hv)
    (le_csSup ⟨lam, fun _ ⟨v, hv, hy⟩ ↦ hy ▸ hbound v hv⟩ ⟨v₀, hv₀_sphere, hv₀_val⟩)

/-- `intrinsicGammaDot T` agrees with `gammaDot` of `toMatrix B B T` for any basis `B` of `V`. -/
public theorem intrinsicGammaDot_eq_gammaDot_toMatrix {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Basis κ ℝ V) (T : V →L[ℝ] V) :
    intrinsicGammaDot T = gammaDot (LinearMap.toMatrix B B T.toLinearMap) := by
  have hconj : LinearMap.toMatrix B B T.toLinearMap =
      B.toMatrix (Module.finBasis ℝ V) *
        LinearMap.toMatrix (Module.finBasis ℝ V) (Module.finBasis ℝ V) T.toLinearMap *
        (Module.finBasis ℝ V).toMatrix B :=
    (basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix B (Module.finBasis ℝ V)
      B (Module.finBasis ℝ V) T.toLinearMap).symm
  rw [intrinsicGammaDot, gammaDot_def, gammaDot_def,
    spectrum_eq_of_conj_inv _ _ (B.toMatrix (Module.finBasis ℝ V))
      ((Module.finBasis ℝ V).toMatrix B)
      (B.toMatrix_mul_toMatrix_flip (Module.finBasis ℝ V))
      ((Module.finBasis ℝ V).toMatrix_mul_toMatrix_flip B) hconj]

end IntrinsicRayleigh

/-! ### 2. Intrinsic Constants for `τ`-GDA and Asymptotic `τ`-SGA -/

section IntrinsicParams

@[expose] public section

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁)
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 2 M₁]
  [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
  [IsContMDiffRiemannianBundle I₁ 1 E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂)
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 2 M₂]
  [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
  [IsContMDiffRiemannianBundle I₂ 1 E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]

/-- Intrinsic Schur complement operator `Hess_x f - grad²_{yx} f ∘ (Hess_y f)⁻¹ ∘ grad²_{xy} f`. -/
def intrinsicSchurOp (f : M₁ × M₂ → ℝ) (xStar : M₁) (yStar : M₂) :
    TangentSpace I₁ xStar →L[ℝ] TangentSpace I₁ xStar :=
  hessX I₁ f xStar yStar -
    gradYX I₁ I₂ f xStar yStar ∘L (hessY I₂ f xStar yStar).inverse ∘L
      gradXY I₁ I₂ f xStar yStar

theorem intrinsicSchurOp_def (f : M₁ × M₂ → ℝ) (xStar : M₁) (yStar : M₂) :
    intrinsicSchurOp I₁ I₂ f xStar yStar =
      hessX I₁ f xStar yStar -
        gradYX I₁ I₂ f xStar yStar ∘L (hessY I₂ f xStar yStar).inverse ∘L
          gradXY I₁ I₂ f xStar yStar := rfl

/-- Intrinsic operator-norm Lipschitz constant `L_g = max (‖A‖, max (‖B‖, ‖C‖))` (`line 613`). -/
def intrinsicLg (f : M₁ × M₂ → ℝ) (xStar : M₁) (yStar : M₂) : ℝ :=
  max ‖-hessY I₂ f xStar yStar‖ (max ‖gradYX I₁ I₂ f xStar yStar‖ ‖hessX I₁ f xStar yStar‖)

theorem intrinsicLg_def (f : M₁ × M₂ → ℝ) (xStar : M₁) (yStar : M₂) :
    intrinsicLg I₁ I₂ f xStar yStar =
      max ‖-hessY I₂ f xStar yStar‖
        (max ‖gradYX I₁ I₂ f xStar yStar‖ ‖hessX I₁ f xStar yStar‖) := rfl

/-- Intrinsic DSE constant `μ_g = min (L_g, λ_min(C + B A⁻¹ Bᵀ))` (`line 614`). -/
def intrinsicMug (f : M₁ × M₂ → ℝ) (xStar : M₁) (yStar : M₂) : ℝ :=
  min (intrinsicLg I₁ I₂ f xStar yStar)
    (intrinsicLambdaMin (intrinsicSchurOp I₁ I₂ f xStar yStar))

theorem intrinsicMug_def (f : M₁ × M₂ → ℝ) (xStar : M₁) (yStar : M₂) :
    intrinsicMug I₁ I₂ f xStar yStar =
      min (intrinsicLg I₁ I₂ f xStar yStar)
        (intrinsicLambdaMin (intrinsicSchurOp I₁ I₂ f xStar yStar)) := rfl

/-- Intrinsic DNE strong-monotonicity constant `μ̄_g = min (λ_min(A), λ_min(C))` (`line 651`). -/
def intrinsicMubarG (f : M₁ × M₂ → ℝ) (xStar : M₁) (yStar : M₂) : ℝ :=
  min (intrinsicLambdaMin (-hessY I₂ f xStar yStar))
    (intrinsicLambdaMin (hessX I₁ f xStar yStar))

theorem intrinsicMubarG_def (f : M₁ × M₂ → ℝ) (xStar : M₁) (yStar : M₂) :
    intrinsicMubarG I₁ I₂ f xStar yStar =
      min (intrinsicLambdaMin (-hessY I₂ f xStar yStar))
        (intrinsicLambdaMin (hessX I₁ f xStar yStar)) := rfl

/-- Intrinsic `τ`-SGA Lipschitz constant `L_s = max (‖A‖, max (‖B‖, ‖C + θ B Bᵀ‖))`
(`line 772`). -/
def intrinsicLs (θ : ℝ) (f : M₁ × M₂ → ℝ) (xStar : M₁) (yStar : M₂) : ℝ :=
  max ‖-hessY I₂ f xStar yStar‖
    (max ‖gradYX I₁ I₂ f xStar yStar‖
      ‖hessX I₁ f xStar yStar +
        θ • (gradYX I₁ I₂ f xStar yStar ∘L gradXY I₁ I₂ f xStar yStar)‖)

theorem intrinsicLs_def (θ : ℝ) (f : M₁ × M₂ → ℝ) (xStar : M₁) (yStar : M₂) :
    intrinsicLs I₁ I₂ θ f xStar yStar =
      max ‖-hessY I₂ f xStar yStar‖
        (max ‖gradYX I₁ I₂ f xStar yStar‖
          ‖hessX I₁ f xStar yStar +
            θ • (gradYX I₁ I₂ f xStar yStar ∘L gradXY I₁ I₂ f xStar yStar)‖) := rfl

/-- Intrinsic `τ`-SGA DSE constant `μ_s = min (L_s, λ_min(C + B A⁻¹ Bᵀ))` (`line 773`). -/
def intrinsicMus (θ : ℝ) (f : M₁ × M₂ → ℝ) (xStar : M₁) (yStar : M₂) : ℝ :=
  min (intrinsicLs I₁ I₂ θ f xStar yStar)
    (intrinsicLambdaMin (intrinsicSchurOp I₁ I₂ f xStar yStar))

theorem intrinsicMus_def (θ : ℝ) (f : M₁ × M₂ → ℝ) (xStar : M₁) (yStar : M₂) :
    intrinsicMus I₁ I₂ θ f xStar yStar =
      min (intrinsicLs I₁ I₂ θ f xStar yStar)
        (intrinsicLambdaMin (intrinsicSchurOp I₁ I₂ f xStar yStar)) := rfl

end

end IntrinsicParams

/-! ### 3. Orthonormal Matrix Bridges for Intrinsic Spectral Parameters -/

section OrthBridges

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁) [I₁.Boundaryless]
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 2 M₁]
  [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
  [IsContMDiffRiemannianBundle I₁ 1 E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂) [I₂.Boundaryless]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 2 M₂]
  [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
  [IsContMDiffRiemannianBundle I₂ 1 E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]

private lemma nontrivial_tangentSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] (x : M) : Nontrivial (TangentSpace I x) :=
  (tangentSpaceCastModel I x).symm.injective.nontrivial

private lemma nonempty_fin_tangentSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (x : M) :
    Nonempty (Fin (Module.finrank ℝ (TangentSpace I x))) := by
  let _ : Nontrivial (TangentSpace I x) := nontrivial_tangentSpace I x
  exact Fintype.card_pos_iff.mp (by rw [Fintype.card_fin]; exact finrank_pos)

omit [FiniteDimensional ℝ E₁] [I₁.Boundaryless] [IsManifold I₁ 2 M₁]
  [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
  [IsContMDiffRiemannianBundle I₁ 1 E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
  [I₂.Boundaryless] in
private lemma isSymmetric_neg_hessY' {f : M₁ × M₂ → ℝ} {xStar : M₁} {yStar : M₂}
    (hf : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) 2 f (xStar, yStar)) :
    (-hessY I₂ f xStar yStar).toLinearMap.IsSymmetric := fun u v ↦ by
  simp only [ContinuousLinearMap.coe_coe, neg_apply, inner_neg_left, inner_neg_right, neg_inj]
  exact isSymmetric_hessY I₂ (hf.comp yStar (contMDiffAt_const.prodMk contMDiffAt_id)) u v

private lemma isSymmetric_intrinsicSchurOp {f : M₁ × M₂ → ℝ} {xStar : M₁} {yStar : M₂}
    (hf : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) 2 f (xStar, yStar))
    (hnegY : IsOperatorPosDef (-hessY I₂ f xStar yStar)) :
    (intrinsicSchurOp I₁ I₂ f xStar yStar).toLinearMap.IsSymmetric := fun u v ↦ by
  have hX := isSymmetric_hessX I₁ (hf.comp xStar (contMDiffAt_id.prodMk contMDiffAt_const)) u v
  have hA := isSymmetric_neg_hessY' I₁ I₂ hf
  have hinv_neg : (hessY I₂ f xStar yStar).inverse = -(-hessY I₂ f xStar yStar).inverse := by
    simpa using inverse_neg_of_isInvertible hnegY.isInvertible
  have hinv_symm (w₁ w₂ : TangentSpace I₂ yStar) :
      ⟪(-hessY I₂ f xStar yStar).inverse w₁, w₂⟫_ℝ =
        ⟪w₁, (-hessY I₂ f xStar yStar).inverse w₂⟫_ℝ := by
    nth_rw 1 [← hnegY.isInvertible.self_apply_inverse w₂]
    exact (hA _ _).symm.trans (congrArg (⟪·, _⟫_ℝ) (hnegY.isInvertible.self_apply_inverse w₁))
  simp only [intrinsicSchurOp, ContinuousLinearMap.coe_coe, sub_apply,
    ContinuousLinearMap.comp_apply, inner_sub_left, inner_sub_right] at hX ⊢
  congr 1; simp only [hinv_neg, neg_apply, map_neg, inner_neg_left, inner_neg_right, neg_inj]
  rw [real_inner_comm, ← inner_gradXY_eq_inner_gradYX I₁ I₂ hf, ← hinv_symm, real_inner_comm,
    inner_gradXY_eq_inner_gradYX I₁ I₂ hf]

private lemma toMatrix_intrinsicSchurOp_orth {f : M₁ × M₂ → ℝ} {xStar : M₁} {yStar : M₂}
    (hf : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) 2 f (xStar, yStar))
    (hnegY : IsOperatorPosDef (-hessY I₂ f xStar yStar)) :
    LinearMap.toMatrix (orthTangentBasis I₁ xStar) (orthTangentBasis I₁ xStar)
        (intrinsicSchurOp I₁ I₂ f xStar yStar).toLinearMap =
      orthCMatrix I₁ f xStar yStar +
        orthBMatrix I₁ I₂ f xStar yStar * (orthAMatrix I₂ f xStar yStar)⁻¹ *
          (orthBMatrix I₁ I₂ f xStar yStar)ᵀ := by
  set b₁ := orthTangentBasis I₁ xStar; set b₂ := orthTangentBasis I₂ yStar
  have hinv_neg : (hessY I₂ f xStar yStar).inverse = -(-hessY I₂ f xStar yStar).inverse := by
    simpa using inverse_neg_of_isInvertible hnegY.isInvertible
  have hAinv : (orthAMatrix I₂ f xStar yStar)⁻¹ =
      toMatrix b₂ b₂ (-hessY I₂ f xStar yStar).inverse.toLinearMap := Matrix.inv_eq_right_inv (by
    rw [orthAMatrix_def, ← toMatrix_comp b₂ b₂ b₂, show (-hessY I₂ f xStar yStar).toLinearMap.comp
      (-hessY I₂ f xStar yStar).inverse.toLinearMap = LinearMap.id from LinearMap.ext fun v ↦
        hnegY.isInvertible.self_apply_inverse v, toMatrix_id])
  rw [hAinv, ← toMatrix_gradXY_orthTangentBasis I₁ I₂ hf, orthBMatrix_def, orthCMatrix_def,
    Matrix.mul_assoc, ← toMatrix_comp b₁ b₂ b₂, ← toMatrix_comp b₁ b₂ b₁]
  ext i j; simp [intrinsicSchurOp, hinv_neg, toMatrix_apply]; ring

omit [IsContMDiffRiemannianBundle I₂ 1 E₂ (fun y : M₂ ↦ TangentSpace I₂ y)] in
private lemma toMatrix_hessX_add_smul_orth (θ : ℝ) {f : M₁ × M₂ → ℝ} {xStar : M₁} {yStar : M₂}
    (hf : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) 2 f (xStar, yStar)) :
    LinearMap.toMatrix (orthTangentBasis I₁ xStar) (orthTangentBasis I₁ xStar)
        (hessX I₁ f xStar yStar +
          θ • (gradYX I₁ I₂ f xStar yStar ∘L gradXY I₁ I₂ f xStar yStar)).toLinearMap =
      orthCMatrix I₁ f xStar yStar +
        θ • (orthBMatrix I₁ I₂ f xStar yStar * (orthBMatrix I₁ I₂ f xStar yStar)ᵀ) := by
  let b₁ := orthTangentBasis I₁ xStar; let b₂ := orthTangentBasis I₂ yStar
  rw [orthCMatrix_def, ← toMatrix_gradXY_orthTangentBasis I₁ I₂ hf, orthBMatrix_def,
    ← toMatrix_comp b₁ b₂ b₁]
  ext i j; dsimp only [b₁, b₂]; simp [toMatrix_apply]

private lemma norm_ops_eq_orth {f : M₁ × M₂ → ℝ} (xStar : M₁) (yStar : M₂) (θ : ℝ)
    (hf : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) 2 f (xStar, yStar)) :
    ‖-hessY I₂ f xStar yStar‖ = ‖orthAMatrix I₂ f xStar yStar‖ ∧
      ‖gradYX I₁ I₂ f xStar yStar‖ = ‖orthBMatrix I₁ I₂ f xStar yStar‖ ∧
      ‖hessX I₁ f xStar yStar‖ = ‖orthCMatrix I₁ f xStar yStar‖ ∧
      ‖hessX I₁ f xStar yStar +
        θ • (gradYX I₁ I₂ f xStar yStar ∘L gradXY I₁ I₂ f xStar yStar)‖ =
        ‖orthCMatrix I₁ f xStar yStar +
          θ • (orthBMatrix I₁ I₂ f xStar yStar * (orthBMatrix I₁ I₂ f xStar yStar)ᵀ)‖ := by
  let b₁ := (orthTangentBasis I₁ xStar).toOrthonormalBasis (orthTangentBasis_orthonormal I₁ xStar)
  let b₂ := (orthTangentBasis I₂ yStar).toOrthonormalBasis (orthTangentBasis_orthonormal I₂ yStar)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := opNorm_eq_l2_opNorm_toMatrix b₂ b₂ (-hessY I₂ f xStar yStar)
    rwa [Basis.toBasis_toOrthonormalBasis (orthTangentBasis I₂ yStar) _, ← orthAMatrix_def] at h
  · have h := opNorm_eq_l2_opNorm_toMatrix b₂ b₁ (gradYX I₁ I₂ f xStar yStar)
    rwa [Basis.toBasis_toOrthonormalBasis (orthTangentBasis I₂ yStar) _,
      Basis.toBasis_toOrthonormalBasis (orthTangentBasis I₁ xStar) _, ← orthBMatrix_def] at h
  · have h := opNorm_eq_l2_opNorm_toMatrix b₁ b₁ (hessX I₁ f xStar yStar)
    rwa [Basis.toBasis_toOrthonormalBasis (orthTangentBasis I₁ xStar) _, ← orthCMatrix_def] at h
  · have h := opNorm_eq_l2_opNorm_toMatrix b₁ b₁
      (hessX I₁ f xStar yStar + θ • (gradYX I₁ I₂ f xStar yStar ∘L gradXY I₁ I₂ f xStar yStar))
    rwa [Basis.toBasis_toOrthonormalBasis (orthTangentBasis I₁ xStar) _,
      toMatrix_hessX_add_smul_orth I₁ I₂ θ hf] at h

private lemma opSpectralRadius_id_add_smul_mgOp_eq (τ γ : ℝ) {f : M₁ × M₂ → ℝ}
    {xStar : M₁} {yStar : M₂} (hf : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) 2 f (xStar, yStar)) :
    opSpectralRadius (ContinuousLinearMap.id ℝ _ + γ • mgOp I₁ I₂ τ f xStar yStar) =
      matSpectralRadius (1 + γ • gdaMatrix τ (orthAMatrix I₂ f xStar yStar)
        (orthBMatrix I₁ I₂ f xStar yStar) (orthCMatrix I₁ f xStar yStar)) := by
  have hmat : LinearMap.toMatrix (orthProdBasis I₁ I₂ xStar yStar)
      (orthProdBasis I₁ I₂ xStar yStar)
      (ContinuousLinearMap.id ℝ _ + γ • mgOp I₁ I₂ τ f xStar yStar).toLinearMap =
      1 + γ • gdaMatrix τ (orthAMatrix I₂ f xStar yStar)
        (orthBMatrix I₁ I₂ f xStar yStar) (orthCMatrix I₁ f xStar yStar) := by
    rw [← toMatrix_mgOp_orthProdBasis I₁ I₂ τ hf]
    ext (i | i) (j | j) <;> simp [toMatrix_apply, Matrix.one_apply, Finsupp.single_apply, eq_comm]
  rw [opSpectralRadius_eq_spectralRadius_toMatrix (orthProdBasis I₁ I₂ xStar yStar), hmat]; rfl

private lemma opSpectralRadius_id_add_smul_msOp_eq (τ γ θ : ℝ) {f : M₁ × M₂ → ℝ}
    {xStar : M₁} {yStar : M₂} (hf : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) 2 f (xStar, yStar)) :
    opSpectralRadius (ContinuousLinearMap.id ℝ _ + γ • msOp I₁ I₂ τ θ f xStar yStar) =
      matSpectralRadius (1 + γ • sgaAsympMatrix τ θ (orthAMatrix I₂ f xStar yStar)
        (orthBMatrix I₁ I₂ f xStar yStar) (orthCMatrix I₁ f xStar yStar)) := by
  have hmat : LinearMap.toMatrix (orthProdBasis I₁ I₂ xStar yStar)
      (orthProdBasis I₁ I₂ xStar yStar)
      (ContinuousLinearMap.id ℝ _ + γ • msOp I₁ I₂ τ θ f xStar yStar).toLinearMap =
      1 + γ • sgaAsympMatrix τ θ (orthAMatrix I₂ f xStar yStar)
        (orthBMatrix I₁ I₂ f xStar yStar) (orthCMatrix I₁ f xStar yStar) := by
    rw [sgaAsympMatrix_eq_of_isHermitian τ θ (orthBMatrix I₁ I₂ f xStar yStar)
      (orthCMatrix I₁ f xStar yStar) (orthAMatrix_isHermitian I₂ hf),
      ← toMatrix_msOp_orthProdBasis I₁ I₂ τ θ hf]
    ext (i | i) (j | j) <;> simp [toMatrix_apply, Matrix.one_apply, Finsupp.single_apply, eq_comm]
  rw [opSpectralRadius_eq_spectralRadius_toMatrix (orthProdBasis I₁ I₂ xStar yStar), hmat]; rfl

end OrthBridges

/-! ### 4. Main Local Convergence Theorems (`thm:gdaloccvg` / `DNE` / `SGA`) -/

section MainTheorems

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [Nontrivial E₁]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁) [I₁.Boundaryless]
  {M₁ : Type*} [TopologicalSpace M₁] [T3Space M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
  [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [Nontrivial E₂]
  {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂) [I₂.Boundaryless]
  {M₂ : Type*} [TopologicalSpace M₂] [T3Space M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
  [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
  [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]

omit [Nontrivial E₁] [Nontrivial E₂] in
private lemma gda_ostrowski_of_spec
    {R₁ : (x : M₁) → TangentSpace I₁ x → M₁} {R₂ : (y : M₂) → TangentSpace I₂ y → M₂}
    (hR₁ : IsManifoldRetraction I₁ R₁) (hR₂ : IsManifoldRetraction I₂ R₂)
    (τ γ : ℝ) {f : M₁ × M₂ → ℝ} {xStar : M₁} {yStar : M₂}
    (hf : ContMDiff (I₁.prod I₂) 𝓘(ℝ) 2 f)
    (hgradX : gradX I₁ f xStar yStar = 0) (hgradY : gradY I₂ f xStar yStar = 0)
    (hspec : opSpectralRadius
      (ContinuousLinearMap.id ℝ _ + γ • mgOp I₁ I₂ τ f xStar yStar) < 1) :
    IsLocallyConvergent I₁ I₂ (gdaUpdate I₁ I₂ R₁ R₂ τ γ f) (xStar, yStar)
      (opSpectralRadius (ContinuousLinearMap.id ℝ _ + γ • mgOp I₁ I₂ τ f xStar yStar)) := by
  rw [gdaUpdate_def, ← dtStar_gdaVec_eq I₁ I₂ τ γ hf]
  exact ostrowski_manifold I₁ I₂ hR₁ hR₂
    (contMDiff_gdaVec1 I₁ I₂ γ hf).continuous
    (contMDiff_gdaVec2 I₁ I₂ τ γ hf).continuous
    ((contMDiff_gdaVec1 I₁ I₂ γ hf (xStar, yStar)).mdifferentiableAt one_ne_zero)
    ((contMDiff_gdaVec2 I₁ I₂ τ γ hf (xStar, yStar)).mdifferentiableAt one_ne_zero)
    (gdaVec1_eq_zero_of_gradX I₁ hgradX) (gdaVec2_eq_zero_of_gradY I₂ hgradY)
    ((dtStar_gdaVec_eq I₁ I₂ τ γ hf).symm ▸ hspec)

omit [Nontrivial E₁] [Nontrivial E₂] in
private lemma sga_ostrowski_of_spec
    {R₁ : (x : M₁) → TangentSpace I₁ x → M₁} {R₂ : (y : M₂) → TangentSpace I₂ y → M₂}
    (hR₁ : IsManifoldRetraction I₁ R₁) (hR₂ : IsManifoldRetraction I₂ R₂)
    {f : M₁ × M₂ → ℝ} {xStar : M₁} {yStar : M₂} (hf : ContMDiff (I₁.prod I₂) 𝓘(ℝ) 2 f)
    (hdse : IsDSE I₁ I₂ f xStar yStar) {τ γ θ μ : ℝ}
    (hτ_pos : 0 < τ) (hμ : μ = θ * (2 / (τ * (τ + 1))))
    (hspec : opSpectralRadius
      (ContinuousLinearMap.id ℝ _ + γ • msOp I₁ I₂ τ θ f xStar yStar) < 1) :
    IsLocallyConvergent I₁ I₂
      (simultaneousUpdate R₁ R₂ (sgaVec1 I₁ I₂ γ τ μ f) (gdaVec2 I₂ τ γ f)) (xStar, yStar)
      (opSpectralRadius (ContinuousLinearMap.id ℝ _ + γ • msOp I₁ I₂ τ θ f xStar yStar)) := by
  rw [← asympSgaUpdate_eq_reparam I₁ I₂ R₁ R₂ hμ hτ_pos.ne' (by linarith) f, asympSgaUpdate_def,
    ← dtStar_asympSgaVec_eq I₁ I₂ τ γ θ hf hdse.gradY_eq_zero]
  exact ostrowski_manifold I₁ I₂ hR₁ hR₂
    (continuous_asympSgaVec1 I₁ I₂ γ θ hf)
    (contMDiff_gdaVec2 I₁ I₂ τ γ hf).continuous
    (mdifferentiableAt_asympSgaVec1 I₁ I₂ γ θ hf hdse.gradY_eq_zero)
    ((contMDiff_gdaVec2 I₁ I₂ τ γ hf (xStar, yStar)).mdifferentiableAt one_ne_zero)
    (asympSgaVec1_eq_zero_of_crit I₁ I₂ hdse.gradX_eq_zero hdse.gradY_eq_zero)
    (gdaVec2_eq_zero_of_gradY I₂ hdse.gradY_eq_zero)
    ((dtStar_asympSgaVec_eq I₁ I₂ τ γ θ hf hdse.gradY_eq_zero).symm ▸ hspec)

omit [T3Space M₁] [T3Space M₂] in
private lemma dse_gda_and_sga_spectral_bounds
    {f : M₁ × M₂ → ℝ} {xStar : M₁} {yStar : M₂}
    (hf : ContMDiff (I₁.prod I₂) 𝓘(ℝ) 2 f) (hdse : IsDSE I₁ I₂ f xStar yStar) (θ : ℝ) :
    (∀ τ γ : ℝ, ‖hessX I₁ f xStar yStar‖ / intrinsicLambdaMin (-hessY I₂ f xStar yStar) < τ →
      0 < γ → γ < intrinsicGammaDot (mgOp I₁ I₂ τ f xStar yStar) →
      opSpectralRadius
        (ContinuousLinearMap.id ℝ _ + γ • mgOp I₁ I₂ τ f xStar yStar) < 1) ∧
    (∀ τ : ℝ, 2 * intrinsicLg I₁ I₂ f xStar yStar /
        intrinsicLambdaMin (-hessY I₂ f xStar yStar) ≤ τ →
      let L := intrinsicLg I₁ I₂ f xStar yStar
      let μg := intrinsicMug I₁ I₂ f xStar yStar
      let γ := 1 / (4 * τ * L)
      opSpectralRadius (ContinuousLinearMap.id ℝ _ + γ • mgOp I₁ I₂ τ f xStar yStar) ≤
        1 - μg / (16 * τ * L) ∧ 0 < μg ∧ 0 < τ ∧ 0 < L) ∧
    (∀ τ γ : ℝ,
      min ‖hessX I₁ f xStar yStar‖
          ‖hessX I₁ f xStar yStar +
            θ • (gradYX I₁ I₂ f xStar yStar ∘L gradXY I₁ I₂ f xStar yStar)‖ /
        intrinsicLambdaMin (-hessY I₂ f xStar yStar) < τ →
      0 ≤ θ → θ ≤ 1 / intrinsicLambdaMax (-hessY I₂ f xStar yStar) →
      0 < γ → γ < intrinsicGammaDot (msOp I₁ I₂ τ θ f xStar yStar) →
      opSpectralRadius
        (ContinuousLinearMap.id ℝ _ + γ • msOp I₁ I₂ τ θ f xStar yStar) < 1 ∧ 0 < τ) ∧
    (∀ τ : ℝ, 0 ≤ θ → θ ≤ 1 / intrinsicLambdaMax (-hessY I₂ f xStar yStar) →
      2 * intrinsicLs I₁ I₂ θ f xStar yStar /
        intrinsicLambdaMin (-hessY I₂ f xStar yStar) ≤ τ →
      let L := intrinsicLs I₁ I₂ θ f xStar yStar
      let μs := intrinsicMus I₁ I₂ θ f xStar yStar
      let γ := 1 / (4 * τ * L)
      opSpectralRadius (ContinuousLinearMap.id ℝ _ + γ • msOp I₁ I₂ τ θ f xStar yStar) ≤
        1 - μs / (16 * τ * L) ∧ 0 < μs ∧ 0 < τ ∧ 0 < L) ∧
    0 < intrinsicLambdaMax (-hessY I₂ f xStar yStar) := by
  let _ : Nontrivial (TangentSpace I₁ xStar) := nontrivial_tangentSpace I₁ xStar
  let _ : Nontrivial (TangentSpace I₂ yStar) := nontrivial_tangentSpace I₂ yStar
  let _ := nonempty_fin_tangentSpace I₁ xStar
  let _ := nonempty_fin_tangentSpace I₂ yStar
  have hW := assumptionWorking_orth_of_isDSE I₁ I₂ (hf (xStar, yStar)) hdse
  obtain ⟨hA_norm, hB_norm, hC_norm, hCθ_norm⟩ :=
    norm_ops_eq_orth I₁ I₂ xStar yStar θ (hf (xStar, yStar))
  let b₁ := (orthTangentBasis I₁ xStar).toOrthonormalBasis (orthTangentBasis_orthonormal I₁ xStar)
  let b₂ := (orthTangentBasis I₂ yStar).toOrthonormalBasis (orthTangentBasis_orthonormal I₂ yStar)
  have hlamMin := intrinsicLambdaMin_eq_eigenvalues₀_last b₂
    (isSymmetric_neg_hessY' I₁ I₂ (hf (xStar, yStar)))
  have hlamMax := intrinsicLambdaMax_eq_eigenvalues₀_zero b₂
    (isSymmetric_neg_hessY' I₁ I₂ (hf (xStar, yStar)))
  have hlamSchur := intrinsicLambdaMin_eq_eigenvalues₀_last b₁
    (isSymmetric_intrinsicSchurOp I₁ I₂ (hf (xStar, yStar)) hdse.neg_hessY_posDef)
  have hSchur_mat := toMatrix_intrinsicSchurOp_orth I₁ I₂ (hf (xStar, yStar)) hdse.neg_hessY_posDef
  have hb₁_eq : b₁.toBasis = orthTangentBasis I₁ xStar :=
    Basis.toBasis_toOrthonormalBasis (orthTangentBasis I₁ xStar) _
  have hb₂_eq : b₂.toBasis = orthTangentBasis I₂ yStar :=
    Basis.toBasis_toOrthonormalBasis (orthTangentBasis I₂ yStar) _
  have hLg : intrinsicLg I₁ I₂ f xStar yStar =
      gdaL (orthAMatrix I₂ f xStar yStar) (orthBMatrix I₁ I₂ f xStar yStar)
        (orthCMatrix I₁ f xStar yStar) := by
    rw [intrinsicLg_def, gdaL_def, hA_norm, hB_norm, hC_norm]
  have hLs : intrinsicLs I₁ I₂ θ f xStar yStar =
      sgaL θ (orthAMatrix I₂ f xStar yStar) (orthBMatrix I₁ I₂ f xStar yStar)
        (orthCMatrix I₁ f xStar yStar) := by
    rw [intrinsicLs_def, sgaL_def, hA_norm, hB_norm, hCθ_norm]
  have hμg : intrinsicMug I₁ I₂ f xStar yStar =
      gdaMu (orthAMatrix I₂ f xStar yStar) (orthBMatrix I₁ I₂ f xStar yStar)
        (orthCMatrix I₁ f xStar yStar) hW.posDef_schur.isHermitian := by
    rw [intrinsicMug_def, gdaMu_def, hLg, hlamSchur]
    congr 1; simp_rw [hb₁_eq, hSchur_mat]
  have hμs : intrinsicMus I₁ I₂ θ f xStar yStar =
      sgaMu θ (orthAMatrix I₂ f xStar yStar) (orthBMatrix I₁ I₂ f xStar yStar)
        (orthCMatrix I₁ f xStar yStar) hW.posDef_schur.isHermitian := by
    rw [intrinsicMus_def, sgaMu_def, hLs, hlamSchur]
    congr 1; simp_rw [hb₁_eq, hSchur_mat]
  have hlamA_min : intrinsicLambdaMin (-hessY I₂ f xStar yStar) =
      hW.posDef_A.isHermitian.eigenvalues₀
        ⟨Fintype.card _ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
    convert hlamMin using 1; simp [hb₂_eq, orthAMatrix_def]
  have hlamA_max : intrinsicLambdaMax (-hessY I₂ f xStar yStar) =
      hW.posDef_A.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    convert hlamMax using 1; simp [hb₂_eq, orthAMatrix_def]
  have hlamMin_pos : 0 < intrinsicLambdaMin (-hessY I₂ f xStar yStar) := by
    rw [hlamA_min, ← hW.posDef_A.isHermitian.eigenvalues_apply_equivOfCardEq]
    exact hW.posDef_A.eigenvalues_pos _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro τ γ hτ hγ0 hγ
    rw [opSpectralRadius_id_add_smul_mgOp_eq I₁ I₂ τ γ (hf (xStar, yStar))]
    have hτ' : ‖orthCMatrix I₁ f xStar yStar‖ / (hW.posDef_A.isHermitian.eigenvalues₀
        ⟨Fintype.card _ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) < τ := by
      rw [← hC_norm, ← hlamA_min]; exact hτ
    have hγ' : γ < gammaDot (gdaMatrix τ (orthAMatrix I₂ f xStar yStar)
        (orthBMatrix I₁ I₂ f xStar yStar) (orthCMatrix I₁ f xStar yStar)) := by
      rwa [← toMatrix_mgOp_orthProdBasis I₁ I₂ τ (hf (xStar, yStar)),
        ← intrinsicGammaDot_eq_gammaDot_toMatrix (orthProdBasis I₁ I₂ xStar yStar)]
    exact gda_stabilizes_of_dse hW hτ' hγ0 hγ'
  · intro τ hτ
    dsimp only
    set L := intrinsicLg I₁ I₂ f xStar yStar; set μg := intrinsicMug I₁ I₂ f xStar yStar
    set γ := 1 / (4 * τ * L)
    have hL_pos : 0 < L := hLg ▸ gdaL_pos hW.posDef_A _ _
    have hτ_pos : 0 < τ := (div_pos (mul_pos zero_lt_two hL_pos) hlamMin_pos).trans_le hτ
    refine ⟨?_, hμg ▸ gdaMu_pos hW, hτ_pos, hL_pos⟩
    dsimp only [γ]
    rw [opSpectralRadius_id_add_smul_mgOp_eq I₁ I₂ τ _ (hf (xStar, yStar)), hLg, hμg]
    exact spectralRadius_gda_rate_dse hW (by rw [← hLg, ← hlamA_min]; exact hτ)
  · intro τ γ hτ hθ0 hθ1 hγ0 hγ
    have hτ' : min ‖orthCMatrix I₁ f xStar yStar‖
        ‖orthCMatrix I₁ f xStar yStar +
          θ • (orthBMatrix I₁ I₂ f xStar yStar * (orthBMatrix I₁ I₂ f xStar yStar)ᵀ)‖ /
        (hW.posDef_A.isHermitian.eigenvalues₀
          ⟨Fintype.card _ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) < τ := by
      rw [← hC_norm, ← hCθ_norm, ← hlamA_min]; exact hτ
    have hθ1' : θ ≤ 1 / (hW.posDef_A.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩) := by
      rw [← hlamA_max]; exact hθ1
    have hγ' : γ < gammaDot (sgaAsympMatrix τ θ (orthAMatrix I₂ f xStar yStar)
        (orthBMatrix I₁ I₂ f xStar yStar) (orthCMatrix I₁ f xStar yStar)) := by
      rwa [sgaAsympMatrix_eq_of_isHermitian τ θ (orthBMatrix I₁ I₂ f xStar yStar)
          (orthCMatrix I₁ f xStar yStar) (orthAMatrix_isHermitian I₂ (hf (xStar, yStar))),
        ← toMatrix_msOp_orthProdBasis I₁ I₂ τ θ (hf (xStar, yStar)),
        ← intrinsicGammaDot_eq_gammaDot_toMatrix (orthProdBasis I₁ I₂ xStar yStar)]
    refine ⟨?_, (div_nonneg (le_min (norm_nonneg _) (norm_nonneg _))
      hlamMin_pos.le).trans_lt hτ⟩
    rw [opSpectralRadius_id_add_smul_msOp_eq I₁ I₂ τ γ θ (hf (xStar, yStar))]
    exact sga_stabilizes_of_dse hW hτ' hθ0 hθ1' hγ0 hγ'
  · intro τ hθ0 hθ1 hτ
    dsimp only
    set L := intrinsicLs I₁ I₂ θ f xStar yStar; set μs := intrinsicMus I₁ I₂ θ f xStar yStar
    set γ := 1 / (4 * τ * L)
    have hL_pos : 0 < L := hLs ▸ sgaL_pos θ hW.posDef_A _ _
    have hτ_pos : 0 < τ := (div_pos (mul_pos zero_lt_two hL_pos) hlamMin_pos).trans_le hτ
    refine ⟨?_, hμs ▸ sgaMu_pos θ hW, hτ_pos, hL_pos⟩
    dsimp only [γ]
    rw [opSpectralRadius_id_add_smul_msOp_eq I₁ I₂ τ _ θ (hf (xStar, yStar)), hLs, hμs]
    exact spectralRadius_sga_rate_dse hW hθ0 (by rw [← hlamA_max]; exact hθ1)
      (by rw [← hLs, ← hlamA_min]; exact hτ)
  · rw [hlamA_max]
    have hle : hW.posDef_A.isHermitian.eigenvalues₀
        ⟨Fintype.card _ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
        hW.posDef_A.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
      hW.posDef_A.isHermitian.eigenvalues₀_antitone (Fin.zero_le _)
    exact lt_of_lt_of_le (hlamA_min ▸ hlamMin_pos) hle

omit [T3Space M₁] [T3Space M₂] in
private lemma dne_gda_spectral_bounds
    {f : M₁ × M₂ → ℝ} {xStar : M₁} {yStar : M₂}
    (hf : ContMDiff (I₁.prod I₂) 𝓘(ℝ) 2 f) (hdne : IsDNE I₁ I₂ f xStar yStar) :
    (∀ τ γ : ℝ, 0 < τ → 0 < γ → γ < intrinsicGammaDot (mgOp I₁ I₂ τ f xStar yStar) →
      opSpectralRadius
        (ContinuousLinearMap.id ℝ _ + γ • mgOp I₁ I₂ τ f xStar yStar) < 1) ∧
    (let L := intrinsicLg I₁ I₂ f xStar yStar
     let μbar := intrinsicMubarG I₁ I₂ f xStar yStar
     let γ := μbar / (2 * L ^ 2)
     opSpectralRadius (ContinuousLinearMap.id ℝ _ + γ • mgOp I₁ I₂ 1 f xStar yStar) ≤
       1 - μbar ^ 2 / (4 * L ^ 2) ∧ 0 < μbar ∧ 0 < L) := by
  let _ : Nontrivial (TangentSpace I₁ xStar) := nontrivial_tangentSpace I₁ xStar
  let _ : Nontrivial (TangentSpace I₂ yStar) := nontrivial_tangentSpace I₂ yStar
  let _ := nonempty_fin_tangentSpace I₁ xStar
  let _ := nonempty_fin_tangentSpace I₂ yStar
  obtain ⟨hA, hC⟩ := posDef_orthAC_of_isDNE I₁ I₂ (hf (xStar, yStar)) hdne
  obtain ⟨hA_norm, hB_norm, hC_norm, _⟩ := norm_ops_eq_orth I₁ I₂ xStar yStar 0 (hf (xStar, yStar))
  let b₁ := (orthTangentBasis I₁ xStar).toOrthonormalBasis (orthTangentBasis_orthonormal I₁ xStar)
  let b₂ := (orthTangentBasis I₂ yStar).toOrthonormalBasis (orthTangentBasis_orthonormal I₂ yStar)
  have hlamA := intrinsicLambdaMin_eq_eigenvalues₀_last b₂
    (isSymmetric_neg_hessY' I₁ I₂ (hf (xStar, yStar)))
  have hlamC := intrinsicLambdaMin_eq_eigenvalues₀_last b₁
    (isSymmetric_hessX I₁
      ((hf (xStar, yStar)).comp xStar (contMDiffAt_id.prodMk contMDiffAt_const)))
  have hLg : intrinsicLg I₁ I₂ f xStar yStar =
      gdaL (orthAMatrix I₂ f xStar yStar) (orthBMatrix I₁ I₂ f xStar yStar)
        (orthCMatrix I₁ f xStar yStar) := by
    rw [intrinsicLg_def, gdaL_def, hA_norm, hB_norm, hC_norm]
  have hμbar : intrinsicMubarG I₁ I₂ f xStar yStar =
      dneMuBar (orthAMatrix I₂ f xStar yStar) (orthCMatrix I₁ f xStar yStar)
        hA.isHermitian hC.isHermitian := by
    rw [intrinsicMubarG_def, dneMuBar_def, hlamA, hlamC]; congr 1
  refine ⟨?_, ?_⟩
  · intro τ γ hτ hγ0 hγ
    rw [opSpectralRadius_id_add_smul_mgOp_eq I₁ I₂ τ γ (hf (xStar, yStar))]
    have hγ' : γ < gammaDot (gdaMatrix τ (orthAMatrix I₂ f xStar yStar)
        (orthBMatrix I₁ I₂ f xStar yStar) (orthCMatrix I₁ f xStar yStar)) := by
      rwa [← toMatrix_mgOp_orthProdBasis I₁ I₂ τ (hf (xStar, yStar)),
        ← intrinsicGammaDot_eq_gammaDot_toMatrix (orthProdBasis I₁ I₂ xStar yStar)]
    exact gda_stabilizes_of_dne hA hC hτ hγ0 hγ'
  · dsimp only
    set L := intrinsicLg I₁ I₂ f xStar yStar; set μbar := intrinsicMubarG I₁ I₂ f xStar yStar
    set γ := μbar / (2 * L ^ 2)
    refine ⟨?_, hμbar ▸ dneMuBar_pos hA hC, hLg ▸ gdaL_pos hA _ _⟩
    dsimp only [γ]
    rw [opSpectralRadius_id_add_smul_mgOp_eq I₁ I₂ 1 _ (hf (xStar, yStar)), hLg, hμbar]
    exact spectralRadius_gda_rate_dne _ hA hC

public section

/-- **Theorem `thm:gdaloccvg` (Part 1, general step size, Section 3.2 lines 615–620)**:
if `(xStar, yStar)` is a DSE of a `C²` function `f`, `τ > ‖Hess_x f‖ / λ_min(-Hess_y f)`, and
`0 < γ < γ̇(M_g)`, then `τ`-GDA converges locally linearly at rate `ρ(I + γ M_g)`. -/
theorem thm_gdaloccvg_general
    {R₁ : (x : M₁) → TangentSpace I₁ x → M₁} {R₂ : (y : M₂) → TangentSpace I₂ y → M₂}
    (hR₁ : IsManifoldRetraction I₁ R₁) (hR₂ : IsManifoldRetraction I₂ R₂)
    {f : M₁ × M₂ → ℝ} {xStar : M₁} {yStar : M₂} (hf : ContMDiff (I₁.prod I₂) 𝓘(ℝ) 2 f)
    (hdse : IsDSE I₁ I₂ f xStar yStar) {τ γ : ℝ}
    (hτ : ‖hessX I₁ f xStar yStar‖ / intrinsicLambdaMin (-hessY I₂ f xStar yStar) < τ)
    (hγ0 : 0 < γ) (hγ : γ < intrinsicGammaDot (mgOp I₁ I₂ τ f xStar yStar)) :
    IsLocallyConvergent I₁ I₂ (gdaUpdate I₁ I₂ R₁ R₂ τ γ f) (xStar, yStar)
      (opSpectralRadius (ContinuousLinearMap.id ℝ _ + γ • mgOp I₁ I₂ τ f xStar yStar)) :=
  gda_ostrowski_of_spec I₁ I₂ hR₁ hR₂ τ γ hf hdse.gradX_eq_zero hdse.gradY_eq_zero
    ((dse_gda_and_sga_spectral_bounds I₁ I₂ hf hdse 0).1 τ γ hτ hγ0 hγ)

/-- **Theorem `thm:gdaloccvg` (Part 2, explicit rate, Section 3.2 lines 621–623)**:
if `τ ≥ 2 L_g / λ_min(-Hess_y f)` and `γ = 1 / (4 τ L_g)`, then `τ`-GDA converges locally linearly
to `(xStar, yStar)` with rate at most `1 - μ_g / (16 τ L_g)`. -/
theorem thm_gdaloccvg_rate
    {R₁ : (x : M₁) → TangentSpace I₁ x → M₁} {R₂ : (y : M₂) → TangentSpace I₂ y → M₂}
    (hR₁ : IsManifoldRetraction I₁ R₁) (hR₂ : IsManifoldRetraction I₂ R₂)
    {f : M₁ × M₂ → ℝ} {xStar : M₁} {yStar : M₂} (hf : ContMDiff (I₁.prod I₂) 𝓘(ℝ) 2 f)
    (hdse : IsDSE I₁ I₂ f xStar yStar) {τ : ℝ}
    (hτ : 2 * intrinsicLg I₁ I₂ f xStar yStar /
      intrinsicLambdaMin (-hessY I₂ f xStar yStar) ≤ τ) :
    let L := intrinsicLg I₁ I₂ f xStar yStar
    let μg := intrinsicMug I₁ I₂ f xStar yStar
    let γ := 1 / (4 * τ * L)
    IsLocallyConvergent I₁ I₂ (gdaUpdate I₁ I₂ R₁ R₂ τ γ f) (xStar, yStar)
        (opSpectralRadius (ContinuousLinearMap.id ℝ _ + γ • mgOp I₁ I₂ τ f xStar yStar)) ∧
      opSpectralRadius (ContinuousLinearMap.id ℝ _ + γ • mgOp I₁ I₂ τ f xStar yStar) ≤
        1 - μg / (16 * τ * L) := by
  dsimp only
  set L := intrinsicLg I₁ I₂ f xStar yStar; set μg := intrinsicMug I₁ I₂ f xStar yStar
  set γ := 1 / (4 * τ * L)
  obtain ⟨hrate, hμg_pos, hτ_pos, hL_pos⟩ :=
    (dse_gda_and_sga_spectral_bounds I₁ I₂ hf hdse 0).2.1 τ hτ
  have hspec : opSpectralRadius
      (ContinuousLinearMap.id ℝ _ + γ • mgOp I₁ I₂ τ f xStar yStar) < 1 :=
    hrate.trans_lt (sub_lt_self 1 (div_pos hμg_pos (by positivity)))
  exact ⟨gda_ostrowski_of_spec I₁ I₂ hR₁ hR₂ τ γ hf hdse.gradX_eq_zero hdse.gradY_eq_zero hspec,
    hrate⟩

/-- **Combined Theorem `thm:gdaloccvg` (`Section 3.2`, lines 615–624)**: combines both the
general step-size convergence regime and the explicit linear-rate bound for `τ`-GDA at a DSE. -/
theorem thm_gdaloccvg
    {R₁ : (x : M₁) → TangentSpace I₁ x → M₁} {R₂ : (y : M₂) → TangentSpace I₂ y → M₂}
    (hR₁ : IsManifoldRetraction I₁ R₁) (hR₂ : IsManifoldRetraction I₂ R₂)
    {f : M₁ × M₂ → ℝ} {xStar : M₁} {yStar : M₂} (hf : ContMDiff (I₁.prod I₂) 𝓘(ℝ) 2 f)
    (hdse : IsDSE I₁ I₂ f xStar yStar) :
    (∀ τ γ : ℝ, ‖hessX I₁ f xStar yStar‖ / intrinsicLambdaMin (-hessY I₂ f xStar yStar) < τ →
      0 < γ → γ < intrinsicGammaDot (mgOp I₁ I₂ τ f xStar yStar) →
      IsLocallyConvergent I₁ I₂ (gdaUpdate I₁ I₂ R₁ R₂ τ γ f) (xStar, yStar)
        (opSpectralRadius (ContinuousLinearMap.id ℝ _ + γ • mgOp I₁ I₂ τ f xStar yStar))) ∧
      (∀ τ : ℝ, 2 * intrinsicLg I₁ I₂ f xStar yStar /
          intrinsicLambdaMin (-hessY I₂ f xStar yStar) ≤ τ →
        let L := intrinsicLg I₁ I₂ f xStar yStar
        let μg := intrinsicMug I₁ I₂ f xStar yStar
        let γ := 1 / (4 * τ * L)
        IsLocallyConvergent I₁ I₂ (gdaUpdate I₁ I₂ R₁ R₂ τ γ f) (xStar, yStar)
            (opSpectralRadius (ContinuousLinearMap.id ℝ _ + γ • mgOp I₁ I₂ τ f xStar yStar)) ∧
          opSpectralRadius (ContinuousLinearMap.id ℝ _ + γ • mgOp I₁ I₂ τ f xStar yStar) ≤
            1 - μg / (16 * τ * L)) :=
  ⟨fun _ _ hτ hγ0 hγ ↦ thm_gdaloccvg_general I₁ I₂ hR₁ hR₂ hf hdse hτ hγ0 hγ,
    fun _ hτ ↦ thm_gdaloccvg_rate I₁ I₂ hR₁ hR₂ hf hdse hτ⟩

/-- **Theorem `thm:gdaloccvgDNE` (Part 1, general `τ > 0`, Section 3.2 lines 648–655)**:
if `(xStar, yStar)` is a DNE of a `C²` function `f`, `τ > 0`, and `0 < γ < γ̇(M_g)`, then `τ`-GDA
converges locally linearly at rate `ρ(I + γ M_g)`. -/
theorem thm_gdaloccvgDNE_general
    {R₁ : (x : M₁) → TangentSpace I₁ x → M₁} {R₂ : (y : M₂) → TangentSpace I₂ y → M₂}
    (hR₁ : IsManifoldRetraction I₁ R₁) (hR₂ : IsManifoldRetraction I₂ R₂)
    {f : M₁ × M₂ → ℝ} {xStar : M₁} {yStar : M₂} (hf : ContMDiff (I₁.prod I₂) 𝓘(ℝ) 2 f)
    (hdne : IsDNE I₁ I₂ f xStar yStar) {τ γ : ℝ} (hτ : 0 < τ) (hγ0 : 0 < γ)
    (hγ : γ < intrinsicGammaDot (mgOp I₁ I₂ τ f xStar yStar)) :
    IsLocallyConvergent I₁ I₂ (gdaUpdate I₁ I₂ R₁ R₂ τ γ f) (xStar, yStar)
      (opSpectralRadius (ContinuousLinearMap.id ℝ _ + γ • mgOp I₁ I₂ τ f xStar yStar)) :=
  gda_ostrowski_of_spec I₁ I₂ hR₁ hR₂ τ γ hf hdne.gradX_eq_zero hdne.gradY_eq_zero
    ((dne_gda_spectral_bounds I₁ I₂ hf hdne).1 τ γ hτ hγ0 hγ)

/-- **Theorem `thm:gdaloccvgDNE` (Part 2, `τ = 1` explicit rate, Section 3.2 lines 656–658)**:
at a DNE `(xStar, yStar)` of `f ∈ C²`, for `τ = 1` and `γ = μ̄_g / (2 L_g²)`, `τ`-GDA converges
locally linearly with rate at most `1 - μ̄_g² / (4 L_g²)`. -/
theorem thm_gdaloccvgDNE_rate
    {R₁ : (x : M₁) → TangentSpace I₁ x → M₁} {R₂ : (y : M₂) → TangentSpace I₂ y → M₂}
    (hR₁ : IsManifoldRetraction I₁ R₁) (hR₂ : IsManifoldRetraction I₂ R₂)
    {f : M₁ × M₂ → ℝ} {xStar : M₁} {yStar : M₂} (hf : ContMDiff (I₁.prod I₂) 𝓘(ℝ) 2 f)
    (hdne : IsDNE I₁ I₂ f xStar yStar) :
    let L := intrinsicLg I₁ I₂ f xStar yStar
    let μbar := intrinsicMubarG I₁ I₂ f xStar yStar
    let γ := μbar / (2 * L ^ 2)
    IsLocallyConvergent I₁ I₂ (gdaUpdate I₁ I₂ R₁ R₂ 1 γ f) (xStar, yStar)
        (opSpectralRadius (ContinuousLinearMap.id ℝ _ + γ • mgOp I₁ I₂ 1 f xStar yStar)) ∧
      opSpectralRadius (ContinuousLinearMap.id ℝ _ + γ • mgOp I₁ I₂ 1 f xStar yStar) ≤
        1 - μbar ^ 2 / (4 * L ^ 2) := by
  dsimp only
  set L := intrinsicLg I₁ I₂ f xStar yStar; set μbar := intrinsicMubarG I₁ I₂ f xStar yStar
  set γ := μbar / (2 * L ^ 2)
  obtain ⟨hrate, hμbar_pos, hL_pos⟩ := (dne_gda_spectral_bounds I₁ I₂ hf hdne).2
  have hspec : opSpectralRadius
      (ContinuousLinearMap.id ℝ _ + γ • mgOp I₁ I₂ 1 f xStar yStar) < 1 :=
    hrate.trans_lt (sub_lt_self 1 (div_pos (sq_pos_of_pos hμbar_pos) (by positivity)))
  exact ⟨gda_ostrowski_of_spec I₁ I₂ hR₁ hR₂ 1 γ hf hdne.gradX_eq_zero hdne.gradY_eq_zero hspec,
    hrate⟩

/-- **Combined Theorem `thm:gdaloccvgDNE` (`Section 3.2`, lines 648–658)**: combines both the
general `τ > 0` convergence regime and the explicit `τ = 1` linear-rate bound at a DNE. -/
theorem thm_gdaloccvgDNE
    {R₁ : (x : M₁) → TangentSpace I₁ x → M₁} {R₂ : (y : M₂) → TangentSpace I₂ y → M₂}
    (hR₁ : IsManifoldRetraction I₁ R₁) (hR₂ : IsManifoldRetraction I₂ R₂)
    {f : M₁ × M₂ → ℝ} {xStar : M₁} {yStar : M₂} (hf : ContMDiff (I₁.prod I₂) 𝓘(ℝ) 2 f)
    (hdne : IsDNE I₁ I₂ f xStar yStar) :
    (∀ τ γ : ℝ, 0 < τ → 0 < γ → γ < intrinsicGammaDot (mgOp I₁ I₂ τ f xStar yStar) →
      IsLocallyConvergent I₁ I₂ (gdaUpdate I₁ I₂ R₁ R₂ τ γ f) (xStar, yStar)
        (opSpectralRadius (ContinuousLinearMap.id ℝ _ + γ • mgOp I₁ I₂ τ f xStar yStar))) ∧
      (let L := intrinsicLg I₁ I₂ f xStar yStar
       let μbar := intrinsicMubarG I₁ I₂ f xStar yStar
       let γ := μbar / (2 * L ^ 2)
       IsLocallyConvergent I₁ I₂ (gdaUpdate I₁ I₂ R₁ R₂ 1 γ f) (xStar, yStar)
           (opSpectralRadius (ContinuousLinearMap.id ℝ _ + γ • mgOp I₁ I₂ 1 f xStar yStar)) ∧
         opSpectralRadius (ContinuousLinearMap.id ℝ _ + γ • mgOp I₁ I₂ 1 f xStar yStar) ≤
           1 - μbar ^ 2 / (4 * L ^ 2)) :=
  ⟨fun _ _ hτ hγ0 hγ ↦ thm_gdaloccvgDNE_general I₁ I₂ hR₁ hR₂ hf hdne hτ hγ0 hγ,
    thm_gdaloccvgDNE_rate I₁ I₂ hR₁ hR₂ hf hdne⟩

/-- **Theorem `thm:gdaloccvgSGA` (Part 1, general step size, Section 3.3 lines 774–781)**:
if `(xStar, yStar)` is a DSE of `f ∈ C²`, `0 ≤ θ ≤ 1 / λ_max(-Hess_y f)`,
`τ > min(‖Hess_x f‖, ‖Hess_x f + θ grad²_{yx} f ∘ grad²_{xy} f‖) / λ_min(-Hess_y f)`,
`μ = θ * 2 / (τ (τ + 1))`, and `0 < γ < γ̇(M_s)`, then Asymptotic `τ`-SGA converges locally
linearly at rate `ρ(I + γ M_s)`. -/
theorem thm_gdaloccvgSGA_general
    {R₁ : (x : M₁) → TangentSpace I₁ x → M₁} {R₂ : (y : M₂) → TangentSpace I₂ y → M₂}
    (hR₁ : IsManifoldRetraction I₁ R₁) (hR₂ : IsManifoldRetraction I₂ R₂)
    {f : M₁ × M₂ → ℝ} {xStar : M₁} {yStar : M₂} (hf : ContMDiff (I₁.prod I₂) 𝓘(ℝ) 2 f)
    (hdse : IsDSE I₁ I₂ f xStar yStar) {τ γ θ μ : ℝ}
    (hτ : min ‖hessX I₁ f xStar yStar‖
        ‖hessX I₁ f xStar yStar + θ • (gradYX I₁ I₂ f xStar yStar ∘L gradXY I₁ I₂ f xStar yStar)‖ /
      intrinsicLambdaMin (-hessY I₂ f xStar yStar) < τ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / intrinsicLambdaMax (-hessY I₂ f xStar yStar))
    (hμ : μ = θ * (2 / (τ * (τ + 1))))
    (hγ0 : 0 < γ) (hγ : γ < intrinsicGammaDot (msOp I₁ I₂ τ θ f xStar yStar)) :
    IsLocallyConvergent I₁ I₂
      (simultaneousUpdate R₁ R₂ (sgaVec1 I₁ I₂ γ τ μ f) (gdaVec2 I₂ τ γ f)) (xStar, yStar)
      (opSpectralRadius (ContinuousLinearMap.id ℝ _ + γ • msOp I₁ I₂ τ θ f xStar yStar)) := by
  obtain ⟨hspec, hτ_pos⟩ :=
    (dse_gda_and_sga_spectral_bounds I₁ I₂ hf hdse θ).2.2.1 τ γ hτ hθ0 hθ1 hγ0 hγ
  exact sga_ostrowski_of_spec I₁ I₂ hR₁ hR₂ hf hdse hτ_pos hμ hspec

/-- **Theorem `thm:gdaloccvgSGA` (Part 2, explicit rate, Section 3.3 lines 782–785)**:
if `0 ≤ θ ≤ 1 / λ_max(-Hess_y f)`, `τ ≥ 2 L_s / λ_min(-Hess_y f)`, `μ = θ * 2 / (τ (τ + 1))`, and
`γ = 1 / (4 τ L_s)`, then Asymptotic `τ`-SGA converges locally linearly with rate at most
`1 - μ_s / (16 τ L_s)`. -/
theorem thm_gdaloccvgSGA_rate
    {R₁ : (x : M₁) → TangentSpace I₁ x → M₁} {R₂ : (y : M₂) → TangentSpace I₂ y → M₂}
    (hR₁ : IsManifoldRetraction I₁ R₁) (hR₂ : IsManifoldRetraction I₂ R₂)
    {f : M₁ × M₂ → ℝ} {xStar : M₁} {yStar : M₂} (hf : ContMDiff (I₁.prod I₂) 𝓘(ℝ) 2 f)
    (hdse : IsDSE I₁ I₂ f xStar yStar) {τ θ μ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1 / intrinsicLambdaMax (-hessY I₂ f xStar yStar))
    (hτ : 2 * intrinsicLs I₁ I₂ θ f xStar yStar /
      intrinsicLambdaMin (-hessY I₂ f xStar yStar) ≤ τ)
    (hμ : μ = θ * (2 / (τ * (τ + 1)))) :
    let L := intrinsicLs I₁ I₂ θ f xStar yStar
    let μs := intrinsicMus I₁ I₂ θ f xStar yStar
    let γ := 1 / (4 * τ * L)
    IsLocallyConvergent I₁ I₂
        (simultaneousUpdate R₁ R₂ (sgaVec1 I₁ I₂ γ τ μ f) (gdaVec2 I₂ τ γ f)) (xStar, yStar)
        (opSpectralRadius (ContinuousLinearMap.id ℝ _ + γ • msOp I₁ I₂ τ θ f xStar yStar)) ∧
      opSpectralRadius (ContinuousLinearMap.id ℝ _ + γ • msOp I₁ I₂ τ θ f xStar yStar) ≤
        1 - μs / (16 * τ * L) := by
  dsimp only
  set L := intrinsicLs I₁ I₂ θ f xStar yStar; set μs := intrinsicMus I₁ I₂ θ f xStar yStar
  set γ := 1 / (4 * τ * L)
  obtain ⟨hrate, hμs_pos, hτ_pos, hL_pos⟩ :=
    (dse_gda_and_sga_spectral_bounds I₁ I₂ hf hdse θ).2.2.2.1 τ hθ0 hθ1 hτ
  have hspec : opSpectralRadius
      (ContinuousLinearMap.id ℝ _ + γ • msOp I₁ I₂ τ θ f xStar yStar) < 1 :=
    hrate.trans_lt (sub_lt_self 1 (div_pos hμs_pos (by positivity)))
  exact ⟨sga_ostrowski_of_spec I₁ I₂ hR₁ hR₂ hf hdse hτ_pos hμ hspec, hrate⟩

/-- **Combined Theorem `thm:gdaloccvgSGA` (`Section 3.3`, lines 774–785)**: combines both the
general step-size convergence regime and the explicit linear-rate bound for Asymptotic `τ`-SGA. -/
theorem thm_gdaloccvgSGA
    {R₁ : (x : M₁) → TangentSpace I₁ x → M₁} {R₂ : (y : M₂) → TangentSpace I₂ y → M₂}
    (hR₁ : IsManifoldRetraction I₁ R₁) (hR₂ : IsManifoldRetraction I₂ R₂)
    {f : M₁ × M₂ → ℝ} {xStar : M₁} {yStar : M₂} (hf : ContMDiff (I₁.prod I₂) 𝓘(ℝ) 2 f)
    (hdse : IsDSE I₁ I₂ f xStar yStar) :
    (∀ τ γ θ μ : ℝ,
      min ‖hessX I₁ f xStar yStar‖
          ‖hessX I₁ f xStar yStar +
            θ • (gradYX I₁ I₂ f xStar yStar ∘L gradXY I₁ I₂ f xStar yStar)‖ /
        intrinsicLambdaMin (-hessY I₂ f xStar yStar) < τ →
      0 ≤ θ → θ ≤ 1 / intrinsicLambdaMax (-hessY I₂ f xStar yStar) →
      μ = θ * (2 / (τ * (τ + 1))) →
      0 < γ → γ < intrinsicGammaDot (msOp I₁ I₂ τ θ f xStar yStar) →
      IsLocallyConvergent I₁ I₂
        (simultaneousUpdate R₁ R₂ (sgaVec1 I₁ I₂ γ τ μ f) (gdaVec2 I₂ τ γ f)) (xStar, yStar)
        (opSpectralRadius (ContinuousLinearMap.id ℝ _ + γ • msOp I₁ I₂ τ θ f xStar yStar))) ∧
      (∀ τ θ μ : ℝ, 0 ≤ θ → θ ≤ 1 / intrinsicLambdaMax (-hessY I₂ f xStar yStar) →
        2 * intrinsicLs I₁ I₂ θ f xStar yStar /
          intrinsicLambdaMin (-hessY I₂ f xStar yStar) ≤ τ →
        μ = θ * (2 / (τ * (τ + 1))) →
        let L := intrinsicLs I₁ I₂ θ f xStar yStar
        let μs := intrinsicMus I₁ I₂ θ f xStar yStar
        let γ := 1 / (4 * τ * L)
        IsLocallyConvergent I₁ I₂
            (simultaneousUpdate R₁ R₂ (sgaVec1 I₁ I₂ γ τ μ f) (gdaVec2 I₂ τ γ f)) (xStar, yStar)
            (opSpectralRadius (ContinuousLinearMap.id ℝ _ + γ • msOp I₁ I₂ τ θ f xStar yStar)) ∧
          opSpectralRadius (ContinuousLinearMap.id ℝ _ + γ • msOp I₁ I₂ τ θ f xStar yStar) ≤
            1 - μs / (16 * τ * L)) :=
  ⟨fun _ _ _ _ hτ hθ0 hθ1 hμ hγ0 hγ ↦
      thm_gdaloccvgSGA_general I₁ I₂ hR₁ hR₂ hf hdse hτ hθ0 hθ1 hμ hγ0 hγ,
    fun _ _ _ hθ0 hθ1 hτ hμ ↦
      thm_gdaloccvgSGA_rate I₁ I₂ hR₁ hR₂ hf hdse hθ0 hθ1 hτ hμ⟩

end

end MainTheorems

/-! ### 5. Non-Vacuity: Convergence of `τ`-GDA and Asymptotic `τ`-SGA on Examples 1 and 3 -/

section ConcreteExamples

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

private lemma sphere_exp_retraction (d₂ : ℕ) :
    IsManifoldRetraction (𝓡 (d₂ + 1))
      (riemannianExp (𝓡 (d₂ + 1))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin ((d₂ + 1) + 1))) 1)) := by
  let _ : IsContMDiffRiemannianBundle (𝓡 (d₂ + 1)) ∞ (EuclideanSpace ℝ (Fin (d₂ + 1)))
      (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin ((d₂ + 1) + 1))) 1 ↦
        TangentSpace (𝓡 (d₂ + 1)) y) := IsContMDiffRiemannianBundle.of_le le_top
  exact isManifoldRetraction_riemannianExp (𝓡 (d₂ + 1))
    (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin ((d₂ + 1) + 1))) 1)

public section

/-- Non-vacuity instantiation of `thm_gdaloccvg` on **Example 1** (`prop:ex1dse_existence`) over
`ℝ^{d₁ + 1} × S^{d₂ + 1}` using Euclidean addition and the Riemannian exponential retraction.
Since `Hess_x f = 0`, any `τ > 0` and `0 < γ < γ̇(M_g)` gives local linear convergence of `τ`-GDA,
including explicit rate bounds for `τ ≥ 2 L_g / λ_min(A)`. -/
theorem ex1_gda_locallyConvergent {d₁ d₂ : ℕ}
    (A : Matrix (Fin ((d₂ + 1) + 1)) (Fin (d₁ + 1)) ℝ)
    (b : EuclideanSpace ℝ (Fin ((d₂ + 1) + 1)))
    (hker : Function.Injective A.toEuclideanLin) (hb : b ∉ LinearMap.range A.toEuclideanLin)
    {τ γ : ℝ} (hτ : 0 < τ)
    (hγ0 : 0 < γ)
    (hγ : γ < intrinsicGammaDot (mgOp 𝓘(ℝ, EuclideanSpace ℝ (Fin (d₁ + 1))) (𝓡 (d₂ + 1)) τ
      (ex1Payoff A b) (exPseudoInvVec A b) (exSphereVec A b (exPseudoInvVec A b)))) :
    let xStar := exPseudoInvVec A b
    let yStar := exSphereVec A b xStar
    IsLocallyConvergent 𝓘(ℝ, EuclideanSpace ℝ (Fin (d₁ + 1))) (𝓡 (d₂ + 1))
      (gdaUpdate 𝓘(ℝ, EuclideanSpace ℝ (Fin (d₁ + 1))) (𝓡 (d₂ + 1))
        (fun x v ↦ x + NormedSpace.fromTangentSpace x v)
        (riemannianExp (𝓡 (d₂ + 1)) (Metric.sphere (0 : EuclideanSpace ℝ (Fin ((d₂ + 1) + 1))) 1))
        τ γ (ex1Payoff A b))
      (xStar, yStar)
      (opSpectralRadius (ContinuousLinearMap.id ℝ _ + γ • mgOp
        𝓘(ℝ, EuclideanSpace ℝ (Fin (d₁ + 1))) (𝓡 (d₂ + 1)) τ (ex1Payoff A b) xStar yStar)) := by
  have hC_zero : ‖hessX 𝓘(ℝ, EuclideanSpace ℝ (Fin (d₁ + 1))) (ex1Payoff A b)
      (exPseudoInvVec A b) (exSphereVec A b (exPseudoInvVec A b))‖ /
      intrinsicLambdaMin (-hessY (𝓡 (d₂ + 1)) (ex1Payoff A b) (exPseudoInvVec A b)
        (exSphereVec A b (exPseudoInvVec A b))) = 0 := by
    rw [ex1_hessX_eq_zero, norm_zero, zero_div]
  exact thm_gdaloccvg_general 𝓘(ℝ, EuclideanSpace ℝ (Fin (d₁ + 1))) (𝓡 (d₂ + 1))
    (isManifoldRetraction_add (E := EuclideanSpace ℝ (Fin (d₁ + 1))))
    (sphere_exp_retraction d₂)
    (contMDiff_ex1Payoff A b) (ex1_isDSE A b hker hb) (hC_zero ▸ hτ) hγ0 hγ

/-- Non-vacuity instantiation of `thm_gdaloccvgSGA` on **Example 1** (`prop:ex1dse_existence`) over
`ℝ^{d₁ + 1} × S^{d₂ + 1}` with `θ = 0` (`μ = 0`), establishing joint consistency of all hypotheses
on the paper's smooth sphere–Euclidean manifold. -/
theorem ex1_sga_locallyConvergent {d₁ d₂ : ℕ}
    (A : Matrix (Fin ((d₂ + 1) + 1)) (Fin (d₁ + 1)) ℝ)
    (b : EuclideanSpace ℝ (Fin ((d₂ + 1) + 1)))
    (hker : Function.Injective A.toEuclideanLin) (hb : b ∉ LinearMap.range A.toEuclideanLin)
    {τ : ℝ} (hτ : 2 * intrinsicLs 𝓘(ℝ, EuclideanSpace ℝ (Fin (d₁ + 1))) (𝓡 (d₂ + 1)) 0
      (ex1Payoff A b) (exPseudoInvVec A b) (exSphereVec A b (exPseudoInvVec A b)) /
      intrinsicLambdaMin (-hessY (𝓡 (d₂ + 1)) (ex1Payoff A b) (exPseudoInvVec A b)
        (exSphereVec A b (exPseudoInvVec A b))) ≤ τ) :
    let xStar := exPseudoInvVec A b
    let yStar := exSphereVec A b xStar
    let L := intrinsicLs 𝓘(ℝ, EuclideanSpace ℝ (Fin (d₁ + 1))) (𝓡 (d₂ + 1)) 0
      (ex1Payoff A b) xStar yStar
    let μs := intrinsicMus 𝓘(ℝ, EuclideanSpace ℝ (Fin (d₁ + 1))) (𝓡 (d₂ + 1)) 0
      (ex1Payoff A b) xStar yStar
    let γ := 1 / (4 * τ * L)
    IsLocallyConvergent 𝓘(ℝ, EuclideanSpace ℝ (Fin (d₁ + 1))) (𝓡 (d₂ + 1))
        (simultaneousUpdate
          (fun x v ↦ x + NormedSpace.fromTangentSpace x v)
          (riemannianExp (𝓡 (d₂ + 1)) (Metric.sphere (0 : EuclideanSpace ℝ (Fin ((d₂ + 1) + 1))) 1))
          (sgaVec1 𝓘(ℝ, EuclideanSpace ℝ (Fin (d₁ + 1))) (𝓡 (d₂ + 1)) γ τ 0 (ex1Payoff A b))
          (gdaVec2 (𝓡 (d₂ + 1)) τ γ (ex1Payoff A b)))
        (xStar, yStar)
        (opSpectralRadius (ContinuousLinearMap.id ℝ _ + γ • msOp
          𝓘(ℝ, EuclideanSpace ℝ (Fin (d₁ + 1))) (𝓡 (d₂ + 1)) τ 0 (ex1Payoff A b) xStar yStar)) ∧
      opSpectralRadius (ContinuousLinearMap.id ℝ _ + γ • msOp
          𝓘(ℝ, EuclideanSpace ℝ (Fin (d₁ + 1))) (𝓡 (d₂ + 1)) τ 0 (ex1Payoff A b) xStar yStar) ≤
        1 - μs / (16 * τ * L) := by
  have hθ1 : (0 : ℝ) ≤ 1 / intrinsicLambdaMax (-hessY (𝓡 (d₂ + 1)) (ex1Payoff A b)
      (exPseudoInvVec A b) (exSphereVec A b (exPseudoInvVec A b))) :=
    div_nonneg zero_le_one (dse_gda_and_sga_spectral_bounds
      𝓘(ℝ, EuclideanSpace ℝ (Fin (d₁ + 1))) (𝓡 (d₂ + 1))
      (contMDiff_ex1Payoff A b) (ex1_isDSE A b hker hb) 0).2.2.2.2.le
  exact thm_gdaloccvgSGA_rate 𝓘(ℝ, EuclideanSpace ℝ (Fin (d₁ + 1))) (𝓡 (d₂ + 1))
    (isManifoldRetraction_add (E := EuclideanSpace ℝ (Fin (d₁ + 1))))
    (sphere_exp_retraction d₂)
    (contMDiff_ex1Payoff A b) (ex1_isDSE A b hker hb) le_rfl hθ1 hτ (by simp)

/-- Non-vacuity instantiation of `thm_gdaloccvgDNE` on **Example 3** (`prop:ex3dne_existence`) over
`ℝ^{d₁ + 1} × S^{d₂ + 1}` with `τ = 1`, establishing explicit DNE convergence rate on the round
sphere–Euclidean product. -/
theorem ex3_gda_locallyConvergent {d₁ d₂ : ℕ}
    (A : Matrix (Fin ((d₂ + 1) + 1)) (Fin (d₁ + 1)) ℝ)
    (b : EuclideanSpace ℝ (Fin ((d₂ + 1) + 1)))
    (hker : Function.Injective A.toEuclideanLin) (hb : b ∉ LinearMap.range A.toEuclideanLin) :
    let xStar := exPseudoInvVec A b
    let yStar := exSphereVec A b xStar
    let L := intrinsicLg 𝓘(ℝ, EuclideanSpace ℝ (Fin (d₁ + 1))) (𝓡 (d₂ + 1))
      (ex3Payoff A b) xStar yStar
    let μbar := intrinsicMubarG 𝓘(ℝ, EuclideanSpace ℝ (Fin (d₁ + 1))) (𝓡 (d₂ + 1))
      (ex3Payoff A b) xStar yStar
    let γ := μbar / (2 * L ^ 2)
    IsLocallyConvergent 𝓘(ℝ, EuclideanSpace ℝ (Fin (d₁ + 1))) (𝓡 (d₂ + 1))
        (gdaUpdate 𝓘(ℝ, EuclideanSpace ℝ (Fin (d₁ + 1))) (𝓡 (d₂ + 1))
          (fun x v ↦ x + NormedSpace.fromTangentSpace x v)
          (riemannianExp (𝓡 (d₂ + 1)) (Metric.sphere (0 : EuclideanSpace ℝ (Fin ((d₂ + 1) + 1))) 1))
          1 γ (ex3Payoff A b))
        (xStar, yStar)
        (opSpectralRadius (ContinuousLinearMap.id ℝ _ + γ • mgOp
          𝓘(ℝ, EuclideanSpace ℝ (Fin (d₁ + 1))) (𝓡 (d₂ + 1)) 1 (ex3Payoff A b) xStar yStar)) ∧
      opSpectralRadius (ContinuousLinearMap.id ℝ _ + γ • mgOp
          𝓘(ℝ, EuclideanSpace ℝ (Fin (d₁ + 1))) (𝓡 (d₂ + 1)) 1 (ex3Payoff A b) xStar yStar) ≤
        1 - μbar ^ 2 / (4 * L ^ 2) :=
  thm_gdaloccvgDNE_rate 𝓘(ℝ, EuclideanSpace ℝ (Fin (d₁ + 1))) (𝓡 (d₂ + 1))
    (isManifoldRetraction_add (E := EuclideanSpace ℝ (Fin (d₁ + 1))))
    (sphere_exp_retraction d₂)
    (contMDiff_ex3Payoff A b) (ex3_isDNE A b hker hb)

end

end ConcreteExamples

end Papers.arxiv_2405_13392
