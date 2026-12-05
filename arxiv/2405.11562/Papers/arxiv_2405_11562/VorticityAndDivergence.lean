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
public import TauCeti.Geometry.Manifold.Riemannian.HodgeStar
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian

import Papers.arxiv_2405_11562.DiffusionOperators.NavierStokes
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Divergence
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorField.Related

/-!
# Tangential Projection, Moving-Frame Divergence, Compatibility, and Normal Tangency

Formalization (in Lean under standard Lean axioms) of the orthogonal projection pullback identity
(`f^* ♭ π(X) = f^* ♭ X`) from Section 3 and the moving-frame divergence expansions, compatibility
condition (`\label{ehto}`), and normal covariant/Lie-bracket tangency (`\label{koro}`,
Corollary 4.6) from Section 4 of Jukka Tuomela, *"On the restriction of various Laplace operators
on submanifolds"* (`arXiv:2405.11562v1`).

## Main declarations

- `Papers.arxiv_2405_11562.AdaptedOrthonormalFrameOn.tangentProj`,
  `Papers.arxiv_2405_11562.AdaptedOrthonormalFrameOn.mfderiv_tangentProj`,
  `Papers.arxiv_2405_11562.AdaptedOrthonormalFrameOn.mpullback_flatRough_tangentProj`:
  orthogonal projection `π : T_{f x} M₀ → T_x M` and `f^* ♭ π(X) = f^* ♭ X`.
- `Papers.arxiv_2405_11562.AdaptedOrthonormalFrameOn.divergence_b0`, `divergence_b1`,
  `divergence_b2`, `divergence_bz0`, `divergence_bz1`, `divergence_frame_expansion`,
  `divergence_intrinsic_frame_expansion`, `divergence_sub_intrinsic_eq_rho`,
  `divergence_eq_intrinsic_iff`: moving-frame divergence formulas and Eq. (13).
- `Papers.arxiv_2405_11562.AdaptedOrthonormalFrameOn.ambientCov_b2_mem_range_of_divergence_eq`,
  `AdaptedOrthonormalFrameOn.mlieBracket_b2_mem_range_of_divergence_eq`,
  `AdaptedOrthonormalFrameOn.ambientCov_b2_and_mlieBracket_tangent_of_divergence_eq`:
  Corollary 4.6, proving tangency of `\overline{\nabla}_{b^3} u` and `[u, b^3]`
  along `M` when `f^* div(u) = div(v)`.

## Source correspondence

- `laplace.tex`, Section 3 (lines 258–261) and Section 4
  (lines 369–396 and 543–564, `\label{ehto}`, `\label{koro}`).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Metric Module Set TauCeti
  TauCeti.Manifold VectorField
open PaperLib.Geometry.Riemannian
open scoped ContDiff InnerProductSpace Manifold Matrix TauCeti Topology

noncomputable section

namespace Papers.arxiv_2405_11562

/-! ### 1. Orthogonal Projection onto `T_x M` and `1`-Form Pullback (`§3`) -/

namespace AdaptedOrthonormalFrameOn

section TangentProjection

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

/-- Orthogonal projection `π : T_{f x} M₀ → T_x M` expressed in the adapted orthonormal frame:
`π(w) = ⟪b^1(f x), w⟫ b_z^1(x) + ⟪b^2(f x), w⟫ b_z^2(x)`. -/
def tangentProj (x : M) (w : TangentSpace I₀ (f x)) : TangentSpace I x :=
  inner ℝ (F.b 0 (f x)) w • F.bz 0 x + inner ℝ (F.b 1 (f x)) w • F.bz 1 x

theorem tangentProj_def (x : M) (w : TangentSpace I₀ (f x)) :
    F.tangentProj x w =
      inner ℝ (F.b 0 (f x)) w • F.bz 0 x + inner ℝ (F.b 1 (f x)) w • F.bz 1 x := (rfl)

/-- Pushforward of `tangentProj` decomposes `w` into its tangential and normal components:
`df_x(π(w)) = w - ⟪b^3(f x), w⟫ b^3(f x)` for `x ∈ U`. -/
theorem mfderiv_tangentProj {x : M} (hx : x ∈ U) (w : TangentSpace I₀ (f x)) :
    mfderiv I I₀ f x (F.tangentProj x w) =
      w - inner ℝ (F.b 2 (f x)) w • F.b 2 (f x) := by
  have hy := F.mapsTo hx
  have hw := F.b_repr hy w
  rw [Fin.sum_univ_three] at hw
  rw [tangentProj_def, map_add, map_smul, map_smul, F.tangent_adapted x hx 0,
    F.tangent_adapted x hx 1]
  change inner ℝ (F.b 0 (f x)) w • F.b 0 (f x) + inner ℝ (F.b 1 (f x)) w • F.b 1 (f x) = _
  exact eq_sub_of_add_eq hw.symm

/-- Equivalence of `1`-form pullback and orthogonal projection (`f^* ♭ π(X) = f^* ♭ X`,
Section 3, line 260): if `Y` agrees with `df(π(X))` at `f x`, then
`(f^* Y^♭)_x = (f^* X^♭)_x`. -/
theorem mpullback_flatRough_tangentProj {x : M} (hx : x ∈ U)
    (X Y : Π y : M₀, TangentSpace I₀ y)
    (hY : Y (f x) = mfderiv I I₀ f x (F.tangentProj x (X (f x)))) :
    mpullback I I₀ f (flatForm I₀ Y) x = mpullback I I₀ f (flatForm I₀ X) x := by
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [TauCeti.mpullback_apply, TauCeti.mpullback_apply, flatForm_apply, flatForm_apply, hY,
    F.mfderiv_tangentProj hx, inner_sub_left, real_inner_smul_left, F.b2_inner_mfderiv hx,
    mul_zero, sub_zero]

end TangentProjection

/-! ### 2. Moving-Frame Divergence Formulas and Compatibility Condition (`§4`, `\label{ehto}`) -/

section FrameDivergence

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

private def ambientOrthonormalBasis {y : M₀} (hy : y ∈ U₀) :
    OrthonormalBasis (Fin 3) ℝ (TangentSpace I₀ y) :=
  (F.isLocalFrameOn_b.toBasisAt hy).toOrthonormalBasis (by
    rw [orthonormal_iff_ite]; intro i j; simpa using F.b_inner hy i j)

private theorem ambientOrthonormalBasis_apply {y : M₀} (hy : y ∈ U₀) (i : Fin 3) :
    F.ambientOrthonormalBasis hy i = F.b i y := by
  simp [ambientOrthonormalBasis]

private def intrinsicOrthonormalBasis {x : M} (hx : x ∈ U) :
    OrthonormalBasis (Fin 2) ℝ (TangentSpace I x) :=
  (F.isLocalFrameOn_bz.toBasisAt hx).toOrthonormalBasis (by
    rw [orthonormal_iff_ite]; intro i j; simpa using F.bz_inner hx i j)

private theorem intrinsicOrthonormalBasis_apply {x : M} (hx : x ∈ U) (i : Fin 2) :
    F.intrinsicOrthonormalBasis hx i = F.bz i x := by
  simp [intrinsicOrthonormalBasis]

section AmbientDivergence

variable [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun y : M₀ ↦ TangentSpace I₀ y)]

private theorem inner_ambientCov_b_eq_omega {y : M₀} (hy : y ∈ U₀) (i j k : Fin 3) :
    inner ℝ (leviCivitaConnection I₀ M₀ (F.b j) y (F.b k y)) (F.b i y) =
      F.omega i j y ![F.b k y] := by
  rw [real_inner_comm, F.omega_apply hy]; rfl

/-- Divergence of `b^1`: `div(b^1) = -(γ₂ + α₁)` on `U₀`. -/
theorem divergence_b0 {y : M₀} (hy : y ∈ U₀) :
    divergence I₀ (F.b 0) y = -(F.gamma 1 y + F.alpha 0 y) := by
  rw [divergence_eq_sum_inner I₀ (F.b 0) y (F.ambientOrthonormalBasis hy), Fin.sum_univ_three]
  simp only [F.ambientOrthonormalBasis_apply hy, F.inner_ambientCov_b_eq_omega hy]
  have h00 : F.omega 0 0 y ![F.b 0 y] = 0 := by rw [F.omega_diag hy 0]; rfl
  have h10 : F.omega 1 0 y ![F.b 1 y] = -F.gamma 1 y := by
    rw [F.omega_skew hy 1 0, ContinuousAlternatingMap.neg_apply, F.gamma_def]
  have h20 : F.omega 2 0 y ![F.b 2 y] = -F.alpha 0 y := by
    rw [F.omega_skew hy 2 0, ContinuousAlternatingMap.neg_apply, F.alpha_def 0]; rfl
  rw [h00, h10, h20]; ring

/-- Divergence of `b^2`: `div(b^2) = γ₁ - α₂` on `U₀`. -/
theorem divergence_b1 {y : M₀} (hy : y ∈ U₀) :
    divergence I₀ (F.b 1) y = F.gamma 0 y - F.alpha 1 y := by
  rw [divergence_eq_sum_inner I₀ (F.b 1) y (F.ambientOrthonormalBasis hy), Fin.sum_univ_three]
  simp only [F.ambientOrthonormalBasis_apply hy, F.inner_ambientCov_b_eq_omega hy]
  have h01 : F.omega 0 1 y ![F.b 0 y] = F.gamma 0 y := (F.gamma_def 0 y).symm
  have h11 : F.omega 1 1 y ![F.b 1 y] = 0 := by rw [F.omega_diag hy 1]; rfl
  have h21 : F.omega 2 1 y ![F.b 2 y] = -F.alpha 1 y := by
    rw [F.omega_skew hy 2 1, ContinuousAlternatingMap.neg_apply, F.alpha_def 1]; rfl
  rw [h01, h11, h21]; ring

/-- Divergence of `b^3`: `div(b^3) = -(t₁₁ + t₂₂)` on `U₀`. -/
theorem divergence_b2 {y : M₀} (hy : y ∈ U₀) :
    divergence I₀ (F.b 2) y = -(F.t₁₁ y + F.t₂₂ y) := by
  rw [divergence_eq_sum_inner I₀ (F.b 2) y (F.ambientOrthonormalBasis hy), Fin.sum_univ_three]
  simp only [F.ambientOrthonormalBasis_apply hy, F.inner_ambientCov_b_eq_omega hy]
  have h02 : F.omega 0 2 y ![F.b 0 y] = -F.t₁₁ y := by rw [F.t₁₁_def, neg_neg]
  have h12 : F.omega 1 2 y ![F.b 1 y] = -F.t₂₂ y := by rw [F.t₂₂_def, neg_neg]
  have h22 : F.omega 2 2 y ![F.b 2 y] = 0 := by rw [F.omega_diag hy 2]; rfl
  rw [h02, h12, h22]; ring

/-- Moving-frame expansion of the ambient divergence on `U₀` (Section 4, lines 373–383):
`div(u) = -(γ₂ + α₁) u^1 + (γ₁ - α₂) u^2 - (t₁₁ + t₂₂) u^3 + ∑_j b^j(u^j)`. -/
theorem divergence_frame_expansion {y : M₀} (hy : y ∈ U₀)
    {u : Π z : M₀, TangentSpace I₀ z} (hu : MDiffAt (T% u) y) :
    divergence I₀ u y =
      -(F.gamma 1 y + F.alpha 0 y) * inner ℝ (F.b 0 y) (u y) +
        (F.gamma 0 y - F.alpha 1 y) * inner ℝ (F.b 1 y) (u y) -
        (F.t₁₁ y + F.t₂₂ y) * inner ℝ (F.b 2 y) (u y) +
        ∑ j : Fin 3, mvfderiv I₀ (fun z ↦ inner ℝ (F.b j z) (u z)) y (F.b j y) := by
  have hterm (j : Fin 3) :
      inner ℝ (leviCivitaConnection I₀ M₀ u y (F.b j y)) (F.b j y) =
        mvfderiv I₀ (fun z ↦ inner ℝ (F.b j z) (u z)) y (F.b j y) -
          inner ℝ (leviCivitaConnection I₀ M₀ (F.b j) y (F.b j y)) (u y) := by
    have hm := (isMetricCompatible_leviCivitaConnection I₀).mvfderiv_inner_eq
      (F.b j) (F.b_mdifferentiableAt hy j) hu
    have hc := real_inner_comm (F.b j y) (leviCivitaConnection I₀ M₀ u y (F.b j y))
    linarith
  have hsum_cov : ∑ j : Fin 3, inner ℝ (leviCivitaConnection I₀ M₀ (F.b j) y (F.b j y)) (u y) =
      -∑ k : Fin 3, divergence I₀ (F.b k) y * inner ℝ (F.b k y) (u y) := by
    conv_lhs =>
      arg 2; ext j; rw [F.b_repr hy (u y), inner_sum]
    rw [Finset.sum_comm]
    simp only [real_inner_smul_right]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hdiv := divergence_eq_sum_inner I₀ (F.b k) y (F.ambientOrthonormalBasis hy)
    simp only [F.ambientOrthonormalBasis_apply hy] at hdiv
    rw [hdiv, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hskew : inner ℝ (leviCivitaConnection I₀ M₀ (F.b j) y (F.b j y)) (F.b k y) =
        -inner ℝ (leviCivitaConnection I₀ M₀ (F.b k) y (F.b j y)) (F.b j y) := by
      rw [F.inner_ambientCov_b_eq_omega hy, F.inner_ambientCov_b_eq_omega hy,
        F.omega_skew hy k j, ContinuousAlternatingMap.neg_apply]
    rw [hskew]; ring
  rw [divergence_eq_sum_inner I₀ u y (F.ambientOrthonormalBasis hy)]
  simp only [F.ambientOrthonormalBasis_apply hy, hterm, Finset.sum_sub_distrib, hsum_cov,
    Fin.sum_univ_three, F.divergence_b0 hy, F.divergence_b1 hy, F.divergence_b2 hy]
  ring

end AmbientDivergence

section IntrinsicAndCompatibility

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem inner_intrinsicCov_bz_eq_omegaz {x : M} (hx : x ∈ U) (i j k : Fin 2) :
    inner ℝ (leviCivitaConnection I M (F.bz j) x (F.bz k x)) (F.bz i x) =
      F.omegaz i j x ![F.bz k x] := by
  rw [real_inner_comm, F.omegaz_apply hx]; rfl

variable [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun y : M₀ ↦ TangentSpace I₀ y)]
  [I.Boundaryless] [T2Space M]

/-- Divergence of `b_z^1`: `div(b_z^1) = -γ₂` along `M`. -/
theorem divergence_bz0 {x : M} (hx : x ∈ U) (hf : IsIsometricImmersion I I₀ ∞ f) :
    divergence I (F.bz 0) x = -F.gamma 1 (f x) := by
  rw [divergence_eq_sum_inner I (F.bz 0) x (F.intrinsicOrthonormalBasis hx), Fin.sum_univ_two]
  simp only [F.intrinsicOrthonormalBasis_apply hx, F.inner_intrinsicCov_bz_eq_omegaz hx]
  have h00 : F.omegaz 0 0 x ![F.bz 0 x] = 0 := by rw [F.omegaz_diag hx 0]; rfl
  have h10 : F.omegaz 1 0 x ![F.bz 1 x] = -F.gamma 1 (f x) := by
    rw [F.omegaz_skew hx 1 0, ContinuousAlternatingMap.neg_apply,
      ← F.gamma_castSucc_eq_omegaz hx hf 1]
    rfl
  rw [h00, h10]; ring

/-- Divergence of `b_z^2`: `div(b_z^2) = γ₁` along `M`. -/
theorem divergence_bz1 {x : M} (hx : x ∈ U) (hf : IsIsometricImmersion I I₀ ∞ f) :
    divergence I (F.bz 1) x = F.gamma 0 (f x) := by
  rw [divergence_eq_sum_inner I (F.bz 1) x (F.intrinsicOrthonormalBasis hx), Fin.sum_univ_two]
  simp only [F.intrinsicOrthonormalBasis_apply hx, F.inner_intrinsicCov_bz_eq_omegaz hx]
  have h01 : F.omegaz 0 1 x ![F.bz 0 x] = F.gamma 0 (f x) :=
    (F.gamma_castSucc_eq_omegaz hx hf 0).symm
  have h11 : F.omegaz 1 1 x ![F.bz 1 x] = 0 := by rw [F.omegaz_diag hx 1]; rfl
  rw [h01, h11]; ring

/-- Moving-frame expansion of the intrinsic divergence on `U` (Section 4, lines 384–390):
`div(v) = -γ₂ v^1 + γ₁ v^2 + ∑_j b_z^j(v^j)`. -/
theorem divergence_intrinsic_frame_expansion {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) {v : Π z : M, TangentSpace I z}
    (hv : MDiffAt (T% v) x) :
    divergence I v x =
      -F.gamma 1 (f x) * inner ℝ (F.bz 0 x) (v x) +
        F.gamma 0 (f x) * inner ℝ (F.bz 1 x) (v x) +
        ∑ j : Fin 2, mvfderiv I (fun z ↦ inner ℝ (F.bz j z) (v z)) x (F.bz j x) := by
  have hterm (j : Fin 2) :
      inner ℝ (leviCivitaConnection I M v x (F.bz j x)) (F.bz j x) =
        mvfderiv I (fun z ↦ inner ℝ (F.bz j z) (v z)) x (F.bz j x) -
          inner ℝ (leviCivitaConnection I M (F.bz j) x (F.bz j x)) (v x) := by
    have hm := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
      (F.bz j) (F.bz_mdifferentiableAt hx j) hv
    have hc := real_inner_comm (F.bz j x) (leviCivitaConnection I M v x (F.bz j x))
    linarith
  have hsum_cov : ∑ j : Fin 2, inner ℝ (leviCivitaConnection I M (F.bz j) x (F.bz j x)) (v x) =
      -∑ k : Fin 2, divergence I (F.bz k) x * inner ℝ (F.bz k x) (v x) := by
    conv_lhs =>
      arg 2; ext j; rw [F.bz_repr hx (v x), inner_sum]
    rw [Finset.sum_comm]
    simp only [real_inner_smul_right]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hdiv := divergence_eq_sum_inner I (F.bz k) x (F.intrinsicOrthonormalBasis hx)
    simp only [F.intrinsicOrthonormalBasis_apply hx] at hdiv
    rw [hdiv, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hskew : inner ℝ (leviCivitaConnection I M (F.bz j) x (F.bz j x)) (F.bz k x) =
        -inner ℝ (leviCivitaConnection I M (F.bz k) x (F.bz j x)) (F.bz j x) := by
      rw [F.inner_intrinsicCov_bz_eq_omegaz hx, F.inner_intrinsicCov_bz_eq_omegaz hx,
        F.omegaz_skew hx k j, ContinuousAlternatingMap.neg_apply]
    rw [hskew]; ring
  rw [divergence_eq_sum_inner I v x (F.intrinsicOrthonormalBasis hx)]
  simp only [F.intrinsicOrthonormalBasis_apply hx, hterm, Finset.sum_sub_distrib, hsum_cov,
    Fin.sum_univ_two, F.divergence_bz0 hx hf, F.divergence_bz1 hx hf]
  ring

/-- **Divergence restriction defect** (`\label{ehto}`, Theorem 4.1): if `u` is tangent along `M`
with restriction `v` (`df(v) = u` on `U`), then `div(u)(f x) - div(v)(x) = ρ(u)(f x)`. -/
theorem divergence_sub_intrinsic_eq_rho {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f)
    {u : Π y : M₀, TangentSpace I₀ y} (hu : MDiffAt (T% u) (f x))
    {v : Π z : M, TangentSpace I z} (hv : MDiffAt (T% v) x)
    (hrel : ∀ z ∈ U, mfderiv I I₀ f z (v z) = u (f z)) :
    divergence I₀ u (f x) - divergence I v x = F.rho u (f x) := by
  have hy := F.mapsTo hx
  have hu3 : inner ℝ (F.b 2 (f x)) (u (f x)) = 0 := by
    rw [← hrel x hx, F.b2_inner_mfderiv hx]
  have hcomp_val (j : Fin 2) (z : M) (hz : z ∈ U) :
      inner ℝ (F.b j.castSucc (f z)) (u (f z)) = inner ℝ (F.bz j z) (v z) := by
    rw [← F.tangent_adapted z hz j, ← hrel z hz, hf.inner_mfderiv]
  have hderiv (j : Fin 2) :
      mvfderiv I₀ (fun y ↦ inner ℝ (F.b j.castSucc y) (u y)) (f x) (F.b j.castSucc (f x)) =
        mvfderiv I (fun z ↦ inner ℝ (F.bz j z) (v z)) x (F.bz j x) := by
    have hmd_amb : MDiffAt (fun y ↦ inner ℝ (F.b j.castSucc y) (u y)) (f x) :=
      MDifferentiableAt.inner_bundle (IB := I₀) (F := E₀)
        (E := fun y : M₀ ↦ TangentSpace I₀ y) (b := id)
        (F.b_mdifferentiableAt hy j.castSucc) hu
    have hev : ((fun y ↦ inner ℝ (F.b j.castSucc y) (u y)) ∘ f) =ᶠ[𝓝 x]
        fun z ↦ inner ℝ (F.bz j z) (v z) := by
      filter_upwards [F.isOpen_dom.mem_nhds hx] with z hz
      exact hcomp_val j z hz
    rw [← F.tangent_adapted x hx j,
      ← mvfderiv_comp_apply x hmd_amb (hf.mdifferentiableAt (by simp) x) (F.bz j x),
      hev.mvfderiv_eq]
  rw [F.divergence_frame_expansion hy hu, F.divergence_intrinsic_frame_expansion hx hf hv,
    Fin.sum_univ_three, Fin.sum_univ_two, F.rho_eq hy, hu3]
  have hd0 := hderiv 0
  have hd1 := hderiv 1
  have hc0 := hcomp_val 0 x hx
  have hc1 := hcomp_val 1 x hx
  have h0 : (0 : Fin 2).castSucc = (0 : Fin 3) := (rfl)
  have h1 : (1 : Fin 2).castSucc = (1 : Fin 3) := (rfl)
  rw [h0] at hd0 hc0
  rw [h1] at hd1 hc1
  rw [hd0, hd1, hc0, hc1]
  ring

/-- **Divergence compatibility characterization** (`\label{ehto}`): along `M`,
`div(u)(f x) = div(v)(x)` if and only if `b^3(u^3) = α₁ u^1 + α₂ u^2` at `f x`. -/
theorem divergence_eq_intrinsic_iff {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f)
    {u : Π y : M₀, TangentSpace I₀ y} (hu : MDiffAt (T% u) (f x))
    {v : Π z : M, TangentSpace I z} (hv : MDiffAt (T% v) x)
    (hrel : ∀ z ∈ U, mfderiv I I₀ f z (v z) = u (f z)) :
    divergence I₀ u (f x) = divergence I v x ↔
      mvfderiv I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) (f x) (F.b 2 (f x)) =
        F.alpha 0 (f x) * inner ℝ (F.b 0 (f x)) (u (f x)) +
          F.alpha 1 (f x) * inner ℝ (F.b 1 (f x)) (u (f x)) := by
  have hsub := F.divergence_sub_intrinsic_eq_rho hx hf hu hv hrel
  rw [F.rho_eq (F.mapsTo hx)] at hsub
  constructor <;> intro h <;> linarith

/-- **Corollary 4.6 (first part, `\label{koro}`, `laplace.tex`, lines 544–561)**: if `div(u)`
restricted to `M` equals `div(v)`, then `\overline{\nabla}_{b^3} u` is tangent to `M` at `f x`. -/
theorem ambientCov_b2_mem_range_of_divergence_eq {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f)
    {u : Π y : M₀, TangentSpace I₀ y} (hu : MDiffAt (T% u) (f x))
    {v : Π z : M, TangentSpace I z} (hv : MDiffAt (T% v) x)
    (hrel : ∀ z ∈ U, mfderiv I I₀ f z (v z) = u (f z))
    (hdiv : divergence I₀ u (f x) = divergence I v x) :
    leviCivitaConnection I₀ M₀ u (f x) (F.b 2 (f x)) ∈
      LinearMap.range (mfderiv I I₀ f x).toLinearMap := by
  have hy := F.mapsTo hx
  have hrho : F.rho u (f x) = 0 := by
    have hsub := F.divergence_sub_intrinsic_eq_rho hx hf hu hv hrel
    linarith
  have hu3 : inner ℝ (F.b 2 (f x)) (u (f x)) = 0 := by
    rw [← hrel x hx, F.b2_inner_mfderiv hx]
  have hb0 : F.b 0 (f x) = mfderiv I I₀ f x (F.bz 0 x) := (F.tangent_adapted x hx 0).symm
  have hb1 : F.b 1 (f x) = mfderiv I I₀ f x (F.bz 1 x) := (F.tangent_adapted x hx 1).symm
  rw [F.ambientCov_b2_eq hy hu, F.q_def, hu3, hrho, zero_smul, zero_smul, add_zero, add_zero]
  refine ⟨(mvfderiv I₀ (fun z ↦ inner ℝ (F.b 0 z) (u z)) (f x) (F.b 2 (f x)) +
      F.gamma 2 (f x) * inner ℝ (F.b 1 (f x)) (u (f x))) • F.bz 0 x +
    (mvfderiv I₀ (fun z ↦ inner ℝ (F.b 1 z) (u z)) (f x) (F.b 2 (f x)) -
      F.gamma 2 (f x) * inner ℝ (F.b 0 (f x)) (u (f x))) • F.bz 1 x, ?_⟩
  change mfderiv I I₀ f x _ = _
  simp only [map_add, map_smul, ← hb0, ← hb1]
  module

/-- **Corollary 4.6 (second part, `\label{koro}`, `laplace.tex`, lines 544–562)**: if `div(u)`
restricted to `M` equals `div(v)`, then `[u, b^3]` is tangent to `M` at `f x`. -/
theorem mlieBracket_b2_mem_range_of_divergence_eq
    {x : M} (hx : x ∈ U) (hf : IsIsometricImmersion I I₀ ∞ f)
    {u : Π y : M₀, TangentSpace I₀ y} (hu : MDiffAt (T% u) (f x))
    {v : Π z : M, TangentSpace I z} (hv : MDiffAt (T% v) x)
    (hrel : ∀ z ∈ U, mfderiv I I₀ f z (v z) = u (f z))
    (hdiv : divergence I₀ u (f x) = divergence I v x) :
    mlieBracket I₀ u (F.b 2) (f x) ∈ LinearMap.range (mfderiv I I₀ f x).toLinearMap := by
  have hy := F.mapsTo hx
  have htor := (leviCivitaConnection I₀ M₀).torsion_apply hu (F.b_mdifferentiableAt hy 2)
  rw [torsion_leviCivitaConnection_eq_zero I₀] at htor
  simp only [Pi.zero_apply, zero_apply] at htor
  have hbr : mlieBracket I₀ u (F.b 2) (f x) =
      leviCivitaConnection I₀ M₀ (F.b 2) (f x) (u (f x)) -
        leviCivitaConnection I₀ M₀ u (f x) (F.b 2 (f x)) :=
    (sub_eq_zero.mp htor.symm).symm
  have hcov_u := F.ambientCov_b2_mem_range_of_divergence_eq hx hf hu hv hrel hdiv
  have hw : leviCivitaConnection I₀ M₀ (F.b 2) (f x) (u (f x)) ∈
      LinearMap.range (mfderiv I I₀ f x).toLinearMap := by
    rw [← hrel x hx, F.weingarten_eq_neg_mfderiv_shapeOp hx hf (v x), ← map_neg]
    exact LinearMap.mem_range_self _ _
  rw [hbr]
  exact Submodule.sub_mem _ hw hcov_u

/-- **Corollary 4.6 (`\label{koro}`, combined statement)**: when `div(u)(f x) = div(v)(x)`, both
`\overline{\nabla}_{b^3} u` and `[u, b^3]` are tangent to `M` (equivalently orthogonal to `b^3`)
at `f x`. -/
theorem ambientCov_b2_and_mlieBracket_tangent_of_divergence_eq
    {x : M} (hx : x ∈ U) (hf : IsIsometricImmersion I I₀ ∞ f)
    {u : Π y : M₀, TangentSpace I₀ y} (hu : MDiffAt (T% u) (f x))
    {v : Π z : M, TangentSpace I z} (hv : MDiffAt (T% v) x)
    (hrel : ∀ z ∈ U, mfderiv I I₀ f z (v z) = u (f z))
    (hdiv : divergence I₀ u (f x) = divergence I v x) :
    leviCivitaConnection I₀ M₀ u (f x) (F.b 2 (f x)) ∈
        LinearMap.range (mfderiv I I₀ f x).toLinearMap ∧
      mlieBracket I₀ u (F.b 2) (f x) ∈
        LinearMap.range (mfderiv I I₀ f x).toLinearMap ∧
      inner ℝ (F.b 2 (f x)) (leviCivitaConnection I₀ M₀ u (f x) (F.b 2 (f x))) = 0 ∧
      inner ℝ (F.b 2 (f x)) (mlieBracket I₀ u (F.b 2) (f x)) = 0 := by
  have hc := F.ambientCov_b2_mem_range_of_divergence_eq hx hf hu hv hrel hdiv
  have hb := F.mlieBracket_b2_mem_range_of_divergence_eq hx hf hu hv hrel hdiv
  rcases hc with ⟨w₁, hw₁⟩
  rcases hb with ⟨w₂, hw₂⟩
  refine ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩, ?_, ?_⟩
  · rw [← hw₁]; exact F.b2_inner_mfderiv hx w₁
  · rw [← hw₂]; exact F.b2_inner_mfderiv hx w₂

end IntrinsicAndCompatibility

end FrameDivergence

end AdaptedOrthonormalFrameOn

end Papers.arxiv_2405_11562
