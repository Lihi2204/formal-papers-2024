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

public import Papers.arxiv_2405_11562.SurfaceVorticity.Basic

import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Tangential Curl Components and `±γ₃`-Adjusted Normal-Derivative PDE System

Formalization (in Lean under standard Lean axioms) of the tangential components of the ambient
vorticity `curl3D` along an isometrically immersed surface in an adapted orthonormal moving frame,
the `±γ₃`-adjusted normal-derivative characterization of `\mathrm{curl}(u) = \mathrm{rot}(v) b^3`
(and simultaneous curl and divergence compatibility), and the `γ₃ = 0` specializations matching
`\label{laajennus}`, from Section 4 of Jukka Tuomela, *"On the restriction of various Laplace
operators on submanifolds"* (`arXiv:2405.11562v1`).

## Main declarations

- `Papers.«arxiv-2405.11562».AdaptedOrthonormalFrameOn.inner_curl3D_b0_eq`,
  `Papers.«arxiv-2405.11562».AdaptedOrthonormalFrameOn.inner_curl3D_b1_eq`: tangential curl
  expansions `⟪\mathrm{curl}(u), b^1⟫ = (t₁₂ + γ₃) u^1 + t₂₂ u^2 - b^3(u^2)` and
  `⟪\mathrm{curl}(u), b^2⟫ = -t₁₁ u^1 - (t₁₂ - γ₃) u^2 + b^3(u^1)` along `M`.
- `Papers.«arxiv-2405.11562».AdaptedOrthonormalFrameOn.curl3D_eq_rot2D_smul_b2_iff`,
  `AdaptedOrthonormalFrameOn.curl3D_eq_rot2D_smul_b2_iff_of_gamma_two_eq_zero`: `±γ₃`-adjusted and
  `γ₃ = 0` characterizations of `\mathrm{curl}(u)(f x) = \mathrm{rot}(v)(x) b^3(f x)`.
- `Papers.«arxiv-2405.11562».AdaptedOrthonormalFrameOn.curl3D_and_divergence_eq_iff`,
  `AdaptedOrthonormalFrameOn.curl3D_and_divergence_eq_iff_of_gamma_two_eq_zero`: full `3`-equation
  normal-derivative PDE system (`\label{laajennus}`) for simultaneous curl and divergence
  compatibility.

## Source correspondence

- `laplace.tex`, Section 4 (lines 482–525, `\label{laajennus}`).

## Formalization notes

- Section 4, proof of Theorem 4.5 (`laplace.tex`, lines 512–525, `\label{laajennus}`,
  `arXiv:2405.11562v1`): omits the `ω₁₂(b³) = γ₃` contributions from `θ¹ ∧ ω₁₂ ∧ θ²` and
  `θ² ∧ ω₁₂ ∧ θ¹` when evaluating `θ¹ ∧ d(u^♭)` and `θ² ∧ d(u^♭)` on `(b¹, b², b³)`. Including
  `γ₃` yields `g₀(\mathrm{curl}(u), b¹) = (t₁₂ + γ₃) u¹ + t₂₂ u² - b³(u²)` and
  `g₀(\mathrm{curl}(u), b²) = -t₁₁ u¹ - (t₁₂ - γ₃) u² + b³(u¹)` (witnessed by
  `twistedPlane_curl3D_counterexample` in `Papers.«arxiv-2405.11562».SurfaceVorticity`).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Metric Module Set TauCeti
  TauCeti.Manifold VectorField
open PaperLib.Geometry.Riemannian
open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace TauCeti Topology

noncomputable section

namespace Papers.arxiv_2405_11562

namespace AdaptedOrthonormalFrameOn

section TangentialCurl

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

private lemma mvfderiv_inner_b2_along_surface_eq_zero
    {x : M} (hx : x ∈ U) (hf : IsIsometricImmersion I I₀ ∞ f)
    {u : Π y : M₀, TangentSpace I₀ y} (hu : MDiffAt (T% u) (f x))
    {v : Π z : M, TangentSpace I z}
    (hrel : ∀ z ∈ U, mfderiv I I₀ f z (v z) = u (f z)) (j : Fin 2) :
    mvfderiv I₀ (fun y ↦ inner ℝ (F.b 2 y) (u y)) (f x) (F.b j.castSucc (f x)) = 0 := by
  have hy := F.mapsTo hx
  have hmd_amb : MDiffAt (fun y ↦ inner ℝ (F.b 2 y) (u y)) (f x) :=
    MDifferentiableAt.inner_bundle (IB := I₀) (F := E₀)
      (E := fun y : M₀ ↦ TangentSpace I₀ y) (b := id) (F.b_mdifferentiableAt hy 2) hu
  have hev : ((fun y ↦ inner ℝ (F.b 2 y) (u y)) ∘ f) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [F.isOpen_dom.mem_nhds hx] with z hz
    dsimp only [Function.comp_apply]
    rw [← hrel z hz, F.b2_inner_mfderiv hz]
  rw [← F.tangent_adapted x hx j,
    ← mvfderiv_comp_apply x hmd_amb (hf.mdifferentiableAt (by simp) x) (F.bz j x),
    hev.mvfderiv_eq, mvfderiv_const, zero_apply]

/-- First tangential component of `\mathrm{curl}(u)` along `M`:
`⟪\mathrm{curl}(u)(f x), b^1(f x)⟫ = (t₁₂ + γ₃) u^1 + t₂₂ u^2 - b^3(u^2)`. -/
theorem inner_curl3D_b0_eq
    (o₀ : Manifold.Orientation I₀ M₀ (Fin 3)) {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f)
    (ho₀ : riemannianVolumeForm o₀ (f x) = F.ambientVol (f x))
    {u : Π y : M₀, TangentSpace I₀ y} (hu : CMDiffAt ∞ (T% u) (f x))
    {v : Π z : M, TangentSpace I z} (hrel : ∀ z ∈ U, mfderiv I I₀ f z (v z) = u (f z)) :
    inner ℝ (curl3D o₀ u (f x)) (F.b 0 (f x)) =
      (F.t₁₂ (f x) + F.gamma 2 (f x)) * inner ℝ (F.b 0 (f x)) (u (f x)) +
        F.t₂₂ (f x) * inner ℝ (F.b 1 (f x)) (u (f x)) -
        mvfderiv I₀ (fun y ↦ inner ℝ (F.b 1 y) (u y)) (f x) (F.b 2 (f x)) := by
  let _ : IsManifold I₀ 2 M₀ := IsManifold.of_le (n := ∞) (by norm_num)
  have hy := F.mapsTo hx
  have hu_md : MDiffAt (T% u) (f x) := hu.mdifferentiableAt (by simp)
  rw [← F.inner_curl3D_b_eq_wedge o₀ hy ho₀ u 0, wedge_one_two_apply,
    F.theta_apply_b hy 0 0, F.theta_apply_b hy 0 1, F.theta_apply_b hy 0 2]
  simp only [↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    one_mul, zero_mul, sub_zero, add_zero]
  have hd := mextDeriv_oneForm_apply ((contMDiffAt_flatForm hu).mdifferentiableAt (by simp))
    (F.b_mdifferentiableAt hy 1) (F.b_mdifferentiableAt hy 2)
  have hf1 : (fun p ↦ flatForm I₀ u p ![F.b 2 p]) = fun p ↦ inner ℝ (F.b 2 p) (u p) :=
    funext fun p ↦ by rw [flatForm_apply, Matrix.cons_val_zero, real_inner_comm]
  have hf2 : (fun p ↦ flatForm I₀ u p ![F.b 1 p]) = fun p ↦ inner ℝ (F.b 1 p) (u p) :=
    funext fun p ↦ by rw [flatForm_apply, Matrix.cons_val_zero, real_inner_comm]
  have hb1_u3 : mvfderiv I₀ (fun y ↦ inner ℝ (F.b 2 y) (u y)) (f x) (F.b 1 (f x)) = 0 :=
    F.mvfderiv_inner_b2_along_surface_eq_zero hx hf hu_md hrel 1
  have htor := ((leviCivitaConnection I₀ M₀).torsion_eq_zero_iff.mp
    (torsion_leviCivitaConnection_eq_zero I₀))
    (F.b_mdifferentiableAt hy 1) (F.b_mdifferentiableAt hy 2)
  have hbr : mlieBracket I₀ (F.b 1) (F.b 2) (f x) =
      leviCivitaConnection I₀ M₀ (F.b 2) (f x) (F.b 1 (f x)) -
        leviCivitaConnection I₀ M₀ (F.b 1) (f x) (F.b 2 (f x)) := htor.symm
  have hu3 : inner ℝ (u (f x)) (F.b 2 (f x)) = 0 := by
    rw [real_inner_comm, ← hrel x hx, F.b2_inner_mfderiv hx]
  rw [hd, hf1, hf2, hb1_u3, zero_sub, flatForm_apply, Matrix.cons_val_zero, hbr,
    F.ambientCov_b_eq_sum hy 2 (F.b 1 (f x)), F.ambientCov_b_eq_sum hy 1 (F.b 2 (f x)),
    Fin.sum_univ_three, Fin.sum_univ_three]
  have h02_1 : F.omega 0 2 (f x) ![F.b 1 (f x)] = -F.t₁₂ (f x) := by rw [F.t₁₂_def, neg_neg]
  have h12_1 : F.omega 1 2 (f x) ![F.b 1 (f x)] = -F.t₂₂ (f x) := by rw [F.t₂₂_def, neg_neg]
  have h22_1 : F.omega 2 2 (f x) ![F.b 1 (f x)] = 0 := by rw [F.omega_diag hy 2]; rfl
  have h01_2 : F.omega 0 1 (f x) ![F.b 2 (f x)] = F.gamma 2 (f x) := (F.gamma_def 2 (f x)).symm
  have h11_2 : F.omega 1 1 (f x) ![F.b 2 (f x)] = 0 := by rw [F.omega_diag hy 1]; rfl
  have h21_2 : F.omega 2 1 (f x) ![F.b 2 (f x)] = -F.alpha 1 (f x) := by
    rw [F.omega_skew hy 2 1, ContinuousAlternatingMap.neg_apply, F.alpha_def 1]; rfl
  rw [h02_1, h12_1, h22_1, h01_2, h11_2, h21_2]
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right, hu3]
  rw [real_inner_comm (F.b 0 (f x)) (u (f x)), real_inner_comm (F.b 1 (f x)) (u (f x))]
  ring

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [I.Boundaryless] [T2Space M]

/-- Second tangential component of `\mathrm{curl}(u)` along `M`:
`⟪\mathrm{curl}(u)(f x), b^2(f x)⟫ = -t₁₁ u^1 - (t₁₂ - γ₃) u^2 + b^3(u^1)`. -/
theorem inner_curl3D_b1_eq
    (o₀ : Manifold.Orientation I₀ M₀ (Fin 3)) {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f)
    (ho₀ : riemannianVolumeForm o₀ (f x) = F.ambientVol (f x))
    {u : Π y : M₀, TangentSpace I₀ y} (hu : CMDiffAt ∞ (T% u) (f x))
    {v : Π z : M, TangentSpace I z} (hrel : ∀ z ∈ U, mfderiv I I₀ f z (v z) = u (f z)) :
    inner ℝ (curl3D o₀ u (f x)) (F.b 1 (f x)) =
      -F.t₁₁ (f x) * inner ℝ (F.b 0 (f x)) (u (f x)) -
        (F.t₁₂ (f x) - F.gamma 2 (f x)) * inner ℝ (F.b 1 (f x)) (u (f x)) +
        mvfderiv I₀ (fun y ↦ inner ℝ (F.b 0 y) (u y)) (f x) (F.b 2 (f x)) := by
  let _ : IsManifold I₀ 2 M₀ := IsManifold.of_le (n := ∞) (by norm_num)
  have hy := F.mapsTo hx
  have hu_md : MDiffAt (T% u) (f x) := hu.mdifferentiableAt (by simp)
  rw [← F.inner_curl3D_b_eq_wedge o₀ hy ho₀ u 1, wedge_one_two_apply,
    F.theta_apply_b hy 1 0, F.theta_apply_b hy 1 1, F.theta_apply_b hy 1 2]
  simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
    one_mul, zero_mul, zero_sub, add_zero]
  have hd := mextDeriv_oneForm_apply ((contMDiffAt_flatForm hu).mdifferentiableAt (by simp))
    (F.b_mdifferentiableAt hy 0) (F.b_mdifferentiableAt hy 2)
  have hf1 : (fun p ↦ flatForm I₀ u p ![F.b 2 p]) = fun p ↦ inner ℝ (F.b 2 p) (u p) :=
    funext fun p ↦ by rw [flatForm_apply, Matrix.cons_val_zero, real_inner_comm]
  have hf2 : (fun p ↦ flatForm I₀ u p ![F.b 0 p]) = fun p ↦ inner ℝ (F.b 0 p) (u p) :=
    funext fun p ↦ by rw [flatForm_apply, Matrix.cons_val_zero, real_inner_comm]
  have hb0_u3 : mvfderiv I₀ (fun y ↦ inner ℝ (F.b 2 y) (u y)) (f x) (F.b 0 (f x)) = 0 :=
    F.mvfderiv_inner_b2_along_surface_eq_zero hx hf hu_md hrel 0
  have htor := ((leviCivitaConnection I₀ M₀).torsion_eq_zero_iff.mp
    (torsion_leviCivitaConnection_eq_zero I₀))
    (F.b_mdifferentiableAt hy 0) (F.b_mdifferentiableAt hy 2)
  have hbr : mlieBracket I₀ (F.b 0) (F.b 2) (f x) =
      leviCivitaConnection I₀ M₀ (F.b 2) (f x) (F.b 0 (f x)) -
        leviCivitaConnection I₀ M₀ (F.b 0) (f x) (F.b 2 (f x)) := htor.symm
  have hu3 : inner ℝ (u (f x)) (F.b 2 (f x)) = 0 := by
    rw [real_inner_comm, ← hrel x hx, F.b2_inner_mfderiv hx]
  rw [hd, hf1, hf2, hb0_u3, zero_sub, flatForm_apply, Matrix.cons_val_zero, hbr,
    F.ambientCov_b_eq_sum hy 2 (F.b 0 (f x)), F.ambientCov_b_eq_sum hy 0 (F.b 2 (f x)),
    Fin.sum_univ_three, Fin.sum_univ_three]
  have h02_0 : F.omega 0 2 (f x) ![F.b 0 (f x)] = -F.t₁₁ (f x) := by rw [F.t₁₁_def, neg_neg]
  have h12_0 : F.omega 1 2 (f x) ![F.b 0 (f x)] = -F.t₁₂ (f x) := by
    rw [F.t₁₂_eq_t₂₁ hx hf, F.t₂₁_def, neg_neg]
  have h22_0 : F.omega 2 2 (f x) ![F.b 0 (f x)] = 0 := by rw [F.omega_diag hy 2]; rfl
  have h00_2 : F.omega 0 0 (f x) ![F.b 2 (f x)] = 0 := by rw [F.omega_diag hy 0]; rfl
  have h10_2 : F.omega 1 0 (f x) ![F.b 2 (f x)] = -F.gamma 2 (f x) := by
    rw [F.omega_skew hy 1 0, ContinuousAlternatingMap.neg_apply, F.gamma_def]
  have h20_2 : F.omega 2 0 (f x) ![F.b 2 (f x)] = -F.alpha 0 (f x) := by
    rw [F.omega_skew hy 2 0, ContinuousAlternatingMap.neg_apply, F.alpha_def 0]; rfl
  rw [h02_0, h12_0, h22_0, h00_2, h10_2, h20_2]
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right, hu3]
  rw [real_inner_comm (F.b 0 (f x)) (u (f x)), real_inner_comm (F.b 1 (f x)) (u (f x))]
  ring

/-- Characterization of `\mathrm{curl}(u)(f x) = \mathrm{rot}(v)(x) b^3(f x)` along `M` via the
`±γ₃`-adjusted normal-derivative equations for `u^1` and `u^2`. -/
theorem curl3D_eq_rot2D_smul_b2_iff
    (o : Manifold.Orientation I M (Fin 2)) (o₀ : Manifold.Orientation I₀ M₀ (Fin 3))
    {x : M} (hx : x ∈ U) (hf : IsIsometricImmersion I I₀ ∞ f)
    (ho : riemannianVolumeForm o x = F.surfVol x)
    (ho₀ : riemannianVolumeForm o₀ (f x) = F.ambientVol (f x))
    {u : Π y : M₀, TangentSpace I₀ y} (hu : CMDiffAt ∞ (T% u) (f x))
    {v : Π z : M, TangentSpace I z} (hrel : ∀ z ∈ U, mfderiv I I₀ f z (v z) = u (f z)) :
    curl3D o₀ u (f x) = rot2D o v x • F.b 2 (f x) ↔
      mvfderiv I₀ (fun y ↦ inner ℝ (F.b 0 y) (u y)) (f x) (F.b 2 (f x)) =
          F.t₁₁ (f x) * inner ℝ (F.b 0 (f x)) (u (f x)) +
            (F.t₁₂ (f x) - F.gamma 2 (f x)) * inner ℝ (F.b 1 (f x)) (u (f x)) ∧
        mvfderiv I₀ (fun y ↦ inner ℝ (F.b 1 y) (u y)) (f x) (F.b 2 (f x)) =
          (F.t₁₂ (f x) + F.gamma 2 (f x)) * inner ℝ (F.b 0 (f x)) (u (f x)) +
            F.t₂₂ (f x) * inner ℝ (F.b 1 (f x)) (u (f x)) := by
  have hy := F.mapsTo hx
  have hc0 := F.inner_curl3D_b0_eq o₀ hx hf ho₀ hu hrel
  have hc1 := F.inner_curl3D_b1_eq o₀ hx hf ho₀ hu hrel
  have hc2 := F.inner_curl3D_b2_eq_rot2D o o₀ hx hf ho ho₀ hu hrel
  constructor
  · intro h
    have h0 : inner ℝ (curl3D o₀ u (f x)) (F.b 0 (f x)) = 0 := by
      rw [h, real_inner_smul_left, F.b_inner hy 2 0]; simp
    have h1 : inner ℝ (curl3D o₀ u (f x)) (F.b 1 (f x)) = 0 := by
      rw [h, real_inner_smul_left, F.b_inner hy 2 1]; simp
    rw [h0] at hc0; rw [h1] at hc1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨heq0, heq1⟩
    rw [F.b_repr hy (curl3D o₀ u (f x)), Fin.sum_univ_three]
    rw [real_inner_comm (curl3D o₀ u (f x)) (F.b 0 (f x)), hc0,
      real_inner_comm (curl3D o₀ u (f x)) (F.b 1 (f x)), hc1,
      real_inner_comm (curl3D o₀ u (f x)) (F.b 2 (f x)), hc2]
    have h0 : (F.t₁₂ (f x) + F.gamma 2 (f x)) * inner ℝ (F.b 0 (f x)) (u (f x)) +
        F.t₂₂ (f x) * inner ℝ (F.b 1 (f x)) (u (f x)) -
        mvfderiv I₀ (fun y ↦ inner ℝ (F.b 1 y) (u y)) (f x) (F.b 2 (f x)) = 0 := by linarith
    have h1 : -F.t₁₁ (f x) * inner ℝ (F.b 0 (f x)) (u (f x)) -
        (F.t₁₂ (f x) - F.gamma 2 (f x)) * inner ℝ (F.b 1 (f x)) (u (f x)) +
        mvfderiv I₀ (fun y ↦ inner ℝ (F.b 0 y) (u y)) (f x) (F.b 2 (f x)) = 0 := by linarith
    rw [h0, h1, zero_smul, zero_smul, add_zero, zero_add]

/-- When `γ₃(f x) = 0`, `\mathrm{curl}(u)(f x) = \mathrm{rot}(v)(x) b^3(f x)` is equivalent to
`b^3(u^1) = t₁₁ u^1 + t₁₂ u^2` and `b^3(u^2) = t₁₂ u^1 + t₂₂ u^2`. -/
theorem curl3D_eq_rot2D_smul_b2_iff_of_gamma_two_eq_zero
    (o : Manifold.Orientation I M (Fin 2)) (o₀ : Manifold.Orientation I₀ M₀ (Fin 3))
    {x : M} (hx : x ∈ U) (hf : IsIsometricImmersion I I₀ ∞ f)
    (ho : riemannianVolumeForm o x = F.surfVol x)
    (ho₀ : riemannianVolumeForm o₀ (f x) = F.ambientVol (f x))
    (hγ : F.gamma 2 (f x) = 0)
    {u : Π y : M₀, TangentSpace I₀ y} (hu : CMDiffAt ∞ (T% u) (f x))
    {v : Π z : M, TangentSpace I z} (hrel : ∀ z ∈ U, mfderiv I I₀ f z (v z) = u (f z)) :
    curl3D o₀ u (f x) = rot2D o v x • F.b 2 (f x) ↔
      mvfderiv I₀ (fun y ↦ inner ℝ (F.b 0 y) (u y)) (f x) (F.b 2 (f x)) =
          F.t₁₁ (f x) * inner ℝ (F.b 0 (f x)) (u (f x)) +
            F.t₁₂ (f x) * inner ℝ (F.b 1 (f x)) (u (f x)) ∧
        mvfderiv I₀ (fun y ↦ inner ℝ (F.b 1 y) (u y)) (f x) (F.b 2 (f x)) =
          F.t₁₂ (f x) * inner ℝ (F.b 0 (f x)) (u (f x)) +
            F.t₂₂ (f x) * inner ℝ (F.b 1 (f x)) (u (f x)) := by
  rw [F.curl3D_eq_rot2D_smul_b2_iff o o₀ hx hf ho ho₀ hu hrel, hγ, sub_zero, add_zero]

/-- Full `3`-equation normal-derivative characterization of simultaneous curl and divergence
compatibility (`\mathrm{curl}(u)(f x) = \mathrm{rot}(v)(x) b^3(f x)` and
`\mathrm{div}(u)(f x) = \mathrm{div}(v)(x)`). -/
theorem curl3D_and_divergence_eq_iff
    (o : Manifold.Orientation I M (Fin 2)) (o₀ : Manifold.Orientation I₀ M₀ (Fin 3))
    {x : M} (hx : x ∈ U) (hf : IsIsometricImmersion I I₀ ∞ f)
    (ho : riemannianVolumeForm o x = F.surfVol x)
    (ho₀ : riemannianVolumeForm o₀ (f x) = F.ambientVol (f x))
    {u : Π y : M₀, TangentSpace I₀ y} (hu : CMDiffAt ∞ (T% u) (f x))
    {v : Π z : M, TangentSpace I z} (hv : MDiffAt (T% v) x)
    (hrel : ∀ z ∈ U, mfderiv I I₀ f z (v z) = u (f z)) :
    (curl3D o₀ u (f x) = rot2D o v x • F.b 2 (f x) ∧
        divergence I₀ u (f x) = divergence I v x) ↔
      mvfderiv I₀ (fun y ↦ inner ℝ (F.b 0 y) (u y)) (f x) (F.b 2 (f x)) =
          F.t₁₁ (f x) * inner ℝ (F.b 0 (f x)) (u (f x)) +
            (F.t₁₂ (f x) - F.gamma 2 (f x)) * inner ℝ (F.b 1 (f x)) (u (f x)) ∧
        mvfderiv I₀ (fun y ↦ inner ℝ (F.b 1 y) (u y)) (f x) (F.b 2 (f x)) =
          (F.t₁₂ (f x) + F.gamma 2 (f x)) * inner ℝ (F.b 0 (f x)) (u (f x)) +
            F.t₂₂ (f x) * inner ℝ (F.b 1 (f x)) (u (f x)) ∧
        mvfderiv I₀ (fun y ↦ inner ℝ (F.b 2 y) (u y)) (f x) (F.b 2 (f x)) =
          F.alpha 0 (f x) * inner ℝ (F.b 0 (f x)) (u (f x)) +
            F.alpha 1 (f x) * inner ℝ (F.b 1 (f x)) (u (f x)) := by
  rw [F.curl3D_eq_rot2D_smul_b2_iff o o₀ hx hf ho ho₀ hu hrel,
    F.divergence_eq_intrinsic_iff hx hf (hu.mdifferentiableAt (by simp)) hv hrel, and_assoc]

/-- When `γ₃(f x) = 0`, simultaneous curl and divergence compatibility reduces to the unadjusted
system `b^3(u^1) = t₁₁ u^1 + t₁₂ u^2`, `b^3(u^2) = t₁₂ u^1 + t₂₂ u^2`, and
`b^3(u^3) = α₁ u^1 + α₂ u^2`. -/
theorem curl3D_and_divergence_eq_iff_of_gamma_two_eq_zero
    (o : Manifold.Orientation I M (Fin 2)) (o₀ : Manifold.Orientation I₀ M₀ (Fin 3))
    {x : M} (hx : x ∈ U) (hf : IsIsometricImmersion I I₀ ∞ f)
    (ho : riemannianVolumeForm o x = F.surfVol x)
    (ho₀ : riemannianVolumeForm o₀ (f x) = F.ambientVol (f x))
    (hγ : F.gamma 2 (f x) = 0)
    {u : Π y : M₀, TangentSpace I₀ y} (hu : CMDiffAt ∞ (T% u) (f x))
    {v : Π z : M, TangentSpace I z} (hv : MDiffAt (T% v) x)
    (hrel : ∀ z ∈ U, mfderiv I I₀ f z (v z) = u (f z)) :
    (curl3D o₀ u (f x) = rot2D o v x • F.b 2 (f x) ∧
        divergence I₀ u (f x) = divergence I v x) ↔
      mvfderiv I₀ (fun y ↦ inner ℝ (F.b 0 y) (u y)) (f x) (F.b 2 (f x)) =
          F.t₁₁ (f x) * inner ℝ (F.b 0 (f x)) (u (f x)) +
            F.t₁₂ (f x) * inner ℝ (F.b 1 (f x)) (u (f x)) ∧
        mvfderiv I₀ (fun y ↦ inner ℝ (F.b 1 y) (u y)) (f x) (F.b 2 (f x)) =
          F.t₁₂ (f x) * inner ℝ (F.b 0 (f x)) (u (f x)) +
            F.t₂₂ (f x) * inner ℝ (F.b 1 (f x)) (u (f x)) ∧
        mvfderiv I₀ (fun y ↦ inner ℝ (F.b 2 y) (u y)) (f x) (F.b 2 (f x)) =
          F.alpha 0 (f x) * inner ℝ (F.b 0 (f x)) (u (f x)) +
            F.alpha 1 (f x) * inner ℝ (F.b 1 (f x)) (u (f x)) := by
  rw [F.curl3D_and_divergence_eq_iff o o₀ hx hf ho ho₀ hu hv hrel, hγ, sub_zero, add_zero]

end TangentialCurl

end AdaptedOrthonormalFrameOn

end Papers.arxiv_2405_11562
