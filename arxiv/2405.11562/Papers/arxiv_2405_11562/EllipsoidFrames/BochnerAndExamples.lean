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
public import Papers.arxiv_2405_11562.DiffusionOperators.Identities
public import Papers.arxiv_2405_11562.EllipsoidFrames.DivAndCurlExamples

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace

/-!
# Biaxial Ellipsoid Bochner Coefficients, Erratum Witness, and Unit Sphere Comparison

Formalization (in Lean under standard Lean axioms) of the biaxial ellipsoid Bochner calculations,
`c_j - d_j` erratum witness, and unit sphere comparison from Sections 3–5 of Jukka Tuomela, *"On
the restriction of various Laplace operators on submanifolds"* (`arXiv:2405.11562v1`), also
re-exporting the Section 3 leading symbol of `c_j` and Section 4 divergence-free and decoupled curl
examples from `Papers.arxiv_2405_11562.EllipsoidFrames.DivAndCurlExamples`:

1. **Section 3 leading symbol of `c_j` (`EllipsoidFrames.DivAndCurlExamples`, `laplace.tex`,
   lines 316–322)**: `ellipsoid_principalSymbol_c_eq`, `ellipsoid_hessian_sum_eq_principalSymbol`,
   and `ellipsoid_c_testFunction_principalSymbol`.
2. **Section 3 `c_j, d_j, e_j`, `\hat v = Δ_B v + κ v`, and `c_j - d_j` erratum** (`laplace.tex`,
   lines 324–350): `ellipsoid_vhat_eq_bochner_add_kappa`, `ellipsoid_c_sub_d_eq`,
   `ellipsoid_d_u3_coeff_eq`, and the `a = 1` unit-sphere counterexample
   `ellipsoid_c_sub_d_sphere_counterexample`.
3. **Section 4 divergence-free and decoupled curl examples** (`EllipsoidFrames.DivAndCurlExamples`,
   `laplace.tex`, lines 425–431, 530–538): `ellipsoid_divFree_surface_example`,
   `ellipsoid_divFree_ambient_pde`, and `ellipsoid_curl_decoupled_pde`.
4. **Section 5 unit sphere (`a = 1`) comparison** (`laplace.tex`, lines 949–960):
   `ellipsoidAdaptedFrame_one_invariants`, `sphere_bochnerTanComp_const_radial_frame`
   (`π(Δ_B u) = Δ_B v - v = Δ_H v`), `fderiv_ellipsoidSphericalMap_one_coord`, and
   `sphere_bochnerTanComp_coord_extension` (`π(Δ_B \hat u) = Δ_B \hat v + \hat v`, matching
   `L \hat v` when `div(\hat v) = 0`).

## Source correspondence

- `laplace.tex`, Section 3 (lines 310–351), Section 4
  (lines 425–431, 530–538), and Section 5 (lines 949–960). See
  `README.md ## Formalization Notes` for the `c_j - d_j` and ellipsoid `div(u) = 0` PDE notes.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Metric Module Set TauCeti
  TauCeti.Manifold VectorField
open PaperLib.Geometry.Riemannian
open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace TauCeti Topology

noncomputable section

namespace Papers.arxiv_2405_11562

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### 1. Ellipsoid `c_j, d_j, e_j`, `\hat v = Δ_B v + κ v`, and `c_j - d_j` Erratum -/

section BochnerCoefficientsAndErratum

/-- Frame component `c_j = ⟪b^j, Δ_B u⟫` along `Ellipsoid ha ha one_pos` (`laplace.tex`,
line 313). -/
def ellipsoid_c {a : ℝ} (ha : 0 < a)
    (u : Π x : EllipsoidAmbient, TangentSpace 𝓘(ℝ, EllipsoidAmbient) x)
    (j : Fin 2) (p : Ellipsoid ha ha one_pos) : ℝ :=
  inner ℝ ((ellipsoidAdaptedFrame ha).b j.castSucc (ellipsoidCoe p))
    (bochnerLaplacian 𝓘(ℝ, EllipsoidAmbient) u (ellipsoidCoe p))

theorem ellipsoid_c_def {a : ℝ} (ha : 0 < a)
    (u : Π x : EllipsoidAmbient, TangentSpace 𝓘(ℝ, EllipsoidAmbient) x)
    (j : Fin 2) (p : Ellipsoid ha ha one_pos) :
    ellipsoid_c ha u j p =
      inner ℝ ((ellipsoidAdaptedFrame ha).b j.castSucc (ellipsoidCoe p))
        (bochnerLaplacian 𝓘(ℝ, EllipsoidAmbient) u (ellipsoidCoe p)) := (rfl)

/-- Normal second-derivative frame component `d_j = ⟪b^j, (∇² u)(b^3, b^3)⟫` along
`Ellipsoid ha ha one_pos` (`laplace.tex`, line 327). -/
def ellipsoid_d {a : ℝ} (ha : 0 < a)
    (u : Π x : EllipsoidAmbient, TangentSpace 𝓘(ℝ, EllipsoidAmbient) x)
    (j : Fin 2) (p : Ellipsoid ha ha one_pos) : ℝ :=
  inner ℝ ((ellipsoidAdaptedFrame ha).b j.castSucc (ellipsoidCoe p))
    ((leviCivitaConnection 𝓘(ℝ, EllipsoidAmbient) EllipsoidAmbient).secondCovariantDerivative
      (leviCivitaConnection 𝓘(ℝ, EllipsoidAmbient) EllipsoidAmbient) u (ellipsoidCoe p)
      ((ellipsoidAdaptedFrame ha).b 2 (ellipsoidCoe p))
      ((ellipsoidAdaptedFrame ha).b 2 (ellipsoidCoe p)))

theorem ellipsoid_d_def {a : ℝ} (ha : 0 < a)
    (u : Π x : EllipsoidAmbient, TangentSpace 𝓘(ℝ, EllipsoidAmbient) x)
    (j : Fin 2) (p : Ellipsoid ha ha one_pos) :
    ellipsoid_d ha u j p =
      inner ℝ ((ellipsoidAdaptedFrame ha).b j.castSucc (ellipsoidCoe p))
        ((leviCivitaConnection 𝓘(ℝ, EllipsoidAmbient) EllipsoidAmbient).secondCovariantDerivative
          (leviCivitaConnection 𝓘(ℝ, EllipsoidAmbient) EllipsoidAmbient) u (ellipsoidCoe p)
          ((ellipsoidAdaptedFrame ha).b 2 (ellipsoidCoe p))
          ((ellipsoidAdaptedFrame ha).b 2 (ellipsoidCoe p))) := (rfl)

/-- Lie-bracket frame component `e_j = ⟪b^j, [u, b^3]⟫` along `Ellipsoid ha ha one_pos`
(`laplace.tex`, line 335). -/
def ellipsoid_e {a : ℝ} (ha : 0 < a)
    (u : Π x : EllipsoidAmbient, TangentSpace 𝓘(ℝ, EllipsoidAmbient) x)
    (j : Fin 2) (p : Ellipsoid ha ha one_pos) : ℝ :=
  inner ℝ ((ellipsoidAdaptedFrame ha).b j.castSucc (ellipsoidCoe p))
    (mlieBracket 𝓘(ℝ, EllipsoidAmbient) u ((ellipsoidAdaptedFrame ha).b 2) (ellipsoidCoe p))

theorem ellipsoid_e_def {a : ℝ} (ha : 0 < a)
    (u : Π x : EllipsoidAmbient, TangentSpace 𝓘(ℝ, EllipsoidAmbient) x)
    (j : Fin 2) (p : Ellipsoid ha ha one_pos) :
    ellipsoid_e ha u j p =
      inner ℝ ((ellipsoidAdaptedFrame ha).b j.castSucc (ellipsoidCoe p))
        (mlieBracket 𝓘(ℝ, EllipsoidAmbient) u ((ellipsoidAdaptedFrame ha).b 2)
          (ellipsoidCoe p)) := (rfl)

/-- **Identity `\hat v = Δ_B v + κ v` (`laplace.tex`, lines 336–350, `\label{tulos}`)** on the
biaxial ellipsoid `Ellipsoid ha ha one_pos` for every `a > 0` and `p ∈ ellipsoidOpenU ha`. -/
theorem ellipsoid_vhat_eq_bochner_add_kappa {a : ℝ} (ha : 0 < a)
    {p : Ellipsoid ha ha one_pos} (hp : p ∈ ellipsoidOpenU ha)
    {u : Π x : EllipsoidAmbient, TangentSpace 𝓘(ℝ, EllipsoidAmbient) x}
    (hu : ContMDiff 𝓘(ℝ, EllipsoidAmbient) 𝓘(ℝ, EllipsoidAmbient).tangent ∞ (T% u))
    {v : Π q : Ellipsoid ha ha one_pos, TangentSpace (𝓡 2) q}
    (hv : ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (T% v))
    (huv : ∀ᶠ q in 𝓝 p, u (ellipsoidCoe q) =
      mfderiv (𝓡 2) 𝓘(ℝ, EllipsoidAmbient) ellipsoidCoe q (v q)) :
    let F := ellipsoidAdaptedFrame ha
    (ellipsoid_c ha u 0 p - ellipsoid_d ha u 0 p -
        2 * F.meanCurvature p * ellipsoid_e ha u 0 p) • F.bz 0 p +
      (ellipsoid_c ha u 1 p - ellipsoid_d ha u 1 p -
        2 * F.meanCurvature p * ellipsoid_e ha u 1 p) • F.bz 1 p =
      bochnerLaplacian (𝓡 2) v p +
        gaussianCurvature (𝓡 2) (Ellipsoid ha ha one_pos) p • v p := by
  intro F
  have hf : IsIsometricImmersion (𝓡 2) 𝓘(ℝ, EllipsoidAmbient) ∞
      (ellipsoidCoe (hA := ha) (hB := ha) (hC := one_pos)) :=
    isIsometricImmersion_ellipsoidCoe ha ha one_pos
  have hcurv : F.curvatureForm 0 1 (ellipsoidCoe p)
      ![F.b 0 (ellipsoidCoe p), F.b 1 (ellipsoidCoe p)] = 0 := by
    rw [ellipsoid_curvatureForm_zero ha (ellipsoidCoe p) 0 1]; simp
  have htul := F.tangentProj_bochnerLaplacian_general_eq_of_curvatureForm_zero hp hf hcurv hu hv huv
  set K := LinearMap.range (mfderiv (𝓡 2) 𝓘(ℝ, EllipsoidAmbient)
    (ellipsoidCoe (hA := ha) (hB := ha) (hC := one_pos)) p).toLinearMap
  have hproj (w : TangentSpace 𝓘(ℝ, EllipsoidAmbient) (ellipsoidCoe p)) :
      K.starProjection w = mfderiv (𝓡 2) 𝓘(ℝ, EllipsoidAmbient)
        (ellipsoidCoe (hA := ha) (hB := ha) (hC := one_pos)) p (F.tangentProj p w) := by
    rw [F.tangentProj_def, F.starProjection_tangent_eq hp w]
  rw [hproj, hproj] at htul
  have hinj : Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EllipsoidAmbient)
      (ellipsoidCoe (hA := ha) (hB := ha) (hC := one_pos)) p) := fun a₁ a₂ hae ↦
    ext_inner_right ℝ fun w ↦ by rw [← hf.inner_mfderiv, hae, hf.inner_mfderiv]
  rw [← map_add] at htul
  have htan := hinj htul
  have hsub : F.tangentProj p (bochnerLaplacian 𝓘(ℝ, EllipsoidAmbient) u (ellipsoidCoe p)) -
      F.tangentProj p
        ((leviCivitaConnection 𝓘(ℝ, EllipsoidAmbient) EllipsoidAmbient).secondCovariantDerivative
            (leviCivitaConnection 𝓘(ℝ, EllipsoidAmbient) EllipsoidAmbient) u (ellipsoidCoe p)
            (F.b 2 (ellipsoidCoe p)) (F.b 2 (ellipsoidCoe p)) +
          (2 * F.meanCurvature p) •
            mlieBracket 𝓘(ℝ, EllipsoidAmbient) u (F.b 2) (ellipsoidCoe p)) =
      bochnerLaplacian (𝓡 2) v p +
        gaussianCurvature (𝓡 2) (Ellipsoid ha ha one_pos) p • v p :=
    sub_eq_of_eq_add htan
  rw [← hsub]
  dsimp only [F]
  simp only [AdaptedOrthonormalFrameOn.tangentProj_def, inner_add_right, real_inner_smul_right,
    ellipsoid_c_def, ellipsoid_d_def, ellipsoid_e_def,
    show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl,
    show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl]
  module

/-- **Exact spherical-coordinate formula for `c_j - d_j`** along `M` (`laplace.tex`, lines 329–332):
`c_j - d_j = ⟪b_z^j, Δ_B v + κ v - 2 H S v⟫ - 2 H ((1 - a²) sin(2 z₂)/(2 a λ) u^j_2 + (λ/a) u^j_3)`,
with the `u^j_3` coefficient satisfying `-2 H (λ / a) = 1 / a² + 1 / λ²`. -/
theorem ellipsoid_c_sub_d_eq {a : ℝ} (ha : 0 < a) (z : EuclideanSpace ℝ (Fin 2))
    (hz : 0 < Real.sin (z 1)) (j : Fin 2)
    {u : Π x : EllipsoidAmbient, TangentSpace 𝓘(ℝ, EllipsoidAmbient) x}
    (hu : ContMDiff 𝓘(ℝ, EllipsoidAmbient) 𝓘(ℝ, EllipsoidAmbient).tangent ∞ (T% u))
    {v : Π q : Ellipsoid ha ha one_pos, TangentSpace (𝓡 2) q}
    (hv : ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (T% v))
    (huv : ∀ᶠ q in 𝓝 (ellipsoidSphericalChart ha z), u (ellipsoidCoe q) =
      mfderiv (𝓡 2) 𝓘(ℝ, EllipsoidAmbient) ellipsoidCoe q (v q)) :
    let F := ellipsoidAdaptedFrame ha
    let p := ellipsoidSphericalChart ha z
    let y : Fin 3 → ℝ := ![z 0, z 1, 1]
    let lam := ellipsoidLambda a (z 1)
    let hf2 : ContMDiffAt (𝓡 2) 𝓘(ℝ, EllipsoidAmbient) 2 ellipsoidCoe p :=
      ((contMDiff_ellipsoidCoe ha ha one_pos).of_le (by simp)) p
    let Uj : (Fin 3 → ℝ) → ℝ := fun w ↦
      inner ℝ (F.b j.castSucc (ellipsoidSphericalMap a w)) (u (ellipsoidSphericalMap a w))
    ellipsoid_c ha u j p - ellipsoid_d ha u j p =
      inner ℝ (F.bz j p)
          (bochnerLaplacian (𝓡 2) v p +
            gaussianCurvature (𝓡 2) (Ellipsoid ha ha one_pos) p • v p -
            (2 * F.meanCurvature p) • F.shapeOp hf2 (v p)) -
        2 * F.meanCurvature p *
          (((1 - a ^ 2) * Real.sin (2 * z 1) / (2 * a * lam)) * fderiv ℝ Uj y (Pi.single 1 1) +
            (lam / a) * fderiv ℝ Uj y (Pi.single 2 1)) := by
  intro F p y lam hf2 Uj
  have hp : p ∈ ellipsoidOpenU ha := ellipsoidSphericalChart_mem_openU ha hz
  have hx_eq : ellipsoidCoe p = ellipsoidSphericalMap a y := ellipsoidCoe_sphericalChart ha z
  have hxU : ellipsoidCoe p ∈ ellipsoidOpenU₀ := (mem_ellipsoidOpenU_iff ha p).mp hp
  have hf : IsIsometricImmersion (𝓡 2) 𝓘(ℝ, EllipsoidAmbient) ∞
      (ellipsoidCoe (hA := ha) (hB := ha) (hC := one_pos)) :=
    isIsometricImmersion_ellipsoidCoe ha ha one_pos
  have hvhat := congrArg (inner ℝ (F.bz j p))
    (ellipsoid_vhat_eq_bochner_add_kappa ha hp hu hv huv)
  have hbz00 : inner ℝ (F.bz 0 p) (F.bz 0 p) = 1 := by simpa using F.bz_inner hp 0 0
  have hbz01 : inner ℝ (F.bz 0 p) (F.bz 1 p) = 0 := by simpa using F.bz_inner hp 0 1
  have hbz10 : inner ℝ (F.bz 1 p) (F.bz 0 p) = 0 := by simpa using F.bz_inner hp 1 0
  have hbz11 : inner ℝ (F.bz 1 p) (F.bz 1 p) = 1 := by simpa using F.bz_inner hp 1 1
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> [left; right] <;> rfl
  have hleft : inner ℝ (F.bz j p)
      ((ellipsoid_c ha u 0 p - ellipsoid_d ha u 0 p -
          2 * F.meanCurvature p * ellipsoid_e ha u 0 p) • F.bz 0 p +
        (ellipsoid_c ha u 1 p - ellipsoid_d ha u 1 p -
          2 * F.meanCurvature p * ellipsoid_e ha u 1 p) • F.bz 1 p) =
      ellipsoid_c ha u j p - ellipsoid_d ha u j p -
        2 * F.meanCurvature p * ellipsoid_e ha u j p := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rcases hj with rfl | rfl
    · rw [hbz00, hbz01]; ring
    · rw [hbz10, hbz11]; ring
  rw [hleft] at hvhat
  have hbr := F.mlieBracket_b2_eq hp hf ((hu (ellipsoidCoe p)).mdifferentiableAt (by simp))
    huv.self_of_nhds
  have hγ2 : F.gamma 2 (ellipsoidCoe p) = 0 := ellipsoid_gamma_two_eq_zero ha hxU
  have hej : ellipsoid_e ha u j p =
      -(inner ℝ (F.bz j p) (F.shapeOp hf2 (v p)) + inner ℝ (F.bz j p) (F.q_tan u p)) := by
    rw [ellipsoid_e_def, hbr, hγ2, zero_smul, add_zero, inner_sub_right, inner_neg_right,
      real_inner_smul_right, F.b_inner hxU j.castSucc 2]
    have htan : F.b j.castSucc (ellipsoidCoe p) =
        mfderiv (𝓡 2) 𝓘(ℝ, EllipsoidAmbient) ellipsoidCoe p (F.bz j p) :=
      (F.tangent_adapted p hp j).symm
    have hne : j.castSucc ≠ (2 : Fin 3) := by fin_cases j <;> decide
    simp only [hne, ↓reduceIte, mul_zero, sub_zero]
    rw [htan, hf.inner_mfderiv, inner_add_right]
  have hq : inner ℝ (F.bz j p) (F.q_tan u p) =
      mvfderiv 𝓘(ℝ, EllipsoidAmbient)
        (fun q ↦ inner ℝ (F.b j.castSucc q) (u q)) (ellipsoidCoe p) (F.b 2 (ellipsoidCoe p)) := by
    rw [AdaptedOrthonormalFrameOn.q_tan_def, inner_add_right, real_inner_smul_right,
      real_inner_smul_right]
    rcases hj with rfl | rfl
    · rw [hbz00, hbz01]; ring_nf; rfl
    · rw [hbz10, hbz11]; ring_nf; rfl
  have hφ_md : DifferentiableAt ℝ
      (fun q ↦ inner ℝ (F.b j.castSucc q) (u q)) (ellipsoidSphericalMap a y) :=
    (contMDiffAt_iff_contDiffAt.mp ((F.contMDiffOn_inner_b hu j.castSucc).contMDiffAt
      (isOpen_ellipsoidOpenU₀.mem_nhds (hx_eq ▸ hxU)))).differentiableAt (by simp)
  have hfq := (mvfderiv_sphericalMap_b ha (y := y) one_pos hz hφ_md).2.2
  have hy1 : y 1 = z 1 := rfl
  have hy2 : y 2 = 1 := rfl
  simp only [hy1, hy2, mul_one] at hfq
  rw [← hx_eq] at hfq
  dsimp only [F] at hq
  rw [hq, hfq] at hej
  have hrhs : inner ℝ (F.bz j p)
      (bochnerLaplacian (𝓡 2) v p +
        gaussianCurvature (𝓡 2) (Ellipsoid ha ha one_pos) p • v p -
        (2 * F.meanCurvature p) • F.shapeOp hf2 (v p)) =
      inner ℝ (F.bz j p)
        (bochnerLaplacian (𝓡 2) v p +
          gaussianCurvature (𝓡 2) (Ellipsoid ha ha one_pos) p • v p) -
        2 * F.meanCurvature p * inner ℝ (F.bz j p) (F.shapeOp hf2 (v p)) := by
    rw [inner_sub_right, real_inner_smul_right]
  rw [hrhs, ← hvhat, hej]
  change _ = _ - 2 * F.meanCurvature p *
    (((1 - a ^ 2) * Real.sin (2 * z 1) / (2 * a * lam)) * fderiv ℝ Uj y (Pi.single 1 1) +
      (lam / a) * fderiv ℝ Uj y (Pi.single 2 1))
  dsimp only [Uj, lam, Function.comp_def]
  ring

/-- The `u^j_3` coefficient `-2 H (λ / a)` in `ellipsoid_c_sub_d_eq` simplifies to
`1 / a² + 1 / λ²` along `M`. -/
theorem ellipsoid_neg_two_meanCurvature_mul_lam_div_a {a : ℝ} (ha : 0 < a)
    (z : EuclideanSpace ℝ (Fin 2)) (hz : 0 < Real.sin (z 1)) :
    let F := ellipsoidAdaptedFrame ha
    let p := ellipsoidSphericalChart ha z
    let lam := ellipsoidLambda a (z 1)
    (-2 * F.meanCurvature p) * (lam / a) = 1 / a ^ 2 + 1 / lam ^ 2 := by
  intro F p lam
  have hH := (ellipsoid_frameCoeffs_sphericalChart ha hz).2.2.2.2.1
  dsimp only at hH
  change 2 * F.meanCurvature p = -1 / (a * lam) - a / lam ^ 3 at hH
  have ha_ne : a ≠ 0 := ha.ne'
  have hlam_ne : lam ≠ 0 := (ellipsoidLambda_pos ha (z 1)).ne'
  have h2H : -2 * F.meanCurvature p = -(2 * F.meanCurvature p) := by ring
  rw [h2H, hH]
  field_simp [ha_ne, hlam_ne]
  ring

private lemma hasDerivAt_ellipsoidLambda_div {a : ℝ} (ha : 0 < a) (t : ℝ) :
    HasDerivAt (fun s ↦ ellipsoidLambda a s / a)
      ((1 - a ^ 2) * Real.sin (2 * t) / (2 * a * ellipsoidLambda a t)) t := by
  let g : ℝ → ℝ := fun s ↦ a ^ 2 * Real.cos s ^ 2 + Real.sin s ^ 2
  have hg_pos : 0 < g t := by
    have hsq := ellipsoidLambda_sq a t
    have hp := ellipsoidLambda_pos ha t
    dsimp only [g]
    nlinarith
  have hc : HasDerivAt (fun s ↦ a ^ 2 * Real.cos s ^ 2)
      (a ^ 2 * (2 * Real.cos t * (-Real.sin t))) t := by
    refine (((Real.hasDerivAt_cos t).pow 2).const_mul (a ^ 2)).congr_deriv ?_
    ring
  have hs : HasDerivAt (fun s ↦ Real.sin s ^ 2) (2 * Real.sin t * Real.cos t) t := by
    refine ((Real.hasDerivAt_sin t).pow 2).congr_deriv ?_
    ring
  have hg : HasDerivAt g ((1 - a ^ 2) * Real.sin (2 * t)) t := by
    refine (hc.add hs).congr_deriv ?_
    rw [Real.sin_two_mul]; ring
  have hsq := (hg.sqrt hg_pos.ne').div_const a
  have hfun : (fun s ↦ Real.sqrt (g s) / a) = fun s ↦ ellipsoidLambda a s / a := by
    funext s
    have hs_eq : Real.sqrt (g s) = ellipsoidLambda a s := by
      rw [← Real.sqrt_sq (ellipsoidLambda_pos ha s).le, ellipsoidLambda_sq]
    rw [hs_eq]
  rw [hfun] at hsq
  refine hsq.congr_deriv ?_
  have hlam_ne : ellipsoidLambda a t ≠ 0 := (ellipsoidLambda_pos ha t).ne'
  have ht_eq : Real.sqrt (g t) = ellipsoidLambda a t := by
    rw [← Real.sqrt_sq (ellipsoidLambda_pos ha t).le, ellipsoidLambda_sq]
  rw [ht_eq]
  field_simp [ha.ne', hlam_ne]

private lemma ellipsoid_d_eq_hessian_add {a : ℝ} (ha : 0 < a) (z : EuclideanSpace ℝ (Fin 2))
    (hz : 0 < Real.sin (z 1)) (j : Fin 2)
    {u : Π x : EllipsoidAmbient, TangentSpace 𝓘(ℝ, EllipsoidAmbient) x}
    (hu : ContMDiff 𝓘(ℝ, EllipsoidAmbient) 𝓘(ℝ, EllipsoidAmbient).tangent ∞ (T% u))
    {v : Π q : Ellipsoid ha ha one_pos, TangentSpace (𝓡 2) q}
    (hv : ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (T% v))
    (huv : ∀ᶠ q in 𝓝 (ellipsoidSphericalChart ha z), u (ellipsoidCoe q) =
      mfderiv (𝓡 2) 𝓘(ℝ, EllipsoidAmbient) ellipsoidCoe q (v q)) :
    let F := ellipsoidAdaptedFrame ha
    let p := ellipsoidSphericalChart ha z
    let x := ellipsoidCoe (hA := ha) (hB := ha) (hC := one_pos) p
    ellipsoid_d ha u j p =
      hessian 𝓘(ℝ, EllipsoidAmbient)
          (fun q ↦ inner ℝ (F.b j.castSucc q) (u q)) x (F.b 2 x) (F.b 2 x) +
        inner ℝ (F.bz j p) ((2 * F.rho u x) • F.X₃_tan p + F.E₂_op p (v p)) := by
  intro F p x
  have hp : p ∈ ellipsoidOpenU ha := ellipsoidSphericalChart_mem_openU ha hz
  have hxU : x ∈ ellipsoidOpenU₀ := (mem_ellipsoidOpenU_iff ha p).mp hp
  have hf : IsIsometricImmersion (𝓡 2) 𝓘(ℝ, EllipsoidAmbient) ∞
      (ellipsoidCoe (hA := ha) (hB := ha) (hC := one_pos)) :=
    isIsometricImmersion_ellipsoidCoe ha ha one_pos
  have h2 := congrArg (inner ℝ (F.b j.castSucc x))
    (F.secondCovDeriv_b2_b2_eq hp hf hu ((hv p).mdifferentiableAt (by simp)) huv)
  have hγ2 : F.gamma 2 x = 0 := ellipsoid_gamma_two_eq_zero ha hxU
  have hbz00 : inner ℝ (F.bz 0 p) (F.bz 0 p) = 1 := by simpa using F.bz_inner hp 0 0
  have hbz01 : inner ℝ (F.bz 0 p) (F.bz 1 p) = 0 := by simpa using F.bz_inner hp 0 1
  have hbz10 : inner ℝ (F.bz 1 p) (F.bz 0 p) = 0 := by simpa using F.bz_inner hp 1 0
  have hbz11 : inner ℝ (F.bz 1 p) (F.bz 1 p) = 1 := by simpa using F.bz_inner hp 1 1
  have htan : F.b j.castSucc x =
      mfderiv (𝓡 2) 𝓘(ℝ, EllipsoidAmbient) ellipsoidCoe p (F.bz j p) :=
    (F.tangent_adapted p hp j).symm
  rw [ellipsoid_d_def]
  change inner ℝ (F.b j.castSucc x) _ = _
  rw [h2, hγ2, mul_zero, zero_smul, add_zero, inner_add_right, real_inner_smul_right,
    F.b_inner hxU j.castSucc 2]
  have hne : j.castSucc ≠ (2 : Fin 3) := by fin_cases j <;> decide
  simp only [hne, ↓reduceIte, mul_zero, add_zero]
  rw [htan, hf.inner_mfderiv, inner_add_right, inner_add_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right]
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> [left; right] <;> rfl
  rcases hj with rfl | rfl
  · rw [hbz00, hbz01]; simp only [mul_one, mul_zero, add_zero]
    rw [inner_add_right]; dsimp only [x]; simp only [Fin.castSucc_zero]; exact add_assoc _ _ _
  · rw [hbz10, hbz11]; simp only [mul_one, mul_zero, zero_add]
    rw [inner_add_right]; dsimp only [x]; simp only [Fin.castSucc_one]; exact add_assoc _ _ _

private lemma ellipsoid_b2_b2_inner_b_eq {a : ℝ} (ha : 0 < a) (z : EuclideanSpace ℝ (Fin 2))
    (hz : 0 < Real.sin (z 1)) (j : Fin 2)
    {u : Π x : EllipsoidAmbient, TangentSpace 𝓘(ℝ, EllipsoidAmbient) x}
    (hu : ContMDiff 𝓘(ℝ, EllipsoidAmbient) 𝓘(ℝ, EllipsoidAmbient).tangent ∞ (T% u)) :
    mvfderiv 𝓘(ℝ, EllipsoidAmbient)
        (fun q ↦ mvfderiv 𝓘(ℝ, EllipsoidAmbient)
          (fun r ↦ inner ℝ ((ellipsoidAdaptedFrame ha).b j.castSucc r) (u r)) q
          ((ellipsoidAdaptedFrame ha).b 2 q))
        (ellipsoidSphericalMap a ![z 0, z 1, 1])
        ((ellipsoidAdaptedFrame ha).b 2 (ellipsoidSphericalMap a ![z 0, z 1, 1])) =
      fderiv ℝ (fun w ↦ fderiv ℝ (fun q ↦
          inner ℝ ((ellipsoidAdaptedFrame ha).b j.castSucc (ellipsoidSphericalMap a q))
            (u (ellipsoidSphericalMap a q))) w
          (ellipsoidCoordFrameKehys a ![z 0, z 1, 1] 2))
          ![z 0, z 1, 1] (ellipsoidCoordFrameKehys a ![z 0, z 1, 1] 2) +
        fderiv ℝ (fun w ↦ (1 - a ^ 2) * Real.sin (2 * w 1) /
            (2 * a * w 2 * ellipsoidLambda a (w 1)))
          ![z 0, z 1, 1] (ellipsoidCoordFrameKehys a ![z 0, z 1, 1] 2) *
          fderiv ℝ (fun q ↦ inner ℝ ((ellipsoidAdaptedFrame ha).b j.castSucc
            (ellipsoidSphericalMap a q)) (u (ellipsoidSphericalMap a q)))
            ![z 0, z 1, 1] (Pi.single 1 1) +
        (Real.sin (2 * z 1) ^ 2 * (a ^ 2 - 1) ^ 2 /
            (4 * ellipsoidLambda a (z 1) ^ 2 * a ^ 2)) *
          fderiv ℝ (fun q ↦ inner ℝ ((ellipsoidAdaptedFrame ha).b j.castSucc
            (ellipsoidSphericalMap a q)) (u (ellipsoidSphericalMap a q)))
            ![z 0, z 1, 1] (Pi.single 2 1) := by
  let F := ellipsoidAdaptedFrame ha
  let y : Fin 3 → ℝ := ![z 0, z 1, 1]
  let lam := ellipsoidLambda a (z 1)
  let ψ := ellipsoidSphericalMap a
  let φ : EllipsoidAmbient → ℝ := fun q ↦ inner ℝ (F.b j.castSucc q) (u q)
  let Uj : (Fin 3 → ℝ) → ℝ := φ ∘ ψ
  let V₂ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun w ↦ ellipsoidCoordFrameKehys a w 2
  let c₂ : (Fin 3 → ℝ) → ℝ := fun w ↦
    (1 - a ^ 2) * Real.sin (2 * w 1) / (2 * a * w 2 * ellipsoidLambda a (w 1))
  have hyU : ψ y ∈ ellipsoidOpenU₀ := ellipsoidSphericalMap_mem_openU₀ ha one_pos hz
  have hU_cd : ContDiffAt ℝ ∞ Uj y :=
    (contMDiffAt_iff_contDiffAt.mp ((F.contMDiffOn_inner_b hu j.castSucc).contMDiffAt
      (isOpen_ellipsoidOpenU₀.mem_nhds hyU))).comp y (contDiff_ellipsoidSphericalMap a).contDiffAt
  let O_y : Set (Fin 3 → ℝ) := {w | 0 < w 2 ∧ 0 < Real.sin (w 1)}
  have hO_y : IsOpen O_y :=
    (isOpen_lt continuous_const (continuous_apply 2)).inter
      (isOpen_lt continuous_const (Real.continuous_sin.comp (continuous_apply 1)))
  have hev_b2 : (fun w ↦ mvfderiv 𝓘(ℝ, EllipsoidAmbient) φ (ψ w) (F.b 2 (ψ w))) =ᶠ[𝓝 y]
      fun w ↦ fderiv ℝ Uj w (V₂ w) := by
    filter_upwards [hO_y.mem_nhds ⟨one_pos, hz⟩] with w ⟨hw₃, hw₂⟩
    have hwU : ψ w ∈ ellipsoidOpenU₀ := ellipsoidSphericalMap_mem_openU₀ ha hw₃ hw₂
    have hφ_md : DifferentiableAt ℝ φ (ψ w) :=
      (contMDiffAt_iff_contDiffAt.mp ((F.contMDiffOn_inner_b hu j.castSucc).contMDiffAt
        (isOpen_ellipsoidOpenU₀.mem_nhds hwU))).differentiableAt (by simp)
    have hψ_md : DifferentiableAt ℝ ψ w :=
      (contDiff_ellipsoidSphericalMap a).differentiable (by simp) w
    have hb2_w : tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) (ψ w) (F.b 2 (ψ w)) =
        fderiv ℝ ψ w (V₂ w) := by
      rw [ellipsoidAdaptedFrame_b_apply, fderiv_ellipsoidSphericalMap_kehys ha hw₃ hw₂ 2]
    rw [mvfderiv_ambient_eq_fderiv, hb2_w, ← ContinuousLinearMap.comp_apply,
      ← fderiv_comp w hφ_md hψ_md]
  have hm_b2 : mvfderiv 𝓘(ℝ, EllipsoidAmbient)
      (fun q ↦ mvfderiv 𝓘(ℝ, EllipsoidAmbient) φ q (F.b 2 q)) (ψ y) (F.b 2 (ψ y)) =
      fderiv ℝ (fun w ↦ fderiv ℝ Uj w (V₂ w)) y (V₂ y) := by
    have hmd1 : DifferentiableAt ℝ
        (fun q ↦ mvfderiv 𝓘(ℝ, EllipsoidAmbient) φ q (F.b 2 q)) (ψ y) :=
      (contMDiffAt_iff_contDiffAt.mp
        ((F.contMDiffOn_mvfderiv_inner_b hu j.castSucc 2).contMDiffAt
          (isOpen_ellipsoidOpenU₀.mem_nhds hyU))).differentiableAt (by simp)
    have hψ_md : DifferentiableAt ℝ ψ y :=
      (contDiff_ellipsoidSphericalMap a).differentiable (by simp) y
    have hb2_y : tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) (ψ y) (F.b 2 (ψ y)) =
        fderiv ℝ ψ y (V₂ y) := by
      rw [ellipsoidAdaptedFrame_b_apply,
        fderiv_ellipsoidSphericalMap_kehys ha (y := y) one_pos hz 2]
    rw [mvfderiv_ambient_eq_fderiv, hb2_y, ← ContinuousLinearMap.comp_apply,
      ← fderiv_comp y hmd1 hψ_md]
    exact DFunLike.congr_fun hev_b2.fderiv_eq (V₂ y)
  let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  let p2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  let c₃ : (Fin 3 → ℝ) → ℝ := fun w ↦ ellipsoidLambda a (w 1) / a
  have hc₃_fd : HasFDerivAt c₃
      (((1 - a ^ 2) * Real.sin (2 * z 1) / (2 * a * lam)) • p1) y :=
    ((hasDerivAt_ellipsoidLambda_div ha (p1 y)).comp_hasFDerivAt y
      p1.hasFDerivAt).congr_fderiv (by simp [p1, y, lam])
  have hc₂_cd : ContDiffAt ℝ ∞ c₂ y := by
    have hden_ne : 2 * a * y 2 * lam ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by positivity) one_ne_zero) (ellipsoidLambda_pos ha (z 1)).ne'
    have hlam_cd : ContDiffAt ℝ ∞ (fun w : Fin 3 → ℝ ↦ ellipsoidLambda a (w 1)) y := by
      have hg_pos : 0 < a ^ 2 * Real.cos (y 1) ^ 2 + Real.sin (y 1) ^ 2 := by
        have hp' := ellipsoidLambda_pos ha (y 1)
        have hsq' := ellipsoidLambda_sq a (y 1)
        nlinarith
      have hlam_eq : (fun w : Fin 3 → ℝ ↦ ellipsoidLambda a (w 1)) =
          fun w ↦ Real.sqrt (a ^ 2 * Real.cos (w 1) ^ 2 + Real.sin (w 1) ^ 2) := by
        funext w
        rw [← Real.sqrt_sq (ellipsoidLambda_pos ha (w 1)).le, ellipsoidLambda_sq]
      rw [hlam_eq]
      exact (Real.contDiffAt_sqrt hg_pos.ne').comp y
        ((contDiffAt_const.mul ((Real.contDiff_cos.comp p1.contDiff).pow 2).contDiffAt).add
          ((Real.contDiff_sin.comp p1.contDiff).pow 2).contDiffAt)
    exact (contDiffAt_const.mul (Real.contDiff_sin.contDiffAt.comp y
      (contDiffAt_const.mul p1.contDiff.contDiffAt))).div
      ((contDiffAt_const.mul p2.contDiff.contDiffAt).mul hlam_cd) hden_ne
  let e1 : Fin 3 → ℝ := Pi.single 1 1
  let e2 : Fin 3 → ℝ := Pi.single 2 1
  have hV₂_fd : HasFDerivAt V₂
      ((fderiv ℝ c₂ y).smulRight e1 +
        (((1 - a ^ 2) * Real.sin (2 * z 1) / (2 * a * lam)) • p1).smulRight e2) y := by
    have hV2_ev : V₂ =ᶠ[𝓝 y] (fun w ↦ c₂ w • e1) + fun w ↦ c₃ w • e2 := by
      filter_upwards [hO_y.mem_nhds ⟨one_pos, hz⟩] with w ⟨hw₃, hw₂⟩
      exact (ellipsoidCoordFrameKehys_eq ha hw₃ hw₂).2.2
    exact (((hc₂_cd.differentiableAt (by simp)).hasFDerivAt.smul_const e1).add
      (hc₃_fd.smul_const e2)).congr_of_eventuallyEq hV2_ev
  have hdU_fd : HasFDerivAt (fderiv ℝ Uj) (fderiv ℝ (fderiv ℝ Uj) y) y :=
    ((hU_cd.of_le (by simp) : ContDiffAt ℝ 2 Uj y).fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by simp) |>.hasFDerivAt
  have hprod := (hdU_fd.clm_apply hV₂_fd).fderiv
  have hp1V2 : p1 (V₂ y) = (1 - a ^ 2) * Real.sin (2 * z 1) / (2 * a * lam) := by
    have hV2y : V₂ y = ellipsoidCoordFrameKehys a y 2 := rfl
    rw [hV2y, (ellipsoidCoordFrameKehys_eq ha (y := y) one_pos hz).2.2]
    have hy1 : y 1 = z 1 := rfl
    have hy2 : y 2 = 1 := rfl
    simp [p1, hy1, hy2, lam]
  have hsec : fderiv ℝ (fun w ↦ fderiv ℝ Uj w (V₂ y)) y (V₂ y) =
      fderiv ℝ (fderiv ℝ Uj) y (V₂ y) (V₂ y) :=
    fderiv_clm_apply_const_apply hdU_fd.differentiableAt (V₂ y) (V₂ y)
  have hstep := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ ↦ L (V₂ y)) hprod
  dsimp only at hstep
  rw [add_apply, ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_eq_mul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ContinuousLinearMap.flip_apply, ← hsec, hp1V2] at hstep
  rw [hm_b2, hstep]
  dsimp only [c₂, V₂, Uj, φ, ψ, y, lam, e1, e2, Function.comp_def]
  ring

private lemma ellipsoid_X3_inner_b_eq {a : ℝ} (ha : 0 < a) (z : EuclideanSpace ℝ (Fin 2))
    (hz : 0 < Real.sin (z 1)) (j : Fin 2)
    {u : Π x : EllipsoidAmbient, TangentSpace 𝓘(ℝ, EllipsoidAmbient) x}
    (hu : ContMDiff 𝓘(ℝ, EllipsoidAmbient) 𝓘(ℝ, EllipsoidAmbient).tangent ∞ (T% u)) :
    mvfderiv 𝓘(ℝ, EllipsoidAmbient)
        (fun q ↦ inner ℝ ((ellipsoidAdaptedFrame ha).b j.castSucc q) (u q))
        (ellipsoidSphericalMap a ![z 0, z 1, 1])
        ((ellipsoidAdaptedFrame ha).X₃ (ellipsoidSphericalMap a ![z 0, z 1, 1])) =
      ((1 - a ^ 2) * Real.sin (2 * z 1) / (2 * ellipsoidLambda a (z 1) ^ 4)) *
        fderiv ℝ (fun w ↦ inner ℝ ((ellipsoidAdaptedFrame ha).b j.castSucc
          (ellipsoidSphericalMap a w)) (u (ellipsoidSphericalMap a w)))
          ![z 0, z 1, 1] (Pi.single 1 1) := by
  let F := ellipsoidAdaptedFrame ha
  let y : Fin 3 → ℝ := ![z 0, z 1, 1]
  let lam := ellipsoidLambda a (z 1)
  let φ : EllipsoidAmbient → ℝ := fun q ↦ inner ℝ (F.b j.castSucc q) (u q)
  let ψ := ellipsoidSphericalMap a
  have hyU : ψ y ∈ ellipsoidOpenU₀ := ellipsoidSphericalMap_mem_openU₀ ha one_pos hz
  have hα0 : F.alpha 0 (ψ y) = 0 := ellipsoid_alpha_zero_eq_zero ha hyU
  have hα1 : F.alpha 1 (ψ y) = (1 - a ^ 2) * Real.sin (2 * z 1) / (2 * lam ^ 3) := by
    dsimp only [ψ, y]
    rw [← ellipsoidCoe_sphericalChart ha z]
    exact (ellipsoid_frameCoeffs_sphericalChart ha hz).2.2.2.2.2.2.2.2.2.2
  have hφ_md : DifferentiableAt ℝ φ (ψ y) :=
    (contMDiffAt_iff_contDiffAt.mp ((F.contMDiffOn_inner_b hu j.castSucc).contMDiffAt
      (isOpen_ellipsoidOpenU₀.mem_nhds hyU))).differentiableAt (by simp)
  have hψ_md : DifferentiableAt ℝ ψ y :=
    (contDiff_ellipsoidSphericalMap a).differentiable (by simp) y
  have hm1_val : mvfderiv 𝓘(ℝ, EllipsoidAmbient) φ (ψ y) (F.b 1 (ψ y)) =
      (1 / lam) * fderiv ℝ (φ ∘ ψ) y (Pi.single 1 1) := by
    have hb1_eq : tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) (ψ y) (F.b 1 (ψ y)) =
        fderiv ℝ ψ y (ellipsoidCoordFrameKehys a y 1) := by
      rw [ellipsoidAdaptedFrame_b_apply,
        fderiv_ellipsoidSphericalMap_kehys ha (y := y) one_pos hz 1]
    rw [mvfderiv_ambient_eq_fderiv, hb1_eq, ← ContinuousLinearMap.comp_apply,
      ← fderiv_comp y hφ_md hψ_md, (ellipsoidCoordFrameKehys_eq ha (y := y) one_pos hz).2.1]
    have hy1 : y 1 = z 1 := rfl
    have hy2 : y 2 = 1 := rfl
    simp only [hy1, hy2, one_mul, map_smul, smul_eq_mul]
    rfl
  rw [F.X₃_eq hyU, hα0, zero_smul, zero_add, map_smul, smul_eq_mul, hm1_val, hα1]
  have hlam_ne : lam ≠ 0 := (ellipsoidLambda_pos ha (z 1)).ne'
  have halg : ((1 - a ^ 2) * Real.sin (2 * z 1) / (2 * lam ^ 3)) * (1 / lam) =
      (1 - a ^ 2) * Real.sin (2 * z 1) / (2 * lam ^ 4) := by
    field_simp [hlam_ne]
  rw [← mul_assoc, halg]
  rfl

/-- **Erratum witness on `d_j` (`laplace.tex`, lines 329–332)**:
`d_j = hessian u^j (b^3, b^3) + ⟪b_z^j, 2 ρ X₃_tan + E₂ v⟫`, and in spherical coordinates
`(y₁, y₂, y₃)` at `y₃ = 1`, expanding `hessian u^j (b^3, b^3) = b^3(b^3(u^j)) - X₃(u^j)` shows
that the `∂_{y₃}(u^j ∘ ψ)` coefficient inside `d_j` is `(sin²(2 z₂) (a² - 1)²) / (4 λ² a²)`
(whereas `c_j - d_j` has `∂_{y₃}(u^j ∘ ψ)` coefficient `1 / a² + 1 / λ²`). -/
theorem ellipsoid_d_u3_coeff_eq {a : ℝ} (ha : 0 < a) (z : EuclideanSpace ℝ (Fin 2))
    (hz : 0 < Real.sin (z 1)) (j : Fin 2)
    {u : Π x : EllipsoidAmbient, TangentSpace 𝓘(ℝ, EllipsoidAmbient) x}
    (hu : ContMDiff 𝓘(ℝ, EllipsoidAmbient) 𝓘(ℝ, EllipsoidAmbient).tangent ∞ (T% u))
    {v : Π q : Ellipsoid ha ha one_pos, TangentSpace (𝓡 2) q}
    (hv : ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (T% v))
    (huv : ∀ᶠ q in 𝓝 (ellipsoidSphericalChart ha z), u (ellipsoidCoe q) =
      mfderiv (𝓡 2) 𝓘(ℝ, EllipsoidAmbient) ellipsoidCoe q (v q)) :
    let F := ellipsoidAdaptedFrame ha
    let p := ellipsoidSphericalChart ha z
    let y : Fin 3 → ℝ := ![z 0, z 1, 1]
    let x := ellipsoidCoe (hA := ha) (hB := ha) (hC := one_pos) p
    let lam := ellipsoidLambda a (z 1)
    let Uj : (Fin 3 → ℝ) → ℝ := fun w ↦
      inner ℝ (F.b j.castSucc (ellipsoidSphericalMap a w)) (u (ellipsoidSphericalMap a w))
    let V₂ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun w ↦ ellipsoidCoordFrameKehys a w 2
    let c₂ : (Fin 3 → ℝ) → ℝ := fun w ↦
      (1 - a ^ 2) * Real.sin (2 * w 1) / (2 * a * w 2 * ellipsoidLambda a (w 1))
    ellipsoid_d ha u j p =
        hessian 𝓘(ℝ, EllipsoidAmbient)
            (fun q ↦ inner ℝ (F.b j.castSucc q) (u q)) x (F.b 2 x) (F.b 2 x) +
          inner ℝ (F.bz j p) ((2 * F.rho u x) • F.X₃_tan p + F.E₂_op p (v p)) ∧
      hessian 𝓘(ℝ, EllipsoidAmbient)
          (fun q ↦ inner ℝ (F.b j.castSucc q) (u q)) x (F.b 2 x) (F.b 2 x) =
        fderiv ℝ (fun w ↦ fderiv ℝ Uj w (V₂ y)) y (V₂ y) +
          (fderiv ℝ c₂ y (V₂ y) - (1 - a ^ 2) * Real.sin (2 * z 1) / (2 * lam ^ 4)) *
            fderiv ℝ Uj y (Pi.single 1 1) +
          (Real.sin (2 * z 1) ^ 2 * (a ^ 2 - 1) ^ 2 / (4 * lam ^ 2 * a ^ 2)) *
            fderiv ℝ Uj y (Pi.single 2 1) := by
  intro F p y x lam Uj V₂ c₂
  refine ⟨ellipsoid_d_eq_hessian_add ha z hz j hu hv huv, ?_⟩
  have hx_eq : x = ellipsoidSphericalMap a y := ellipsoidCoe_sphericalChart ha z
  have hmain : ∀ q : EllipsoidAmbient, q = ellipsoidSphericalMap a y →
      hessian 𝓘(ℝ, EllipsoidAmbient)
          (fun r ↦ inner ℝ (F.b j.castSucc r) (u r)) q (F.b 2 q) (F.b 2 q) =
        fderiv ℝ (fun w ↦ fderiv ℝ Uj w (V₂ y)) y (V₂ y) +
          (fderiv ℝ c₂ y (V₂ y) - (1 - a ^ 2) * Real.sin (2 * z 1) / (2 * lam ^ 4)) *
            fderiv ℝ Uj y (Pi.single 1 1) +
          (Real.sin (2 * z 1) ^ 2 * (a ^ 2 - 1) ^ 2 / (4 * lam ^ 2 * a ^ 2)) *
            fderiv ℝ Uj y (Pi.single 2 1) := by
    rintro q rfl
    have hqU : ellipsoidSphericalMap a y ∈ ellipsoidOpenU₀ :=
      ellipsoidSphericalMap_mem_openU₀ ha one_pos hz
    have hφ_cd : ContMDiffAt 𝓘(ℝ, EllipsoidAmbient) 𝓘(ℝ) 2
        (fun r ↦ inner ℝ (F.b j.castSucc r) (u r)) (ellipsoidSphericalMap a y) :=
      ((F.contMDiffOn_inner_b hu j.castSucc).contMDiffAt
        (isOpen_ellipsoidOpenU₀.mem_nhds hqU)).of_le (by simp)
    have hhes' : hessian 𝓘(ℝ, EllipsoidAmbient)
          (fun r ↦ inner ℝ (F.b j.castSucc r) (u r)) (ellipsoidSphericalMap a y)
          (F.b 2 (ellipsoidSphericalMap a y)) (F.b 2 (ellipsoidSphericalMap a y)) =
        mvfderiv 𝓘(ℝ, EllipsoidAmbient)
            (fun q ↦ mvfderiv 𝓘(ℝ, EllipsoidAmbient)
              (fun r ↦ inner ℝ (F.b j.castSucc r) (u r)) q (F.b 2 q))
            (ellipsoidSphericalMap a y) (F.b 2 (ellipsoidSphericalMap a y)) -
          mvfderiv 𝓘(ℝ, EllipsoidAmbient)
            (fun r ↦ inner ℝ (F.b j.castSucc r) (u r))
            (ellipsoidSphericalMap a y) (F.X₃ (ellipsoidSphericalMap a y)) :=
      eq_sub_of_add_eq (F.mvfderiv_b2_b2_eq_hessian_add_X₃ hqU hφ_cd).symm
    rw [hhes']
    dsimp only [F, y]
    rw [ellipsoid_b2_b2_inner_b_eq ha z hz j hu, ellipsoid_X3_inner_b_eq ha z hz j hu]
    dsimp only [lam, Uj, V₂, c₂, Function.comp_def]
    ring
  exact hmain x hx_eq

/-- **Erratum #2 counterexample (`laplace.tex`, lines 329–332, `arXiv:2405.11562v1`)**:
On the unit sphere (`a = 1`, `M = Ellipsoid one_pos one_pos one_pos`) with `v = 0` on `M` and the
smooth ambient vector field `u(x) = (‖x‖² - 1) (-x₁, x₀, 0)` vanishing everywhere along `M`, the
printed `u^0_3` coefficient `(sin²(2 z₂) (a² - 1)²) / (4 λ² a²)` vanishes at
`z = (0, π / 2)` while `∂_{y₃}(u^0 ∘ ψ) = 2` and `c₀ - d₀ = 4 ≠ 0`. -/
theorem ellipsoid_c_sub_d_sphere_counterexample :
    let F := ellipsoidAdaptedFrame one_pos
    let z : EuclideanSpace ℝ (Fin 2) := !₂[0, Real.pi / 2]
    let p : Ellipsoid one_pos one_pos one_pos := ellipsoidSphericalChart one_pos z
    let y : Fin 3 → ℝ := ![z 0, z 1, 1]
    let u : Π x : EllipsoidAmbient, TangentSpace 𝓘(ℝ, EllipsoidAmbient) x := fun x ↦
      (tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) x).symm
        ((‖x‖ ^ 2 - 1) • !₂[-x 1, x 0, 0])
    ContMDiff 𝓘(ℝ, EllipsoidAmbient) 𝓘(ℝ, EllipsoidAmbient).tangent ∞ (T% u) ∧
      (∀ q : Ellipsoid one_pos one_pos one_pos, u (ellipsoidCoe q) = 0) ∧
      p ∈ ellipsoidOpenU one_pos ∧
      fderiv ℝ (fun w ↦ inner ℝ (F.b 0 (ellipsoidSphericalMap 1 w))
        (u (ellipsoidSphericalMap 1 w))) y (Pi.single 2 1) = 2 ∧
      (Real.sin (2 * z 1) ^ 2 * ((1 : ℝ) ^ 2 - 1) ^ 2) /
          (4 * ellipsoidLambda 1 (z 1) ^ 2 * 1 ^ 2) * 2 = 0 ∧
      ellipsoid_c one_pos u 0 p - ellipsoid_d one_pos u 0 p = 4 ∧
      ellipsoid_c one_pos u 0 p - ellipsoid_d one_pos u 0 p ≠ 0 := by
  intro F z p y u
  have hu_cd : ContDiff ℝ ∞ (fun x : EllipsoidAmbient ↦ (‖x‖ ^ 2 - 1) • !₂[-x 1, x 0, 0]) := by
    have hnorm : (fun x : EllipsoidAmbient ↦ ‖x‖ ^ 2 - 1) =
        fun x : EllipsoidAmbient ↦ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - 1 := by
      funext x
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    have hu_eq : (fun x : EllipsoidAmbient ↦ (‖x‖ ^ 2 - 1) • !₂[-x 1, x 0, 0]) =
        fun x : EllipsoidAmbient ↦ (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - 1) • !₂[-x 1, x 0, 0] := by
      funext x; rw [congrFun hnorm x]
    have hrot : ContDiff ℝ ∞
        (fun x : EllipsoidAmbient ↦ (!₂[-x 1, x 0, 0] : EllipsoidAmbient)) := by
      let p0 : EllipsoidAmbient →L[ℝ] ℝ := EuclideanSpace.proj 0
      let p1 : EllipsoidAmbient →L[ℝ] ℝ := EuclideanSpace.proj 1
      have hpi : ContDiff ℝ ∞ (fun x : EllipsoidAmbient ↦ fun k : Fin 3 ↦
          (!₂[-x 1, x 0, 0] : EllipsoidAmbient) k) := by
        refine contDiff_pi.mpr fun k ↦ ?_
        fin_cases k
        · exact p1.contDiff.neg
        · exact p0.contDiff
        · exact contDiff_const
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp hpi
    rw [hu_eq]
    let p0 : EllipsoidAmbient →L[ℝ] ℝ := EuclideanSpace.proj 0
    let p1 : EllipsoidAmbient →L[ℝ] ℝ := EuclideanSpace.proj 1
    let p2 : EllipsoidAmbient →L[ℝ] ℝ := EuclideanSpace.proj 2
    exact (((((p0.contDiff.pow 2).add (p1.contDiff.pow 2)).add
      (p2.contDiff.pow 2)).sub contDiff_const).smul hrot)
  have hu_cmd : ContMDiff 𝓘(ℝ, EllipsoidAmbient) 𝓘(ℝ, EllipsoidAmbient).tangent ∞ (T% u) :=
    contMDiff_of_contDiff_ambient hu_cd
  have hu_zero : ∀ q : Ellipsoid one_pos one_pos one_pos, u (ellipsoidCoe q) = 0 := by
    intro q
    have hq := ellipsoidQuad_ellipsoidCoe q
    rw [ellipsoidQuad_def, div_one, div_one, div_one] at hq
    have hnorm : ‖ellipsoidCoe q‖ ^ 2 - 1 = 0 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      linarith
    simp [u, hnorm]
  have hz : 0 < Real.sin (z 1) := by
    have hz1 : z 1 = Real.pi / 2 := rfl
    rw [hz1, Real.sin_pi_div_two]
    exact one_pos
  have hp : p ∈ ellipsoidOpenU one_pos := ellipsoidSphericalChart_mem_openU one_pos hz
  let U0 : (Fin 3 → ℝ) → ℝ := fun w ↦
    inner ℝ (F.b 0 (ellipsoidSphericalMap 1 w)) (u (ellipsoidSphericalMap 1 w))
  have hU0_ev : U0 =ᶠ[𝓝 y] fun w ↦ (w 2 ^ 2 - 1) * w 2 * Real.sin (w 1) := by
    let O_y : Set (Fin 3 → ℝ) := {w | 0 < w 2 ∧ 0 < Real.sin (w 1)}
    have hO_y : IsOpen O_y :=
      (isOpen_lt continuous_const (continuous_apply 2)).inter
        (isOpen_lt continuous_const (Real.continuous_sin.comp (continuous_apply 1)))
    filter_upwards [hO_y.mem_nhds ⟨one_pos, hz⟩] with w ⟨hw₃, hw₂⟩
    have hb0 := (ellipsoidFrameB_sphericalMap one_pos hw₃ hw₂).1
    have hnorm : ‖ellipsoidSphericalMap 1 w‖ ^ 2 = w 2 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp only [ellipsoidSphericalMap_apply_zero, ellipsoidSphericalMap_apply_one,
        ellipsoidSphericalMap_apply_two, one_mul]
      linear_combination w 2 ^ 2 * Real.sin (w 1) ^ 2 * Real.cos_sq_add_sin_sq (w 0) +
        w 2 ^ 2 * Real.cos_sq_add_sin_sq (w 1)
    dsimp only [U0, u]
    rw [TauCeti.Manifold.inner_tangentSpace_vectorSpace, ellipsoidAdaptedFrame_b_fromTangentSpace,
      show NormedSpace.fromTangentSpace = tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) from rfl,
      ContinuousLinearEquiv.apply_symm_apply, hb0, hnorm, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, ellipsoidSphericalMap_apply_zero, ellipsoidSphericalMap_apply_one,
      one_mul]
    linear_combination (w 2 ^ 2 - 1) * w 2 * Real.sin (w 1) * Real.cos_sq_add_sin_sq (w 0)
  have hU0_deriv : fderiv ℝ U0 y (Pi.single 2 1) = 2 := by
    let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
    let p2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 2
    have hd_sin : HasFDerivAt (fun w : Fin 3 → ℝ ↦ Real.sin (w 1))
        (Real.cos (y 1) • p1) y := by
      change HasFDerivAt (Real.sin ∘ p1) (Real.cos (p1 y) • p1) y
      exact (Real.hasDerivAt_sin (p1 y)).comp_hasFDerivAt y p1.hasFDerivAt
    have hd_poly : HasFDerivAt (fun w : Fin 3 → ℝ ↦ (w 2 ^ 2 - 1) * w 2)
        ((3 * y 2 ^ 2 - 1) • p2) y := by
      have hp2 : HasFDerivAt (fun w : Fin 3 → ℝ ↦ w 2) p2 y := p2.hasFDerivAt
      have h1 : HasFDerivAt (fun w : Fin 3 → ℝ ↦ w 2 ^ 2 - 1) ((2 * y 2) • p2) y :=
        ((hp2.pow 2).sub (hasFDerivAt_const (1 : ℝ) y)).congr_fderiv
          (by ext v; simp [p2])
      refine (h1.mul hp2).congr_fderiv ?_
      ext v; simp [p2]; ring
    have hd_full : HasFDerivAt (fun w : Fin 3 → ℝ ↦ (w 2 ^ 2 - 1) * w 2 * Real.sin (w 1))
        (((y 2 ^ 2 - 1) * y 2) • (Real.cos (y 1) • p1) +
          Real.sin (y 1) • ((3 * y 2 ^ 2 - 1) • p2)) y :=
      hd_poly.mul hd_sin
    have hy1 : y 1 = Real.pi / 2 := rfl
    have hy2 : y 2 = 1 := rfl
    rw [hU0_ev.fderiv_eq, hd_full.fderiv]
    simp [p1, p2, hy1, hy2]
    norm_num
  have hprint : (Real.sin (2 * z 1) ^ 2 * ((1 : ℝ) ^ 2 - 1) ^ 2) /
      (4 * ellipsoidLambda 1 (z 1) ^ 2 * 1 ^ 2) * 2 = 0 := by ring
  let v0 : Π q : Ellipsoid one_pos one_pos one_pos, TangentSpace (𝓡 2) q := 0
  have hv0 : ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (T% v0) := contMDiff_zeroSection _ _
  have huv : ∀ᶠ q in 𝓝 p, u (ellipsoidCoe q) =
      mfderiv (𝓡 2) 𝓘(ℝ, EllipsoidAmbient) ellipsoidCoe q (v0 q) :=
    Filter.Eventually.of_forall fun q ↦ by simp [v0, hu_zero q]
  have hc_sub_d := ellipsoid_c_sub_d_eq one_pos z hz 0 hu_cmd hv0 huv
  dsimp only at hc_sub_d
  have hboch0 : bochnerLaplacian (𝓡 2) v0 p = 0 := by
    let cov := leviCivitaConnection (𝓡 2) (Ellipsoid one_pos one_pos one_pos)
    have hz_cov : ∀ q w, cov v0 q w = 0 := fun q w ↦ by
      change cov (0 : Π z, TangentSpace (𝓡 2) z) q w = 0
      rw [cov.isCovariantDerivativeOnUniv.zero]; simp
    have hsec (j : Fin 2) :
        cov.secondCovariantDerivative cov v0 p (F.bz j p) (F.bz j p) = 0 := by
      rw [F.secondCovDeriv_bz_eq hv0 hp j (F.bz j p)]
      have hfun : (fun z ↦ cov v0 z (F.bz j z)) = 0 := funext fun z ↦ hz_cov z _
      rw [hfun, cov.isCovariantDerivativeOnUniv.zero]
      simp
    rw [F.bochnerLaplacian_eq_bz_sum v0 hp, hsec 0, hsec 1, add_zero]
  have hval : ellipsoid_c one_pos u 0 p - ellipsoid_d one_pos u 0 p = 4 := by
    have hlam1 : ellipsoidLambda 1 (z 1) = 1 := ellipsoidLambda_one (z 1)
    have hH1 : (ellipsoidAdaptedFrame one_pos).meanCurvature p = -1 := by
      have hH := (ellipsoid_frameCoeffs_sphericalChart one_pos hz).2.2.2.2.1
      dsimp only at hH
      rw [hlam1] at hH
      linarith
    rw [hc_sub_d, hlam1, hH1, hboch0]
    simp only [v0, Pi.zero_apply, smul_zero, map_zero, sub_zero, add_zero, inner_zero_right]
    change 0 - 2 * (-1) * (((1 - 1 ^ 2) * Real.sin (2 * z 1) / (2 * 1 * 1)) * _ +
      (1 / 1) * fderiv ℝ U0 y (Pi.single 2 1)) = 4
    rw [hU0_deriv]
    ring
  refine ⟨hu_cmd, hu_zero, hp, hU0_deriv, hprint, hval, ?_⟩
  rw [hval]; norm_num

end BochnerCoefficientsAndErratum

/-! ### 2. Unit Sphere (`a = 1`) Comparison (`laplace.tex`, lines 949–960) -/

section UnitSphereComparison

/-- Specialization of all adapted-frame and intrinsic curvature invariants to the unit sphere
`a = 1` (`Ellipsoid one_pos one_pos one_pos`) on `ellipsoidOpenU one_pos`:
`κ = 1`, `t₁₁ = t₂₂ = -1`, `t₁₂ = t₂₁ = 0`, `2 H = -2`, `S = -id`, `α = 0`, `γ₂ = γ₃ = 0`,
`X₃ = 0`, `E = 0`, `N = 2 id`, and `Ri(v) = v`. -/
theorem ellipsoidAdaptedFrame_one_invariants {p : Ellipsoid one_pos one_pos one_pos}
    (hp : p ∈ ellipsoidOpenU one_pos) :
    let F := ellipsoidAdaptedFrame one_pos
    let x := ellipsoidCoe (hA := one_pos) (hB := one_pos) (hC := one_pos) p
    let hf2 : ContMDiffAt (𝓡 2) 𝓘(ℝ, EllipsoidAmbient) 2 ellipsoidCoe p :=
      ((contMDiff_ellipsoidCoe one_pos one_pos one_pos).of_le (by simp)) p
    gaussianCurvature (𝓡 2) (Ellipsoid one_pos one_pos one_pos) p = 1 ∧
      F.t₁₁ x = -1 ∧ F.t₂₂ x = -1 ∧ F.t₁₂ x = 0 ∧ F.t₂₁ x = 0 ∧
      2 * F.meanCurvature p = -2 ∧ (∀ w, F.shapeOp hf2 w = -w) ∧
      F.alpha 0 x = 0 ∧ F.alpha 1 x = 0 ∧ F.gamma 1 x = 0 ∧ F.gamma 2 x = 0 ∧
      F.X₃ x = 0 ∧ F.X₃_tan p = 0 ∧
      (∀ w, F.E_op p w = 0 ∧ F.N_op p w = 2 • w) ∧
      (∀ v, ricciOp (𝓡 2) v p = v p) := by
  intro F x hf2
  have hxU : x ∈ ellipsoidOpenU₀ := (mem_ellipsoidOpenU_iff one_pos p).mp hp
  have hf : IsIsometricImmersion (𝓡 2) 𝓘(ℝ, EllipsoidAmbient) ∞
      (ellipsoidCoe (hA := one_pos) (hB := one_pos) (hC := one_pos)) :=
    isIsometricImmersion_ellipsoidCoe one_pos one_pos one_pos
  have hq := ellipsoidQuad_ellipsoidCoe p
  rw [ellipsoidQuad_def] at hq
  simp only [div_one] at hq
  have hq' : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := hq
  have hK : gaussianCurvature (𝓡 2) (Ellipsoid one_pos one_pos one_pos) p = 1 := by
    rw [gaussianCurvature_ellipsoid one_pos one_pos one_pos p]
    change 1 / (1 ^ 2 * 1 ^ 2 * 1 ^ 2 *
      (x 0 ^ 2 / 1 ^ 4 + x 1 ^ 2 / 1 ^ 4 + x 2 ^ 2 / 1 ^ 4) ^ 2) = 1
    simp only [one_pow, div_one, one_mul]
    rw [hq', one_pow, div_one]
  have hN : Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + (1 : ℝ) ^ 4 * x 2 ^ 2) = 1 := by
    simp only [one_pow, one_mul]
    rw [hq', Real.sqrt_one]
  have hr2 : Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ^ 2 = x 0 ^ 2 + x 1 ^ 2 :=
    Real.sq_sqrt ((mem_ellipsoidOpenU₀_iff x).mp hxU).le
  have hω02 : F.omega 0 2 x = F.theta 0 x := by
    have h := ellipsoid_omega_zero_two one_pos hxU
    dsimp only at h
    rw [hN, div_one, one_smul] at h
    exact h
  have hω12 : F.omega 1 2 x = F.theta 1 x := by
    have h := ellipsoid_omega_one_two one_pos hxU
    dsimp only at h
    have hc1 : (1 : ℝ) ^ 2 * (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ^ 2 + 1 ^ 2 * x 2 ^ 2) /
        Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + 1 ^ 4 * x 2 ^ 2) ^ 3 = 1 := by rw [hN, hr2]; linarith
    have hc2 : (1 : ℝ) ^ 2 * (1 - 1 ^ 2) * Real.sqrt (x 0 ^ 2 + x 1 ^ 2) * x 2 /
        Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + 1 ^ 4 * x 2 ^ 2) ^ 3 = 0 := by ring
    rw [hc1, hc2, one_smul, zero_smul, add_zero] at h
    exact h
  have ht11 : F.t₁₁ x = -1 := by
    rw [AdaptedOrthonormalFrameOn.t₁₁_def, hω02, AdaptedOrthonormalFrameOn.theta_apply,
      Matrix.cons_val_zero, F.b_inner hxU 0 0]; norm_num
  have ht22 : F.t₂₂ x = -1 := by
    rw [AdaptedOrthonormalFrameOn.t₂₂_def, hω12, AdaptedOrthonormalFrameOn.theta_apply,
      Matrix.cons_val_zero, F.b_inner hxU 1 1]; norm_num
  have ht12 : F.t₁₂ x = 0 := ellipsoid_t12_eq_zero one_pos hxU
  have ht21 : F.t₂₁ x = 0 := by
    rw [AdaptedOrthonormalFrameOn.t₂₁_def, hω12, AdaptedOrthonormalFrameOn.theta_apply,
      Matrix.cons_val_zero, F.b_inner hxU 1 0]; norm_num
  have h2H : 2 * F.meanCurvature p = -2 := by
    rw [AdaptedOrthonormalFrameOn.meanCurvature_def]
    change 2 * ((1 / 2 : ℝ) * (F.t₁₁ x + F.t₂₂ x)) = -2
    rw [ht11, ht22]; norm_num
  have hS : ∀ w, F.shapeOp hf2 w = -w := fun w ↦ by
    have hs0 : F.shapeOp hf2 (F.bz 0 p) = -F.bz 0 p := by
      rw [AdaptedOrthonormalFrameOn.shapeOp_apply, ← F.t₁₁_apply_f hp hf, ← F.t₁₂_apply_f hp hf]
      change F.t₁₁ x • F.bz 0 p + F.t₁₂ x • F.bz 1 p = -F.bz 0 p
      rw [ht11, ht12]; module
    have hs1 : F.shapeOp hf2 (F.bz 1 p) = -F.bz 1 p := by
      rw [AdaptedOrthonormalFrameOn.shapeOp_apply,
        F.secondFundForm_symm hf2 (F.bz 1 p) (F.bz 0 p),
        ← F.t₁₂_apply_f hp hf, ← F.t₂₂_apply_f hp hf]
      change F.t₁₂ x • F.bz 0 p + F.t₂₂ x • F.bz 1 p = -F.bz 1 p
      rw [ht12, ht22]; module
    have hw := F.bz_repr hp w
    rw [Fin.sum_univ_two] at hw
    conv_lhs => rw [hw]
    rw [map_add, map_smul, map_smul, hs0, hs1]
    conv_rhs => rw [hw]
    module
  have hα0 : F.alpha 0 x = 0 := ellipsoid_alpha_zero_eq_zero one_pos hxU
  have hα1 : F.alpha 1 x = 0 := by
    rw [AdaptedOrthonormalFrameOn.alpha_def, show (1 : Fin 2).castSucc = 1 from rfl, hω12,
      AdaptedOrthonormalFrameOn.theta_apply, Matrix.cons_val_zero, F.b_inner hxU 1 2]; norm_num
  have hγ1 : F.gamma 1 x = 0 := ellipsoid_gamma_one_eq_zero one_pos hxU
  have hγ2 : F.gamma 2 x = 0 := ellipsoid_gamma_two_eq_zero one_pos hxU
  have hX3 : F.X₃ x = 0 := by rw [F.X₃_eq hxU, hα0, hα1, zero_smul, zero_smul, add_zero]
  have hX3t : F.X₃_tan p = 0 := by
    rw [AdaptedOrthonormalFrameOn.X₃_tan_def]
    change F.alpha 0 x • F.bz 0 p + F.alpha 1 x • F.bz 1 p = 0
    rw [hα0, hα1, zero_smul, zero_smul, add_zero]
  have hEN : ∀ w, F.E_op p w = 0 ∧ F.N_op p w = 2 • w := by
    have hγ2_ev : F.gamma 2 =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_ellipsoidOpenU₀.mem_nhds hxU] with q hq
      exact ellipsoid_gamma_two_eq_zero one_pos hq
    have hdγ2 : mvfderiv 𝓘(ℝ, EllipsoidAmbient) (F.gamma 2) x (F.b 2 x) = 0 := by
      rw [hγ2_ev.mvfderiv_eq, mvfderiv_const, zero_apply]
    intro w; refine ⟨?_, ?_⟩
    · rw [AdaptedOrthonormalFrameOn.E_op_explicit_eq]
      change inner ℝ (F.X₃_tan p) w • F.X₃_tan p - (F.gamma 2 x ^ 2) • w +
        (mvfderiv 𝓘(ℝ, EllipsoidAmbient) (F.gamma 2) x (F.b 2 x) -
          2 * F.meanCurvature p * F.gamma 2 x - inner ℝ (F.X₃_tan p) (F.w_vec p)) •
          F.K_rot p w = 0
      rw [hX3t, hγ2, hdγ2]; simp
    · rw [AdaptedOrthonormalFrameOn.N_op_def]
      change (2 * F.gamma 2 x) • F.K_rot p w - (2 * F.meanCurvature p) • w = 2 • w
      rw [hγ2, h2H]; module
  have hRic : ∀ v, ricciOp (𝓡 2) v p = v p := fun v ↦ ext_inner_right ℝ fun w ↦ by
    rw [inner_ricciOp, ricciTensor_eq_gaussianCurvature_smul (𝓡 2)
      (Ellipsoid one_pos one_pos one_pos) finrank_euclideanSpace_fin p (v p) w, hK, one_mul]
  exact ⟨hK, ht11, ht22, ht12, ht21, h2H, hS, hα0, hα1, hγ1, hγ2, hX3, hX3t, hEN, hRic⟩

private lemma sphere_bochnerTanComp_eq_of_hhes {p : Ellipsoid one_pos one_pos one_pos}
    (hp : p ∈ ellipsoidOpenU one_pos)
    {u : Π x : EllipsoidAmbient, TangentSpace 𝓘(ℝ, EllipsoidAmbient) x}
    (hu : ContMDiff 𝓘(ℝ, EllipsoidAmbient) 𝓘(ℝ, EllipsoidAmbient).tangent ∞ (T% u))
    {v : Π q : Ellipsoid one_pos one_pos one_pos, TangentSpace (𝓡 2) q}
    (hv : ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (T% v))
    (huv : ∀ᶠ q in 𝓝 p, u (ellipsoidCoe q) =
      mfderiv (𝓡 2) 𝓘(ℝ, EllipsoidAmbient) ellipsoidCoe q (v q))
    (hhes : ∀ j : Fin 2, hessian 𝓘(ℝ, EllipsoidAmbient)
      (fun q ↦ inner ℝ ((ellipsoidAdaptedFrame one_pos).b j.castSucc q) (u q))
      (ellipsoidCoe p) ((ellipsoidAdaptedFrame one_pos).b 2 (ellipsoidCoe p))
      ((ellipsoidAdaptedFrame one_pos).b 2 (ellipsoidCoe p)) = 0) :
    let F := ellipsoidAdaptedFrame one_pos
    F.bochnerTanComp u p = bochnerLaplacian (𝓡 2) v p - v p + 2 • F.q_tan u p := by
  intro F
  let x := ellipsoidCoe (hA := one_pos) (hB := one_pos) (hC := one_pos) p
  have hf : IsIsometricImmersion (𝓡 2) 𝓘(ℝ, EllipsoidAmbient) ∞
      (ellipsoidCoe (hA := one_pos) (hB := one_pos) (hC := one_pos)) :=
    isIsometricImmersion_ellipsoidCoe one_pos one_pos one_pos
  obtain ⟨hK, _, _, _, _, h2H, hS, _, _, _, _, _, hX3t, hEN, _⟩ :=
    ellipsoidAdaptedFrame_one_invariants hp
  have hcurv : F.curvatureForm 0 1 x ![F.b 0 x, F.b 1 x] = 0 := by
    rw [ellipsoid_curvatureForm_zero one_pos x 0 1]; simp
  have hbt := (F.bochnerLaplacian_tangential_and_normal_eq_of_curvatureForm_zero
    hp hf hcurv hu hv huv).1
  have hhes0 : hessian 𝓘(ℝ, EllipsoidAmbient) (fun q ↦ inner ℝ (F.b 0 q) (u q)) x
      (F.b 2 x) (F.b 2 x) = 0 := hhes 0
  have hhes1 : hessian 𝓘(ℝ, EllipsoidAmbient) (fun q ↦ inner ℝ (F.b 1 q) (u q)) x
      (F.b 2 x) (F.b 2 x) = 0 := hhes 1
  change F.bochnerTanComp u p = _ at hbt
  rw [hK, h2H, hS, (hEN _).1, hX3t, hhes0, hhes1, (hEN _).2] at hbt
  rw [hbt]
  simp only [one_smul, smul_zero, zero_smul, add_zero, neg_smul, sub_neg_eq_add]
  module

/-- **Unit sphere (`a = 1`) comparison, constant radial frame extension (`laplace.tex`,
lines 949–954)**: when `u³ ≡ 0` and `b³(u^j) = 0` near `f p`, `ρ(u) = 0`, `q_tan(u) = 0`,
`(∇² u^j)(b³, b³) = 0`, and `π(Δ_B u) = Δ_B v - v = Δ_H v`. -/
theorem sphere_bochnerTanComp_const_radial_frame {p : Ellipsoid one_pos one_pos one_pos}
    (hp : p ∈ ellipsoidOpenU one_pos)
    {u : Π x : EllipsoidAmbient, TangentSpace 𝓘(ℝ, EllipsoidAmbient) x}
    (hu : ContMDiff 𝓘(ℝ, EllipsoidAmbient) 𝓘(ℝ, EllipsoidAmbient).tangent ∞ (T% u))
    {v : Π q : Ellipsoid one_pos one_pos one_pos, TangentSpace (𝓡 2) q}
    (hv : ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (T% v))
    (huv : ∀ᶠ q in 𝓝 p, u (ellipsoidCoe q) =
      mfderiv (𝓡 2) 𝓘(ℝ, EllipsoidAmbient) ellipsoidCoe q (v q))
    (hu3 : ∀ᶠ q in 𝓝 (ellipsoidCoe p),
      inner ℝ ((ellipsoidAdaptedFrame one_pos).b 2 q) (u q) = 0)
    (hconst : ∀ j : Fin 2, ∀ᶠ q in 𝓝 (ellipsoidCoe p),
      mvfderiv 𝓘(ℝ, EllipsoidAmbient)
        (fun r ↦ inner ℝ ((ellipsoidAdaptedFrame one_pos).b j.castSucc r) (u r)) q
        ((ellipsoidAdaptedFrame one_pos).b 2 q) = 0) :
    let F := ellipsoidAdaptedFrame one_pos
    let x := ellipsoidCoe (hA := one_pos) (hB := one_pos) (hC := one_pos) p
    F.rho u x = 0 ∧ F.q_tan u p = 0 ∧
      (∀ j : Fin 2, hessian 𝓘(ℝ, EllipsoidAmbient)
        (fun q ↦ inner ℝ (F.b j.castSucc q) (u q)) x (F.b 2 x) (F.b 2 x) = 0) ∧
      F.bochnerTanComp u p = bochnerLaplacian (𝓡 2) v p - v p ∧
      (∀ o : Manifold.Orientation (𝓡 2) (Ellipsoid one_pos one_pos one_pos) (Fin 2),
        bochnerLaplacian (𝓡 2) v p - v p =
          hodgeLaplacianVec o (by decide : 1 + 1 = 2) v p) := by
  intro F x
  have hxU : x ∈ ellipsoidOpenU₀ := (mem_ellipsoidOpenU_iff one_pos p).mp hp
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hX3, _, _, hRic⟩ :=
    ellipsoidAdaptedFrame_one_invariants hp
  have hrho : F.rho u x = 0 := by
    have hev : (fun q ↦ inner ℝ (F.b 2 q) (u q)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := hu3
    rw [AdaptedOrthonormalFrameOn.rho_def]
    change mvfderiv 𝓘(ℝ, EllipsoidAmbient) (fun q ↦ inner ℝ (F.b 2 q) (u q)) x (F.b 2 x) -
      inner ℝ (F.X₃ x) (u x) = 0
    rw [hev.mvfderiv_eq, mvfderiv_const, zero_apply, hX3, inner_zero_left, sub_zero]
  have hq : F.q_tan u p = 0 := by
    have h0 : mvfderiv 𝓘(ℝ, EllipsoidAmbient) (fun q ↦ inner ℝ (F.b 0 q) (u q)) x
        (F.b 2 x) = 0 := (hconst 0).self_of_nhds
    have h1 : mvfderiv 𝓘(ℝ, EllipsoidAmbient) (fun q ↦ inner ℝ (F.b 1 q) (u q)) x
        (F.b 2 x) = 0 := (hconst 1).self_of_nhds
    rw [AdaptedOrthonormalFrameOn.q_tan_def]
    change mvfderiv 𝓘(ℝ, EllipsoidAmbient) (fun q ↦ inner ℝ (F.b 0 q) (u q)) x (F.b 2 x) •
        F.bz 0 p +
      mvfderiv 𝓘(ℝ, EllipsoidAmbient) (fun q ↦ inner ℝ (F.b 1 q) (u q)) x (F.b 2 x) •
        F.bz 1 p = 0
    rw [h0, h1, zero_smul, zero_smul, add_zero]
  have hhes : ∀ j : Fin 2, hessian 𝓘(ℝ, EllipsoidAmbient)
      (fun q ↦ inner ℝ (F.b j.castSucc q) (u q)) x (F.b 2 x) (F.b 2 x) = 0 := fun j ↦ by
    have hφ2 : ContMDiffAt 𝓘(ℝ, EllipsoidAmbient) 𝓘(ℝ) 2
        (fun q ↦ inner ℝ (F.b j.castSucc q) (u q)) x :=
      ((F.contMDiffOn_inner_b hu j.castSucc).contMDiffAt
        (isOpen_ellipsoidOpenU₀.mem_nhds hxU)).of_le (by simp)
    have hm := F.mvfderiv_b2_b2_eq_hessian_add_X₃ hxU hφ2
    have hev : (fun q ↦ mvfderiv 𝓘(ℝ, EllipsoidAmbient)
        (fun r ↦ inner ℝ (F.b j.castSucc r) (u r)) q (F.b 2 q)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      hconst j
    rw [hev.mvfderiv_eq, mvfderiv_const, zero_apply, hX3, map_zero] at hm
    linarith
  have hbt' : F.bochnerTanComp u p = bochnerLaplacian (𝓡 2) v p - v p := by
    rw [sphere_bochnerTanComp_eq_of_hhes hp hu hv huv hhes, hq, smul_zero, add_zero]
  have hHodge : ∀ o : Manifold.Orientation (𝓡 2) (Ellipsoid one_pos one_pos one_pos) (Fin 2),
      bochnerLaplacian (𝓡 2) v p - v p = hodgeLaplacianVec o (by decide : 1 + 1 = 2) v p :=
    fun o ↦ by
      rw [hodgeLaplacianVec_eq_bochnerLaplacian_sub_ricciOp o (by decide : 1 + 1 = 2) hv p, hRic v]
  exact ⟨hrho, hq, hhes, hbt', hHodge⟩

/-- Along the spherical parametrization `ψ = ellipsoidSphericalMap 1` (`a = 1`, `y₃ > 0`,
`sin y₂ > 0`), the coordinate vectors map to rescaled orthonormal frame vectors:
`∂_{y₁} = y₃ sin(y₂) b^1`, `∂_{y₂} = y₃ b^2`, `∂_{y₃} = b^3`. -/
theorem fderiv_ellipsoidSphericalMap_one_coord {y : Fin 3 → ℝ}
    (hy₃ : 0 < y 2) (hy₂ : 0 < Real.sin (y 1)) :
    let ψ := ellipsoidSphericalMap 1
    fderiv ℝ ψ y (Pi.single 0 1) = (y 2 * Real.sin (y 1)) • ellipsoidFrameB 1 (ψ y) 0 ∧
      fderiv ℝ ψ y (Pi.single 1 1) = y 2 • ellipsoidFrameB 1 (ψ y) 1 ∧
      fderiv ℝ ψ y (Pi.single 2 1) = ellipsoidFrameB 1 (ψ y) 2 := by
  intro ψ
  obtain ⟨hV0, hV1, hV2⟩ := ellipsoidCoordFrameKehys_eq one_pos hy₃ hy₂
  simp only [one_pow, one_mul, mul_one, sub_self, zero_mul, zero_div, zero_smul, zero_add,
    div_one, ellipsoidLambda_one] at hV0 hV1 hV2
  have hf0 := fderiv_ellipsoidSphericalMap_kehys one_pos hy₃ hy₂ 0
  have hf1 := fderiv_ellipsoidSphericalMap_kehys one_pos hy₃ hy₂ 1
  have hf2 := fderiv_ellipsoidSphericalMap_kehys one_pos hy₃ hy₂ 2
  rw [hV0, map_smul] at hf0
  rw [hV1, map_smul] at hf1
  rw [hV2, one_smul] at hf2
  refine ⟨?_, ?_, hf2⟩
  · have h := congrArg ((y 2 * Real.sin (y 1)) • ·) hf0
    rw [smul_smul, mul_one_div_cancel (mul_ne_zero hy₃.ne' hy₂.ne'), one_smul] at h
    dsimp only [ψ]
    exact h
  · have h := congrArg (y 2 • ·) hf1
    rw [smul_smul, mul_one_div_cancel hy₃.ne', one_smul] at h
    dsimp only [ψ]
    exact h

/-- **Unit sphere (`a = 1`) comparison, coordinate extension (`laplace.tex`, lines 955–960)**:
for the coordinate-vector extension `\hat u = c₁(y₁, y₂) ∂_{y₁} + c₂(y₁, y₂) ∂_{y₂}` near
`y = ![z₀, z₁, 1]` (`0 < sin z₁`), `ρ(\hat u) = 0`, `q_tan(\hat u) = v`,
`(∇² \hat u^j)(b³, b³) = 0`, and `π(Δ_B \hat u) = Δ_B v + v` (matching `L v` when `div(v) = 0`
near `p`). -/
theorem sphere_bochnerTanComp_coord_extension (z : EuclideanSpace ℝ (Fin 2))
    (hz : 0 < Real.sin (z 1))
    {u : Π x : EllipsoidAmbient, TangentSpace 𝓘(ℝ, EllipsoidAmbient) x}
    (hu : ContMDiff 𝓘(ℝ, EllipsoidAmbient) 𝓘(ℝ, EllipsoidAmbient).tangent ∞ (T% u))
    {v : Π q : Ellipsoid one_pos one_pos one_pos, TangentSpace (𝓡 2) q}
    (hv : ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (T% v))
    (huv : ∀ᶠ q in 𝓝 (ellipsoidSphericalChart one_pos z),
      u (ellipsoidCoe q) = mfderiv (𝓡 2) 𝓘(ℝ, EllipsoidAmbient) ellipsoidCoe q (v q))
    (c₁ c₂ : ℝ → ℝ → ℝ)
    (hcoord : ∀ᶠ w in 𝓝 (![z 0, z 1, 1] : Fin 3 → ℝ),
      tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) (ellipsoidSphericalMap 1 w)
          (u (ellipsoidSphericalMap 1 w)) =
        c₁ (w 0) (w 1) • fderiv ℝ (ellipsoidSphericalMap 1) w (Pi.single 0 1) +
          c₂ (w 0) (w 1) • fderiv ℝ (ellipsoidSphericalMap 1) w (Pi.single 1 1)) :
    let F := ellipsoidAdaptedFrame one_pos
    let p := ellipsoidSphericalChart one_pos z
    let x := ellipsoidCoe (hA := one_pos) (hB := one_pos) (hC := one_pos) p
    F.rho u x = 0 ∧ F.q_tan u p = v p ∧
      (∀ j : Fin 2, hessian 𝓘(ℝ, EllipsoidAmbient)
        (fun q ↦ inner ℝ (F.b j.castSucc q) (u q)) x (F.b 2 x) (F.b 2 x) = 0) ∧
      F.bochnerTanComp u p = bochnerLaplacian (𝓡 2) v p + v p ∧
      ((∀ᶠ q in 𝓝 p, divergence (𝓡 2) v q = 0) →
        F.bochnerTanComp u p = symmetricLaplacian (𝓡 2) v p) := by
  intro F p x
  let y : Fin 3 → ℝ := ![z 0, z 1, 1]
  let ψ := ellipsoidSphericalMap 1
  have hp : p ∈ ellipsoidOpenU one_pos := ellipsoidSphericalChart_mem_openU one_pos hz
  have hx_eq : x = ψ y := ellipsoidCoe_sphericalChart one_pos z
  have hxU : x ∈ ellipsoidOpenU₀ := (mem_ellipsoidOpenU_iff one_pos p).mp hp
  have hf : IsIsometricImmersion (𝓡 2) 𝓘(ℝ, EllipsoidAmbient) ∞
      (ellipsoidCoe (hA := one_pos) (hB := one_pos) (hC := one_pos)) :=
    isIsometricImmersion_ellipsoidCoe one_pos one_pos one_pos
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hX3, _, _, hRic⟩ :=
    ellipsoidAdaptedFrame_one_invariants hp
  let O_y : Set (Fin 3 → ℝ) := {w | 0 < w 2 ∧ 0 < Real.sin (w 1)}
  have hO_y : IsOpen O_y :=
    (isOpen_lt continuous_const (continuous_apply 2)).inter
      (isOpen_lt continuous_const (Real.continuous_sin.comp (continuous_apply 1)))
  have hy_mem : y ∈ O_y := ⟨one_pos, hz⟩
  let φ : Fin 3 → EllipsoidAmbient → ℝ := fun k q ↦ inner ℝ (F.b k q) (u q)
  let U : Fin 3 → (Fin 3 → ℝ) → ℝ := fun k w ↦ φ k (ψ w)
  have hU_pt : ∀ᶠ w in 𝓝 y, w ∈ O_y ∧
      U 0 w = c₁ (w 0) (w 1) * (w 2 * Real.sin (w 1)) ∧
      U 1 w = c₂ (w 0) (w 1) * w 2 ∧ U 2 w = 0 := by
    filter_upwards [hO_y.mem_nhds hy_mem, hcoord] with w ⟨hw₃, hw₂⟩ hw_coord
    have hwU : ψ w ∈ ellipsoidOpenU₀ := ellipsoidSphericalMap_mem_openU₀ one_pos hw₃ hw₂
    obtain ⟨hd0, hd1, _⟩ := fderiv_ellipsoidSphericalMap_one_coord hw₃ hw₂
    have horth := orthonormal_iff_ite.mp (orthonormal_ellipsoidFrameB 1 hwU)
    have hcomp (k : Fin 3) : U k w =
        c₁ (w 0) (w 1) * (w 2 * Real.sin (w 1)) * (if k = 0 then (1 : ℝ) else 0) +
          c₂ (w 0) (w 1) * w 2 * (if k = 1 then (1 : ℝ) else 0) := by
      dsimp only [U, φ]
      rw [TauCeti.Manifold.inner_tangentSpace_vectorSpace, ellipsoidAdaptedFrame_b_fromTangentSpace,
        show NormedSpace.fromTangentSpace = tangentSpaceCastModel 𝓘(ℝ, EllipsoidAmbient) from rfl,
        hw_coord, hd0, hd1, smul_smul, smul_smul, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, horth k 0, horth k 1]
    refine ⟨⟨hw₃, hw₂⟩, ?_, ?_, ?_⟩
    · simpa using hcomp 0
    · simpa using hcomp 1
    · simpa using hcomp 2
  have hrho : F.rho u x = 0 := by
    have hψ_fd : HasFDerivAt ψ
        ((ellipsoidSphericalMapCLE one_pos (y := y) one_pos hz :
          (Fin 3 → ℝ) →L[ℝ] EllipsoidAmbient)) y := by
      rw [ellipsoidSphericalMapCLE_coe one_pos one_pos hz]
      exact (contDiff_ellipsoidSphericalMap 1).contDiffAt.differentiableAt (by simp) |>.hasFDerivAt
    have hs := (contDiff_ellipsoidSphericalMap 1).contDiffAt.hasStrictFDerivAt hψ_fd (by simp)
    have hU2_ev : U 2 =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := hU_pt.mono fun _ h ↦ h.2.2.2
    have hφ2_ev : φ 2 =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      rw [hx_eq]
      filter_upwards [hs.localInverse_tendsto.eventually hU2_ev, hs.eventually_right_inverse] with
        q hq1 hq2
      rw [← hq2]
      exact hq1
    rw [AdaptedOrthonormalFrameOn.rho_def]
    change mvfderiv 𝓘(ℝ, EllipsoidAmbient) (φ 2) x (F.b 2 x) - inner ℝ (F.X₃ x) (u x) = 0
    rw [hφ2_ev.mvfderiv_eq, mvfderiv_const, zero_apply, hX3, inner_zero_left, sub_zero]
  let π₀₁ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun w ↦ ![w 0, w 1, 1]
  have hπ_cd : ContDiff ℝ ∞ π₀₁ := contDiff_pi.mpr fun k ↦ by
    fin_cases k
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).contDiff
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).contDiff
    · exact contDiff_const
  have hπ_y : π₀₁ y = y := by ext k; fin_cases k <;> rfl
  have hπ_tend : Tendsto π₀₁ (𝓝 y) (𝓝 y) := hπ_y ▸ hπ_cd.continuous.continuousAt.tendsto
  let g : Fin 2 → (Fin 3 → ℝ) → ℝ := fun j w ↦ U j.castSucc (π₀₁ w)
  have hU_lin (j : Fin 2) : U j.castSucc =ᶠ[𝓝 y] fun w ↦ w 2 * g j w := by
    filter_upwards [hU_pt, hπ_tend.eventually hU_pt] with w hw hπw
    have hw0 : (π₀₁ w) 0 = w 0 := rfl
    have hw1 : (π₀₁ w) 1 = w 1 := rfl
    have hw2 : (π₀₁ w) 2 = 1 := rfl
    dsimp only [g]
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> [left; right] <;> rfl
    rcases hj with rfl | rfl
    · change U 0 w = w 2 * U 0 (π₀₁ w)
      rw [hw.2.1, hπw.2.1, hw0, hw1, hw2, one_mul]; ring
    · change U 1 w = w 2 * U 1 (π₀₁ w)
      rw [hw.2.2.1, hπw.2.2.1, hw0, hw1, hw2, mul_one]; ring
  have hU_diff_on (k : Fin 3) : ∀ w ∈ O_y, ContDiffAt ℝ ∞ (U k) w := fun w ⟨hw₃, hw₂⟩ ↦
    (contMDiffAt_iff_contDiffAt.mp ((F.contMDiffOn_inner_b hu k).contMDiffAt
      (isOpen_ellipsoidOpenU₀.mem_nhds
        (ellipsoidSphericalMap_mem_openU₀ one_pos hw₃ hw₂)))).comp w
      (contDiff_ellipsoidSphericalMap 1).contDiffAt
  have hg_cd (j : Fin 2) : ∀ᶠ w in 𝓝 y, ContDiffAt ℝ ∞ (g j) w := by
    filter_upwards [hπ_tend.eventually (hO_y.mem_nhds hy_mem)] with w hw
    exact (hU_diff_on j.castSucc (π₀₁ w) hw).comp w hπ_cd.contDiffAt
  have hg_deriv (j : Fin 2) : ∀ᶠ w in 𝓝 y, fderiv ℝ (g j) w (Pi.single 2 1) = 0 := by
    filter_upwards [hg_cd j] with w hgw
    let γ : ℝ → Fin 3 → ℝ := fun t ↦ w + t • Pi.single 2 1
    have hγ : HasDerivAt γ (Pi.single 2 1) 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single (M := fun _ ↦ ℝ) 2 (1 : ℝ))).const_add
        w).congr_deriv (one_smul _ _)
    have hγ0 : γ 0 = w := by simp [γ]
    have hconst_g : (g j ∘ γ) = fun _ ↦ g j w := by
      funext t
      have hpi : π₀₁ (γ t) = π₀₁ w := by ext k; fin_cases k <;> simp [π₀₁, γ]
      simp [g, hpi]
    have hd0 : HasDerivAt (g j ∘ γ) 0 0 := hconst_g ▸ hasDerivAt_const 0 (g j w)
    have hfd : HasFDerivAt (g j) (fderiv ℝ (g j) w) (γ 0) := by
      rw [hγ0]; exact (hgw.differentiableAt (by simp)).hasFDerivAt
    exact (hfd.comp_hasDerivAt 0 hγ).unique hd0
  have hmvf_ev (j : Fin 2) :
      (fun w ↦ mvfderiv 𝓘(ℝ, EllipsoidAmbient) (φ j.castSucc) (ψ w) (F.b 2 (ψ w))) =ᶠ[𝓝 y]
        g j := by
    have hmul_ev : ∀ᶠ w in 𝓝 y, fderiv ℝ (U j.castSucc) w (Pi.single 2 1) = g j w := by
      let p2 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
      filter_upwards [eventually_eventually_nhds.mpr (hU_lin j), hg_cd j, hg_deriv j] with
        w hw_eq hgw hdg
      have hmul : HasFDerivAt (fun q : Fin 3 → ℝ ↦ q 2 * g j q)
          ((g j w) • p2 + w 2 • fderiv ℝ (g j) w) w :=
        (p2.hasFDerivAt.mul (hgw.differentiableAt (by simp)).hasFDerivAt).congr_fderiv (by
          ext v; simp [p2]; ring)
      rw [Filter.EventuallyEq.fderiv_eq hw_eq, hmul.fderiv]; simp [p2, hdg]
    filter_upwards [hO_y.mem_nhds hy_mem, hmul_ev] with w ⟨hw₃, hw₂⟩ hw_der
    have hwU : ψ w ∈ ellipsoidOpenU₀ := ellipsoidSphericalMap_mem_openU₀ one_pos hw₃ hw₂
    have hφ_md : DifferentiableAt ℝ (φ j.castSucc) (ψ w) :=
      (contMDiffAt_iff_contDiffAt.mp ((F.contMDiffOn_inner_b hu j.castSucc).contMDiffAt
        (isOpen_ellipsoidOpenU₀.mem_nhds hwU))).differentiableAt (by simp)
    have hbm := (mvfderiv_sphericalMap_b one_pos hw₃ hw₂ hφ_md).2.2
    simp only [one_pow, sub_self, zero_mul, zero_div, ellipsoidLambda_one, div_one, one_mul,
      zero_add] at hbm
    dsimp only [U, ψ, Function.comp_def] at hw_der
    dsimp only [Function.comp_def] at hbm
    rw [hbm, hw_der]
  have hq : F.q_tan u p = v p := by
    have hcomp (j : Fin 2) :
        mvfderiv 𝓘(ℝ, EllipsoidAmbient) (φ j.castSucc) x (F.b 2 x) =
          inner ℝ (F.bz j p) (v p) := by
      have h0 := (hmvf_ev j).self_of_nhds
      dsimp only at h0
      rw [← hx_eq] at h0
      rw [h0]
      change U j.castSucc (π₀₁ y) = _
      rw [hπ_y]
      dsimp only [U, φ]
      rw [← hx_eq, huv.self_of_nhds, ← F.tangent_adapted p hp j, hf.inner_mfderiv]
    have h0 := hcomp 0
    have h1 := hcomp 1
    simp only [Fin.castSucc_zero, Fin.castSucc_one] at h0 h1
    rw [AdaptedOrthonormalFrameOn.q_tan_def]
    change mvfderiv 𝓘(ℝ, EllipsoidAmbient) (φ 0) x (F.b 2 x) • F.bz 0 p +
        mvfderiv 𝓘(ℝ, EllipsoidAmbient) (φ 1) x (F.b 2 x) • F.bz 1 p = v p
    rw [h0, h1]
    have hv_repr := F.bz_repr hp (v p)
    rw [Fin.sum_univ_two] at hv_repr
    exact hv_repr.symm
  have hhes : ∀ j : Fin 2, hessian 𝓘(ℝ, EllipsoidAmbient)
      (fun q ↦ inner ℝ (F.b j.castSucc q) (u q)) x (F.b 2 x) (F.b 2 x) = 0 := fun j ↦ by
    have hφ2 : ContMDiffAt 𝓘(ℝ, EllipsoidAmbient) 𝓘(ℝ) 2 (φ j.castSucc) x :=
      ((F.contMDiffOn_inner_b hu j.castSucc).contMDiffAt
        (isOpen_ellipsoidOpenU₀.mem_nhds hxU)).of_le (by simp)
    have hm := F.mvfderiv_b2_b2_eq_hessian_add_X₃ hxU hφ2
    let φ' : EllipsoidAmbient → ℝ :=
      fun q ↦ mvfderiv 𝓘(ℝ, EllipsoidAmbient) (φ j.castSucc) q (F.b 2 q)
    have hφ'_md : DifferentiableAt ℝ φ' (ψ y) :=
      (contMDiffAt_iff_contDiffAt.mp ((F.contMDiffOn_mvfderiv_inner_b hu j.castSucc 2).contMDiffAt
        (isOpen_ellipsoidOpenU₀.mem_nhds (hx_eq ▸ hxU)))).differentiableAt (by simp)
    have hm2 := (mvfderiv_sphericalMap_b one_pos one_pos hz hφ'_md).2.2
    simp only [one_pow, sub_self, zero_mul, zero_div, ellipsoidLambda_one, div_one, one_mul,
      zero_add] at hm2
    have hder0 : fderiv ℝ (φ' ∘ ψ) y (Pi.single 2 1) = 0 := by
      dsimp only [φ', Function.comp_def]
      rw [(hmvf_ev j).fderiv_eq, (hg_deriv j).self_of_nhds]
    rw [hder0] at hm2
    dsimp only [ψ] at hx_eq
    rw [← hx_eq] at hm2
    change mvfderiv 𝓘(ℝ, EllipsoidAmbient) φ' x (F.b 2 x) = 0 at hm2
    change mvfderiv 𝓘(ℝ, EllipsoidAmbient) φ' x (F.b 2 x) = _ at hm
    rw [hm2, hX3, map_zero, add_zero] at hm
    exact hm.symm
  have hbt' : F.bochnerTanComp u p = bochnerLaplacian (𝓡 2) v p + v p := by
    rw [sphere_bochnerTanComp_eq_of_hhes hp hu hv huv hhes, hq]
    module
  refine ⟨hrho, hq, hhes, hbt', fun hdiv ↦ ?_⟩
  rw [hbt', symmetricLaplacian_eq_bochnerLaplacian_add_mgradient_div_add_ricciOp hv p, hRic v]
  have hgrad : TauCeti.Manifold.mgradient (𝓡 2) (TauCeti.Manifold.divergence (𝓡 2) v) p = 0 := by
    refine ext_inner_right ℝ fun w ↦ ?_
    have hdiv_eq : TauCeti.Manifold.divergence (𝓡 2) v =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) := hdiv
    rw [TauCeti.Manifold.inner_mgradient, inner_zero_left, hdiv_eq.mvfderiv_eq, mvfderiv_const,
      zero_apply]
  rw [hgrad, add_zero]

end UnitSphereComparison

end Papers.arxiv_2405_11562
