module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aykut Has, Beyhan Yılmaz, "On non-Newtonian
   Helices in Multiplicative Euclidean Space", arXiv:2403.11282 (v1),
   https://arxiv.org/abs/2403.11282. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11282.CalculusAndFrenet

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Multiplicative Spherical Indicatrices in $\mathbb{E}_*^3$

Formalizes Section 4.1 (Propositions 4.1, 4.3, 4.4, 4.6, 4.7, 4.9 and Theorems 4.2, 4.5, 4.8)
of Has & Yılmaz, *On non-Newtonian Helices in Multiplicative Euclidean Space*, `arXiv:2403.11282v1`.

## Main declarations

- `Papers.arxiv_2403_11282.tangentIndicatrix`, `normalIndicatrix`, `binormalIndicatrix`:
  the multiplicative spherical indicatrices $\mathbf{x}_t = \mathbf{t}$,
  $\mathbf{x}_n = \mathbf{n}$, and $\mathbf{x}_b = \mathbf{b}$ on $\mathbb{S}_*^2$.
- `Papers.arxiv_2403_11282.mulTorsionCurvatureRatio`, `mulSlantRatio`, `mulCladRatio`,
  `mulGCladRatio`: the multiplicative curvature-torsion invariants $f$, $\sigma$, $\Gamma$, and
  $\psi$.
- `Papers.arxiv_2403_11282.tangentIndicatrix_arcLength`, `tangentIndicatrix_frenet_vectors`,
  `tangentIndicatrix_curvatures`: arc length, Frenet frame, curvature, and torsion of
  $\mathbf{x}_t$ (Proposition 4.1, Theorem 4.2, Proposition 4.3).
- `Papers.arxiv_2403_11282.normalIndicatrix_arcLength`, `normalIndicatrix_frenet_vectors`,
  `normalIndicatrix_frenet_vectors_div_free`, `normalIndicatrix_curvatures`: arc length, Frenet
  frame, curvature, and torsion of $\mathbf{x}_n$ (Proposition 4.4, Theorem 4.5, Proposition 4.6).
- `Papers.arxiv_2403_11282.binormalIndicatrix_arcLength`, `binormalIndicatrix_frenet_vectors`,
  `binormalIndicatrix_curvatures`: arc length, Frenet frame, curvature, and torsion of
  $\mathbf{x}_b$ (Proposition 4.7, Theorem 4.8, Proposition 4.9).

## Formalization Notes

See `README.md#formalization-notes` for source sign and exponent notes in Section 4.1
(Theorem 4.5 $B_n$ sign and $\sigma \neq 0_*$ guard, Proposition 4.6 Eq. (11) exponents in
$\kappa_n, \tau_n, \Gamma$, Proposition 4.9 $\tau_b$ argument $\log f(s)$, and Proposition 4.1
missing $\log$ in the exponential display).
-/

public section

open Filter Set Topology WithLp
open scoped ContDiff Matrix RealInnerProductSpace

namespace Papers.arxiv_2403_11282

open RStar

section Definitions

/-- Multiplicative tangent indicatrix $\mathbf{x}_t(s) = \mathbf{t}(s)$ of a curve $\mathbf{x}$.
-/
noncomputable def tangentIndicatrix (x : RStar → EStar3) : RStar → EStar3 :=
  mulTangent x

/-- Multiplicative principal normal indicatrix $\mathbf{x}_n(s) = \mathbf{n}(s)$ of a curve
$\mathbf{x}$. -/
noncomputable def normalIndicatrix (x : RStar → EStar3) : RStar → EStar3 :=
  mulNormal x

/-- Multiplicative binormal indicatrix $\mathbf{x}_b(s) = \mathbf{b}(s)$ of a curve $\mathbf{x}$.
-/
noncomputable def binormalIndicatrix (x : RStar → EStar3) : RStar → EStar3 :=
  mulBinormal x

theorem tangentIndicatrix_def (x : RStar → EStar3) : tangentIndicatrix x = mulTangent x := by rfl
theorem normalIndicatrix_def (x : RStar → EStar3) : normalIndicatrix x = mulNormal x := by rfl
theorem binormalIndicatrix_def (x : RStar → EStar3) : binormalIndicatrix x = mulBinormal x := by
  rfl
@[simp] theorem tangentIndicatrix_apply (x : RStar → EStar3) (s : RStar) :
    tangentIndicatrix x s = mulTangent x s := by rfl
@[simp] theorem normalIndicatrix_apply (x : RStar → EStar3) (s : RStar) :
    normalIndicatrix x s = mulNormal x s := by rfl
@[simp] theorem binormalIndicatrix_apply (x : RStar → EStar3) (s : RStar) :
    binormalIndicatrix x s = mulBinormal x s := by rfl
/-- Multiplicative torsion-to-curvature ratio $f(s) = \tau(s) /_* \kappa(s)$. -/
noncomputable def mulTorsionCurvatureRatio (x : RStar → EStar3) (s : RStar) : RStar :=
  divStar (mulTorsion x s) (mulCurvature x s)
theorem mulTorsionCurvatureRatio_def (x : RStar → EStar3) (s : RStar) :
    mulTorsionCurvatureRatio x s = divStar (mulTorsion x s) (mulCurvature x s) := by rfl

@[simp]
theorem logStar_mulTorsionCurvatureRatio (x : RStar → EStar3) (s : RStar) :
    logStar (mulTorsionCurvatureRatio x s) =
      logStar (mulTorsion x s) / logStar (mulCurvature x s) :=
  logStar_divStar _ _

/-- Multiplicative slant-helix ratio
$\sigma(s) = f^*(s) /_* (\kappa(s) \cdot_* (e +_* f^{2*}(s))^{\frac{3}{2}*})$. -/
noncomputable def mulSlantRatio (x : RStar → EStar3) (s : RStar) : RStar :=
  divStar (mulStarDeriv (mulTorsionCurvatureRatio x) s)
    (mulStar (mulCurvature x s)
      (rpowStar (addStar oneStar (powStar (mulTorsionCurvatureRatio x s) 2)) ((3 : ℝ) / 2)))

theorem mulSlantRatio_def (x : RStar → EStar3) (s : RStar) :
    mulSlantRatio x s = divStar (mulStarDeriv (mulTorsionCurvatureRatio x) s)
      (mulStar (mulCurvature x s)
        (rpowStar (addStar oneStar (powStar (mulTorsionCurvatureRatio x s) 2))
          ((3 : ℝ) / 2))) := by rfl

@[simp]
theorem logStar_mulSlantRatio (x : RStar → EStar3) (s : RStar) :
    logStar (mulSlantRatio x s) =
      logStar (mulStarDeriv (mulTorsionCurvatureRatio x) s) /
        (logStar (mulCurvature x s) *
          (1 + logStar (mulTorsionCurvatureRatio x s) ^ 2) ^ ((3 : ℝ) / 2)) := by
  simp [mulSlantRatio_def]

/-- Equivalence of `mulSlantRatio` with the paper's slant-helix expression Eq. (12)
$\sigma(s) = [\kappa^{2*}(s) /_* (\kappa^{2*}(s) +_* \tau^{2*}(s))^{\frac{3}{2}*}] \cdot_*
(\tau(s) /_* \kappa(s))^*$ when $\log_* \kappa(s) > 0$. -/
theorem mulSlantRatio_eq_paper_formula {x : RStar → EStar3} {s : RStar}
    (hκ : 0 < logStar (mulCurvature x s)) :
    mulSlantRatio x s =
      mulStar
        (divStar (powStar (mulCurvature x s) 2)
          (rpowStar (addStar (powStar (mulCurvature x s) 2) (powStar (mulTorsion x s) 2))
            ((3 : ℝ) / 2)))
        (mulStarDeriv (mulTorsionCurvatureRatio x) s) := by
  have hrpow : ∀ y : ℝ, 0 < y → y ^ ((3 : ℝ) / 2) = y * Real.sqrt y := fun y hy ↦ by
    rw [show ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hy, Real.rpow_one,
      Real.sqrt_eq_rpow]
  set k := logStar (mulCurvature x s)
  set t := logStar (mulTorsion x s)
  have hk0 : k ≠ 0 := hκ.ne'
  have hsum : k ^ 2 + t ^ 2 = k ^ 2 * (1 + (t / k) ^ 2) := by field_simp [hk0]
  have hsqrt : Real.sqrt (k ^ 2 + t ^ 2) = k * Real.sqrt (1 + (t / k) ^ 2) := by
    rw [hsum, Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hκ.le]
  apply logStar_injective
  simp only [logStar_mulSlantRatio, logStar_mulTorsionCurvatureRatio, logStar_mulStar,
    logStar_divStar, logStar_powStar, logStar_rpowStar, logStar_addStar]
  change logStar (mulStarDeriv (mulTorsionCurvatureRatio x) s) /
      (k * (1 + (t / k) ^ 2) ^ ((3 : ℝ) / 2)) =
    k ^ 2 / (k ^ 2 + t ^ 2) ^ ((3 : ℝ) / 2) *
      logStar (mulStarDeriv (mulTorsionCurvatureRatio x) s)
  rw [hrpow _ (by positivity), hrpow _ (by positivity), hsqrt, hsum]
  have hs1 : Real.sqrt (1 + (t / k) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h1pos : 1 + (t / k) ^ 2 ≠ 0 := by positivity
  field_simp [hk0, hs1, h1pos]

/-- Multiplicative clad-helix ratio
$\Gamma(s) = \sigma^*(s) /_* (\kappa(s) \cdot_* (e +_* f^{2*}(s))^{\frac{1}{2}*} \cdot_*
(e +_* \sigma^{2*}(s))^{\frac{3}{2}*})$. -/
noncomputable def mulCladRatio (x : RStar → EStar3) (s : RStar) : RStar :=
  divStar (mulStarDeriv (mulSlantRatio x) s)
    (mulStar
      (mulStar (mulCurvature x s)
        (rpowStar (addStar oneStar (powStar (mulTorsionCurvatureRatio x s) 2)) ((1 : ℝ) / 2)))
      (rpowStar (addStar oneStar (powStar (mulSlantRatio x s) 2)) ((3 : ℝ) / 2)))

theorem mulCladRatio_def (x : RStar → EStar3) (s : RStar) :
    mulCladRatio x s = divStar (mulStarDeriv (mulSlantRatio x) s)
      (mulStar
        (mulStar (mulCurvature x s)
          (rpowStar (addStar oneStar (powStar (mulTorsionCurvatureRatio x s) 2)) ((1 : ℝ) / 2)))
        (rpowStar (addStar oneStar (powStar (mulSlantRatio x s) 2)) ((3 : ℝ) / 2))) := by rfl

@[simp]
theorem logStar_mulCladRatio (x : RStar → EStar3) (s : RStar) :
    logStar (mulCladRatio x s) =
      logStar (mulStarDeriv (mulSlantRatio x) s) /
        (logStar (mulCurvature x s) *
          (1 + logStar (mulTorsionCurvatureRatio x s) ^ 2) ^ ((1 : ℝ) / 2) *
          (1 + logStar (mulSlantRatio x s) ^ 2) ^ ((3 : ℝ) / 2)) := by
  simp [mulCladRatio_def]

/-- Multiplicative g-clad-helix ratio
$\psi(s) = \Gamma^*(s) /_* ((\kappa^{2*}(s) +_* \tau^{2*}(s))^{\frac{1}{2}*} \cdot_*
(e +_* \sigma^{2*}(s))^{\frac{1}{2}*} \cdot_* (e +_* \Gamma^{2*}(s))^{\frac{3}{2}*})$. -/
noncomputable def mulGCladRatio (x : RStar → EStar3) (s : RStar) : RStar :=
  divStar (mulStarDeriv (mulCladRatio x) s)
    (mulStar
      (mulStar
        (rpowStar (addStar (powStar (mulCurvature x s) 2) (powStar (mulTorsion x s) 2))
          ((1 : ℝ) / 2))
        (rpowStar (addStar oneStar (powStar (mulSlantRatio x s) 2)) ((1 : ℝ) / 2)))
      (rpowStar (addStar oneStar (powStar (mulCladRatio x s) 2)) ((3 : ℝ) / 2)))

theorem mulGCladRatio_def (x : RStar → EStar3) (s : RStar) :
    mulGCladRatio x s = divStar (mulStarDeriv (mulCladRatio x) s)
      (mulStar
        (mulStar
          (rpowStar (addStar (powStar (mulCurvature x s) 2) (powStar (mulTorsion x s) 2))
            ((1 : ℝ) / 2))
          (rpowStar (addStar oneStar (powStar (mulSlantRatio x s) 2)) ((1 : ℝ) / 2)))
        (rpowStar (addStar oneStar (powStar (mulCladRatio x s) 2)) ((3 : ℝ) / 2))) := by rfl

@[simp]
theorem logStar_mulGCladRatio (x : RStar → EStar3) (s : RStar) :
    logStar (mulGCladRatio x s) =
      logStar (mulStarDeriv (mulCladRatio x) s) /
        ((logStar (mulCurvature x s) ^ 2 + logStar (mulTorsion x s) ^ 2) ^ ((1 : ℝ) / 2) *
          (1 + logStar (mulSlantRatio x s) ^ 2) ^ ((1 : ℝ) / 2) *
          (1 + logStar (mulCladRatio x s) ^ 2) ^ ((3 : ℝ) / 2)) := by
  simp [mulGCladRatio_def]

end Definitions

section SphereMembership

private lemma isUnitStar_mem_mulSphere2 {p : EStar3} (hp : IsUnitStar p) : p ∈ MulSphere2 := by
  rw [mem_mulSphere2_iff_toEuclidean, Metric.mem_sphere, dist_zero_right]
  exact (isUnitStar_iff_norm_toEuclidean p).mp hp

theorem tangentIndicatrix_mem_mulSphere2 {x : RStar → EStar3} {I : Set RStar}
    (hunit : IsUnitSpeedMulCurve x I) {s : RStar} (hs : s ∈ I) :
    tangentIndicatrix x s ∈ MulSphere2 :=
  isUnitStar_mem_mulSphere2 (mulTangent_isUnitStar hunit hs)

theorem normalIndicatrix_mem_mulSphere2 {x : RStar → EStar3} {I : Set RStar}
    (hopen : IsOpen (logStar '' I)) (hsmooth : IsMulSmoothOn x I 2)
    (hunit : IsUnitSpeedMulCurve x I) {s : RStar} (hs : s ∈ I)
    (hκ : mulCurvature x s ≠ zeroStar) : normalIndicatrix x s ∈ MulSphere2 :=
  isUnitStar_mem_mulSphere2 (mulNormal_isUnitStar hopen hsmooth hunit hs hκ)

theorem binormalIndicatrix_mem_mulSphere2 {x : RStar → EStar3} {I : Set RStar}
    (hopen : IsOpen (logStar '' I)) (hsmooth : IsMulSmoothOn x I 2)
    (hunit : IsUnitSpeedMulCurve x I) {s : RStar} (hs : s ∈ I)
    (hκ : mulCurvature x s ≠ zeroStar) : binormalIndicatrix x s ∈ MulSphere2 :=
  isUnitStar_mem_mulSphere2 (mulBinormal_isUnitStar hopen hsmooth hunit hs hκ)

end SphereMembership

section MovingFrameHelpers

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma cross_orthonormal_triple {e₁ e₂ e₃ : ℝ³}
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0)
    (h3 : toLp 2 (ofLp e₁ ⨯₃ ofLp e₂) = e₃) :
    toLp 2 (ofLp e₂ ⨯₃ ofLp e₃) = e₁ ∧ toLp 2 (ofLp e₃ ⨯₃ ofLp e₁) = e₂ := by
  have hd1 : ofLp e₁ ⬝ᵥ ofLp e₁ = 1 := by
    have h := real_inner_self_eq_norm_sq e₁
    rwa [h1, one_pow, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
  have hd2 : ofLp e₂ ⬝ᵥ ofLp e₂ = 1 := by
    have h := real_inner_self_eq_norm_sq e₂
    rwa [h2, one_pow, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
  have hd12 : ofLp e₁ ⬝ᵥ ofLp e₂ = 0 := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] using h12
  have hd21 : ofLp e₂ ⬝ᵥ ofLp e₁ = 0 := by rw [dotProduct_comm, hd12]
  refine ⟨?_, ?_⟩
  · ext i; rw [← h3, ofLp_toLp]
    have hcc := congrFun (cross_cross_eq_smul_sub_smul (ofLp e₁) (ofLp e₂) (ofLp e₂)) i
    have hanti : crossProduct (ofLp e₂) (crossProduct (ofLp e₁) (ofLp e₂)) i =
        -crossProduct (crossProduct (ofLp e₁) (ofLp e₂)) (ofLp e₂) i := by
      simpa [Pi.neg_apply] using (congrFun (cross_anticomm _ (ofLp e₂)) i).symm
    dsimp only [ofLp_toLp]; rw [hanti, hcc]; simp [hd2, hd12]
  · ext i; rw [← h3, ofLp_toLp]
    have hcc := congrFun (cross_cross_eq_smul_sub_smul (ofLp e₁) (ofLp e₂) (ofLp e₁)) i
    dsimp only [ofLp_toLp]; rw [hcc]; simp [hd1, hd21]

private abbrev MovingFrameSpec (η E₁ E₂ E₃ : ℝ → ℝ³) (v k₀ : ℝ → ℝ) (u : ℝ) : Prop :=
  ‖deriv η u‖ = v u ∧ deriv η u ≠ 0 ∧ InnerProductGeometry.curveNormalAccel η u ≠ 0 ∧
  InnerProductGeometry.curveTangent η u = E₁ u ∧
  InnerProductGeometry.principalNormal η u = E₂ u ∧
  InnerProductGeometry.curveBinormal η u = E₃ u ∧
  InnerProductGeometry.frenetCurvature η u = k₀ u

/-- Derives the Euclidean Frenet frame and curvature of a curve $\eta$ on an open set $U$ from an
orthonormal moving frame $(E_1, E_2, E_3)$ satisfying $\eta' = v E_1$ and $E_1' = v k_0 E_2$
($v, k_0 > 0$). -/
private lemma frenet_vectors_of_moving_frame {U : Set ℝ} (hU : IsOpen U) {η : ℝ → ℝ³}
    {E₁ E₂ E₃ : ℝ → ℝ³} {v k₀ : ℝ → ℝ}
    (hv_pos : ∀ u ∈ U, 0 < v u) (hk_pos : ∀ u ∈ U, 0 < k₀ u)
    (hv_diff : ∀ u ∈ U, DifferentiableAt ℝ v u)
    (hE₁_diff : ∀ u ∈ U, DifferentiableAt ℝ E₁ u)
    (hη' : ∀ u ∈ U, deriv η u = v u • E₁ u)
    (hE₁' : ∀ u ∈ U, deriv E₁ u = (v u * k₀ u) • E₂ u)
    (hE₁_norm : ∀ u ∈ U, ‖E₁ u‖ = 1) (hE₂_norm : ∀ u ∈ U, ‖E₂ u‖ = 1)
    (hE₁₂ : ∀ u ∈ U, ⟪E₁ u, E₂ u⟫ = 0)
    (hE_cross : ∀ u ∈ U, toLp 2 (ofLp (E₁ u) ⨯₃ ofLp (E₂ u)) = E₃ u) :
    ∀ u ∈ U, MovingFrameSpec η E₁ E₂ E₃ v k₀ u := by
  intro u hu
  have hvu : 0 < v u := hv_pos u hu
  have hku : 0 < k₀ u := hk_pos u hu
  have hspeed : ‖deriv η u‖ = v u := by
    rw [hη' u hu, norm_smul, Real.norm_eq_abs, abs_of_pos hvu, hE₁_norm u hu, mul_one]
  have hreg : deriv η u ≠ 0 := by rw [← norm_ne_zero_iff, hspeed]; exact hvu.ne'
  have hT : InnerProductGeometry.curveTangent η u = E₁ u := by
    rw [InnerProductGeometry.curveTangent_def, hspeed, hη' u hu, smul_smul,
      inv_mul_cancel₀ hvu.ne', one_smul]
  have hev_η' : deriv η =ᶠ[nhds u] fun r ↦ v r • E₁ r :=
    Filter.eventually_of_mem (hU.mem_nhds hu) hη'
  have hdd_has : HasDerivAt (fun r ↦ v r • E₁ r)
      (deriv v u • E₁ u + v u • ((v u * k₀ u) • E₂ u)) u := by
    have h1 := (hv_diff u hu).hasDerivAt.smul (hE₁_diff u hu).hasDerivAt
    rwa [hE₁' u hu, add_comm] at h1
  have hdd : deriv (deriv η) u = deriv v u • E₁ u + (v u ^ 2 * k₀ u) • E₂ u := by
    rw [hev_η'.deriv_eq, hdd_has.deriv, smul_smul]; ring_nf
  have hE₂₁ : ⟪E₂ u, E₁ u⟫ = 0 := by rw [real_inner_comm, hE₁₂ u hu]
  have hinner : ⟪deriv (deriv η) u, deriv η u⟫ = deriv v u * v u := by
    rw [hdd, hη' u hu, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hE₁_norm u hu, hE₂₁]; ring
  have hacc_eq : InnerProductGeometry.curveNormalAccel η u = (v u ^ 2 * k₀ u) • E₂ u := by
    rw [InnerProductGeometry.curveNormalAccel_def, hinner, hdd, hspeed, hη' u hu, smul_smul,
      smul_smul]
    have hc : (v u ^ 2)⁻¹ * (deriv v u * v u) * v u = deriv v u := by field_simp [hvu.ne']
    rw [hc, add_comm, add_sub_cancel_right]
  have hacc_norm : ‖InnerProductGeometry.curveNormalAccel η u‖ = v u ^ 2 * k₀ u := by
    rw [hacc_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hE₂_norm u hu, mul_one]
  have hacc : InnerProductGeometry.curveNormalAccel η u ≠ 0 := by
    rw [← norm_ne_zero_iff, hacc_norm]; positivity
  have hκ : InnerProductGeometry.frenetCurvature η u = k₀ u := by
    rw [InnerProductGeometry.frenetCurvature_def, hspeed, hacc_norm]; field_simp [hvu.ne']
  have hN : InnerProductGeometry.principalNormal η u = E₂ u := by
    rw [InnerProductGeometry.principalNormal_def, hacc_norm, hacc_eq, smul_smul,
      inv_mul_cancel₀ (by positivity), one_smul]
  have hB : InnerProductGeometry.curveBinormal η u = E₃ u := by
    rw [InnerProductGeometry.curveBinormal_def, hT, hN, hE_cross u hu]
  exact ⟨hspeed, hreg, hacc, hT, hN, hB, hκ⟩

/-- Derives the Euclidean torsion of a $C^3$ curve $\eta$ on an open set $U$ from an existing
moving-frame identification and the second derivative equation
$E_2' = -v k_0 E_1 + v \tau_0 E_3$. -/
private lemma frenet_torsion_of_moving_frame {U : Set ℝ} (hU : IsOpen U) {η : ℝ → ℝ³}
    (hη : ContDiffOn ℝ 3 η U) {E₁ E₂ E₃ : ℝ → ℝ³} {v k₀ τ₀ : ℝ → ℝ}
    (hv_pos : ∀ u ∈ U, 0 < v u)
    (hpoint : ∀ u ∈ U, MovingFrameSpec η E₁ E₂ E₃ v k₀ u)
    (hE₂' : ∀ u ∈ U, deriv E₂ u = -(v u * k₀ u) • E₁ u + (v u * τ₀ u) • E₃ u)
    (hE₃_norm : ∀ u ∈ U, ‖E₃ u‖ = 1) (hE₁₃ : ∀ u ∈ U, ⟪E₁ u, E₃ u⟫ = 0) :
    ∀ t ∈ U, InnerProductGeometry.frenetTorsion η t = τ₀ t := by
  intro t ht
  obtain ⟨hspeed, hreg, hacc, hT, hN, hB, hκ⟩ := hpoint t ht
  have hev_N : InnerProductGeometry.principalNormal η =ᶠ[nhds t] E₂ :=
    Filter.eventually_of_mem (hU.mem_nhds ht) fun u hu ↦ (hpoint u hu).2.2.2.2.1
  have hfs := InnerProductGeometry.frenet_serret_equations
    (hη.contDiffAt (hU.mem_nhds ht)) hreg hacc
  have hN'_eq : -(v t * k₀ t) • E₁ t + (v t * InnerProductGeometry.frenetTorsion η t) • E₃ t =
      -(v t * k₀ t) • E₁ t + (v t * τ₀ t) • E₃ t := by
    have h2 := hfs.2.1
    rw [hT, hB, hκ, hspeed, hev_N.deriv_eq, hE₂' t ht] at h2
    exact h2.symm
  have hinner3 := congrArg (fun w ↦ ⟪w, E₃ t⟫) hN'_eq
  simp only [inner_add_left, real_inner_smul_left, hE₁₃ t ht, mul_zero, zero_add,
    real_inner_self_eq_norm_sq, hE₃_norm t ht, one_pow, mul_one] at hinner3
  exact mul_left_cancel₀ (hv_pos t ht).ne' hinner3


private lemma hasDerivAt_sqrt_one_add_sq {g : ℝ → ℝ} {g' t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun u ↦ Real.sqrt (1 + g u ^ 2))
      (g t * g' / Real.sqrt (1 + g t ^ 2)) t := by
  have h1 : HasDerivAt (fun u ↦ 1 + g u ^ 2) (0 + (2 : ℝ) * g t ^ (2 - 1) * g') t :=
    (hasDerivAt_const t (1 : ℝ)).add (hg.pow 2)
  refine (h1.sqrt (by positivity)).congr_deriv ?_
  simp only [zero_add]; ring

private lemma hasDerivAt_inv_sqrt_one_add_sq {g : ℝ → ℝ} {g' t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun u ↦ (Real.sqrt (1 + g u ^ 2))⁻¹)
      (-(g t * g') / Real.sqrt (1 + g t ^ 2) ^ 3) t := by
  have hs0 : Real.sqrt (1 + g t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  refine ((hasDerivAt_sqrt_one_add_sq hg).inv hs0).congr_deriv ?_
  calc -(g t * g' / Real.sqrt (1 + g t ^ 2)) / Real.sqrt (1 + g t ^ 2) ^ 2
      = -(g t * g') / (Real.sqrt (1 + g t ^ 2) * Real.sqrt (1 + g t ^ 2) ^ 2) := by ring
    _ = -(g t * g') / Real.sqrt (1 + g t ^ 2) ^ 3 := by ring

private lemma contDiffOn_sqrt_one_add_sq {n : WithTop ℕ∞} {U : Set ℝ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ n g U) : ContDiffOn ℝ n (fun u ↦ Real.sqrt (1 + g u ^ 2)) U :=
  ((contDiffOn_const (c := (1 : ℝ))).add (hg.pow 2)).sqrt fun _ _ ↦ by positivity

private lemma contDiffOn_frenet_apparatus {n : ℕ} (hn : 3 ≤ n) {U : Set ℝ} (hU : IsOpen U)
    {γ : ℝ → ℝ³} (hγ : ContDiffOn ℝ n γ U) (hunit : ∀ u ∈ U, ‖deriv γ u‖ = 1)
    (hκ : ∀ u ∈ U, InnerProductGeometry.frenetCurvature γ u ≠ 0) :
    ContDiffOn ℝ (n - 1 : ℕ) (InnerProductGeometry.curveTangent γ) U ∧
    ContDiffOn ℝ (n - 2 : ℕ) (InnerProductGeometry.principalNormal γ) U ∧
    ContDiffOn ℝ (n - 2 : ℕ) (InnerProductGeometry.curveBinormal γ) U ∧
    ContDiffOn ℝ (n - 2 : ℕ) (InnerProductGeometry.frenetCurvature γ) U ∧
    ContDiffOn ℝ (n - 3 : ℕ) (InnerProductGeometry.frenetTorsion γ) U := by
  have hd1 : ContDiffOn ℝ (n - 1 : ℕ) (deriv γ) U :=
    hγ.deriv_of_isOpen hU (by exact_mod_cast (show n - 1 + 1 ≤ n by omega))
  have hT : ContDiffOn ℝ (n - 1 : ℕ) (InnerProductGeometry.curveTangent γ) U :=
    hd1.congr fun u hu ↦ by
      rw [InnerProductGeometry.curveTangent_def, hunit u hu, inv_one, one_smul]
  have hd2 : ContDiffOn ℝ (n - 2 : ℕ) (deriv (deriv γ)) U :=
    hd1.deriv_of_isOpen hU (by exact_mod_cast (show n - 2 + 1 ≤ n - 1 by omega))
  have hγ2 : ∀ u ∈ U, ContDiffAt ℝ 2 γ u := fun u hu ↦
    (hγ.of_le (by exact_mod_cast (show 2 ≤ n by omega))).contDiffAt (hU.mem_nhds hu)
  have hev1 : ∀ u ∈ U, ∀ᶠ r in nhds u, ‖deriv γ r‖ = 1 := fun u hu ↦
    Filter.eventually_of_mem (hU.mem_nhds hu) hunit
  have hκ_eq : Set.EqOn (InnerProductGeometry.frenetCurvature γ)
      (fun u ↦ ‖deriv (deriv γ) u‖) U := fun u hu ↦
    InnerProductGeometry.frenetCurvature_of_unitSpeed (hγ2 u hu) (hev1 u hu)
  have hdd_ne : ∀ u ∈ U, deriv (deriv γ) u ≠ 0 := fun u hu h0 ↦ by
    apply hκ u hu; rw [hκ_eq hu]; dsimp only; rw [h0, norm_zero]
  have hκ_cd : ContDiffOn ℝ (n - 2 : ℕ) (InnerProductGeometry.frenetCurvature γ) U :=
    (ContDiffOn.norm ℝ hd2 hdd_ne).congr hκ_eq
  have hN : ContDiffOn ℝ (n - 2 : ℕ) (InnerProductGeometry.principalNormal γ) U :=
    ((hκ_cd.inv hκ).smul hd2).congr fun u hu ↦ by
      rw [InnerProductGeometry.principalNormal_def,
        InnerProductGeometry.curveNormalAccel_of_unitSpeed (hγ2 u hu) (hev1 u hu)]
      change ‖deriv (deriv γ) u‖⁻¹ • deriv (deriv γ) u =
        (InnerProductGeometry.frenetCurvature γ u)⁻¹ • deriv (deriv γ) u
      rw [InnerProductGeometry.frenetCurvature_of_unitSpeed (hγ2 u hu) (hev1 u hu)]
  have hT_sub : ContDiffOn ℝ (n - 2 : ℕ) (InnerProductGeometry.curveTangent γ) U :=
    hT.of_le (by exact_mod_cast (show n - 2 ≤ n - 1 by omega))
  have hB : ContDiffOn ℝ (n - 2 : ℕ) (InnerProductGeometry.curveBinormal γ) U := by
    let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
    have hTc : ∀ i : Fin 3, ContDiffOn ℝ (n - 2 : ℕ)
        (fun u ↦ (InnerProductGeometry.curveTangent γ u).ofLp i) U :=
      contDiffOn_pi.mp (e.contDiff.comp_contDiffOn hT_sub)
    have hNc : ∀ i : Fin 3, ContDiffOn ℝ (n - 2 : ℕ)
        (fun u ↦ (InnerProductGeometry.principalNormal γ u).ofLp i) U :=
      contDiffOn_pi.mp (e.contDiff.comp_contDiffOn hN)
    have hpi : ContDiffOn ℝ (n - 2 : ℕ)
        (fun u ↦ ofLp (InnerProductGeometry.curveTangent γ u) ⨯₃
          ofLp (InnerProductGeometry.principalNormal γ u)) U := by
      rw [contDiffOn_pi]; intro i; fin_cases i
      · exact ((hTc 1).mul (hNc 2)).sub ((hTc 2).mul (hNc 1))
      · exact ((hTc 2).mul (hNc 0)).sub ((hTc 0).mul (hNc 2))
      · exact ((hTc 0).mul (hNc 1)).sub ((hTc 1).mul (hNc 0))
    have heq : (e.symm ∘ fun u ↦ ofLp (InnerProductGeometry.curveTangent γ u) ⨯₃
        ofLp (InnerProductGeometry.principalNormal γ u)) =
        InnerProductGeometry.curveBinormal γ := by
      ext u; rw [Function.comp_apply, InnerProductGeometry.curveBinormal_def]; rfl
    rw [← heq]; exact e.symm.contDiff.comp_contDiffOn hpi
  have hdB : ContDiffOn ℝ (n - 3 : ℕ) (deriv (InnerProductGeometry.curveBinormal γ)) U :=
    hB.deriv_of_isOpen hU (by exact_mod_cast (show n - 3 + 1 ≤ n - 2 by omega))
  have hN_sub : ContDiffOn ℝ (n - 3 : ℕ) (InnerProductGeometry.principalNormal γ) U :=
    hN.of_le (by exact_mod_cast (show n - 3 ≤ n - 2 by omega))
  have hτ : ContDiffOn ℝ (n - 3 : ℕ) (InnerProductGeometry.frenetTorsion γ) U :=
    (ContDiffOn.inner ℝ hdB hN_sub).neg.congr fun u hu ↦ by
      rw [InnerProductGeometry.frenetTorsion_def, hunit u hu, inv_one]; ring
  exact ⟨hT, hN, hB, hκ_cd, hτ⟩

private lemma frenetCurvature_logCurve_pos {x : RStar → EStar3} {I : Set RStar}
    (hopen : IsOpen (logStar '' I)) (hsmooth : IsMulSmoothOn x I 2)
    (hunit : IsUnitSpeedMulCurve x I) {s : RStar} (hs : s ∈ I)
    (hκ : mulCurvature x s ≠ zeroStar) :
    0 < InnerProductGeometry.frenetCurvature (logCurve x) (logStar s) := by
  have hne : InnerProductGeometry.frenetCurvature (logCurve x) (logStar s) ≠ 0 := fun h0 ↦ by
    apply hκ
    rw [mulCurvature_eq_mulCurveCurvature hopen hsmooth hunit hs]
    apply logStar_injective
    rw [logStar_mulCurveCurvature, h0, logStar_zeroStar]
  exact lt_of_le_of_ne (InnerProductGeometry.frenetCurvature_nonneg _ _) hne.symm

private lemma orthonormal_rotated_frame {e₁ e₂ e₃ : ℝ³} (a : ℝ)
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h3 : ‖e₃‖ = 1)
    (h12 : ⟪e₁, e₂⟫ = 0) (h13 : ⟪e₁, e₃⟫ = 0) (h23 : ⟪e₂, e₃⟫ = 0)
    (hcross : toLp 2 (ofLp e₁ ⨯₃ ofLp e₂) = e₃) :
    let r := Real.sqrt (1 + a ^ 2)
    ‖e₂‖ = 1 ∧ ‖r⁻¹ • (-e₁ + a • e₃)‖ = 1 ∧ ‖r⁻¹ • (a • e₁ + e₃)‖ = 1 ∧
    ⟪e₂, r⁻¹ • (-e₁ + a • e₃)⟫ = 0 ∧ ⟪e₂, r⁻¹ • (a • e₁ + e₃)⟫ = 0 ∧
    toLp 2 (ofLp e₂ ⨯₃ ofLp (r⁻¹ • (-e₁ + a • e₃))) = r⁻¹ • (a • e₁ + e₃) := by
  intro r
  have h21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm, h12]
  have h31 : ⟪e₃, e₁⟫ = 0 := by rw [real_inner_comm, h13]
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hsq1 : ‖-e₁ + a • e₃‖ ^ 2 = r ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      inner_neg_left, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq, h1,
      real_inner_smul_right, inner_neg_left, h13, real_inner_smul_left, inner_neg_right, h31,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, h3,
      Real.sq_sqrt (by positivity)]; ring
  have hsq2 : ‖a • e₁ + e₃‖ ^ 2 = r ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, h1,
      real_inner_smul_left, h13, real_inner_smul_right, h31,
      real_inner_self_eq_norm_sq, h3, Real.sq_sqrt (by positivity)]; ring
  obtain ⟨h23_c, _⟩ := cross_orthonormal_triple h1 h2 h12 hcross
  have h21_c : toLp 2 (ofLp e₂ ⨯₃ ofLp e₁) = -e₃ := by
    rw [← hcross, ← cross_anticomm, toLp_neg]
  refine ⟨h2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos,
      (sq_eq_sq₀ (norm_nonneg _) hr_pos.le).mp hsq1, inv_mul_cancel₀ hr_pos.ne']
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos,
      (sq_eq_sq₀ (norm_nonneg _) hr_pos.le).mp hsq2, inv_mul_cancel₀ hr_pos.ne']
  · rw [real_inner_smul_right, inner_add_right, inner_neg_right, h21, real_inner_smul_right, h23]
    ring
  · rw [real_inner_smul_right, inner_add_right, real_inner_smul_right, h21, h23]; ring
  · ext i
    have hc := congrFun (congrArg ofLp h21_c) i
    have hb := congrFun (congrArg ofLp h23_c) i
    simp only [ofLp_smul, ofLp_add, ofLp_neg, map_smul, map_add, map_neg, Pi.smul_apply,
      Pi.add_apply, Pi.neg_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply,
      smul_eq_mul] at hc hb ⊢
    rw [hc, hb]; ring

private lemma frenet_rotated_frame (γ : ℝ → ℝ³) (u a : ℝ)
    (hk : 0 < InnerProductGeometry.frenetCurvature γ u) :
    let r := Real.sqrt (1 + a ^ 2)
    let T := InnerProductGeometry.curveTangent γ u
    let N := InnerProductGeometry.principalNormal γ u
    let B := InnerProductGeometry.curveBinormal γ u
    ‖N‖ = 1 ∧ ‖r⁻¹ • (-T + a • B)‖ = 1 ∧ ‖r⁻¹ • (a • T + B)‖ = 1 ∧
    ⟪N, r⁻¹ • (-T + a • B)⟫ = 0 ∧ ⟪N, r⁻¹ • (a • T + B)⟫ = 0 ∧
    toLp 2 (ofLp N ⨯₃ ofLp (r⁻¹ • (-T + a • B))) = r⁻¹ • (a • T + B) :=
  let ⟨hreg, hacc⟩ := InnerProductGeometry.frenetCurvature_pos_iff.mp hk
  orthonormal_rotated_frame a (InnerProductGeometry.norm_curveTangent hreg)
    (InnerProductGeometry.norm_principalNormal hacc)
    (InnerProductGeometry.norm_curveBinormal hreg hacc)
    (InnerProductGeometry.inner_curveTangent_principalNormal γ u)
    (InnerProductGeometry.inner_curveTangent_curveBinormal γ u)
    (InnerProductGeometry.inner_principalNormal_curveBinormal γ u)
    (InnerProductGeometry.curveBinormal_def γ u).symm

private lemma deriv_rot_comb {U V : ℝ → ℝ³} {W : ℝ³} {g : ℝ → ℝ} {g' c₁ c₂ t : ℝ}
    (hU : HasDerivAt U (c₁ • W) t) (hV : HasDerivAt V (c₂ • W) t) (hg : HasDerivAt g g' t) :
    let r := Real.sqrt (1 + g t ^ 2)
    deriv (fun s ↦ (Real.sqrt (1 + g s ^ 2))⁻¹ • (-U s + g s • V s)) t =
      ((-c₁ + g t * c₂) / r) • W + (g' / r ^ 2) • (r⁻¹ • (g t • U t + V t)) := by
  intro r
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsq : r ^ 2 = 1 + g t ^ 2 := Real.sq_sqrt (by positivity)
  have hterm1 : HasDerivAt (fun s ↦ (Real.sqrt (1 + g s ^ 2))⁻¹ • (-U s))
      ((-(g t * g') / r ^ 3) • (-U t) + r⁻¹ • (-(c₁ • W))) t :=
    ((hasDerivAt_inv_sqrt_one_add_sq hg).smul hU.neg).congr_deriv (add_comm _ _)
  have hterm2 : HasDerivAt (fun s ↦ (Real.sqrt (1 + g s ^ 2))⁻¹ • (g s • V s))
      ((-(g t * g') / r ^ 3) • (g t • V t) + r⁻¹ • (g' • V t + g t • (c₂ • W))) t := by
    refine ((hasDerivAt_inv_sqrt_one_add_sq hg).smul
      ((hg.smul hV).congr_deriv (add_comm _ _))).congr_deriv ?_
    ext i
    simp only [PiLp.add_apply]
    exact add_comm _ _
  have hsum : HasDerivAt (fun s ↦ (Real.sqrt (1 + g s ^ 2))⁻¹ • (-U s + g s • V s))
      (((-(g t * g') / r ^ 3) • (-U t) + r⁻¹ • (-(c₁ • W))) +
        ((-(g t * g') / r ^ 3) • (g t • V t) + r⁻¹ • (g' • V t + g t • (c₂ • W)))) t :=
    (hterm1.add hterm2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by dsimp only [Pi.add_apply]; rw [smul_add])
  rw [hsum.deriv]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
  have hW : r⁻¹ * -(c₁ * (W).ofLp i) + r⁻¹ * (g t * (c₂ * (W).ofLp i)) =
      (-c₁ + g t * c₂) / r * (W).ofLp i := by field_simp [hr]
  have hUV : -(g t * g') / r ^ 3 * -(U t).ofLp i +
      (-(g t * g') / r ^ 3 * (g t * (V t).ofLp i) + r⁻¹ * (g' * (V t).ofLp i)) =
      g' / r ^ 2 * (r⁻¹ * (g t * (U t).ofLp i + (V t).ofLp i)) := by
    have hr1 : r⁻¹ = r ^ 2 / r ^ 3 := by field_simp [hr]
    rw [hr1, hsq]
    field_simp [hr]
    ring
  linarith

private lemma log_frenet_bridge {n : ℕ} (hn : 3 ≤ n) {x : RStar → EStar3} {I : Set RStar}
    (hopen : IsOpen (logStar '' I)) (hsmooth : IsMulSmoothOn x I n)
    (hunit : IsUnitSpeedMulCurve x I) (hκ : ∀ u ∈ I, mulCurvature x u ≠ zeroStar) :
    ContDiffOn ℝ n (logCurve x) (logStar '' I) ∧
    (∀ u ∈ logStar '' I, ‖deriv (logCurve x) u‖ = 1) ∧
    (∀ u ∈ logStar '' I, 0 < InnerProductGeometry.frenetCurvature (logCurve x) u) ∧
    Set.EqOn (logCurve (tangentIndicatrix x))
      (InnerProductGeometry.curveTangent (logCurve x)) (logStar '' I) ∧
    Set.EqOn (logCurve (normalIndicatrix x))
      (InnerProductGeometry.principalNormal (logCurve x)) (logStar '' I) ∧
    Set.EqOn (logCurve (binormalIndicatrix x))
      (InnerProductGeometry.curveBinormal (logCurve x)) (logStar '' I) ∧
    Set.EqOn (logPullback (mulCurvature x))
      (InnerProductGeometry.frenetCurvature (logCurve x)) (logStar '' I) ∧
    Set.EqOn (logPullback (mulTorsion x))
      (InnerProductGeometry.frenetTorsion (logCurve x)) (logStar '' I) ∧
    Set.EqOn (logPullback (mulTorsionCurvatureRatio x))
      (fun u ↦ InnerProductGeometry.frenetTorsion (logCurve x) u /
        InnerProductGeometry.frenetCurvature (logCurve x) u) (logStar '' I) := by
  have hsm1 : IsMulSmoothOn x I 1 := hsmooth.of_le (by exact_mod_cast (show 1 ≤ n by omega))
  have hsm2 : IsMulSmoothOn x I 2 := hsmooth.of_le (by exact_mod_cast (show 2 ≤ n by omega))
  have hsm3 : IsMulSmoothOn x I 3 := hsmooth.of_le (by exact_mod_cast (show 3 ≤ n by omega))
  have hcd : ContDiffOn ℝ n (logCurve x) (logStar '' I) := (isMulSmoothOn_iff x I n).mp hsmooth
  have hcd1 : ContDiffOn ℝ 1 (logCurve x) (logStar '' I) := (isMulSmoothOn_iff x I 1).mp hsm1
  have hdiff1 : ∀ r ∈ I, DifferentiableAt ℝ (logCurve x) (logStar r) := fun r hr ↦
    (hcd1.differentiableOn one_ne_zero (logStar r) ⟨r, hr, rfl⟩).differentiableAt
      (hopen.mem_nhds ⟨r, hr, rfl⟩)
  refine ⟨hcd, (isUnitSpeedMulCurve_iff_logCurve hdiff1).mp hunit, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨r, hr, rfl⟩
    exact frenetCurvature_logCurve_pos hopen hsm2 hunit hr (hκ r hr)
  · rintro _ ⟨r, hr, rfl⟩
    rw [logCurve_logStar, tangentIndicatrix_apply,
      mulTangent_eq_mulCurveTangent hsm1 hopen hunit hr, toEuclidean_mulCurveTangent]
  · rintro _ ⟨r, hr, rfl⟩
    rw [logCurve_logStar, normalIndicatrix_apply,
      mulNormal_eq_mulCurveNormal hopen hsm2 hunit hr, toEuclidean_mulCurveNormal]
  · rintro _ ⟨r, hr, rfl⟩
    rw [logCurve_logStar, binormalIndicatrix_apply,
      mulBinormal_eq_mulCurveBinormal hopen hsm2 hunit hr, toEuclidean_mulCurveBinormal]
  · rintro _ ⟨r, hr, rfl⟩
    rw [logPullback_logStar, mulCurvature_eq_mulCurveCurvature hopen hsm2 hunit hr,
      logStar_mulCurveCurvature]
  · rintro _ ⟨r, hr, rfl⟩
    rw [logPullback_logStar, mulTorsion_eq_mulCurveTorsion hopen hsm3 hunit hr (hκ r hr),
      logStar_mulCurveTorsion]
  · rintro _ ⟨r, hr, rfl⟩
    rw [logPullback_logStar, logStar_mulTorsionCurvatureRatio,
      mulTorsion_eq_mulCurveTorsion hopen hsm3 hunit hr (hκ r hr), logStar_mulCurveTorsion,
      mulCurvature_eq_mulCurveCurvature hopen hsm2 hunit hr, logStar_mulCurveCurvature]

private lemma mulSlantRatio_logPullback_eq {x : RStar → EStar3} {I : Set RStar}
    (hopen : IsOpen (logStar '' I)) (hsmooth : IsMulSmoothOn x I 4)
    (hunit : IsUnitSpeedMulCurve x I) (hκ : ∀ u ∈ I, mulCurvature x u ≠ zeroStar) :
    ∀ u ∈ logStar '' I, logPullback (mulSlantRatio x) u =
      deriv (fun q ↦ InnerProductGeometry.frenetTorsion (logCurve x) q /
        InnerProductGeometry.frenetCurvature (logCurve x) q) u /
        (InnerProductGeometry.frenetCurvature (logCurve x) u *
          Real.sqrt (1 + (InnerProductGeometry.frenetTorsion (logCurve x) u /
            InnerProductGeometry.frenetCurvature (logCurve x) u) ^ 2) ^ 3) := by
  set U := logStar '' I; set γ := logCurve x
  set k := InnerProductGeometry.frenetCurvature γ; set τ := InnerProductGeometry.frenetTorsion γ
  obtain ⟨hγ, hγ_unit, hk_pos, _, _, _, hκ_lp, _, hf_lp⟩ :=
    log_frenet_bridge (by omega : 3 ≤ 4) hopen hsmooth hunit hκ
  have hk_ne : ∀ u ∈ U, k u ≠ 0 := fun u hu ↦ (hk_pos u hu).ne'
  obtain ⟨_, _, _, hk_cd, hτ_cd⟩ :=
    contDiffOn_frenet_apparatus (by omega : 3 ≤ 4) hopen hγ hγ_unit hk_ne
  set f₀ : ℝ → ℝ := fun u ↦ τ u / k u
  set lam : ℝ → ℝ := fun u ↦ Real.sqrt (1 + f₀ u ^ 2)
  have hf₀_cd : ContDiffOn ℝ 1 f₀ U := hτ_cd.div (hk_cd.of_le (by norm_num)) hk_ne
  rintro u ⟨r, hr, rfl⟩
  have hf_diff_r : MulDifferentiableAt (mulTorsionCurvatureRatio x) r := by
    rw [mulDifferentiableAt_iff]
    exact ((hf₀_cd.differentiableOn one_ne_zero (logStar r) ⟨r, hr, rfl⟩).differentiableAt
      (hopen.mem_nhds ⟨r, hr, rfl⟩)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hopen.mem_nhds ⟨r, hr, rfl⟩) fun t ht ↦ hf_lp ht)
  have hev_f := Filter.eventually_of_mem (hopen.mem_nhds ⟨r, hr, rfl⟩) hf_lp
  have hk_eq : logStar (mulCurvature x r) = k (logStar r) := by
    simpa [logPullback_logStar] using hκ_lp ⟨r, hr, rfl⟩
  have hf_eq : logStar (mulTorsionCurvatureRatio x r) = f₀ (logStar r) := by
    simpa [logPullback_logStar] using hf_lp ⟨r, hr, rfl⟩
  rw [logPullback_logStar, logStar_mulSlantRatio, logStar_mulStarDeriv hf_diff_r,
    Filter.EventuallyEq.deriv_eq hev_f, hk_eq, hf_eq]
  have hsq : lam (logStar r) ^ 2 = 1 + f₀ (logStar r) ^ 2 := Real.sq_sqrt (by positivity)
  have hpos : 0 < 1 + f₀ (logStar r) ^ 2 := by positivity
  have h32 : (1 + f₀ (logStar r) ^ 2) ^ ((3 : ℝ) / 2) = lam (logStar r) ^ 3 := by
    rw [show ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hpos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
    change (1 + f₀ (logStar r) ^ 2) * lam (logStar r) = lam (logStar r) ^ 3; rw [← hsq]; ring
  rw [h32]

private lemma tangent_frame_apparatus {n : ℕ} (hn : 3 ≤ n) {x : RStar → EStar3}
    {I : Set RStar} (hopen : IsOpen (logStar '' I)) (hsmooth : IsMulSmoothOn x I n)
    (hunit : IsUnitSpeedMulCurve x I) (hκ : ∀ u ∈ I, mulCurvature x u ≠ zeroStar) :
    (∀ t ∈ logStar '' I, MovingFrameSpec (logCurve (tangentIndicatrix x))
      (InnerProductGeometry.principalNormal (logCurve x))
      (fun u ↦ (Real.sqrt (1 + (InnerProductGeometry.frenetTorsion (logCurve x) u /
        InnerProductGeometry.frenetCurvature (logCurve x) u) ^ 2))⁻¹ •
        (-InnerProductGeometry.curveTangent (logCurve x) u +
          (InnerProductGeometry.frenetTorsion (logCurve x) u /
            InnerProductGeometry.frenetCurvature (logCurve x) u) •
            InnerProductGeometry.curveBinormal (logCurve x) u))
      (fun u ↦ (Real.sqrt (1 + (InnerProductGeometry.frenetTorsion (logCurve x) u /
        InnerProductGeometry.frenetCurvature (logCurve x) u) ^ 2))⁻¹ •
        ((InnerProductGeometry.frenetTorsion (logCurve x) u /
          InnerProductGeometry.frenetCurvature (logCurve x) u) •
          InnerProductGeometry.curveTangent (logCurve x) u +
          InnerProductGeometry.curveBinormal (logCurve x) u))
      (InnerProductGeometry.frenetCurvature (logCurve x))
      (fun u ↦ Real.sqrt (1 + (InnerProductGeometry.frenetTorsion (logCurve x) u /
        InnerProductGeometry.frenetCurvature (logCurve x) u) ^ 2)) t) ∧
    (4 ≤ n → ∀ t ∈ logStar '' I,
      InnerProductGeometry.frenetTorsion (logCurve (tangentIndicatrix x)) t =
        logPullback (mulSlantRatio x) t *
          Real.sqrt (1 + (InnerProductGeometry.frenetTorsion (logCurve x) t /
            InnerProductGeometry.frenetCurvature (logCurve x) t) ^ 2)) := by
  set U := logStar '' I; set γ := logCurve x
  set T := InnerProductGeometry.curveTangent γ; set N := InnerProductGeometry.principalNormal γ
  set B := InnerProductGeometry.curveBinormal γ
  set k := InnerProductGeometry.frenetCurvature γ; set τ := InnerProductGeometry.frenetTorsion γ
  have hsm3 : IsMulSmoothOn x I 3 := hsmooth.of_le (by exact_mod_cast hn)
  obtain ⟨hγ, hγ_unit, hk_pos, hηT, _, _, _, _, _⟩ :=
    log_frenet_bridge (le_refl 3) hopen hsm3 hunit hκ
  have hk_ne : ∀ u ∈ U, k u ≠ 0 := fun u hu ↦ (hk_pos u hu).ne'
  obtain ⟨hT_cd, hN_cd, _, hk_cd, _⟩ :=
    contDiffOn_frenet_apparatus (le_refl 3) hopen hγ hγ_unit hk_ne
  set f₀ : ℝ → ℝ := fun u ↦ τ u / k u
  set lam : ℝ → ℝ := fun u ↦ Real.sqrt (1 + f₀ u ^ 2)
  set E₂ : ℝ → ℝ³ := fun u ↦ (lam u)⁻¹ • (-T u + f₀ u • B u)
  set E₃ : ℝ → ℝ³ := fun u ↦ (lam u)⁻¹ • (f₀ u • T u + B u)
  have hlam_pos : ∀ u ∈ U, 0 < lam u := fun u _ ↦ Real.sqrt_pos.mpr (by positivity)
  have hrot_fn : ∀ u ∈ U, _ := fun u hu ↦ frenet_rotated_frame γ u (f₀ u) (hk_pos u hu)
  have hvec := frenet_vectors_of_moving_frame hopen hk_pos hlam_pos
    (fun u hu ↦ (hk_cd.differentiableOn one_ne_zero u hu).differentiableAt (hopen.mem_nhds hu))
    (fun u hu ↦ (hN_cd.differentiableOn one_ne_zero u hu).differentiableAt (hopen.mem_nhds hu))
    (fun u hu ↦ by
      have hev : logCurve (tangentIndicatrix x) =ᶠ[nhds u] T :=
        Filter.eventually_of_mem (hopen.mem_nhds hu) hηT
      obtain ⟨hreg, _⟩ := InnerProductGeometry.frenetCurvature_pos_iff.mp (hk_pos u hu)
      rw [hev.deriv_eq, InnerProductGeometry.deriv_curveTangent
        ((hγ.of_le (by norm_num)).contDiffAt (hopen.mem_nhds hu)) hreg, hγ_unit u hu, one_mul])
    (fun u hu ↦ by
      obtain ⟨hreg, hacc⟩ := InnerProductGeometry.frenetCurvature_pos_iff.mp (hk_pos u hu)
      rw [InnerProductGeometry.deriv_principalNormal
        (hγ.contDiffAt (hopen.mem_nhds hu)) hreg hacc, hγ_unit u hu, one_mul, one_mul]
      have hτ_eq : τ u = k u * f₀ u := (mul_div_cancel₀ (τ u) (hk_pos u hu).ne').symm
      change -k u • T u + τ u • B u = (k u * lam u) • ((lam u)⁻¹ • (-T u + f₀ u • B u))
      rw [hτ_eq]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
      field_simp [(hlam_pos u hu).ne'])
    (fun u hu ↦ (hrot_fn u hu).1) (fun u hu ↦ (hrot_fn u hu).2.1)
    (fun u hu ↦ (hrot_fn u hu).2.2.2.1) (fun u hu ↦ (hrot_fn u hu).2.2.2.2.2)
  refine ⟨hvec, fun hn4 ↦ ?_⟩
  have hsm4 : IsMulSmoothOn x I 4 := hsmooth.of_le (by exact_mod_cast hn4)
  obtain ⟨hγ4, _, _, _, _, _, _, _, _⟩ :=
    log_frenet_bridge (by omega : 3 ≤ 4) hopen hsm4 hunit hκ
  obtain ⟨hT_cd4, _, _, hk_cd4, hτ_cd4⟩ :=
    contDiffOn_frenet_apparatus (by omega : 3 ≤ 4) hopen hγ4 hγ_unit hk_ne
  have hf₀_cd : ContDiffOn ℝ 1 f₀ U := hτ_cd4.div (hk_cd4.of_le (by norm_num)) hk_ne
  have hf_lp_eq := mulSlantRatio_logPullback_eq hopen hsm4 hunit hκ
  exact frenet_torsion_of_moving_frame hopen (hT_cd4.congr hηT) hk_pos hvec
    (fun u hu ↦ by
      obtain ⟨hreg, hacc⟩ := InnerProductGeometry.frenetCurvature_pos_iff.mp (hk_pos u hu)
      have hf_at : HasDerivAt f₀ (deriv f₀ u) u :=
        ((hf₀_cd.differentiableOn one_ne_zero u hu).differentiableAt (hopen.mem_nhds hu)).hasDerivAt
      have hT_at : HasDerivAt T (k u • N u) u := by
        simpa [hγ_unit u hu] using InnerProductGeometry.hasDerivAt_curveTangent
          ((hγ4.of_le (by norm_num)).contDiffAt (hopen.mem_nhds hu)) hreg
      have hB_at : HasDerivAt B ((-τ u) • N u) u := by
        simpa [hγ_unit u hu, neg_smul] using InnerProductGeometry.hasDerivAt_curveBinormal
          ((hγ4.of_le (by norm_num)).contDiffAt (hopen.mem_nhds hu)) hreg hacc
      rw [deriv_rot_comb hT_at hB_at hf_at, hf_lp_eq u hu]
      have hlu : lam u ≠ 0 := (hlam_pos u hu).ne'
      have hku : k u ≠ 0 := (hk_pos u hu).ne'
      have hsq : lam u ^ 2 = 1 + f₀ u ^ 2 := Real.sq_sqrt (by positivity)
      have hτ_eq : τ u = k u * f₀ u := (mul_div_cancel₀ (τ u) hku).symm
      change ((-k u + f₀ u * -τ u) / lam u) • N u + (deriv f₀ u / lam u ^ 2) • E₃ u =
        -(k u * lam u) • N u + (k u * (deriv f₀ u / (k u * lam u ^ 3) * lam u)) • E₃ u
      rw [hτ_eq]; congr 1
      · congr 1
        have h1 : (-k u + f₀ u * -(k u * f₀ u)) / lam u = -(k u * (1 + f₀ u ^ 2)) / lam u := by
          ring
        rw [h1, ← hsq]; field_simp [hlu]
      · congr 1; field_simp [hku, hlu])
    (fun u hu ↦ (hrot_fn u hu).2.2.1) (fun u hu ↦ (hrot_fn u hu).2.2.2.2.1)

private lemma tangentIndicatrix_speed_and_regularity {x : RStar → EStar3} {I : Set RStar}
    (hopen : IsOpen (logStar '' I)) (hsmooth : IsMulSmoothOn x I 4)
    (hunit : IsUnitSpeedMulCurve x I) (hκ : ∀ u ∈ I, mulCurvature x u ≠ zeroStar)
    {u : ℝ} (hu : u ∈ logStar '' I) :
    ContDiffOn ℝ 3 (logCurve (tangentIndicatrix x)) (logStar '' I) ∧
    deriv (logCurve (tangentIndicatrix x)) u ≠ 0 ∧
    InnerProductGeometry.curveNormalAccel (logCurve (tangentIndicatrix x)) u ≠ 0 ∧
    ‖deriv (logCurve (tangentIndicatrix x)) u‖ =
      InnerProductGeometry.frenetCurvature (logCurve x) u := by
  obtain ⟨hγ, hγ_unit, hk_pos, hηT, _, _, _, _, _⟩ :=
    log_frenet_bridge (by omega : 3 ≤ 4) hopen hsmooth hunit hκ
  have hk_ne : ∀ w ∈ logStar '' I, InnerProductGeometry.frenetCurvature (logCurve x) w ≠ 0 :=
    fun w hw ↦ (hk_pos w hw).ne'
  obtain ⟨hT_cd, _, _, _, _⟩ :=
    contDiffOn_frenet_apparatus (by omega : 3 ≤ 4) hopen hγ hγ_unit hk_ne
  obtain ⟨hsp, hrg, hac, _, _, _, _⟩ :=
    (tangent_frame_apparatus (by norm_num) hopen hsmooth hunit hκ).1 u hu
  exact ⟨(hT_cd.of_le (by norm_num)).congr hηT, hrg, hac, hsp⟩

private lemma mulFrenet_toEuclidean_bridge {x : RStar → EStar3} {I : Set RStar}
    (hopen : IsOpen (logStar '' I)) (hsmooth : IsMulSmoothOn x I 3)
    (hunit : IsUnitSpeedMulCurve x I) (hκ : ∀ u ∈ I, mulCurvature x u ≠ zeroStar)
    {s : RStar} (hs : s ∈ I) :
    toEuclidean (mulTangent x s) = InnerProductGeometry.curveTangent (logCurve x) (logStar s) ∧
    toEuclidean (mulNormal x s) = InnerProductGeometry.principalNormal (logCurve x) (logStar s) ∧
    toEuclidean (mulBinormal x s) = InnerProductGeometry.curveBinormal (logCurve x) (logStar s) ∧
    logStar (mulCurvature x s) = InnerProductGeometry.frenetCurvature (logCurve x) (logStar s) ∧
    logStar (mulTorsion x s) = InnerProductGeometry.frenetTorsion (logCurve x) (logStar s) ∧
    logStar (mulTorsionCurvatureRatio x s) =
      InnerProductGeometry.frenetTorsion (logCurve x) (logStar s) /
        InnerProductGeometry.frenetCurvature (logCurve x) (logStar s) := by
  obtain ⟨_, _, _, hT, hN, hB, hκ', hτ', hf'⟩ :=
    log_frenet_bridge (by norm_num) hopen hsmooth hunit hκ
  exact ⟨by simpa [logCurve_logStar] using hT ⟨s, hs, rfl⟩,
    by simpa [logCurve_logStar] using hN ⟨s, hs, rfl⟩,
    by simpa [logCurve_logStar] using hB ⟨s, hs, rfl⟩,
    by simpa [logPullback_logStar] using hκ' ⟨s, hs, rfl⟩,
    by simpa [logPullback_logStar] using hτ' ⟨s, hs, rfl⟩,
    by simpa [logPullback_logStar] using hf' ⟨s, hs, rfl⟩⟩

end MovingFrameHelpers

section TangentIndicatrix

/-- Proposition 4.1: The multiplicative arc length parameter of the tangent indicatrix
$\mathbf{x}_t = \mathbf{t}$ is $s_t = \int_{*s_0}^s \kappa(u) \cdot_* d_* u$. -/
theorem tangentIndicatrix_arcLength (x : RStar → EStar3) (s₀ s : RStar) :
    mulArcLength (tangentIndicatrix x) s₀ s = mulStarIntegral (mulCurvature x) s₀ s := by
  rw [mulArcLength_def, tangentIndicatrix_def]; congr 1; ext u; congr 1
  change normStar (vecMulStarDeriv (fun s ↦ mulTangent x s) u) = mulCurvature x u
  simp_rw [mulTangent_def]
  rw [← vecMulStarDeriv2_def, ← mulCurvature_def]

/-- Theorem 4.2: Multiplicative Frenet vectors $\{T_t, N_t, B_t\}$ of the tangent indicatrix
$\mathbf{x}_t = \mathbf{t}$. -/
theorem tangentIndicatrix_frenet_vectors {x : RStar → EStar3} {I : Set RStar}
    (hopen : IsOpen (logStar '' I)) (hsmooth : IsMulSmoothOn x I 3)
    (hunit : IsUnitSpeedMulCurve x I) (hκ : ∀ u ∈ I, mulCurvature x u ≠ zeroStar)
    {s : RStar} (hs : s ∈ I) :
    mulCurveTangent (tangentIndicatrix x) s = mulNormal x s ∧
      mulCurveNormal (tangentIndicatrix x) s =
        smulStar
          (invStar (rpowStar (addStar oneStar (powStar (mulTorsionCurvatureRatio x s) 2))
            ((1 : ℝ) / 2)))
          (vecAddStar (vecNegStar (mulTangent x s))
            (smulStar (mulTorsionCurvatureRatio x s) (mulBinormal x s))) ∧
      mulCurveBinormal (tangentIndicatrix x) s =
        smulStar
          (invStar (rpowStar (addStar oneStar (powStar (mulTorsionCurvatureRatio x s) 2))
            ((1 : ℝ) / 2)))
          (vecAddStar (smulStar (mulTorsionCurvatureRatio x s) (mulTangent x s))
            (mulBinormal x s)) := by
  obtain ⟨_, _, _, hT, hN, hB, _⟩ :=
    (tangent_frame_apparatus (le_refl 3) hopen hsmooth hunit hκ).1 (logStar s) ⟨s, hs, rfl⟩
  obtain ⟨hT', hN', hB', _, _, hf'⟩ :=
    mulFrenet_toEuclidean_bridge hopen hsmooth hunit hκ hs
  refine ⟨toEuclidean.injective (by rw [toEuclidean_mulCurveTangent, hT, hN']),
    toEuclidean.injective ?_, toEuclidean.injective ?_⟩
  · simp only [toEuclidean_mulCurveNormal, hN, toEuclidean_smulStar, logStar_invStar,
      logStar_rpowStar, logStar_addStar, logStar_oneStar, logStar_powStar, hf',
      ← Real.sqrt_eq_rpow, toEuclidean_vecAddStar, toEuclidean_vecNegStar, hT', hB']
  · simp only [toEuclidean_mulCurveBinormal, hB, toEuclidean_smulStar, logStar_invStar,
      logStar_rpowStar, logStar_addStar, logStar_oneStar, logStar_powStar, hf',
      ← Real.sqrt_eq_rpow, toEuclidean_vecAddStar, hT', hB']

/-- Proposition 4.3: Multiplicative curvature $\kappa_t$ and torsion $\tau_t$ of the tangent
indicatrix $\mathbf{x}_t = \mathbf{t}$. -/
theorem tangentIndicatrix_curvatures {x : RStar → EStar3} {I : Set RStar}
    (hopen : IsOpen (logStar '' I)) (hsmooth : IsMulSmoothOn x I 4)
    (hunit : IsUnitSpeedMulCurve x I) (hκ : ∀ u ∈ I, mulCurvature x u ≠ zeroStar)
    {s : RStar} (hs : s ∈ I) :
    mulCurveCurvature (tangentIndicatrix x) s =
      rpowStar (addStar oneStar (powStar (mulTorsionCurvatureRatio x s) 2)) ((1 : ℝ) / 2) ∧
    mulCurveTorsion (tangentIndicatrix x) s =
      mulStar (mulSlantRatio x s)
        (rpowStar (addStar oneStar (powStar (mulTorsionCurvatureRatio x s) 2))
          ((1 : ℝ) / 2)) := by
  have htan := tangent_frame_apparatus (by norm_num : 3 ≤ 4) hopen hsmooth hunit hκ
  obtain ⟨_, _, _, _, _, _, hκt⟩ := htan.1 (logStar s) ⟨s, hs, rfl⟩
  have hτt := htan.2 (le_refl 4) (logStar s) ⟨s, hs, rfl⟩
  obtain ⟨_, _, _, _, _, hf'⟩ :=
    mulFrenet_toEuclidean_bridge hopen (hsmooth.of_le (by norm_num)) hunit hκ hs
  refine ⟨logStar_injective ?_, logStar_injective ?_⟩
  · simp only [logStar_mulCurveCurvature, hκt, logStar_rpowStar, logStar_addStar, logStar_oneStar,
      logStar_powStar, hf', ← Real.sqrt_eq_rpow]
  · simp only [logStar_mulCurveTorsion, hτt, logStar_mulStar, logPullback_logStar,
      logStar_rpowStar, logStar_addStar, logStar_oneStar, logStar_powStar, hf',
      ← Real.sqrt_eq_rpow]

end TangentIndicatrix

section NormalIndicatrix

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Proposition 4.4: The multiplicative arc length parameter of the normal
indicatrix $\mathbf{x}_n = \mathbf{n}$ is
$s_n = \int_{*s_0}^s \kappa(u) \cdot_* (e +_* f^{2*}(u))^{\frac{1}{2}*} \cdot_* d_* u$. -/
theorem normalIndicatrix_arcLength {x : RStar → EStar3} {I : Set RStar}
    (hopen : IsOpen (logStar '' I)) (hsmooth : IsMulSmoothOn x I 3)
    (hunit : IsUnitSpeedMulCurve x I) (hκ : ∀ u ∈ I, mulCurvature x u ≠ zeroStar)
    {s₀ s : RStar} (hsub : Set.uIcc (logStar s₀) (logStar s) ⊆ logStar '' I) :
    mulArcLength (normalIndicatrix x) s₀ s =
      mulStarIntegral
        (fun u ↦ mulStar (mulCurvature x u)
          (rpowStar (addStar oneStar (powStar (mulTorsionCurvatureRatio x u) 2)) ((1 : ℝ) / 2)))
        s₀ s := by
  set U := logStar '' I; set γ := logCurve x
  set k := InnerProductGeometry.frenetCurvature γ; set τ := InnerProductGeometry.frenetTorsion γ
  let g : ℝ → ℝ := fun t ↦ k t * Real.sqrt (1 + (τ t / k t) ^ 2)
  have hsm1 : IsMulSmoothOn x I 1 := hsmooth.of_le (by norm_num)
  have hsm2 : IsMulSmoothOn x I 2 := hsmooth.of_le (by norm_num)
  obtain ⟨hγ, hγ_unit, hk_pos, _, _, _, _, _, _⟩ :=
    log_frenet_bridge (le_refl 3) hopen hsmooth hunit hκ
  have hk_ne : ∀ t ∈ U, k t ≠ 0 := fun t ht ↦ (hk_pos t ht).ne'
  obtain ⟨_, _, _, hk_cd, hτ_cd⟩ :=
    contDiffOn_frenet_apparatus (le_refl 3) hopen hγ hγ_unit hk_ne
  have hg_cont : ContinuousOn g U :=
    hk_cd.continuousOn.mul
      (Real.continuous_sqrt.comp_continuousOn
        (continuousOn_const.add ((hτ_cd.continuousOn.div hk_cd.continuousOn hk_ne).pow 2)))
  have h1_eq : Set.EqOn
      (logPullback (fun u ↦ normStar (vecMulStarDeriv (normalIndicatrix x) u))) g U := by
    rintro _ ⟨r, hr, rfl⟩
    rw [logPullback_logStar, normalIndicatrix_def,
      vecMulStarDeriv_mulNormal hopen hsmooth hunit hr (hκ r hr),
      logStar_normStar_eq_norm, toEuclidean_vecAddStar, toEuclidean_vecNegStar,
      toEuclidean_smulStar, toEuclidean_smulStar,
      mulTangent_eq_mulCurveTangent hsm1 hopen hunit hr,
      mulBinormal_eq_mulCurveBinormal hopen hsm2 hunit hr,
      toEuclidean_mulCurveTangent, toEuclidean_mulCurveBinormal,
      mulCurvature_eq_mulCurveCurvature hopen hsm2 hunit hr, logStar_mulCurveCurvature,
      mulTorsion_eq_mulCurveTorsion hopen hsmooth hunit hr (hκ r hr), logStar_mulCurveTorsion]
    obtain ⟨hreg, hacc⟩ :=
      InnerProductGeometry.frenetCurvature_pos_iff.mp (hk_pos (logStar r) ⟨r, hr, rfl⟩)
    have hTn : ‖InnerProductGeometry.curveTangent γ (logStar r)‖ = 1 :=
      InnerProductGeometry.norm_curveTangent hreg
    have hBn : ‖InnerProductGeometry.curveBinormal γ (logStar r)‖ = 1 :=
      InnerProductGeometry.norm_curveBinormal hreg hacc
    have hTB := InnerProductGeometry.inner_curveTangent_curveBinormal γ (logStar r)
    have hBT : ⟪InnerProductGeometry.curveBinormal γ (logStar r),
        InnerProductGeometry.curveTangent γ (logStar r)⟫ = 0 := by rw [real_inner_comm, hTB]
    have hsq : ‖-(k (logStar r) • InnerProductGeometry.curveTangent γ (logStar r)) +
        τ (logStar r) • InnerProductGeometry.curveBinormal γ (logStar r)‖ ^ 2 =
        g (logStar r) ^ 2 := by
      have hsq1 : ⟪-(k (logStar r) • InnerProductGeometry.curveTangent γ (logStar r)) +
          τ (logStar r) • InnerProductGeometry.curveBinormal γ (logStar r),
          -(k (logStar r) • InnerProductGeometry.curveTangent γ (logStar r)) +
          τ (logStar r) • InnerProductGeometry.curveBinormal γ (logStar r)⟫ =
          k (logStar r) ^ 2 + τ (logStar r) ^ 2 := by
        simp only [inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
          norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hTn, hTB, hBT, hBn]
        ring
      rw [← real_inner_self_eq_norm_sq, hsq1]
      dsimp only [g]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hk_ne (logStar r) ⟨r, hr, rfl⟩]
    exact (sq_eq_sq₀ (norm_nonneg _)
      (mul_nonneg (hk_pos (logStar r) ⟨r, hr, rfl⟩).le (Real.sqrt_nonneg _))).mp hsq
  have h2_eq : Set.EqOn
      (logPullback (fun u ↦ mulStar (mulCurvature x u)
        (rpowStar (addStar oneStar (powStar (mulTorsionCurvatureRatio x u) 2)) ((1 : ℝ) / 2))))
      g U := by
    rintro _ ⟨r, hr, rfl⟩
    dsimp only [g]
    rw [logPullback_logStar, logStar_mulStar, logStar_rpowStar, logStar_addStar, logStar_oneStar,
      logStar_powStar, logStar_mulTorsionCurvatureRatio, ← Real.sqrt_eq_rpow,
      mulCurvature_eq_mulCurveCurvature hopen hsm2 hunit hr, logStar_mulCurveCurvature,
      mulTorsion_eq_mulCurveTorsion hopen hsmooth hunit hr (hκ r hr), logStar_mulCurveTorsion]
  apply logStar_injective
  rw [mulArcLength_def,
    logStar_mulStarIntegral_eq_intervalIntegral hopen (hg_cont.congr h1_eq) hsub,
    logStar_mulStarIntegral_eq_intervalIntegral hopen (hg_cont.congr h2_eq) hsub]
  exact intervalIntegral.integral_congr fun t ht ↦ (h1_eq (hsub ht)).trans (h2_eq (hsub ht)).symm

private lemma normal_frame_apparatus {n : ℕ} (hn : 4 ≤ n) {x : RStar → EStar3}
    {I : Set RStar} (hopen : IsOpen (logStar '' I)) (hsmooth : IsMulSmoothOn x I n)
    (hunit : IsUnitSpeedMulCurve x I) (hκ : ∀ u ∈ I, mulCurvature x u ≠ zeroStar) :
    (∀ t ∈ logStar '' I, MovingFrameSpec (logCurve (normalIndicatrix x))
      (fun u ↦ (Real.sqrt (1 + (InnerProductGeometry.frenetTorsion (logCurve x) u /
        InnerProductGeometry.frenetCurvature (logCurve x) u) ^ 2))⁻¹ •
        (-InnerProductGeometry.curveTangent (logCurve x) u +
          (InnerProductGeometry.frenetTorsion (logCurve x) u /
            InnerProductGeometry.frenetCurvature (logCurve x) u) •
            InnerProductGeometry.curveBinormal (logCurve x) u))
      (fun u ↦ (Real.sqrt (1 + logPullback (mulSlantRatio x) u ^ 2))⁻¹ •
        (-InnerProductGeometry.principalNormal (logCurve x) u +
          logPullback (mulSlantRatio x) u •
            InnerProductGeometry.curveBinormal (logCurve (tangentIndicatrix x)) u))
      (fun u ↦ (Real.sqrt (1 + logPullback (mulSlantRatio x) u ^ 2))⁻¹ •
        (InnerProductGeometry.curveBinormal (logCurve (tangentIndicatrix x)) u +
          logPullback (mulSlantRatio x) u • InnerProductGeometry.principalNormal (logCurve x) u))
      (fun u ↦ InnerProductGeometry.frenetCurvature (logCurve x) u *
        Real.sqrt (1 + (InnerProductGeometry.frenetTorsion (logCurve x) u /
          InnerProductGeometry.frenetCurvature (logCurve x) u) ^ 2))
      (fun u ↦ Real.sqrt (1 + logPullback (mulSlantRatio x) u ^ 2)) t) ∧
    (5 ≤ n → ∀ t ∈ logStar '' I,
      InnerProductGeometry.frenetTorsion (logCurve (normalIndicatrix x)) t =
        logPullback (mulCladRatio x) t *
          Real.sqrt (1 + logPullback (mulSlantRatio x) t ^ 2)) := by
  set U := logStar '' I; set γ := logCurve x
  set T := InnerProductGeometry.curveTangent γ; set N := InnerProductGeometry.principalNormal γ
  set B := InnerProductGeometry.curveBinormal γ
  set k := InnerProductGeometry.frenetCurvature γ; set τ := InnerProductGeometry.frenetTorsion γ
  have hsm4 : IsMulSmoothOn x I 4 := hsmooth.of_le (by exact_mod_cast hn)
  obtain ⟨hγ, hγ_unit, hk_pos, _, hηN, _, hκ_lp, _, hf_lp⟩ :=
    log_frenet_bridge (by omega : 3 ≤ 4) hopen hsm4 hunit hκ
  have hk_ne : ∀ u ∈ U, k u ≠ 0 := fun u hu ↦ (hk_pos u hu).ne'
  obtain ⟨hT_cd, hN_cd, hB_cd, hk_cd, hτ_cd⟩ :=
    contDiffOn_frenet_apparatus (by omega : 3 ≤ 4) hopen hγ hγ_unit hk_ne
  set f₀ : ℝ → ℝ := fun u ↦ τ u / k u
  set lam : ℝ → ℝ := fun u ↦ Real.sqrt (1 + f₀ u ^ 2)
  set Nₜ : ℝ → ℝ³ := fun u ↦ (lam u)⁻¹ • (-T u + f₀ u • B u)
  set Bₜ : ℝ → ℝ³ := fun u ↦ (lam u)⁻¹ • (f₀ u • T u + B u)
  set σ₀ : ℝ → ℝ := fun u ↦ deriv f₀ u / (k u * lam u ^ 3)
  set mu : ℝ → ℝ := fun u ↦ Real.sqrt (1 + σ₀ u ^ 2)
  set E₂ : ℝ → ℝ³ := fun u ↦ (mu u)⁻¹ • (-N u + σ₀ u • Bₜ u)
  set E₃ : ℝ → ℝ³ := fun u ↦ (mu u)⁻¹ • (σ₀ u • N u + Bₜ u)
  have hf₀_cd : ContDiffOn ℝ 1 f₀ U := hτ_cd.div (hk_cd.of_le (by norm_num)) hk_ne
  have hlam_cd : ContDiffOn ℝ 1 lam U := contDiffOn_sqrt_one_add_sq hf₀_cd
  have hlam_pos : ∀ u ∈ U, 0 < lam u := fun u _ ↦ Real.sqrt_pos.mpr (by positivity)
  have hmu_pos : ∀ u ∈ U, 0 < mu u := fun u _ ↦ Real.sqrt_pos.mpr (by positivity)
  have htan := tangent_frame_apparatus (by norm_num : 3 ≤ 4) hopen hsm4 hunit hκ
  have hσ_lp := mulSlantRatio_logPullback_eq hopen hsm4 hunit hκ
  have hBt_eq : ∀ u ∈ U,
      InnerProductGeometry.curveBinormal (logCurve (tangentIndicatrix x)) u = Bₜ u :=
    fun u hu ↦ (htan.1 u hu).2.2.2.2.2.1
  have hNt_cd : ContDiffOn ℝ 1 Nₜ U :=
    ((hlam_cd.inv fun u hu ↦ (hlam_pos u hu).ne').smul
      ((hT_cd.of_le (by norm_num)).neg.add (hf₀_cd.smul (hB_cd.of_le (by norm_num)))))
  have hframe_orth : ∀ u ∈ U,
      ‖Nₜ u‖ = 1 ∧ ‖E₂ u‖ = 1 ∧ ‖E₃ u‖ = 1 ∧ ⟪Nₜ u, E₂ u⟫ = 0 ∧ ⟪Nₜ u, E₃ u⟫ = 0 ∧
      toLp 2 (ofLp (Nₜ u) ⨯₃ ofLp (E₂ u)) = E₃ u := fun u hu ↦ by
    obtain ⟨hreg, hacc⟩ := InnerProductGeometry.frenetCurvature_pos_iff.mp (hk_pos u hu)
    have htan_orth := frenet_rotated_frame γ u (f₀ u) (hk_pos u hu)
    have hNtBt : ⟪Nₜ u, Bₜ u⟫ = 0 := by
      have hTn : ‖T u‖ = 1 := InnerProductGeometry.norm_curveTangent hreg
      have hBn : ‖B u‖ = 1 := InnerProductGeometry.norm_curveBinormal hreg hacc
      have hTB : ⟪T u, B u⟫ = 0 := InnerProductGeometry.inner_curveTangent_curveBinormal γ u
      have hBT : ⟪B u, T u⟫ = 0 := by rw [real_inner_comm, hTB]
      dsimp only [Nₜ, Bₜ]
      simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
        inner_neg_left, real_inner_self_eq_norm_sq, hTn, hBn, hTB, hBT]
      ring
    have hrot := orthonormal_rotated_frame (σ₀ u) htan_orth.1 htan_orth.2.1 htan_orth.2.2.1
      htan_orth.2.2.2.1 htan_orth.2.2.2.2.1 hNtBt htan_orth.2.2.2.2.2
    exact ⟨hrot.1, hrot.2.1, hrot.2.2.1, hrot.2.2.2.1, hrot.2.2.2.2.1, hrot.2.2.2.2.2⟩
  have hN_at : ∀ u ∈ U, HasDerivAt N ((k u * lam u) • Nₜ u) u := fun u hu ↦ by
    obtain ⟨hreg, hacc⟩ := InnerProductGeometry.frenetCurvature_pos_iff.mp (hk_pos u hu)
    refine (InnerProductGeometry.hasDerivAt_principalNormal
      ((hγ.of_le (by norm_num)).contDiffAt (hopen.mem_nhds hu)) hreg hacc).congr_deriv ?_
    rw [hγ_unit u hu, one_mul, one_mul]
    have hτ_eq : τ u = k u * f₀ u := (mul_div_cancel₀ (τ u) (hk_pos u hu).ne').symm
    change -k u • T u + τ u • B u = (k u * lam u) • ((lam u)⁻¹ • (-T u + f₀ u • B u))
    rw [hτ_eq]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
    field_simp [(hlam_pos u hu).ne']
  have hmain := frenet_vectors_of_moving_frame hopen
    (fun u hu ↦ mul_pos (hk_pos u hu) (hlam_pos u hu)) hmu_pos
    (fun u hu ↦ ((hk_cd.differentiableOn (by norm_num) u hu).differentiableAt
      (hopen.mem_nhds hu)).mul ((hlam_cd.differentiableOn one_ne_zero u hu).differentiableAt
      (hopen.mem_nhds hu)))
    (fun u hu ↦ (hNt_cd.differentiableOn one_ne_zero u hu).differentiableAt (hopen.mem_nhds hu))
    (fun u hu ↦ by
      rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hopen.mem_nhds hu) hηN),
        (hN_at u hu).deriv])
    (fun u hu ↦ by
      obtain ⟨hreg, hacc⟩ := InnerProductGeometry.frenetCurvature_pos_iff.mp (hk_pos u hu)
      have hT_at : HasDerivAt T (k u • N u) u := by
        simpa [hγ_unit u hu] using InnerProductGeometry.hasDerivAt_curveTangent
          ((hγ.of_le (by norm_num)).contDiffAt (hopen.mem_nhds hu)) hreg
      have hB_at : HasDerivAt B ((-τ u) • N u) u := by
        simpa [hγ_unit u hu, neg_smul] using InnerProductGeometry.hasDerivAt_curveBinormal
          ((hγ.of_le (by norm_num)).contDiffAt (hopen.mem_nhds hu)) hreg hacc
      have hf_at : HasDerivAt f₀ (deriv f₀ u) u :=
        ((hf₀_cd.differentiableOn one_ne_zero u hu).differentiableAt (hopen.mem_nhds hu)).hasDerivAt
      rw [show deriv Nₜ u = deriv (fun s ↦ (Real.sqrt (1 + f₀ s ^ 2))⁻¹ • (-T s + f₀ s • B s)) u
        from rfl, deriv_rot_comb hT_at hB_at hf_at]
      have hlu : lam u ≠ 0 := (hlam_pos u hu).ne'
      have hku : k u ≠ 0 := (hk_pos u hu).ne'
      have hmu : mu u ≠ 0 := (hmu_pos u hu).ne'
      have hsq : lam u ^ 2 = 1 + f₀ u ^ 2 := Real.sq_sqrt (by positivity)
      have hτ_eq : τ u = k u * f₀ u := (mul_div_cancel₀ (τ u) hku).symm
      change ((-k u + f₀ u * -τ u) / lam u) • N u + (deriv f₀ u / lam u ^ 2) • Bₜ u =
        (k u * lam u * mu u) • E₂ u
      rw [hτ_eq]; ext i; dsimp only [E₂, σ₀]; simp only [PiLp.add_apply, PiLp.smul_apply,
        PiLp.neg_apply, smul_eq_mul]
      have h1 : (-k u + f₀ u * -(k u * f₀ u)) / lam u = -(k u * (1 + f₀ u ^ 2)) / lam u := by ring
      rw [h1, ← hsq]; field_simp [hku, hlu, hmu])
    (fun u hu ↦ (hframe_orth u hu).1) (fun u hu ↦ (hframe_orth u hu).2.1)
    (fun u hu ↦ (hframe_orth u hu).2.2.2.1) (fun u hu ↦ (hframe_orth u hu).2.2.2.2.2)
  have hvec : ∀ t ∈ U, MovingFrameSpec (logCurve (normalIndicatrix x)) Nₜ
      (fun u ↦ (Real.sqrt (1 + logPullback (mulSlantRatio x) u ^ 2))⁻¹ •
        (-N u + logPullback (mulSlantRatio x) u •
          InnerProductGeometry.curveBinormal (logCurve (tangentIndicatrix x)) u))
      (fun u ↦ (Real.sqrt (1 + logPullback (mulSlantRatio x) u ^ 2))⁻¹ •
        (InnerProductGeometry.curveBinormal (logCurve (tangentIndicatrix x)) u +
          logPullback (mulSlantRatio x) u • N u))
      (fun u ↦ k u * lam u) (fun u ↦ Real.sqrt (1 + logPullback (mulSlantRatio x) u ^ 2)) t := by
    intro t ht
    obtain ⟨hsp, hrg, hac, h1, h2, h3, h4⟩ := hmain t ht
    dsimp only [Nₜ, E₂, E₃, mu, σ₀] at h1 h2 h3 h4
    rw [← hσ_lp t ht] at h2 h3 h4; rw [add_comm _ (Bₜ t), ← hBt_eq t ht] at h3
    rw [← hBt_eq t ht] at h2
    exact ⟨hsp, hrg, hac, h1, h2, h3, h4⟩
  refine ⟨hvec, fun hn5 ↦ ?_⟩
  have hsm5 : IsMulSmoothOn x I 5 := hsmooth.of_le (by exact_mod_cast hn5)
  obtain ⟨hγ5, _, _, _, _, _, _, _, _⟩ :=
    log_frenet_bridge (by omega : 3 ≤ 5) hopen hsm5 hunit hκ
  obtain ⟨_, hN_cd5, _, hk_cd5, hτ_cd5⟩ :=
    contDiffOn_frenet_apparatus (by omega : 3 ≤ 5) hopen hγ5 hγ_unit hk_ne
  have hf₀_cd5 : ContDiffOn ℝ 2 f₀ U := hτ_cd5.div (hk_cd5.of_le (by norm_num)) hk_ne
  have hdf₀_cd5 : ContDiffOn ℝ 1 (deriv f₀) U := hf₀_cd5.deriv_of_isOpen hopen (by norm_num)
  have hlam_cd5 : ContDiffOn ℝ 2 lam U := contDiffOn_sqrt_one_add_sq hf₀_cd5
  have hσ₀_cd5 : ContDiffOn ℝ 1 σ₀ U :=
    hdf₀_cd5.div ((hk_cd5.of_le (by norm_num)).mul ((hlam_cd5.of_le (by norm_num)).pow 3))
      fun u hu ↦ mul_ne_zero (hk_ne u hu) (pow_ne_zero 3 (hlam_pos u hu).ne')
  have hΓ_lp_eq : ∀ u ∈ U,
      logPullback (mulCladRatio x) u = deriv σ₀ u / (k u * lam u * mu u ^ 3) := by
    rintro u ⟨r, hr, rfl⟩
    have hσ_diff_r : MulDifferentiableAt (mulSlantRatio x) r := by
      rw [mulDifferentiableAt_iff]
      exact ((hσ₀_cd5.differentiableOn one_ne_zero (logStar r) ⟨r, hr, rfl⟩).differentiableAt
        (hopen.mem_nhds ⟨r, hr, rfl⟩)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hopen.mem_nhds ⟨r, hr, rfl⟩) fun t ht ↦ hσ_lp t ht)
    have hev_σ : logPullback (mulSlantRatio x) =ᶠ[nhds (logStar r)] σ₀ :=
      Filter.eventually_of_mem (hopen.mem_nhds ⟨r, hr, rfl⟩) hσ_lp
    have hk_eq : logStar (mulCurvature x r) = k (logStar r) := by
      simpa [logPullback_logStar] using hκ_lp ⟨r, hr, rfl⟩
    have hf_eq : logStar (mulTorsionCurvatureRatio x r) = f₀ (logStar r) := by
      simpa [logPullback_logStar] using hf_lp ⟨r, hr, rfl⟩
    have hσ_eq : logStar (mulSlantRatio x r) = σ₀ (logStar r) := by
      simpa [logPullback_logStar] using hσ_lp (logStar r) ⟨r, hr, rfl⟩
    rw [logPullback_logStar, logStar_mulCladRatio, logStar_mulStarDeriv hσ_diff_r,
      hev_σ.deriv_eq, hk_eq, hf_eq, hσ_eq]
    have h12 : (1 + f₀ (logStar r) ^ 2) ^ ((1 : ℝ) / 2) = lam (logStar r) :=
      (Real.sqrt_eq_rpow _).symm
    have hsq : mu (logStar r) ^ 2 = 1 + σ₀ (logStar r) ^ 2 := Real.sq_sqrt (by positivity)
    have h32 : (1 + σ₀ (logStar r) ^ 2) ^ ((3 : ℝ) / 2) = mu (logStar r) ^ 3 := by
      have hpos : 0 < 1 + σ₀ (logStar r) ^ 2 := by positivity
      rw [show ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hpos, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
      change (1 + σ₀ (logStar r) ^ 2) * mu (logStar r) = mu (logStar r) ^ 3; rw [← hsq]; ring
    rw [h12, h32]
  have hpoint : ∀ u ∈ U, MovingFrameSpec (logCurve (normalIndicatrix x)) Nₜ E₂ E₃
      (fun u ↦ k u * lam u) mu u := by
    intro u hu
    obtain ⟨hsp, hrg, hac, h1, h2, h3, h4⟩ := hvec u hu
    dsimp only at h2 h3 h4
    rw [hσ_lp u hu] at h2 h3 h4; rw [hBt_eq u hu] at h2 h3; rw [add_comm (Bₜ u) _] at h3
    exact ⟨hsp, hrg, hac, h1, h2, h3, h4⟩
  exact frenet_torsion_of_moving_frame hopen (hN_cd5.congr hηN)
    (fun u hu ↦ mul_pos (hk_pos u hu) (hlam_pos u hu)) hpoint
    (fun u hu ↦ by
      obtain ⟨hηt_cd, hreg_t, hacc_t, hspeed_t⟩ :=
        tangentIndicatrix_speed_and_regularity hopen hsm4 hunit hκ hu
      have hσ_at : HasDerivAt σ₀ (deriv σ₀ u) u :=
        ((hσ₀_cd5.differentiableOn one_ne_zero u hu).differentiableAt
          (hopen.mem_nhds hu)).hasDerivAt
      have hBt_at : HasDerivAt Bₜ ((-(k u * lam u * σ₀ u)) • Nₜ u) u := by
        have hev_Bt : InnerProductGeometry.curveBinormal (logCurve (tangentIndicatrix x)) =ᶠ[nhds u]
            Bₜ := Filter.eventually_of_mem (hopen.mem_nhds hu) hBt_eq
        refine ((InnerProductGeometry.hasDerivAt_curveBinormal
          (hηt_cd.contDiffAt (hopen.mem_nhds hu)) hreg_t hacc_t).congr_of_eventuallyEq
          hev_Bt.symm).congr_deriv ?_
        rw [hspeed_t, htan.2 (le_refl 4) u hu, hσ_lp u hu, (htan.1 u hu).2.2.2.2.1]
        ext i; dsimp only [lam, f₀, Nₜ]; simp only [PiLp.smul_apply, smul_eq_mul]; ring
      rw [deriv_rot_comb (hN_at u hu) hBt_at hσ_at, hΓ_lp_eq u hu, hσ_lp u hu]
      have hmu : mu u ≠ 0 := (hmu_pos u hu).ne'
      have hlu : lam u ≠ 0 := (hlam_pos u hu).ne'
      have hku : k u ≠ 0 := (hk_pos u hu).ne'
      have hsq : mu u ^ 2 = 1 + σ₀ u ^ 2 := Real.sq_sqrt (by positivity)
      change ((-(k u * lam u) + σ₀ u * -(k u * lam u * σ₀ u)) / mu u) • Nₜ u +
          (deriv σ₀ u / mu u ^ 2) • E₃ u =
        -(k u * lam u * mu u) • Nₜ u +
          (k u * lam u * (deriv σ₀ u / (k u * lam u * mu u ^ 3) * mu u)) • E₃ u
      congr 1
      · congr 1
        have h1 : (-(k u * lam u) + σ₀ u * -(k u * lam u * σ₀ u)) / mu u =
            -(k u * lam u * (1 + σ₀ u ^ 2)) / mu u := by ring
        rw [h1, ← hsq]; field_simp [hmu]
      · congr 1; field_simp [hku, hlu, hmu])
    (fun u hu ↦ (hframe_orth u hu).2.2.1) (fun u hu ↦ (hframe_orth u hu).2.2.2.2.1)

/-- Algebraic equivalence between the division-by-$\sigma$ and division-free expressions for the
principal normal $N_n$ of the normal indicatrix (Theorem 4.5). -/
theorem normalIndicatrix_normal_eq_div_free {x : RStar → EStar3} {s : RStar}
    (hσ : mulSlantRatio x s ≠ zeroStar) :
    smulStar
        (divStar (mulSlantRatio x s)
          (rpowStar (addStar oneStar (powStar (mulSlantRatio x s) 2)) ((1 : ℝ) / 2)))
        (vecSubStar (mulCurveBinormal (tangentIndicatrix x) s)
          (smulStar (invStar (mulSlantRatio x s)) (mulNormal x s))) =
      smulStar
        (invStar (rpowStar (addStar oneStar (powStar (mulSlantRatio x s) 2)) ((1 : ℝ) / 2)))
        (vecAddStar (vecNegStar (mulNormal x s))
          (smulStar (mulSlantRatio x s) (mulCurveBinormal (tangentIndicatrix x) s))) := by
  have hσ0 : logStar (mulSlantRatio x s) ≠ 0 :=
    fun h ↦ hσ (logStar_eq_zero_iff.mp h)
  apply toEuclidean.injective; ext i
  simp only [toEuclidean_smulStar, logStar_divStar, logStar_rpowStar, logStar_addStar,
    logStar_oneStar, logStar_powStar, toEuclidean_vecSubStar, logStar_invStar,
    toEuclidean_vecAddStar, toEuclidean_vecNegStar, PiLp.smul_apply, PiLp.sub_apply,
    PiLp.add_apply, PiLp.neg_apply, smul_eq_mul]
  field_simp [hσ0]; ring

/-- Division-free form of Theorem 4.5: Multiplicative Frenet vectors $\{T_n, N_n, B_n\}$ of the
normal indicatrix $\mathbf{x}_n = \mathbf{n}$ without requiring $\sigma(s) \neq 0_*$ (with repaired
$+_* \sigma \cdot_* \mathbf{n}$ sign in $B_n$). -/
theorem normalIndicatrix_frenet_vectors_div_free {x : RStar → EStar3} {I : Set RStar}
    (hopen : IsOpen (logStar '' I)) (hsmooth : IsMulSmoothOn x I 4)
    (hunit : IsUnitSpeedMulCurve x I) (hκ : ∀ u ∈ I, mulCurvature x u ≠ zeroStar)
    {s : RStar} (hs : s ∈ I) :
    mulCurveTangent (normalIndicatrix x) s =
        smulStar
          (invStar (rpowStar (addStar oneStar (powStar (mulTorsionCurvatureRatio x s) 2))
            ((1 : ℝ) / 2)))
          (vecAddStar (vecNegStar (mulTangent x s))
            (smulStar (mulTorsionCurvatureRatio x s) (mulBinormal x s))) ∧
      mulCurveNormal (normalIndicatrix x) s =
        smulStar
          (invStar (rpowStar (addStar oneStar (powStar (mulSlantRatio x s) 2)) ((1 : ℝ) / 2)))
          (vecAddStar (vecNegStar (mulNormal x s))
            (smulStar (mulSlantRatio x s) (mulCurveBinormal (tangentIndicatrix x) s))) ∧
      mulCurveBinormal (normalIndicatrix x) s =
        smulStar
          (invStar (rpowStar (addStar oneStar (powStar (mulSlantRatio x s) 2)) ((1 : ℝ) / 2)))
          (vecAddStar (mulCurveBinormal (tangentIndicatrix x) s)
            (smulStar (mulSlantRatio x s) (mulNormal x s))) := by
  obtain ⟨_, _, _, hTn, hNn, hBn, _⟩ :=
    (normal_frame_apparatus (le_refl 4) hopen hsmooth hunit hκ).1 (logStar s) ⟨s, hs, rfl⟩
  obtain ⟨hT', hN', hB', _, _, hf'⟩ :=
    mulFrenet_toEuclidean_bridge hopen (hsmooth.of_le (by norm_num)) hunit hκ hs
  refine ⟨?_, ?_, ?_⟩ <;> apply toEuclidean.injective
  · simp only [toEuclidean_mulCurveTangent, hTn, toEuclidean_smulStar, logStar_invStar,
      logStar_rpowStar, logStar_addStar, logStar_oneStar, logStar_powStar, hf',
      ← Real.sqrt_eq_rpow, toEuclidean_vecAddStar, toEuclidean_vecNegStar, hT', hB']
  · simp only [toEuclidean_mulCurveNormal, hNn, toEuclidean_smulStar, logStar_invStar,
      logStar_rpowStar, logStar_addStar, logStar_oneStar, logStar_powStar, logPullback_logStar,
      ← Real.sqrt_eq_rpow, toEuclidean_vecAddStar, toEuclidean_vecNegStar, hN',
      toEuclidean_mulCurveBinormal]
  · simp only [toEuclidean_mulCurveBinormal, hBn, toEuclidean_smulStar, logStar_invStar,
      logStar_rpowStar, logStar_addStar, logStar_oneStar, logStar_powStar, logPullback_logStar,
      ← Real.sqrt_eq_rpow, toEuclidean_vecAddStar, hN', toEuclidean_mulCurveBinormal]

/-- Theorem 4.5: Multiplicative Frenet vectors $\{T_n, N_n, B_n\}$ of the normal indicatrix
$\mathbf{x}_n = \mathbf{n}$ when $\sigma(s) \neq 0_*$ (with repaired $+_* \sigma \cdot_* \mathbf{n}$
sign in $B_n$). -/
theorem normalIndicatrix_frenet_vectors {x : RStar → EStar3} {I : Set RStar}
    (hopen : IsOpen (logStar '' I)) (hsmooth : IsMulSmoothOn x I 4)
    (hunit : IsUnitSpeedMulCurve x I) (hκ : ∀ u ∈ I, mulCurvature x u ≠ zeroStar)
    {s : RStar} (hs : s ∈ I) (hσ : mulSlantRatio x s ≠ zeroStar) :
    mulCurveTangent (normalIndicatrix x) s =
        smulStar
          (invStar (rpowStar (addStar oneStar (powStar (mulTorsionCurvatureRatio x s) 2))
            ((1 : ℝ) / 2)))
          (vecAddStar (vecNegStar (mulTangent x s))
            (smulStar (mulTorsionCurvatureRatio x s) (mulBinormal x s))) ∧
      mulCurveNormal (normalIndicatrix x) s =
        smulStar
          (divStar (mulSlantRatio x s)
            (rpowStar (addStar oneStar (powStar (mulSlantRatio x s) 2)) ((1 : ℝ) / 2)))
          (vecSubStar (mulCurveBinormal (tangentIndicatrix x) s)
            (smulStar (invStar (mulSlantRatio x s)) (mulNormal x s))) ∧
      mulCurveBinormal (normalIndicatrix x) s =
        smulStar
          (invStar (rpowStar (addStar oneStar (powStar (mulSlantRatio x s) 2)) ((1 : ℝ) / 2)))
          (vecAddStar (mulCurveBinormal (tangentIndicatrix x) s)
            (smulStar (mulSlantRatio x s) (mulNormal x s))) := by
  obtain ⟨hTn, hNn, hBn⟩ := normalIndicatrix_frenet_vectors_div_free hopen hsmooth hunit hκ hs
  exact ⟨hTn, hNn.trans (normalIndicatrix_normal_eq_div_free hσ).symm, hBn⟩

/-- Proposition 4.6: Multiplicative curvature $\kappa_n$ and torsion $\tau_n$ of
the normal indicatrix $\mathbf{x}_n = \mathbf{n}$, and the identity $\tau_n /_* \kappa_n = \Gamma$.
-/
theorem normalIndicatrix_curvatures {x : RStar → EStar3} {I : Set RStar}
    (hopen : IsOpen (logStar '' I)) (hsmooth : IsMulSmoothOn x I 5)
    (hunit : IsUnitSpeedMulCurve x I) (hκ : ∀ u ∈ I, mulCurvature x u ≠ zeroStar)
    {s : RStar} (hs : s ∈ I) :
    mulCurveCurvature (normalIndicatrix x) s =
        rpowStar (addStar oneStar (powStar (mulSlantRatio x s) 2)) ((1 : ℝ) / 2) ∧
      mulCurveTorsion (normalIndicatrix x) s =
        mulStar (mulCladRatio x s)
          (rpowStar (addStar oneStar (powStar (mulSlantRatio x s) 2)) ((1 : ℝ) / 2)) ∧
      divStar (mulCurveTorsion (normalIndicatrix x) s)
        (mulCurveCurvature (normalIndicatrix x) s) = mulCladRatio x s := by
  have hnor := normal_frame_apparatus (by norm_num : 4 ≤ 5) hopen hsmooth hunit hκ
  obtain ⟨_, _, _, _, _, _, hκn⟩ := hnor.1 (logStar s) ⟨s, hs, rfl⟩
  have hτn := hnor.2 (le_refl 5) (logStar s) ⟨s, hs, rfl⟩
  have h1 : mulCurveCurvature (normalIndicatrix x) s =
      rpowStar (addStar oneStar (powStar (mulSlantRatio x s) 2)) ((1 : ℝ) / 2) :=
    logStar_injective (by
      dsimp only at hκn
      rw [logStar_mulCurveCurvature, hκn, logStar_rpowStar, logStar_addStar,
        logStar_oneStar, logStar_powStar, logPullback_logStar, ← Real.sqrt_eq_rpow])
  have h2 : mulCurveTorsion (normalIndicatrix x) s = mulStar (mulCladRatio x s)
      (rpowStar (addStar oneStar (powStar (mulSlantRatio x s) 2)) ((1 : ℝ) / 2)) :=
    logStar_injective (by simp only [logStar_mulCurveTorsion, hτn, logStar_mulStar,
      logPullback_logStar, logStar_rpowStar, logStar_addStar, logStar_oneStar, logStar_powStar,
      ← Real.sqrt_eq_rpow])
  refine ⟨h1, h2, logStar_injective ?_⟩
  rw [h1, h2, logStar_divStar, logStar_mulStar, logStar_rpowStar, logStar_addStar, logStar_oneStar,
    logStar_powStar, ← Real.sqrt_eq_rpow]
  have hs0 : Real.sqrt (1 + logStar (mulSlantRatio x s) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hs0]

end NormalIndicatrix

section BinormalIndicatrix

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Proposition 4.7: The multiplicative arc length parameter of the binormal indicatrix
$\mathbf{x}_b = \mathbf{b}$ is $s_b = \int_{*s_0}^s \tau(u) \cdot_* d_* u$ when
$\log_* \tau(u) > 0$. -/
theorem binormalIndicatrix_arcLength {x : RStar → EStar3} {I : Set RStar}
    (hopen : IsOpen (logStar '' I)) (hsmooth : IsMulSmoothOn x I 3)
    (hunit : IsUnitSpeedMulCurve x I) (hκ : ∀ u ∈ I, mulCurvature x u ≠ zeroStar)
    (hτ : ∀ u ∈ I, 0 < logStar (mulTorsion x u))
    {s₀ s : RStar} (hsub : Set.uIcc (logStar s₀) (logStar s) ⊆ logStar '' I) :
    mulArcLength (binormalIndicatrix x) s₀ s = mulStarIntegral (mulTorsion x) s₀ s := by
  set U := logStar '' I
  set τ := InnerProductGeometry.frenetTorsion (logCurve x)
  obtain ⟨hγ, hγ_unit, hk_pos, _, _, _, _, hτ_lp, _⟩ :=
    log_frenet_bridge (le_refl 3) hopen hsmooth hunit hκ
  obtain ⟨_, _, _, _, hτ_cd⟩ :=
    contDiffOn_frenet_apparatus (le_refl 3) hopen hγ hγ_unit fun t ht ↦ (hk_pos t ht).ne'
  have h1_eq : Set.EqOn
      (logPullback (fun u ↦ normStar (vecMulStarDeriv (binormalIndicatrix x) u))) τ U := by
    rintro _ ⟨r, hr, rfl⟩
    rw [logPullback_logStar, binormalIndicatrix_def,
      vecMulStarDeriv_mulBinormal hopen hsmooth hunit hr (hκ r hr), logStar_normStar_eq_norm,
      toEuclidean_vecNegStar, toEuclidean_smulStar, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (hτ r hr),
      (isUnitStar_iff_norm_toEuclidean _).mp
        (mulNormal_isUnitStar hopen (hsmooth.of_le (by norm_num)) hunit hr (hκ r hr)), mul_one]
    simpa [logPullback_logStar] using hτ_lp ⟨r, hr, rfl⟩
  apply logStar_injective
  rw [mulArcLength_def,
    logStar_mulStarIntegral_eq_intervalIntegral hopen (hτ_cd.continuousOn.congr h1_eq) hsub,
    logStar_mulStarIntegral_eq_intervalIntegral hopen (hτ_cd.continuousOn.congr hτ_lp) hsub]
  exact intervalIntegral.integral_congr fun t ht ↦ (h1_eq (hsub ht)).trans (hτ_lp (hsub ht)).symm

private lemma binormal_frame_apparatus {n : ℕ} (hn : 4 ≤ n) {x : RStar → EStar3}
    {I : Set RStar} (hopen : IsOpen (logStar '' I)) (hsmooth : IsMulSmoothOn x I n)
    (hunit : IsUnitSpeedMulCurve x I) (hκ : ∀ u ∈ I, mulCurvature x u ≠ zeroStar) :
    (∀ t ∈ {u ∈ logStar '' I | 0 < InnerProductGeometry.frenetTorsion (logCurve x) u},
      MovingFrameSpec (logCurve (binormalIndicatrix x))
        (fun u ↦ -InnerProductGeometry.principalNormal (logCurve x) u)
        (fun u ↦ (Real.sqrt (1 + (InnerProductGeometry.frenetTorsion (logCurve x) u /
          InnerProductGeometry.frenetCurvature (logCurve x) u) ^ 2))⁻¹ •
          (InnerProductGeometry.curveTangent (logCurve x) u -
            (InnerProductGeometry.frenetTorsion (logCurve x) u /
              InnerProductGeometry.frenetCurvature (logCurve x) u) •
              InnerProductGeometry.curveBinormal (logCurve x) u))
        (fun u ↦ (Real.sqrt (1 + (InnerProductGeometry.frenetTorsion (logCurve x) u /
          InnerProductGeometry.frenetCurvature (logCurve x) u) ^ 2))⁻¹ •
          ((InnerProductGeometry.frenetTorsion (logCurve x) u /
            InnerProductGeometry.frenetCurvature (logCurve x) u) •
            InnerProductGeometry.curveTangent (logCurve x) u +
            InnerProductGeometry.curveBinormal (logCurve x) u))
        (InnerProductGeometry.frenetTorsion (logCurve x))
        (fun u ↦ Real.sqrt (1 + (InnerProductGeometry.frenetTorsion (logCurve x) u /
          InnerProductGeometry.frenetCurvature (logCurve x) u) ^ 2) /
          (InnerProductGeometry.frenetTorsion (logCurve x) u /
            InnerProductGeometry.frenetCurvature (logCurve x) u)) t) ∧
    (5 ≤ n → ∀ t ∈ {u ∈ logStar '' I | 0 < InnerProductGeometry.frenetTorsion (logCurve x) u},
      InnerProductGeometry.frenetTorsion (logCurve (binormalIndicatrix x)) t =
        -(logPullback (mulSlantRatio x) t *
          Real.sqrt (1 + (InnerProductGeometry.frenetTorsion (logCurve x) t /
            InnerProductGeometry.frenetCurvature (logCurve x) t) ^ 2) /
          (InnerProductGeometry.frenetTorsion (logCurve x) t /
            InnerProductGeometry.frenetCurvature (logCurve x) t))) := by
  set U := logStar '' I; set γ := logCurve x
  set T := InnerProductGeometry.curveTangent γ; set N := InnerProductGeometry.principalNormal γ
  set B := InnerProductGeometry.curveBinormal γ
  set k := InnerProductGeometry.frenetCurvature γ; set τ := InnerProductGeometry.frenetTorsion γ
  have hsm4 : IsMulSmoothOn x I 4 := hsmooth.of_le (by exact_mod_cast hn)
  obtain ⟨hγ, hγ_unit, hk_pos, _, _, hηB, _, _, _⟩ :=
    log_frenet_bridge (by omega : 3 ≤ 4) hopen hsm4 hunit hκ
  have hk_ne : ∀ u ∈ U, k u ≠ 0 := fun u hu ↦ (hk_pos u hu).ne'
  obtain ⟨_, hN_cd, _, _, hτ_cd⟩ :=
    contDiffOn_frenet_apparatus (by omega : 3 ≤ 4) hopen hγ hγ_unit hk_ne
  set U₀ : Set ℝ := {u ∈ U | 0 < τ u}
  have hU₀_open : IsOpen U₀ := hτ_cd.continuousOn.isOpen_inter_preimage hopen isOpen_Ioi
  set f₀ : ℝ → ℝ := fun u ↦ τ u / k u
  set lam : ℝ → ℝ := fun u ↦ Real.sqrt (1 + f₀ u ^ 2)
  set E₁ : ℝ → ℝ³ := fun u ↦ -N u
  set E₂ : ℝ → ℝ³ := fun u ↦ (lam u)⁻¹ • (T u - f₀ u • B u)
  set E₃ : ℝ → ℝ³ := fun u ↦ (lam u)⁻¹ • (f₀ u • T u + B u)
  have hf₀_pos : ∀ u ∈ U₀, 0 < f₀ u := fun u hu ↦ div_pos hu.2 (hk_pos u hu.1)
  have hlam_pos : ∀ u ∈ U₀, 0 < lam u := fun u _ ↦ Real.sqrt_pos.mpr (by positivity)
  have hframe_orth : ∀ u ∈ U₀,
      ‖E₁ u‖ = 1 ∧ ‖E₂ u‖ = 1 ∧ ⟪E₁ u, E₂ u⟫ = 0 ∧
      toLp 2 (ofLp (E₁ u) ⨯₃ ofLp (E₂ u)) = E₃ u := fun u hu ↦ by
    have hrot := frenet_rotated_frame γ u (f₀ u) (hk_pos u hu.1)
    have hE₂_neg : E₂ u = -((lam u)⁻¹ • (-T u + f₀ u • B u)) := by
      ext i; dsimp only [E₂]; simp only [PiLp.neg_apply, PiLp.smul_apply, PiLp.sub_apply,
        PiLp.add_apply, smul_eq_mul]; ring
    refine ⟨by rw [show E₁ u = -N u from rfl, norm_neg]; exact hrot.1,
      by rw [hE₂_neg, norm_neg]; exact hrot.2.1,
      by rw [show E₁ u = -N u from rfl, hE₂_neg, inner_neg_left, inner_neg_right, neg_neg]
         exact hrot.2.2.2.1, ?_⟩
    rw [show E₁ u = -N u from rfl, hE₂_neg]; ext i
    simp only [ofLp_neg, map_neg, LinearMap.neg_apply, neg_neg]
    exact congrFun (congrArg ofLp hrot.2.2.2.2.2) i
  have hvec := frenet_vectors_of_moving_frame hU₀_open
    (fun _ hu ↦ hu.2) (fun u hu ↦ div_pos (hlam_pos u hu) (hf₀_pos u hu))
    (fun u hu ↦ (hτ_cd.differentiableOn one_ne_zero u hu.1).differentiableAt (hopen.mem_nhds hu.1))
    (fun u hu ↦ ((hN_cd.differentiableOn (by norm_num) u hu.1).differentiableAt
      (hopen.mem_nhds hu.1)).neg)
    (fun u hu ↦ by
      obtain ⟨hreg, hacc⟩ := InnerProductGeometry.frenetCurvature_pos_iff.mp (hk_pos u hu.1)
      rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hopen.mem_nhds hu.1) hηB),
        InnerProductGeometry.deriv_curveBinormal
          ((hγ.of_le (by norm_num)).contDiffAt (hopen.mem_nhds hu.1)) hreg hacc,
        hγ_unit u hu.1, one_mul]
      simp only [Pi.neg_apply, neg_smul, smul_neg]; rfl)
    (fun u hu ↦ by
      obtain ⟨hreg, hacc⟩ := InnerProductGeometry.frenetCurvature_pos_iff.mp (hk_pos u hu.1)
      have hN_at : HasDerivAt N (-k u • T u + τ u • B u) u := by
        simpa [hγ_unit u hu.1] using InnerProductGeometry.hasDerivAt_principalNormal
          ((hγ.of_le (by norm_num)).contDiffAt (hopen.mem_nhds hu.1)) hreg hacc
      have hf0 : f₀ u ≠ 0 := (hf₀_pos u hu).ne'
      have hτ_eq : τ u = k u * f₀ u := (mul_div_cancel₀ (τ u) (hk_pos u hu.1).ne').symm
      change deriv (-N) u = (τ u * (lam u / f₀ u)) • E₂ u
      rw [hN_at.neg.deriv, hτ_eq]; ext i; dsimp only [E₂]
      simp only [PiLp.neg_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hf0, (hlam_pos u hu).ne']; ring)
    (fun u hu ↦ (hframe_orth u hu).1) (fun u hu ↦ (hframe_orth u hu).2.1)
    (fun u hu ↦ (hframe_orth u hu).2.2.1) (fun u hu ↦ (hframe_orth u hu).2.2.2)
  refine ⟨hvec, fun hn5 ↦ ?_⟩
  have hsm5 : IsMulSmoothOn x I 5 := hsmooth.of_le (by exact_mod_cast hn5)
  obtain ⟨hγ5, _, _, _, _, _, _, _, _⟩ :=
    log_frenet_bridge (by omega : 3 ≤ 5) hopen hsm5 hunit hκ
  obtain ⟨_, _, hB_cd5, _, _⟩ :=
    contDiffOn_frenet_apparatus (by omega : 3 ≤ 5) hopen hγ5 hγ_unit hk_ne
  have htan := tangent_frame_apparatus (by omega : 3 ≤ 4) hopen hsm4 hunit hκ
  have hη_cd : ContDiffOn ℝ 3 (logCurve (binormalIndicatrix x)) U₀ :=
    (hB_cd5.mono fun _ (h : _ ∈ U₀) ↦ h.1).congr fun u hu ↦ hηB hu.1
  have hE₂_eq : ∀ u ∈ U₀,
      E₂ u = -InnerProductGeometry.principalNormal (logCurve (tangentIndicatrix x)) u := by
    intro u hu; rw [(htan.1 u hu.1).2.2.2.2.1]; ext i; dsimp only [E₂]
    simp only [PiLp.neg_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]; ring
  have hE₃_eq : ∀ u ∈ U₀,
      E₃ u = InnerProductGeometry.curveBinormal (logCurve (tangentIndicatrix x)) u :=
    fun u hu ↦ ((htan.1 u hu.1).2.2.2.2.2.1).symm
  exact frenet_torsion_of_moving_frame hU₀_open hη_cd (fun _ hu ↦ hu.2) hvec
    (fun u hu ↦ by
      have hev_E₂ : E₂ =ᶠ[nhds u]
          -InnerProductGeometry.principalNormal (logCurve (tangentIndicatrix x)) :=
        Filter.eventually_of_mem (hU₀_open.mem_nhds hu) hE₂_eq
      obtain ⟨hηt_cd, hreg_t, hacc_t, hspeed_t⟩ :=
        tangentIndicatrix_speed_and_regularity hopen hsm4 hunit hκ hu.1
      have hNt_at := InnerProductGeometry.hasDerivAt_principalNormal
        (hηt_cd.contDiffAt (hopen.mem_nhds hu.1)) hreg_t hacc_t
      rw [Filter.EventuallyEq.deriv_eq hev_E₂, hNt_at.neg.deriv, (htan.1 u hu.1).2.2.2.1,
        (htan.1 u hu.1).2.2.2.2.2.2, htan.2 (le_refl 4) u hu.1, ← hE₃_eq u hu, hspeed_t]
      have hf0 : f₀ u ≠ 0 := (hf₀_pos u hu).ne'
      have hτ_eq : τ u = k u * f₀ u := (mul_div_cancel₀ (τ u) (hk_pos u hu.1).ne').symm
      change -(-(k u * lam u) • N u +
          (k u * (logPullback (mulSlantRatio x) u * lam u)) • E₃ u) =
        -(τ u * (lam u / f₀ u)) • E₁ u +
          (τ u * -(logPullback (mulSlantRatio x) u * lam u / f₀ u)) • E₃ u
      rw [hτ_eq]; ext i; dsimp only [E₁]
      simp only [PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hf0]; ring)
    (fun u hu ↦ by
      obtain ⟨_, hreg_t, hac_t, _⟩ := htan.1 u hu.1
      rw [show ‖E₃ u‖ = ‖InnerProductGeometry.curveBinormal (logCurve (tangentIndicatrix x)) u‖
        by rw [hE₃_eq u hu]]
      exact InnerProductGeometry.norm_curveBinormal hreg_t hac_t)
    (fun u hu ↦ by
      rw [show (-InnerProductGeometry.principalNormal (logCurve x)) u =
          -InnerProductGeometry.curveTangent (logCurve (tangentIndicatrix x)) u by
        simp only [Pi.neg_apply, (htan.1 u hu.1).2.2.2.1],
        hE₃_eq u hu, inner_neg_left, InnerProductGeometry.inner_curveTangent_curveBinormal,
        neg_zero])

/-- Theorem 4.8: Multiplicative Frenet vectors $\{T_b, N_b, B_b\}$ of the binormal indicatrix
$\mathbf{x}_b = \mathbf{b}$ when $\log_* \tau(s) > 0$. -/
theorem binormalIndicatrix_frenet_vectors {x : RStar → EStar3} {I : Set RStar}
    (hopen : IsOpen (logStar '' I)) (hsmooth : IsMulSmoothOn x I 4)
    (hunit : IsUnitSpeedMulCurve x I) (hκ : ∀ u ∈ I, mulCurvature x u ≠ zeroStar)
    {s : RStar} (hs : s ∈ I) (hτ : 0 < logStar (mulTorsion x s)) :
    mulCurveTangent (binormalIndicatrix x) s = vecNegStar (mulNormal x s) ∧
      mulCurveNormal (binormalIndicatrix x) s =
        smulStar
          (invStar (rpowStar (addStar oneStar (powStar (mulTorsionCurvatureRatio x s) 2))
            ((1 : ℝ) / 2)))
          (vecSubStar (mulTangent x s)
            (smulStar (mulTorsionCurvatureRatio x s) (mulBinormal x s))) ∧
      mulCurveBinormal (binormalIndicatrix x) s =
        smulStar
          (invStar (rpowStar (addStar oneStar (powStar (mulTorsionCurvatureRatio x s) 2))
            ((1 : ℝ) / 2)))
          (vecAddStar (smulStar (mulTorsionCurvatureRatio x s) (mulTangent x s))
            (mulBinormal x s)) := by
  obtain ⟨hT', hN', hB', _, hτ', hf'⟩ :=
    mulFrenet_toEuclidean_bridge hopen (hsmooth.of_le (by norm_num)) hunit hκ hs
  obtain ⟨_, _, _, hTb, hNb, hBb, _⟩ :=
    (binormal_frame_apparatus (le_refl 4) hopen hsmooth hunit hκ).1
      (logStar s) ⟨⟨s, hs, rfl⟩, hτ' ▸ hτ⟩
  refine ⟨toEuclidean.injective
      (by rw [toEuclidean_mulCurveTangent, hTb, toEuclidean_vecNegStar, hN']),
    toEuclidean.injective (by simp only [toEuclidean_mulCurveNormal, hNb, toEuclidean_smulStar,
      logStar_invStar, logStar_rpowStar, logStar_addStar, logStar_oneStar, logStar_powStar, hf',
      ← Real.sqrt_eq_rpow, toEuclidean_vecSubStar, hT', hB']),
    toEuclidean.injective (by simp only [toEuclidean_mulCurveBinormal, hBb, toEuclidean_smulStar,
      logStar_invStar, logStar_rpowStar, logStar_addStar, logStar_oneStar, logStar_powStar, hf',
      ← Real.sqrt_eq_rpow, toEuclidean_vecAddStar, hT', hB'])⟩

/-- Proposition 4.9: Multiplicative curvature $\kappa_b$ and torsion $\tau_b$ of the binormal
indicatrix $\mathbf{x}_b = \mathbf{b}$ when $\log_* \tau(s) > 0$ (with repaired $\log_* f(s)$
argument in $\tau_b$). -/
theorem binormalIndicatrix_curvatures {x : RStar → EStar3} {I : Set RStar}
    (hopen : IsOpen (logStar '' I)) (hsmooth : IsMulSmoothOn x I 5)
    (hunit : IsUnitSpeedMulCurve x I) (hκ : ∀ u ∈ I, mulCurvature x u ≠ zeroStar)
    {s : RStar} (hs : s ∈ I) (hτ : 0 < logStar (mulTorsion x s)) :
    mulCurveCurvature (binormalIndicatrix x) s =
        divStar
          (rpowStar (addStar oneStar (powStar (mulTorsionCurvatureRatio x s) 2)) ((1 : ℝ) / 2))
          (mulTorsionCurvatureRatio x s) ∧
      mulCurveTorsion (binormalIndicatrix x) s =
        divStar
          (mulStar (negStar (mulSlantRatio x s))
            (rpowStar (addStar oneStar (powStar (mulTorsionCurvatureRatio x s) 2)) ((1 : ℝ) / 2)))
          (mulTorsionCurvatureRatio x s) := by
  obtain ⟨_, _, _, _, hτ', hf'⟩ :=
    mulFrenet_toEuclidean_bridge hopen (hsmooth.of_le (by norm_num)) hunit hκ hs
  have hbin := binormal_frame_apparatus (by norm_num : 4 ≤ 5) hopen hsmooth hunit hκ
  obtain ⟨_, _, _, _, _, _, hκb⟩ := hbin.1 (logStar s) ⟨⟨s, hs, rfl⟩, hτ' ▸ hτ⟩
  have hτb := hbin.2 (le_refl 5) (logStar s) ⟨⟨s, hs, rfl⟩, hτ' ▸ hτ⟩
  refine ⟨logStar_injective (by simp only [logStar_mulCurveCurvature, hκb, logStar_divStar,
      logStar_rpowStar, logStar_addStar, logStar_oneStar, logStar_powStar, hf',
      ← Real.sqrt_eq_rpow]),
    logStar_injective (by simp only [logStar_mulCurveTorsion, hτb, logStar_divStar, logStar_mulStar,
      logStar_negStar, logPullback_logStar, logStar_rpowStar, logStar_addStar, logStar_oneStar,
      logStar_powStar, hf', ← Real.sqrt_eq_rpow]; ring)⟩

end BinormalIndicatrix
end Papers.arxiv_2403_11282
