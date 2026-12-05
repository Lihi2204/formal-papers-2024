module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Fortunati, Massimiliano
   d'Aquino, Claudio Serpico, "Analytical solutions for ultra-fast precessional switching in
   inertial magnetization dynamics", arXiv:2410.16933, https://arxiv.org/abs/2410.16933.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_16933.VariationOfConstants

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Coordinate Lifting, Frame Bounds, and Maximal-Interval Grönwall Bootstrap

Supporting analytic infrastructure for Section 5 (, `main.tex:618–747`)
and Section 6 (, `main.tex:786–788`) of Fortunati–d'Aquino–Serpico,
*Analytical solutions for ultra-fast precessional switching in inertial magnetization dynamics*
(`main.tex`).

## Main declarations

* `abs_one_sub_cos_le`, `abs_cos_sub_cos_le_of_le`, `abs_mul_sub_mul_le`,
  `half_le_cos_of_abs_le_one`, `norm_fin3_le_of_abs_le`, `norm_sphericalMap_sub_le`,
  `norm_sphericalMapDeriv_sub_le`, `norm_rotC_mulVec`: trigonometric, mean-value, spherical frame,
  and $SO(3)$ norm-transfer bounds.
* `stateToChiXi`, `chiXiToState`, `stateToChiXi_def`, `chiXiToState_def`,
  `chiXiToState_stateToChiXi`, `stateToChiXi_chiXiToState`, `abs_chiXiToState_sub_le`,
  `exactChiXiForcing₁`, `exactChiXiForcing₂`, `exactChiXiForcing₁_def`, `exactChiXiForcing₂_def`,
  `exists_sphericalVecField_gronwall_bound`: unified `(ξ̃, χ)` coordinate lift around any base
  colatitude `θBase ∈ (0, π)`, maximal-interval existence bootstrap in `polesFreeStrip`, and
  linear-in-`τ` Grönwall comparison estimate against `expIntegrableMatrix`.

## Source correspondence

* `main.tex`, Sections 5–6 (`main.tex:618–788`):
  analytical lift of `sphericalVecField` around general base colatitude `θBase ∈ (0, π)`,
  rigorous domain-exit bootstrap in `polesFreeStrip` (`ODE.exists_maximalSolutionOn_open`), and
  variation-of-constants Grönwall error bound used by `Papers.arxiv_2410_16933.Approximation`.

## Formalization Notes

None in this module (Section 5 source discrepancies and witnesses are formalized in
`Papers.arxiv_2410_16933.Approximation`).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped Matrix RealInnerProductSpace

namespace Dynamics.InertialLLG

/-! ### 1. Elementary Trigonometric, Mean-Value, and Spherical Norm Bounds -/

section TrigAndFrameBounds

/-- Quadratic remainder bound `|1 - cos x| ≤ x ^ 2 / 2` for all `x : ℝ`. -/
theorem abs_one_sub_cos_le (x : ℝ) : |1 - Real.cos x| ≤ x ^ 2 / 2 := by
  have hcos : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (x / 2)
    have hsq := Real.cos_sq_add_sin_sq (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h2
    linarith
  rw [hcos, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sq]
  calc
    2 * Real.sin (x / 2) ^ 2 = 2 * |Real.sin (x / 2)| ^ 2 := by rw [sq_abs]
    _ ≤ 2 * |x / 2| ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2)
        (by norm_num)
    _ = x ^ 2 / 2 := by rw [sq_abs]; ring

/-- Mean-value cosine Lipschitz bound `|cos a - cos b| ≤ r * |a - b|` for `|a|, |b| ≤ r`. -/
theorem abs_cos_sub_cos_le_of_le {a b r : ℝ} (ha : |a| ≤ r) (hb : |b| ≤ r) :
    |Real.cos a - Real.cos b| ≤ r * |a - b| := by
  have hle_seg : ∀ u v : ℝ, |u| ≤ r → |v| ≤ r → u ≤ v →
      |Real.cos v - Real.cos u| ≤ r * (v - u) := fun u v hu hv huv ↦ by
    have hdiff : ∀ x ∈ Icc u v, HasDerivWithinAt Real.cos (-Real.sin x) (Icc u v) x := fun x _ ↦
      (Real.hasDerivAt_cos x).hasDerivWithinAt
    have hbd : ∀ x ∈ Ico u v, ‖-Real.sin x‖ ≤ r := fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_neg]
      have hx_le : |x| ≤ r := abs_le.mpr
        ⟨(abs_le.mp hu).1.trans hx.1, hx.2.le.trans (abs_le.mp hv).2⟩
      exact (Real.abs_sin_le_abs (x := x)).trans hx_le
    simpa only [Real.norm_eq_abs] using
      norm_image_sub_le_of_norm_deriv_le_segment' hdiff hbd v ⟨huv, le_rfl⟩
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm (Real.cos a), abs_sub_comm a, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hle_seg a b ha hb hab
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hle_seg b a hb ha hba

/-- Lower bound `1 / 2 ≤ cos x` for `|x| ≤ 1`. -/
theorem half_le_cos_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) : 1 / 2 ≤ Real.cos x := by
  have h1 : 1 - Real.cos x ≤ |1 - Real.cos x| := le_abs_self _
  have h2 : |1 - Real.cos x| ≤ x ^ 2 / 2 := abs_one_sub_cos_le x
  have h3 : x ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg x) hx
  linarith

/-- Bilinear difference estimate `|a * b - c * d| ≤ |a - c| * N + M * |b - d|`. -/
theorem abs_mul_sub_mul_le {a b c d M N : ℝ} (hb : |b| ≤ N) (hc : |c| ≤ M) :
    |a * b - c * d| ≤ |a - c| * N + M * |b - d| := by
  calc
    |a * b - c * d| = |(a - c) * b + c * (b - d)| := by ring_nf
    _ ≤ |(a - c) * b| + |c * (b - d)| := abs_add_le _ _
    _ = |a - c| * |b| + |c| * |b - d| := by rw [abs_mul, abs_mul]
    _ ≤ |a - c| * N + M * |b - d| := by gcongr

/-- Euclidean norm bound `‖x‖ ≤ 2 * C` on `EuclideanSpace ℝ (Fin 3)` from `|x i| ≤ C`. -/
theorem norm_fin3_le_of_abs_le {x : EuclideanSpace ℝ (Fin 3)} {C : ℝ} (hC : 0 ≤ C)
    (h0 : |x 0| ≤ C) (h1 : |x 1| ≤ C) (h2 : |x 2| ≤ C) :
    ‖x‖ ≤ 2 * C := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have s0 : x 0 ^ 2 ≤ C ^ 2 := by rw [← sq_abs (x 0)]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
  have s1 : x 1 ^ 2 ≤ C ^ 2 := by rw [← sq_abs (x 1)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have s2 : x 2 ^ 2 ≤ C ^ 2 := by rw [← sq_abs (x 2)]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  nlinarith [sq_nonneg C]

/-- Lipschitz norm bound on `sphericalMap 1 θ φ` in `EuclideanSpace ℝ (Fin 3)`. -/
theorem norm_sphericalMap_sub_le (θ₁ φ₁ θ₂ φ₂ : ℝ) :
    ‖sphericalMap 1 θ₁ φ₁ - sphericalMap 1 θ₂ φ₂‖ ≤ 2 * (|θ₁ - θ₂| + |φ₁ - φ₂|) := by
  refine norm_fin3_le_of_abs_le (add_nonneg (abs_nonneg _) (abs_nonneg _)) ?_ ?_ ?_
  · simp only [PiLp.sub_apply, sphericalMap_zero_apply, one_mul]
    have h := abs_mul_sub_mul_le (a := Real.sin θ₁) (b := Real.cos φ₁)
      (c := Real.sin θ₂) (d := Real.cos φ₂) (Real.abs_cos_le_one φ₁) (Real.abs_sin_le_one θ₂)
    rw [mul_one, one_mul] at h
    exact h.trans (add_le_add (Real.abs_sin_sub_sin_le θ₁ θ₂) (Real.abs_cos_sub_cos_le φ₁ φ₂))
  · simp only [PiLp.sub_apply, sphericalMap_one_apply, one_mul]
    have h := abs_mul_sub_mul_le (a := Real.sin θ₁) (b := Real.sin φ₁)
      (c := Real.sin θ₂) (d := Real.sin φ₂) (Real.abs_sin_le_one φ₁) (Real.abs_sin_le_one θ₂)
    rw [mul_one, one_mul] at h
    exact h.trans (add_le_add (Real.abs_sin_sub_sin_le θ₁ θ₂) (Real.abs_sin_sub_sin_le φ₁ φ₂))
  · simp only [PiLp.sub_apply, sphericalMap_two_apply, one_mul]
    exact (Real.abs_cos_sub_cos_le θ₁ θ₂).trans (le_add_of_nonneg_right (abs_nonneg _))

private lemma abs_unit_factor_mul_sub_le {u₁ u₂ v₁ v₂ δ : ℝ}
    (hu₂ : |u₂| ≤ 1) (hdu : |u₁ - u₂| ≤ δ) :
    |u₁ * v₁ - u₂ * v₂| ≤ δ * |v₁| + |v₁ - v₂| := by
  have h := abs_mul_sub_mul_le (a := u₁) (b := v₁) (c := u₂) (d := v₂) (M := 1) (N := |v₁|)
    le_rfl hu₂
  rw [one_mul] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_right hdu (abs_nonneg v₁)) le_rfl)

/-- Norm difference bound on `sphericalMapDeriv θ θ' φ φ'`. -/
theorem norm_sphericalMapDeriv_sub_le (θ₁ θ₁' φ₁ φ₁' θ₂ θ₂' φ₂ φ₂' : ℝ) :
    ‖sphericalMapDeriv θ₁ θ₁' φ₁ φ₁' - sphericalMapDeriv θ₂ θ₂' φ₂ φ₂'‖ ≤
      2 * ((|θ₁' - θ₂'| + |φ₁' - φ₂'|) + (|θ₁'| + |φ₁'|) * (|θ₁ - θ₂| + |φ₁ - φ₂|)) := by
  have hbnd : 0 ≤ (|θ₁' - θ₂'| + |φ₁' - φ₂'|) + (|θ₁'| + |φ₁'|) * (|θ₁ - θ₂| + |φ₁ - φ₂|) := by
    positivity
  have hcos : |Real.cos θ₁ * Real.cos φ₁ - Real.cos θ₂ * Real.cos φ₂| ≤ |θ₁ - θ₂| + |φ₁ - φ₂| := by
    have h := abs_mul_sub_mul_le (a := Real.cos θ₁) (b := Real.cos φ₁)
      (c := Real.cos θ₂) (d := Real.cos φ₂) (Real.abs_cos_le_one φ₁) (Real.abs_cos_le_one θ₂)
    rw [mul_one, one_mul] at h
    exact h.trans (add_le_add (Real.abs_cos_sub_cos_le θ₁ θ₂) (Real.abs_cos_sub_cos_le φ₁ φ₂))
  have hcs : |Real.cos θ₁ * Real.sin φ₁ - Real.cos θ₂ * Real.sin φ₂| ≤ |θ₁ - θ₂| + |φ₁ - φ₂| := by
    have h := abs_mul_sub_mul_le (a := Real.cos θ₁) (b := Real.sin φ₁)
      (c := Real.cos θ₂) (d := Real.sin φ₂) (Real.abs_sin_le_one φ₁) (Real.abs_cos_le_one θ₂)
    rw [mul_one, one_mul] at h
    exact h.trans (add_le_add (Real.abs_cos_sub_cos_le θ₁ θ₂) (Real.abs_sin_sub_sin_le φ₁ φ₂))
  have hss : |Real.sin θ₁ * Real.sin φ₁ - Real.sin θ₂ * Real.sin φ₂| ≤ |θ₁ - θ₂| + |φ₁ - φ₂| := by
    have h := abs_mul_sub_mul_le (a := Real.sin θ₁) (b := Real.sin φ₁)
      (c := Real.sin θ₂) (d := Real.sin φ₂) (Real.abs_sin_le_one φ₁) (Real.abs_sin_le_one θ₂)
    rw [mul_one, one_mul] at h
    exact h.trans (add_le_add (Real.abs_sin_sub_sin_le θ₁ θ₂) (Real.abs_sin_sub_sin_le φ₁ φ₂))
  have hsc : |Real.sin θ₁ * Real.cos φ₁ - Real.sin θ₂ * Real.cos φ₂| ≤ |θ₁ - θ₂| + |φ₁ - φ₂| := by
    have h := abs_mul_sub_mul_le (a := Real.sin θ₁) (b := Real.cos φ₁)
      (c := Real.sin θ₂) (d := Real.cos φ₂) (Real.abs_cos_le_one φ₁) (Real.abs_sin_le_one θ₂)
    rw [mul_one, one_mul] at h
    exact h.trans (add_le_add (Real.abs_sin_sub_sin_le θ₁ θ₂) (Real.abs_cos_sub_cos_le φ₁ φ₂))
  have hm_cc : |Real.cos θ₂ * Real.cos φ₂| ≤ 1 := (abs_mul _ _).trans_le
    (by nlinarith [abs_nonneg (Real.cos φ₂), Real.abs_cos_le_one θ₂, Real.abs_cos_le_one φ₂])
  have hm_cs : |Real.cos θ₂ * Real.sin φ₂| ≤ 1 := (abs_mul _ _).trans_le
    (by nlinarith [abs_nonneg (Real.sin φ₂), Real.abs_cos_le_one θ₂, Real.abs_sin_le_one φ₂])
  have hm_ss : |Real.sin θ₂ * Real.sin φ₂| ≤ 1 := (abs_mul _ _).trans_le
    (by nlinarith [abs_nonneg (Real.sin φ₂), Real.abs_sin_le_one θ₂, Real.abs_sin_le_one φ₂])
  have hm_sc : |Real.sin θ₂ * Real.cos φ₂| ≤ 1 := (abs_mul _ _).trans_le
    (by nlinarith [abs_nonneg (Real.cos φ₂), Real.abs_sin_le_one θ₂, Real.abs_cos_le_one φ₂])
  refine norm_fin3_le_of_abs_le hbnd ?_ ?_ ?_
  · have hcomp : (sphericalMapDeriv θ₁ θ₁' φ₁ φ₁' - sphericalMapDeriv θ₂ θ₂' φ₂ φ₂') 0 =
        (Real.cos θ₁ * Real.cos φ₁ * θ₁' - Real.cos θ₂ * Real.cos φ₂ * θ₂') -
        (Real.sin θ₁ * Real.sin φ₁ * φ₁' - Real.sin θ₂ * Real.sin φ₂ * φ₂') := by
      change (Real.cos θ₁ * Real.cos φ₁ * θ₁' - Real.sin θ₁ * Real.sin φ₁ * φ₁') -
        (Real.cos θ₂ * Real.cos φ₂ * θ₂' - Real.sin θ₂ * Real.sin φ₂ * φ₂') = _
      ring
    rw [hcomp]
    have ht1 := abs_unit_factor_mul_sub_le (v₁ := θ₁') (v₂ := θ₂') hm_cc hcos
    have ht2 := abs_unit_factor_mul_sub_le (v₁ := φ₁') (v₂ := φ₂') hm_ss hss
    exact (abs_sub _ _).trans (by linarith)
  · have hcomp : (sphericalMapDeriv θ₁ θ₁' φ₁ φ₁' - sphericalMapDeriv θ₂ θ₂' φ₂ φ₂') 1 =
        (Real.cos θ₁ * Real.sin φ₁ * θ₁' - Real.cos θ₂ * Real.sin φ₂ * θ₂') +
        (Real.sin θ₁ * Real.cos φ₁ * φ₁' - Real.sin θ₂ * Real.cos φ₂ * φ₂') := by
      change (Real.cos θ₁ * Real.sin φ₁ * θ₁' + Real.sin θ₁ * Real.cos φ₁ * φ₁') -
        (Real.cos θ₂ * Real.sin φ₂ * θ₂' + Real.sin θ₂ * Real.cos φ₂ * φ₂') = _
      ring
    rw [hcomp]
    have ht1 := abs_unit_factor_mul_sub_le (v₁ := θ₁') (v₂ := θ₂') hm_cs hcs
    have ht2 := abs_unit_factor_mul_sub_le (v₁ := φ₁') (v₂ := φ₂') hm_sc hsc
    exact (abs_add_le _ _).trans (by linarith)
  · have hcomp : (sphericalMapDeriv θ₁ θ₁' φ₁ φ₁' - sphericalMapDeriv θ₂ θ₂' φ₂ φ₂') 2 =
        -(Real.sin θ₁ * θ₁' - Real.sin θ₂ * θ₂') := by
      change -(Real.sin θ₁ * θ₁') - -(Real.sin θ₂ * θ₂') = _
      ring
    rw [hcomp, abs_neg]
    have ht := abs_unit_factor_mul_sub_le (v₁ := θ₁') (v₂ := θ₂')
      (δ := |θ₁ - θ₂| + |φ₁ - φ₂|) (Real.abs_sin_le_one θ₂)
      ((Real.abs_sin_sub_sin_le θ₁ θ₂).trans (le_add_of_nonneg_right (abs_nonneg (φ₁ - φ₂))))
    have hnn : 0 ≤ |φ₁'| * (|θ₁ - θ₂| + |φ₁ - φ₂|) := by positivity
    nlinarith [ht, hnn, abs_nonneg (φ₁' - φ₂')]

/-- Isometry norm preservation for `rotC hHat` under `IsHypOneNonDegenerate hHat`. -/
theorem norm_rotC_mulVec {hHat : EuclideanSpace ℝ (Fin 3)} (hh : IsHypOneNonDegenerate hHat)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ‖WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp x)‖ = ‖x‖ := by
  simpa only [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply] using
    (Matrix.UnitaryGroup.toLinearIsometryEquiv
      (⟨rotC hHat, rotC_mem_orthogonalGroup (rotSigma_ne_zero hh)⟩ :
        Matrix.unitaryGroup (Fin 3) ℝ)).norm_map x

private lemma abs_apply_le_norm_fin4 {v : Fin 4 → ℝ} (i : Fin 4) : |v i| ≤ ‖v‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i

private lemma norm_fin4_le {v : Fin 4 → ℝ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, |v i| ≤ C) :
    ‖v‖ ≤ C :=
  (pi_norm_le_iff_of_nonneg hC).mpr fun i ↦ by simpa only [Real.norm_eq_abs] using h i

private lemma norm_integrableForcingVec_le (f₁ f₂ : ℝ) :
    ‖integrableForcingVec f₁ f₂‖ ≤ max |f₁| |f₂| := by
  refine norm_fin4_le (le_trans (abs_nonneg f₁) (le_max_left _ _)) fun i ↦ ?_
  fin_cases i
  · simp [integrableForcingVec_def]
  · exact le_max_left _ _
  · simp [integrableForcingVec_def]
  · exact le_max_right _ _

end TrigAndFrameBounds

/-! ### 2. Unified `(ξ̃, χ)` Lift and Maximal-Interval Grönwall Bootstrap -/

section GronwallBootstrap

/-- Unified `(ξ̃, χ)` lift around an arbitrary base point `(θBase, φBase)` with `sin θBase > 0`,
mapping spherical state `w = ![φ, φ', θ, θ']` to `q = ![ξ̃, ξ̃', χ, χ']`. -/
noncomputable def stateToChiXi (θBase φBase ωHat μ τ : ℝ) (w : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let s₀ := Real.sin θBase
  ![s₀ * (w 0 - φBase - μ * ωHat * τ) / μ, s₀ * (w 1 / μ - ωHat), (w 2 - θBase) / μ, w 3 / μ]

/-- Inverse of `stateToChiXi`, recovering spherical state `![φ, φ', θ, θ']` from
`q = ![ξ̃, ξ̃', χ, χ']`. -/
noncomputable def chiXiToState (θBase φBase ωHat μ τ : ℝ) (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let s₀ := Real.sin θBase
  ![φBase + μ * ωHat * τ + μ * s₀⁻¹ * q 0, μ * (ωHat + s₀⁻¹ * q 1), θBase + μ * q 2, μ * q 3]

/-- Definitional unfolding of `Dynamics.InertialLLG.stateToChiXi`. -/
lemma stateToChiXi_def (θBase φBase ωHat μ τ : ℝ) (w : Fin 4 → ℝ) :
    stateToChiXi θBase φBase ωHat μ τ w =
      ![Real.sin θBase * (w 0 - φBase - μ * ωHat * τ) / μ,
        Real.sin θBase * (w 1 / μ - ωHat),
        (w 2 - θBase) / μ, w 3 / μ] := rfl

/-- Definitional unfolding of `Dynamics.InertialLLG.chiXiToState`. -/
lemma chiXiToState_def (θBase φBase ωHat μ τ : ℝ) (q : Fin 4 → ℝ) :
    chiXiToState θBase φBase ωHat μ τ q =
      ![φBase + μ * ωHat * τ + μ * (Real.sin θBase)⁻¹ * q 0,
        μ * (ωHat + (Real.sin θBase)⁻¹ * q 1),
        θBase + μ * q 2, μ * q 3] := rfl

/-- Left/right inverse `chiXiToState ∘ stateToChiXi = id`. -/
theorem chiXiToState_stateToChiXi {θBase : ℝ} (hs₀ : Real.sin θBase ≠ 0) (φBase ωHat : ℝ)
    {μ : ℝ} (hμ : μ ≠ 0) (τ : ℝ) (w : Fin 4 → ℝ) :
    chiXiToState θBase φBase ωHat μ τ (stateToChiXi θBase φBase ωHat μ τ w) = w := by
  ext i
  fin_cases i <;>
    simp only [chiXiToState_def, stateToChiXi_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    field_simp [hs₀, hμ] <;> ring

/-- Left/right inverse `stateToChiXi ∘ chiXiToState = id`. -/
theorem stateToChiXi_chiXiToState {θBase : ℝ} (hs₀ : Real.sin θBase ≠ 0) (φBase ωHat : ℝ)
    {μ : ℝ} (hμ : μ ≠ 0) (τ : ℝ) (q : Fin 4 → ℝ) :
    stateToChiXi θBase φBase ωHat μ τ (chiXiToState θBase φBase ωHat μ τ q) = q := by
  ext i
  fin_cases i <;>
    simp only [stateToChiXi_def, chiXiToState_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    field_simp [hs₀, hμ] <;> ring

/-- Coordinatewise error transfer from `q - q'` to `chiXiToState`. -/
theorem abs_chiXiToState_sub_le {θBase : ℝ} (hs₀ : 0 < Real.sin θBase) (φBase ωHat : ℝ)
    {μ : ℝ} (hμ : 0 < μ) (τ : ℝ) (q q' : Fin 4 → ℝ) :
    |chiXiToState θBase φBase ωHat μ τ q 0 - chiXiToState θBase φBase ωHat μ τ q' 0| ≤
        (μ / Real.sin θBase) * ‖q - q'‖ ∧
      |chiXiToState θBase φBase ωHat μ τ q 1 - chiXiToState θBase φBase ωHat μ τ q' 1| ≤
        (μ / Real.sin θBase) * ‖q - q'‖ ∧
      |chiXiToState θBase φBase ωHat μ τ q 2 - chiXiToState θBase φBase ωHat μ τ q' 2| ≤
        μ * ‖q - q'‖ ∧
      |chiXiToState θBase φBase ωHat μ τ q 3 - chiXiToState θBase φBase ωHat μ τ q' 3| ≤
        μ * ‖q - q'‖ := by
  have h0 : |q 0 - q' 0| ≤ ‖q - q'‖ := abs_apply_le_norm_fin4 (v := q - q') 0
  have h1 : |q 1 - q' 1| ≤ ‖q - q'‖ := abs_apply_le_norm_fin4 (v := q - q') 1
  have h2 : |q 2 - q' 2| ≤ ‖q - q'‖ := abs_apply_le_norm_fin4 (v := q - q') 2
  have h3 : |q 3 - q' 3| ≤ ‖q - q'‖ := abs_apply_le_norm_fin4 (v := q - q') 3
  refine ⟨?_, ?_, ?_, ?_⟩
  · change |(φBase + μ * ωHat * τ + μ * (Real.sin θBase)⁻¹ * q 0) -
        (φBase + μ * ωHat * τ + μ * (Real.sin θBase)⁻¹ * q' 0)| ≤ _
    rw [show (φBase + μ * ωHat * τ + μ * (Real.sin θBase)⁻¹ * q 0) -
        (φBase + μ * ωHat * τ + μ * (Real.sin θBase)⁻¹ * q' 0) =
        (μ / Real.sin θBase) * (q 0 - q' 0) by ring, abs_mul, abs_of_pos (div_pos hμ hs₀)]
    gcongr
  · change |μ * (ωHat + (Real.sin θBase)⁻¹ * q 1) - μ * (ωHat + (Real.sin θBase)⁻¹ * q' 1)| ≤ _
    rw [show μ * (ωHat + (Real.sin θBase)⁻¹ * q 1) - μ * (ωHat + (Real.sin θBase)⁻¹ * q' 1) =
        (μ / Real.sin θBase) * (q 1 - q' 1) by ring, abs_mul, abs_of_pos (div_pos hμ hs₀)]
    gcongr
  · change |(θBase + μ * q 2) - (θBase + μ * q' 2)| ≤ _
    rw [show (θBase + μ * q 2) - (θBase + μ * q' 2) = μ * (q 2 - q' 2) by ring, abs_mul,
      abs_of_pos hμ]
    gcongr
  · change |μ * q 3 - μ * q' 3| ≤ _
    rw [show μ * q 3 - μ * q' 3 = μ * (q 3 - q' 3) by ring, abs_mul, abs_of_pos hμ]
    gcongr

/-- Exact first forcing component `f₁(τ, q)` in `q' = A q + integrableForcingVec f₁ f₂`
when lifting `u' = sphericalVecField ωHat EHat μ u` via `stateToChiXi`. -/
noncomputable def exactChiXiForcing₁ (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (θBase φBase μ τ : ℝ) (q : Fin 4 → ℝ) : ℝ :=
  let s₀ := Real.sin θBase
  let φ := φBase + μ * ωHat * τ + μ * s₀⁻¹ * q 0
  let φ' := μ * (ωHat + s₀⁻¹ * q 1)
  let θ := θBase + μ * q 2
  (s₀ / Real.sin θ) *
    (μ * sphericalRHS₁ EHat φ φ' θ - 2 * μ * Real.cos θ * (ωHat + s₀⁻¹ * q 1) * q 3) +
    (1 - s₀ / Real.sin θ) * q 3

/-- Exact second forcing component `f₂(τ, q)` in `q' = A q + integrableForcingVec f₁ f₂`
when lifting `u' = sphericalVecField ωHat EHat μ u` via `stateToChiXi`. -/
noncomputable def exactChiXiForcing₂ (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (θBase φBase μ τ : ℝ) (q : Fin 4 → ℝ) : ℝ :=
  let s₀ := Real.sin θBase
  let φ := φBase + μ * ωHat * τ + μ * s₀⁻¹ * q 0
  let θ := θBase + μ * q 2
  let θ' := μ * q 3
  Real.cos θ * Real.sin θ * μ * (ωHat + s₀⁻¹ * q 1) ^ 2 +
    (Real.sin θ / s₀ - 1) * q 1 +
    μ * sphericalRHS₂ EHat φ θ θ'

/-- Definitional unfolding of `Dynamics.InertialLLG.exactChiXiForcing₁`. -/
lemma exactChiXiForcing₁_def (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (θBase φBase μ τ : ℝ) (q : Fin 4 → ℝ) :
    exactChiXiForcing₁ ωHat EHat θBase φBase μ τ q =
      (Real.sin θBase / Real.sin (θBase + μ * q 2)) *
        (μ * sphericalRHS₁ EHat (φBase + μ * ωHat * τ + μ * (Real.sin θBase)⁻¹ * q 0)
            (μ * (ωHat + (Real.sin θBase)⁻¹ * q 1)) (θBase + μ * q 2) -
          2 * μ * Real.cos (θBase + μ * q 2) * (ωHat + (Real.sin θBase)⁻¹ * q 1) * q 3) +
        (1 - Real.sin θBase / Real.sin (θBase + μ * q 2)) * q 3 := rfl

/-- Definitional unfolding of `Dynamics.InertialLLG.exactChiXiForcing₂`. -/
lemma exactChiXiForcing₂_def (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (θBase φBase μ τ : ℝ) (q : Fin 4 → ℝ) :
    exactChiXiForcing₂ ωHat EHat θBase φBase μ τ q =
      Real.cos (θBase + μ * q 2) * Real.sin (θBase + μ * q 2) * μ *
          (ωHat + (Real.sin θBase)⁻¹ * q 1) ^ 2 +
        (Real.sin (θBase + μ * q 2) / Real.sin θBase - 1) * q 1 +
        μ * sphericalRHS₂ EHat (φBase + μ * ωHat * τ + μ * (Real.sin θBase)⁻¹ * q 0)
          (θBase + μ * q 2) (μ * q 3) := rfl

private lemma continuousOn_exactChiXiForcing (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (θBase φBase μ : ℝ) (hs₀ : Real.sin θBase ≠ 0) {q : ℝ → Fin 4 → ℝ} {s : Set ℝ}
    (hq_cont : ContinuousOn q s)
    (hsin : ∀ τ ∈ s, Real.sin (θBase + μ * q τ 2) ≠ 0) :
    ContinuousOn (fun τ ↦ exactChiXiForcing₁ ωHat EHat θBase φBase μ τ (q τ)) s ∧
      ContinuousOn (fun τ ↦ exactChiXiForcing₂ ωHat EHat θBase φBase μ τ (q τ)) s := by
  have hc (i : Fin 4) : ContinuousOn (fun τ ↦ q τ i) s :=
    (continuous_apply i).comp_continuousOn hq_cont
  have hφ : ContinuousOn (fun τ ↦ φBase + μ * ωHat * τ + μ * (Real.sin θBase)⁻¹ * q τ 0) s :=
    ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).add
      (continuousOn_const.mul (hc 0)))
  have hφ' : ContinuousOn (fun τ ↦ μ * (ωHat + (Real.sin θBase)⁻¹ * q τ 1)) s :=
    continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul (hc 1)))
  have hθ : ContinuousOn (fun τ ↦ θBase + μ * q τ 2) s :=
    continuousOn_const.add (continuousOn_const.mul (hc 2))
  have hθ' : ContinuousOn (fun τ ↦ μ * q τ 3) s := continuousOn_const.mul (hc 3)
  have hsinθ : ContinuousOn (fun τ ↦ Real.sin (θBase + μ * q τ 2)) s :=
    Real.continuous_sin.comp_continuousOn hθ
  have hcosθ : ContinuousOn (fun τ ↦ Real.cos (θBase + μ * q τ 2)) s :=
    Real.continuous_cos.comp_continuousOn hθ
  have hsinφ : ContinuousOn
      (fun τ ↦ Real.sin (φBase + μ * ωHat * τ + μ * (Real.sin θBase)⁻¹ * q τ 0)) s :=
    Real.continuous_sin.comp_continuousOn hφ
  have hcosφ : ContinuousOn
      (fun τ ↦ Real.cos (φBase + μ * ωHat * τ + μ * (Real.sin θBase)⁻¹ * q τ 0)) s :=
    Real.continuous_cos.comp_continuousOn hφ
  have hrhs1 : ContinuousOn (fun τ ↦ sphericalRHS₁ EHat
      (φBase + μ * ωHat * τ + μ * (Real.sin θBase)⁻¹ * q τ 0)
      (μ * (ωHat + (Real.sin θBase)⁻¹ * q τ 1)) (θBase + μ * q τ 2)) s := by
    simp only [sphericalRHS₁_def]
    exact (((((((continuousOn_const.mul hcosφ).mul hsinφ).sub
      (continuousOn_const.mul (hcosφ.pow 2))).add continuousOn_const).sub hφ').mul hsinθ).add
      (((continuousOn_const.mul hsinφ).sub (continuousOn_const.mul hcosφ)).mul hcosθ))
  have hrhs2 : ContinuousOn (fun τ ↦ sphericalRHS₂ EHat
      (φBase + μ * ωHat * τ + μ * (Real.sin θBase)⁻¹ * q τ 0)
      (θBase + μ * q τ 2) (μ * q τ 3)) s := by
    simp only [sphericalRHS₂_def]
    exact (((((((continuousOn_const.mul (hcosφ.pow 2)).sub
      ((continuousOn_const.mul hcosφ).mul hsinφ)).add continuousOn_const).sub
      continuousOn_const).mul hsinθ).mul hcosθ).add
      (((continuousOn_const.mul hsinφ).add (continuousOn_const.mul hcosφ)).mul
        ((continuousOn_const.mul (hsinθ.pow 2)).sub continuousOn_const))).sub hθ'
  refine ⟨?_, ?_⟩
  · change ContinuousOn (fun τ ↦ (Real.sin θBase / Real.sin (θBase + μ * q τ 2)) *
        (μ * sphericalRHS₁ EHat _ _ _ -
          2 * μ * Real.cos (θBase + μ * q τ 2) * (ωHat + (Real.sin θBase)⁻¹ * q τ 1) * q τ 3) +
        (1 - Real.sin θBase / Real.sin (θBase + μ * q τ 2)) * q τ 3) s
    have hinv : ContinuousOn (fun τ ↦ Real.sin θBase / Real.sin (θBase + μ * q τ 2)) s :=
      continuousOn_const.div hsinθ hsin
    exact (hinv.mul ((continuousOn_const.mul hrhs1).sub
      (((continuousOn_const.mul hcosθ).mul
        (continuousOn_const.add (continuousOn_const.mul (hc 1)))).mul (hc 3)))).add
      ((continuousOn_const.sub hinv).mul (hc 3))
  · change ContinuousOn (fun τ ↦ Real.cos (θBase + μ * q τ 2) * Real.sin (θBase + μ * q τ 2) *
        μ * (ωHat + (Real.sin θBase)⁻¹ * q τ 1) ^ 2 +
        (Real.sin (θBase + μ * q τ 2) / Real.sin θBase - 1) * q τ 1 +
        μ * sphericalRHS₂ EHat _ _ _) s
    exact ((((hcosθ.mul hsinθ).mul continuousOn_const).mul
      ((continuousOn_const.add (continuousOn_const.mul (hc 1))).pow 2)).add
      (((hsinθ.div continuousOn_const (fun _ _ ↦ hs₀)).sub continuousOn_const).mul (hc 1))).add
      (continuousOn_const.mul hrhs2)

private lemma integrableMatrixA_mulVec_add (v : Fin 4 → ℝ) (f₁ f₂ : ℝ) :
    integrableMatrixA *ᵥ v + integrableForcingVec f₁ f₂ = ![v 1, -v 3 + f₁, v 3, v 1 + f₂] := by
  ext i
  fin_cases i <;>
    simp [integrableMatrixA_def, integrableForcingVec_def, dotProduct, Fin.sum_univ_four]

private lemma hasDerivAt_stateToChiXi_of_sphericalVecField (ωHat : ℝ)
    (EHat : Matrix (Fin 3) (Fin 3) ℝ) (θBase φBase μ : ℝ) (hs₀ : Real.sin θBase ≠ 0)
    (hμ : μ ≠ 0) {u : ℝ → Fin 4 → ℝ} {τ : ℝ}
    (hu : u τ ∈ polesFreeStrip)
    (hud : HasDerivAt u (sphericalVecField ωHat EHat μ (u τ)) τ) :
    let q : ℝ → Fin 4 → ℝ := fun r ↦ stateToChiXi θBase φBase ωHat μ r (u r)
    HasDerivAt q
      (integrableMatrixA *ᵥ q τ +
        integrableForcingVec (exactChiXiForcing₁ ωHat EHat θBase φBase μ τ (q τ))
          (exactChiXiForcing₂ ωHat EHat θBase φBase μ τ (q τ))) τ := by
  intro q
  have hu_sin : Real.sin (u τ 2) ≠ 0 := (sin_pos_of_mem_polesFreeStrip hu).ne'
  have hd := hasDerivAt_pi.mp hud
  have hu0 : HasDerivAt (fun r ↦ u r 0) (u τ 1) τ := by
    simpa [sphericalVecField_def] using hd 0
  have hu2 : HasDerivAt (fun r ↦ u r 2) (u τ 3) τ := by
    simpa [sphericalVecField_def] using hd 2
  have hu1 : HasDerivAt (fun r ↦ u r 1) (sphericalVecField ωHat EHat μ (u τ) 1) τ := hd 1
  have hu3 : HasDerivAt (fun r ↦ u r 3) (sphericalVecField ωHat EHat μ (u τ) 3) τ := hd 3
  have hchi0 : u τ = chiXiToState θBase φBase ωHat μ τ (q τ) :=
    (chiXiToState_stateToChiXi hs₀ φBase ωHat hμ τ (u τ)).symm
  have hφ : u τ 0 = φBase + μ * ωHat * τ + μ * (Real.sin θBase)⁻¹ * q τ 0 := by
    conv_lhs => rw [hchi0]
    rfl
  have hφ' : u τ 1 = μ * (ωHat + (Real.sin θBase)⁻¹ * q τ 1) := by
    conv_lhs => rw [hchi0]
    rfl
  have hθ : u τ 2 = θBase + μ * q τ 2 := by
    conv_lhs => rw [hchi0]
    rfl
  have hθ' : u τ 3 = μ * q τ 3 := by
    conv_lhs => rw [hchi0]
    rfl
  rw [integrableMatrixA_mulVec_add, hasDerivAt_pi]
  intro i
  fin_cases i
  · have hq0d : HasDerivAt (fun r ↦ q r 0)
        (Real.sin θBase * (u τ 1 - μ * ωHat) / μ) τ := by
      have hsub := ((hu0.sub_const φBase).sub ((hasDerivAt_id τ).const_mul (μ * ωHat)))
      exact ((hsub.const_mul (Real.sin θBase)).div_const μ).congr_deriv (by ring)
    refine hq0d.congr_deriv ?_
    change Real.sin θBase * (u τ 1 - μ * ωHat) / μ = q τ 1
    rw [hφ']
    field_simp [hs₀, hμ]
    ring
  · have hq1d : HasDerivAt (fun r ↦ q r 1)
        (Real.sin θBase * (sphericalVecField ωHat EHat μ (u τ) 1 / μ)) τ :=
      (((hu1.div_const μ).sub_const ωHat).const_mul (Real.sin θBase)).congr_deriv (by simp)
    refine hq1d.congr_deriv ?_
    change Real.sin θBase * (sphericalVecField ωHat EHat μ (u τ) 1 / μ) =
      -(q τ 3) + exactChiXiForcing₁ ωHat EHat θBase φBase μ τ (q τ)
    rw [sphericalVecField_def, exactChiXiForcing₁_def, ← hφ, ← hφ', ← hθ]
    have hθ_sin : Real.sin (u τ 2) ≠ 0 := hu_sin
    have hq3_val : q τ 3 = u τ 3 / μ := rfl
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hq3_val, hφ']
    field_simp [hs₀, hμ, hθ_sin]
    ring
  · have hq2d : HasDerivAt (fun r ↦ q r 2) (u τ 3 / μ) τ :=
      (hu2.sub_const θBase).div_const μ
    refine hq2d.congr_deriv ?_
    change u τ 3 / μ = q τ 3
    rw [hθ']
    field_simp [hμ]
  · have hq3d : HasDerivAt (fun r ↦ q r 3) (sphericalVecField ωHat EHat μ (u τ) 3 / μ) τ :=
      hu3.div_const μ
    refine hq3d.congr_deriv ?_
    change sphericalVecField ωHat EHat μ (u τ) 3 / μ =
      q τ 1 + exactChiXiForcing₂ ωHat EHat θBase φBase μ τ (q τ)
    rw [sphericalVecField_def, exactChiXiForcing₂_def, ← hφ, ← hθ, ← hθ']
    change (Real.cos (u τ 2) * Real.sin (u τ 2) * u τ 1 ^ 2 + Real.sin (u τ 2) * u τ 1 -
        μ * ωHat * Real.sin (u τ 2) + μ ^ 2 * sphericalRHS₂ EHat (u τ 0) (u τ 2) (u τ 3)) / μ =
      q τ 1 + (Real.cos (u τ 2) * Real.sin (u τ 2) * μ * (ωHat + (Real.sin θBase)⁻¹ * q τ 1) ^ 2 +
        (Real.sin (u τ 2) / Real.sin θBase - 1) * q τ 1 +
        μ * sphericalRHS₂ EHat (u τ 0) (u τ 2) (u τ 3))
    rw [hφ']
    field_simp [hs₀, hμ]
    ring

private lemma gronwall_zero_le_linear {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) (t : ℝ) :
    gronwallBound 0 K ε t ≤ ε * t * Real.exp (K * t) := by
  by_cases hK0 : K = 0
  · subst hK0
    rw [gronwallBound_K0]
    dsimp only
    rw [zero_mul, Real.exp_zero, mul_one, zero_add]
  · have hK_pos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
    rw [gronwallBound_of_K_ne_0 hK0]
    dsimp only
    rw [zero_mul, zero_add]
    have hexp_neg : 1 - K * t ≤ Real.exp (-(K * t)) := by
      linarith [Real.add_one_le_exp (-(K * t))]
    have hexp_mul := mul_le_mul_of_nonneg_right hexp_neg (Real.exp_pos (K * t)).le
    have hcancel : Real.exp (-(K * t)) * Real.exp (K * t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [hcancel] at hexp_mul
    have hdiff : Real.exp (K * t) - 1 ≤ K * t * Real.exp (K * t) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hdiff (div_nonneg hε hK)
    have hrhs : ε / K * (K * t * Real.exp (K * t)) = ε * t * Real.exp (K * t) := by
      field_simp [hK_pos.ne']
    exact hmul.trans_eq hrhs

private lemma gronwall_integral_forcing_linear {L δ T : ℝ} (hL : 0 ≤ L) (hδ : 0 ≤ δ)
    (hT : 0 ≤ T) {d : ℝ → Fin 4 → ℝ} {Δf₁ Δf₂ : ℝ → ℝ}
    (hd_cont : ContinuousOn d (Icc 0 T)) (hd0 : d 0 = 0)
    (hΔ₁_cont : ContinuousOn Δf₁ (Icc 0 T)) (hΔ₂_cont : ContinuousOn Δf₂ (Icc 0 T))
    (hd_deriv : ∀ τ ∈ Ico 0 T,
      HasDerivWithinAt d (integrableMatrixA *ᵥ d τ + integrableForcingVec (Δf₁ τ) (Δf₂ τ))
        (Ici τ) τ)
    (hbound : ∀ τ ∈ Icc 0 T, max |Δf₁ τ| |Δf₂ τ| ≤ L * ‖d τ‖ + δ) :
    ∀ τ ∈ Icc 0 T, ‖d τ‖ ≤ 4 * δ * τ * Real.exp (4 * L * τ) := by
  have hvoc := eqOn_variationOfConstants_Icc hΔ₁_cont hΔ₂_cont hd_cont hd_deriv
  let g : ℝ → ℝ := fun τ ↦ 4 * L * ‖d τ‖ + 4 * δ
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    (continuousOn_const.mul hd_cont.norm).add continuousOn_const
  let w : ℝ → ℝ := fun τ ↦ 4 * L * (∫ s in (0 : ℝ)..τ, ‖d s‖) + 4 * δ * τ
  have hd_norm_int : ContinuousOn (fun τ ↦ ∫ s in (0 : ℝ)..τ, ‖d s‖) (Icc 0 T) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval'
      (hd_cont.norm.intervalIntegrable_of_Icc (μ := volume) hT) left_mem_uIcc
    rwa [uIcc_of_le hT] at hprim
  have hw_cont : ContinuousOn w (Icc 0 T) :=
    (continuousOn_const.mul hd_norm_int).add (continuousOn_const.mul continuousOn_id)
  have hd_le_w : ∀ τ ∈ Icc 0 T, ‖d τ‖ ≤ w τ := fun τ hτ ↦ by
    have hsub_τ : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc le_rfl hτ.2
    have hd_sub : ContinuousOn d (Icc 0 τ) := hd_cont.mono hsub_τ
    have hf_cont : ContinuousOn (fun s ↦ expIntegrableMatrix (τ - s) *ᵥ
        integrableForcingVec (Δf₁ s) (Δf₂ s)) (Icc 0 τ) := by
      refine continuousOn_pi.2 fun i ↦ ?_
      have hc (j : Fin 4) : ContinuousOn
          (fun s ↦ expIntegrableMatrix (τ - s) i j * integrableForcingVec (Δf₁ s) (Δf₂ s) j)
          (Icc 0 τ) := by
        have hm : Continuous (fun s : ℝ ↦ expIntegrableMatrix (τ - s) i j) := by
          fin_cases i <;> fin_cases j <;>
            simp only [expIntegrableMatrix_def, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
              Matrix.tail_cons, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
            fun_prop
        have hv : ContinuousOn (fun s ↦ integrableForcingVec (Δf₁ s) (Δf₂ s) j) (Icc 0 τ) := by
          fin_cases j
          · exact continuousOn_const
          · exact hΔ₁_cont.mono hsub_τ
          · exact continuousOn_const
          · exact hΔ₂_cont.mono hsub_τ
        exact hm.continuousOn.fun_mul hv
      simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using
        (((hc 0).fun_add (hc 1)).fun_add (hc 2)).fun_add (hc 3)
    have hvoc_τ := hvoc τ hτ
    rw [hd0, Matrix.mulVec_zero, zero_add] at hvoc_τ
    have hnorm_int : ‖d τ‖ ≤ ∫ s in (0 : ℝ)..τ,
        ‖expIntegrableMatrix (τ - s) *ᵥ integrableForcingVec (Δf₁ s) (Δf₂ s)‖ := by
      rw [hvoc_τ]
      exact intervalIntegral.norm_integral_le_integral_norm hτ.1
    have hmono1 : (∫ s in (0 : ℝ)..τ,
          ‖expIntegrableMatrix (τ - s) *ᵥ integrableForcingVec (Δf₁ s) (Δf₂ s)‖) ≤
        ∫ s in (0 : ℝ)..τ, g s := by
      refine intervalIntegral.integral_mono_on hτ.1
        (hf_cont.norm.intervalIntegrable_of_Icc hτ.1)
        ((hg_cont.mono hsub_τ).intervalIntegrable_of_Icc hτ.1) fun s hs ↦ ?_
      calc
        ‖expIntegrableMatrix (τ - s) *ᵥ integrableForcingVec (Δf₁ s) (Δf₂ s)‖
          ≤ 4 * ‖integrableForcingVec (Δf₁ s) (Δf₂ s)‖ := expIntegrableMatrix_mulVec_norm_le _ _
        _ ≤ 4 * max |Δf₁ s| |Δf₂ s| := by gcongr; exact norm_integrableForcingVec_le _ _
        _ ≤ 4 * (L * ‖d s‖ + δ) := by gcongr; exact hbound s (hsub_τ hs)
        _ = g s := by dsimp only [g]; ring
    have hg_eq : (∫ s in (0 : ℝ)..τ, g s) = w τ := by
      have hint_d : IntervalIntegrable (fun s ↦ 4 * L * ‖d s‖) volume 0 τ :=
        (continuousOn_const.mul hd_sub.norm).intervalIntegrable_of_Icc hτ.1
      have hint_c : IntervalIntegrable (fun _ : ℝ ↦ 4 * δ) volume 0 τ :=
        intervalIntegrable_const
      dsimp only [g, w]
      rw [intervalIntegral.integral_add hint_d hint_c, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm τ (4 * δ)]
    exact (hnorm_int.trans hmono1).trans_eq hg_eq
  have hw0 : w 0 = 0 := by simp [w]
  have hw_deriv : ∀ τ ∈ Ico 0 T, HasDerivWithinAt w (4 * L * ‖d τ‖ + 4 * δ) (Ici τ) τ := by
    intro τ hτ
    have hint_τ : IntervalIntegrable (fun s ↦ ‖d s‖) volume 0 τ :=
      (hd_cont.norm.mono (Icc_subset_Icc le_rfl hτ.2.le)).intervalIntegrable_of_Icc hτ.1
    have hsub : Ioo τ T ⊆ Icc 0 T := fun r hr ↦ ⟨hτ.1.trans hr.1.le, hr.2.le⟩
    have hmem : Icc 0 T ∈ 𝓝[>] τ := mem_of_superset (Ioo_mem_nhdsGT hτ.2) hsub
    have hmeas : StronglyMeasurableAtFilter (fun s ↦ ‖d s‖) (𝓝[>] τ) volume :=
      ⟨Ioo τ T, Ioo_mem_nhdsGT hτ.2,
        (hd_cont.norm.mono hsub).aestronglyMeasurable measurableSet_Ioo⟩
    have hc : ContinuousWithinAt (fun s ↦ ‖d s‖) (Ioi τ) τ :=
      (hd_cont.norm τ (Ico_subset_Icc_self hτ)).mono_left (nhdsWithin_le_of_mem hmem)
    have hI : HasDerivWithinAt (fun r ↦ ∫ s in (0 : ℝ)..r, ‖d s‖) ‖d τ‖ (Ici τ) τ :=
      intervalIntegral.integral_hasDerivWithinAt_right hint_τ hmeas hc
    have hW := (hI.const_mul (4 * L)).add ((hasDerivAt_id τ).const_mul (4 * δ)).hasDerivWithinAt
    refine hW.congr_deriv ?_
    ring
  have hw_nonneg : ∀ τ ∈ Icc 0 T, 0 ≤ w τ := fun τ hτ ↦ (norm_nonneg (d τ)).trans (hd_le_w τ hτ)
  have hw_gron : ∀ τ ∈ Icc 0 T, ‖w τ‖ ≤ gronwallBound 0 (4 * L) (4 * δ) (τ - 0) := by
    refine norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) (K := 4 * L) (ε := 4 * δ)
      hw_cont hw_deriv (by simp [hw0]) fun τ hτ ↦ ?_
    have h_nn : 0 ≤ 4 * L * ‖d τ‖ + 4 * δ := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg h_nn, Real.norm_eq_abs,
      abs_of_nonneg (hw_nonneg τ (Ico_subset_Icc_self hτ))]
    have hdw := hd_le_w τ (Ico_subset_Icc_self hτ)
    nlinarith
  intro τ hτ
  calc
    ‖d τ‖ ≤ w τ := hd_le_w τ hτ
    _ ≤ ‖w τ‖ := le_abs_self _
    _ ≤ gronwallBound 0 (4 * L) (4 * δ) (τ - 0) := hw_gron τ hτ
    _ ≤ 4 * δ * τ * Real.exp (4 * L * τ) := by
      rw [sub_zero]
      exact gronwall_zero_le_linear (by positivity) (by positivity) τ

/-- **Maximal-interval Grönwall bootstrap for `sphericalVecField`**: given an approximate
solution `q_ap` on `[0, τMax]` solving `q_ap' = A q_ap + integrableForcingVec f_ap1 f_ap2` within
norm bound `B`, pole-avoidance strip `Icc δpole (π - δpole)` on the `1 / 2`-tube around `q_ap`,
local Lipschitz forcing bound `Lq`, residual bound `δres`, and smallness threshold
`4 * δres * τMax * exp (4 * Lq * τMax) < 1 / 2`, there exists an exact solution `u` of
`u' = sphericalVecField ωHat EHat μ u` remaining in `polesFreeStrip` throughout `[0, τMax]` with
`‖stateToChiXi ... (u τ) - q_ap τ‖ ≤ 4 * δres * τ * exp (4 * Lq * τ)`. -/
theorem exists_sphericalVecField_gronwall_bound
    {ωHat : ℝ} {EHat : Matrix (Fin 3) (Fin 3) ℝ} {θBase φBase μ τMax Lq δres B δpole : ℝ}
    (hθBase : θBase ∈ Ioo 0 Real.pi) (hμ : 0 < μ) (hτMax : 0 ≤ τMax)
    (hLq : 0 ≤ Lq) (hδres : 0 ≤ δres) (hδpole : 0 < δpole)
    {q_ap : ℝ → Fin 4 → ℝ} {f_ap1 f_ap2 : ℝ → ℝ}
    (hq_ap0 : q_ap 0 = ![0, -(ωHat * Real.sin θBase), 0, 0])
    (hq_ap_cont : ContinuousOn q_ap (Icc 0 τMax))
    (hf1_cont : ContinuousOn f_ap1 (Icc 0 τMax)) (hf2_cont : ContinuousOn f_ap2 (Icc 0 τMax))
    (hq_ap_deriv : ∀ τ ∈ Ico 0 τMax,
      HasDerivWithinAt q_ap
        (integrableMatrixA *ᵥ q_ap τ + integrableForcingVec (f_ap1 τ) (f_ap2 τ)) (Ici τ) τ)
    (hq_ap_bnd : ∀ τ ∈ Icc 0 τMax, ‖q_ap τ‖ ≤ B)
    (hstrip : ∀ τ ∈ Icc 0 τMax, ∀ q : Fin 4 → ℝ, ‖q - q_ap τ‖ ≤ 1 / 2 →
      (chiXiToState θBase φBase ωHat μ τ q) 2 ∈ Icc δpole (Real.pi - δpole))
    (hLip : ∀ τ ∈ Icc 0 τMax, ∀ q : Fin 4 → ℝ, ‖q - q_ap τ‖ ≤ 1 / 2 →
      max |exactChiXiForcing₁ ωHat EHat θBase φBase μ τ q -
            exactChiXiForcing₁ ωHat EHat θBase φBase μ τ (q_ap τ)|
          |exactChiXiForcing₂ ωHat EHat θBase φBase μ τ q -
            exactChiXiForcing₂ ωHat EHat θBase φBase μ τ (q_ap τ)| ≤ Lq * ‖q - q_ap τ‖)
    (hres : ∀ τ ∈ Icc 0 τMax,
      max |exactChiXiForcing₁ ωHat EHat θBase φBase μ τ (q_ap τ) - f_ap1 τ|
          |exactChiXiForcing₂ ωHat EHat θBase φBase μ τ (q_ap τ) - f_ap2 τ| ≤ δres)
    (hsmall : 4 * δres * τMax * Real.exp (4 * Lq * τMax) < 1 / 2) :
    ∃ u : ℝ → Fin 4 → ℝ,
      u 0 = ![φBase, 0, θBase, 0] ∧
      ∀ τ ∈ Icc 0 τMax,
        u τ ∈ polesFreeStrip ∧
        HasDerivAt u (sphericalVecField ωHat EHat μ (u τ)) τ ∧
        ‖stateToChiXi θBase φBase ωHat μ τ (u τ) - q_ap τ‖ ≤
          4 * δres * τ * Real.exp (4 * Lq * τ) := by
  have hs₀_pos : 0 < Real.sin θBase := Real.sin_pos_of_pos_of_lt_pi hθBase.1 hθBase.2
  have hs₀ : Real.sin θBase ≠ 0 := hs₀_pos.ne'
  let u₀ : Fin 4 → ℝ := ![φBase, 0, θBase, 0]
  have hu₀_mem : u₀ ∈ polesFreeStrip := by
    rw [mem_polesFreeStrip_iff]
    exact hθBase
  obtain ⟨J, u, hJ_open, hJ_ord, h0J, hu0_eq, hu_sol, -, -, hescape⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_polesFreeStrip
      ((contDiffOn_sphericalVecField ωHat EHat μ).of_le le_top) hu₀_mem
  let q_ex : ℝ → Fin 4 → ℝ := fun τ ↦ stateToChiXi θBase φBase ωHat μ τ (u τ)
  let d : ℝ → Fin 4 → ℝ := fun τ ↦ q_ex τ - q_ap τ
  have hB : 0 ≤ B := (norm_nonneg (q_ap 0)).trans (hq_ap_bnd 0 ⟨le_rfl, hτMax⟩)
  let bnd0 : ℝ := |φBase| + μ * |ωHat| * τMax + μ * (Real.sin θBase)⁻¹ * (B + 1 / 2)
  let bnd1 : ℝ := μ * (|ωHat| + (Real.sin θBase)⁻¹ * (B + 1 / 2))
  let bnd3 : ℝ := μ * (B + 1 / 2)
  let lo : Fin 4 → ℝ := ![-bnd0, -bnd1, δpole, -bnd3]
  let hi : Fin 4 → ℝ := ![bnd0, bnd1, Real.pi - δpole, bnd3]
  let K : Set (Fin 4 → ℝ) := Set.pi univ fun i ↦ Icc (lo i) (hi i)
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK_sub : K ⊆ polesFreeStrip := fun w hw ↦ by
    rw [mem_polesFreeStrip_iff]
    have h2 : w 2 ∈ Icc δpole (Real.pi - δpole) := hw 2 (mem_univ 2)
    exact ⟨lt_of_lt_of_le hδpole h2.1, lt_of_le_of_lt h2.2 (by linarith)⟩
  have hmem_K : ∀ τ ∈ Icc 0 τMax, ‖d τ‖ ≤ 1 / 2 → τ ∈ J → u τ ∈ K := by
    intro τ hτ hd_le hτJ i _
    have hq_norm : ‖q_ex τ‖ ≤ B + 1 / 2 := by
      have htri : ‖q_ex τ‖ ≤ ‖d τ‖ + ‖q_ap τ‖ := by
        simpa [d] using norm_add_le (q_ex τ - q_ap τ) (q_ap τ)
      linarith [hq_ap_bnd τ hτ]
    have hinv_u : chiXiToState θBase φBase ωHat μ τ (q_ex τ) = u τ :=
      chiXiToState_stateToChiXi hs₀ φBase ωHat hμ.ne' τ (u τ)
    have hq2 := hstrip τ hτ (q_ex τ) hd_le
    rw [hinv_u] at hq2
    have hq0_a : |q_ex τ 0| ≤ B + 1 / 2 := (abs_apply_le_norm_fin4 0).trans hq_norm
    have hq1_a : |q_ex τ 1| ≤ B + 1 / 2 := (abs_apply_le_norm_fin4 1).trans hq_norm
    have hq3_a : |q_ex τ 3| ≤ B + 1 / 2 := (abs_apply_le_norm_fin4 3).trans hq_norm
    fin_cases i
    · refine abs_le.mp ?_
      change |u τ 0| ≤ bnd0
      rw [← hinv_u]
      change |φBase + μ * ωHat * τ + μ * (Real.sin θBase)⁻¹ * q_ex τ 0| ≤ _
      have ha1 : |φBase + μ * ωHat * τ| ≤ |φBase| + |μ * ωHat * τ| := abs_add_le _ _
      have ha2 : |φBase + μ * ωHat * τ + μ * (Real.sin θBase)⁻¹ * q_ex τ 0| ≤
          |φBase + μ * ωHat * τ| + |μ * (Real.sin θBase)⁻¹ * q_ex τ 0| := abs_add_le _ _
      have hm1 : |μ * ωHat * τ| ≤ μ * |ωHat| * τMax := by
        rw [abs_mul, abs_mul, abs_of_pos hμ, abs_of_nonneg hτ.1]
        gcongr; exact hτ.2
      have hm2 : |μ * (Real.sin θBase)⁻¹ * q_ex τ 0| ≤ μ * (Real.sin θBase)⁻¹ * (B + 1 / 2) := by
        rw [abs_mul, abs_mul, abs_of_pos hμ, abs_of_pos (inv_pos.mpr hs₀_pos)]
        gcongr
      dsimp only [bnd0]; linarith
    · refine abs_le.mp ?_
      change |u τ 1| ≤ bnd1
      rw [← hinv_u]
      change |μ * (ωHat + (Real.sin θBase)⁻¹ * q_ex τ 1)| ≤ _
      rw [abs_mul, abs_of_pos hμ]
      have ha : |ωHat + (Real.sin θBase)⁻¹ * q_ex τ 1| ≤
          |ωHat| + (Real.sin θBase)⁻¹ * (B + 1 / 2) := by
        calc
          |ωHat + (Real.sin θBase)⁻¹ * q_ex τ 1| ≤
              |ωHat| + |(Real.sin θBase)⁻¹ * q_ex τ 1| := abs_add_le _ _
          _ = |ωHat| + (Real.sin θBase)⁻¹ * |q_ex τ 1| := by
              rw [abs_mul, abs_of_pos (inv_pos.mpr hs₀_pos)]
          _ ≤ |ωHat| + (Real.sin θBase)⁻¹ * (B + 1 / 2) := by gcongr
      dsimp only [bnd1]; exact mul_le_mul_of_nonneg_left ha hμ.le
    · exact hq2
    · refine abs_le.mp ?_
      change |u τ 3| ≤ bnd3
      rw [← hinv_u]
      change |μ * q_ex τ 3| ≤ μ * (B + 1 / 2)
      rw [abs_mul, abs_of_pos hμ]
      exact mul_le_mul_of_nonneg_left hq3_a hμ.le
  have hgron_sub : ∀ T_sub ∈ Icc 0 τMax, Icc 0 T_sub ⊆ J → (∀ s ∈ Icc 0 T_sub, ‖d s‖ ≤ 1 / 2) →
      ∀ s ∈ Icc 0 T_sub, ‖d s‖ ≤ 4 * δres * s * Real.exp (4 * Lq * s) := by
    intro T_sub hT_sub hsubJ hd_tube
    have hq_ex_cont : ContinuousOn q_ex (Icc 0 T_sub) := by
      have hu_cont : ContinuousOn u (Icc 0 T_sub) := fun s hs ↦
        (hu_sol s (hsubJ hs)).2.continuousAt.continuousWithinAt
      have huc (i : Fin 4) : ContinuousOn (fun s ↦ u s i) (Icc 0 T_sub) :=
        (continuous_apply i).comp_continuousOn hu_cont
      rw [continuousOn_pi]
      intro i; fin_cases i
      · exact ((continuousOn_const.mul (((huc 0).sub continuousOn_const).sub
          (continuousOn_const.mul continuousOn_id))).div continuousOn_const (fun _ _ ↦ hμ.ne'))
      · exact continuousOn_const.mul
          (((huc 1).div continuousOn_const (fun _ _ ↦ hμ.ne')).sub continuousOn_const)
      · exact ((huc 2).sub continuousOn_const).div continuousOn_const (fun _ _ ↦ hμ.ne')
      · exact (huc 3).div continuousOn_const (fun _ _ ↦ hμ.ne')
    have hd_cont : ContinuousOn d (Icc 0 T_sub) :=
      hq_ex_cont.sub (hq_ap_cont.mono (Icc_subset_Icc le_rfl hT_sub.2))
    have hsin_ex : ∀ s ∈ Icc 0 T_sub, Real.sin (θBase + μ * q_ex s 2) ≠ 0 := fun s hs ↦ by
      have hs_τ : s ∈ Icc 0 τMax := ⟨hs.1, hs.2.trans hT_sub.2⟩
      have hq2 := hstrip s hs_τ (q_ex s) (hd_tube s hs)
      change Real.sin ((chiXiToState θBase φBase ωHat μ s (q_ex s)) 2) ≠ 0
      exact (Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hδpole hq2.1) (by linarith [hq2.2])).ne'
    obtain ⟨hfex1_cont, hfex2_cont⟩ := continuousOn_exactChiXiForcing ωHat EHat
      θBase φBase μ hs₀ hq_ex_cont hsin_ex
    let Δf₁ : ℝ → ℝ := fun s ↦
      exactChiXiForcing₁ ωHat EHat θBase φBase μ s (q_ex s) - f_ap1 s
    let Δf₂ : ℝ → ℝ := fun s ↦
      exactChiXiForcing₂ ωHat EHat θBase φBase μ s (q_ex s) - f_ap2 s
    have hd_deriv : ∀ s ∈ Ico 0 T_sub,
        HasDerivWithinAt d (integrableMatrixA *ᵥ d s + integrableForcingVec (Δf₁ s) (Δf₂ s))
          (Ici s) s := fun s hs ↦ by
      have hsJ := hsubJ (Ico_subset_Icc_self hs)
      have hs_ap := hq_ap_deriv s ⟨hs.1, hs.2.trans_le hT_sub.2⟩
      have hs_ex := (hasDerivAt_stateToChiXi_of_sphericalVecField ωHat EHat θBase φBase μ
        hs₀ hμ.ne' (hu_sol s hsJ).1 (hu_sol s hsJ).2).hasDerivWithinAt (s := Ici s)
      refine (hs_ex.sub hs_ap).congr_deriv ?_
      ext i; fin_cases i <;>
        simp [d, integrableMatrixA_def, integrableForcingVec_def, dotProduct,
          Fin.sum_univ_four, Δf₁, Δf₂] <;> ring
    have hd0 : d 0 = 0 := by
      have hqex0 : q_ex 0 = ![0, -(ωHat * Real.sin θBase), 0, 0] := by
        dsimp only [q_ex]
        rw [hu0_eq]
        ext i; fin_cases i <;>
          simp [u₀, stateToChiXi_def]; ring
      simp [d, hqex0, hq_ap0]
    refine gronwall_integral_forcing_linear hLq hδres hT_sub.1 hd_cont hd0
      (hfex1_cont.sub (hf1_cont.mono (Icc_subset_Icc le_rfl hT_sub.2)))
      (hfex2_cont.sub (hf2_cont.mono (Icc_subset_Icc le_rfl hT_sub.2)))
      hd_deriv fun s hs ↦ ?_
    have hs_τ : s ∈ Icc 0 τMax := ⟨hs.1, hs.2.trans hT_sub.2⟩
    have hL := hLip s hs_τ (q_ex s) (hd_tube s hs)
    have hR := hres s hs_τ
    have h1 : |Δf₁ s| ≤ Lq * ‖d s‖ + δres :=
      (abs_sub_le _ (exactChiXiForcing₁ ωHat EHat θBase φBase μ s (q_ap s)) _).trans
        (add_le_add ((le_max_left _ _).trans hL) ((le_max_left _ _).trans hR))
    have h2 : |Δf₂ s| ≤ Lq * ‖d s‖ + δres :=
      (abs_sub_le _ (exactChiXiForcing₂ ωHat EHat θBase φBase μ s (q_ap s)) _).trans
        (add_le_add ((le_max_right _ _).trans hL) ((le_max_right _ _).trans hR))
    exact max_le h1 h2
  have hGood_Icc : ∀ τ ∈ Icc 0 τMax, τ ∈ J ∧ ‖d τ‖ < 1 / 2 := by
    let Bad : Set ℝ := {t ∈ Icc 0 τMax | ¬ (t ∈ J ∧ ‖d t‖ < 1 / 2)}
    have hBad_closed : IsClosed Bad := by
      rw [isClosed_iff_clusterPt]
      intro a ha_cl
      have ha_icc : a ∈ Icc 0 τMax :=
        isClosed_Icc.closure_subset
          (closure_mono (s := Bad) (t := Icc 0 τMax) (fun _ ht ↦ ht.1)
            (mem_closure_iff_clusterPt.mpr ha_cl))
      refine ⟨ha_icc, fun ha_good ↦ ?_⟩
      have hq_ex_at : ContinuousAt q_ex a := by
        have hu_cont : ContinuousAt u a := (hu_sol a ha_good.1).2.continuousAt
        have huc (i : Fin 4) : ContinuousAt (fun s ↦ u s i) a :=
          (continuous_apply i).continuousAt.comp hu_cont
        rw [continuousAt_pi]
        intro i; fin_cases i
        · exact ((continuousAt_const.mul (((huc 0).sub continuousAt_const).sub
            (continuousAt_const.mul continuousAt_id))).div continuousAt_const hμ.ne')
        · exact continuousAt_const.mul
            (((huc 1).div continuousAt_const hμ.ne').sub continuousAt_const)
        · exact ((huc 2).sub continuousAt_const).div continuousAt_const hμ.ne'
        · exact (huc 3).div continuousAt_const hμ.ne'
      have hd_within : ContinuousWithinAt d (Icc 0 τMax) a :=
        hq_ex_at.continuousWithinAt.sub (hq_ap_cont a ha_icc)
      have hev1 : ∀ᶠ t in 𝓝 a, t ∈ J := hJ_open.mem_nhds ha_good.1
      have hev2 : ∀ᶠ t in 𝓝 a, t ∈ Icc 0 τMax → ‖d t‖ < 1 / 2 :=
        eventually_nhdsWithin_iff.mp (hd_within.norm (Iio_mem_nhds ha_good.2))
      obtain ⟨t, ht_bad, htJ, htd⟩ :=
        Filter.frequently_principal.mp (ha_cl.frequently (hev1.and hev2))
      exact ht_bad.2 ⟨htJ, htd ht_bad.1⟩
    by_contra hnot
    have hBad_ne : Bad.Nonempty := by
      by_contra hEmp
      rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hEmp
      exact hnot fun τ hτ ↦ by
        by_contra hbad
        exact hEmp τ ⟨hτ, hbad⟩
    have hBad_bdd : BddBelow Bad := ⟨0, fun _ ht ↦ ht.1.1⟩
    let tStar : ℝ := sInf Bad
    have htStar_mem : tStar ∈ Bad := hBad_closed.csInf_mem hBad_ne hBad_bdd
    have h0_not_Bad : (0 : ℝ) ∉ Bad := fun h ↦ by
      have hd0 : d 0 = 0 := by
        have hqex0 : q_ex 0 = ![0, -(ωHat * Real.sin θBase), 0, 0] := by
          dsimp only [q_ex]; rw [hu0_eq]
          ext i; fin_cases i <;> simp [u₀, stateToChiXi_def]; ring
        simp [d, hqex0, hq_ap0]
      exact h.2 ⟨h0J, by simp [hd0]⟩
    have htStar_pos : 0 < tStar :=
      lt_of_le_of_ne htStar_mem.1.1 (Ne.symm fun h0 ↦ h0_not_Bad (h0 ▸ htStar_mem))
    have hprev_good : ∀ s ∈ Ico 0 tStar, s ∈ J ∧ ‖d s‖ < 1 / 2 := fun s hs ↦ by
      by_contra hs_bad
      have hs_in : s ∈ Bad := ⟨⟨hs.1, hs.2.le.trans htStar_mem.1.2⟩, hs_bad⟩
      exact (not_le_of_gt hs.2) (csInf_le hBad_bdd hs_in)
    by_cases htStar_J : tStar ∈ J
    · have hsubJ : Icc 0 tStar ⊆ J := fun s hs ↦ by
        rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · exact htStar_J
        · exact (hprev_good s ⟨hs.1, hlt⟩).1
      have htube : ∀ s ∈ Icc 0 tStar, ‖d s‖ ≤ 1 / 2 := fun s hs ↦ by
        rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · have hd_at : ContinuousWithinAt (fun r ↦ ‖d r‖) (Iio tStar) tStar := by
            have hu_cont : ContinuousAt u tStar := (hu_sol tStar htStar_J).2.continuousAt
            have huc (i : Fin 4) : ContinuousAt (fun r ↦ u r i) tStar :=
              (continuous_apply i).continuousAt.comp hu_cont
            have hqex_at : ContinuousAt q_ex tStar := by
              rw [continuousAt_pi]; intro i; fin_cases i
              · exact ((continuousAt_const.mul (((huc 0).sub continuousAt_const).sub
                  (continuousAt_const.mul continuousAt_id))).div continuousAt_const hμ.ne')
              · exact continuousAt_const.mul
                  (((huc 1).div continuousAt_const hμ.ne').sub continuousAt_const)
              · exact ((huc 2).sub continuousAt_const).div continuousAt_const hμ.ne'
              · exact (huc 3).div continuousAt_const hμ.ne'
            have hsub : Ioo 0 tStar ⊆ Icc 0 τMax := fun _ hr ↦
              ⟨hr.1.le, hr.2.le.trans htStar_mem.1.2⟩
            have hd_in : ContinuousWithinAt d (Ioo 0 tStar) tStar :=
              hqex_at.continuousWithinAt.sub ((hq_ap_cont tStar htStar_mem.1).mono hsub)
            exact hd_in.norm.mono_of_mem_nhdsWithin (Ioo_mem_nhdsLT htStar_pos)
          exact le_of_tendsto hd_at (mem_of_superset (Ioo_mem_nhdsLT htStar_pos)
            fun s hs ↦ (hprev_good s ⟨hs.1.le, hs.2⟩).2.le)
        · exact (hprev_good s ⟨hs.1, hlt⟩).2.le
      have hbd := hgron_sub tStar htStar_mem.1 hsubJ htube tStar ⟨htStar_pos.le, le_rfl⟩
      have hbd_lt : ‖d tStar‖ < 1 / 2 := by
        have hexp_mono : Real.exp (4 * Lq * tStar) ≤ Real.exp (4 * Lq * τMax) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htStar_mem.1.2 (by positivity))
        have hmul_le : 4 * δres * tStar * Real.exp (4 * Lq * tStar) ≤
            4 * δres * τMax * Real.exp (4 * Lq * τMax) :=
          mul_le_mul (mul_le_mul_of_nonneg_left htStar_mem.1.2 (by positivity))
            hexp_mono (Real.exp_pos _).le (by positivity)
        exact hbd.trans_lt (hmul_le.trans_lt hsmall)
      exact htStar_mem.2 ⟨htStar_J, hbd_lt⟩
    · have htStar_ub : ∀ x ∈ J, x ≤ tStar := fun x hx ↦ by
        by_contra hgt
        exact htStar_J (hJ_ord.out h0J hx ⟨htStar_pos.le, (not_le.mp hgt).le⟩)
      have hbdd : BddAbove J := ⟨tStar, htStar_ub⟩
      have hsup_le : sSup J ≤ tStar := csSup_le ⟨0, h0J⟩ htStar_ub
      have hle_sup : tStar ≤ sSup J :=
        le_of_forall_lt fun r hr ↦ by
          by_cases hr0 : r < 0
          · exact hr0.trans_le (le_csSup hbdd h0J)
          · have hr0' : 0 ≤ r := not_lt.mp hr0
            let m : ℝ := (r + tStar) / 2
            have hm_lt : r < m := by dsimp [m]; linarith
            have hm_icc : m ∈ Ico 0 tStar := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
            exact hm_lt.trans_le (le_csSup hbdd (hprev_good m hm_icc).1)
      have hsup_eq : sSup J = tStar := le_antisymm hsup_le hle_sup
      have hesc := hescape hbdd K hK_compact hK_sub
      rw [hsup_eq] at hesc
      obtain ⟨s, hs_notK, hs_Ioo⟩ := (hesc.and (Ioo_mem_nhdsLT htStar_pos)).exists
      have hs_icc : s ∈ Icc 0 τMax := ⟨hs_Ioo.1.le, hs_Ioo.2.le.trans htStar_mem.1.2⟩
      have hs_good := hprev_good s ⟨hs_Ioo.1.le, hs_Ioo.2⟩
      exact hs_notK (hmem_K s hs_icc hs_good.2.le hs_good.1)
  refine ⟨u, hu0_eq, fun τ hτ ↦ ?_⟩
  have hGood_τ := hGood_Icc τ hτ
  have hsubJ : Icc 0 τ ⊆ J := fun s hs ↦ (hGood_Icc s ⟨hs.1, hs.2.trans hτ.2⟩).1
  have hdtube : ∀ s ∈ Icc 0 τ, ‖d s‖ ≤ 1 / 2 := fun s hs ↦
    (hGood_Icc s ⟨hs.1, hs.2.trans hτ.2⟩).2.le
  exact ⟨(hu_sol τ hGood_τ.1).1, (hu_sol τ hGood_τ.1).2,
    hgron_sub τ hτ hsubJ hdtube τ ⟨hτ.1, le_rfl⟩⟩

end GronwallBootstrap

end Dynamics.InertialLLG
