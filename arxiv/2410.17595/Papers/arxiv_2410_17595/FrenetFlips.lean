module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian J. Hindenlang, Gabriel G. Plunk,
   Omar Maj, "Computing MHD equilibria of stellarators with a flexible coordinate frame",
   arXiv:2410.17595 (v1), https://arxiv.org/abs/2410.17595v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17595.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Conventional Frenet Frame Discontinuities (Flips) and Curvature Radius

Formalizes Section 3.1 and the Frenet curvature-radius remark of Section 2.2 in Hindenlang,
Plunk, and Maj (`arXiv:2410.17595v1`):

1. **Arc-length and Frenet apparatus bridge** (`arcLength`, `hasDerivAt_arcLength`,
   `frenet_serret_equations_arcLength`, `frenetCurvature_eq_zero_iff_cross3_eq_zero`).
2. **Isolated curvature zeros and Frenet frame flips** (`curveBinormal_asymptotic_isolated_zero`,
   `tendsto_curveBinormal_right`, `tendsto_curveBinormal_left`, `tendsto_principalNormal_right`,
   `tendsto_principalNormal_left`, `exists_tendsto_curveBinormal_punctured_iff_even`,
   `exists_tendsto_principalNormal_punctured_iff_even`).
3. **Planar cubic and quartic curve examples** (`cubicPlaneCurve`, `quarticPlaneCurve`).
4. **Frenet Jacobian curvature-radius bound** (`frenetJacobianRadius_eq_inv_curvature`,
   `frenetGFrame`, `gFrameJacobian_frenetGFrame`).

## Source correspondence

- `\label{sec:conventional_frenet}`: `arcLength`, `deriv_arcLength`,
  `frenet_serret_equations_arcLength`, `frenetCurvature_eq_zero_iff_cross3_eq_zero`,
  `curveBinormal_asymptotic_isolated_zero`, `tendsto_curveBinormal_right`,
  `tendsto_curveBinormal_left`, `exists_tendsto_curveBinormal_punctured_iff_even`,
  `exists_tendsto_principalNormal_punctured_iff_even`, `cubicPlaneCurve`, `quarticPlaneCurve`
- `\label{sec:equi}`, `\label{app:jacobian}`: `tripleProduct3_deriv_principalNormal_curveBinormal`,
  `tripleProduct3_deriv_principalNormal_self_curveBinormal`,
  `tripleProduct3_deriv_curveBinormal_principalNormal_self`,
  `frenetJacobianRadius_eq_inv_curvature`, `frenetGFrame`, `gFrameJacobian_frenetGFrame`

## Formalization Notes

None in this module.
-/

public section

open Filter Function InnerProductGeometry Matrix MeasureTheory Set WithLp
open scoped Asymptotics ContDiff EuclideanSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2410_17595

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

section Helpers

private lemma hasDerivAt_euclidean_iff {f : ℝ → ℝ³} {f' : ℝ³} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i : Fin 3, HasDerivAt (fun s ↦ (f s).ofLp i) (f'.ofLp i) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_euclidean]
  refine forall_congr' fun i ↦ ?_
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ f' =
      ContinuousLinearMap.toSpanSingleton ℝ (f'.ofLp i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]

private lemma continuous_cross3 : Continuous (fun p : ℝ³ × ℝ³ ↦ cross3 p.1 p.2) := by
  rw [show (fun p : ℝ³ × ℝ³ ↦ cross3 p.1 p.2) = fun p ↦ toLp 2 (ofLp p.1 ⨯₃ ofLp p.2) from
    funext fun p ↦ cross3_def p.1 p.2]
  have h1 : Continuous (fun p : ℝ³ × ℝ³ ↦ ofLp p.1) :=
    Continuous.comp (PiLp.continuous_ofLp (p := 2) (β := fun _ : Fin 3 ↦ ℝ)) continuous_fst
  have h2 : Continuous (fun p : ℝ³ × ℝ³ ↦ ofLp p.2) :=
    Continuous.comp (PiLp.continuous_ofLp (p := 2) (β := fun _ : Fin 3 ↦ ℝ)) continuous_snd
  refine Continuous.comp (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 3 ↦ ℝ))
    (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact ((continuous_apply 1 |>.comp h1).mul (continuous_apply 2 |>.comp h2)).sub
      ((continuous_apply 2 |>.comp h1).mul (continuous_apply 1 |>.comp h2))
  · exact ((continuous_apply 2 |>.comp h1).mul (continuous_apply 0 |>.comp h2)).sub
      ((continuous_apply 0 |>.comp h1).mul (continuous_apply 2 |>.comp h2))
  · exact ((continuous_apply 0 |>.comp h1).mul (continuous_apply 1 |>.comp h2)).sub
      ((continuous_apply 1 |>.comp h1).mul (continuous_apply 0 |>.comp h2))

private lemma tendsto_cross3 {α : Type*} {l : Filter α} {f g : α → ℝ³} {u v : ℝ³}
    (hf : Tendsto f l (𝓝 u)) (hg : Tendsto g l (𝓝 v)) :
    Tendsto (fun x ↦ cross3 (f x) (g x)) l (𝓝 (cross3 u v)) :=
  continuous_cross3.continuousAt.tendsto.comp (hf.prodMk_nhds hg)

private lemma norm_unit_sub_unit_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v w : E} (hv : v ≠ 0) (hw : w ≠ 0) : ‖‖v‖⁻¹ • v - ‖w‖⁻¹ • w‖ ≤ 2 * ‖v - w‖ / ‖v‖ := by
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hinv : |‖v‖⁻¹ - ‖w‖⁻¹| * ‖w‖ ≤ ‖v - w‖ / ‖v‖ := by
    rw [show ‖v‖⁻¹ - ‖w‖⁻¹ = (‖w‖ - ‖v‖) / (‖v‖ * ‖w‖) by field_simp [hvn.ne', hwn.ne'],
      abs_div, abs_mul, abs_of_pos hvn, abs_of_pos hwn, div_mul_eq_mul_div,
      mul_div_mul_right _ _ hwn.ne', abs_sub_comm]
    gcongr; exact abs_norm_sub_norm_le v w
  calc ‖‖v‖⁻¹ • v - ‖w‖⁻¹ • w‖
      = ‖‖v‖⁻¹ • (v - w) + (‖v‖⁻¹ - ‖w‖⁻¹) • w‖ := by rw [smul_sub, sub_smul]; abel_nf
    _ ≤ ‖‖v‖⁻¹ • (v - w)‖ + ‖(‖v‖⁻¹ - ‖w‖⁻¹) • w‖ := norm_add_le _ _
    _ = ‖v‖⁻¹ * ‖v - w‖ + |‖v‖⁻¹ - ‖w‖⁻¹| * ‖w‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvn)]
    _ ≤ ‖v - w‖ / ‖v‖ + ‖v - w‖ / ‖v‖ := by rw [inv_mul_eq_div]; gcongr
    _ = 2 * ‖v - w‖ / ‖v‖ := by ring

private lemma continuousAt_curveTangent {X₀ : ℝ → ℝ³} {ζ₀ : ℝ}
    (hcont : ContinuousAt (deriv X₀) ζ₀) (hreg₀ : deriv X₀ ζ₀ ≠ 0) :
    ContinuousAt (curveTangent X₀) ζ₀ := by
  rw [show curveTangent X₀ = fun ζ ↦ ‖deriv X₀ ζ‖⁻¹ • deriv X₀ ζ from
    funext fun ζ ↦ curveTangent_def X₀ ζ]
  exact ((continuous_norm.continuousAt.comp hcont).inv₀ (norm_ne_zero_iff.mpr hreg₀)).smul hcont

private lemma frenetCurvature_pos_of_cross3_ne_zero {X₀ : ℝ → ℝ³} {ζ : ℝ}
    (hW : cross3 (deriv X₀ ζ) (deriv (deriv X₀) ζ) ≠ 0) : 0 < frenetCurvature X₀ ζ := by
  have hreg : deriv X₀ ζ ≠ 0 := fun h0 ↦ hW (by rw [h0, cross3_zero_left])
  exact frenetCurvature_pos_iff.mpr ⟨hreg,
    (curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hreg).mpr
      (by simpa [← cross3_def] using hW)⟩

private lemma principalNormal_eq_of_cross3_ne_zero {X₀ : ℝ → ℝ³} {ζ : ℝ}
    (hW : cross3 (deriv X₀ ζ) (deriv (deriv X₀) ζ) ≠ 0) :
    principalNormal X₀ ζ = cross3 (curveBinormal X₀ ζ) (curveTangent X₀ ζ) := by
  have hreg : deriv X₀ ζ ≠ 0 := fun h0 ↦ hW (by rw [h0, cross3_zero_left])
  exact (isRightHandedFrame3_frenetFrame hreg
    ((curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hreg).mpr
      (by simpa [← cross3_def] using hW))).cross3_b_t.symm

end Helpers

section ArcLengthAndFrenetBridge

/-- Arc-length $\ell(\zeta) = \int_0^\zeta \|X_0'(s)\|\,ds$ along $X_0 : \mathbb{R} \to
\mathbb{R}^3$. -/
noncomputable def arcLength (X₀ : ℝ → ℝ³) (ζ : ℝ) : ℝ := ∫ s in (0 : ℝ)..ζ, ‖deriv X₀ s‖

/-- Definitional unfolding of `arcLength`. -/
lemma arcLength_def (X₀ : ℝ → ℝ³) (ζ : ℝ) :
    arcLength X₀ ζ = ∫ s in (0 : ℝ)..ζ, ‖deriv X₀ s‖ := by rfl

/-- The arc-length vanishes at $\zeta = 0$. -/
@[simp] lemma arcLength_zero (X₀ : ℝ → ℝ³) : arcLength X₀ 0 = 0 := by simp [arcLength_def]

/-- FTC for `arcLength` under integrability, measurability, and continuity at $\zeta$. -/
theorem hasDerivAt_arcLength_of_integrable {X₀ : ℝ → ℝ³} {ζ : ℝ}
    (hii : IntervalIntegrable (fun s ↦ ‖deriv X₀ s‖) volume 0 ζ)
    (hmeas : StronglyMeasurableAtFilter (fun s ↦ ‖deriv X₀ s‖) (𝓝 ζ))
    (hcont : ContinuousAt (deriv X₀) ζ) : HasDerivAt (arcLength X₀) ‖deriv X₀ ζ‖ ζ := by
  rw [show arcLength X₀ = fun u ↦ ∫ s in (0 : ℝ)..u, ‖deriv X₀ s‖ from funext (arcLength_def X₀)]
  exact intervalIntegral.integral_hasDerivAt_right hii hmeas
    (continuous_norm.continuousAt.comp hcont)

/-- For $X_0$ with continuous derivative, `arcLength X₀` has derivative $\|X_0'(\zeta)\|$. -/
theorem hasDerivAt_arcLength {X₀ : ℝ → ℝ³} (hcont : Continuous (deriv X₀)) (ζ : ℝ) :
    HasDerivAt (arcLength X₀) ‖deriv X₀ ζ‖ ζ :=
  hasDerivAt_arcLength_of_integrable ((continuous_norm.comp hcont).intervalIntegrable 0 ζ)
    ((continuous_norm.comp hcont).stronglyMeasurableAtFilter _ _) hcont.continuousAt

/-- Derivative of arc-length: $\ell'(\zeta) = \|X_0'(\zeta)\|$ when $X_0'$ is continuous. -/
theorem deriv_arcLength {X₀ : ℝ → ℝ³} (hcont : Continuous (deriv X₀)) (ζ : ℝ) :
    deriv (arcLength X₀) ζ = ‖deriv X₀ ζ‖ := (hasDerivAt_arcLength hcont ζ).deriv

/-- Relation $N^F = B^F \times T^F$ at any regular point with nonzero normal acceleration. -/
theorem principalNormal_eq_cross3_binormal_tangent {X₀ : ℝ → ℝ³} {ζ : ℝ}
    (hreg : deriv X₀ ζ ≠ 0) (hacc : curveNormalAccel X₀ ζ ≠ 0) :
    principalNormal X₀ ζ = cross3 (curveBinormal X₀ ζ) (curveTangent X₀ ζ) :=
  (isRightHandedFrame3_frenetFrame hreg hacc).cross3_b_t.symm

/-- Frenet–Serret equations expressed with $\ell'(\zeta) = \|X_0'(\zeta)\|$ as speed factor. -/
theorem frenet_serret_equations_arcLength {X₀ : ℝ → ℝ³} {ζ : ℝ}
    (hcont : Continuous (deriv X₀)) (hγ : ContDiffAt ℝ 3 X₀ ζ)
    (hreg : deriv X₀ ζ ≠ 0) (hacc : curveNormalAccel X₀ ζ ≠ 0) :
    deriv (curveTangent X₀) ζ =
        (deriv (arcLength X₀) ζ * frenetCurvature X₀ ζ) • principalNormal X₀ ζ ∧
      deriv (principalNormal X₀) ζ =
        -(deriv (arcLength X₀) ζ * frenetCurvature X₀ ζ) • curveTangent X₀ ζ +
          (deriv (arcLength X₀) ζ * frenetTorsion X₀ ζ) • curveBinormal X₀ ζ ∧
      deriv (curveBinormal X₀) ζ =
        -(deriv (arcLength X₀) ζ * frenetTorsion X₀ ζ) • principalNormal X₀ ζ := by
  rw [deriv_arcLength hcont ζ]; exact frenet_serret_equations hγ hreg hacc

/-- Matrix form of the Frenet–Serret equations with arc-length derivative $\ell'(\zeta)$. -/
theorem frenet_serret_matrix_arcLength {X₀ : ℝ → ℝ³} {ζ : ℝ}
    (hcont : Continuous (deriv X₀)) (hγ : ContDiffAt ℝ 3 X₀ ζ)
    (hreg : deriv X₀ ζ ≠ 0) (hacc : curveNormalAccel X₀ ζ ≠ 0) (i : Fin 3) :
    ![deriv (curveTangent X₀) ζ, deriv (principalNormal X₀) ζ, deriv (curveBinormal X₀) ζ] i =
      ∑ j : Fin 3,
        frenetMatrix3 (deriv (arcLength X₀) ζ * frenetCurvature X₀ ζ)
          (deriv (arcLength X₀) ζ * frenetTorsion X₀ ζ) i j •
          ![curveTangent X₀ ζ, principalNormal X₀ ζ, curveBinormal X₀ ζ] j := by
  rw [deriv_arcLength hcont ζ]; exact frenet_serret_matrix_form hγ hreg hacc i

/-- Unit-speed Frenet–Serret matrix ODE when $\|X_0'(\ell)\| = 1$. -/
theorem frenet_serret_matrix_unitSpeed {X₀ : ℝ → ℝ³} {l : ℝ}
    (hγ : ContDiffAt ℝ 3 X₀ l) (hunit : ‖deriv X₀ l‖ = 1)
    (hacc : curveNormalAccel X₀ l ≠ 0) (i : Fin 3) :
    ![deriv (curveTangent X₀) l, deriv (principalNormal X₀) l, deriv (curveBinormal X₀) l] i =
      ∑ j : Fin 3, frenetMatrix3 (frenetCurvature X₀ l) (frenetTorsion X₀ l) i j •
        ![curveTangent X₀ l, principalNormal X₀ l, curveBinormal X₀ l] j := by
  have hreg : deriv X₀ l ≠ 0 := norm_ne_zero_iff.mp (by rw [hunit]; exact one_ne_zero)
  simpa [hunit] using frenet_serret_matrix_form hγ hreg hacc i

/-- At a regular point, $\kappa(\zeta) = 0$ if and only if $X_0'(\zeta) \times X_0''(\zeta) =
0$. -/
theorem frenetCurvature_eq_zero_iff_cross3_eq_zero {X₀ : ℝ → ℝ³} {ζ : ℝ}
    (hreg : deriv X₀ ζ ≠ 0) :
    frenetCurvature X₀ ζ = 0 ↔ cross3 (deriv X₀ ζ) (deriv (deriv X₀) ζ) = 0 := by
  rw [frenetCurvature_eq_norm_crossProduct_div, ← cross3_def, div_eq_zero_iff, norm_eq_zero]
  exact ⟨fun h ↦ h.resolve_right (pow_ne_zero 3 (norm_ne_zero_iff.mpr hreg)), fun h ↦ Or.inl h⟩

/-- At a regular point of zero curvature, the binormal vector evaluates to $0$. -/
theorem curveBinormal_eq_zero_of_frenetCurvature_eq_zero {X₀ : ℝ → ℝ³} {ζ : ℝ}
    (hreg : deriv X₀ ζ ≠ 0) (hκ : frenetCurvature X₀ ζ = 0) : curveBinormal X₀ ζ = 0 := by
  rw [curveBinormal_eq_crossProduct_deriv, ← cross3_def,
    (frenetCurvature_eq_zero_iff_cross3_eq_zero hreg).mp hκ, smul_zero]

/-- At a regular point of zero curvature, the principal normal vector evaluates to $0$. -/
theorem principalNormal_eq_zero_of_frenetCurvature_eq_zero {X₀ : ℝ → ℝ³} {ζ : ℝ}
    (hreg : deriv X₀ ζ ≠ 0) (hκ : frenetCurvature X₀ ζ = 0) : principalNormal X₀ ζ = 0 := by
  have hacc : curveNormalAccel X₀ ζ = 0 := by
    by_contra hne; exact absurd hκ (frenetCurvature_pos_iff.mpr ⟨hreg, hne⟩).ne'
  rw [principalNormal_def, hacc, smul_zero]

end ArcLengthAndFrenetBridge

section IsolatedCurvatureZeroFlips

/-- Equivalence between `Asymptotics.IsBigO` on `𝓝[≠] ζ₀` and explicit `(C, δ)` bounds. -/
theorem isBigO_punctured_iff {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {ζ₀ : ℝ} {f : ℝ → E} {g : ℝ → F} :
    f =O[𝓝[≠] ζ₀] g ↔
      ∃ C > 0, ∃ δ > 0, ∀ ζ : ℝ, ζ ≠ ζ₀ → |ζ - ζ₀| < δ → ‖f ζ‖ ≤ C * ‖g ζ‖ := by
  rw [Asymptotics.isBigO_iff']
  refine exists_congr fun C ↦ and_congr_right fun _ ↦ ?_
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine exists_congr fun δ ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun h ζ hne hlt ↦ h (by simpa [Real.dist_eq] using hlt) hne,
    fun h ζ hball hne ↦ h ζ hne (by simpa [Real.dist_eq] using hball)⟩

private lemma eventually_scaled_cross3_bound {X₀ : ℝ → ℝ³} {ζ₀ : ℝ} {n : ℕ} {u₀ : ℝ³}
    (hu₀ : u₀ ≠ 0)
    (hR : (fun ζ ↦ cross3 (deriv X₀ ζ) (deriv (deriv X₀) ζ) - (ζ - ζ₀) ^ n • u₀) =O[𝓝[≠] ζ₀]
      fun ζ ↦ |ζ - ζ₀| ^ (n + 1)) :
    ∃ C > 0, ∀ᶠ ζ in 𝓝[≠] ζ₀, ζ ≠ ζ₀ ∧ 0 < |ζ - ζ₀| ∧
      ‖(|ζ - ζ₀| ^ n)⁻¹ • cross3 (deriv X₀ ζ) (deriv (deriv X₀) ζ) -
          ((ζ - ζ₀) / |ζ - ζ₀|) ^ n • u₀‖ ≤ C * |ζ - ζ₀| ∧
      ‖u₀‖ / 2 ≤ ‖(|ζ - ζ₀| ^ n)⁻¹ • cross3 (deriv X₀ ζ) (deriv (deriv X₀) ζ)‖ := by
  rcases Asymptotics.isBigO_iff'.mp hR with ⟨C, hC, hEv⟩
  have hsmall : ∀ᶠ ζ in 𝓝[≠] ζ₀, C * |ζ - ζ₀| ≤ ‖u₀‖ / 2 := by
    have hc : ContinuousAt (fun ζ ↦ C * |ζ - ζ₀|) ζ₀ :=
      continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).abs)
    exact nhdsWithin_le_nhds
      ((hc.eventually_lt continuousAt_const (by simp [norm_pos_iff.mpr hu₀])).mono fun _ h ↦ h.le)
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_mem_nhdsWithin, hEv, hsmall] with ζ hne hRbound hCsmall
  set r := |ζ - ζ₀|; set s := (ζ - ζ₀) / r
  have hr : 0 < r := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hpow_pos : 0 < r ^ n := pow_pos hr n
  have hdiff_eq : (r ^ n)⁻¹ • cross3 (deriv X₀ ζ) (deriv (deriv X₀) ζ) - s ^ n • u₀ =
      (r ^ n)⁻¹ • (cross3 (deriv X₀ ζ) (deriv (deriv X₀) ζ) - (ζ - ζ₀) ^ n • u₀) := by
    rw [smul_sub, smul_smul, ← mul_div_cancel₀ (ζ - ζ₀) hr.ne']
    change _ = (r ^ n)⁻¹ • _ - ((r ^ n)⁻¹ * (r * s) ^ n) • u₀
    rw [mul_pow, ← mul_assoc, inv_mul_cancel₀ hpow_pos.ne', one_mul]
  have hvw : ‖(r ^ n)⁻¹ • cross3 (deriv X₀ ζ) (deriv (deriv X₀) ζ) - s ^ n • u₀‖ ≤ C * r := by
    rw [hdiff_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpow_pos)]
    have hR' : ‖cross3 (deriv X₀ ζ) (deriv (deriv X₀) ζ) - (ζ - ζ₀) ^ n • u₀‖ ≤
        C * r ^ (n + 1) := by
      simpa [r, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr.le (n + 1))] using hRbound
    calc (r ^ n)⁻¹ * ‖cross3 (deriv X₀ ζ) (deriv (deriv X₀) ζ) - (ζ - ζ₀) ^ n • u₀‖
        ≤ (r ^ n)⁻¹ * (C * r ^ (n + 1)) := by gcongr
      _ = C * r := by rw [pow_succ]; field_simp [hpow_pos.ne']
  have hw_norm : ‖s ^ n • u₀‖ = ‖u₀‖ := by
    have hs : abs s = 1 := by simp only [s, r, abs_div, abs_abs, div_self hr.ne']
    rw [norm_smul, Real.norm_eq_abs, abs_pow, hs, one_pow, one_mul]
  have hv_norm : ‖u₀‖ / 2 ≤ ‖(r ^ n)⁻¹ • cross3 (deriv X₀ ζ) (deriv (deriv X₀) ζ)‖ := by
    have hrev := norm_sub_norm_le (s ^ n • u₀)
      ((r ^ n)⁻¹ • cross3 (deriv X₀ ζ) (deriv (deriv X₀) ζ))
    rw [hw_norm, norm_sub_rev] at hrev; linarith
  exact ⟨hne, hr, hvw, hv_norm⟩

/-- Under an isolated-zero expansion with $u_0 \neq 0$, $X_0' \times X_0''$ is nonvanishing on
a punctured neighborhood of $\zeta_0$. -/
theorem eventually_cross3_ne_zero_punctured {X₀ : ℝ → ℝ³} {ζ₀ : ℝ} {n : ℕ} {u₀ : ℝ³}
    (hu₀ : u₀ ≠ 0)
    (hR : (fun ζ ↦ cross3 (deriv X₀ ζ) (deriv (deriv X₀) ζ) - (ζ - ζ₀) ^ n • u₀) =O[𝓝[≠] ζ₀]
      fun ζ ↦ |ζ - ζ₀| ^ (n + 1)) :
    ∀ᶠ ζ in 𝓝[≠] ζ₀, cross3 (deriv X₀ ζ) (deriv (deriv X₀) ζ) ≠ 0 := by
  rcases eventually_scaled_cross3_bound hu₀ hR with ⟨_, _, hEv⟩
  filter_upwards [hEv] with ζ ⟨_, _, _, hv⟩ h0
  have : ‖u₀‖ / 2 ≤ 0 := by simpa [h0] using hv
  linarith [norm_pos_iff.mpr hu₀]

/-- Under an isolated-zero expansion with $u_0 \neq 0$, $\kappa(\zeta) > 0$ on a punctured
neighborhood of $\zeta_0$. -/
theorem eventually_frenetCurvature_pos_punctured {X₀ : ℝ → ℝ³} {ζ₀ : ℝ} {n : ℕ} {u₀ : ℝ³}
    (hu₀ : u₀ ≠ 0)
    (hR : (fun ζ ↦ cross3 (deriv X₀ ζ) (deriv (deriv X₀) ζ) - (ζ - ζ₀) ^ n • u₀) =O[𝓝[≠] ζ₀]
      fun ζ ↦ |ζ - ζ₀| ^ (n + 1)) :
    ∀ᶠ ζ in 𝓝[≠] ζ₀, 0 < frenetCurvature X₀ ζ :=
  (eventually_cross3_ne_zero_punctured hu₀ hR).mono fun _ ↦ frenetCurvature_pos_of_cross3_ne_zero

/-- **Asymptotic expansion of the Frenet binormal near an isolated zero of curvature**:
$B^F(\zeta) - \left(\frac{\zeta - \zeta_0}{|\zeta - \zeta_0|}\right)^n \frac{u_0}{\|u_0\|}
= O(|\zeta - \zeta_0|)$ along `𝓝[≠] ζ₀`. -/
theorem curveBinormal_asymptotic_isolated_zero {X₀ : ℝ → ℝ³} {ζ₀ : ℝ} {n : ℕ} {u₀ : ℝ³}
    (hu₀ : u₀ ≠ 0)
    (hR : (fun ζ ↦ cross3 (deriv X₀ ζ) (deriv (deriv X₀) ζ) - (ζ - ζ₀) ^ n • u₀) =O[𝓝[≠] ζ₀]
      fun ζ ↦ |ζ - ζ₀| ^ (n + 1)) :
    (fun ζ ↦ curveBinormal X₀ ζ - ((ζ - ζ₀) / |ζ - ζ₀|) ^ n • (‖u₀‖⁻¹ • u₀)) =O[𝓝[≠] ζ₀]
      fun ζ ↦ |ζ - ζ₀| := by
  rcases eventually_scaled_cross3_bound hu₀ hR with ⟨C, hC, hEv⟩
  rw [Asymptotics.isBigO_iff']
  refine ⟨4 * C / ‖u₀‖, by positivity, ?_⟩
  filter_upwards [hEv] with ζ ⟨_, hr, hvw, hv_norm⟩
  set r := |ζ - ζ₀|; set s := (ζ - ζ₀) / r
  set W := cross3 (deriv X₀ ζ) (deriv (deriv X₀) ζ)
  set v := (r ^ n)⁻¹ • W; set w₀ := s ^ n • u₀
  have hpow_pos : 0 < r ^ n := pow_pos hr n
  have hs_abs : abs s = 1 := by simp only [s, r, abs_div, abs_abs, div_self hr.ne']
  have hw₀_norm : ‖w₀‖ = ‖u₀‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_pow, hs_abs, one_pow, one_mul]
  have hw₀_ne : w₀ ≠ 0 := by rw [← norm_pos_iff, hw₀_norm]; exact norm_pos_iff.mpr hu₀
  have hv_pos : 0 < ‖v‖ := lt_of_lt_of_le (by positivity [norm_pos_iff.mpr hu₀]) hv_norm
  have hB_eq : curveBinormal X₀ ζ = ‖v‖⁻¹ • v := by
    rw [curveBinormal_eq_crossProduct_deriv, ← cross3_def]
    change ‖W‖⁻¹ • W = ‖v‖⁻¹ • v
    rw [show W = r ^ n • v by rw [smul_smul, mul_inv_cancel₀ hpow_pos.ne', one_smul],
      norm_smul, Real.norm_eq_abs, abs_of_pos hpow_pos, mul_inv, smul_smul]
    congr 1; field_simp [hpow_pos.ne', hv_pos.ne']
  rw [hB_eq, show s ^ n • (‖u₀‖⁻¹ • u₀) = ‖w₀‖⁻¹ • w₀ by
    rw [hw₀_norm, smul_smul, smul_smul, mul_comm], Real.norm_eq_abs, abs_of_pos hr]
  calc ‖‖v‖⁻¹ • v - ‖w₀‖⁻¹ • w₀‖ ≤ 2 * ‖v - w₀‖ / ‖v‖ :=
        norm_unit_sub_unit_le (norm_pos_iff.mp hv_pos) hw₀_ne
    _ ≤ 2 * (C * r) / (‖u₀‖ / 2) := by gcongr
    _ = 4 * C / ‖u₀‖ * r := by ring

private lemma tendsto_of_sub_isBigO_abs {f : ℝ → ℝ³} {ζ₀ : ℝ} {s : Set ℝ} {c : ℝ³}
    (h : (fun ζ ↦ f ζ - c) =O[nhdsWithin ζ₀ s] fun ζ ↦ |ζ - ζ₀|) :
    Tendsto f (nhdsWithin ζ₀ s) (𝓝 c) := by
  have hc : ContinuousAt (fun ζ ↦ |ζ - ζ₀|) ζ₀ := (continuousAt_id.sub continuousAt_const).abs
  have hz : Tendsto (fun ζ ↦ |ζ - ζ₀|) (nhdsWithin ζ₀ s) (𝓝 0) := by
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  simpa using (h.trans_tendsto hz).add (tendsto_const_nhds (x := c))

/-- Right-hand limit of the Frenet binormal:
$\lim_{\zeta \to \zeta_0^+} B^F(\zeta) = \|u_0\|^{-1} u_0$. -/
theorem tendsto_curveBinormal_right {X₀ : ℝ → ℝ³} {ζ₀ : ℝ} {n : ℕ} {u₀ : ℝ³}
    (hu₀ : u₀ ≠ 0)
    (hR : (fun ζ ↦ cross3 (deriv X₀ ζ) (deriv (deriv X₀) ζ) - (ζ - ζ₀) ^ n • u₀) =O[𝓝[≠] ζ₀]
      fun ζ ↦ |ζ - ζ₀| ^ (n + 1)) :
    Tendsto (curveBinormal X₀) (nhdsWithin ζ₀ (Ioi ζ₀)) (𝓝 (‖u₀‖⁻¹ • u₀)) := by
  refine tendsto_of_sub_isBigO_abs (((curveBinormal_asymptotic_isolated_zero hu₀ hR).mono
    (nhdsWithin_mono ζ₀ fun _ h ↦ ne_of_gt h)).congr' ?_ EventuallyEq.rfl)
  filter_upwards [eventually_mem_nhdsWithin] with ζ hζ
  have hpos : 0 < ζ - ζ₀ := sub_pos.mpr hζ
  rw [abs_of_pos hpos, div_self hpos.ne', one_pow, one_smul]

/-- Left-hand limit of the Frenet binormal:
$\lim_{\zeta \to \zeta_0^-} B^F(\zeta) = (-1)^n \|u_0\|^{-1} u_0$. -/
theorem tendsto_curveBinormal_left {X₀ : ℝ → ℝ³} {ζ₀ : ℝ} {n : ℕ} {u₀ : ℝ³}
    (hu₀ : u₀ ≠ 0)
    (hR : (fun ζ ↦ cross3 (deriv X₀ ζ) (deriv (deriv X₀) ζ) - (ζ - ζ₀) ^ n • u₀) =O[𝓝[≠] ζ₀]
      fun ζ ↦ |ζ - ζ₀| ^ (n + 1)) :
    Tendsto (curveBinormal X₀) (nhdsWithin ζ₀ (Iio ζ₀)) (𝓝 ((-1 : ℝ) ^ n • (‖u₀‖⁻¹ • u₀))) := by
  refine tendsto_of_sub_isBigO_abs (((curveBinormal_asymptotic_isolated_zero hu₀ hR).mono
    (nhdsWithin_mono ζ₀ fun _ h ↦ ne_of_lt h)).congr' ?_ EventuallyEq.rfl)
  filter_upwards [eventually_mem_nhdsWithin] with ζ hζ
  have hneg : ζ - ζ₀ < 0 := sub_neg.mpr hζ
  rw [abs_of_neg hneg, div_neg_eq_neg_div, div_self hneg.ne]

/-- Right-hand $\varepsilon \to 0^+$ limit of $B^F(\zeta_0 + \varepsilon)$. -/
theorem tendsto_curveBinormal_right_eps {X₀ : ℝ → ℝ³} {ζ₀ : ℝ} {n : ℕ} {u₀ : ℝ³}
    (hu₀ : u₀ ≠ 0)
    (hR : (fun ζ ↦ cross3 (deriv X₀ ζ) (deriv (deriv X₀) ζ) - (ζ - ζ₀) ^ n • u₀) =O[𝓝[≠] ζ₀]
      fun ζ ↦ |ζ - ζ₀| ^ (n + 1)) :
    Tendsto (fun ε ↦ curveBinormal X₀ (ζ₀ + ε)) (nhdsWithin 0 (Ioi 0)) (𝓝 (‖u₀‖⁻¹ • u₀)) := by
  have hc : ContinuousAt (fun ε : ℝ ↦ ζ₀ + ε) 0 := continuousAt_const.add continuousAt_id
  refine (tendsto_curveBinormal_right hu₀ hR).comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
  · simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [eventually_mem_nhdsWithin] with ε hε; simpa using hε

/-- Left-hand $\varepsilon \to 0^+$ limit of $B^F(\zeta_0 - \varepsilon)$. -/
theorem tendsto_curveBinormal_left_eps {X₀ : ℝ → ℝ³} {ζ₀ : ℝ} {n : ℕ} {u₀ : ℝ³}
    (hu₀ : u₀ ≠ 0)
    (hR : (fun ζ ↦ cross3 (deriv X₀ ζ) (deriv (deriv X₀) ζ) - (ζ - ζ₀) ^ n • u₀) =O[𝓝[≠] ζ₀]
      fun ζ ↦ |ζ - ζ₀| ^ (n + 1)) :
    Tendsto (fun ε ↦ curveBinormal X₀ (ζ₀ - ε)) (nhdsWithin 0 (Ioi 0))
      (𝓝 ((-1 : ℝ) ^ n • (‖u₀‖⁻¹ • u₀))) := by
  have hc : ContinuousAt (fun ε : ℝ ↦ ζ₀ - ε) 0 := continuousAt_const.sub continuousAt_id
  refine (tendsto_curveBinormal_left hu₀ hR).comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
  · simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [eventually_mem_nhdsWithin] with ε hε; simpa using hε

/-- The asymptotic binormal vector $u_0$ is orthogonal to $X_0'(\zeta_0)$ when $X_0'$ is
continuous at $\zeta_0$. -/
theorem inner_u₀_deriv_eq_zero {X₀ : ℝ → ℝ³} {ζ₀ : ℝ} {n : ℕ} {u₀ : ℝ³}
    (hu₀ : u₀ ≠ 0)
    (hR : (fun ζ ↦ cross3 (deriv X₀ ζ) (deriv (deriv X₀) ζ) - (ζ - ζ₀) ^ n • u₀) =O[𝓝[≠] ζ₀]
      fun ζ ↦ |ζ - ζ₀| ^ (n + 1))
    (hcont : ContinuousAt (deriv X₀) ζ₀) : ⟪u₀, deriv X₀ ζ₀⟫ = 0 := by
  have hlim : Tendsto (fun ζ ↦ ⟪curveBinormal X₀ ζ, deriv X₀ ζ⟫) (nhdsWithin ζ₀ (Ioi ζ₀))
      (𝓝 ⟪‖u₀‖⁻¹ • u₀, deriv X₀ ζ₀⟫) :=
    (tendsto_curveBinormal_right hu₀ hR).inner (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  have hzero : (fun ζ ↦ ⟪curveBinormal X₀ ζ, deriv X₀ ζ⟫) = fun _ ↦ (0 : ℝ) := funext fun ζ ↦ by
    rw [curveBinormal_eq_crossProduct_deriv, ← cross3_def, real_inner_smul_left,
      inner_cross3_left_self, mul_zero]
  rw [hzero] at hlim
  have heq : ⟪‖u₀‖⁻¹ • u₀, deriv X₀ ζ₀⟫ = 0 := (tendsto_const_nhds_iff.mp hlim).symm
  rw [real_inner_smul_left, mul_eq_zero] at heq
  exact heq.resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hu₀))

/-- The limiting right-hand principal normal $(\|u_0\|^{-1} u_0) \times T^F(\zeta_0)$ has unit
norm. -/
theorem norm_cross3_unit_u₀_curveTangent {X₀ : ℝ → ℝ³} {ζ₀ : ℝ} {n : ℕ} {u₀ : ℝ³}
    (hu₀ : u₀ ≠ 0)
    (hR : (fun ζ ↦ cross3 (deriv X₀ ζ) (deriv (deriv X₀) ζ) - (ζ - ζ₀) ^ n • u₀) =O[𝓝[≠] ζ₀]
      fun ζ ↦ |ζ - ζ₀| ^ (n + 1))
    (hcont : ContinuousAt (deriv X₀) ζ₀) (hreg₀ : deriv X₀ ζ₀ ≠ 0) :
    ‖cross3 (‖u₀‖⁻¹ • u₀) (curveTangent X₀ ζ₀)‖ = 1 := by
  have horth : ⟪‖u₀‖⁻¹ • u₀, curveTangent X₀ ζ₀⟫ = 0 := by
    rw [curveTangent_def, real_inner_smul_left, real_inner_smul_right,
      inner_u₀_deriv_eq_zero hu₀ hR hcont, mul_zero, mul_zero]
  have hu_unit : ‖‖u₀‖⁻¹ • u₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀)]
  rw [norm_cross3_of_inner_eq_zero horth, hu_unit, norm_curveTangent hreg₀, mul_one]

private lemma eventually_principalNormal_eq_cross3 {X₀ : ℝ → ℝ³} {ζ₀ : ℝ} {n : ℕ} {u₀ : ℝ³}
    (hu₀ : u₀ ≠ 0)
    (hR : (fun ζ ↦ cross3 (deriv X₀ ζ) (deriv (deriv X₀) ζ) - (ζ - ζ₀) ^ n • u₀) =O[𝓝[≠] ζ₀]
      fun ζ ↦ |ζ - ζ₀| ^ (n + 1)) :
    (fun ζ ↦ cross3 (curveBinormal X₀ ζ) (curveTangent X₀ ζ)) =ᶠ[𝓝[≠] ζ₀]
      principalNormal X₀ :=
  (eventually_cross3_ne_zero_punctured hu₀ hR).mono fun _ hW ↦
    (principalNormal_eq_of_cross3_ne_zero hW).symm

/-- Right-hand limit of the principal normal:
$\lim_{\zeta \to \zeta_0^+} N^F(\zeta) = (\|u_0\|^{-1} u_0) \times T^F(\zeta_0)$. -/
theorem tendsto_principalNormal_right {X₀ : ℝ → ℝ³} {ζ₀ : ℝ} {n : ℕ} {u₀ : ℝ³}
    (hu₀ : u₀ ≠ 0)
    (hR : (fun ζ ↦ cross3 (deriv X₀ ζ) (deriv (deriv X₀) ζ) - (ζ - ζ₀) ^ n • u₀) =O[𝓝[≠] ζ₀]
      fun ζ ↦ |ζ - ζ₀| ^ (n + 1))
    (hcont : ContinuousAt (deriv X₀) ζ₀) (hreg₀ : deriv X₀ ζ₀ ≠ 0) :
    Tendsto (principalNormal X₀) (nhdsWithin ζ₀ (Ioi ζ₀))
      (𝓝 (cross3 (‖u₀‖⁻¹ • u₀) (curveTangent X₀ ζ₀))) :=
  (tendsto_cross3 (tendsto_curveBinormal_right hu₀ hR)
    ((continuousAt_curveTangent hcont hreg₀).tendsto.mono_left nhdsWithin_le_nhds)).congr'
    ((eventually_principalNormal_eq_cross3 hu₀ hR).filter_mono
      (nhdsWithin_mono ζ₀ fun _ h ↦ ne_of_gt h))

/-- Left-hand limit of the principal normal:
$\lim_{\zeta \to \zeta_0^-} N^F(\zeta) =
(-1)^n \big((\|u_0\|^{-1} u_0) \times T^F(\zeta_0)\big)$. -/
theorem tendsto_principalNormal_left {X₀ : ℝ → ℝ³} {ζ₀ : ℝ} {n : ℕ} {u₀ : ℝ³}
    (hu₀ : u₀ ≠ 0)
    (hR : (fun ζ ↦ cross3 (deriv X₀ ζ) (deriv (deriv X₀) ζ) - (ζ - ζ₀) ^ n • u₀) =O[𝓝[≠] ζ₀]
      fun ζ ↦ |ζ - ζ₀| ^ (n + 1))
    (hcont : ContinuousAt (deriv X₀) ζ₀) (hreg₀ : deriv X₀ ζ₀ ≠ 0) :
    Tendsto (principalNormal X₀) (nhdsWithin ζ₀ (Iio ζ₀))
      (𝓝 ((-1 : ℝ) ^ n • cross3 (‖u₀‖⁻¹ • u₀) (curveTangent X₀ ζ₀))) := by
  rw [← cross3_smul_left]
  exact (tendsto_cross3 (tendsto_curveBinormal_left hu₀ hR)
    ((continuousAt_curveTangent hcont hreg₀).tendsto.mono_left nhdsWithin_le_nhds)).congr'
    ((eventually_principalNormal_eq_cross3 hu₀ hR).filter_mono
      (nhdsWithin_mono ζ₀ fun _ h ↦ ne_of_lt h))

private lemma exists_tendsto_punctured_iff_even_of_limits {f : ℝ → ℝ³} {ζ₀ : ℝ} {n : ℕ} {w : ℝ³}
    (hw : w ≠ 0) (hR : Tendsto f (nhdsWithin ζ₀ (Ioi ζ₀)) (𝓝 w))
    (hL : Tendsto f (nhdsWithin ζ₀ (Iio ζ₀)) (𝓝 ((-1 : ℝ) ^ n • w))) :
    (∃ v : ℝ³, Tendsto f (𝓝[≠] ζ₀) (𝓝 v)) ↔ Even n := by
  constructor
  · rintro ⟨v, hv⟩
    have hvR := tendsto_nhds_unique (hv.mono_left (nhdsWithin_mono ζ₀ fun _ h ↦ ne_of_gt h)) hR
    have hvL := tendsto_nhds_unique (hv.mono_left (nhdsWithin_mono ζ₀ fun _ h ↦ ne_of_lt h)) hL
    have heq : ((-1 : ℝ) ^ n - 1) • w = 0 := by rw [sub_smul, one_smul, ← hvL, ← hvR, sub_self]
    exact (neg_one_pow_eq_one_iff_even (by norm_num)).mp
      (sub_eq_zero.mp ((smul_eq_zero.mp heq).resolve_right hw))
  · intro hn
    refine ⟨w, ?_⟩
    rw [show ({ζ₀}ᶜ : Set ℝ) = Iio ζ₀ ∪ Ioi ζ₀ from Iio_union_Ioi.symm, nhdsWithin_union]
    exact Tendsto.sup (by simpa [hn.neg_one_pow] using hL) hR

/-- **Binormal flip dichotomy**: the punctured limit of $B^F(\zeta)$ at an order-$n$ isolated
curvature zero exists if and only if $n$ is even. -/
theorem exists_tendsto_curveBinormal_punctured_iff_even {X₀ : ℝ → ℝ³} {ζ₀ : ℝ} {n : ℕ} {u₀ : ℝ³}
    (hu₀ : u₀ ≠ 0)
    (hR : (fun ζ ↦ cross3 (deriv X₀ ζ) (deriv (deriv X₀) ζ) - (ζ - ζ₀) ^ n • u₀) =O[𝓝[≠] ζ₀]
      fun ζ ↦ |ζ - ζ₀| ^ (n + 1)) :
    (∃ v : ℝ³, Tendsto (curveBinormal X₀) (𝓝[≠] ζ₀) (𝓝 v)) ↔ Even n :=
  exists_tendsto_punctured_iff_even_of_limits
    (smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hu₀)) hu₀)
    (tendsto_curveBinormal_right hu₀ hR) (tendsto_curveBinormal_left hu₀ hR)

/-- **Principal-normal flip dichotomy**: assuming $X_0'$ is continuous and nonvanishing at
$\zeta_0$, the punctured limit of $N^F(\zeta)$ exists if and only if $n$ is even. -/
theorem exists_tendsto_principalNormal_punctured_iff_even {X₀ : ℝ → ℝ³} {ζ₀ : ℝ} {n : ℕ}
    {u₀ : ℝ³} (hu₀ : u₀ ≠ 0)
    (hR : (fun ζ ↦ cross3 (deriv X₀ ζ) (deriv (deriv X₀) ζ) - (ζ - ζ₀) ^ n • u₀) =O[𝓝[≠] ζ₀]
      fun ζ ↦ |ζ - ζ₀| ^ (n + 1))
    (hcont : ContinuousAt (deriv X₀) ζ₀) (hreg₀ : deriv X₀ ζ₀ ≠ 0) :
    (∃ v : ℝ³, Tendsto (principalNormal X₀) (𝓝[≠] ζ₀) (𝓝 v)) ↔ Even n :=
  exists_tendsto_punctured_iff_even_of_limits
    (by rw [← norm_ne_zero_iff, norm_cross3_unit_u₀_curveTangent hu₀ hR hcont hreg₀]
        exact one_ne_zero)
    (tendsto_principalNormal_right hu₀ hR hcont hreg₀)
    (tendsto_principalNormal_left hu₀ hR hcont hreg₀)

/-- When $n$ is even, updating $B^F(\zeta_0)$ to $\|u_0\|^{-1} u_0$ is continuous at
$\zeta_0$. -/
theorem continuousAt_update_curveBinormal_of_even {X₀ : ℝ → ℝ³} {ζ₀ : ℝ} {n : ℕ} {u₀ : ℝ³}
    (hu₀ : u₀ ≠ 0)
    (hR : (fun ζ ↦ cross3 (deriv X₀ ζ) (deriv (deriv X₀) ζ) - (ζ - ζ₀) ^ n • u₀) =O[𝓝[≠] ζ₀]
      fun ζ ↦ |ζ - ζ₀| ^ (n + 1))
    (hn : Even n) :
    ContinuousAt (Function.update (curveBinormal X₀) ζ₀ (‖u₀‖⁻¹ • u₀)) ζ₀ := by
  have ht : Tendsto (curveBinormal X₀) (𝓝[≠] ζ₀) (𝓝 (‖u₀‖⁻¹ • u₀)) := by
    rw [show ({ζ₀}ᶜ : Set ℝ) = Iio ζ₀ ∪ Ioi ζ₀ from Iio_union_Ioi.symm, nhdsWithin_union]
    exact Tendsto.sup (by simpa [hn.neg_one_pow] using tendsto_curveBinormal_left hu₀ hR)
      (tendsto_curveBinormal_right hu₀ hR)
  rw [← continuousWithinAt_compl_self]
  simpa [ContinuousWithinAt] using ht.congr'
    (by filter_upwards [eventually_mem_nhdsWithin] with ζ hζ; rw [Function.update_of_ne hζ])

private lemma tendsto_punctured_of_continuousAt_update {f : ℝ → ℝ³} {ζ₀ : ℝ} {v : ℝ³}
    (hc : ContinuousAt (Function.update f ζ₀ v) ζ₀) : Tendsto f (𝓝[≠] ζ₀) (𝓝 v) :=
  (by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds :
    Tendsto (Function.update f ζ₀ v) (𝓝[≠] ζ₀) (𝓝 v)).congr'
    (by filter_upwards [eventually_mem_nhdsWithin] with ζ hζ; exact Function.update_of_ne hζ v f)

/-- When $n$ is odd, no value at $\zeta_0$ makes the binormal continuous at $\zeta_0$. -/
theorem not_continuousAt_update_curveBinormal_of_odd {X₀ : ℝ → ℝ³} {ζ₀ : ℝ} {n : ℕ} {u₀ : ℝ³}
    (hu₀ : u₀ ≠ 0)
    (hR : (fun ζ ↦ cross3 (deriv X₀ ζ) (deriv (deriv X₀) ζ) - (ζ - ζ₀) ^ n • u₀) =O[𝓝[≠] ζ₀]
      fun ζ ↦ |ζ - ζ₀| ^ (n + 1))
    (hn : Odd n) (v : ℝ³) : ¬ ContinuousAt (Function.update (curveBinormal X₀) ζ₀ v) ζ₀ :=
  fun hc ↦ (Nat.not_even_iff_odd.mpr hn)
    ((exists_tendsto_curveBinormal_punctured_iff_even hu₀ hR).mp
      ⟨v, tendsto_punctured_of_continuousAt_update hc⟩)

/-- When $n$ is odd, no value at $\zeta_0$ makes the principal normal continuous at $\zeta_0$. -/
theorem not_continuousAt_update_principalNormal_of_odd {X₀ : ℝ → ℝ³} {ζ₀ : ℝ} {n : ℕ} {u₀ : ℝ³}
    (hu₀ : u₀ ≠ 0)
    (hR : (fun ζ ↦ cross3 (deriv X₀ ζ) (deriv (deriv X₀) ζ) - (ζ - ζ₀) ^ n • u₀) =O[𝓝[≠] ζ₀]
      fun ζ ↦ |ζ - ζ₀| ^ (n + 1))
    (hcont : ContinuousAt (deriv X₀) ζ₀) (hreg₀ : deriv X₀ ζ₀ ≠ 0) (hn : Odd n) (v : ℝ³) :
    ¬ ContinuousAt (Function.update (principalNormal X₀) ζ₀ v) ζ₀ :=
  fun hc ↦ (Nat.not_even_iff_odd.mpr hn)
    ((exists_tendsto_principalNormal_punctured_iff_even hu₀ hR hcont hreg₀).mp
      ⟨v, tendsto_punctured_of_continuousAt_update hc⟩)

end IsolatedCurvatureZeroFlips

section PlanarExamples

/-- The planar cubic curve $X_0(\zeta) = (\zeta, \zeta^3, 0)$ (order-$1$ flip at $\zeta = 0$). -/
def cubicPlaneCurve (ζ : ℝ) : ℝ³ := toLp 2 ![ζ, ζ ^ 3, 0]

/-- Definitional unfolding of `cubicPlaneCurve`. -/
lemma cubicPlaneCurve_def (ζ : ℝ) : cubicPlaneCurve ζ = toLp 2 ![ζ, ζ ^ 3, 0] := by rfl

/-- First coordinate of `cubicPlaneCurve`. -/
@[simp] lemma cubicPlaneCurve_apply_zero (ζ : ℝ) : (cubicPlaneCurve ζ).ofLp 0 = ζ := by rfl

/-- Second coordinate of `cubicPlaneCurve`. -/
@[simp] lemma cubicPlaneCurve_apply_one (ζ : ℝ) : (cubicPlaneCurve ζ).ofLp 1 = ζ ^ 3 := by rfl

/-- Third coordinate of `cubicPlaneCurve`. -/
@[simp] lemma cubicPlaneCurve_apply_two (ζ : ℝ) : (cubicPlaneCurve ζ).ofLp 2 = 0 := by rfl

/-- The planar quartic curve $X_0(\zeta) = (\zeta, \zeta^4, 0)$ (order-$2$ continuous case). -/
def quarticPlaneCurve (ζ : ℝ) : ℝ³ := toLp 2 ![ζ, ζ ^ 4, 0]

/-- Definitional unfolding of `quarticPlaneCurve`. -/
lemma quarticPlaneCurve_def (ζ : ℝ) : quarticPlaneCurve ζ = toLp 2 ![ζ, ζ ^ 4, 0] := by rfl

/-- First coordinate of `quarticPlaneCurve`. -/
@[simp] lemma quarticPlaneCurve_apply_zero (ζ : ℝ) : (quarticPlaneCurve ζ).ofLp 0 = ζ := by rfl

/-- Second coordinate of `quarticPlaneCurve`. -/
@[simp] lemma quarticPlaneCurve_apply_one (ζ : ℝ) : (quarticPlaneCurve ζ).ofLp 1 = ζ ^ 4 := by rfl

/-- Third coordinate of `quarticPlaneCurve`. -/
@[simp] lemma quarticPlaneCurve_apply_two (ζ : ℝ) : (quarticPlaneCurve ζ).ofLp 2 = 0 := by rfl

private lemma cubicPlaneCurve_eq : cubicPlaneCurve = fun s ↦ toLp 2 ![s, s ^ 3, 0] :=
  funext cubicPlaneCurve_def

private lemma quarticPlaneCurve_eq : quarticPlaneCurve = fun s ↦ toLp 2 ![s, s ^ 4, 0] :=
  funext quarticPlaneCurve_def

private lemma hasDerivAt_planeMonomial (k : ℕ) (ζ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (toLp 2 ![s, s ^ k, 0] : ℝ³))
      (toLp 2 ![1, (k : ℝ) * ζ ^ (k - 1), 0]) ζ := by
  rw [hasDerivAt_euclidean_iff]; intro i; fin_cases i
  · simpa using hasDerivAt_id' (x := ζ)
  · simpa using hasDerivAt_pow k ζ
  · simpa using hasDerivAt_const ζ (0 : ℝ)

private lemma hasDerivAt_deriv_planeMonomial (k : ℕ) (ζ : ℝ) :
    HasDerivAt (deriv fun s : ℝ ↦ (toLp 2 ![s, s ^ k, 0] : ℝ³))
      (toLp 2 ![0, (k : ℝ) * ((k - 1 : ℕ) : ℝ) * ζ ^ (k - 2), 0]) ζ := by
  have hf : (deriv fun s : ℝ ↦ (toLp 2 ![s, s ^ k, 0] : ℝ³)) =
      fun s ↦ toLp 2 ![1, (k : ℝ) * s ^ (k - 1), 0] :=
    funext fun s ↦ (hasDerivAt_planeMonomial k s).deriv
  rw [hf, hasDerivAt_euclidean_iff]; intro i; fin_cases i
  · simpa using hasDerivAt_const ζ (1 : ℝ)
  · refine ((HasDerivAt.const_mul (k : ℝ) (hasDerivAt_pow (k - 1) ζ))).congr_deriv ?_
    simp [mul_assoc, Nat.sub_sub]
  · simpa using hasDerivAt_const ζ (0 : ℝ)

private lemma deriv_planeMonomial_ne_zero (k : ℕ) (ζ : ℝ) :
    deriv (fun s : ℝ ↦ (toLp 2 ![s, s ^ k, 0] : ℝ³)) ζ ≠ 0 := fun h0 ↦ by
  have h := congrArg (fun v : ℝ³ ↦ v.ofLp 0) h0
  rw [(hasDerivAt_planeMonomial k ζ).deriv] at h; simp at h

private lemma cross3_deriv_planeMonomial (k : ℕ) (ζ : ℝ) :
    cross3 (deriv (fun s : ℝ ↦ (toLp 2 ![s, s ^ k, 0] : ℝ³)) ζ)
      (deriv (deriv fun s : ℝ ↦ (toLp 2 ![s, s ^ k, 0] : ℝ³)) ζ) =
      ((k : ℝ) * ((k - 1 : ℕ) : ℝ) * ζ ^ (k - 2)) • toLp 2 ![0, 0, 1] := by
  rw [(hasDerivAt_planeMonomial k ζ).deriv, (hasDerivAt_deriv_planeMonomial k ζ).deriv]
  ext i; fin_cases i <;> simp [cross3_apply_zero, cross3_apply_one, cross3_apply_two]

private lemma frenetCurvature_planeMonomial_zero (k : ℕ) (hk : 3 ≤ k) :
    frenetCurvature (fun s : ℝ ↦ (toLp 2 ![s, s ^ k, 0] : ℝ³)) 0 = 0 := by
  rw [frenetCurvature_eq_zero_iff_cross3_eq_zero (deriv_planeMonomial_ne_zero k 0),
    cross3_deriv_planeMonomial, zero_pow (by omega)]; simp

private lemma frenetCurvature_planeMonomial_pos (k : ℕ) (hk : 2 ≤ k) {ζ : ℝ} (hζ : ζ ≠ 0) :
    0 < frenetCurvature (fun s : ℝ ↦ (toLp 2 ![s, s ^ k, 0] : ℝ³)) ζ := by
  refine frenetCurvature_pos_of_cross3_ne_zero ?_
  rw [cross3_deriv_planeMonomial]
  exact smul_ne_zero (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    (Nat.cast_ne_zero.mpr (by omega))) (pow_ne_zero _ hζ))
    fun h0 ↦ by simpa using congrArg (fun v : ℝ³ ↦ v.ofLp 2) h0

private lemma unit_toLp_ez_six :
    ‖(toLp 2 ![0, 0, 6] : ℝ³)‖⁻¹ • (toLp 2 ![0, 0, 6] : ℝ³) = toLp 2 ![0, 0, 1] := by
  have hnorm : ‖(toLp 2 ![0, 0, 6] : ℝ³)‖ = 6 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]
  rw [hnorm]; ext i; fin_cases i <;> simp

private lemma cross3_ez_ex :
    cross3 (toLp 2 ![0, 0, 1]) (toLp 2 ![1, 0, 0]) = toLp 2 ![0, 1, 0] := by
  ext i; fin_cases i <;> simp [cross3_apply_zero, cross3_apply_one, cross3_apply_two]

private lemma curveTangent_planeMonomial_zero (k : ℕ) (hk : 2 ≤ k) :
    curveTangent (fun s : ℝ ↦ (toLp 2 ![s, s ^ k, 0] : ℝ³)) 0 = toLp 2 ![1, 0, 0] := by
  rw [curveTangent_def, (hasDerivAt_planeMonomial k 0).deriv]
  have h0 : (0 : ℝ) ^ (k - 1) = 0 := zero_pow (by omega)
  have hn : ‖(toLp 2 ![1, (k : ℝ) * (0 : ℝ) ^ (k - 1), 0] : ℝ³)‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three, h0]
  rw [hn, inv_one, one_smul]; ext i; fin_cases i <;> simp [h0]

/-- Derivative formula $X_0'(\zeta) = (1, 3\zeta^2, 0)$ for `cubicPlaneCurve`. -/
theorem deriv_cubicPlaneCurve (ζ : ℝ) : deriv cubicPlaneCurve ζ = toLp 2 ![1, 3 * ζ ^ 2, 0] := by
  rw [cubicPlaneCurve_eq]; simpa using (hasDerivAt_planeMonomial 3 ζ).deriv

/-- `cubicPlaneCurve` is everywhere regular ($X_0'(\zeta) \neq 0$). -/
theorem deriv_cubicPlaneCurve_ne_zero (ζ : ℝ) : deriv cubicPlaneCurve ζ ≠ 0 := by
  rw [cubicPlaneCurve_eq]; exact deriv_planeMonomial_ne_zero 3 ζ

/-- Second derivative formula $X_0''(\zeta) = (0, 6\zeta, 0)$ for `cubicPlaneCurve`. -/
theorem deriv_deriv_cubicPlaneCurve (ζ : ℝ) :
    deriv (deriv cubicPlaneCurve) ζ = toLp 2 ![0, 6 * ζ, 0] := by
  rw [cubicPlaneCurve_eq]; exact (hasDerivAt_deriv_planeMonomial 3 ζ).deriv.trans (by norm_num)

/-- Cross product $X_0'(\zeta) \times X_0''(\zeta) = 6\zeta \, e_z$ for `cubicPlaneCurve`. -/
theorem cross3_deriv_cubicPlaneCurve (ζ : ℝ) :
    cross3 (deriv cubicPlaneCurve ζ) (deriv (deriv cubicPlaneCurve) ζ) =
      (6 * ζ) • toLp 2 ![0, 0, 1] := by
  rw [cubicPlaneCurve_eq, cross3_deriv_planeMonomial]; norm_num

/-- `cubicPlaneCurve` has vanishing Frenet curvature at $\zeta = 0$. -/
theorem frenetCurvature_cubicPlaneCurve_zero : frenetCurvature cubicPlaneCurve 0 = 0 := by
  rw [cubicPlaneCurve_eq]; exact frenetCurvature_planeMonomial_zero 3 (by norm_num)

/-- `cubicPlaneCurve` has strictly positive Frenet curvature for all $\zeta \neq 0$. -/
theorem frenetCurvature_cubicPlaneCurve_pos {ζ : ℝ} (hζ : ζ ≠ 0) :
    0 < frenetCurvature cubicPlaneCurve ζ := by
  rw [cubicPlaneCurve_eq]; exact frenetCurvature_planeMonomial_pos 3 (by norm_num) hζ

private lemma cubicPlaneCurve_asymptotic_setup :
    let u₀ : ℝ³ := toLp 2 ![0, 0, 6]
    u₀ ≠ 0 ∧
      (fun ζ ↦ cross3 (deriv cubicPlaneCurve ζ) (deriv (deriv cubicPlaneCurve) ζ) -
          (ζ - 0) ^ 1 • u₀) =O[𝓝[≠] (0 : ℝ)] fun ζ ↦ |ζ - 0| ^ (1 + 1) := by
  refine ⟨fun h0 ↦ by simpa using congrArg (fun v : ℝ³ ↦ v.ofLp 2) h0, ?_⟩
  have hzero : (fun ζ ↦ cross3 (deriv cubicPlaneCurve ζ) (deriv (deriv cubicPlaneCurve) ζ) -
      (ζ - 0) ^ 1 • (toLp 2 ![0, 0, 6] : ℝ³)) = fun _ ↦ 0 := by
    ext ζ i; rw [cross3_deriv_cubicPlaneCurve]; fin_cases i <;> simp; ring
  rw [hzero]; exact Asymptotics.isBigO_zero _ _

/-- Right-hand binormal limit of `cubicPlaneCurve`: $B^F(\zeta) \to e_z$ as $\zeta \to 0^+$. -/
theorem tendsto_curveBinormal_cubicPlaneCurve_right :
    Tendsto (curveBinormal cubicPlaneCurve) (nhdsWithin 0 (Ioi 0))
      (𝓝 (toLp 2 ![0, 0, 1])) := by
  rcases cubicPlaneCurve_asymptotic_setup with ⟨hu₀, hR⟩
  simpa [unit_toLp_ez_six] using tendsto_curveBinormal_right hu₀ hR

/-- Left-hand binormal limit of `cubicPlaneCurve`: $B^F(\zeta) \to -e_z$ as $\zeta \to 0^-$. -/
theorem tendsto_curveBinormal_cubicPlaneCurve_left :
    Tendsto (curveBinormal cubicPlaneCurve) (nhdsWithin 0 (Iio 0))
      (𝓝 (-toLp 2 ![0, 0, 1])) := by
  rcases cubicPlaneCurve_asymptotic_setup with ⟨hu₀, hR⟩
  simpa [unit_toLp_ez_six] using tendsto_curveBinormal_left hu₀ hR

/-- The binormal of `cubicPlaneCurve` has no punctured limit at $\zeta = 0$. -/
theorem not_exists_tendsto_curveBinormal_cubicPlaneCurve_punctured :
    ¬ ∃ v : ℝ³, Tendsto (curveBinormal cubicPlaneCurve) (𝓝[≠] (0 : ℝ)) (𝓝 v) := by
  rcases cubicPlaneCurve_asymptotic_setup with ⟨hu₀, hR⟩
  rw [exists_tendsto_curveBinormal_punctured_iff_even hu₀ hR]; decide

/-- The binormal of `cubicPlaneCurve` is discontinuous at $\zeta = 0$. -/
theorem not_continuousAt_curveBinormal_cubicPlaneCurve :
    ¬ ContinuousAt (curveBinormal cubicPlaneCurve) 0 := fun hcont ↦
  not_exists_tendsto_curveBinormal_cubicPlaneCurve_punctured
    ⟨curveBinormal cubicPlaneCurve 0, hcont.tendsto.mono_left nhdsWithin_le_nhds⟩

/-- Right-hand principal-normal limit of `cubicPlaneCurve`: $N^F(\zeta) \to e_y$. -/
theorem tendsto_principalNormal_cubicPlaneCurve_right :
    Tendsto (principalNormal cubicPlaneCurve) (nhdsWithin 0 (Ioi 0))
      (𝓝 (toLp 2 ![0, 1, 0])) := by
  rcases cubicPlaneCurve_asymptotic_setup with ⟨hu₀, hR⟩
  have hT0 : curveTangent cubicPlaneCurve 0 = toLp 2 ![1, 0, 0] := by
    rw [cubicPlaneCurve_eq]; exact curveTangent_planeMonomial_zero 3 (by norm_num)
  have hd : ContinuousAt (deriv cubicPlaneCurve) 0 := by
    rw [cubicPlaneCurve_eq]; exact (hasDerivAt_deriv_planeMonomial 3 0).continuousAt
  simpa [unit_toLp_ez_six, hT0, cross3_ez_ex] using
    tendsto_principalNormal_right hu₀ hR hd (deriv_cubicPlaneCurve_ne_zero 0)

/-- Left-hand principal-normal limit of `cubicPlaneCurve`: $N^F(\zeta) \to -e_y$. -/
theorem tendsto_principalNormal_cubicPlaneCurve_left :
    Tendsto (principalNormal cubicPlaneCurve) (nhdsWithin 0 (Iio 0))
      (𝓝 (-toLp 2 ![0, 1, 0])) := by
  rcases cubicPlaneCurve_asymptotic_setup with ⟨hu₀, hR⟩
  have hT0 : curveTangent cubicPlaneCurve 0 = toLp 2 ![1, 0, 0] := by
    rw [cubicPlaneCurve_eq]; exact curveTangent_planeMonomial_zero 3 (by norm_num)
  have hd : ContinuousAt (deriv cubicPlaneCurve) 0 := by
    rw [cubicPlaneCurve_eq]; exact (hasDerivAt_deriv_planeMonomial 3 0).continuousAt
  simpa [unit_toLp_ez_six, hT0, cross3_ez_ex] using
    tendsto_principalNormal_left hu₀ hR hd (deriv_cubicPlaneCurve_ne_zero 0)

/-- The principal normal of `cubicPlaneCurve` has no punctured limit at $\zeta = 0$. -/
theorem not_exists_tendsto_principalNormal_cubicPlaneCurve_punctured :
    ¬ ∃ v : ℝ³, Tendsto (principalNormal cubicPlaneCurve) (𝓝[≠] (0 : ℝ)) (𝓝 v) := by
  rcases cubicPlaneCurve_asymptotic_setup with ⟨hu₀, hR⟩
  have hd : ContinuousAt (deriv cubicPlaneCurve) 0 := by
    rw [cubicPlaneCurve_eq]; exact (hasDerivAt_deriv_planeMonomial 3 0).continuousAt
  rw [exists_tendsto_principalNormal_punctured_iff_even hu₀ hR hd
    (deriv_cubicPlaneCurve_ne_zero 0)]; decide

/-- Derivative formula $X_0'(\zeta) = (1, 4\zeta^3, 0)$ for `quarticPlaneCurve`. -/
theorem deriv_quarticPlaneCurve (ζ : ℝ) :
    deriv quarticPlaneCurve ζ = toLp 2 ![1, 4 * ζ ^ 3, 0] := by
  rw [quarticPlaneCurve_eq]; simpa using (hasDerivAt_planeMonomial 4 ζ).deriv

/-- `quarticPlaneCurve` is everywhere regular ($X_0'(\zeta) \neq 0$). -/
theorem deriv_quarticPlaneCurve_ne_zero (ζ : ℝ) : deriv quarticPlaneCurve ζ ≠ 0 := by
  rw [quarticPlaneCurve_eq]; exact deriv_planeMonomial_ne_zero 4 ζ

/-- Second derivative formula $X_0''(\zeta) = (0, 12\zeta^2, 0)$ for `quarticPlaneCurve`. -/
theorem deriv_deriv_quarticPlaneCurve (ζ : ℝ) :
    deriv (deriv quarticPlaneCurve) ζ = toLp 2 ![0, 12 * ζ ^ 2, 0] := by
  rw [quarticPlaneCurve_eq]; exact (hasDerivAt_deriv_planeMonomial 4 ζ).deriv.trans (by norm_num)

/-- Cross product $X_0'(\zeta) \times X_0''(\zeta) = 12\zeta^2 \, e_z$ for `quarticPlaneCurve`. -/
theorem cross3_deriv_quarticPlaneCurve (ζ : ℝ) :
    cross3 (deriv quarticPlaneCurve ζ) (deriv (deriv quarticPlaneCurve) ζ) =
      (12 * ζ ^ 2) • toLp 2 ![0, 0, 1] := by
  rw [quarticPlaneCurve_eq, cross3_deriv_planeMonomial]; norm_num

/-- `quarticPlaneCurve` has vanishing Frenet curvature at $\zeta = 0$. -/
theorem frenetCurvature_quarticPlaneCurve_zero : frenetCurvature quarticPlaneCurve 0 = 0 := by
  rw [quarticPlaneCurve_eq]; exact frenetCurvature_planeMonomial_zero 4 (by norm_num)

/-- `quarticPlaneCurve` has strictly positive Frenet curvature for all $\zeta \neq 0$. -/
theorem frenetCurvature_quarticPlaneCurve_pos {ζ : ℝ} (hζ : ζ ≠ 0) :
    0 < frenetCurvature quarticPlaneCurve ζ := by
  rw [quarticPlaneCurve_eq]; exact frenetCurvature_planeMonomial_pos 4 (by norm_num) hζ

/-- For $\zeta \neq 0$, the binormal of `quarticPlaneCurve` is constant equal to $e_z$. -/
theorem curveBinormal_quarticPlaneCurve_of_ne_zero {ζ : ℝ} (hζ : ζ ≠ 0) :
    curveBinormal quarticPlaneCurve ζ = toLp 2 ![0, 0, 1] := by
  rw [curveBinormal_eq_crossProduct_deriv, ← cross3_def, cross3_deriv_quarticPlaneCurve]
  have hez : ‖(toLp 2 ![0, 0, 1] : ℝ³)‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]
  have hc : 0 < 12 * ζ ^ 2 := by positivity
  rw [norm_smul, hez, mul_one, Real.norm_eq_abs, abs_of_pos hc, smul_smul,
    inv_mul_cancel₀ hc.ne', one_smul]

/-- Punctured binormal limit of `quarticPlaneCurve` at $\zeta = 0$ equals $e_z$. -/
theorem tendsto_curveBinormal_quarticPlaneCurve_punctured :
    Tendsto (curveBinormal quarticPlaneCurve) (𝓝[≠] (0 : ℝ)) (𝓝 (toLp 2 ![0, 0, 1])) :=
  tendsto_const_nhds.congr' (by
    filter_upwards [eventually_mem_nhdsWithin] with ζ hζ
    exact (curveBinormal_quarticPlaneCurve_of_ne_zero hζ).symm)

/-- Updating the binormal of `quarticPlaneCurve` at $0$ to $e_z$ extends it continuously. -/
theorem continuous_update_curveBinormal_quarticPlaneCurve :
    Continuous (Function.update (curveBinormal quarticPlaneCurve) 0 (toLp 2 ![0, 0, 1])) := by
  have heq : Function.update (curveBinormal quarticPlaneCurve) 0 (toLp 2 ![0, 0, 1]) =
      fun _ ↦ toLp 2 ![0, 0, 1] := by
    ext ζ i
    by_cases hζ : ζ = 0
    · subst hζ; simp
    · rw [Function.update_of_ne hζ, curveBinormal_quarticPlaneCurve_of_ne_zero hζ]
  rw [heq]; exact continuous_const

/-- Updating the principal normal of `quarticPlaneCurve` at $0$ to $e_y$ extends it
continuously. -/
theorem continuous_update_principalNormal_quarticPlaneCurve :
    Continuous (Function.update (principalNormal quarticPlaneCurve) 0 (toLp 2 ![0, 1, 0])) := by
  have heq : Function.update (principalNormal quarticPlaneCurve) 0 (toLp 2 ![0, 1, 0]) =
      fun ζ ↦ cross3 (toLp 2 ![0, 0, 1]) (curveTangent quarticPlaneCurve ζ) := by
    ext ζ i
    by_cases hζ : ζ = 0
    · subst hζ
      have hT0 : curveTangent quarticPlaneCurve 0 = toLp 2 ![1, 0, 0] := by
        rw [quarticPlaneCurve_eq]; exact curveTangent_planeMonomial_zero 4 (by norm_num)
      simp [hT0, cross3_ez_ex]
    · have hW : cross3 (deriv quarticPlaneCurve ζ) (deriv (deriv quarticPlaneCurve) ζ) ≠ 0 := by
        rw [cross3_deriv_quarticPlaneCurve]
        exact smul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hζ))
          fun h0 ↦ by simpa using congrArg (fun v : ℝ³ ↦ v.ofLp 2) h0
      rw [Function.update_of_ne hζ, principalNormal_eq_of_cross3_ne_zero hW,
        curveBinormal_quarticPlaneCurve_of_ne_zero hζ]
  rw [heq]
  have hcont_d : Continuous (deriv quarticPlaneCurve) := by
    rw [quarticPlaneCurve_eq]
    exact continuous_iff_continuousAt.mpr (hasDerivAt_deriv_planeMonomial 4 · |>.continuousAt)
  have hcont_T : Continuous (curveTangent quarticPlaneCurve) := by
    rw [show curveTangent quarticPlaneCurve = fun ζ ↦
        ‖deriv quarticPlaneCurve ζ‖⁻¹ • deriv quarticPlaneCurve ζ from
      funext fun ζ ↦ curveTangent_def quarticPlaneCurve ζ]
    exact ((continuous_norm.comp hcont_d).inv₀
      (fun ζ ↦ norm_ne_zero_iff.mpr (deriv_quarticPlaneCurve_ne_zero ζ))).smul hcont_d
  exact continuous_cross3.comp (continuous_const.prodMk hcont_T)

end PlanarExamples

section FrenetJacobianCurvatureRadius

/-- Leading Frenet Jacobian coefficient:
$\mathcal{J}_0 = X_0'(\zeta) \cdot (N^F(\zeta) \times B^F(\zeta)) = \|X_0'(\zeta)\|$. -/
theorem tripleProduct3_deriv_principalNormal_curveBinormal {X₀ : ℝ → ℝ³} {ζ : ℝ}
    (hκ : 0 < frenetCurvature X₀ ζ) :
    tripleProduct3 (deriv X₀ ζ) (principalNormal X₀ ζ) (curveBinormal X₀ ζ) = ‖deriv X₀ ζ‖ := by
  rcases frenetCurvature_pos_iff.mp hκ with ⟨hreg, hacc⟩
  have hdx : deriv X₀ ζ = ‖deriv X₀ ζ‖ • curveTangent X₀ ζ := by
    rw [curveTangent_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hreg), one_smul]
  nth_rw 1 [hdx]
  rw [tripleProduct3_smul_left,
    (isRightHandedFrame3_frenetFrame hreg hacc).tripleProduct3_eq_one, mul_one]

/-- First transverse Frenet Jacobian coefficient:
$\mathcal{J}_1 = (N^F)'(\zeta) \cdot (N^F(\zeta) \times B^F(\zeta)) =
-\|X_0'(\zeta)\| \kappa(\zeta)$. -/
theorem tripleProduct3_deriv_principalNormal_self_curveBinormal {X₀ : ℝ → ℝ³} {ζ : ℝ}
    (hγ : ContDiffAt ℝ 3 X₀ ζ) (hκ : 0 < frenetCurvature X₀ ζ) :
    tripleProduct3 (deriv (principalNormal X₀) ζ) (principalNormal X₀ ζ) (curveBinormal X₀ ζ) =
      -(‖deriv X₀ ζ‖ * frenetCurvature X₀ ζ) := by
  rcases frenetCurvature_pos_iff.mp hκ with ⟨hreg, hacc⟩
  rcases frenet_serret_equations hγ hreg hacc with ⟨_, hN, _⟩
  rw [hN, tripleProduct3_add_left, tripleProduct3_smul_left, tripleProduct3_smul_left,
    (isRightHandedFrame3_frenetFrame hreg hacc).tripleProduct3_eq_one,
    tripleProduct3_self_outer, mul_one, mul_zero, add_zero]

/-- Second transverse Frenet Jacobian coefficient:
$\mathcal{J}_2 = (B^F)'(\zeta) \cdot (N^F(\zeta) \times B^F(\zeta)) = 0$. -/
theorem tripleProduct3_deriv_curveBinormal_principalNormal_self {X₀ : ℝ → ℝ³} {ζ : ℝ}
    (hγ : ContDiffAt ℝ 3 X₀ ζ) (hκ : 0 < frenetCurvature X₀ ζ) :
    tripleProduct3 (deriv (curveBinormal X₀) ζ) (principalNormal X₀ ζ) (curveBinormal X₀ ζ) =
      0 := by
  rcases frenetCurvature_pos_iff.mp hκ with ⟨hreg, hacc⟩
  rcases frenet_serret_equations hγ hreg hacc with ⟨_, _, hB⟩
  rw [hB, tripleProduct3_smul_left, tripleProduct3_self_left, mul_zero]

/-- **Frenet curvature-radius distance identity**:
$\mathcal{J}_0 / \sqrt{\mathcal{J}_1^2 + \mathcal{J}_2^2} = 1 / \kappa(\zeta)$. -/
theorem frenetJacobianRadius_eq_inv_curvature {X₀ : ℝ → ℝ³} {ζ : ℝ}
    (hγ : ContDiffAt ℝ 3 X₀ ζ) (hκ : 0 < frenetCurvature X₀ ζ) :
    let J₀ := tripleProduct3 (deriv X₀ ζ) (principalNormal X₀ ζ) (curveBinormal X₀ ζ)
    let J₁ := tripleProduct3 (deriv (principalNormal X₀) ζ) (principalNormal X₀ ζ)
      (curveBinormal X₀ ζ)
    let J₂ := tripleProduct3 (deriv (curveBinormal X₀) ζ) (principalNormal X₀ ζ)
      (curveBinormal X₀ ζ)
    J₀ / √(J₁ ^ 2 + J₂ ^ 2) = (frenetCurvature X₀ ζ)⁻¹ := by
  rcases frenetCurvature_pos_iff.mp hκ with ⟨hreg, _⟩
  have hn0 : 0 < ‖deriv X₀ ζ‖ := norm_pos_iff.mpr hreg
  have hprod_pos : 0 ≤ ‖deriv X₀ ζ‖ * frenetCurvature X₀ ζ := mul_nonneg hn0.le hκ.le
  dsimp only
  rw [tripleProduct3_deriv_principalNormal_curveBinormal hκ,
    tripleProduct3_deriv_principalNormal_self_curveBinormal hγ hκ,
    tripleProduct3_deriv_curveBinormal_principalNormal_self hγ hκ,
    zero_pow two_ne_zero, add_zero, neg_sq, Real.sqrt_sq hprod_pos]
  field_simp [hn0.ne', hκ.ne']

/-- A $C^3$ curve $X_0$ with everywhere positive curvature defines a `GFrame` via its Frenet
frame $(X_0, N^F, B^F)$. -/
noncomputable def frenetGFrame (X₀ : ℝ → ℝ³) (hγ : ContDiff ℝ 3 X₀)
    (hκ : ∀ ζ : ℝ, 0 < frenetCurvature X₀ ζ) : GFrame where
  axis := X₀
  normal := principalNormal X₀
  binormal := curveBinormal X₀
  differentiable_axis := hγ.differentiable (by norm_num)
  differentiable_normal ζ := by
    rcases frenetCurvature_pos_iff.mp (hκ ζ) with ⟨hreg, hacc⟩
    exact (hasDerivAt_principalNormal hγ.contDiffAt hreg hacc).differentiableAt
  differentiable_binormal ζ := by
    rcases frenetCurvature_pos_iff.mp (hκ ζ) with ⟨hreg, hacc⟩
    exact (hasDerivAt_curveBinormal hγ.contDiffAt hreg hacc).differentiableAt
  rightHanded ζ := by
    rw [tripleProduct3_deriv_principalNormal_curveBinormal (hκ ζ)]
    exact norm_pos_iff.mpr (frenetCurvature_pos_iff.mp (hκ ζ)).1

/-- Explicit Jacobian of a Frenet `GFrame`:
$\mathcal{J}_h(q^1, q^2, \zeta) = \|X_0'(\zeta)\| (1 - q^1 \kappa(\zeta))$. -/
theorem gFrameJacobian_frenetGFrame {X₀ : ℝ → ℝ³} (hγ : ContDiff ℝ 3 X₀)
    (hκ : ∀ ζ : ℝ, 0 < frenetCurvature X₀ ζ) (q : ℝ³) :
    gFrameJacobian (frenetGFrame X₀ hγ hκ) q =
      ‖deriv X₀ (q.ofLp 2)‖ * (1 - q.ofLp 0 * frenetCurvature X₀ (q.ofLp 2)) := by
  set ζ := q.ofLp 2
  rw [gFrameJacobian_def, gFrameTangentialVec_def]
  change tripleProduct3
    (deriv X₀ ζ + q.ofLp 0 • deriv (principalNormal X₀) ζ +
      q.ofLp 1 • deriv (curveBinormal X₀) ζ)
    (principalNormal X₀ ζ) (curveBinormal X₀ ζ) = _
  rw [tripleProduct3_add_left, tripleProduct3_add_left,
    tripleProduct3_smul_left, tripleProduct3_smul_left,
    tripleProduct3_deriv_principalNormal_curveBinormal (hκ ζ),
    tripleProduct3_deriv_principalNormal_self_curveBinormal hγ.contDiffAt (hκ ζ),
    tripleProduct3_deriv_curveBinormal_principalNormal_self hγ.contDiffAt (hκ ζ)]
  ring

/-- The Frenet `GFrame` Jacobian is strictly positive on $q^1 < 1 / \kappa(\zeta)$. -/
theorem gFrameJacobian_frenetGFrame_pos_iff {X₀ : ℝ → ℝ³} (hγ : ContDiff ℝ 3 X₀)
    (hκ : ∀ ζ : ℝ, 0 < frenetCurvature X₀ ζ) (q : ℝ³) :
    0 < gFrameJacobian (frenetGFrame X₀ hγ hκ) q ↔
      q.ofLp 0 < (frenetCurvature X₀ (q.ofLp 2))⁻¹ := by
  set ζ := q.ofLp 2
  have hn0 : 0 < ‖deriv X₀ ζ‖ := norm_pos_iff.mpr (frenetCurvature_pos_iff.mp (hκ ζ)).1
  rw [gFrameJacobian_frenetGFrame, mul_pos_iff_of_pos_left hn0, sub_pos, inv_eq_one_div,
    lt_div_iff₀ (hκ ζ)]

end FrenetJacobianCurvatureRadius

end Papers.arxiv_2410_17595
