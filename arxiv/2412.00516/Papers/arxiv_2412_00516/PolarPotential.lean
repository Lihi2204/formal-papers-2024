module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karol Bołbotowski, Guy Bouchitté,
   "Kantorovich-Rubinstein duality theory for the Hessian", arXiv:2412.00516 (v3),
   https://arxiv.org/abs/2412.00516. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2412_00516.TwoPointMeasures

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Polar Piecewise Cosine Angular Profile and Planar Polar Potential

Polar piecewise cosine profile $h(\theta)$, its $C^1$ angular derivative $h'(\theta)$, planar
quarter-turn rotation `rot90`, oriented polar angle `polarAngle`, and the Case (B) polar piecewise
cosine potential `polarPotential` for *Kantorovich-Rubinstein duality theory for the Hessian*
(`arXiv:2412.00516v3`) by Karol Bołbotowski and Guy Bouchitté, proved under standard Lean axioms.

## Source correspondence (`grillage_arxivV3.tex`)

* Subsection 4.3 Case (B) (lines 1575–1603), Eq. `(4.9)` `\label{eq:u_def}` and Eq. `(4.10)`
  `\label{eq:u_on_segments}`: `polarAlpha`, `polarBeta`, `hProfile`, `hProfileDeriv`,
  `contDiff_one_hProfile`, `rot90`, `polarComplex`, `polarAngle`, `polarPotential`,
  `polarPotential_ray_zero`, `polarPotential_ray_theta0`.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ContDiff ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_00516

/-! ### 1. Polar Piecewise Cosine Profile and Planar Polar Coordinates -/

section PolarProfile

/-- First sector frequency coefficient $\alpha = \pi / (2 \theta_0)$. -/
@[expose] noncomputable def polarAlpha (θ₀ : ℝ) : ℝ := Real.pi / (2 * θ₀)
/-- Second sector frequency coefficient $\beta = \alpha / (4\alpha - 1)$. -/
@[expose] noncomputable def polarBeta (θ₀ : ℝ) : ℝ := polarAlpha θ₀ / (4 * polarAlpha θ₀ - 1)

lemma polarAlpha_def (θ₀ : ℝ) : polarAlpha θ₀ = Real.pi / (2 * θ₀) := rfl
lemma polarBeta_def (θ₀ : ℝ) :
    polarBeta θ₀ = polarAlpha θ₀ / (4 * polarAlpha θ₀ - 1) := rfl

/-- $2\pi$-periodic piecewise cosine angular profile $h(\theta)$ on $\mathbb{R}$. -/
@[expose] noncomputable def hProfile (θ₀ θ : ℝ) : ℝ :=
  let θm := Int.fract (θ / (2 * Real.pi)) * (2 * Real.pi)
  if θm < θ₀ then Real.cos (2 * polarAlpha θ₀ * θm)
  else Real.cos (2 * polarBeta θ₀ * (2 * Real.pi - θm))

/-- Continuous $2\pi$-periodic angular derivative $h'(\theta)$ of `hProfile θ₀`. -/
@[expose] noncomputable def hProfileDeriv (θ₀ θ : ℝ) : ℝ :=
  let θm := Int.fract (θ / (2 * Real.pi)) * (2 * Real.pi)
  if θm < θ₀ then -2 * polarAlpha θ₀ * Real.sin (2 * polarAlpha θ₀ * θm)
  else 2 * polarBeta θ₀ * Real.sin (2 * polarBeta θ₀ * (2 * Real.pi - θm))

lemma polarAlpha_pos {θ₀ : ℝ} (hθ : θ₀ ∈ Set.Ioc 0 Real.pi) : 0 < polarAlpha θ₀ :=
  div_pos Real.pi_pos (mul_pos two_pos hθ.1)

lemma polarAlpha_ge_half {θ₀ : ℝ} (hθ : θ₀ ∈ Set.Ioc 0 Real.pi) : (1 / 2 : ℝ) ≤ polarAlpha θ₀ := by
  rw [polarAlpha_def, le_div_iff₀ (mul_pos two_pos hθ.1)]; linarith [hθ.2]

lemma polarBeta_eq_pi_div {θ₀ : ℝ} (hθ : θ₀ ∈ Set.Ioc 0 Real.pi) :
    polarBeta θ₀ = Real.pi / (2 * (2 * Real.pi - θ₀)) := by
  have h2 : 2 * Real.pi - θ₀ ≠ 0 := by linarith [hθ.2, Real.pi_pos]
  have h4 : 4 * polarAlpha θ₀ - 1 = (2 * Real.pi - θ₀) / θ₀ := by
    rw [polarAlpha_def]; field_simp [hθ.1.ne']; ring
  rw [polarBeta_def, h4, polarAlpha_def]; field_simp [hθ.1.ne', h2]

lemma polarBeta_pos {θ₀ : ℝ} (hθ : θ₀ ∈ Set.Ioc 0 Real.pi) : 0 < polarBeta θ₀ := by
  rw [polarBeta_eq_pi_div hθ]
  exact div_pos Real.pi_pos (mul_pos two_pos (by linarith [hθ.2, Real.pi_pos]))

lemma polarBeta_le_half {θ₀ : ℝ} (hθ : θ₀ ∈ Set.Ioc 0 Real.pi) : polarBeta θ₀ ≤ 1 / 2 := by
  rw [polarBeta_eq_pi_div hθ, div_le_iff₀ (mul_pos two_pos (by linarith [hθ.2, Real.pi_pos]))]
  linarith [hθ.2, Real.pi_pos]

lemma polarBeta_le_one {θ₀ : ℝ} (hθ : θ₀ ∈ Set.Ioc 0 Real.pi) : polarBeta θ₀ ≤ 1 :=
  (polarBeta_le_half hθ).trans (by norm_num)

lemma polarAlpha_le_one_iff {θ₀ : ℝ} (hθ : θ₀ ∈ Set.Ioc 0 Real.pi) :
    polarAlpha θ₀ ≤ 1 ↔ Real.pi / 2 ≤ θ₀ := by
  rw [polarAlpha_def, div_le_one (mul_pos two_pos hθ.1)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

lemma polarBeta_lt_polarAlpha {θ₀ : ℝ} (h0 : 0 < θ₀) (hπ : θ₀ < Real.pi) :
    polarBeta θ₀ < polarAlpha θ₀ :=
  (polarBeta_le_half ⟨h0, hπ.le⟩).trans_lt <| by
    rw [polarAlpha_def, lt_div_iff₀ (mul_pos two_pos h0)]; linarith

lemma polarBeta_eq_polarAlpha_iff {θ₀ : ℝ} (hθ : θ₀ ∈ Set.Ioc 0 Real.pi) :
    polarBeta θ₀ = polarAlpha θ₀ ↔ θ₀ = Real.pi := by
  refine ⟨fun heq ↦ by_contra fun hne ↦
    (polarBeta_lt_polarAlpha hθ.1 (lt_of_le_of_ne hθ.2 hne)).ne heq, fun h ↦ ?_⟩
  rw [h, polarBeta_eq_pi_div (h ▸ hθ), polarAlpha_def]; ring_nf

@[simp] lemma polarAlpha_pi_div_two : polarAlpha (Real.pi / 2) = 1 := by
  rw [polarAlpha_def, show 2 * (Real.pi / 2) = Real.pi by ring, div_self Real.pi_ne_zero]

@[simp] lemma polarBeta_pi_div_two : polarBeta (Real.pi / 2) = 1 / 3 := by
  rw [polarBeta_def, polarAlpha_pi_div_two]; norm_num

private lemma two_mul_alpha_mul_theta0 {θ₀ : ℝ} (h0 : θ₀ ≠ 0) :
    2 * polarAlpha θ₀ * θ₀ = Real.pi := by rw [polarAlpha_def]; field_simp [h0]

private lemma two_mul_beta_mul_compl {θ₀ : ℝ} (hθ : θ₀ ∈ Set.Ioc 0 Real.pi) :
    2 * polarBeta θ₀ * (2 * Real.pi - θ₀) = Real.pi := by
  rw [polarBeta_eq_pi_div hθ]
  field_simp [show 2 * Real.pi - θ₀ ≠ 0 by linarith [hθ.2, Real.pi_pos]]

private lemma mod2pi_add_two_pi (θ : ℝ) :
    Int.fract ((θ + 2 * Real.pi) / (2 * Real.pi)) * (2 * Real.pi) =
      Int.fract (θ / (2 * Real.pi)) * (2 * Real.pi) := by
  rw [add_div, div_self Real.two_pi_pos.ne', Int.fract_add_one]

private lemma mod2pi_eq_self {θ : ℝ} (h0 : 0 ≤ θ) (h2 : θ < 2 * Real.pi) :
    Int.fract (θ / (2 * Real.pi)) * (2 * Real.pi) = θ := by
  rw [Int.fract_eq_self.mpr ⟨div_nonneg h0 Real.two_pi_pos.le, (div_lt_one Real.two_pi_pos).mpr h2⟩,
    div_mul_cancel₀ _ Real.two_pi_pos.ne']

lemma hProfile_periodic (θ₀ : ℝ) : Function.Periodic (hProfile θ₀) (2 * Real.pi) :=
  fun θ ↦ by dsimp [hProfile]; rw [mod2pi_add_two_pi]

lemma hProfileDeriv_periodic (θ₀ : ℝ) :
    Function.Periodic (hProfileDeriv θ₀) (2 * Real.pi) :=
  fun θ ↦ by dsimp [hProfileDeriv]; rw [mod2pi_add_two_pi]

lemma hProfile_eq_cos_alpha {θ₀ θ : ℝ} (h0 : 0 ≤ θ) (hlt : θ < θ₀) (hπ : θ₀ ≤ Real.pi) :
    hProfile θ₀ θ = Real.cos (2 * polarAlpha θ₀ * θ) := by
  have h2 : θ < 2 * Real.pi := hlt.trans_le (hπ.trans (by linarith [Real.pi_pos]))
  dsimp [hProfile]; rw [mod2pi_eq_self h0 h2, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]

lemma hProfile_eq_cos_beta {θ₀ θ : ℝ} (h0 : 0 ≤ θ₀) (hle : θ₀ ≤ θ) (h2 : θ < 2 * Real.pi) :
    hProfile θ₀ θ = Real.cos (2 * polarBeta θ₀ * (2 * Real.pi - θ)) := by
  dsimp [hProfile]
  rw [mod2pi_eq_self (h0.trans hle) h2, ite_eq_right_iff.mpr fun h ↦ absurd h hle.not_gt]

lemma hProfileDeriv_eq_alpha {θ₀ θ : ℝ} (h0 : 0 ≤ θ) (hlt : θ < θ₀) (hπ : θ₀ ≤ Real.pi) :
    hProfileDeriv θ₀ θ = -2 * polarAlpha θ₀ * Real.sin (2 * polarAlpha θ₀ * θ) := by
  have h2 : θ < 2 * Real.pi := hlt.trans_le (hπ.trans (by linarith [Real.pi_pos]))
  dsimp [hProfileDeriv]; rw [mod2pi_eq_self h0 h2, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]

lemma hProfileDeriv_eq_beta {θ₀ θ : ℝ} (h0 : 0 ≤ θ₀) (hle : θ₀ ≤ θ) (h2 : θ < 2 * Real.pi) :
    hProfileDeriv θ₀ θ = 2 * polarBeta θ₀ * Real.sin (2 * polarBeta θ₀ * (2 * Real.pi - θ)) := by
  dsimp [hProfileDeriv]
  rw [mod2pi_eq_self (h0.trans hle) h2, ite_eq_right_iff.mpr fun h ↦ absurd h hle.not_gt]

@[simp] lemma hProfile_zero {θ₀ : ℝ} (hθ : θ₀ ∈ Set.Ioc 0 Real.pi) : hProfile θ₀ 0 = 1 := by
  rw [hProfile_eq_cos_alpha le_rfl hθ.1 hθ.2, mul_zero, Real.cos_zero]

@[simp] lemma hProfile_theta0 {θ₀ : ℝ} (hθ : θ₀ ∈ Set.Ioc 0 Real.pi) : hProfile θ₀ θ₀ = -1 := by
  rw [hProfile_eq_cos_beta hθ.1.le le_rfl (hθ.2.trans_lt (by linarith [Real.pi_pos])),
    two_mul_beta_mul_compl hθ, Real.cos_pi]

@[simp] lemma hProfileDeriv_zero {θ₀ : ℝ} (hθ : θ₀ ∈ Set.Ioc 0 Real.pi) :
    hProfileDeriv θ₀ 0 = 0 := by
  rw [hProfileDeriv_eq_alpha le_rfl hθ.1 hθ.2, mul_zero, Real.sin_zero, mul_zero]

@[simp] lemma hProfileDeriv_theta0 {θ₀ : ℝ} (hθ : θ₀ ∈ Set.Ioc 0 Real.pi) :
    hProfileDeriv θ₀ θ₀ = 0 := by
  rw [hProfileDeriv_eq_beta hθ.1.le le_rfl (hθ.2.trans_lt (by linarith [Real.pi_pos])),
    two_mul_beta_mul_compl hθ, Real.sin_pi, mul_zero]

lemma abs_hProfile_le_one (θ₀ θ : ℝ) : |hProfile θ₀ θ| ≤ 1 := by
  dsimp [hProfile]; split_ifs <;> exact Real.abs_cos_le_one _

lemma abs_hProfileDeriv_le {θ₀ : ℝ} (hθ : θ₀ ∈ Set.Ioc 0 Real.pi) (θ : ℝ) :
    |hProfileDeriv θ₀ θ| ≤ 2 * polarAlpha θ₀ := by
  have ha := polarAlpha_pos hθ
  have hb := polarBeta_pos hθ
  have hba : polarBeta θ₀ ≤ polarAlpha θ₀ := (eq_or_lt_of_le hθ.2).elim
    (fun h ↦ ((polarBeta_eq_polarAlpha_iff hθ).mpr h).le)
    fun h ↦ (polarBeta_lt_polarAlpha hθ.1 h).le
  dsimp [hProfileDeriv]; split_ifs
  · rw [abs_mul, abs_mul, abs_neg, abs_two, abs_of_pos ha]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  · rw [abs_mul, abs_mul, abs_two, abs_of_pos hb]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans (by linarith)

/-- Any angle can be shifted by an integer multiple of $2\pi$ into $[0, 2\pi)$. -/
lemma shift_Ico (θ : ℝ) :
    ∃ k : ℤ, θ - (k : ℝ) * (2 * Real.pi) ∈ Set.Ico 0 (2 * Real.pi) := by
  have h2 := Real.two_pi_pos
  have hfl := mul_le_mul_of_nonneg_right (Int.floor_le (θ / (2 * Real.pi))) h2.le
  have hlt := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (θ / (2 * Real.pi))) h2
  rw [div_mul_cancel₀ _ h2.ne'] at hfl hlt
  exact ⟨⌊θ / (2 * Real.pi)⌋, by linarith, by linarith⟩

private lemma hProfile_nhds_neg_zero {θ₀ : ℝ} (hθ : θ₀ ∈ Set.Ioc 0 Real.pi) :
    hProfile θ₀ =ᶠ[𝓝[≤] 0] fun x ↦ Real.cos (2 * polarBeta θ₀ * x) := by
  filter_upwards [Ioc_mem_nhdsLE (by linarith [hθ.2, Real.pi_pos] : θ₀ - 2 * Real.pi < 0)]
    with x hx
  rcases eq_or_lt_of_le hx.2 with rfl | _
  · simp [hProfile_zero hθ]
  · rw [← hProfile_periodic θ₀ x, hProfile_eq_cos_beta hθ.1.le (by linarith [hx.1]) (by linarith),
      show 2 * polarBeta θ₀ * (2 * Real.pi - (x + 2 * Real.pi)) = -(2 * polarBeta θ₀ * x) by ring,
      Real.cos_neg]

private lemma hProfileDeriv_nhds_neg_zero {θ₀ : ℝ} (hθ : θ₀ ∈ Set.Ioc 0 Real.pi) :
    hProfileDeriv θ₀ =ᶠ[𝓝[≤] 0] fun x ↦ -2 * polarBeta θ₀ * Real.sin (2 * polarBeta θ₀ * x) := by
  filter_upwards [Ioc_mem_nhdsLE (by linarith [hθ.2, Real.pi_pos] : θ₀ - 2 * Real.pi < 0)]
    with x hx
  rcases eq_or_lt_of_le hx.2 with rfl | _
  · simp [hProfileDeriv_zero hθ]
  · rw [← hProfileDeriv_periodic θ₀ x,
      hProfileDeriv_eq_beta hθ.1.le (by linarith [hx.1]) (by linarith),
      show 2 * polarBeta θ₀ * (2 * Real.pi - (x + 2 * Real.pi)) = -(2 * polarBeta θ₀ * x) by ring,
      Real.sin_neg]; ring

private lemma hasDerivAt_hProfile_Ico {θ₀ : ℝ} (hθ : θ₀ ∈ Set.Ioc 0 Real.pi) {t : ℝ}
    (ht : t ∈ Set.Ico 0 (2 * Real.pi)) : HasDerivAt (hProfile θ₀) (hProfileDeriv θ₀ t) t := by
  have ha : ∀ u, HasDerivAt (fun x ↦ Real.cos (2 * polarAlpha θ₀ * x))
      (-2 * polarAlpha θ₀ * Real.sin (2 * polarAlpha θ₀ * u)) u := fun u ↦ by
    simpa [mul_comm, mul_assoc] using ((hasDerivAt_id u).const_mul (2 * polarAlpha θ₀)).cos
  have hbn : ∀ u, HasDerivAt (fun x ↦ Real.cos (2 * polarBeta θ₀ * x))
      (-2 * polarBeta θ₀ * Real.sin (2 * polarBeta θ₀ * u)) u := fun u ↦ by
    simpa [mul_comm, mul_assoc] using ((hasDerivAt_id u).const_mul (2 * polarBeta θ₀)).cos
  have hb : ∀ u, HasDerivAt (fun x ↦ Real.cos (2 * polarBeta θ₀ * (2 * Real.pi - x)))
      (2 * polarBeta θ₀ * Real.sin (2 * polarBeta θ₀ * (2 * Real.pi - u))) u := fun u ↦ by
    simpa [mul_comm, mul_assoc] using
      (((hasDerivAt_const u (2 * Real.pi)).sub (hasDerivAt_id u)).const_mul
        (2 * polarBeta θ₀)).cos
  rcases lt_trichotomy t θ₀ with hlt | heq | hgt
  · rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · rw [hProfileDeriv_zero hθ, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
      refine HasDerivWithinAt.union
        (((hbn 0).hasDerivWithinAt.congr_of_eventuallyEq (hProfile_nhds_neg_zero hθ)
          (by simp [hProfile_zero hθ])).congr_deriv (by simp))
        (((ha 0).hasDerivWithinAt.congr_of_eventuallyEq
          (by filter_upwards [Ico_mem_nhdsGE hθ.1] with x hx
              exact hProfile_eq_cos_alpha hx.1 hx.2 hθ.2)
          (by simp [hProfile_zero hθ])).congr_deriv (by simp))
    · refine ((ha t).congr_of_eventuallyEq (Filter.eventually_of_mem
          (isOpen_Ioo.mem_nhds ⟨hpos, hlt⟩) fun x hx ↦
            hProfile_eq_cos_alpha hx.1.le hx.2 hθ.2)).congr_deriv ?_
      rw [hProfileDeriv_eq_alpha ht.1 hlt hθ.2]
  · rw [heq, hProfileDeriv_theta0 hθ, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
    refine HasDerivWithinAt.union
      (((ha θ₀).hasDerivWithinAt.congr_of_eventuallyEq
        (by filter_upwards [Ioc_mem_nhdsLE hθ.1] with x hx
            rcases eq_or_lt_of_le hx.2 with hx_eq | hlt
            · rw [hx_eq, hProfile_theta0 hθ, two_mul_alpha_mul_theta0 hθ.1.ne', Real.cos_pi]
            · exact hProfile_eq_cos_alpha hx.1.le hlt hθ.2)
        (by rw [hProfile_theta0 hθ, two_mul_alpha_mul_theta0 hθ.1.ne', Real.cos_pi])).congr_deriv
        (by rw [two_mul_alpha_mul_theta0 hθ.1.ne', Real.sin_pi, mul_zero]))
      (((hb θ₀).hasDerivWithinAt.congr_of_eventuallyEq
        (by filter_upwards
              [Ico_mem_nhdsGE (by linarith [hθ.2, Real.pi_pos] : θ₀ < 2 * Real.pi)]
              with x hx
            exact hProfile_eq_cos_beta hθ.1.le hx.1 hx.2)
        (by rw [hProfile_theta0 hθ, two_mul_beta_mul_compl hθ, Real.cos_pi])).congr_deriv
        (by rw [two_mul_beta_mul_compl hθ, Real.sin_pi, mul_zero]))
  · refine ((hb t).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hgt, ht.2⟩)
        fun x hx ↦ hProfile_eq_cos_beta hθ.1.le hx.1.le hx.2)).congr_deriv ?_
    rw [hProfileDeriv_eq_beta hθ.1.le hgt.le ht.2]

lemma hasDerivAt_hProfile {θ₀ : ℝ} (hθ : θ₀ ∈ Set.Ioc 0 Real.pi) (θ : ℝ) :
    HasDerivAt (hProfile θ₀) (hProfileDeriv θ₀ θ) θ := by
  obtain ⟨k, ht⟩ := shift_Ico θ
  refine (((hasDerivAt_hProfile_Ico hθ ht).comp θ
    ((hasDerivAt_id θ).sub_const ((k : ℝ) * (2 * Real.pi)))).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ by
      simpa [sub_eq_add_neg, zsmul_eq_mul] using
        ((hProfile_periodic θ₀).int_mul (-k) x).symm)).congr_deriv ?_
  rw [mul_one]
  simpa [sub_eq_add_neg, zsmul_eq_mul] using (hProfileDeriv_periodic θ₀).int_mul (-k) θ

lemma continuous_hProfileDeriv {θ₀ : ℝ} (hθ : θ₀ ∈ Set.Ioc 0 Real.pi) :
    Continuous (hProfileDeriv θ₀) := by
  have hca : Continuous fun x : ℝ ↦ -2 * polarAlpha θ₀ * Real.sin (2 * polarAlpha θ₀ * x) := by
    fun_prop
  have hcbn : Continuous fun x : ℝ ↦ -2 * polarBeta θ₀ * Real.sin (2 * polarBeta θ₀ * x) := by
    fun_prop
  have hcb : Continuous fun x : ℝ ↦
      2 * polarBeta θ₀ * Real.sin (2 * polarBeta θ₀ * (2 * Real.pi - x)) := by fun_prop
  have hIco : ∀ t ∈ Set.Ico 0 (2 * Real.pi), ContinuousAt (hProfileDeriv θ₀) t := by
    intro t ⟨ht0, ht2⟩
    rcases lt_trichotomy t θ₀ with hlt | heq | hgt
    · rcases eq_or_lt_of_le ht0 with rfl | hpos
      · rw [ContinuousAt, ← nhdsWithin_univ, ← Set.Iic_union_Ici, nhdsWithin_union, tendsto_sup]
        exact ⟨hcbn.continuousAt.continuousWithinAt.congr_of_eventuallyEq
            (hProfileDeriv_nhds_neg_zero hθ) (by simp [hProfileDeriv_zero hθ]),
          hca.continuousAt.continuousWithinAt.congr_of_eventuallyEq
            (by filter_upwards [Ico_mem_nhdsGE hθ.1] with x hx
                exact hProfileDeriv_eq_alpha hx.1 hx.2 hθ.2) (by simp [hProfileDeriv_zero hθ])⟩
      · exact hca.continuousAt.congr (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hpos, hlt⟩)
          fun x hx ↦ (hProfileDeriv_eq_alpha hx.1.le hx.2 hθ.2).symm)
    · rw [heq, ContinuousAt, ← nhdsWithin_univ, ← Set.Iic_union_Ici (a := θ₀), nhdsWithin_union,
        tendsto_sup]
      constructor
      · refine hca.continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [Ioc_mem_nhdsLE hθ.1] with x hx
          rcases eq_or_lt_of_le hx.2 with hx_eq | hlt
          · rw [hx_eq, hProfileDeriv_theta0 hθ, two_mul_alpha_mul_theta0 hθ.1.ne', Real.sin_pi,
              mul_zero]
          · exact hProfileDeriv_eq_alpha hx.1.le hlt hθ.2
        · rw [hProfileDeriv_theta0 hθ, two_mul_alpha_mul_theta0 hθ.1.ne', Real.sin_pi, mul_zero]
      · refine hcb.continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [Ico_mem_nhdsGE (by linarith [hθ.2, Real.pi_pos] : θ₀ < 2 * Real.pi)]
            with x hx
          exact hProfileDeriv_eq_beta hθ.1.le hx.1 hx.2
        · rw [hProfileDeriv_theta0 hθ, two_mul_beta_mul_compl hθ, Real.sin_pi, mul_zero]
    · exact hcb.continuousAt.congr (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hgt, ht2⟩)
        fun x hx ↦ (hProfileDeriv_eq_beta hθ.1.le hx.1.le hx.2).symm)
  rw [continuous_iff_continuousAt]; intro θ; obtain ⟨k, ht⟩ := shift_Ico θ
  exact ((hIco _ ht).comp (f := fun x : ℝ ↦ x - (k : ℝ) * (2 * Real.pi))
    (continuousAt_id.sub continuousAt_const)).congr (Eventually.of_forall fun x ↦ by
      simpa [sub_eq_add_neg, zsmul_eq_mul] using (hProfileDeriv_periodic θ₀).int_mul (-k) x)

theorem contDiff_one_hProfile {θ₀ : ℝ} (hθ : θ₀ ∈ Set.Ioc 0 Real.pi) :
    ContDiff ℝ 1 (hProfile θ₀) :=
  contDiff_one_iff_deriv.mpr ⟨fun θ ↦ (hasDerivAt_hProfile hθ θ).differentiableAt,
    by simpa only [funext fun θ ↦ (hasDerivAt_hProfile hθ θ).deriv] using
      continuous_hProfileDeriv hθ⟩

end PolarProfile

section PolarCoords

/-- Counterclockwise $\pi/2$ rotation $(u, v) \mapsto (-v, u)$ on $\mathbb{R}^2$. -/
@[expose] def rot90 (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  TwoPointConfig.vec2 (-v 1) (v 0)

@[simp] lemma rot90_zero (v : EuclideanSpace ℝ (Fin 2)) : rot90 v 0 = -v 1 := rfl
@[simp] lemma rot90_one (v : EuclideanSpace ℝ (Fin 2)) : rot90 v 1 = v 0 := rfl
/-- `rot90` maps `0` to `0`. -/
lemma rot90_zero_eq : rot90 0 = 0 := by ext k; fin_cases k <;> simp
/-- Additivity of `rot90`. -/
lemma rot90_add (u v : EuclideanSpace ℝ (Fin 2)) : rot90 (u + v) = rot90 u + rot90 v := by
  ext k; fin_cases k <;> simp; ring
/-- Homogeneity of `rot90`. -/
lemma rot90_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    rot90 (c • v) = c • rot90 v := by ext k; fin_cases k <;> simp

/-- Continuous linear map realizing `rot90` on $\mathbb{R}^2$. -/
@[expose] noncomputable def rot90CLM :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun := rot90
  map_add' := rot90_add
  map_smul' := rot90_smul
  cont := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun k ↦ by
    fin_cases k
    · exact (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).continuous.neg
    · exact (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).continuous)

/-- Pointwise evaluation of `rot90CLM`. -/
lemma rot90CLM_apply (v : EuclideanSpace ℝ (Fin 2)) : rot90CLM v = rot90 v := rfl

/-- `rot90` preserves the Euclidean norm. -/
lemma norm_rot90 (v : EuclideanSpace ℝ (Fin 2)) : ‖rot90 v‖ = ‖v‖ := by
  have hsq : ‖rot90 v‖ ^ 2 = ‖v‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, add_comm]
  nlinarith [norm_nonneg (rot90 v), norm_nonneg v]

/-- Applying `rot90` twice negates the vector. -/
lemma rot90_rot90 (v : EuclideanSpace ℝ (Fin 2)) : rot90 (rot90 v) = -v := by
  ext k; fin_cases k <;> simp

/-- Every vector is orthogonal to its `rot90` image. -/
lemma inner_self_rot90 (v : EuclideanSpace ℝ (Fin 2)) : ⟪v, rot90 v⟫ = 0 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; ring

/-- `rot90` is an orthogonal map on $\mathbb{R}^2$. -/
lemma inner_rot90_rot90 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪rot90 u, rot90 v⟫ = ⟪u, v⟫ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; ring

private lemma unit_sq_sum {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1) :
    e 0 ^ 2 + e 1 ^ 2 = 1 := by
  have h := congrArg (· ^ 2) he
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
  simpa [Real.norm_eq_abs, sq_abs] using h

/-- Orthonormal basis decomposition along `(e₁, rot90 e₁)`. -/
lemma orthonorm_decomp (e₁ : EuclideanSpace ℝ (Fin 2)) (he₁ : ‖e₁‖ = 1)
    (w : EuclideanSpace ℝ (Fin 2)) : w = ⟪e₁, w⟫ • e₁ + ⟪rot90 e₁, w⟫ • rot90 e₁ := by
  have hn := unit_sq_sum he₁
  ext k; fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      Pi.star_apply, star_trivial, rot90_zero, rot90_one]
  · linear_combination -w 0 * hn
  · linear_combination -w 1 * hn

/-- Parseval norm-squared identity in `(e₁, rot90 e₁)`. -/
lemma orthonorm_norm_sq (e₁ : EuclideanSpace ℝ (Fin 2)) (he₁ : ‖e₁‖ = 1)
    (w : EuclideanSpace ℝ (Fin 2)) : ‖w‖ ^ 2 = ⟪e₁, w⟫ ^ 2 + ⟪rot90 e₁, w⟫ ^ 2 := by
  have hn := unit_sq_sum he₁
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Fin.isValue, Real.norm_eq_abs, sq_abs, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_two, Pi.star_apply, star_trivial, rot90_zero, rot90_one]
  linear_combination -(w 0 ^ 2 + w 1 ^ 2) * hn

/-- Cross-product expansion of `⟪rot90 w, v⟫` in `(e₁, rot90 e₁)`. -/
lemma inner_rot90_eq_cross (e₁ : EuclideanSpace ℝ (Fin 2)) (he₁ : ‖e₁‖ = 1)
    (w v : EuclideanSpace ℝ (Fin 2)) :
    ⟪rot90 w, v⟫ = ⟪e₁, w⟫ * ⟪rot90 e₁, v⟫ - ⟪rot90 e₁, w⟫ * ⟪e₁, v⟫ := by
  have hn := unit_sq_sum he₁
  simp only [Fin.isValue, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    Pi.star_apply, star_trivial, rot90_zero, rot90_one]
  linear_combination -(w 0 * v 1 - w 1 * v 0) * hn

/-- Complex coordinate representation $\langle e_1, w \rangle + i \langle e_1^\perp, w \rangle$
of a planar vector $w$ relative to a unit vector $e_1$. -/
@[expose] noncomputable def polarComplex (e₁ w : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ⟨⟪e₁, w⟫, ⟪rot90 e₁, w⟫⟩

/-- Real part of `polarComplex e₁ w`. -/
lemma polarComplex_re (e₁ w : EuclideanSpace ℝ (Fin 2)) :
    (polarComplex e₁ w).re = ⟪e₁, w⟫ := rfl

/-- Imaginary part of `polarComplex e₁ w`. -/
lemma polarComplex_im (e₁ w : EuclideanSpace ℝ (Fin 2)) :
    (polarComplex e₁ w).im = ⟪rot90 e₁, w⟫ := rfl

/-- Continuous $\mathbb{R}$-linear map realizing `polarComplex e₁`. -/
@[expose] noncomputable def polarComplexCLM (e₁ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((innerSL ℝ e₁).prod (innerSL ℝ (rot90 e₁)))

/-- Pointwise evaluation of `polarComplexCLM`. -/
lemma polarComplexCLM_apply (e₁ w : EuclideanSpace ℝ (Fin 2)) :
    polarComplexCLM e₁ w = polarComplex e₁ w := by apply Complex.ext <;> rfl

/-- `polarComplex e₁` is norm-preserving when `‖e₁‖ = 1`. -/
lemma norm_polarComplex (e₁ : EuclideanSpace ℝ (Fin 2)) (he₁ : ‖e₁‖ = 1)
    (w : EuclideanSpace ℝ (Fin 2)) : ‖polarComplex e₁ w‖ = ‖w‖ := by
  have hsq : ‖polarComplex e₁ w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp only [polarComplex]
    rw [orthonorm_norm_sq e₁ he₁ w]; ring
  nlinarith [norm_nonneg (polarComplex e₁ w), norm_nonneg w]

/-- Oriented polar angle $\vartheta(w) \in [0, 2\pi)$ relative to unit vector $e_1$. -/
@[expose] noncomputable def polarAngle (e₁ w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let a := Complex.arg (polarComplex e₁ w)
  if 0 ≤ a then a else a + 2 * Real.pi

lemma polarAngle_def (e₁ w : EuclideanSpace ℝ (Fin 2)) :
    polarAngle e₁ w =
      let a := Complex.arg (polarComplex e₁ w)
      if 0 ≤ a then a else a + 2 * Real.pi := rfl

lemma polarAngle_nonneg (e₁ w : EuclideanSpace ℝ (Fin 2)) : 0 ≤ polarAngle e₁ w := by
  dsimp [polarAngle]; split_ifs with h
  · exact h
  · linarith [Complex.neg_pi_lt_arg (polarComplex e₁ w), Real.pi_pos]

lemma polarAngle_lt_two_pi (e₁ w : EuclideanSpace ℝ (Fin 2)) : polarAngle e₁ w < 2 * Real.pi := by
  dsimp [polarAngle]; split_ifs with h
  · linarith [Complex.arg_le_pi (polarComplex e₁ w), Real.pi_pos]
  · linarith [not_le.mp h]

@[simp] lemma cos_polarAngle (e₁ w : EuclideanSpace ℝ (Fin 2)) :
    Real.cos (polarAngle e₁ w) = Real.cos (Complex.arg (polarComplex e₁ w)) := by
  dsimp [polarAngle]; split_ifs <;> [rfl; exact Real.cos_add_two_pi _]

@[simp] lemma sin_polarAngle (e₁ w : EuclideanSpace ℝ (Fin 2)) :
    Real.sin (polarAngle e₁ w) = Real.sin (Complex.arg (polarComplex e₁ w)) := by
  dsimp [polarAngle]; split_ifs <;> [rfl; exact Real.sin_add_two_pi _]

lemma polarAngle_smul_add {e₁ : EuclideanSpace ℝ (Fin 2)} (he₁ : ‖e₁‖ = 1)
    {r θ : ℝ} (hr : 0 < r) (hθ0 : 0 ≤ θ) (hθ2 : θ < 2 * Real.pi) :
    polarAngle e₁ (r • (Real.cos θ • e₁ + Real.sin θ • rot90 e₁)) = θ := by
  have he1 : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
  have he2 : ⟪rot90 e₁, rot90 e₁⟫ = 1 := by rw [inner_rot90_rot90, he1]
  have h12 : ⟪e₁, rot90 e₁⟫ = 0 := inner_self_rot90 e₁
  have h21 : ⟪rot90 e₁, e₁⟫ = 0 := by rw [real_inner_comm, h12]
  have hpc : polarComplex e₁ (r • (Real.cos θ • e₁ + Real.sin θ • rot90 e₁)) =
      (r : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]; apply Complex.ext <;>
      simp only [polarComplex, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        real_inner_smul_right, inner_add_right, he1, he2, h12, h21] <;> ring
  dsimp [polarAngle]; rw [hpc]
  by_cases hpi : θ ≤ Real.pi
  · rw [Complex.arg_mul_cos_add_sin_mul_I hr ⟨by linarith [Real.pi_pos], hpi⟩,
      ite_eq_left_iff.mpr fun h ↦ absurd hθ0 h]
  · push Not at hpi
    have hpc' : (r : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I) =
        (r : ℂ) * (Complex.cos (θ - 2 * Real.pi : ℝ) +
          Complex.sin (θ - 2 * Real.pi : ℝ) * Complex.I) := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_sub_two_pi, Real.sin_sub_two_pi]
    rw [hpc', Complex.arg_mul_cos_add_sin_mul_I hr
        (show θ - 2 * Real.pi ∈ Set.Ioc (-Real.pi) Real.pi from ⟨by linarith, by linarith⟩),
      ite_eq_right_iff.mpr fun h ↦ by linarith]; ring

lemma polarAngle_eq_zero_iff {e₁ w : EuclideanSpace ℝ (Fin 2)} :
    polarAngle e₁ w = 0 ↔ 0 ≤ ⟪e₁, w⟫ ∧ ⟪rot90 e₁, w⟫ = 0 := by
  dsimp [polarAngle]; split_ifs with h
  · rw [Complex.arg_eq_zero_iff]; rfl
  · refine ⟨fun heq ↦ False.elim (by linarith [Complex.neg_pi_lt_arg (polarComplex e₁ w),
      Real.pi_pos]), fun ⟨hr, hi⟩ ↦ False.elim (h ?_)⟩
    rw [Complex.arg_eq_zero_iff.mpr ⟨hr, hi⟩]

/-- Polar decomposition of a nonzero planar vector using `polarAngle`. -/
lemma eq_norm_smul_cos_add_sin {e₁ : EuclideanSpace ℝ (Fin 2)} (he₁ : ‖e₁‖ = 1)
    {w : EuclideanSpace ℝ (Fin 2)} (hw : w ≠ 0) :
    w = ‖w‖ • (Real.cos (polarAngle e₁ w) • e₁ + Real.sin (polarAngle e₁ w) • rot90 e₁) := by
  have hz : polarComplex e₁ w ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_polarComplex e₁ he₁ w]; exact norm_ne_zero_iff.mpr hw)
  have hcos : Real.cos (polarAngle e₁ w) = ⟪e₁, w⟫ / ‖w‖ := by
    rw [cos_polarAngle, Complex.cos_arg hz, norm_polarComplex e₁ he₁ w]; rfl
  have hsin : Real.sin (polarAngle e₁ w) = ⟪rot90 e₁, w⟫ / ‖w‖ := by
    rw [sin_polarAngle, Complex.sin_arg, norm_polarComplex e₁ he₁ w]; rfl
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  conv_lhs => rw [orthonorm_decomp e₁ he₁ w]
  rw [hcos, hsin, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hn, mul_div_cancel₀ _ hn]

lemma hProfile_polarAngle_eq_arg (θ₀ : ℝ) (e₁ w : EuclideanSpace ℝ (Fin 2)) :
    hProfile θ₀ (polarAngle e₁ w) = hProfile θ₀ (Complex.arg (polarComplex e₁ w)) := by
  dsimp [polarAngle]; split_ifs <;> [rfl; exact hProfile_periodic θ₀ _]

lemma hProfileDeriv_polarAngle_eq_arg (θ₀ : ℝ) (e₁ w : EuclideanSpace ℝ (Fin 2)) :
    hProfileDeriv θ₀ (polarAngle e₁ w) = hProfileDeriv θ₀ (Complex.arg (polarComplex e₁ w)) := by
  dsimp [polarAngle]; split_ifs <;> [rfl; exact hProfileDeriv_periodic θ₀ _]

/-- Polar piecewise cosine potential
$u(\xi) = \frac{1}{2} h(\vartheta(\xi - z_0)) \|\xi - z_0\|^2$. -/
@[expose] noncomputable def polarPotential (z₀ e₁ : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * hProfile θ₀ (polarAngle e₁ (ξ - z₀)) * ‖ξ - z₀‖ ^ 2

lemma polarPotential_def (z₀ e₁ : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    polarPotential z₀ e₁ θ₀ ξ =
      (1 / 2 : ℝ) * hProfile θ₀ (polarAngle e₁ (ξ - z₀)) * ‖ξ - z₀‖ ^ 2 := rfl

@[simp] lemma polarPotential_origin (z₀ e₁ : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ) :
    polarPotential z₀ e₁ θ₀ z₀ = 0 := by simp [polarPotential]

lemma polarPotential_ray_zero (z₀ : EuclideanSpace ℝ (Fin 2)) {e₁ : EuclideanSpace ℝ (Fin 2)}
    (he₁ : ‖e₁‖ = 1) {θ₀ : ℝ} (hθ : θ₀ ∈ Set.Ioc 0 Real.pi) {t : ℝ} (ht : 0 ≤ t) :
    polarPotential z₀ e₁ θ₀ (z₀ + t • e₁) = ‖(z₀ + t • e₁) - z₀‖ ^ 2 / 2 := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp
  · have harg : polarAngle e₁ ((z₀ + t • e₁) - z₀) = 0 := by
      rw [add_sub_cancel_left]; simpa using polarAngle_smul_add he₁ hpos le_rfl Real.two_pi_pos
    rw [polarPotential_def, harg, hProfile_zero hθ]; ring

lemma polarPotential_ray_theta0 (z₀ : EuclideanSpace ℝ (Fin 2)) {e₁ : EuclideanSpace ℝ (Fin 2)}
    (he₁ : ‖e₁‖ = 1) {θ₀ : ℝ} (hθ : θ₀ ∈ Set.Ioc 0 Real.pi) {t : ℝ} (ht : 0 ≤ t) :
    polarPotential z₀ e₁ θ₀ (z₀ + t • (Real.cos θ₀ • e₁ + Real.sin θ₀ • rot90 e₁)) =
      -(‖(z₀ + t • (Real.cos θ₀ • e₁ + Real.sin θ₀ • rot90 e₁)) - z₀‖ ^ 2 / 2) := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp
  · have harg : polarAngle e₁ ((z₀ + t • (Real.cos θ₀ • e₁ + Real.sin θ₀ • rot90 e₁)) - z₀) =
        θ₀ := by
      rw [add_sub_cancel_left]
      exact polarAngle_smul_add he₁ hpos hθ.1.le (hθ.2.trans_lt (by linarith [Real.pi_pos]))
    rw [polarPotential_def, harg, hProfile_theta0 hθ]; ring

end PolarCoords

end Papers.arxiv_2412_00516
