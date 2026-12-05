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


public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Papers.arxiv_2412_00516.PolarRegularity

import Papers.arxiv_2412_00516.BeckmannDuality

/-!
# Case (B) Two-Point Duality Solutions and Concrete Planar Witnesses

Case (B) construction ($\|x_1\|\|y_2\| \le \|x_2\|\|y_1\|$ and
$\langle x_2 - y_2, y_1 - x_1 \rangle \le 0$), joint optimality for `hessianKRValue`, `ot3Value`,
`minVarValue`, and `beckmannValue`, and concrete planar Case (B) and right-angle witnesses for
*Kantorovich-Rubinstein duality theory for the Hessian* (`arXiv:2412.00516v3`) by Karol Bołbotowski
and Guy Bouchitté, proved under standard Lean axioms.

## Source correspondence (`grillage_arxivV3.tex`)

* Subsection 4.3 Case (B) (lines 1565–1662) and Lemma 4.5 `\label{lem:u}` (lines 1605–1613):
  `TwoPointConfig.z₀B`, `TwoPointConfig.e₁B`, `TwoPointConfig.θ₀B`, `TwoPointConfig.uB`,
  `TwoPointConfig.πB`, `TwoPointConfig.ρB`, `TwoPointConfig.σB`, `TwoPointConfig.lemma4_5_uB`,
  `TwoPointConfig.isEquilibriumThreePlan_πB`, `TwoPointConfig.caseB_primal_dual_optimal`,
  `TwoPointConfig.caseB_beckmann_optimal`, `exists_caseB_twoPoint_witness`,
  `lemma4_5_acute_failure_witness`, `erratum_lemma4_5_right_angle_config`.

## Formalization notes

* In `arXiv:2412.00516v3`, Lemma 4.5 `\label{lem:u}` (lines 1605–1607) and Appendix C (line 2050),
  the right-angle configuration `erratum_lemma4_5_right_angle_config` satisfies
  $\langle x_2 - y_2, y_1 - x_1 \rangle = 0$ and $\theta_0 = \pi/2$, yet
  $\alpha = 1 \ne 1/3 = \beta$ and `C.uB` (as well as `polarPotential`) fails to be $C^2$ both
  on $\mathbb{R}^2$ and on $\mathbb{R}^2 \setminus \{z_0\}$. Conversely,
  `lemma4_5_acute_failure_witness` witnesses the acute-angle failure direction
  $0 < \langle x_2 - y_2, y_1 - x_1 \rangle$ in `TwoPointConfig.lemma4_5_uB`.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ContDiff ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_00516

/-! ### 1. Case (B) Construction, Optimality, and Witnesses -/

section CaseB

namespace TwoPointConfig

variable (C : TwoPointConfig)

private lemma cₓ_eq_div : C.cₓ = ‖C.x₂‖ / ‖C.x₁‖ :=
  (eq_div_iff C.norm_x₁_pos.ne').mpr
    (by rw [C.x₂_eq_neg_cₓ_smul, norm_neg, norm_smul, Real.norm_of_nonneg C.cₓ_pos.le])

private lemma cᵧ_eq_div : C.cᵧ = ‖C.y₂‖ / ‖C.y₁‖ :=
  (eq_div_iff C.norm_y₁_pos.ne').mpr
    (by rw [C.y₂_eq_neg_cᵧ_smul, norm_neg, norm_smul, Real.norm_of_nonneg C.cᵧ_pos.le])

private lemma weights_eq_div_of_barycentric {p₁ p₂ : EuclideanSpace ℝ (Fin 2)} (hp₁ : p₁ ≠ 0)
    {c w₁ w₂ : ℝ} (hc : 0 < c) (hp₂ : p₂ = -(c • p₁)) (hb : w₁ • p₁ + w₂ • p₂ = 0)
    (hsum : w₁ + w₂ = 1) :
    w₁ = ‖p₂‖ / (‖p₁‖ + ‖p₂‖) ∧ w₂ = ‖p₁‖ / (‖p₁‖ + ‖p₂‖) := by
  have hsm : (w₁ - w₂ * c) • p₁ = 0 := by
    rw [hp₂, smul_neg, smul_smul] at hb; rw [← hb]; module
  have hw12 : w₁ = w₂ * c := sub_eq_zero.mp ((smul_eq_zero.mp hsm).resolve_right hp₁)
  have hn1 : 0 < ‖p₁‖ := norm_pos_iff.mpr hp₁
  have hn2 : ‖p₂‖ = c * ‖p₁‖ := by rw [hp₂, norm_neg, norm_smul, Real.norm_of_nonneg hc.le]
  have hns : 0 < ‖p₁‖ + ‖p₂‖ := by positivity
  have hw₁ : w₁ = ‖p₂‖ / (‖p₁‖ + ‖p₂‖) := by
    rw [eq_div_iff hns.ne', hn2]
    calc w₁ * (‖p₁‖ + c * ‖p₁‖) = w₁ * (c * ‖p₁‖) + (w₂ * c) * ‖p₁‖ := by rw [← hw12]; ring
      _ = (w₁ + w₂) * (c * ‖p₁‖) := by ring
      _ = c * ‖p₁‖ := by rw [hsum, one_mul]
  exact ⟨hw₁, by rw [show w₂ = 1 - w₁ by linarith, hw₁]; field_simp [hns.ne']; ring⟩

private lemma μ₁_eq_div : C.μ₁ = ‖C.x₂‖ / (‖C.x₁‖ + ‖C.x₂‖) :=
  (weights_eq_div_of_barycentric C.hx₁ C.cₓ_pos C.x₂_eq_neg_cₓ_smul C.barycentric_x C.μ₁_add_μ₂).1

private lemma ν₁_eq_div : C.ν₁ = ‖C.y₂‖ / (‖C.y₁‖ + ‖C.y₂‖) :=
  (weights_eq_div_of_barycentric C.hy₁ C.cᵧ_pos C.y₂_eq_neg_cᵧ_smul C.barycentric_y C.ν₁_add_ν₂).1

private lemma twoPtMeasure_eq_of_integral {m : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure m] {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hsum : w₁ + w₂ = 1)
    {p₁ p₂ : EuclideanSpace ℝ (Fin 2)}
    (hint : ∀ g : EuclideanSpace ℝ (Fin 2) → ℝ, ∫ ξ, g ξ ∂m = w₁ • g p₁ + w₂ • g p₂) :
    m = ENNReal.ofReal w₁ • Measure.dirac p₁ + ENNReal.ofReal w₂ • Measure.dirac p₂ := by
  let m' := ENNReal.ofReal w₁ • Measure.dirac p₁ + ENNReal.ofReal w₂ • Measure.dirac p₂
  have hm' : IsFiniteMeasure m' := ⟨by simp [m', ← ENNReal.ofReal_add hw₁ hw₂, hsum]⟩
  refine Measure.ext fun s hs ↦ ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top m s) (measure_ne_top m' s)]
  have hi : ∀ w p, Integrable (s.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ))
      (ENNReal.ofReal w • Measure.dirac p) := fun _ _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h1 := hint (s.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ))
  rw [integral_indicator_one hs, measureReal_def] at h1
  have h2 : ∫ ξ, s.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) ξ ∂m' = (m' s).toReal := by
    rw [integral_indicator_one hs, measureReal_def]
  rw [show m' = _ from rfl, integral_add_measure (hi _ _) (hi _ _), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal hw₁,
    ENNReal.toReal_ofReal hw₂] at h2
  exact h1.trans h2

private lemma μ_eq :
    C.μ = ENNReal.ofReal C.μ₁ • Measure.dirac C.x₁ + ENNReal.ofReal C.μ₂ • Measure.dirac C.x₂ :=
  twoPtMeasure_eq_of_integral C.μ₁_pos.le C.μ₂_pos.le C.μ₁_add_μ₂ C.integral_μ

private lemma ν_eq :
    C.ν = ENNReal.ofReal C.ν₁ • Measure.dirac C.y₁ + ENNReal.ofReal C.ν₂ • Measure.dirac C.y₂ :=
  twoPtMeasure_eq_of_integral C.ν₁_pos.le C.ν₂_pos.le C.ν₁_add_ν₂ C.integral_ν

/-- Intersection point $z_0 = (\mu_1 - \nu_1)^{-1} (\mu_1 x_1 - \nu_1 y_1)$ of the lines
extending $[x_1, y_1]$ and $[x_2, y_2]$. -/
noncomputable def z₀B : EuclideanSpace ℝ (Fin 2) :=
  (C.μ₁ - C.ν₁)⁻¹ • (C.μ₁ • C.x₁ - C.ν₁ • C.y₁)

/-- Unit vector $e_{1,B} = (y_1 - x_1) / \|y_1 - x_1\|$ along the first supporting ray. -/
noncomputable def e₁B : EuclideanSpace ℝ (Fin 2) := ‖C.y₁ - C.x₁‖⁻¹ • (C.y₁ - C.x₁)

/-- Unoriented angle $\theta_0 = \angle(x_2 - y_2, y_1 - x_1) \in [0, \pi]$ between the two
supporting rays. -/
noncomputable def θ₀B : ℝ := InnerProductGeometry.angle (C.x₂ - C.y₂) (C.y₁ - C.x₁)

private noncomputable def reflectCLM (e₁ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (2 : ℝ) • (innerSL ℝ e₁).smulRight e₁ - ContinuousLinearMap.id ℝ _

private noncomputable def orientCLM :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  if 0 ≤ ⟪rot90 C.e₁B, C.x₂ - C.y₂⟫ then ContinuousLinearMap.id ℝ _ else reflectCLM C.e₁B

/-- Case (B) polar piecewise cosine potential $u_B(\xi)$ centred at `C.z₀B`. -/
noncomputable def uB (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  polarPotential C.z₀B C.e₁B C.θ₀B (C.z₀B + C.orientCLM (ξ - C.z₀B))

/-- Case (B) three-atom equilibrium three-plan
$\pi_B = \nu_1 \delta_{(x_1, y_1, y_1)} + \mu_2 \delta_{(x_2, y_2, x_2)} +
(\mu_1 - \nu_1) \delta_{(x_1, y_2, z_0)}$. -/
noncomputable def πB :
    Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  ENNReal.ofReal C.ν₁ • Measure.dirac (C.x₁, C.y₁, C.y₁) +
    ENNReal.ofReal C.μ₂ • Measure.dirac (C.x₂, C.y₂, C.x₂) +
    ENNReal.ofReal (C.μ₁ - C.ν₁) • Measure.dirac (C.x₁, C.y₂, C.z₀B)

/-- Case (B) optimal intermediate dominant
$\rho_B = \nu_1 \delta_{y_1} + \mu_2 \delta_{x_2} + (\mu_1 - \nu_1) \delta_{z_0}$. -/
noncomputable def ρB : Measure (EuclideanSpace ℝ (Fin 2)) :=
  ENNReal.ofReal C.ν₁ • Measure.dirac C.y₁ + ENNReal.ofReal C.μ₂ • Measure.dirac C.x₂ +
    ENNReal.ofReal (C.μ₁ - C.ν₁) • Measure.dirac C.z₀B

/-- Case (B) optimal second-order Beckmann tensor measure
$\sigma_B = \nu_1 \sigma^{x_1, y_1, y_1} + \mu_2 \sigma^{x_2, y_2, x_2} +
(\mu_1 - \nu_1) \sigma^{x_1, y_2, z_0}$. -/
noncomputable def σB : VectorMeasure (EuclideanSpace ℝ (Fin 2)) (Matrix (Fin 2) (Fin 2) ℝ) :=
  C.ν₁ • twoBarMeasure C.x₁ C.y₁ C.y₁ + C.μ₂ • twoBarMeasure C.x₂ C.y₂ C.x₂ +
    (C.μ₁ - C.ν₁) • twoBarMeasure C.x₁ C.y₂ C.z₀B

private lemma y₁_sub_x₁_ne_zero : C.y₁ - C.x₁ ≠ 0 := fun h ↦ by
  have h1 := Fintype.linearIndependent_iff.mp C.hlin ![-1, 1] (by
    rw [Fin.sum_univ_two]; simpa [neg_smul, one_smul, add_comm, sub_eq_add_neg] using h) 1
  norm_num at h1

private lemma x₂_sub_y₂_ne_zero : C.x₂ - C.y₂ ≠ 0 := fun h ↦
  C.cᵧ_pos.ne' (Fintype.linearIndependent_iff.mp C.hlin ![-C.cₓ, C.cᵧ] (by
    rw [C.x₂_eq_neg_cₓ_smul, C.y₂_eq_neg_cᵧ_smul] at h
    simpa [Fin.sum_univ_two, neg_smul, sub_eq_add_neg] using h) 1)

lemma norm_e₁B : ‖C.e₁B‖ = 1 := by
  have hpos : 0 < ‖C.y₁ - C.x₁‖ := norm_pos_iff.mpr C.y₁_sub_x₁_ne_zero
  dsimp [e₁B]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

lemma mu₁_sub_ν₁_eq :
    C.μ₁ - C.ν₁ =
      (‖C.x₂‖ * ‖C.y₁‖ - ‖C.x₁‖ * ‖C.y₂‖) / ((‖C.x₁‖ + ‖C.x₂‖) * (‖C.y₁‖ + ‖C.y₂‖)) := by
  rw [C.μ₁_eq_div, C.ν₁_eq_div]; field_simp [C.norm_x_sum_pos.ne', C.norm_y_sum_pos.ne']; ring

lemma mu₁_sub_ν₁_pos_of_caseB (hnorm : ‖C.x₁‖ * ‖C.y₂‖ ≤ ‖C.x₂‖ * ‖C.y₁‖)
    (hB : ⟪C.x₂ - C.y₂, C.y₁ - C.x₁⟫ ≤ 0) : 0 < C.μ₁ - C.ν₁ := by
  have hlt : ‖C.x₁‖ * ‖C.y₂‖ < ‖C.x₂‖ * ‖C.y₁‖ := lt_of_le_of_ne hnorm fun heq ↦ by
    have hc : C.cᵧ = C.cₓ := by
      rw [C.cₓ_eq_div, C.cᵧ_eq_div, div_eq_div_iff C.norm_y₁_pos.ne' C.norm_x₁_pos.ne']; linarith
    have hvec : C.x₂ - C.y₂ = C.cₓ • (C.y₁ - C.x₁) := by
      rw [C.x₂_eq_neg_cₓ_smul, C.y₂_eq_neg_cᵧ_smul, hc]; module
    have hpos : 0 < ⟪C.x₂ - C.y₂, C.y₁ - C.x₁⟫ := by
      rw [hvec, real_inner_smul_left, real_inner_self_eq_norm_sq]
      exact mul_pos C.cₓ_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr C.y₁_sub_x₁_ne_zero))
    linarith
  rw [C.mu₁_sub_ν₁_eq]; exact div_pos (sub_pos.mpr hlt) (mul_pos C.norm_x_sum_pos C.norm_y_sum_pos)

lemma linearIndependent_ray_dirs (hnorm : ‖C.x₁‖ * ‖C.y₂‖ ≤ ‖C.x₂‖ * ‖C.y₁‖)
    (hB : ⟪C.x₂ - C.y₂, C.y₁ - C.x₁⟫ ≤ 0) : LinearIndependent ℝ ![C.y₁ - C.x₁, C.x₂ - C.y₂] := by
  have hlt : C.cᵧ < C.cₓ := by
    have hpos := C.mu₁_sub_ν₁_pos_of_caseB hnorm hB
    rw [C.mu₁_sub_ν₁_eq, div_pos_iff] at hpos
    have hm : 0 < (‖C.x₁‖ + ‖C.x₂‖) * (‖C.y₁‖ + ‖C.y₂‖) :=
      mul_pos C.norm_x_sum_pos C.norm_y_sum_pos
    have hs : 0 < ‖C.x₂‖ * ‖C.y₁‖ - ‖C.x₁‖ * ‖C.y₂‖ := by
      rcases hpos with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
    rw [C.cₓ_eq_div, C.cᵧ_eq_div, div_lt_div_iff₀ C.norm_y₁_pos C.norm_x₁_pos]; linarith
  refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
  have h0 : g 0 • (C.y₁ - C.x₁) + g 1 • (C.x₂ - C.y₂) = 0 := by simpa [Fin.sum_univ_two] using hg
  rw [C.x₂_eq_neg_cₓ_smul, C.y₂_eq_neg_cᵧ_smul] at h0
  have hc := Fintype.linearIndependent_iff.mp C.hlin ![-(g 0 + C.cₓ * g 1), g 0 + C.cᵧ * g 1]
    (by simpa [Fin.sum_univ_two] using show (-(g 0 + C.cₓ * g 1)) • C.x₁ +
      (g 0 + C.cᵧ * g 1) • C.y₁ = 0 by rw [← h0]; module)
  have hc0 : -(g 0 + C.cₓ * g 1) = 0 := hc 0; have hc1 : g 0 + C.cᵧ * g 1 = 0 := hc 1
  have hg1 : g 1 = 0 := (mul_eq_zero.mp (by linarith)).resolve_left (sub_ne_zero.mpr hlt.ne')
  have hg0 : g 0 = 0 := by rw [hg1, mul_zero, add_zero] at hc1; exact hc1
  fin_cases i <;> [exact hg0; exact hg1]

lemma θ₀B_mem_Ioo_of_caseB (hnorm : ‖C.x₁‖ * ‖C.y₂‖ ≤ ‖C.x₂‖ * ‖C.y₁‖)
    (hB : ⟪C.x₂ - C.y₂, C.y₁ - C.x₁⟫ ≤ 0) : C.θ₀B ∈ Set.Ioo 0 Real.pi := by
  have h0 : C.θ₀B ≠ 0 := fun h ↦ by
    obtain ⟨_, r, _, heq⟩ := InnerProductGeometry.angle_eq_zero_iff.mp h
    have hc := Fintype.linearIndependent_iff.mp (C.linearIndependent_ray_dirs hnorm hB) ![-1, r]
      (by rw [Fin.sum_univ_two]; simp [heq]) 0
    norm_num at hc
  have hpi : C.θ₀B ≠ Real.pi := fun h ↦ by
    obtain ⟨_, r, _, heq⟩ := InnerProductGeometry.angle_eq_pi_iff.mp h
    have hc := Fintype.linearIndependent_iff.mp (C.linearIndependent_ray_dirs hnorm hB) ![-1, r]
      (by rw [Fin.sum_univ_two]; simp [heq]) 0
    norm_num at hc
  exact ⟨lt_of_le_of_ne (InnerProductGeometry.angle_nonneg _ _) h0.symm,
    lt_of_le_of_ne (InnerProductGeometry.angle_le_pi _ _) hpi⟩

lemma θ₀B_ne_pi : C.θ₀B ≠ Real.pi := fun h ↦ by
  obtain ⟨_, r, hr, heq⟩ := InnerProductGeometry.angle_eq_pi_iff.mp h
  rw [C.x₂_eq_neg_cₓ_smul, C.y₂_eq_neg_cᵧ_smul] at heq
  have hlin := Fintype.linearIndependent_iff.mp C.hlin ![1 - r * C.cₓ, r * C.cᵧ - 1] (by
    rw [Fin.sum_univ_two]
    change (1 - r * C.cₓ) • C.x₁ + (r * C.cᵧ - 1) • C.y₁ = 0
    have h1 : (1 - r * C.cₓ) • C.x₁ + (r * C.cᵧ - 1) • C.y₁ =
        r • (-(C.cₓ • C.x₁) - -(C.cᵧ • C.y₁)) - (C.y₁ - C.x₁) := by module
    rw [h1, ← heq, sub_self]) 0
  change 1 - r * C.cₓ = 0 at hlin
  linarith [mul_neg_of_neg_of_pos hr C.cₓ_pos]

lemma θ₀B_mem_Ioo_of_ne_zero (hθ : C.θ₀B ≠ 0) : C.θ₀B ∈ Set.Ioo 0 Real.pi :=
  ⟨lt_of_le_of_ne (InnerProductGeometry.angle_nonneg _ _) hθ.symm,
    lt_of_le_of_ne (InnerProductGeometry.angle_le_pi _ _) C.θ₀B_ne_pi⟩

lemma mu₁_sub_ν₁_ne_zero_of_θ₀B_ne_zero (hθ : C.θ₀B ≠ 0) : C.μ₁ - C.ν₁ ≠ 0 := fun hdiff ↦ by
  rw [C.mu₁_sub_ν₁_eq, div_eq_zero_iff] at hdiff
  have hm : 0 < (‖C.x₁‖ + ‖C.x₂‖) * (‖C.y₁‖ + ‖C.y₂‖) :=
    mul_pos C.norm_x_sum_pos C.norm_y_sum_pos
  have heq : ‖C.x₁‖ * ‖C.y₂‖ = ‖C.x₂‖ * ‖C.y₁‖ := by rcases hdiff with h1 | h2 <;> linarith
  have hc : C.cᵧ = C.cₓ := by
    rw [C.cₓ_eq_div, C.cᵧ_eq_div, div_eq_div_iff C.norm_y₁_pos.ne' C.norm_x₁_pos.ne']; linarith
  have hvec : C.y₁ - C.x₁ = C.cₓ⁻¹ • (C.x₂ - C.y₂) := by
    rw [C.x₂_eq_neg_cₓ_smul, C.y₂_eq_neg_cᵧ_smul, hc]
    calc C.y₁ - C.x₁ = C.cₓ⁻¹ • (C.cₓ • (C.y₁ - C.x₁)) := (inv_smul_smul₀ C.cₓ_pos.ne' _).symm
      _ = C.cₓ⁻¹ • (-(C.cₓ • C.x₁) - -(C.cₓ • C.y₁)) := by congr 1; module
  exact hθ (InnerProductGeometry.angle_eq_zero_iff.mpr
    ⟨C.x₂_sub_y₂_ne_zero, C.cₓ⁻¹, inv_pos.mpr C.cₓ_pos, hvec⟩)

lemma pi_div_two_le_θ₀B_iff : Real.pi / 2 ≤ C.θ₀B ↔ ⟪C.x₂ - C.y₂, C.y₁ - C.x₁⟫ ≤ 0 := by
  have hdn : 0 < ‖C.x₂ - C.y₂‖ * ‖C.y₁ - C.x₁‖ :=
    mul_pos (norm_pos_iff.mpr C.x₂_sub_y₂_ne_zero) (norm_pos_iff.mpr C.y₁_sub_x₁_ne_zero)
  have hle_cos : Real.pi / 2 ≤ C.θ₀B ↔ Real.cos C.θ₀B ≤ 0 := by
    refine ⟨fun h ↦ Real.cos_nonpos_of_pi_div_two_le_of_le h
      ((InnerProductGeometry.angle_le_pi _ _).trans (by linarith [Real.pi_pos])), fun h ↦ ?_⟩
    by_contra hlt; push Not at hlt
    have hnn : 0 ≤ C.θ₀B := InnerProductGeometry.angle_nonneg _ _
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hnn], hlt⟩).not_ge h
  rw [hle_cos, θ₀B, InnerProductGeometry.cos_angle, div_nonpos_iff]
  exact ⟨by rintro (⟨_, hd⟩ | ⟨hi, _⟩) <;> linarith, fun hi ↦ Or.inr ⟨hi, hdn.le⟩⟩

lemma z₀B_eq_x₂_y₂ (_hdiff : C.μ₁ - C.ν₁ ≠ 0) :
    C.z₀B = (C.ν₂ - C.μ₂)⁻¹ • (C.ν₂ • C.y₂ - C.μ₂ • C.x₂) := by
  have hxy : C.μ₁ • C.x₁ - C.ν₁ • C.y₁ = C.ν₂ • C.y₂ - C.μ₂ • C.x₂ := by
    calc C.μ₁ • C.x₁ - C.ν₁ • C.y₁
        = (C.μ₁ • C.x₁ + C.μ₂ • C.x₂) - (C.ν₁ • C.y₁ + C.ν₂ • C.y₂) +
            (C.ν₂ • C.y₂ - C.μ₂ • C.x₂) := by abel
      _ = C.ν₂ • C.y₂ - C.μ₂ • C.x₂ := by
        rw [C.barycentric_x, C.barycentric_y, sub_self, zero_add]
  rw [z₀B, show C.μ₁ - C.ν₁ = C.ν₂ - C.μ₂ by linarith [C.μ₁_add_μ₂, C.ν₁_add_ν₂], hxy]

lemma z₀B_mem_affineSpan_x₁_y₁ (hdiff : C.μ₁ - C.ν₁ ≠ 0) :
    C.z₀B ∈ affineSpan ℝ ({C.x₁, C.y₁} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hlm : C.z₀B = AffineMap.lineMap C.x₁ C.y₁ (-C.ν₁ / (C.μ₁ - C.ν₁)) := by
    rw [AffineMap.lineMap_apply_module, z₀B, smul_sub]
    have h1 : 1 - -C.ν₁ / (C.μ₁ - C.ν₁) = (C.μ₁ - C.ν₁)⁻¹ * C.μ₁ := by
      field_simp [hdiff]; ring
    have h2 : -C.ν₁ / (C.μ₁ - C.ν₁) = -((C.μ₁ - C.ν₁)⁻¹ * C.ν₁) := by field_simp [hdiff]
    rw [h1, h2]; simp only [neg_smul, smul_smul]; module
  exact hlm ▸ AffineMap.lineMap_mem_affineSpan_pair _ C.x₁ C.y₁

lemma z₀B_mem_affineSpan_x₂_y₂ (hdiff : C.μ₁ - C.ν₁ ≠ 0) :
    C.z₀B ∈ affineSpan ℝ ({C.x₂, C.y₂} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have h12 : C.ν₂ - C.μ₂ ≠ 0 := by
    rw [show C.ν₂ - C.μ₂ = C.μ₁ - C.ν₁ by linarith [C.μ₁_add_μ₂, C.ν₁_add_ν₂]]; exact hdiff
  have hlm : C.z₀B = AffineMap.lineMap C.x₂ C.y₂ (C.ν₂ / (C.ν₂ - C.μ₂)) := by
    rw [AffineMap.lineMap_apply_module, C.z₀B_eq_x₂_y₂ hdiff, smul_sub]
    have h1 : 1 - C.ν₂ / (C.ν₂ - C.μ₂) = -((C.ν₂ - C.μ₂)⁻¹ * C.μ₂) := by
      field_simp [h12]; ring
    have h2 : C.ν₂ / (C.ν₂ - C.μ₂) = (C.ν₂ - C.μ₂)⁻¹ * C.ν₂ := by field_simp [h12]
    rw [h1, h2]; simp only [neg_smul, smul_smul]; module
  exact hlm ▸ AffineMap.lineMap_mem_affineSpan_pair _ C.x₂ C.y₂

lemma x₁_eq_convexComb_y₁_z₀B (hdiff : C.μ₁ - C.ν₁ ≠ 0) :
    C.x₁ = (C.ν₁ / C.μ₁) • C.y₁ + ((C.μ₁ - C.ν₁) / C.μ₁) • C.z₀B := by
  have hz : (C.μ₁ - C.ν₁) • C.z₀B = C.μ₁ • C.x₁ - C.ν₁ • C.y₁ := by
    dsimp [z₀B]; rw [smul_smul, mul_inv_cancel₀ hdiff, one_smul]
  calc C.x₁ = C.μ₁⁻¹ • (C.ν₁ • C.y₁ + (C.μ₁ - C.ν₁) • C.z₀B) := by
        rw [hz]; rw [show C.ν₁ • C.y₁ + (C.μ₁ • C.x₁ - C.ν₁ • C.y₁) = C.μ₁ • C.x₁ by abel,
          inv_smul_smul₀ C.μ₁_pos.ne']
    _ = _ := by rw [smul_add, smul_smul, smul_smul, inv_mul_eq_div, inv_mul_eq_div]

lemma y₂_eq_convexComb_x₂_z₀B (hdiff : C.μ₁ - C.ν₁ ≠ 0) :
    C.y₂ = (C.μ₂ / C.ν₂) • C.x₂ + ((C.ν₂ - C.μ₂) / C.ν₂) • C.z₀B := by
  have h12 : C.ν₂ - C.μ₂ ≠ 0 := by
    rw [show C.ν₂ - C.μ₂ = C.μ₁ - C.ν₁ by linarith [C.μ₁_add_μ₂, C.ν₁_add_ν₂]]; exact hdiff
  have hz : (C.ν₂ - C.μ₂) • C.z₀B = C.ν₂ • C.y₂ - C.μ₂ • C.x₂ := by
    rw [C.z₀B_eq_x₂_y₂ hdiff, smul_smul, mul_inv_cancel₀ h12, one_smul]
  calc C.y₂ = C.ν₂⁻¹ • (C.μ₂ • C.x₂ + (C.ν₂ - C.μ₂) • C.z₀B) := by
        rw [hz]; rw [show C.μ₂ • C.x₂ + (C.ν₂ • C.y₂ - C.μ₂ • C.x₂) = C.ν₂ • C.y₂ by abel,
          inv_smul_smul₀ C.ν₂_pos.ne']
    _ = _ := by rw [smul_add, smul_smul, smul_smul, inv_mul_eq_div, inv_mul_eq_div]

private lemma martingale_vec_x₁ (hdiff : C.μ₁ - C.ν₁ ≠ 0) :
    C.ν₁ • (C.y₁ - C.x₁) + (C.μ₁ - C.ν₁) • (C.z₀B - C.x₁) = 0 := by
  have hx := C.x₁_eq_convexComb_y₁_z₀B hdiff
  calc _ = C.μ₁ • ((C.ν₁ / C.μ₁) • C.y₁ + ((C.μ₁ - C.ν₁) / C.μ₁) • C.z₀B) - C.μ₁ • C.x₁ := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ C.μ₁_pos.ne',
          mul_div_cancel₀ _ C.μ₁_pos.ne']; module
    _ = 0 := by rw [← hx, sub_self]

private lemma martingale_vec_y₂ (hdiff : C.μ₁ - C.ν₁ ≠ 0) :
    C.μ₂ • (C.x₂ - C.y₂) + (C.μ₁ - C.ν₁) • (C.z₀B - C.y₂) = 0 := by
  have hy := C.y₂_eq_convexComb_x₂_z₀B hdiff
  have h12 : C.ν₂ - C.μ₂ = C.μ₁ - C.ν₁ := by linarith [C.μ₁_add_μ₂, C.ν₁_add_ν₂]
  have hsum : C.μ₂ + (C.μ₁ - C.ν₁) = C.ν₂ := by linarith [C.μ₁_add_μ₂, C.ν₁_add_ν₂]
  calc _ = C.ν₂ • ((C.μ₂ / C.ν₂) • C.x₂ + ((C.ν₂ - C.μ₂) / C.ν₂) • C.z₀B) - C.ν₂ • C.y₂ := by
        rw [h12, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ C.ν₂_pos.ne',
          mul_div_cancel₀ _ C.ν₂_pos.ne', ← hsum]; module
    _ = 0 := by rw [← hy, sub_self]

private lemma orientCLM_symm (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪C.orientCLM u, v⟫ = ⟪u, C.orientCLM v⟫ := by
  dsimp [orientCLM]; split_ifs
  · rfl
  · simp [reflectCLM, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm C.e₁B]; ring

private lemma orientCLM_invol (v : EuclideanSpace ℝ (Fin 2)) : C.orientCLM (C.orientCLM v) = v := by
  dsimp [orientCLM]; split_ifs
  · rfl
  · have h1 : ⟪C.e₁B, C.e₁B⟫ = 1 := by rw [real_inner_self_eq_norm_sq, C.norm_e₁B, one_pow]
    simp only [reflectCLM, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, ContinuousLinearMap.id_apply, inner_sub_right, real_inner_smul_right,
      h1]; module

private lemma norm_orientCLM (v : EuclideanSpace ℝ (Fin 2)) : ‖C.orientCLM v‖ = ‖v‖ := by
  have hsq : ‖C.orientCLM v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, C.orientCLM_symm, C.orientCLM_invol,
      real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg (C.orientCLM v), norm_nonneg v]

private lemma orientCLM_e₁B : C.orientCLM C.e₁B = C.e₁B := by
  dsimp [orientCLM]; split_ifs
  · rfl
  · simp [reflectCLM, C.norm_e₁B]; module

private lemma orientCLM_e₂Ray :
    C.orientCLM (‖C.x₂ - C.y₂‖⁻¹ • (C.x₂ - C.y₂)) =
      Real.cos C.θ₀B • C.e₁B + Real.sin C.θ₀B • rot90 C.e₁B := by
  let e₂ := ‖C.x₂ - C.y₂‖⁻¹ • (C.x₂ - C.y₂); let v := C.orientCLM e₂
  have hnx : 0 < ‖C.x₂ - C.y₂‖ := norm_pos_iff.mpr C.x₂_sub_y₂_ne_zero
  have hny : 0 < ‖C.y₁ - C.x₁‖ := norm_pos_iff.mpr C.y₁_sub_x₁_ne_zero
  have he2 : ‖e₂‖ = 1 := by
    dsimp [e₂]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnx.le), inv_mul_cancel₀ hnx.ne']
  have hv1 : ‖v‖ = 1 := by dsimp [v]; rw [C.norm_orientCLM, he2]
  have hcos : ⟪C.e₁B, v⟫ = Real.cos C.θ₀B := by
    dsimp [v]; rw [← C.orientCLM_symm, C.orientCLM_e₁B]
    dsimp [e₁B, e₂, θ₀B]; rw [InnerProductGeometry.cos_angle, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm (C.y₁ - C.x₁)]
    field_simp [hnx.ne', hny.ne']
  have hsq : ⟪rot90 C.e₁B, v⟫ ^ 2 = Real.sin C.θ₀B ^ 2 := by
    have hnorm := orthonorm_norm_sq C.e₁B C.norm_e₁B v
    rw [hv1, one_pow, hcos] at hnorm; linarith [Real.sin_sq_add_cos_sq C.θ₀B]
  have hrot_nonneg : 0 ≤ ⟪rot90 C.e₁B, v⟫ := by
    dsimp [v, orientCLM]; split_ifs with h
    · dsimp [e₂]; rw [real_inner_smul_right]; exact mul_nonneg (inv_nonneg.mpr hnx.le) h
    · push Not at h
      have hperp : ⟪rot90 C.e₁B, C.e₁B⟫ = 0 := by rw [real_inner_comm, inner_self_rot90]
      simp only [reflectCLM, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, ContinuousLinearMap.id_apply, inner_sub_right, real_inner_smul_right,
        hperp, mul_zero, zero_sub]
      dsimp [e₂]; rw [real_inner_smul_right]; nlinarith [inv_nonneg.mpr hnx.le]
  have hsin_nonneg : 0 ≤ Real.sin C.θ₀B :=
    Real.sin_nonneg_of_nonneg_of_le_pi (InnerProductGeometry.angle_nonneg _ _)
      (InnerProductGeometry.angle_le_pi _ _)
  have hsin : ⟪rot90 C.e₁B, v⟫ = Real.sin C.θ₀B := by nlinarith
  conv_lhs => change v; rw [orthonorm_decomp C.e₁B C.norm_e₁B v, hcos, hsin]

lemma contDiff_one_uB (hθ : C.θ₀B ≠ 0) : ContDiff ℝ 1 C.uB := by
  have hθ_mem := C.θ₀B_mem_Ioo_of_ne_zero hθ
  exact (contDiff_one_polarPotential C.z₀B C.norm_e₁B ⟨hθ_mem.1, hθ_mem.2.le⟩).comp
    (contDiff_const.add (C.orientCLM.contDiff.comp (contDiff_id.sub contDiff_const)))

private lemma gradient_uB_eq (hθ : C.θ₀B ≠ 0) (ξ : EuclideanSpace ℝ (Fin 2)) :
    gradient C.uB ξ =
      C.orientCLM (gradient (polarPotential C.z₀B C.e₁B C.θ₀B)
        (C.z₀B + C.orientCLM (ξ - C.z₀B))) := by
  have hθ_mem := C.θ₀B_mem_Ioo_of_ne_zero hθ
  let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ C.z₀B + C.orientCLM (x - C.z₀B)
  have hu_diff := (contDiff_one_polarPotential C.z₀B C.norm_e₁B
    ⟨hθ_mem.1, hθ_mem.2.le⟩).differentiable one_ne_zero (T ξ)
  have hT_fd : HasFDerivAt T C.orientCLM ξ := by
    simpa [T] using
      (C.orientCLM.hasFDerivAt.comp ξ ((hasFDerivAt_id ξ).sub_const C.z₀B)).const_add C.z₀B
  have hfd : HasFDerivAt C.uB (toDual ℝ (EuclideanSpace ℝ (Fin 2))
      (C.orientCLM (gradient (polarPotential C.z₀B C.e₁B C.θ₀B) (T ξ)))) ξ := by
    refine (hu_diff.hasFDerivAt.comp ξ hT_fd).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, ← toDual_gradient, toDual_apply_apply]
    exact (C.orientCLM_symm _ v).symm
  exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient

private lemma lipschitz_uB_of_polar (hθ : C.θ₀B ≠ 0) {L : ℝ≥0}
    (hL : LipschitzWith L (gradient (polarPotential C.z₀B C.e₁B C.θ₀B))) :
    LipschitzWith L (gradient C.uB) := LipschitzWith.of_dist_le_mul fun x y ↦ by
  rw [dist_eq_norm, dist_eq_norm, C.gradient_uB_eq hθ x, C.gradient_uB_eq hθ y,
    ← map_sub, C.norm_orientCLM]
  have h := hL.dist_le_mul (C.z₀B + C.orientCLM (x - C.z₀B)) (C.z₀B + C.orientCLM (y - C.z₀B))
  rwa [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub, sub_sub_sub_cancel_right,
    C.norm_orientCLM] at h

theorem memW2InftyLoc_uB (hθ : C.θ₀B ≠ 0) : MemW2InftyLoc C.uB :=
  let hθ_mem := C.θ₀B_mem_Ioo_of_ne_zero hθ
  let ⟨_, hL⟩ := lipschitzWith_gradient_polarPotential C.z₀B C.norm_e₁B ⟨hθ_mem.1, hθ_mem.2.le⟩
  memW2InftyLoc_of_contDiff_one_lipschitz (C.contDiff_one_uB hθ)
    (C.lipschitz_uB_of_polar hθ hL)

/-- Characterization of `HasOneLipGrad C.uB` whenever $\theta_0 \ne 0$. -/
theorem hasOneLipGrad_uB_iff (hθ : C.θ₀B ≠ 0) :
    MeasureTheory.HasOneLipGrad C.uB ↔ ⟪C.x₂ - C.y₂, C.y₁ - C.x₁⟫ ≤ 0 := by
  have hθ_mem := C.θ₀B_mem_Ioo_of_ne_zero hθ
  rw [← C.pi_div_two_le_θ₀B_iff,
    ← hasOneLipGrad_polarPotential_iff C.z₀B C.norm_e₁B ⟨hθ_mem.1, hθ_mem.2.le⟩]
  refine ⟨fun hu ↦ MeasureTheory.hasOneLipGrad_iff.mpr
    ⟨contDiff_one_polarPotential C.z₀B C.norm_e₁B ⟨hθ_mem.1, hθ_mem.2.le⟩,
      LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩,
    fun hp ↦ MeasureTheory.hasOneLipGrad_iff.mpr ⟨C.contDiff_one_uB hθ,
      C.lipschitz_uB_of_polar hθ (MeasureTheory.hasOneLipGrad_iff.mp hp).2⟩⟩
  have hinv : ∀ ξ, C.orientCLM (gradient C.uB (C.z₀B + C.orientCLM (ξ - C.z₀B))) =
      gradient (polarPotential C.z₀B C.e₁B C.θ₀B) ξ := fun ξ ↦ by
    rw [C.gradient_uB_eq hθ, add_sub_cancel_left, C.orientCLM_invol, C.orientCLM_invol,
      add_sub_cancel]
  rw [dist_eq_norm, dist_eq_norm, ← hinv x, ← hinv y, ← map_sub, C.norm_orientCLM]
  have h := (MeasureTheory.hasOneLipGrad_iff.mp hu).2.dist_le_mul
    (C.z₀B + C.orientCLM (x - C.z₀B)) (C.z₀B + C.orientCLM (y - C.z₀B))
  rwa [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub, sub_sub_sub_cancel_right,
    C.norm_orientCLM] at h

theorem hasOneLipGrad_uB (hnorm : ‖C.x₁‖ * ‖C.y₂‖ ≤ ‖C.x₂‖ * ‖C.y₁‖)
    (hB : ⟪C.x₂ - C.y₂, C.y₁ - C.x₁⟫ ≤ 0) : MeasureTheory.HasOneLipGrad C.uB :=
  (C.hasOneLipGrad_uB_iff (C.θ₀B_mem_Ioo_of_caseB hnorm hB).1.ne').mpr hB

/-- Full Lemma 4.5 characterization for `C.uB` whenever $\theta_0 \ne 0$: $u_B \in
W^{2,\infty}_{\mathrm{loc}}(\mathbb{R}^2)$, `HasOneLipGrad C.uB` and
$-\mathrm{Id} \le \nabla^2 u_B \le \mathrm{Id}$ a.e. each hold iff
$\langle x_2 - y_2, y_1 - x_1 \rangle \le 0$, while $u_B$ fails to be $C^2$ globally and on
$\mathbb{R}^2 \setminus \{z_0\}$. -/
theorem lemma4_5_uB (hθ : C.θ₀B ≠ 0) :
    MemW2InftyLoc C.uB ∧
      (MeasureTheory.HasOneLipGrad C.uB ↔ ⟪C.x₂ - C.y₂, C.y₁ - C.x₁⟫ ≤ 0) ∧
      ((∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
          hessianMatrix C.uB ξ ∈ Set.Icc (-1 : Matrix (Fin 2) (Fin 2) ℝ) 1) ↔
        ⟪C.x₂ - C.y₂, C.y₁ - C.x₁⟫ ≤ 0) ∧
      ¬ ContDiff ℝ 2 C.uB ∧
      ¬ ContDiffOn ℝ 2 C.uB {C.z₀B}ᶜ := by
  have hθ_mem := C.θ₀B_mem_Ioo_of_ne_zero hθ
  have hL_lip : ∃ L : ℝ≥0, LipschitzWith L (gradient C.uB) :=
    let ⟨L, hL⟩ := lipschitzWith_gradient_polarPotential C.z₀B C.norm_e₁B ⟨hθ_mem.1, hθ_mem.2.le⟩
    ⟨L, C.lipschitz_uB_of_polar hθ hL⟩
  let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun ξ ↦ C.z₀B + C.orientCLM (ξ - C.z₀B)
  have hT_cd : ContDiff ℝ 2 T :=
    contDiff_const.add (C.orientCLM.contDiff.comp (contDiff_id.sub contDiff_const))
  have hcomp_eq : polarPotential C.z₀B C.e₁B C.θ₀B = C.uB ∘ T := funext fun ξ ↦ by
    change polarPotential C.z₀B C.e₁B C.θ₀B ξ =
      polarPotential C.z₀B C.e₁B C.θ₀B
        (C.z₀B + C.orientCLM ((C.z₀B + C.orientCLM (ξ - C.z₀B)) - C.z₀B))
    rw [add_sub_cancel_left, C.orientCLM_invol, add_sub_cancel]
  have hT_maps : Set.MapsTo T {C.z₀B}ᶜ {C.z₀B}ᶜ := fun ξ (hξ : ξ ≠ C.z₀B) hmem ↦ by
    have heq : C.orientCLM (ξ - C.z₀B) = 0 := by
      simpa [T] using congrArg (· - C.z₀B) hmem
    have hsub : ξ - C.z₀B = 0 := by
      simpa [C.orientCLM_invol] using congrArg C.orientCLM heq
    exact hξ (sub_eq_zero.mp hsub)
  refine ⟨C.memW2InftyLoc_uB hθ, C.hasOneLipGrad_uB_iff hθ, ⟨fun hae ↦ ?_, fun hB ↦ ?_⟩,
    fun hcd ↦ not_contDiff_two_polarPotential C.z₀B C.norm_e₁B ⟨hθ_mem.1, hθ_mem.2.le⟩
      (hcomp_eq ▸ hcd.comp hT_cd),
    fun hcd ↦ hθ_mem.2.ne <|
      (contDiffOn_two_polarPotential_compl_singleton_iff C.z₀B C.norm_e₁B
        ⟨hθ_mem.1, hθ_mem.2.le⟩).mp (hcomp_eq ▸ hcd.comp hT_cd.contDiffOn hT_maps)⟩
  · exact (C.hasOneLipGrad_uB_iff hθ).mp <| hasBoundedHessianNorm_spectralSymmNorm_iff.mp <|
      hasBoundedHessianNorm_iff.mpr ⟨C.contDiff_one_uB hθ, hL_lip,
        hae.mono fun _ hξ ↦ (isSymm_and_spectralSymmNorm_le_one_iff_mem_Icc.mpr hξ).2⟩
  · have hu := (C.hasOneLipGrad_uB_iff hθ).mpr hB
    filter_upwards [(hasBoundedHessianNorm_iff.mp
        (hasBoundedHessianNorm_spectralSymmNorm_iff.mpr hu)).2.2,
      (hasWeakHessian_iff.mp (hasWeakHessian_of_hasOneLipGrad hu)).2.2.2] with ξ h1 h2
    exact isSymm_and_spectralSymmNorm_le_one_iff_mem_Icc.mp ⟨h2, h1⟩

/-- On the first supporting ray $\{z_0 + t e_{1,B} : t \ge 0\}$, `uB` equals
$+\frac{1}{2}\|\xi - z_0\|^2$. -/
theorem uB_ray_one (hnorm : ‖C.x₁‖ * ‖C.y₂‖ ≤ ‖C.x₂‖ * ‖C.y₁‖)
    (hB : ⟪C.x₂ - C.y₂, C.y₁ - C.x₁⟫ ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
    C.uB (C.z₀B + t • C.e₁B) = ‖(C.z₀B + t • C.e₁B) - C.z₀B‖ ^ 2 / 2 ∧
      gradient C.uB (C.z₀B + t • C.e₁B) = (C.z₀B + t • C.e₁B) - C.z₀B := by
  have hθ := C.θ₀B_mem_Ioo_of_caseB hnorm hB
  refine ⟨?_, ?_⟩
  · dsimp [uB]; rw [add_sub_cancel_left, map_smul, C.orientCLM_e₁B,
      polarPotential_ray_zero C.z₀B C.norm_e₁B ⟨hθ.1, hθ.2.le⟩ ht, add_sub_cancel_left]
  · rw [C.gradient_uB_eq (C.θ₀B_mem_Ioo_of_caseB hnorm hB).1.ne', add_sub_cancel_left, map_smul,
      C.orientCLM_e₁B, gradient_polarPotential_ray_zero C.z₀B C.norm_e₁B ⟨hθ.1, hθ.2.le⟩ ht,
      add_sub_cancel_left, map_smul, C.orientCLM_e₁B]

/-- On the second supporting ray $\{z_0 + t (x_2 - y_2)/\|x_2 - y_2\| : t \ge 0\}$, `uB` equals
$-\frac{1}{2}\|\xi - z_0\|^2$. -/
theorem uB_ray_two (hnorm : ‖C.x₁‖ * ‖C.y₂‖ ≤ ‖C.x₂‖ * ‖C.y₁‖)
    (hB : ⟪C.x₂ - C.y₂, C.y₁ - C.x₁⟫ ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
    let e₂ := ‖C.x₂ - C.y₂‖⁻¹ • (C.x₂ - C.y₂)
    C.uB (C.z₀B + t • e₂) = -(‖(C.z₀B + t • e₂) - C.z₀B‖ ^ 2 / 2) ∧
      gradient C.uB (C.z₀B + t • e₂) = -((C.z₀B + t • e₂) - C.z₀B) := by
  intro e₂; have hθ := C.θ₀B_mem_Ioo_of_caseB hnorm hB
  have h1 := polarPotential_ray_theta0 C.z₀B C.norm_e₁B ⟨hθ.1, hθ.2.le⟩ ht
  have h2 := gradient_polarPotential_ray_theta0 C.z₀B C.norm_e₁B ⟨hθ.1, hθ.2.le⟩ ht
  have he := C.orientCLM_e₂Ray
  refine ⟨?_, ?_⟩
  · dsimp [uB]; rw [add_sub_cancel_left, map_smul, he, h1]
    simp only [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht]
    have he2n : ‖e₂‖ = 1 := by
      have hn : 0 < ‖C.x₂ - C.y₂‖ := norm_pos_iff.mpr C.x₂_sub_y₂_ne_zero
      dsimp [e₂]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
    have hv1 : ‖Real.cos C.θ₀B • C.e₁B + Real.sin C.θ₀B • rot90 C.e₁B‖ = 1 := by
      have := congrArg norm he; rw [C.norm_orientCLM, he2n] at this; exact this.symm
    rw [he2n, hv1]
  · rw [C.gradient_uB_eq (C.θ₀B_mem_Ioo_of_caseB hnorm hB).1.ne', add_sub_cancel_left, map_smul,
      he, h2, add_sub_cancel_left, map_neg, map_smul, ← he, C.orientCLM_invol]

private lemma x₁_eq_ray (hdiff : C.μ₁ - C.ν₁ ≠ 0) :
    C.x₁ = C.z₀B + ((C.ν₁ / (C.μ₁ - C.ν₁)) * ‖C.y₁ - C.x₁‖) • C.e₁B := by
  have hz : (C.μ₁ - C.ν₁) • C.z₀B = C.μ₁ • C.x₁ - C.ν₁ • C.y₁ := by
    dsimp [z₀B]; rw [smul_smul, mul_inv_cancel₀ hdiff, one_smul]
  have hx : C.x₁ - C.z₀B = (C.ν₁ / (C.μ₁ - C.ν₁)) • (C.y₁ - C.x₁) := by
    have hsm : (C.μ₁ - C.ν₁) • (C.x₁ - C.z₀B) = C.ν₁ • (C.y₁ - C.x₁) := by rw [smul_sub, hz]; module
    have h := congrArg ((C.μ₁ - C.ν₁)⁻¹ • ·) hsm
    rwa [inv_smul_smul₀ hdiff, smul_smul, inv_mul_eq_div] at h
  dsimp [e₁B]
  rw [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr C.y₁_sub_x₁_ne_zero), mul_one,
    ← hx]
  abel

private lemma y₁_eq_ray (hdiff : C.μ₁ - C.ν₁ ≠ 0) :
    C.y₁ = C.z₀B + ((C.μ₁ / (C.μ₁ - C.ν₁)) * ‖C.y₁ - C.x₁‖) • C.e₁B := by
  have hx := C.x₁_eq_ray hdiff
  dsimp [e₁B] at hx ⊢
  rw [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr C.y₁_sub_x₁_ne_zero), mul_one]
    at hx ⊢
  calc C.y₁
      = (C.z₀B + (C.ν₁ / (C.μ₁ - C.ν₁)) • (C.y₁ - C.x₁)) + (1 : ℝ) • (C.y₁ - C.x₁) := by
          rw [← hx, one_smul]; abel
    _ = C.z₀B + (C.μ₁ / (C.μ₁ - C.ν₁)) • (C.y₁ - C.x₁) := by
          rw [add_assoc, ← add_smul]; congr 2; field_simp [hdiff]; ring

private lemma y₂_eq_ray (hdiff : C.μ₁ - C.ν₁ ≠ 0) :
    C.y₂ = C.z₀B + ((C.μ₂ / (C.ν₂ - C.μ₂)) * ‖C.x₂ - C.y₂‖) •
      (‖C.x₂ - C.y₂‖⁻¹ • (C.x₂ - C.y₂)) := by
  have h12 : C.ν₂ - C.μ₂ ≠ 0 := by
    rw [show C.ν₂ - C.μ₂ = C.μ₁ - C.ν₁ by linarith [C.μ₁_add_μ₂, C.ν₁_add_ν₂]]; exact hdiff
  have hz : (C.ν₂ - C.μ₂) • C.z₀B = C.ν₂ • C.y₂ - C.μ₂ • C.x₂ := by
    rw [C.z₀B_eq_x₂_y₂ hdiff, smul_smul, mul_inv_cancel₀ h12, one_smul]
  have hy : C.y₂ - C.z₀B = (C.μ₂ / (C.ν₂ - C.μ₂)) • (C.x₂ - C.y₂) := by
    have hsm : (C.ν₂ - C.μ₂) • (C.y₂ - C.z₀B) = C.μ₂ • (C.x₂ - C.y₂) := by rw [smul_sub, hz]; module
    have h := congrArg ((C.ν₂ - C.μ₂)⁻¹ • ·) hsm
    rwa [inv_smul_smul₀ h12, smul_smul, inv_mul_eq_div] at h
  rw [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr C.x₂_sub_y₂_ne_zero), mul_one,
    ← hy]
  abel

private lemma x₂_eq_ray (hdiff : C.μ₁ - C.ν₁ ≠ 0) :
    C.x₂ = C.z₀B + ((C.ν₂ / (C.ν₂ - C.μ₂)) * ‖C.x₂ - C.y₂‖) •
      (‖C.x₂ - C.y₂‖⁻¹ • (C.x₂ - C.y₂)) := by
  have h12 : C.ν₂ - C.μ₂ ≠ 0 := by
    rw [show C.ν₂ - C.μ₂ = C.μ₁ - C.ν₁ by linarith [C.μ₁_add_μ₂, C.ν₁_add_ν₂]]; exact hdiff
  have hy := C.y₂_eq_ray hdiff
  rw [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr C.x₂_sub_y₂_ne_zero), mul_one]
    at hy ⊢
  calc C.x₂
      = (C.z₀B + (C.μ₂ / (C.ν₂ - C.μ₂)) • (C.x₂ - C.y₂)) + (1 : ℝ) • (C.x₂ - C.y₂) := by
          rw [← hy, one_smul]; abel
    _ = C.z₀B + (C.ν₂ / (C.ν₂ - C.μ₂)) • (C.x₂ - C.y₂) := by
          rw [add_assoc, ← add_smul]; congr 2; field_simp [h12]; ring

private lemma integral_πB {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (hdiff : 0 ≤ C.μ₁ - C.ν₁)
    (g : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → F) :
    ∫ p, g p ∂C.πB = C.ν₁ • g (C.x₁, C.y₁, C.y₁) + C.μ₂ • g (C.x₂, C.y₂, C.x₂) +
      (C.μ₁ - C.ν₁) • g (C.x₁, C.y₂, C.z₀B) := by
  have hi : ∀ w p, Integrable g (ENNReal.ofReal w • Measure.dirac p) :=
    fun _ _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  dsimp [πB]; rw [integral_add_measure ((hi _ _).add_measure (hi _ _)) (hi _ _),
    integral_add_measure (hi _ _) (hi _ _)]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal C.ν₁_pos.le,
    ENNReal.toReal_ofReal C.μ₂_pos.le, ENNReal.toReal_ofReal hdiff]

private lemma map_three_dirac {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f)
    (w₁ w₂ w₃ : ℝ) (p₁ p₂ p₃ : α) :
    (ENNReal.ofReal w₁ • Measure.dirac p₁ + ENNReal.ofReal w₂ • Measure.dirac p₂ +
      ENNReal.ofReal w₃ • Measure.dirac p₃).map f =
      ENNReal.ofReal w₁ • Measure.dirac (f p₁) + ENNReal.ofReal w₂ • Measure.dirac (f p₂) +
        ENNReal.ofReal w₃ • Measure.dirac (f p₃) := by
  rw [Measure.map_add _ _ hf, Measure.map_add _ _ hf, Measure.map_smul _ hf.aemeasurable,
    Measure.map_smul _ hf.aemeasurable, Measure.map_smul _ hf.aemeasurable,
    Measure.map_dirac' hf, Measure.map_dirac' hf, Measure.map_dirac' hf]

/-- Case (B) admissibility of the three-atom equilibrium three-plan $\pi_B \in \Sigma(\mu, \nu)$. -/
theorem isEquilibriumThreePlan_πB (hnorm : ‖C.x₁‖ * ‖C.y₂‖ ≤ ‖C.x₂‖ * ‖C.y₁‖)
    (hB : ⟪C.x₂ - C.y₂, C.y₁ - C.x₁⟫ ≤ 0) : MeasureTheory.IsEquilibriumThreePlan C.πB C.μ C.ν := by
  let E := EuclideanSpace ℝ (Fin 2); have hdiff := C.mu₁_sub_ν₁_pos_of_caseB hnorm hB
  have hof : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      ENNReal.ofReal a + ENNReal.ofReal b = ENNReal.ofReal (a + b) :=
    fun a b ha hb ↦ (ENNReal.ofReal_add ha hb).symm
  have hprob : IsProbabilityMeasure C.πB := ⟨by
    dsimp [πB]; simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, add_assoc]
    rw [hof _ _ C.μ₂_pos.le hdiff.le, hof _ _ C.ν₁_pos.le (add_nonneg C.μ₂_pos.le hdiff.le),
      show C.ν₁ + (C.μ₂ + (C.μ₁ - C.ν₁)) = 1 by linarith [C.μ₁_add_μ₂], ENNReal.ofReal_one]⟩
  have hmem_d : ∀ p : E × E × E, MemLp (id : E × E × E → E × E × E) 2 (Measure.dirac p) :=
    fun p ↦ MemLp.of_bound measurable_id.aestronglyMeasurable ‖p‖
      ((ae_eq_dirac' measurable_id).mono fun _ hx ↦ le_of_eq (congrArg norm hx))
  have hπ_lp : MemLp (id : E × E × E → E × E × E) 2 C.πB := by
    dsimp [πB]
    exact (((hmem_d _).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((hmem_d _).smul_measure ENNReal.ofReal_ne_top)).add_measure
      ((hmem_d _).smul_measure ENNReal.ofReal_ne_top)
  refine MeasureTheory.isEquilibriumThreePlan_iff.mpr ⟨hprob, hπ_lp, ?_, ?_, ?_, ?_⟩
  · rw [C.μ_eq]; dsimp [πB]; rw [map_three_dirac measurable_fst, add_right_comm, ← add_smul,
      hof _ _ C.ν₁_pos.le hdiff.le, show C.ν₁ + (C.μ₁ - C.ν₁) = C.μ₁ by ring]
  · rw [C.ν_eq]; dsimp [πB]
    rw [map_three_dirac (f := fun p : E × E × E ↦ p.2.1) (measurable_fst.comp measurable_snd)]
    rw [add_assoc, ← add_smul, hof _ _ C.μ₂_pos.le hdiff.le,
      show C.μ₂ + (C.μ₁ - C.ν₁) = C.ν₂ by linarith [C.μ₁_add_μ₂, C.ν₁_add_ν₂]]
  · intro Φ _ _; rw [C.integral_πB hdiff.le]
    simp only [sub_self, inner_zero_left, smul_zero, add_zero]
    simpa [smul_eq_mul, inner_add_left, real_inner_smul_left] using
      congrArg (fun v ↦ ⟪v, Φ C.x₁⟫) (C.martingale_vec_x₁ hdiff.ne')
  · intro Ψ _ _; rw [C.integral_πB hdiff.le]
    simp only [sub_self, inner_zero_left, smul_zero, zero_add]
    simpa [smul_eq_mul, inner_add_left, real_inner_smul_left] using
      congrArg (fun v ↦ ⟪v, Ψ C.y₂⟫) (C.martingale_vec_y₂ hdiff.ne')

/-- Third marginal of `C.πB` equals `C.ρB`. -/
theorem map_trd_πB : C.πB.map (fun p ↦ p.2.2) = C.ρB := by
  dsimp [πB]
  rw [map_three_dirac (f := fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ×
      EuclideanSpace ℝ (Fin 2) ↦ p.2.2) (measurable_snd.comp measurable_snd)]
  rfl

/-- Under Case (B) ($\|x_1\| \|y_2\| \le \|x_2\| \|y_1\|$ and
$\langle x_2 - y_2, y_1 - x_1 \rangle < 0$), $(u_B, \pi_B, \rho_B)$ simultaneously solve
`hessianKRValue`, `ot3Value`, and `minVarValue`. -/
theorem caseB_primal_dual_optimal (hnorm : ‖C.x₁‖ * ‖C.y₂‖ ≤ ‖C.x₂‖ * ‖C.y₁‖)
    (hB : ⟪C.x₂ - C.y₂, C.y₁ - C.x₁⟫ < 0) :
    MeasureTheory.HasOneLipGrad C.uB ∧ MeasureTheory.IsEquilibriumThreePlan C.πB C.μ C.ν ∧
      (FirstOrderLoad.ofMeasure C.μ C.ν).eval C.uB =
        hessianKRValue (FirstOrderLoad.ofMeasure C.μ C.ν) ∧
      MeasureTheory.threePointCost C.πB = ot3Value C.μ C.ν ∧
      C.ρB ∈ ConvexDominantSet C.μ C.ν ∧ measureVariance C.ρB = minVarValue C.μ C.ν := by
  have hBl := hB.le; have hdiff := C.mu₁_sub_ν₁_pos_of_caseB hnorm hBl
  have h12 : 0 < C.ν₂ - C.μ₂ := by linarith [C.μ₁_add_μ₂, C.ν₁_add_ν₂]
  have hx₁_r := C.uB_ray_one hnorm hBl
    (mul_nonneg (div_nonneg C.ν₁_pos.le hdiff.le) (norm_nonneg (C.y₁ - C.x₁)))
  rw [← C.x₁_eq_ray hdiff.ne'] at hx₁_r
  have hy₁_r := C.uB_ray_one hnorm hBl
    (mul_nonneg (div_nonneg C.μ₁_pos.le hdiff.le) (norm_nonneg (C.y₁ - C.x₁)))
  rw [← C.y₁_eq_ray hdiff.ne'] at hy₁_r
  have hy₂_r := C.uB_ray_two hnorm hBl
    (mul_nonneg (div_nonneg C.μ₂_pos.le h12.le) (norm_nonneg (C.x₂ - C.y₂)))
  have hx₂_r := C.uB_ray_two hnorm hBl
    (mul_nonneg (div_nonneg C.ν₂_pos.le h12.le) (norm_nonneg (C.x₂ - C.y₂)))
  dsimp only at hy₂_r hx₂_r
  rw [← C.y₂_eq_ray hdiff.ne'] at hy₂_r
  rw [← C.x₂_eq_ray hdiff.ne'] at hx₂_r
  have hu := C.hasOneLipGrad_uB hnorm hBl; have hπ := C.isEquilibriumThreePlan_πB hnorm hBl
  have hae : ∀ᵐ p ∂C.πB, (C.uB p.2.1 + ⟪gradient C.uB p.2.1, p.2.2 - p.2.1⟫) -
      (C.uB p.1 + ⟪gradient C.uB p.1, p.2.2 - p.1⟫) = cost3 p.1 p.2.1 p.2.2 := by
    have h1 : (C.uB C.y₁ + ⟪gradient C.uB C.y₁, C.y₁ - C.y₁⟫) -
        (C.uB C.x₁ + ⟪gradient C.uB C.x₁, C.y₁ - C.x₁⟫) = cost3 C.x₁ C.y₁ C.y₁ := by
      rw [hy₁_r.1, hy₁_r.2, hx₁_r.1, hx₁_r.2, cost3_apply, sub_self, inner_zero_right, add_zero,
        show C.y₁ - C.x₁ = (C.y₁ - C.z₀B) - (C.x₁ - C.z₀B) by abel,
        norm_sub_sq_real (C.y₁ - C.z₀B) (C.x₁ - C.z₀B), inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_comm (C.y₁ - C.z₀B)]
      simp only [norm_zero, zero_pow two_ne_zero, add_zero]; ring
    have h2 : (C.uB C.y₂ + ⟪gradient C.uB C.y₂, C.x₂ - C.y₂⟫) -
        (C.uB C.x₂ + ⟪gradient C.uB C.x₂, C.x₂ - C.x₂⟫) = cost3 C.x₂ C.y₂ C.x₂ := by
      rw [hy₂_r.1, hy₂_r.2, hx₂_r.1, hx₂_r.2, cost3_apply, sub_self, inner_zero_right, add_zero,
        show C.x₂ - C.y₂ = (C.x₂ - C.z₀B) - (C.y₂ - C.z₀B) by abel,
        norm_sub_sq_real (C.x₂ - C.z₀B) (C.y₂ - C.z₀B), inner_neg_left, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_comm (C.x₂ - C.z₀B)]
      simp only [norm_zero, zero_pow two_ne_zero, zero_add]; ring
    have h3 : (C.uB C.y₂ + ⟪gradient C.uB C.y₂, C.z₀B - C.y₂⟫) -
        (C.uB C.x₁ + ⟪gradient C.uB C.x₁, C.z₀B - C.x₁⟫) = cost3 C.x₁ C.y₂ C.z₀B := by
      rw [hy₂_r.1, hy₂_r.2, hx₁_r.1, hx₁_r.2, cost3_apply,
        show C.z₀B - C.y₂ = -(C.y₂ - C.z₀B) by abel, show C.z₀B - C.x₁ = -(C.x₁ - C.z₀B) by abel,
        inner_neg_left, inner_neg_right, inner_neg_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, norm_neg, norm_neg]; ring
    have hatom : ∀ (w : ℝ) (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ×
        EuclideanSpace ℝ (Fin 2)), ((C.uB p.2.1 + ⟪gradient C.uB p.2.1, p.2.2 - p.2.1⟫) -
          (C.uB p.1 + ⟪gradient C.uB p.1, p.2.2 - p.1⟫) = cost3 p.1 p.2.1 p.2.2) →
        ∀ᵐ q ∂(ENNReal.ofReal w • Measure.dirac p),
          (C.uB q.2.1 + ⟪gradient C.uB q.2.1, q.2.2 - q.2.1⟫) -
            (C.uB q.1 + ⟪gradient C.uB q.1, q.2.2 - q.1⟫) = cost3 q.1 q.2.1 q.2.2 :=
      fun w p hp ↦ Measure.ae_smul_measure ((ae_eq_dirac' measurable_id).mono fun q (hq : q = p) ↦
        hq ▸ hp) _
    dsimp [πB]; simp only [ae_add_measure_iff]
    exact ⟨⟨hatom _ _ h1, hatom _ _ h2⟩, hatom _ _ h3⟩
  obtain ⟨hu_opt, hπ_opt⟩ := (isOptimal_hasOneLipGrad_and_threePlan_iff hu hπ).mpr hae
  refine ⟨hu, hπ, hu_opt, hπ_opt, ?_, ?_⟩
  · rw [convexDominantSet_eq_thirdMarginal_image C.memLp_μ C.memLp_ν]
    exact ⟨C.πB, hπ, C.map_trd_πB⟩
  · rw [← C.map_trd_πB]
    exact (threePointCost_eq_ot3Value_iff_measureVariance_eq_minVarValue hπ).mp hπ_opt

/-- Under Case (B), $\sigma_B = \nu_1 \sigma^{x_1,y_1,y_1} + \mu_2 \sigma^{x_2,y_2,x_2} +
(\mu_1 - \nu_1)\sigma^{x_1,y_2,z_0}$ satisfies $\mathrm{div}^2 \sigma_B = \nu - \mu$ and solves
`beckmannValue (FirstOrderLoad.ofMeasure μ ν)`. -/
theorem caseB_beckmann_optimal (hnorm : ‖C.x₁‖ * ‖C.y₂‖ ≤ ‖C.x₂‖ * ‖C.y₁‖)
    (hB : ⟪C.x₂ - C.y₂, C.y₁ - C.x₁⟫ < 0) :
    HasDiv2 C.σB (FirstOrderLoad.ofMeasure C.μ C.ν) ∧
      beckmannEnergy C.σB = beckmannValue (FirstOrderLoad.ofMeasure C.μ C.ν) := by
  have hdiff := C.mu₁_sub_ν₁_pos_of_caseB hnorm hB.le
  obtain ⟨_, _, _, hπ_opt, _, _⟩ := C.caseB_primal_dual_optimal hnorm hB
  let σ₁ := C.ν₁ • twoBarMeasure C.x₁ C.y₁ C.y₁
  let σ₂ := C.μ₂ • twoBarMeasure C.x₂ C.y₂ C.x₂
  let σ₃ := (C.μ₁ - C.ν₁) • twoBarMeasure C.x₁ C.y₂ C.z₀B
  let f₁ : FirstOrderLoad 2 := ⟨C.ν₁ • (basicPointLoad C.x₁ C.y₁ C.y₁).f₀,
    C.ν₁ • (basicPointLoad C.x₁ C.y₁ C.y₁).F⟩
  let f₂ : FirstOrderLoad 2 := ⟨C.μ₂ • (basicPointLoad C.x₂ C.y₂ C.x₂).f₀,
    C.μ₂ • (basicPointLoad C.x₂ C.y₂ C.x₂).F⟩
  let f₃ : FirstOrderLoad 2 := ⟨(C.μ₁ - C.ν₁) • (basicPointLoad C.x₁ C.y₂ C.z₀B).f₀,
    (C.μ₁ - C.ν₁) • (basicPointLoad C.x₁ C.y₂ C.z₀B).F⟩
  have hdiv_sum : HasDiv2 ((σ₁ + σ₂) + σ₃)
      ⟨(f₁.f₀ + f₂.f₀) + f₃.f₀, (f₁.F + f₂.F) + f₃.F⟩ :=
    hasDiv2_add (hasDiv2_add (hasDiv2_smul (hasDiv2_twoBarMeasure C.x₁ C.y₁ C.y₁))
        (hasDiv2_smul (hasDiv2_twoBarMeasure C.x₂ C.y₂ C.x₂)))
      (hasDiv2_smul (hasDiv2_twoBarMeasure C.x₁ C.y₂ C.z₀B))
  have hf_eq : (⟨(f₁.f₀ + f₂.f₀) + f₃.f₀, (f₁.F + f₂.F) + f₃.F⟩ : FirstOrderLoad 2) =
      FirstOrderLoad.ofMeasure C.μ C.ν := by
    have hre : ∀ (w : ℝ) (hw : 0 ≤ w) (p : EuclideanSpace ℝ (Fin 2)) s,
        ((ENNReal.ofReal w • Measure.dirac p) s).toReal = w * (Measure.dirac p s).toReal :=
      fun w hw p s ↦ by rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hw]
    have hadd : ∀ (m₁ m₂ : Measure (EuclideanSpace ℝ (Fin 2))) s, [IsFiniteMeasure m₁] →
        [IsFiniteMeasure m₂] → (m₁ s + m₂ s).toReal = (m₁ s).toReal + (m₂ s).toReal :=
      fun m₁ m₂ s _ _ ↦ ENNReal.toReal_add (measure_ne_top m₁ s) (measure_ne_top m₂ s)
    have : ∀ (w : ℝ) (p : EuclideanSpace ℝ (Fin 2)),
        IsFiniteMeasure (ENNReal.ofReal w • Measure.dirac p) := fun _ _ ↦ ⟨by simp⟩
    ext s hs
    · simp only [f₁, f₂, f₃, add_apply, smul_apply, basicPointLoad_f₀, sub_apply,
        Measure.toSignedMeasure_apply_measurable hs, FirstOrderLoad.ofMeasure_f₀, smul_eq_mul,
        measureReal_def]
      rw [C.μ_eq, C.ν_eq, add_apply, add_apply, hadd, hadd, hre _ C.ν₁_pos.le, hre _ C.ν₂_pos.le,
        hre _ C.μ₁_pos.le, hre _ C.μ₂_pos.le,
        show C.ν₂ = C.μ₂ + (C.μ₁ - C.ν₁) by linarith [C.μ₁_add_μ₂, C.ν₁_add_ν₂]]; ring
    · rename_i coord
      simp only [f₁, f₂, f₃, add_apply, smul_apply, basicPointLoad_F, sub_apply,
        FirstOrderLoad.ofMeasure_F, zero_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        PiLp.zero_apply, smul_eq_mul]
      have hdir : ∀ a v : EuclideanSpace ℝ (Fin 2),
          ((Measure.dirac a).withDensityᵥ (fun _ ↦ v) s) coord =
            (Measure.dirac a s).toReal * v coord := fun a v ↦ by
        rw [withDensityᵥ_apply (integrable_const v) hs, integral_const, PiLp.smul_apply,
          smul_eq_mul, measureReal_def, Measure.restrict_apply_univ, mul_comm]
      simp_rw [hdir]
      have hx :=
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v coord) (C.martingale_vec_x₁ hdiff.ne')
      have hy :=
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v coord) (C.martingale_vec_y₂ hdiff.ne')
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul]
        at hx hy ⊢
      linear_combination (Measure.dirac C.y₂ s).toReal * hy - (Measure.dirac C.x₁ s).toReal * hx
  have hdiv_σ : HasDiv2 C.σB (FirstOrderLoad.ofMeasure C.μ C.ν) := by
    change HasDiv2 ((σ₁ + σ₂) + σ₃) _; rw [← hf_eq]; exact hdiv_sum
  have henergy_le : beckmannEnergy C.σB ≤ MeasureTheory.threePointCost C.πB := by
    have hcost : MeasureTheory.threePointCost C.πB =
        C.ν₁ * cost3 C.x₁ C.y₁ C.y₁ + C.μ₂ * cost3 C.x₂ C.y₂ C.x₂ +
          (C.μ₁ - C.ν₁) * cost3 C.x₁ C.y₂ C.z₀B := by
      rw [← integral_cost3_eq_threePointCost C.πB, C.integral_πB hdiff.le]; simp [smul_eq_mul]
    have hb1 : beckmannEnergy σ₁ ≤ C.ν₁ * cost3 C.x₁ C.y₁ C.y₁ := by
      dsimp [σ₁]; rw [beckmannEnergy_smul, abs_of_nonneg C.ν₁_pos.le]
      exact mul_le_mul_of_nonneg_left (beckmannEnergy_twoBarMeasure_le _ _ _) C.ν₁_pos.le
    have hb2 : beckmannEnergy σ₂ ≤ C.μ₂ * cost3 C.x₂ C.y₂ C.x₂ := by
      dsimp [σ₂]; rw [beckmannEnergy_smul, abs_of_nonneg C.μ₂_pos.le]
      exact mul_le_mul_of_nonneg_left (beckmannEnergy_twoBarMeasure_le _ _ _) C.μ₂_pos.le
    have hb3 : beckmannEnergy σ₃ ≤ (C.μ₁ - C.ν₁) * cost3 C.x₁ C.y₂ C.z₀B := by
      dsimp [σ₃]; rw [beckmannEnergy_smul, abs_of_nonneg hdiff.le]
      exact mul_le_mul_of_nonneg_left (beckmannEnergy_twoBarMeasure_le _ _ _) hdiff.le
    have hle := (beckmannEnergy_add_le (σ₁ + σ₂) σ₃).trans
      (add_le_add (beckmannEnergy_add_le σ₁ σ₂) le_rfl)
    change beckmannEnergy ((σ₁ + σ₂) + σ₃) ≤ _; linarith
  have hdual_eq := hessianKRValue_eq_beckmannValue
    (FirstOrderLoad.isAdmissible_ofMeasure C.memLp_μ C.memLp_ν)
    ((FirstOrderLoad.isBalanced_ofMeasure_iff C.memLp_μ C.memLp_ν).mpr C.measureMean_eq)
  have hkr_ot := hessianKRValue_ofMeasure_eq_ot3Value C.memLp_μ C.memLp_ν C.measureMean_eq
  have hbeck_le : beckmannValue (FirstOrderLoad.ofMeasure C.μ C.ν) ≤ beckmannEnergy C.σB :=
    beckmannValue_def _ ▸ csInf_le ⟨0, by rintro _ ⟨τ, _, rfl⟩; exact beckmannEnergy_nonneg τ⟩
      ⟨C.σB, hdiv_σ, rfl⟩
  exact ⟨hdiv_σ, le_antisymm (by linarith) hbeck_le⟩

end TwoPointConfig

end CaseB

section WitnessCaseB

private noncomputable def caseBConfig (cₓ : ℝ) (hcₓ : 0 < cₓ) : TwoPointConfig :=
  let x₁ : EuclideanSpace ℝ (Fin 2) := TwoPointConfig.vec2 1 0
  let y₁ : EuclideanSpace ℝ (Fin 2) := TwoPointConfig.vec2 2 1
  TwoPointConfig.ofNegSmul (x₁ := x₁) (y₁ := y₁)
    (fun h ↦ by
      have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h
      norm_num [x₁] at this)
    (fun h ↦ by
      have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h
      norm_num [y₁] at this)
    hcₓ one_pos
    (TwoPointConfig.linearIndependent_of_det_ne_zero (u := x₁) (v := y₁)
      (by norm_num [x₁, y₁]))

private lemma caseBConfig_props {cₓ : ℝ} (hcₓ : 1 ≤ cₓ) :
    let C := caseBConfig cₓ (by linarith)
    C.x₁ = TwoPointConfig.vec2 1 0 ∧ C.y₁ = TwoPointConfig.vec2 2 1 ∧
      C.x₂ = -cₓ • C.x₁ ∧ C.y₂ = -(1 : ℝ) • C.y₁ ∧
      0 ≤ ⟪C.x₁, C.y₁⟫ ∧ ‖C.x₁‖ * ‖C.y₂‖ ≤ ‖C.x₂‖ * ‖C.y₁‖ := by
  intro C
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [show C.x₁ = TwoPointConfig.vec2 1 0 from rfl, show C.y₁ = TwoPointConfig.vec2 2 1 from rfl,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two]
  · rw [show C.x₂ = -cₓ • C.x₁ from rfl, show C.y₂ = -(1 : ℝ) • C.y₁ from rfl,
      neg_smul, norm_neg, neg_smul, norm_neg, one_smul, norm_smul,
      Real.norm_of_nonneg (by linarith)]
    nlinarith [mul_nonneg (norm_nonneg C.x₁) (norm_nonneg C.y₁)]

/-- Concrete Case (B) witness on `EuclideanSpace ℝ (Fin 2)` ($x_1 = (1, 0)$, $x_2 = (-4, 0)$,
$y_1 = (2, 1)$, $y_2 = (-2, -1)$) verifying all Case (B) inequalities, strictly positive optimal
value, and joint primal-dual, minimal-variance, and Beckmann optimality. -/
theorem exists_caseB_twoPoint_witness :
    ∃ C : TwoPointConfig,
      0 ≤ ⟪C.x₁, C.y₁⟫ ∧ ‖C.x₁‖ * ‖C.y₂‖ ≤ ‖C.x₂‖ * ‖C.y₁‖ ∧ ⟪C.x₂ - C.y₂, C.y₁ - C.x₁⟫ < 0 ∧
      0 < ot3Value C.μ C.ν ∧
      MeasureTheory.HasOneLipGrad C.uB ∧ MeasureTheory.IsEquilibriumThreePlan C.πB C.μ C.ν ∧
      (FirstOrderLoad.ofMeasure C.μ C.ν).eval C.uB =
        hessianKRValue (FirstOrderLoad.ofMeasure C.μ C.ν) ∧
      MeasureTheory.threePointCost C.πB = ot3Value C.μ C.ν ∧
      C.ρB ∈ ConvexDominantSet C.μ C.ν ∧ measureVariance C.ρB = minVarValue C.μ C.ν ∧
      HasDiv2 C.σB (FirstOrderLoad.ofMeasure C.μ C.ν) ∧
      beckmannEnergy C.σB = beckmannValue (FirstOrderLoad.ofMeasure C.μ C.ν) := by
  let C := caseBConfig 4 (by norm_num)
  obtain ⟨hx1, hy1, hx2, hy2, hxy, hnorm⟩ := caseBConfig_props (cₓ := 4) (by norm_num)
  change C.x₁ = TwoPointConfig.vec2 1 0 at hx1; change C.y₁ = TwoPointConfig.vec2 2 1 at hy1
  change C.x₂ = -(4 : ℝ) • C.x₁ at hx2; change C.y₂ = -(1 : ℝ) • C.y₁ at hy2
  have hB : ⟪C.x₂ - C.y₂, C.y₁ - C.x₁⟫ < 0 := by
    rw [hx2, hy2, hx1, hy1, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two]; norm_num
  have hot_pos : 0 < ot3Value C.μ C.ν := by
    have hkr_ot := hessianKRValue_ofMeasure_eq_ot3Value C.memLp_μ C.memLp_ν C.measureMean_eq
    let u₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    have hu₀ : MeasureTheory.HasOneLipGrad u₀ := MeasureTheory.hasOneLipGrad_half_norm_sq
    have hbdd : BddAbove { r : ℝ | ∃ u, MeasureTheory.HasOneLipGrad u ∧
        r = (FirstOrderLoad.ofMeasure C.μ C.ν).eval u } :=
      ⟨MeasureTheory.zolotarev2Dist C.μ C.ν, fun _ ⟨w, hw, hr⟩ ↦ hr ▸ by
        rw [FirstOrderLoad.eval_ofMeasure (hw.integrable C.memLp_μ) (hw.integrable C.memLp_ν)]
        exact MeasureTheory.integral_sub_le_zolotarev2Dist hw
          (MeasureTheory.zolotarev2EDist_ne_top_of_measureMean_eq
            C.memLp_μ C.memLp_ν C.measureMean_eq)⟩
    have hle_kr : (FirstOrderLoad.ofMeasure C.μ C.ν).eval u₀ ≤
        hessianKRValue (FirstOrderLoad.ofMeasure C.μ C.ν) := by
      rw [hessianKRValue_def]; exact le_csSup hbdd ⟨u₀, hu₀, rfl⟩
    have hx_sq : ‖C.x₁‖ ^ 2 = 1 := by
      rw [hx1, EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have hy_sq : ‖C.y₁‖ ^ 2 = 5 := by
      rw [hy1, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]; norm_num
    have hx_norm : ‖C.x₁‖ = 1 := by nlinarith [norm_nonneg C.x₁]
    have hx2_norm : ‖C.x₂‖ = 4 := by
      rw [hx2, neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num), hx_norm]; norm_num
    have hx2_sq : ‖C.x₂‖ ^ 2 = 16 := by rw [hx2_norm]; norm_num
    have hμ₁ : C.μ₁ = 4 / 5 := by rw [C.μ₁_eq_div, hx_norm, hx2_norm]; norm_num
    have hμ₂ : C.μ₂ = 1 / 5 := by linarith [C.μ₁_add_μ₂]
    have hν₁ : C.ν₁ = 1 / 2 := by
      rw [C.ν₁_eq_div, hy2, neg_smul, norm_neg, one_smul]
      field_simp [C.norm_y₁_pos.ne']; ring
    have hν₂ : C.ν₂ = 1 / 2 := by linarith [C.ν₁_add_ν₂]
    have hev_pos : 0 < (FirstOrderLoad.ofMeasure C.μ C.ν).eval u₀ := by
      rw [FirstOrderLoad.eval_ofMeasure (hu₀.integrable C.memLp_μ) (hu₀.integrable C.memLp_ν),
        C.integral_μ, C.integral_ν]
      simp only [u₀, smul_eq_mul, hμ₁, hμ₂, hν₁, hν₂, hy2, neg_smul, norm_neg, one_smul,
        hx_sq, hx2_sq, hy_sq]
      norm_num
    linarith
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := C.caseB_primal_dual_optimal hnorm hB
  obtain ⟨h7, h8⟩ := C.caseB_beckmann_optimal hnorm hB
  exact ⟨C, hxy, hnorm, hB, hot_pos, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- Concrete acute-angle `TwoPointConfig` witness ($(x_1, x_2, y_1, y_2) =
((1, 0), (-2, 0), (1, 1), (-1, -1))$) with $\theta_0 \ne 0$ and
$0 < \langle x_2 - y_2, y_1 - x_1 \rangle$, showing that $u_B \in W^{2,\infty}_{\mathrm{loc}}$
yet both `HasOneLipGrad C.uB` and $-\mathrm{Id} \le \nabla^2 u_B \le \mathrm{Id}$ a.e. fail. -/
theorem lemma4_5_acute_failure_witness :
    ∃ C : TwoPointConfig,
      0 ≤ ⟪C.x₁, C.y₁⟫ ∧ ‖C.x₁‖ * ‖C.y₂‖ ≤ ‖C.x₂‖ * ‖C.y₁‖ ∧ C.θ₀B ≠ 0 ∧
      0 < ⟪C.x₂ - C.y₂, C.y₁ - C.x₁⟫ ∧ MemW2InftyLoc C.uB ∧
      ¬ MeasureTheory.HasOneLipGrad C.uB ∧
      ¬ (∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
          hessianMatrix C.uB ξ ∈ Set.Icc (-1 : Matrix (Fin 2) (Fin 2) ℝ) 1) := by
  let x₁ : EuclideanSpace ℝ (Fin 2) := TwoPointConfig.vec2 1 0
  let y₁ : EuclideanSpace ℝ (Fin 2) := TwoPointConfig.vec2 1 1
  let C : TwoPointConfig := TwoPointConfig.ofNegSmul (x₁ := x₁) (y₁ := y₁)
    (fun h ↦ by
      have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h
      norm_num [x₁] at this)
    (fun h ↦ by
      have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h
      norm_num [y₁] at this)
    (by norm_num : (0 : ℝ) < 2) one_pos
    (TwoPointConfig.linearIndependent_of_det_ne_zero (u := x₁) (v := y₁) (by norm_num [x₁, y₁]))
  have hx1 : C.x₁ = TwoPointConfig.vec2 1 0 := rfl
  have hy1 : C.y₁ = TwoPointConfig.vec2 1 1 := rfl
  have hx2 : C.x₂ = -(2 : ℝ) • C.x₁ := rfl
  have hy2 : C.y₂ = -(1 : ℝ) • C.y₁ := rfl
  have hxy : 0 ≤ ⟪C.x₁, C.y₁⟫ := by
    rw [hx1, hy1, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two]
  have hnorm : ‖C.x₁‖ * ‖C.y₂‖ ≤ ‖C.x₂‖ * ‖C.y₁‖ := by
    rw [hx2, hy2, neg_smul, norm_neg, neg_smul, norm_neg, one_smul, norm_smul,
      Real.norm_of_nonneg (by norm_num)]
    nlinarith [mul_nonneg (norm_nonneg C.x₁) (norm_nonneg C.y₁)]
  have hpos : 0 < ⟪C.x₂ - C.y₂, C.y₁ - C.x₁⟫ := by
    rw [hx2, hy2, hx1, hy1, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two]
  have hθ : C.θ₀B ≠ 0 := fun h ↦ by
    obtain ⟨_, r, hr_pos, heq⟩ := InnerProductGeometry.angle_eq_zero_iff.mp h
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) heq
    rw [hx2, hy2, hx1, hy1] at h0
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, TwoPointConfig.vec2_zero] at h0
    linarith
  obtain ⟨hw, h1_iff, hae_iff, _, _⟩ := C.lemma4_5_uB hθ
  exact ⟨C, hxy, hnorm, hθ, hpos, hw, mt h1_iff.mp hpos.not_ge, mt hae_iff.mp hpos.not_ge⟩

/-- Concrete right-angle `TwoPointConfig` counterexample showing that at
$(x_1, x_2, y_1, y_2) = ((1, 0), (-3, 0), (2, 1), (-2, -1))$,
$\langle x_2 - y_2, y_1 - x_1 \rangle = 0$ and $\theta_0 = \pi/2$, yet $\alpha = 1$,
$\beta = 1/3 \ne \alpha$, $u_B \in C^{1,1}$, $u_B \notin C^2(\mathbb{R}^2)$, and
$u_B \notin C^2(\mathbb{R}^2 \setminus \{z_0\})$ (likewise for `polarPotential`). -/
theorem erratum_lemma4_5_right_angle_config :
    ∃ C : TwoPointConfig,
      0 ≤ ⟪C.x₁, C.y₁⟫ ∧ ‖C.x₁‖ * ‖C.y₂‖ ≤ ‖C.x₂‖ * ‖C.y₁‖ ∧
      ⟪C.x₂ - C.y₂, C.y₁ - C.x₁⟫ = 0 ∧ C.θ₀B = Real.pi / 2 ∧
      polarAlpha C.θ₀B = 1 ∧ polarBeta C.θ₀B = 1 / 3 ∧ polarAlpha C.θ₀B ≠ polarBeta C.θ₀B ∧
      MeasureTheory.HasOneLipGrad (polarPotential C.z₀B C.e₁B C.θ₀B) ∧
      ¬ ContDiff ℝ 2 (polarPotential C.z₀B C.e₁B C.θ₀B) ∧
      ¬ ContDiffOn ℝ 2 (polarPotential C.z₀B C.e₁B C.θ₀B) {C.z₀B}ᶜ ∧
      MeasureTheory.HasOneLipGrad C.uB ∧
      ¬ ContDiff ℝ 2 C.uB ∧
      ¬ ContDiffOn ℝ 2 C.uB {C.z₀B}ᶜ := by
  let C := caseBConfig 3 (by norm_num)
  obtain ⟨hx1, hy1, hx2, hy2, hxy, hnorm⟩ := caseBConfig_props (cₓ := 3) (by norm_num)
  change C.x₁ = _ at hx1; change C.y₁ = _ at hy1
  change C.x₂ = _ at hx2; change C.y₂ = _ at hy2
  have horth : ⟪C.x₂ - C.y₂, C.y₁ - C.x₁⟫ = 0 := by
    rw [hx2, hy2, hx1, hy1, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two]; norm_num
  have hθ_eq : C.θ₀B = Real.pi / 2 := by
    have hcos : Real.cos C.θ₀B = 0 := by
      dsimp [TwoPointConfig.θ₀B]; rw [InnerProductGeometry.cos_angle, horth, zero_div]
    have hmem := C.θ₀B_mem_Ioo_of_caseB hnorm horth.le
    rw [← Real.cos_pi_div_two] at hcos
    exact Real.injOn_cos ⟨hmem.1.le, hmem.2.le⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hcos
  obtain ⟨ha, hb, hne, h1, hnc, hnc_on⟩ :=
    erratum_lemma4_5_not_contDiff_two_at_right_angle C.z₀B C.norm_e₁B
  rw [← hθ_eq] at ha hb hne h1 hnc hnc_on
  have hθ_ne : C.θ₀B ≠ 0 := by rw [hθ_eq]; positivity
  obtain ⟨_, hu_lip, _, hu_nc, hu_nc_on⟩ := C.lemma4_5_uB hθ_ne
  exact ⟨C, hxy, hnorm, horth, hθ_eq, ha, hb, hne, h1, hnc, hnc_on,
    hu_lip.mpr horth.le, hu_nc, hu_nc_on⟩

end WitnessCaseB

end Papers.arxiv_2412_00516
