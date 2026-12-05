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

public import Papers.arxiv_2412_00516.MainTheorems

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Papers.arxiv_2412_00516.BeckmannDuality

/-!
# Centred Two-Point Planar Configurations and Acute-Quadrilateral Duality Solutions

Centred non-collinear two-point probability configurations in $\mathbb{R}^2$, covariance difference
spectral geometry, acute-angle characterization of nonnegative four-atom weights, and explicit
primal-dual, minimal-variance, and Beckmann grillage solutions in Case (A) for
*Kantorovich-Rubinstein duality theory for the Hessian* (`arXiv:2412.00516v3`) by Karol Bołbotowski
and Guy Bouchitté, proved under standard Lean axioms:

1. **Centred non-collinear two-point configurations**: `TwoPointConfig`, barycentric weights
   $\mu_i, \nu_j$, probability measures $\mu, \nu$, zero-mean second-moment properties, angle
   inequality disjunction, rank-one covariance formulas $M = -x_1 \otimes x_2$ and
   $N = -y_1 \otimes y_2$, and opposite-sign spectral decomposition of $N - M$.
2. **Acute quadrilateral characterization and Case (A) optimality**: four-atom weights $\gamma_{ij}$
   and junction points $z_{ij}$, quadratic-pencil eigenvector equivalence between the acute-angle
   system and $\gamma_{ij} \ge 0$, symmetric $\nu$-weight representation of $\gamma_{ij}$, linearity
   helpers `hasDiv2_add` and `hasDiv2_smul`, and optimality of $(u_A, \pi_A, \rho_A, \sigma_A)$.

## Source correspondence (`grillage_arxivV3.tex`)

* Subsection 4.3 `\label{ex:2vs2}` (lines 1484–1563) and Appendix C `\label{app:examples}`, proof
  of Lemma 4.4 `\label{lem:positive_rij}` (lines 1989–2044).
-/

public section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ContDiff ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_00516

/-! ### 1. Non-Collinear Centred Two-Point Configurations in $\mathbb{R}^2$ -/

section Configuration

/-- Non-collinear centred two-point configuration $(x_1, x_2, y_1, y_2)$ in $\mathbb{R}^2$:
each pair of nonzero points contains the origin $0$ in its open segment, and the two supporting
lines through the origin are not collinear (`LinearIndependent ℝ ![x₁, y₁]`). -/
structure TwoPointConfig where
  /-- First support point $x_1$ of $\mu$. -/
  x₁ : EuclideanSpace ℝ (Fin 2)
  /-- Second support point $x_2$ of $\mu$. -/
  x₂ : EuclideanSpace ℝ (Fin 2)
  /-- First support point $y_1$ of $\nu$. -/
  y₁ : EuclideanSpace ℝ (Fin 2)
  /-- Second support point $y_2$ of $\nu$. -/
  y₂ : EuclideanSpace ℝ (Fin 2)
  /-- Non-degeneracy $x_1 \ne 0$. -/
  hx₁ : x₁ ≠ 0
  /-- Non-degeneracy $x_2 \ne 0$. -/
  hx₂ : x₂ ≠ 0
  /-- Non-degeneracy $y_1 \ne 0$. -/
  hy₁ : y₁ ≠ 0
  /-- Non-degeneracy $y_2 \ne 0$. -/
  hy₂ : y₂ ≠ 0
  /-- The origin lies in the open segment between $x_1$ and $x_2$. -/
  h0x : (0 : EuclideanSpace ℝ (Fin 2)) ∈ openSegment ℝ x₁ x₂
  /-- The origin lies in the open segment between $y_1$ and $y_2$. -/
  h0y : (0 : EuclideanSpace ℝ (Fin 2)) ∈ openSegment ℝ y₁ y₂
  /-- Non-collinearity of the two supporting lines. -/
  hlin : LinearIndependent ℝ ![x₁, y₁]

/-- Constructor for `TwoPointConfig` from positive opposite-ray scaling factors
$x_2 = -c_x x_1$ and $y_2 = -c_y y_1$ ($c_x, c_y > 0$) and linear independence of $(x_1, y_1)$. -/
@[expose] def TwoPointConfig.ofNegSmul {x₁ y₁ : EuclideanSpace ℝ (Fin 2)} (hx₁ : x₁ ≠ 0)
    (hy₁ : y₁ ≠ 0) {cₓ cᵧ : ℝ} (hcₓ : 0 < cₓ) (hcᵧ : 0 < cᵧ)
    (hlin : LinearIndependent ℝ ![x₁, y₁]) : TwoPointConfig where
  x₁ := x₁; x₂ := -cₓ • x₁; y₁ := y₁; y₂ := -cᵧ • y₁
  hx₁ := hx₁
  hx₂ := by simpa [neg_smul] using neg_ne_zero.mpr (smul_ne_zero hcₓ.ne' hx₁)
  hy₁ := hy₁
  hy₂ := by simpa [neg_smul] using neg_ne_zero.mpr (smul_ne_zero hcᵧ.ne' hy₁)
  h0x := ⟨cₓ / (1 + cₓ), 1 / (1 + cₓ), by positivity, by positivity,
    by field_simp [show (1 + cₓ : ℝ) ≠ 0 by positivity]; ring,
    by rw [neg_smul, smul_neg, smul_smul]; ext k; simp
       field_simp [show (1 + cₓ : ℝ) ≠ 0 by positivity]; ring⟩
  h0y := ⟨cᵧ / (1 + cᵧ), 1 / (1 + cᵧ), by positivity, by positivity,
    by field_simp [show (1 + cᵧ : ℝ) ≠ 0 by positivity]; ring,
    by rw [neg_smul, smul_neg, smul_smul]; ext k; simp
       field_simp [show (1 + cᵧ : ℝ) ≠ 0 by positivity]; ring⟩
  hlin := hlin

section
variable {x₁ y₁ : EuclideanSpace ℝ (Fin 2)} (hx₁ : x₁ ≠ 0) (hy₁ : y₁ ≠ 0) {cₓ cᵧ : ℝ}
  (hcₓ : 0 < cₓ) (hcᵧ : 0 < cᵧ) (hlin : LinearIndependent ℝ ![x₁, y₁])
@[simp] lemma ofNegSmul_x₁ : (TwoPointConfig.ofNegSmul hx₁ hy₁ hcₓ hcᵧ hlin).x₁ = x₁ := rfl
@[simp] lemma ofNegSmul_x₂ :
    (TwoPointConfig.ofNegSmul hx₁ hy₁ hcₓ hcᵧ hlin).x₂ = -cₓ • x₁ := rfl
@[simp] lemma ofNegSmul_y₁ : (TwoPointConfig.ofNegSmul hx₁ hy₁ hcₓ hcᵧ hlin).y₁ = y₁ := rfl
@[simp] lemma ofNegSmul_y₂ :
    (TwoPointConfig.ofNegSmul hx₁ hy₁ hcₓ hcᵧ hlin).y₂ = -cᵧ • y₁ := rfl
end

namespace TwoPointConfig

variable (C : TwoPointConfig)

/-- Planar vector helper $(u, v) \in \mathbb{R}^2$. -/
@[expose] def vec2 (u v : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![u, v]

@[simp] lemma vec2_zero (u v : ℝ) : vec2 u v 0 = u := rfl
@[simp] lemma vec2_one (u v : ℝ) : vec2 u v 1 = v := rfl

/-- Two planar vectors with nonzero $2 \times 2$ determinant are linearly independent. -/
lemma linearIndependent_of_det_ne_zero {u v : EuclideanSpace ℝ (Fin 2)}
    (hdet : u 0 * v 1 - u 1 * v 0 ≠ 0) : LinearIndependent ℝ ![u, v] := by
  rw [Fintype.linearIndependent_iff]; intro g hg i
  have h0 : g 0 * u 0 + g 1 * v 0 = 0 := by
    simpa [Fin.sum_univ_two] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hg
  have h1 : g 0 * u 1 + g 1 * v 1 = 0 := by
    simpa [Fin.sum_univ_two] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hg
  have hg0 : g 0 = 0 :=
    (mul_eq_zero.mp (by linear_combination v 1 * h0 - v 0 * h1)).resolve_right hdet
  have hg1 : g 1 = 0 :=
    (mul_eq_zero.mp (by linear_combination -u 1 * h0 + u 0 * h1)).resolve_right hdet
  fin_cases i <;> [exact hg0; exact hg1]

lemma norm_x₁_pos : 0 < ‖C.x₁‖ := norm_pos_iff.mpr C.hx₁
lemma norm_x₂_pos : 0 < ‖C.x₂‖ := norm_pos_iff.mpr C.hx₂
lemma norm_y₁_pos : 0 < ‖C.y₁‖ := norm_pos_iff.mpr C.hy₁
lemma norm_y₂_pos : 0 < ‖C.y₂‖ := norm_pos_iff.mpr C.hy₂
lemma norm_x_sum_pos : 0 < ‖C.x₁‖ + ‖C.x₂‖ := add_pos C.norm_x₁_pos C.norm_x₂_pos
lemma norm_y_sum_pos : 0 < ‖C.y₁‖ + ‖C.y₂‖ := add_pos C.norm_y₁_pos C.norm_y₂_pos

/-- Opposite-ray scaling ratio $c_x = \|x_2\| / \|x_1\| > 0$. -/
noncomputable def cₓ : ℝ := ‖C.x₂‖ / ‖C.x₁‖
/-- Opposite-ray scaling ratio $c_y = \|y_2\| / \|y_1\| > 0$. -/
noncomputable def cᵧ : ℝ := ‖C.y₂‖ / ‖C.y₁‖

lemma cₓ_pos : 0 < C.cₓ := div_pos C.norm_x₂_pos C.norm_x₁_pos
lemma cᵧ_pos : 0 < C.cᵧ := div_pos C.norm_y₂_pos C.norm_y₁_pos

private lemma neg_smul_of_zero_mem_openSegment {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ openSegment ℝ u v) :
    v = -(‖v‖ / ‖u‖) • u := by
  obtain ⟨a, b, ha, hb, _, hab0⟩ := h0
  have hv : v = -(a / b) • u := by
    rw [← inv_smul_smul₀ hb.ne' v, eq_neg_of_add_eq_zero_right hab0, smul_neg, smul_smul,
      div_eq_inv_mul, neg_smul]
  have hn : ‖v‖ = (a / b) * ‖u‖ := by
    rw [hv, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos ha hb)]
  rwa [show a / b = ‖v‖ / ‖u‖ by rw [hn, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hu)]] at hv

/-- Exact opposite-ray identity $x_2 = -(\|x_2\| / \|x_1\|)\, x_1$. -/
theorem x₂_eq_neg_cₓ_smul : C.x₂ = -(C.cₓ • C.x₁) := by
  rw [cₓ, ← neg_smul]; exact neg_smul_of_zero_mem_openSegment C.hx₁ C.h0x
/-- Exact opposite-ray identity $y_2 = -(\|y_2\| / \|y_1\|)\, y_1$. -/
theorem y₂_eq_neg_cᵧ_smul : C.y₂ = -(C.cᵧ • C.y₁) := by
  rw [cᵧ, ← neg_smul]; exact neg_smul_of_zero_mem_openSegment C.hy₁ C.h0y
/-- Existence of a positive scalar $c_x > 0$ with $x_2 = -c_x x_1$. -/
theorem exists_pos_x₂_eq_neg_smul : ∃ c : ℝ, 0 < c ∧ C.x₂ = -(c • C.x₁) :=
  ⟨C.cₓ, C.cₓ_pos, C.x₂_eq_neg_cₓ_smul⟩
/-- Existence of a positive scalar $c_y > 0$ with $y_2 = -c_y y_1$. -/
theorem exists_pos_y₂_eq_neg_smul : ∃ c : ℝ, 0 < c ∧ C.y₂ = -(c • C.y₁) :=
  ⟨C.cᵧ, C.cᵧ_pos, C.y₂_eq_neg_cᵧ_smul⟩
/-- Reverse opposite-ray identity $x_1 = -(\|x_1\| / \|x_2\|)\, x_2$. -/
theorem x₁_eq_neg_inv_cₓ_smul : C.x₁ = -(C.cₓ⁻¹ • C.x₂) := by
  rw [C.x₂_eq_neg_cₓ_smul, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ C.cₓ_pos.ne', one_smul]
/-- Reverse opposite-ray identity $y_1 = -(\|y_1\| / \|y_2\|)\, y_2$. -/
theorem y₁_eq_neg_inv_cᵧ_smul : C.y₁ = -(C.cᵧ⁻¹ • C.y₂) := by
  rw [C.y₂_eq_neg_cᵧ_smul, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ C.cᵧ_pos.ne', one_smul]

/-- Non-vanishing planar determinant $x_{1,0} y_{1,1} - x_{1,1} y_{1,0} \ne 0$. -/
theorem det_x₁_y₁_ne_zero : C.x₁ 0 * C.y₁ 1 - C.x₁ 1 * C.y₁ 0 ≠ 0 := by
  intro hdet
  have h0 : ∀ k : Fin 2, C.x₁ k = 0 := fun k ↦ neg_eq_zero.mp <|
    Fintype.linearIndependent_iff.mp C.hlin ![C.y₁ k, -C.x₁ k] (by
      rw [Fin.sum_univ_two]; ext i; fin_cases k <;> fin_cases i <;> simp <;> linarith) 1
  exact C.hx₁ (by ext i; fin_cases i <;> exact h0 _)

/-- Indexed support points $x_i$ ($i \in \{0, 1\}$) of $\mu$. -/
def x (i : Fin 2) : EuclideanSpace ℝ (Fin 2) := if i = 0 then C.x₁ else C.x₂
/-- Indexed support points $y_j$ ($j \in \{0, 1\}$) of $\nu$. -/
def y (j : Fin 2) : EuclideanSpace ℝ (Fin 2) := if j = 0 then C.y₁ else C.y₂
@[simp] lemma x_zero : C.x 0 = C.x₁ := by simp [x]
@[simp] lemma x_one : C.x 1 = C.x₂ := by simp [x]
@[simp] lemma y_zero : C.y 0 = C.y₁ := by simp [y]
@[simp] lemma y_one : C.y 1 = C.y₂ := by simp [y]

/-- First barycentric weight $\mu_1 = \|x_2\| / (\|x_1\| + \|x_2\|)$. -/
noncomputable def μ₁ : ℝ := ‖C.x₂‖ / (‖C.x₁‖ + ‖C.x₂‖)
/-- Second barycentric weight $\mu_2 = \|x_1\| / (\|x_1\| + \|x_2\|)$. -/
noncomputable def μ₂ : ℝ := ‖C.x₁‖ / (‖C.x₁‖ + ‖C.x₂‖)
/-- First barycentric weight $\nu_1 = \|y_2\| / (\|y_1\| + \|y_2\|)$. -/
noncomputable def ν₁ : ℝ := ‖C.y₂‖ / (‖C.y₁‖ + ‖C.y₂‖)
/-- Second barycentric weight $\nu_2 = \|y_1\| / (\|y_1\| + \|y_2\|)$. -/
noncomputable def ν₂ : ℝ := ‖C.y₁‖ / (‖C.y₁‖ + ‖C.y₂‖)
/-- Indexed weight $\mu_i = \|x_{1-i}\| / (\|x_1\| + \|x_2\|)$ for $i \in \mathrm{Fin}\,2$. -/
noncomputable def μWeight (i : Fin 2) : ℝ := ‖C.x (1 - i)‖ / (‖C.x₁‖ + ‖C.x₂‖)
/-- Indexed weight $\nu_j = \|y_{1-j}\| / (\|y_1\| + \|y_2\|)$ for $j \in \mathrm{Fin}\,2$. -/
noncomputable def νWeight (j : Fin 2) : ℝ := ‖C.y (1 - j)‖ / (‖C.y₁‖ + ‖C.y₂‖)

@[simp] lemma μWeight_zero : C.μWeight 0 = C.μ₁ := by simp [μWeight, μ₁]
@[simp] lemma μWeight_one : C.μWeight 1 = C.μ₂ := by simp [μWeight, μ₂]
@[simp] lemma νWeight_zero : C.νWeight 0 = C.ν₁ := by simp [νWeight, ν₁]
@[simp] lemma νWeight_one : C.νWeight 1 = C.ν₂ := by simp [νWeight, ν₂]
lemma μ₁_pos : 0 < C.μ₁ := div_pos C.norm_x₂_pos C.norm_x_sum_pos
lemma μ₂_pos : 0 < C.μ₂ := div_pos C.norm_x₁_pos C.norm_x_sum_pos
lemma ν₁_pos : 0 < C.ν₁ := div_pos C.norm_y₂_pos C.norm_y_sum_pos
lemma ν₂_pos : 0 < C.ν₂ := div_pos C.norm_y₁_pos C.norm_y_sum_pos
lemma μWeight_pos (i : Fin 2) : 0 < C.μWeight i := by fin_cases i <;> simp [C.μ₁_pos, C.μ₂_pos]
lemma νWeight_pos (j : Fin 2) : 0 < C.νWeight j := by fin_cases j <;> simp [C.ν₁_pos, C.ν₂_pos]
lemma μ₁_add_μ₂ : C.μ₁ + C.μ₂ = 1 := by
  dsimp [μ₁, μ₂]; rw [← add_div, add_comm, div_self C.norm_x_sum_pos.ne']
lemma ν₁_add_ν₂ : C.ν₁ + C.ν₂ = 1 := by
  dsimp [ν₁, ν₂]; rw [← add_div, add_comm, div_self C.norm_y_sum_pos.ne']

private lemma barycentric_pair {p₁ p₂ : EuclideanSpace ℝ (Fin 2)} (hp₁ : p₁ ≠ 0) {c : ℝ}
    (hc : 0 < c) (hp₂ : p₂ = -(c • p₁)) :
    (‖p₂‖ / (‖p₁‖ + ‖p₂‖)) • p₁ + (‖p₁‖ / (‖p₁‖ + ‖p₂‖)) • p₂ = 0 := by
  have hn₁ : 0 < ‖p₁‖ := norm_pos_iff.mpr hp₁
  have hns : 0 < ‖p₁‖ + ‖p₂‖ := add_pos_of_pos_of_nonneg hn₁ (norm_nonneg _)
  have hn₂ : ‖p₂‖ = c * ‖p₁‖ := by rw [hp₂, norm_neg, norm_smul, Real.norm_of_nonneg hc.le]
  have h0 : ‖p₂‖ / (‖p₁‖ + ‖p₂‖) - (‖p₁‖ / (‖p₁‖ + ‖p₂‖)) * c = 0 := by
    rw [hn₂]; field_simp [hn₁.ne', hns.ne']; ring
  ext k; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
  have hk : p₂ k = -(c * p₁ k) := by rw [hp₂]; simp
  rw [hk]; linear_combination p₁ k * h0

lemma barycentric_x : C.μ₁ • C.x₁ + C.μ₂ • C.x₂ = 0 :=
  barycentric_pair C.hx₁ C.cₓ_pos C.x₂_eq_neg_cₓ_smul
lemma barycentric_y : C.ν₁ • C.y₁ + C.ν₂ • C.y₂ = 0 :=
  barycentric_pair C.hy₁ C.cᵧ_pos C.y₂_eq_neg_cᵧ_smul

/-- Centred two-point probability measure $\mu = \mu_1 \delta_{x_1} + \mu_2 \delta_{x_2}$. -/
noncomputable def μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
  ENNReal.ofReal C.μ₁ • Measure.dirac C.x₁ + ENNReal.ofReal C.μ₂ • Measure.dirac C.x₂
/-- Centred two-point probability measure $\nu = \nu_1 \delta_{y_1} + \nu_2 \delta_{y_2}$. -/
noncomputable def ν : Measure (EuclideanSpace ℝ (Fin 2)) :=
  ENNReal.ofReal C.ν₁ • Measure.dirac C.y₁ + ENNReal.ofReal C.ν₂ • Measure.dirac C.y₂

private lemma isProb_twoPt {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hsum : w₁ + w₂ = 1)
    (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    IsProbabilityMeasure (ENNReal.ofReal w₁ • Measure.dirac p₁ +
      ENNReal.ofReal w₂ • Measure.dirac p₂) := ⟨by simp [← ENNReal.ofReal_add hw₁ hw₂, hsum]⟩

private lemma memLp_twoPt (w₁ w₂ : ℝ) (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    MemLp (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2
      (ENNReal.ofReal w₁ • Measure.dirac p₁ + ENNReal.ofReal w₂ • Measure.dirac p₂) :=
  let hd (w : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :=
    (MemLp.of_bound measurable_id.aestronglyMeasurable ‖p‖
      ((ae_eq_dirac' measurable_id).mono fun _ hx ↦ le_of_eq (congrArg norm hx))).smul_measure
      (ENNReal.ofReal_ne_top (r := w))
  (hd w₁ p₁).add_measure (hd w₂ p₂)

private lemma integral_twoPt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) (g : EuclideanSpace ℝ (Fin 2) → E) :
    ∫ ξ, g ξ ∂(ENNReal.ofReal w₁ • Measure.dirac p₁ +
      ENNReal.ofReal w₂ • Measure.dirac p₂) = w₁ • g p₁ + w₂ • g p₂ := by
  have hi : ∀ w p, Integrable g (ENNReal.ofReal w • Measure.dirac p) :=
    fun _ _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure (hi w₁ p₁) (hi w₂ p₂), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal hw₁, ENNReal.toReal_ofReal hw₂]

/-- `C.μ` is a probability measure. -/
instance isProbabilityMeasure_μ : IsProbabilityMeasure C.μ :=
  isProb_twoPt C.μ₁_pos.le C.μ₂_pos.le C.μ₁_add_μ₂ C.x₁ C.x₂
/-- `C.ν` is a probability measure. -/
instance isProbabilityMeasure_ν : IsProbabilityMeasure C.ν :=
  isProb_twoPt C.ν₁_pos.le C.ν₂_pos.le C.ν₁_add_ν₂ C.y₁ C.y₂
/-- `C.μ` has finite second moment (`MemLp id 2`). -/
theorem memLp_μ : MemLp (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2 C.μ :=
  memLp_twoPt C.μ₁ C.μ₂ C.x₁ C.x₂
/-- `C.ν` has finite second moment (`MemLp id 2`). -/
theorem memLp_ν : MemLp (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2 C.ν :=
  memLp_twoPt C.ν₁ C.ν₂ C.y₁ C.y₂
/-- Integration of any function against `C.μ`. -/
theorem integral_μ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (g : EuclideanSpace ℝ (Fin 2) → E) : ∫ ξ, g ξ ∂C.μ = C.μ₁ • g C.x₁ + C.μ₂ • g C.x₂ :=
  integral_twoPt C.μ₁_pos.le C.μ₂_pos.le C.x₁ C.x₂ g
/-- Integration of any function against `C.ν`. -/
theorem integral_ν {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (g : EuclideanSpace ℝ (Fin 2) → E) : ∫ ξ, g ξ ∂C.ν = C.ν₁ • g C.y₁ + C.ν₂ • g C.y₂ :=
  integral_twoPt C.ν₁_pos.le C.ν₂_pos.le C.y₁ C.y₂ g
/-- `C.μ` is centred (`measureMean C.μ = 0`). -/
@[simp] theorem measureMean_μ : measureMean C.μ = 0 := by
  rw [measureMean_def, C.integral_μ fun x ↦ x, C.barycentric_x]
/-- `C.ν` is centred (`measureMean C.ν = 0`). -/
@[simp] theorem measureMean_ν : measureMean C.ν = 0 := by
  rw [measureMean_def, C.integral_ν fun x ↦ x, C.barycentric_y]
/-- Equal barycentres `measureMean C.μ = measureMean C.ν`. -/
theorem measureMean_eq : measureMean C.μ = measureMean C.ν := by
  rw [C.measureMean_μ, C.measureMean_ν]

/-! ### 2. Opposite-Edge Angle Inequalities and Covariance Difference Spectrum -/

/-- If $\langle x_1, y_1 \rangle \ge 0$, the second opposite-edge inner product
$\langle x_1 - y_2, y_1 - x_2 \rangle$ is strictly positive. -/
theorem angle_snd_pos_of_inner_nonneg (hxy : 0 ≤ ⟪C.x₁, C.y₁⟫) :
    0 < ⟪C.x₁ - C.y₂, C.y₁ - C.x₂⟫ := by
  rw [C.x₂_eq_neg_cₓ_smul, C.y₂_eq_neg_cᵧ_smul, sub_neg_eq_add, sub_neg_eq_add,
    show ⟪C.x₁ + C.cᵧ • C.y₁, C.y₁ + C.cₓ • C.x₁⟫ =
      C.cₓ * ‖C.x₁‖ ^ 2 + C.cᵧ * ‖C.y₁‖ ^ 2 + (1 + C.cₓ * C.cᵧ) * ⟪C.x₁, C.y₁⟫ by
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_comm C.y₁ C.x₁]; ring]
  nlinarith [mul_pos C.cₓ_pos (sq_pos_of_pos C.norm_x₁_pos),
    mul_pos C.cᵧ_pos (sq_pos_of_pos C.norm_y₁_pos),
    mul_nonneg (add_nonneg zero_le_one (mul_nonneg C.cₓ_pos.le C.cᵧ_pos.le)) hxy]

/-- If $\langle x_1, y_1 \rangle \le 0$, the first opposite-edge inner product
$\langle x_2 - y_2, y_1 - x_1 \rangle$ is strictly positive. -/
theorem angle_fst_pos_of_inner_nonpos (hxy : ⟪C.x₁, C.y₁⟫ ≤ 0) :
    0 < ⟪C.x₂ - C.y₂, C.y₁ - C.x₁⟫ := by
  rw [C.x₂_eq_neg_cₓ_smul, C.y₂_eq_neg_cᵧ_smul, sub_neg_eq_add,
    show ⟪-(C.cₓ • C.x₁) + C.cᵧ • C.y₁, C.y₁ - C.x₁⟫ =
      C.cₓ * ‖C.x₁‖ ^ 2 + C.cᵧ * ‖C.y₁‖ ^ 2 - (C.cₓ + C.cᵧ) * ⟪C.x₁, C.y₁⟫ by
      simp only [inner_add_left, inner_sub_right, inner_neg_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, real_inner_comm C.y₁ C.x₁]; ring]
  nlinarith [mul_pos C.cₓ_pos (sq_pos_of_pos C.norm_x₁_pos),
    mul_pos C.cᵧ_pos (sq_pos_of_pos C.norm_y₁_pos),
    mul_nonpos_of_nonneg_of_nonpos (add_pos C.cₓ_pos C.cᵧ_pos).le hxy]

/-- At least one of the two opposite-edge angle inequalities
$\langle x_2 - y_2, y_1 - x_1 \rangle \ge 0$ and $\langle x_1 - y_2, y_1 - x_2 \rangle \ge 0$
always holds on any `TwoPointConfig`. -/
theorem angle_ineq_or :
    0 ≤ ⟪C.x₂ - C.y₂, C.y₁ - C.x₁⟫ ∨ 0 ≤ ⟪C.x₁ - C.y₂, C.y₁ - C.x₂⟫ :=
  (le_total 0 ⟪C.x₁, C.y₁⟫).elim (fun h ↦ Or.inr (C.angle_snd_pos_of_inner_nonneg h).le)
    fun h ↦ Or.inl (C.angle_fst_pos_of_inner_nonpos h).le

/-- Second-moment covariance matrix $M = \int x \otimes x \,\mu(\mathrm{d}x) =
\mu_1 (x_1 \otimes x_1) + \mu_2 (x_2 \otimes x_2)$. -/
noncomputable def covM : Matrix (Fin 2) (Fin 2) ℝ :=
  C.μ₁ • rankOneSymm C.x₁ + C.μ₂ • rankOneSymm C.x₂
/-- Second-moment covariance matrix $N = \int y \otimes y \,\nu(\mathrm{d}y) =
\nu_1 (y_1 \otimes y_1) + \nu_2 (y_2 \otimes y_2)$. -/
noncomputable def covN : Matrix (Fin 2) (Fin 2) ℝ :=
  C.ν₁ • rankOneSymm C.y₁ + C.ν₂ • rankOneSymm C.y₂

private lemma cov_eq_smul {p₁ p₂ : EuclideanSpace ℝ (Fin 2)} (hp₁ : p₁ ≠ 0) {c : ℝ}
    (hc : 0 < c) (hp₂ : p₂ = -(c • p₁)) :
    (‖p₂‖ / (‖p₁‖ + ‖p₂‖)) • rankOneSymm p₁ +
      (‖p₁‖ / (‖p₁‖ + ‖p₂‖)) • rankOneSymm p₂ = c • rankOneSymm p₁ := by
  have hn₁ : 0 < ‖p₁‖ := norm_pos_iff.mpr hp₁
  have hn₂ : ‖p₂‖ = c * ‖p₁‖ := by rw [hp₂, norm_neg, norm_smul, Real.norm_of_nonneg hc.le]
  have hns : (‖p₁‖ + ‖p₂‖) ≠ 0 := (add_pos_of_pos_of_nonneg hn₁ (norm_nonneg _)).ne'
  ext p q; simp only [Matrix.add_apply, Matrix.smul_apply, rankOneSymm_apply, smul_eq_mul]
  have hp2 : ∀ k, p₂ k = -(c * p₁ k) := fun k ↦ by rw [hp₂]; simp
  rw [hp2 p, hp2 q, hn₂]; field_simp [hn₁.ne', hns]

lemma covM_eq_cₓ_smul : C.covM = C.cₓ • rankOneSymm C.x₁ :=
  cov_eq_smul C.hx₁ C.cₓ_pos C.x₂_eq_neg_cₓ_smul
lemma covN_eq_cᵧ_smul : C.covN = C.cᵧ • rankOneSymm C.y₁ :=
  cov_eq_smul C.hy₁ C.cᵧ_pos C.y₂_eq_neg_cᵧ_smul

private lemma smul_rankOne_eq_neg_vecMulVec {p₁ p₂ : EuclideanSpace ℝ (Fin 2)} {c : ℝ}
    (hp₂ : p₂ = -(c • p₁)) :
    c • rankOneSymm p₁ = -Matrix.vecMulVec (fun k ↦ p₁ k) (fun k ↦ p₂ k) ∧
      c • rankOneSymm p₁ = -Matrix.vecMulVec (fun k ↦ p₂ k) (fun k ↦ p₁ k) := by
  refine ⟨?_, ?_⟩ <;> · ext p q; simp [Matrix.vecMulVec_apply, rankOneSymm_apply, hp₂]; ring

/-- Rank-one outer-product identities $M = -x_1 \otimes x_2 = -x_2 \otimes x_1$. -/
theorem covM_eq_neg_vecMulVec :
    C.covM = -Matrix.vecMulVec (fun k ↦ C.x₁ k) (fun k ↦ C.x₂ k) ∧
      C.covM = -Matrix.vecMulVec (fun k ↦ C.x₂ k) (fun k ↦ C.x₁ k) :=
  C.covM_eq_cₓ_smul ▸ smul_rankOne_eq_neg_vecMulVec C.x₂_eq_neg_cₓ_smul
/-- Rank-one outer-product identities $N = -y_1 \otimes y_2 = -y_2 \otimes y_1$. -/
theorem covN_eq_neg_vecMulVec :
    C.covN = -Matrix.vecMulVec (fun k ↦ C.y₁ k) (fun k ↦ C.y₂ k) ∧
      C.covN = -Matrix.vecMulVec (fun k ↦ C.y₂ k) (fun k ↦ C.y₁ k) :=
  C.covN_eq_cᵧ_smul ▸ smul_rankOne_eq_neg_vecMulVec C.y₂_eq_neg_cᵧ_smul
/-- Symmetry of $N - M$. -/
theorem isSymm_covN_sub_covM : (C.covN - C.covM).IsSymm := by
  rw [C.covN_eq_cᵧ_smul, C.covM_eq_cₓ_smul]
  exact ((isSymm_rankOneSymm C.y₁).smul C.cᵧ).sub ((isSymm_rankOneSymm C.x₁).smul C.cₓ)

/-- Strictly negative determinant $\det(N - M) < 0$ from non-collinearity. -/
theorem det_covN_sub_covM_neg : (C.covN - C.covM).det < 0 := by
  have hdet_eq : (C.covN - C.covM).det =
      -(C.cₓ * C.cᵧ * (C.x₁ 0 * C.y₁ 1 - C.x₁ 1 * C.y₁ 0) ^ 2) := by
    rw [C.covN_eq_cᵧ_smul, C.covM_eq_cₓ_smul, Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, rankOneSymm_apply, smul_eq_mul]; ring
  rw [hdet_eq, neg_lt_zero]
  exact mul_pos (mul_pos C.cₓ_pos C.cᵧ_pos) (sq_pos_of_ne_zero C.det_x₁_y₁_ne_zero)

private lemma isSymmetric_covDiffLin : (Matrix.toEuclideanLin (C.covN - C.covM)).IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.isHermitian_iff_isSymm.mpr C.isSymm_covN_sub_covM)
private lemma finrank_euclid2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
  simp [finrank_euclideanSpace]

/-- Negative eigenvalue $\lambda_a < 0$ of $N - M$. -/
noncomputable def eigValA : ℝ := C.isSymmetric_covDiffLin.eigenvalues finrank_euclid2 1
/-- Positive eigenvalue $\lambda_b > 0$ of $N - M$. -/
noncomputable def eigValB : ℝ := C.isSymmetric_covDiffLin.eigenvalues finrank_euclid2 0
/-- Unit eigenvector $a \in S^1$ of $N - M$ associated with $\lambda_a < 0$. -/
noncomputable def eigVecA : EuclideanSpace ℝ (Fin 2) :=
  C.isSymmetric_covDiffLin.eigenvectorBasis finrank_euclid2 1
/-- Unit eigenvector $b \in S^1$ of $N - M$ associated with $\lambda_b > 0$. -/
noncomputable def eigVecB : EuclideanSpace ℝ (Fin 2) :=
  C.isSymmetric_covDiffLin.eigenvectorBasis finrank_euclid2 0

lemma norm_eigVecA : ‖C.eigVecA‖ = 1 :=
  (C.isSymmetric_covDiffLin.eigenvectorBasis finrank_euclid2).orthonormal.1 1
lemma norm_eigVecB : ‖C.eigVecB‖ = 1 :=
  (C.isSymmetric_covDiffLin.eigenvectorBasis finrank_euclid2).orthonormal.1 0
lemma inner_eigVecA_eigVecB : ⟪C.eigVecA, C.eigVecB⟫ = 0 :=
  (C.isSymmetric_covDiffLin.eigenvectorBasis finrank_euclid2).orthonormal.2 (by decide)
lemma inner_eigVecB_eigVecA : ⟪C.eigVecB, C.eigVecA⟫ = 0 := by
  rw [real_inner_comm, C.inner_eigVecA_eigVecB]
lemma covDiff_apply_eigVecA :
    Matrix.toEuclideanLin (C.covN - C.covM) C.eigVecA = C.eigValA • C.eigVecA :=
  C.isSymmetric_covDiffLin.apply_eigenvectorBasis finrank_euclid2 1
lemma covDiff_apply_eigVecB :
    Matrix.toEuclideanLin (C.covN - C.covM) C.eigVecB = C.eigValB • C.eigVecB :=
  C.isSymmetric_covDiffLin.apply_eigenvectorBasis finrank_euclid2 0

/-- Expansion of any vector $\xi \in \mathbb{R}^2$ in the orthonormal eigenbasis $(a, b)$. -/
theorem eq_inner_eigVecA_add_eigVecB (ξ : EuclideanSpace ℝ (Fin 2)) :
    ξ = ⟪C.eigVecA, ξ⟫ • C.eigVecA + ⟪C.eigVecB, ξ⟫ • C.eigVecB := by
  have h := (C.isSymmetric_covDiffLin.eigenvectorBasis finrank_euclid2).sum_repr ξ
  simp only [OrthonormalBasis.repr_apply_apply, Fin.sum_univ_two] at h
  change (⟪C.eigVecB, ξ⟫ • C.eigVecB + ⟪C.eigVecA, ξ⟫ • C.eigVecA) = ξ at h
  rw [add_comm] at h; exact h.symm

private lemma toEuclideanLin_vecMulVec (u v ξ : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanLin (Matrix.vecMulVec (fun k ↦ u k) (fun k ↦ v k)) ξ = ⟪v, ξ⟫ • u := by
  ext p; change ((Matrix.vecMulVec (fun k ↦ u k) (fun k ↦ v k)) *ᵥ fun q ↦ ξ q) p = _
  simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
    EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two]; ring

/-- Spectral rank-one decomposition $N - M = \lambda_a (a \otimes a) + \lambda_b (b \otimes b)$. -/
theorem covN_sub_covM_eq_spectral :
    C.covN - C.covM = C.eigValA • rankOneSymm C.eigVecA + C.eigValB • rankOneSymm C.eigVecB := by
  apply Matrix.toEuclideanLin.injective
  refine (C.isSymmetric_covDiffLin.eigenvectorBasis finrank_euclid2).toBasis.ext fun k ↦ ?_
  fin_cases k
  · change Matrix.toEuclideanLin (C.covN - C.covM) C.eigVecB =
      Matrix.toEuclideanLin (C.eigValA • rankOneSymm C.eigVecA +
        C.eigValB • rankOneSymm C.eigVecB) C.eigVecB
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, rankOneSymm_def,
      toEuclideanLin_vecMulVec, C.covDiff_apply_eigVecB, C.inner_eigVecA_eigVecB,
      real_inner_self_eq_norm_sq, C.norm_eigVecB, one_pow, zero_smul, smul_zero, zero_add,
      one_smul]
  · change Matrix.toEuclideanLin (C.covN - C.covM) C.eigVecA =
      Matrix.toEuclideanLin (C.eigValA • rankOneSymm C.eigVecA +
        C.eigValB • rankOneSymm C.eigVecB) C.eigVecA
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, rankOneSymm_def,
      toEuclideanLin_vecMulVec, C.covDiff_apply_eigVecA, C.inner_eigVecB_eigVecA,
      real_inner_self_eq_norm_sq, C.norm_eigVecA, one_pow, zero_smul, smul_zero, add_zero,
      one_smul]

lemma det_covN_sub_covM_eq_mul_eigVal : (C.covN - C.covM).det = C.eigValA * C.eigValB := by
  have hsq : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ = 1 → v 0 ^ 2 + v 1 ^ 2 = 1 := fun v hv ↦ by
    have h := congrArg (· ^ 2) hv
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)), one_pow] at h
    exact h
  have horth : C.eigVecA 0 * C.eigVecB 0 + C.eigVecA 1 * C.eigVecB 1 = 0 := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm] using
      C.inner_eigVecA_eigVecB
  have ha := hsq _ C.norm_eigVecA; have hb := hsq _ C.norm_eigVecB
  rw [C.covN_sub_covM_eq_spectral, Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.smul_apply, rankOneSymm_apply, smul_eq_mul]
  calc (C.eigValA * (C.eigVecA 0 * C.eigVecA 0) + C.eigValB * (C.eigVecB 0 * C.eigVecB 0)) *
        (C.eigValA * (C.eigVecA 1 * C.eigVecA 1) + C.eigValB * (C.eigVecB 1 * C.eigVecB 1)) -
        (C.eigValA * (C.eigVecA 0 * C.eigVecA 1) + C.eigValB * (C.eigVecB 0 * C.eigVecB 1)) *
        (C.eigValA * (C.eigVecA 1 * C.eigVecA 0) + C.eigValB * (C.eigVecB 1 * C.eigVecB 0))
      = C.eigValA * C.eigValB *
          ((C.eigVecA 0 ^ 2 + C.eigVecA 1 ^ 2) * (C.eigVecB 0 ^ 2 + C.eigVecB 1 ^ 2) -
            (C.eigVecA 0 * C.eigVecB 0 + C.eigVecA 1 * C.eigVecB 1) ^ 2) := by ring
    _ = C.eigValA * C.eigValB := by rw [ha, hb, horth]; ring

/-- Opposite-sign eigenvalue inequalities $\lambda_a < 0 < \lambda_b$. -/
theorem eigValA_neg_and_eigValB_pos : C.eigValA < 0 ∧ 0 < C.eigValB := by
  have hant : C.eigValA ≤ C.eigValB :=
    C.isSymmetric_covDiffLin.eigenvalues_antitone finrank_euclid2 (by decide : (0 : Fin 2) ≤ 1)
  have hmul : C.eigValA * C.eigValB < 0 :=
    C.det_covN_sub_covM_eq_mul_eigVal ▸ C.det_covN_sub_covM_neg
  rcases mul_neg_iff.mp hmul with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> [linarith; exact ⟨ha, hb⟩]

lemma eigValA_neg : C.eigValA < 0 := C.eigValA_neg_and_eigValB_pos.1
lemma eigValB_pos : 0 < C.eigValB := C.eigValA_neg_and_eigValB_pos.2

lemma covDiff_quadForm (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪v, Matrix.toEuclideanLin (C.covN - C.covM) v⟫ =
      C.cᵧ * ⟪C.y₁, v⟫ ^ 2 - C.cₓ * ⟪C.x₁, v⟫ ^ 2 := by
  rw [C.covN_eq_cᵧ_smul, C.covM_eq_cₓ_smul, map_sub, map_smul, map_smul]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, rankOneSymm_def, toEuclideanLin_vecMulVec,
    inner_sub_right, real_inner_smul_right, real_inner_comm v C.y₁, real_inner_comm v C.x₁]; ring

/-- Non-orthogonality $\langle b, y_1 \rangle \ne 0$. -/
theorem inner_eigVecB_y₁_ne_zero : ⟪C.eigVecB, C.y₁⟫ ≠ 0 := fun h0 ↦ by
  have hq := C.covDiff_quadForm C.eigVecB
  rw [C.covDiff_apply_eigVecB, real_inner_smul_right, real_inner_self_eq_norm_sq, C.norm_eigVecB,
    real_inner_comm C.eigVecB C.y₁, h0] at hq
  nlinarith [C.eigValB_pos, C.cₓ_pos, sq_nonneg ⟪C.x₁, C.eigVecB⟫]

/-- Non-orthogonality $\langle a, x_1 \rangle \ne 0$. -/
theorem inner_eigVecA_x₁_ne_zero : ⟪C.eigVecA, C.x₁⟫ ≠ 0 := fun h0 ↦ by
  have hq := C.covDiff_quadForm C.eigVecA
  rw [C.covDiff_apply_eigVecA, real_inner_smul_right, real_inner_self_eq_norm_sq, C.norm_eigVecA,
    real_inner_comm C.eigVecA C.x₁, h0] at hq
  nlinarith [C.eigValA_neg, C.cᵧ_pos, sq_nonneg ⟪C.y₁, C.eigVecA⟫]

/-- Non-vanishing denominator $\langle b, y_1 - y_2 \rangle \ne 0$. -/
theorem inner_eigVecB_y₁_sub_y₂_ne_zero : ⟪C.eigVecB, C.y₁ - C.y₂⟫ ≠ 0 := by
  rw [C.y₂_eq_neg_cᵧ_smul, sub_neg_eq_add,
    show C.y₁ + C.cᵧ • C.y₁ = (1 + C.cᵧ) • C.y₁ by rw [add_smul, one_smul], real_inner_smul_right]
  exact mul_ne_zero (by linarith [C.cᵧ_pos]) C.inner_eigVecB_y₁_ne_zero

/-- Non-vanishing denominator $\langle a, x_1 - x_2 \rangle \ne 0$. -/
theorem inner_eigVecA_x₁_sub_x₂_ne_zero : ⟪C.eigVecA, C.x₁ - C.x₂⟫ ≠ 0 := by
  rw [C.x₂_eq_neg_cₓ_smul, sub_neg_eq_add,
    show C.x₁ + C.cₓ • C.x₁ = (1 + C.cₓ) • C.x₁ by rw [add_smul, one_smul], real_inner_smul_right]
  exact mul_ne_zero (by linarith [C.cₓ_pos]) C.inner_eigVecA_x₁_ne_zero

end TwoPointConfig

end Configuration

/-! ### 3. Case (A) and Acute-Quadrilateral Weight Nonnegativity -/

section CaseA

namespace TwoPointConfig

variable (C : TwoPointConfig)

/-- Case (A) quadratic potential $u_A(\xi) = \frac{1}{2}(\langle b, \xi \rangle^2 -
\langle a, \xi \rangle^2)$. -/
noncomputable def uA (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (⟪C.eigVecB, ξ⟫ ^ 2 - ⟪C.eigVecA, ξ⟫ ^ 2)

/-- Junction points $z_{ij} = \langle a, x_i \rangle a + \langle b, y_j \rangle b$. -/
noncomputable def zPt (i j : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  ⟪C.eigVecA, C.x i⟫ • C.eigVecA + ⟪C.eigVecB, C.y j⟫ • C.eigVecB

/-- Four-atom weights $\gamma_{ij} = \mu_i \frac{\langle b, y_{1-j} - x_i \rangle}
{\langle b, y_{1-j} - y_j \rangle}$ for $i, j \in \mathrm{Fin}\,2$. -/
noncomputable def γ (i j : Fin 2) : ℝ :=
  C.μWeight i * (⟪C.eigVecB, C.y (1 - j) - C.x i⟫ / ⟪C.eigVecB, C.y (1 - j) - C.y j⟫)

/-- Sign-invariance of $\gamma_{ij}$ under negating the unit eigenvector $b \mapsto -b$. -/
theorem γ_neg_eigVecB (i j : Fin 2) :
    C.μWeight i *
        (⟪-C.eigVecB, C.y (1 - j) - C.x i⟫ / ⟪-C.eigVecB, C.y (1 - j) - C.y j⟫) = C.γ i j := by
  simp only [γ, inner_neg_left, neg_div_neg_eq]

private lemma inner_eigVecB_y_diff_ne_zero (j : Fin 2) :
    ⟪C.eigVecB, C.y (1 - j) - C.y j⟫ ≠ 0 := by
  fin_cases j
  · change ⟪C.eigVecB, C.y₂ - C.y₁⟫ ≠ 0
    rw [show C.y₂ - C.y₁ = -(C.y₁ - C.y₂) by abel, inner_neg_right, neg_ne_zero]
    exact C.inner_eigVecB_y₁_sub_y₂_ne_zero
  · exact C.inner_eigVecB_y₁_sub_y₂_ne_zero

private lemma inner_eigVecA_x_diff_ne_zero (i : Fin 2) :
    ⟪C.eigVecA, C.x (1 - i) - C.x i⟫ ≠ 0 := by
  fin_cases i
  · change ⟪C.eigVecA, C.x₂ - C.x₁⟫ ≠ 0
    rw [show C.x₂ - C.x₁ = -(C.x₁ - C.x₂) by abel, inner_neg_right, neg_ne_zero]
    exact C.inner_eigVecA_x₁_sub_x₂_ne_zero
  · exact C.inner_eigVecA_x₁_sub_x₂_ne_zero

/-- Row marginal identity $\sum_{j \in \mathrm{Fin}\,2} \gamma_{ij} = \mu_i$. -/
theorem sum_γ_right (i : Fin 2) : ∑ j : Fin 2, C.γ i j = C.μWeight i := by
  rw [Fin.sum_univ_two]; dsimp [γ]
  have h1 : ⟪C.eigVecB, C.y 0 - C.y 1⟫ = -⟪C.eigVecB, C.y 1 - C.y 0⟫ := by
    rw [← inner_neg_right, neg_sub]
  have hneg : ⟪C.eigVecB, C.y 1 - C.y 0⟫ ≠ 0 := by
    simpa using C.inner_eigVecB_y_diff_ne_zero 0
  rw [h1, div_neg, ← mul_add,
    show ⟪C.eigVecB, C.y 1 - C.x i⟫ / ⟪C.eigVecB, C.y 1 - C.y 0⟫ +
      -(⟪C.eigVecB, C.y 0 - C.x i⟫ / ⟪C.eigVecB, C.y 1 - C.y 0⟫) = 1 by
        field_simp [hneg]; rw [inner_sub_right, inner_sub_right, inner_sub_right]; ring, mul_one]

private lemma weight_eq_inner_helper {p₁ p₂ e : EuclideanSpace ℝ (Fin 2)} (hp₁ : p₁ ≠ 0) {c : ℝ}
    (hc : 0 < c) (hp₂ : p₂ = -(c • p₁)) (he : ⟪e, p₁⟫ ≠ 0) (k : Fin 2) :
    (‖if 1 - k = 0 then p₁ else p₂‖ / (‖p₁‖ + ‖p₂‖)) =
      ⟪e, if 1 - k = 0 then p₁ else p₂⟫ /
        ⟪e, (if 1 - k = 0 then p₁ else p₂) - (if k = 0 then p₁ else p₂)⟫ := by
  have hn₁ : 0 < ‖p₁‖ := norm_pos_iff.mpr hp₁
  have hnorm : ‖-(c • p₁)‖ = c * ‖p₁‖ := by rw [norm_neg, norm_smul, Real.norm_of_nonneg hc.le]
  have h1c : (1 + c : ℝ) ≠ 0 := by linarith
  fin_cases k
  · change ‖p₂‖ / (‖p₁‖ + ‖p₂‖) = ⟪e, p₂⟫ / ⟪e, p₂ - p₁⟫
    rw [hp₂, hnorm, show -(c • p₁) - p₁ = -(1 + c) • p₁ by rw [neg_smul, add_smul, one_smul]; abel,
      inner_neg_right, real_inner_smul_right, real_inner_smul_right]
    field_simp [he, hn₁.ne', h1c]
  · change ‖p₁‖ / (‖p₁‖ + ‖p₂‖) = ⟪e, p₁⟫ / ⟪e, p₁ - p₂⟫
    rw [hp₂, hnorm, show p₁ - -(c • p₁) = (1 + c) • p₁ by rw [sub_neg_eq_add, add_smul, one_smul],
      real_inner_smul_right]
    field_simp [he, hn₁.ne', h1c]

private lemma μWeight_eq_inner_eigVecA (i : Fin 2) :
    C.μWeight i = ⟪C.eigVecA, C.x (1 - i)⟫ / ⟪C.eigVecA, C.x (1 - i) - C.x i⟫ :=
  weight_eq_inner_helper C.hx₁ C.cₓ_pos C.x₂_eq_neg_cₓ_smul C.inner_eigVecA_x₁_ne_zero i
private lemma νWeight_eq_inner_eigVecB (j : Fin 2) :
    C.νWeight j = ⟪C.eigVecB, C.y (1 - j)⟫ / ⟪C.eigVecB, C.y (1 - j) - C.y j⟫ :=
  weight_eq_inner_helper C.hy₁ C.cᵧ_pos C.y₂_eq_neg_cᵧ_smul C.inner_eigVecB_y₁_ne_zero j

private lemma inner_covM_eigVecA_eigVecB :
    ∑ p : Fin 2, ∑ q : Fin 2, C.eigVecA p * C.eigVecB q * C.covM p q =
      ∑ p : Fin 2, ∑ q : Fin 2, C.eigVecA p * C.eigVecB q * C.covN p q := by
  have h0 : ⟪C.eigVecA, Matrix.toEuclideanLin (C.covN - C.covM) C.eigVecB⟫ = 0 := by
    rw [C.covDiff_apply_eigVecB, real_inner_smul_right, C.inner_eigVecA_eigVecB, mul_zero]
  have h1 : ⟪C.eigVecA, Matrix.toEuclideanLin (C.covN - C.covM) C.eigVecB⟫ =
      (∑ p : Fin 2, ∑ q : Fin 2, C.eigVecA p * C.eigVecB q * C.covN p q) -
        ∑ p : Fin 2, ∑ q : Fin 2, C.eigVecA p * C.eigVecB q * C.covM p q := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,
      show Matrix.toEuclideanLin (C.covN - C.covM) C.eigVecB =
        WithLp.toLp 2 ((C.covN - C.covM) *ᵥ fun q ↦ C.eigVecB q) by rfl]
    simp [dotProduct, Matrix.mulVec, Matrix.sub_apply, Fin.sum_univ_two]; ring
  linarith

/-- Symmetric formula for the four-atom weights:
$\gamma_{ij} = \nu_j \frac{\langle a, x_{1-i} - y_j \rangle}{\langle a, x_{1-i} - x_i \rangle}$. -/
theorem γ_eq_νWeight_mul (i j : Fin 2) :
    C.γ i j =
      C.νWeight j * (⟪C.eigVecA, C.x (1 - i) - C.y j⟫ / ⟪C.eigVecA, C.x (1 - i) - C.x i⟫) := by
  have hda := C.inner_eigVecA_x_diff_ne_zero i; have hdb := C.inner_eigVecB_y_diff_ne_zero j
  have hMN_xy : ⟪C.eigVecA, C.x (1 - i)⟫ * ⟪C.eigVecB, C.x i⟫ =
      ⟪C.eigVecA, C.y j⟫ * ⟪C.eigVecB, C.y (1 - j)⟫ := by
    have hcov := C.inner_covM_eigVecA_eigVecB
    have hM_ij : C.covM = -Matrix.vecMulVec (fun k ↦ C.x (1 - i) k) (fun k ↦ C.x i k) := by
      fin_cases i <;> [exact C.covM_eq_neg_vecMulVec.2; exact C.covM_eq_neg_vecMulVec.1]
    have hN_ij : C.covN = -Matrix.vecMulVec (fun k ↦ C.y j k) (fun k ↦ C.y (1 - j) k) := by
      fin_cases j <;> [exact C.covN_eq_neg_vecMulVec.1; exact C.covN_eq_neg_vecMulVec.2]
    rw [hM_ij, hN_ij] at hcov
    simp only [Matrix.neg_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, star_trivial] at hcov ⊢
    linarith
  rw [γ, C.μWeight_eq_inner_eigVecA i, C.νWeight_eq_inner_eigVecB j, div_mul_div_comm,
    div_mul_div_comm, div_eq_div_iff (mul_ne_zero hda hdb) (mul_ne_zero hdb hda)]
  simp only [inner_sub_right]
  linear_combination (⟪C.eigVecA, C.x (1 - i)⟫ - ⟪C.eigVecA, C.x i⟫) *
    (⟪C.eigVecB, C.y (1 - j)⟫ - ⟪C.eigVecB, C.y j⟫) * (-hMN_xy)

/-- Column marginal identity $\sum_{i \in \mathrm{Fin}\,2} \gamma_{ij} = \nu_j$. -/
theorem sum_γ_left (j : Fin 2) : ∑ i : Fin 2, C.γ i j = C.νWeight j := by
  simp_rw [C.γ_eq_νWeight_mul]; rw [Fin.sum_univ_two]
  have h1 : ⟪C.eigVecA, C.x 0 - C.x 1⟫ = -⟪C.eigVecA, C.x 1 - C.x 0⟫ := by
    rw [← inner_neg_right, neg_sub]
  have hneg : ⟪C.eigVecA, C.x 1 - C.x 0⟫ ≠ 0 := C.inner_eigVecA_x_diff_ne_zero 0
  rw [show (1 - 0 : Fin 2) = 1 by decide, show (1 - 1 : Fin 2) = 0 by decide, h1, div_neg,
    ← mul_add, show ⟪C.eigVecA, C.x 1 - C.y j⟫ / ⟪C.eigVecA, C.x 1 - C.x 0⟫ +
      -(⟪C.eigVecA, C.x 0 - C.y j⟫ / ⟪C.eigVecA, C.x 1 - C.x 0⟫) = 1 by
        field_simp [hneg]; rw [inner_sub_right, inner_sub_right, inner_sub_right]; ring, mul_one]

private noncomputable def orientedEigVecB : EuclideanSpace ℝ (Fin 2) :=
  if 0 ≤ ⟪C.eigVecB, C.y₁⟫ then C.eigVecB else -C.eigVecB
private lemma orientedEigVecB_eig :
    Matrix.toEuclideanLin (C.covN - C.covM) C.orientedEigVecB =
      C.eigValB • C.orientedEigVecB := by
  dsimp [orientedEigVecB]; split_ifs
  · exact C.covDiff_apply_eigVecB
  · rw [map_neg, C.covDiff_apply_eigVecB, smul_neg]
private lemma inner_orientedEigVecB_y₁_pos : 0 < ⟪C.orientedEigVecB, C.y₁⟫ := by
  dsimp [orientedEigVecB]; split_ifs with h
  · exact lt_of_le_of_ne h C.inner_eigVecB_y₁_ne_zero.symm
  · rw [inner_neg_left]; linarith
private lemma inner_orientedEigVecB_y₂_neg : ⟪C.orientedEigVecB, C.y₂⟫ < 0 := by
  rw [C.y₂_eq_neg_cᵧ_smul, inner_neg_right, real_inner_smul_right]
  linarith [mul_pos C.cᵧ_pos C.inner_orientedEigVecB_y₁_pos]
private lemma γ_eq_oriented (i j : Fin 2) :
    C.γ i j = C.μWeight i *
      (⟪C.orientedEigVecB, C.y (1 - j) - C.x i⟫ / ⟪C.orientedEigVecB, C.y (1 - j) - C.y j⟫) := by
  dsimp [orientedEigVecB]; split_ifs <;> [rfl; exact (C.γ_neg_eigVecB i j).symm]

private lemma inner_orientedEigVecB_x₁_eq :
    (C.eigValB + C.cₓ * ‖C.x₁‖ ^ 2) * ⟪C.orientedEigVecB, C.x₁⟫ =
      C.cᵧ * ⟪C.x₁, C.y₁⟫ * ⟪C.orientedEigVecB, C.y₁⟫ := by
  let b := C.orientedEigVecB
  have hbx := congrArg (fun u ↦ ⟪C.x₁, u⟫) C.orientedEigVecB_eig
  have hN : Matrix.toEuclideanLin (C.covN - C.covM) b =
      (C.cᵧ * ⟪C.y₁, b⟫) • C.y₁ - (C.cₓ * ⟪C.x₁, b⟫) • C.x₁ := by
    rw [C.covN_eq_cᵧ_smul, C.covM_eq_cₓ_smul, map_sub, map_smul, map_smul]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, rankOneSymm_def,
      toEuclideanLin_vecMulVec, smul_smul]
  rw [hN, inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm b C.y₁, real_inner_comm b C.x₁] at hbx
  change (C.eigValB + C.cₓ * ‖C.x₁‖ ^ 2) * ⟪b, C.x₁⟫ = C.cᵧ * ⟪C.x₁, C.y₁⟫ * ⟪b, C.y₁⟫
  linarith

private lemma eig_or {ξ : EuclideanSpace ℝ (Fin 2)} {μ : ℝ} (hξ : ξ ≠ 0)
    (hμ : Matrix.toEuclideanLin (C.covN - C.covM) ξ = μ • ξ) : μ = C.eigValA ∨ μ = C.eigValB := by
  have h1 := congrArg (fun u ↦ ⟪C.eigVecA, u⟫) hμ
  have h2 := congrArg (fun u ↦ ⟪C.eigVecB, u⟫) hμ
  rw [← C.isSymmetric_covDiffLin C.eigVecA ξ, C.covDiff_apply_eigVecA, real_inner_smul_left,
    real_inner_smul_right] at h1
  rw [← C.isSymmetric_covDiffLin C.eigVecB ξ, C.covDiff_apply_eigVecB, real_inner_smul_left,
    real_inner_smul_right] at h2
  by_cases ha : ⟪C.eigVecA, ξ⟫ = 0
  · have hb : ⟪C.eigVecB, ξ⟫ ≠ 0 := fun hb0 ↦ hξ (by
      rw [C.eq_inner_eigVecA_add_eigVecB ξ, ha, hb0, zero_smul, zero_smul, add_zero])
    exact Or.inr (mul_right_cancel₀ hb (by linarith))
  · exact Or.inl (mul_right_cancel₀ ha (by linarith)).symm

private lemma eig_pair_of_root {t : ℝ} (ht : 0 < t)
    (hvw : ⟪t⁻¹ • C.x₂ - C.y₂, C.y₁ - t • C.x₁⟫ = 0) :
    Matrix.toEuclideanLin (C.covN - C.covM) (t⁻¹ • C.x₂ - C.y₂) =
        ⟪t • C.x₁, t⁻¹ • C.x₂ - C.y₂⟫ • (t⁻¹ • C.x₂ - C.y₂) ∧
      Matrix.toEuclideanLin (C.covN - C.covM) (C.y₁ - t • C.x₁) =
        ⟪-C.y₂, C.y₁ - t • C.x₁⟫ • (C.y₁ - t • C.x₁) := by
  set v := t⁻¹ • C.x₂ - C.y₂; set w := C.y₁ - t • C.x₁
  have hmat1 : C.covN - C.covM = -(Matrix.vecMulVec (fun k ↦ C.y₂ k) (fun k ↦ C.y₁ k)) +
      Matrix.vecMulVec (fun k ↦ (t⁻¹ • C.x₂) k) (fun k ↦ (t • C.x₁) k) := by
    rw [C.covN_eq_neg_vecMulVec.2, C.covM_eq_neg_vecMulVec.2, sub_neg_eq_add]
    congr 1; ext p q; simp [Matrix.vecMulVec_apply, smul_eq_mul]; field_simp [ht.ne']
  have hmat2 : C.covN - C.covM = -(Matrix.vecMulVec (fun k ↦ C.y₁ k) (fun k ↦ C.y₂ k)) +
      Matrix.vecMulVec (fun k ↦ (t • C.x₁) k) (fun k ↦ (t⁻¹ • C.x₂) k) := by
    rw [C.covN_eq_neg_vecMulVec.1, C.covM_eq_neg_vecMulVec.1, sub_neg_eq_add]
    congr 1; ext p q; simp [Matrix.vecMulVec_apply, smul_eq_mul]; field_simp [ht.ne']
  refine ⟨?_, ?_⟩
  · rw [hmat1, map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply,
      toEuclideanLin_vecMulVec, toEuclideanLin_vecMulVec]
    have hy1v : ⟪C.y₁, v⟫ = ⟪t • C.x₁, v⟫ := by
      rw [show C.y₁ = w + t • C.x₁ by dsimp [w]; abel, inner_add_left,
        real_inner_comm v w, hvw, zero_add]
    rw [hy1v]; dsimp [v]; module
  · rw [hmat2, map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply,
      toEuclideanLin_vecMulVec, toEuclideanLin_vecMulVec]
    have hxw : ⟪t⁻¹ • C.x₂, w⟫ = ⟪C.y₂, w⟫ := by
      rw [show t⁻¹ • C.x₂ = v + C.y₂ by dsimp [v]; abel, inner_add_left, hvw, zero_add]
    rw [hxw, inner_neg_left]; dsimp [w]; module

private lemma cs_inner_lt_norm_mul (hxy : 0 < ⟪C.x₁, C.y₁⟫) :
    ⟪C.x₁, C.y₁⟫ ^ 2 < ‖C.x₁‖ ^ 2 * ‖C.y₁‖ ^ 2 := by
  have habs_lt : |⟪C.x₁, C.y₁⟫| < ‖C.x₁‖ * ‖C.y₁‖ := by
    refine lt_of_le_of_ne (abs_real_inner_le_norm C.x₁ C.y₁) fun heq ↦ ?_
    rw [abs_of_pos hxy] at heq
    have hsc : C.y₁ = (‖C.y₁‖ / ‖C.x₁‖) • C.x₁ := by
      calc C.y₁ = ‖C.x₁‖⁻¹ • (‖C.x₁‖ • C.y₁) := by rw [inv_smul_smul₀ C.norm_x₁_pos.ne']
        _ = ‖C.x₁‖⁻¹ • (‖C.y₁‖ • C.x₁) := by rw [inner_eq_norm_mul_iff_real.mp heq]
        _ = (‖C.y₁‖ / ‖C.x₁‖) • C.x₁ := by rw [smul_smul, div_eq_inv_mul]
    have h0 := Fintype.linearIndependent_iff.mp C.hlin ![‖C.y₁‖ / ‖C.x₁‖, -1] (by
      simpa [Fin.sum_univ_two, neg_smul, one_smul] using
        show (‖C.y₁‖ / ‖C.x₁‖) • C.x₁ + (-1 : ℝ) • C.y₁ = 0 by
          rw [← hsc, neg_smul, one_smul, add_neg_cancel]) 1
    norm_num at h0
  rw [abs_of_pos hxy] at habs_lt
  have hsq : ⟪C.x₁, C.y₁⟫ ^ 2 < (‖C.x₁‖ * ‖C.y₁‖) ^ 2 := by nlinarith
  linarith [show (‖C.x₁‖ * ‖C.y₁‖) ^ 2 = ‖C.x₁‖ ^ 2 * ‖C.y₁‖ ^ 2 by ring]

private lemma exists_pencil_roots (hxy : 0 < ⟪C.x₁, C.y₁⟫) :
    ∃ t₁ t₂ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧
      ⟪C.x₂ - C.y₂, C.y₁ - C.x₁⟫ = -(C.cᵧ * ⟪C.x₁, C.y₁⟫) * (1 - t₁) * (1 - t₂) ∧
      ⟪C.orientedEigVecB, C.y₁ - t₂ • C.x₁⟫ = 0 ∧
      ⟪t₁⁻¹ • C.x₂ - C.y₂, C.orientedEigVecB⟫ = 0 := by
  let A := C.cᵧ * ⟪C.x₁, C.y₁⟫; let B := -(C.cₓ * ‖C.x₁‖ ^ 2 + C.cᵧ * ‖C.y₁‖ ^ 2)
  let D := C.cₓ * ⟪C.x₁, C.y₁⟫; let g : ℝ → ℝ := fun t ↦ -(A * t ^ 2 + B * t + D)
  have hg_eq : ∀ t : ℝ, t ≠ 0 → g t = t * ⟪t⁻¹ • C.x₂ - C.y₂, C.y₁ - t • C.x₁⟫ := fun t ht ↦ by
    rw [C.x₂_eq_neg_cₓ_smul, C.y₂_eq_neg_cᵧ_smul]
    simp only [smul_neg, sub_neg_eq_add, inner_add_left, inner_sub_right, inner_neg_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm C.x₁ C.y₁]
    dsimp [g, A, B, D]; field_simp [ht]; ring
  have hdisc : 0 < B ^ 2 - 4 * A * D := by
    rw [show B ^ 2 - 4 * A * D = (C.cₓ * ‖C.x₁‖ ^ 2 - C.cᵧ * ‖C.y₁‖ ^ 2) ^ 2 +
        4 * C.cₓ * C.cᵧ * (‖C.x₁‖ ^ 2 * ‖C.y₁‖ ^ 2 - ⟪C.x₁, C.y₁⟫ ^ 2) by dsimp [A, B, D]; ring]
    nlinarith [sq_nonneg (C.cₓ * ‖C.x₁‖ ^ 2 - C.cᵧ * ‖C.y₁‖ ^ 2),
      mul_pos C.cₓ_pos C.cᵧ_pos, C.cs_inner_lt_norm_mul hxy]
  set sqD := Real.sqrt (B ^ 2 - 4 * A * D)
  have hsqD_pos : 0 < sqD := Real.sqrt_pos.mpr hdisc
  have hsqD_sq : sqD ^ 2 = B ^ 2 - 4 * A * D := Real.sq_sqrt hdisc.le
  have hA_pos : 0 < A := mul_pos C.cᵧ_pos hxy
  set t₁ := (-B - sqD) / (2 * A); set t₂ := (-B + sqD) / (2 * A)
  have ht₁_lt_t₂ : t₁ < t₂ := div_lt_div_of_pos_right (by linarith) (mul_pos two_pos hA_pos)
  have ht₁_pos : 0 < t₁ := by
    have hB : B < 0 := by
      dsimp [B]; linarith [mul_pos C.cₓ_pos (sq_pos_of_pos C.norm_x₁_pos),
        mul_pos C.cᵧ_pos (sq_pos_of_pos C.norm_y₁_pos)]
    have hAD : 0 < 4 * A * D := mul_pos (mul_pos (by positivity) hA_pos) (mul_pos C.cₓ_pos hxy)
    have hnum : sqD ^ 2 < (-B) ^ 2 := by rw [hsqD_sq]; linarith
    exact div_pos (by nlinarith [hB, hsqD_pos]) (mul_pos two_pos hA_pos)
  have ht₂_pos : 0 < t₂ := ht₁_pos.trans ht₁_lt_t₂
  have hg_fac : ∀ t : ℝ, g t = -A * (t - t₁) * (t - t₂) := fun t ↦ by
    dsimp [g, t₁, t₂]; field_simp [hA_pos.ne']; linear_combination hsqD_sq.symm
  have hvw_zero : ∀ t : ℝ, 0 < t → (t = t₁ ∨ t = t₂) →
      ⟪t⁻¹ • C.x₂ - C.y₂, C.y₁ - t • C.x₁⟫ = 0 := fun t ht hroot ↦ by
    have h := hg_eq t ht.ne'
    have hz : -A * (t - t₁) * (t - t₂) = 0 := by rcases hroot with rfl | rfl <;> simp
    rw [hg_fac, hz] at h; exact (mul_eq_zero.mp h.symm).resolve_left ht.ne'
  have hv₁_eig := C.eig_pair_of_root ht₁_pos (hvw_zero t₁ ht₁_pos (Or.inl rfl))
  have hv₂_eig := C.eig_pair_of_root ht₂_pos (hvw_zero t₂ ht₂_pos (Or.inr rfl))
  have hne_v : ∀ t : ℝ, t⁻¹ • C.x₂ - C.y₂ ≠ 0 := fun t h0 ↦
    C.cᵧ_pos.ne' (Fintype.linearIndependent_iff.mp C.hlin ![-(t⁻¹ * C.cₓ), C.cᵧ] (by
      rw [C.x₂_eq_neg_cₓ_smul, C.y₂_eq_neg_cᵧ_smul] at h0
      simpa [Fin.sum_univ_two, smul_neg, neg_smul, smul_smul, sub_eq_add_neg] using h0) 1)
  have hne_w : ∀ t : ℝ, C.y₁ - t • C.x₁ ≠ 0 := fun t h0 ↦ by
    have h1 := Fintype.linearIndependent_iff.mp C.hlin ![-t, 1] (by
      rw [sub_eq_add_neg, add_comm] at h0; simpa [Fin.sum_univ_two, neg_smul, one_smul] using h0) 1
    norm_num at h1
  have hdiff_eig : ∀ t : ℝ, t ≠ 0 →
      ⟪-C.y₂, C.y₁ - t • C.x₁⟫ - ⟪t • C.x₁, t⁻¹ • C.x₂ - C.y₂⟫ = -2 * A * t - B := fun t ht ↦ by
    rw [C.x₂_eq_neg_cₓ_smul, C.y₂_eq_neg_cᵧ_smul]
    simp only [smul_neg, neg_neg, sub_neg_eq_add, inner_sub_right, inner_add_right,
      inner_neg_right, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm C.x₁ C.y₁]
    dsimp [A, B]; field_simp [ht]; ring
  have hdiff₁ : 0 < ⟪-C.y₂, C.y₁ - t₁ • C.x₁⟫ - ⟪t₁ • C.x₁, t₁⁻¹ • C.x₂ - C.y₂⟫ := by
    rw [hdiff_eig t₁ ht₁_pos.ne',
      show -2 * A * t₁ - B = sqD by dsimp [t₁]; field_simp [hA_pos.ne']; ring]; exact hsqD_pos
  have hdiff₂ : ⟪-C.y₂, C.y₁ - t₂ • C.x₁⟫ - ⟪t₂ • C.x₁, t₂⁻¹ • C.x₂ - C.y₂⟫ < 0 := by
    rw [hdiff_eig t₂ ht₂_pos.ne',
      show -2 * A * t₂ - B = -sqD by dsimp [t₂]; field_simp [hA_pos.ne']; ring]; linarith
  have hv₁_A : ⟪t₁ • C.x₁, t₁⁻¹ • C.x₂ - C.y₂⟫ = C.eigValA := by
    rcases C.eig_or (hne_v t₁) hv₁_eig.1 with h1 | h1 <;>
      rcases C.eig_or (hne_w t₁) hv₁_eig.2 with h2 | h2 <;>
      linarith [C.eigValA_neg, C.eigValB_pos, hdiff₁]
  have hw₂_A : ⟪-C.y₂, C.y₁ - t₂ • C.x₁⟫ = C.eigValA := by
    rcases C.eig_or (hne_v t₂) hv₂_eig.1 with h1 | h1 <;>
      rcases C.eig_or (hne_w t₂) hv₂_eig.2 with h2 | h2 <;>
      linarith [C.eigValA_neg, C.eigValB_pos, hdiff₂]
  have horth_b : ∀ {ξ : EuclideanSpace ℝ (Fin 2)},
      Matrix.toEuclideanLin (C.covN - C.covM) ξ = C.eigValA • ξ →
      ⟪C.orientedEigVecB, ξ⟫ = 0 := fun {ξ} hξ ↦ by
    have h1 := congrArg (fun u ↦ ⟪C.orientedEigVecB, u⟫) hξ
    rw [← C.isSymmetric_covDiffLin C.orientedEigVecB ξ, C.orientedEigVecB_eig,
      real_inner_smul_left, real_inner_smul_right] at h1
    exact (mul_eq_zero.mp (by linarith)).resolve_left
      (sub_ne_zero.mpr (C.eigValA_neg.trans C.eigValB_pos).ne')
  refine ⟨t₁, t₂, ht₁_pos, ht₁_lt_t₂, ?_, horth_b (hw₂_A ▸ hv₂_eig.2), ?_⟩
  · have hg1 := hg_eq 1 one_ne_zero; rw [hg_fac] at hg1
    simpa [one_mul, inv_one, one_smul] using hg1.symm
  · rw [real_inner_comm]; exact horth_b (hv₁_A ▸ hv₁_eig.1)

private lemma neg_mul_sub_mul_sub_nonneg_iff {A t₁ t₂ : ℝ} (hA : 0 < A) (hlt : t₁ < t₂) :
    (0 ≤ -A * (1 - t₁) * (1 - t₂) ↔ t₁ ≤ 1 ∧ 1 ≤ t₂) ∧
      (-A * (1 - t₁) * (1 - t₂) < 0 ↔ 1 < t₁ ∨ t₂ < 1) := by
  have h12 : 0 ≤ -A * (1 - t₁) * (1 - t₂) ↔ t₁ ≤ 1 ∧ 1 ≤ t₂ := by
    refine ⟨fun hp ↦ ?_, fun ⟨h1t, ht2⟩ ↦
      mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr h1t))
        (sub_nonpos.mpr ht2)⟩
    have hmul : (1 - t₁) * (1 - t₂) ≤ 0 := by nlinarith
    exact ⟨not_lt.mp fun h ↦ by
        have := mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (h.trans hlt)); linarith,
      not_lt.mp fun h ↦ by
        have := mul_pos (sub_pos.mpr (hlt.trans h)) (sub_pos.mpr h); linarith⟩
  refine ⟨h12, ⟨fun hlt0 ↦ ?_, fun hor ↦ lt_of_not_ge fun hge ↦ by
      rcases hor with h | h <;> linarith [h12.mp hge]⟩⟩
  rcases not_and_or.mp fun h ↦ not_le_of_gt hlt0 (h12.mpr h) with h | h
  · exact Or.inl (lt_of_not_ge h)
  · exact Or.inr (lt_of_not_ge h)

private lemma lemma_positive_rij_pos_inner (hxy : 0 < ⟪C.x₁, C.y₁⟫) :
    0 ≤ ⟪C.x₂ - C.y₂, C.y₁ - C.x₁⟫ ↔ ∀ i j : Fin 2, 0 ≤ C.γ i j := by
  let b := C.orientedEigVecB
  have hb_y1 := C.inner_orientedEigVecB_y₁_pos; have hb_y2 := C.inner_orientedEigVecB_y₂_neg
  have hb_y12 : 0 < ⟪b, C.y₁ - C.y₂⟫ := by rw [inner_sub_right]; linarith
  have hbx₁_pos : 0 < ⟪b, C.x₁⟫ := pos_of_mul_pos_right (C.inner_orientedEigVecB_x₁_eq ▸
    mul_pos (mul_pos C.cᵧ_pos hxy) hb_y1)
    (by linarith [C.eigValB_pos, mul_pos C.cₓ_pos (sq_pos_of_pos C.norm_x₁_pos)])
  have hbx₂_neg : ⟪b, C.x₂⟫ < 0 := by
    rw [C.x₂_eq_neg_cₓ_smul, inner_neg_right, real_inner_smul_right]
    linarith [mul_pos C.cₓ_pos hbx₁_pos]
  obtain ⟨t₁, t₂, ht₁_pos, ht₁_lt_t₂, hfac, hb_w₂, hb_v₁⟩ := C.exists_pencil_roots hxy
  have hγ₀₁_iff : 0 ≤ C.γ 0 1 ↔ 0 ≤ ⟪b, C.y₁ - C.x₁⟫ := by
    rw [C.γ_eq_oriented]; change 0 ≤ C.μWeight 0 * (⟪b, C.y₁ - C.x₁⟫ / ⟪b, C.y₁ - C.y₂⟫) ↔ _
    rw [mul_div_assoc', mul_comm (C.μWeight 0), ← mul_div_assoc',
      mul_nonneg_iff_of_pos_right (div_pos (C.μWeight_pos 0) hb_y12)]
  have hγ₁₀_iff : 0 ≤ C.γ 1 0 ↔ 0 ≤ ⟪C.x₂ - C.y₂, b⟫ := by
    rw [C.γ_eq_oriented]; change 0 ≤ C.μWeight 1 * (⟪b, C.y₂ - C.x₂⟫ / ⟪b, C.y₂ - C.y₁⟫) ↔ _
    have hn : ⟪b, C.y₂ - C.x₂⟫ = -⟪C.x₂ - C.y₂, b⟫ := by
      rw [inner_sub_right, inner_sub_left, real_inner_comm b C.y₂, real_inner_comm b C.x₂]; ring
    have hd : ⟪b, C.y₂ - C.y₁⟫ = -⟪b, C.y₁ - C.y₂⟫ := by rw [← inner_neg_right, neg_sub]
    rw [hn, hd, neg_div_neg_eq, mul_div_assoc', mul_comm (C.μWeight 1), ← mul_div_assoc',
      mul_nonneg_iff_of_pos_right (div_pos (C.μWeight_pos 1) hb_y12)]
  have hf1_rel : ⟪b, C.y₁ - C.x₁⟫ = (t₂ - 1) * ⟪b, C.x₁⟫ := by
    have h0 : ⟪b, C.y₁⟫ - t₂ * ⟪b, C.x₁⟫ = 0 := by
      simpa [b, inner_sub_right, real_inner_smul_right] using hb_w₂
    rw [inner_sub_right]; linarith
  have hf2_rel : ⟪C.x₂ - C.y₂, b⟫ = (1 - t₁⁻¹) * ⟪b, C.x₂⟫ := by
    have h0 : t₁⁻¹ * ⟪b, C.x₂⟫ - ⟪b, C.y₂⟫ = 0 := by
      have hv := hb_v₁; rw [real_inner_comm] at hv
      simpa [b, inner_sub_right, real_inner_smul_right] using hv
    rw [inner_sub_left, real_inner_comm b C.x₂, real_inner_comm b C.y₂]; linarith
  have hiff := neg_mul_sub_mul_sub_nonneg_iff (mul_pos C.cᵧ_pos hxy) ht₁_lt_t₂
  rw [hfac]; constructor
  · intro hg1; obtain ⟨ht₁_le, hle_t₂⟩ := hiff.1.mp hg1
    intro i j; fin_cases i <;> fin_cases j
    · rw [C.γ_eq_oriented]; change 0 ≤ C.μWeight 0 * (⟪b, C.y₂ - C.x₁⟫ / ⟪b, C.y₂ - C.y₁⟫)
      rw [inner_sub_right, inner_sub_right]
      exact mul_nonneg (C.μWeight_pos 0).le (div_nonneg_of_nonpos (by linarith) (by linarith))
    · exact hγ₀₁_iff.mpr (hf1_rel ▸ mul_nonneg (by linarith) hbx₁_pos.le)
    · exact hγ₁₀_iff.mpr (hf2_rel ▸ mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr ((one_le_inv₀ ht₁_pos).mpr ht₁_le)) hbx₂_neg.le)
    · rw [C.γ_eq_oriented]; change 0 ≤ C.μWeight 1 * (⟪b, C.y₁ - C.x₂⟫ / ⟪b, C.y₁ - C.y₂⟫)
      rw [inner_sub_right, inner_sub_right]
      exact mul_nonneg (C.μWeight_pos 1).le (div_nonneg (by linarith) (by linarith))
  · intro hnn; by_contra hg1_lt; push Not at hg1_lt
    rcases hiff.2.mp hg1_lt with hlt1 | hlt2
    · exact not_le_of_gt (hf2_rel ▸ mul_neg_of_pos_of_neg
        (sub_pos.mpr (inv_lt_one_of_one_lt₀ hlt1)) hbx₂_neg) (hγ₁₀_iff.mp (hnn 1 0))
    · exact not_le_of_gt (hf1_rel ▸ mul_neg_of_neg_of_pos (by linarith) hbx₁_pos)
        (hγ₀₁_iff.mp (hnn 0 1))

private lemma lemma_positive_rij_zero_inner (hxy : ⟪C.x₁, C.y₁⟫ = 0) :
    0 ≤ ⟪C.x₂ - C.y₂, C.y₁ - C.x₁⟫ ∧ ∀ i j : Fin 2, 0 ≤ C.γ i j := by
  refine ⟨(C.angle_fst_pos_of_inner_nonpos hxy.le).le, ?_⟩
  let b := C.orientedEigVecB
  have hbx₁ : ⟪b, C.x₁⟫ = 0 := (mul_eq_zero.mp (by
    have := C.inner_orientedEigVecB_x₁_eq; rwa [hxy, mul_zero, zero_mul] at this)).resolve_left
    (by linarith [C.eigValB_pos, mul_pos C.cₓ_pos (sq_pos_of_pos C.norm_x₁_pos)])
  have hbx₂ : ⟪b, C.x₂⟫ = 0 := by
    rw [C.x₂_eq_neg_cₓ_smul, inner_neg_right, real_inner_smul_right, hbx₁, mul_zero, neg_zero]
  intro i j; fin_cases i <;> fin_cases j <;> rw [C.γ_eq_oriented]
  · change 0 ≤ C.μWeight 0 * (⟪b, C.y₂ - C.x₁⟫ / ⟪b, C.y₂ - C.y₁⟫)
    rw [inner_sub_right, hbx₁, sub_zero, inner_sub_right]
    exact mul_nonneg (C.μWeight_pos 0).le (div_nonneg_of_nonpos C.inner_orientedEigVecB_y₂_neg.le
      (by linarith [C.inner_orientedEigVecB_y₁_pos, C.inner_orientedEigVecB_y₂_neg]))
  · change 0 ≤ C.μWeight 0 * (⟪b, C.y₁ - C.x₁⟫ / ⟪b, C.y₁ - C.y₂⟫)
    rw [inner_sub_right, hbx₁, sub_zero, inner_sub_right]
    exact mul_nonneg (C.μWeight_pos 0).le (div_nonneg C.inner_orientedEigVecB_y₁_pos.le
      (by linarith [C.inner_orientedEigVecB_y₁_pos, C.inner_orientedEigVecB_y₂_neg]))
  · change 0 ≤ C.μWeight 1 * (⟪b, C.y₂ - C.x₂⟫ / ⟪b, C.y₂ - C.y₁⟫)
    rw [inner_sub_right, hbx₂, sub_zero, inner_sub_right]
    exact mul_nonneg (C.μWeight_pos 1).le (div_nonneg_of_nonpos C.inner_orientedEigVecB_y₂_neg.le
      (by linarith [C.inner_orientedEigVecB_y₁_pos, C.inner_orientedEigVecB_y₂_neg]))
  · change 0 ≤ C.μWeight 1 * (⟪b, C.y₁ - C.x₂⟫ / ⟪b, C.y₁ - C.y₂⟫)
    rw [inner_sub_right, hbx₂, sub_zero, inner_sub_right]
    exact mul_nonneg (C.μWeight_pos 1).le (div_nonneg C.inner_orientedEigVecB_y₁_pos.le
      (by linarith [C.inner_orientedEigVecB_y₁_pos, C.inner_orientedEigVecB_y₂_neg]))

private def swapX : TwoPointConfig where
  x₁ := C.x₂; x₂ := C.x₁; y₁ := C.y₁; y₂ := C.y₂
  hx₁ := C.hx₂; hx₂ := C.hx₁; hy₁ := C.hy₁; hy₂ := C.hy₂
  h0x := openSegment_symm ℝ C.x₁ C.x₂ ▸ C.h0x; h0y := C.h0y
  hlin := by
    rw [C.x₂_eq_neg_cₓ_smul, Fintype.linearIndependent_iff]; intro g hg i
    have hcoeff := Fintype.linearIndependent_iff.mp C.hlin ![-C.cₓ * g 0, g 1] (by
      have h0 : g 0 • (-(C.cₓ • C.x₁)) + g 1 • C.y₁ = 0 := by simpa [Fin.sum_univ_two] using hg
      simpa [Fin.sum_univ_two, smul_neg, neg_smul, smul_smul, mul_comm] using h0)
    fin_cases i <;> [exact (mul_eq_zero.mp (hcoeff 0)).resolve_left (neg_ne_zero.mpr C.cₓ_pos.ne');
      exact hcoeff 1]

private lemma swapX_covDiff : C.swapX.covN - C.swapX.covM = C.covN - C.covM := by
  have hM : C.swapX.covM = C.covM := by
    dsimp [covM, μ₁, μ₂, swapX]; rw [add_comm (‖C.x₂‖) (‖C.x₁‖), add_comm]
  rw [hM]; rfl

private lemma swapX_γ (i j : Fin 2) : C.swapX.γ (1 - i) j = C.γ i j := by
  have hμ : C.swapX.μWeight (1 - i) = C.μWeight i := by
    dsimp [μWeight]
    rw [show (1 : Fin 2) - (1 - i) = i by fin_cases i <;> decide,
      show C.swapX.x i = C.x (1 - i) by fin_cases i <;> rfl]
    change ‖C.x (1 - i)‖ / (‖C.x₂‖ + ‖C.x₁‖) = ‖C.x (1 - i)‖ / (‖C.x₁‖ + ‖C.x₂‖)
    rw [add_comm (‖C.x₂‖) (‖C.x₁‖)]
  have hB : C.swapX.eigValB = C.eigValB := by dsimp [eigValB]; congr 1; rw [C.swapX_covDiff]
  have heig : Matrix.toEuclideanLin (C.covN - C.covM) C.swapX.eigVecB =
      C.eigValB • C.swapX.eigVecB := by
    rw [← hB, ← C.swapX_covDiff]; exact C.swapX.covDiff_apply_eigVecB
  have ha0 : ⟪C.eigVecA, C.swapX.eigVecB⟫ = 0 := by
    have h1 := congrArg (fun u ↦ ⟪C.eigVecA, u⟫) heig
    rw [← C.isSymmetric_covDiffLin C.eigVecA _, C.covDiff_apply_eigVecA, real_inner_smul_left,
      real_inner_smul_right] at h1
    exact (mul_eq_zero.mp (by linarith)).resolve_left
      (sub_ne_zero.mpr (C.eigValA_neg.trans C.eigValB_pos).ne)
  have hrepr := C.eq_inner_eigVecA_add_eigVecB C.swapX.eigVecB
  rw [ha0, zero_smul, zero_add] at hrepr
  have hsq : ⟪C.eigVecB, C.swapX.eigVecB⟫ ^ 2 = 1 := by
    have hn := congrArg (· ^ 2) C.swapX.norm_eigVecB
    rwa [hrepr, norm_smul, C.norm_eigVecB, mul_one, Real.norm_eq_abs, sq_abs, one_pow] at hn
  dsimp [γ]; rw [hμ, show C.swapX.x (1 - i) = C.x i by fin_cases i <;> rfl]
  rcases sq_eq_one_iff.mp hsq with h1 | h1
  · rw [show C.swapX.eigVecB = C.eigVecB by rwa [h1, one_smul] at hrepr]; rfl
  · rw [show C.swapX.eigVecB = -C.eigVecB by rwa [h1, neg_one_smul] at hrepr,
      inner_neg_left, inner_neg_left, neg_div_neg_eq]; rfl

/-- **Lemma 4.4**: the two opposite-edge angle inequalities hold
simultaneously (Case (A)) if and only if all four weights $\gamma_{ij}$ are nonnegative. -/
theorem caseA_iff_forall_γ_nonneg :
    (0 ≤ ⟪C.x₂ - C.y₂, C.y₁ - C.x₁⟫ ∧ 0 ≤ ⟪C.x₁ - C.y₂, C.y₁ - C.x₂⟫) ↔
      ∀ i j : Fin 2, 0 ≤ C.γ i j := by
  rcases lt_trichotomy ⟪C.x₁, C.y₁⟫ 0 with hneg | hzero | hpos
  · have hfst := C.angle_fst_pos_of_inner_nonpos hneg.le
    have hx2y1 : 0 < ⟪C.swapX.x₁, C.swapX.y₁⟫ := by
      dsimp [swapX]; rw [C.x₂_eq_neg_cₓ_smul, inner_neg_left, real_inner_smul_left]
      exact neg_pos.mpr (mul_neg_of_pos_of_neg C.cₓ_pos hneg)
    have hsw := C.swapX.lemma_positive_rij_pos_inner hx2y1
    change 0 ≤ ⟪C.x₁ - C.y₂, C.y₁ - C.x₂⟫ ↔ ∀ i j : Fin 2, 0 ≤ C.swapX.γ i j at hsw
    have hγ_iff : (∀ i j : Fin 2, 0 ≤ C.swapX.γ i j) ↔ ∀ i j : Fin 2, 0 ≤ C.γ i j :=
      ⟨fun h i j ↦ C.swapX_γ i j ▸ h (1 - i) j, fun h i j ↦ by
        rw [show i = 1 - (1 - i) by fin_cases i <;> decide, C.swapX_γ]; exact h (1 - i) j⟩
    rw [hγ_iff] at hsw
    exact ⟨fun ⟨_, h2⟩ ↦ hsw.mp h2, fun h ↦ ⟨hfst.le, hsw.mpr h⟩⟩
  · have hsnd := C.angle_snd_pos_of_inner_nonneg hzero.ge
    obtain ⟨hfst, hγ⟩ := C.lemma_positive_rij_zero_inner hzero
    exact ⟨fun _ ↦ hγ, fun _ ↦ ⟨hfst, hsnd.le⟩⟩
  · have hsnd := C.angle_snd_pos_of_inner_nonneg hpos.le
    have hiff := C.lemma_positive_rij_pos_inner hpos
    exact ⟨fun ⟨h1, _⟩ ↦ hiff.mp h1, fun h ↦ ⟨hiff.mpr h, hsnd.le⟩⟩

private lemma gradient_uA_eq (ξ : EuclideanSpace ℝ (Fin 2)) :
    gradient C.uA ξ = ⟪C.eigVecB, ξ⟫ • C.eigVecB - ⟪C.eigVecA, ξ⟫ • C.eigVecA :=
  HasGradientAt.gradient <| by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hsq : ∀ b : EuclideanSpace ℝ (Fin 2),
        HasFDerivAt (fun x ↦ ⟪b, x⟫ ^ 2) ((2 * ⟪b, ξ⟫) • (toDual ℝ (EuclideanSpace ℝ (Fin 2)) b))
          ξ := fun b ↦ (((innerSL ℝ b).hasFDerivAt (x := ξ)).pow 2).congr_fderiv
            (by ext v; simp [smul_eq_mul])
    exact (((hsq C.eigVecB).sub (hsq C.eigVecA)).const_mul (1 / 2 : ℝ)).congr_fderiv
      (by ext v; simp [mul_sub]; ring)

/-- Case (A) optimal potential $u_A(\xi) = \frac{1}{2}(\langle b, \xi \rangle^2 -
\langle a, \xi \rangle^2)$ satisfies `MeasureTheory.HasOneLipGrad`. -/
theorem hasOneLipGrad_uA : MeasureTheory.HasOneLipGrad C.uA := by
  refine MeasureTheory.hasOneLipGrad_iff.mpr ⟨contDiff_const.mul
    (((innerSL ℝ C.eigVecB).contDiff.pow 2).sub ((innerSL ℝ C.eigVecA).contDiff.pow 2)),
    LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, C.gradient_uA_eq x, C.gradient_uA_eq y,
    show (⟪C.eigVecB, x⟫ • C.eigVecB - ⟪C.eigVecA, x⟫ • C.eigVecA) -
      (⟪C.eigVecB, y⟫ • C.eigVecB - ⟪C.eigVecA, y⟫ • C.eigVecA) =
      ⟪C.eigVecB, x - y⟫ • C.eigVecB - ⟪C.eigVecA, x - y⟫ • C.eigVecA by
      rw [inner_sub_right, inner_sub_right, sub_smul, sub_smul]; abel]
  have hsq_lhs : ‖⟪C.eigVecB, x - y⟫ • C.eigVecB - ⟪C.eigVecA, x - y⟫ • C.eigVecA‖ ^ 2 =
      ⟪C.eigVecB, x - y⟫ ^ 2 + ⟪C.eigVecA, x - y⟫ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, C.norm_eigVecB, C.norm_eigVecA, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
      real_inner_smul_right, C.inner_eigVecB_eigVecA, mul_zero, mul_zero, mul_zero, sub_zero]
  have hsq_rhs : ‖x - y‖ ^ 2 = ⟪C.eigVecB, x - y⟫ ^ 2 + ⟪C.eigVecA, x - y⟫ ^ 2 := by
    conv_lhs => rw [C.eq_inner_eigVecA_add_eigVecB (x - y)]
    rw [norm_add_sq_real, norm_smul, norm_smul, C.norm_eigVecA, C.norm_eigVecB, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
      real_inner_smul_right, C.inner_eigVecA_eigVecB, mul_zero, mul_zero, mul_zero, add_zero]; ring
  nlinarith [sq_nonneg (‖⟪C.eigVecB, x - y⟫ • C.eigVecB - ⟪C.eigVecA, x - y⟫ • C.eigVecA‖ -
    ‖x - y‖), norm_nonneg (⟪C.eigVecB, x - y⟫ • C.eigVecB - ⟪C.eigVecA, x - y⟫ • C.eigVecA),
    norm_nonneg (x - y)]

/-- Case (A) optimal three-plan
$\pi_A = \sum_{i,j=0}^1 \gamma_{ij}\,\delta_{(x_i, y_j, z_{ij})}$. -/
noncomputable def πA :
    Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  ∑ i : Fin 2, ∑ j : Fin 2, ENNReal.ofReal (C.γ i j) • Measure.dirac (C.x i, C.y j, C.zPt i j)

/-- Case (A) optimal intermediate dominant
$\rho_A = \sum_{i,j=0}^1 \gamma_{ij}\,\delta_{z_{ij}}$. -/
noncomputable def ρA : Measure (EuclideanSpace ℝ (Fin 2)) :=
  ∑ i : Fin 2, ∑ j : Fin 2, ENNReal.ofReal (C.γ i j) • Measure.dirac (C.zPt i j)

/-- Case (A) optimal second-order Beckmann tensor measure
$\sigma_A = \sum_{i,j=0}^1 \gamma_{ij}\,\sigma^{x_i, y_j, z_{ij}}$. -/
noncomputable def σA : VectorMeasure (EuclideanSpace ℝ (Fin 2)) (Matrix (Fin 2) (Fin 2) ℝ) :=
  ∑ i : Fin 2, ∑ j : Fin 2, C.γ i j • twoBarMeasure (C.x i) (C.y j) (C.zPt i j)

private lemma zPt_sub_x (i j : Fin 2) :
    C.zPt i j - C.x i = ⟪C.eigVecB, C.y j - C.x i⟫ • C.eigVecB := by
  conv_rhs => rw [inner_sub_right]
  conv_lhs => rw [zPt]; conv => arg 2; rw [C.eq_inner_eigVecA_add_eigVecB (C.x i)]
  rw [sub_smul]; abel

private lemma zPt_sub_y (i j : Fin 2) :
    C.zPt i j - C.y j = ⟪C.eigVecA, C.x i - C.y j⟫ • C.eigVecA := by
  conv_rhs => rw [inner_sub_right]
  conv_lhs => rw [zPt]; conv => arg 2; rw [C.eq_inner_eigVecA_add_eigVecB (C.y j)]
  rw [sub_smul]; abel

private lemma sum_γ_zPt_sub_x (i : Fin 2) : ∑ j : Fin 2, C.γ i j • (C.zPt i j - C.x i) = 0 := by
  simp_rw [C.zPt_sub_x i, smul_smul, ← Finset.sum_smul]
  rw [show ∑ j : Fin 2, C.γ i j * ⟪C.eigVecB, C.y j - C.x i⟫ = 0 by
    rw [Fin.sum_univ_two]; dsimp [γ]
    have hneg : ⟪C.eigVecB, C.y 1 - C.y 0⟫ = -⟪C.eigVecB, C.y 0 - C.y 1⟫ := by
      rw [← inner_neg_right, neg_sub]
    have hne : ⟪C.eigVecB, C.y 0 - C.y 1⟫ ≠ 0 := by simpa using C.inner_eigVecB_y_diff_ne_zero 1
    rw [hneg, div_neg]; field_simp [hne]; ring, zero_smul]

private lemma sum_γ_zPt_sub_y (j : Fin 2) : ∑ i : Fin 2, C.γ i j • (C.zPt i j - C.y j) = 0 := by
  simp_rw [C.zPt_sub_y _ j, smul_smul, ← Finset.sum_smul]
  rw [show ∑ i : Fin 2, C.γ i j * ⟪C.eigVecA, C.x i - C.y j⟫ = 0 by
    simp_rw [C.γ_eq_νWeight_mul]; rw [Fin.sum_univ_two]
    have hneg : ⟪C.eigVecA, C.x 1 - C.x 0⟫ = -⟪C.eigVecA, C.x 0 - C.x 1⟫ := by
      rw [← inner_neg_right, neg_sub]
    have hne : ⟪C.eigVecA, C.x 0 - C.x 1⟫ ≠ 0 := by simpa using C.inner_eigVecA_x_diff_ne_zero 1
    rw [show (1 - 0 : Fin 2) = 1 by decide, show (1 - 1 : Fin 2) = 0 by decide, hneg, div_neg]
    field_simp [hne]; ring, zero_smul]

private lemma threePoint_eq_cost3_zPt (i j : Fin 2) :
    (C.uA (C.y j) + ⟪gradient C.uA (C.y j), C.zPt i j - C.y j⟫) -
        (C.uA (C.x i) + ⟪gradient C.uA (C.x i), C.zPt i j - C.x i⟫) =
      cost3 (C.x i) (C.y j) (C.zPt i j) := by
  have ha2 : ⟪C.eigVecA, C.eigVecA⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, C.norm_eigVecA, one_pow]
  have hb2 : ⟪C.eigVecB, C.eigVecB⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, C.norm_eigVecB, one_pow]
  have hny : ‖C.zPt i j - C.y j‖ ^ 2 = ⟪C.eigVecA, C.x i - C.y j⟫ ^ 2 := by
    rw [C.zPt_sub_y i j, norm_smul, C.norm_eigVecA, mul_one, Real.norm_eq_abs, sq_abs]
  have hnx : ‖C.zPt i j - C.x i‖ ^ 2 = ⟪C.eigVecB, C.y j - C.x i⟫ ^ 2 := by
    rw [C.zPt_sub_x i j, norm_smul, C.norm_eigVecB, mul_one, Real.norm_eq_abs, sq_abs]
  rw [uA, uA, C.gradient_uA_eq (C.y j), C.gradient_uA_eq (C.x i), C.zPt_sub_y i j,
    C.zPt_sub_x i j, cost3_apply]
  simp only [real_inner_smul_right, inner_sub_left, real_inner_smul_left,
    C.inner_eigVecB_eigVecA, C.inner_eigVecA_eigVecB, ha2, hb2, mul_zero, mul_one]
  rw [hny, hnx, inner_sub_right, inner_sub_right]; ring

private lemma πA_eq_add : C.πA =
    (ENNReal.ofReal (C.γ 0 0) • Measure.dirac (C.x 0, C.y 0, C.zPt 0 0) +
      ENNReal.ofReal (C.γ 0 1) • Measure.dirac (C.x 0, C.y 1, C.zPt 0 1)) +
    (ENNReal.ofReal (C.γ 1 0) • Measure.dirac (C.x 1, C.y 0, C.zPt 1 0) +
      ENNReal.ofReal (C.γ 1 1) • Measure.dirac (C.x 1, C.y 1, C.zPt 1 1)) := by
  simp [πA, Fin.sum_univ_two]

private lemma integral_πA {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (hγ : ∀ i j : Fin 2, 0 ≤ C.γ i j)
    (g : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → F) :
    ∫ p, g p ∂C.πA = ∑ i : Fin 2, ∑ j : Fin 2, C.γ i j • g (C.x i, C.y j, C.zPt i j) := by
  have hid : ∀ i j, Integrable g
      (ENNReal.ofReal (C.γ i j) • Measure.dirac (C.x i, C.y j, C.zPt i j)) := fun i j ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [C.πA_eq_add, integral_add_measure ((hid 0 0).add_measure (hid 0 1))
      ((hid 1 0).add_measure (hid 1 1)),
    integral_add_measure (hid 0 0) (hid 0 1), integral_add_measure (hid 1 0) (hid 1 1)]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hγ _ _),
    Fin.sum_univ_two, add_assoc]

private lemma map_four_dirac {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f)
    (w₀₀ w₀₁ w₁₀ w₁₁ : ℝ) (p₀₀ p₀₁ p₁₀ p₁₁ : α) :
    ((ENNReal.ofReal w₀₀ • Measure.dirac p₀₀ + ENNReal.ofReal w₀₁ • Measure.dirac p₀₁) +
      (ENNReal.ofReal w₁₀ • Measure.dirac p₁₀ + ENNReal.ofReal w₁₁ • Measure.dirac p₁₁)).map f =
      (ENNReal.ofReal w₀₀ • Measure.dirac (f p₀₀) + ENNReal.ofReal w₀₁ • Measure.dirac (f p₀₁)) +
      (ENNReal.ofReal w₁₀ • Measure.dirac (f p₁₀) +
        ENNReal.ofReal w₁₁ • Measure.dirac (f p₁₁)) := by
  rw [Measure.map_add _ _ hf, Measure.map_add _ _ hf, Measure.map_add _ _ hf,
    Measure.map_smul _ hf.aemeasurable, Measure.map_smul _ hf.aemeasurable,
    Measure.map_smul _ hf.aemeasurable, Measure.map_smul _ hf.aemeasurable,
    Measure.map_dirac' hf, Measure.map_dirac' hf, Measure.map_dirac' hf, Measure.map_dirac' hf]

/-- Case (A) admissibility of the four-atom equilibrium three-plan $\pi_A \in \Sigma(\mu, \nu)$. -/
theorem isEquilibriumThreePlan_πA (hγ : ∀ i j : Fin 2, 0 ≤ C.γ i j) :
    MeasureTheory.IsEquilibriumThreePlan C.πA C.μ C.ν := by
  let E := EuclideanSpace ℝ (Fin 2)
  have hof : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      ENNReal.ofReal a + ENNReal.ofReal b = ENNReal.ofReal (a + b) :=
    fun a b ha hb ↦ (ENNReal.ofReal_add ha hb).symm
  have hr0 : C.γ 0 0 + C.γ 0 1 = C.μ₁ := by simpa [Fin.sum_univ_two] using C.sum_γ_right 0
  have hr1 : C.γ 1 0 + C.γ 1 1 = C.μ₂ := by simpa [Fin.sum_univ_two] using C.sum_γ_right 1
  have hc0 : C.γ 0 0 + C.γ 1 0 = C.ν₁ := by simpa [Fin.sum_univ_two] using C.sum_γ_left 0
  have hc1 : C.γ 0 1 + C.γ 1 1 = C.ν₂ := by simpa [Fin.sum_univ_two] using C.sum_γ_left 1
  have hprob : IsProbabilityMeasure C.πA := ⟨by
    rw [C.πA_eq_add]; simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, add_assoc]
    rw [hof _ _ (hγ 1 0) (hγ 1 1), hof _ _ (hγ 0 1) (add_nonneg (hγ 1 0) (hγ 1 1)),
      hof _ _ (hγ 0 0) (add_nonneg (hγ 0 1) (add_nonneg (hγ 1 0) (hγ 1 1))),
      show C.γ 0 0 + (C.γ 0 1 + (C.γ 1 0 + C.γ 1 1)) = 1 by linarith [C.μ₁_add_μ₂],
      ENNReal.ofReal_one]⟩
  have hmem_d : ∀ p : E × E × E, MemLp (id : E × E × E → E × E × E) 2 (Measure.dirac p) :=
    fun p ↦ MemLp.of_bound measurable_id.aestronglyMeasurable ‖p‖
      ((ae_eq_dirac' measurable_id).mono fun _ hx ↦ le_of_eq (congrArg norm hx))
  have hπ_lp : MemLp (id : E × E × E → E × E × E) 2 C.πA := by
    rw [C.πA_eq_add]
    exact (((hmem_d _).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((hmem_d _).smul_measure ENNReal.ofReal_ne_top)).add_measure
      (((hmem_d _).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((hmem_d _).smul_measure ENNReal.ofReal_ne_top))
  refine MeasureTheory.isEquilibriumThreePlan_iff.mpr ⟨hprob, hπ_lp, ?_, ?_, ?_, ?_⟩
  · rw [C.πA_eq_add, map_four_dirac measurable_fst]
    simp only [C.x_zero, C.x_one, ← add_smul, hof _ _ (hγ 0 0) (hγ 0 1), hof _ _ (hγ 1 0) (hγ 1 1),
      hr0, hr1, μ]
  · have hm21 : Measurable (fun p : E × E × E ↦ p.2.1) := measurable_fst.comp measurable_snd
    rw [C.πA_eq_add, map_four_dirac hm21]; simp only [C.y_zero, C.y_one]
    rw [show (ENNReal.ofReal (C.γ 0 0) • Measure.dirac C.y₁ +
          ENNReal.ofReal (C.γ 0 1) • Measure.dirac C.y₂) +
        (ENNReal.ofReal (C.γ 1 0) • Measure.dirac C.y₁ +
          ENNReal.ofReal (C.γ 1 1) • Measure.dirac C.y₂) =
        (ENNReal.ofReal (C.γ 0 0) + ENNReal.ofReal (C.γ 1 0)) • Measure.dirac C.y₁ +
          (ENNReal.ofReal (C.γ 0 1) + ENNReal.ofReal (C.γ 1 1)) • Measure.dirac C.y₂ by
        simp only [add_smul]; abel,
      hof _ _ (hγ 0 0) (hγ 1 0), hof _ _ (hγ 0 1) (hγ 1 1), hc0, hc1]; rfl
  · intro Φ _ _; rw [C.integral_πA hγ]; simp only [Fin.sum_univ_two, add_assoc]
    have hx (i : Fin 2) : ⟪∑ j : Fin 2, C.γ i j • (C.zPt i j - C.x i), Φ (C.x i)⟫ = 0 := by
      rw [C.sum_γ_zPt_sub_x i, inner_zero_left]
    have h0 := hx 0; have h1 := hx 1
    simp only [Fin.sum_univ_two, smul_eq_mul, inner_add_left, real_inner_smul_left] at h0 h1 ⊢
    linarith
  · intro Ψ _ _; rw [C.integral_πA hγ]; simp only [Fin.sum_univ_two, add_assoc]
    have hy (j : Fin 2) : ⟪∑ i : Fin 2, C.γ i j • (C.zPt i j - C.y j), Ψ (C.y j)⟫ = 0 := by
      rw [C.sum_γ_zPt_sub_y j, inner_zero_left]
    have h0 := hy 0; have h1 := hy 1
    simp only [Fin.sum_univ_two, smul_eq_mul, inner_add_left, real_inner_smul_left] at h0 h1 ⊢
    linarith

/-- Third marginal of `C.πA` equals `C.ρA`. -/
theorem map_trd_πA : C.πA.map (fun p ↦ p.2.2) = C.ρA := by
  have hm22 : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ×
      EuclideanSpace ℝ (Fin 2) ↦ p.2.2) := measurable_snd.comp measurable_snd
  rw [C.πA_eq_add, map_four_dirac hm22]; simp [ρA, Fin.sum_univ_two]

/-- Under Case (A) (`0 ≤ ⟪x₂ - y₂, y₁ - x₁⟫ ∧ 0 ≤ ⟪x₁ - y₂, y₁ - x₂⟫`), $(u_A, \pi_A, \rho_A)$
simultaneously solve `hessianKRValue`, `ot3Value`, and `minVarValue`. -/
theorem caseA_primal_dual_optimal (hA : 0 ≤ ⟪C.x₂ - C.y₂, C.y₁ - C.x₁⟫ ∧
    0 ≤ ⟪C.x₁ - C.y₂, C.y₁ - C.x₂⟫) :
    MeasureTheory.HasOneLipGrad C.uA ∧ MeasureTheory.IsEquilibriumThreePlan C.πA C.μ C.ν ∧
      (FirstOrderLoad.ofMeasure C.μ C.ν).eval C.uA =
        hessianKRValue (FirstOrderLoad.ofMeasure C.μ C.ν) ∧
      MeasureTheory.threePointCost C.πA = ot3Value C.μ C.ν ∧
      C.ρA ∈ ConvexDominantSet C.μ C.ν ∧ measureVariance C.ρA = minVarValue C.μ C.ν := by
  have hγ := C.caseA_iff_forall_γ_nonneg.mp hA
  have hu := C.hasOneLipGrad_uA; have hπ := C.isEquilibriumThreePlan_πA hγ
  have hae : ∀ᵐ p ∂C.πA, (C.uA p.2.1 + ⟪gradient C.uA p.2.1, p.2.2 - p.2.1⟫) -
      (C.uA p.1 + ⟪gradient C.uA p.1, p.2.2 - p.1⟫) = cost3 p.1 p.2.1 p.2.2 := by
    have hpt : ∀ i j, ∀ᵐ p ∂(ENNReal.ofReal (C.γ i j) •
        Measure.dirac (C.x i, C.y j, C.zPt i j)),
        (C.uA p.2.1 + ⟪gradient C.uA p.2.1, p.2.2 - p.2.1⟫) -
          (C.uA p.1 + ⟪gradient C.uA p.1, p.2.2 - p.1⟫) = cost3 p.1 p.2.1 p.2.2 := fun i j ↦
      Measure.ae_smul_measure ((ae_eq_dirac' measurable_id).mono fun p (hp : p = _) ↦ by
        rw [hp]; exact C.threePoint_eq_cost3_zPt i j) _
    rw [C.πA_eq_add]; simp only [ae_add_measure_iff]
    exact ⟨⟨hpt 0 0, hpt 0 1⟩, ⟨hpt 1 0, hpt 1 1⟩⟩
  obtain ⟨hu_opt, hπ_opt⟩ := (isOptimal_hasOneLipGrad_and_threePlan_iff hu hπ).mpr hae
  refine ⟨hu, hπ, hu_opt, hπ_opt, ?_, ?_⟩
  · rw [convexDominantSet_eq_thirdMarginal_image C.memLp_μ C.memLp_ν]
    exact ⟨C.πA, hπ, C.map_trd_πA⟩
  · rw [← C.map_trd_πA]
    exact (threePointCost_eq_ot3Value_iff_measureVariance_eq_minVarValue hπ).mp hπ_opt

private lemma integrable_tv_cs {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (μs : SignedMeasure (EuclideanSpace ℝ (Fin d))) (hc : Continuous g)
    (hcs : HasCompactSupport g) : Integrable g μs.totalVariation :=
  let ⟨B, hB⟩ := hcs.exists_bound_of_continuous hc
  (integrable_const (max B 0)).mono' hc.aestronglyMeasurable
    (ae_of_all _ fun x ↦ (hB x).trans (le_max_left B 0))

private lemma hasCompactSupport_hessianMatrix {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_cs : HasCompactSupport φ) : HasCompactSupport (hessianMatrix φ) := by
  refine HasCompactSupport.of_support_subset_isCompact hφ_cs fun x hx ↦ ?_
  by_contra hnt
  have hev : φ =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem
    ((isOpen_compl_iff.mpr (isClosed_tsupport φ)).mem_nhds hnt)
    fun _ hy ↦ image_eq_zero_of_notMem_tsupport hy
  have hfd0 : fderiv ℝ φ =ᶠ[𝓝 x] 0 := hev.fderiv.trans (by simp)
  exact hx <| by
    ext i j
    have hfd_i : (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i 1)) =ᶠ[𝓝 x] 0 :=
      hfd0.mono fun y hy ↦ by simp [hy]
    rw [hessianMatrix_apply, hfd_i.fderiv.eq_of_nhds]; simp

private lemma hasDiv2_lin_comb {d : ℕ} {c : ℝ}
    {σ₁ σ₂ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)}
    {f₁ f₂ : FirstOrderLoad d} (h₁ : HasDiv2 σ₁ f₁) (h₂ : HasDiv2 σ₂ f₂) :
    HasDiv2 (σ₁ + σ₂) ⟨f₁.f₀ + f₂.f₀, f₁.F + f₂.F⟩ ∧
      HasDiv2 (c • σ₁) ⟨c • f₁.f₀, c • f₁.F⟩ := by
  have hpair_add : ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ)
      (μ₁ μ₂ : SignedMeasure (EuclideanSpace ℝ (Fin d))), Continuous g → HasCompactSupport g →
      pairSigned g (μ₁ + μ₂) = pairSigned g μ₁ + pairSigned g μ₂ := fun g μ₁ μ₂ hc hcs ↦ by
    have hi1 : μ₁.Integrable g := by
      rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]
      exact integrable_tv_cs μ₁ hc hcs
    have hi2 : μ₂.Integrable g := by
      rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]
      exact integrable_tv_cs μ₂ hc hcs
    have hi12 : Integrable g (μ₁ + μ₂).totalVariation := by
      rw [SignedMeasure.totalVariation_eq_variation]; exact hi1.add_vectorMeasure hi2
    rw [pairSigned_eq_vectorMeasure_integral hi12, VectorMeasure.integral_add_vectorMeasure hi1 hi2,
      ← pairSigned_eq_vectorMeasure_integral (integrable_tv_cs μ₁ hc hcs),
      ← pairSigned_eq_vectorMeasure_integral (integrable_tv_cs μ₂ hc hcs)]
  have hpair_smul : ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ)
      (μs : SignedMeasure (EuclideanSpace ℝ (Fin d))), Continuous g → HasCompactSupport g →
      pairSigned g (c • μs) = c * pairSigned g μs := fun g μs hc hcs ↦ by
    have hic : Integrable g (c • μs).totalVariation := by
      rw [SignedMeasure.totalVariation_eq_variation, VectorMeasure.variation_smul,
        ← SignedMeasure.totalVariation_eq_variation]
      exact (integrable_tv_cs μs hc hcs).smul_measure ENNReal.coe_ne_top
    rw [pairSigned_eq_vectorMeasure_integral hic]
    change ∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℝ; c • μs] = _
    rw [VectorMeasure.integral_smul_vectorMeasure_mul μs c g,
      ← pairSigned_eq_vectorMeasure_integral (integrable_tv_cs μs hc hcs)]
  have hcoord_cs : ∀ {φ : EuclideanSpace ℝ (Fin d) → ℝ}, HasCompactSupport φ → ∀ i : Fin d,
      HasCompactSupport (fun x ↦ gradient φ x i) := fun {φ} hφ_cs i ↦ by
    have hg : HasCompactSupport (gradient φ) := by
      rw [show gradient φ = (toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ∘ fderiv ℝ φ from
        funext fun _ ↦ (toDual ℝ _).symm_apply_eq.mpr toDual_gradient.symm]
      exact (hφ_cs.fderiv ℝ).comp_left (map_zero _)
    exact hg.comp_left (f := gradient _) (g := fun v : EuclideanSpace ℝ (Fin d) ↦ v i) rfl
  have hentry_cs : ∀ {φ : EuclideanSpace ℝ (Fin d) → ℝ}, HasCompactSupport φ → ∀ i j : Fin d,
      HasCompactSupport (fun x ↦ hessianMatrix φ x i j) := fun hφ_cs i j ↦
    (hasCompactSupport_hessianMatrix hφ_cs).comp_left
      (f := hessianMatrix _) (g := fun A : Matrix (Fin d) (Fin d) ℝ ↦ A i j) rfl
  refine ⟨hasDiv2_iff.mpr ⟨(hasDiv2_iff.mp h₁).1.add (hasDiv2_iff.mp h₂).1, fun φ hφ_s hφ_cs ↦ ?_⟩,
      hasDiv2_iff.mpr ⟨(hasDiv2_iff.mp h₁).1.smul c, fun φ hφ_s hφ_cs ↦ ?_⟩⟩
  · have hφ_c2 : ContDiff ℝ 2 φ := hφ_s.of_le (by simp)
    have hge_c := continuous_gradient_of_contDiff (hφ_c2.of_le one_le_two)
    have hpm : pairMatrix (hessianMatrix φ) (σ₁ + σ₂) =
        pairMatrix (hessianMatrix φ) σ₁ + pairMatrix (hessianMatrix φ) σ₂ := by
      simp only [pairMatrix_def, VectorMeasure.matrixEntry_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        hpair_add _ _ _ (continuous_hessianMatrix_apply hφ_c2 i j) (hentry_cs hφ_cs i j)
    have hvec_add : ∑ i : Fin d,
          pairSigned (fun x ↦ gradient φ x i) (vectorEntry f₁.F i + vectorEntry f₂.F i) =
        ∑ i : Fin d, (pairSigned (fun x ↦ gradient φ x i) (vectorEntry f₁.F i) +
          pairSigned (fun x ↦ gradient φ x i) (vectorEntry f₂.F i)) :=
      Finset.sum_congr rfl fun i _ ↦ hpair_add (fun x ↦ gradient φ x i) _ _
        ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d ↦ ℝ) i).continuous.comp hge_c)
        (hcoord_cs hφ_cs i)
    have hev : (⟨f₁.f₀ + f₂.f₀, f₁.F + f₂.F⟩ : FirstOrderLoad d).eval φ =
        f₁.eval φ + f₂.eval φ := by
      simp only [FirstOrderLoad.eval_apply, pairVector_def, vectorEntry_add]
      rw [hpair_add φ f₁.f₀ f₂.f₀ hφ_c2.continuous hφ_cs, hvec_add, Finset.sum_add_distrib]; ring
    rw [hpm, hev, (hasDiv2_iff.mp h₁).2 φ hφ_s hφ_cs, (hasDiv2_iff.mp h₂).2 φ hφ_s hφ_cs]
  · have hφ_c2 : ContDiff ℝ 2 φ := hφ_s.of_le (by simp)
    have hge_c := continuous_gradient_of_contDiff (hφ_c2.of_le one_le_two)
    have hpm : pairMatrix (hessianMatrix φ) (c • σ₁) = c * pairMatrix (hessianMatrix φ) σ₁ := by
      simp only [pairMatrix_def, VectorMeasure.matrixEntry_smul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        hpair_smul _ _ (continuous_hessianMatrix_apply hφ_c2 i j) (hentry_cs hφ_cs i j)
    have hev : (⟨c • f₁.f₀, c • f₁.F⟩ : FirstOrderLoad d).eval φ = c * f₁.eval φ := by
      simp only [FirstOrderLoad.eval_apply, pairVector_def, vectorEntry_smul]
      rw [hpair_smul φ f₁.f₀ hφ_c2.continuous hφ_cs, mul_add, Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ hpair_smul (fun x ↦ gradient φ x i) _
        ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d ↦ ℝ) i).continuous.comp hge_c)
        (hcoord_cs hφ_cs i)
    rw [hpm, hev, (hasDiv2_iff.mp h₁).2 φ hφ_s hφ_cs]

/-- Additivity of `HasDiv2` under sums of symmetric matrix measures and first-order loads. -/
theorem hasDiv2_add {d : ℕ}
    {σ₁ σ₂ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)}
    {f₁ f₂ : FirstOrderLoad d} (h₁ : HasDiv2 σ₁ f₁) (h₂ : HasDiv2 σ₂ f₂) :
    HasDiv2 (σ₁ + σ₂) ⟨f₁.f₀ + f₂.f₀, f₁.F + f₂.F⟩ := (hasDiv2_lin_comb (c := 1) h₁ h₂).1

/-- Scalar homogeneity of `HasDiv2` for symmetric matrix measures and first-order loads. -/
theorem hasDiv2_smul {d : ℕ} {c : ℝ}
    {σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)}
    {f : FirstOrderLoad d} (hdiv : HasDiv2 σ f) :
    HasDiv2 (c • σ) ⟨c • f.f₀, c • f.F⟩ := (hasDiv2_lin_comb (c := c) hdiv hdiv).2

/-- Under Case (A), $\sigma_A = \sum_{i,j=0}^1 \gamma_{ij} \sigma^{x_i, y_j, z_{ij}}$ satisfies
$\mathrm{div}^2 \sigma_A = \nu - \mu$ and solves `beckmannValue (FirstOrderLoad.ofMeasure μ ν)`. -/
theorem caseA_beckmann_optimal (hA : 0 ≤ ⟪C.x₂ - C.y₂, C.y₁ - C.x₁⟫ ∧
    0 ≤ ⟪C.x₁ - C.y₂, C.y₁ - C.x₂⟫) :
    HasDiv2 C.σA (FirstOrderLoad.ofMeasure C.μ C.ν) ∧
      beckmannEnergy C.σA = beckmannValue (FirstOrderLoad.ofMeasure C.μ C.ν) := by
  have hγ := C.caseA_iff_forall_γ_nonneg.mp hA
  obtain ⟨_, _, _, hπ_opt, _, _⟩ := C.caseA_primal_dual_optimal hA
  let σp : Fin 2 → Fin 2 → VectorMeasure (EuclideanSpace ℝ (Fin 2)) (Matrix (Fin 2) (Fin 2) ℝ) :=
    fun i j ↦ C.γ i j • twoBarMeasure (C.x i) (C.y j) (C.zPt i j)
  let fp : Fin 2 → Fin 2 → FirstOrderLoad 2 := fun i j ↦
    ⟨C.γ i j • (basicPointLoad (C.x i) (C.y j) (C.zPt i j)).f₀,
      C.γ i j • (basicPointLoad (C.x i) (C.y j) (C.zPt i j)).F⟩
  have hdp : ∀ i j, HasDiv2 (σp i j) (fp i j) :=
    fun i j ↦ hasDiv2_smul (hasDiv2_twoBarMeasure (C.x i) (C.y j) (C.zPt i j))
  have hdiv_sum := hasDiv2_add (hasDiv2_add (hdp 0 0) (hdp 0 1)) (hasDiv2_add (hdp 1 0) (hdp 1 1))
  have hσ_eq : C.σA = (σp 0 0 + σp 0 1) + (σp 1 0 + σp 1 1) := by simp [σA, σp, Fin.sum_univ_two]
  have hf_eq : (⟨((fp 0 0).f₀ + (fp 0 1).f₀) + ((fp 1 0).f₀ + (fp 1 1).f₀),
      ((fp 0 0).F + (fp 0 1).F) + ((fp 1 0).F + (fp 1 1).F)⟩ : FirstOrderLoad 2) =
      FirstOrderLoad.ofMeasure C.μ C.ν := by
    have hc0 : C.γ 0 0 + C.γ 1 0 = C.ν₁ := by simpa [Fin.sum_univ_two] using C.sum_γ_left 0
    have hc1 : C.γ 0 1 + C.γ 1 1 = C.ν₂ := by simpa [Fin.sum_univ_two] using C.sum_γ_left 1
    have hr0 : C.γ 0 0 + C.γ 0 1 = C.μ₁ := by simpa [Fin.sum_univ_two] using C.sum_γ_right 0
    have hr1 : C.γ 1 0 + C.γ 1 1 = C.μ₂ := by simpa [Fin.sum_univ_two] using C.sum_γ_right 1
    ext s hs
    · simp only [fp, add_apply, smul_apply, basicPointLoad_f₀, sub_apply,
        Measure.toSignedMeasure_apply_measurable hs, FirstOrderLoad.ofMeasure_f₀, smul_eq_mul,
        TwoPointConfig.μ, TwoPointConfig.ν, measureReal_def, C.x_zero, C.x_one, C.y_zero, C.y_one]
      have hre : ∀ (w : ℝ) (hw : 0 ≤ w) (p : EuclideanSpace ℝ (Fin 2)),
          ((ENNReal.ofReal w • Measure.dirac p) s).toReal = w * (Measure.dirac p s).toReal :=
        fun w hw p ↦ by rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hw]
      have hadd : ∀ (m₁ m₂ : Measure (EuclideanSpace ℝ (Fin 2))),
          [IsFiniteMeasure m₁] → [IsFiniteMeasure m₂] →
          (m₁ s + m₂ s).toReal = (m₁ s).toReal + (m₂ s).toReal := fun m₁ m₂ _ _ ↦
        ENNReal.toReal_add (measure_ne_top m₁ s) (measure_ne_top m₂ s)
      have : ∀ (w : ℝ) (p : EuclideanSpace ℝ (Fin 2)),
          IsFiniteMeasure (ENNReal.ofReal w • Measure.dirac p) := fun _ _ ↦ ⟨by simp⟩
      change _ = ((ENNReal.ofReal C.ν₁ • Measure.dirac C.y₁ +
          ENNReal.ofReal C.ν₂ • Measure.dirac C.y₂) s).toReal -
        ((ENNReal.ofReal C.μ₁ • Measure.dirac C.x₁ +
          ENNReal.ofReal C.μ₂ • Measure.dirac C.x₂) s).toReal
      rw [add_apply, add_apply, hadd, hadd, hre _ C.ν₁_pos.le, hre _ C.ν₂_pos.le,
        hre _ C.μ₁_pos.le, hre _ C.μ₂_pos.le, ← hr0, ← hr1, ← hc0, ← hc1]; ring
    · rename_i coord
      simp only [fp, add_apply, smul_apply, basicPointLoad_F, sub_apply, FirstOrderLoad.ofMeasure_F,
        zero_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul]
      have hdir : ∀ a v : EuclideanSpace ℝ (Fin 2),
          ((Measure.dirac a).withDensityᵥ (fun _ ↦ v) s) coord =
            (Measure.dirac a s).toReal * v coord := fun a v ↦ by
        rw [withDensityᵥ_apply (integrable_const v) hs, integral_const, PiLp.smul_apply,
          smul_eq_mul, measureReal_def, Measure.restrict_apply_univ, mul_comm]
      simp_rw [hdir]
      have hr0' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v coord) (C.sum_γ_zPt_sub_x 0)
      have hr1' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v coord) (C.sum_γ_zPt_sub_x 1)
      have hc0' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v coord) (C.sum_γ_zPt_sub_y 0)
      have hc1' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v coord) (C.sum_γ_zPt_sub_y 1)
      simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
        smul_eq_mul] at hr0' hr1' hc0' hc1' ⊢
      linear_combination (Measure.dirac (C.y 0) s).toReal * hc0' +
        (Measure.dirac (C.y 1) s).toReal * hc1' -
        (Measure.dirac (C.x 0) s).toReal * hr0' - (Measure.dirac (C.x 1) s).toReal * hr1'
  have hdiv_σ : HasDiv2 C.σA (FirstOrderLoad.ofMeasure C.μ C.ν) := by
    rw [hσ_eq, ← hf_eq]; exact hdiv_sum
  have henergy_le : beckmannEnergy C.σA ≤ MeasureTheory.threePointCost C.πA := by
    have hcost : MeasureTheory.threePointCost C.πA =
        ∑ i : Fin 2, ∑ j : Fin 2, C.γ i j * cost3 (C.x i) (C.y j) (C.zPt i j) := by
      rw [← integral_cost3_eq_threePointCost C.πA, C.integral_πA hγ]; simp [smul_eq_mul]
    rw [hcost, hσ_eq]
    have hba : ∀ i j, beckmannEnergy (σp i j) ≤ C.γ i j * cost3 (C.x i) (C.y j) (C.zPt i j) :=
      fun i j ↦ by
        rw [beckmannEnergy_smul, abs_of_nonneg (hγ i j)]
        exact mul_le_mul_of_nonneg_left (beckmannEnergy_twoBarMeasure_le _ _ _) (hγ i j)
    have hle4 := (beckmannEnergy_add_le (σp 0 0 + σp 0 1) (σp 1 0 + σp 1 1)).trans
      (add_le_add (beckmannEnergy_add_le (σp 0 0) (σp 0 1))
        (beckmannEnergy_add_le (σp 1 0) (σp 1 1)))
    simp only [Fin.sum_univ_two]; linarith [hba 0 0, hba 0 1, hba 1 0, hba 1 1]
  have hdual_eq := hessianKRValue_eq_beckmannValue
    (FirstOrderLoad.isAdmissible_ofMeasure C.memLp_μ C.memLp_ν)
    ((FirstOrderLoad.isBalanced_ofMeasure_iff C.memLp_μ C.memLp_ν).mpr C.measureMean_eq)
  have hkr_ot := hessianKRValue_ofMeasure_eq_ot3Value C.memLp_μ C.memLp_ν C.measureMean_eq
  have hbeck_le : beckmannValue (FirstOrderLoad.ofMeasure C.μ C.ν) ≤ beckmannEnergy C.σA :=
    beckmannValue_def _ ▸ csInf_le ⟨0, by rintro _ ⟨τ, _, rfl⟩; exact beckmannEnergy_nonneg τ⟩
      ⟨C.σA, hdiv_σ, rfl⟩
  exact ⟨hdiv_σ, le_antisymm (by linarith) hbeck_le⟩

end TwoPointConfig

end CaseA

section WitnessCaseA

/-- Concrete non-degenerate Case (A) witness on `EuclideanSpace ℝ (Fin 2)` with acute opposite
edges ($x_1 = (1, 0)$, $x_2 = (-1, 0)$, $y_1 = (1, 2)$, $y_2 = (-1, -2)$), verifying joint
inhabitation of `TwoPointConfig`, Case (A) angle inequalities, nonnegativity of $\gamma_{ij}$, and
strictly positive optimal transport value. -/
theorem exists_caseA_twoPoint_witness :
    ∃ C : TwoPointConfig,
      (0 ≤ ⟪C.x₂ - C.y₂, C.y₁ - C.x₁⟫ ∧ 0 ≤ ⟪C.x₁ - C.y₂, C.y₁ - C.x₂⟫) ∧
      (∀ i j : Fin 2, 0 ≤ C.γ i j) ∧ 0 < ot3Value C.μ C.ν := by
  let x₁ := TwoPointConfig.vec2 1 0; let y₁ := TwoPointConfig.vec2 1 2
  have hx₁ : x₁ ≠ 0 := fun h ↦ by
    have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h; norm_num [x₁] at this
  have hy₁ : y₁ ≠ 0 := fun h ↦ by
    have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h; norm_num [y₁] at this
  let C := TwoPointConfig.ofNegSmul hx₁ hy₁ one_pos one_pos
    (TwoPointConfig.linearIndependent_of_det_ne_zero (by norm_num [x₁, y₁]))
  have hx2 : C.x₂ = -x₁ := by simp [C]
  have hy2 : C.y₂ = -y₁ := by simp [C]
  have h1 : 0 ≤ ⟪C.x₂ - C.y₂, C.y₁ - C.x₁⟫ := by
    change 0 ≤ ⟪C.x₂ - C.y₂, y₁ - x₁⟫; rw [hx2, hy2, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two, x₁, y₁]
  have h2 : 0 ≤ ⟪C.x₁ - C.y₂, C.y₁ - C.x₂⟫ := by
    change 0 ≤ ⟪x₁ - C.y₂, y₁ - C.x₂⟫; rw [hx2, hy2, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two, x₁, y₁]; norm_num
  have hγ := C.caseA_iff_forall_γ_nonneg.mp ⟨h1, h2⟩
  have hot_pos : 0 < ot3Value C.μ C.ν := by
    have hkr_ot := hessianKRValue_ofMeasure_eq_ot3Value C.memLp_μ C.memLp_ν C.measureMean_eq
    let u₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    have hu₀ : MeasureTheory.HasOneLipGrad u₀ := MeasureTheory.hasOneLipGrad_half_norm_sq
    have hbdd : BddAbove { r : ℝ | ∃ u, MeasureTheory.HasOneLipGrad u ∧
        r = (FirstOrderLoad.ofMeasure C.μ C.ν).eval u } := by
      have hfin := MeasureTheory.zolotarev2EDist_ne_top_of_measureMean_eq
        C.memLp_μ C.memLp_ν C.measureMean_eq
      exact ⟨MeasureTheory.zolotarev2Dist C.μ C.ν, fun _ ⟨w, hw, hr⟩ ↦ hr ▸ by
        rw [FirstOrderLoad.eval_ofMeasure (hw.integrable C.memLp_μ) (hw.integrable C.memLp_ν)]
        exact MeasureTheory.integral_sub_le_zolotarev2Dist hw hfin⟩
    have hle_kr : (FirstOrderLoad.ofMeasure C.μ C.ν).eval u₀ ≤
        hessianKRValue (FirstOrderLoad.ofMeasure C.μ C.ν) := by
      rw [hessianKRValue_def]; exact le_csSup hbdd ⟨u₀, hu₀, rfl⟩
    have hx_sq : ‖x₁‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [x₁, Fin.sum_univ_two]
    have hy_sq : ‖y₁‖ ^ 2 = 5 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [y₁, Fin.sum_univ_two]; norm_num
    have hμ₁ : C.μ₁ = 1 / 2 := by
      dsimp [TwoPointConfig.μ₁]; rw [show C.x₁ = x₁ from rfl, hx2, norm_neg]
      field_simp [C.norm_x₁_pos.ne']; ring
    have hν₁ : C.ν₁ = 1 / 2 := by
      dsimp [TwoPointConfig.ν₁]; rw [show C.y₁ = y₁ from rfl, hy2, norm_neg]
      field_simp [C.norm_y₁_pos.ne']; ring
    have hμ₂ : C.μ₂ = 1 / 2 := by linarith [C.μ₁_add_μ₂]
    have hν₂ : C.ν₂ = 1 / 2 := by linarith [C.ν₁_add_ν₂]
    have hev_pos : 0 < (FirstOrderLoad.ofMeasure C.μ C.ν).eval u₀ := by
      rw [FirstOrderLoad.eval_ofMeasure (hu₀.integrable C.memLp_μ) (hu₀.integrable C.memLp_ν),
        C.integral_μ, C.integral_ν]
      simp only [u₀, smul_eq_mul, hμ₁, hμ₂, hν₁, hν₂, show C.x₁ = x₁ from rfl, hx2,
        show C.y₁ = y₁ from rfl, hy2, norm_neg, hx_sq, hy_sq]; norm_num
    linarith
  exact ⟨C, ⟨h1, h2⟩, hγ, hot_pos⟩

end WitnessCaseA

end Papers.arxiv_2412_00516

