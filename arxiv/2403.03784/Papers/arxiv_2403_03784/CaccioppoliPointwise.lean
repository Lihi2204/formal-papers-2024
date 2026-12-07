/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqing Wang, Yuan Zhou, "A quantitative
   second order Sobolev regularity for (inhmogeneous) normalized $p(\cdot)$-Laplace equations",
   arXiv:2403.03784v1, https://arxiv.org/abs/2403.03784. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.NormalizedPLaplace.Defs
public import PaperLib.Analysis.PDE.NormalizedPLaplace.Viscosity

import PaperLib.Analysis.PDE.NormalizedPLaplace.HessianAlgebra
import Papers.arxiv_2403_03784.Defs

/-!
# Section 3 (Part 1): Structural Constants and Pointwise $\sigma_2$-Estimate

Establishes the explicit structural constants (`caccioppoliEta`, `caccioppoliSigma2Const`,
`caccioppoliRhsConst`, `caccioppoliConst`) and the 5-step pointwise Jacobian Frobenius–$\sigma_2$
inequality (`frobeniusNorm_sq_jacobianMatrix_powerGradient_le_sigma2_add_rhs`, eq. (3.2))
of Lemma 3.1 in Wang–Zhou (`arXiv:2403.03784v1`) for classical $C^2$ solutions to the regularized
normalized $p(\cdot)$-Laplace equation across $\beta > \beta_\star(n, t_+)$.

## Main declarations

* `Papers.arxiv_2403_03784.caccioppoliEta`, `Papers.arxiv_2403_03784.caccioppoliSigma2Const`,
  `Papers.arxiv_2403_03784.caccioppoliRhsConst`, `Papers.arxiv_2403_03784.caccioppoliConst`.
* `Papers.arxiv_2403_03784.frobeniusNorm_sq_jacobianMatrix_powerGradient_le_sigma2_add_rhs`.

## Source correspondence

* Section 3, Proof of eq. (3.2) in Lemma 3.1 (`main.tex` L1182–1499) of
  `arXiv:2403.03784v1`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2403_03784

open Filter InnerProductSpace MeasureTheory Metric NormalizedPLaplace PaperLib.Curvilinear
  PaperLib.NormalizedPLaplace Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Laplacian Matrix
  Matrix.Norms.Frobenius RealInnerProductSpace Topology

noncomputable section

/-! ### Section 1: Explicit Structural Constants -/

section Constants

/-- Small positive ellipticity-absorption parameter $\eta_\star(t_-, t_+, n, \beta) \in (0, 1/2]$
for the regularized normalized $p(\cdot)$-Laplace $\sigma_2$ estimate when $n \ge 2$,
$1 < t_- \le t_+$, and $\beta > \beta_\star(n, t_+)$. -/
def caccioppoliEta (t_minus t_plus : ℝ) (n : ℕ) (β : ℝ) : ℝ :=
  min (min (1 / 2) ((1 + β) / 2))
    (min (((n : ℝ) - 1) * (β - betaStar n t_plus) / (1 + 4 * |β|))
      (((n : ℝ) - 1) * (t_minus - 1) * (β - betaStar n t_plus) /
        (2 * (1 + max ((t_minus - 2) ^ 2) ((t_plus - 2) ^ 2)))))

/-- Definitional unfolding of `caccioppoliEta`. -/
theorem caccioppoliEta_def (t_minus t_plus : ℝ) (n : ℕ) (β : ℝ) :
    caccioppoliEta t_minus t_plus n β =
      min (min (1 / 2) ((1 + β) / 2))
        (min (((n : ℝ) - 1) * (β - betaStar n t_plus) / (1 + 4 * |β|))
          (((n : ℝ) - 1) * (t_minus - 1) * (β - betaStar n t_plus) /
            (2 * (1 + max ((t_minus - 2) ^ 2) ((t_plus - 2) ^ 2))))) := by
  rw [caccioppoliEta]

/-- Under $n \ge 2$, $1 < t_- \le t_+$, and $\beta > \beta_\star(n, t_+)$,
`caccioppoliEta` is strictly positive. -/
theorem caccioppoliEta_pos {t_minus t_plus : ℝ} {n : ℕ} {β : ℝ}
    (hn : 2 ≤ n) (ht_minus : 1 < t_minus) (ht_plus : t_minus ≤ t_plus)
    (hβ : betaStar n t_plus < β) :
    0 < caccioppoliEta t_minus t_plus n β := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  have ht1 : 0 < t_minus - 1 := by linarith
  have hβ_diff : 0 < β - betaStar n t_plus := by linarith
  have hβ1 : 0 < 1 + β := by linarith [neg_one_le_betaStar hn (ht_minus.trans_le ht_plus)]
  have hmax_pos : 0 < 2 * (1 + max ((t_minus - 2) ^ 2) ((t_plus - 2) ^ 2)) := by
    have hnn : 0 ≤ max ((t_minus - 2) ^ 2) ((t_plus - 2) ^ 2) :=
      (sq_nonneg (t_minus - 2)).trans (le_max_left _ _)
    linarith
  rw [caccioppoliEta_def]
  refine lt_min (lt_min (by norm_num) (by positivity)) (lt_min (by positivity) ?_)
  exact div_pos (mul_pos (mul_pos hn1 ht1) hβ_diff) hmax_pos

/-- `caccioppoliEta` is bounded above by $1 / 2$. -/
theorem caccioppoliEta_le_half (t_minus t_plus : ℝ) (n : ℕ) (β : ℝ) :
    caccioppoliEta t_minus t_plus n β ≤ 1 / 2 := by
  rw [caccioppoliEta_def]
  exact (min_le_left _ _).trans (min_le_left _ _)

private lemma caccioppoliEta_le_one_add_div_two (t_minus t_plus : ℝ) (n : ℕ) (β : ℝ) :
    caccioppoliEta t_minus t_plus n β ≤ (1 + β) / 2 := by
  rw [caccioppoliEta_def]
  exact (min_le_left _ _).trans (min_le_right _ _)

private lemma caccioppoliEta_le_abs_beta_bound (t_minus t_plus : ℝ) (n : ℕ) (β : ℝ) :
    caccioppoliEta t_minus t_plus n β ≤
      ((n : ℝ) - 1) * (β - betaStar n t_plus) / (1 + 4 * |β|) := by
  rw [caccioppoliEta_def]
  exact (min_le_right _ _).trans (min_le_left _ _)

private lemma caccioppoliEta_le_sq_bound (t_minus t_plus : ℝ) (n : ℕ) (β : ℝ) :
    caccioppoliEta t_minus t_plus n β ≤
      ((n : ℝ) - 1) * (t_minus - 1) * (β - betaStar n t_plus) /
        (2 * (1 + max ((t_minus - 2) ^ 2) ((t_plus - 2) ^ 2))) := by
  rw [caccioppoliEta_def]
  exact (min_le_right _ _).trans (min_le_right _ _)

/-- Structural coefficient $C_\star(t_-, t_+, n, \beta) \ge 2$ of
$\sigma_2(D F_{\beta, \varepsilon}(\nabla v))$ in the pointwise regularized $\sigma_2$ estimate. -/
def caccioppoliSigma2Const (t_minus t_plus : ℝ) (n : ℕ) (β : ℝ) : ℝ :=
  (1 + |β|) ^ 2 * (4 + 2 * |(n : ℝ) - 1| / |caccioppoliEta t_minus t_plus n β|)

/-- Definitional unfolding of `caccioppoliSigma2Const`. -/
theorem caccioppoliSigma2Const_def (t_minus t_plus : ℝ) (n : ℕ) (β : ℝ) :
    caccioppoliSigma2Const t_minus t_plus n β =
      (1 + |β|) ^ 2 * (4 + 2 * |(n : ℝ) - 1| / |caccioppoliEta t_minus t_plus n β|) := by
  rw [caccioppoliSigma2Const]

/-- `caccioppoliSigma2Const` is at least $2$. -/
theorem two_le_caccioppoliSigma2Const (t_minus t_plus : ℝ) (n : ℕ) (β : ℝ) :
    2 ≤ caccioppoliSigma2Const t_minus t_plus n β := by
  rw [caccioppoliSigma2Const_def]
  have h1 : 1 ≤ (1 + |β|) ^ 2 := by nlinarith [abs_nonneg β]
  have hdiv : 0 ≤ 2 * |(n : ℝ) - 1| / |caccioppoliEta t_minus t_plus n β| := by positivity
  nlinarith

/-- `caccioppoliSigma2Const` is at least $1$. -/
theorem one_le_caccioppoliSigma2Const (t_minus t_plus : ℝ) (n : ℕ) (β : ℝ) :
    1 ≤ caccioppoliSigma2Const t_minus t_plus n β :=
  one_le_two.trans (two_le_caccioppoliSigma2Const t_minus t_plus n β)

/-- Positivity of `caccioppoliSigma2Const`. -/
@[simp]
theorem caccioppoliSigma2Const_pos (t_minus t_plus : ℝ) (n : ℕ) (β : ℝ) :
    0 < caccioppoliSigma2Const t_minus t_plus n β :=
  zero_lt_one.trans_le (one_le_caccioppoliSigma2Const t_minus t_plus n β)

/-- Structural coefficient $\widetilde{C}_\star(t_-, t_+, n, \beta) \ge 1$ of
$(\|\nabla v\|^2 + \varepsilon)^\beta (g - v)^2$ in the pointwise regularized $\sigma_2$
estimate. -/
def caccioppoliRhsConst (t_minus t_plus : ℝ) (n : ℕ) (β : ℝ) : ℝ :=
  (1 + |β|) ^ 2 *
    (2 + |(n : ℝ) - 1| / |caccioppoliEta t_minus t_plus n β| +
      (1 + |(n : ℝ) - 1| * max |t_minus - 2| |t_plus - 2| + (n : ℝ) * |β|) ^ 2 /
        caccioppoliEta t_minus t_plus n β ^ 2)

/-- Definitional unfolding of `caccioppoliRhsConst`. -/
theorem caccioppoliRhsConst_def (t_minus t_plus : ℝ) (n : ℕ) (β : ℝ) :
    caccioppoliRhsConst t_minus t_plus n β =
      (1 + |β|) ^ 2 *
        (2 + |(n : ℝ) - 1| / |caccioppoliEta t_minus t_plus n β| +
          (1 + |(n : ℝ) - 1| * max |t_minus - 2| |t_plus - 2| + (n : ℝ) * |β|) ^ 2 /
            caccioppoliEta t_minus t_plus n β ^ 2) := by
  rw [caccioppoliRhsConst]

/-- `caccioppoliRhsConst` is at least $1$. -/
theorem one_le_caccioppoliRhsConst (t_minus t_plus : ℝ) (n : ℕ) (β : ℝ) :
    1 ≤ caccioppoliRhsConst t_minus t_plus n β := by
  rw [caccioppoliRhsConst_def]
  have h1 : 1 ≤ (1 + |β|) ^ 2 := by nlinarith [abs_nonneg β]
  have hdiv1 : 0 ≤ |(n : ℝ) - 1| / |caccioppoliEta t_minus t_plus n β| := by positivity
  have hdiv2 : 0 ≤
      (1 + |(n : ℝ) - 1| * max |t_minus - 2| |t_plus - 2| + (n : ℝ) * |β|) ^ 2 /
        caccioppoliEta t_minus t_plus n β ^ 2 := by positivity
  nlinarith

/-- Positivity of `caccioppoliRhsConst`. -/
@[simp]
theorem caccioppoliRhsConst_pos (t_minus t_plus : ℝ) (n : ℕ) (β : ℝ) :
    0 < caccioppoliRhsConst t_minus t_plus n β :=
  zero_lt_one.trans_le (one_le_caccioppoliRhsConst t_minus t_plus n β)

/-- Structural constant $C_\sharp(t_-, t_+, n, \beta) \ge 2$ in the integral Caccioppoli
inequality for regularized normalized $p(\cdot)$-Laplace solutions. -/
def caccioppoliConst (t_minus t_plus : ℝ) (n : ℕ) (β : ℝ) : ℝ :=
  max (8 * ((n : ℝ) ^ 2 + 1) * caccioppoliSigma2Const t_minus t_plus n β ^ 2)
    (2 * caccioppoliRhsConst t_minus t_plus n β)

/-- Definitional unfolding of `caccioppoliConst`. -/
theorem caccioppoliConst_def (t_minus t_plus : ℝ) (n : ℕ) (β : ℝ) :
    caccioppoliConst t_minus t_plus n β =
      max (8 * ((n : ℝ) ^ 2 + 1) * caccioppoliSigma2Const t_minus t_plus n β ^ 2)
        (2 * caccioppoliRhsConst t_minus t_plus n β) := by
  rw [caccioppoliConst]

/-- `caccioppoliConst` is at least $2$. -/
theorem two_le_caccioppoliConst (t_minus t_plus : ℝ) (n : ℕ) (β : ℝ) :
    2 ≤ caccioppoliConst t_minus t_plus n β := by
  rw [caccioppoliConst_def]
  have h := one_le_caccioppoliRhsConst t_minus t_plus n β
  exact (by linarith : (2 : ℝ) ≤ 2 * caccioppoliRhsConst t_minus t_plus n β).trans
    (le_max_right _ _)

/-- `caccioppoliConst` is at least $1$. -/
theorem one_le_caccioppoliConst (t_minus t_plus : ℝ) (n : ℕ) (β : ℝ) :
    1 ≤ caccioppoliConst t_minus t_plus n β :=
  one_le_two.trans (two_le_caccioppoliConst t_minus t_plus n β)

/-- Positivity of `caccioppoliConst`. -/
@[simp]
theorem caccioppoliConst_pos (t_minus t_plus : ℝ) (n : ℕ) (β : ℝ) :
    0 < caccioppoliConst t_minus t_plus n β :=
  zero_lt_one.trans_le (one_le_caccioppoliConst t_minus t_plus n β)

end Constants

/-! ### Section 2: Pointwise $\sigma_2$ Estimate (eq. (3.2)) -/

section PointwiseEstimate

private lemma laplacian_eq_of_solution {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {p g : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : IsClassicalRegNormalizedPLaplaceSolution U p g ε v)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    ContDiffAt ℝ 2 v x ∧
      Δ v x = -(g x - v x) - (p x - 2) * (infinityLaplacian v x / (‖∇ v x‖ ^ 2 + ε)) := by
  rw [isClassicalRegNormalizedPLaplaceSolution_iff] at hv
  have hv_at : ContDiffAt ℝ 2 v x := hv.1.contDiffAt (hU.mem_nhds hx)
  have hpde := hv.2 x hx
  rw [regNormalizedPLaplaceOp_def, ← infinityLaplacian_def,
    ← trace_hessianMatrix_eq_trace_hessianOperator hv_at,
    trace_hessianMatrix_eq_laplacian hv_at] at hpde
  exact ⟨hv_at, by linarith⟩

private lemma abs_sub_two_le_max {t_minus t_plus t : ℝ} (hlo : t_minus ≤ t) (hhi : t ≤ t_plus) :
    |t - 2| ≤ max |t_minus - 2| |t_plus - 2| ∧
      (t - 2) ^ 2 ≤ max ((t_minus - 2) ^ 2) ((t_plus - 2) ^ 2) := by
  have habs : |t - 2| ≤ max |t_minus - 2| |t_plus - 2| := by
    rcases le_or_gt 2 t with h2 | h2
    · rw [abs_of_nonneg (by linarith)]
      exact (by linarith : t - 2 ≤ t_plus - 2).trans
        ((le_abs_self _).trans (le_max_right _ _))
    · rw [abs_of_neg (by linarith)]
      exact (by linarith : -(t - 2) ≤ -(t_minus - 2)).trans
        ((neg_le_abs _).trans (le_max_left _ _))
  refine ⟨habs, ?_⟩
  rcases le_total |t_minus - 2| |t_plus - 2| with hm | hm
  · rw [max_eq_right hm] at habs
    exact (sq_abs (t - 2) ▸ sq_abs (t_plus - 2) ▸ pow_le_pow_left₀ (abs_nonneg _) habs 2).trans
      (le_max_right _ _)
  · rw [max_eq_left hm] at habs
    exact (sq_abs (t - 2) ▸ sq_abs (t_minus - 2) ▸ pow_le_pow_left₀ (abs_nonneg _) habs 2).trans
      (le_max_left _ _)

private lemma k2_nonneg_of_caccioppoliEta {n : ℕ} (hn : 2 ≤ n)
    {t_minus t_plus p_x β τ : ℝ}
    (ht_minus : 1 < t_minus) (ht_plus : t_minus ≤ t_plus)
    (hp_lo : t_minus ≤ p_x) (hp_hi : p_x ≤ t_plus)
    (hβ : betaStar n t_plus < β) (hτ : 1 < τ) :
    0 ≤ (((n : ℝ) - 1 + 2 * caccioppoliEta t_minus t_plus n β) * β * (1 / τ) + ((n : ℝ) - 1)) * τ -
          (((n : ℝ) - 2) / 2 + caccioppoliEta t_minus t_plus n β) * (p_x - 2) ^ 2 * (1 / τ) +
          (p_x - 2) * (1 + ((n : ℝ) - 1 + 2 * caccioppoliEta t_minus t_plus n β) * β * (1 / τ)) -
          ((n : ℝ) - 2) / 2 * τ := by
  set η := caccioppoliEta t_minus t_plus n β
  have hη_pos : 0 < η := caccioppoliEta_pos hn ht_minus ht_plus hβ
  have hτ_pos : 0 < τ := zero_lt_one.trans hτ
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1_pos : 0 < (n : ℝ) - 1 := by linarith
  set a : ℝ := p_x - 2
  set K₂ : ℝ := (((n : ℝ) - 1 + 2 * η) * β * (1 / τ) + ((n : ℝ) - 1)) * τ -
    (((n : ℝ) - 2) / 2 + η) * a ^ 2 * (1 / τ) +
    a * (1 + ((n : ℝ) - 1 + 2 * η) * β * (1 / τ)) - ((n : ℝ) - 2) / 2 * τ
  suffices hτK₂ : 0 ≤ τ * K₂ from nonneg_of_mul_nonneg_right hτK₂ hτ_pos
  have hid : τ * K₂ =
      (a + τ) * (((n : ℝ) - 1 + 2 * η) * β + ((n : ℝ) - 1) * τ - ((n : ℝ) - 2) / 2 * (a + τ)) -
        η * a ^ 2 := by
    dsimp only [K₂]; field_simp [hτ_pos.ne']; ring
  have haτ : t_minus - 1 ≤ a + τ := by dsimp only [a]; linarith
  have haτ_pos : 0 < a + τ := by linarith
  have hfac2_base : ((n : ℝ) - 1) * (β - betaStar n t_plus) + 2 * η * β ≤
      ((n : ℝ) - 1 + 2 * η) * β + ((n : ℝ) - 1) * τ - ((n : ℝ) - 2) / 2 * (a + τ) := by
    have hstar : ((n : ℝ) - 1) * (β - betaStar n t_plus) =
        ((n : ℝ) - 1) * β + (n : ℝ) / 2 - ((n : ℝ) - 2) / 2 * (t_plus - 2) := by
      rw [betaStar_def]; field_simp [hn1_pos.ne']; ring
    have hstep1 : ((n : ℝ) - 1 + 2 * η) * β + ((n : ℝ) - 1) * τ - ((n : ℝ) - 2) / 2 * (a + τ) =
        ((n : ℝ) - 1) * β + (n : ℝ) / 2 * τ - ((n : ℝ) - 2) / 2 * (p_x - 2) + 2 * η * β := by
      dsimp only [a]; ring
    rw [hstar, hstep1]
    have hτ_term : (n : ℝ) / 2 ≤ (n : ℝ) / 2 * τ := le_mul_of_one_le_right (by positivity) hτ.le
    have hp_term : ((n : ℝ) - 2) / 2 * (p_x - 2) ≤ ((n : ℝ) - 2) / 2 * (t_plus - 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hfac2 : 1 / 2 * (((n : ℝ) - 1) * (β - betaStar n t_plus)) ≤
      ((n : ℝ) - 1) * (β - betaStar n t_plus) + 2 * η * β := by
    rcases le_or_gt 0 β with hβ0 | hβ0
    · have h1 : 0 ≤ 2 * η * β := by positivity
      have h2 : 0 ≤ ((n : ℝ) - 1) * (β - betaStar n t_plus) :=
        mul_nonneg hn1_pos.le (by linarith)
      linarith
    · have hη_le : η ≤ ((n : ℝ) - 1) * (β - betaStar n t_plus) / (1 + 4 * |β|) :=
        caccioppoliEta_le_abs_beta_bound t_minus t_plus n β
      have hmul : η * (1 + 4 * |β|) ≤ ((n : ℝ) - 1) * (β - betaStar n t_plus) :=
        (le_div_iff₀ (by positivity)).mp hη_le
      have habsβ : |β| = -β := abs_of_neg hβ0
      nlinarith [mul_nonneg hη_pos.le (abs_nonneg β)]
  have hprod : 1 / 2 * (((n : ℝ) - 1) * (t_minus - 1) * (β - betaStar n t_plus)) ≤
      (a + τ) *
        (((n : ℝ) - 1 + 2 * η) * β + ((n : ℝ) - 1) * τ - ((n : ℝ) - 2) / 2 * (a + τ)) := by
    have hnn : 0 ≤ 1 / 2 * (((n : ℝ) - 1) * (β - betaStar n t_plus)) :=
      mul_nonneg (by positivity) (mul_nonneg hn1_pos.le (by linarith))
    calc 1 / 2 * (((n : ℝ) - 1) * (t_minus - 1) * (β - betaStar n t_plus))
        = (t_minus - 1) * (1 / 2 * (((n : ℝ) - 1) * (β - betaStar n t_plus))) := by ring
      _ ≤ (a + τ) *
            (((n : ℝ) - 1 + 2 * η) * β + ((n : ℝ) - 1) * τ - ((n : ℝ) - 2) / 2 * (a + τ)) :=
          mul_le_mul haτ (hfac2.trans hfac2_base) hnn haτ_pos.le
  have hη_sq : η * a ^ 2 ≤
      1 / 2 * (((n : ℝ) - 1) * (t_minus - 1) * (β - betaStar n t_plus)) := by
    have hη_le := caccioppoliEta_le_sq_bound t_minus t_plus n β
    have ha_sq : a ^ 2 ≤ max ((t_minus - 2) ^ 2) ((t_plus - 2) ^ 2) :=
      (abs_sub_two_le_max hp_lo hp_hi).2
    have hden : 0 < 2 * (1 + max ((t_minus - 2) ^ 2) ((t_plus - 2) ^ 2)) := by
      have hnn : 0 ≤ max ((t_minus - 2) ^ 2) ((t_plus - 2) ^ 2) :=
        (sq_nonneg (t_minus - 2)).trans (le_max_left _ _)
      linarith
    have hmul : η * (2 * (1 + max ((t_minus - 2) ^ 2) ((t_plus - 2) ^ 2))) ≤
        ((n : ℝ) - 1) * (t_minus - 1) * (β - betaStar n t_plus) :=
      (le_div_iff₀ hden).mp hη_le
    have hle_a : η * a ^ 2 ≤ η * (1 + max ((t_minus - 2) ^ 2) ((t_plus - 2) ^ 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) hη_pos.le
    linarith
  rw [hid]
  linarith

private lemma step1_k_lower_bound {n : ℕ} (hn : 2 ≤ n) (η : ℝ)
    {F T S L r qn β σ₂ : ℝ}
    (hqn : qn ≠ 0) (hr : 0 < r)
    (hσ₂ : σ₂ = (1 / 2 : ℝ) * r ^ β * (F - T ^ 2) + β * r ^ (β - 1) * (S - T * L))
    (hhg : (n : ℝ) / ((n : ℝ) - 1) * S * qn ^ 2 -
        ((n : ℝ) - 2) / ((n : ℝ) - 1) * T ^ 2 * qn ^ 4 -
        2 / ((n : ℝ) - 1) * L * T * qn ^ 2 +
        ((n : ℝ) - 2) / ((n : ℝ) - 1) * (S * qn ^ 2 - L ^ 2) ≤ (F - T ^ 2) * qn ^ 4) :
    η * (qn ^ 2 / r) * F +
        (((n : ℝ) - 1 + 2 * η) * β * (qn ^ 2 / r) + ((n : ℝ) - 1)) * (S / r) -
        (((n : ℝ) - 2) / 2 + η) * (qn ^ 2 / r) * T ^ 2 -
        (1 + ((n : ℝ) - 1 + 2 * η) * β * (qn ^ 2 / r)) * (T * L / r) -
        ((n : ℝ) - 2) / 2 * (r / qn ^ 2) * (L / r) ^ 2 ≤
      ((n : ℝ) - 1 + 2 * η) * (qn ^ 2 / r) * (σ₂ / r ^ β) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1_pos : 0 < (n : ℝ) - 1 := by linarith
  have hqn2 : 0 < qn ^ 2 := sq_pos_of_ne_zero hqn
  have hrβ : 0 < r ^ β := Real.rpow_pos_of_pos hr β
  have hσ₂_div : σ₂ / r ^ β = (1 / 2 : ℝ) * (F - T ^ 2) + β * ((S - T * L) / r) := by
    rw [hσ₂, Real.rpow_sub_one hr.ne', div_eq_mul_inv]
    field_simp [hr.ne', hrβ.ne']
  have hmul := mul_le_mul_of_nonneg_left hhg
    (div_nonneg hn1_pos.le (by positivity : 0 ≤ 2 * qn ^ 2 * r))
  have h1 : ((n : ℝ) - 1) / (2 * qn ^ 2 * r) * ((F - T ^ 2) * qn ^ 4) =
      ((n : ℝ) - 1) / 2 * (qn ^ 2 / r) * (F - T ^ 2) := by
    field_simp [hqn, hr.ne']
  have h2 : ((n : ℝ) - 1) / (2 * qn ^ 2 * r) *
      ((n : ℝ) / ((n : ℝ) - 1) * S * qn ^ 2 -
        ((n : ℝ) - 2) / ((n : ℝ) - 1) * T ^ 2 * qn ^ 4 -
        2 / ((n : ℝ) - 1) * L * T * qn ^ 2 +
        ((n : ℝ) - 2) / ((n : ℝ) - 1) * (S * qn ^ 2 - L ^ 2)) =
      ((n : ℝ) - 1) * (S / r) - ((n : ℝ) - 2) / 2 * (qn ^ 2 / r) * T ^ 2 - T * L / r -
        ((n : ℝ) - 2) / 2 * (r / qn ^ 2) * (L / r) ^ 2 := by
    field_simp [hn1_pos.ne', hqn, hr.ne']
    ring
  have hK_eq : ((n : ℝ) - 1 + 2 * η) * (qn ^ 2 / r) * (σ₂ / r ^ β) =
      η * (qn ^ 2 / r) * (F - T ^ 2) + ((n : ℝ) - 1) / 2 * (qn ^ 2 / r) * (F - T ^ 2) +
        ((n : ℝ) - 1 + 2 * η) * β * (qn ^ 2 / r) * (S / r - T * L / r) := by
    rw [hσ₂_div, sub_div]; ring
  linarith

private lemma k1_young_lower_bound {n : ℕ} (hn : 2 ≤ n) (w β : ℝ)
    {η θ F Lr a P : ℝ}
    (hη_pos : 0 < η) (hη_half : η ≤ 1 / 2)
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1) (hF_nn : 0 ≤ F)
    (ha : |a| ≤ P) (hL_sq : Lr ^ 2 ≤ F * θ ^ 2) :
    -(η / 2 * θ * F + (1 + ((n : ℝ) - 1) * P + (n : ℝ) * |β|) ^ 2 / (2 * η) * θ * w ^ 2) ≤
      (1 + (-((n : ℝ) - 2 + 2 * η) * a + ((n : ℝ) - 1 + 2 * η) * β) * θ) * w * Lr := by
  set M_cross := 1 + ((n : ℝ) - 1) * P + (n : ℝ) * |β|
  set γ := -((n : ℝ) - 2 + 2 * η) * a + ((n : ℝ) - 1 + 2 * η) * β
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hc1_nn : 0 ≤ (n : ℝ) - 2 + 2 * η := by linarith
  have hc2_nn : 0 ≤ (n : ℝ) - 1 + 2 * η := by linarith
  have hγ_abs : |γ| ≤ ((n : ℝ) - 1) * P + (n : ℝ) * |β| := by
    have hγ_eq : γ = -(((n : ℝ) - 2 + 2 * η) * a) + ((n : ℝ) - 1 + 2 * η) * β := by
      dsimp only [γ]; ring
    have htri := abs_add_le (-(((n : ℝ) - 2 + 2 * η) * a)) (((n : ℝ) - 1 + 2 * η) * β)
    rw [← hγ_eq, abs_neg, abs_mul, abs_mul, abs_of_nonneg hc1_nn, abs_of_nonneg hc2_nn] at htri
    have hm1 : ((n : ℝ) - 2 + 2 * η) * |a| ≤ ((n : ℝ) - 1) * P :=
      mul_le_mul (by linarith) ha (abs_nonneg _) (by linarith)
    have hm2 : ((n : ℝ) - 1 + 2 * η) * |β| ≤ (n : ℝ) * |β| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    linarith
  have hγ_le : |1 + γ * θ| ≤ M_cross := by
    have h1 := abs_add_le (1 : ℝ) (γ * θ)
    rw [abs_one, abs_mul, abs_of_pos hθ_pos] at h1
    have h2 : |γ| * θ ≤ |γ| := mul_le_of_le_one_right (abs_nonneg _) hθ_le
    dsimp only [M_cross]
    linarith
  set A := η / 2 * θ * F
  set B := M_cross ^ 2 / (2 * η) * θ * w ^ 2
  have hAB_nn : 0 ≤ A + B := by positivity
  have hsq1 : (1 + γ * θ) ^ 2 ≤ M_cross ^ 2 := by
    rw [← sq_abs (1 + γ * θ)]
    exact pow_le_pow_left₀ (abs_nonneg _) hγ_le 2
  have hsq_lhs : (-(1 + γ * θ) * w * Lr) ^ 2 ≤ M_cross ^ 2 * w ^ 2 * (F * θ ^ 2) := by
    have heq : (-(1 + γ * θ) * w * Lr) ^ 2 = ((1 + γ * θ) ^ 2 * w ^ 2) * Lr ^ 2 := by ring
    rw [heq]
    have hm := mul_le_mul (mul_le_mul_of_nonneg_right hsq1 (sq_nonneg w)) hL_sq (sq_nonneg Lr)
      (mul_nonneg (sq_nonneg M_cross) (sq_nonneg w))
    linarith
  have h4AB : M_cross ^ 2 * w ^ 2 * (F * θ ^ 2) = 4 * A * B := by
    dsimp only [A, B]; field_simp [hη_pos.ne']; ring
  have h4le : 4 * A * B ≤ (A + B) ^ 2 := by nlinarith [sq_nonneg (A - B)]
  have habs_le := abs_le_of_sq_le_sq' (by linarith : (-(1 + γ * θ) * w * Lr) ^ 2 ≤ (A + B) ^ 2)
    hAB_nn
  linarith [habs_le.2]

private lemma rpow_frobenius_hessian_le_of_grad_ne_zero {n : ℕ} (hn : 2 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {p g : EuclideanSpace ℝ (Fin n) → ℝ} {ε β t_minus t_plus : ℝ}
    (hε : 0 < ε) (ht_minus : 1 < t_minus) (ht_plus : t_minus ≤ t_plus)
    (hp : ∀ x ∈ U, t_minus ≤ p x ∧ p x ≤ t_plus)
    (hβ : betaStar n t_plus < β)
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : IsClassicalRegNormalizedPLaplaceSolution U p g ε v)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hq : ∇ v x ≠ 0) :
    let η := caccioppoliEta t_minus t_plus n β
    let M_cross := 1 + ((n : ℝ) - 1) * max |t_minus - 2| |t_plus - 2| + (n : ℝ) * |β|
    (‖∇ v x‖ ^ 2 + ε) ^ β * frobeniusNorm (euclidHessian v x) ^ 2 ≤
      (4 + 2 * ((n : ℝ) - 1) / η) *
          sigma2Matrix (jacobianMatrix (fun y ↦ powerGradient β ε (∇ v y)) x) +
        (2 + ((n : ℝ) - 1) / η + M_cross ^ 2 / η ^ 2) *
          (‖∇ v x‖ ^ 2 + ε) ^ β * (g x - v x) ^ 2 := by
  intro η M_cross
  obtain ⟨hv_at, hlap⟩ := laplacian_eq_of_solution hU hv hx
  obtain ⟨hp_lo, hp_hi⟩ := hp x hx
  have hη_pos : 0 < η := caccioppoliEta_pos hn ht_minus ht_plus hβ
  have hη_half : η ≤ 1 / 2 := caccioppoliEta_le_half t_minus t_plus n β
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hqn : ‖∇ v x‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  have hq_pos : 0 < ‖∇ v x‖ ^ 2 := sq_pos_of_ne_zero hqn
  set r := ‖∇ v x‖ ^ 2 + ε
  have hr_pos : 0 < r := by positivity
  have hrβ_pos : 0 < r ^ β := Real.rpow_pos_of_pos hr_pos β
  set θ := ‖∇ v x‖ ^ 2 / r
  set τ := r / ‖∇ v x‖ ^ 2
  have hθ_pos : 0 < θ := div_pos hq_pos hr_pos
  have hθ_lt_one : θ < 1 := (div_lt_one hr_pos).mpr (by linarith)
  have hτ_gt_one : 1 < τ := (one_lt_div hq_pos).mpr (by linarith)
  have hinvτ : 1 / τ = θ := by dsimp only [θ, τ]; field_simp [hqn, hr_pos.ne']
  set F := frobeniusNorm (euclidHessian v x) ^ 2
  set S := ∑ i : Fin n, (∑ j : Fin n, euclidHessian v x i j * ∇ v x j) ^ 2
  set L := infinityLaplacian v x
  set w := g x - v x
  set a := p x - 2
  set σ₂ := sigma2Matrix (jacobianMatrix (fun y ↦ powerGradient β ε (∇ v y)) x)
  set K := ((n : ℝ) - 1 + 2 * η) * θ * (σ₂ / r ^ β)
  have hhg := hessian_gradient_ineq_of_isHermitian hn (isHermitian_hessianMatrix hv_at) (∇ v x)
  rw [trace_hessianMatrix_eq_laplacian hv_at, sum_mulVec_hessianMatrix_gradient_mul hv_at] at hhg
  have hK_step1 := step1_k_lower_bound hn η hqn hr_pos
    (sigma2Matrix_jacobianMatrix_powerGradient_gradient β hε hv_at) hhg
  have hcs1 := sq_mulVec_norm_sq_sub_inner_sq_nonneg (euclidHessian v x) (∇ v x)
  rw [sum_mulVec_hessianMatrix_gradient_mul hv_at] at hcs1
  have hS_cs : τ * (L / r) ^ 2 ≤ S / r := by
    have hdiv := div_le_div_of_nonneg_right (by linarith : L ^ 2 ≤ S * ‖∇ v x‖ ^ 2)
      (by positivity : 0 ≤ ‖∇ v x‖ ^ 2 * r)
    have hlhs : L ^ 2 / (‖∇ v x‖ ^ 2 * r) = τ * (L / r) ^ 2 := by
      dsimp only [τ]; field_simp [hqn, hr_pos.ne']
    have hrhs : S * ‖∇ v x‖ ^ 2 / (‖∇ v x‖ ^ 2 * r) = S / r := by
      field_simp [hqn, hr_pos.ne']
    linarith
  have hcoeff_S : 0 ≤ ((n : ℝ) - 1 + 2 * η) * β * θ + ((n : ℝ) - 1) := by
    have hnη : 0 ≤ (n : ℝ) - 1 + 2 * η := by linarith
    rcases le_or_gt 0 β with hβ0 | hβ0
    · exact add_nonneg (mul_nonneg (mul_nonneg hnη hβ0) hθ_pos.le) (by linarith)
    · have hη_β : η ≤ (1 + β) / 2 := caccioppoliEta_le_one_add_div_two t_minus t_plus n β
      have h1 : ((n : ℝ) - 1 + 2 * η) * β ≤ ((n : ℝ) - 1 + 2 * η) * β * θ :=
        le_mul_of_le_one_right (mul_nonpos_of_nonneg_of_nonpos hnη hβ0.le) hθ_lt_one.le
      have h2 : 0 ≤ ((n : ℝ) - 1 + 2 * η) * β + ((n : ℝ) - 1) := by
        have hβ1 : 0 < 1 + β := by linarith
        have h2ηβ : -2 * η ≤ 2 * η * β := by nlinarith
        have hn1β : 1 + β ≤ ((n : ℝ) - 1) * (1 + β) :=
          le_mul_of_one_le_left hβ1.le (by linarith)
        linarith
      linarith
  set γ := -((n : ℝ) - 2 + 2 * η) * a + ((n : ℝ) - 1 + 2 * η) * β
  set K₁ := (1 + γ * θ) * w * (L / r) - (((n : ℝ) - 2) / 2 + η) * θ * w ^ 2
  set K₂ := (((n : ℝ) - 1 + 2 * η) * β * (1 / τ) + ((n : ℝ) - 1)) * τ -
    (((n : ℝ) - 2) / 2 + η) * a ^ 2 * (1 / τ) +
    a * (1 + ((n : ℝ) - 1 + 2 * η) * β * (1 / τ)) - ((n : ℝ) - 2) / 2 * τ
  have hK₂_nn : 0 ≤ K₂ := k2_nonneg_of_caccioppoliEta hn ht_minus ht_plus hp_lo hp_hi hβ hτ_gt_one
  have hK_step2 : η * θ * F + K₂ * (L / r) ^ 2 + K₁ ≤ K := by
    have hS_bound := mul_le_mul_of_nonneg_left hS_cs hcoeff_S
    have halg : η * θ * F + (((n : ℝ) - 1 + 2 * η) * β * θ + ((n : ℝ) - 1)) * (τ * (L / r) ^ 2) -
        (((n : ℝ) - 2) / 2 + η) * θ * (-w - a * (L / r)) ^ 2 -
        (1 + ((n : ℝ) - 1 + 2 * η) * β * θ) * ((-w - a * (L / r)) * L / r) -
        ((n : ℝ) - 2) / 2 * τ * (L / r) ^ 2 =
        η * θ * F + K₂ * (L / r) ^ 2 + K₁ := by
      dsimp only [K₁, K₂, γ]; rw [hinvτ]; ring
    rw [hlap] at hK_step1
    linarith
  have hF_nn : 0 ≤ F := sq_nonneg _
  have hL_sq : (L / r) ^ 2 ≤ F * θ ^ 2 := by
    have hcs2 : S ≤ F * ‖∇ v x‖ ^ 2 :=
      sum_mulVec_sq_le_frobeniusNorm_sq_mul_norm_sq (euclidHessian v x) (∇ v x)
    have hL4 : L ^ 2 ≤ F * ‖∇ v x‖ ^ 4 := by
      calc L ^ 2 ≤ S * ‖∇ v x‖ ^ 2 := by linarith
        _ ≤ (F * ‖∇ v x‖ ^ 2) * ‖∇ v x‖ ^ 2 := mul_le_mul_of_nonneg_right hcs2 hq_pos.le
        _ = F * ‖∇ v x‖ ^ 4 := by ring
    have hdiv := div_le_div_of_nonneg_right hL4 (sq_nonneg r)
    have heq : F * (‖∇ v x‖ ^ 2) ^ 2 / r ^ 2 = F * θ ^ 2 := by
      dsimp only [θ]; field_simp [hr_pos.ne']
    have h4 : ‖∇ v x‖ ^ 4 = (‖∇ v x‖ ^ 2) ^ 2 := by ring
    rw [← div_pow, h4, heq] at hdiv
    exact hdiv
  have hyoung := k1_young_lower_bound hn w β hη_pos hη_half hθ_pos hθ_lt_one.le hF_nn
    (abs_sub_two_le_max hp_lo hp_hi).1 hL_sq
  have hK₂_term : 0 ≤ K₂ * (L / r) ^ 2 := mul_nonneg hK₂_nn (sq_nonneg _)
  have hK_final : η / 2 * θ * F -
      (M_cross ^ 2 / (2 * η) + ((n : ℝ) - 2) / 2 + η) * θ * w ^ 2 ≤ K := by
    dsimp only [K₁] at hK_step2
    linarith
  have hscaled := mul_le_mul_of_nonneg_left hK_final (by positivity : 0 ≤ 2 * r ^ β / (η * θ))
  have hlhs_eq : 2 * r ^ β / (η * θ) *
      (η / 2 * θ * F - (M_cross ^ 2 / (2 * η) + ((n : ℝ) - 2) / 2 + η) * θ * w ^ 2) =
      r ^ β * F - (2 + ((n : ℝ) - 2) / η + M_cross ^ 2 / η ^ 2) * r ^ β * w ^ 2 := by
    field_simp [hη_pos.ne', hθ_pos.ne']; ring
  have hrhs_eq : 2 * r ^ β / (η * θ) * K = (4 + 2 * ((n : ℝ) - 1) / η) * σ₂ := by
    dsimp only [K]; field_simp [hη_pos.ne', hθ_pos.ne', hrβ_pos.ne']; ring
  rw [hlhs_eq, hrhs_eq] at hscaled
  have hmono_rhs : (2 + ((n : ℝ) - 2) / η + M_cross ^ 2 / η ^ 2) * r ^ β * w ^ 2 ≤
      (2 + ((n : ℝ) - 1) / η + M_cross ^ 2 / η ^ 2) * r ^ β * w ^ 2 := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hrβ_pos.le) (sq_nonneg w)
    linarith [div_le_div_of_nonneg_right (by linarith : (n : ℝ) - 2 ≤ (n : ℝ) - 1) hη_pos.le]
  linarith

/-- Pointwise $\sigma_2$ estimate for classical $C^2$ solutions to the regularized normalized
$p(\cdot)$-Laplace equation when $n \ge 2$, $\varepsilon > 0$, $1 < t_- \le p(x) \le t_+$, and
$\beta > \beta_\star(n, t_+)$. -/
theorem frobeniusNorm_sq_jacobianMatrix_powerGradient_le_sigma2_add_rhs
    {n : ℕ} (hn : 2 ≤ n) {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {p g : EuclideanSpace ℝ (Fin n) → ℝ} {ε β t_minus t_plus : ℝ}
    (hε : 0 < ε) (ht_minus : 1 < t_minus) (ht_plus : t_minus ≤ t_plus)
    (hp : ∀ x ∈ U, t_minus ≤ p x ∧ p x ≤ t_plus) (hβ : betaStar n t_plus < β)
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : IsClassicalRegNormalizedPLaplaceSolution U p g ε v) :
    ∀ x ∈ U,
      frobeniusNorm (jacobianMatrix (fun y ↦ powerGradient β ε (∇ v y)) x) ^ 2 ≤
        caccioppoliSigma2Const t_minus t_plus n β *
          sigma2Matrix (jacobianMatrix (fun y ↦ powerGradient β ε (∇ v y)) x) +
        caccioppoliRhsConst t_minus t_plus n β * (‖∇ v x‖ ^ 2 + ε) ^ β * (g x - v x) ^ 2 := by
  intro x hx
  obtain ⟨hv_at, hlap⟩ := laplacian_eq_of_solution hU hv hx
  have hη_pos : 0 < caccioppoliEta t_minus t_plus n β :=
    caccioppoliEta_pos hn ht_minus ht_plus hβ
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1_nn : 0 ≤ (n : ℝ) - 1 := by linarith
  set η := caccioppoliEta t_minus t_plus n β
  set M_cross := 1 + ((n : ℝ) - 1) * max |t_minus - 2| |t_plus - 2| + (n : ℝ) * |β|
  set A₀ := 4 + 2 * ((n : ℝ) - 1) / η
  set B₀ := 2 + ((n : ℝ) - 1) / η + M_cross ^ 2 / η ^ 2
  have hC_sig : caccioppoliSigma2Const t_minus t_plus n β = (1 + |β|) ^ 2 * A₀ := by
    rw [caccioppoliSigma2Const_def, abs_of_nonneg hn1_nn, abs_of_pos hη_pos]
  have hC_rhs : caccioppoliRhsConst t_minus t_plus n β = (1 + |β|) ^ 2 * B₀ := by
    rw [caccioppoliRhsConst_def, abs_of_nonneg hn1_nn, abs_of_pos hη_pos]
  have hfrob_le := frobeniusNorm_sq_jacobianMatrix_powerGradient_le β hε hv_at
  suffices hcore :
      (‖∇ v x‖ ^ 2 + ε) ^ β * frobeniusNorm (euclidHessian v x) ^ 2 ≤
        A₀ * sigma2Matrix (jacobianMatrix (fun y ↦ powerGradient β ε (∇ v y)) x) +
          B₀ * (‖∇ v x‖ ^ 2 + ε) ^ β * (g x - v x) ^ 2 by
    have hmul := mul_le_mul_of_nonneg_left hcore (sq_nonneg (1 + |β|))
    rw [hC_sig, hC_rhs]
    linarith
  by_cases hq : ∇ v x = 0
  · have h0 : infinityLaplacian v x = 0 := by rw [infinityLaplacian_def, hq]; simp
    have hlap0 : Δ v x = -(g x - v x) := by
      rw [hlap, h0, zero_div, mul_zero, sub_zero]
    have hσ₂_0 := sigma2Matrix_jacobianMatrix_powerGradient_gradient β hε hv_at
    have hS0 : (∑ i : Fin n, (∑ j : Fin n, euclidHessian v x i j * ∇ v x j) ^ 2 -
        Δ v x * infinityLaplacian v x) = 0 := by simp [hq, h0]
    rw [hS0, mul_zero, add_zero, hlap0, neg_sq] at hσ₂_0
    have hA₀_ge : 2 ≤ A₀ := by
      have hdiv : 0 ≤ 2 * ((n : ℝ) - 1) / η := by positivity
      dsimp only [A₀]; linarith
    have hB₀_ge : A₀ / 2 ≤ B₀ := by
      have hhalf : A₀ / 2 = 2 + ((n : ℝ) - 1) / η := by dsimp only [A₀]; ring
      have hsq : 0 ≤ M_cross ^ 2 / η ^ 2 := by positivity
      rw [hhalf]; dsimp only [B₀]; linarith
    have hterm_nn :
        0 ≤ (‖∇ v x‖ ^ 2 + ε) ^ β * frobeniusNorm (euclidHessian v x) ^ 2 :=
      mul_nonneg (Real.rpow_nonneg (by positivity) β) (sq_nonneg _)
    have hrhs_nn : 0 ≤ (‖∇ v x‖ ^ 2 + ε) ^ β * (g x - v x) ^ 2 :=
      mul_nonneg (Real.rpow_nonneg (by positivity) β) (sq_nonneg _)
    have hid_A₀ : A₀ * sigma2Matrix (jacobianMatrix (fun y ↦ powerGradient β ε (∇ v y)) x) +
        (A₀ / 2) * (‖∇ v x‖ ^ 2 + ε) ^ β * (g x - v x) ^ 2 =
        (A₀ / 2) * ((‖∇ v x‖ ^ 2 + ε) ^ β * frobeniusNorm (euclidHessian v x) ^ 2) := by
      rw [hσ₂_0]; ring
    have h1 :
        (‖∇ v x‖ ^ 2 + ε) ^ β * frobeniusNorm (euclidHessian v x) ^ 2 ≤
          (A₀ / 2) * ((‖∇ v x‖ ^ 2 + ε) ^ β * frobeniusNorm (euclidHessian v x) ^ 2) :=
      le_mul_of_one_le_left hterm_nn (by linarith)
    have h2 : (A₀ / 2) * ((‖∇ v x‖ ^ 2 + ε) ^ β * (g x - v x) ^ 2) ≤
        B₀ * ((‖∇ v x‖ ^ 2 + ε) ^ β * (g x - v x) ^ 2) :=
      mul_le_mul_of_nonneg_right hB₀_ge hrhs_nn
    linarith
  · exact rpow_frobenius_hessian_le_of_grad_ne_zero hn hU hε ht_minus ht_plus hp hβ hv hx hq

end PointwiseEstimate

end

end Papers.arxiv_2403_03784
