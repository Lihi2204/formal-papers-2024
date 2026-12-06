module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongcun Song, Zimeng Wang, Xiaoming Yuan,
   Hangrui Yue, "A Single-Loop Stochastic Proximal Quasi-Newton Method for Large-Scale Nonsmooth
   Convex Optimization", arXiv:2409.16971, https://arxiv.org/abs/2409.16971 (Journal of Machine
   Learning Research, 2026). Original paper copyright (c) 2026 the author(s), licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2409_16971.LSVRGVariance

import PaperLib.Analysis.Matrix.Loewner.Kantorovich
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Linear Convergence and Complexity Analysis (arXiv:2409.16971)

Section 4.1 (Theorem 4.4) and Section 4.2
(Theorem 4.5 and Corollary 4.6)
from Song, Wang, Yuan, and Yue, *A Single-Loop Stochastic Proximal Quasi-Newton Method for
Large-Scale Nonsmooth Convex Optimization* (`arXiv:2409.16971v3`, bundled source `arxiv.tex`).

## Main declarations

* `Papers.arxiv_2409_16971.spbfgs_rho_mem_Ioo`, `spbfgs_linear_convergence`,
  `spbfgsIter_linear_convergence`, `spbfgs_linear_convergence_components`,
  `not_thm_main_without_initial_identity_bound`.
* `Papers.arxiv_2409_16971.plsvrg_linear_convergence`, `plsvrgIter_linear_convergence`,
  `plsvrg_iteration_complexity`, `plsvrgIter_iteration_complexity`,
  `plsvrg_oracle_complexity`, `plsvrg_expected_oracle_calls`.

## Source correspondence (`arxiv.tex`)

* Section 4.1:
  - Theorem 4.4 (repaired) and direct consequences: `spbfgs_rho_mem_Ioo`,
    `spbfgs_linear_convergence`, `spbfgsIter_linear_convergence`,
    `spbfgs_linear_convergence_components`.
  - Statement discrepancy counterexample for Theorem 4.4:
    `not_thm_main_without_initial_identity_bound`.
* Section 4.2:
  - Theorem 4.5: `plsvrg_linear_convergence`,
    `plsvrgIter_linear_convergence`.
  - Corollary 4.6 (Eq. (4.23), Eq. (4.24)):
    `plsvrg_iteration_complexity`, `plsvrgIter_iteration_complexity`,
    `plsvrg_oracle_complexity`, `plsvrg_expected_oracle_calls`.

## Formalization notes

In `arxiv.tex` (`arXiv:2409.16971v3`), the statement of Theorem 4.4 requires the uniform
Loewner bounds `m₁ I ⪯ B^t ⪯ m₂ I` only for `t ≥ 1` while the algorithm initializes `B_k = I` for
`k < r`, and its proof invokes `m₁ I ⪯ B_k ⪯ m₂ I` for all `k ≥ 0` (including `B_0 = I`). When
`1 ∉ [m₁, m₂]`, the step-size bound `η ≤ m₁ / L` does not control the initial identity step
`k < r`. `not_thm_main_without_initial_identity_bound` constructs an explicit strongly convex
quadratic on `ℝ¹` with `μ = L = 200`, `m₁ = m₂ = 200`, `r = 1`, `A = 20`, `η = 1 / 10`, and
`p = 1 / 2` satisfying every stated hypothesis for which the bound fails at `k = 1`
(`369 / 10 < 79440`). `spbfgs_linear_convergence` establishes the repaired theorem under
uniform Loewner bounds covering all `k ≥ 0` (automatic from
`exists_loewner_bounds_lbfgsCompact_with_one` via `m₁ ≤ 1 ≤ m₂`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Finset InnerProductSpace Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2409_16971

/-! ### 1. Linear Convergence of Algorithm 1 and Initial-Metric Counterexample -/

section MainTheorem

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma integrable_norm_sub_star_sq_of_compositeObj {μP : Measure Ω} [IsProbabilityMeasure μP]
    [NeZero n] {f_comp : Fin n → EuclideanSpace ℝ ι → ℝ} {μ L : ℝ}
    (hH : HasBoundedSubsampleHessian f_comp μ L) {h : EuclideanSpace ℝ ι → EReal}
    (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    {xStar : EuclideanSpace ℝ ι}
    (hmin : IsMinOn (compositeObj (avgObj f_comp) h) Set.univ xStar)
    {x : Ω → EuclideanSpace ℝ ι} (hx_meas : StronglyMeasurable x)
    (hx_top : ∀ ω, h (x ω) ≠ ⊤)
    (hx_int : Integrable (fun ω ↦ (compositeObj (avgObj f_comp) h (x ω)).toReal) μP) :
    Integrable (fun ω ↦ ‖x ω - xStar‖ ^ 2) μP := by
  have hsub := neg_avgGrad_mem_subdifferential_of_isMinOn
    (g_comp := fun i ↦ gradient (f_comp i))
    (fun i ↦ (hH.strongConvexOn_comp i).convexOn
      (fun _ ↦ mul_nonneg (div_nonneg hH.mu_pos.le (by norm_num)) (sq_nonneg _)))
    (fun i ↦ hH.hasLipschitzGrad_comp i) hh_prop hh_conv hmin
  have hgrad_eq : avgGrad (fun i ↦ gradient (f_comp i)) xStar = gradient (avgObj f_comp) xStar :=
    (gradient_avgObj_eq (fun i z ↦ (hH.contDiff i).differentiable (by norm_num) z) xStar).symm
  have hF_int : Integrable (fun ω ↦ (compositeObj (avgObj f_comp) h (x ω)).toReal -
      (compositeObj (avgObj f_comp) h xStar).toReal) μP :=
    hx_int.sub (integrable_const (compositeObj (avgObj f_comp) h xStar).toReal)
  refine (hF_int.const_mul (2 / μ)).mono'
    ((continuous_norm.pow 2).comp_aestronglyMeasurable
      (hx_meas.sub stronglyMeasurable_const).aestronglyMeasurable) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hsc := hH.strongConvexOn_avg.add_inner_add_half_le_of_hasFDerivAt
    (hH.hasLipschitzGrad_avg.hasFDerivAt xStar) (x ω)
  have hh_ineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
    (innerₗ (EuclideanSpace ℝ ι)) hsub (hx_top ω)
  rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm, hgrad_eq] at hh_ineq
  have htoR_x := compositeObj_toReal (f := avgObj f_comp) (hh_prop.ne_bot (x ω)) (hx_top ω)
  have htoR_s := compositeObj_toReal (f := avgObj f_comp) (hh_prop.ne_bot xStar)
    (apply_isMinOn_ne_top hh_prop hmin)
  have hmul := mul_le_mul_of_nonneg_left (by linarith : (μ / 2) * ‖x ω - xStar‖ ^ 2 ≤
    (compositeObj (avgObj f_comp) h (x ω)).toReal -
      (compositeObj (avgObj f_comp) h xStar).toReal)
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hH.mu_pos.le)
  rwa [← mul_assoc, show (2 / μ) * (μ / 2) = 1 by field_simp [hH.mu_pos.ne'], one_mul] at hmul

private lemma weightedNorm_sq_loewner_bounds {m₁ m₂ : ℝ} {B : Matrix ι ι ℝ} (hm₁ : 0 < m₁)
    (hlo : m₁ • (1 : Matrix ι ι ℝ) ≤ B) (hhi : B ≤ m₂ • (1 : Matrix ι ι ℝ))
    (u : EuclideanSpace ℝ ι) :
    m₁ * ‖u‖ ^ 2 ≤ Matrix.weightedNorm B u ^ 2 ∧ Matrix.weightedNorm B u ^ 2 ≤ m₂ * ‖u‖ ^ 2 := by
  have hpd := Matrix.posDef_of_smul_one_le hm₁ hlo
  have hdot : ⟪u, B.toEuclideanLin u⟫_ℝ = u.ofLp ⬝ᵥ (B *ᵥ u.ofLp) := by
    simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, RCLike.inner_apply,
      conj_trivial, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hq1 := (Matrix.posSemidef_iff_dotProduct_mulVec.1 (Matrix.le_iff.1 hlo)).2 u.ofLp
  have hq2 := (Matrix.posSemidef_iff_dotProduct_mulVec.1 (Matrix.le_iff.1 hhi)).2 u.ofLp
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at hq1 hq2
  rw [Matrix.weightedNorm_sq_of_posSemidef hpd.posSemidef, hdot, ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  exact ⟨hq1, hq2⟩

omit [Fintype ι] [DecidableEq ι] in
/-- Positivity and strict contraction of the single-step rate
`ρ = max (1 - η μ / m₂) (8 L √m₂ / (A m₁ √m₁) + 1 - p)` under the stochastic proximal
quasi-Newton parameter constraints. -/
theorem spbfgs_rho_mem_Ioo {μ L m₁ m₂ A η p : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hm₁ : 0 < m₁) (hm₁₂ : m₁ ≤ m₂) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hA : 8 * L * Real.sqrt m₂ / (p * m₁ * Real.sqrt m₁) < A) (hη : 0 < η) :
    let ρ : ℝ := max (1 - η * μ / m₂) (8 * L * Real.sqrt m₂ / (A * m₁ * Real.sqrt m₁) + 1 - p)
    0 < ρ ∧ ρ < 1 := by
  dsimp only
  have hm₂ : 0 < m₂ := hm₁.trans_le hm₁₂
  have hsqrt₁ : 0 < Real.sqrt m₁ := Real.sqrt_pos.2 hm₁
  have hsqrt₂ : 0 < Real.sqrt m₂ := Real.sqrt_pos.2 hm₂
  have hA_pos : 0 < A :=
    (by positivity : (0 : ℝ) < 8 * L * Real.sqrt m₂ / (p * m₁ * Real.sqrt m₁)).trans hA
  have h1_lt : 1 - η * μ / m₂ < 1 := by linarith [div_pos (mul_pos hη hμ) hm₂]
  have h2_pos : 0 < 8 * L * Real.sqrt m₂ / (A * m₁ * Real.sqrt m₁) + 1 - p := by
    linarith [div_pos (by positivity : (0 : ℝ) < 8 * L * Real.sqrt m₂)
      (by positivity : (0 : ℝ) < A * m₁ * Real.sqrt m₁)]
  have h2_lt : 8 * L * Real.sqrt m₂ / (A * m₁ * Real.sqrt m₁) + 1 - p < 1 := by
    have hdiv : 8 * L * Real.sqrt m₂ / (A * m₁ * Real.sqrt m₁) < p := by
      rw [div_lt_iff₀ (by positivity)]
      have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < p * m₁ * Real.sqrt m₁)).1 hA
      linarith
    linarith
  exact ⟨h2_pos.trans_le (le_max_right _ _), max_lt h1_lt h2_lt⟩

private lemma integrable_lsvrg_compositeObj_traj {μP : Measure Ω} [IsProbabilityMeasure μP]
    {ℱ : Filtration ℕ mΩ} [NeZero n]
    {f_comp : Fin n → EuclideanSpace ℝ ι → ℝ} {h : EuclideanSpace ℝ ι → EReal}
    {xStar : EuclideanSpace ℝ ι} {B : ℕ → Ω → Matrix ι ι ℝ}
    {x w : ℕ → Ω → EuclideanSpace ℝ ι}
    {idx : ℕ → Ω → Fin n} {refresh : ℕ → Ω → Bool}
    {μ L m₁ m₂ η : ℝ}
    (hH : HasBoundedSubsampleHessian f_comp μ L)
    (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (hmin : IsMinOn (compositeObj (avgObj f_comp) h) Set.univ xStar)
    (hm₁ : 0 < m₁) (hm₁₂ : m₁ ≤ m₂) (hη : 0 < η) (hηL : η ≤ m₁ / L)
    (hB_bounds : ∀ k ω, m₁ • (1 : Matrix ι ι ℝ) ≤ B k ω ∧ B k ω ≤ m₂ • (1 : Matrix ι ι ℝ))
    (hx_meas : ∀ k, StronglyMeasurable[ℱ k] (x k))
    (hw_meas : ∀ k, StronglyMeasurable[ℱ k] (w k))
    (hx₀_top : ∀ ω, h (x 0 ω) ≠ ⊤) (hw₀_top : ∀ ω, h (w 0 ω) ≠ ⊤)
    (hx₀_int : Integrable (fun ω ↦ (compositeObj (avgObj f_comp) h (x 0 ω)).toReal) μP)
    (hw₀_int : Integrable (fun ω ↦ (compositeObj (avgObj f_comp) h (w 0 ω)).toReal) μP)
    (hidx_meas : ∀ k, Measurable (idx k))
    (hx_step : ∀ k ω, x (k + 1) ω = scaledProx (B k ω) η h
      (x k ω - η • (B k ω)⁻¹.toEuclideanLin
        (lsvrgGrad (fun i ↦ gradient (f_comp i)) (idx k ω) (x k ω) (w k ω))))
    (hw_step : ∀ k ω, w (k + 1) ω = if refresh k ω then x k ω else w k ω) :
    ∀ k, Integrable (fun ω ↦ (compositeObj (avgObj f_comp) h (x k ω)).toReal) μP := by
  let g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun i ↦ gradient (f_comp i)
  have hgrad_avg : gradient (avgObj f_comp) = avgGrad g_comp :=
    funext fun z ↦ gradient_avgObj_eq (fun j y ↦ (hH.contDiff j).differentiable (by norm_num) y) z
  have hf_sm : TauCeti.HasLipschitzGrad L (avgObj f_comp) (avgGrad g_comp) :=
    hgrad_avg ▸ hH.hasLipschitzGrad_avg
  have hμ_nn : 0 ≤ μ := hH.mu_pos.le
  have hf_conv : ConvexOn ℝ Set.univ (avgObj f_comp) :=
    hH.strongConvexOn_avg.convexOn fun z ↦ mul_nonneg (div_nonneg hμ_nn (by norm_num)) (sq_nonneg z)
  have hg_cont : ∀ j, Continuous (g_comp j) := fun j ↦
    (LipschitzWith.of_dist_le_mul (K := ⟨L, hH.L_pos.le⟩) fun u v ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact (hH.hasLipschitzGrad_comp j).lipschitz u v).continuous
  have havg_cont : Continuous (avgGrad g_comp) :=
    (continuous_finsetSum Finset.univ fun j _ ↦ hg_cont j).const_smul (n : ℝ)⁻¹
  have hx_top : ∀ k ω, h (x k ω) ≠ ⊤ := fun k ↦ by
    cases k with
    | zero => exact hx₀_top
    | succ k =>
      intro ω
      rw [hx_step k ω]
      exact apply_scaledProx_ne_top (Matrix.posDef_of_smul_one_le hm₁ (hB_bounds k ω).1) hη
        hh_prop hh_conv hh_lsc _
  have hw_top : ∀ k ω, h (w k ω) ≠ ⊤ := fun k ↦ by
    induction k with
    | zero => exact hw₀_top
    | succ k ih =>
      intro ω
      rw [hw_step k ω]
      split_ifs
      exacts [hx_top k ω, ih ω]
  have hxStar : h xStar ≠ ⊤ := apply_isMinOn_ne_top hh_prop hmin
  let _ : MeasurableSpace (EuclideanSpace ℝ ι) := borel _
  have _ : BorelSpace (EuclideanSpace ℝ ι) := ⟨rfl⟩
  have hF_meas : ∀ {z : Ω → EuclideanSpace ℝ ι}, StronglyMeasurable z → (∀ ω, h (z ω) ≠ ⊤) →
      AEStronglyMeasurable (fun ω ↦ (compositeObj (avgObj f_comp) h (z ω)).toReal) μP :=
    fun {z} hz hzt ↦ by
      rw [show (fun ω ↦ (compositeObj (avgObj f_comp) h (z ω)).toReal) =
          fun ω ↦ avgObj f_comp (z ω) + (h (z ω)).toReal from
        funext fun ω ↦ compositeObj_toReal (hh_prop.ne_bot _) (hzt ω)]
      exact ((hH.contDiff_avg.continuous.measurable.comp hz.measurable).add
        ((hh_lsc.measurable.comp hz.measurable).ereal_toReal)).aestronglyMeasurable
  have hboth : ∀ k, Integrable (fun ω ↦ (compositeObj (avgObj f_comp) h (x k ω)).toReal) μP ∧
      Integrable (fun ω ↦ (compositeObj (avgObj f_comp) h (w k ω)).toReal) μP := by
    intro k
    induction k with
    | zero => exact ⟨hx₀_int, hw₀_int⟩
    | succ k ih =>
      obtain ⟨ih_x, ih_w⟩ := ih
      have hw_next : Integrable (fun ω ↦ (compositeObj (avgObj f_comp) h (w (k + 1) ω)).toReal)
          μP := by
        refine (ih_x.norm.add ih_w.norm).mono'
          (hF_meas ((hw_meas (k + 1)).mono (ℱ.le (k + 1))) (hw_top (k + 1)))
          (Eventually.of_forall fun ω ↦ ?_)
        rw [hw_step k ω]
        dsimp only [Pi.add_apply]
        split_ifs <;> linarith [norm_nonneg (compositeObj (avgObj f_comp) h (x k ω)).toReal,
          norm_nonneg (compositeObj (avgObj f_comp) h (w k ω)).toReal]
      have hx_sq : Integrable (fun ω ↦ ‖x k ω - xStar‖ ^ 2) μP :=
        integrable_norm_sub_star_sq_of_compositeObj hH hh_prop hh_conv hmin
          ((hx_meas k).mono (ℱ.le k)) (hx_top k) ih_x
      have hw_sq : Integrable (fun ω ↦ ‖w k ω - xStar‖ ^ 2) μP :=
        integrable_norm_sub_star_sq_of_compositeObj hH hh_prop hh_conv hmin
          ((hw_meas k).mono (ℱ.le k)) (hw_top k) ih_w
      have hxm : StronglyMeasurable (x k) := (hx_meas k).mono (ℱ.le k)
      have hwm : StronglyMeasurable (w k) := (hw_meas k).mono (ℱ.le k)
      have herr_sq : Integrable (fun ω ↦
          ‖lsvrgGrad g_comp (idx k ω) (x k ω) (w k ω) - avgGrad g_comp (x k ω)‖ ^ 2) μP := by
        have hv_meas : StronglyMeasurable
            (fun ω ↦ lsvrgGrad g_comp (idx k ω) (x k ω) (w k ω)) := by
          rw [show (fun ω ↦ lsvrgGrad g_comp (idx k ω) (x k ω) (w k ω)) =
            fun ω ↦ ∑ j : Fin n, (idx k ⁻¹' ({j} : Set (Fin n))).indicator
              (((fun u ↦ g_comp j (x k u)) - fun u ↦ g_comp j (w k u)) +
                fun u ↦ avgGrad g_comp (w k u)) ω by
            ext ω
            rw [Finset.sum_eq_single (idx k ω)]
            · simp [lsvrgGrad_def]
            · intro j _ hne; simp [hne.symm]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem]
          exact Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
            ((((hg_cont j).comp_stronglyMeasurable hxm).sub
              ((hg_cont j).comp_stronglyMeasurable hwm)).add
              (havg_cont.comp_stronglyMeasurable hwm)).indicator
              (hidx_meas k (measurableSet_singleton j))
        refine ((hx_sq.add hw_sq).const_mul (8 * L ^ 2)).mono'
          (((continuous_pow 2).comp continuous_norm).comp_stronglyMeasurable
            (hv_meas.sub (havg_cont.comp_stronglyMeasurable hxm))).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        dsimp only [Pi.add_apply]
        have hdiff : lsvrgGrad g_comp (idx k ω) (x k ω) (w k ω) - avgGrad g_comp (x k ω) =
            (g_comp (idx k ω) (x k ω) - g_comp (idx k ω) (w k ω)) -
              (avgGrad g_comp (x k ω) - avgGrad g_comp (w k ω)) := by
          simp only [lsvrgGrad_def]
          abel
        have h1 := (hH.hasLipschitzGrad_comp (idx k ω)).lipschitz (x k ω) (w k ω)
        have h2 := hf_sm.lipschitz (x k ω) (w k ω)
        have htri1 : ‖lsvrgGrad g_comp (idx k ω) (x k ω) (w k ω) - avgGrad g_comp (x k ω)‖ ≤
            2 * L * ‖x k ω - w k ω‖ := by
          rw [hdiff]
          linarith [norm_sub_le (g_comp (idx k ω) (x k ω) - g_comp (idx k ω) (w k ω))
            (avgGrad g_comp (x k ω) - avgGrad g_comp (w k ω))]
        have htri2 : ‖x k ω - w k ω‖ ≤ ‖x k ω - xStar‖ + ‖w k ω - xStar‖ := by
          simpa only [sub_sub_sub_cancel_right] using
            norm_sub_le (x k ω - xStar) (w k ω - xStar)
        have hle : ‖lsvrgGrad g_comp (idx k ω) (x k ω) (w k ω) - avgGrad g_comp (x k ω)‖ ≤
            2 * L * (‖x k ω - xStar‖ + ‖w k ω - xStar‖) :=
          htri1.trans (mul_le_mul_of_nonneg_left htri2 (by have := hH.L_pos; positivity))
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
        nlinarith [sq_nonneg (‖x k ω - xStar‖ - ‖w k ω - xStar‖)]
      let C₁ : ℝ := (m₂ / m₁ ^ 2) * η
      let C₂ : ℝ := (m₂ / m₁) * (1 + η * L / m₁)
      have hx_next_sq : Integrable (fun ω ↦ ‖x (k + 1) ω - xStar‖ ^ 2) μP := by
        refine ((herr_sq.const_mul (2 * C₁ ^ 2)).add (hx_sq.const_mul (2 * C₂ ^ 2))).mono'
          (((continuous_pow 2).comp continuous_norm).comp_aestronglyMeasurable
            (((hx_meas (k + 1)).mono (ℱ.le (k + 1))).sub
              stronglyMeasurable_const).aestronglyMeasurable)
          (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        dsimp only [Pi.add_apply]
        set v := lsvrgGrad g_comp (idx k ω) (x k ω) (w k ω)
        set d₁ := η • (B k ω)⁻¹.toEuclideanLin (avgGrad g_comp (x k ω) - avgGrad g_comp xStar)
        set d₂ := η • (B k ω)⁻¹.toEuclideanLin (v - avgGrad g_comp (x k ω))
        have hprox := norm_scaledProx_sub_le_of_loewner hm₁ (hB_bounds k ω).1 (hB_bounds k ω).2
          hη hh_prop hh_conv hh_lsc (x k ω - η • (B k ω)⁻¹.toEuclideanLin v)
          (xStar - η • (B k ω)⁻¹.toEuclideanLin (avgGrad g_comp xStar))
        rw [← hx_step k ω, scaledProx_fixedPoint_of_isMinOn hf_conv hf_sm.hasFDerivAt hh_prop
            hh_conv hh_lsc hmin (Matrix.posDef_of_smul_one_le hm₁ (hB_bounds k ω).1) hη,
          show (x k ω - η • (B k ω)⁻¹.toEuclideanLin v) -
              (xStar - η • (B k ω)⁻¹.toEuclideanLin (avgGrad g_comp xStar)) =
            (x k ω - xStar) - d₁ - d₂ by
            simp only [d₁, d₂, map_sub, smul_sub]
            abel] at hprox
        have htri := (norm_sub_le ((x k ω - xStar) - d₁) d₂).trans
          (add_le_add (norm_sub_le (x k ω - xStar) d₁) le_rfl)
        have hd₁ : ‖d₁‖ ≤ (η * L / m₁) * ‖x k ω - xStar‖ := by
          rw [norm_smul, Real.norm_of_nonneg hη.le]
          exact (mul_le_mul_of_nonneg_left ((norm_inv_toEuclideanLin_le_of_loewner hm₁
            (hB_bounds k ω).1 _).trans (mul_le_mul_of_nonneg_left
              (hf_sm.lipschitz (x k ω) xStar) (inv_nonneg.2 hm₁.le))) hη.le).trans_eq (by ring)
        have hd₂ : ‖d₂‖ ≤ (η / m₁) * ‖v - avgGrad g_comp (x k ω)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hη.le]
          exact (mul_le_mul_of_nonneg_left (norm_inv_toEuclideanLin_le_of_loewner hm₁
            (hB_bounds k ω).1 _) hη.le).trans_eq (by ring)
        have hbd : ‖x (k + 1) ω - xStar‖ ≤
            C₁ * ‖v - avgGrad g_comp (x k ω)‖ + C₂ * ‖x k ω - xStar‖ :=
          (hprox.trans (mul_le_mul_of_nonneg_left (by linarith :
            ‖(x k ω - xStar) - d₁ - d₂‖ ≤
              (η / m₁) * ‖v - avgGrad g_comp (x k ω)‖ + (1 + η * L / m₁) * ‖x k ω - xStar‖)
            (div_nonneg (hm₁.le.trans hm₁₂) hm₁.le))).trans_eq
            (by dsimp only [C₁, C₂]; field_simp)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hbd 2
        nlinarith [sq_nonneg (C₁ * ‖v - avgGrad g_comp (x k ω)‖ - C₂ * ‖x k ω - xStar‖)]
      have hx_next : Integrable (fun ω ↦ (compositeObj (avgObj f_comp) h (x (k + 1) ω)).toReal)
          μP := by
        have hsub : Integrable (fun ω ↦ (compositeObj (avgObj f_comp) h (x (k + 1) ω)).toReal -
            (compositeObj (avgObj f_comp) h xStar).toReal) μP := by
          refine ((hx_sq.const_mul (m₂ / (2 * η))).add
            ((herr_sq.add hx_next_sq).const_mul (1 / 2))).mono'
            ((hF_meas ((hx_meas (k + 1)).mono (ℱ.le (k + 1))) (hx_top (k + 1))).sub
              aestronglyMeasurable_const)
            (Eventually.of_forall fun ω ↦ ?_)
          rw [Real.norm_of_nonneg (compositeObj_toReal_sub_nonneg hh_prop hmin (hx_top (k + 1) ω))]
          dsimp only [Pi.add_apply]
          set v := lsvrgGrad g_comp (idx k ω) (x k ω) (w k ω)
          set Δ := v - avgGrad g_comp (x k ω)
          have h1 := weightedNorm_sub_star_sq_le hμ_nn hH.L_pos hH.strongConvexOn_avg hf_sm
            hh_prop hh_conv hh_lsc hm₁ (hB_bounds k ω).1 (hB_bounds k ω).2 hη hηL (x k ω) v xStar
            hxStar
          rw [← hx_step k ω] at h1
          have hwn_le := (weightedNorm_sq_loewner_bounds hm₁ (hB_bounds k ω).1 (hB_bounds k ω).2
            (x k ω - xStar)).2
          have hm₂_pos : 0 < m₂ := hm₁.trans_le hm₁₂
          have hwn_t : (1 - μ * η / m₂) * Matrix.weightedNorm (B k ω) (x k ω - xStar) ^ 2 ≤
              m₂ * ‖x k ω - xStar‖ ^ 2 := by
            nlinarith [mul_nonneg (by positivity : 0 ≤ μ * η / m₂)
              (sq_nonneg (Matrix.weightedNorm (B k ω) (x k ω - xStar)))]
          have hin : -2 * η * ⟪Δ, x (k + 1) ω - xStar⟫_ℝ ≤
              η * (‖Δ‖ ^ 2 + ‖x (k + 1) ω - xStar‖ ^ 2) := by
            have habs := (neg_le_abs _).trans (abs_real_inner_le_norm Δ (x (k + 1) ω - xStar))
            nlinarith [sq_nonneg (‖Δ‖ - ‖x (k + 1) ω - xStar‖)]
          refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 * η)
          rw [show 2 * η * (m₂ / (2 * η) * ‖x k ω - xStar‖ ^ 2 +
              1 / 2 * (‖Δ‖ ^ 2 + ‖x (k + 1) ω - xStar‖ ^ 2)) =
              m₂ * ‖x k ω - xStar‖ ^ 2 + η * (‖Δ‖ ^ 2 + ‖x (k + 1) ω - xStar‖ ^ 2) by
                field_simp [hη.ne']]
          dsimp only at h1
          linarith [sq_nonneg (Matrix.weightedNorm (B k ω) (x (k + 1) ω - xStar))]
        exact (hsub.add (integrable_const (compositeObj (avgObj f_comp) h xStar).toReal)).congr
          (Eventually.of_forall fun ω ↦ by simp)
      exact ⟨hx_next, hw_next⟩
  exact fun k ↦ (hboth k).1

/-- Repaired linear convergence of the single-loop stochastic proximal L-BFGS method: under
`HasBoundedSubsampleHessian`, uniform Loewner bounds `m₁ • 1 ≤ B k ω ≤ m₂ • 1` for all `k ≥ 0`
(covering `B_0 = 1`), periodic Hessian updates every `r` steps, and the stated parameter bounds,
the expected Lyapunov sequence `∫ spbfgsLyapunov ...` decays at rate `(m₂ / m₁)^(1 / r) * ρ < 1`. -/
theorem spbfgs_linear_convergence {μP : Measure Ω} [IsProbabilityMeasure μP]
    {ℱ : Filtration ℕ mΩ} [NeZero n]
    {f_comp : Fin n → EuclideanSpace ℝ ι → ℝ} {h : EuclideanSpace ℝ ι → EReal}
    {xStar : EuclideanSpace ℝ ι} {B : ℕ → Ω → Matrix ι ι ℝ}
    {x w : ℕ → Ω → EuclideanSpace ℝ ι}
    {idx : ℕ → Ω → Fin n} {refresh : ℕ → Ω → Bool}
    {r : ℕ} {μ L m₁ m₂ A η p : ℝ}
    (hr : 0 < r) (hH : HasBoundedSubsampleHessian f_comp μ L)
    (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (hmin : IsMinOn (compositeObj (avgObj f_comp) h) Set.univ xStar)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hm₁ : 0 < m₁) (hm₁₂ : m₁ ≤ m₂)
    (hA : 8 * L * Real.sqrt m₂ / (p * m₁ * Real.sqrt m₁) < A) (hη : 0 < η)
    (hη_le : η ≤ min (m₁ / L)
      (2 * m₁ * m₂ * Real.sqrt m₁ /
        (8 * L * m₂ * Real.sqrt m₂ + 2 * μ * m₁ * Real.sqrt m₁ +
          A * p * m₁ * m₂ * Real.sqrt m₁)))
    (hcontr : (m₂ / m₁) ^ (1 / (r : ℝ)) *
      max (1 - η * μ / m₂) (8 * L * Real.sqrt m₂ / (A * m₁ * Real.sqrt m₁) + 1 - p) < 1)
    (hB_meas : ∀ k, StronglyMeasurable[ℱ k] (B k))
    (hB_bounds : ∀ k ω, m₁ • (1 : Matrix ι ι ℝ) ≤ B k ω ∧ B k ω ≤ m₂ • (1 : Matrix ι ι ℝ))
    (hB_const : ∀ k ω, ¬(r ∣ k + 1) → B (k + 1) ω = B k ω)
    (hx_meas : ∀ k, StronglyMeasurable[ℱ k] (x k))
    (hw_meas : ∀ k, StronglyMeasurable[ℱ k] (w k))
    (hx₀_top : ∀ ω, h (x 0 ω) ≠ ⊤) (hw₀_top : ∀ ω, h (w 0 ω) ≠ ⊤)
    (hx₀_int : Integrable (fun ω ↦ (compositeObj (avgObj f_comp) h (x 0 ω)).toReal) μP)
    (hw₀_int : Integrable (fun ω ↦ (compositeObj (avgObj f_comp) h (w 0 ω)).toReal) μP)
    (hidx_meas : ∀ k, Measurable (idx k))
    (hidx_ind : ∀ k, Indep (MeasurableSpace.comap (idx k) inferInstance) (ℱ k) μP)
    (hidx_unif : ∀ k (j : Fin n), μP (idx k ⁻¹' {j}) = (n : ENNReal)⁻¹)
    (href_meas : ∀ k, Measurable (refresh k))
    (href_ind : ∀ k, Indep (MeasurableSpace.comap (refresh k) inferInstance) (ℱ k) μP)
    (href_prob : ∀ k, μP (refresh k ⁻¹' {true}) = ENNReal.ofReal p)
    (hx_step : ∀ k ω, x (k + 1) ω = scaledProx (B k ω) η h
      (x k ω - η • (B k ω)⁻¹.toEuclideanLin
        (lsvrgGrad (fun i ↦ gradient (f_comp i)) (idx k ω) (x k ω) (w k ω))))
    (hw_step : ∀ k ω, w (k + 1) ω = if refresh k ω then x k ω else w k ω) :
    let ρ : ℝ := max (1 - η * μ / m₂) (8 * L * Real.sqrt m₂ / (A * m₁ * Real.sqrt m₁) + 1 - p)
    0 < ρ ∧ ρ < 1 ∧
      ∀ k : ℕ,
        ∫ ω, spbfgsLyapunov f_comp h xStar A η (B k ω) (x k ω) (w k ω) ∂μP ≤
          ((m₂ / m₁) * ρ ^ r) ^ (k / r) *
            ∫ ω, spbfgsLyapunov f_comp h xStar A η (B 0 ω) (x 0 ω) (w 0 ω) ∂μP ∧
        ∫ ω, spbfgsLyapunov f_comp h xStar A η (B k ω) (x k ω) (w k ω) ∂μP ≤
          ((m₂ / m₁) ^ (1 / (r : ℝ)) * ρ) ^ k * ((m₂ / m₁) * ρ ^ r)⁻¹ *
            ∫ ω, spbfgsLyapunov f_comp h xStar A η (B 0 ω) (x 0 ω) (w 0 ω) ∂μP := by
  dsimp only
  set ρ : ℝ := max (1 - η * μ / m₂) (8 * L * Real.sqrt m₂ / (A * m₁ * Real.sqrt m₁) + 1 - p)
  have hm₂ : 0 < m₂ := hm₁.trans_le hm₁₂
  have hL : 0 < L := hH.L_pos; have hμ : 0 < μ := hH.mu_pos
  have hsqrt₁ : 0 < Real.sqrt m₁ := Real.sqrt_pos.2 hm₁
  have hsqrt₂ : 0 < Real.sqrt m₂ := Real.sqrt_pos.2 hm₂
  have hA_pos : 0 < A :=
    (by positivity : (0 : ℝ) < 8 * L * Real.sqrt m₂ / (p * m₁ * Real.sqrt m₁)).trans hA
  obtain ⟨hρ_pos, hρ_lt⟩ := spbfgs_rho_mem_Ioo hμ hL hm₁ hm₁₂ hp0 hp1 hA hη
  have hx_int := integrable_lsvrg_compositeObj_traj hH hh_prop hh_conv hh_lsc hmin hm₁ hm₁₂ hη
    (hη_le.trans (min_le_left _ _)) hB_bounds hx_meas hw_meas hx₀_top hw₀_top hx₀_int hw₀_int
    hidx_meas hx_step hw_step
  have hx_top : ∀ k ω, h (x k ω) ≠ ⊤ := fun k ↦ by
    cases k with
    | zero => exact hx₀_top
    | succ k =>
      intro ω; rw [hx_step k ω]
      exact apply_scaledProx_ne_top (Matrix.posDef_of_smul_one_le hm₁ (hB_bounds k ω).1) hη
        hh_prop hh_conv hh_lsc _
  have hgrad_avg_eq : avgGrad (fun i ↦ gradient (f_comp i)) = gradient (avgObj f_comp) :=
    funext fun z ↦
      (gradient_avgObj_eq (fun i u ↦ (hH.contDiff i).differentiable (by norm_num) u) z).symm
  have hsm_avg :
      TauCeti.HasLipschitzGrad L (avgObj f_comp) (avgGrad (fun i ↦ gradient (f_comp i))) :=
    hgrad_avg_eq.symm ▸ hH.hasLipschitzGrad_avg
  have hvr := lsvrg_hasVarianceReducedGrad hL hp0 hp1
    (fun i ↦ (hH.strongConvexOn_comp i).convexOn
      (fun _ ↦ mul_nonneg (div_nonneg hμ.le (by norm_num)) (sq_nonneg _)))
    (fun i ↦ hH.hasLipschitzGrad_comp i) hh_prop hh_conv hh_lsc hmin hx_meas hw_meas
    hx_top hw₀_top hx_int hw₀_int hidx_meas hidx_ind hidx_unif href_meas href_ind href_prob hw_step
  have hρ₂ : 2 * (4 * L) * Real.sqrt m₂ / (A * m₁ * Real.sqrt m₁) + 1 - p ≤ ρ := by
    rw [show 2 * (4 * L) * Real.sqrt m₂ = 8 * L * Real.sqrt m₂ by ring]; exact le_max_right _ _
  have hρ₃ : (2 * (4 * L) * Real.sqrt m₂ / (m₁ * Real.sqrt m₁) + A * p) * η ≤ 2 * ρ := by
    have hD_pos : 0 < 8 * L * m₂ * Real.sqrt m₂ + 2 * μ * m₁ * Real.sqrt m₁ +
        A * p * m₁ * m₂ * Real.sqrt m₁ := by positivity
    have hη2 := (le_div_iff₀ hD_pos).1 (hη_le.trans (min_le_right _ _))
    have hscaled : ((2 * (4 * L) * Real.sqrt m₂ / (m₁ * Real.sqrt m₁) + A * p) * η) *
          (m₁ * m₂ * Real.sqrt m₁) ≤
        (2 * (1 - η * μ / m₂)) * (m₁ * m₂ * Real.sqrt m₁) := by
      rw [show ((2 * (4 * L) * Real.sqrt m₂ / (m₁ * Real.sqrt m₁) + A * p) * η) *
            (m₁ * m₂ * Real.sqrt m₁) =
          η * (8 * L * m₂ * Real.sqrt m₂ + A * p * m₁ * m₂ * Real.sqrt m₁) by
            field_simp [hm₁.ne', hsqrt₁.ne']; ring,
        show (2 * (1 - η * μ / m₂)) * (m₁ * m₂ * Real.sqrt m₁) =
          2 * m₁ * m₂ * Real.sqrt m₁ - 2 * μ * m₁ * Real.sqrt m₁ * η by
            field_simp [hm₂.ne']]
      linarith
    have hmul := le_of_mul_le_mul_right hscaled (by positivity : (0 : ℝ) < m₁ * m₂ * Real.sqrt m₁)
    exact hmul.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
  have hx₀_sq := integrable_norm_sub_star_sq_of_compositeObj hH hh_prop hh_conv hmin
    ((hx_meas 0).mono (ℱ.le 0)) hx₀_top hx₀_int
  have hmain := vr_linear_convergence hr hμ.le hL hH.strongConvexOn_avg hsm_avg
    hh_prop hh_conv hh_lsc hmin hm₁ hm₁₂ hη (hη_le.trans (min_le_left _ _)) hA_pos hρ_pos hρ_lt
    (le_max_left _ _) hρ₂ hρ₃ hcontr hB_meas hB_bounds hB_const hvr hx_step hx₀_top hx₀_sq
  exact ⟨hρ_pos, hρ_lt, fun k ↦ (hmain k).2⟩

omit [Fintype ι] [DecidableEq ι] in
private lemma stronglyMeasurable_of_fin_noise {α E : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [TopologicalSpace E] {ℱ : Filtration ℕ mΩ}
    {ξ : ℕ → Ω → α} (hξ : ∀ j, Measurable[ℱ (j + 1)] (ξ j)) {k : ℕ} {f : Ω → E}
    (hf : ∃ g : (Fin k → α) → E, ∀ ω, f ω = g (fun j : Fin k ↦ ξ j.1 ω)) :
    StronglyMeasurable[ℱ k] f := by
  classical
  obtain ⟨g, hg⟩ := hf
  have hpref : Measurable[ℱ k] (fun (ω : Ω) (j : Fin k) ↦ ξ j.1 ω) := by
    rw [@measurable_pi_iff Ω (Fin k) (fun _ ↦ α) (ℱ k) _ _]
    exact fun j ↦ (hξ j.1).mono (ℱ.mono j.2) le_rfl
  refine ⟨fun _ ↦ @SimpleFunc.mk Ω (ℱ k) E f
      (fun y ↦ by
        rw [show f ⁻¹' {y} = (fun (ω : Ω) (j : Fin k) ↦ ξ j.1 ω) ⁻¹' (g ⁻¹' {y}) by
          ext ω; simp [hg ω]]
        exact hpref .of_discrete)
      ((Set.finite_range g).subset (by rintro _ ⟨ω, rfl⟩; exact ⟨_, (hg ω).symm⟩)),
    fun _ ↦ tendsto_const_nhds⟩

private lemma spbfgsIter_noise_factors (f_comp : Fin n → EuclideanSpace ℝ ι → ℝ)
    (g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (h : EuclideanSpace ℝ ι → EReal) (η : ℝ) (r l : ℕ) (x₀ : EuclideanSpace ℝ ι)
    (idx : ℕ → Ω → Fin n) (refresh : ℕ → Ω → Bool) (S : ℕ → Ω → Finset (Fin n)) :
    ∀ k : ℕ, ∃ g : (Fin k → Fin n × Bool × Finset (Fin n)) → SpbfgsState ι,
      ∀ ω : Ω,
        spbfgsIter f_comp g_comp h η r l x₀ idx refresh S k ω =
          g (fun j : Fin k ↦ (idx j.1 ω, refresh j.1 ω, S ((j.1 + 1) / r) ω))
  | 0 => ⟨fun _ ↦ { x := x₀, w := x₀, B := 1, xBarPrev := 0, blockSum := 0, pairs := [] },
      fun _ ↦ rfl⟩
  | k + 1 => by
      obtain ⟨g, hg⟩ := spbfgsIter_noise_factors f_comp g_comp h η r l x₀ idx refresh S k
      refine ⟨fun c ↦ spbfgsStep f_comp g_comp h η r l k (c (Fin.last k)).1 (c (Fin.last k)).2.1
          (c (Fin.last k)).2.2 (g fun j : Fin k ↦ c j.castSucc), fun ω ↦ ?_⟩
      rw [spbfgsIter_succ, hg ω]
      rfl

/-- Direct linear convergence of Algorithm 1 (`spbfgsIter`, Theorem 4.4) from
any deterministic initial point `x₀` (`h x₀ ≠ ⊤`) under `HasBoundedSubsampleHessian` and adapted
randomness `(idx, refresh, S)`, without any auxiliary iterate-measurability or integrability
hypotheses. -/
theorem spbfgsIter_linear_convergence {μP : Measure Ω} [IsProbabilityMeasure μP]
    {ℱ : Filtration ℕ mΩ} [NeZero n]
    {f_comp : Fin n → EuclideanSpace ℝ ι → ℝ} {h : EuclideanSpace ℝ ι → EReal}
    {xStar x₀ : EuclideanSpace ℝ ι}
    {idx : ℕ → Ω → Fin n} {refresh : ℕ → Ω → Bool} {S : ℕ → Ω → Finset (Fin n)}
    {r l : ℕ} {μ L m₁ m₂ A η p : ℝ}
    (hr : 0 < r) (hH : HasBoundedSubsampleHessian f_comp μ L)
    (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (hmin : IsMinOn (compositeObj (avgObj f_comp) h) Set.univ xStar)
    (hx₀_top : h x₀ ≠ ⊤)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hm₁ : 0 < m₁) (hm₁₂ : m₁ ≤ m₂)
    (hA : 8 * L * Real.sqrt m₂ / (p * m₁ * Real.sqrt m₁) < A) (hη : 0 < η)
    (hη_le : η ≤ min (m₁ / L)
      (2 * m₁ * m₂ * Real.sqrt m₁ /
        (8 * L * m₂ * Real.sqrt m₂ + 2 * μ * m₁ * Real.sqrt m₁ +
          A * p * m₁ * m₂ * Real.sqrt m₁)))
    (hcontr : (m₂ / m₁) ^ (1 / (r : ℝ)) *
      max (1 - η * μ / m₂) (8 * L * Real.sqrt m₂ / (A * m₁ * Real.sqrt m₁) + 1 - p) < 1)
    (hB_bounds : ∀ k ω,
      m₁ • (1 : Matrix ι ι ℝ) ≤
        (spbfgsIter f_comp (fun i ↦ gradient (f_comp i)) h η r l x₀ idx refresh S k ω).B ∧
      (spbfgsIter f_comp (fun i ↦ gradient (f_comp i)) h η r l x₀ idx refresh S k ω).B ≤
        m₂ • (1 : Matrix ι ι ℝ))
    (hidx_adapt : ∀ k, Measurable[ℱ (k + 1)] (idx k))
    (hidx_ind : ∀ k, Indep (MeasurableSpace.comap (idx k) inferInstance) (ℱ k) μP)
    (hidx_unif : ∀ k (j : Fin n), μP (idx k ⁻¹' {j}) = (n : ENNReal)⁻¹)
    (href_adapt : ∀ k, Measurable[ℱ (k + 1)] (refresh k))
    (href_ind : ∀ k, Indep (MeasurableSpace.comap (refresh k) inferInstance) (ℱ k) μP)
    (href_prob : ∀ k, μP (refresh k ⁻¹' {true}) = ENNReal.ofReal p)
    (hS_adapt : ∀ k, Measurable[ℱ (k + 1)] (S ((k + 1) / r))) :
    let st := spbfgsIter f_comp (fun i ↦ gradient (f_comp i)) h η r l x₀ idx refresh S
    let ρ : ℝ := max (1 - η * μ / m₂) (8 * L * Real.sqrt m₂ / (A * m₁ * Real.sqrt m₁) + 1 - p)
    0 < ρ ∧ ρ < 1 ∧
      ∀ k : ℕ,
        ∫ ω, spbfgsLyapunov f_comp h xStar A η (st k ω).B (st k ω).x (st k ω).w ∂μP ≤
          ((m₂ / m₁) * ρ ^ r) ^ (k / r) *
            spbfgsLyapunov f_comp h xStar A η 1 x₀ x₀ ∧
        ∫ ω, spbfgsLyapunov f_comp h xStar A η (st k ω).B (st k ω).x (st k ω).w ∂μP ≤
          ((m₂ / m₁) ^ (1 / (r : ℝ)) * ρ) ^ k * ((m₂ / m₁) * ρ ^ r)⁻¹ *
            spbfgsLyapunov f_comp h xStar A η 1 x₀ x₀ := by
  dsimp only
  let st := spbfgsIter f_comp (fun i ↦ gradient (f_comp i)) h η r l x₀ idx refresh S
  let ξ : ℕ → Ω → Fin n × Bool × Finset (Fin n) :=
    fun j ω ↦ (idx j ω, refresh j ω, S ((j + 1) / r) ω)
  have hξ : ∀ j, Measurable[ℱ (j + 1)] (ξ j) :=
    fun j ↦ (hidx_adapt j).prodMk ((href_adapt j).prodMk (hS_adapt j))
  have hconv := spbfgs_linear_convergence (ℱ := ℱ) (μP := μP)
    (B := fun k ω ↦ (st k ω).B) (x := fun k ω ↦ (st k ω).x) (w := fun k ω ↦ (st k ω).w)
    hr hH hh_prop hh_conv hh_lsc hmin hp0 hp1 hm₁ hm₁₂ hA hη hη_le hcontr
    (fun k ↦ stronglyMeasurable_of_fin_noise hξ <| by
      obtain ⟨g, hg⟩ :=
        spbfgsIter_noise_factors f_comp (fun i ↦ gradient (f_comp i)) h η r l x₀ idx refresh S k
      exact ⟨fun c ↦ (g c).B, fun ω ↦ by dsimp only [st]; rw [hg ω]⟩)
    hB_bounds
    (fun k ω hnd ↦ spbfgsIter_B_const_of_not_dvd f_comp (fun i ↦ gradient (f_comp i)) h η r l x₀
      idx refresh S hnd ω)
    (fun k ↦ stronglyMeasurable_of_fin_noise hξ <| by
      obtain ⟨g, hg⟩ :=
        spbfgsIter_noise_factors f_comp (fun i ↦ gradient (f_comp i)) h η r l x₀ idx refresh S k
      exact ⟨fun c ↦ (g c).x, fun ω ↦ by dsimp only [st]; rw [hg ω]⟩)
    (fun k ↦ stronglyMeasurable_of_fin_noise hξ <| by
      obtain ⟨g, hg⟩ :=
        spbfgsIter_noise_factors f_comp (fun i ↦ gradient (f_comp i)) h η r l x₀ idx refresh S k
      exact ⟨fun c ↦ (g c).w, fun ω ↦ by dsimp only [st]; rw [hg ω]⟩)
    (fun _ ↦ hx₀_top) (fun _ ↦ hx₀_top)
    (by
      simpa only [st, spbfgsIter_zero] using
        integrable_const (μ := μP) (compositeObj (avgObj f_comp) h x₀).toReal)
    (by
      simpa only [st, spbfgsIter_zero] using
        integrable_const (μ := μP) (compositeObj (avgObj f_comp) h x₀).toReal)
    (fun k ↦ (hidx_adapt k).mono (ℱ.le (k + 1)) le_rfl) hidx_ind hidx_unif
    (fun k ↦ (href_adapt k).mono (ℱ.le (k + 1)) le_rfl) href_ind href_prob
    (fun k ω ↦ spbfgsIter_x_succ f_comp (fun i ↦ gradient (f_comp i)) h η r l x₀ idx refresh S k ω)
    (fun k ω ↦ spbfgsIter_w_succ f_comp (fun i ↦ gradient (f_comp i)) h η r l x₀ idx refresh S k ω)
  refine ⟨hconv.1, hconv.2.1, fun k ↦ ?_⟩
  simpa only [st, spbfgsIter_zero, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
    one_smul] using hconv.2.2 k

/-- Direct consequences of expected Lyapunov decay: extracts explicit upper bounds for
`∫ ‖x - xStar‖²`, `∫ (F(x) - F*)`, and `∫ (F(w) - F*)` from any upper bound `C` on
`∫ spbfgsLyapunov ...`. -/
theorem spbfgs_linear_convergence_components {μP : Measure Ω} [IsProbabilityMeasure μP]
    [NeZero n] {f_comp : Fin n → EuclideanSpace ℝ ι → ℝ} {h : EuclideanSpace ℝ ι → EReal}
    {xStar : EuclideanSpace ℝ ι} {B : Ω → Matrix ι ι ℝ} {x w : Ω → EuclideanSpace ℝ ι}
    {μ L m₁ m₂ A η C : ℝ} (hH : HasBoundedSubsampleHessian f_comp μ L)
    (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    (hmin : IsMinOn (compositeObj (avgObj f_comp) h) Set.univ xStar)
    (hm₁ : 0 < m₁) (hA : 0 < A) (hη : 0 < η)
    (hB_meas : StronglyMeasurable B) (hx_meas : StronglyMeasurable x)
    (hB_bounds : ∀ ω, m₁ • (1 : Matrix ι ι ℝ) ≤ B ω ∧ B ω ≤ m₂ • (1 : Matrix ι ι ℝ))
    (hx_top : ∀ ω, h (x ω) ≠ ⊤) (hw_top : ∀ ω, h (w ω) ≠ ⊤)
    (hx_int : Integrable (fun ω ↦ (compositeObj (avgObj f_comp) h (x ω)).toReal) μP)
    (hw_int : Integrable (fun ω ↦ (compositeObj (avgObj f_comp) h (w ω)).toReal) μP)
    (hφ : ∫ ω, spbfgsLyapunov f_comp h xStar A η (B ω) (x ω) (w ω) ∂μP ≤ C) :
    ∫ ω, ‖x ω - xStar‖ ^ 2 ∂μP ≤ m₁⁻¹ * C ∧
      ∫ ω, ((compositeObj (avgObj f_comp) h (x ω)).toReal -
        (compositeObj (avgObj f_comp) h xStar).toReal) ∂μP ≤ (2 * η)⁻¹ * C ∧
      ∫ ω, ((compositeObj (avgObj f_comp) h (w ω)).toReal -
        (compositeObj (avgObj f_comp) h xStar).toReal) ∂μP ≤ (A * η ^ 2)⁻¹ * C := by
  have hx_sq := integrable_norm_sub_star_sq_of_compositeObj hH hh_prop hh_conv hmin hx_meas hx_top
    hx_int
  have hFx_int : Integrable (fun ω ↦ (compositeObj (avgObj f_comp) h (x ω)).toReal -
      (compositeObj (avgObj f_comp) h xStar).toReal) μP := hx_int.sub (integrable_const _)
  have hFw_int : Integrable (fun ω ↦ (compositeObj (avgObj f_comp) h (w ω)).toReal -
      (compositeObj (avgObj f_comp) h xStar).toReal) μP := hw_int.sub (integrable_const _)
  have hwn_int : Integrable (fun ω ↦ Matrix.weightedNorm (B ω) (x ω - xStar) ^ 2) μP := by
    have heq : (fun ω ↦ Matrix.weightedNorm (B ω) (x ω - xStar) ^ 2) =
        fun ω ↦ ⟪x ω - xStar, (B ω).toEuclideanLin (x ω - xStar)⟫_ℝ :=
      funext fun ω ↦ Matrix.weightedNorm_sq_of_posSemidef
        (Matrix.posDef_of_smul_one_le hm₁ (hB_bounds ω).1).posSemidef _
    rw [heq]
    have hcont_lin : Continuous (fun p : Matrix ι ι ℝ × EuclideanSpace ℝ ι ↦
        p.1.toEuclideanLin p.2) :=
      (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp (continuous_fst.matrix_mulVec
        ((PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ)).comp continuous_snd))
    have hu_m : StronglyMeasurable (fun ω ↦ x ω - xStar) := hx_meas.sub stronglyMeasurable_const
    refine (hx_sq.const_mul m₂).mono'
      (continuous_inner.comp_aestronglyMeasurable
        (hu_m.aestronglyMeasurable.prodMk (hcont_lin.comp_aestronglyMeasurable
          (hB_meas.aestronglyMeasurable.prodMk hu_m.aestronglyMeasurable))))
      (Eventually.of_forall fun ω ↦ ?_)
    rw [← Matrix.weightedNorm_sq_of_posSemidef
      (Matrix.posDef_of_smul_one_le hm₁ (hB_bounds ω).1).posSemidef,
      Real.norm_of_nonneg (sq_nonneg _)]
    exact (weightedNorm_sq_loewner_bounds hm₁ (hB_bounds ω).1 (hB_bounds ω).2 (x ω - xStar)).2
  have hφ_int : Integrable (fun ω ↦ spbfgsLyapunov f_comp h xStar A η (B ω) (x ω) (w ω)) μP :=
    (hwn_int.add (hFw_int.const_mul (A * η ^ 2))).add (hFx_int.const_mul (2 * η))
  have h1 : m₁ * ∫ ω, ‖x ω - xStar‖ ^ 2 ∂μP ≤ C := hφ.trans' <| by
    rw [← integral_const_mul]
    refine integral_mono (hx_sq.const_mul m₁) hφ_int fun ω ↦ ?_
    rw [spbfgsLyapunov_def, vrLyapunov_def]
    linarith [(weightedNorm_sq_loewner_bounds hm₁ (hB_bounds ω).1 (hB_bounds ω).2 (x ω - xStar)).1,
      mul_nonneg (by positivity : (0 : ℝ) ≤ A * η ^ 2)
        (compositeObj_toReal_sub_nonneg hh_prop hmin (hw_top ω)),
      mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * η)
        (compositeObj_toReal_sub_nonneg hh_prop hmin (hx_top ω))]
  have h2 : (2 * η) * ∫ ω, ((compositeObj (avgObj f_comp) h (x ω)).toReal -
      (compositeObj (avgObj f_comp) h xStar).toReal) ∂μP ≤ C := hφ.trans' <| by
    rw [← integral_const_mul]
    refine integral_mono (hFx_int.const_mul (2 * η)) hφ_int fun ω ↦ ?_
    rw [spbfgsLyapunov_def, vrLyapunov_def]
    linarith [sq_nonneg (Matrix.weightedNorm (B ω) (x ω - xStar)),
      mul_nonneg (by positivity : (0 : ℝ) ≤ A * η ^ 2)
        (compositeObj_toReal_sub_nonneg hh_prop hmin (hw_top ω))]
  have h3 : (A * η ^ 2) * ∫ ω, ((compositeObj (avgObj f_comp) h (w ω)).toReal -
      (compositeObj (avgObj f_comp) h xStar).toReal) ∂μP ≤ C := hφ.trans' <| by
    rw [← integral_const_mul]
    refine integral_mono (hFw_int.const_mul (A * η ^ 2)) hφ_int fun ω ↦ ?_
    rw [spbfgsLyapunov_def, vrLyapunov_def]
    linarith [sq_nonneg (Matrix.weightedNorm (B ω) (x ω - xStar)),
      mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * η)
        (compositeObj_toReal_sub_nonneg hh_prop hmin (hx_top ω))]
  exact ⟨(le_inv_mul_iff₀ hm₁).2 h1, (le_inv_mul_iff₀ (by positivity)).2 h2,
    (le_inv_mul_iff₀ (by positivity)).2 h3⟩

private def ce1Quad (x : EuclideanSpace ℝ (Fin 1)) : ℝ := 100 * x.ofLp 0 ^ 2

private lemma ce1Quad_hasFDerivAt (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt ce1Quad (innerSL ℝ ((200 : ℝ) • x)) x := by
  have hd := ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ]
    ℝ).hasFDerivAt (x := x).pow 2).const_mul (100 : ℝ)
  refine hd.congr_fderiv ?_; ext u
  simp only [smul_apply, EuclideanSpace.proj, PiLp.proj_apply, innerSL_apply_apply,
    PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, smul_eq_mul,
    PiLp.smul_apply]; ring

private lemma ce1Quad_contDiff : ContDiff ℝ 2 ce1Quad :=
  ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.pow 2).const_smul
    (100 : ℝ)

private lemma ce1Quad_gradient (x : EuclideanSpace ℝ (Fin 1)) :
    gradient ce1Quad x = (200 : ℝ) • x := by
  have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) ((200 : ℝ) • x) =
      innerSL ℝ ((200 : ℝ) • x) := by ext w; simp
  exact (hasGradientAt_iff_hasFDerivAt.2 (hdual ▸ ce1Quad_hasFDerivAt x)).gradient

private lemma ce1Quad_hessian (x : EuclideanSpace ℝ (Fin 1)) :
    Optimization.hessianMatrix ce1Quad x = (200 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] (EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :=
    (innerSL ℝ).comp ((200 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))
  have hfderiv : fderiv ℝ ce1Quad = fun z ↦ L z := funext fun z ↦ (ce1Quad_hasFDerivAt z).fderiv
  ext j k
  rw [Optimization.hessianMatrix_apply, hfderiv, L.fderiv]
  fin_cases j
  fin_cases k
  simp only [L, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, EuclideanSpace.single, PiLp.inner_apply, Fin.sum_univ_one,
    PiLp.smul_apply, PiLp.single_apply, RCLike.inner_apply, conj_trivial, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul]
  norm_num

private lemma lbfgsCompact_singleton_smul {c : ℝ} (hc : 0 < c) {s : ι → ℝ} (hs : s ≠ 0) :
    Optimization.lbfgsCompact (Optimization.lbfgsInitScale s (c • s)) ![s] ![c • s] = c • 1 := by
  have hss : 0 < s ⬝ᵥ s := by
    have hpos : 0 < ‖WithLp.toLp 2 s‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.2 fun h0 ↦ hs (congrArg WithLp.ofLp h0))
    rwa [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
      WithLp.ofLp_toLp, star_trivial] at hpos
  have hys : 0 < (c • s) ⬝ᵥ s := by rw [smul_dotProduct, smul_eq_mul]; exact mul_pos hc hss
  have hσ : Optimization.lbfgsInitScale s (c • s) = c := by
    simp only [Optimization.lbfgsInitScale_def, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    field_simp [hc.ne', hss.ne']
  rw [hσ, Optimization.lbfgsCompact_eq_lbfgsPrimal hc
    (fun j ↦ by rw [Fin.eq_zero j]; exact hs) (fun j ↦ by rw [Fin.eq_zero j]; exact hys),
    Optimization.lbfgsPrimal_succ, Optimization.lbfgsPrimal_zero]
  change Optimization.bfgsUpdate (c • (1 : Matrix ι ι ℝ)) s (c • s) = c • 1
  rw [Optimization.bfgsUpdate_def, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_comm s (c • s),
    sub_add_cancel]

private lemma spbfgsLbfgsState_one_smul {c : ℝ} (hc : 0 < c) (B : Matrix ι ι ℝ)
    (pairs : List ((ι → ℝ) × (ι → ℝ))) (s : ι → ℝ) (hs : s ≠ 0) :
    (spbfgsLbfgsState 1 B pairs s (c • s)).1 = c • 1 := by
  rw [spbfgsLbfgsState_def]
  split_ifs with hcond
  · have hdrop :
        (pairs ++ [(s, c • s)]).drop ((pairs ++ [(s, c • s)]).length - 1) = [(s, c • s)] := by
      rw [List.length_append, List.length_singleton, Nat.add_sub_cancel, List.drop_left]
    have haux : ∀ (L : List ((ι → ℝ) × (ι → ℝ))) (hlen : 0 < L.length), L = [(s, c • s)] →
        Optimization.lbfgsCompact
          (Optimization.lbfgsInitScale (L[L.length - 1]'(Nat.sub_lt hlen zero_lt_one)).1
            (L[L.length - 1]'(Nat.sub_lt hlen zero_lt_one)).2)
          (fun j : Fin L.length ↦ (L[j.1]'j.2).1) (fun j : Fin L.length ↦ (L[j.1]'j.2).2) =
          c • 1 := by
      rintro _ _ rfl
      have hs_eq : (fun j : Fin 1 ↦ ([(s, c • s)][j.1]'j.2).1) = ![s] := by
        ext j; fin_cases j; rfl
      have hy_eq : (fun j : Fin 1 ↦ ([(s, c • s)][j.1]'j.2).2) = ![c • s] := by
        ext j; fin_cases j; rfl
      change Optimization.lbfgsCompact (Optimization.lbfgsInitScale s (c • s))
        (fun j : Fin 1 ↦ ([(s, c • s)][j.1]'j.2).1)
        (fun j : Fin 1 ↦ ([(s, c • s)][j.1]'j.2).2) = c • 1
      rw [hs_eq, hy_eq]
      exact lbfgsCompact_singleton_smul hc hs
    exact haux _ (by rw [hdrop]; norm_num) hdrop
  · exact absurd ⟨hs, zero_lt_one⟩ hcond

private lemma spbfgsLbfgsState_one_smul_of_eq {c : ℝ} (hc : 0 < c) {B : Matrix ι ι ℝ}
    (hB : B = c • 1) (pairs : List ((ι → ℝ) × (ι → ℝ))) (s : ι → ℝ) :
    (spbfgsLbfgsState 1 B pairs s (c • s)).1 = c • 1 := by
  by_cases hs : s = 0
  · rw [hs, spbfgsLbfgsState_zero_step, hB]
  · exact spbfgsLbfgsState_one_smul hc B pairs s hs

private lemma scaledProx_zero_eq_self {B : Matrix ι ι ℝ} (hB : B.PosDef) {η : ℝ} (hη : 0 < η)
    (z : EuclideanSpace ℝ ι) : scaledProx B η (fun _ ↦ (0 : EReal)) z = z := by
  have hprop : TauCeti.IsProper (fun _ : EuclideanSpace ℝ ι ↦ (0 : EReal)) :=
    TauCeti.isProper_iff.2 ⟨fun _ ↦ EReal.coe_ne_bot 0, ⟨0, EReal.coe_ne_top 0⟩⟩
  have hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | (0 : EReal) ≤ p.2} := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb _
    simp only [Set.mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul, ← EReal.coe_zero,
      EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢; nlinarith
  have hmem : (η⁻¹ • B).toEuclideanLin (z - z) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) (fun _ ↦ (0 : EReal)) z := by
    rw [sub_self, map_zero, TauCeti.mem_subdifferential_iff]
    exact ⟨EReal.coe_ne_bot 0, EReal.coe_ne_top 0, fun _ ↦ by simp⟩
  rw [scaledProx_def]
  exact ((TauCeti.eq_variableMetricProx_iff_mem_subdifferential (hB.smul (inv_pos.2 hη))
    hprop hconv continuous_const.lowerSemicontinuous).2 hmem).symm

/-- Counterexample showing that requiring `m₁ I ⪯ B^t ⪯ m₂ I` only for `t ≥ 1` while setting
`B_k = I` for `k < r` does not yield the claimed single-loop convergence bound: on
`f(x) = 100 x₀²` (`μ = L = 200`), `h = 0`, `x_0 = w_0 = ![1]`, `r = 1`, `l = 1`, `p = 1/2`,
`m₁ = m₂ = 200`, `A = 20`, `η = 1/10`, under `ProbabilityTheory.bernoulliMeasure true false
⟨1/2, ...⟩` on `Bool`, every stated hypothesis holds (including `B_k = 200 • 1` for all `k ≥ 1`,
agreeing with `Optimization.lbfgsCompact` at `k = 1`), yet at `k = 1 = r` the claimed RHS `369 / 10`
is strictly less than `∫ φ_1 = 79440`. -/
theorem not_thm_main_without_initial_identity_bound :
    let f_comp : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ 100 * x.ofLp 0 ^ 2
    let h : EuclideanSpace ℝ (Fin 1) → EReal := fun _ ↦ (0 : EReal)
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let μP : Measure Bool :=
      ProbabilityTheory.bernoulliMeasure true false ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩
    let idx : ℕ → Bool → Fin 1 := fun _ _ ↦ 0
    let refresh : ℕ → Bool → Bool := fun _ ω ↦ ω
    let S : ℕ → Bool → Finset (Fin 1) := fun _ _ ↦ {0}
    let st := spbfgsIter f_comp (fun i ↦ gradient (f_comp i)) h (1 / 10) 1 1 x₀ idx refresh S
    let x : ℕ → Bool → EuclideanSpace ℝ (Fin 1) := fun k ω ↦ (st k ω).x
    let w : ℕ → Bool → EuclideanSpace ℝ (Fin 1) := fun k ω ↦ (st k ω).w
    let B : ℕ → Bool → Matrix (Fin 1) (Fin 1) ℝ := fun k ω ↦ (st k ω).B
    let xBar₁ : EuclideanSpace ℝ (Fin 1) := (1 : ℝ)⁻¹ • ∑ j ∈ Finset.Icc 1 1, x j true
    let s₁ : Fin 1 → ℝ := xBar₁.ofLp
    let y₁ : Fin 1 → ℝ := Optimization.hessianMatrix (avgObj f_comp) xBar₁ *ᵥ s₁
    let σ₀ : ℝ := Optimization.lbfgsInitScale s₁ y₁
    let ρ : ℝ := max (1 - (1 / 10 : ℝ) * 200 / 200)
      (8 * 200 * Real.sqrt 200 / (20 * 200 * Real.sqrt 200) + 1 - 1 / 2)
    HasBoundedSubsampleHessian f_comp 200 200 ∧
      TauCeti.IsProper h ∧ Convex ℝ {p : EuclideanSpace ℝ (Fin 1) × ℝ | h p.1 ≤ p.2} ∧
      LowerSemicontinuous h ∧ IsMinOn (compositeObj (avgObj f_comp) h) Set.univ 0 ∧
      μP (refresh 0 ⁻¹' {true}) = ENNReal.ofReal (1 / 2) ∧
      Indep (MeasurableSpace.comap (refresh 0) inferInstance) (⊥ : MeasurableSpace Bool) μP ∧
      (∀ ω, B 0 ω = 1) ∧
      (∀ k ≥ 1, ∀ ω, (200 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ B k ω ∧
        B k ω ≤ (200 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
      B 1 true = Optimization.lbfgsCompact σ₀ ![s₁] ![y₁] ∧
      (8 * 200 * Real.sqrt 200 / ((1 / 2 : ℝ) * 200 * Real.sqrt 200) < 20 ∧
        (1 / 10 : ℝ) ≤ min (200 / 200)
          (2 * 200 * 200 * Real.sqrt 200 /
            (8 * 200 * 200 * Real.sqrt 200 + 2 * 200 * 200 * Real.sqrt 200 +
              20 * (1 / 2) * 200 * 200 * Real.sqrt 200)) ∧
        0 < ρ ∧ ρ < 1 ∧ ((200 : ℝ) / 200) ^ (1 / (1 : ℝ)) * ρ < 1) ∧
      (((200 : ℝ) / 200) * ρ ^ 1) ^ (1 / 1) *
          ∫ ω, spbfgsLyapunov f_comp h 0 20 (1 / 10) (B 0 ω) (x 0 ω) (w 0 ω) ∂μP <
        ∫ ω, spbfgsLyapunov f_comp h 0 20 (1 / 10) (B 1 ω) (x 1 ω) (w 1 ω) ∂μP := by
  dsimp only
  let f_comp : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ ce1Quad
  let h : EuclideanSpace ℝ (Fin 1) → EReal := fun _ ↦ (0 : EReal)
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let μP : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩
  let idx : ℕ → Bool → Fin 1 := fun _ _ ↦ 0
  let refresh : ℕ → Bool → Bool := fun _ ω ↦ ω
  let S : ℕ → Bool → Finset (Fin 1) := fun _ _ ↦ {0}
  let st := spbfgsIter f_comp (fun i ↦ gradient (f_comp i)) h (1 / 10) 1 1 x₀ idx refresh S
  have havg_eq : avgObj f_comp = ce1Quad := funext fun z ↦ by simp [avgObj_def, f_comp]
  have hsub_eq : ∀ T : Finset (Fin 1), T.Nonempty → subsampleObj f_comp T = ce1Quad := fun T hT ↦ by
    have hT1 : T = {0} := by
      ext i; rw [Fin.eq_zero i]
      exact ⟨fun _ ↦ Finset.mem_singleton_self 0, fun _ ↦ by
        obtain ⟨j, hj⟩ := hT; rwa [Fin.eq_zero j] at hj⟩
    rw [hT1]; exact funext fun z ↦ subsampleObj_singleton f_comp 0 z
  have hH : HasBoundedSubsampleHessian f_comp 200 200 := by
    refine hasBoundedSubsampleHessian_iff.2 ⟨by norm_num, by norm_num, fun _ ↦ ce1Quad_contDiff,
      fun T hT z ↦ ?_⟩
    rw [hsub_eq T hT, ce1Quad_hessian]; exact ⟨le_rfl, le_rfl⟩
  have hh_prop : TauCeti.IsProper h :=
    TauCeti.isProper_iff.2 ⟨fun _ ↦ EReal.coe_ne_bot 0, ⟨0, EReal.coe_ne_top 0⟩⟩
  have hh_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin 1) × ℝ | h p.1 ≤ p.2} := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb _
    simp only [Set.mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul, h, ← EReal.coe_zero,
      EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢; nlinarith
  have hmin : IsMinOn (compositeObj (avgObj f_comp) h) Set.univ 0 := fun z _ ↦ by
    change compositeObj (avgObj f_comp) h 0 ≤ compositeObj (avgObj f_comp) h z
    rw [compositeObj_def, compositeObj_def, havg_eq]
    simp only [h, add_zero, EReal.coe_le_coe_iff, ce1Quad, WithLp.ofLp_zero, Pi.zero_apply,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]; positivity
  have hprob : μP (refresh 0 ⁻¹' {true}) = ENNReal.ofReal (1 / 2) := by
    change μP {true} = ENNReal.ofReal (1 / 2)
    rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true)
      rfl (by decide), ENNReal.ofReal_eq_coe_nnreal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    congr 1
  have hst1_x (ω : Bool) : (st 1 ω).x = WithLp.toLp 2 ![(-19 : ℝ)] := by
    dsimp only [st]; rw [spbfgsIter_x_succ]
    simp only [spbfgsIter_zero, inv_one, Matrix.toEuclideanLin, Matrix.toLpLin_one,
      LinearMap.id_apply, lsvrgGrad_def, avgGrad_def, Fin.sum_univ_one, Nat.cast_one, one_smul,
      sub_self, zero_add]
    rw [scaledProx_zero_eq_self Matrix.PosDef.one (by norm_num)]
    change x₀ - (1 / 10 : ℝ) • gradient ce1Quad x₀ = WithLp.toLp 2 ![(-19 : ℝ)]
    rw [ce1Quad_gradient]
    ext i
    fin_cases i
    simp [x₀]
    norm_num
  have hst1_w (ω : Bool) : (st 1 ω).w = x₀ := by
    dsimp only [st]; rw [spbfgsIter_w_succ]; simp [spbfgsIter_zero]
  have hst1_B (ω : Bool) : (st 1 ω).B = (200 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    dsimp only [st]; rw [spbfgsIter_succ, (spbfgsStep_B_pairs_of_dvd f_comp _ h (1 / 10)
      ⟨zero_lt_one, one_dvd _⟩ _ _ _ _).1]
    have hx1 : scaledProx (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 10) h
        (x₀ - (1 / 10 : ℝ) • lsvrgGrad (fun i ↦ gradient (f_comp i)) (idx 0 ω) x₀ x₀) =
        WithLp.toLp 2 ![(-19 : ℝ)] := by
      simpa only [st, spbfgsIter_x_succ, spbfgsIter_zero, inv_one, Matrix.toEuclideanLin,
        Matrix.toLpLin_one, LinearMap.id_apply] using hst1_x ω
    simp only [spbfgsIter_zero, inv_one, Matrix.toEuclideanLin, Matrix.toLpLin_one,
      LinearMap.id_apply, zero_add, sub_zero, Nat.cast_one, one_smul, hx1]
    have hH_eq : Optimization.hessianMatrix (subsampleObj f_comp (S 1 ω))
        (WithLp.toLp 2 ![(-19 : ℝ)]) *ᵥ (WithLp.toLp 2 ![(-19 : ℝ)]).ofLp =
        (200 : ℝ) • (WithLp.toLp 2 ![(-19 : ℝ)]).ofLp := by
      rw [hsub_eq _ (Finset.singleton_nonempty 0), ce1Quad_hessian, Matrix.smul_mulVec,
        Matrix.one_mulVec]
    rw [hH_eq]
    exact spbfgsLbfgsState_one_smul (by norm_num) 1 [] _ fun h0 ↦ by
      have := congr_fun h0 0; norm_num at this
  have hB_ge1 : ∀ k ≥ 1, ∀ ω, (st k ω).B = (200 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    intro k hk ω; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction m with
    | zero => exact hst1_B ω
    | succ m ih =>
      have hupd := (spbfgsStep_B_pairs_of_dvd f_comp (fun i ↦ gradient (f_comp i)) h (1 / 10)
        (r := 1) (l := 1) (k := m + 1) ⟨zero_lt_one, one_dvd _⟩ (idx (m + 1) ω)
        (refresh (m + 1) ω) (S ((m + 1 + 1) / 1) ω) (st (m + 1) ω)).1
      change (spbfgsStep f_comp (fun i ↦ gradient (f_comp i)) h (1 / 10) 1 1 (m + 1)
        (idx (m + 1) ω) (refresh (m + 1) ω) (S ((m + 1 + 1) / 1) ω) (st (m + 1) ω)).B = _
      rw [hupd]
      have hH_eq : ∀ z v,
          Optimization.hessianMatrix (subsampleObj f_comp (S ((m + 1 + 1) / 1) ω)) z *ᵥ v =
            (200 : ℝ) • v := fun z v ↦ by
        rw [hsub_eq _ (Finset.singleton_nonempty 0), ce1Quad_hessian, Matrix.smul_mulVec,
          Matrix.one_mulVec]
      rw [hH_eq]
      exact spbfgsLbfgsState_one_smul_of_eq (by norm_num) (ih (by omega)) _ _
  have hlbfgs1 : (st 1 true).B = Optimization.lbfgsCompact
      (Optimization.lbfgsInitScale
        (((1 : ℝ)⁻¹ • ∑ j ∈ Finset.Icc 1 1, (st j true).x).ofLp)
        (Optimization.hessianMatrix (avgObj f_comp)
            ((1 : ℝ)⁻¹ • ∑ j ∈ Finset.Icc 1 1, (st j true).x) *ᵥ
          ((1 : ℝ)⁻¹ • ∑ j ∈ Finset.Icc 1 1, (st j true).x).ofLp))
      ![((1 : ℝ)⁻¹ • ∑ j ∈ Finset.Icc 1 1, (st j true).x).ofLp]
      ![Optimization.hessianMatrix (avgObj f_comp)
            ((1 : ℝ)⁻¹ • ∑ j ∈ Finset.Icc 1 1, (st j true).x) *ᵥ
          ((1 : ℝ)⁻¹ • ∑ j ∈ Finset.Icc 1 1, (st j true).x).ofLp] := by
    have hxbar : (1 : ℝ)⁻¹ • ∑ j ∈ Finset.Icc 1 1, (st j true).x = WithLp.toLp 2 ![(-19 : ℝ)] := by
      simp [hst1_x]
    rw [hst1_B true, hxbar, havg_eq, ce1Quad_hessian, Matrix.smul_mulVec, Matrix.one_mulVec,
      lbfgsCompact_singleton_smul (by norm_num : (0 : ℝ) < 200) fun h0 ↦ by
        have := congr_fun h0 0; norm_num at this]
  have hφ0 : ∫ ω, spbfgsLyapunov f_comp h 0 20 (1 / 10) (st 0 ω).B (st 0 ω).x (st 0 ω).w ∂μP =
      41 := by
    rw [ProbabilityTheory.integral_bernoulliMeasure]
    simp only [spbfgsLyapunov_def, vrLyapunov_def, st, spbfgsIter_zero, havg_eq, h,
      compositeObj_def, add_zero, EReal.toReal_coe, sub_zero, Matrix.weightedNorm_one,
      ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_one, ce1Quad, x₀, smul_eq_mul]
    norm_num
  have hφ1 : ∫ ω, spbfgsLyapunov f_comp h 0 20 (1 / 10) (st 1 ω).B (st 1 ω).x (st 1 ω).w ∂μP =
      79440 := by
    rw [ProbabilityTheory.integral_bernoulliMeasure]
    have hval (ω : Bool) : spbfgsLyapunov f_comp h 0 20 (1 / 10) (st 1 ω).B (st 1 ω).x (st 1 ω).w =
        79440 := by
      rw [spbfgsLyapunov_def, vrLyapunov_def, hst1_B ω, hst1_x ω, hst1_w ω, sub_zero,
        Matrix.weightedNorm_sq_of_posSemidef (Matrix.PosDef.one.posSemidef.smul (by norm_num))]
      simp only [havg_eq, h, compositeObj_def, add_zero, EReal.toReal_coe, map_smul,
        LinearMap.smul_apply, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
        PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, ce1Quad, x₀]
      norm_num
    rw [hval true, hval false]; simp only [smul_eq_mul]; norm_num
  have hsqrt200 : Real.sqrt 200 ≠ 0 := (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 200)).ne'
  have hρ_eq : max (1 - (1 / 10 : ℝ) * 200 / 200)
      (8 * 200 * Real.sqrt 200 / (20 * 200 * Real.sqrt 200) + 1 - 1 / 2) = (9 / 10 : ℝ) := by
    field_simp [hsqrt200]; norm_num
  refine ⟨hH, hh_prop, hh_conv, continuous_const.lowerSemicontinuous, hmin, hprob,
    indep_bot_right _, fun _ ↦ rfl, fun k hk ω ↦ by
      change (200 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ (st k ω).B ∧
        (st k ω).B ≤ (200 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
      rw [hB_ge1 k hk ω]; exact ⟨le_rfl, le_rfl⟩,
    hlbfgs1, ?_, ?_⟩
  · rw [hρ_eq]
    refine ⟨?_, ?_, by norm_num, by norm_num, by norm_num⟩
    · field_simp [hsqrt200]; norm_num
    · refine le_min (by norm_num) ?_
      rw [le_div_iff₀ (by positivity)]
      have hsq_pos : 0 ≤ Real.sqrt 200 := Real.sqrt_nonneg _
      nlinarith
  · change (((200 : ℝ) / 200) *
        max (1 - (1 / 10 : ℝ) * 200 / 200)
          (8 * 200 * Real.sqrt 200 / (20 * 200 * Real.sqrt 200) + 1 - 1 / 2) ^ 1) ^ (1 / 1) *
        ∫ ω, spbfgsLyapunov f_comp h 0 20 (1 / 10) (st 0 ω).B (st 0 ω).x (st 0 ω).w ∂μP <
      ∫ ω, spbfgsLyapunov f_comp h 0 20 (1 / 10) (st 1 ω).B (st 1 ω).x (st 1 ω).w ∂μP
    rw [hρ_eq, hφ0, hφ1]; norm_num

end MainTheorem

/-! ### 2. Convergence and Complexity of Proximal L-SVRG (Algorithm 2) -/

section PlsvrgConvergence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μP : Measure Ω} [IsProbabilityMeasure μP]
  {ℱ : Filtration ℕ mΩ} {n : ℕ} [NeZero n] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f_comp : Fin n → EuclideanSpace ℝ ι → ℝ} {h : EuclideanSpace ℝ ι → EReal}
  {xStar : EuclideanSpace ℝ ι} {x w : ℕ → Ω → EuclideanSpace ℝ ι}
  {idx : ℕ → Ω → Fin n} {refresh : ℕ → Ω → Bool} {μ L p : ℝ}

/-- Linear convergence of Proximal L-SVRG: specializing to `B_k = 1`, `m₁ = m₂ = 1`,
`A = 10 L / p`, and `0 < η ≤ min (1 / L) (2 / (18 L + 2 μ))`, the expected Lyapunov functional
contracts by `max (1 - η μ) (1 - p / 5)` at every iteration. -/
theorem plsvrg_linear_convergence {η : ℝ} (hH : HasBoundedSubsampleHessian f_comp μ L)
    (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (hmin : IsMinOn (compositeObj (avgObj f_comp) h) Set.univ xStar)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hη : 0 < η)
    (hη_le : η ≤ min (1 / L) (2 / (18 * L + 2 * μ)))
    (hx_meas : ∀ k, StronglyMeasurable[ℱ k] (x k))
    (hw_meas : ∀ k, StronglyMeasurable[ℱ k] (w k))
    (hx₀_top : ∀ ω, h (x 0 ω) ≠ ⊤) (hw₀_top : ∀ ω, h (w 0 ω) ≠ ⊤)
    (hx₀_int : Integrable (fun ω ↦ (compositeObj (avgObj f_comp) h (x 0 ω)).toReal) μP)
    (hw₀_int : Integrable (fun ω ↦ (compositeObj (avgObj f_comp) h (w 0 ω)).toReal) μP)
    (hidx_meas : ∀ k, Measurable (idx k))
    (hidx_ind : ∀ k, Indep (MeasurableSpace.comap (idx k) inferInstance) (ℱ k) μP)
    (hidx_unif : ∀ k (j : Fin n), μP (idx k ⁻¹' {j}) = (n : ENNReal)⁻¹)
    (href_meas : ∀ k, Measurable (refresh k))
    (href_ind : ∀ k, Indep (MeasurableSpace.comap (refresh k) inferInstance) (ℱ k) μP)
    (href_prob : ∀ k, μP (refresh k ⁻¹' {true}) = ENNReal.ofReal p)
    (hx_step : ∀ k ω, x (k + 1) ω = scaledProx (1 : Matrix ι ι ℝ) η h
      (x k ω - η • lsvrgGrad (fun i ↦ gradient (f_comp i)) (idx k ω) (x k ω) (w k ω)))
    (hw_step : ∀ k ω, w (k + 1) ω = if refresh k ω then x k ω else w k ω) :
    ∀ k : ℕ,
      ∫ ω, spbfgsLyapunov f_comp h xStar (10 * L / p) η (1 : Matrix ι ι ℝ) (x k ω) (w k ω) ∂μP ≤
        (max (1 - η * μ) (1 - p / 5)) ^ k *
          ∫ ω, spbfgsLyapunov f_comp h xStar (10 * L / p) η (1 : Matrix ι ι ℝ)
            (x 0 ω) (w 0 ω) ∂μP := by
  have hx_step' : ∀ k ω, x (k + 1) ω = scaledProx (1 : Matrix ι ι ℝ) η h
      (x k ω - η • (1 : Matrix ι ι ℝ)⁻¹.toEuclideanLin
        (lsvrgGrad (fun i ↦ gradient (f_comp i)) (idx k ω) (x k ω) (w k ω))) := fun k ω ↦ by
    simpa only [inv_one, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
      using hx_step k ω
  have hx_int := integrable_lsvrg_compositeObj_traj (B := fun _ _ ↦ (1 : Matrix ι ι ℝ))
    hH hh_prop hh_conv hh_lsc hmin zero_lt_one le_rfl hη (hη_le.trans (min_le_left _ _))
    (fun _ _ ↦ ⟨by simp, by simp⟩) hx_meas hw_meas hx₀_top hw₀_top hx₀_int hw₀_int hidx_meas
    hx_step' hw_step
  have hx_top : ∀ k ω, h (x k ω) ≠ ⊤ := fun k ↦ by
    cases k with
    | zero => exact hx₀_top
    | succ k =>
      intro ω; rw [hx_step k ω]
      exact apply_scaledProx_ne_top Matrix.PosDef.one hη hh_prop hh_conv hh_lsc _
  have hgrad_avg_eq : avgGrad (fun i ↦ gradient (f_comp i)) = gradient (avgObj f_comp) :=
    funext fun z ↦
      (gradient_avgObj_eq (fun i u ↦ (hH.contDiff i).differentiable (by norm_num) u) z).symm
  have hsm_avg :
      TauCeti.HasLipschitzGrad L (avgObj f_comp) (avgGrad (fun i ↦ gradient (f_comp i))) :=
    hgrad_avg_eq.symm ▸ hH.hasLipschitzGrad_avg
  have hvr := lsvrg_hasVarianceReducedGrad hH.L_pos hp0 hp1
    (fun i ↦ (hH.strongConvexOn_comp i).convexOn
      (fun _ ↦ mul_nonneg (div_nonneg hH.mu_pos.le (by norm_num)) (sq_nonneg _)))
    (fun i ↦ hH.hasLipschitzGrad_comp i) hh_prop hh_conv hh_lsc hmin hx_meas hw_meas
    hx_top hw₀_top hx_int hw₀_int hidx_meas hidx_ind hidx_unif href_meas href_ind href_prob hw_step
  have hx₀_sq := integrable_norm_sub_star_sq_of_compositeObj hH hh_prop hh_conv hmin
    ((hx_meas 0).mono (ℱ.le 0)) hx₀_top hx₀_int
  have hρ_nn : 0 ≤ max (1 - η * μ) (1 - p / 5) :=
    le_trans (by linarith) (le_max_right (1 - η * μ) (1 - p / 5))
  have hρ₂ : 2 * (4 * L) / (10 * L / p) + 1 - p ≤ max (1 - η * μ) (1 - p / 5) := by
    rw [show 2 * (4 * L) / (10 * L / p) + 1 - p = 1 - p / 5 by
      field_simp [hH.L_pos.ne', hp0.ne']; ring]
    exact le_max_right _ _
  have hρ₃ : (2 * (4 * L) + (10 * L / p) * p) * η ≤ 2 * max (1 - η * μ) (1 - p / 5) := by
    have hden : 0 < 18 * L + 2 * μ := by have := hH.L_pos; have := hH.mu_pos; positivity
    have hη2 := (le_div_iff₀ hden).1 (hη_le.trans (min_le_right _ _))
    rw [show (2 * (4 * L) + (10 * L / p) * p) * η = 18 * L * η by field_simp [hp0.ne']; ring]
    linarith [le_max_left (1 - η * μ) (1 - p / 5)]
  exact vr_linear_convergence_identity hH.mu_pos.le hH.L_pos hH.strongConvexOn_avg hsm_avg
    hh_prop hh_conv hh_lsc hmin hη (hη_le.trans (min_le_left _ _))
    (div_pos (by have := hH.L_pos; positivity) hp0) hρ_nn (le_max_left _ _) hρ₂ hρ₃ hvr hx_step
    hx₀_top hx₀_sq

/-- Iteration complexity of Proximal L-SVRG: for `η = (10 L)⁻¹` and any `ε > 0`,
`∫ φ_k ≤ ε * ∫ φ_0` whenever `k ≥ 10 (p⁻¹ + L / μ) log (1 / ε)`. -/
theorem plsvrg_iteration_complexity {ε : ℝ} (hH : HasBoundedSubsampleHessian f_comp μ L)
    (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (hmin : IsMinOn (compositeObj (avgObj f_comp) h) Set.univ xStar)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hε : 0 < ε)
    (hx_meas : ∀ k, StronglyMeasurable[ℱ k] (x k))
    (hw_meas : ∀ k, StronglyMeasurable[ℱ k] (w k))
    (hx₀_top : ∀ ω, h (x 0 ω) ≠ ⊤) (hw₀_top : ∀ ω, h (w 0 ω) ≠ ⊤)
    (hx₀_int : Integrable (fun ω ↦ (compositeObj (avgObj f_comp) h (x 0 ω)).toReal) μP)
    (hw₀_int : Integrable (fun ω ↦ (compositeObj (avgObj f_comp) h (w 0 ω)).toReal) μP)
    (hidx_meas : ∀ k, Measurable (idx k))
    (hidx_ind : ∀ k, Indep (MeasurableSpace.comap (idx k) inferInstance) (ℱ k) μP)
    (hidx_unif : ∀ k (j : Fin n), μP (idx k ⁻¹' {j}) = (n : ENNReal)⁻¹)
    (href_meas : ∀ k, Measurable (refresh k))
    (href_ind : ∀ k, Indep (MeasurableSpace.comap (refresh k) inferInstance) (ℱ k) μP)
    (href_prob : ∀ k, μP (refresh k ⁻¹' {true}) = ENNReal.ofReal p)
    (hx_step : ∀ k ω, x (k + 1) ω = scaledProx (1 : Matrix ι ι ℝ) (10 * L)⁻¹ h
      (x k ω - (10 * L)⁻¹ • lsvrgGrad (fun i ↦ gradient (f_comp i)) (idx k ω) (x k ω) (w k ω)))
    (hw_step : ∀ k ω, w (k + 1) ω = if refresh k ω then x k ω else w k ω)
    {k : ℕ} (hk : 10 * (1 / p + L / μ) * Real.log (1 / ε) ≤ (k : ℝ)) :
    ∫ ω, spbfgsLyapunov f_comp h xStar (10 * L / p) (10 * L)⁻¹ (1 : Matrix ι ι ℝ)
        (x k ω) (w k ω) ∂μP ≤
      ε * ∫ ω, spbfgsLyapunov f_comp h xStar (10 * L / p) (10 * L)⁻¹ (1 : Matrix ι ι ℝ)
        (x 0 ω) (w 0 ω) ∂μP := by
  by_cases hne : Nonempty ι
  · have hμL : μ ≤ L := hH.le_of_nontrivial
    have hη_pos : 0 < (10 * L)⁻¹ := inv_pos.2 (by have := hH.L_pos; positivity)
    have hη_le : (10 * L)⁻¹ ≤ min (1 / L) (2 / (18 * L + 2 * μ)) := by
      refine le_min ?_ ?_
      · rw [one_div]; exact inv_anti₀ hH.L_pos (by linarith [hH.L_pos])
      · rw [le_div_iff₀ (by have := hH.L_pos; have := hH.mu_pos; positivity),
          inv_mul_le_iff₀ (by have := hH.L_pos; positivity)]
        linarith
    have hconv := plsvrg_linear_convergence hH hh_prop hh_conv hh_lsc hmin hp0 hp1 hη_pos hη_le
      hx_meas hw_meas hx₀_top hw₀_top hx₀_int hw₀_int hidx_meas hidx_ind hidx_unif href_meas
      href_ind href_prob hx_step hw_step k
    set ρ : ℝ := max (1 - (10 * L)⁻¹ * μ) (1 - p / 5)
    have hρ_pos : 0 < ρ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hρ_lt : ρ < 1 := max_lt (by linarith [mul_pos hη_pos hH.mu_pos]) (by linarith)
    have hφ0_nn : 0 ≤ ∫ ω, spbfgsLyapunov f_comp h xStar (10 * L / p) (10 * L)⁻¹
        (1 : Matrix ι ι ℝ) (x 0 ω) (w 0 ω) ∂μP :=
      integral_nonneg fun ω ↦ spbfgsLyapunov_nonneg hh_prop hmin
        (by have := hH.L_pos; positivity) hη_pos.le 1 (hx₀_top ω) (hw₀_top ω)
    have hpow_le : ρ ^ k ≤ ε := by
      by_cases hε1 : 1 ≤ ε
      · exact (pow_le_one₀ hρ_pos.le hρ_lt.le).trans hε1
      · push Not at hε1
        have h1mρ_pos : 0 < 1 - ρ := sub_pos.2 hρ_lt
        have hlog_pos : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε).2 hε1)
        have hmin_eq : 1 - ρ = min ((10 * L)⁻¹ * μ) (p / 5) := by
          simp only [ρ, max_def, min_def]; split_ifs <;> linarith
        have hprod_ge : 1 ≤ (1 - ρ) * (10 * (1 / p + L / μ)) := by
          rw [hmin_eq]
          rcases le_total ((10 * L)⁻¹ * μ) (p / 5) with hle | hle
          · rw [min_eq_left hle, mul_add, mul_add,
              show (10 * L)⁻¹ * μ * (10 * (L / μ)) = 1 by field_simp [hH.L_pos.ne', hH.mu_pos.ne']]
            have h1 : 0 < (10 * L)⁻¹ * μ * (10 * (1 / p)) := by
              have := hH.mu_pos; positivity
            linarith
          · rw [min_eq_right hle, mul_add, mul_add,
              show p / 5 * (10 * (1 / p)) = 2 by field_simp [hp0.ne']; norm_num]
            have h1 : 0 < p / 5 * (10 * (L / μ)) := by
              have := hH.L_pos; have := hH.mu_pos; positivity
            linarith
        have hlog_le : Real.log (ρ ^ k) ≤ Real.log ε := by
          rw [Real.log_pow]
          have hstep1 : (k : ℝ) * Real.log ρ ≤ -(1 - ρ) * (k : ℝ) := by
            have := Real.log_le_sub_one_of_pos hρ_pos
            nlinarith [Nat.cast_nonneg (α := ℝ) k]
          have hstep2 : Real.log (1 / ε) ≤ (1 - ρ) * (k : ℝ) := by
            calc Real.log (1 / ε) = 1 * Real.log (1 / ε) := (one_mul _).symm
              _ ≤ (1 - ρ) * (10 * (1 / p + L / μ)) * Real.log (1 / ε) :=
                  mul_le_mul_of_nonneg_right hprod_ge hlog_pos.le
              _ = (1 - ρ) * (10 * (1 / p + L / μ) * Real.log (1 / ε)) := by ring
              _ ≤ (1 - ρ) * (k : ℝ) := mul_le_mul_of_nonneg_left hk h1mρ_pos.le
          have hlog_inv : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
          linarith
        exact (Real.log_le_log_iff (pow_pos hρ_pos k) hε).1 hlog_le
    exact hconv.trans (mul_le_mul_of_nonneg_right hpow_le hφ0_nn)
  · have : IsEmpty ι := not_nonempty_iff.1 hne
    have hzero (j : ℕ) : ∫ ω, spbfgsLyapunov f_comp h xStar (10 * L / p) (10 * L)⁻¹
        (1 : Matrix ι ι ℝ) (x j ω) (w j ω) ∂μP = 0 := by
      refine integral_eq_zero_of_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [spbfgsLyapunov_def, vrLyapunov_def, Subsingleton.elim (x j ω) xStar,
        Subsingleton.elim (w j ω) xStar]
      simp
    rw [hzero k, hzero 0, mul_zero]

omit [NeZero n] in
private lemma plsvrgIter_noise_factors
    (g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (h : EuclideanSpace ℝ ι → EReal) (η : ℝ) (x₀ : EuclideanSpace ℝ ι)
    (idx : ℕ → Ω → Fin n) (refresh : ℕ → Ω → Bool) :
    ∀ k : ℕ, ∃ g : (Fin k → Fin n × Bool) →
        EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      ∀ ω : Ω,
        plsvrgIter g_comp h η x₀ idx refresh k ω =
          g (fun j : Fin k ↦ (idx j.1 ω, refresh j.1 ω))
  | 0 => ⟨fun _ ↦ (x₀, x₀), fun _ ↦ rfl⟩
  | k + 1 => by
      obtain ⟨g, hg⟩ := plsvrgIter_noise_factors g_comp h η x₀ idx refresh k
      refine ⟨fun c ↦ plsvrgStep g_comp h η (c (Fin.last k)).1 (c (Fin.last k)).2
          (g fun j : Fin k ↦ c j.castSucc), fun ω ↦ ?_⟩
      rw [plsvrgIter_succ, hg ω]
      rfl

/-- Direct linear convergence of Algorithm 2 (`plsvrgIter`, Theorem 4.5) from
any deterministic initial point `x₀` (`h x₀ ≠ ⊤`) under `HasBoundedSubsampleHessian` and adapted
randomness `(idx, refresh)`. -/
theorem plsvrgIter_linear_convergence {η : ℝ} {x₀ : EuclideanSpace ℝ ι}
    (hH : HasBoundedSubsampleHessian f_comp μ L)
    (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (hmin : IsMinOn (compositeObj (avgObj f_comp) h) Set.univ xStar)
    (hx₀_top : h x₀ ≠ ⊤)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hη : 0 < η)
    (hη_le : η ≤ min (1 / L) (2 / (18 * L + 2 * μ)))
    (hidx_adapt : ∀ k, Measurable[ℱ (k + 1)] (idx k))
    (hidx_ind : ∀ k, Indep (MeasurableSpace.comap (idx k) inferInstance) (ℱ k) μP)
    (hidx_unif : ∀ k (j : Fin n), μP (idx k ⁻¹' {j}) = (n : ENNReal)⁻¹)
    (href_adapt : ∀ k, Measurable[ℱ (k + 1)] (refresh k))
    (href_ind : ∀ k, Indep (MeasurableSpace.comap (refresh k) inferInstance) (ℱ k) μP)
    (href_prob : ∀ k, μP (refresh k ⁻¹' {true}) = ENNReal.ofReal p) :
    let xw := plsvrgIter (fun i ↦ gradient (f_comp i)) h η x₀ idx refresh
    ∀ k : ℕ,
      ∫ ω, spbfgsLyapunov f_comp h xStar (10 * L / p) η (1 : Matrix ι ι ℝ)
          (xw k ω).1 (xw k ω).2 ∂μP ≤
        (max (1 - η * μ) (1 - p / 5)) ^ k *
          spbfgsLyapunov f_comp h xStar (10 * L / p) η (1 : Matrix ι ι ℝ) x₀ x₀ := by
  dsimp only
  let xw := plsvrgIter (fun i ↦ gradient (f_comp i)) h η x₀ idx refresh
  let ξ : ℕ → Ω → Fin n × Bool := fun j ω ↦ (idx j ω, refresh j ω)
  have hξ : ∀ j, Measurable[ℱ (j + 1)] (ξ j) := fun j ↦ (hidx_adapt j).prodMk (href_adapt j)
  have hconv := plsvrg_linear_convergence (ℱ := ℱ) (μP := μP)
    (x := fun k ω ↦ (xw k ω).1) (w := fun k ω ↦ (xw k ω).2)
    hH hh_prop hh_conv hh_lsc hmin hp0 hp1 hη hη_le
    (fun k ↦ stronglyMeasurable_of_fin_noise hξ <| by
      obtain ⟨g, hg⟩ :=
        plsvrgIter_noise_factors (fun i ↦ gradient (f_comp i)) h η x₀ idx refresh k
      exact ⟨fun c ↦ (g c).1, fun ω ↦ by dsimp only [xw]; rw [hg ω]⟩)
    (fun k ↦ stronglyMeasurable_of_fin_noise hξ <| by
      obtain ⟨g, hg⟩ :=
        plsvrgIter_noise_factors (fun i ↦ gradient (f_comp i)) h η x₀ idx refresh k
      exact ⟨fun c ↦ (g c).2, fun ω ↦ by dsimp only [xw]; rw [hg ω]⟩)
    (fun _ ↦ hx₀_top) (fun _ ↦ hx₀_top)
    (by
      simpa only [xw, plsvrgIter_zero] using
        integrable_const (μ := μP) (compositeObj (avgObj f_comp) h x₀).toReal)
    (by
      simpa only [xw, plsvrgIter_zero] using
        integrable_const (μ := μP) (compositeObj (avgObj f_comp) h x₀).toReal)
    (fun k ↦ (hidx_adapt k).mono (ℱ.le (k + 1)) le_rfl) hidx_ind hidx_unif
    (fun k ↦ (href_adapt k).mono (ℱ.le (k + 1)) le_rfl) href_ind href_prob
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  intro k
  simpa only [xw, plsvrgIter_zero, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
    one_smul] using hconv k

/-- Direct iteration complexity of Algorithm 2 (`plsvrgIter`, Corollary 4.6
Eq. (4.23)) from any deterministic initial point `x₀` (`h x₀ ≠ ⊤`). -/
theorem plsvrgIter_iteration_complexity {ε : ℝ} {x₀ : EuclideanSpace ℝ ι}
    (hH : HasBoundedSubsampleHessian f_comp μ L)
    (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (hmin : IsMinOn (compositeObj (avgObj f_comp) h) Set.univ xStar)
    (hx₀_top : h x₀ ≠ ⊤)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hε : 0 < ε)
    (hidx_adapt : ∀ k, Measurable[ℱ (k + 1)] (idx k))
    (hidx_ind : ∀ k, Indep (MeasurableSpace.comap (idx k) inferInstance) (ℱ k) μP)
    (hidx_unif : ∀ k (j : Fin n), μP (idx k ⁻¹' {j}) = (n : ENNReal)⁻¹)
    (href_adapt : ∀ k, Measurable[ℱ (k + 1)] (refresh k))
    (href_ind : ∀ k, Indep (MeasurableSpace.comap (refresh k) inferInstance) (ℱ k) μP)
    (href_prob : ∀ k, μP (refresh k ⁻¹' {true}) = ENNReal.ofReal p)
    {k : ℕ} (hk : 10 * (1 / p + L / μ) * Real.log (1 / ε) ≤ (k : ℝ)) :
    let xw := plsvrgIter (fun i ↦ gradient (f_comp i)) h (10 * L)⁻¹ x₀ idx refresh
    ∫ ω, spbfgsLyapunov f_comp h xStar (10 * L / p) (10 * L)⁻¹ (1 : Matrix ι ι ℝ)
        (xw k ω).1 (xw k ω).2 ∂μP ≤
      ε * spbfgsLyapunov f_comp h xStar (10 * L / p) (10 * L)⁻¹ (1 : Matrix ι ι ℝ) x₀ x₀ := by
  dsimp only
  let xw := plsvrgIter (fun i ↦ gradient (f_comp i)) h (10 * L)⁻¹ x₀ idx refresh
  let ξ : ℕ → Ω → Fin n × Bool := fun j ω ↦ (idx j ω, refresh j ω)
  have hξ : ∀ j, Measurable[ℱ (j + 1)] (ξ j) := fun j ↦ (hidx_adapt j).prodMk (href_adapt j)
  have hcomp := plsvrg_iteration_complexity (ℱ := ℱ) (μP := μP)
    (x := fun j ω ↦ (xw j ω).1) (w := fun j ω ↦ (xw j ω).2)
    hH hh_prop hh_conv hh_lsc hmin hp0 hp1 hε
    (fun j ↦ stronglyMeasurable_of_fin_noise hξ <| by
      obtain ⟨g, hg⟩ :=
        plsvrgIter_noise_factors (fun i ↦ gradient (f_comp i)) h (10 * L)⁻¹ x₀ idx refresh j
      exact ⟨fun c ↦ (g c).1, fun ω ↦ by dsimp only [xw]; rw [hg ω]⟩)
    (fun j ↦ stronglyMeasurable_of_fin_noise hξ <| by
      obtain ⟨g, hg⟩ :=
        plsvrgIter_noise_factors (fun i ↦ gradient (f_comp i)) h (10 * L)⁻¹ x₀ idx refresh j
      exact ⟨fun c ↦ (g c).2, fun ω ↦ by dsimp only [xw]; rw [hg ω]⟩)
    (fun _ ↦ hx₀_top) (fun _ ↦ hx₀_top)
    (by
      simpa only [xw, plsvrgIter_zero] using
        integrable_const (μ := μP) (compositeObj (avgObj f_comp) h x₀).toReal)
    (by
      simpa only [xw, plsvrgIter_zero] using
        integrable_const (μ := μP) (compositeObj (avgObj f_comp) h x₀).toReal)
    (fun j ↦ (hidx_adapt j).mono (ℱ.le (j + 1)) le_rfl) hidx_ind hidx_unif
    (fun j ↦ (href_adapt j).mono (ℱ.le (j + 1)) le_rfl) href_ind href_prob
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hk
  simpa only [xw, plsvrgIter_zero, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
    one_smul] using hcomp

end PlsvrgConvergence

section OracleComplexity

/-- Expected stochastic gradient oracle complexity of Proximal L-SVRG: for any `c > 0`, `0 < μ`,
`0 < L`, `0 < ε ≤ 1`, and `p` between `c / n` and `c μ / L`, `0 < p` and
`(1 + p n) * 10 (p⁻¹ + L / μ) log (1 / ε) ≤ 10 (1 + c⁻¹ + c) (n + L / μ) log (1 / ε)`. -/
theorem plsvrg_oracle_complexity {n : ℕ} [NeZero n] {c μ L p ε : ℝ} (hc : 0 < c) (hμ : 0 < μ)
    (hL : 0 < L) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hp : p ∈ Set.Icc (min (c / (n : ℝ)) (c * μ / L)) (max (c / (n : ℝ)) (c * μ / L))) :
    0 < p ∧
      (1 + p * (n : ℝ)) * (10 * (1 / p + L / μ) * Real.log (1 / ε)) ≤
        10 * (1 + c⁻¹ + c) * ((n : ℝ) + L / μ) * Real.log (1 / ε) := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (NeZero.pos n)
  have hp_pos : 0 < p := lt_of_lt_of_le (lt_min (div_pos hc hn) (div_pos (mul_pos hc hμ) hL)) hp.1
  refine ⟨hp_pos, ?_⟩
  have hlog_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε0).2 hε1)
  have hinv_p : 1 / p ≤ c⁻¹ * ((n : ℝ) + L / μ) := by
    rcases le_total (c / (n : ℝ)) (c * μ / L) with hle | hle
    · have h1 : c / (n : ℝ) ≤ p := by simpa only [min_eq_left hle] using hp.1
      have h2 : 1 / p ≤ c⁻¹ * (n : ℝ) := by
        rw [show c⁻¹ * (n : ℝ) = (n : ℝ) / c by rw [div_eq_mul_inv, mul_comm],
          div_le_div_iff₀ hp_pos hc, one_mul]
        exact (div_le_iff₀ hn).1 h1 |>.trans_eq (mul_comm _ _)
      exact h2.trans (mul_le_mul_of_nonneg_left (by linarith [div_pos hL hμ]) (inv_nonneg.2 hc.le))
    · have h1 : c * μ / L ≤ p := by simpa only [min_eq_right hle] using hp.1
      have h2 : 1 / p ≤ c⁻¹ * (L / μ) := by
        rw [show c⁻¹ * (L / μ) = L / (c * μ) by field_simp [hc.ne', hμ.ne'],
          div_le_div_iff₀ hp_pos (mul_pos hc hμ), one_mul]
        exact (div_le_iff₀ hL).1 h1 |>.trans_eq (mul_comm _ _)
      exact h2.trans (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hc.le))
  have hp_hi : p * (n : ℝ) * (L / μ) ≤ c * ((n : ℝ) + L / μ) := by
    rcases le_total (c / (n : ℝ)) (c * μ / L) with hle | hle
    · have h1 : p ≤ c * μ / L := by simpa only [max_eq_right hle] using hp.2
      have h2 : p * (L / μ) ≤ c := by
        have hmul := mul_le_mul_of_nonneg_right h1 (div_nonneg hL.le hμ.le)
        rwa [show c * μ / L * (L / μ) = c by field_simp [hL.ne', hμ.ne']] at hmul
      calc p * (n : ℝ) * (L / μ) = (p * (L / μ)) * (n : ℝ) := by ring
        _ ≤ c * (n : ℝ) := mul_le_mul_of_nonneg_right h2 hn.le
        _ ≤ c * ((n : ℝ) + L / μ) := mul_le_mul_of_nonneg_left (by linarith [div_pos hL hμ]) hc.le
    · have h1 : p ≤ c / (n : ℝ) := by simpa only [max_eq_left hle] using hp.2
      calc p * (n : ℝ) * (L / μ) ≤ c * (L / μ) :=
            mul_le_mul_of_nonneg_right ((le_div_iff₀ hn).1 h1) (div_nonneg hL.le hμ.le)
        _ ≤ c * ((n : ℝ) + L / μ) := mul_le_mul_of_nonneg_left (by linarith) hc.le
  have hmain : (1 + p * (n : ℝ)) * (1 / p + L / μ) ≤ (1 + c⁻¹ + c) * ((n : ℝ) + L / μ) := by
    have hexp : (1 + p * (n : ℝ)) * (1 / p + L / μ) =
        1 / p + (n : ℝ) + L / μ + p * (n : ℝ) * (L / μ) := by
      field_simp [hp_pos.ne']; ring
    rw [hexp]; linarith
  calc (1 + p * (n : ℝ)) * (10 * (1 / p + L / μ) * Real.log (1 / ε))
      = (1 + p * (n : ℝ)) * (1 / p + L / μ) * (10 * Real.log (1 / ε)) := by ring
    _ ≤ (1 + c⁻¹ + c) * ((n : ℝ) + L / μ) * (10 * Real.log (1 / ε)) :=
        mul_le_mul_of_nonneg_right hmain (by positivity)
    _ = 10 * (1 + c⁻¹ + c) * ((n : ℝ) + L / μ) * Real.log (1 / ε) := by ring

/-- Probabilistic component-gradient oracle count for `k` iterations of Algorithm 2
(Corollary 4.6 Eq. (4.24) in `arxiv.tex`): with initial full-gradient
cost `n`, per-step estimator cost `2`, and full-gradient refresh cost `n` whenever
`refresh j ω = true` (probability `p`), the expected cumulative oracle count equals
`n + k * (2 + p * n)`, and at `k = ⌈10 (1 / p + L / μ) log (1 / ε)⌉₊` is bounded by
`3 * n + (p * n + 20 * (1 + c⁻¹ + c) * (n + L / μ) * log (1 / ε))` (`O(n + (n + L / μ) log (1 / ε))`
since `p * n ≤ c * (n + L / μ)` when `L ≥ μ`). -/
theorem plsvrg_expected_oracle_calls {Ω : Type*} {mΩ : MeasurableSpace Ω} {μP : Measure Ω}
    [IsProbabilityMeasure μP] {n : ℕ} [NeZero n] {refresh : ℕ → Ω → Bool} {c μ L p ε : ℝ}
    (hc : 0 < c) (hμ : 0 < μ) (hL : 0 < L) (hμL : μ ≤ L) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hp : p ∈ Set.Icc (min (c / (n : ℝ)) (c * μ / L)) (max (c / (n : ℝ)) (c * μ / L)))
    (href_meas : ∀ j, Measurable (refresh j))
    (href_prob : ∀ j, μP (refresh j ⁻¹' {true}) = ENNReal.ofReal p) :
    let stepCost : ℕ → Ω → ℝ := fun j ω ↦ 2 + if refresh j ω then (n : ℝ) else 0
    (∀ k : ℕ,
      ∫ ω, ((n : ℝ) + ∑ j ∈ Finset.range k, stepCost j ω) ∂μP =
        (n : ℝ) + (k : ℝ) * (2 + p * (n : ℝ))) ∧
    (let k := Nat.ceil (10 * (1 / p + L / μ) * Real.log (1 / ε))
      ∫ ω, ((n : ℝ) + ∑ j ∈ Finset.range k, stepCost j ω) ∂μP ≤
        (3 + c) * (n : ℝ) + 20 * (1 + c⁻¹ + c) * ((n : ℝ) + L / μ) * Real.log (1 / ε)) := by
  dsimp only
  obtain ⟨hp_pos, horacle⟩ := plsvrg_oracle_complexity hc hμ hL hε0 hε1 hp
  let stepCost : ℕ → Ω → ℝ := fun j ω ↦ 2 + if refresh j ω then (n : ℝ) else 0
  have hstep_eq (j : ℕ) : stepCost j =
      (fun _ ↦ (2 : ℝ)) + (refresh j ⁻¹' {true}).indicator (fun _ ↦ (n : ℝ)) := by
    ext ω
    dsimp only [stepCost, Pi.add_apply]
    cases h : refresh j ω <;> simp [h]
  have hstep_int (j : ℕ) : Integrable (stepCost j) μP := by
    rw [hstep_eq j]
    exact (integrable_const 2).add
      ((integrable_const (n : ℝ)).indicator (href_meas j (measurableSet_singleton true)))
  have hstep_exp (j : ℕ) : ∫ ω, stepCost j ω ∂μP = 2 + p * (n : ℝ) := by
    have hpt (ω : Ω) : stepCost j ω =
        2 + (refresh j ⁻¹' {true}).indicator (fun _ ↦ (n : ℝ)) ω :=
      congr_fun (hstep_eq j) ω
    simp_rw [hpt]
    rw [integral_add (integrable_const 2)
        ((integrable_const (n : ℝ)).indicator (href_meas j (measurableSet_singleton true))),
      integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul,
      integral_indicator (href_meas j (measurableSet_singleton true)),
      setIntegral_const, Measure.real, href_prob j, ENNReal.toReal_ofReal hp_pos.le, smul_eq_mul]
  have hexact : ∀ k : ℕ,
      ∫ ω, ((n : ℝ) + ∑ j ∈ Finset.range k, stepCost j ω) ∂μP =
        (n : ℝ) + (k : ℝ) * (2 + p * (n : ℝ)) := by
    intro k
    induction k with
    | zero =>
      simp [Measure.real, measure_univ, ENNReal.toReal_one]
    | succ k ih =>
      have hint : Integrable (fun ω ↦ (n : ℝ) + ∑ j ∈ Finset.range k, stepCost j ω) μP :=
        (integrable_const (n : ℝ)).add (integrable_finsetSum _ fun j _ ↦ hstep_int j)
      simp_rw [Finset.sum_range_succ, ← add_assoc]
      rw [integral_add hint (hstep_int k), ih, hstep_exp k, Nat.cast_add, Nat.cast_one]
      ring
  refine ⟨hexact, ?_⟩
  set T : ℝ := 10 * (1 / p + L / μ) * Real.log (1 / ε)
  set k : ℕ := Nat.ceil T
  rw [hexact k]
  have hT_nn : 0 ≤ T := by
    have := Real.log_nonneg ((one_le_div hε0).2 hε1)
    positivity
  have hk_le : (k : ℝ) ≤ T + 1 := (Nat.ceil_lt_add_one hT_nn).le
  have hpn_le : p * (n : ℝ) ≤ c * (n : ℝ) := by
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hhi : p ≤ max (c / (n : ℝ)) (c * μ / L) := hp.2
    have hmax_le : max (c / (n : ℝ)) (c * μ / L) ≤ max (c / (n : ℝ)) c := by
      refine max_le_max le_rfl ?_
      rw [div_le_iff₀ hL]
      nlinarith
    have hp_bound : p * (n : ℝ) ≤ max (c / (n : ℝ)) c * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (hhi.trans hmax_le) hn_nn
    rcases le_total (c / (n : ℝ)) c with hle | hle
    · rwa [max_eq_right hle] at hp_bound
    · rw [max_eq_left hle, div_mul_cancel₀ c (Nat.cast_ne_zero.2 (NeZero.ne n))] at hp_bound
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 NeZero.one_le
      nlinarith
  have h2pn : 2 + p * (n : ℝ) ≤ 2 * (1 + p * (n : ℝ)) := by
    nlinarith [mul_nonneg hp_pos.le (Nat.cast_nonneg (α := ℝ) n)]
  calc (n : ℝ) + (k : ℝ) * (2 + p * (n : ℝ))
      ≤ (n : ℝ) + (T + 1) * (2 + p * (n : ℝ)) := by
        gcongr
    _ = (n : ℝ) + (2 + p * (n : ℝ)) + T * (2 + p * (n : ℝ)) := by ring
    _ ≤ (n : ℝ) + (2 * (n : ℝ) + c * (n : ℝ)) + 2 * ((1 + p * (n : ℝ)) * T) := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 NeZero.one_le
        nlinarith
    _ ≤ (3 + c) * (n : ℝ) + 20 * (1 + c⁻¹ + c) * ((n : ℝ) + L / μ) * Real.log (1 / ε) := by
        dsimp only [T] at horacle ⊢
        linarith

end OracleComplexity

end Papers.arxiv_2409_16971
