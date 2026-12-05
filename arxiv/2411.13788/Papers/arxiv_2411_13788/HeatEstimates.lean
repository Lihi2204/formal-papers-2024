module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Qian, Beibei Zhang, "Gradient bounds
   and Liouville property for a class of hypoelliptic diffusion via coupling", arXiv:2411.13788,
   https://arxiv.org/abs/2411.13788, DOI: https://doi.org/10.1515/forum-2023-0413. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_13788.FunctionalInequalities

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Wang–Harnack Inequality, Hamilton's Gradient Estimate, and Liouville Property

Section 3 (Theorems 3.3 and 3.6, Proposition 3.4, and Corollary 3.5) of Bin Qian and Beibei Zhang,
*Gradient bounds and Liouville property for a class of hypoelliptic diffusion via coupling*
(`arXiv:2411.13788`, `main.tex`, lines 521–613):

- **Theorem 3.3** (`theorem_3_3_wang_harnack`): Wang–Harnack inequality
  $(P_t f)^\alpha(x) \le \exp(\frac{\alpha}{2(\alpha - 1)} \langle \mathcal{C}^{-1}(t)(y - x),
  y - x \rangle) P_t(f^\alpha)(y)$ for every nonnegative bounded measurable $f$, $t > 0$,
  $\alpha > 1$, and $x, y \in \mathbb{R}^N$.
- **Proposition 3.4 (`\label{Ham3}`, `\eqref{Ham-eq3}`)**
  (`proposition_3_4_hamilton_gradient_estimate`): Hamilton's elliptic gradient estimate
  $\frac{1}{2} \langle \mathcal{C}(t) \nabla \ln u(x, t), \nabla \ln u(x, t) \rangle \le
  \ln(C / u(x, t))$ for every positive bounded classical solution $u$ of $\mathcal{L} u =
  \partial_t u$ with initial datum $0 \le f \le C$.
- **Corollary 3.5** (`corollary_3_5_hamilton_harnack`): power Harnack
  inequality $u^\alpha(x, t) \le u(y, t) C^{\alpha - 1} \exp(\frac{\alpha}{2(\alpha - 1)}
  \langle \mathcal{C}^{-1}(t)(y - x), y - x \rangle)$.
- **Theorem 3.6** (`theorem_3_6_liouville`): Liouville property asserting that
  every positive bounded classical solution of $\mathcal{L} u = 0$ is constant.
- **Joint non-vacuity witnesses** (`nonvacuity_r1_kolmogorov`, `nonvacuity_r2_kolmogorov`):
  concrete non-degenerate intended-domain instantiations ($r = 1$ with $m = (1, 1)$ and $r = 2$
  with $m = (2, 1, 1)$) jointly inhabiting the hypotheses of Sections 2 and 3.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Finset Topology Matrix
open scoped NNReal ENNReal ContDiff BigOperators InnerProductSpace

namespace Papers.arxiv_2411_13788

section HeatEstimates

variable {r : ℕ} {m : Fin (r + 1) → ℕ}
  {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ}
  {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
  {f : KolmogorovSpace m → ℝ}

/-! ### 1. Private Helpers for Wang–Harnack, Hamilton, and Liouville Proofs -/

private lemma integrable_bounded_kolmogorovMeasure_he (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) (t : ℝ)
    {g : KolmogorovSpace m → ℝ} (hg_meas : AEStronglyMeasurable g volume)
    {M : ℝ} (hb : ∀ y, |g y| ≤ M) (x : KolmogorovSpace m) :
    Integrable g (kolmogorovMeasure A₀ B t x) := by
  have := isProbabilityMeasure_kolmogorovMeasure hA₀ hB t x
  by_cases ht : 0 < t
  · have habs : kolmogorovMeasure A₀ B t x ≪ volume := by
      rw [kolmogorovMeasure_of_pos _ _ ht]; exact withDensity_absolutelyContinuous _ _
    exact Integrable.of_bound (hg_meas.mono_ac habs) M
      (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hb y)
  · rw [kolmogorovMeasure_of_nonpos _ _ (not_lt.mp ht)]; exact integrable_dirac (by simp)

private lemma hasDerivAt_kolmogorovDensity_line {t : ℝ} (ht : 0 < t)
    (x y z : KolmogorovSpace m) (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ kolmogorovDensity A₀ B (x + u • (y - x)) t z 0)
      (fderiv ℝ (fun x' ↦ kolmogorovDensity A₀ B x' t z 0) (x + s • (y - x)) (y - x)) s := by
  have hγ : HasDerivAt (fun u : ℝ ↦ x + u • (y - x)) (y - x) s := by
    simpa using (hasDerivAt_id s).smul_const (y - x) |>.const_add x
  have hdiff : DifferentiableAt ℝ (fun x' ↦ kolmogorovDensity A₀ B x' t z 0) (x + s • (y - x)) := by
    rw [funext (fun x' ↦ kolmogorovDensity_eq_gaussDensity_x (A₀ := A₀) (B := B) ht x' z)]
    have hgd := (contDiff_gaussDensity ((kolmogorovExp B t).toEuclideanLin z).ofLp
      (kolmogorovCov A₀ B t)).comp
      (WithLp.linearEquiv 2 ℝ (KolmogorovIndex m → ℝ)).toContinuousLinearEquiv.contDiff
    exact hgd.contDiffAt.differentiableAt (by simp)
  exact hdiff.hasFDerivAt.comp_hasDerivAt s hγ

private lemma hasDerivAt_kolmogorovSemigroup_rpow_line (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {t α : ℝ} (ht : 0 < t) (hα : 1 < α)
    (hf_meas : AEStronglyMeasurable f volume) {δ M : ℝ} (hδ : 0 < δ)
    (hf_lb : ∀ z, δ ≤ f z) (hf_ub : ∀ z, f z ≤ M)
    (x y : KolmogorovSpace m) {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1) :
    let β (s : ℝ) : ℝ := 1 + (α - 1) * s
    let γ (s : ℝ) : KolmogorovSpace m := x + s • (y - x)
    HasDerivAt
      (fun s : ℝ ↦ kolmogorovSemigroup A₀ B t (fun z ↦ (f z) ^ β s) (γ s))
      (⟪gradient (kolmogorovSemigroup A₀ B t (fun z ↦ (f z) ^ β s₀)) (γ s₀), y - x⟫_ℝ +
        (α - 1) * kolmogorovSemigroup A₀ B t
          (fun z ↦ (f z) ^ β s₀ * Real.log (f z)) (γ s₀)) s₀ := by
  intro β γ
  have hf_pos z : 0 < f z := hδ.trans_le (hf_lb z)
  have hM_ge_δ : δ ≤ M := (hf_lb 0).trans (hf_ub 0)
  by_cases hne : Nonempty (KolmogorovIndex m)
  · set ρ : ℝ := min 1 (1 / (‖y - x‖ + 1))
    have hρ_pos : 0 < ρ := lt_min zero_lt_one (div_pos zero_lt_one (by positivity))
    set I : Set ℝ := Set.Ioo (s₀ - ρ) (s₀ + ρ)
    have hI_mem : I ∈ 𝓝 s₀ := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
    have hγ_ball {s : ℝ} (hs : s ∈ I) : γ s ∈ Metric.ball (γ s₀) 1 := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : γ s - γ s₀ = (s - s₀) • (y - x) := by
        dsimp only [γ]; module
      rw [hsub, norm_smul, Real.norm_eq_abs]
      have habs : |s - s₀| < ρ := abs_sub_lt_iff.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hρ_le : ρ ≤ 1 / (‖y - x‖ + 1) := min_le_right _ _
      calc |s - s₀| * ‖y - x‖ ≤ ρ * ‖y - x‖ :=
              mul_le_mul_of_nonneg_right habs.le (norm_nonneg _)
        _ ≤ (1 / (‖y - x‖ + 1)) * ‖y - x‖ :=
              mul_le_mul_of_nonneg_right hρ_le (norm_nonneg _)
        _ < 1 := by
              rw [one_div, inv_mul_lt_iff₀ (by positivity : 0 < ‖y - x‖ + 1)]; linarith
    have hβ_bd {s : ℝ} (hs : s ∈ I) : |β s| ≤ 2 * α := by
      have habs : |s - s₀| ≤ 1 :=
        (abs_sub_lt_iff.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩).le.trans (min_le_left _ _)
      have hs_lo : -1 ≤ s := by linarith [hs₀.1, (abs_le.mp habs).1]
      have hs_hi : s ≤ 2 := by linarith [hs₀.2, (abs_le.mp habs).2]
      dsimp only [β]; rw [abs_le]; constructor <;> nlinarith
    set L : ℝ := max |Real.log δ| |Real.log M|
    have hlog_bd z : |Real.log (f z)| ≤ L := by
      rw [abs_le]
      have h1 : Real.log δ ≤ Real.log (f z) := Real.log_le_log hδ (hf_lb z)
      have h2 : Real.log (f z) ≤ Real.log M := Real.log_le_log (hf_pos z) (hf_ub z)
      exact ⟨by linarith [neg_abs_le (Real.log δ), le_max_left |Real.log δ| |Real.log M|],
        by linarith [le_abs_self (Real.log M), le_max_right |Real.log δ| |Real.log M|]⟩
    have hL_nn : 0 ≤ L := (abs_nonneg _).trans (le_max_left _ _)
    set R : ℝ := Real.exp (2 * α * L)
    have hrpow_bd {s : ℝ} (hs : s ∈ I) z : |(f z) ^ β s| ≤ R := by
      rw [abs_of_pos (Real.rpow_pos_of_pos (hf_pos z) _), Real.rpow_def_of_pos (hf_pos z)]
      refine Real.exp_le_exp.mpr ?_
      calc Real.log (f z) * β s ≤ |Real.log (f z) * β s| := le_abs_self _
        _ = |Real.log (f z)| * |β s| := abs_mul _ _
        _ ≤ L * (2 * α) := mul_le_mul (hlog_bd z) (hβ_bd hs) (abs_nonneg _) hL_nn
        _ = 2 * α * L := by ring
    have hrpow_s₀_bd z : |(f z) ^ β s₀| ≤ R := hrpow_bd ⟨by linarith, by linarith⟩ z
    obtain ⟨K₀, hK₀_nn, hK₀⟩ := exists_uniform_dom_iteratedFDeriv_kolmogorovDensity hA₀ hB
      ht le_rfl (γ s₀) 0 0
    obtain ⟨K₁, hK₁_nn, hK₁⟩ := exists_uniform_dom_iteratedFDeriv_kolmogorovDensity hA₀ hB
      ht le_rfl (γ s₀) 0 1
    let W (z : KolmogorovSpace m) : ℝ :=
      ((1 : ℝ) + ‖z‖ ^ 2) ^ (-(Fintype.card (KolmogorovIndex m) + 1 : ℝ))
    have hK₀_bd {s : ℝ} (hs : s ∈ I) z : |kolmogorovDensity A₀ B (γ s) t z 0| ≤ K₀ * W z := by
      have h0 := hK₀ t ⟨le_rfl, le_rfl⟩ z (γ s) (hγ_ball hs)
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero] at h0
      linarith [abs_nonneg (kolmogorovDensity A₀ B (γ s) t z 0)]
    have hK₁_bd {s : ℝ} (hs : s ∈ I) z :
        ‖fderiv ℝ (fun x' ↦ kolmogorovDensity A₀ B x' t z 0) (γ s)‖ ≤ K₁ * W z := by
      have h1 := hK₁ t ⟨le_rfl, le_rfl⟩ z (γ s) (hγ_ball hs)
      rw [norm_iteratedFDeriv_one, pow_zero] at h1
      linarith [norm_nonneg (fderiv ℝ (fun x' ↦ kolmogorovDensity A₀ B x' t z 0) (γ s))]
    have hR_nn : 0 ≤ R := (Real.exp_pos _).le
    have hg_meas (s : ℝ) : AEStronglyMeasurable (fun z ↦ (f z) ^ β s) volume :=
      (hf_meas.aemeasurable.pow_const (β s)).aestronglyMeasurable
    have hg_log_meas : AEStronglyMeasurable (fun z ↦ (f z) ^ β s₀ * Real.log (f z)) volume :=
      (hg_meas s₀).mul
        (Real.measurable_log.comp_aemeasurable hf_meas.aemeasurable).aestronglyMeasurable
    have hF_meas (s : ℝ) : AEStronglyMeasurable
        (fun z ↦ kolmogorovDensity A₀ B (γ s) t z 0 * (f z) ^ β s) volume :=
      (((continuous_kolmogorovDensity_prod A₀ B ht).comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable).mul (hg_meas s)
    let F (s : ℝ) (z : KolmogorovSpace m) : ℝ := kolmogorovDensity A₀ B (γ s) t z 0 * (f z) ^ β s
    let F' (s : ℝ) (z : KolmogorovSpace m) : ℝ :=
      fderiv ℝ (fun x' ↦ kolmogorovDensity A₀ B x' t z 0) (γ s) (y - x) * (f z) ^ β s +
        kolmogorovDensity A₀ B (γ s) t z 0 * ((α - 1) * Real.log (f z) * (f z) ^ β s)
    have hderiv_pt s (hs : s ∈ I) z : HasDerivAt (fun u ↦ F u z) (F' s z) s := by
      have h1 := hasDerivAt_kolmogorovDensity_line (A₀ := A₀) (B := B) ht x y z s
      have hβ_d : HasDerivAt β (α - 1) s := by
        simpa [β] using ((hasDerivAt_id s).const_mul (α - 1)).const_add 1
      have h2 : HasDerivAt (fun u ↦ (f z) ^ β u) ((α - 1) * Real.log (f z) * (f z) ^ β s) s := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using hβ_d.const_rpow (hf_pos z)
      exact h1.mul h2
    have hfd_meas : AEStronglyMeasurable
        (fun z ↦ fderiv ℝ (fun x' ↦ kolmogorovDensity A₀ B x' t z 0) (γ s₀) (y - x)) volume := by
      have heq : (fun z ↦ fderiv ℝ (fun x' ↦ kolmogorovDensity A₀ B x' t z 0) (γ s₀) (y - x)) =
          fun z ↦ -⟪(kolmogorovCov A₀ B t)⁻¹.toEuclideanLin
              (γ s₀ - (kolmogorovExp B t).toEuclideanLin z), y - x⟫_ℝ *
            kolmogorovDensity A₀ B (γ s₀) t z 0 :=
        funext fun z ↦ fderiv_kolmogorovDensity_apply hA₀ hB ht (γ s₀) z (y - x)
      rw [heq]
      have hd_cont : Continuous (fun z ↦ kolmogorovDensity A₀ B (γ s₀) t z 0) :=
        (continuous_kolmogorovDensity_prod A₀ B ht).comp (continuous_const.prodMk continuous_id)
      have hlin : Continuous (fun z ↦ (kolmogorovCov A₀ B t)⁻¹.toEuclideanLin
          (γ s₀ - (kolmogorovExp B t).toEuclideanLin z)) :=
        (kolmogorovCov A₀ B t)⁻¹.toEuclideanLin.continuous_of_finiteDimensional.comp
          (continuous_const.sub (kolmogorovExp B t).toEuclideanLin.continuous_of_finiteDimensional)
      exact ((hlin.inner continuous_const).neg.mul hd_cont).aestronglyMeasurable
    have hF'_meas : AEStronglyMeasurable (F' s₀) volume := by
      have hd_cont : Continuous (fun z ↦ kolmogorovDensity A₀ B (γ s₀) t z 0) :=
        (continuous_kolmogorovDensity_prod A₀ B ht).comp (continuous_const.prodMk continuous_id)
      refine (hfd_meas.mul (hg_meas s₀)).add (hd_cont.aestronglyMeasurable.mul ?_)
      have hrew : (fun z ↦ (α - 1) * Real.log (f z) * (f z) ^ β s₀) =
          fun z ↦ (α - 1) * ((f z) ^ β s₀ * Real.log (f z)) := funext fun z ↦ by ring
      rw [hrew]; exact hg_log_meas.const_mul (α - 1)
    let C_dom : ℝ := K₁ * ‖y - x‖ * R + K₀ * ((α - 1) * L * R)
    have hF'_bd : ∀ᵐ z ∂volume, ∀ s ∈ I, ‖F' s z‖ ≤ C_dom * W z := ae_of_all _ fun z s hs ↦ by
      rw [Real.norm_eq_abs]
      have h1 : |fderiv ℝ (fun x' ↦ kolmogorovDensity A₀ B x' t z 0) (γ s) (y - x) * (f z) ^ β s| ≤
          K₁ * ‖y - x‖ * R * W z := by
        rw [abs_mul, ← Real.norm_eq_abs (fderiv _ _ _ _)]
        calc ‖fderiv ℝ (fun x' ↦ kolmogorovDensity A₀ B x' t z 0) (γ s) (y - x)‖ * |(f z) ^ β s|
            ≤ (‖fderiv ℝ (fun x' ↦ kolmogorovDensity A₀ B x' t z 0) (γ s)‖ * ‖y - x‖) * R :=
              mul_le_mul (ContinuousLinearMap.le_opNorm _ _) (hrpow_bd hs z) (abs_nonneg _)
                (by positivity)
          _ ≤ (K₁ * W z * ‖y - x‖) * R :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hK₁_bd hs z) (norm_nonneg _))
                hR_nn
          _ = K₁ * ‖y - x‖ * R * W z := by ring
      have h2 : |kolmogorovDensity A₀ B (γ s) t z 0 * ((α - 1) * Real.log (f z) * (f z) ^ β s)| ≤
          K₀ * ((α - 1) * L * R) * W z := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (sub_pos.mpr hα)]
        calc |kolmogorovDensity A₀ B (γ s) t z 0| * ((α - 1) * |Real.log (f z)| * |(f z) ^ β s|)
            ≤ (K₀ * W z) * ((α - 1) * L * R) :=
              mul_le_mul (hK₀_bd hs z)
                (mul_le_mul (mul_le_mul_of_nonneg_left (hlog_bd z) (sub_pos.mpr hα).le)
                  (hrpow_bd hs z) (abs_nonneg _) (by positivity))
                (by positivity) (by positivity)
          _ = K₀ * ((α - 1) * L * R) * W z := by ring
      exact (abs_add_le _ _).trans (by dsimp only [C_dom]; linarith)
    have hW_int : Integrable W volume := integrable_rpow_neg_card_succ (m := m)
    have hF_s₀_int : Integrable (F s₀) volume :=
      (hW_int.const_mul (K₀ * R)).mono' (hF_meas s₀) (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hK₀_bd ⟨by linarith, by linarith⟩ z) (hrpow_s₀_bd z)
          (abs_nonneg _) (by positivity)).trans_eq (by ring))
    have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') hI_mem
      (Eventually.of_forall hF_meas) hF_s₀_int hF'_meas hF'_bd (hW_int.const_mul C_dom)
      (ae_of_all _ fun z s hs ↦ hderiv_pt s hs z)).2
    have hF_eq_P : (fun s ↦ ∫ z, F s z) =
        fun s ↦ kolmogorovSemigroup A₀ B t (fun z ↦ (f z) ^ β s) (γ s) :=
      funext fun s ↦ (kolmogorovSemigroup_eq_integral_density hA₀ hB ht _ (γ s)).symm
    rw [hF_eq_P] at hmain
    let g := fun z ↦ (f z) ^ β s₀
    have hterm1_int : Integrable
        (fun z ↦ fderiv ℝ (fun x' ↦ kolmogorovDensity A₀ B x' t z 0) (γ s₀) (y - x) * g z)
        volume := by
      refine (hW_int.const_mul (K₁ * ‖y - x‖ * R)).mono' (hfd_meas.mul (hg_meas s₀))
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (fderiv _ _ _ _)]
      calc ‖fderiv ℝ (fun x' ↦ kolmogorovDensity A₀ B x' t z 0) (γ s₀) (y - x)‖ * |g z|
          ≤ (‖fderiv ℝ (fun x' ↦ kolmogorovDensity A₀ B x' t z 0) (γ s₀)‖ * ‖y - x‖) * R :=
            mul_le_mul (ContinuousLinearMap.le_opNorm _ _) (hrpow_s₀_bd z) (abs_nonneg _)
              (by positivity)
        _ ≤ (K₁ * W z * ‖y - x‖) * R :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hK₁_bd ⟨by linarith, by linarith⟩ z) (norm_nonneg _))
              hR_nn
        _ = K₁ * ‖y - x‖ * R * W z := by ring
    have hterm2_int : Integrable
        (fun z ↦ kolmogorovDensity A₀ B (γ s₀) t z 0 * ((α - 1) * Real.log (f z) * g z))
        volume := by
      have hd_cont : Continuous (fun z ↦ kolmogorovDensity A₀ B (γ s₀) t z 0) :=
        (continuous_kolmogorovDensity_prod A₀ B ht).comp (continuous_const.prodMk continuous_id)
      have hmeas2 : AEStronglyMeasurable
          (fun z ↦ kolmogorovDensity A₀ B (γ s₀) t z 0 * ((α - 1) * Real.log (f z) * g z))
          volume := by
        simp_rw [show ∀ z, (α - 1) * Real.log (f z) * g z = (α - 1) * (g z * Real.log (f z))
          from fun z ↦ by ring]
        exact hd_cont.aestronglyMeasurable.mul (hg_log_meas.const_mul (α - 1))
      refine (hW_int.const_mul (K₀ * ((α - 1) * L * R))).mono' hmeas2 (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (sub_pos.mpr hα)]
      calc |kolmogorovDensity A₀ B (γ s₀) t z 0| * ((α - 1) * |Real.log (f z)| * |g z|)
          ≤ (K₀ * W z) * ((α - 1) * L * R) :=
            mul_le_mul (hK₀_bd ⟨by linarith, by linarith⟩ z)
              (mul_le_mul (mul_le_mul_of_nonneg_left (hlog_bd z) (sub_pos.mpr hα).le)
                (hrpow_s₀_bd z) (abs_nonneg _) (by positivity))
              (by positivity) (by positivity)
        _ = K₀ * ((α - 1) * L * R) * W z := by ring
    have hterm1_eq :
        ∫ z, fderiv ℝ (fun x' ↦ kolmogorovDensity A₀ B x' t z 0) (γ s₀) (y - x) * g z =
          ⟪gradient (kolmogorovSemigroup A₀ B t g) (γ s₀), y - x⟫_ℝ := by
      have hPg_cd : ContDiff ℝ 1 (kolmogorovSemigroup A₀ B t g) :=
        (contDiff_kolmogorovSemigroup_of_bounded hA₀ hB ht (hg_meas s₀) hR_nn hrpow_s₀_bd).of_le
          (by simp)
      have hγ_d : HasDerivAt γ (y - x) s₀ := by
        simpa [γ] using ((hasDerivAt_id s₀).smul_const (y - x)).const_add x
      have h1 : HasDerivAt (fun u ↦ kolmogorovSemigroup A₀ B t g (γ u))
          ⟪gradient (kolmogorovSemigroup A₀ B t g) (γ s₀), y - x⟫_ℝ s₀ := by
        have hcomp := (hPg_cd.differentiable one_ne_zero (γ s₀)).hasFDerivAt.comp_hasDerivAt
          s₀ hγ_d
        rwa [← InnerProductSpace.toDual_symm_apply, ← gradient] at hcomp
      let G (s : ℝ) (z : KolmogorovSpace m) := kolmogorovDensity A₀ B (γ s) t z 0 * g z
      let G' (s : ℝ) (z : KolmogorovSpace m) :=
        fderiv ℝ (fun x' ↦ kolmogorovDensity A₀ B x' t z 0) (γ s) (y - x) * g z
      have h2 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G) (F' := G') hI_mem
        (Eventually.of_forall fun s ↦
          (((continuous_kolmogorovDensity_prod A₀ B ht).comp
            (continuous_const.prodMk continuous_id)).aestronglyMeasurable).mul (hg_meas s₀))
        hF_s₀_int hterm1_int.aestronglyMeasurable
        (ae_of_all _ fun z s hs ↦ by
          rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (fderiv _ _ _ _)]
          calc ‖fderiv ℝ (fun x' ↦ kolmogorovDensity A₀ B x' t z 0) (γ s) (y - x)‖ * |g z|
              ≤ (‖fderiv ℝ (fun x' ↦ kolmogorovDensity A₀ B x' t z 0) (γ s)‖ * ‖y - x‖) * R :=
                mul_le_mul (ContinuousLinearMap.le_opNorm _ _) (hrpow_s₀_bd z) (abs_nonneg _)
                  (by positivity)
            _ ≤ (K₁ * W z * ‖y - x‖) * R :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (hK₁_bd hs z) (norm_nonneg _)) hR_nn
            _ = K₁ * ‖y - x‖ * R * W z := by ring)
        (hW_int.const_mul (K₁ * ‖y - x‖ * R))
        (ae_of_all _ fun z s _ ↦
          (hasDerivAt_kolmogorovDensity_line (A₀ := A₀) (B := B) ht x y z s).mul_const
            (g z))).2
      have hG_eq : (fun s ↦ ∫ z, G s z) = fun s ↦ kolmogorovSemigroup A₀ B t g (γ s) :=
        funext fun s ↦ (kolmogorovSemigroup_eq_integral_density hA₀ hB ht g (γ s)).symm
      rw [hG_eq] at h2
      exact h2.unique h1
    have hterm2_eq :
        ∫ z, kolmogorovDensity A₀ B (γ s₀) t z 0 * ((α - 1) * Real.log (f z) * g z) =
          (α - 1) * kolmogorovSemigroup A₀ B t (fun z ↦ g z * Real.log (f z)) (γ s₀) := by
      rw [kolmogorovSemigroup_eq_integral_density hA₀ hB ht _ (γ s₀), ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by ring)
    refine hmain.congr_deriv ?_
    dsimp only [F']
    rw [integral_add hterm1_int hterm2_int, hterm1_eq, hterm2_eq]
  · have : Subsingleton (KolmogorovSpace m) :=
      ⟨fun a b ↦ by ext i; exact (not_nonempty_iff.mp hne |>.false i).elim⟩
    have hsub : y - x = 0 := Subsingleton.elim _ _
    have hrew : (fun s ↦ kolmogorovSemigroup A₀ B t (fun z ↦ (f z) ^ β s) (γ s)) =
        fun s ↦ (f 0) ^ β s := funext fun s ↦ by
      rw [kolmogorovSemigroup_eq_const_of_isEmpty hne hA₀ hB]
    rw [hrew, hsub, inner_zero_right, zero_add, kolmogorovSemigroup_eq_const_of_isEmpty hne hA₀ hB]
    have hβ_d : HasDerivAt β (α - 1) s₀ := by
      simpa [β] using ((hasDerivAt_id s₀).const_mul (α - 1)).const_add 1
    simpa [mul_comm, mul_left_comm, mul_assoc] using hβ_d.const_rpow (hf_pos 0)

private lemma wang_harnack_of_pos_lower_bound (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {t α : ℝ} (ht : 0 < t) (hα : 1 < α)
    (hf_meas : AEStronglyMeasurable f volume) {δ M : ℝ} (hδ : 0 < δ)
    (hf_lb : ∀ z, δ ≤ f z) (hf_ub : ∀ z, f z ≤ M) (x y : KolmogorovSpace m) :
    (kolmogorovSemigroup A₀ B t f x) ^ α ≤
      Real.exp (α / (2 * (α - 1)) *
        ⟪(kolmogorovCov A₀ B t)⁻¹.toEuclideanLin (y - x), y - x⟫_ℝ) *
        kolmogorovSemigroup A₀ B t (fun z ↦ (f z) ^ α) y := by
  let β (s : ℝ) : ℝ := 1 + (α - 1) * s
  let γ (s : ℝ) : KolmogorovSpace m := x + s • (y - x)
  let P (s : ℝ) : ℝ := kolmogorovSemigroup A₀ B t (fun z ↦ (f z) ^ β s) (γ s)
  let φ (s : ℝ) : ℝ := α / β s * Real.log (P s)
  let Q : ℝ := ⟪(kolmogorovCov A₀ B t)⁻¹.toEuclideanLin (y - x), y - x⟫_ℝ
  have hα_pos : 0 < α := by linarith
  have hα1_pos : 0 < α - 1 := sub_pos.mpr hα
  have hβ_pos {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : 0 < β s := by
    dsimp only [β]; nlinarith [hs.1]
  have hf_pos z : 0 < f z := hδ.trans_le (hf_lb z)
  have hP_pos {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : 0 < P s := by
    have hβ_nn : 0 ≤ β s := (hβ_pos hs).le
    have hbd z : |(f z) ^ β s| ≤ max (δ ^ β s) (M ^ β s) := by
      rw [abs_of_pos (Real.rpow_pos_of_pos (hf_pos z) _)]
      exact (Real.rpow_le_rpow (hf_pos z).le (hf_ub z) hβ_nn).trans (le_max_right _ _)
    exact kolmogorovSemigroup_pos hA₀ hB
      (integrable_bounded_kolmogorovMeasure_he hA₀ hB t
        (hf_meas.aemeasurable.pow_const (β s)).aestronglyMeasurable hbd (γ s))
      fun z ↦ Real.rpow_pos_of_pos (hf_pos z) _
  have hφ_deriv (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      ∃ d : ℝ, HasDerivAt φ d s ∧ -(α / (2 * (α - 1)) * Q) ≤ d := by
    have hPs_pos : 0 < P s := hP_pos hs
    have hβs_pos : 0 < β s := hβ_pos hs
    have hP_d := hasDerivAt_kolmogorovSemigroup_rpow_line hA₀ hB ht hα hf_meas hδ hf_lb hf_ub x y hs
    have hlogP_d : HasDerivAt (fun u ↦ Real.log (P u))
        ((⟪gradient (kolmogorovSemigroup A₀ B t (fun z ↦ (f z) ^ β s)) (γ s), y - x⟫_ℝ +
          (α - 1) * kolmogorovSemigroup A₀ B t
            (fun z ↦ (f z) ^ β s * Real.log (f z)) (γ s)) / P s) s :=
      hP_d.log hPs_pos.ne'
    have hβ_d : HasDerivAt β (α - 1) s := by
      simpa [β] using ((hasDerivAt_id s).const_mul (α - 1)).const_add 1
    have hcoef_d : HasDerivAt (fun u ↦ α / β u) (-(α * (α - 1)) / (β s) ^ 2) s := by
      have h : HasDerivAt (fun u ↦ α / β u) ((0 * β s - α * (α - 1)) / (β s) ^ 2) s :=
        (hasDerivAt_const s α).div hβ_d hβs_pos.ne'
      exact h.congr_deriv (by ring)
    refine ⟨-(α * (α - 1)) / (β s) ^ 2 * Real.log (P s) +
      α / β s * ((⟪gradient (kolmogorovSemigroup A₀ B t (fun z ↦ (f z) ^ β s)) (γ s), y - x⟫_ℝ +
        (α - 1) * kolmogorovSemigroup A₀ B t
          (fun z ↦ (f z) ^ β s * Real.log (f z)) (γ s)) / P s),
      hcoef_d.mul hlogP_d, ?_⟩
    -- Apply reverse LSI (`theorem_3_2_logSobolev_reverse`) to `g := fun z ↦ (f z) ^ β s`
    let g := fun z ↦ (f z) ^ β s
    have hg_meas : AEStronglyMeasurable g volume :=
      (hf_meas.aemeasurable.pow_const (β s)).aestronglyMeasurable
    have hg_pos z : 0 < g z := Real.rpow_pos_of_pos (hf_pos z) _
    have hg_ub z : g z ≤ M ^ β s :=
      Real.rpow_le_rpow (hf_pos z).le (hf_ub z) hβs_pos.le
    have hrlsi := theorem_3_2_logSobolev_reverse hA₀ hB ht hg_meas hg_pos hg_ub (γ s)
    have hP_glogg : kolmogorovSemigroup A₀ B t (fun z ↦ g z * Real.log (g z)) (γ s) =
        β s * kolmogorovSemigroup A₀ B t (fun z ↦ g z * Real.log (f z)) (γ s) := by
      have hrew : (fun z ↦ g z * Real.log (g z)) = fun z ↦ β s * (g z * Real.log (f z)) :=
        funext fun z ↦ by dsimp only [g]; rw [Real.log_rpow (hf_pos z)]; ring
      rw [hrew, kolmogorovSemigroup_const_mul]
    rw [hP_glogg] at hrlsi
    have hP_cd : ContDiff ℝ 1 (kolmogorovSemigroup A₀ B t g) :=
      (contDiff_kolmogorovSemigroup_of_bounded hA₀ hB ht hg_meas
        (Real.rpow_nonneg (hδ.le.trans ((hf_lb 0).trans (hf_ub 0))) _)
        (fun z ↦ by rw [abs_of_pos (hg_pos z)]; exact hg_ub z)).of_le (by simp)
    have hgrad_log :
        gradient (fun z ↦ Real.log (kolmogorovSemigroup A₀ B t g z)) (γ s) =
          (P s)⁻¹ • gradient (kolmogorovSemigroup A₀ B t g) (γ s) := by
      have hlog : HasFDerivAt (fun z ↦ Real.log (kolmogorovSemigroup A₀ B t g z))
          ((P s)⁻¹ • fderiv ℝ (kolmogorovSemigroup A₀ B t g) (γ s)) (γ s) :=
        (Real.hasDerivAt_log hPs_pos.ne').comp_hasFDerivAt (γ s)
          (hP_cd.differentiable one_ne_zero (γ s)).hasFDerivAt
      rw [gradient, hlog.fderiv, map_smul, ← gradient]
    set v_lg := gradient (fun z ↦ Real.log (kolmogorovSemigroup A₀ B t g z)) (γ s)
    have hinner_eq :
        ⟪gradient (kolmogorovSemigroup A₀ B t g) (γ s), y - x⟫_ℝ / P s =
          ⟪v_lg, y - x⟫_ℝ := by
      rw [hgrad_log, real_inner_smul_left, inv_mul_eq_div]
    have hC_pd := posDef_kolmogorovCov hA₀ hB ht
    have hcs := abs_inner_le_sqrt_posDef_mul_sqrt_inv hC_pd v_lg (y - x)
    have hinner_ge :
        -(Real.sqrt ⟪(kolmogorovCov A₀ B t).toEuclideanLin v_lg, v_lg⟫_ℝ * Real.sqrt Q) ≤
          ⟪v_lg, y - x⟫_ℝ := (abs_le.mp hcs).1
    have hEnt_ge :
        (1 / 2 : ℝ) * ⟪(kolmogorovCov A₀ B t).toEuclideanLin v_lg, v_lg⟫_ℝ ≤
          (β s * kolmogorovSemigroup A₀ B t (fun z ↦ g z * Real.log (f z)) (γ s) -
            P s * Real.log (P s)) / P s := by
      rw [le_div_iff₀ hPs_pos]; linarith
    have hC_nn : 0 ≤ ⟪(kolmogorovCov A₀ B t).toEuclideanLin v_lg, v_lg⟫_ℝ := by
      simpa [PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, mul_comm] using
        hC_pd.posSemidef.dotProduct_mulVec_nonneg v_lg.ofLp
    have hQ_nn : 0 ≤ Q := by
      simpa [Q, PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, mul_comm] using
        hC_pd.inv.posSemidef.dotProduct_mulVec_nonneg (y - x).ofLp
    set U := Real.sqrt ⟪(kolmogorovCov A₀ B t).toEuclideanLin v_lg, v_lg⟫_ℝ
    set V := Real.sqrt Q
    have hU2 : U ^ 2 = ⟪(kolmogorovCov A₀ B t).toEuclideanLin v_lg, v_lg⟫_ℝ := Real.sq_sqrt hC_nn
    have hV2 : V ^ 2 = Q := Real.sq_sqrt hQ_nn
    have hrew_d :
        -(α * (α - 1)) / (β s) ^ 2 * Real.log (P s) +
          α / β s * ((⟪gradient (kolmogorovSemigroup A₀ B t g) (γ s), y - x⟫_ℝ +
            (α - 1) * kolmogorovSemigroup A₀ B t (fun z ↦ g z * Real.log (f z)) (γ s)) / P s) =
          α * (α - 1) / (β s) ^ 2 *
            ((β s * kolmogorovSemigroup A₀ B t (fun z ↦ g z * Real.log (f z)) (γ s) -
              P s * Real.log (P s)) / P s) +
          α / β s * (⟪gradient (kolmogorovSemigroup A₀ B t g) (γ s), y - x⟫_ℝ / P s) := by
      field_simp [hPs_pos.ne', hβs_pos.ne']; ring
    rw [hrew_d, hinner_eq]
    have hstep1 :
        α * (α - 1) / (β s) ^ 2 * ((1 / 2 : ℝ) * U ^ 2) + α / β s * (-(U * V)) ≤
          α * (α - 1) / (β s) ^ 2 *
            ((β s * kolmogorovSemigroup A₀ B t (fun z ↦ g z * Real.log (f z)) (γ s) -
              P s * Real.log (P s)) / P s) +
          α / β s * ⟪v_lg, y - x⟫_ℝ := by
      rw [hU2]
      exact add_le_add (mul_le_mul_of_nonneg_left hEnt_ge (by positivity))
        (mul_le_mul_of_nonneg_left hinner_ge (by positivity))
    have hquad :
        -(α / (2 * (α - 1)) * V ^ 2) ≤
          α * (α - 1) / (β s) ^ 2 * ((1 / 2 : ℝ) * U ^ 2) + α / β s * (-(U * V)) := by
      have hsq_nn : 0 ≤ α / (2 * (α - 1)) * ((α - 1) / β s * U - V) ^ 2 := by positivity
      have hid : α * (α - 1) / (β s) ^ 2 * ((1 / 2 : ℝ) * U ^ 2) + α / β s * (-(U * V)) +
          α / (2 * (α - 1)) * V ^ 2 =
          α / (2 * (α - 1)) * ((α - 1) / β s * U - V) ^ 2 := by
        field_simp [hα1_pos.ne', hβs_pos.ne']; ring
      linarith
    rw [hV2] at hquad
    exact hquad.trans hstep1
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) := fun s hs ↦
    (hφ_deriv s hs).choose_spec.1.continuousAt.continuousWithinAt
  have hφ_diff : DifferentiableOn ℝ φ (interior (Set.Icc (0 : ℝ) 1)) := fun s hs ↦
    (hφ_deriv s (interior_subset hs)).choose_spec.1.differentiableAt.differentiableWithinAt
  have hφ_ge : ∀ s ∈ interior (Set.Icc (0 : ℝ) 1), -(α / (2 * (α - 1)) * Q) ≤ deriv φ s := by
    intro s hs
    obtain ⟨d, hd, hge⟩ := hφ_deriv s (interior_subset hs)
    rwa [hd.deriv]
  have hmvt := (convex_Icc (0 : ℝ) 1).mul_sub_le_image_sub_of_le_deriv hφ_cont hφ_diff hφ_ge
    (0 : ℝ) ⟨le_rfl, zero_le_one⟩ (1 : ℝ) ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hφ0 : φ 0 = α * Real.log (kolmogorovSemigroup A₀ B t f x) := by
    dsimp only [φ, P, β, γ]
    simp only [mul_zero, add_zero, div_one, zero_smul, Real.rpow_one]
  have hφ1 : φ 1 = Real.log (kolmogorovSemigroup A₀ B t (fun z ↦ (f z) ^ α) y) := by
    dsimp only [φ, P, β, γ]
    have hβ1 : 1 + (α - 1) * 1 = α := by ring
    have hγ1 : x + (1 : ℝ) • (y - x) = y := by simp
    rw [hβ1, hγ1, div_self hα_pos.ne', one_mul]
  rw [hφ0, hφ1, sub_zero, mul_one] at hmvt
  have hP0_pos : 0 < kolmogorovSemigroup A₀ B t f x := by
    have := hP_pos (s := 0) ⟨le_rfl, zero_le_one⟩
    simpa [P, β, γ] using this
  have hP1_pos : 0 < kolmogorovSemigroup A₀ B t (fun z ↦ (f z) ^ α) y := by
    have := hP_pos (s := 1) ⟨zero_le_one, le_rfl⟩
    have hβ1 : 1 + (α - 1) * 1 = α := by ring
    have hγ1 : x + (1 : ℝ) • (y - x) = y := by simp
    simpa [P, β, γ, hβ1, hγ1] using this
  have hexp := Real.exp_le_exp.mpr (show α * Real.log (kolmogorovSemigroup A₀ B t f x) ≤
      α / (2 * (α - 1)) * Q + Real.log (kolmogorovSemigroup A₀ B t (fun z ↦ (f z) ^ α) y) by
    linarith)
  rw [Real.exp_add, Real.exp_log hP1_pos, mul_comm α, ← Real.rpow_def_of_pos hP0_pos] at hexp
  exact hexp

/-! ### 2. Theorem 3.3 (`\label{thm-Wang-3}`, `main.tex` lines 521–549) -/

/-- **Theorem 3.3 (Wang–Harnack inequality)** (`thm-Wang-3`, `main.tex` lines 521–529):
for every nonnegative bounded measurable function $f$, $t > 0$, $\alpha > 1$, and
$x, y \in \mathbb{R}^N$,
$(P_t f(x))^\alpha \le \exp(\frac{\alpha}{2(\alpha - 1)} \langle \mathcal{C}^{-1}(t)(y - x),
y - x \rangle) P_t(f^\alpha)(y)$. -/
theorem theorem_3_3_wang_harnack (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {t α : ℝ} (ht : 0 < t) (hα : 1 < α)
    (hf_meas : AEStronglyMeasurable f volume) (hf_nn : ∀ z, 0 ≤ f z)
    {M : ℝ} (hf_ub : ∀ z, f z ≤ M) (x y : KolmogorovSpace m) :
    (kolmogorovSemigroup A₀ B t f x) ^ α ≤
      Real.exp (α / (2 * (α - 1)) *
        ⟪(kolmogorovCov A₀ B t)⁻¹.toEuclideanLin (y - x), y - x⟫_ℝ) *
        kolmogorovSemigroup A₀ B t (fun z ↦ (f z) ^ α) y := by
  have hα_pos : 0 < α := by linarith
  have hM_nn : 0 ≤ M := (hf_nn 0).trans (hf_ub 0)
  have hf_abs z : |f z| ≤ M := by rw [abs_of_nonneg (hf_nn z)]; exact hf_ub z
  let δ (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hδ_pos n : 0 < δ n := div_pos zero_lt_one (by positivity)
  have hδ_le1 n : δ n ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hδ_tend : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  let fn (n : ℕ) (z : KolmogorovSpace m) : ℝ := f z + δ n
  have hP_lhs_tend : Tendsto (fun n ↦ (kolmogorovSemigroup A₀ B t (fn n) x) ^ α) atTop
      (𝓝 ((kolmogorovSemigroup A₀ B t f x) ^ α)) := by
    have hfn_eq n : kolmogorovSemigroup A₀ B t (fn n) x = kolmogorovSemigroup A₀ B t f x + δ n := by
      have := isProbabilityMeasure_kolmogorovMeasure hA₀ hB t x
      dsimp only [fn]
      rw [kolmogorovSemigroup_add (A₀ := A₀) (B := B)
          (integrable_bounded_kolmogorovMeasure_he hA₀ hB t hf_meas hf_abs x) (integrable_const _),
        kolmogorovSemigroup_const hA₀ hB]
    simp_rw [hfn_eq]
    have h_add : Tendsto (fun n ↦ kolmogorovSemigroup A₀ B t f x + δ n) atTop
        (𝓝 (kolmogorovSemigroup A₀ B t f x)) := by
      simpa only [add_zero] using tendsto_const_nhds.add hδ_tend
    exact (Real.continuous_rpow_const hα_pos.le).continuousAt.tendsto.comp h_add
  have hP_rhs_tend : Tendsto (fun n ↦ kolmogorovSemigroup A₀ B t (fun z ↦ (fn n z) ^ α) y) atTop
      (𝓝 (kolmogorovSemigroup A₀ B t (fun z ↦ (f z) ^ α) y)) := by
    have := isProbabilityMeasure_kolmogorovMeasure hA₀ hB t y
    have habs : kolmogorovMeasure A₀ B t y ≪ volume := by
      rw [kolmogorovMeasure_of_pos _ _ ht]; exact withDensity_absolutelyContinuous _ _
    simp_rw [kolmogorovSemigroup_apply]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (M + 1) ^ α)
      (fun n ↦ (((hf_meas.add aestronglyMeasurable_const).mono_ac habs).aemeasurable.pow_const
        α).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ ae_of_all _ fun z ↦ ?_)
      (ae_of_all _ fun z ↦ (Real.continuous_rpow_const hα_pos.le).continuousAt.tendsto.comp
        (by simpa [fn] using tendsto_const_nhds.add hδ_tend))
    rw [Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by dsimp [fn]; linarith [hf_nn z, hδ_pos n]) _)]
    exact Real.rpow_le_rpow (by dsimp [fn]; linarith [hf_nn z, hδ_pos n])
      (by dsimp [fn]; linarith [hf_ub z, hδ_le1 n]) hα_pos.le
  exact le_of_tendsto_of_tendsto hP_lhs_tend (tendsto_const_nhds.mul hP_rhs_tend)
    (Eventually.of_forall fun n ↦ wang_harnack_of_pos_lower_bound hA₀ hB ht hα
      (hf_meas.add aestronglyMeasurable_const) (hδ_pos n)
      (fun z ↦ by dsimp [fn]; linarith [hf_nn z])
      (M := M + δ n) (fun z ↦ by dsimp [fn]; linarith [hf_ub z]) x y)

/-! ### 3. Proposition 3.4 (`\label{Ham3}`, `\eqref{Ham-eq3}`, `main.tex` lines 553–564) -/

/-- **Proposition 3.4 (Hamilton's elliptic gradient estimate)** (`Ham3`, `\eqref{Ham-eq3}`,
`main.tex` lines 553–564): for every positive bounded classical solution $u$ to the hypoelliptic
heat equation $\mathcal{L} u = \partial_t u$ with initial datum $0 \le f \le C$, and every $t > 0$,
$x \in \mathbb{R}^N$,
$\frac{1}{2} \langle \mathcal{C}(t) \nabla \ln u(x, t), \nabla \ln u(x, t) \rangle \le
\ln(C / u(x, t))$. -/
theorem proposition_3_4_hamilton_gradient_estimate (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ)
    {u : KolmogorovSpace m → ℝ → ℝ} {f : KolmogorovSpace m → ℝ}
    (hu : IsKolmogorovHeatSolution A₀ B u f)
    (hf_nn : ∀ y, 0 ≤ f y) {C : ℝ} (hf_ub : ∀ y, f y ≤ C)
    (hu_pos : ∀ x, ∀ t > 0, 0 < u x t)
    (hub : ∃ M, ∀ x, ∀ t ≥ 0, |u x t| ≤ M)
    (x : KolmogorovSpace m) {t : ℝ} (ht : 0 < t) :
    (1 / 2 : ℝ) * ⟪(kolmogorovCov A₀ B t).toEuclideanLin
          (gradient (fun y ↦ Real.log (u y t)) x),
        gradient (fun y ↦ Real.log (u y t)) x⟫_ℝ ≤
      Real.log (C / u x t) := by
  have hu_eq := eq_kolmogorovSemigroup_of_isKolmogorovHeatSolution hA₀ hB hu hub
  have hf_cont : Continuous f := by
    rw [show f = (fun p : KolmogorovSpace m × ℝ ↦ u p.1 p.2) ∘ fun y ↦ (y, (0 : ℝ)) from
      funext fun y ↦ (hu.initial y).symm]
    exact hu.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
      fun _ ↦ ⟨trivial, le_rfl⟩
  have hC_nn : 0 ≤ C := (hf_nn 0).trans (hf_ub 0)
  have hf_abs y : |f y| ≤ C := by rw [abs_of_nonneg (hf_nn y)]; exact hf_ub y
  have hP_eq : (fun y ↦ u y t) = kolmogorovSemigroup A₀ B t f := funext fun y ↦ hu_eq y t ht.le
  have huxt_pos : 0 < u x t := hu_pos x t ht
  have hPtf_pos : 0 < kolmogorovSemigroup A₀ B t f x := by rwa [← hu_eq x t ht.le]
  have hC_pos : 0 < C := by
    have := isProbabilityMeasure_kolmogorovMeasure hA₀ hB t x
    have hle : kolmogorovSemigroup A₀ B t f x ≤ C := by
      rw [← kolmogorovSemigroup_const hA₀ hB t C x]
      exact kolmogorovSemigroup_mono (A₀ := A₀) (B := B)
        (integrable_bounded_kolmogorovMeasure_he hA₀ hB t hf_cont.aestronglyMeasurable hf_abs x)
        (integrable_const C) hf_ub
    exact hPtf_pos.trans_le hle
  have hrlsi := theorem_3_2_logSobolev_reverse_of_nonneg hA₀ hB ht hf_cont.aestronglyMeasurable
    hf_nn hf_ub hPtf_pos
  rw [← hP_eq] at hrlsi
  have hflog_le : ∀ y, f y * Real.log (f y) ≤ f y * Real.log C := fun y ↦ by
    rcases eq_or_lt_of_le (hf_nn y) with h0 | hpos
    · rw [← h0, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos (hf_ub y)) hpos.le
  obtain ⟨B_ml, hB_ml⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Real.continuous_mul_log.continuousOn (s := Set.Icc (0 : ℝ) C))
  have hflog_int : Integrable (fun y ↦ f y * Real.log (f y)) (kolmogorovMeasure A₀ B t x) :=
    integrable_bounded_kolmogorovMeasure_he hA₀ hB t
      (Real.continuous_mul_log.comp hf_cont).aestronglyMeasurable (M := max 0 B_ml)
      (fun y ↦ Real.norm_eq_abs _ ▸
        (hB_ml (f y) ⟨hf_nn y, hf_ub y⟩).trans (le_max_right 0 B_ml)) x
  have hfC_int : Integrable (fun y ↦ f y * Real.log C) (kolmogorovMeasure A₀ B t x) :=
    (integrable_bounded_kolmogorovMeasure_he hA₀ hB t hf_cont.aestronglyMeasurable
      hf_abs x).mul_const (Real.log C)
  have hmono : kolmogorovSemigroup A₀ B t (fun y ↦ f y * Real.log (f y)) x ≤
      u x t * Real.log C := by
    have h1 := kolmogorovSemigroup_mono (A₀ := A₀) (B := B) hflog_int hfC_int hflog_le
    have h2 : kolmogorovSemigroup A₀ B t (fun y ↦ f y * Real.log C) x =
        Real.log C * kolmogorovSemigroup A₀ B t f x := by
      have hrew : (fun y ↦ f y * Real.log C) = fun y ↦ Real.log C * f y :=
        funext fun y ↦ mul_comm _ _
      rw [hrew, kolmogorovSemigroup_const_mul]
    rw [h2, ← hu_eq x t ht.le, mul_comm] at h1
    exact h1
  have hcomb : u x t * ((1 / 2 : ℝ) * ⟪(kolmogorovCov A₀ B t).toEuclideanLin
        (gradient (fun y ↦ Real.log (u y t)) x),
      gradient (fun y ↦ Real.log (u y t)) x⟫_ℝ) ≤
      u x t * (Real.log C - Real.log (u x t)) := by
    linarith
  have hdiv := le_of_mul_le_mul_left hcomb huxt_pos
  rwa [← Real.log_div hC_pos.ne' huxt_pos.ne'] at hdiv

/-! ### 4. Corollary 3.5 (`\label{harn-ham3}`, `main.tex` lines 566–588) -/

/-- **Corollary 3.5 (Hamilton's power Harnack inequality)** (`harn-ham3`, `main.tex` lines 566–588):
under the hypotheses of Proposition 3.4, for all $t > 0$, $\alpha > 1$, and
$x, y \in \mathbb{R}^N$,
$u^\alpha(x, t) \le u(y, t) C^{\alpha - 1} \exp(\frac{\alpha}{2(\alpha - 1)}
\langle \mathcal{C}^{-1}(t)(y - x), y - x \rangle)$. -/
theorem corollary_3_5_hamilton_harnack (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ)
    {u : KolmogorovSpace m → ℝ → ℝ} {f : KolmogorovSpace m → ℝ}
    (hu : IsKolmogorovHeatSolution A₀ B u f)
    (hf_nn : ∀ y, 0 ≤ f y) {C : ℝ} (hf_ub : ∀ y, f y ≤ C)
    (hu_pos : ∀ x, ∀ t > 0, 0 < u x t)
    (hub : ∃ M, ∀ x, ∀ t ≥ 0, |u x t| ≤ M)
    {t α : ℝ} (ht : 0 < t) (hα : 1 < α) (x y : KolmogorovSpace m) :
    (u x t) ^ α ≤
      u y t * C ^ (α - 1) *
        Real.exp (α / (2 * (α - 1)) *
          ⟪(kolmogorovCov A₀ B t)⁻¹.toEuclideanLin (y - x), y - x⟫_ℝ) := by
  have hu_eq := eq_kolmogorovSemigroup_of_isKolmogorovHeatSolution hA₀ hB hu hub
  have hf_cont : Continuous f := by
    rw [show f = (fun p : KolmogorovSpace m × ℝ ↦ u p.1 p.2) ∘ fun z ↦ (z, (0 : ℝ)) from
      funext fun z ↦ (hu.initial z).symm]
    exact hu.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
      fun _ ↦ ⟨trivial, le_rfl⟩
  have hC_nn : 0 ≤ C := (hf_nn 0).trans (hf_ub 0)
  have hf_abs z : |f z| ≤ C := by rw [abs_of_nonneg (hf_nn z)]; exact hf_ub z
  have hu_le_C z : u z t ≤ C := by
    have := isProbabilityMeasure_kolmogorovMeasure hA₀ hB t z
    rw [hu_eq z t ht.le, ← kolmogorovSemigroup_const hA₀ hB t C z]
    exact kolmogorovSemigroup_mono (A₀ := A₀) (B := B)
      (integrable_bounded_kolmogorovMeasure_he hA₀ hB t hf_cont.aestronglyMeasurable hf_abs z)
      (integrable_const C) hf_ub
  have hC_pd := posDef_kolmogorovCov hA₀ hB ht
  let Q : ℝ := ⟪(kolmogorovCov A₀ B t)⁻¹.toEuclideanLin (y - x), y - x⟫_ℝ
  have hQ_nn : 0 ≤ Q := by
    simpa [Q, PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, mul_comm] using
      hC_pd.inv.posSemidef.dotProduct_mulVec_nonneg (y - x).ofLp
  have hstep {ε : ℝ} (hε : 0 < ε) :
      (u x t) ^ α ≤
        u y t * (C + ε) ^ (α - 1) * Real.exp (α / (2 * (α - 1)) * Q) := by
    set C' : ℝ := C + ε
    have hC'_pos : 0 < C' := by linarith
    have hf_ub' z : f z ≤ C' := (hf_ub z).trans (by linarith)
    have hu_lt z : u z t < C' := (hu_le_C z).trans_lt (by linarith)
    have hlog_pos z : 0 < Real.log (C' / u z t) :=
      Real.log_pos ((one_lt_div (hu_pos z t ht)).mpr (hu_lt z))
    let γ (s : ℝ) : KolmogorovSpace m := x + s • (y - x)
    let ψ (s : ℝ) : ℝ := Real.sqrt (Real.log (C' / u (γ s) t))
    have hψ_deriv (s : ℝ) :
        ∃ d : ℝ, HasDerivAt ψ d s ∧ d ≤ Real.sqrt Q / Real.sqrt 2 := by
      have hγ_d : HasDerivAt γ (y - x) s := by
        simpa [γ] using ((hasDerivAt_id s).smul_const (y - x)).const_add x
      have hu_cd : ContDiff ℝ 1 (fun z ↦ u z t) := (hu.contDiff_space t ht).of_le one_le_two
      have hlog_u_d : HasDerivAt (fun s' ↦ Real.log (u (γ s') t))
          ⟪gradient (fun z ↦ Real.log (u z t)) (γ s), y - x⟫_ℝ s := by
        have h1 : DifferentiableAt ℝ (fun z ↦ Real.log (u z t)) (γ s) :=
          (hu_cd.differentiable one_ne_zero (γ s)).log (hu_pos (γ s) t ht).ne'
        have hcomp := h1.hasFDerivAt.comp_hasDerivAt s hγ_d
        rwa [← InnerProductSpace.toDual_symm_apply, ← gradient] at hcomp
      have hinner_d : HasDerivAt (fun s' ↦ Real.log (C' / u (γ s') t))
          (-⟪gradient (fun z ↦ Real.log (u z t)) (γ s), y - x⟫_ℝ) s := by
        have hrew : (fun s' ↦ Real.log (C' / u (γ s') t)) =
            fun s' ↦ Real.log C' - Real.log (u (γ s') t) := funext fun s' ↦
          Real.log_div hC'_pos.ne' (hu_pos (γ s') t ht).ne'
        rw [hrew]
        have h : HasDerivAt (fun s' ↦ Real.log C' - Real.log (u (γ s') t))
            (0 - ⟪gradient (fun z ↦ Real.log (u z t)) (γ s), y - x⟫_ℝ) s :=
          (hasDerivAt_const s (Real.log C')).sub hlog_u_d
        exact h.congr_deriv (zero_sub _)
      have hψ_d : HasDerivAt ψ
          (-⟪gradient (fun z ↦ Real.log (u z t)) (γ s), y - x⟫_ℝ /
            (2 * Real.sqrt (Real.log (C' / u (γ s) t)))) s :=
        HasDerivAt.sqrt hinner_d (hlog_pos (γ s)).ne'
      refine ⟨_, hψ_d, ?_⟩
      set v := gradient (fun z ↦ Real.log (u z t)) (γ s)
      have hham := proposition_3_4_hamilton_gradient_estimate hA₀ hB hu hf_nn hf_ub' hu_pos hub
        (γ s) ht
      have hcs := abs_inner_le_sqrt_posDef_mul_sqrt_inv hC_pd v (y - x)
      have hneg_le : -⟪v, y - x⟫_ℝ ≤
          Real.sqrt ⟪(kolmogorovCov A₀ B t).toEuclideanLin v, v⟫_ℝ * Real.sqrt Q :=
        (neg_le_abs _).trans hcs
      have hsqrt_ham : Real.sqrt ⟪(kolmogorovCov A₀ B t).toEuclideanLin v, v⟫_ℝ ≤
          Real.sqrt 2 * Real.sqrt (Real.log (C' / u (γ s) t)) := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by linarith)
      have hden_pos : 0 < 2 * Real.sqrt (Real.log (C' / u (γ s) t)) :=
        mul_pos two_pos (Real.sqrt_pos.mpr (hlog_pos (γ s)))
      rw [div_le_div_iff₀ hden_pos (Real.sqrt_pos.mpr two_pos)]
      have h2eq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc -⟪v, y - x⟫_ℝ * Real.sqrt 2
          ≤ (Real.sqrt ⟪(kolmogorovCov A₀ B t).toEuclideanLin v, v⟫_ℝ * Real.sqrt Q) *
              Real.sqrt 2 := mul_le_mul_of_nonneg_right hneg_le (Real.sqrt_nonneg _)
        _ ≤ (Real.sqrt 2 * Real.sqrt (Real.log (C' / u (γ s) t)) * Real.sqrt Q) *
              Real.sqrt 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsqrt_ham (Real.sqrt_nonneg _))
              (Real.sqrt_nonneg _)
        _ = (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt (Real.log (C' / u (γ s) t)) *
              Real.sqrt Q := by ring
        _ = Real.sqrt Q * (2 * Real.sqrt (Real.log (C' / u (γ s) t))) := by rw [h2eq]; ring
    have hψ_diff : Differentiable ℝ ψ := fun s ↦ (hψ_deriv s).choose_spec.1.differentiableAt
    have hψ_le : ∀ s, deriv ψ s ≤ Real.sqrt Q / Real.sqrt 2 := fun s ↦ by
      obtain ⟨d, hd, hle⟩ := hψ_deriv s; rwa [hd.deriv]
    have hmvt := image_sub_le_mul_sub_of_deriv_le hψ_diff hψ_le zero_le_one
    have hγ0 : γ 0 = x := by simp [γ]
    have hγ1 : γ 1 = y := by simp [γ]
    dsimp only [ψ] at hmvt
    rw [hγ0, hγ1, sub_zero, mul_one] at hmvt
    set a := Real.sqrt (Real.log (C' / u x t))
    set b := Real.sqrt Q / Real.sqrt 2
    have hsqrt_le : Real.sqrt (Real.log (C' / u y t)) ≤ a + b := by linarith
    have hsq1 : Real.log (C' / u y t) ≤ (a + b) ^ 2 := by
      have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
      have hb_nn : 0 ≤ b := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg (Real.log (C' / u y t))]) hsqrt_le
      rwa [Real.sq_sqrt (hlog_pos y).le] at hsq
    have hα1_pos : 0 < α - 1 := sub_pos.mpr hα
    have hsq2 : (a + b) ^ 2 ≤ α * a ^ 2 + α / (α - 1) * b ^ 2 := by
      have hdiff : α * a ^ 2 + α / (α - 1) * b ^ 2 - (a + b) ^ 2 =
          (α - 1) * (a - b / (α - 1)) ^ 2 := by
        field_simp [hα1_pos.ne']; ring
      nlinarith [sq_nonneg (a - b / (α - 1))]
    have ha2 : a ^ 2 = Real.log (C' / u x t) := Real.sq_sqrt (hlog_pos x).le
    have hb2 : b ^ 2 = Q / 2 := by
      dsimp only [b]; rw [div_pow, Real.sq_sqrt hQ_nn, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hlog_ineq : Real.log (C' / u y t) ≤
        α * Real.log (C' / u x t) + α / (2 * (α - 1)) * Q := by
      have h := hsq1.trans hsq2
      rw [ha2, hb2] at h
      have hq : α / (α - 1) * (Q / 2) = α / (2 * (α - 1)) * Q := by
        field_simp [hα1_pos.ne']
      linarith
    rw [Real.log_div hC'_pos.ne' (hu_pos y t ht).ne',
      Real.log_div hC'_pos.ne' (hu_pos x t ht).ne'] at hlog_ineq
    have hrearr : α * Real.log (u x t) ≤
        Real.log (u y t) + (α - 1) * Real.log C' + α / (2 * (α - 1)) * Q := by linarith
    have hexp := Real.exp_le_exp.mpr hrearr
    rw [Real.exp_add, Real.exp_add, Real.exp_log (hu_pos y t ht),
      mul_comm α, ← Real.rpow_def_of_pos (hu_pos x t ht),
      mul_comm (α - 1), ← Real.rpow_def_of_pos hC'_pos] at hexp
    exact hexp
  let ε (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hε_pos n : 0 < ε n := div_pos zero_lt_one (by positivity)
  have hε_tend : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  have hC_tend : Tendsto (fun n ↦ (C + ε n) ^ (α - 1)) atTop (𝓝 (C ^ (α - 1))) :=
    (Real.continuous_rpow_const (sub_pos.mpr hα).le).continuousAt.tendsto.comp
      (by simpa only [add_zero] using tendsto_const_nhds.add hε_tend)
  exact ge_of_tendsto ((tendsto_const_nhds.mul hC_tend).mul tendsto_const_nhds)
    (Eventually.of_forall fun n ↦ hstep (hε_pos n))

/-! ### 5. Theorem 3.6 (`\label{Liou3}`, `main.tex` lines 591–610) -/

private lemma exists_pos_eigenvalue_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ v : EuclideanSpace ℝ ι, lam * ‖v‖ ^ 2 ≤ ⟪M.toEuclideanLin v, v⟫_ℝ := by
  let b := hM.isHermitian.eigenvectorBasis
  let lam : ℝ := Finset.univ.inf' Finset.univ_nonempty hM.isHermitian.eigenvalues
  have hlam_pos : 0 < lam := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦
    hM.eigenvalues_pos i
  refine ⟨lam, hlam_pos, fun v ↦ ?_⟩
  have hrepr_sq : ∑ i : ι, (b.repr v i) ^ 2 = ‖v‖ ^ 2 := by
    have h1 := b.repr.norm_map v
    rw [← h1, EuclideanSpace.real_norm_sq_eq]
  have hinner_eq : ⟪M.toEuclideanLin v, v⟫_ℝ =
      ∑ i : ι, hM.isHermitian.eigenvalues i * (b.repr v i) ^ 2 := by
    rw [← b.repr.inner_map_map, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hbi : b.repr (M.toEuclideanLin v) i = hM.isHermitian.eigenvalues i * b.repr v i := by
      have hv := b.sum_repr' v
      have hMv : M.toEuclideanLin v =
          ∑ j : ι, (b.repr v j * hM.isHermitian.eigenvalues j) • b j := by
        conv_lhs => rw [← hv]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul]
        have heig : M.toEuclideanLin (b j) = hM.isHermitian.eigenvalues j • b j := by
          ext k
          simpa [b, Matrix.toLpLin_apply, PiLp.smul_apply] using
            congrFun (hM.isHermitian.mulVec_eigenvectorBasis j) k
        rw [heig, smul_smul, b.repr_apply_apply]
      rw [hMv, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
      simp [b.repr_self, mul_comm]
    simp only [RCLike.inner_apply, conj_trivial, hbi]; ring
  rw [hinner_eq, ← hrepr_sq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (sq_nonneg _)

private lemma norm_sq_kolmogorovDilation_ge {t : ℝ} (ht : 1 ≤ t) (v : KolmogorovSpace m) :
    t * ‖v‖ ^ 2 ≤ ‖(kolmogorovDilation m (Real.sqrt t)).toEuclideanLin v‖ ^ 2 := by
  have ht_nn : 0 ≤ t := by linarith
  have hst_ge : 1 ≤ Real.sqrt t := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ht
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun idx _ ↦ ?_
  have hentry : ((kolmogorovDilation m (Real.sqrt t)).toEuclideanLin v).ofLp idx =
      (Real.sqrt t) ^ (2 * (idx.1 : ℕ) + 1) * v.ofLp idx := by
    simp [Matrix.toLpLin_apply, kolmogorovDilation_def, Matrix.mulVec_diagonal]
  rw [hentry, mul_pow]
  have hpow_ge : t ≤ ((Real.sqrt t) ^ (2 * (idx.1 : ℕ) + 1)) ^ 2 := by
    rw [← pow_mul, show (2 * (idx.1 : ℕ) + 1) * 2 = 2 * (2 * (idx.1 : ℕ) + 1) by ring,
      pow_mul, Real.sq_sqrt ht_nn]
    exact le_self_pow₀ ht (by omega)
  exact mul_le_mul_of_nonneg_right hpow_ge (sq_nonneg _)

/-- **Theorem 3.6 (Liouville property)** (`Liou3`, `main.tex` lines 591–610):
every positive bounded classical solution $u \in C^2(\mathbb{R}^N)$ of the hypoelliptic
Laplacian equation $\mathcal{L} u = 0$ is constant. -/
theorem theorem_3_6_liouville (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ)
    {u : KolmogorovSpace m → ℝ}
    (hu : IsKolmogorovHarmonic A₀ B u)
    (hu_pos : ∀ x, 0 < u x)
    {C : ℝ} (hu_ub : ∀ x, u x ≤ C) :
    ∀ x y : KolmogorovSpace m, u x = u y := by
  rw [isKolmogorovHarmonic_iff] at hu
  by_cases hne : Nonempty (KolmogorovIndex m)
  · have hC_nn : 0 ≤ C := (hu_pos 0).le.trans (hu_ub 0)
    have hU_sol : IsKolmogorovHeatSolution A₀ B (fun x _ ↦ u x) u :=
      { continuousOn := (hu.1.continuous.comp continuous_fst).continuousOn
        initial := fun _ ↦ rfl
        contDiff_space := fun _ _ ↦ hu.1
        hasDerivAt_time := fun x t _ ↦ by rw [hu.2 x]; exact hasDerivAt_const t (u x) }
    have hU_bd : ∃ M : ℝ, ∀ x, ∀ t : ℝ, t ≥ 0 → |u x| ≤ M :=
      ⟨C, fun x _ _ ↦ by rw [abs_of_pos (hu_pos x)]; exact hu_ub x⟩
    obtain ⟨lam, hlam_pos, hlam_le⟩ :=
      exists_pos_eigenvalue_lower_bound (posDef_kolmogorovCov hA₀ hB zero_lt_one)
    have hgrad_zero (x : KolmogorovSpace m) : gradient u x = 0 := by
      have hlog_grad : gradient (fun y ↦ Real.log (u y)) x = (u x)⁻¹ • gradient u x := by
        have hlog : HasFDerivAt (fun y ↦ Real.log (u y)) ((u x)⁻¹ • fderiv ℝ u x) x :=
          (Real.hasDerivAt_log (hu_pos x).ne').comp_hasFDerivAt x
            (hu.1.differentiable two_ne_zero x).hasFDerivAt
        rw [gradient, hlog.fderiv, map_smul, ← gradient]
      have hbound (t : ℝ) (ht : 1 ≤ t) :
          (1 / 2 : ℝ) * lam * t * ‖gradient (fun y ↦ Real.log (u y)) x‖ ^ 2 ≤
            Real.log ((C + 1) / u x) := by
        have hham := proposition_3_4_hamilton_gradient_estimate hA₀ hB hU_sol
          (fun y ↦ (hu_pos y).le) (C := C + 1) (fun y ↦ by linarith [hu_ub y])
          (fun y _ _ ↦ hu_pos y) hU_bd x (by linarith : 0 < t)
        rw [inner_kolmogorovCov_eq_kolmogorovDilation A₀ B (by linarith : 0 ≤ t)] at hham
        have h1 := hlam_le ((kolmogorovDilation m (Real.sqrt t)).toEuclideanLin
          (gradient (fun y ↦ Real.log (u y)) x))
        have h2 := norm_sq_kolmogorovDilation_ge ht (gradient (fun y ↦ Real.log (u y)) x)
        nlinarith
      have hnorm0 : ‖gradient (fun y ↦ Real.log (u y)) x‖ = 0 := by
        by_contra hne0
        have hsq_pos : 0 < ‖gradient (fun y ↦ Real.log (u y)) x‖ ^ 2 :=
          pow_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne0)) 2
        set T : ℝ := max 1 ((Real.log ((C + 1) / u x) + 1) /
          ((1 / 2 : ℝ) * lam * ‖gradient (fun y ↦ Real.log (u y)) x‖ ^ 2))
        have h1 := hbound T (le_max_left 1 _)
        have h2 : Real.log ((C + 1) / u x) + 1 ≤
            (1 / 2 : ℝ) * lam * T * ‖gradient (fun y ↦ Real.log (u y)) x‖ ^ 2 := by
          have hden_pos : 0 < (1 / 2 : ℝ) * lam * ‖gradient (fun y ↦ Real.log (u y)) x‖ ^ 2 := by
            positivity
          have hT_ge : (Real.log ((C + 1) / u x) + 1) /
              ((1 / 2 : ℝ) * lam * ‖gradient (fun y ↦ Real.log (u y)) x‖ ^ 2) ≤ T :=
            le_max_right 1 _
          have hmul := (div_le_iff₀ hden_pos).mp hT_ge
          linarith
        linarith
      have hlg0 : gradient (fun y ↦ Real.log (u y)) x = 0 := norm_eq_zero.mp hnorm0
      rw [hlog_grad, smul_eq_zero] at hlg0
      exact hlg0.resolve_left (inv_ne_zero (hu_pos x).ne')
    have hfderiv_zero (x : KolmogorovSpace m) : fderiv ℝ u x = 0 := by
      have hg := hgrad_zero x
      rw [gradient] at hg
      exact (InnerProductSpace.toDual ℝ (KolmogorovSpace m)).symm.map_eq_zero_iff.mp hg
    exact is_const_of_fderiv_eq_zero (hu.1.differentiable two_ne_zero) hfderiv_zero
  · intro x y
    have : Subsingleton (KolmogorovSpace m) :=
      ⟨fun a b ↦ by ext i; exact (not_nonempty_iff.mp hne |>.false i).elim⟩
    rw [Subsingleton.elim x y]

/-! ### 6. Intended-Domain Joint Non-Vacuity Witnesses (`r = 1` and `r = 2`) -/

/-- Joint non-vacuity witness on the classical Kolmogorov operator ($r = 1$, $m = (1, 1)$,
$A_0 = I_1$, $B_1 = I_1$) with the non-constant smooth positive bounded observable
$f(x) = 2 + \sin(x_1)$ and heat solution $u(x, t) = P_t f(x)$: verifies that all standing
structural hypotheses (`PosDef`, full column rank) and all theorem hypotheses of Sections 2–3
(`IsKolmogorovHeatSolution`, positivity, boundedness, $C^2$ bounded second derivative, and
non-constancy) hold jointly. -/
theorem nonvacuity_r1_kolmogorov :
    ∃ (A₀ : Matrix (Fin 1) (Fin 1) ℝ)
      (B : ∀ k : Fin 1, Matrix (Fin ((fun _ : Fin 2 ↦ 1) k.castSucc))
        (Fin ((fun _ : Fin 2 ↦ 1) k.succ)) ℝ)
      (f : KolmogorovSpace (fun _ : Fin 2 ↦ 1) → ℝ)
      (u : KolmogorovSpace (fun _ : Fin 2 ↦ 1) → ℝ → ℝ),
      A₀.PosDef ∧ (∀ k : Fin 1, (B k).rank = 1) ∧
        ContDiff ℝ 2 f ∧ (∀ x, 0 < f x) ∧ (∀ x, f x ≤ 3) ∧
        (∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ 1) ∧
        IsKolmogorovHeatSolution A₀ B u f ∧ (∀ x, ∀ t > 0, 0 < u x t) ∧
        (∃ M : ℝ, ∀ x, ∀ t : ℝ, t ≥ 0 → |u x t| ≤ M) ∧
        (∃ x y : KolmogorovSpace (fun _ : Fin 2 ↦ 1), u x 0 ≠ u y 0) := by
  let m₁ : Fin 2 → ℕ := fun _ ↦ 1
  let A₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let B : ∀ k : Fin 1, Matrix (Fin (m₁ k.castSucc)) (Fin (m₁ k.succ)) ℝ := fun _ ↦ 1
  let f : KolmogorovSpace m₁ → ℝ := fun x ↦ 2 + Real.sin (x.ofLp ⟨0, 0⟩)
  let u : KolmogorovSpace m₁ → ℝ → ℝ := fun x t ↦ kolmogorovSemigroup A₀ B t f x
  have hA₀ : A₀.PosDef := Matrix.PosDef.one
  have hB : ∀ k : Fin 1, (B k).rank = m₁ k.succ := fun k ↦ by
    fin_cases k; simp [B, m₁]
  let p0 : KolmogorovSpace m₁ →L[ℝ] ℝ := EuclideanSpace.proj (⟨0, 0⟩ : KolmogorovIndex m₁)
  have hp0_norm : ‖p0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa [p0, one_mul] using PiLp.norm_apply_le x (⟨0, 0⟩ : KolmogorovIndex m₁)
  have hf_cd : ContDiff ℝ 2 f :=
    contDiff_const.add (Real.contDiff_sin.comp p0.contDiff)
  have hf_lb x : 1 ≤ f x := by dsimp only [f]; linarith [Real.neg_one_le_sin (x.ofLp ⟨0, 0⟩)]
  have hf_ub x : f x ≤ 3 := by dsimp only [f]; linarith [Real.sin_le_one (x.ofLp ⟨0, 0⟩)]
  have hf_abs x : |f x| ≤ 3 := by
    rw [abs_of_pos (by linarith [hf_lb x])]; exact hf_ub x
  have hf_b2 x : ‖iteratedFDeriv ℝ 2 f x‖ ≤ 1 := by
    have h2 : f = (fun s : ℝ ↦ 2 + Real.sin s) ∘ p0 := rfl
    rw [h2, p0.iteratedFDeriv_comp_right (n := 2) (contDiff_const.add Real.contDiff_sin) x le_rfl]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hprod : (∏ _ : Fin 2, ‖p0‖) ≤ 1 := by
      simp only [Fin.prod_univ_two]
      nlinarith [norm_nonneg p0]
    have hsin2 : ‖iteratedFDeriv ℝ 2 (fun s : ℝ ↦ 2 + Real.sin s) (p0 x)‖ ≤ 1 := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      have hd1 : deriv (fun s : ℝ ↦ 2 + Real.sin s) = Real.cos := funext fun s ↦ by
        exact ((Real.hasDerivAt_sin s).const_add 2).deriv
      have hd2 : iteratedDeriv 2 (fun s : ℝ ↦ 2 + Real.sin s) (p0 x) = -Real.sin (p0 x) := by
        rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, Real.deriv_cos]
      rw [hd2, Real.norm_eq_abs, abs_neg]
      exact Real.abs_sin_le_one _
    exact (mul_le_mul hsin2 hprod (by positivity) zero_le_one).trans_eq (mul_one 1)
  refine ⟨A₀, B, f, u, hA₀, hB, hf_cd, fun x ↦ by linarith [hf_lb x], hf_ub, hf_b2,
    isKolmogorovHeatSolution_kolmogorovSemigroup hA₀ hB hf_cd.continuous hf_abs,
    fun x t _ ↦ kolmogorovSemigroup_pos hA₀ hB
      (integrable_bounded_kolmogorovMeasure_he hA₀ hB t hf_cd.continuous.aestronglyMeasurable
        hf_abs x) fun y ↦ by linarith [hf_lb y],
    ⟨3, fun _ _ _ ↦ abs_kolmogorovSemigroup_le hA₀ hB hf_abs⟩,
    ⟨0, EuclideanSpace.single (⟨0, 0⟩ : KolmogorovIndex m₁) (Real.pi / 2), by
      simp [u, kolmogorovSemigroup_zero, f, Real.sin_pi_div_two]⟩⟩

/-- Joint non-vacuity witness on a non-square iterated Kolmogorov operator ($r = 2$,
$m = (2, 1, 1)$ with $m_0 > m_1 = m_2 \ge 1$, $A_0 = I_2$, $B_1 = (1, 0)^\top$, $B_2 = I_1$)
with a non-constant smooth positive bounded observable and heat solution, plus a positive
bounded $\mathcal{L}$-harmonic witness for Theorem 3.6. -/
theorem nonvacuity_r2_kolmogorov :
    ∃ (A₀ : Matrix (Fin 2) (Fin 2) ℝ)
      (B : ∀ k : Fin 2, Matrix (Fin ((fun j : Fin 3 ↦ if j.1 = 0 then 2 else 1) k.castSucc))
        (Fin ((fun j : Fin 3 ↦ if j.1 = 0 then 2 else 1) k.succ)) ℝ)
      (f : KolmogorovSpace (fun j : Fin 3 ↦ if j.1 = 0 then 2 else 1) → ℝ)
      (u : KolmogorovSpace (fun j : Fin 3 ↦ if j.1 = 0 then 2 else 1) → ℝ → ℝ),
      A₀.PosDef ∧
        (∀ k : Fin 2, (B k).rank = (fun j : Fin 3 ↦ if j.1 = 0 then 2 else 1) k.succ) ∧
        IsKolmogorovHeatSolution A₀ B u f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ 3) ∧
        (∀ x, ∀ t > 0, 0 < u x t) ∧ (∃ M : ℝ, ∀ x, ∀ t : ℝ, t ≥ 0 → |u x t| ≤ M) ∧
        (∃ x y : KolmogorovSpace (fun j : Fin 3 ↦ if j.1 = 0 then 2 else 1), u x 0 ≠ u y 0) ∧
        IsKolmogorovHarmonic (m := fun j : Fin 3 ↦ if j.1 = 0 then 2 else 1) A₀ B
          (fun _ ↦ (1 : ℝ)) := by
  let m₂ : Fin 3 → ℕ := fun j ↦ if j.1 = 0 then 2 else 1
  let A₀ : Matrix (Fin (m₂ 0)) (Fin (m₂ 0)) ℝ := 1
  let B : ∀ k : Fin 2, Matrix (Fin (m₂ k.castSucc)) (Fin (m₂ k.succ)) ℝ :=
    fun _ ↦ Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0
  let idx0 : KolmogorovIndex m₂ := ⟨0, ⟨0, by decide⟩⟩
  let f : KolmogorovSpace m₂ → ℝ := fun x ↦ 2 + Real.sin (x.ofLp idx0)
  let u : KolmogorovSpace m₂ → ℝ → ℝ := fun x t ↦ kolmogorovSemigroup A₀ B t f x
  have hA₀ : A₀.PosDef := Matrix.PosDef.one
  have hB : ∀ k : Fin 2, (B k).rank = m₂ k.succ := fun k ↦ by
    have hm_le : m₂ k.succ ≤ m₂ k.castSucc := by fin_cases k <;> decide
    have hinj : Function.Injective (B k).mulVecLin := fun v w hvw ↦ by
      ext j
      have h0 := congrFun hvw ⟨j.1, lt_of_lt_of_le j.2 hm_le⟩
      simpa [B, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, ← Fin.ext_iff] using h0
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  let p0 : KolmogorovSpace m₂ →L[ℝ] ℝ := EuclideanSpace.proj idx0
  have hf_cd : ContDiff ℝ 2 f :=
    contDiff_const.add (Real.contDiff_sin.comp p0.contDiff)
  have hf_lb x : 1 ≤ f x := by dsimp only [f]; linarith [Real.neg_one_le_sin (x.ofLp idx0)]
  have hf_ub x : f x ≤ 3 := by dsimp only [f]; linarith [Real.sin_le_one (x.ofLp idx0)]
  have hf_abs x : |f x| ≤ 3 := by
    rw [abs_of_pos (by linarith [hf_lb x])]; exact hf_ub x
  have hharm : IsKolmogorovHarmonic (m := m₂) A₀ B (fun _ ↦ (1 : ℝ)) := by
    rw [isKolmogorovHarmonic_iff]
    exact ⟨contDiff_const, fun x ↦ kolmogorovOp_const A₀ B 1 x⟩
  refine ⟨A₀, B, f, u, hA₀, hB,
    isKolmogorovHeatSolution_kolmogorovSemigroup hA₀ hB hf_cd.continuous hf_abs,
    fun x ↦ by linarith [hf_lb x], hf_ub,
    fun x t _ ↦ kolmogorovSemigroup_pos hA₀ hB
      (integrable_bounded_kolmogorovMeasure_he hA₀ hB t hf_cd.continuous.aestronglyMeasurable
        hf_abs x) fun y ↦ by linarith [hf_lb y],
    ⟨3, fun _ _ _ ↦ abs_kolmogorovSemigroup_le hA₀ hB hf_abs⟩,
    ⟨0, EuclideanSpace.single idx0 (Real.pi / 2), by
      simp [u, kolmogorovSemigroup_zero, f, Real.sin_pi_div_two]⟩, hharm⟩

end HeatEstimates

end Papers.arxiv_2411_13788
