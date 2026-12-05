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


public import Papers.arxiv_2411_13788.ParabolicUniqueness

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bakry–Émery Semigroup Interpolation Identities

This module establishes the Bakry–Émery semigroup interpolation identities used in Section 3 of
Bin Qian and Beibei Zhang, *Gradient bounds and Liouville property for a class of hypoelliptic
diffusion via coupling* (`arXiv:2411.13788`, `main.tex`, lines 466
and 506):

- `poincare_semigroup_interpolation` and `intervalIntegrable_poincare_interpolation`:
  $P_t(f^2)(x) - (P_t f(x))^2 = 2 \int_0^t P_s(\Gamma(P_{t-s} f))(x) \, ds$ (`[BGL14, Page 207]`).
- `logSobolev_semigroup_interpolation` and `intervalIntegrable_logSobolev_interpolation`:
  $P_t(f \ln f)(x) - P_t f(x) \ln P_t f(x) =
  \int_0^t P_s(P_{t-s} f \cdot \Gamma(\ln P_{t-s} f))(x) \, ds$ (`[BGL14, Proposition 5.5.3]`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Finset Topology Matrix
open scoped NNReal ENNReal ContDiff BigOperators InnerProductSpace

namespace Papers.arxiv_2411_13788

section SemigroupInterpolation

variable {r : ℕ} {m : Fin (r + 1) → ℕ}
  {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ}
  {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
  {t : ℝ} {f : KolmogorovSpace m → ℝ}

private lemma abs_le_max_abs_of_Icc {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    |x| ≤ max |a| |b| :=
  abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
    by linarith [le_abs_self b, le_max_right |a| |b|]⟩


private lemma gradient_log_comp {g : KolmogorovSpace m → ℝ} {y : KolmogorovSpace m}
    (hg : DifferentiableAt ℝ g y) (hg_pos : 0 < g y) :
    gradient (fun z ↦ Real.log (g z)) y = (g y)⁻¹ • gradient g y := by
  have hlog : HasFDerivAt (fun z ↦ Real.log (g z)) ((g y)⁻¹ • fderiv ℝ g y) y :=
    (Real.hasDerivAt_log hg_pos.ne').comp_hasFDerivAt y hg.hasFDerivAt
  rw [gradient, hlog.fderiv, map_smul, ← gradient]

private lemma kolmogorovGamma_log_comp {g : KolmogorovSpace m → ℝ} {y : KolmogorovSpace m}
    (hg : DifferentiableAt ℝ g y) (hg_pos : 0 < g y) :
    g y * kolmogorovGamma A₀ (fun z ↦ Real.log (g z)) y =
      (g y)⁻¹ * kolmogorovGamma A₀ g y := by
  have hgrad : kolmogorovBlockGrad 0 (fun z ↦ Real.log (g z)) y =
      (g y)⁻¹ • kolmogorovBlockGrad 0 g y := by
    rw [kolmogorovBlockGrad_apply, gradient_log_comp hg hg_pos, map_smul,
      ← kolmogorovBlockGrad_apply]
  rw [kolmogorovGamma_apply, hgrad, kolmogorovNormA0Sq_smul, kolmogorovGamma_apply]
  field_simp [hg_pos.ne']


private lemma integrable_bounded_kolmogorovMeasure (hA₀ : A₀.PosDef)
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


private lemma continuous_kolmogorovSemigroup_of_le (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {s : ℝ} (hs : 0 ≤ s)
    {g : KolmogorovSpace m → ℝ} (hg : Continuous g) {M : ℝ} (hb : ∀ y, |g y| ≤ M) :
    Continuous (kolmogorovSemigroup A₀ B s g) := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [show kolmogorovSemigroup A₀ B 0 g = g from funext (kolmogorovSemigroup_zero A₀ B g)]
    exact hg
  · exact (contDiff_kolmogorovSemigroup_of_bounded hA₀ hB hs_pos
      hg.aestronglyMeasurable ((abs_nonneg (g 0)).trans (hb 0)) hb).continuous

private lemma kolmogorovSemigroup_range_Icc (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) (s : ℝ)
    (hf_meas : AEStronglyMeasurable f volume) {a b : ℝ}
    (hfa : ∀ y, a ≤ f y) (hfb : ∀ y, f y ≤ b) (y : KolmogorovSpace m) :
    kolmogorovSemigroup A₀ B s f y ∈ Set.Icc a b := by
  have := isProbabilityMeasure_kolmogorovMeasure hA₀ hB s y
  have hf_int := integrable_bounded_kolmogorovMeasure hA₀ hB s hf_meas
    (fun z ↦ abs_le_max_abs_of_Icc (hfa z) (hfb z)) y
  exact ⟨by rw [← kolmogorovSemigroup_const hA₀ hB s a y]
            exact kolmogorovSemigroup_mono (A₀ := A₀) (B := B) (integrable_const a) hf_int hfa,
         by rw [← kolmogorovSemigroup_const hA₀ hB s b y]
            exact kolmogorovSemigroup_mono (A₀ := A₀) (B := B) hf_int (integrable_const b) hfb⟩


private lemma exists_contDiff_cutoff_on_Icc {Φ : ℝ → ℝ} {a b ε : ℝ} (hε : 0 < ε) (hab : a ≤ b)
    (hΦ : ∀ u ∈ Set.Ioo (a - ε) (b + ε), ContDiffAt ℝ 3 Φ u) :
    ∃ Ψ : ℝ → ℝ, ContDiff ℝ 3 Ψ ∧ Set.EqOn Ψ Φ (Set.Ioo (a - ε / 4) (b + ε / 4)) ∧
      ∃ CΨ : ℝ, 0 ≤ CΨ ∧ ∀ k ≤ 3, ∀ u : ℝ, ‖iteratedFDeriv ℝ k Ψ u‖ ≤ CΨ := by
  let χ : ContDiffBump ((a + b) / 2) :=
    { rIn := (b - a) / 2 + ε / 4, rOut := (b - a) / 2 + ε / 2
      rIn_pos := by linarith, rIn_lt_rOut := by linarith }
  let Ψ : ℝ → ℝ := fun u ↦ χ u * Φ u
  have hΨ_cd : ContDiff ℝ 3 Ψ := contDiff_iff_contDiffAt.mpr fun u ↦ by
    by_cases hu : u ∈ Metric.closedBall ((a + b) / 2) ((b - a) / 2 + ε / 2)
    · rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hu
      exact χ.contDiffAt.mul (hΦ u ⟨by linarith, by linarith⟩)
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hu] with v hv
      simp [Ψ, χ.zero_of_le_dist (le_of_lt (not_le.mp hv))]
  have hΨ_eq : Set.EqOn Ψ Φ (Set.Ioo (a - ε / 4) (b + ε / 4)) := fun u hu ↦ by
    have hmem : u ∈ Metric.closedBall ((a + b) / 2) χ.rIn := by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      exact ⟨by dsimp [χ]; linarith [hu.1], by dsimp [χ]; linarith [hu.2]⟩
    dsimp only [Ψ]; rw [χ.one_of_mem_closedBall hmem, one_mul]
  obtain ⟨CΨ, hCΨ_nn, hCΨ⟩ :=
    (HasCompactSupport.mul_right χ.hasCompactSupport).exists_bound_iteratedFDeriv_of_contDiff
      (n := 3) hΨ_cd
  exact ⟨Ψ, hΨ_cd, hΨ_eq, CΨ, hCΨ_nn, hCΨ⟩

private lemma exists_comp_contDiff_bounds {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ 3 Ψ)
    {CΨ : ℝ} (hCΨ : ∀ k ≤ 3, ∀ u : ℝ, ‖iteratedFDeriv ℝ k Ψ u‖ ≤ CΨ)
    {g : KolmogorovSpace m → ℝ} (hg : ContDiff ℝ 3 g)
    {D₁ D₂ D₃ : ℝ} (hD₁ : ∀ y, ‖iteratedFDeriv ℝ 1 g y‖ ≤ D₁)
    (hD₂ : ∀ y, ‖iteratedFDeriv ℝ 2 g y‖ ≤ D₂) (hD₃ : ∀ y, ‖iteratedFDeriv ℝ 3 g y‖ ≤ D₃) :
    ContDiff ℝ 3 (Ψ ∘ g) ∧
      ∃ B₀ B₁ B₂ B₃ : ℝ, (∀ y, |(Ψ ∘ g) y| ≤ B₀) ∧ (∀ y, ‖fderiv ℝ (Ψ ∘ g) y‖ ≤ B₁) ∧
        (∀ y, ‖iteratedFDeriv ℝ 2 (Ψ ∘ g) y‖ ≤ B₂) ∧
        (∀ y, ‖iteratedFDeriv ℝ 3 (Ψ ∘ g) y‖ ≤ B₃) := by
  let D : ℝ := max 1 (max D₁ (max D₂ D₃))
  have hD_pow j (hj1 : 1 ≤ j) (hj3 : j ≤ 3) y : ‖iteratedFDeriv ℝ j g y‖ ≤ D ^ j := by
    have hD_j : D ≤ D ^ j := le_self_pow₀ (le_max_left _ _) (by omega)
    interval_cases j
    · exact (hD₁ y).trans ((le_max_left D₁ _ |>.trans (le_max_right 1 _)).trans hD_j)
    · exact (hD₂ y).trans
        ((le_max_left D₂ D₃ |>.trans (le_max_right D₁ _) |>.trans (le_max_right 1 _)).trans hD_j)
    · exact (hD₃ y).trans
        ((le_max_right D₂ D₃ |>.trans (le_max_right D₁ _) |>.trans (le_max_right 1 _)).trans hD_j)
  have hbd n (hn : n ≤ 3) y : ‖iteratedFDeriv ℝ n (Ψ ∘ g) y‖ ≤ (Nat.factorial n : ℝ) * CΨ * D ^ n :=
    TauCeti.norm_iteratedFDeriv_comp_le_of_contDiffAt (hΨ.contDiffAt.of_le (by exact_mod_cast hn))
      (hg.contDiffAt.of_le (by exact_mod_cast hn))
      (fun j hj ↦ hCΨ j (hj.trans hn) (g y)) (fun j hj1 hj ↦ hD_pow j hj1 (hj.trans hn) y)
  refine ⟨hΨ.comp hg, CΨ, 1 * CΨ * D ^ 1, 2 * CΨ * D ^ 2, 6 * CΨ * D ^ 3,
    fun y ↦ by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hCΨ 0 (by omega) (g y),
    fun y ↦ by rw [← norm_iteratedFDeriv_one]; simpa using hbd 1 (by omega) y,
    fun y ↦ by simpa [Nat.factorial] using hbd 2 (by omega) y,
    fun y ↦ by simpa [Nat.factorial] using hbd 3 (by omega) y⟩

private lemma continuous_kolmogorovOp_kolmogorovDensity (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {s : ℝ} (hs : 0 < s) (x : KolmogorovSpace m) :
    Continuous (fun y : KolmogorovSpace m ↦
      kolmogorovOp A₀ B (fun x' ↦ kolmogorovDensity A₀ B x' s y 0) x) := by
  rw [funext (kolmogorovOp_kolmogorovDensity_eq hA₀ hB hs x)]
  have hp_cont : Continuous (fun y : KolmogorovSpace m ↦ kolmogorovDensity A₀ B x s y 0) :=
    (continuous_kolmogorovDensity_prod A₀ B hs).comp
      ((continuous_const (y := x)).prodMk continuous_id)
  fun_prop

private lemma abs_kolmogorovOp_kolmogorovDensity_le
    (A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ)
    (B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ)
    {s : ℝ} (hs : 0 < s) (x y : KolmogorovSpace m) {K₁ K₂ : ℝ}
    (h1 : ‖iteratedFDeriv ℝ 1 (fun x' ↦ kolmogorovDensity A₀ B x' s y 0) x‖ ≤
      K₁ * ((1 : ℝ) + ‖y‖ ^ 2) ^ (-(Fintype.card (KolmogorovIndex m) + 1 : ℝ)))
    (h2 : ‖iteratedFDeriv ℝ 2 (fun x' ↦ kolmogorovDensity A₀ B x' s y 0) x‖ ≤
      K₂ * ((1 : ℝ) + ‖y‖ ^ 2) ^ (-(Fintype.card (KolmogorovIndex m) + 1 : ℝ))) :
    |kolmogorovOp A₀ B (fun x' ↦ kolmogorovDensity A₀ B x' s y 0) x| ≤
      (‖(kolmogorovDriftMatrix B).toEuclideanLin.toContinuousLinearMap‖ * ‖x‖ * K₁ +
        ((1 / 2 : ℝ) * ∑ i : Fin (m 0), ∑ j : Fin (m 0), |A₀ i j|) * K₂) *
        ((1 : ℝ) + ‖y‖ ^ 2) ^ (-(Fintype.card (KolmogorovIndex m) + 1 : ℝ)) := by
  have hcd_h : ContDiff ℝ 2 (fun x' ↦ kolmogorovDensity A₀ B x' s y 0) := by
    rw [show (fun x' ↦ kolmogorovDensity A₀ B x' s y 0) = fun x' ↦
      gaussDensity ((kolmogorovExp B s).toEuclideanLin y).ofLp (kolmogorovCov A₀ B s) x'.ofLp
      from funext fun x' ↦ kolmogorovDensity_eq_gaussDensity_x hs x' y]
    exact ((contDiff_gaussDensity _ _).comp
      (WithLp.linearEquiv 2 ℝ (KolmogorovIndex m → ℝ)).toContinuousLinearEquiv.contDiff).of_le
      (by simp)
  have ha := abs_kolmogorovOp_le_iteratedFDeriv A₀ B hcd_h x
  have hcA_nn : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin (m 0), ∑ j : Fin (m 0), |A₀ i j| :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have h1m := mul_le_mul_of_nonneg_left h1 (by positivity :
    0 ≤ ‖(kolmogorovDriftMatrix B).toEuclideanLin.toContinuousLinearMap‖ * ‖x‖)
  have h2m := mul_le_mul_of_nonneg_left h2 hcA_nn
  linarith


private lemma continuousOn_semigroup_comp_interpolation (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) (ht : 0 < t)
    (hf_cont : Continuous f) {M : ℝ} (hb : ∀ y, |f y| ≤ M)
    {Ψ : ℝ → ℝ} (hΨ_cont : Continuous Ψ) {B₀ : ℝ} (hΨ_bd : ∀ u, |Ψ u| ≤ B₀)
    (x : KolmogorovSpace m) :
    ContinuousOn (fun s : ℝ ↦
      kolmogorovSemigroup A₀ B s (fun y ↦ Ψ (kolmogorovSemigroup A₀ B (t - s) f y)) x)
      (Set.Icc 0 t) := by
  have hjoint := continuousOn_kolmogorovSemigroup_of_continuous_bounded hA₀ hB hf_cont hb
  intro s₀ hs₀
  rcases eq_or_lt_of_le hs₀.1 with rfl | hs₀_pos
  · let S_mat (s : ℝ) : Matrix (KolmogorovIndex m) (KolmogorovIndex m) ℝ :=
      if hs : 0 < s then posDefFactor (posDef_kolmogorovForwardCov hA₀ hB hs) else 0
    have hrew : Set.EqOn
        (fun s ↦ kolmogorovSemigroup A₀ B s (fun y ↦ Ψ (kolmogorovSemigroup A₀ B (t - s) f y)) x)
        (fun s ↦ ∫ z, Ψ (kolmogorovSemigroup A₀ B (t - s) f
          ((kolmogorovExp B (-s)).toEuclideanLin x + (S_mat s).toEuclideanLin z))
          ∂(stdGaussian (KolmogorovSpace m))) (Set.Icc 0 t) := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · simp [S_mat, kolmogorovSemigroup_zero]
      · simp only [S_mat, hs_pos, ↓reduceDIte]
        exact kolmogorovSemigroup_eq_integral_stdGaussian hA₀ hB hs_pos x
          (hΨ_cont.comp (continuous_kolmogorovSemigroup_of_le hA₀ hB (sub_nonneg.mpr hs.2)
            hf_cont hb)).aestronglyMeasurable
    refine ContinuousWithinAt.congr ?_ hrew (hrew hs₀)
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B₀)
      (by filter_upwards [self_mem_nhdsWithin] with s hs
          exact (hΨ_cont.comp ((continuous_kolmogorovSemigroup_of_le hA₀ hB (sub_nonneg.mpr hs.2)
            hf_cont hb).comp (continuous_const.add
              (S_mat s).toEuclideanLin.continuous_of_finiteDimensional))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun _ ↦ ae_of_all _ fun _ ↦ Real.norm_eq_abs _ ▸ hΨ_bd _)
      (integrable_const B₀) (ae_of_all _ fun z ↦ ?_)
    have hS0 : (kolmogorovExp B (-(0 : ℝ))).toEuclideanLin x + (S_mat 0).toEuclideanLin z = x := by
      simp [S_mat]
    rw [hS0, sub_zero]
    have hE_cont : Continuous (fun s : ℝ ↦ (kolmogorovExp B (-s)).toEuclideanLin x) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ continuous_finsetSum Finset.univ
        fun j _ ↦ (((continuous_apply j).comp ((continuous_apply i).comp
          ((continuous_kolmogorovExp B).comp continuous_neg))).mul continuous_const))
    have hE_tend : Tendsto (fun s : ℝ ↦ (kolmogorovExp B (-s)).toEuclideanLin x)
        (𝓝[Set.Icc 0 t] 0) (𝓝 x) := by
      simpa using (hE_cont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hS_tend : Tendsto (fun s : ℝ ↦ (S_mat s).toEuclideanLin z) (𝓝[Set.Icc 0 t] 0) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      let U (s : ℝ) := (∑ i, ∑ j, |kolmogorovForwardCov A₀ B s i j|) * ‖z‖ ^ 2
      have hU_cont : Continuous U := (continuous_finsetSum Finset.univ fun i _ ↦
        continuous_finsetSum Finset.univ fun j _ ↦ continuous_abs.comp
          ((continuous_apply_apply i j).comp (continuous_kolmogorovForwardCov A₀ B))).mul
        continuous_const
      have hsq : Tendsto (fun s ↦ ‖(S_mat s).toEuclideanLin z‖ ^ 2) (𝓝[Set.Icc 0 t] 0) (𝓝 0) := by
        refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun s ↦ ?_)
          (by
            simpa [U] using (hU_cont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
              nhdsWithin_le_nhds)
        by_cases hs : 0 < s
        · simp only [S_mat, hs, ↓reduceDIte]
          set P := posDefFactor (posDef_kolmogorovForwardCov hA₀ hB hs)
          have hsq_eq :
              ‖P.toEuclideanLin z‖ ^ 2 = dotProduct (P.mulVec z.ofLp) (P.mulVec z.ofLp) := by
            rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq, Matrix.toLpLin_apply]
          have hz_eq : dotProduct z.ofLp z.ofLp = ‖z‖ ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
          rw [hsq_eq, ← hz_eq]
          exact dotProduct_posDefFactor_mulVec_le (posDef_kolmogorovForwardCov hA₀ hB hs)
            (dotProduct_mulVec_le_sum_abs (kolmogorovForwardCov A₀ B s)) z.ofLp
        · simp only [S_mat, hs, ↓reduceDIte, map_zero, LinearMap.zero_apply, norm_zero,
            zero_pow two_ne_zero]; positivity
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hsq
    have h1 : Tendsto (fun s : ℝ ↦
        (kolmogorovExp B (-s)).toEuclideanLin x + (S_mat s).toEuclideanLin z)
        (𝓝[Set.Icc 0 t] 0) (𝓝 x) := by
      simpa only [add_zero] using hE_tend.add hS_tend
    have h2 : Tendsto (fun s : ℝ ↦ t - s) (𝓝[Set.Icc 0 t] 0) (𝓝 t) := by
      simpa only [id_eq, sub_zero] using
        (tendsto_const_nhds (x := t)).sub (continuousWithinAt_id (s := Set.Icc 0 t) (x := (0 : ℝ)))
    have harg_tend : Tendsto (fun s : ℝ ↦
        ((kolmogorovExp B (-s)).toEuclideanLin x + (S_mat s).toEuclideanLin z, t - s))
        (𝓝[Set.Icc 0 t] 0) (𝓝[Set.univ ×ˢ Set.Ici 0] (x, t)) :=
      tendsto_nhdsWithin_iff.mpr ⟨h1.prodMk_nhds h2,
        by filter_upwards [self_mem_nhdsWithin] with s hs; exact ⟨trivial, sub_nonneg.mpr hs.2⟩⟩
    exact hΨ_cont.continuousAt.tendsto.comp
      ((hjoint (x, t) ⟨trivial, ht.le⟩).tendsto.comp harg_tend)
  · by_cases hne : Nonempty (KolmogorovIndex m)
    · obtain ⟨K, _, hK⟩ := exists_uniform_dom_iteratedFDeriv_kolmogorovDensity hA₀ hB
        (by linarith : 0 < s₀ / 2) (by linarith : s₀ / 2 ≤ 2 * s₀) x 0 0
      have hB₀_nn : 0 ≤ B₀ := (abs_nonneg (Ψ 0)).trans (hΨ_bd 0)
      have hIoo_mem : Set.Ioo (s₀ / 2) (2 * s₀) ∈ 𝓝 s₀ :=
        isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
      have hrew : (fun s ↦ kolmogorovSemigroup A₀ B s
            (fun y ↦ Ψ (kolmogorovSemigroup A₀ B (t - s) f y)) x) =ᶠ[𝓝[Set.Icc 0 t] s₀]
          fun s ↦ ∫ y, kolmogorovDensity A₀ B x s y 0 *
            Ψ (kolmogorovSemigroup A₀ B (t - s) f y) := by
        filter_upwards [nhdsWithin_le_nhds hIoo_mem] with s hs
        exact kolmogorovSemigroup_eq_integral_density hA₀ hB (by linarith [hs.1]) _ x
      refine ContinuousWithinAt.congr_of_eventuallyEq ?_ hrew (by
        rw [kolmogorovSemigroup_eq_integral_density hA₀ hB hs₀_pos])
      refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ (B₀ * K) *
          ((1 : ℝ) + ‖y‖ ^ 2) ^ (-(Fintype.card (KolmogorovIndex m) + 1 : ℝ)))
        (by filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hIoo_mem] with s hs1 hs2
            exact (((continuous_kolmogorovDensity_prod A₀ B (by linarith [hs2.1])).comp
              (continuous_const.prodMk continuous_id)).mul (hΨ_cont.comp
                (continuous_kolmogorovSemigroup_of_le hA₀ hB (sub_nonneg.mpr hs1.2)
                  hf_cont hb))).aestronglyMeasurable)
        (by filter_upwards [nhdsWithin_le_nhds hIoo_mem] with s hs
            refine ae_of_all _ fun y ↦ ?_
            have h0 := hK s (Set.Ioo_subset_Icc_self hs) y x (Metric.mem_ball_self zero_lt_one)
            rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero] at h0
            have h0' : |kolmogorovDensity A₀ B x s y 0| ≤
                K * ((1 : ℝ) + ‖y‖ ^ 2) ^ (-(Fintype.card (KolmogorovIndex m) + 1 : ℝ)) := by
              linarith [abs_nonneg (kolmogorovDensity A₀ B x s y 0)]
            rw [Real.norm_eq_abs, abs_mul, mul_comm]
            exact (mul_le_mul (hΨ_bd _) h0' (abs_nonneg _) hB₀_nn).trans_eq (by ring))
        ((integrable_rpow_neg_card_succ (m := m)).const_mul (B₀ * K)) (ae_of_all _ fun y ↦ ?_)
      have hd_tend :=
        ((hasDerivAt_kolmogorovDensity_time hA₀ hB hs₀_pos x y).continuousAt.tendsto).mono_left
          (nhdsWithin_le_nhds (s := Set.Icc 0 t))
      have harg_tend : Tendsto (fun s : ℝ ↦ (y, t - s)) (𝓝[Set.Icc 0 t] s₀)
          (𝓝[Set.univ ×ˢ Set.Ici 0] (y, t - s₀)) :=
        tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds
            (((continuous_const.sub continuous_id).continuousAt (x := s₀)).tendsto.mono_left
              nhdsWithin_le_nhds),
          by filter_upwards [self_mem_nhdsWithin] with s hs; exact ⟨trivial, sub_nonneg.mpr hs.2⟩⟩
      exact hd_tend.mul (hΨ_cont.continuousAt.tendsto.comp
        ((hjoint (y, t - s₀) ⟨trivial, sub_nonneg.mpr hs₀.2⟩).tendsto.comp harg_tend))
    · rw [show (fun s ↦ kolmogorovSemigroup A₀ B s
            (fun y ↦ Ψ (kolmogorovSemigroup A₀ B (t - s) f y)) x) = fun _ ↦ Ψ (f 0) from
          funext fun s ↦ by
            rw [kolmogorovSemigroup_eq_const_of_isEmpty hne hA₀ hB _ s x,
              kolmogorovSemigroup_eq_const_of_isEmpty hne hA₀ hB f (t - s) 0]]
      exact continuousWithinAt_const

private lemma hasDerivAt_semigroup_comp_interpolation (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ)
    (hf_cont : Continuous f) {M : ℝ} (hb : ∀ y, |f y| ≤ M)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ 3 Ψ)
    {CΨ : ℝ} (hCΨ_nn : 0 ≤ CΨ) (hCΨ : ∀ k ≤ 3, ∀ u : ℝ, ‖iteratedFDeriv ℝ k Ψ u‖ ≤ CΨ)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo 0 t) (x : KolmogorovSpace m) :
    HasDerivAt (fun s : ℝ ↦
        kolmogorovSemigroup A₀ B s (fun y ↦ Ψ (kolmogorovSemigroup A₀ B (t - s) f y)) x)
      (kolmogorovSemigroup A₀ B s₀
        (fun y ↦ deriv (deriv Ψ) (kolmogorovSemigroup A₀ B (t - s₀) f y) *
          kolmogorovGamma A₀ (kolmogorovSemigroup A₀ B (t - s₀) f) y) x) s₀ := by
  have hM_nn : 0 ≤ M := (abs_nonneg (f 0)).trans (hb 0)
  have hs₀_pos : 0 < s₀ := hs₀.1
  have hts₀_pos : 0 < t - s₀ := sub_pos.mpr hs₀.2
  have hΨ_bd u : |Ψ u| ≤ CΨ := by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hCΨ 0 (by omega) u
  have hΨ'_bd u : |deriv Ψ u| ≤ CΨ := by
    have h1 := hCΨ 1 (by omega) u; rw [norm_iteratedFDeriv_one] at h1
    rw [← fderiv_apply_one_eq_deriv, ← Real.norm_eq_abs]
    exact ((fderiv ℝ Ψ u).le_opNorm 1).trans (by simpa using h1)
  by_cases hne : Nonempty (KolmogorovIndex m)
  · set a₁ : ℝ := s₀ / 2; set a₂ : ℝ := (s₀ + t) / 2; set I : Set ℝ := Set.Ioo a₁ a₂
    have hI_mem : I ∈ 𝓝 s₀ := isOpen_Ioo.mem_nhds ⟨by dsimp [a₁]; linarith, by dsimp [a₂]; linarith⟩
    have ha₁_pos : 0 < a₁ := by dsimp [a₁]; linarith
    have ha₁_le_a₂ : a₁ ≤ a₂ := by dsimp [a₁, a₂]; linarith [hs₀.2]
    obtain ⟨K₀, _, hK₀⟩ := exists_uniform_dom_iteratedFDeriv_kolmogorovDensity hA₀ hB
      ha₁_pos ha₁_le_a₂ x 1 0
    obtain ⟨K₁, _, hK₁⟩ := exists_uniform_dom_iteratedFDeriv_kolmogorovDensity hA₀ hB
      ha₁_pos ha₁_le_a₂ x 0 1
    obtain ⟨K₂, _, hK₂⟩ := exists_uniform_dom_iteratedFDeriv_kolmogorovDensity hA₀ hB
      ha₁_pos ha₁_le_a₂ x 0 2
    obtain ⟨K_L, hKL_nn, hKL⟩ := norm_kolmogorovOp_kolmogorovSemigroup_le hA₀ hB
      (t₁ := t - a₂) (t₂ := t - a₁) (by dsimp [a₂]; linarith [hs₀.2]) (by linarith)
      hf_cont.aestronglyMeasurable hb
    let cB : ℝ := ‖(kolmogorovDriftMatrix B).toEuclideanLin.toContinuousLinearMap‖ * ‖x‖
    let cA : ℝ := (1 / 2 : ℝ) * ∑ i : Fin (m 0), ∑ j : Fin (m 0), |A₀ i j|
    let c_dom : ℝ := CΨ * (cB * K₁ + cA * K₂) + CΨ * K_L * K₀
    let W (y : KolmogorovSpace m) : ℝ :=
      ((1 : ℝ) + ‖y‖ ^ 2) ^ (-(Fintype.card (KolmogorovIndex m) + 1 : ℝ))
    let F s y := kolmogorovDensity A₀ B x s y 0 * Ψ (kolmogorovSemigroup A₀ B (t - s) f y)
    let F' s y :=
      kolmogorovOp A₀ B (fun x' ↦ kolmogorovDensity A₀ B x' s y 0) x *
          Ψ (kolmogorovSemigroup A₀ B (t - s) f y) +
        kolmogorovDensity A₀ B x s y 0 *
          (deriv Ψ (kolmogorovSemigroup A₀ B (t - s) f y) *
            (-kolmogorovOp A₀ B (kolmogorovSemigroup A₀ B (t - s) f) y))
    have hK₀_bd {s} (hs_Icc : s ∈ Set.Icc a₁ a₂) y :
        (1 + ‖y‖) * |kolmogorovDensity A₀ B x s y 0| ≤ K₀ * W y := by
      have h0 := hK₀ s hs_Icc y x (Metric.mem_ball_self zero_lt_one)
      rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_one] at h0
    have hterm1 {s} (hs_pos : 0 < s) (hs_Icc : s ∈ Set.Icc a₁ a₂) y :
        |kolmogorovOp A₀ B (fun x' ↦ kolmogorovDensity A₀ B x' s y 0) x *
          Ψ (kolmogorovSemigroup A₀ B (t - s) f y)| ≤ CΨ * (cB * K₁ + cA * K₂) * W y := by
      have h1 := hK₁ s hs_Icc y x (Metric.mem_ball_self zero_lt_one)
      have h2 := hK₂ s hs_Icc y x (Metric.mem_ball_self zero_lt_one)
      rw [pow_zero] at h1 h2
      have hL := abs_kolmogorovOp_kolmogorovDensity_le A₀ B hs_pos x y (K₁ := K₁) (K₂ := K₂)
        (by
          linarith [norm_nonneg (iteratedFDeriv ℝ 1 (fun x' ↦ kolmogorovDensity A₀ B x' s y 0) x)])
        (by
          linarith [norm_nonneg (iteratedFDeriv ℝ 2 (fun x' ↦ kolmogorovDensity A₀ B x' s y 0) x)])
      rw [abs_mul]
      exact (mul_le_mul hL (hΨ_bd _) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hterm2 {s} (hs_Icc : s ∈ Set.Icc a₁ a₂) (hts_Icc : t - s ∈ Set.Icc (t - a₂) (t - a₁)) y :
        |kolmogorovDensity A₀ B x s y 0 *
          (deriv Ψ (kolmogorovSemigroup A₀ B (t - s) f y) *
            (-kolmogorovOp A₀ B (kolmogorovSemigroup A₀ B (t - s) f) y))| ≤
          CΨ * K_L * K₀ * W y := by
      rw [abs_mul, abs_mul, abs_neg]
      calc |kolmogorovDensity A₀ B x s y 0| * (|deriv Ψ _| * |kolmogorovOp A₀ B _ y|)
          ≤ |kolmogorovDensity A₀ B x s y 0| * (CΨ * (K_L * (1 + ‖y‖))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (hΨ'_bd _) (hKL (t - s) hts_Icc y)
              (abs_nonneg _) hCΨ_nn) (abs_nonneg _)
        _ = CΨ * K_L * ((1 + ‖y‖) * |kolmogorovDensity A₀ B x s y 0|) := by ring
        _ ≤ CΨ * K_L * (K₀ * W y) :=
            mul_le_mul_of_nonneg_left (hK₀_bd hs_Icc y) (mul_nonneg hCΨ_nn hKL_nn)
        _ = CΨ * K_L * K₀ * W y := by ring
    have hs₀_Icc : s₀ ∈ Set.Icc a₁ a₂ := ⟨by dsimp [a₁]; linarith, by dsimp [a₂]; linarith [hs₀.2]⟩
    have hts₀_Icc : t - s₀ ∈ Set.Icc (t - a₂) (t - a₁) :=
      ⟨by dsimp [a₂]; linarith [hs₀.2], by dsimp [a₁]; linarith⟩
    have hcd_ts := contDiff_kolmogorovSemigroup_of_bounded hA₀ hB hts₀_pos
      hf_cont.aestronglyMeasurable hM_nn hb
    have hd_cont : Continuous (fun y ↦ kolmogorovDensity A₀ B x s₀ y 0) :=
      (continuous_kolmogorovDensity_prod A₀ B hs₀_pos).comp (continuous_const.prodMk continuous_id)
    have hΨ'_cont : Continuous (deriv Ψ) := hΨ.continuous_deriv (by norm_num)
    have hLg_cont := continuous_kolmogorovOp_of_contDiff A₀ B (hcd_ts.of_le (by simp))
    have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') hI_mem
      (by filter_upwards [hI_mem] with s hs
          have hts_pos : 0 < t - s := by dsimp [I, a₂] at hs; linarith [hs.2]
          exact (((continuous_kolmogorovDensity_prod A₀ B (lt_trans ha₁_pos hs.1)).comp
            (continuous_const.prodMk continuous_id)).mul (hΨ.continuous.comp
              (contDiff_kolmogorovSemigroup_of_bounded hA₀ hB hts_pos
                hf_cont.aestronglyMeasurable hM_nn hb).continuous)).aestronglyMeasurable)
      (((integrable_rpow_neg_card_succ (m := m)).const_mul (CΨ * K₀)).mono'
        (hd_cont.mul (hΨ.continuous.comp hcd_ts.continuous)).aestronglyMeasurable
        (ae_of_all _ fun y ↦ by
          have h0' : |kolmogorovDensity A₀ B x s₀ y 0| ≤ K₀ * W y :=
            (le_mul_of_one_le_left (abs_nonneg _) (by linarith [norm_nonneg y])).trans
              (hK₀_bd hs₀_Icc y)
          rw [Real.norm_eq_abs, abs_mul, mul_comm]
          exact (mul_le_mul (hΨ_bd _) h0' (abs_nonneg _) hCΨ_nn).trans_eq (by ring)))
      (((continuous_kolmogorovOp_kolmogorovDensity hA₀ hB hs₀_pos x).mul
          (hΨ.continuous.comp hcd_ts.continuous)).add
        (hd_cont.mul ((hΨ'_cont.comp hcd_ts.continuous).mul hLg_cont.neg))).aestronglyMeasurable
      (ae_of_all _ fun y s hs ↦ by
        dsimp only [F', c_dom]; rw [Real.norm_eq_abs]
        exact (abs_add_le _ _).trans ((add_le_add
          (hterm1 (lt_trans ha₁_pos hs.1) (Set.Ioo_subset_Icc_self hs) y)
          (hterm2 (Set.Ioo_subset_Icc_self hs) ⟨by linarith [hs.2], by linarith [hs.1]⟩ y)).trans_eq
            (by ring)))
      ((integrable_rpow_neg_card_succ (m := m)).const_mul c_dom)
      (ae_of_all _ fun y s hs ↦ by
        have hts_pos : 0 < t - s := by dsimp [I, a₂] at hs; linarith [hs.2]
        have hd_ts : HasDerivAt (fun s' : ℝ ↦ kolmogorovSemigroup A₀ B (t - s') f y)
            (-kolmogorovOp A₀ B (kolmogorovSemigroup A₀ B (t - s) f) y) s := by
          simpa only [Function.comp_def, mul_neg, mul_one] using
            (hasDerivAt_kolmogorovSemigroup_time_of_bounded hA₀ hB hts_pos
              hf_cont.aestronglyMeasurable hb y).comp s ((hasDerivAt_id s).const_sub t)
        exact (hasDerivAt_kolmogorovDensity_time hA₀ hB (lt_trans ha₁_pos hs.1) x y).mul
          (((hΨ.differentiable (by norm_num) _).hasDerivAt).comp s hd_ts))).2
    have hcongr : (fun s : ℝ ↦ ∫ y, F s y) =ᶠ[𝓝 s₀] fun s : ℝ ↦
        kolmogorovSemigroup A₀ B s (fun y ↦ Ψ (kolmogorovSemigroup A₀ B (t - s) f y)) x := by
      filter_upwards [hI_mem] with s hs
      exact (kolmogorovSemigroup_eq_integral_density hA₀ hB (lt_trans ha₁_pos hs.1) _ x).symm
    refine (hmain.congr_of_eventuallyEq hcongr.symm).congr_deriv ?_
    set g : KolmogorovSpace m → ℝ := kolmogorovSemigroup A₀ B (t - s₀) f
    obtain ⟨D₁, _, hD₁⟩ := exists_uniform_iteratedFDeriv_kolmogorovSemigroup_le hA₀ hB
      hts₀_pos le_rfl hf_cont.aestronglyMeasurable hb 1
    obtain ⟨D₂, _, hD₂⟩ := exists_uniform_iteratedFDeriv_kolmogorovSemigroup_le hA₀ hB
      hts₀_pos le_rfl hf_cont.aestronglyMeasurable hb 2
    obtain ⟨D₃, _, hD₃⟩ := exists_uniform_iteratedFDeriv_kolmogorovSemigroup_le hA₀ hB
      hts₀_pos le_rfl hf_cont.aestronglyMeasurable hb 3
    obtain ⟨hH_cd, B₀, B₁, B₂, B₃, hB₀, hB₁, hB₂, hB₃⟩ :=
      exists_comp_contDiff_bounds hΨ hCΨ (hcd_ts.of_le (by simp))
        (hD₁ (t - s₀) ⟨le_rfl, le_rfl⟩) (hD₂ (t - s₀) ⟨le_rfl, le_rfl⟩)
        (hD₃ (t - s₀) ⟨le_rfl, le_rfl⟩)
    have h1_int : Integrable (fun y ↦
        kolmogorovOp A₀ B (fun x' ↦ kolmogorovDensity A₀ B x' s₀ y 0) x * (Ψ ∘ g) y) volume :=
      ((integrable_rpow_neg_card_succ (m := m)).const_mul (CΨ * (cB * K₁ + cA * K₂))).mono'
        ((continuous_kolmogorovOp_kolmogorovDensity hA₀ hB hs₀_pos x).mul
          hH_cd.continuous).aestronglyMeasurable
        (ae_of_all _ fun y ↦ Real.norm_eq_abs _ ▸ hterm1 hs₀_pos hs₀_Icc y)
    have h2_int : Integrable (fun y ↦
        kolmogorovDensity A₀ B x s₀ y 0 * (deriv Ψ (g y) * (-kolmogorovOp A₀ B g y))) volume :=
      ((integrable_rpow_neg_card_succ (m := m)).const_mul (CΨ * K_L * K₀)).mono'
        (hd_cont.mul ((hΨ'_cont.comp hcd_ts.continuous).mul hLg_cont.neg)).aestronglyMeasurable
        (ae_of_all _ fun y ↦ Real.norm_eq_abs _ ▸ hterm2 hs₀_Icc hts₀_Icc y)
    have hsplit : ∫ y, F' s₀ y = kolmogorovOp A₀ B (kolmogorovSemigroup A₀ B s₀ (Ψ ∘ g)) x +
        kolmogorovSemigroup A₀ B s₀ (fun y ↦ deriv Ψ (g y) * (-kolmogorovOp A₀ B g y)) x := by
      change ∫ y, (kolmogorovOp A₀ B (fun x' ↦ kolmogorovDensity A₀ B x' s₀ y 0) x * (Ψ ∘ g) y +
          kolmogorovDensity A₀ B x s₀ y 0 * (deriv Ψ (g y) * (-kolmogorovOp A₀ B g y))) = _
      rw [integral_add h1_int h2_int, ← kolmogorovSemigroup_eq_integral_density hA₀ hB hs₀_pos
        (fun y ↦ deriv Ψ (g y) * (-kolmogorovOp A₀ B g y)) x]
      congr 1
      rw [kolmogorovOp_kolmogorovSemigroup_eq_integral_density hA₀ hB hs₀_pos
        hH_cd.continuous.aestronglyMeasurable (d := 0) hCΨ_nn
        (fun y ↦ (hΨ_bd _).trans (by linarith))]
      exact integral_congr_ae (ae_of_all _ fun y ↦ mul_comm _ _)
    have hLH_int : Integrable (kolmogorovOp A₀ B (Ψ ∘ g)) (kolmogorovMeasure A₀ B s₀ x) := by
      have hH2 : ContDiff ℝ 2 (Ψ ∘ g) := hH_cd.of_le (by norm_num)
      let cB' := ‖(kolmogorovDriftMatrix B).toEuclideanLin.toContinuousLinearMap‖ * B₁
      let cA' := cA * B₂
      have hB₁_nn : 0 ≤ B₁ := (norm_nonneg _).trans (hB₁ 0)
      have hB₂_nn : 0 ≤ B₂ := (norm_nonneg _).trans (hB₂ 0)
      have hcA_nn : 0 ≤ cA :=
        mul_nonneg (by norm_num)
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      refine integrable_kolmogorovMeasure_of_norm_bound hA₀ hB s₀ x
        (continuous_kolmogorovOp_of_contDiff A₀ B hH2) (C := max cB' cA') (k := 1)
        (by dsimp only [cB', cA']; positivity) fun y ↦ ?_
      have ha := abs_kolmogorovOp_le_iteratedFDeriv A₀ B hH2 y
      rw [norm_iteratedFDeriv_one] at ha
      have hstep : |kolmogorovOp A₀ B (Ψ ∘ g) y| ≤ cB' * ‖y‖ + cA' :=
        ha.trans (add_le_add (mul_le_mul_of_nonneg_left (hB₁ y) (by positivity))
          (mul_le_mul_of_nonneg_left (hB₂ y) hcA_nn) |>.trans_eq (by dsimp [cB', cA', cA]; ring))
      rw [pow_one]; nlinarith [le_max_left cB' cA', le_max_right cB' cA', norm_nonneg y]
    have hneg_int : Integrable (fun y ↦ deriv Ψ (g y) * (-kolmogorovOp A₀ B g y))
        (kolmogorovMeasure A₀ B s₀ x) :=
      integrable_kolmogorovMeasure_of_norm_bound hA₀ hB s₀ x
        ((hΨ'_cont.comp hcd_ts.continuous).mul hLg_cont.neg) (C := CΨ * K_L) (k := 1)
        (mul_nonneg hCΨ_nn hKL_nn) fun y ↦ by
          rw [abs_mul, abs_neg, pow_one, mul_assoc]
          exact mul_le_mul (hΨ'_bd _) (hKL (t - s₀) hts₀_Icc y) (abs_nonneg _) hCΨ_nn
    rw [hsplit, kolmogorovOp_kolmogorovSemigroup_comm_of_contDiff_bounded hA₀ hB hs₀_pos.le
        hH_cd hB₀ hB₁ hB₂ hB₃ x,
      ← kolmogorovSemigroup_add (A₀ := A₀) (B := B) hLH_int hneg_int]
    congr 1; ext y
    rw [kolmogorovOp_comp A₀ B (hcd_ts.of_le (by simp)) (hΨ.of_le (by norm_num)) y]; ring
  · have hconst : (fun s ↦ kolmogorovSemigroup A₀ B s
          (fun y ↦ Ψ (kolmogorovSemigroup A₀ B (t - s) f y)) x) = fun _ ↦ Ψ (f 0) :=
      funext fun s ↦ by
        rw [kolmogorovSemigroup_eq_const_of_isEmpty hne hA₀ hB _ s x,
          kolmogorovSemigroup_eq_const_of_isEmpty hne hA₀ hB f (t - s) 0]
    have hrhs0 : kolmogorovSemigroup A₀ B s₀
        (fun y ↦ deriv (deriv Ψ) (kolmogorovSemigroup A₀ B (t - s₀) f y) *
          kolmogorovGamma A₀ (kolmogorovSemigroup A₀ B (t - s₀) f) y) x = 0 := by
      rw [kolmogorovSemigroup_eq_const_of_isEmpty hne hA₀ hB]; rw [not_nonempty_iff] at hne
      have : Subsingleton (KolmogorovSpace m) := ⟨fun a b ↦ by ext i; exact (IsEmpty.false i).elim⟩
      have hgrad0 : gradient (kolmogorovSemigroup A₀ B (t - s₀) f) 0 = 0 := Subsingleton.elim _ _
      rw [kolmogorovGamma_apply, kolmogorovBlockGrad_apply, hgrad0, map_zero,
        kolmogorovNormA0Sq_zero, mul_zero, mul_zero]
    rw [hconst, hrhs0]; exact hasDerivAt_const s₀ (Ψ (f 0))

private lemma semigroup_phi_interpolation (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) (ht : 0 ≤ t)
    (hf_cont : Continuous f) {a b ε : ℝ} (hε : 0 < ε) (hfa : ∀ y, a ≤ f y) (hfb : ∀ y, f y ≤ b)
    {Φ : ℝ → ℝ} (hΦ : ∀ u ∈ Set.Ioo (a - ε) (b + ε), ContDiffAt ℝ 3 Φ u)
    (hΦ''_nn : ∀ u ∈ Set.Icc a b, 0 ≤ deriv (deriv Φ) u)
    (x : KolmogorovSpace m) :
    (kolmogorovSemigroup A₀ B t (fun y ↦ Φ (f y)) x - Φ (kolmogorovSemigroup A₀ B t f x) =
      ∫ s in (0 : ℝ)..t, kolmogorovSemigroup A₀ B s
        (fun y ↦ deriv (deriv Φ) (kolmogorovSemigroup A₀ B (t - s) f y) *
          kolmogorovGamma A₀ (kolmogorovSemigroup A₀ B (t - s) f) y) x) ∧
    IntervalIntegrable (fun s ↦ kolmogorovSemigroup A₀ B s
        (fun y ↦ deriv (deriv Φ) (kolmogorovSemigroup A₀ B (t - s) f y) *
          kolmogorovGamma A₀ (kolmogorovSemigroup A₀ B (t - s) f) y) x) volume 0 t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [kolmogorovSemigroup_zero]
  · have hM_bd y : |f y| ≤ max |a| |b| := abs_le_max_abs_of_Icc (hfa y) (hfb y)
    obtain ⟨Ψ, hΨ, hΨ_eq, CΨ, hCΨ_nn, hCΨ⟩ :=
      exists_contDiff_cutoff_on_Icc hε ((hfa 0).trans (hfb 0)) hΦ
    have hΨ_bd u : |Ψ u| ≤ CΨ := by
      simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hCΨ 0 (by omega) u
    have hrange s y : kolmogorovSemigroup A₀ B s f y ∈ Set.Icc a b :=
      kolmogorovSemigroup_range_Icc hA₀ hB s hf_cont.aestronglyMeasurable hfa hfb y
    have hΨ_eq_Icc u (hu : u ∈ Set.Icc a b) : Ψ u = Φ u :=
      hΨ_eq ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hΨ_d2_eq u (hu : u ∈ Set.Icc a b) : deriv (deriv Ψ) u = deriv (deriv Φ) u := by
      have hev1 : deriv Ψ =ᶠ[𝓝 u] deriv Φ := by
        filter_upwards [isOpen_Ioo.mem_nhds
          (show u ∈ Set.Ioo (a - ε / 4) (b + ε / 4) from ⟨by linarith [hu.1], by linarith [hu.2]⟩)]
          with v hv
        exact (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hv) hΨ_eq).deriv_eq
      exact hev1.deriv_eq
    let φ s := kolmogorovSemigroup A₀ B s (fun y ↦ Ψ (kolmogorovSemigroup A₀ B (t - s) f y)) x
    let φ' s := kolmogorovSemigroup A₀ B s
      (fun y ↦ deriv (deriv Φ) (kolmogorovSemigroup A₀ B (t - s) f y) *
        kolmogorovGamma A₀ (kolmogorovSemigroup A₀ B (t - s) f) y) x
    have hφ_cont : ContinuousOn φ (Set.Icc 0 t) :=
      continuousOn_semigroup_comp_interpolation hA₀ hB ht_pos hf_cont hM_bd hΨ.continuous hΨ_bd x
    have hφ_deriv s (hs : s ∈ Set.Ioo 0 t) : HasDerivAt φ (φ' s) s :=
      (hasDerivAt_semigroup_comp_interpolation hA₀ hB hf_cont hM_bd hΨ hCΨ_nn hCΨ hs x).congr_deriv
        (by dsimp only [φ']; congr 1; ext y; rw [hΨ_d2_eq _ (hrange (t - s) y)])
    have hφ'_nn s (_ : s ∈ Set.Ioo 0 t) : 0 ≤ φ' s :=
      kolmogorovSemigroup_nonneg _ _ fun y ↦
        mul_nonneg (hΦ''_nn _ (hrange (t - s) y)) (kolmogorovGamma_nonneg hA₀.posSemidef _ _)
    have hftc := TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg
      ht hφ_cont hφ_deriv hφ'_nn
    have hφt : φ t = kolmogorovSemigroup A₀ B t (fun y ↦ Φ (f y)) x := by
      dsimp only [φ]; rw [sub_self]; congr 1; ext y
      rw [kolmogorovSemigroup_zero, hΨ_eq_Icc (f y) ⟨hfa y, hfb y⟩]
    have hφ0 : φ 0 = Φ (kolmogorovSemigroup A₀ B t f x) := by
      dsimp only [φ]; rw [kolmogorovSemigroup_zero, sub_zero, hΨ_eq_Icc _ (hrange t x)]
    rw [hφt, hφ0] at hftc
    exact ⟨hftc.symm, (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
      (intervalIntegral.integrableOn_deriv_of_nonneg hφ_cont hφ_deriv hφ'_nn)⟩

private lemma poincare_interpolation_and_integrable (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) (ht : 0 ≤ t) (hf_cont : Continuous f)
    {M : ℝ} (hb : ∀ y, |f y| ≤ M) (x : KolmogorovSpace m) :
    (kolmogorovSemigroup A₀ B t (fun y ↦ (f y) ^ 2) x - (kolmogorovSemigroup A₀ B t f x) ^ 2 =
      2 * ∫ s in (0 : ℝ)..t,
        kolmogorovSemigroup A₀ B s (kolmogorovGamma A₀ (kolmogorovSemigroup A₀ B (t - s) f)) x) ∧
    IntervalIntegrable (fun s ↦
      2 * kolmogorovSemigroup A₀ B s
        (kolmogorovGamma A₀ (kolmogorovSemigroup A₀ B (t - s) f)) x) volume 0 t := by
  have h1 : deriv (fun u : ℝ ↦ u ^ 2) = fun u ↦ 2 * u := funext fun u ↦ by simp
  have h2 : deriv (deriv (fun u : ℝ ↦ u ^ 2)) = fun _ ↦ (2 : ℝ) := funext fun u ↦ by
    rw [h1]; exact ((hasDerivAt_id' u).const_mul (2 : ℝ)).congr_deriv (mul_one 2) |>.deriv
  have hint := semigroup_phi_interpolation hA₀ hB ht hf_cont (a := -M) (b := M) (ε := 1)
    zero_lt_one (fun y ↦ (abs_le.mp (hb y)).1) (fun y ↦ (abs_le.mp (hb y)).2)
    (Φ := fun u ↦ u ^ 2) (fun _ _ ↦ (contDiff_id.pow 2).contDiffAt)
    (fun _ _ ↦ by rw [h2]; norm_num) x
  simpa only [h2, kolmogorovSemigroup_const_mul, intervalIntegral.integral_const_mul] using hint

private lemma logSobolev_interpolation_and_integrable (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) (ht : 0 ≤ t) (hf_cont : Continuous f)
    {δ M : ℝ} (hδ : 0 < δ) (hf_lb : ∀ y, δ ≤ f y) (hf_ub : ∀ y, f y ≤ M)
    (x : KolmogorovSpace m) :
    (kolmogorovSemigroup A₀ B t (fun y ↦ f y * Real.log (f y)) x -
        kolmogorovSemigroup A₀ B t f x * Real.log (kolmogorovSemigroup A₀ B t f x) =
      ∫ s in (0 : ℝ)..t, kolmogorovSemigroup A₀ B s
        (fun y ↦ kolmogorovSemigroup A₀ B (t - s) f y *
          kolmogorovGamma A₀ (fun z ↦ Real.log (kolmogorovSemigroup A₀ B (t - s) f z)) y) x) ∧
    IntervalIntegrable (fun s ↦ kolmogorovSemigroup A₀ B s
      (fun y ↦ kolmogorovSemigroup A₀ B (t - s) f y *
        kolmogorovGamma A₀ (fun z ↦ Real.log (kolmogorovSemigroup A₀ B (t - s) f z)) y) x)
      volume 0 t := by
  have hΦ_d2 u : deriv (deriv (fun v : ℝ ↦ v * Real.log v)) u = u⁻¹ := by
    simpa [Function.iterate_succ_apply'] using Real.deriv2_mul_log u
  have hint := semigroup_phi_interpolation hA₀ hB ht hf_cont (a := δ) (b := M) (ε := δ / 2)
    (by positivity) hf_lb hf_ub (Φ := fun v : ℝ ↦ v * Real.log v)
    (fun u hu ↦ contDiffAt_id.mul (Real.contDiffAt_log.mpr (by linarith [hu.1])))
    (fun u hu ↦ by rw [hΦ_d2]; exact inv_nonneg.mpr (hδ.le.trans hu.1)) x
  have hae : ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 t →
      kolmogorovSemigroup A₀ B s (fun y ↦ deriv (deriv (fun v : ℝ ↦ v * Real.log v))
          (kolmogorovSemigroup A₀ B (t - s) f y) *
        kolmogorovGamma A₀ (kolmogorovSemigroup A₀ B (t - s) f) y) x =
      kolmogorovSemigroup A₀ B s (fun y ↦ kolmogorovSemigroup A₀ B (t - s) f y *
        kolmogorovGamma A₀ (fun z ↦ Real.log (kolmogorovSemigroup A₀ B (t - s) f z)) y) x := by
    filter_upwards [ae_iff.mpr (show volume {s : ℝ | ¬ s ≠ t} = 0 by simp)] with s hst hs_mem
    rw [Set.uIoc_of_le ht] at hs_mem
    have hg_cd := contDiff_kolmogorovSemigroup_of_bounded hA₀ hB
      (sub_pos.mpr (lt_of_le_of_ne hs_mem.2 hst)) hf_cont.aestronglyMeasurable
      (by positivity) (fun y ↦ abs_le_max_abs_of_Icc (hf_lb y) (hf_ub y))
    congr 1; ext y
    have hg_pos := hδ.trans_le (kolmogorovSemigroup_range_Icc hA₀ hB (t - s)
      hf_cont.aestronglyMeasurable hf_lb hf_ub y).1
    rw [hΦ_d2, kolmogorovGamma_log_comp (hg_cd.differentiable (by simp) y) hg_pos]
  exact ⟨hint.1.trans (intervalIntegral.integral_congr_ae hae),
    hint.2.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hae)⟩

/-! ### 2. Semigroup Interpolation Identities (`[BGL14, Page 207]` and `[BGL14, Prop. 5.5.3]`) -/

/-- **Bakry–Émery variance semigroup interpolation** (`[BGL14, Page 207]`, `main.tex` line 466):
for $t \ge 0$ and any bounded continuous observable $f$,
$P_t(f^2)(x) - (P_t f(x))^2 = 2 \int_0^t P_s(\Gamma(P_{t-s} f))(x) \, ds$. -/
theorem poincare_semigroup_interpolation (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) (ht : 0 ≤ t) (hf_cont : Continuous f)
    {M : ℝ} (hb : ∀ y, |f y| ≤ M) (x : KolmogorovSpace m) :
    kolmogorovSemigroup A₀ B t (fun y ↦ (f y) ^ 2) x - (kolmogorovSemigroup A₀ B t f x) ^ 2 =
      2 * ∫ s in (0 : ℝ)..t,
        kolmogorovSemigroup A₀ B s (kolmogorovGamma A₀ (kolmogorovSemigroup A₀ B (t - s) f)) x :=
  (poincare_interpolation_and_integrable hA₀ hB ht hf_cont hb x).1

/-- **Bakry–Émery entropy semigroup interpolation** (`[BGL14, Proposition 5.5.3]`, `main.tex`
line 506): for $t \ge 0$ and any uniformly positive bounded continuous observable $f$,
$P_t(f \ln f)(x) - P_t f(x) \ln P_t f(x) =
\int_0^t P_s(P_{t-s} f \cdot \Gamma(\ln P_{t-s} f))(x) \, ds$. -/
theorem logSobolev_semigroup_interpolation (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) (ht : 0 ≤ t) (hf_cont : Continuous f)
    {δ M : ℝ} (hδ : 0 < δ) (hf_lb : ∀ y, δ ≤ f y) (hf_ub : ∀ y, f y ≤ M)
    (x : KolmogorovSpace m) :
    kolmogorovSemigroup A₀ B t (fun y ↦ f y * Real.log (f y)) x -
        kolmogorovSemigroup A₀ B t f x * Real.log (kolmogorovSemigroup A₀ B t f x) =
      ∫ s in (0 : ℝ)..t,
        kolmogorovSemigroup A₀ B s
          (fun y ↦ kolmogorovSemigroup A₀ B (t - s) f y *
            kolmogorovGamma A₀ (fun z ↦ Real.log (kolmogorovSemigroup A₀ B (t - s) f z)) y) x :=
  (logSobolev_interpolation_and_integrable hA₀ hB ht hf_cont hδ hf_lb hf_ub x).1


/-- Interval integrability of the integrand in `poincare_semigroup_interpolation`. -/
theorem intervalIntegrable_poincare_interpolation (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) (ht : 0 ≤ t) (hf_cont : Continuous f)
    {M : ℝ} (hb : ∀ y, |f y| ≤ M) (x : KolmogorovSpace m) :
    IntervalIntegrable (fun s ↦
      2 * kolmogorovSemigroup A₀ B s
        (kolmogorovGamma A₀ (kolmogorovSemigroup A₀ B (t - s) f)) x) volume 0 t :=
  (poincare_interpolation_and_integrable hA₀ hB ht hf_cont hb x).2

/-- Interval integrability of the integrand in `logSobolev_semigroup_interpolation`. -/
theorem intervalIntegrable_logSobolev_interpolation (hA₀ : A₀.PosDef)
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) (ht : 0 ≤ t) (hf_cont : Continuous f)
    {δ M : ℝ} (hδ : 0 < δ) (hf_lb : ∀ y, δ ≤ f y) (hf_ub : ∀ y, f y ≤ M)
    (x : KolmogorovSpace m) :
    IntervalIntegrable (fun s ↦ kolmogorovSemigroup A₀ B s
      (fun y ↦ kolmogorovSemigroup A₀ B (t - s) f y *
        kolmogorovGamma A₀ (fun z ↦ Real.log (kolmogorovSemigroup A₀ B (t - s) f z)) y) x)
      volume 0 t :=
  (logSobolev_interpolation_and_integrable hA₀ hB ht hf_cont hδ hf_lb hf_ub x).2

end SemigroupInterpolation

end Papers.arxiv_2411_13788
