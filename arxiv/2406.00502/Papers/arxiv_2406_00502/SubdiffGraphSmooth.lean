module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Phuc Hau Luu, Hanlin Yu, Bernardo
   Williams, Petrus Mikkola, Marcelo Hartmann, Kai Puolamäki, Arto Klami,
   "Non-geodesically-convex optimization in the Wasserstein space", arXiv:2406.00502v3,
   https://arxiv.org/abs/2406.00502. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00502.Defs
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2406_00502.SubdiffGraph
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Smooth-Test Weak-Convergence Form of Subdifferential Graph Closedness

This module establishes the compactly supported smooth test-function ($C_c^\infty(\mathbb{R}^d)$)
weak-convergence form of closedness of the Fréchet subdifferential graph (`thm:closesubdiff`,
`eq:weakconvergence`) in `arXiv:2406.00502v3`. Starting from weak convergence tested against
$\psi \in C_c^\infty(\mathbb{R}^d)$, smooth cutoff and shrinking-bump mollification combined with
uniform second-moment tail bounds upgrade convergence to all bounded continuous test vector fields,
yielding $\xi \in \partial_F^- \varphi(\mu)$ via `mem_frechetSubdiff_of_tendsto_weak`.

## Main declarations

* `Papers.«arxiv-2406.00502».mem_frechetSubdiff_of_tendsto_weak_smoothCompact_pairing`: pairing form
  tested against $\psi(x) v$ for $\psi \in C_c^\infty(\mathbb{R}^d)$ and $v \in \mathbb{R}^d$.
* `Papers.«arxiv-2406.00502».mem_frechetSubdiff_of_tendsto_weak_smoothCompact`: Bochner-integral
  form tested against $\psi \in C_c^\infty(\mathbb{R}^d)$ matching `eq:weakconvergence`.

## Source correspondence

* `arXiv:2406.00502v3` (`plain.tex`): `\label{thm:closesubdiff}` and
  `\label{eq:weakconvergence}` (lines 1137–1150).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2406_00502

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction RealInnerProductSpace

/-! ### Compactly supported smooth test weak-convergence bridge (`thm:closesubdiff`) -/

private lemma integral_compl_closedBall_norm_le {d : ℕ} (σ : WSpace d) {R : ℝ}
    (hR : 0 < R) (η : Lp (EucSpace d) 2 (wMeasure σ)) :
    ∫ x in (closedBall (0 : EucSpace d) R)ᶜ, ‖η x‖ ∂(wMeasure σ) ≤
      ‖η‖ * Real.sqrt (wSecondMoment σ / R ^ 2) := by
  set S : Set (EucSpace d) := (closedBall (0 : EucSpace d) R)ᶜ
  have hS : MeasurableSet S := isClosed_closedBall.measurableSet.compl
  have hL2 : MemLp (fun x ↦ ‖η x‖) 2 (wMeasure σ) := (Lp.memLp η).norm
  have h_ind : MemLp (S.indicator fun _ : EucSpace d ↦ (1 : ℝ)) 2 (wMeasure σ) :=
    (memLp_const (1 : ℝ)).indicator hS.nullMeasurableSet
  have hmul : ∫ x, ‖η x‖ * S.indicator (fun _ ↦ (1 : ℝ)) x ∂(wMeasure σ) =
      ∫ x in S, ‖η x‖ ∂(wMeasure σ) := by
    rw [← integral_indicator hS]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ S <;> simp [hx]
  have hpq : (2 : ℝ).HolderConjugate 2 := (Real.holderConjugate_iff).2 ⟨by norm_num, by norm_num⟩
  have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (.of_forall fun _ ↦ norm_nonneg _)
    (.of_forall fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    (by simpa [ENNReal.ofReal_ofNat] using hL2)
    (by simpa [ENNReal.ofReal_ofNat] using h_ind)
  rw [hmul] at hcs
  have hnorm_sq : ∫ x, ‖η x‖ ^ (2 : ℝ) ∂(wMeasure σ) = ‖η‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.rpow_two, real_inner_self_eq_norm_sq]
  have hind_sq : ∫ x, (S.indicator (fun _ : EucSpace d ↦ (1 : ℝ)) x) ^ (2 : ℝ) ∂(wMeasure σ) =
      (wMeasure σ).real S := by
    have hpt : (fun x ↦ (S.indicator (fun _ : EucSpace d ↦ (1 : ℝ)) x) ^ (2 : ℝ)) =
        S.indicator (1 : EucSpace d → ℝ) := by
      ext x
      by_cases hx : x ∈ S <;> simp [hx]
    rw [hpt, integral_indicator_one hS]
  have hmarkov : (wMeasure σ).real S ≤ wSecondMoment σ / R ^ 2 := by
    have hle : R ^ 2 * (wMeasure σ).real {x : EucSpace d | R ^ 2 ≤ ‖x‖ ^ 2} ≤
        wSecondMoment σ := by
      rw [wSecondMoment_def]
      exact MeasureTheory.mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
        (integrable_norm_sq_wMeasure σ) (R ^ 2)
    have hsub : S ⊆ {x : EucSpace d | R ^ 2 ≤ ‖x‖ ^ 2} := fun x hx ↦ by
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hx
      rw [Set.mem_ofPred_eq]
      exact sq_le_sq' (by linarith [norm_nonneg x]) hx.le
    have hm_le : (wMeasure σ).real S ≤ (wMeasure σ).real {x : EucSpace d | R ^ 2 ≤ ‖x‖ ^ 2} :=
      measureReal_mono hsub
    rw [le_div_iff₀ (sq_pos_of_pos hR)]
    linarith [mul_le_mul_of_nonneg_left hm_le (sq_nonneg R)]
  have hleft : (∫ x, ‖η x‖ ^ (2 : ℝ) ∂(wMeasure σ)) ^ (1 / (2 : ℝ)) = ‖η‖ := by
    rw [hnorm_sq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
  have hright : (∫ x, (S.indicator (fun _ : EucSpace d ↦ (1 : ℝ)) x) ^ (2 : ℝ) ∂(wMeasure σ)) ^
      (1 / (2 : ℝ)) ≤ Real.sqrt (wSecondMoment σ / R ^ 2) := by
    rw [hind_sq, ← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt hmarkov
  refine hcs.trans ?_
  rw [hleft]
  exact mul_le_mul_of_nonneg_left hright (norm_nonneg _)

private lemma integral_norm_mul_sub_le {d : ℕ} (σ : WSpace d) {R M : ℝ} (hR : 1 < R) (hM : 0 ≤ M)
    {η : Lp (EucSpace d) 2 (wMeasure σ)} {f g : EucSpace d → ℝ}
    (hf : AEStronglyMeasurable f (wMeasure σ)) (hg : AEStronglyMeasurable g (wMeasure σ))
    (hfb : ∀ x, |f x| ≤ M) (hgb : ∀ x, |g x| ≤ M)
    {δ : ℝ} (hδ : ∀ x ∈ closedBall (0 : EucSpace d) (R - 1), |f x - g x| ≤ δ) :
    ∫ x, |f x - g x| * ‖η x‖ ∂(wMeasure σ) ≤
      δ * ‖η‖ + (2 * M) * ‖η‖ * Real.sqrt (wSecondMoment σ / (R - 1) ^ 2) := by
  set K : Set (EucSpace d) := closedBall (0 : EucSpace d) (R - 1)
  have hK : MeasurableSet K := isClosed_closedBall.measurableSet
  have hη1 : Integrable (fun x ↦ ‖η x‖) (wMeasure σ) :=
    ((Lp.memLp η).integrable one_le_two).norm
  have h_fg_abs : Integrable (fun x ↦ |f x - g x| * ‖η x‖) (wMeasure σ) := by
    refine (hη1.const_mul (2 * M)).mono' ((hf.sub hg).norm.mul (Lp.aestronglyMeasurable η).norm)
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith [hfb x, hgb x]))
      (norm_nonneg _)
  have h_in : ∫ x in K, |f x - g x| * ‖η x‖ ∂(wMeasure σ) ≤ δ * ‖η‖ := by
    have h1 : ∫ x in K, |f x - g x| * ‖η x‖ ∂(wMeasure σ) ≤
        ∫ x, δ * ‖η x‖ ∂(wMeasure σ) := by
      have h_res : IntegrableOn (fun x ↦ δ * ‖η x‖) K (wMeasure σ) :=
        (hη1.const_mul δ).integrableOn
      have h_le1 : ∫ x in K, |f x - g x| * ‖η x‖ ∂(wMeasure σ) ≤
          ∫ x in K, δ * ‖η x‖ ∂(wMeasure σ) :=
        setIntegral_mono_on h_fg_abs.integrableOn h_res hK fun x hx ↦
          mul_le_mul_of_nonneg_right (hδ x hx) (norm_nonneg _)
      have h_le2 : ∫ x in K, δ * ‖η x‖ ∂(wMeasure σ) ≤ ∫ x, δ * ‖η x‖ ∂(wMeasure σ) := by
        have hδnn : 0 ≤ δ := (abs_nonneg _).trans (hδ 0 (mem_closedBall_self (by linarith)))
        exact setIntegral_le_integral (hη1.const_mul δ) (.of_forall fun _ ↦ by positivity)
      exact h_le1.trans h_le2
    have hη_le : ∫ x, ‖η x‖ ∂(wMeasure σ) ≤ ‖η‖ := by
      have hpq : (2 : ℝ).HolderConjugate 2 :=
        (Real.holderConjugate_iff).2 ⟨by norm_num, by norm_num⟩
      have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
        (.of_forall fun _ ↦ norm_nonneg _) (.of_forall fun _ ↦ zero_le_one)
        (by simpa [ENNReal.ofReal_ofNat] using (Lp.memLp η).norm)
        (by simpa [ENNReal.ofReal_ofNat] using memLp_const (1 : ℝ))
      simp only [mul_one, Real.rpow_two, one_pow, integral_const, probReal_univ, smul_eq_mul,
        Real.one_rpow] at hcs
      have hnorm_sq : ∫ x, ‖η x‖ ^ 2 ∂(wMeasure σ) = ‖η‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        rw [real_inner_self_eq_norm_sq]
      rw [hnorm_sq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)] at hcs
      exact hcs
    have hδnn : 0 ≤ δ := (abs_nonneg _).trans (hδ 0 (mem_closedBall_self (by linarith)))
    calc ∫ x in K, |f x - g x| * ‖η x‖ ∂(wMeasure σ)
        ≤ ∫ x, δ * ‖η x‖ ∂(wMeasure σ) := h1
      _ = δ * ∫ x, ‖η x‖ ∂(wMeasure σ) := integral_const_mul _ _
      _ ≤ δ * ‖η‖ := mul_le_mul_of_nonneg_left hη_le hδnn
  have h_out : ∫ x in Kᶜ, |f x - g x| * ‖η x‖ ∂(wMeasure σ) ≤
      (2 * M) * ‖η‖ * Real.sqrt (wSecondMoment σ / (R - 1) ^ 2) := by
    have h_res2 : IntegrableOn (fun x ↦ (2 * M) * ‖η x‖) Kᶜ (wMeasure σ) :=
      (hη1.const_mul (2 * M)).integrableOn
    have h_mono : ∫ x in Kᶜ, |f x - g x| * ‖η x‖ ∂(wMeasure σ) ≤
        ∫ x in Kᶜ, (2 * M) * ‖η x‖ ∂(wMeasure σ) :=
      setIntegral_mono_on h_fg_abs.integrableOn h_res2 hK.compl fun x _ ↦
        mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith [hfb x, hgb x]))
          (norm_nonneg _)
    rw [integral_const_mul] at h_mono
    have htail := integral_compl_closedBall_norm_le σ (sub_pos.2 hR) η
    calc ∫ x in Kᶜ, |f x - g x| * ‖η x‖ ∂(wMeasure σ)
        ≤ (2 * M) * ∫ x in Kᶜ, ‖η x‖ ∂(wMeasure σ) := h_mono
      _ ≤ (2 * M) * (‖η‖ * Real.sqrt (wSecondMoment σ / (R - 1) ^ 2)) :=
          mul_le_mul_of_nonneg_left htail (by positivity)
      _ = (2 * M) * ‖η‖ * Real.sqrt (wSecondMoment σ / (R - 1) ^ 2) := by ring
  calc ∫ x, |f x - g x| * ‖η x‖ ∂(wMeasure σ)
      = (∫ x in K, |f x - g x| * ‖η x‖ ∂(wMeasure σ)) +
          ∫ x in Kᶜ, |f x - g x| * ‖η x‖ ∂(wMeasure σ) := (integral_add_compl hK h_fg_abs).symm
    _ ≤ δ * ‖η‖ + (2 * M) * ‖η‖ * Real.sqrt (wSecondMoment σ / (R - 1) ^ 2) :=
        add_le_add h_in h_out

private lemma tendsto_integral_real_mul_of_smoothCompact {d : ℕ} {μs : ℕ → WSpace d}
    {μ : WSpace d} (htend : Tendsto μs atTop (𝓝 μ))
    {ξs : ∀ n, Lp (EucSpace d) 2 (wMeasure (μs n))}
    (hξ_bdd : BddAbove (Set.range fun n ↦ ‖ξs n‖))
    {ξ : Lp (EucSpace d) 2 (wMeasure μ)} (v : EucSpace d)
    (hsmooth : ∀ ψ : EucSpace d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      Tendsto (fun n ↦ ∫ x, ⟪ψ x • v, ξs n x⟫ ∂(wMeasure (μs n))) atTop
        (𝓝 (∫ x, ⟪ψ x • v, ξ x⟫ ∂(wMeasure μ)))) :
    ∀ f : EucSpace d →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ x, ⟪f x • v, ξs n x⟫ ∂(wMeasure (μs n))) atTop
        (𝓝 (∫ x, ⟪f x • v, ξ x⟫ ∂(wMeasure μ))) := by
  intro f
  obtain ⟨M₀, hM₀⟩ := hξ_bdd
  set B : ℝ := max (max M₀ ‖ξ‖) 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hξn_le : ∀ n, ‖ξs n‖ ≤ B := fun n ↦
    (hM₀ (mem_range_self n)).trans ((le_max_left M₀ ‖ξ‖).trans (le_max_left _ 1))
  have hξ_le : ‖ξ‖ ≤ B := (le_max_right M₀ ‖ξ‖).trans (le_max_left _ 1)
  have hm2_tend : Tendsto (fun n ↦ wSecondMoment (μs n)) atTop (𝓝 (wSecondMoment μ)) :=
    (continuous_wSecondMoment.tendsto μ).comp htend
  obtain ⟨W₀, hW₀⟩ := hm2_tend.bddAbove_range
  set W : ℝ := max (max W₀ (wSecondMoment μ)) 1
  have hW_pos : 0 < W := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hm2n_le : ∀ n, wSecondMoment (μs n) ≤ W := fun n ↦
    (hW₀ (mem_range_self n)).trans ((le_max_left _ _).trans (le_max_left _ 1))
  have hm2μ_le : wSecondMoment μ ≤ W := (le_max_right _ _).trans (le_max_left _ 1)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set M : ℝ := max ‖f‖ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hfb : ∀ x, |f x| ≤ M := fun x ↦
    (Real.norm_eq_abs (f x) ▸ f.norm_coe_le_norm x).trans (le_max_left _ 1)
  set C_tail : ℝ := (2 * M) * (B * ‖v‖ + 1) * Real.sqrt W + 1
  have hC_pos : 0 < C_tail := by positivity
  set R : ℝ := 1 + 8 * C_tail / ε
  have hR1 : 1 < R := by dsimp [R]; linarith [show 0 < 8 * C_tail / ε by positivity]
  have hR_pos : 0 < R := zero_lt_one.trans hR1
  let χ : ContDiffBump (0 : EucSpace d) := ⟨R, R + 1, hR_pos, by linarith⟩
  let hcut : EucSpace d → ℝ := fun x ↦ χ x * f x
  have hcut_cont : Continuous hcut := χ.continuous.mul f.continuous
  have hcut_cs : HasCompactSupport hcut := χ.hasCompactSupport.mul_right
  have hcut_bdd : ∀ x, |hcut x| ≤ M := fun x ↦ by
    dsimp [hcut]
    rw [abs_mul, abs_of_nonneg χ.nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg _) χ.le_one).trans (hfb x)
  have hcut_eq : ∀ x ∈ closedBall (0 : EucSpace d) (R - 1), hcut x = f x := fun x hx ↦ by
    have hx_in : x ∈ closedBall (0 : EucSpace d) χ.rIn :=
      closedBall_subset_closedBall (by linarith) hx
    dsimp [hcut]
    rw [χ.one_of_mem_closedBall hx_in, one_mul]
  have huc : UniformContinuousOn hcut (thickening 1 (closedBall (0 : EucSpace d) (R - 1))) := by
    refine ((isCompact_closedBall (0 : EucSpace d) R).uniformContinuousOn_of_continuous
      hcut_cont.continuousOn).mono ?_
    intro x hx
    rw [Metric.mem_thickening_iff] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    rw [mem_closedBall_zero_iff] at hy ⊢
    calc ‖x‖ ≤ ‖y‖ + ‖y - x‖ := norm_le_norm_add_norm_sub y x
      _ = dist x y + ‖y‖ := by rw [dist_eq_norm, norm_sub_rev, add_comm]
      _ ≤ 1 + (R - 1) := add_le_add hxy.le hy
      _ = R := by ring
  let ρ : ℕ → ContDiffBump (0 : EucSpace d) := fun k ↦ ContDiffBump.shrinking zero_lt_one k
  have htend_unif := ContDiffBump.tendstoUniformlyOn_normed_convolution (μ := volume)
    (ContDiffBump.tendsto_rOut_shrinking zero_lt_one) zero_lt_one huc hcut_cont.aestronglyMeasurable
  set δ₀ : ℝ := ε / (8 * (B * ‖v‖ + 1))
  have hδ₀_pos : 0 < δ₀ := by positivity
  obtain ⟨k, hk⟩ := (Metric.tendstoUniformlyOn_iff.1 htend_unif δ₀ hδ₀_pos).exists
  let ψ : EucSpace d → ℝ :=
    MeasureTheory.convolution ((ρ k).normed volume) hcut (ContinuousLinearMap.lsmul ℝ ℝ) volume
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    HasCompactSupport.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (ρ k).hasCompactSupport_normed (ρ k).contDiff_normed hcut_cont.locallyIntegrable
  have hψ_cs : HasCompactSupport ψ :=
    HasCompactSupport.convolution (ContinuousLinearMap.lsmul ℝ ℝ)
      (ρ k).hasCompactSupport_normed hcut_cs
  have hψ_bdd : ∀ x, |ψ x| ≤ M := fun x ↦ by
    dsimp [ψ]
    have hmem := (ρ k).normed_convolution_mem_Icc (μ := volume) (a := -M) (b := M)
      hcut_cont.locallyIntegrable (fun y ↦ abs_le.1 (hcut_bdd y)) x
    exact abs_le.2 hmem
  have hψ_close : ∀ x ∈ closedBall (0 : EucSpace d) (R - 1), |f x - ψ x| ≤ δ₀ := fun x hx ↦ by
    rw [← hcut_eq x hx, ← Real.dist_eq]
    exact (hk x hx).le
  have h_err : ∀ (σ : WSpace d) (η : Lp (EucSpace d) 2 (wMeasure σ)),
      ‖η‖ ≤ B → wSecondMoment σ ≤ W →
      |∫ x, ⟪f x • v, η x⟫ ∂(wMeasure σ) - ∫ x, ⟪ψ x • v, η x⟫ ∂(wMeasure σ)| <
        ε / 3 := by
    intro σ η hη_le hσ_le
    have h_int1 : Integrable (fun x ↦ ⟪f x • v, η x⟫) (wMeasure σ) := by
      have h1 : Integrable (fun x ↦ ‖η x‖) (wMeasure σ) :=
        ((Lp.memLp η).integrable one_le_two).norm
      refine (h1.const_mul (M * ‖v‖)).mono'
        ((f.continuous.smul continuous_const).aestronglyMeasurable.inner
          (Lp.aestronglyMeasurable η)) (.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hfb x) (norm_nonneg v)) (norm_nonneg _)
    have h_int2 : Integrable (fun x ↦ ⟪ψ x • v, η x⟫) (wMeasure σ) := by
      have h1 : Integrable (fun x ↦ ‖η x‖) (wMeasure σ) :=
        ((Lp.memLp η).integrable one_le_two).norm
      refine (h1.const_mul (M * ‖v‖)).mono'
        ((hψ_smooth.continuous.smul continuous_const).aestronglyMeasurable.inner
          (Lp.aestronglyMeasurable η)) (.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hψ_bdd x) (norm_nonneg v)) (norm_nonneg _)
    have h_le : |∫ x, ⟪f x • v, η x⟫ ∂(wMeasure σ) - ∫ x, ⟪ψ x • v, η x⟫ ∂(wMeasure σ)| ≤
        ∫ x, |(f x - ψ x) * ⟪v, η x⟫| ∂(wMeasure σ) := by
      rw [← integral_sub h_int1 h_int2]
      refine abs_integral_le_integral_abs.trans_eq ?_
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only [Pi.sub_apply]
      rw [← inner_sub_left, ← sub_smul, real_inner_smul_left]
    have h_sub_abs : ∫ x, |(f x - ψ x) * ⟪v, η x⟫| ∂(wMeasure σ) ≤
        ‖v‖ * ∫ x, |f x - ψ x| * ‖η x‖ ∂(wMeasure σ) := by
      rw [← integral_const_mul]
      have hint_l : Integrable (fun x ↦ |(f x - ψ x) * ⟪v, η x⟫|) (wMeasure σ) := by
        have heq : (fun x ↦ |(f x - ψ x) * ⟪v, η x⟫|) =
            fun x ↦ ‖⟪f x • v, η x⟫ - ⟪ψ x • v, η x⟫‖ := by
          ext x; rw [Real.norm_eq_abs, ← inner_sub_left, ← sub_smul, real_inner_smul_left]
        rw [heq]
        exact (h_int1.sub h_int2).norm
      have hint_r : Integrable (fun x ↦ ‖v‖ * (|f x - ψ x| * ‖η x‖)) (wMeasure σ) := by
        have h1 : Integrable (fun x ↦ ‖η x‖) (wMeasure σ) :=
          ((Lp.memLp η).integrable one_le_two).norm
        refine (h1.const_mul (‖v‖ * (2 * M))).mono' ?_ (.of_forall fun x ↦ ?_)
        · exact aestronglyMeasurable_const.mul
            (((f.continuous.sub hψ_smooth.continuous).aestronglyMeasurable.norm).mul
              (Lp.aestronglyMeasurable η).norm)
        · have hsub : |f x - ψ x| ≤ 2 * M := (abs_sub _ _).trans (by linarith [hfb x, hψ_bdd x])
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hsub (norm_nonneg (η x))) (norm_nonneg v)).trans_eq
            (mul_assoc ‖v‖ (2 * M) ‖η x‖).symm
      refine integral_mono hint_l hint_r fun x ↦ ?_
      rw [abs_mul]
      calc |f x - ψ x| * |⟪v, η x⟫| ≤ |f x - ψ x| * (‖v‖ * ‖η x‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
        _ = ‖v‖ * (|f x - ψ x| * ‖η x‖) := by ring
    have hmain := integral_norm_mul_sub_le σ hR1 hM_pos.le f.continuous.aestronglyMeasurable
      hψ_smooth.continuous.aestronglyMeasurable hfb hψ_bdd hψ_close (η := η)
    have h_v : ‖v‖ * (δ₀ * ‖η‖) ≤ ε / 8 := by
      have hden : 0 < 8 * (B * ‖v‖ + 1) := by positivity
      calc ‖v‖ * (δ₀ * ‖η‖) = δ₀ * (‖η‖ * ‖v‖) := by ring
        _ ≤ δ₀ * (B * ‖v‖) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hη_le (norm_nonneg v)) hδ₀_pos.le
        _ ≤ δ₀ * (B * ‖v‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ₀_pos.le
        _ = ε / 8 := by dsimp [δ₀]; field_simp [hden.ne']
    have hsqrt_le : Real.sqrt (wSecondMoment σ / (R - 1) ^ 2) ≤
        Real.sqrt W / (R - 1) := by
      have hdiv : wSecondMoment σ / (R - 1) ^ 2 ≤ W / (R - 1) ^ 2 :=
        div_le_div_of_nonneg_right hσ_le (sq_nonneg _)
      calc Real.sqrt (wSecondMoment σ / (R - 1) ^ 2)
          ≤ Real.sqrt (W / (R - 1) ^ 2) := Real.sqrt_le_sqrt hdiv
        _ = Real.sqrt W / Real.sqrt ((R - 1) ^ 2) := Real.sqrt_div hW_pos.le _
        _ = Real.sqrt W / (R - 1) := by rw [Real.sqrt_sq (by linarith)]
    have h_t2 :
        ‖v‖ * ((2 * M) * ‖η‖ * Real.sqrt (wSecondMoment σ / (R - 1) ^ 2)) ≤ ε / 8 := by
      have h1 : ‖v‖ * ((2 * M) * ‖η‖ * Real.sqrt (wSecondMoment σ / (R - 1) ^ 2)) ≤
          ‖v‖ * ((2 * M) * B * (Real.sqrt W / (R - 1))) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg v)
        refine mul_le_mul (mul_le_mul_of_nonneg_left hη_le (by positivity)) hsqrt_le
          (Real.sqrt_nonneg _) (by positivity)
      have h2 : ‖v‖ * ((2 * M) * B * (Real.sqrt W / (R - 1))) ≤ C_tail / (R - 1) := by
        rw [show ‖v‖ * (2 * M * B * (Real.sqrt W / (R - 1))) =
            (2 * M * (B * ‖v‖) * Real.sqrt W) / (R - 1) by ring]
        refine div_le_div_of_nonneg_right ?_ (by linarith : 0 ≤ R - 1)
        dsimp [C_tail]
        have hbn : 0 ≤ 2 * M * Real.sqrt W := by positivity
        nlinarith
      have h3 : C_tail / (R - 1) = ε / 8 := by
        have hRm1 : R - 1 = 8 * C_tail / ε := by dsimp [R]; ring
        rw [hRm1]
        field_simp [hC_pos.ne', hε.ne']
      linarith
    have hcomb := h_le.trans (h_sub_abs.trans (mul_le_mul_of_nonneg_left hmain (norm_nonneg v)))
    rw [mul_add] at hcomb
    linarith [h_v, h_t2, hcomb, hε]
  have hev := (hsmooth ψ hψ_smooth hψ_cs).eventually
    (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 3))
  filter_upwards [hev] with n hn
  rw [Real.dist_eq] at hn ⊢
  have h1 := h_err (μs n) (ξs n) (hξn_le n) (hm2n_le n)
  have h2 := h_err μ ξ hξ_le hm2μ_le
  set a1 := ∫ x, ⟪f x • v, ξs n x⟫ ∂(wMeasure (μs n))
  set b1 := ∫ x, ⟪ψ x • v, ξs n x⟫ ∂(wMeasure (μs n))
  set a2 := ∫ x, ⟪f x • v, ξ x⟫ ∂(wMeasure μ)
  set b2 := ∫ x, ⟪ψ x • v, ξ x⟫ ∂(wMeasure μ)
  have hid : a1 - a2 = (a1 - b1) + (b1 - b2) - (a2 - b2) := by ring
  have htri : |a1 - a2| ≤ |a1 - b1| + |b1 - b2| + |a2 - b2| := by
    rw [hid]
    exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith

/-- Pairing form of closedness of the Fréchet subdifferential graph tested against compactly
supported smooth functions (`thm:closesubdiff`, `eq:weakconvergence`): if $\varphi$ is proper,
lower semicontinuous, and geodesically convex, $\mu_n \to \mu$ in $\mathcal{P}_2(\mathbb{R}^d)$
with $\mu_n, \mu \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$,
and $\xi_n \in \partial_F^- \varphi(\mu_n)$ has uniformly bounded $L^2(\mu_n)$ norms and satisfies
$\lim_{n \to \infty} \int \langle \psi(x) v, \xi_n(x) \rangle\,d\mu_n(x) =
\int \langle \psi(x) v, \xi(x) \rangle\,d\mu(x)$ for all $\psi \in C_c^\infty(\mathbb{R}^d)$ and
$v \in \mathbb{R}^d$, then $\xi \in \partial_F^- \varphi(\mu)$. -/
theorem mem_frechetSubdiff_of_tendsto_weak_smoothCompact_pairing {d : ℕ}
    {φ : WSpace d → EReal} (hφ_proper : IsProperFunctional φ)
    (hφ_lsc : LowerSemicontinuous φ) (hφ_conv : IsConvexAlongGeodesics φ)
    {μs : ℕ → WSpace d} {μ : WSpace d}
    (hμs_abs : ∀ n, IsAbsCont (μs n)) (hμ_abs : IsAbsCont μ)
    (htend : Tendsto μs atTop (𝓝 μ))
    {ξs : ∀ n, Lp (EucSpace d) 2 (wMeasure (μs n))}
    {ξ : Lp (EucSpace d) 2 (wMeasure μ)}
    (hξ_mem : ∀ n, ξs n ∈ frechetSubdiff φ (μs n))
    (hξ_bdd : BddAbove (Set.range fun n ↦ ‖ξs n‖))
    (hsmooth : ∀ (ψ : EucSpace d → ℝ) (v : EucSpace d),
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      Tendsto (fun n ↦ ∫ x, ⟪ψ x • v, ξs n x⟫ ∂(wMeasure (μs n))) atTop
        (𝓝 (∫ x, ⟪ψ x • v, ξ x⟫ ∂(wMeasure μ)))) :
    ξ ∈ frechetSubdiff φ μ := by
  refine mem_frechetSubdiff_of_tendsto_weak hφ_proper hφ_lsc hφ_conv hμs_abs hμ_abs htend
    hξ_mem hξ_bdd fun ζ ↦ ?_
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hint_σ : ∀ (σ : WSpace d) (η : Lp (EucSpace d) 2 (wMeasure σ)) (i : Fin d),
      Integrable (fun x ↦ ⟪(⟪ζ x, b i⟫ : ℝ) • b i, η x⟫) (wMeasure σ) := by
    intro σ η i
    have hη1 : Integrable (fun x ↦ ‖η x‖) (wMeasure σ) :=
      ((Lp.memLp η).integrable one_le_two).norm
    refine (hη1.const_mul (‖ζ‖ * ‖b i‖ ^ 2)).mono' ?_ (.of_forall fun x ↦ ?_)
    · have hcont : Continuous (fun x ↦ ⟪ζ x, b i⟫ • b i) := by fun_prop
      exact hcont.aestronglyMeasurable.inner (Lp.aestronglyMeasurable η)
    · rw [Real.norm_eq_abs, real_inner_smul_left, abs_mul]
      have h1 : |⟪ζ x, b i⟫| ≤ ‖ζ‖ * ‖b i‖ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (ζ.norm_coe_le_norm x) (norm_nonneg _))
      have h2 : |⟪b i, η x⟫| ≤ ‖b i‖ * ‖η x‖ := abs_real_inner_le_norm _ _
      calc |⟪ζ x, b i⟫| * |⟪b i, η x⟫| ≤ (‖ζ‖ * ‖b i‖) * (‖b i‖ * ‖η x‖) :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = ‖ζ‖ * ‖b i‖ ^ 2 * ‖η x‖ := by ring
  have hsum_eq : ∀ (σ : WSpace d) (η : Lp (EucSpace d) 2 (wMeasure σ)),
      ∫ x, ⟪ζ x, η x⟫ ∂(wMeasure σ) =
        ∑ i : Fin d, ∫ x, ⟪(⟪ζ x, b i⟫ : ℝ) • b i, η x⟫ ∂(wMeasure σ) := by
    intro σ η
    have hpt : (fun x ↦ ⟪ζ x, η x⟫) =
        fun x ↦ ∑ i : Fin d, ⟪(⟪ζ x, b i⟫ : ℝ) • b i, η x⟫ := by
      ext x
      have hrepr : ∑ i : Fin d, ⟪b i, ζ x⟫ • b i = ζ x := b.sum_repr' (ζ x)
      calc ⟪ζ x, η x⟫ = ⟪∑ i : Fin d, ⟪b i, ζ x⟫ • b i, η x⟫ := by rw [hrepr]
        _ = ∑ i : Fin d, ⟪⟪b i, ζ x⟫ • b i, η x⟫ := sum_inner _ _ _
        _ = ∑ i : Fin d, ⟪⟪ζ x, b i⟫ • b i, η x⟫ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [real_inner_comm (ζ x) (b i)]
    rw [hpt]
    clear hpt
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have hsum_int :
          Integrable (fun x ↦ ∑ i ∈ s, ⟪(⟪ζ x, b i⟫ : ℝ) • b i, η x⟫) (wMeasure σ) := by
        clear ih ha
        induction s using Finset.induction_on with
        | empty => simp
        | insert c t hc ih2 =>
          simp only [Finset.sum_insert hc]
          exact (hint_σ σ η c).add ih2
      rw [integral_add (hint_σ σ η a) hsum_int, ih]
  simp_rw [hsum_eq]
  have hterm : ∀ i : Fin d,
      Tendsto (fun n ↦ ∫ x, ⟪(⟪ζ x, b i⟫ : ℝ) • b i, ξs n x⟫ ∂(wMeasure (μs n))) atTop
        (𝓝 (∫ x, ⟪(⟪ζ x, b i⟫ : ℝ) • b i, ξ x⟫ ∂(wMeasure μ))) := fun i ↦ by
    let fi : EucSpace d →ᵇ ℝ :=
      { toFun := fun x ↦ ⟪ζ x, b i⟫
        continuous_toFun := ζ.continuous.inner continuous_const
        map_bounded' := ⟨2 * (‖ζ‖ * ‖b i‖), fun x y ↦ by
          rw [Real.dist_eq, ← inner_sub_left]
          have hsub : ‖ζ x - ζ y‖ ≤ 2 * ‖ζ‖ :=
            (norm_sub_le _ _).trans (by linarith [ζ.norm_coe_le_norm x, ζ.norm_coe_le_norm y])
          calc |⟪ζ x - ζ y, b i⟫| ≤ ‖ζ x - ζ y‖ * ‖b i‖ := abs_real_inner_le_norm _ _
            _ ≤ 2 * (‖ζ‖ * ‖b i‖) := by nlinarith [norm_nonneg (b i)]⟩ }
    exact tendsto_integral_real_mul_of_smoothCompact htend hξ_bdd (b i)
      (fun ψ hψ hcs ↦ hsmooth ψ (b i) hψ hcs) fi
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hterm a).add ih

/-- Exact Bochner-integral form of `thm:closesubdiff` (`eq:weakconvergence`): under the
assumptions of closedness of the Fréchet subdifferential graph, vector-valued convergence
$\lim_{n \to \infty} \int \psi(x) \xi_n(x)\,d\mu_n(x) = \int \psi(x) \xi(x)\,d\mu(x)$ for every
compactly supported smooth test function $\psi \in C_c^\infty(\mathbb{R}^d)$ implies
$\xi \in \partial_F^- \varphi(\mu)$. -/
theorem mem_frechetSubdiff_of_tendsto_weak_smoothCompact {d : ℕ}
    {φ : WSpace d → EReal} (hφ_proper : IsProperFunctional φ)
    (hφ_lsc : LowerSemicontinuous φ) (hφ_conv : IsConvexAlongGeodesics φ)
    {μs : ℕ → WSpace d} {μ : WSpace d}
    (hμs_abs : ∀ n, IsAbsCont (μs n)) (hμ_abs : IsAbsCont μ)
    (htend : Tendsto μs atTop (𝓝 μ))
    {ξs : ∀ n, Lp (EucSpace d) 2 (wMeasure (μs n))}
    {ξ : Lp (EucSpace d) 2 (wMeasure μ)}
    (hξ_mem : ∀ n, ξs n ∈ frechetSubdiff φ (μs n))
    (hξ_bdd : BddAbove (Set.range fun n ↦ ‖ξs n‖))
    (hsmooth : ∀ ψ : EucSpace d → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      Tendsto (fun n ↦ ∫ x, ψ x • ξs n x ∂(wMeasure (μs n))) atTop
        (𝓝 (∫ x, ψ x • ξ x ∂(wMeasure μ)))) :
    ξ ∈ frechetSubdiff φ μ := by
  refine mem_frechetSubdiff_of_tendsto_weak_smoothCompact_pairing hφ_proper hφ_lsc hφ_conv
    hμs_abs hμ_abs htend hξ_mem hξ_bdd fun ψ v hψ hcs ↦ ?_
  have hint_vec : ∀ (σ : WSpace d) (η : Lp (EucSpace d) 2 (wMeasure σ)),
      Integrable (fun x ↦ ψ x • η x) (wMeasure σ) := fun σ η ↦ by
    obtain ⟨C, hC⟩ := hψ.continuous.bounded_above_of_compact_support hcs
    have hη1 : Integrable (fun x ↦ ‖η x‖) (wMeasure σ) :=
      ((Lp.memLp η).integrable one_le_two).norm
    refine (hη1.const_mul C).mono'
      (hψ.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable η))
      (.of_forall fun x ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (Real.norm_eq_abs (ψ x) ▸ hC x) (norm_nonneg _)
  have heq : ∀ (σ : WSpace d) (η : Lp (EucSpace d) 2 (wMeasure σ)),
      ∫ x, ⟪ψ x • v, η x⟫ ∂(wMeasure σ) = ⟪v, ∫ x, ψ x • η x ∂(wMeasure σ)⟫ := by
    intro σ η
    have h1 : (fun x ↦ ⟪ψ x • v, η x⟫) = fun x ↦ (innerSL ℝ v) (ψ x • η x) := by
      ext x
      simp [real_inner_smul_left]
    rw [h1, (innerSL ℝ v).integral_comp_comm (hint_vec σ η)]
    rfl
  simp_rw [heq]
  exact ((innerSL ℝ v).continuous.tendsto _).comp (hsmooth ψ hψ hcs)

end Papers.arxiv_2406_00502
