module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "On the zeros of
   partition functions with multi-spin interactions", arXiv:2406.04179,
   https://arxiv.org/abs/2406.04179, DOI: https://doi.org/10.4171/aihpd/228. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04179.HalfLineZero
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.Complex.Conformal.Hurwitz

/-!
# Rademacher Central Limit Theorem and Hurwitz Zero Transfer

Formalization of the one-dimensional normalized Rademacher Central Limit Theorem for continuous
bounded complex test functions, locally uniform convergence of truncated Rademacher partition
functions (`(4.1.6)`), and Hurwitz transfer of zeros to Rademacher product measures.

## Main declarations

* `Papers.arxiv_2406_04179.tendsto_integral_rademacher_inv_sqrt_mul_sum`: expectation
  convergence under normalized Rademacher sums to `gaussianReal 0 1`.
* `Papers.arxiv_2406_04179.tendstoLocallyUniformly_rademacher_trunc`,
  `Papers.arxiv_2406_04179.exists_rademacher_zero_in_ball_of_trunc`,
  `Papers.arxiv_2406_04179.exists_rademacher_zero_in_ball`: locally uniform convergence and
  Hurwitz zero transfer to `Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)`.

## Source correspondence

In `main.tex` (`arXiv:2406.04179`):
* Equation `(4.1.6)` and Hurwitz Rademacher zero step (lines 410–418):
  `tendsto_integral_rademacher_inv_sqrt_mul_sum`, `tendstoLocallyUniformly_rademacher_trunc`,
  `exists_rademacher_zero_in_ball_of_trunc`, `exists_rademacher_zero_in_ball`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_04179

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BoundedContinuousFunction NNReal Real Topology

private lemma map_infinitePi_rademacher_fin (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)).map
        (fun (ω : ℕ → ℝ) (i : Fin n) ↦ ω i.1) =
      Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) := by
  let P := Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
  let X : Fin n → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i.1
  have hX_meas : ∀ i : Fin n, AEMeasurable (X i) P := fun i ↦ (measurable_pi_apply i.1).aemeasurable
  have hX_indep : iIndepFun X P :=
    (iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) ↦ x) (fun _ ↦ measurable_id)).precomp
      Fin.val_injective
  rw [hX_indep.map_fun_eq_pi_map hX_meas]
  congr 1
  funext i
  exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) i.1

/-- Central Limit Theorem expectation convergence for continuous bounded complex-valued functions
on normalized Rademacher sums over `Fin n → ℝ`. -/
theorem tendsto_integral_rademacher_inv_sqrt_mul_sum {F : ℝ → ℂ} (hFc : Continuous F)
    {C : ℝ} (hFb : ∀ x : ℝ, ‖F x‖ ≤ C) :
    Tendsto
      (fun n : ℕ ↦
        ∫ ω : Fin n → ℝ, F ((Real.sqrt n)⁻¹ * ∑ i : Fin n, ω i)
          ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure))
      atTop (𝓝 (∫ x : ℝ, F x ∂(gaussianReal 0 1))) := by
  let P : Measure (ℕ → ℝ) :=
    Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
  let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
  have hX_meas : ∀ k : ℕ, Measurable (X k) := fun k ↦ measurable_pi_apply k
  have hX_map : ∀ k : ℕ, P.map (X k) = TauCeti.Probability.rademacherMeasure :=
    fun k ↦ Measure.infinitePi_map_eval _ k
  have h0 : ∫ ω, X 0 ω ∂P = 0 := by
    calc
      ∫ ω, X 0 ω ∂P = ∫ x : ℝ, x ∂(P.map (X 0)) :=
        (integral_map (hX_meas 0).aemeasurable aestronglyMeasurable_id).symm
      _ = 0 := by rw [hX_map 0]; exact TauCeti.Probability.integral_id_rademacherMeasure
  have h1 : ∫ ω, (X 0 ^ 2) ω ∂P = 1 := by
    calc
      ∫ ω, (X 0 ω) ^ 2 ∂P = ∫ x : ℝ, x ^ 2 ∂(P.map (X 0)) :=
        (integral_map (hX_meas 0).aemeasurable
          (measurable_id.pow_const 2).aestronglyMeasurable).symm
      _ = 1 := by rw [hX_map 0]; exact TauCeti.Probability.integral_pow_rademacherMeasure 2
  have hindep : iIndepFun X P :=
    iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
  have hident : ∀ k : ℕ, IdentDistrib (X k) (X 0) P P := fun k ↦
    ⟨(hX_meas k).aemeasurable, (hX_meas 0).aemeasurable, (hX_map k).trans (hX_map 0).symm⟩
  have hclt := ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum
    (Y := id) (P' := gaussianReal 0 1) HasLaw.id h0 h1 hindep hident
  have hmS : ∀ n : ℕ, AEMeasurable (fun ω : ℕ → ℝ ↦ (Real.sqrt n)⁻¹ * ∑ k ∈ Finset.range n, X k ω)
      P := fun n ↦ .const_mul (Finset.aemeasurable_fun_sum _ fun k _ ↦ (hX_meas k).aemeasurable) _
  let f : ℝ →ᵇ ℂ := BoundedContinuousFunction.mkOfBound ⟨F, hFc⟩ (2 * max C 0) fun x y ↦ by
    rw [dist_eq_norm]
    calc
      ‖F x - F y‖ ≤ ‖F x‖ + ‖F y‖ := norm_sub_le _ _
      _ ≤ max C 0 + max C 0 := add_le_add ((hFb x).trans (le_max_left _ _))
        ((hFb y).trans (le_max_left _ _))
      _ = 2 * max C 0 := by ring
  have htend := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℂ hmS
    aemeasurable_id).mp hclt f
  refine htend.congr fun n ↦ ?_
  let proj : (ℕ → ℝ) → (Fin n → ℝ) := fun ω i ↦ ω i.1
  have hproj : Measurable proj := measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1
  let gFin : (Fin n → ℝ) → ℂ := fun v ↦ F ((Real.sqrt n)⁻¹ * ∑ i : Fin n, v i)
  have hgFin_meas : AEStronglyMeasurable gFin
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) :=
    (hFc.comp (by fun_prop)).aestronglyMeasurable
  have hcomp_eq : (fun ω : ℕ → ℝ ↦ f ((Real.sqrt n)⁻¹ * ∑ k ∈ Finset.range n, X k ω)) =
      fun ω : ℕ → ℝ ↦ gFin (proj ω) := by
    ext ω
    simp [f, gFin, proj, X, Fin.sum_univ_eq_sum_range]
  change (∫ ω : ℕ → ℝ, f ((Real.sqrt n)⁻¹ * ∑ k ∈ Finset.range n, X k ω) ∂P) =
    ∫ v : Fin n → ℝ, gFin v ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)
  rw [hcomp_eq, ← map_infinitePi_rademacher_fin n]
  exact (integral_map hproj.aemeasurable (by rwa [map_infinitePi_rademacher_fin n])).symm

private lemma norm_exp_sub_exp_le {a b : ℂ} {M : ℝ} (ha : a.re ≤ M) (hb : b.re ≤ M) :
    ‖Complex.exp a - Complex.exp b‖ ≤ Real.exp M * ‖a - b‖ := by
  let s : Set ℂ := {w : ℂ | w.re ≤ M}
  have hs_conv : Convex ℝ s := by
    intro x hx y hy u v hu hv huv
    have hx' : x.re ≤ M := hx
    have hy' : y.re ≤ M := hy
    change (u • x + v • y).re ≤ M
    simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
    calc
      u * x.re + v * y.re ≤ u * M + v * M :=
        add_le_add (mul_le_mul_of_nonneg_left hx' hu) (mul_le_mul_of_nonneg_left hy' hv)
      _ = (u + v) * M := by ring
      _ = M := by rw [huv, one_mul]
  have hdiff : ∀ w ∈ s, DifferentiableAt ℂ Complex.exp w := fun w _ ↦ Complex.differentiableAt_exp
  have hbound : ∀ w ∈ s, ‖deriv Complex.exp w‖ ≤ Real.exp M := by
    intro w hw
    rw [Complex.deriv_exp, Complex.norm_exp]
    exact Real.exp_le_exp.mpr hw
  exact Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbound hs_conv hb ha

/-- For `0 ≤ L` and `u, v : ℂ`, the Rademacher truncated partition functions converge locally
uniformly on `ℂ` to the truncated Gaussian partition function as `n → ∞`. -/
theorem tendstoLocallyUniformly_rademacher_trunc (u v : ℂ) {L : ℝ} (hL : 0 ≤ L) :
    TendstoLocallyUniformly
      (fun n : ℕ ↦ fun z : ℂ ↦
        ∫ ω : Fin n → ℝ,
          Complex.exp (z * radialProjBall L (piecewiseLinearPhase u v
            ((Real.sqrt n)⁻¹ * ∑ i : Fin n, ω i)))
          ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure))
      (fun z : ℂ ↦
        ∫ x : ℝ, Complex.exp (z * radialProjBall L (piecewiseLinearPhase u v x))
          ∂(gaussianReal 0 1))
      atTop := by
  let ψL : ℝ → ℂ := fun x ↦ radialProjBall L (piecewiseLinearPhase u v x)
  have hψL_cont : Continuous ψL :=
    (continuous_radialProjBall hL).comp (continuous_piecewiseLinearPhase u v)
  let G : ℕ → ℂ → ℂ := fun n z ↦
    ∫ ω : Fin n → ℝ, Complex.exp (z * ψL ((Real.sqrt n)⁻¹ * ∑ i : Fin n, ω i))
      ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)
  let Ginf : ℂ → ℂ := fun z ↦ ∫ x : ℝ, Complex.exp (z * ψL x) ∂(gaussianReal 0 1)
  have h_exp_bound : ∀ (w : ℂ) (x : ℝ), ‖Complex.exp (w * ψL x)‖ ≤ Real.exp (‖w‖ * L) := by
    intro w x
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    calc
      (w * ψL x).re ≤ ‖w * ψL x‖ := Complex.re_le_norm _
      _ = ‖w‖ * ‖ψL x‖ := norm_mul _ _
      _ ≤ ‖w‖ * L := mul_le_mul_of_nonneg_left (norm_radialProjBall_le hL _) (norm_nonneg _)
  have hpw : ∀ z : ℂ, Tendsto (fun n ↦ G n z) atTop (𝓝 (Ginf z)) := fun z ↦
    tendsto_integral_rademacher_inv_sqrt_mul_sum
      (Complex.continuous_exp.comp (continuous_const.mul hψL_cont)) (h_exp_bound z)
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  let R₀ : ℝ := max R 0
  have hR₀ : 0 ≤ R₀ := le_max_right _ _
  have hK_norm : ∀ z ∈ K, ‖z‖ ≤ R₀ := fun z hz ↦ by
    have hmem : z ∈ Metric.closedBall (0 : ℂ) R := hR hz
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left _ _)
  let C_lip : ℝ := L * Real.exp (R₀ * L) + 1
  have hC_pos : 0 < C_lip := by positivity
  have h_pt_lip : ∀ z ∈ K, ∀ w ∈ K, ∀ x : ℝ,
      ‖Complex.exp (z * ψL x) - Complex.exp (w * ψL x)‖ ≤ C_lip * ‖z - w‖ := by
    intro z hz w hw x
    have hre_le (u : ℂ) (hu : u ∈ K) : (u * ψL x).re ≤ R₀ * L :=
      (Complex.re_le_norm _).trans (by
        rw [norm_mul]
        exact mul_le_mul (hK_norm u hu) (norm_radialProjBall_le hL _) (norm_nonneg _) hR₀)
    calc
      ‖Complex.exp (z * ψL x) - Complex.exp (w * ψL x)‖
          ≤ Real.exp (R₀ * L) * ‖z * ψL x - w * ψL x‖ :=
        norm_exp_sub_exp_le (hre_le z hz) (hre_le w hw)
      _ = Real.exp (R₀ * L) * (‖z - w‖ * ‖ψL x‖) := by rw [← sub_mul, norm_mul]
      _ ≤ Real.exp (R₀ * L) * (‖z - w‖ * L) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_radialProjBall_le hL _)
          (norm_nonneg _)) (Real.exp_pos _).le
      _ ≤ C_lip * ‖z - w‖ := by
        rw [show Real.exp (R₀ * L) * (‖z - w‖ * L) = (L * Real.exp (R₀ * L)) * ‖z - w‖ by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have h_lip_prob {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
      (f : α → ℝ) (hf : Measurable f) (z : ℂ) (hz : z ∈ K) (w : ℂ) (hw : w ∈ K) :
      ‖(∫ a : α, Complex.exp (z * ψL (f a)) ∂μ) - ∫ a : α, Complex.exp (w * ψL (f a)) ∂μ‖ ≤
        C_lip * ‖z - w‖ := by
    have hint (u : ℂ) : Integrable (fun a : α ↦ Complex.exp (u * ψL (f a))) μ :=
      (integrable_const (Real.exp (‖u‖ * L))).mono'
        (Complex.continuous_exp.comp_aestronglyMeasurable
          ((hψL_cont.measurable.comp hf).aestronglyMeasurable.const_mul u))
        (ae_of_all _ fun a ↦ h_exp_bound u (f a))
    rw [← integral_sub (hint z) (hint w)]
    calc
      ‖∫ a : α, (Complex.exp (z * ψL (f a)) - Complex.exp (w * ψL (f a))) ∂μ‖
          ≤ ∫ a : α, ‖Complex.exp (z * ψL (f a)) - Complex.exp (w * ψL (f a))‖ ∂μ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ _ : α, C_lip * ‖z - w‖ ∂μ :=
        integral_mono ((hint z).sub (hint w)).norm (integrable_const _) fun a ↦
          h_pt_lip z hz w hw (f a)
      _ = C_lip * ‖z - w‖ := by simp
  have hG_lip (n : ℕ) (z : ℂ) (hz : z ∈ K) (w : ℂ) (hw : w ∈ K) :
      ‖G n z - G n w‖ ≤ C_lip * ‖z - w‖ := by
    have hXn_meas : Measurable (fun ω : Fin n → ℝ ↦ (Real.sqrt n)⁻¹ * ∑ i : Fin n, ω i) :=
      measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
    exact h_lip_prob (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)
      (fun ω : Fin n → ℝ ↦ (Real.sqrt n)⁻¹ * ∑ i : Fin n, ω i) hXn_meas z hz w hw
  have hGinf_lip (z : ℂ) (hz : z ∈ K) (w : ℂ) (hw : w ∈ K) :
      ‖Ginf z - Ginf w‖ ≤ C_lip * ‖z - w‖ := by
    dsimp only [Ginf]
    exact h_lip_prob (gaussianReal 0 1) id measurable_id z hz w hw
  let δ : ℝ := ε / (3 * C_lip)
  have hδ : 0 < δ := by positivity
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ :=
    Metric.finite_approx_of_totallyBounded hK.totallyBounded δ hδ
  have hev : ∀ᶠ n in (atTop : Filter ℕ), ∀ y ∈ ht_fin.toFinset, ‖G n y - Ginf y‖ < ε / 3 := by
    rw [Filter.eventually_all_finset]
    intro y _
    have hy := Metric.tendsto_nhds.mp (hpw y) (ε / 3) (by positivity)
    filter_upwards [hy] with n hn
    simpa [dist_eq_norm] using hn
  filter_upwards [hev] with n hn z hz
  obtain ⟨y, hy_mem, hz_ball⟩ := Set.mem_iUnion₂.1 (ht_cov hz)
  have hyK : y ∈ K := ht_sub hy_mem
  have hyn : ‖G n y - Ginf y‖ < ε / 3 := hn y (ht_fin.mem_toFinset.2 hy_mem)
  have hzy : ‖z - y‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz_ball
  have hz1 : ‖G n z - G n y‖ ≤ C_lip * δ :=
    (hG_lip n z hz y hyK).trans (mul_le_mul_of_nonneg_left hzy.le hC_pos.le)
  have hz2 : ‖Ginf y - Ginf z‖ ≤ C_lip * δ :=
    (hGinf_lip y hyK z hz).trans (mul_le_mul_of_nonneg_left (by simpa [norm_sub_rev] using hzy.le)
      hC_pos.le)
  have hCδ : C_lip * δ = ε / 3 := by dsimp [δ]; field_simp [hC_pos.ne']
  rw [dist_eq_norm]
  calc
    ‖Ginf z - G n z‖ = ‖(Ginf z - Ginf y) + (Ginf y - G n y) + (G n y - G n z)‖ := by ring_nf
    _ ≤ ‖Ginf z - Ginf y‖ + ‖Ginf y - G n y‖ + ‖G n y - G n z‖ :=
      (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ = ‖Ginf y - Ginf z‖ + ‖G n y - Ginf y‖ + ‖G n z - G n y‖ := by
      simp only [norm_sub_rev]
    _ < C_lip * δ + ε / 3 + C_lip * δ := by linarith
    _ = ε := by linarith [hCδ]

private lemma differentiable_rademacher_trunc (u v : ℂ) {L : ℝ} (hL : 0 ≤ L) (n : ℕ) :
    Differentiable ℂ (fun z : ℂ ↦
      ∫ ω : Fin n → ℝ,
        Complex.exp (z * radialProjBall L (piecewiseLinearPhase u v
          ((Real.sqrt n)⁻¹ * ∑ i : Fin n, ω i)))
        ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)) := by
  have hψL_cont : Continuous (fun x : ℝ ↦ radialProjBall L (piecewiseLinearPhase u v x)) :=
    (continuous_radialProjBall hL).comp (continuous_piecewiseLinearPhase u v)
  have hXn_cont : Continuous (fun ω : Fin n → ℝ ↦ (Real.sqrt n)⁻¹ * ∑ i : Fin n, ω i) := by
    fun_prop
  exact differentiable_integral_exp_mul_bounded _
    (hψL_cont.comp hXn_cont).aestronglyMeasurable hL (fun _ ↦ norm_radialProjBall_le hL _)

/-- Given `u, v : ℂ`, `0 ≤ L`, `1 < ρ`, and a zero `z₀ ∈ Metric.ball (0 : ℂ) ρ` of the truncated
Gaussian partition function, for all sufficiently large `n` the Rademacher truncated partition
function vanishes at some `z ∈ Metric.ball (0 : ℂ) ρ`. -/
theorem exists_rademacher_zero_in_ball_of_trunc {u v : ℂ} {L ρ : ℝ} (hL : 0 ≤ L) (hρ : 1 < ρ)
    (hz₀ : ∃ z₀ ∈ Metric.ball (0 : ℂ) ρ,
      ∫ x : ℝ, Complex.exp (z₀ * radialProjBall L (piecewiseLinearPhase u v x))
        ∂(gaussianReal 0 1) = 0) :
    ∀ᶠ n in atTop, ∃ z ∈ Metric.ball (0 : ℂ) ρ,
      ∫ ω : Fin n → ℝ,
        Complex.exp (z * radialProjBall L (piecewiseLinearPhase u v
          ((Real.sqrt n)⁻¹ * ∑ i : Fin n, ω i)))
        ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) = 0 := by
  obtain ⟨z₀, hz₀_mem, hz₀_eq⟩ := hz₀
  let Ω : Set ℂ := Metric.ball (0 : ℂ) ρ
  let F : ℕ → ℂ → ℂ := fun n z ↦
    ∫ ω : Fin n → ℝ,
      Complex.exp (z * radialProjBall L (piecewiseLinearPhase u v
        ((Real.sqrt n)⁻¹ * ∑ i : Fin n, ω i)))
      ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)
  let g : ℂ → ℂ := fun z ↦
    ∫ x : ℝ, Complex.exp (z * radialProjBall L (piecewiseLinearPhase u v x))
      ∂(gaussianReal 0 1)
  have hF_diff : ∀ᶠ n in (atTop : Filter ℕ), DifferentiableOn ℂ (F n) Ω :=
    Eventually.of_forall fun n ↦ (differentiable_rademacher_trunc u v hL n).differentiableOn
  have hconv : TendstoLocallyUniformlyOn F g atTop Ω :=
    (tendstoLocallyUniformly_rademacher_trunc u v hL).tendstoLocallyUniformlyOn
  have hnc : ¬ ∀ z ∈ Ω, g z = 0 := by
    intro h
    have h0_mem : (0 : ℂ) ∈ Ω := by simp [Ω, Metric.mem_ball]; linarith
    have hg0 : g 0 = 1 := by simp [g]
    exact one_ne_zero (hg0 ▸ h 0 h0_mem)
  have hhurw := TauCeti.hurwitz_eventually_exists_eq_zero Metric.isOpen_ball
    (convex_ball (0 : ℂ) ρ).isPreconnected hF_diff hconv hz₀_mem hz₀_eq hnc one_pos
  exact hhurw.mono fun n ⟨z, hz, hFz⟩ ↦ ⟨z, hz.1, hFz⟩

/-- For any `ρ > 1`, there exist non-degenerate parameters `u, v : ℂ` (`0 < max ‖u‖ ‖v‖`) and
`L > 0` such that for all sufficiently large `n`, the truncated Rademacher partition function
vanishes at some `z ∈ Metric.ball (0 : ℂ) ρ`. -/
theorem exists_rademacher_zero_in_ball {ρ : ℝ} (hρ : 1 < ρ) :
    ∃ u v : ℂ, ∃ L : ℝ, 0 < max ‖u‖ ‖v‖ ∧ 0 < L ∧
      ∀ᶠ n in atTop, ∃ z ∈ Metric.ball (0 : ℂ) ρ,
        ∫ ω : Fin n → ℝ,
          Complex.exp (z * radialProjBall L (piecewiseLinearPhase u v
            ((Real.sqrt n)⁻¹ * ∑ i : Fin n, ω i)))
          ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) = 0 := by
  obtain ⟨u, v, hτ, huv⟩ := exists_halfLineZero_parameters_gaussianReal
  obtain ⟨L, hL_pos, hz₀⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and (exists_trunc_gauss_zero_in_ball huv hρ)).exists
  exact ⟨u, v, L, hτ, hL_pos, exists_rademacher_zero_in_ball_of_trunc hL_pos.le hρ hz₀⟩

end Papers.arxiv_2406_04179
