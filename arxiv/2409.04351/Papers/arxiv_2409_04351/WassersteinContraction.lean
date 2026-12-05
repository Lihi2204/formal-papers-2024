module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunus Emre Demirci, Ali Devran Kara, Serdar
   Yüksel, "Refined Bounds on Near Optimality Finite Window Policies in POMDPs and Their
   Reinforcement Learning", arXiv:2409.04351, https://arxiv.org/abs/2409.04351v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04351.WassersteinSeries

import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Wasserstein Filter Contraction and Geometric Finite-Window Bounds

Formalizes Section 5.1 (`L797–958`) of Demirci, Kara, and Yüksel (`arXiv:2409.04351v1`):
- `oneStep_expected_wasserstein_contraction`: one-step expected Wasserstein contraction
  $\sum_{y'} P(Y_1 = y' \mid z_0^1, u) W_1(F(z_0^1, u, y'), F(z_0^2, u, y')) \le
  \alpha \frac{D}{2} (2 - \delta(Q)) W_1(z_0^1, z_0^2)$ (`L811–934`).
- `expectedWassersteinStability_succ_le`: inductive contraction
  $\bar{L}_t^N \le \alpha \frac{D}{2} (2 - \delta(Q)) \bar{L}_t^{N-1}$ (`L797–936`).
- `expectedWassersteinStability_le_geometric`, `value_diff_le_wasserstein_geometric`, and
  `policy_loss_le_wasserstein_geometric`: repaired geometric bounds (`L938–958`).

## Source correspondence

Labels refer to `Refined_Window_L.tex` (`arXiv:2409.04351v1`):
- Lemma (`L797–936`): `oneStep_expected_wasserstein_contraction`,
  `expectedWassersteinStability_succ_le`.
- Corollary `\label{Corl}` (`L938–943`): `expectedWassersteinStability_le_geometric`.
- Corollary of Theorem `\ref{J_diff}` (`L944–950`): `value_diff_le_wasserstein_geometric`.
- Corollary `\label{Corollary_j_diff}` (`L951–958`): `policy_loss_le_wasserstein_geometric`.

## Formalization Notes

- In `L941`, `L948`, and `L956` (`\label{Corl}` and its two corollaries), the paper writes
  $D / 2$ as the leading factor at $N = 0$ and omits $(1 - \beta)^{-2}$ when summing
  $\sum_{t=0}^\infty \beta^t = (1 - \beta)^{-1}$. The sharp leading factor at $N = 0$ is $D$
  (since $\sup_{\mu,\nu} W_1(\mu,\nu) = D$), and summing $\sum_{t=0}^\infty \beta^t$ yields
  $(K_1 + \alpha \beta \|c\|_\infty / (1 - \beta)) / (1 - \beta)$. Both are proved here;
  counterexamples to the unadjusted expressions appear in `Errata.lean`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2409_04351

section WassersteinContraction

variable {X Y U : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable [MeasurableSpace Y] [Fintype Y] [MeasurableSingletonClass Y]
variable [MeasurableSpace U] [Fintype U] [Nonempty U]

omit [MeasurableSpace X] [BorelSpace X] in
private lemma exists_shift_abs_le_half_diam_local [Nonempty X]
    {f : X → ℝ} (hf : LipschitzWith 1 f) :
    ∃ c : ℝ, ∀ x : X, |f x - c| ≤ stateDiam X / 2 := by
  obtain ⟨xmin, _, hmin⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty hf.continuous.continuousOn
  obtain ⟨xmax, _, hmax⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.continuous.continuousOn
  refine ⟨(f xmin + f xmax) / 2, fun x ↦ ?_⟩
  have hlo : f xmin ≤ f x := hmin (mem_univ x)
  have hhi : f x ≤ f xmax := hmax (mem_univ x)
  have hspan : f xmax - f xmin ≤ stateDiam X := by
    calc
      f xmax - f xmin ≤ |f xmax - f xmin| := le_abs_self _
      _ = dist (f xmax) (f xmin) := (Real.dist_eq _ _).symm
      _ ≤ 1 * dist xmax xmin := by simpa using hf.dist_le_mul xmax xmin
      _ = dist xmax xmin := one_mul _
      _ ≤ stateDiam X := by
            rw [stateDiam_def]
            exact Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace
              (mem_univ _) (mem_univ _)
  rw [abs_le]
  constructor <;> linarith

private lemma exists_shifted_lipschitz_witness (μ ν : BeliefSpace X) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X → ℝ, LipschitzWith 1 g ∧ (∀ x : X, |g x| ≤ stateDiam X / 2) ∧
      wassersteinOneDist μ ν ≤ ∫ x, g x ∂(μ : Measure X) - ∫ x, g x ∂(ν : Measure X) + ε := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure (μ : Measure X)
  by_cases hW0 : wassersteinOneDist μ ν = 0
  · refine ⟨fun _ ↦ 0, (LipschitzWith.const 0).weaken zero_le_one, fun _ ↦ ?_, ?_⟩
    · rw [abs_zero]
      exact div_nonneg (stateDiam_nonneg X) zero_le_two
    · rw [hW0]
      simp [hε.le]
  · have hWpos : 0 < wassersteinOneDist μ ν :=
      lt_of_le_of_ne (wassersteinOneDist_nonneg μ ν) (Ne.symm hW0)
    set δ : ℝ := min (wassersteinOneDist μ ν / 2) ε
    have hδpos : 0 < δ := lt_min (half_pos hWpos) hε
    have hδle_ε : δ ≤ ε := min_le_right _ _
    have hWsub_pos : 0 < wassersteinOneDist μ ν - δ := by
      have : δ ≤ wassersteinOneDist μ ν / 2 := min_le_left _ _
      linarith
    have hfin := wassersteinEDist_one_ne_top_of_compactSpace μ ν
    rw [wassersteinOneDist_def, TauCeti.wassersteinEDist_one_eq_iSup_of_compactSpace] at hWsub_pos
    rw [TauCeti.wassersteinEDist_one_eq_iSup_of_compactSpace] at hfin
    have hsup_pos : 0 < (⨆ (f : X → ℝ) (_ : LipschitzWith 1 f),
        ENNReal.ofReal (∫ x, f x ∂(μ : Measure X) - ∫ x, f x ∂(ν : Measure X))).toReal := by
      linarith
    have hlt : ENNReal.ofReal ((⨆ (f : X → ℝ) (_ : LipschitzWith 1 f),
        ENNReal.ofReal (∫ x, f x ∂(μ : Measure X) - ∫ x, f x ∂(ν : Measure X))).toReal - δ) <
        ⨆ (f : X → ℝ) (_ : LipschitzWith 1 f),
          ENNReal.ofReal (∫ x, f x ∂(μ : Measure X) - ∫ x, f x ∂(ν : Measure X)) := by
      conv_rhs => rw [← ENNReal.ofReal_toReal hfin]
      exact (ENNReal.ofReal_lt_ofReal_iff hsup_pos).mpr (by linarith)
    obtain ⟨f, hf_sup⟩ := lt_iSup_iff.mp hlt
    obtain ⟨hf, hlt'⟩ := lt_iSup_iff.mp hf_sup
    have hdiff_pos : 0 < ∫ x, f x ∂(μ : Measure X) - ∫ x, f x ∂(ν : Measure X) := by
      by_contra hle
      push Not at hle
      rw [ENNReal.ofReal_of_nonpos hle] at hlt'
      exact not_lt_of_ge bot_le hlt'
    have hreal_lt : (⨆ (f : X → ℝ) (_ : LipschitzWith 1 f),
        ENNReal.ofReal (∫ x, f x ∂(μ : Measure X) - ∫ x, f x ∂(ν : Measure X))).toReal - δ <
        ∫ x, f x ∂(μ : Measure X) - ∫ x, f x ∂(ν : Measure X) :=
      (ENNReal.ofReal_lt_ofReal_iff hdiff_pos).mp hlt'
    obtain ⟨c, hc⟩ := exists_shift_abs_le_half_diam_local hf
    refine ⟨fun x ↦ f x - c, ?_, hc, ?_⟩
    · rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      simpa [Real.dist_eq] using hf.dist_le_mul x y
    · have hint_μ : Integrable f (μ : Measure X) :=
        hf.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
      have hint_ν : Integrable f (ν : Measure X) :=
        hf.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
      rw [integral_sub hint_μ (integrable_const c), integral_sub hint_ν (integrable_const c)]
      simp only [integral_const, probReal_univ, one_smul]
      rw [wassersteinOneDist_def, TauCeti.wassersteinEDist_one_eq_iSup_of_compactSpace]
      linarith

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] [Fintype Y] [Fintype U] [Nonempty U] in
private lemma integral_bayesFilter0_mul_initObsProb (m : POMDPModel X Y U)
    (z : BeliefSpace X) (y : Y) {g : X → ℝ} (_hg : IsBoundedMeasurable g) :
    initObsProb m z y * ∫ x, g x ∂((bayesFilter0 m z y : BeliefSpace X) : Measure X) =
      ∫ x, obsLikelihood m y x * g x ∂(z : Measure X) := by
  by_cases hpos : 0 < initObsProb m z y
  · have hcoe : ((bayesFilter0 m z y : BeliefSpace X) : Measure X) =
        boltzmannGibbs (obsLikelihood m y) (z : Measure X) := by
      simp only [bayesFilter0_def, hpos, ↓reduceDIte, ProbabilityMeasure.coe_mk]
    rw [hcoe, ← measureEval_apply,
      measureEval_boltzmannGibbs (measurable_obsLikelihood m y) (obsLikelihood_nonneg m y) hpos g,
      measureEval_apply, initObsProb_def,
      mul_div_cancel₀ _ (by rw [← initObsProb_def]; exact hpos.ne')]
  · have hzero : initObsProb m z y = 0 :=
      le_antisymm (not_lt.mp hpos) (initObsProb_nonneg m z y)
    rw [hzero, zero_mul]
    have h0 : ∫ x, obsLikelihood m y x ∂(z : Measure X) = 0 := by
      simpa [initObsProb_def, measureEval_apply] using hzero
    have hae : obsLikelihood m y =ᵐ[(z : Measure X)] 0 :=
      (integral_eq_zero_iff_of_nonneg (obsLikelihood_nonneg m y)
        (integrable_obsLikelihood m z y)).mp h0
    symm
    refine integral_eq_zero_of_ae (hae.mono fun x hx ↦ ?_)
    dsimp only
    rw [hx, Pi.zero_apply, zero_mul]

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] [Fintype Y] [Fintype U] [Nonempty U] in
private lemma integral_bayesFilter_mul_obsProb (m : POMDPModel X Y U)
    (z : BeliefSpace X) (u : U) (y : Y) {g : X → ℝ} (hg : IsBoundedMeasurable g) :
    obsProb m z u y * ∫ x, g x ∂((bayesFilter m z u y : BeliefSpace X) : Measure X) =
      ∫ x₀, kernelMarkovOp (actionKernel m u)
        (fun x₁ ↦ obsLikelihood m y x₁ * g x₁) x₀ ∂(z : Measure X) := by
  rw [obsProb_def, bayesFilter_def, integral_bayesFilter0_mul_initObsProb m _ y hg]
  obtain ⟨hmeas, C, hC⟩ := hg
  have hprod : IsBoundedMeasurable (fun x₁ ↦ obsLikelihood m y x₁ * g x₁) := by
    refine ⟨(measurable_obsLikelihood m y).mul hmeas, C, fun x₁ ↦ ?_⟩
    rw [abs_mul, abs_of_nonneg (obsLikelihood_nonneg m y x₁)]
    exact (mul_le_mul (obsLikelihood_le_one m y x₁) (hC x₁) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul C)
  exact integral_beliefStep_eq m z u hprod

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∑ i ∈ s, ∫ x, f i x ∂μ = ∫ x, (∑ i ∈ s, f i x) ∂μ := by
  classical
  have haux : ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i) μ) →
      Integrable (fun x ↦ ∑ i ∈ t, f i x) μ ∧
      ∑ i ∈ t, ∫ x, f i x ∂μ = ∫ x, (∑ i ∈ t, f i x) ∂μ := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | @insert a t ha ih =>
        intro ht
        have ha_int := ht a (Finset.mem_insert_self a t)
        have ih' := ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)
        refine ⟨?_, ?_⟩
        · simp only [Finset.sum_insert ha]; exact ha_int.add ih'.1
        · rw [Finset.sum_insert ha, ih'.2, ← integral_add ha_int ih'.1]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          simp [Finset.sum_insert ha]
  exact (haux s hf).2

omit [Fintype U] [Nonempty U] in
/-- One-step expected Wasserstein contraction (`L811–934`): for any two prior beliefs
$z_0^1, z_0^2 \in \mathcal{P}(\mathbb{X})$ and any action $u \in \mathbb{U}$,
$$\sum_{y' \in \mathbb{Y}} P(Y_1 = y' \mid z_0^1, u) \,
W_1(F(z_0^1, u, y'), F(z_0^2, u, y')) \le
\alpha \frac{D}{2} (2 - \delta(Q)) W_1(z_0^1, z_0^2).$$ -/
theorem oneStep_expected_wasserstein_contraction {m : POMDPModel X Y U}
    (h : MainAssumption m) (z₁ z₂ : BeliefSpace X) (u : U) :
    ∑ y' : Y,
      obsProb m z₁ u y' *
        wassersteinOneDist (bayesFilter m z₁ u y') (bayesFilter m z₂ u y') ≤
      (h.alpha : ℝ) * (stateDiam X / 2) *
        (2 - dobrushinErgodicCoeff m.obsKernel) * wassersteinOneDist z₁ z₂ := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure (z₁ : Measure X)
  have hD_nonneg : 0 ≤ stateDiam X / 2 := div_nonneg (stateDiam_nonneg X) zero_le_two
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  choose g hg_lip hg_bound hg_witness using fun y' : Y ↦
    exists_shifted_lipschitz_witness (bayesFilter m z₁ u y') (bayesFilter m z₂ u y') hε
  have hg_bm : ∀ y' : Y, IsBoundedMeasurable (g y') := fun y' ↦
    ⟨(hg_lip y').continuous.measurable, stateDiam X / 2, hg_bound y'⟩
  let ω : X → ℝ := fun x₁ ↦ ∑ y' : Y, obsLikelihood m y' x₁ * g y' x₁
  have hω_meas : Measurable ω :=
    Finset.measurable_sum _ fun y' _ ↦
      (measurable_obsLikelihood m y').mul (hg_lip y').continuous.measurable
  have hω_bound : ∀ x₁ : X, |ω x₁| ≤ stateDiam X / 2 := by
    intro x₁
    calc
      |ω x₁| ≤ ∑ y' : Y, |obsLikelihood m y' x₁ * g y' x₁| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y' : Y, obsLikelihood m y' x₁ * (stateDiam X / 2) := by
            refine Finset.sum_le_sum fun y' _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (obsLikelihood_nonneg m y' x₁)]
            exact mul_le_mul_of_nonneg_left (hg_bound y' x₁) (obsLikelihood_nonneg m y' x₁)
      _ = stateDiam X / 2 := by rw [← Finset.sum_mul, sum_obsLikelihood_eq_one, one_mul]
  have hω_bm : IsBoundedMeasurable ω := ⟨hω_meas, stateDiam X / 2, hω_bound⟩
  let hω_kernel : X → ℝ := kernelMarkovOp (actionKernel m u) ω
  let Lω : ℝ≥0 := ⟨(h.alpha : ℝ) * (stateDiam X / 2), mul_nonneg h.alpha.coe_nonneg hD_nonneg⟩
  have hhω_lip : LipschitzWith Lω hω_kernel := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x x'
    rw [Real.dist_eq]
    calc
      |hω_kernel x - hω_kernel x'|
          = |measureEval (actionKernel m u x) ω - measureEval (actionKernel m u x') ω| := by
            simp only [hω_kernel, kernelMarkovOp_apply, measureEval_apply]
      _ ≤ tvDist (actionKernel m u x) (actionKernel m u x') * supNorm ω :=
            abs_measureEval_sub_le_tvDist_mul_supNorm _ _ hω_bm
      _ ≤ ((h.alpha : ℝ) * dist x x') * (stateDiam X / 2) :=
            mul_le_mul (h.trans_tv_lipschitz x x' u) (supNorm_le_of_nonneg hD_nonneg hω_bound)
              (supNorm_nonneg ω) (mul_nonneg h.alpha.coe_nonneg dist_nonneg)
      _ = (Lω : ℝ) * dist x x' := by
            change (h.alpha : ℝ) * dist x x' * (stateDiam X / 2) =
              ((h.alpha : ℝ) * (stateDiam X / 2)) * dist x x'
            ring
  have hterm1_eq :
      ∑ y' : Y, obsProb m z₁ u y' *
          ∫ x₁, g y' x₁ ∂((bayesFilter m z₁ u y' : BeliefSpace X) : Measure X) -
        ∑ y' : Y, obsProb m z₂ u y' *
          ∫ x₁, g y' x₁ ∂((bayesFilter m z₂ u y' : BeliefSpace X) : Measure X) =
        ∫ x₀, hω_kernel x₀ ∂(z₁ : Measure X) - ∫ x₀, hω_kernel x₀ ∂(z₂ : Measure X) := by
    have hsingle : ∀ z : BeliefSpace X,
        ∑ y' : Y, obsProb m z u y' *
            ∫ x₁, g y' x₁ ∂((bayesFilter m z u y' : BeliefSpace X) : Measure X) =
          ∫ x₀, hω_kernel x₀ ∂(z : Measure X) := by
      intro z
      calc
        ∑ y' : Y, obsProb m z u y' *
            ∫ x₁, g y' x₁ ∂((bayesFilter m z u y' : BeliefSpace X) : Measure X)
            = ∑ y' : Y, ∫ x₀, kernelMarkovOp (actionKernel m u)
                (fun x₁ ↦ obsLikelihood m y' x₁ * g y' x₁) x₀ ∂(z : Measure X) := by
              refine Finset.sum_congr rfl fun y' _ ↦ ?_
              exact integral_bayesFilter_mul_obsProb m z u y' (hg_bm y')
        _ = ∫ x₀, (∑ y' : Y, kernelMarkovOp (actionKernel m u)
              (fun x₁ ↦ obsLikelihood m y' x₁ * g y' x₁) x₀) ∂(z : Measure X) := by
              refine integral_finset_sum_real _ _ _ fun y' _ ↦ ?_
              have hm : Measurable (fun x₁ ↦ obsLikelihood m y' x₁ * g y' x₁) :=
                (measurable_obsLikelihood m y').mul (hg_lip y').continuous.measurable
              have hsm : StronglyMeasurable
                  (Function.uncurry fun (_ : X) (x₁ : X) ↦
                    obsLikelihood m y' x₁ * g y' x₁) :=
                (hm.comp measurable_snd).stronglyMeasurable
              have haes : AEStronglyMeasurable
                  (fun x₀ ↦ kernelMarkovOp (actionKernel m u)
                    (fun x₁ ↦ obsLikelihood m y' x₁ * g y' x₁) x₀) (z : Measure X) :=
                hsm.integral_kernel_prod_right.aestronglyMeasurable
              refine Integrable.of_bound haes (stateDiam X / 2)
                (Filter.Eventually.of_forall fun x₀ ↦ ?_)
              rw [Real.norm_eq_abs, kernelMarkovOp_apply]
              calc
                |∫ x₁, obsLikelihood m y' x₁ * g y' x₁ ∂(actionKernel m u x₀)|
                    ≤ ∫ x₁, |obsLikelihood m y' x₁ * g y' x₁| ∂(actionKernel m u x₀) :=
                      abs_integral_le_integral_abs
                _ ≤ ∫ _ : X, stateDiam X / 2 ∂(actionKernel m u x₀) := by
                      refine integral_mono_of_nonneg
                        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
                        (integrable_const _) (Filter.Eventually.of_forall fun x₁ ↦ ?_)
                      dsimp only
                      rw [abs_mul, abs_of_nonneg (obsLikelihood_nonneg m y' x₁)]
                      exact (mul_le_mul (obsLikelihood_le_one m y' x₁) (hg_bound y' x₁)
                        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
                _ = stateDiam X / 2 := by simp
        _ = ∫ x₀, hω_kernel x₀ ∂(z : Measure X) := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun x₀ ↦ ?_)
              simp only [hω_kernel, kernelMarkovOp_apply, ω]
              refine integral_finset_sum_real _ _ _ fun y' _ ↦ ?_
              refine Integrable.of_bound
                ((measurable_obsLikelihood m y').mul
                  (hg_lip y').continuous.measurable).aestronglyMeasurable
                (stateDiam X / 2) (Filter.Eventually.of_forall fun x₁ ↦ ?_)
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (obsLikelihood_nonneg m y' x₁)]
              exact (mul_le_mul (obsLikelihood_le_one m y' x₁) (hg_bound y' x₁)
                (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    rw [hsingle z₁, hsingle z₂]
  have hterm1_le :
      ∑ y' : Y, obsProb m z₁ u y' *
          ∫ x₁, g y' x₁ ∂((bayesFilter m z₁ u y' : BeliefSpace X) : Measure X) -
        ∑ y' : Y, obsProb m z₂ u y' *
          ∫ x₁, g y' x₁ ∂((bayesFilter m z₂ u y' : BeliefSpace X) : Measure X) ≤
        (h.alpha : ℝ) * (stateDiam X / 2) * wassersteinOneDist z₁ z₂ := by
    rw [hterm1_eq]
    exact (le_abs_self _).trans (abs_integral_sub_integral_le_mul_wassersteinOneDist z₁ z₂ hhω_lip)
  have htv_obs_le : ∑ y' : Y, |obsProb m z₂ u y' - obsProb m z₁ u y'| ≤
      (1 - dobrushinErgodicCoeff m.obsKernel) *
        tvDist ((beliefStep m z₂ u : BeliefSpace X) : Measure X)
          ((beliefStep m z₁ u : BeliefSpace X) : Measure X) := by
    have hdob := tvDist_bind_le_one_sub_dobrushinErgodicCoeff m.obsKernel
      (beliefStep m z₂ u) (beliefStep m z₁ u)
    classical
    let fY : Y → ℝ := fun y' ↦ if obsProb m z₁ u y' ≤ obsProb m z₂ u y' then 1 else -1
    have hfY_bound : ∀ y' : Y, |fY y'| ≤ 1 := fun y' ↦ by
      dsimp only [fY]; split_ifs <;> norm_num
    have hfY_bm : IsBoundedMeasurable fY := ⟨Measurable.of_discrete, 1, hfY_bound⟩
    have hint_fY : ∀ (μ : BeliefSpace X),
        measureEval (m.obsKernel ∘ₘ (μ : Measure X)) fY =
          ∑ y' : Y, fY y' * initObsProb m μ y' := by
      intro μ
      rw [measureEval_apply,
        Measure.integral_bind m.obsKernel.measurable.aemeasurable
          (Integrable.of_bound (Measurable.of_discrete).aestronglyMeasurable 1
            (Filter.Eventually.of_forall hfY_bound))]
      have hinner_sum : ∀ x : X,
          ∫ y', fY y' ∂(m.obsKernel x) = ∑ y' : Y, fY y' * obsLikelihood m y' x := by
        intro x
        rw [integral_fintype (Integrable.of_bound (Measurable.of_discrete).aestronglyMeasurable 1
          (Filter.Eventually.of_forall hfY_bound))]
        refine Finset.sum_congr rfl fun y' _ ↦ ?_
        rw [smul_eq_mul, mul_comm, obsLikelihood_def]
      simp_rw [hinner_sum]
      rw [← integral_finset_sum_real _ _ _ fun y' _ ↦
        (integrable_obsLikelihood m μ y').const_mul (fY y')]
      refine Finset.sum_congr rfl fun y' _ ↦ ?_
      rw [initObsProb_def, measureEval_apply, integral_const_mul]
    have habs_eq : ∑ y' : Y, |obsProb m z₂ u y' - obsProb m z₁ u y'| =
        measureEval (m.obsKernel ∘ₘ ((beliefStep m z₂ u : BeliefSpace X) : Measure X)) fY -
          measureEval (m.obsKernel ∘ₘ ((beliefStep m z₁ u : BeliefSpace X) : Measure X)) fY := by
      rw [hint_fY (beliefStep m z₂ u), hint_fY (beliefStep m z₁ u), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y' _ ↦ ?_
      dsimp only [fY]
      split_ifs with hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle), obsProb_def, obsProb_def]; ring
      · rw [abs_of_neg (sub_neg.mpr (not_le.mp hle)), obsProb_def, obsProb_def]; ring
    have htv_eval :
        measureEval (m.obsKernel ∘ₘ ((beliefStep m z₂ u : BeliefSpace X) : Measure X)) fY -
          measureEval (m.obsKernel ∘ₘ ((beliefStep m z₁ u : BeliefSpace X) : Measure X)) fY ≤
        tvDist (m.obsKernel ∘ₘ ((beliefStep m z₂ u : BeliefSpace X) : Measure X))
          (m.obsKernel ∘ₘ ((beliefStep m z₁ u : BeliefSpace X) : Measure X)) :=
      (le_abs_self _).trans ((abs_measureEval_sub_le_tvDist_mul_supNorm _ _ hfY_bm).trans
        ((mul_le_mul_of_nonneg_left (supNorm_le_of_nonneg zero_le_one hfY_bound)
          tvDist_nonneg).trans_eq (mul_one _)))
    rw [habs_eq]
    exact htv_eval.trans hdob
  have htv_trans_le :
      tvDist ((beliefStep m z₂ u : BeliefSpace X) : Measure X)
          ((beliefStep m z₁ u : BeliefSpace X) : Measure X) ≤
        (h.alpha : ℝ) * wassersteinOneDist z₁ z₂ := by
    dsimp only [MeasureTheory.tvDist]
    rw [etvDist_eq_two_mul_iSup_sub (by simp)]
    have hfin_sup : (⨆ (A : Set X) (_ : MeasurableSet A),
        ((beliefStep m z₂ u : BeliefSpace X) : Measure X) A -
          ((beliefStep m z₁ u : BeliefSpace X) : Measure X) A) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      refine iSup_le fun A ↦ iSup_le fun _ ↦ tsub_le_iff_left.mpr ?_
      exact (prob_le_one (s := A)).trans (le_add_of_nonneg_left bot_le)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat]
    have hsup_le : (⨆ (A : Set X) (_ : MeasurableSet A),
        ((beliefStep m z₂ u : BeliefSpace X) : Measure X) A -
          ((beliefStep m z₁ u : BeliefSpace X) : Measure X) A).toReal ≤
        ((h.alpha : ℝ) * wassersteinOneDist z₁ z₂) / 2 := by
      have hnn_rhs : 0 ≤ ((h.alpha : ℝ) * wassersteinOneDist z₁ z₂) / 2 :=
        div_nonneg (mul_nonneg h.alpha.coe_nonneg (wassersteinOneDist_nonneg z₁ z₂)) zero_le_two
      rw [← ENNReal.toReal_ofReal hnn_rhs]
      refine ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_
      refine iSup_le fun A ↦ iSup_le fun hA ↦ ?_
      by_cases hle : ((beliefStep m z₂ u : BeliefSpace X) : Measure X) A ≤
          ((beliefStep m z₁ u : BeliefSpace X) : Measure X) A
      · rw [tsub_eq_zero_of_le hle]
        exact bot_le
      · push Not at hle
        have hdiff_eq : ((beliefStep m z₂ u : BeliefSpace X) : Measure X) A -
            ((beliefStep m z₁ u : BeliefSpace X) : Measure X) A =
            ENNReal.ofReal (((beliefStep m z₂ u : BeliefSpace X) : Measure X).real A -
              ((beliefStep m z₁ u : BeliefSpace X) : Measure X).real A) := by
          rw [measureReal_def, measureReal_def,
            ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (measure_ne_top _ _),
            ENNReal.ofReal_toReal (measure_ne_top _ _)]
        rw [hdiff_eq]
        refine ENNReal.ofReal_le_ofReal ?_
        classical
        let fA : X → ℝ := fun x₁ ↦ if x₁ ∈ A then 1 else -1
        have hfA_meas : Measurable fA := Measurable.ite hA measurable_const measurable_const
        have hfA_bound : ∀ x₁ : X, |fA x₁| ≤ 1 := fun x₁ ↦ by
          dsimp only [fA]; split_ifs <;> norm_num
        have hfA_bm : IsBoundedMeasurable fA := ⟨hfA_meas, 1, hfA_bound⟩
        let gA : X → ℝ := kernelMarkovOp (actionKernel m u) fA
        have hgA_lip : LipschitzWith h.alpha gA := by
          rw [lipschitzWith_iff_dist_le_mul]
          intro x x'
          rw [Real.dist_eq]
          calc
            |gA x - gA x'|
                = |measureEval (actionKernel m u x) fA - measureEval (actionKernel m u x') fA| := by
                  simp only [gA, kernelMarkovOp_apply, measureEval_apply]
            _ ≤ tvDist (actionKernel m u x) (actionKernel m u x') * supNorm fA :=
                  abs_measureEval_sub_le_tvDist_mul_supNorm _ _ hfA_bm
            _ ≤ ((h.alpha : ℝ) * dist x x') * 1 :=
                  mul_le_mul (h.trans_tv_lipschitz x x' u)
                    (supNorm_le_of_nonneg zero_le_one hfA_bound)
                    (supNorm_nonneg fA) (mul_nonneg h.alpha.coe_nonneg dist_nonneg)
            _ = (h.alpha : ℝ) * dist x x' := mul_one _
        have hint_fA : ∀ (μ : BeliefSpace X),
            ∫ x₁, fA x₁ ∂((beliefStep m μ u : BeliefSpace X) : Measure X) =
              2 * ((beliefStep m μ u : BeliefSpace X) : Measure X).real A - 1 := by
          intro μ
          have h1 : fA = fun x₁ ↦ A.indicator (fun _ ↦ (2 : ℝ)) x₁ - 1 := by
            ext x₁
            by_cases hx : x₁ ∈ A <;> simp [fA, hx]; ring
          rw [h1, integral_sub ((integrable_const (2 : ℝ)).indicator hA) (integrable_const 1),
            integral_indicator_const _ hA]
          simp [smul_eq_mul, mul_comm]
        have h2diff :
            2 * (((beliefStep m z₂ u : BeliefSpace X) : Measure X).real A -
              ((beliefStep m z₁ u : BeliefSpace X) : Measure X).real A) =
            ∫ x₀, gA x₀ ∂(z₂ : Measure X) - ∫ x₀, gA x₀ ∂(z₁ : Measure X) := by
          rw [← integral_beliefStep_eq m z₂ u hfA_bm, ← integral_beliefStep_eq m z₁ u hfA_bm,
            hint_fA z₂, hint_fA z₁]
          ring
        have hkr := (le_abs_self _).trans
          (abs_integral_sub_integral_le_mul_wassersteinOneDist z₂ z₁ hgA_lip)
        rw [wassersteinOneDist_comm] at hkr
        linarith
    linarith
  have hterm2_le :
      ∑ y' : Y, (obsProb m z₂ u y' - obsProb m z₁ u y') *
          ∫ x₁, g y' x₁ ∂((bayesFilter m z₂ u y' : BeliefSpace X) : Measure X) ≤
        (h.alpha : ℝ) * (stateDiam X / 2) *
          (1 - dobrushinErgodicCoeff m.obsKernel) * wassersteinOneDist z₁ z₂ := by
    calc
      ∑ y' : Y, (obsProb m z₂ u y' - obsProb m z₁ u y') *
          ∫ x₁, g y' x₁ ∂((bayesFilter m z₂ u y' : BeliefSpace X) : Measure X)
          ≤ ∑ y' : Y, |(obsProb m z₂ u y' - obsProb m z₁ u y') *
              ∫ x₁, g y' x₁ ∂((bayesFilter m z₂ u y' : BeliefSpace X) : Measure X)| :=
            Finset.sum_le_sum fun y' _ ↦ le_abs_self _
      _ ≤ ∑ y' : Y, |obsProb m z₂ u y' - obsProb m z₁ u y'| * (stateDiam X / 2) := by
            refine Finset.sum_le_sum fun y' _ ↦ ?_
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            calc
              |∫ x₁, g y' x₁ ∂((bayesFilter m z₂ u y' : BeliefSpace X) : Measure X)|
                  ≤ ∫ x₁, |g y' x₁| ∂((bayesFilter m z₂ u y' : BeliefSpace X) : Measure X) :=
                    abs_integral_le_integral_abs
              _ ≤ ∫ _ : X, stateDiam X / 2
                    ∂((bayesFilter m z₂ u y' : BeliefSpace X) : Measure X) :=
                    integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
                      (integrable_const _) (Filter.Eventually.of_forall (hg_bound y'))
              _ = stateDiam X / 2 := by simp
      _ = (stateDiam X / 2) * ∑ y' : Y, |obsProb m z₂ u y' - obsProb m z₁ u y'| := by
            rw [← Finset.sum_mul, mul_comm]
      _ ≤ (stateDiam X / 2) * ((1 - dobrushinErgodicCoeff m.obsKernel) *
            ((h.alpha : ℝ) * wassersteinOneDist z₁ z₂)) :=
            mul_le_mul_of_nonneg_left (htv_obs_le.trans
              (mul_le_mul_of_nonneg_left htv_trans_le
                (sub_nonneg.mpr (dobrushinErgodicCoeff_le_one m.obsKernel)))) hD_nonneg
      _ = (h.alpha : ℝ) * (stateDiam X / 2) *
            (1 - dobrushinErgodicCoeff m.obsKernel) * wassersteinOneDist z₁ z₂ := by ring
  calc
    ∑ y' : Y,
        obsProb m z₁ u y' *
          wassersteinOneDist (bayesFilter m z₁ u y') (bayesFilter m z₂ u y')
        ≤ ∑ y' : Y,
            obsProb m z₁ u y' *
              (∫ x₁, g y' x₁ ∂((bayesFilter m z₁ u y' : BeliefSpace X) : Measure X) -
                ∫ x₁, g y' x₁ ∂((bayesFilter m z₂ u y' : BeliefSpace X) : Measure X) + ε) := by
          refine Finset.sum_le_sum fun y' _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hg_witness y') (obsProb_nonneg m z₁ u y')
    _ = (∑ y' : Y, obsProb m z₁ u y' *
            ∫ x₁, g y' x₁ ∂((bayesFilter m z₁ u y' : BeliefSpace X) : Measure X) -
          ∑ y' : Y, obsProb m z₂ u y' *
            ∫ x₁, g y' x₁ ∂((bayesFilter m z₂ u y' : BeliefSpace X) : Measure X)) +
        (∑ y' : Y, (obsProb m z₂ u y' - obsProb m z₁ u y') *
          ∫ x₁, g y' x₁ ∂((bayesFilter m z₂ u y' : BeliefSpace X) : Measure X)) + ε := by
          have hsum_eps : ∑ y' : Y, obsProb m z₁ u y' * ε = ε := by
            rw [← Finset.sum_mul, sum_obsProb, one_mul]
          calc
            ∑ y' : Y,
                obsProb m z₁ u y' *
                  (∫ x₁, g y' x₁ ∂((bayesFilter m z₁ u y' : BeliefSpace X) : Measure X) -
                    ∫ x₁, g y' x₁ ∂((bayesFilter m z₂ u y' : BeliefSpace X) : Measure X) + ε)
                = (∑ y' : Y, obsProb m z₁ u y' *
                      ∫ x₁, g y' x₁ ∂((bayesFilter m z₁ u y' : BeliefSpace X) : Measure X) -
                    ∑ y' : Y, obsProb m z₂ u y' *
                      ∫ x₁, g y' x₁ ∂((bayesFilter m z₂ u y' : BeliefSpace X) : Measure X)) +
                  (∑ y' : Y, (obsProb m z₂ u y' - obsProb m z₁ u y') *
                    ∫ x₁, g y' x₁ ∂((bayesFilter m z₂ u y' : BeliefSpace X) : Measure X)) +
                  ∑ y' : Y, obsProb m z₁ u y' * ε := by
                  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun y' _ ↦ by ring
            _ = _ := by rw [hsum_eps]
    _ ≤ (h.alpha : ℝ) * (stateDiam X / 2) * wassersteinOneDist z₁ z₂ +
          (h.alpha : ℝ) * (stateDiam X / 2) *
            (1 - dobrushinErgodicCoeff m.obsKernel) * wassersteinOneDist z₁ z₂ + ε :=
          add_le_add (add_le_add hterm1_le hterm2_le) le_rfl
    _ = (h.alpha : ℝ) * (stateDiam X / 2) *
          (2 - dobrushinErgodicCoeff m.obsKernel) * wassersteinOneDist z₁ z₂ + ε := by ring

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] [Fintype Y] [Fintype U] [Nonempty U] in
private lemma stepExtWindow_appendInfoWindow (m : POMDPModel X Y U) {N : ℕ}
    (wN : ExtWindowState X Y U N) (u_last : U) (y_last : Y) (u_next : U) (y_next : Y) :
    stepExtWindow m (wN.1, appendInfoWindow wN.2 u_last y_last) u_next y_next =
      ((stepExtWindow m wN u_last y_last).1,
        appendInfoWindow (stepExtWindow m wN u_last y_last).2 u_next y_next) := by
  refine Prod.ext ?_ ?_
  · rw [stepExtWindow_def, stepExtWindow_def]
    have hold : oldestAction (appendInfoWindow wN.2 u_last y_last) u_next =
        oldestAction wN.2 u_last := by
      have h0 := oldestAction_initInfoWindow (appendInfoWindow wN.2 u_last y_last) u_next
      rw [initInfoWindow_appendInfoWindow, appendInfoWindow_act_last] at h0
      exact h0.symm
    have hobs : (appendInfoWindow wN.2 u_last y_last).1 0 = wN.2.1 0 :=
      congrFun (congrArg Prod.fst (initInfoWindow_appendInfoWindow wN.2 u_last y_last)) 0
    rw [hold, hobs]
  · rw [stepExtWindow_def, stepExtWindow_def]
    set W₁ := shiftInfoWindow (appendInfoWindow wN.2 u_last y_last) u_next y_next
    set W₂ := appendInfoWindow (shiftInfoWindow wN.2 u_last y_last) u_next y_next
    have hinit : initInfoWindow W₁ = initInfoWindow W₂ := by
      rw [initInfoWindow_appendInfoWindow]
      refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
      · change (if hlt : i.castSucc.val < N + 1 then
            (appendInfoWindow wN.2 u_last y_last).1 ⟨i.castSucc.val + 1, Nat.succ_lt_succ hlt⟩
          else y_next) =
          (if hlt : i.val < N then wN.2.1 ⟨i.val + 1, Nat.succ_lt_succ hlt⟩ else y_last)
        simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte]
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · have hlast : (⟨(Fin.last N).val + 1, Nat.succ_lt_succ (Fin.last N).isLt⟩ :
              Fin (N + 1 + 1)) = Fin.last (N + 1) := rfl
          rw [hlast, appendInfoWindow_obs_last]
          simp
        · have hcast : (⟨i'.castSucc.val + 1, Nat.succ_lt_succ i'.castSucc.isLt⟩ :
              Fin (N + 1 + 1)) =
              (⟨i'.val + 1, Nat.succ_lt_succ i'.isLt⟩ : Fin (N + 1)).castSucc := rfl
          rw [hcast, appendInfoWindow_obs_castSucc]
          simp [i'.isLt]
      · cases N with
        | zero => exact Fin.elim0 j
        | succ M =>
            change (if hlt : j.castSucc.val + 1 < M + 1 + 1 then
                (appendInfoWindow wN.2 u_last y_last).2 ⟨j.castSucc.val + 1, hlt⟩
              else u_next) =
              (if hlt : j.val + 1 < M + 1 then wN.2.2 ⟨j.val + 1, hlt⟩ else u_last)
            simp only [Fin.val_castSucc, Nat.succ_lt_succ j.isLt, ↓reduceDIte]
            refine Fin.lastCases ?_ (fun j' ↦ ?_) j
            · have hlast : (⟨(Fin.last M).val + 1, Nat.succ_lt_succ (Fin.last M).isLt⟩ :
                  Fin (M + 1 + 1)) = Fin.last (M + 1) := rfl
              rw [hlast, appendInfoWindow_act_last]
              simp
            · have hcast : (⟨j'.castSucc.val + 1, Nat.succ_lt_succ j'.castSucc.isLt⟩ :
                  Fin (M + 1 + 1)) =
                  (⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ : Fin (M + 1)).castSucc := rfl
              rw [hcast, appendInfoWindow_act_castSucc]
              simp [j'.isLt]
    refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
    · refine Fin.lastCases (n := N + 1) ?_ (fun i' ↦ ?_) i
      · change (if hlt : (Fin.last (N + 1)).val < N + 1 then
            (appendInfoWindow wN.2 u_last y_last).1
              ⟨(Fin.last (N + 1)).val + 1, Nat.succ_lt_succ hlt⟩
          else y_next) =
          (appendInfoWindow (shiftInfoWindow wN.2 u_last y_last) u_next y_next).1
            (Fin.last (N + 1))
        simp [appendInfoWindow_obs_last]
      · exact congrFun (congrArg Prod.fst hinit) i'
    · refine Fin.lastCases (n := N) ?_ (fun j' ↦ ?_) j
      · change (if hlt : (Fin.last N).val + 1 < N + 1 then
            (appendInfoWindow wN.2 u_last y_last).2 ⟨(Fin.last N).val + 1, hlt⟩
          else u_next) =
          (appendInfoWindow (shiftInfoWindow wN.2 u_last y_last) u_next y_next).2
            (Fin.last N)
        simp [appendInfoWindow_act_last]
      · exact congrFun (congrArg Prod.snd hinit) j'

/-- Lemma (`L797–936`): under `MainAssumption`, the expected Wasserstein filter stability satisfies
$\bar{L}_t^N \le \alpha \frac{D}{2} (2 - \delta(Q)) \bar{L}_t^{N-1}$ for all $N \ge 1$ and
$t \ge 0$. -/
theorem expectedWassersteinStability_succ_le {m : POMDPModel X Y U} (h : MainAssumption m)
    (z₀ zStar : BeliefSpace X) (N t : ℕ) :
    expectedWassersteinStability m z₀ zStar (N + 1) t ≤
      (h.alpha : ℝ) * (stateDiam X / 2) *
        (2 - dobrushinErgodicCoeff m.obsKernel) *
        expectedWassersteinStability m z₀ zStar N t := by
  set ρ : ℝ := (h.alpha : ℝ) * (stateDiam X / 2) * (2 - dobrushinErgodicCoeff m.obsKernel)
  have hρ_nonneg : 0 ≤ ρ := by
    have hdob := dobrushinErgodicCoeff_le_one m.obsKernel
    exact mul_nonneg (mul_nonneg h.alpha.coe_nonneg
      (div_nonneg (stateDiam_nonneg X) zero_le_two)) (by linarith)
  let wDist : ∀ {M : ℕ}, ExtWindowState X Y U M → ℝ := fun zHat ↦
    wassersteinOneDist (windowBelief m zHat.1 zHat.2) (windowBelief m zStar zHat.2)
  have h_step_contr : ∀ (s : ℕ) (wN : ExtWindowState X Y U N),
      (Finset.univ.sup' Finset.univ_nonempty fun u_last : U ↦
        ∑ y_last : Y,
          obsProb m (windowBelief m wN.1 wN.2) u_last y_last *
            maxWindowStepExpectation m s wDist
              (wN.1, appendInfoWindow wN.2 u_last y_last)) ≤
        ρ * maxWindowStepExpectation m s wDist wN := by
    intro s
    induction s with
    | zero =>
        intro wN
        refine Finset.sup'_le Finset.univ_nonempty _ fun u_last _ ↦ ?_
        change ∑ y_last : Y, obsProb m (windowBelief m wN.1 wN.2) u_last y_last *
            wDist (wN.1, appendInfoWindow wN.2 u_last y_last) ≤ ρ * wDist wN
        dsimp only [wDist]
        simp_rw [windowBelief_appendInfoWindow]
        exact oneStep_expected_wasserstein_contraction h
          (windowBelief m wN.1 wN.2) (windowBelief m zStar wN.2) u_last
    | succ s ih =>
        intro wN
        refine Finset.sup'_le Finset.univ_nonempty _ fun u_last hu_last ↦ ?_
        calc
          ∑ y_last : Y,
              obsProb m (windowBelief m wN.1 wN.2) u_last y_last *
                maxWindowStepExpectation m (s + 1) wDist
                  (wN.1, appendInfoWindow wN.2 u_last y_last)
              ≤ ∑ y_last : Y,
                  obsProb m (windowBelief m wN.1 wN.2) u_last y_last *
                    (ρ * maxWindowStepExpectation m s wDist
                      (stepExtWindow m wN u_last y_last)) := by
                refine Finset.sum_le_sum fun y_last _ ↦ ?_
                refine mul_le_mul_of_nonneg_left ?_ (obsProb_nonneg m _ u_last y_last)
                have hinner :
                    maxWindowStepExpectation m (s + 1) wDist
                      (wN.1, appendInfoWindow wN.2 u_last y_last) =
                    Finset.univ.sup' Finset.univ_nonempty fun u_next : U ↦
                      ∑ y_next : Y,
                        obsProb m (windowBelief m (stepExtWindow m wN u_last y_last).1
                          (stepExtWindow m wN u_last y_last).2) u_next y_next *
                          maxWindowStepExpectation m s wDist
                            ((stepExtWindow m wN u_last y_last).1,
                              appendInfoWindow (stepExtWindow m wN u_last y_last).2
                                u_next y_next) := by
                  rw [maxWindowStepExpectation_succ]
                  refine Finset.sup'_congr Finset.univ_nonempty rfl fun u_next _ ↦ ?_
                  refine Finset.sum_congr rfl fun y_next _ ↦ ?_
                  rw [stepExtWindow_appendInfoWindow, windowBelief_appendInfoWindow,
                    stepExtWindow_def, windowBelief_shift]
                rw [hinner]
                exact ih (stepExtWindow m wN u_last y_last)
          _ = ρ * ∑ y_last : Y,
                obsProb m (windowBelief m wN.1 wN.2) u_last y_last *
                  maxWindowStepExpectation m s wDist (stepExtWindow m wN u_last y_last) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun y_last _ ↦ by ring
          _ ≤ ρ * maxWindowStepExpectation m (s + 1) wDist wN := by
                refine mul_le_mul_of_nonneg_left ?_ hρ_nonneg
                exact Finset.le_sup' (fun u' : U ↦ ∑ y_last : Y,
                  obsProb m (windowBelief m wN.1 wN.2) u' y_last *
                    maxWindowStepExpectation m s wDist (stepExtWindow m wN u' y_last)) hu_last
  rw [expectedWassersteinStability_def, expectedWassersteinStability_def,
    maxInitWindowExpectation_succ, ← maxInitWindowExpectation_const_mul m z₀ N hρ_nonneg]
  exact maxInitWindowExpectation_mono m z₀ N fun I₀ ↦ h_step_contr t (z₀, I₀)

/-- Repaired Corollary `Corl` (`L938–943`): under `MainAssumption`,
$$\bar{L}_t^N \le D \left(\frac{\alpha D (2 - \delta(Q))}{2}\right)^N.$$ -/
theorem expectedWassersteinStability_le_geometric {m : POMDPModel X Y U} (h : MainAssumption m)
    (z₀ zStar : BeliefSpace X) (N t : ℕ) :
    expectedWassersteinStability m z₀ zStar N t ≤
      stateDiam X *
        ((h.alpha : ℝ) * (stateDiam X / 2) *
          (2 - dobrushinErgodicCoeff m.obsKernel)) ^ N := by
  set ρ : ℝ := (h.alpha : ℝ) * (stateDiam X / 2) * (2 - dobrushinErgodicCoeff m.obsKernel)
  have hρ_nonneg : 0 ≤ ρ := by
    have hdob := dobrushinErgodicCoeff_le_one m.obsKernel
    exact mul_nonneg (mul_nonneg h.alpha.coe_nonneg
      (div_nonneg (stateDiam_nonneg X) zero_le_two)) (by linarith)
  induction N with
  | zero =>
      rw [pow_zero, mul_one]
      exact expectedWassersteinStability_le_diam m z₀ zStar 0 t
  | succ N ih =>
      calc
        expectedWassersteinStability m z₀ zStar (N + 1) t
            ≤ ρ * expectedWassersteinStability m z₀ zStar N t :=
              expectedWassersteinStability_succ_le h z₀ zStar N t
        _ ≤ ρ * (stateDiam X * ρ ^ N) := mul_le_mul_of_nonneg_left ih hρ_nonneg
        _ = stateDiam X * ρ ^ (N + 1) := by rw [pow_succ']; ring

/-- Repaired Corollary of Theorem `J_diff` (`L944–950`): under `MainAssumption`,
$$E_{z_0^-}^{\gamma}\left[\left|\tilde{J}_\beta^N(\hat{z}_0) - J_\beta^*(\hat{z}_0)\right|\right]
\le \frac{K_1 (1 - \beta) + \alpha \beta \|c\|_\infty}{(1 - \beta)^2} \, D
\left(\frac{\alpha D (2 - \delta(Q))}{2}\right)^N.$$ -/
theorem value_diff_le_wasserstein_geometric {m : POMDPModel X Y U} (h : MainAssumption m)
    (z₀ zStar : BeliefSpace X) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (N : ℕ)
    (γ : ∀ k : ℕ, InfoWindow Y U k → U) :
    initWindowExpectation m z₀ γ N (fun I₀ ↦
      |extApproxValue m zStar β (z₀, I₀) - extOptimalValue m β h.costBound (z₀, I₀)|) ≤
      (((h.costLip : ℝ) * (1 - β) + (h.alpha : ℝ) * β * h.costBound) / (1 - β) ^ 2) *
        (stateDiam X *
          ((h.alpha : ℝ) * (stateDiam X / 2) *
            (2 - dobrushinErgodicCoeff m.obsKernel)) ^ N) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  set K : ℝ := (h.costLip : ℝ) + (h.alpha : ℝ) * β * (h.costBound / (1 - β))
  have hK_nonneg : 0 ≤ K :=
    add_nonneg h.costLip.coe_nonneg
      (mul_nonneg (mul_nonneg h.alpha.coe_nonneg hβ₀)
        (div_nonneg h.costBound_nonneg h1β.le))
  set B : ℝ := stateDiam X *
    ((h.alpha : ℝ) * (stateDiam X / 2) * (2 - dobrushinErgodicCoeff m.obsKernel)) ^ N
  have htsum : (∑' t : ℕ, β ^ t * expectedWassersteinStability m z₀ zStar N t) ≤
      B * (1 - β)⁻¹ := by
    have hgeom := (summable_geometric_of_lt_one hβ₀ hβ₁).mul_left B
    have htsum_eq : (∑' t : ℕ, B * β ^ t) = B * (1 - β)⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hβ₀ hβ₁]
    rw [← htsum_eq]
    refine Summable.tsum_le_tsum (fun t ↦ ?_)
      (summable_beta_pow_mul_expectedWassersteinStability m z₀ zStar hβ₀ hβ₁ N) hgeom
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left (expectedWassersteinStability_le_geometric h z₀ zStar N t)
      (pow_nonneg hβ₀ t)
  refine (value_diff_le_wasserstein_series h z₀ zStar hβ₀ hβ₁ N γ).trans ?_
  calc
    K * (∑' t : ℕ, β ^ t * expectedWassersteinStability m z₀ zStar N t)
        ≤ K * (B * (1 - β)⁻¹) := mul_le_mul_of_nonneg_left htsum hK_nonneg
    _ = (((h.costLip : ℝ) * (1 - β) + (h.alpha : ℝ) * β * h.costBound) / (1 - β) ^ 2) * B := by
          dsimp only [K]
          field_simp [h1β.ne']

/-- Repaired Corollary `Corollary_j_diff` (`L951–958`): under `MainAssumption`,
$$E_{z_0^-}^{\gamma}\left[\left|J_\beta(\hat{z}_0, \tilde{\phi}^N) -
J_\beta^*(\hat{z}_0)\right|\right] \le
\frac{2 \left(K_1 (1 - \beta) + \alpha \beta \|c\|_\infty\right)}{(1 - \beta)^2} \, D
\left(\frac{\alpha D (2 - \delta(Q))}{2}\right)^N.$$ -/
theorem policy_loss_le_wasserstein_geometric {m : POMDPModel X Y U} (h : MainAssumption m)
    (z₀ zStar : BeliefSpace X) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (N : ℕ)
    (γ : ∀ k : ℕ, InfoWindow Y U k → U) :
    initWindowExpectation m z₀ γ N (fun I₀ ↦
      |extWindowPolicyValue m zStar β h.costBound (z₀, I₀) -
        extOptimalValue m β h.costBound (z₀, I₀)|) ≤
      (2 * ((h.costLip : ℝ) * (1 - β) + (h.alpha : ℝ) * β * h.costBound) / (1 - β) ^ 2) *
        (stateDiam X *
          ((h.alpha : ℝ) * (stateDiam X / 2) *
            (2 - dobrushinErgodicCoeff m.obsKernel)) ^ N) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  set K : ℝ := (h.costLip : ℝ) + (h.alpha : ℝ) * β * (h.costBound / (1 - β))
  have hK2_nonneg : 0 ≤ 2 * K :=
    mul_nonneg zero_le_two (add_nonneg h.costLip.coe_nonneg
      (mul_nonneg (mul_nonneg h.alpha.coe_nonneg hβ₀)
        (div_nonneg h.costBound_nonneg h1β.le)))
  set B : ℝ := stateDiam X *
    ((h.alpha : ℝ) * (stateDiam X / 2) * (2 - dobrushinErgodicCoeff m.obsKernel)) ^ N
  have htsum : (∑' t : ℕ, β ^ t * expectedWassersteinStability m z₀ zStar N t) ≤
      B * (1 - β)⁻¹ := by
    have hgeom := (summable_geometric_of_lt_one hβ₀ hβ₁).mul_left B
    have htsum_eq : (∑' t : ℕ, B * β ^ t) = B * (1 - β)⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hβ₀ hβ₁]
    rw [← htsum_eq]
    refine Summable.tsum_le_tsum (fun t ↦ ?_)
      (summable_beta_pow_mul_expectedWassersteinStability m z₀ zStar hβ₀ hβ₁ N) hgeom
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left (expectedWassersteinStability_le_geometric h z₀ zStar N t)
      (pow_nonneg hβ₀ t)
  refine (policy_loss_le_wasserstein_series h z₀ zStar hβ₀ hβ₁ N γ).trans ?_
  calc
    2 * K * (∑' t : ℕ, β ^ t * expectedWassersteinStability m z₀ zStar N t)
        ≤ 2 * K * (B * (1 - β)⁻¹) := mul_le_mul_of_nonneg_left htsum hK2_nonneg
    _ = (2 * ((h.costLip : ℝ) * (1 - β) + (h.alpha : ℝ) * β * h.costBound) / (1 - β) ^ 2) * B := by
          dsimp only [K]
          field_simp [h1β.ne']

end WassersteinContraction

end Papers.arxiv_2409_04351
