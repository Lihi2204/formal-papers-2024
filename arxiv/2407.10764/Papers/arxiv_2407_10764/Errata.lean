module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yijie Wang, Grani A. Hanasusanto, and Chin Pang Ho, "Generalization Bounds for Contextual Stochastic
Optimization using Kernel Regression", arXiv:2407.10764v1 (snapshot dated 2024-07-15),
https://arxiv.org/abs/2407.10764. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2407_10764.Setup

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Boundary-Support and Kernel-Scaling Counterexamples for arXiv:2407.10764

Explicit Lean counterexamples demonstrating the exact boundary-support and scaling conditions
identified during the formalization of `Manuscript.tex`
(arXiv:2407.10764v1, snapshot dated 2024-07-15).

## Main declarations

- `Papers.arxiv_2407_10764.erratum_naive_kernel_scaling`: literal substitution of
  Eq. (3) ($\mathcal{K}(\bm\theta) = \mathbb{I}(\|\bm\theta\| \le h)$) into
  Eq. (2) differs from Proposition 1's indicator weight
  $\mathbb{I}(\|\bm\gamma - \bm\gamma^i\| \le h)$ when $h \ne 1$.
- `Papers.arxiv_2407_10764.erratum_prop1_boundary_support`: Proposition 1
  fails on a genuine uniform-rectangle covariate density satisfying
  (A1)--(A3) and $\bm\gamma \in \mathrm{int}(\mathrm{supp}(f))$ when $\overline{B}(\bm\gamma, h)$
  is not contained a.e. in $\mathrm{supp}(f)$.
- `Papers.arxiv_2407_10764.erratum_thm1_boundary_support`: Theorem 1
  fails under (A1)--(A3) and $0 < \tau \le D$ when
  $\overline{B}(\bm\gamma, h(n)) \not\subseteq \mathrm{supp}(f)$ a.e.
- `Papers.arxiv_2407_10764.erratum_cor1_boundary_support`: Corollary 1
  fails under (A1)--(A3) and $0 < \epsilon \le 8 D L_x$ at
  $n \ge N_{\mathrm{sample}}$ when $\overline{B}(\bm\gamma, h(n)) \not\subseteq \mathrm{supp}(f)$
  a.e.

## Source correspondence

From `Manuscript.tex` (arXiv:2407.10764v1, snapshot dated 2024-07-15):

- Section 1, Eq. (3) (line 193): `erratum_naive_kernel_scaling`.
- Section 2, Proposition 1 (lines 268--282, 387--391): `erratum_prop1_boundary_support`.
- Section 2, Theorem 1 (lines 237--248): `erratum_thm1_boundary_support`.
- Section 2, Corollary 1 (lines 252--257): `erratum_cor1_boundary_support`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Metric Real
open scoped ENNReal NNReal

namespace Papers.arxiv_2407_10764

section ThinRectangleModel

private noncomputable def rectSet (w : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {θ | θ 0 ∈ Set.Icc 0 w ∧ θ 1 ∈ Set.Icc 0 (1 / w)}

private lemma measurableSet_rectSet (w : ℝ) : MeasurableSet (rectSet w) :=
  ((measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ 0).measurable).inter
    (measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ 1).measurable))

private noncomputable def rectDensity (w : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (rectSet w).indicator 1 θ

private lemma rectDensity_lower (w : ℝ) (θ : EuclideanSpace ℝ (Fin 2))
    (hθ : rectDensity w θ ≠ 0) : (1 : ℝ) ≤ rectDensity w θ := by
  by_cases hmem : θ ∈ rectSet w
  · simp [rectDensity, hmem]
  · simp [rectDensity, hmem] at hθ

private noncomputable def rectCovMeasure (w : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  volume.withDensity fun θ ↦ ENNReal.ofReal (rectDensity w θ)

private lemma rectCovMeasure_eq_restrict (w : ℝ) :
    rectCovMeasure w = volume.restrict (rectSet w) := by
  rw [rectCovMeasure]
  have hfn : (fun θ ↦ ENNReal.ofReal (rectDensity w θ)) = (rectSet w).indicator 1 := by
    ext θ
    by_cases hmem : θ ∈ rectSet w <;> simp [rectDensity, hmem]
  rw [hfn, withDensity_indicator (measurableSet_rectSet w),
    show (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) = fun _ ↦ 1 from rfl, withDensity_const]
  simp

private lemma volume_rect_box (a₀ b₀ a₁ b₁ : ℝ) :
    volume {θ : EuclideanSpace ℝ (Fin 2) | θ 0 ∈ Set.Icc a₀ b₀ ∧ θ 1 ∈ Set.Icc a₁ b₁} =
      ENNReal.ofReal (b₀ - a₀) * ENNReal.ofReal (b₁ - a₁) := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {θ | θ 0 ∈ Set.Icc a₀ b₀ ∧ θ 1 ∈ Set.Icc a₁ b₁}
  have hS : MeasurableSet S :=
    ((measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ 0).measurable).inter
      (measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ 1).measurable))
  rw [← (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage hS.nullMeasurableSet]
  have hpre : (WithLp.toLp 2) ⁻¹' S = Set.univ.pi ![Set.Icc a₀ b₀, Set.Icc a₁ b₁] := by
    ext x
    simp [S, Set.mem_pi, Fin.forall_fin_two]
  rw [hpre, MeasureTheory.volume_pi_pi, Fin.prod_univ_two]
  simp [Real.volume_Icc]

private lemma isProbabilityMeasure_rectCovMeasure {w : ℝ} (hw : 0 < w) :
    IsProbabilityMeasure (rectCovMeasure w) := by
  constructor
  rw [rectCovMeasure_eq_restrict, Measure.restrict_apply_univ]
  change volume {θ : EuclideanSpace ℝ (Fin 2) | θ 0 ∈ Set.Icc 0 w ∧ θ 1 ∈ Set.Icc 0 (1 / w)} = 1
  rw [volume_rect_box 0 w 0 (1 / w), sub_zero, sub_zero,
    ← ENNReal.ofReal_mul hw.le, mul_one_div_cancel hw.ne', ENNReal.ofReal_one]

private noncomputable def rectCenter (w : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![w / 2, 1 / (2 * w)]

private lemma rectCenter_mem_interior {w : ℝ} (hw : 0 < w) :
    rectCenter w ∈ interior (rectSet w) := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    {θ | θ 0 ∈ Set.Ioo 0 w ∧ θ 1 ∈ Set.Ioo 0 (1 / w)}
  have hU_open : IsOpen U :=
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1))
  have hU_sub : U ⊆ rectSet w := fun θ ⟨h0, h1⟩ ↦
    ⟨Set.Ioo_subset_Icc_self h0, Set.Ioo_subset_Icc_self h1⟩
  have hU_mem : rectCenter w ∈ U := by
    have h0 : (rectCenter w) 0 = w / 2 := rfl
    have h1 : (rectCenter w) 1 = 1 / (2 * w) := rfl
    refine ⟨⟨by linarith, by linarith⟩, ⟨by rw [h1]; positivity, ?_⟩⟩
    rw [h1, div_lt_div_iff₀ (by positivity) hw]
    linarith
  exact interior_maximal hU_sub hU_open hU_mem

private lemma rectCovMeasure_closedBall_le {w h : ℝ} (hw : 0 < w) (hh : 0 ≤ h) :
    (rectCovMeasure w).real (Metric.closedBall (rectCenter w) h) ≤ 2 * w * h := by
  rw [measureReal_def, rectCovMeasure_eq_restrict,
    Measure.restrict_apply measurableSet_closedBall]
  let box : Set (EuclideanSpace ℝ (Fin 2)) :=
    {θ | θ 0 ∈ Set.Icc 0 w ∧ θ 1 ∈ Set.Icc (1 / (2 * w) - h) (1 / (2 * w) + h)}
  have hsub : Metric.closedBall (rectCenter w) h ∩ rectSet w ⊆ box := by
    intro θ ⟨hball, hrect⟩
    refine ⟨hrect.1, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hball
    have hcoord : |θ 1 - (rectCenter w) 1| ≤ h := by
      have h1 : ‖(θ - rectCenter w) 1‖ ≤ ‖θ - rectCenter w‖ :=
        PiLp.norm_apply_le (θ - rectCenter w) 1
      simpa [Real.norm_eq_abs] using h1.trans hball
    have hval : (rectCenter w) 1 = 1 / (2 * w) := rfl
    rw [hval, abs_le] at hcoord
    exact ⟨by linarith [hcoord.1], by linarith [hcoord.2]⟩
  have hle : volume (Metric.closedBall (rectCenter w) h ∩ rectSet w) ≤ volume box :=
    measure_mono hsub
  have hvol : volume box = ENNReal.ofReal w * ENNReal.ofReal (2 * h) := by
    have h := volume_rect_box 0 w (1 / (2 * w) - h) (1 / (2 * w) + h)
    convert h using 2 <;> ring_nf
  rw [hvol, ← ENNReal.ofReal_mul hw.le] at hle
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal (mul_nonneg hw.le (by linarith))] at hreal
  linarith

private noncomputable def errLoss (x : EuclideanSpace ℝ (Fin 1))
    (_ξ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  1 - max 0 (min 1 (x 0))

private lemma measurable_errLoss (x : EuclideanSpace ℝ (Fin 1)) : Measurable (errLoss x) :=
  measurable_const

private lemma errLoss_mem_Icc (x ξ : EuclideanSpace ℝ (Fin 1)) :
    errLoss x ξ ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp only [errLoss]
  have hmin : min 1 (x 0) ≤ 1 := min_le_left _ _
  have h0 : 0 ≤ max 0 (min 1 (x 0)) := le_max_left _ _
  have h1 : max 0 (min 1 (x 0)) ≤ 1 := max_le zero_le_one hmin
  exact ⟨by linarith, by linarith⟩

private lemma errLoss_lip (x₁ x₂ ξ : EuclideanSpace ℝ (Fin 1)) :
    |errLoss x₁ ξ - errLoss x₂ ξ| ≤ 1 * dist x₁ x₂ := by
  dsimp only [errLoss]
  have hcoord : |x₁ 0 - x₂ 0| ≤ dist x₁ x₂ := by
    rw [dist_eq_norm]
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x₁ - x₂) 0
  have hmin : |min 1 (x₁ 0) - min 1 (x₂ 0)| ≤ |x₁ 0 - x₂ 0| := by
    simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (x₁ 0 - x₂ 0))] using
      abs_min_sub_min_le_max (1 : ℝ) (x₁ 0) 1 (x₂ 0)
  have hmax : |max 0 (min 1 (x₁ 0)) - max 0 (min 1 (x₂ 0))| ≤ |min 1 (x₁ 0) - min 1 (x₂ 0)| := by
    rw [max_comm 0 (min 1 (x₁ 0)), max_comm 0 (min 1 (x₂ 0))]
    exact abs_max_sub_max_le_abs _ _ _
  have heq : |(1 - max 0 (min 1 (x₁ 0))) - (1 - max 0 (min 1 (x₂ 0)))| =
      |max 0 (min 1 (x₁ 0)) - max 0 (min 1 (x₂ 0))| := by
    rw [show (1 - max 0 (min 1 (x₁ 0))) - (1 - max 0 (min 1 (x₂ 0))) =
      -(max 0 (min 1 (x₁ 0)) - max 0 (min 1 (x₂ 0))) by ring, abs_neg]
  linarith

private lemma conditionalLoss_errLoss {κ : Kernel (EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace ℝ (Fin 1))} [IsMarkovKernel κ] (x : EuclideanSpace ℝ (Fin 1))
    (γ : EuclideanSpace ℝ (Fin 2)) :
    conditionalLoss κ errLoss x γ = 1 - max 0 (min 1 (x 0)) := by
  rw [conditionalLoss_apply]
  change ∫ _, (1 - max 0 (min 1 (x 0))) ∂(κ γ) = _
  simp

private noncomputable def unitIntervalSet : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | x 0 ∈ Set.Icc 0 1}

private lemma unitIntervalSet_bdd : Bornology.IsBounded unitIntervalSet := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨1, fun x hx ↦ ?_⟩
  have h1 : ‖x‖ = |x 0| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  rw [h1, abs_of_nonneg hx.1]
  exact hx.2

private lemma unitIntervalSet_diam : Metric.diam unitIntervalSet = 1 := by
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le zero_le_one fun x hx y hy ↦ ?_
    have hxy : dist x y = |x 0 - y 0| := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    rw [hxy, abs_le]
    exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  · have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ unitIntervalSet := ⟨le_rfl, zero_le_one⟩
    have h1 : WithLp.toLp 2 ![1] ∈ unitIntervalSet := ⟨zero_le_one, le_rfl⟩
    have hd := Metric.dist_le_diam_of_mem unitIntervalSet_bdd h1 h0
    have hdist : dist (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) 0 = 1 := by
      rw [dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp
    linarith

private lemma emptyCell_prob_eq (n : ℕ) {w : ℝ} (hw : 0 < w)
    (γ : EuclideanSpace ℝ (Fin 2)) (h : ℝ) :
    let μ₀ : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :=
      (rectCovMeasure w).prod (Measure.dirac 0)
    let P : Measure (Fin n → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :=
      Measure.pi fun _ ↦ μ₀
    let γSamp : Fin n → (Fin n → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) →
        EuclideanSpace ℝ (Fin 2) := fun i ω ↦ (ω i).1
    P.real {ω | (Finset.univ.filter fun i : Fin n ↦ dist γ (γSamp i ω) ≤ h) = ∅} =
      (1 - (rectCovMeasure w).real (Metric.closedBall γ h)) ^ n := by
  have : IsProbabilityMeasure (rectCovMeasure w) := isProbabilityMeasure_rectCovMeasure hw
  intro μ₀ P γSamp
  have hset : {ω | (Finset.univ.filter fun i : Fin n ↦ dist γ (γSamp i ω) ≤ h) = ∅} =
      Set.univ.pi fun _ : Fin n ↦ (Metric.closedBall γ h)ᶜ ×ˢ Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies,
      not_le, Set.mem_pi, Set.mem_prod, Set.mem_compl_iff, Metric.mem_closedBall, Set.mem_univ,
      and_true, γSamp]
    refine forall_congr' fun i ↦ ?_
    rw [dist_comm]
  rw [hset, measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow]
  congr 1
  have hprod : μ₀ ((Metric.closedBall γ h)ᶜ ×ˢ Set.univ) =
      rectCovMeasure w (Metric.closedBall γ h)ᶜ := by
    rw [Measure.prod_prod, measure_univ, mul_one]
  rw [hprod, ← measureReal_def, measureReal_compl measurableSet_closedBall, probReal_univ]

end ThinRectangleModel

section ErrataTheorems

/-- Scaling counterexample for the unnormalized spherical indicator: evaluating
$\theta \mapsto \mathbf{1}(\|\theta\| \le h)$ at $(\bm\gamma - \bm\gamma')/h$ produces the
threshold $\|\bm\gamma - \bm\gamma'\| \le h^2$ rather than $\|\bm\gamma - \bm\gamma'\| \le h$,
disagreeing with `sphericalKernel (dist γ γ' / h)` at $h = 2$, $\bm\gamma = 0$,
$\bm\gamma' = 3$. -/
theorem erratum_naive_kernel_scaling :
    ∃ (h : ℝ) (γ γ' : EuclideanSpace ℝ (Fin 1)), 0 < h ∧
      (if dist γ γ' / h ≤ h then (1 : ℝ) else 0) ≠ sphericalKernel (dist γ γ' / h) := by
  refine ⟨2, 0, WithLp.toLp 2 ![3], two_pos, ?_⟩
  have hd : dist (0 : EuclideanSpace ℝ (Fin 1)) (WithLp.toLp 2 ![3]) = 3 := by
    rw [dist_zero_left, EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
  rw [sphericalKernel_div_eq_ite two_pos, hd]
  norm_num

/-- Boundary-support counterexample for the fixed-decision generalization bound: with $p = 2$,
$n = 4$, $h = 1$, $\epsilon = 1/2$, $L_\gamma = 1/8$, uniform covariate density
$f = \mathbf{1}_{[0, 1/100] \times [0, 100]}$ ($\underline{f} = 1$), and interior covariate
$\bm\gamma = (1/200, 50) \in \mathrm{int}(\{f \ne 0\})$, the density lower bound and
bounded/Lipschitz loss assumptions hold yet the failure probability strictly exceeds
$2 \exp(-n c \underline{f} h^p \epsilon^2 / 2)$. -/
theorem erratum_prop1_boundary_support :
    ∃ (n : ℕ) (μ₀ : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)))
      (_ : IsProbabilityMeasure μ₀)
      (h : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) (fLower : ℝ)
      (γ : EuclideanSpace ℝ (Fin 2))
      (ℓ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (x : EuclideanSpace ℝ (Fin 1)) (Lγ ε : ℝ),
      0 < n ∧ 0 < h ∧ 0 < fLower ∧ 0 ≤ Lγ ∧ 0 ≤ ε ∧ ε ≤ 1 ∧
      μ₀.fst = volume.withDensity (fun θ ↦ ENNReal.ofReal (f θ)) ∧
      (∀ θ, f θ ≠ 0 → fLower ≤ f θ) ∧
      γ ∈ interior {θ | f θ ≠ 0} ∧
      Measurable (ℓ x) ∧ (∀ ξ, ℓ x ξ ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ γ₁ γ₂,
        |conditionalLoss μ₀.condKernel ℓ x γ₁ - conditionalLoss μ₀.condKernel ℓ x γ₂| ≤
          Lγ * dist γ₁ γ₂) ∧
      2 * Real.exp (-(n : ℝ) * unitBallVolumeConst 2 * fLower * h ^ 2 * ε ^ 2 / 2) <
        (Measure.pi fun _ : Fin n ↦ μ₀).real
          {ω : Fin n → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) |
            Lγ * h + ε < |conditionalLoss μ₀.condKernel ℓ x γ -
              nwExpectedLoss h (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) ℓ γ x|} := by
  let w : ℝ := 1 / 100
  have hw : 0 < w := by norm_num [w]
  have : IsProbabilityMeasure (rectCovMeasure w) := isProbabilityMeasure_rectCovMeasure hw
  let μ₀ : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :=
    (rectCovMeasure w).prod (Measure.dirac 0)
  let γ := rectCenter w
  refine ⟨4, μ₀, inferInstance, 1, rectDensity w, 1, γ, errLoss, 0, 1 / 8, 1 / 2,
    by norm_num, one_pos, one_pos, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_,
    measurable_errLoss 0, errLoss_mem_Icc 0, ?_, ?_⟩
  · rw [Measure.fst_prod]; rfl
  · exact rectDensity_lower w
  · have hsupp : {θ | rectDensity w θ ≠ 0} = rectSet w := by
      ext θ; by_cases hmem : θ ∈ rectSet w <;> simp [rectDensity, hmem]
    rw [hsupp]
    exact rectCenter_mem_interior hw
  · intro γ₁ γ₂
    rw [conditionalLoss_errLoss, conditionalLoss_errLoss, sub_self, abs_zero]
    exact mul_nonneg (by norm_num) dist_nonneg
  · have hph : (rectCovMeasure w).real (Metric.closedBall γ 1) ≤ 1 / 50 := by
      have hle := rectCovMeasure_closedBall_le hw zero_le_one
      norm_num [w] at hle
      exact hle
    have hempty_sub :
        {ω : Fin 4 → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) |
          (Finset.univ.filter fun i : Fin 4 ↦ dist γ (ω i).1 ≤ 1) = ∅} ⊆
        {ω : Fin 4 → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) |
          (1 / 8 : ℝ) * 1 + 1 / 2 < |conditionalLoss μ₀.condKernel errLoss 0 γ -
            nwExpectedLoss 1 (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) errLoss γ 0|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [nwExpectedLoss_of_count_eq_zero one_pos (fun i ↦ (ω i).2) errLoss 0 hω,
        conditionalLoss_errLoss]
      simp only [PiLp.zero_apply, min_eq_right zero_le_one, max_eq_right le_rfl, sub_zero,
        abs_one]
      norm_num
    have hfail_ge : (9 / 10 : ℝ) < (Measure.pi fun _ : Fin 4 ↦ μ₀).real
        {ω : Fin 4 → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) |
          (1 / 8 : ℝ) * 1 + 1 / 2 < |conditionalLoss μ₀.condKernel errLoss 0 γ -
            nwExpectedLoss 1 (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) errLoss γ 0|} := by
      have hprob := emptyCell_prob_eq 4 hw γ 1
      dsimp only at hprob
      have hpow : (9 / 10 : ℝ) < (1 - (rectCovMeasure w).real (Metric.closedBall γ 1)) ^ 4 := by
        have h1 : (49 / 50 : ℝ) ≤ 1 - (rectCovMeasure w).real (Metric.closedBall γ 1) := by linarith
        have hpow_le : (49 / 50 : ℝ) ^ 4 ≤
            (1 - (rectCovMeasure w).real (Metric.closedBall γ 1)) ^ 4 :=
          pow_le_pow_left₀ (by norm_num) h1 4
        linarith [show (9 / 10 : ℝ) < (49 / 50 : ℝ) ^ 4 by norm_num]
      exact hpow.trans_le (hprob.symm ▸ measureReal_mono hempty_sub (measure_ne_top _ _))
    have hc2 : 3 < unitBallVolumeConst 2 := by
      rw [unitBallVolumeConst_def, show ((2 : ℕ) : ℝ) / 2 + 1 = 1 + 1 by norm_num,
        Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one, div_one,
        show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
      exact Real.pi_gt_three
    have hexp_lt :
        2 * Real.exp (-(4 : ℝ) * unitBallVolumeConst 2 * 1 * 1 ^ 2 * (1 / 2) ^ 2 / 2) <
          (9 / 10 : ℝ) := by
      have hneg : -(4 : ℝ) * unitBallVolumeConst 2 * 1 * 1 ^ 2 * (1 / 2) ^ 2 / 2 <
          -(3 / 2 : ℝ) := by
        linarith
      have hexp_pos : (29 / 8 : ℝ) ≤ Real.exp (3 / 2 : ℝ) := by
        have hq := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)
        linarith
      have hexp_neg : Real.exp (-(3 / 2 : ℝ)) ≤ 8 / 29 := by
        rw [Real.exp_neg, show (8 / 29 : ℝ) = (29 / 8)⁻¹ by norm_num]
        exact inv_anti₀ (by norm_num) hexp_pos
      have hm : Real.exp (-(4 : ℝ) * unitBallVolumeConst 2 * 1 * 1 ^ 2 * (1 / 2) ^ 2 / 2) <
          Real.exp (-(3 / 2 : ℝ)) := Real.exp_lt_exp.mpr hneg
      linarith
    exact hexp_lt.trans hfail_ge

private lemma unitBallVolumeConst_two_gt_three : (3 : ℝ) < unitBallVolumeConst 2 := by
  rw [unitBallVolumeConst_def, show ((2 : ℕ) : ℝ) / 2 + 1 = 1 + 1 by norm_num,
    Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one, div_one,
    show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
  exact Real.pi_gt_three

private lemma exp_log_768_lt_8 : Real.log (2 * 3 ^ 1 * (1 / (1 / 16)) ^ 1 / (1 / 8)) < 8 := by
  have hval : (2 : ℝ) * 3 ^ 1 * (1 / (1 / 16)) ^ 1 / (1 / 8) = 768 := by norm_num
  rw [hval, Real.log_lt_iff_lt_exp (by norm_num)]
  have he1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    have hq := Real.quadratic_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1)
    linarith
  have he8 : Real.exp 8 = (Real.exp 1) ^ 8 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hpow : (768 : ℝ) < (5 / 2 : ℝ) ^ 8 := by norm_num
  exact hpow.trans_le (he8 ▸ pow_le_pow_left₀ (by norm_num) he1 8)

private lemma opt_subopt_err_1M_lt_one :
    optimalSuboptimalityError 1000000 1 2 1 (1 / 16) (1 / 8) 1 1 1 < 1 := by
  rw [optimalSuboptimalityError_def]
  have hc2 := unitBallVolumeConst_two_gt_three
  have hlog_pos : 0 < Real.log (2 * 3 ^ 1 * (1 / (1 / 16)) ^ 1 / (1 / 8)) := by
    apply Real.log_pos; norm_num
  have harg : 2 * Real.log (2 * 3 ^ 1 * (1 / (1 / 16)) ^ 1 / (1 / 8)) /
      ((1000000 : ℝ) * unitBallVolumeConst 2 * 1) < (1 / 12 : ℝ) ^ 4 := by
    have hnum : 2 * Real.log (2 * 3 ^ 1 * (1 / (1 / 16)) ^ 1 / (1 / 8)) < 16 := by
      linarith [exp_log_768_lt_8]
    have hden : (3000000 : ℝ) < (1000000 : ℝ) * unitBallVolumeConst 2 * 1 := by linarith
    have hdiv1 : 2 * Real.log (2 * 3 ^ 1 * (1 / (1 / 16)) ^ 1 / (1 / 8)) /
        ((1000000 : ℝ) * unitBallVolumeConst 2 * 1) < 16 / (3000000 : ℝ) :=
      div_lt_div₀ hnum hden.le (by positivity) (by positivity)
    linarith [show (16 / (3000000 : ℝ)) < (1 / 12 : ℝ) ^ 4 by norm_num]
  have hrpow : (2 * Real.log (2 * 3 ^ 1 * (1 / (1 / 16)) ^ 1 / (1 / 8)) /
      ((1000000 : ℝ) * unitBallVolumeConst 2 * 1)) ^ (1 / ((2 : ℝ) + 2)) < 1 / 12 := by
    have hexp : (1 / ((2 : ℝ) + 2)) = (4 : ℝ)⁻¹ := by norm_num
    rw [hexp]
    refine (Real.rpow_lt_rpow_iff (Real.rpow_nonneg (div_nonneg (by positivity) (by positivity)) _)
      (by norm_num) (by norm_num : (0 : ℝ) < 4)).mp ?_
    rw [← Real.rpow_mul (div_nonneg (by positivity) (by positivity)),
      show (4 : ℝ)⁻¹ * 4 = 1 by norm_num, Real.rpow_one,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact harg
  have h16 : (4 * (2 : ℝ) ^ 2) ^ (1 / ((2 : ℝ) + 2)) = 2 := by
    have heq : (4 * (2 : ℝ) ^ 2) = (2 : ℝ) ^ 4 := by norm_num
    have hexp : (1 / ((2 : ℝ) + 2)) = (1 / 4 : ℝ) := by norm_num
    rw [heq, hexp, ← Real.rpow_natCast (2 : ℝ) 4, ← Real.rpow_mul zero_le_two]
    norm_num
  have hcoeff : 2 * (1 : ℝ) ^ ((2 : ℝ) / ((2 : ℝ) + 2)) *
      (((2 : ℝ) + 2) / (4 * (2 : ℝ) ^ 2) ^ (1 / ((2 : ℝ) + 2))) = 4 := by
    rw [Real.one_rpow, h16]
    norm_num
  push_cast
  rw [hcoeff]
  linarith

private lemma sampleComplexity_1M_le :
    sampleComplexityThreshold 1 2 1 (1 / 8) 1 1 1 (1 / 2) ≤ 1000000 := by
  rw [sampleComplexityThreshold_def]
  have hc2 := unitBallVolumeConst_two_gt_three
  have hval : (2 : ℝ) * 3 ^ 1 * (1 / (1 / 16)) ^ 1 / (1 / 8) =
      (2 : ℝ) * 3 ^ 1 * (8 * 1 * 1 / (1 / 2)) ^ 1 / (1 / 8) := by norm_num
  have hlog : Real.log (2 * 3 ^ 1 * (8 * 1 * 1 / (1 / 2)) ^ 1 / (1 / 8)) < 8 :=
    hval ▸ exp_log_768_lt_8
  have hnum : (2 : ℝ) ^ (2 * 2 + 3) * 1 ^ 2 * ((2 : ℝ) + 2) ^ (2 + 2) *
      Real.log (2 * 3 ^ 1 * (8 * 1 * 1 / (1 / 2)) ^ 1 / (1 / 8)) < 32768 * 8 := by
    nlinarith [show (2 : ℝ) ^ (2 * 2 + 3) * 1 ^ 2 * ((2 : ℝ) + 2) ^ (2 + 2) = 32768 by norm_num]
  have hden : (3 / 4 : ℝ) < (2 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (2 + 2) * unitBallVolumeConst 2 * 1 := by
    nlinarith [show (2 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (2 + 2) = 1 / 4 by norm_num]
  have hdiv : ((2 : ℝ) ^ (2 * 2 + 3) * 1 ^ 2 * ((2 : ℝ) + 2) ^ (2 + 2) *
      Real.log (2 * 3 ^ 1 * (8 * 1 * 1 / (1 / 2)) ^ 1 / (1 / 8))) /
      ((2 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (2 + 2) * unitBallVolumeConst 2 * 1) < (32768 * 8) / (3 / 4) :=
    div_lt_div₀ hnum hden.le (by positivity) (by positivity)
  linarith [show (32768 * 8 : ℝ) / (3 / 4) < 1000000 by norm_num]

private lemma emptyCell_prob_gt_three_quarters (n : ℕ) (hn : 0 < n) {h : ℝ} (hh : 0 < h) :
    let w : ℝ := 1 / (8 * ((n : ℝ) + 1) * (h + 1))
    let μ₀ : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :=
      (rectCovMeasure w).prod (Measure.dirac 0)
    (3 / 4 : ℝ) < (Measure.pi fun _ : Fin n ↦ μ₀).real
      {ω | (Finset.univ.filter fun i : Fin n ↦ dist (rectCenter w) (ω i).1 ≤ h) = ∅} := by
  intro w μ₀
  have hw : 0 < w := by positivity
  have : IsProbabilityMeasure (rectCovMeasure w) := isProbabilityMeasure_rectCovMeasure hw
  have hph : (rectCovMeasure w).real (Metric.closedBall (rectCenter w) h) ≤
      1 / (4 * ((n : ℝ) + 1)) := by
    have hle := rectCovMeasure_closedBall_le hw hh.le
    refine hle.trans ?_
    dsimp only [w]
    rw [show 2 * (1 / (8 * ((n : ℝ) + 1) * (h + 1))) * h =
        (1 / (4 * ((n : ℝ) + 1))) * (h / (h + 1)) by field_simp; ring]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by linarith)).mpr (by linarith))
  rw [emptyCell_prob_eq n hw (rectCenter w) h]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : 1 - (1 / (4 * ((n : ℝ) + 1))) ≤
      1 - (rectCovMeasure w).real (Metric.closedBall (rectCenter w) h) := by linarith
  have hbern : 1 + (n : ℝ) * (-(1 / (4 * ((n : ℝ) + 1)))) ≤
      (1 - (1 / (4 * ((n : ℝ) + 1)))) ^ n :=
    one_add_mul_le_pow (by
      have hden_pos : (0 : ℝ) < 4 * ((n : ℝ) + 1) := by positivity
      have hdiv_le : 1 / (4 * ((n : ℝ) + 1)) ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
      linarith) n
  have hpow : (1 - (1 / (4 * ((n : ℝ) + 1)))) ^ n ≤
      (1 - (rectCovMeasure w).real (Metric.closedBall (rectCenter w) h)) ^ n :=
    pow_le_pow_left₀ (by
      have hden_pos : (0 : ℝ) < 4 * ((n : ℝ) + 1) := by positivity
      have hdiv_le : 1 / (4 * ((n : ℝ) + 1)) ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
      linarith) h1 n
  have hlt : (3 / 4 : ℝ) < 1 + (n : ℝ) * (-(1 / (4 * ((n : ℝ) + 1)))) := by
    rw [mul_neg, ← sub_eq_add_neg, lt_sub_iff_add_lt]
    have hmul : (n : ℝ) * (1 / (4 * ((n : ℝ) + 1))) < 1 / 4 := by
      rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  exact hlt.trans_le (hbern.trans hpow)

private lemma erratum_thm1_of_lt (n : ℕ) (hn : 0 < n)
    (hopt : optimalSuboptimalityError n 1 2 1 (1 / 16) (1 / 8) 1 1 1 < 1) :
    ∃ (μ₀ : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)))
      (_ : IsProbabilityMeasure μ₀)
      (f : EuclideanSpace ℝ (Fin 2) → ℝ) (fLower : ℝ)
      (γ : EuclideanSpace ℝ (Fin 2))
      (𝒳 : Set (EuclideanSpace ℝ (Fin 1)))
      (ℓ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (Lx Lγ τ δ : ℝ) (xStar : EuclideanSpace ℝ (Fin 1))
      (xHat : (Fin n → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) →
        EuclideanSpace ℝ (Fin 1)),
      0 < fLower ∧ 0 ≤ Lx ∧ 0 < Lγ ∧ 0 < τ ∧ τ ≤ Metric.diam 𝒳 ∧
      0 < δ ∧ δ < 1 ∧ 𝒳.Nonempty ∧ Bornology.IsBounded 𝒳 ∧
      μ₀.fst = volume.withDensity (fun θ ↦ ENNReal.ofReal (f θ)) ∧
      (∀ θ, f θ ≠ 0 → fLower ≤ f θ) ∧
      γ ∈ interior {θ | f θ ≠ 0} ∧
      (∀ x, Measurable (ℓ x)) ∧ (∀ x ξ, ℓ x ξ ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x₁ x₂ ξ, |ℓ x₁ ξ - ℓ x₂ ξ| ≤ Lx * dist x₁ x₂) ∧
      (∀ x γ₁ γ₂,
        |conditionalLoss μ₀.condKernel ℓ x γ₁ - conditionalLoss μ₀.condKernel ℓ x γ₂| ≤
          Lγ * dist γ₁ γ₂) ∧
      xStar ∈ 𝒳 ∧ (∀ x ∈ 𝒳, conditionalLoss μ₀.condKernel ℓ xStar γ ≤
        conditionalLoss μ₀.condKernel ℓ x γ) ∧
      (∀ ω, xHat ω ∈ 𝒳) ∧
      (∀ ω x, x ∈ 𝒳 →
        nwExpectedLoss (optimalBandwidth n 1 2 (Metric.diam 𝒳) τ δ Lγ fLower)
          (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) ℓ γ (xHat ω) ≤
        nwExpectedLoss (optimalBandwidth n 1 2 (Metric.diam 𝒳) τ δ Lγ fLower)
          (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) ℓ γ x) ∧
      (Measure.pi fun _ : Fin n ↦ μ₀).real
        {ω | conditionalLoss μ₀.condKernel ℓ (xHat ω) γ -
            conditionalLoss μ₀.condKernel ℓ xStar γ ≤
          optimalSuboptimalityError n 1 2 (Metric.diam 𝒳) τ δ Lx Lγ fLower} < 1 - δ := by
  let D : ℝ := Metric.diam unitIntervalSet
  have hD : D = 1 := unitIntervalSet_diam
  let h : ℝ := optimalBandwidth n 1 2 D (1 / 16) (1 / 8) 1 1
  have hh : 0 < h := optimalBandwidth_pos hn (by norm_num) (by norm_num)
    (by linarith [hD]) (by norm_num) (by norm_num) one_pos one_pos
  let w : ℝ := 1 / (8 * ((n : ℝ) + 1) * (h + 1))
  have hw : 0 < w := by positivity
  have : IsProbabilityMeasure (rectCovMeasure w) := isProbabilityMeasure_rectCovMeasure hw
  let μ₀ : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :=
    (rectCovMeasure w).prod (Measure.dirac 0)
  let γ := rectCenter w
  let xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let xHat : (Fin n → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) →
      EuclideanSpace ℝ (Fin 1) :=
    fun ω ↦ if (Finset.univ.filter fun i : Fin n ↦ dist γ (ω i).1 ≤ h) = ∅ then 0 else xStar
  refine ⟨μ₀, inferInstance, rectDensity w, 1, γ, unitIntervalSet, errLoss,
    1, 1, 1 / 16, 1 / 8, xStar, xHat, one_pos, zero_le_one, one_pos,
    by norm_num, by linarith [hD], by norm_num, by norm_num,
    ⟨0, le_rfl, zero_le_one⟩, unitIntervalSet_bdd, ?_, rectDensity_lower w, ?_,
    measurable_errLoss, errLoss_mem_Icc, errLoss_lip, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Measure.fst_prod]; rfl
  · have hsupp : {θ | rectDensity w θ ≠ 0} = rectSet w := by
      ext θ; by_cases hmem : θ ∈ rectSet w <;> simp [rectDensity, hmem]
    rw [hsupp]
    exact rectCenter_mem_interior hw
  · intro x γ₁ γ₂
    rw [conditionalLoss_errLoss, conditionalLoss_errLoss, sub_self, abs_zero]
    exact mul_nonneg zero_le_one dist_nonneg
  · exact ⟨zero_le_one, le_rfl⟩
  · intro x _
    rw [conditionalLoss_errLoss, conditionalLoss_errLoss]
    have hxStar : xStar 0 = 1 := rfl
    rw [hxStar, min_self, max_eq_right zero_le_one, sub_self]
    exact (errLoss_mem_Icc x 0).1
  · intro ω
    dsimp only [xHat]
    split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  · intro ω x _
    by_cases hempty : (Finset.univ.filter fun i : Fin n ↦ dist γ (ω i).1 ≤ h) = ∅
    · rw [nwExpectedLoss_of_count_eq_zero hh _ _ _ hempty,
        nwExpectedLoss_of_count_eq_zero hh _ _ _ hempty]
    · have hne : (Finset.univ.filter fun i : Fin n ↦ dist γ (ω i).1 ≤ h).Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr hempty
      have hx : xHat ω = xStar := by
        dsimp only [xHat]
        split_ifs
        rfl
      rw [hx, nwExpectedLoss_of_count_ne_zero hh _ _ _ hne,
        nwExpectedLoss_of_count_ne_zero hh _ _ _ hne]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg _)
      have h0 : errLoss xStar (ω i).2 = 0 := by
        dsimp only [errLoss]
        have hxStar : xStar 0 = 1 := rfl
        rw [hxStar, min_self, max_eq_right zero_le_one, sub_self]
      rw [h0]
      exact (errLoss_mem_Icc x (ω i).2).1
  · have hfail := emptyCell_prob_gt_three_quarters n hn hh
    let S : Set (Fin n → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :=
      {ω | (Finset.univ.filter fun i : Fin n ↦ dist γ (ω i).1 ≤ h) = ∅}
    have hS_meas : MeasurableSet S := by
      have heq : S = ⋂ i : Fin n, {ω | h < dist γ (ω i).1} := by
        ext ω
        simp only [S, Set.mem_ofPred_eq, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies,
          not_le, Set.mem_iInter]
      rw [heq]
      refine MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const ?_
      exact (continuous_const.dist (continuous_fst.comp (continuous_apply i))).measurable
    have hsub : {ω : Fin n → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) |
          conditionalLoss μ₀.condKernel errLoss (xHat ω) γ -
            conditionalLoss μ₀.condKernel errLoss xStar γ ≤
          optimalSuboptimalityError n 1 2 D (1 / 16) (1 / 8) 1 1 1} ⊆ Sᶜ := by
      intro ω hω hempty
      simp only [Set.mem_ofPred_eq] at hω
      have hx_eq : xHat ω = 0 := by
        dsimp only [xHat]
        split_ifs with h0
        · rfl
        · exact absurd hempty h0
      have hx0 : conditionalLoss μ₀.condKernel errLoss (xHat ω) γ = 1 := by
        rw [hx_eq, conditionalLoss_errLoss]; simp
      have hx1 : conditionalLoss μ₀.condKernel errLoss xStar γ = 0 := by
        rw [conditionalLoss_errLoss]
        have hxStar : xStar 0 = 1 := rfl
        rw [hxStar, min_self, max_eq_right zero_le_one, sub_self]
      have hsub_lt : optimalSuboptimalityError n 1 2 D (1 / 16) (1 / 8) 1 1 1 < 1 := by
        rw [hD]; exact hopt
      linarith
    have hgood_le := measureReal_mono hsub (measure_ne_top (Measure.pi fun _ : Fin n ↦ μ₀) _)
    rw [measureReal_compl hS_meas, probReal_univ] at hgood_le
    change (3 / 4 : ℝ) < (Measure.pi fun _ : Fin n ↦ μ₀).real S at hfail
    linarith

/-- Boundary-support counterexample for the optimal-bandwidth suboptimality bound: for $n = 10^6$,
$p = 2$, $d = q = 1$, $\mathcal{X} = [0, 1]$, $\tau = 1/16$, $\delta = 1/8$, $L_x = L_\gamma = 1$,
$\underline{f} = 1$, and uniform density $f = \mathbf{1}_{[0, w] \times [0, 1/w]}$ with
$w = (8(n+1)(h(n)+1))^{-1}$, the boundedness, density, Lipschitz, and $0 < \tau \le D$ assumptions
hold at the interior point $\bm\gamma = (w/2, 1/(2w))$, yet an empirical minimizer $\hat{\bm x}$
exceeds `optimalSuboptimalityError` with probability $> 3/4 > \delta$. -/
theorem erratum_thm1_boundary_support :
    ∃ (n : ℕ) (μ₀ : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)))
      (_ : IsProbabilityMeasure μ₀)
      (f : EuclideanSpace ℝ (Fin 2) → ℝ) (fLower : ℝ)
      (γ : EuclideanSpace ℝ (Fin 2))
      (𝒳 : Set (EuclideanSpace ℝ (Fin 1)))
      (ℓ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (Lx Lγ τ δ : ℝ) (xStar : EuclideanSpace ℝ (Fin 1))
      (xHat : (Fin n → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) →
        EuclideanSpace ℝ (Fin 1)),
      0 < n ∧ 0 < fLower ∧ 0 ≤ Lx ∧ 0 < Lγ ∧ 0 < τ ∧ τ ≤ Metric.diam 𝒳 ∧
      0 < δ ∧ δ < 1 ∧ 𝒳.Nonempty ∧ Bornology.IsBounded 𝒳 ∧
      μ₀.fst = volume.withDensity (fun θ ↦ ENNReal.ofReal (f θ)) ∧
      (∀ θ, f θ ≠ 0 → fLower ≤ f θ) ∧
      γ ∈ interior {θ | f θ ≠ 0} ∧
      (∀ x, Measurable (ℓ x)) ∧ (∀ x ξ, ℓ x ξ ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x₁ x₂ ξ, |ℓ x₁ ξ - ℓ x₂ ξ| ≤ Lx * dist x₁ x₂) ∧
      (∀ x γ₁ γ₂,
        |conditionalLoss μ₀.condKernel ℓ x γ₁ - conditionalLoss μ₀.condKernel ℓ x γ₂| ≤
          Lγ * dist γ₁ γ₂) ∧
      xStar ∈ 𝒳 ∧ (∀ x ∈ 𝒳, conditionalLoss μ₀.condKernel ℓ xStar γ ≤
        conditionalLoss μ₀.condKernel ℓ x γ) ∧
      (∀ ω, xHat ω ∈ 𝒳) ∧
      (∀ ω x, x ∈ 𝒳 →
        nwExpectedLoss (optimalBandwidth n 1 2 (Metric.diam 𝒳) τ δ Lγ fLower)
          (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) ℓ γ (xHat ω) ≤
        nwExpectedLoss (optimalBandwidth n 1 2 (Metric.diam 𝒳) τ δ Lγ fLower)
          (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) ℓ γ x) ∧
      (Measure.pi fun _ : Fin n ↦ μ₀).real
        {ω | conditionalLoss μ₀.condKernel ℓ (xHat ω) γ -
            conditionalLoss μ₀.condKernel ℓ xStar γ ≤
          optimalSuboptimalityError n 1 2 (Metric.diam 𝒳) τ δ Lx Lγ fLower} < 1 - δ := by
  obtain ⟨μ₀, hP, f, fLower, γ, 𝒳, ℓ, Lx, Lγ, τ, δ, xStar, xHat, rest⟩ :=
    erratum_thm1_of_lt 1000000 (by norm_num) opt_subopt_err_1M_lt_one
  exact ⟨1000000, μ₀, hP, f, fLower, γ, 𝒳, ℓ, Lx, Lγ, τ, δ, xStar, xHat, by norm_num, rest⟩

private lemma erratum_cor1_of_le (n : ℕ) (hn : 0 < n)
    (hsc : sampleComplexityThreshold 1 2 1 (1 / 8) 1 1 1 (1 / 2) ≤ (n : ℝ)) :
    ∃ (μ₀ : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)))
      (_ : IsProbabilityMeasure μ₀)
      (f : EuclideanSpace ℝ (Fin 2) → ℝ) (fLower : ℝ)
      (γ : EuclideanSpace ℝ (Fin 2))
      (𝒳 : Set (EuclideanSpace ℝ (Fin 1)))
      (ℓ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (Lx Lγ ε δ : ℝ) (xStar : EuclideanSpace ℝ (Fin 1))
      (xHat : (Fin n → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) →
        EuclideanSpace ℝ (Fin 1)),
      0 < fLower ∧ 0 < Lx ∧ 0 < Lγ ∧ 0 < ε ∧ ε ≤ 8 * Metric.diam 𝒳 * Lx ∧
      0 < δ ∧ δ < 1 ∧ 𝒳.Nonempty ∧ Bornology.IsBounded 𝒳 ∧
      sampleComplexityThreshold 1 2 (Metric.diam 𝒳) δ Lx Lγ fLower ε ≤ (n : ℝ) ∧
      μ₀.fst = volume.withDensity (fun θ ↦ ENNReal.ofReal (f θ)) ∧
      (∀ θ, f θ ≠ 0 → fLower ≤ f θ) ∧
      γ ∈ interior {θ | f θ ≠ 0} ∧
      (∀ x, Measurable (ℓ x)) ∧ (∀ x ξ, ℓ x ξ ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x₁ x₂ ξ, |ℓ x₁ ξ - ℓ x₂ ξ| ≤ Lx * dist x₁ x₂) ∧
      (∀ x γ₁ γ₂,
        |conditionalLoss μ₀.condKernel ℓ x γ₁ - conditionalLoss μ₀.condKernel ℓ x γ₂| ≤
          Lγ * dist γ₁ γ₂) ∧
      xStar ∈ 𝒳 ∧ (∀ x ∈ 𝒳, conditionalLoss μ₀.condKernel ℓ xStar γ ≤
        conditionalLoss μ₀.condKernel ℓ x γ) ∧
      (∀ ω, xHat ω ∈ 𝒳) ∧
      (∀ ω x, x ∈ 𝒳 →
        nwExpectedLoss (optimalBandwidth n 1 2 (Metric.diam 𝒳) (ε / (8 * Lx)) δ Lγ fLower)
          (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) ℓ γ (xHat ω) ≤
        nwExpectedLoss (optimalBandwidth n 1 2 (Metric.diam 𝒳) (ε / (8 * Lx)) δ Lγ fLower)
          (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) ℓ γ x) ∧
      (Measure.pi fun _ : Fin n ↦ μ₀).real
        {ω | conditionalLoss μ₀.condKernel ℓ (xHat ω) γ -
          conditionalLoss μ₀.condKernel ℓ xStar γ ≤ ε} < 1 - δ := by
  let D : ℝ := Metric.diam unitIntervalSet
  have hD : D = 1 := unitIntervalSet_diam
  let h : ℝ := optimalBandwidth n 1 2 D ((1 / 2) / (8 * 1)) (1 / 8) 1 1
  have hh : 0 < h := optimalBandwidth_pos hn (by norm_num) (by norm_num)
    (by linarith [hD]) (by norm_num) (by norm_num) one_pos one_pos
  let w : ℝ := 1 / (8 * ((n : ℝ) + 1) * (h + 1))
  have hw : 0 < w := by positivity
  have : IsProbabilityMeasure (rectCovMeasure w) := isProbabilityMeasure_rectCovMeasure hw
  let μ₀ : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :=
    (rectCovMeasure w).prod (Measure.dirac 0)
  let γ := rectCenter w
  let xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let xHat : (Fin n → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) →
      EuclideanSpace ℝ (Fin 1) :=
    fun ω ↦ if (Finset.univ.filter fun i : Fin n ↦ dist γ (ω i).1 ≤ h) = ∅ then 0 else xStar
  refine ⟨μ₀, inferInstance, rectDensity w, 1, γ, unitIntervalSet, errLoss,
    1, 1, 1 / 2, 1 / 8, xStar, xHat, one_pos, one_pos, one_pos,
    by norm_num, by linarith [hD], by norm_num, by norm_num,
    ⟨0, le_rfl, zero_le_one⟩, unitIntervalSet_bdd, ?_, ?_, rectDensity_lower w, ?_,
    measurable_errLoss, errLoss_mem_Icc, errLoss_lip, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [unitIntervalSet_diam]; exact hsc
  · rw [Measure.fst_prod]; rfl
  · have hsupp : {θ | rectDensity w θ ≠ 0} = rectSet w := by
      ext θ; by_cases hmem : θ ∈ rectSet w <;> simp [rectDensity, hmem]
    rw [hsupp]
    exact rectCenter_mem_interior hw
  · intro x γ₁ γ₂
    rw [conditionalLoss_errLoss, conditionalLoss_errLoss, sub_self, abs_zero]
    exact mul_nonneg zero_le_one dist_nonneg
  · exact ⟨zero_le_one, le_rfl⟩
  · intro x _
    rw [conditionalLoss_errLoss, conditionalLoss_errLoss]
    have hxStar : xStar 0 = 1 := rfl
    rw [hxStar, min_self, max_eq_right zero_le_one, sub_self]
    exact (errLoss_mem_Icc x 0).1
  · intro ω
    dsimp only [xHat]
    split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  · intro ω x _
    by_cases hempty : (Finset.univ.filter fun i : Fin n ↦ dist γ (ω i).1 ≤ h) = ∅
    · rw [nwExpectedLoss_of_count_eq_zero hh _ _ _ hempty,
        nwExpectedLoss_of_count_eq_zero hh _ _ _ hempty]
    · have hne : (Finset.univ.filter fun i : Fin n ↦ dist γ (ω i).1 ≤ h).Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr hempty
      have hx : xHat ω = xStar := by
        dsimp only [xHat]
        split_ifs
        rfl
      rw [hx, nwExpectedLoss_of_count_ne_zero hh _ _ _ hne,
        nwExpectedLoss_of_count_ne_zero hh _ _ _ hne]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg _)
      have h0 : errLoss xStar (ω i).2 = 0 := by
        dsimp only [errLoss]
        have hxStar : xStar 0 = 1 := rfl
        rw [hxStar, min_self, max_eq_right zero_le_one, sub_self]
      rw [h0]
      exact (errLoss_mem_Icc x (ω i).2).1
  · have hfail := emptyCell_prob_gt_three_quarters n hn hh
    let S : Set (Fin n → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :=
      {ω | (Finset.univ.filter fun i : Fin n ↦ dist γ (ω i).1 ≤ h) = ∅}
    have hS_meas : MeasurableSet S := by
      have heq : S = ⋂ i : Fin n, {ω | h < dist γ (ω i).1} := by
        ext ω
        simp only [S, Set.mem_ofPred_eq, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies,
          not_le, Set.mem_iInter]
      rw [heq]
      refine MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const ?_
      exact (continuous_const.dist (continuous_fst.comp (continuous_apply i))).measurable
    have hsub : {ω : Fin n → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) |
          conditionalLoss μ₀.condKernel errLoss (xHat ω) γ -
            conditionalLoss μ₀.condKernel errLoss xStar γ ≤ 1 / 2} ⊆ Sᶜ := by
      intro ω hω hempty
      simp only [Set.mem_ofPred_eq] at hω
      have hx_eq : xHat ω = 0 := by
        dsimp only [xHat]
        split_ifs with h0
        · rfl
        · exact absurd hempty h0
      have hx0 : conditionalLoss μ₀.condKernel errLoss (xHat ω) γ = 1 := by
        rw [hx_eq, conditionalLoss_errLoss]; simp
      have hx1 : conditionalLoss μ₀.condKernel errLoss xStar γ = 0 := by
        rw [conditionalLoss_errLoss]
        have hxStar : xStar 0 = 1 := rfl
        rw [hxStar, min_self, max_eq_right zero_le_one, sub_self]
      linarith
    have hgood_le := measureReal_mono hsub (measure_ne_top (Measure.pi fun _ : Fin n ↦ μ₀) _)
    rw [measureReal_compl hS_meas, probReal_univ] at hgood_le
    change (3 / 4 : ℝ) < (Measure.pi fun _ : Fin n ↦ μ₀).real S at hfail
    linarith

/-- Boundary-support counterexample for the sample complexity suboptimality guarantee: under the
same thin-rectangle model with $n = 10^6 \ge N_{\mathrm{sample}}$,
$\epsilon = 1/2 \le 8 D L_x$, and $\delta = 1/8$, the suboptimality gap fails to be at most
$\epsilon$ with probability $> 3/4 > \delta$ when $\overline{B}(\bm\gamma, h(n))$ extends outside
the support of $f$. -/
theorem erratum_cor1_boundary_support :
    ∃ (n : ℕ) (μ₀ : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)))
      (_ : IsProbabilityMeasure μ₀)
      (f : EuclideanSpace ℝ (Fin 2) → ℝ) (fLower : ℝ)
      (γ : EuclideanSpace ℝ (Fin 2))
      (𝒳 : Set (EuclideanSpace ℝ (Fin 1)))
      (ℓ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (Lx Lγ ε δ : ℝ) (xStar : EuclideanSpace ℝ (Fin 1))
      (xHat : (Fin n → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) →
        EuclideanSpace ℝ (Fin 1)),
      0 < n ∧ 0 < fLower ∧ 0 < Lx ∧ 0 < Lγ ∧ 0 < ε ∧ ε ≤ 8 * Metric.diam 𝒳 * Lx ∧
      0 < δ ∧ δ < 1 ∧ 𝒳.Nonempty ∧ Bornology.IsBounded 𝒳 ∧
      sampleComplexityThreshold 1 2 (Metric.diam 𝒳) δ Lx Lγ fLower ε ≤ (n : ℝ) ∧
      μ₀.fst = volume.withDensity (fun θ ↦ ENNReal.ofReal (f θ)) ∧
      (∀ θ, f θ ≠ 0 → fLower ≤ f θ) ∧
      γ ∈ interior {θ | f θ ≠ 0} ∧
      (∀ x, Measurable (ℓ x)) ∧ (∀ x ξ, ℓ x ξ ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x₁ x₂ ξ, |ℓ x₁ ξ - ℓ x₂ ξ| ≤ Lx * dist x₁ x₂) ∧
      (∀ x γ₁ γ₂,
        |conditionalLoss μ₀.condKernel ℓ x γ₁ - conditionalLoss μ₀.condKernel ℓ x γ₂| ≤
          Lγ * dist γ₁ γ₂) ∧
      xStar ∈ 𝒳 ∧ (∀ x ∈ 𝒳, conditionalLoss μ₀.condKernel ℓ xStar γ ≤
        conditionalLoss μ₀.condKernel ℓ x γ) ∧
      (∀ ω, xHat ω ∈ 𝒳) ∧
      (∀ ω x, x ∈ 𝒳 →
        nwExpectedLoss (optimalBandwidth n 1 2 (Metric.diam 𝒳) (ε / (8 * Lx)) δ Lγ fLower)
          (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) ℓ γ (xHat ω) ≤
        nwExpectedLoss (optimalBandwidth n 1 2 (Metric.diam 𝒳) (ε / (8 * Lx)) δ Lγ fLower)
          (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) ℓ γ x) ∧
      (Measure.pi fun _ : Fin n ↦ μ₀).real
        {ω | conditionalLoss μ₀.condKernel ℓ (xHat ω) γ -
          conditionalLoss μ₀.condKernel ℓ xStar γ ≤ ε} < 1 - δ := by
  obtain ⟨μ₀, hP, f, fLower, γ, 𝒳, ℓ, Lx, Lγ, ε, δ, xStar, xHat, rest⟩ :=
    erratum_cor1_of_le 1000000 (by norm_num) sampleComplexity_1M_le
  exact ⟨1000000, μ₀, hP, f, fLower, γ, 𝒳, ℓ, Lx, Lγ, ε, δ, xStar, xHat, by norm_num, rest⟩

end ErrataTheorems

end Papers.arxiv_2407_10764
