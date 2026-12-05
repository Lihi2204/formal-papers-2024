module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ionut-Vlad Modoranu, Mher Safaryan, Grigory
   Malinovsky, Eldar Kurtic, Thomas Robert, Peter Richtarik, Dan Alistarh, "MicroAdam: Accurate
   Adaptive Optimization with Low Space Overhead and Provable Convergence", arXiv:2405.15593
   (v1), https://arxiv.org/abs/2405.15593v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15593.WeightDecayConvergence

import PaperLib.Optimization.Compression.TopK
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Genuine-Carrier Counterexamples to Printed Statements in Appendix E.4

Explicit counterexamples on `EuclideanSpace ℝ (Fin 2)` with smooth non-convex trigonometric
objectives, exact unbiased gradient oracles, deterministic Top-1 gradient compression, and strictly
positive decoupled weight decay ($0 < \lambda$ and $\eta \lambda < 1$) witnessing four statement
discrepancies in Appendix E.4 of `arXiv:2405.15593v1`, paired with the repaired statements in
`Papers.arxiv_2405_15593.WeightDecayConvergence`, formalized under standard Lean axioms.

## Main declarations

- `not_microAdamW_momentum_lemma_as_printed`
- `not_microAdamW_lyapunov_lemma_as_printed`
- `not_microAdamW_ratio_lemma_as_printed`
- `not_microAdamW_theorem_as_printed`

## Source correspondence

- `MicroAdam_CameraReady.tex` (`arXiv:2405.15593v1`, Appendix E.4,
  lines 1432–1470 and 1557–1638):
  - Momentum-tracking lemma (lines 1432–1470): `not_microAdamW_momentum_lemma_as_printed`.
  - Regularized-objective descent lemma (lines 1557–1577):
    `not_microAdamW_lyapunov_lemma_as_printed`.
  - $\ell^\infty$ moment and preconditioner ratio lemma (lines 1579–1585):
    `not_microAdamW_ratio_lemma_as_printed`.
  - MicroAdamW convergence theorem (lines 1591–1638): `not_microAdamW_theorem_as_printed`.

## Formalization Notes

Documents and witnesses four statement discrepancies in Appendix E.4 (`MicroAdam_CameraReady.tex`,
`arXiv:2405.15593v1`) on smooth non-convex objectives in the strictly positive decoupled
weight-decay regime ($0 < \lambda$ and $\eta \lambda < 1$):
1. Lines 1432–1470: the momentum-tracking proof expands $m_t$ as
   $(1 - \beta_1) m_{t-1} + \beta_1 \tilde{g}_t$, whereas Algorithm 4 (`\label{alg:microAdamW}`,
   line 1422) updates $m_t = \beta_1 m_{t-1} + (1 - \beta_1) \tilde{g}_t$, interchanging $\beta_1$
   and $1 - \beta_1$.
2. Lines 1557–1577: defining $\widetilde{f}_t(\theta) = f(\theta) +
   \lambda_t \|\theta\|_{\widehat{v}_t}^2$ with the strictly increasing schedule
   $\lambda_t = \frac{\lambda}{2} \sum_{i=1}^t ((1 - q) / 2)^i$ allows $\widetilde{f}_2(\theta_2)$
   along an actual step-$1$-to-$2$ trajectory of Algorithm 4 to strictly exceed the printed
   single-step descent upper bound.
3. Lines 1579–1585: the vector bound $c_{s,\infty} \le \|\tilde{g}_t\|_\infty \le c_\infty$ with
   $\mu = \beta_2 c_\infty^2 / (c_{s,\infty}^2 + \epsilon)$ does not control the entrywise ratio
   $(v_{t,i} + \epsilon)^p / (v_{t+1,i} + \epsilon)^p$ by $1 + \mu$ when error-corrected Top-1
   gradients switch active coordinates across consecutive steps.
4. Lines 1591–1638: combining $\Psi^0$ evaluated at $\lambda_0 = 0$ with the step-increasing
   $\lambda_t$ schedule along stepped iterates $(\theta_1, \theta_2)$ of Algorithm 4 allows
   $\frac{1}{T} \sum_{t=1}^T \mathbb{E}[\|\nabla \widetilde{f}_{t-1}(\theta_t)\|^2]$ to strictly
   exceed the printed convergence upper bound.
-/

@[expose] public section

namespace Papers.arxiv_2405_15593

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Gradient

/-! ### Smooth non-convex trigonometric test family and Top-1 compression on `ℝ²` -/

section AppendixE4Counterexamples

private noncomputable def cexTrigObj (s₀ s₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  s₀ * (1 - Real.cos (x 0)) + s₁ * (1 - Real.cos (x 1))

private noncomputable def cexTrigGrad (s₀ s₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![s₀ * Real.sin (x 0), s₁ * Real.sin (x 1)]

private lemma hasGradientAt_cexTrigObj (s₀ s₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (cexTrigObj s₀ s₁) (cexTrigGrad s₀ s₁ x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcomp : ∀ i : Fin 2, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - Real.cos (y i))
      (Real.sin (x i) • EuclideanSpace.proj (𝕜 := ℝ) i) x := fun i ↦ by
    refine ((hasFDerivAt_const (1 : ℝ) x).sub ((Real.hasDerivAt_cos (x i)).comp_hasFDerivAt x
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt)).congr_fderiv ?_
    ext u
    simp only [sub_apply, zero_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]; ring
  refine (((hcomp 0).const_mul s₀).add ((hcomp 1).const_mul s₁)).congr_fderiv ?_
  ext u
  rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul, cexTrigGrad,
    Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]; ring

private lemma gradient_cexTrigObj (s₀ s₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (cexTrigObj s₀ s₁) x = cexTrigGrad s₀ s₁ x :=
  (hasGradientAt_cexTrigObj s₀ s₁ x).gradient

private lemma not_convexOn_cexTrigObj {s₀ s₁ : ℝ} (hs₀ : 0 < s₀) :
    ¬ ConvexOn ℝ Set.univ (cexTrigObj s₀ s₁) := by
  intro hconv
  let x : EuclideanSpace ℝ (Fin 2) := 0
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 * Real.pi, 0]
  have hle := hconv.2 (Set.mem_univ x) (Set.mem_univ y)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = WithLp.toLp 2 ![Real.pi, 0] := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, x, y,
        Matrix.cons_val_zero]; ring
    · simp [x, y]
  have hx : cexTrigObj s₀ s₁ x = 0 := by simp [cexTrigObj, x]
  have hy : cexTrigObj s₀ s₁ y = 0 := by simp [cexTrigObj, y]
  have hm : cexTrigObj s₀ s₁ (WithLp.toLp 2 ![Real.pi, 0]) = 2 * s₀ := by
    simp only [cexTrigObj, Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_pi, Real.cos_zero]
    ring
  rw [hmid, hx, hy, hm, smul_eq_mul] at hle
  linarith

private lemma isSmoothLowerBounded_cexTrigObj {s₀ s₁ L : ℝ}
    (hs₀ : 0 ≤ s₀) (hs₁ : 0 ≤ s₁) (hs₀L : s₀ ≤ L) (hs₁L : s₁ ≤ L) (hL : 0 < L) :
    IsSmoothLowerBounded (cexTrigObj s₀ s₁) 0 L := by
  refine ⟨hL, fun x ↦ (hasGradientAt_cexTrigObj s₀ s₁ x).differentiableAt, fun x ↦ ?_,
    fun x y ↦ ?_⟩
  · dsimp only [cexTrigObj]; nlinarith [Real.cos_le_one (x 0), Real.cos_le_one (x 1)]
  · rw [gradient_cexTrigObj, gradient_cexTrigObj,
      ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL.le (norm_nonneg _)), mul_pow,
      PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    have hsq0 : (Real.sin (x 0) - Real.sin (y 0)) ^ 2 ≤ (x 0 - y 0) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_sub_sin_le (x 0) (y 0)) 2
    have hsq1 : (Real.sin (x 1) - Real.sin (y 1)) ^ 2 ≤ (x 1 - y 1) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_sub_sin_le (x 1) (y 1)) 2
    have hs0_sq : s₀ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hs₀ hs₀L 2
    have hs1_sq : s₁ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hs₁ hs₁L 2
    simp only [cexTrigGrad, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    have h0 : (s₀ * Real.sin (x 0) - s₀ * Real.sin (y 0)) ^ 2 ≤ L ^ 2 * (x 0 - y 0) ^ 2 := by
      rw [show (s₀ * Real.sin (x 0) - s₀ * Real.sin (y 0)) ^ 2 =
        s₀ ^ 2 * (Real.sin (x 0) - Real.sin (y 0)) ^ 2 by ring]
      exact (mul_le_mul_of_nonneg_left hsq0 (sq_nonneg s₀)).trans
        (mul_le_mul_of_nonneg_right hs0_sq (sq_nonneg _))
    have h1 : (s₁ * Real.sin (x 1) - s₁ * Real.sin (y 1)) ^ 2 ≤ L ^ 2 * (x 1 - y 1) ^ 2 := by
      rw [show (s₁ * Real.sin (x 1) - s₁ * Real.sin (y 1)) ^ 2 =
        s₁ ^ 2 * (Real.sin (x 1) - Real.sin (y 1)) ^ 2 by ring]
      exact (mul_le_mul_of_nonneg_left hsq1 (sq_nonneg s₁)).trans
        (mul_le_mul_of_nonneg_right hs1_sq (sq_nonneg _))
    linarith

private lemma cexTrig_grad_oracle_assumptions {s₀ s₁ L G : ℝ}
    (hs₀ : 0 < s₀) (hs₁ : 0 ≤ s₁) (hs₀L : s₀ ≤ L) (hs₁L : s₁ ≤ L) (hL : 0 < L)
    (hG : 0 ≤ G) (hGsq : s₀ ^ 2 + s₁ ^ 2 ≤ G ^ 2)
    (C : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (Q : Unit → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (β₁ β₂ ε η lam : ℝ) (η_seq : ℕ → ℝ) (θ₁ : EuclideanSpace ℝ (Fin 2)) (N : ℕ) :
    let f := cexTrigObj s₀ s₁
    let gradOracle : ℕ → Unit → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ _ x ↦ gradient f x
    ¬ ConvexOn ℝ Set.univ f ∧
    IsSmoothLowerBounded f 0 L ∧
    IsUnbiasedBoundedGradWOn C Q gradOracle (Measure.dirac ()) f
      β₁ β₂ ε η lam η_seq θ₁ N G ∧
    HasBoundedGradVarianceWOn C Q gradOracle (Measure.dirac ()) (Measure.dirac ()) f
      β₁ β₂ ε η lam η_seq θ₁ N 0 := by
  intro f gradOracle
  have hf := isSmoothLowerBounded_cexTrigObj hs₀.le hs₁ hs₀L hs₁L hL
  refine ⟨not_convexOn_cexTrigObj hs₀, hf, ⟨hG,
    fun _ ↦ hf.hasLipschitzGrad.continuous_grad.measurable.comp measurable_snd,
    fun _ _ _ _ ↦ ⟨integrable_const _, by simp [gradOracle]⟩, fun t ht ω ↦ ?_⟩,
    ⟨le_rfl, fun t ht ↦ ?_⟩⟩
  · rw [microAdamWGrad_of_pos (Finset.mem_Icc.mp ht).1]
    set θt := microAdamWTheta C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω
    change ‖gradient (cexTrigObj s₀ s₁) θt‖ ≤ G; rw [gradient_cexTrigObj]
    have hsq : ‖cexTrigGrad s₀ s₁ θt‖ ^ 2 ≤ G ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [cexTrigGrad, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      have h0 : (s₀ * Real.sin (θt 0)) ^ 2 ≤ s₀ ^ 2 := by
        rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg s₀) (Real.sin_sq_le_one (θt 0))
      have h1 : (s₁ * Real.sin (θt 1)) ^ 2 ≤ s₁ ^ 2 := by
        rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg s₁) (Real.sin_sq_le_one (θt 1))
      linarith
    nlinarith [norm_nonneg (cexTrigGrad s₀ s₁ θt)]
  · have h0 : ∀ ω, ‖microAdamWGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω -
        gradient f (microAdamWTheta C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ t ω)‖ ^ 2 = 0 :=
      fun ω ↦ by rw [microAdamWGrad_of_pos (Finset.mem_Icc.mp ht).1]; simp [gradOracle]
    simp [h0]

private lemma isContractiveGradCompressor_topK1_fin2 :
    IsContractiveGradCompressor (Optimization.topKApply (Fin 2) 1) (1 / Real.sqrt 2) := by
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hq_lt1 : 1 / Real.sqrt 2 < 1 := by
    rw [div_lt_one hsq2]
    simpa using Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (1 : ℝ) < 2)
  refine ⟨Optimization.measurable_topKApply (Fin 2) 1, by positivity, hq_lt1, fun u ↦ ?_⟩
  have h := Optimization.norm_topKApply_sub_sq_le_div
    (ι := Fin 2) (K := 1) (by decide) (by decide) u
  rw [show (1 : ℝ) - (1 : ℕ) / (Fintype.card (Fin 2) : ℝ) = (1 / Real.sqrt 2) ^ 2 by
    rw [Fintype.card_fin, div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num,
    ← mul_pow] at h
  have hnn : (0 : ℝ) ≤ 1 / Real.sqrt 2 * ‖u‖ := by positivity
  simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hnn] using Real.sqrt_le_sqrt h

private lemma isUnbiasedErrorCompressor_id_unit :
    IsUnbiasedErrorCompressor (fun (_ : Unit) (x : EuclideanSpace ℝ (Fin 2)) ↦ x)
      (Measure.dirac ()) 0 :=
  ⟨le_rfl, measurable_snd.stronglyMeasurable, fun _ ↦ by simp, fun _ _ ↦ by simp⟩

private lemma topK1_fin2_eq_of_gt {k : Fin 2} {u : EuclideanSpace ℝ (Fin 2)}
    (hgt : ∀ j : Fin 2, j ≠ k → |u j| < |u k|) :
    Optimization.topKApply (Fin 2) 1 u = WithLp.toLp 2 fun j ↦ if j = k then u k else 0 := by
  obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp (Optimization.card_topKSupport_of_le (by decide) u)
  have hjk : j₀ = k := by
    by_contra hne
    have hj₀_mem : j₀ ∈ Optimization.topKSupport (Fin 2) 1 u := by rw [hj₀]; simp
    have hk_not : k ∉ Optimization.topKSupport (Fin 2) 1 u := by rw [hj₀]; simp [Ne.symm hne]
    exact not_le_of_gt (hgt j₀ hne) (Optimization.abs_le_abs_of_mem_topKSupport hj₀_mem hk_not)
  subst hjk
  ext j; simp only [Optimization.topKApply_apply, hj₀, Finset.mem_singleton]
  by_cases h : j = j₀ <;> simp [h]

private lemma topK1_fin2_fst_of_gt {u : EuclideanSpace ℝ (Fin 2)} (h : |u 1| < |u 0|) :
    Optimization.topKApply (Fin 2) 1 u = WithLp.toLp 2 ![u 0, 0] := by
  rw [topK1_fin2_eq_of_gt (k := 0) fun j hj ↦ by
    fin_cases j
    · exact absurd rfl hj
    · exact h]
  ext j; fin_cases j <;> simp

private lemma topK1_fin2_snd_of_gt {u : EuclideanSpace ℝ (Fin 2)} (h : |u 0| < |u 1|) :
    Optimization.topKApply (Fin 2) 1 u = WithLp.toLp 2 ![0, u 1] := by
  rw [topK1_fin2_eq_of_gt (k := 1) fun j hj ↦ by
    fin_cases j
    · exact h
    · exact absurd rfl hj]
  ext j; fin_cases j <;> simp

/-! ### Four counterexamples to printed statements in Appendix E.4 -/

/-- Counterexample to the momentum-tracking recursion with swapped exponential-averaging weights:
on `EuclideanSpace ℝ (Fin 2)`, there exist a smooth lower-bounded non-convex objective $f$, a
contractive gradient compressor $C$, an unbiased error compressor $Q$, an unbiased bounded gradient
oracle with bounded variance, and strictly positive decoupled weight-decay parameters
($0 < \lambda$ and $\eta \lambda < 1$) for which the step-$2$ expected first-moment error strictly
exceeds the bound written with $(1 - \beta_1 / 2)$, $(2 / \beta_1) L^2$, and $\beta_1$. -/
theorem not_microAdamW_momentum_lemma_as_printed :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (C : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (Q : Unit → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (gradOracle : ℕ → Unit → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (q ω_q fStar L G σ β₁ β₂ ε η lam : ℝ) (θ₁ : EuclideanSpace ℝ (Fin 2)),
      ¬ ConvexOn ℝ Set.univ f ∧
      IsContractiveGradCompressor C q ∧ IsUnbiasedErrorCompressor Q (Measure.dirac ()) ω_q ∧
      (0 < q ∧ (1 + ω_q) * q < 1) ∧
      IsSmoothLowerBounded f fStar L ∧
      IsUnbiasedBoundedGradWOn C Q gradOracle (Measure.dirac ()) f
        β₁ β₂ ε η lam (fun _ ↦ η) θ₁ 2 G ∧
      HasBoundedGradVarianceWOn C Q gradOracle (Measure.dirac ()) (Measure.dirac ()) f
        β₁ β₂ ε η lam (fun _ ↦ η) θ₁ 2 σ ∧
      (0 < β₁ ∧ β₁ < 1 ∧ 0 < β₂ ∧ β₂ < 1 ∧ 0 < ε ∧ 0 < η ∧ 0 < lam ∧ η * lam < 1) ∧
      (1 - β₁ / 2) *
        ∫ ω, ‖microAdamWM C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁ 1 ω -
          gradient f (microAdamWTheta C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁ 1 ω)‖ ^ 2
          ∂(microAdamMeasure (Measure.dirac ()) (Measure.dirac ())) +
      (2 / β₁) * L ^ 2 *
        ∫ ω, ‖microAdamWTheta C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁ 2 ω -
          microAdamWTheta C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁ 1 ω‖ ^ 2
          ∂(microAdamMeasure (Measure.dirac ()) (Measure.dirac ())) +
      β₁ *
        ∫ ω, ‖gradient f (microAdamWTheta C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁ 2 ω) -
          microAdamWCompGrad C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁ 2 ω‖ ^ 2
          ∂(microAdamMeasure (Measure.dirac ()) (Measure.dirac ())) <
      ∫ ω, ‖microAdamWM C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁ 2 ω -
        gradient f (microAdamWTheta C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁ 2 ω)‖ ^ 2
        ∂(microAdamMeasure (Measure.dirac ()) (Measure.dirac ())) := by
  let f := cexTrigObj 1 1; let C := Optimization.topKApply (Fin 2) 1
  let Q : Unit → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ x ↦ x
  let gradOracle : ℕ → Unit → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ _ x ↦ gradient f x
  let β₁ : ℝ := 9 / 10; let β₂ : ℝ := 9 / 10; let ε : ℝ := 1; let η : ℝ := 1 / 1000
  let lam : ℝ := 1; let η_seq : ℕ → ℝ := fun _ ↦ η
  let θ₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi / 2, 0]
  obtain ⟨hncvx, hf, hGrad, hVar⟩ := cexTrig_grad_oracle_assumptions
    (s₀ := 1) (s₁ := 1) (L := 1) (G := 2)
    (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num)
    C Q β₁ β₂ ε η lam η_seq θ₁ 2
  let θ := microAdamWTheta C Q gradOracle β₁ β₂ ε η lam η_seq θ₁
  let m := microAdamWM C Q gradOracle β₁ β₂ ε η lam η_seq θ₁
  let gT := microAdamWCompGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁
  have hconst_le : ∀ ω : MicroAdamSample Unit Unit,
      (1 - β₁ / 2) * ‖m 1 ω - gradient f (θ 1 ω)‖ ^ 2 ≤ (11 / 20) * (81 / 100) ∧
      (2 / β₁) * (1 : ℝ) ^ 2 * ‖θ 2 ω - θ 1 ω‖ ^ 2 ≤ 1 / 1000 ∧
      β₁ * ‖gradient f (θ 2 ω) - gT 2 ω‖ ^ 2 = 0 ∧
      (6 / 10 : ℝ) ≤ ‖m 2 ω - gradient f (θ 2 ω)‖ ^ 2 ∧ ‖m 2 ω - gradient f (θ 2 ω)‖ ^ 2 ≤ 4 := by
    intro ω
    have hg1 : microAdamWGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ 1 ω =
        WithLp.toLp 2 ![1, 0] := by
      rw [microAdamWGrad_of_pos le_rfl, microAdamWTheta_one]; dsimp only [gradOracle, f]
      rw [gradient_cexTrigObj]; ext i; fin_cases i <;> simp [cexTrigGrad, θ₁]
    have hgt1 : gT 1 ω = WithLp.toLp 2 ![1, 0] := by
      dsimp only [gT]; rw [microAdamWCompGrad_of_pos le_rfl, hg1, microAdamWError_one, add_zero]
      exact topK1_fin2_fst_of_gt (by simp)
    have he2 : microAdamWError C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ 2 ω = 0 := by
      rw [microAdamWError_succ (t := 1) le_rfl, microAdamWError_one, hg1]; dsimp only [gT] at hgt1
      rw [hgt1]; simp [Q]
    have hm1 : m 1 ω = WithLp.toLp 2 ![1 / 10, 0] := by
      dsimp only [m]; rw [microAdamWM_of_pos le_rfl, Nat.sub_self, microAdamWM_zero]
      dsimp only [gT] at hgt1; rw [hgt1]; ext i; fin_cases i <;> simp [β₁]; norm_num
    have hv1 : microAdamWV C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ 1 ω =
        WithLp.toLp 2 ![1 / 10, 0] := by
      rw [microAdamWV_of_pos le_rfl, Nat.sub_self, microAdamWV_zero]
      dsimp only [gT] at hgt1; rw [hgt1]; ext i; fin_cases i <;> simp [β₂]; norm_num
    have hθ2_eq : θ 2 ω =
        WithLp.toLp 2 ![(999 / 1000) * (Real.pi / 2) - (1 / 10000) / Real.sqrt (11 / 10), 0] := by
      dsimp only [θ]; rw [microAdamWTheta_succ (t := 1) le_rfl, microAdamWTheta_one]
      dsimp only [m] at hm1; rw [hm1, hv1]; ext i; fin_cases i
      · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, adamPrecond_apply, θ₁, η_seq,
          η, lam, ε]; norm_num; ring
      · simp [θ₁, adamPrecond_apply]
    have hθ2_0_diff : |θ 2 ω 0 - Real.pi / 2| ≤ 3 / 1000 := by
      rw [hθ2_eq]; simp only [Matrix.cons_val_zero]
      rw [show (999 / 1000 : ℝ) * (Real.pi / 2) - (1 / 10000) / Real.sqrt (11 / 10) -
        Real.pi / 2 = -(Real.pi / 2000 + (1 / 10000) / Real.sqrt (11 / 10)) by ring, abs_neg]
      have hdiv : (1 / 10000 : ℝ) / Real.sqrt (11 / 10) ≤ 1 / 10000 :=
        div_le_self (by norm_num) (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))
      rw [abs_of_nonneg (by positivity)]; linarith [Real.pi_le_four]
    set s₂ := Real.sin (θ 2 ω 0)
    have hs2_lo : 99 / 100 ≤ s₂ := by
      have hlip := Real.abs_sin_sub_sin_le (θ 2 ω 0) (Real.pi / 2)
      rw [Real.sin_pi_div_two] at hlip; linarith [(abs_le.mp (hlip.trans hθ2_0_diff)).1]
    have hs2_hi : s₂ ≤ 1 := Real.sin_le_one _
    have hgf2 : gradient f (θ 2 ω) = WithLp.toLp 2 ![s₂, 0] := by
      dsimp only [f]; rw [gradient_cexTrigObj, hθ2_eq]; ext i; fin_cases i
      · simp [cexTrigGrad, s₂, hθ2_eq]
      · simp [cexTrigGrad]
    have hgt2 : gT 2 ω = WithLp.toLp 2 ![s₂, 0] := by
      dsimp only [gT]
      rw [microAdamWCompGrad_of_pos (by decide : 1 ≤ 2), microAdamWGrad_of_pos (by decide : 1 ≤ 2),
        show gradOracle 2 (ω 1).1 _ = gradient f (θ 2 ω) from rfl, hgf2, he2, add_zero]
      refine (topK1_fin2_fst_of_gt ?_).trans (by ext j; fin_cases j <;> simp)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, abs_zero]
      exact abs_pos.mpr (by linarith)
    have hm2 : m 2 ω = WithLp.toLp 2 ![9 / 100 + s₂ / 10, 0] := by
      dsimp only [m]; rw [microAdamWM_of_pos (by decide : 1 ≤ 2), show (2 : ℕ) - 1 = 1 by rfl]
      dsimp only [m, gT] at hm1 hgt2; rw [hm1, hgt2]; ext i; fin_cases i
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, β₁]
        change (9 / 10 : ℝ) * (1 / 10) + (1 - 9 / 10) * s₂ = 9 / 100 + s₂ / 10; ring
      · simp
    have hgf1 : gradient f (θ 1 ω) = WithLp.toLp 2 ![1, 0] := by
      dsimp only [θ]; rw [← hg1, microAdamWGrad_of_pos le_rfl]
    have hm2_sq : ‖m 2 ω - gradient f (θ 2 ω)‖ ^ 2 = (9 / 100 + s₂ / 10 - s₂) ^ 2 := by
      rw [hm2, hgf2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
        sq_abs, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    refine ⟨?_, ?_, ?_, by rw [hm2_sq]; nlinarith, by rw [hm2_sq]; nlinarith⟩
    · rw [hm1, hgf1, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
        sq_abs, β₁]; norm_num
    · have h2 : ‖θ 2 ω - θ 1 ω‖ ^ 2 ≤ (3 / 1000) ^ 2 := by
        have hθ1 : θ 1 ω = θ₁ := microAdamWTheta_one ω
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, hθ2_eq, hθ1]
        simp only [PiLp.sub_apply, θ₁, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero,
          Real.norm_eq_abs, sq_abs, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_zero]
        have h' := hθ2_0_diff; rw [hθ2_eq] at h'
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h' 2
      dsimp only [β₁]; nlinarith
    · rw [hgf2, hgt2, sub_self, norm_zero, zero_pow (by decide), mul_zero]
  refine ⟨f, C, Q, gradOracle, 1 / Real.sqrt 2, 0, 0, 1, 2, 0, β₁, β₂, ε, η, lam, θ₁,
    hncvx, isContractiveGradCompressor_topK1_fin2, isUnbiasedErrorCompressor_id_unit,
    ⟨div_pos one_pos (Real.sqrt_pos.mpr (by norm_num)),
      by simpa using isContractiveGradCompressor_topK1_fin2.2.2.1⟩, hf,
    hGrad, hVar, ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num⟩, ?_⟩
  let P := microAdamMeasure (Measure.dirac ()) (Measure.dirac ())
  have hint1 : (1 - β₁ / 2) * ∫ ω, ‖m 1 ω - gradient f (θ 1 ω)‖ ^ 2 ∂P ≤
      (11 / 20) * (81 / 100) := by
    rw [← integral_const_mul]
    exact (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ mul_nonneg (by dsimp only [β₁]; norm_num)
      (sq_nonneg _)) (integrable_const _) (ae_of_all _ fun ω ↦ (hconst_le ω).1)).trans_eq (by simp)
  have hint2 : (2 / β₁) * (1 : ℝ) ^ 2 * ∫ ω, ‖θ 2 ω - θ 1 ω‖ ^ 2 ∂P ≤ 1 / 1000 := by
    rw [← integral_const_mul]
    exact (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ mul_nonneg (by dsimp only [β₁]; norm_num)
      (sq_nonneg _)) (integrable_const _)
        (ae_of_all _ fun ω ↦ (hconst_le ω).2.1)).trans_eq (by simp)
  have hint3 : β₁ * ∫ ω, ‖gradient f (θ 2 ω) - gT 2 ω‖ ^ 2 ∂P = 0 := by
    rw [← integral_const_mul]; simp_rw [(hconst_le _).2.2.1]; simp
  have hm2_m := measurable_microAdamWM (C := C) (Q := Q) (gradOracle := gradOracle)
    (β₁ := β₁) (β₂ := β₂) (ε := ε) (η := η) (lam := lam) (η_seq := η_seq) (θ₁ := θ₁)
    isContractiveGradCompressor_topK1_fin2.1 isUnbiasedErrorCompressor_id_unit.2.1.measurable
    hGrad.2.1 2
  have hθ2_m := measurable_microAdamWTheta (C := C) (Q := Q) (gradOracle := gradOracle)
    (β₁ := β₁) (β₂ := β₂) (ε := ε) (η := η) (lam := lam) (η_seq := η_seq) (θ₁ := θ₁)
    isContractiveGradCompressor_topK1_fin2.1 isUnbiasedErrorCompressor_id_unit.2.1.measurable
    hGrad.2.1 2
  have h4_meas :=
    ((hm2_m.sub (hf.hasLipschitzGrad.continuous_grad.measurable.comp hθ2_m)).norm.pow_const 2)
  have h4_int : Integrable (fun ω ↦ ‖m 2 ω - gradient f (θ 2 ω)‖ ^ 2) P :=
    Integrable.of_bound h4_meas.aestronglyMeasurable 4 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact (hconst_le ω).2.2.2.2)
  have hint4 : (6 / 10 : ℝ) ≤ ∫ ω, ‖m 2 ω - gradient f (θ 2 ω)‖ ^ 2 ∂P :=
    (by simp : (6 / 10 : ℝ) = ∫ _ω, (6 / 10 : ℝ) ∂P).trans_le
      (integral_mono (integrable_const _) h4_int fun ω ↦ (hconst_le ω).2.2.2.1)
  have hlt_rhs : (1 - β₁ / 2) * ∫ ω, ‖m 1 ω - gradient f (θ 1 ω)‖ ^ 2 ∂P +
      (2 / β₁) * (1 : ℝ) ^ 2 * ∫ ω, ‖θ 2 ω - θ 1 ω‖ ^ 2 ∂P +
      β₁ * ∫ ω, ‖gradient f (θ 2 ω) - gT 2 ω‖ ^ 2 ∂P < 6 / 10 :=
    lt_of_le_of_lt (add_le_add (add_le_add hint1 hint2) hint3.le) (by norm_num)
  exact lt_of_lt_of_le hlt_rhs hint4

/-- Counterexample to single-step regularized descent under the time-varying schedule
$\lambda_t = \frac{\lambda}{2} \sum_{i=1}^t ((1 - q) / 2)^i$: on `EuclideanSpace ℝ (Fin 2)`,
there exist a smooth lower-bounded non-convex objective $f$, a contractive gradient compressor $C$
($0 < q < 1$), an unbiased error compressor $Q$ with $(1 + \omega_q) q < 1$, an unbiased bounded
gradient oracle with bounded variance, preconditioner bounds $0 < c_1 < c_2$, and strictly positive
decoupled weight-decay parameters ($0 < \lambda$, $\eta \lambda < 1$, and
$\eta \le c_1^2 / (2 (L + \lambda c_2) c_2)$) for which actual step-$1$-to-$2$ iterates of
Algorithm 4 strictly violate the printed single-step regularized descent inequality. -/
theorem not_microAdamW_lyapunov_lemma_as_printed :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (C : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (Q : Unit → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (gradOracle : ℕ → Unit → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (q ω_q fStar L G σ β₁ β₂ ε c₁ c₂ lam η : ℝ)
      (θ₁ : EuclideanSpace ℝ (Fin 2)) (ω : MicroAdamSample Unit Unit),
      ¬ ConvexOn ℝ Set.univ f ∧
      IsContractiveGradCompressor C q ∧ IsUnbiasedErrorCompressor Q (Measure.dirac ()) ω_q ∧
      (0 < q ∧ (1 + ω_q) * q < 1) ∧
      IsSmoothLowerBounded f fStar L ∧
      IsUnbiasedBoundedGradWOn C Q gradOracle (Measure.dirac ()) f
        β₁ β₂ ε η lam (fun _ ↦ η) θ₁ 2 G ∧
      HasBoundedGradVarianceWOn C Q gradOracle (Measure.dirac ()) (Measure.dirac ()) f
        β₁ β₂ ε η lam (fun _ ↦ η) θ₁ 2 σ ∧
      (0 < β₁ ∧ β₁ < 1 ∧ 0 < β₂ ∧ β₂ < 1 ∧ 0 < ε ∧ 0 < c₁ ∧ c₁ < c₂ ∧
        0 < lam ∧ 0 < η ∧ η * lam < 1 ∧ η ≤ c₁ ^ 2 / (2 * (L + lam * c₂) * c₂)) ∧
      (∀ τ ∈ Finset.Icc 1 2,
        c₁ ≤ ‖WithLp.ofLp
          (vSqrt (microAdamWV C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁ τ ω) ε)‖ ∧
        ‖WithLp.ofLp
          (vSqrt (microAdamWV C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁ τ ω) ε)‖ < c₂) ∧
      let θ := microAdamWTheta C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁
      let m := microAdamWM C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁
      let v := microAdamWV C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁
      let vHat (τ : ℕ) := vSqrt (v τ ω) ε
      let fTilde (τ : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
        f x + lambdaSeq lam q τ * weightedNormSq x (vHat τ)
      fTilde 1 (θ 1 ω) + (η / (2 * c₁)) * ‖gradient f (θ 1 ω) - m 1 ω‖ ^ 2 -
        (η / (2 * c₂)) * ‖gradient (fTilde 1) (θ 1 ω)‖ ^ 2 -
        (η / (4 * c₂)) * ‖uVec (m 1 ω) (θ 1 ω) (vHat 1) lam‖ ^ 2 <
      fTilde 2 (θ 2 ω) := by
  let f := cexTrigObj (1 / 1000) (1 / 1000); let C := Optimization.topKApply (Fin 2) 1
  let Q : Unit → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ x ↦ x
  let gradOracle : ℕ → Unit → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ _ x ↦ gradient f x
  let q : ℝ := 1 / Real.sqrt 2; let ω_q : ℝ := 0; let β₁ : ℝ := 9 / 10; let β₂ : ℝ := 9 / 10
  let ε : ℝ := 1; let c₁ : ℝ := 1; let c₂ : ℝ := 2; let lam : ℝ := 1; let η : ℝ := 1 / 100
  let η_seq : ℕ → ℝ := fun _ ↦ η
  let θ₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 * Real.pi, 0]
  let ω₀ : MicroAdamSample Unit Unit := fun _ ↦ ((), ())
  obtain ⟨hncvx, hf, hGrad, hVar⟩ := cexTrig_grad_oracle_assumptions
    (s₀ := 1 / 1000) (s₁ := 1 / 1000) (L := 1) (G := 1 / 500)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) C Q β₁ β₂ ε η lam η_seq θ₁ 2
  have hgf_θ1 : gradient f θ₁ = 0 := by
    dsimp only [f]; rw [gradient_cexTrigObj]; ext i; fin_cases i <;> simp [cexTrigGrad, θ₁]
  have hgt1 : microAdamWCompGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ 1 ω₀ = 0 := by
    rw [microAdamWCompGrad_of_pos le_rfl, microAdamWGrad_of_pos le_rfl, microAdamWTheta_one,
      show gradOracle 1 (ω₀ 0).1 θ₁ = gradient f θ₁ from rfl, hgf_θ1, microAdamWError_one, add_zero]
    exact Optimization.topKApply_zero_vec (Fin 2) 1
  have hm1 : microAdamWM C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ 1 ω₀ = 0 := by
    rw [microAdamWM_of_pos le_rfl, Nat.sub_self, microAdamWM_zero, hgt1]; simp
  have hv1 : microAdamWV C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ 1 ω₀ = 0 := by
    rw [microAdamWV_of_pos le_rfl, Nat.sub_self, microAdamWV_zero, hgt1]; simp
  have hv2_le : ∀ i : Fin 2,
      microAdamWV C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ 2 ω₀ i ≤ 1 / 10 := fun i ↦ by
    have he2 : microAdamWError C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ 2 ω₀ = 0 := by
      rw [microAdamWError_succ (t := 1) le_rfl, microAdamWError_one, microAdamWGrad_of_pos le_rfl,
        microAdamWTheta_one, show gradOracle 1 (ω₀ 0).1 θ₁ = gradient f θ₁ from rfl, hgf_θ1, hgt1]
      simp [Q]
    set gT₂ := microAdamWCompGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ 2 ω₀
    have hgT2_norm : ‖gT₂‖ ≤ 1 / 500 := by
      dsimp only [gT₂]; rw [microAdamWCompGrad_of_pos (by decide : 1 ≤ 2), he2, add_zero]
      exact (Optimization.norm_topKApply_le (Fin 2) 1 _).trans (hGrad.2.2.2 2 (by decide) ω₀)
    have hgT2_sq : (gT₂ i) ^ 2 ≤ 1 := by
      have hsq : (gT₂ i) ^ 2 ≤ ‖gT₂‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
        fin_cases i
        · dsimp only; simp only [Fin.zero_eta]; linarith [sq_nonneg (gT₂ 1)]
        · dsimp only; simp only [Fin.mk_one]; linarith [sq_nonneg (gT₂ 0)]
      nlinarith [norm_nonneg gT₂]
    rw [microAdamWV_of_pos (by decide : 1 ≤ 2), show (2 : ℕ) - 1 = 1 by rfl, hv1]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, mul_zero, zero_add, smul_eq_mul,
      vecSq_apply, β₂]; nlinarith
  refine ⟨f, C, Q, gradOracle, q, ω_q, 0, 1, 1 / 500, 0, β₁, β₂, ε, c₁, c₂, lam, η, θ₁, ω₀,
    hncvx, isContractiveGradCompressor_topK1_fin2, isUnbiasedErrorCompressor_id_unit,
    ⟨div_pos one_pos (Real.sqrt_pos.mpr (by norm_num)),
      by simpa [q, ω_q] using isContractiveGradCompressor_topK1_fin2.2.2.1⟩,
    hf, hGrad, hVar,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num⟩,
    fun τ hτ ↦ ?_, ?_⟩
  · set vτ := microAdamWV C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ τ ω₀
    have hvτ_nn : ∀ i : Fin 2, 0 ≤ vτ i := microAdamWV_nonneg (by norm_num) (by norm_num) τ ω₀
    have hvτ_hi : ∀ i : Fin 2, vτ i ≤ 1 / 10 := fun i ↦ by
      have hτ_cases : τ = 1 ∨ τ = 2 := by
        have h1 := (Finset.mem_Icc.mp hτ).1; have h2 := (Finset.mem_Icc.mp hτ).2; omega
      rcases hτ_cases with rfl | rfl
      · simp [vτ, hv1]
      · exact hv2_le i
    refine ⟨?_, ?_⟩
    · have h0 := norm_le_pi_norm (WithLp.ofLp (vSqrt vτ ε)) (0 : Fin 2)
      simp only [vSqrt_apply, Real.norm_eq_abs, ε] at h0
      exact (Real.le_sqrt_of_sq_le (by linarith [hvτ_nn 0]) : (1 : ℝ) ≤ _).trans
        ((le_abs_self _).trans h0)
    · refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)).mpr
        fun i ↦ ?_) (by dsimp only [c₂]; norm_num)
      simp only [vSqrt_apply, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), ε]
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Real.sqrt_le_sqrt (by linarith [hvτ_hi i])
  · dsimp only
    set θ₂ := microAdamWTheta C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ 2 ω₀
    set v₂ := microAdamWV C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ 2 ω₀
    have hfθ1 : f θ₁ = 0 := by simp [f, cexTrigObj, θ₁]
    have hθ2_eq : θ₂ = WithLp.toLp 2 ![(99 / 100) * (2 * Real.pi), 0] := by
      dsimp only [θ₂]; rw [microAdamWTheta_succ (t := 1) le_rfl, microAdamWTheta_one, hm1, hv1,
        adamPrecond_zero_left, smul_zero, sub_zero]
      ext i; fin_cases i
      · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, θ₁, η_seq, η, lam,
          Matrix.cons_val_zero]; ring
      · simp [θ₁]
    have hwn1 : weightedNormSq θ₁ (vSqrt 0 ε) = (2 * Real.pi) ^ 2 := by
      rw [weightedNormSq_eq_sum, Fin.sum_univ_two]
      simp [vSqrt_apply, θ₁, ε]
    have hlhs_le : f (microAdamWTheta C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ 1 ω₀) +
        lambdaSeq lam q 1 * weightedNormSq
          (microAdamWTheta C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ 1 ω₀)
          (vSqrt (microAdamWV C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ 1 ω₀) ε) +
        (η / (2 * c₁)) *
          ‖gradient f (microAdamWTheta C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ 1 ω₀) -
            microAdamWM C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ 1 ω₀‖ ^ 2 -
        (η / (2 * c₂)) * ‖gradient (fun x ↦ f x + lambdaSeq lam q 1 * weightedNormSq x
          (vSqrt (microAdamWV C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ 1 ω₀) ε))
          (microAdamWTheta C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ 1 ω₀)‖ ^ 2 -
        (η / (4 * c₂)) * ‖uVec (microAdamWM C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ 1 ω₀)
          (microAdamWTheta C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ 1 ω₀)
          (vSqrt (microAdamWV C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ 1 ω₀) ε) lam‖ ^ 2 ≤
        lambdaSeq lam q 1 * (2 * Real.pi) ^ 2 := by
      rw [microAdamWTheta_one, hm1, hv1, hfθ1, hgf_θ1, hwn1, sub_self, norm_zero,
        zero_pow two_ne_zero, mul_zero, zero_add, add_zero]
      have hsub1 : 0 ≤ (η / (2 * c₂)) *
          ‖gradient (fun x ↦ f x + lambdaSeq lam q 1 * weightedNormSq x (vSqrt 0 ε)) θ₁‖ ^ 2 := by
        dsimp only [η, c₂]; positivity
      have hsub2 : 0 ≤ (η / (4 * c₂)) * ‖uVec 0 θ₁ (vSqrt 0 ε) lam‖ ^ 2 := by
        dsimp only [η, c₂]; positivity
      linarith
    have hv2_0_ge : (1 : ℝ) ≤ vSqrt v₂ ε 0 := by
      have hv2_nn : 0 ≤ v₂ 0 := microAdamWV_nonneg (by norm_num) (by norm_num) 2 ω₀ 0
      simp only [vSqrt_apply, ε]; exact Real.le_sqrt_of_sq_le (by linarith)
    have hwn2_ge : (99 / 100) ^ 2 * (2 * Real.pi) ^ 2 ≤ weightedNormSq θ₂ (vSqrt v₂ ε) := by
      rw [hθ2_eq, weightedNormSq_eq_sum, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, add_zero]
      nlinarith
    have hsq2_gt : (14 / 10 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14 / 10)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hq_lt : q < 3 / 4 := by
      dsimp only [q]; rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith
    have hlam2_eq : lambdaSeq lam q 2 = lambdaSeq lam q 1 * (1 + (1 - q) / 2) := by
      rw [lambdaSeq_def, lambdaSeq_one, ite_eq_right_iff.mpr (by decide),
        Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
      ring
    have hlam1_pos : 0 < lambdaSeq lam q 1 := by
      rw [lambdaSeq_one]; dsimp only [lam]; linarith
    have hlam_jump : lambdaSeq lam q 1 * (2 * Real.pi) ^ 2 <
        lambdaSeq lam q 2 * ((99 / 100) ^ 2 * (2 * Real.pi) ^ 2) := by
      rw [hlam2_eq]
      have hfac : (1 : ℝ) < (1 + (1 - q) / 2) * (99 / 100) ^ 2 := by linarith
      have hpos : 0 < lambdaSeq lam q 1 * (2 * Real.pi) ^ 2 :=
        mul_pos hlam1_pos (sq_pos_of_pos (by linarith [Real.two_le_pi]))
      nlinarith
    have hrhs_ge : lambdaSeq lam q 2 * ((99 / 100) ^ 2 * (2 * Real.pi) ^ 2) ≤
        f θ₂ + lambdaSeq lam q 2 * weightedNormSq θ₂ (vSqrt v₂ ε) := by
      have hlam2_pos : 0 ≤ lambdaSeq lam q 2 := by
        rw [hlam2_eq]; exact mul_nonneg hlam1_pos.le (by linarith)
      linarith [hf.2.2.1 θ₂, mul_le_mul_of_nonneg_left hwn2_ge hlam2_pos]
    exact lt_of_le_of_lt hlhs_le (lt_of_lt_of_le hlam_jump hrhs_ge)

/-- Counterexample to the entrywise second-moment ratio bound under vector $\ell^\infty$ gradient
bounds: on `EuclideanSpace ℝ (Fin 2)`, there exist a smooth lower-bounded non-convex objective $f$,
a contractive gradient compressor $C$, an unbiased error compressor $Q$, an unbiased bounded
gradient oracle with bounded variance, and strictly positive decoupled weight-decay parameters
($0 < \lambda$ and $\eta \lambda < 1$) such that $c_s \le \|\tilde{g}_\tau\|_\infty \le c_\infty$
holds for $\tau \in \{1, 2\}$, while for $\mu = \beta_2 c_\infty^2 / (c_s^2 + \epsilon)$ the
coordinate-$0$ ratio $(v_{1,0} + \epsilon)^p / (v_{2,0} + \epsilon)^p$ strictly exceeds
$1 + \mu$. -/
theorem not_microAdamW_ratio_lemma_as_printed :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (C : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (Q : Unit → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (gradOracle : ℕ → Unit → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (q ω_q fStar L G σ c_s c_inf β₁ β₂ ε η lam p : ℝ)
      (θ₁ : EuclideanSpace ℝ (Fin 2)) (ω : MicroAdamSample Unit Unit),
      ¬ ConvexOn ℝ Set.univ f ∧
      IsContractiveGradCompressor C q ∧ IsUnbiasedErrorCompressor Q (Measure.dirac ()) ω_q ∧
      (0 < q ∧ (1 + ω_q) * q < 1) ∧
      IsSmoothLowerBounded f fStar L ∧
      IsUnbiasedBoundedGradWOn C Q gradOracle (Measure.dirac ()) f
        β₁ β₂ ε η lam (fun _ ↦ η) θ₁ 2 G ∧
      HasBoundedGradVarianceWOn C Q gradOracle (Measure.dirac ()) (Measure.dirac ()) f
        β₁ β₂ ε η lam (fun _ ↦ η) θ₁ 2 σ ∧
      (0 < c_s ∧ c_s ≤ c_inf ∧ 0 < β₁ ∧ β₁ < 1 ∧ 0 < β₂ ∧ β₂ < 1 ∧ 0 < ε ∧
        0 < η ∧ 0 < lam ∧ η * lam < 1 ∧ p ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ τ ∈ Finset.Icc 1 2,
        c_s ≤ ‖WithLp.ofLp
          (microAdamWCompGrad C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁ τ ω)‖ ∧
        ‖WithLp.ofLp
          (microAdamWCompGrad C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁ τ ω)‖ ≤ c_inf) ∧
      let μ := β₂ * c_inf ^ 2 / (c_s ^ 2 + ε)
      1 + μ <
        ((microAdamWV C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁ 1 ω 0 + ε) ^ p) /
          ((microAdamWV C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁ 2 ω 0 + ε) ^ p) := by
  let f := cexTrigObj 2 (3 / 2)
  let C := Optimization.topKApply (Fin 2) 1
  let Q : Unit → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ x ↦ x
  let gradOracle : ℕ → Unit → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ _ x ↦ gradient f x
  let β₁ : ℝ := 1 / 2; let β₂ : ℝ := 1 / 20; let ε : ℝ := 1; let η : ℝ := 1 / 10000
  let lam : ℝ := 1; let η_seq : ℕ → ℝ := fun _ ↦ η
  let θ₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi / 2, Real.pi / 2]
  let ω : MicroAdamSample Unit Unit := fun _ ↦ ((), ())
  obtain ⟨hncvx, hf, hGrad, hVar⟩ := cexTrig_grad_oracle_assumptions
    (s₀ := 2) (s₁ := 3 / 2) (L := 2) (G := 5 / 2)
    (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    C Q β₁ β₂ ε η lam η_seq θ₁ 2
  have hg1 : microAdamWGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ 1 ω =
      WithLp.toLp 2 ![2, 3 / 2] := by
    rw [microAdamWGrad_of_pos le_rfl, microAdamWTheta_one]; dsimp only [gradOracle, f]
    rw [gradient_cexTrigObj]; ext i; fin_cases i <;> simp [cexTrigGrad, θ₁]
  have hgt1 : microAdamWCompGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ 1 ω =
      WithLp.toLp 2 ![2, 0] := by
    rw [microAdamWCompGrad_of_pos le_rfl, hg1, microAdamWError_one, add_zero]
    exact (topK1_fin2_fst_of_gt (by simp; norm_num)).trans (by ext j; fin_cases j <;> simp)
  have he2 : microAdamWError C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ 2 ω =
      WithLp.toLp 2 ![0, 3 / 2] := by
    rw [microAdamWError_succ (t := 1) le_rfl, microAdamWError_one, hg1, hgt1]
    ext i; fin_cases i <;> simp [Q]
  have hm1 : microAdamWM C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ 1 ω = WithLp.toLp 2 ![1, 0] := by
    rw [microAdamWM_of_pos le_rfl, Nat.sub_self, microAdamWM_zero, hgt1]
    ext i; fin_cases i <;> simp [β₁]; norm_num
  have hv1 : microAdamWV C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ 1 ω =
      WithLp.toLp 2 ![19 / 5, 0] := by
    rw [microAdamWV_of_pos le_rfl, Nat.sub_self, microAdamWV_zero, hgt1]
    ext i; fin_cases i <;> simp [β₂]; norm_num
  have hv1_0 : microAdamWV C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ 1 ω 0 = 19 / 5 := by
    rw [hv1]; simp
  set θ₂ := microAdamWTheta C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ 2 ω
  have hθ2_eq : θ₂ = WithLp.toLp 2
      ![(9999 / 10000) * (Real.pi / 2) - (1 / 10000) / Real.sqrt (24 / 5),
        (9999 / 10000) * (Real.pi / 2)] := by
    dsimp only [θ₂]
    rw [microAdamWTheta_succ (t := 1) le_rfl, microAdamWTheta_one, hm1, hv1]
    ext i; fin_cases i
    · simp only [Fin.zero_eta, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, adamPrecond_apply,
        θ₁, η_seq, η, lam, ε, Matrix.cons_val_zero]
      rw [show (19 / 5 : ℝ) + 1 = 24 / 5 by norm_num]; ring
    · simp only [Fin.mk_one, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, adamPrecond_apply,
        θ₁, η_seq, η, lam, ε, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num
  have hsin0_lo : 999 / 1000 ≤ Real.sin (θ₂ 0) := by
    have hdiff : |θ₂ 0 - Real.pi / 2| ≤ 1 / 1000 := by
      rw [hθ2_eq]; simp only [Matrix.cons_val_zero]
      rw [show (9999 / 10000 : ℝ) * (Real.pi / 2) - (1 / 10000) / Real.sqrt (24 / 5) -
        Real.pi / 2 = -(Real.pi / 20000 + (1 / 10000) / Real.sqrt (24 / 5)) by ring, abs_neg]
      have hdiv : (1 / 10000 : ℝ) / Real.sqrt (24 / 5) ≤ 1 / 10000 :=
        div_le_self (by norm_num) (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))
      rw [abs_of_nonneg (by positivity)]; linarith [Real.pi_le_four]
    have hlip := Real.abs_sin_sub_sin_le (θ₂ 0) (Real.pi / 2)
    rw [Real.sin_pi_div_two] at hlip; linarith [(abs_le.mp (hlip.trans hdiff)).1]
  have hsin1_lo : 999 / 1000 ≤ Real.sin (θ₂ 1) := by
    have hdiff : |θ₂ 1 - Real.pi / 2| ≤ 1 / 1000 := by
      rw [hθ2_eq]; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [show (9999 / 10000 : ℝ) * (Real.pi / 2) - Real.pi / 2 = -(Real.pi / 20000) by ring,
        abs_neg, abs_of_nonneg (by positivity)]
      linarith [Real.pi_le_four]
    have hlip := Real.abs_sin_sub_sin_le (θ₂ 1) (Real.pi / 2)
    rw [Real.sin_pi_div_two] at hlip; linarith [(abs_le.mp (hlip.trans hdiff)).1]
  set u₂ := microAdamWGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ 2 ω +
    microAdamWError C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ 2 ω
  have hu2_eq : u₂ = WithLp.toLp 2 ![2 * Real.sin (θ₂ 0), (3 / 2) * Real.sin (θ₂ 1) + 3 / 2] := by
    dsimp only [u₂]
    rw [microAdamWGrad_of_pos (by decide : 1 ≤ 2), show gradOracle 2 (ω 1).1 θ₂ = gradient f θ₂
      from rfl, he2]; dsimp only [f]; rw [gradient_cexTrigObj]
    ext i; fin_cases i <;> simp [cexTrigGrad]
  have hu2_0_abs : |u₂ 0| ≤ 2 := by
    rw [hu2_eq]; simp only [Matrix.cons_val_zero]
    exact abs_le.mpr ⟨by linarith, by linarith [Real.sin_le_one (θ₂ 0)]⟩
  have hu2_1_bounds : 5997 / 2000 ≤ u₂ 1 ∧ u₂ 1 ≤ 3 := by
    rw [hu2_eq]; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨by linarith, by linarith [Real.sin_le_one (θ₂ 1)]⟩
  have hgt2 : microAdamWCompGrad C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ 2 ω =
      WithLp.toLp 2 ![0, u₂ 1] := by
    rw [microAdamWCompGrad_of_pos (by decide : 1 ≤ 2)]
    exact topK1_fin2_snd_of_gt (by
      have h1 : 5997 / 2000 ≤ |u₂ 1| := hu2_1_bounds.1.trans (le_abs_self _)
      linarith)
  have hv2_0 : microAdamWV C Q gradOracle β₁ β₂ ε η lam η_seq θ₁ 2 ω 0 = 19 / 100 := by
    rw [microAdamWV_of_pos (by decide : 1 ≤ 2), show (2 : ℕ) - 1 = 1 by rfl, hgt2]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vecSq_apply, Matrix.cons_val_zero,
      hv1_0, β₂]; norm_num
  refine ⟨f, C, Q, gradOracle, 1 / Real.sqrt 2, 0, 0, 2, 5 / 2, 0, 2, 3, β₁, β₂, ε, η, lam, 1 / 2,
    θ₁, ω, hncvx, isContractiveGradCompressor_topK1_fin2, isUnbiasedErrorCompressor_id_unit,
    ⟨div_pos one_pos (Real.sqrt_pos.mpr (by norm_num)),
      by simpa using isContractiveGradCompressor_topK1_fin2.2.2.1⟩,
    hf, hGrad, hVar,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩⟩, fun τ hτ ↦ ?_, ?_⟩
  · have hτ_cases : τ = 1 ∨ τ = 2 := by
      have h1 := (Finset.mem_Icc.mp hτ).1; have h2 := (Finset.mem_Icc.mp hτ).2; omega
    rcases hτ_cases with rfl | rfl
    · rw [hgt1]
      have hn : ‖(WithLp.toLp 2 ![2, 0] : EuclideanSpace ℝ (Fin 2)).ofLp‖ = 2 := by
        refine le_antisymm
          ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by fin_cases i <;> simp) ?_
        have h0 := norm_le_pi_norm
          (WithLp.toLp 2 ![2, 0] : EuclideanSpace ℝ (Fin 2)).ofLp (0 : Fin 2)
        simpa using h0
      rw [hn]; exact ⟨le_rfl, by norm_num⟩
    · rw [hgt2]
      refine ⟨?_, (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_⟩
      · have h1 := norm_le_pi_norm
          (WithLp.toLp 2 ![0, u₂ 1] : EuclideanSpace ℝ (Fin 2)).ofLp (1 : Fin 2)
        simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs] at h1
        exact (by linarith [hu2_1_bounds.1] : (2 : ℝ) ≤ u₂ 1).trans ((le_abs_self _).trans h1)
      · fin_cases i
        · simp
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs]
          exact abs_le.mpr ⟨by linarith [hu2_1_bounds.1], hu2_1_bounds.2⟩
  · dsimp only
    rw [hv1_0, hv2_0, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_div (by norm_num),
      show 1 + β₂ * (3 : ℝ) ^ 2 / (2 ^ 2 + ε) = 109 / 100 by dsimp only [β₂, ε]; norm_num]
    have hlt := Real.sqrt_lt_sqrt (by norm_num)
      (by dsimp only [ε]; norm_num : (109 / 100 : ℝ) ^ 2 < (19 / 5 + ε) / (19 / 100 + ε))
    rwa [Real.sqrt_sq (by norm_num)] at hlt

/-- Counterexample to the non-convex decoupled weight-decay convergence bound under the
step-increasing $\lambda_t$ schedule ($\lambda_0 = 0 < \lambda_1$): on `EuclideanSpace ℝ (Fin 2)`,
there exist a nonnegative smooth non-convex objective $f$ ($f^* = 0$), a contractive gradient
compressor $C$ ($0 < q < 1$), an unbiased error compressor $Q$ with $(1 + \omega_q) q < 1$, an
unbiased bounded gradient oracle with bounded variance, preconditioner bounds $0 < c_1 < c_2$, and
strictly positive decoupled weight-decay parameters ($0 < \lambda$, $\eta \lambda < 1$,
$\eta \le c_1^2 / (2 (L + \lambda c_2) c_2)$, and
$\eta \le \frac{\beta_1 c_1}{2 L}\sqrt{\frac{c_1}{2 c_2}}$) for which the expected average squared
regularized gradient norm along genuine stepped iterates $(\theta_1, \theta_2)$ of Algorithm 4
strictly exceeds the printed upper bound. -/
theorem not_microAdamW_theorem_as_printed :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (C : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (Q : Unit → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (gradOracle : ℕ → Unit → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (q ω_q fStar L G σ β₁ β₂ ε η lam c₁ c₂ : ℝ) (T : ℕ)
      (θ₁ : EuclideanSpace ℝ (Fin 2)),
      ¬ ConvexOn ℝ Set.univ f ∧ fStar = 0 ∧
      IsContractiveGradCompressor C q ∧ IsUnbiasedErrorCompressor Q (Measure.dirac ()) ω_q ∧
      (0 < q ∧ (1 + ω_q) * q < 1) ∧
      IsSmoothLowerBounded f fStar L ∧
      IsUnbiasedBoundedGradWOn C Q gradOracle (Measure.dirac ()) f
        β₁ β₂ ε η lam (fun _ ↦ η) θ₁ T G ∧
      HasBoundedGradVarianceWOn C Q gradOracle (Measure.dirac ()) (Measure.dirac ()) f
        β₁ β₂ ε η lam (fun _ ↦ η) θ₁ T σ ∧
      (2 ≤ T ∧ 0 < β₁ ∧ β₁ < 1 ∧ 0 < β₂ ∧ β₂ < 1 ∧ 0 < ε ∧ 0 < c₁ ∧ c₁ < c₂ ∧
        0 < lam ∧ 0 < η ∧ η * lam < 1 ∧ η ≤ c₁ ^ 2 / (2 * (L + lam * c₂) * c₂) ∧
        η ≤ (β₁ * c₁ / (2 * L)) * Real.sqrt (c₁ / (2 * c₂))) ∧
      (∀ t ≤ T, ∀ ω : MicroAdamSample Unit Unit,
        c₁ ≤ ‖WithLp.ofLp
          (vSqrt (microAdamWV C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁ t ω) ε)‖ ∧
        ‖WithLp.ofLp
          (vSqrt (microAdamWV C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁ t ω) ε)‖ < c₂) ∧
      let P := microAdamMeasure (Measure.dirac ()) (Measure.dirac ())
      let θ := microAdamWTheta C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁
      let m := microAdamWM C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁
      let v := microAdamWV C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁
      let fTilde : ℕ → MicroAdamSample Unit Unit → EuclideanSpace ℝ (Fin 2) → ℝ :=
        fun s ω x ↦ f x + lambdaSeq lam q s * weightedNormSq x (vSqrt (v s ω) ε)
      let Ψ₀ := ∫ ω, fTilde 0 ω (θ 1 ω) ∂P +
        (η / (2 * c₁ * β₁)) * ∫ ω, ‖m 0 ω - gradient f (θ 1 ω)‖ ^ 2 ∂P
      (2 * c₂ / (η * T)) * (Ψ₀ - fStar) +
        (c₂ / c₁) * (9 * (1 + (1 + ω_q) ^ 2 * q ^ 2 / (1 - (1 + ω_q) * q) ^ 2) * G ^ 2 +
          6 * G ^ 2 + 3 * σ ^ 2) <
      (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
        ∫ ω, ‖gradient (fTilde (t - 1) ω) (θ t ω)‖ ^ 2 ∂P := by
  let f := cexTrigObj (1 / 1000) (1 / 1000); let C := Optimization.topKApply (Fin 2) 1
  let Q : Unit → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ x ↦ x
  let gradOracle : ℕ → Unit → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ _ x ↦ gradient f x
  let q : ℝ := 1 / Real.sqrt 2; let ω_q : ℝ := 0; let β₁ : ℝ := 9 / 10; let β₂ : ℝ := 9 / 10
  let ε : ℝ := 1; let η : ℝ := 1 / 20; let lam : ℝ := 1; let c₁ : ℝ := 1; let c₂ : ℝ := 2
  let θ₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 * Real.pi, 0]
  obtain ⟨hncvx, hf, hGrad, hVar⟩ := cexTrig_grad_oracle_assumptions
    (s₀ := 1 / 1000) (s₁ := 1 / 1000) (L := 1) (G := 1 / 500)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) C Q β₁ β₂ ε η lam (fun _ ↦ η) θ₁ 2
  have hgf_θ1 : gradient f θ₁ = 0 := by
    dsimp only [f]; rw [gradient_cexTrigObj]; ext i; fin_cases i <;> simp [cexTrigGrad, θ₁]
  have hgt1 : ∀ ω, microAdamWCompGrad C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁ 1 ω = 0 := by
    intro ω
    rw [microAdamWCompGrad_of_pos le_rfl, microAdamWGrad_of_pos le_rfl, microAdamWTheta_one,
      show gradOracle 1 (ω 0).1 θ₁ = gradient f θ₁ from rfl, hgf_θ1, microAdamWError_one, add_zero]
    exact Optimization.topKApply_zero_vec (Fin 2) 1
  have hm1 : ∀ ω, microAdamWM C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁ 1 ω = 0 := fun ω ↦ by
    rw [microAdamWM_of_pos le_rfl, Nat.sub_self, microAdamWM_zero, hgt1 ω]; simp
  have hv1 : ∀ ω, microAdamWV C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁ 1 ω = 0 := fun ω ↦ by
    rw [microAdamWV_of_pos le_rfl, Nat.sub_self, microAdamWV_zero, hgt1 ω]; simp
  have hv2_le : ∀ ω (i : Fin 2),
      microAdamWV C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁ 2 ω i ≤ 1 / 10 := fun ω i ↦ by
    have he2 : microAdamWError C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁ 2 ω = 0 := by
      rw [microAdamWError_succ (t := 1) le_rfl, microAdamWError_one, microAdamWGrad_of_pos le_rfl,
        microAdamWTheta_one, show gradOracle 1 (ω 0).1 θ₁ = gradient f θ₁ from rfl, hgf_θ1, hgt1 ω]
      simp [Q]
    set gT₂ := microAdamWCompGrad C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁ 2 ω
    have hgT2_norm : ‖gT₂‖ ≤ 1 / 500 := by
      dsimp only [gT₂]; rw [microAdamWCompGrad_of_pos (by decide : 1 ≤ 2), he2, add_zero]
      exact (Optimization.norm_topKApply_le (Fin 2) 1 _).trans (hGrad.2.2.2 2 (by decide) ω)
    have hgT2_sq : (gT₂ i) ^ 2 ≤ 1 := by
      have hsq : (gT₂ i) ^ 2 ≤ ‖gT₂‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
        fin_cases i
        · dsimp only; simp only [Fin.zero_eta]; linarith [sq_nonneg (gT₂ 1)]
        · dsimp only; simp only [Fin.mk_one]; linarith [sq_nonneg (gT₂ 0)]
      nlinarith [norm_nonneg gT₂]
    rw [microAdamWV_of_pos (by decide : 1 ≤ 2), show (2 : ℕ) - 1 = 1 by rfl, hv1 ω]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, mul_zero, zero_add, smul_eq_mul,
      vecSq_apply, β₂]; nlinarith
  have hη_cond : η ≤ (β₁ * c₁ / (2 * 1)) * Real.sqrt (c₁ / (2 * c₂)) := by
    rw [show Real.sqrt (c₁ / (2 * c₂)) = 1 / 2 by
      dsimp only [c₁, c₂]; rw [show (1 : ℝ) / (2 * 2) = (1 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
    dsimp only [η, β₁, c₁]; norm_num
  refine ⟨f, C, Q, gradOracle, q, ω_q, 0, 1, 1 / 500, 0, β₁, β₂, ε, η, lam, c₁, c₂, 2, θ₁,
    hncvx, rfl, isContractiveGradCompressor_topK1_fin2, isUnbiasedErrorCompressor_id_unit,
    ⟨div_pos one_pos (Real.sqrt_pos.mpr (by norm_num)),
      by simpa [q, ω_q] using isContractiveGradCompressor_topK1_fin2.2.2.1⟩,
    hf, hGrad, hVar, ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hη_cond⟩,
    fun t ht ω ↦ ?_, ?_⟩
  · set vt := microAdamWV C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁ t ω
    have hvt_nn : ∀ i : Fin 2, 0 ≤ vt i := microAdamWV_nonneg (by norm_num) (by norm_num) t ω
    have hvt_hi : ∀ i : Fin 2, vt i ≤ 1 / 10 := fun i ↦ by
      have ht_cases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      rcases ht_cases with rfl | rfl | rfl
      · simp [vt]
      · simp [vt, hv1 ω]
      · exact hv2_le ω i
    refine ⟨?_, ?_⟩
    · have h0 := norm_le_pi_norm (WithLp.ofLp (vSqrt vt ε)) (0 : Fin 2)
      simp only [vSqrt_apply, Real.norm_eq_abs, ε] at h0
      exact (Real.le_sqrt_of_sq_le (by linarith [hvt_nn 0]) : (1 : ℝ) ≤ _).trans
        ((le_abs_self _).trans h0)
    · refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)).mpr
        fun i ↦ ?_) (by dsimp only [c₂]; norm_num)
      simp only [vSqrt_apply, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), ε]
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Real.sqrt_le_sqrt (by linarith [hvt_hi i])
  · dsimp only
    let P := microAdamMeasure (Measure.dirac ()) (Measure.dirac ())
    let θ₂_pt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![19 * Real.pi / 10, 0]
    have hfθ1 : f θ₁ = 0 := by simp [f, cexTrigObj, θ₁]
    have hθ2 : ∀ ω, microAdamWTheta C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁ 2 ω = θ₂_pt :=
      fun ω ↦ by
        rw [microAdamWTheta_succ (t := 1) le_rfl, microAdamWTheta_one, hm1 ω, hv1 ω,
          adamPrecond_zero_left, smul_zero, sub_zero]
        ext i; fin_cases i
        · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, θ₁, η, lam, θ₂_pt,
            Matrix.cons_val_zero]; ring
        · simp [θ₁, θ₂_pt]
    simp only [microAdamWTheta_one, microAdamWM_zero, lambdaSeq_zero, zero_mul, add_zero, hfθ1,
      hgf_θ1, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      integral_zero, mul_zero]
    have hsq2_gt : (14 / 10 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14 / 10)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hq_lt : q < 15 / 20 := by
      dsimp only [q]; rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith
    have hrhs_le : (0 : ℝ) +
        (c₂ / c₁) * (9 * (1 + (1 + ω_q) ^ 2 * q ^ 2 / (1 - (1 + ω_q) * q) ^ 2) *
          (1 / 500) ^ 2 + 6 * (1 / 500) ^ 2) < 1 / 16 := by
      have hfrac : q ^ 2 / (1 - q) ^ 2 < 16 := by
        rw [div_lt_iff₀ (sq_pos_of_pos (by linarith))]; nlinarith [sq_nonneg q]
      simp only [c₁, c₂, ω_q, add_zero, one_pow, one_mul, zero_add]; nlinarith
    let g₂_const : ℝ :=
      ‖gradient (fun x ↦ f x + lambdaSeq lam q 1 * weightedNormSq x (vSqrt 0 ε)) θ₂_pt‖ ^ 2
    have hterm2_eq : ∀ ω, ‖gradient (fun x ↦ f x + lambdaSeq lam q 1 * weightedNormSq x
          (vSqrt (microAdamWV C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁ 1 ω) ε))
        (microAdamWTheta C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁ 2 ω)‖ ^ 2 = g₂_const :=
      fun ω ↦ by rw [hv1 ω, hθ2 ω]
    have hg2_gt : (1 / 8 : ℝ) < g₂_const := by
      dsimp only [g₂_const]
      have hgrad_eq : gradient (fun x ↦ f x + lambdaSeq lam q 1 * weightedNormSq x (vSqrt 0 ε))
          θ₂_pt = gradient f θ₂_pt + (2 * lambdaSeq lam q 1) • vecMul θ₂_pt (vSqrt 0 ε) := by
        rw [show (fun x ↦ f x + lambdaSeq lam q 1 * weightedNormSq x (vSqrt 0 ε)) =
            (fun x ↦ f x + ((2 * lambdaSeq lam q 1) / 2) * weightedNormSq x (vSqrt 0 ε)) by
          funext x; ring]
        exact gradient_regObjective hf.2.1 _ (2 * lambdaSeq lam q 1) θ₂_pt
      have hlam1_gt : (1 / 16 : ℝ) < lambdaSeq lam q 1 := by
        rw [lambdaSeq_one]; dsimp only [lam]; linarith
      have hc0_gt : (2 / 5 : ℝ) <
          (gradient f θ₂_pt + (2 * lambdaSeq lam q 1) • vecMul θ₂_pt (vSqrt 0 ε)) 0 := by
        dsimp only [f]; rw [gradient_cexTrigObj]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cexTrigGrad, vecMul_apply,
          vSqrt_apply, θ₂_pt, ε, PiLp.zero_apply, zero_add, Real.sqrt_one, mul_one,
          Matrix.cons_val_zero]
        have hsin_ge : (-1 : ℝ) ≤ Real.sin (19 * Real.pi / 10) := Real.neg_one_le_sin _
        nlinarith [Real.two_le_pi]
      rw [hgrad_eq, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg
        ((gradient f θ₂_pt + (2 * lambdaSeq lam q 1) • vecMul θ₂_pt (vSqrt 0 ε)) 1)]
    have hsum_eq : ∑ t ∈ Finset.Icc 1 2, ∫ ω, ‖gradient (fun x ↦ f x + lambdaSeq lam q (t - 1) *
            weightedNormSq x
              (vSqrt (microAdamWV C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁ (t - 1) ω) ε))
          (microAdamWTheta C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁ t ω)‖ ^ 2 ∂P = g₂_const := by
      rw [Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
      simp only [Nat.sub_self, show 2 - 1 = 1 from rfl, lambdaSeq_zero, zero_mul, add_zero,
        microAdamWTheta_one, hgf_θ1, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, integral_zero, zero_add]
      simp_rw [hterm2_eq, integral_const, probReal_univ, one_smul]
    have hlhs_gt : (1 / 16 : ℝ) < (1 / ((2 : ℕ) : ℝ)) * ∑ t ∈ Finset.Icc 1 2,
        ∫ ω, ‖gradient (fun x ↦ f x + lambdaSeq lam q (t - 1) * weightedNormSq x
            (vSqrt (microAdamWV C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁ (t - 1) ω) ε))
          (microAdamWTheta C Q gradOracle β₁ β₂ ε η lam (fun _ ↦ η) θ₁ t ω)‖ ^ 2 ∂P := by
      rw [hsum_eq]; norm_num; linarith
    exact lt_trans hrhs_le hlhs_gt

end AppendixE4Counterexamples

end Papers.arxiv_2405_15593
